import OMAReductions.R_mo_78026_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/- Apache-2.0. Adapted from mo-78026.R1 (laurilehtinen), openai/math and sphere-eversion.
See mo-78026.R2 for the revisions and changes. -/

noncomputable section
namespace OAI
section
open Set Manifold Filter
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open JP JP.Perturbation
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma ZCp (i:A.centers) (X:M→ RM.RVec 4):
    A.zaj i (sC.symm ∘ X)=A.zay i X:=by
  funext x
  change sC (localize (i:M) (A.outer i) (sC.symm ∘ X) x)=_
  by_cases hx:x∈ (chart (i:M)).target
  · simp only [localize,indicator_of_mem hx,Function.comp_apply,map_smul,
      ContinuousLinearEquiv.apply_symm_apply,zay]
  · simp only [localize,indicator_of_notMem hx,map_zero,zay]
lemma zZb {ι:Type*} [Fintype ι]
    (i:A.centers) (τ:ℝ) (φ:ι→ M→ ℝ) (Z:ι→ M→ Fin 4→ ℂ)
    {x:Base} (hx:A.zbk i x≠ 0):
    A.zaj i (sC.symm ∘ ∑ j,zdh τ (φ j) (Z j))=ᶠ[𝓝 x]
      (zav.zew τ
        (fun j=>zaB (A.zay i (φ j)))
        (fun j=>zcM (A.zay i (Z j))) ∘ pI):=by
  have hopen:=(A.zjk i).continuous.isOpen_support
  rw [A.ZCp]
  filter_upwards [hopen.mem_nhds hx] with y hy
  have hys:y∈ (A.zan i:Set Base):=by
    rw [← A.zlN i]
    exact subset_tsupport (A.zbk i) hy
  change localize (i:M) (A.outer i) (∑ j,zdh τ (φ j) (Z j)) y=_
  rw [zul]
  simp only [Function.comp_apply,zav.zew,
    zav.displacement,zaB,zcM,
    pI.symm_apply_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact A.ZiB i τ (φ j) (Z j) hys
end SmoothingAtlas
end SR.FS
end
section
open scoped ContDiff Topology BigOperators
namespace SR.JP
lemma zbi.zWh {F G:Fin 4→ Base→ Space} {x:Base}
    (h: ∀ i,F i=ᶠ[𝓝 x] G i) (e:zbi) (t:ℝ):
    e.eval F (x,t)=e.eval G (x,t):=by
  induction e with
  | coeff c=>
    change c (lowJet (F 0) x,t)=c (lowJet (G 0) x,t)
    rw [zMa (h 0)]
  | atom i w a e ih=>
    change jet (F i) w a x * e.eval F (x,t)=jet (G i) w a x * e.eval G (x,t)
    rw [(zZh (h i) w a).self_of_nhds,ih]
  | add e f ihe ihf=>
    change e.eval F (x,t)+f.eval F (x,t)=e.eval G (x,t)+f.eval G (x,t)
    rw [ihe,ihf]
namespace Perturbation
lemma zUy {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    {X Y:RM.RField 4} {x:Base}
    (h:X ∘ pI=ᶠ[𝓝 x] Y ∘ pI) (t:ℝ):
    zc5 P ε G X t (pI x)=
      zc5 P ε G Y t (pI x):=by
  have hf: ∀ i:Fin 4,(![G,X ∘ pI,X ∘ pI,0] i)=ᶠ[𝓝 x]
      (![G,Y ∘ pI,Y ∘ pI,0] i):=by
    intro i
    fin_cases i
    · exact Filter.EventuallyEq.rfl
    · exact h
    · exact h
    · exact Filter.EventuallyEq.rfl
  funext k
  simp only [zc5,pI.symm_apply_apply]
  apply Finset.sum_congr rfl
  intro l _
  rw [zbi.zWh hf ((P k l).variations 1) t]
end Perturbation
end SR.JP
end
section
open Set Manifold Filter
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open JP JP.Perturbation
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZDA {n:ℕ} {ι:Type*}
    [Fintype ι] [DecidableEq ι] (i:A.centers)
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) (G:Base→ JP.Space)
    (τ:ℝ) (φ:ι→ M→ ℝ) (Z:ι→ M→ Fin 4→ ℂ)
    (hφ: ∀ j,ContMDiff pM 𝓘(ℝ) ∞ (φ j))
    (hZ: ∀ j,ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z j))
    {x:Base} (hx:A.zbk i x≠ 0):
    let φlocal:=fun j=>A.zay i (φ j)
    let Zlocal:=fun j=>A.zay i (Z j)
    zc5 P ε G
        (A.zaj i (sC.symm ∘ ∑ j,zdh τ (φ j) (Z j)) ∘
          pI.symm) 0 (pI x)=
      znK P ε G φlocal Zlocal τ 0 (pI x)+
        ∑ l:RM.zb4 ι,
          zav.displacement τ
            (RM.zgv (fun j=>zaB (φlocal j)) l)
            (zoQ P ε G φlocal Zlocal τ 0 l)
            (pI x):=by
  dsimp only
  let V:=zav.zew τ
    (fun j=>zaB (A.zay i (φ j)))
    (fun j=>zcM (A.zay i (Z j)))
  have hg:
      (A.zaj i (sC.symm ∘ ∑ j,zdh τ (φ j) (Z j)) ∘
        pI.symm) ∘ pI=ᶠ[𝓝 x]
          V ∘ pI:=by
    have hh:=A.zZb i τ φ Z hx
    simpa only [Function.comp_def,pI.symm_apply_apply,V] using hh
  rw [zUy P ε G hg 0]
  exact congrFun (zUG P ε G
    (fun j=>A.zay i (φ j)) (fun j=>A.zay i (Z j))
    (fun j=>A.zcx i (hφ j))
    (fun j=>A.zcx i (hZ j)) τ 0) (pI x)
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open JP JP.Perturbation zae
local instance Xti:NormedAddCommGroup TF:=inferInstance
local instance Xtj:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xtg: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xth: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xtk (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xtl (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zk7 {n:A.centers→ ℕ} {m:ℕ}
    {ι:Type*} [Fintype ι] [DecidableEq ι]
    (P: ∀ j:A.centers,Fin 3→ Fin (n j)→ Expression)
    (Q:A.centers→ Fin 3→ Fin m→ Expression)
    (hrep:A.zk6 P Q)
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F) (ε τ:ℝ)
    (φ:ι→ M→ ℝ) (Z:ι→ M→ Fin 4→ ℂ)
    (hφ: ∀ j,ContMDiff pM 𝓘(ℝ) ∞ (φ j))
    (hZ: ∀ j,ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z j)):
    A.zdq P ε F
        (sC.symm ∘ ∑ j,zdh τ (φ j) (Z j))=
      A.zba (fun i x=>(A.zaY i x)^2 •
        znK (Q i) ε (A.zaj i F)
          (fun j=>A.zay i (φ j)) (fun j=>A.zay i (Z j)) τ 0 x)+
      A.zba (fun i x=>(A.zaY i x)^2 •
        ∑ l:RM.zb4 ι,
          zav.displacement τ
            (RM.zgv (fun j=>zaB (A.zay i (φ j))) l)
            (zoQ (Q i) ε (A.zaj i F)
              (fun j=>A.zay i (φ j)) (fun j=>A.zay i (Z j)) τ 0 l) x):=by
  let W:M→ Space:=sC.symm ∘ ∑ j,zdh τ (φ j) (Z j)
  have hsum:ContMDiff pM 𝓘(ℝ,RM.RVec 4) ∞
      (∑ j,zdh τ (φ j) (Z j)):=by
    convert ContMDiff.sum (t:=Finset.univ) (fun j _=>zqY τ (hφ j) (hZ j)) using 1
    funext p
    simp only [Finset.sum_apply]
  have hW:ContMDiff pM sM ∞ W:=
    sC.symm.contDiff.contMDiff.comp hsum
  have hsym: ∀ p v w,A.zdq P ε F W p v w=
      A.zdq P ε F W p w v:=A.zvm _
  change A.zdq P ε F W=_
  rw [← A.zHj (A.zdq P ε F W) hsym,
    ← A.zh9]
  congr 1
  funext i y
  rw [A.zHg]
  by_cases hz:A.zaY i y=0
  · simp only [hz,zero_pow (by decide:2≠ 0),zero_smul,Pi.add_apply,zero_add]
  · have hx:A.zbk i (pI.symm y)≠ 0:=hz
    have hs:pI.symm y∈ (A.zan i:Set Base):=by
      rw [← A.zlN i]
      exact subset_tsupport (A.zbk i) hx
    have hr:=hrep F W hF hW i (pI.symm y) hs ε
    simp only [pI.apply_symm_apply] at hr
    have he:=A.ZDA i (Q i) ε (A.zaj i F)
      τ φ Z hφ hZ hx
    simp only [pI.apply_symm_apply] at he
    change (A.zaY i y)^2 • A.zbw i (A.zdq P ε F W)
      (pI.symm y)=_
    rw [← hr,he,smul_add]
    rfl
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open JP JP.Perturbation zae
local instance Xdv:NormedAddCommGroup TF:=inferInstance
local instance Xdw:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xdt: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xdu: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xdx (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xdy (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
public def zr5 {m:ℕ}
    (Q:A.centers→ Fin 3→ Fin m→ Expression) (F:M→ Space) (ε τ:ℝ)
    (φ:ι→ M→ ℝ) (Z:ι→ M→ Fin 4→ ℂ): ∀ p:M,CT p:=
  A.zba (fun i x=>(A.zaY i x)^2 •
    zhe (Q i) ε (A.zaj i F)
      (fun j=>A.zay i (φ j)) (fun j=>A.zay i (Z j)) τ 0 x)
public def zt9 {m:ℕ}
    (Q:A.centers→ Fin 3→ Fin m→ Expression)
    (hQ: ∀ i k l,(Q i k l).zam univ)
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F) (ε τ:ℝ)
    (φ:ι→ M→ ℝ) (Z:ι→ M→ Fin 4→ ℂ)
    (hφ: ∀ j,ContMDiff pM 𝓘(ℝ) ∞ (φ j))
    (hZ: ∀ j,ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z j))
    (i:A.centers) (l:RM.zb4 ι):
    zah (F:=zbg) (zad (A.zan i)) where
  toFun:=fun x=>(A.zaY i x)^2 •
    zry (Q i) ε (A.zaj i F)
      (fun j=>A.zay i (φ j)) (fun j=>A.zay i (Z j)) τ 0 l x
  contDiff':=by
    apply ((A.zjy i).pow 2).smul
    apply ContDiff.add
    · exact RM.zqH
        (fun j=>A.zbl i (hφ j))
        (fun j=>A.zbl i (hZ j)) τ l
    · apply contDiff_pi.mpr
      intro k
      exact (contDiffOn_univ.mp (zF7 isOpen_univ (hQ i k)
        (A.za3 i hF) (fun j=>A.zcx i (hφ j))
        (fun j=>A.zcx i (hZ j)) (fun _ _=>mem_univ _) ε τ 0 l)).comp
          pI.symm.contDiff
  zero_on_compl':=by
    intro x hx
    have hw:=(A.zer i).zero_on_compl hx
    change A.zaY i x=0 at hw
    simp only [hw,zero_pow (by decide:2≠ 0),zero_smul,Pi.zero_apply]
lemma ZzS {m:ℕ}
    (Q:A.centers→ Fin 3→ Fin m→ Expression)
    (hQ: ∀ i k l,(Q i k l).zam univ)
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F) (ε τ:ℝ)
    (φ:ι→ M→ ℝ) (Z:ι→ M→ Fin 4→ ℂ)
    (hφ: ∀ j,ContMDiff pM 𝓘(ℝ) ∞ (φ j))
    (hZ: ∀ j,ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z j)):
    A.zba (fun i x=> ∑ l:RM.zb4 ι,
      zav.displacement τ (zaB (A.zc8 φ i l))
        (A.zt9 Q hQ F hF ε τ φ Z hφ hZ i l) x)=
      A.zba (fun i x=>(A.zaY i x)^2 •
        (RM.zgO τ (fun j=>A.zab i (φ j))
          (fun j=>A.zab i (Z j)) x +
         ∑ l:RM.zb4 ι,
          zav.displacement τ
            (RM.zgv (fun j=>zaB (A.zay i (φ j))) l)
            (zoQ (Q i) ε (A.zaj i F)
              (fun j=>A.zay i (φ j)) (fun j=>A.zay i (Z j)) τ 0 l) x)):=by
  congr 1
  funext i x
  rw [RM.zAo,← Finset.sum_add_distrib,
    Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro l _
  have hp:zaB (A.zc8 φ i l)=
      RM.zgv (fun j=>A.zab i (φ j)) l:=by
    funext y
    simp only [zaB,zc8,Function.comp_apply,
      pI.apply_symm_apply]
  rw [hp]
  change zav.zcV _ ((A.zaY i x)^2 • (_ + _))=_
  rw [Zd2]
  change (A.zaY i x)^2 • zav.displacement τ _
    (zry (Q i) ε (A.zaj i F)
      (fun j=>A.zay i (φ j)) (fun j=>A.zay i (Z j)) τ 0 l) x=_
  rw [zry,zVT]
  rfl
lemma Zz2 {n:A.centers→ ℕ} {m:ℕ}
    (P: ∀ j:A.centers,Fin 3→ Fin (n j)→ Expression)
    (Q:A.centers→ Fin 3→ Fin m→ Expression)
    (hQ: ∀ i k l,(Q i k l).zam univ)
    (hrep:A.zk6 P Q)
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F) (ε τ:ℝ)
    (φ:ι→ M→ ℝ) (Z:ι→ M→ Fin 4→ ℂ)
    (hφ: ∀ j,ContMDiff pM 𝓘(ℝ) ∞ (φ j))
    (hZ: ∀ j,ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z j)):
    let W:=sC.symm ∘ ∑ j,zdh τ (φ j) (Z j)
    zaA W + A.zdq P ε F W=
      A.zr5 Q F ε τ φ Z +
      A.zba (fun i x=> ∑ l:RM.zb4 ι,
        zav.displacement τ (zaB (A.zc8 φ i l))
          (A.zt9 Q hQ F hF ε τ φ Z hφ hZ i l) x):=by
  dsimp only
  rw [A.zLu τ φ Z hφ hZ,
    A.Zk7 P Q hrep F hF ε τ φ Z hφ hZ,
    A.ZzS Q hQ F hF ε τ φ Z hφ hZ]
  have hm:A.zr5 Q F ε τ φ Z=
      A.zba (fun i x=>(A.zaY i x)^2 •
        RM.zfC τ (fun j=>A.zab i (φ j))
          (fun j=>A.zab i (Z j)) x) +
      A.zba (fun i x=>(A.zaY i x)^2 •
        znK (Q i) ε (A.zaj i F)
          (fun j=>A.zay i (φ j)) (fun j=>A.zay i (Z j)) τ 0 x):=by
    rw [← A.zh9]
    unfold zr5
    congr 1
    funext i x
    exact smul_add _ _ _
  rw [hm]
  have ha (f g:A.centers→ SM.Base→ Tensor):
      A.zba (fun i x=>(A.zaY i x)^2 • (f i x + g i x))=
        A.zba (fun i x=>(A.zaY i x)^2 • f i x) +
        A.zba (fun i x=>(A.zaY i x)^2 • g i x):=by
    rw [← A.zh9]
    congr 1
    funext i x
    exact smul_add _ _ _
  rw [ha]
  abel
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open JP JP.Perturbation zae
local instance XBl:NormedAddCommGroup TF:=inferInstance
local instance XBm:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XBj: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XBk: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XBn (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XBo (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
lemma Zfv (e:Expression) (G:Base→ JP.Space)
    {H:Base→ JP.Space} {p:Base} (hp:p ∉ tsupport H) (t:ℝ):
    (e.variations 1).eval ![G,H,H,0] (p,t)=0:=by
  let J:zg9:=fun w a p=>(jet H w a p:ℂ)
  have hz:zeJ e G J J (p,t)=0:=by
    apply zNT
    intro w a
    change (jet H w a p:ℂ)=0
    rw [image_eq_zero_of_notMem_tsupport (fun h=>hp (zP5 H w a h))]
    rfl
  have he:=zsL e G H H (p,t)
  rw [show zeJ e G (fun w a p=>(jet H w a p:ℂ))
    (fun w a p=>(jet H w a p:ℂ)) (p,t)=0 from hz] at he
  exact Complex.ofReal_eq_zero.mp he.symm
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma ZkU {n:A.centers→ ℕ}
    (P: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression) (ε:ℝ)
    (F X:M→ Space) {p:M} (hp:p ∉ tsupport X):
    A.zdq P ε F X p=0:=by
  classical
  unfold zdq zba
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
    have he:zc5 (P i) ε (A.zaj i F)
        (A.zaj i X ∘ pI.symm) 0
        (pI (chart (i:M) p))=0:=by
      funext k
      simp only [zc5,hcomp,
        pI.symm_apply_apply,Pi.zero_apply]
      apply Finset.sum_eq_zero
      intro l _
      rw [Zfv (P i k l) (A.zaj i F) hn 0,mul_zero,mul_zero]
    simp only [zaL,he,map_zero,smul_zero]
lemma ZS7 {n:A.centers→ ℕ} {m:ℕ}
    (P: ∀ j:A.centers,Fin 3→ Fin (n j)→ Expression)
    (i:A.centers) (Q:Fin 3→ Fin m→ Expression)
    (F X:M→ Space)
    (hsp:tsupport X ⊆ tsupport (A.weight i)) (ε:ℝ)
    (hread: ∀ x∈ (A.zan i:Set Base),
      zc5 Q ε (A.zaj i F)
          (A.zaj i X ∘ pI.symm) 0 (pI x)=
        A.zbw i (A.zdq P ε F X) x):
    A.zdq P ε F X=A.zaL A.zap i
      (fun x=>zaU (zc5 Q ε (A.zaj i F)
        (A.zaj i X ∘ pI.symm) 0 (pI x))):=by
  funext p
  by_cases hp:p∈ tsupport (A.weight i)
  · have he:=A.ZeJ i (A.zdq P ε F X) hp
      (A.zvm _ p)
    have hr:=hread (chart (i:M) p) ⟨p,hp,rfl⟩
    change _=A.outer i p • (A.zap i).symmL ℝ p (zaU _)
    rw [hr]
    exact he.symm
  · have hX:p ∉ tsupport X:=fun hx=>hp (hsp hx)
    rw [A.ZkU P ε F X hX]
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
      have hz:zc5 Q ε (A.zaj i F)
          (A.zaj i X ∘ pI.symm) 0
          (pI (chart (i:M) p))=0:=by
        funext k
        simp only [zc5,hcomp,
          pI.symm_apply_apply,Pi.zero_apply]
        apply Finset.sum_eq_zero
        intro l _
        rw [Zfv (Q k l) (A.zaj i F) hn 0,mul_zero,mul_zero]
      simp only [zaL,hz,map_zero,smul_zero]
lemma ZPp {n:A.centers→ ℕ} {m:ℕ}
    (P: ∀ j:A.centers,Fin 3→ Fin (n j)→ Expression)
    (i:A.centers) (Q:Fin 3→ Fin m→ Expression)
    (F:M→ Space) (X:RM.RField 4)
    (hsp:tsupport X ⊆ (zad (A.zan i):Set SM.Base)) (ε:ℝ)
    (hread: ∀ x∈ (A.zan i:Set Base),
      zc5 Q ε (A.zaj i F) X 0 (pI x)=
        A.zbw i (A.zdq P ε F
          (restore (i:M) (A.outer i) ((sC.symm ∘ X) ∘ pI))) x):
    A.zdq P ε F
      (restore (i:M) (A.outer i) ((sC.symm ∘ X) ∘ pI))=
      A.zaL A.zap i (fun x=>zaU
        (zc5 Q ε (A.zaj i F) X 0 (pI x))):=by
  have hs:=A.zqN i (sC.symm ∘ X)
    ((tsupport_comp_subset (g:=sC.symm) (map_zero _) X).trans hsp)
  have he:A.zaj i (restore (i:M) (A.outer i)
      ((sC.symm ∘ X) ∘ pI)) ∘ pI.symm=X:=by
    rw [A.zz4 i X hsp]
    funext y
    simp only [Function.comp_apply,pI.apply_symm_apply]
  have hh:=A.ZS7 P i Q F
    (restore (i:M) (A.outer i) ((sC.symm ∘ X) ∘ pI)) hs ε
  simpa only [he] using hh (by simpa only [he] using hread)
end SmoothingAtlas
end SR.FS
end
section
open scoped ContDiff BigOperators
namespace SR.JP
open zbi zeU
lemma Zqd {H:Base→ Fin 4→ ℂ}
    (hH:ContDiff ℝ ∞ H) (c:ℂ):
    zeo (fun p=>c • H p)=c • zeo H:=by
  funext w a p
  exact congrFun (zDT (c • ContinuousLinearMap.id ℝ ℂ)
    (contDiff_pi.mp hH a) (w.map cvV)) p
lemma ZSK (J:zg9) (c:ℂ):
    zgy (c • J)=star c • zgy J:=by
  funext w a p
  simp only [zgy,Pi.smul_apply,smul_eq_mul,star_mul']
lemma ZAJ (e:Expression) (G:Base→ Space)
    {H:Base→ Fin 4→ ℂ} (hH:ContDiff ℝ ∞ H) (z:Base × ℝ):
    (1 / 2:ℝ) * (e.variations 1).eval ![G,ze9 H,ze9 H,0] z +
      (1 / 2:ℝ) * (e.variations 1).eval
        ![G,ze9 (fun p=>Complex.I • H p),ze9 (fun p=>Complex.I • H p),0] z=
      2 * (zeJ e G (zeo H)
        (zgy (zeo H)) z).re / 4:=by
  have hI:ContDiff ℝ ∞ (fun p=>Complex.I • H p):=
    (contDiff_const (c:=Complex.I)).smul hH
  rw [zEw e G hH,zEw e G hI,
    Zqd hH,ZSK,
    zF5,zF6,
    zF5,zF6]
  simp only [Complex.star_def,Complex.conj_I]
  simp only [← mul_assoc,Complex.I_mul_I,neg_mul,mul_neg,neg_neg,one_mul,
    Complex.neg_re]
  ring
namespace Perturbation
lemma ZKu {n:ℕ} (P:Fin n→ Expression) (ε:ℝ)
    (G:Base→ Space) {φ:Base→ ℝ} {H:Base→ Fin 4→ ℂ}
    (hφ:ContDiff ℝ ∞ φ) (hH:ContDiff ℝ ∞ H) (τ t:ℝ) (x:Base):
    (∑ l,ε^(l.val+1) * ((1/2:ℝ) * ((P l).variations 1).eval
      ![G,ze9 (fun p=>phase τ φ p • H p),ze9 (fun p=>phase τ φ p • H p),0] (x,t))) +
    (∑ l,ε^(l.val+1) * ((1/2:ℝ) * ((P l).variations 1).eval
      ![G,ze9 (fun p=>phase τ φ p • (Complex.I • H p)),
        ze9 (fun p=>phase τ φ p • (Complex.I • H p)),0] (x,t)))=
    2 * zeK P ε G φ H τ t x:=by
  rw [← zA9 P ε G hφ hH]
  unfold ze8
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  have he:(fun p=>phase τ φ p • (Complex.I • H p))=
      fun p=>Complex.I • (phase τ φ p • H p):=by
    funext p
    exact smul_comm _ _ _
  rw [he,← mul_add]
  rw [ZAJ (P l) G
    (H:=fun p=>phase τ φ p • H p) ((zgP hφ τ).smul hH)]
  ring
lemma ZNR (τ:ℝ) (φ:Base→ ℝ) (H:Base→ Fin 4→ ℂ):
    ze9 (fun p=>phase τ φ p • H p)=
      zav.displacement τ (zaB φ) (zcM H) ∘
        pI:=by
  funext x a
  simp only [ze9,zav.displacement,zav.zcV,
    zav.realPart,Function.comp_apply,zaB,zcM,
    pI.symm_apply_apply,Pi.smul_apply,smul_eq_mul,zzl]
lemma zUF {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    {φ:Base→ ℝ} {H:Base→ Fin 4→ ℂ}
    (hφ:ContDiff ℝ ∞ φ) (hH:ContDiff ℝ ∞ H) (τ t:ℝ):
    zc5 P ε G
        (zav.displacement τ (zaB φ) (zcM H)) t +
      zc5 P ε G
        (zav.displacement τ (zaB φ)
          (zcM (fun p=>Complex.I • H p))) t=
      (2:ℝ) • (fun y k=>zeK (P k) ε G φ H τ t
        (pI.symm y)):=by
  ext y k
  have hh:=ZKu (P k) ε G hφ hH τ t
    (pI.symm y)
  simp only [ZNR,zc5,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul] at hh ⊢
  exact hh
end Perturbation
end SR.JP
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open JP JP.Perturbation zae
local instance Xtc:NormedAddCommGroup TF:=inferInstance
local instance Xtd:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xta: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xtb: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xte (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xtf (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zAW {m:ℕ}
    (Q:A.centers→ Fin 3→ Fin m→ Expression) (F:M→ Space) (ε τ:ℝ)
    (φ:M→ ℝ) (Z:M→ Fin 4→ ℂ): ∀ p:M,CT p:=
  A.zba (fun i y=>(A.zaY i y)^2 •
    (fun k=>zeK (Q i k) ε (A.zaj i F)
      (A.zay i φ) (A.zay i Z) τ 0 (pI.symm y)))
lemma zZQ {m:ℕ} (i:A.centers)
    (Q:Fin 3→ Fin m→ Expression) (ε:ℝ) (G:Base→ JP.Space)
    (τ:ℝ) (φ:M→ ℝ) (Z:M→ Fin 4→ ℂ)
    {x:Base} (hx:A.zbk i x≠ 0):
    zc5 Q ε G
      (A.zaj i (sC.symm ∘ zdh τ φ Z) ∘ pI.symm)
      0 (pI x)=
    zc5 Q ε G
      (zav.displacement τ (A.zab i φ) (A.zab i Z))
      0 (pI x):=by
  have hh:=A.zZb (ι:=Unit) i τ (fun _=>φ) (fun _=>Z) hx
  have he:(A.zaj i (sC.symm ∘ zdh τ φ Z) ∘
      pI.symm) ∘ pI=ᶠ[𝓝 x]
      zav.displacement τ (A.zab i φ) (A.zab i Z) ∘
        pI:=by
    simpa only [Fintype.sum_unique,zav.zew,zab,
      Function.comp_def,pI.symm_apply_apply] using hh
  exact zUy Q ε G he 0
lemma ZKm {n:A.centers→ ℕ} {m:ℕ}
    (P: ∀ j:A.centers,Fin 3→ Fin (n j)→ Expression)
    (Q:A.centers→ Fin 3→ Fin m→ Expression)
    (hrep:A.zk6 P Q)
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F) (ε τ:ℝ)
    (φ:M→ ℝ) (Z:M→ Fin 4→ ℂ)
    (hφ:ContMDiff pM 𝓘(ℝ) ∞ φ)
    (hZ:ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ Z):
    A.zdq P ε F (sC.symm ∘ zdh τ φ Z)+
      A.zdq P ε F
        (sC.symm ∘ zdh τ φ (fun p=>Complex.I • Z p))=
      (2:ℝ) • A.zAW Q F ε τ φ Z:=by
  let W:=sC.symm ∘ zdh τ φ Z
  let WI:=sC.symm ∘ zdh τ φ (fun p=>Complex.I • Z p)
  have hi:ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (fun p=>Complex.I • Z p):=
    ((contDiff_const (c:=Complex.I)).smul contDiff_id).contMDiff.comp hZ
  have hW:ContMDiff pM sM ∞ W:=
    sC.symm.contDiff.contMDiff.comp (zqY τ hφ hZ)
  have hWI:ContMDiff pM sM ∞ WI:=
    sC.symm.contDiff.contMDiff.comp (zqY τ hφ hi)
  let R:=A.zdq P ε F W+A.zdq P ε F WI
  have hs: ∀ p v w,R p v w=R p w v:=by
    intro p v w
    exact congrArg₂ (· + ·) (A.zvm _ p v w)
      (A.zvm _ p v w)
  change R=_
  rw [← A.zHj R hs]
  unfold zAW
  rw [← A.zx0]
  congr 1
  funext i y
  rw [A.zHg]
  by_cases hz:A.zaY i y=0
  · simp only [hz,zero_pow (by decide:2≠ 0),zero_smul,Pi.smul_apply,smul_zero]
  · have hx:A.zbk i (pI.symm y)≠ 0:=hz
    have hc:pI.symm y∈ (A.zan i:Set Base):=by
      rw [← A.zlN i]
      exact subset_tsupport _ hx
    have hr:=hrep F W hF hW i _ hc ε
    have hri:=hrep F WI hF hWI i _ hc ε
    have he:=A.zZQ i (Q i) ε (A.zaj i F) τ φ Z hx
    have hei:=A.zZQ i (Q i) ε (A.zaj i F) τ φ
      (fun p=>Complex.I • Z p) hx
    simp only [pI.apply_symm_apply] at hr hri he hei
    change (A.zaY i y)^2 • A.zbw i R (pI.symm y)=_
    dsimp only [R]
    rw [A.zPA]
    simp only [Pi.add_apply]
    rw [← hr,← hri,he,hei]
    have hreadI:A.zab i (fun p=>Complex.I • Z p)=
        zcM (fun x=>Complex.I • A.zay i Z x):=by
      rw [A.ZiG]
      rfl
    rw [hreadI]
    have hq:=congrFun (zUF (Q i) ε (A.zaj i F)
      (A.zcx i hφ) (A.zcx i hZ) τ 0) y
    simp only [Pi.add_apply,Pi.smul_apply] at hq ⊢
    rw [show A.zab i φ=zaB (A.zay i φ) from rfl,
      show A.zab i Z=zcM (A.zay i Z) from rfl,hq]
    exact smul_comm _ _ _
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open JP JP.Perturbation zae
local instance XDf:NormedAddCommGroup TF:=inferInstance
local instance XDg:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XDd: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XDe: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XDh (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XDi (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zei {n:A.centers→ ℕ} {m:ℕ}
    (P: ∀ j:A.centers,Fin 3→ Fin (n j)→ Expression)
    (Q:A.centers→ Fin 3→ Fin m→ Expression)
    (hrep:A.zk6 P Q)
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F) (ε:ℝ)
    (i:A.centers) (X:RM.RField 4) (hX:ContDiff ℝ ∞ X)
    (hsp:tsupport X ⊆ (zad (A.zan i):Set SM.Base)):
    A.zdq P ε F
      (sC.symm ∘ restore (i:M) (A.outer i) (X ∘ pI))=
      A.zaL A.zap i (fun x=>zaU
        (zc5 (Q i) ε (A.zaj i F) X 0
          (pI x))):=by
  let W:=restore (i:M) (A.outer i)
    ((sC.symm ∘ X) ∘ pI)
  have hW:ContMDiff pM sM ∞ W:=ze2 (i:M)
    (A.outer_smooth i) (A.outer_support i)
    ((sC.symm.contDiff.comp hX).comp pI.contDiff)
  have he:W=sC.symm ∘
      restore (i:M) (A.outer i) (X ∘ pI):=by
    funext p
    by_cases hp:p∈ (chart (i:M)).source <;>
      simp [W,restore,hp,Function.comp_apply,map_smul]
  have hj:A.zaj i W ∘ pI.symm=X:=by
    rw [A.zz4 i X hsp]
    funext x
    simp only [Function.comp_apply,pI.apply_symm_apply]
  rw [← he]
  apply A.ZPp P i (Q i) F X hsp ε
  intro x hx
  have hr:=hrep F W hF hW i x hx ε
  simpa only [hj] using hr
lemma ZPo {n:A.centers→ ℕ} {m:ℕ}
    (P: ∀ j:A.centers,Fin 3→ Fin (n j)→ Expression)
    (Q:A.centers→ Fin 3→ Fin m→ Expression)
    (hrep:A.zk6 P Q)
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F) (ε τ:ℝ)
    (i:A.centers) (φ:SM.Base→ ℝ) (Z:SM.Base→ Fin 4→ ℂ)
    (hφ:ContDiff ℝ ∞ φ) (hZ:ContDiff ℝ ∞ Z)
    (hs:tsupport Z ⊆ (zad (A.zan i):Set SM.Base)):
    let Φ:=restore (i:M) (A.outer i) (φ ∘ pI)
    let W:=restore (i:M) (A.outer i) (Z ∘ pI)
    A.zAW Q F ε τ Φ W=
      A.zaL A.zap i (fun y=>zaU
        (fun k=>zeK (Q i k) ε (A.zaj i F)
          (φ ∘ pI) (Z ∘ pI) τ 0 y)):=by
  dsimp only
  let Φ:=restore (i:M) (A.outer i) (φ ∘ pI)
  let W:=restore (i:M) (A.outer i) (Z ∘ pI)
  let ZI:=fun x=>Complex.I • Z x
  have hΦ:ContMDiff pM 𝓘(ℝ) ∞ Φ:=ze2 (i:M)
    (A.outer_smooth i) (A.outer_support i) (hφ.comp pI.contDiff)
  have hW:ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ W:=ze2 (i:M)
    (A.outer_smooth i) (A.outer_support i) (hZ.comp pI.contDiff)
  have hZI:ContDiff ℝ ∞ ZI:=(contDiff_const (c:=Complex.I)).smul hZ
  have hsI:tsupport ZI ⊆ (zad (A.zan i):Set SM.Base):=
    (tsupport_smul_subset_right (fun _=>Complex.I) Z).trans hs
  have hWI:(fun p=>Complex.I • W p)=
      restore (i:M) (A.outer i) (ZI ∘ pI):=by
    funext p
    by_cases hp:p∈ (chart (i:M)).source
    · simp only [W,ZI,restore,indicator_of_mem hp,Function.comp_apply]
      exact smul_comm _ _ _
    · simp only [W,restore,indicator_of_notMem hp,smul_zero]
  have hdisp:=contDiffOn_univ.mp (RM.zjq hφ.contDiffOn hZ.contDiffOn τ)
  have hdispI:=contDiffOn_univ.mp (RM.zjq hφ.contDiffOn hZI.contDiffOn τ)
  have hsdisp:=(zGZ τ φ Z).trans hs
  have hsdispI:=(zGZ τ φ ZI).trans hsI
  have he:=A.ZKm P Q hrep F hF ε τ Φ W hΦ hW
  rw [hWI,← A.zxC i τ φ Z hs,← A.zxC i τ φ ZI hsI,
    A.Zei P Q hrep F hF ε i _ hdisp hsdisp,
    A.Zei P Q hrep F hF ε i _ hdispI hsdispI] at he
  have hc:
      (fun y=>zaU (zc5 (Q i) ε (A.zaj i F)
        (zav.displacement τ φ Z) 0 (pI y)))+
      (fun y=>zaU (zc5 (Q i) ε (A.zaj i F)
        (zav.displacement τ φ ZI) 0 (pI y)))=
      (2:ℝ) • (fun y=>zaU (fun k=>
        zeK (Q i k) ε (A.zaj i F)
          (φ ∘ pI) (Z ∘ pI) τ 0 y)):=by
    have hq:=zUF (Q i) ε (A.zaj i F)
      (hφ.comp pI.contDiff) (hZ.comp pI.contDiff) τ 0
    have hφback:zaB (φ ∘ pI)=φ:=by
      funext x
      simp only [zaB,Function.comp_apply,pI.apply_symm_apply]
    have hZback:zcM (Z ∘ pI)=Z:=by
      funext x
      simp only [zcM,Function.comp_apply,pI.apply_symm_apply]
    have hZIback:zcM (fun p=>Complex.I • (Z ∘ pI) p)=ZI:=by
      funext x
      simp only [zcM,Function.comp_apply,pI.apply_symm_apply,ZI]
    rw [hφback,hZback,hZIback] at hq
    funext y
    change zaU _ + zaU _=(2:ℝ) • zaU _
    rw [← map_add]
    have hh:=congrFun hq (pI y)
    simp only [Pi.add_apply,Pi.smul_apply,pI.symm_apply_apply] at hh
    rw [hh,map_smul]
  rw [← A.zvJ,hc,A.zCM] at he
  have hh:=congrArg (fun X=>(1/2:ℝ) • X) he
  simpa only [smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul] using hh.symm
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae
local instance Xli:NormedAddCommGroup TF:=inferInstance
local instance Xlj:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xlg: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xlh: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xlk (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xll (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zk5 {n:A.centers→ ℕ} {m:ℕ}
    (P: ∀ j:A.centers,Fin 3→ Fin (n j)→ Expression)
    (Q:A.centers→ Fin 3→ Fin m→ Expression)
    (hrep:A.zk6 P Q)
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
    {ε τ:ℝ} {s:ℝ≥0} {r:A.centers→ ℝ} {ρ R:ℝ}
    {reference:A.centers→ SM.Base→ Tensor}
    (d: ∀ i,zcs (Q i) ε τ s (r i) ρ R (reference i))
    (hmap: ∀ i,(d i).G=A.zaj i F)
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (u: ∀ x:M,CT x)
    (hK: ∀ i j,(zad ((d i).support j):Set SM.Base) ⊆
      (zad (A.zan i):Set SM.Base)):
    A.zr5 Q F ε τ
      (fun a:A.centers × Fin 3=>A.zdX d a.1 a.2)
      (fun a:A.centers × Fin 3=>A.zf6 d hρ δ q u a.1 a.2)=
      A.zba (fun i=>(d i).zf1 hρ δ q (A.zaw i u)):=by
  classical
  let Z₀:=fun (a:A.centers × Fin 3) (x:SM.Base)=>
    RM.zcz τ (zaB ((d a.1).phase a.2))
      (zcM ((d a.1).data a.2 |>.zcj hρ δ q (A.zaw a.1 u))) x +
    (fun k=>zeK (Q a.1 k) ε (A.zaj a.1 F)
      ((d a.1).phase a.2)
      ((d a.1).data a.2 |>.zcj hρ δ q (A.zaw a.1 u)) τ 0
      (pI.symm x))
  let T:=fun (a:A.centers × Fin 3) (k:A.centers) (x:SM.Base)=>
    (A.zaY k x)^2 •
      (RM.zcz τ
        (A.zab k (A.zdX d a.1 a.2))
        (A.zab k (A.zf6 d hρ δ q u a.1 a.2)) x +
      (fun j=>zeK (Q k j) ε (A.zaj k F)
        (A.zay k (A.zdX d a.1 a.2))
        (A.zay k (A.zf6 d hρ δ q u a.1 a.2)) τ 0
        (pI.symm x)))
  have ht (a:A.centers × Fin 3):A.zba (T a)=
      A.zaL A.zap a.1 (fun y=>zaU (Z₀ a (pI y))):=by
    have hs:=(zwb
      ((d a.1).data a.2 |>.zcj hρ δ q (A.zaw a.1 u))).trans (hK a.1 a.2)
    have hp:=A.zOB a.1 τ (zaB ((d a.1).phase a.2))
      (zcM ((d a.1).data a.2 |>.zcj hρ δ q (A.zaw a.1 u)))
      (((d a.1).solver a.2).smoothPhase.comp pI.symm.contDiff)
      ((((d a.1).data a.2).zcj hρ δ q (A.zaw a.1 u)).contDiff.comp
        pI.symm.contDiff) hs
    have hpoly:=A.ZPo P Q hrep F hF ε τ a.1
      (zaB ((d a.1).phase a.2))
      (zcM ((d a.1).data a.2 |>.zcj hρ δ q (A.zaw a.1 u)))
      (((d a.1).solver a.2).smoothPhase.comp pI.symm.contDiff)
      ((((d a.1).data a.2).zcj hρ δ q (A.zaw a.1 u)).contDiff.comp
        pI.symm.contDiff) hs
    have hT:T a=
        (fun k x=>(A.zaY k x)^2 • RM.zcz τ
          (A.zab k (A.zdX d a.1 a.2))
          (A.zab k (A.zf6 d hρ δ q u a.1 a.2)) x) +
        (fun k x=>(A.zaY k x)^2 • (fun j=>
          zeK (Q k j) ε (A.zaj k F)
            (A.zay k (A.zdX d a.1 a.2))
            (A.zay k (A.zf6 d hρ δ q u a.1 a.2)) τ 0
            (pI.symm x))):=by
      funext k x
      exact smul_add _ _ _
    rw [hT,A.zh9]
    have hp':A.zba (fun k x=>(A.zaY k x)^2 •
        RM.zcz τ (A.zab k (A.zdX d a.1 a.2))
          (A.zab k (A.zf6 d hρ δ q u a.1 a.2)) x)=
        A.zaL A.zap a.1 (fun y=>zaU
          (RM.zcz τ (zaB ((d a.1).phase a.2))
            (zcM ((d a.1).data a.2 |>.zcj hρ δ q (A.zaw a.1 u)))
            (pI y))):=by
      simpa only [zdX,zf6,zaB,zcM,
        Function.comp_def,pI.symm_apply_apply] using hp
    rw [hp']
    have hpoly':A.zAW Q F ε τ (A.zdX d a.1 a.2)
        (A.zf6 d hρ δ q u a.1 a.2)=
        A.zaL A.zap a.1 (fun y=>zaU
          (fun k=>zeK (Q a.1 k) ε (A.zaj a.1 F)
            ((d a.1).phase a.2)
            ((d a.1).data a.2 |>.zcj hρ δ q (A.zaw a.1 u)) τ 0 y)):=by
      simpa only [zdX,zf6,zaB,zcM,
        Function.comp_def,pI.symm_apply_apply] using hpoly
    change _ + A.zAW Q F ε τ _ _=_
    rw [hpoly',← A.zvJ]
    congr 1
    funext y
    simp only [Pi.add_apply,Z₀,pI.symm_apply_apply,map_add]
  have he:(fun k x=>(A.zaY k x)^2 •
      zhe (Q k) ε (A.zaj k F)
        (fun a:A.centers × Fin 3=>A.zay k (A.zdX d a.1 a.2))
        (fun a:A.centers × Fin 3=>A.zay k (A.zf6 d hρ δ q u a.1 a.2)) τ 0 x)=
        ∑ a:A.centers × Fin 3,T a:=by
    funext k x j
    simp only [T,zhe,RM.zfC,znK,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Finset.mul_sum,
      Finset.sum_add_distrib,mul_add]
    rfl
  have hz (i:A.centers):(d i).zf1 hρ δ q (A.zaw i u)=
      ∑ j:Fin 3,Z₀ (i,j):=by
    ext x k
    simp only [zcs.zf1,zhe,
      znK,RM.zfC,Z₀,hmap,Pi.add_apply,
      Finset.sum_apply,Finset.sum_add_distrib]
  unfold zr5
  rw [he,A.zPQ]
  simp_rw [ht]
  rw [Fintype.sum_prod_type]
  funext p
  simp only [zba,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [hz i]
  simp only [zaL,Finset.sum_apply,map_sum,Finset.smul_sum]
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae
local instance ZZD:NormedAddCommGroup TF:=inferInstance
local instance ZZE:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance ZZB: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance ZZC: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance ZZF (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance ZZG (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZV2
    {n:A.centers→ ℕ} {P:(i:A.centers)→ Fin 3→ Fin (n i)→ JP.Expression}
    (p: ∀ i,Fin 3→ zc7 (P i)) {ρ R:ℝ} (hρ:0 < ρ)
    (r:A.centers→ ℝ) (reference:A.centers→ SM.Base→ Tensor)
    (q m:ℕ) (C:ℝ) (hC:0≤ C):
    let N:=Finset.univ.sup (fun i:A.centers=>zau.za0 (P:=P i) q m)
    ∃ B:ℝ,1≤ B∧ ∀ {ε τ:ℝ} {s:ℝ≥0}
      (d: ∀ i,zcs (P i) ε τ s (r i) ρ R (reference i)),
      (∀ i,(d i).Fits (p i))→ 0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      0≤ ε→ (∀ i,τ/s+ε/τ^zaK (P i)≤ 1)→
      ∀ δ:ℝ,0≤ δ→ ∀ u: ∀ x:M,CT x,
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (u x))→
      (∀ i,zbx.zaW univ (reference i) (r i) (A.zaw i u))→
      A.TW s N C u→
      ∀ k i j,WE.WB univ s m (B*(δ*τ))
        (A.zab k (A.zf6 d hρ δ q u i j)):=by
  classical
  dsimp only
  let N:=Finset.univ.sup (fun i:A.centers=>zau.za0 (P:=P i) q m)
  choose D hD hread using fun i:A.centers=>A.zq6 i
    (zau.za0 (P:=P i) q m)
  let C':=fun i=>max 1 (D i*C)
  choose B hB hb using fun (i:A.centers) (j:Fin 3)=>
    Zh4 (R:=R) (p i j) hρ q m (C' i)
  choose E hE he using fun k i:A.centers=>
    A.zES (V:=Fin 4→ ℂ) k i m
  let Q:=fun a:A.centers × A.centers × Fin 3=>E a.1 a.2.1 * B a.2.1 a.2.2
  have hQ (a):0≤ Q a:=mul_nonneg (hE a.1 a.2.1) (zero_le_one.trans (hB a.2.1 a.2.2))
  have htotal:0≤ ∑ a,Q a:=Finset.sum_nonneg (fun a _=>hQ a)
  refine ⟨1+∑ a,Q a,by linarith,?_⟩
  intro ε τ s d hd hτ hs hτs hs1 hε hsmall δ hδ u hu hball hbu k i j
  have horder:zau.za0 (P:=P i) q m≤ N:=Finset.le_sup
    (f:=fun i:A.centers=>zau.za0 (P:=P i) q m) (Finset.mem_univ i)
  have hlocal:=(hread i u s C hs hs1 hC hu (fun k=>(hbu k).zaH horder)).mono_const
    (le_max_right 1 (D i*C))
  have hseed:=hb i j ((d i).data j) (hd i j) hτ hs hτs hs1 hε (hsmall i) δ hδ
    (A.zaw i u) (zero_le_one.trans (le_max_left _ _))
    (A.zkg i hu) (hball i) hlocal
  have hout:=he k i ((d i).data j |>.zcj hρ δ q (A.zaw i u)) s
    (B i j*(δ*τ)) hs hs1 (mul_nonneg (zero_le_one.trans (hB i j)) (mul_nonneg hδ hτ.le))
    (((d i).data j).zcj hρ δ q (A.zaw i u)).contDiff hseed
  have hplane:=zeF pI.symm
    (A.zcx k (A.zzJ d hρ δ q u i j)) hout
  change WE.WB univ s m (E k i*(B i j*(δ*τ)))
    (A.zab k (A.zf6 d hρ δ q u i j)) at hplane
  apply hplane.mono_const
  have ht:E k i*B i j≤ ∑ a,Q a:=
    Finset.single_le_sum (fun a _=>hQ a) (Finset.mem_univ (k,i,j))
  calc
    E k i*(B i j*(δ*τ))=(E k i*B i j)*(δ*τ):=by ring
    _≤ (1+∑ a,Q a)*(δ*τ):=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hδ hτ.le)
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae WE
local instance Xwb:NormedAddCommGroup TF:=inferInstance
local instance Xwc:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xv9: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xwa: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xwd (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xwe (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma XbT
    {n:A.centers→ ℕ} {ι:A.centers→ Type*} [∀ i,Fintype (ι i)]
    (P: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression)
    (hP: ∀ i k l,(P i k l).zam univ):
    ∃ (Q:A.centers→ Fin 3→ Fin (zl9 n)→ Expression)
      (Dv Dt:ℕ→ ℝ),
      (∀ i k l,(Q i k l).zam univ)∧
      A.zk6 P Q∧
      A.zow P Q∧
      (∀ m,0≤ Dv m)∧(∀ m,0≤ Dt m)∧
      ∀ (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
        (φ: ∀ i:A.centers,ι i→ Base→ ℝ)
        (K: ∀ i:A.centers,ι i→ TopologicalSpace.Compacts Base)
        (ε τ:ℝ) (s:ℝ≥0)
        (c: ∀ i j,zau (Q i) ε (A.zaj i F)
          (A.za3 i hF) (φ i j) (K i j) τ s),
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ 0≤ ε→
      (∀ i,τ/s+ε/τ^zaK (Q i)≤ 1)→
      (∀ i j,(zad (K i j):Set SM.Base) ⊆
        (zad (A.zan i):Set SM.Base))→
      ∀ target: ∀ i j,zah (F:=zbg) (zad (K i j)),∀ q:ℕ,
      ∃ W:M→ RM.RVec 4,ContMDiff pM 𝓘(ℝ,RM.RVec 4) ∞ W∧
        (∀ m,A.WB τ m
          (Dv m * ∑ i:A.centers,∑ j,(c i j).size (target i j) q m) W)∧
        (∀ m,A.TW τ m
          (Dt m * ∑ i:A.centers,∑ j,(c i j).residual (target i j) q m)
          (zbN F (sC.symm ∘ W)+
            A.zdP P ε F (sC.symm ∘ W)+
            A.zba (fun i x=> ∑ j,
              zav.displacement τ (zaB (φ i j)) (target i j) x))):=by
  classical
  obtain ⟨Q,hQ,hquad,hrepr⟩:=A.zXO P hP
  choose Dv hDv hv using fun m=>A.ztf (V:=RM.RVec 4) m
  choose Dt hDt ht using fun m=>A.zk3 m
  refine ⟨Q,Dv,Dt,hQ,hquad,hrepr,hDv,hDt,?_⟩
  intro F hF φ K ε τ s c hτ hs hτs hs1 hε hsmall hK target q
  choose X hX hsupport hsize hres using fun i:A.centers=>
    zt3 (Q i) ε (A.za3 i hF) (φ i) (K i) (c i)
      hτ hs hτs hs1 hε (hsmall i) (target i) q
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
      (add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _)))
      (target i j) q m)
  refine ⟨A.zff X,A.ztg X hX,?_,?_⟩
  · intro m
    apply hv m X τ (∑ i:A.centers,∑ j,(c i j).size (target i j) q m)
      hτ (hτs.trans hs1) (Finset.sum_nonneg (fun i _=>hsz i m)) hX
    intro i
    exact (hsize i m).mono_const (Finset.single_le_sum (fun k _=>hsz k m) (Finset.mem_univ i))
  · intro m
    rw [hrepr F hF X hX hsp ε,← A.zh9]
    apply ht m _ τ (∑ i:A.centers,∑ j,(c i j).residual (target i j) q m)
      hτ (hτs.trans hs1) (Finset.sum_nonneg (fun i _=>hrr i m))
    · intro i
      apply ContDiff.add _ (hT i)
      exact ztJ isOpen_univ isOpen_univ (Q i) (hQ i)
        (A.za3 i hF) (fun _ _=>mem_univ _)
        (A.zan i) (subset_univ _) (hX i) (hsp i) ε
    · intro i
      exact (hres i m).mono_const (Finset.single_le_sum (fun k _=>hrr k m) (Finset.mem_univ i))
end SmoothingAtlas
end SR.FS
end
section
open Set TopologicalSpace
open scoped ContDiff BigOperators NNReal
namespace SR.zai
open JP JP.Perturbation zae WE
lemma ZKs {n:ℕ} {ι:Type*} [Fintype ι]
    (P:Fin 3→ Fin n→ Expression) (K:Compacts SM.Base)
    (L:ι→ Compacts JP.Base)
    (T:(i:ι)→ zah (F:=zbg) K→ₗ[ℝ]
      zah (F:=zbg) (zad (L i)))
    (hLK: ∀ i,(zad (L i):Set SM.Base) ⊆ K)
    (C D J I:ι→ ℕ→ ℝ) (hC: ∀ i m,0≤ C i m)
    (hJ: ∀ i m,1≤ J i m) (hI: ∀ i m,1≤ I i m)
    (S:ℕ→ ℝ) (hS: ∀ m,1≤ S m)
    (hT: ∀ (s:ℝ≥0),0 < (s:ℝ)→ s≤ 1→ ∀ m i A,
      zal (zad (L i)) s m (T i A)≤
        S m * zal K s m A)
    (hsum: ∀ A x,∑ i,T i A x=A x) (q:ℕ):
    ∃ Cv Ct:ℕ→ ℝ,(∀ m,0≤ Cv m)∧(∀ m,0≤ Ct m)∧
      ∀ (G:JP.Base→ JP.Space) (hG:ContDiff ℝ ∞ G)
        (φ:JP.Base→ ℝ) (τ ε:ℝ) (s:ℝ≥0),
        0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      0≤ ε→ τ/s+ε/τ^zaK P≤ 1→
      ∀ (c:(i:ι)→ zau P ε G hG φ (L i) τ s),
        (∀ i,(c i).C=C i)→ (∀ i,(c i).D=D i)→ (∀ i,(c i).J=J i)→
        (∀ i m j,1≤ j→ j≤ m→ ∀ x∈ (c i).e.target,
          ‖iteratedFDerivWithin ℝ j (c i).e.symm (c i).e.target x‖ ≤ I i m)→
      ∀ A:zah (F:=zbg) K,
      ∃ X:RM.RField 4,ContDiff ℝ ∞ X∧tsupport X ⊆ K∧
        (∀ m,SR.WE.WB univ τ m
          (Cv m * zal K s
            (zau.za0 (P:=P) q m) A) X)∧
        (∀ m,SR.WE.WB univ τ m
          ((τ / s + ε/τ^zaK P) ^ (q + 1) * Ct m * zal K s
            (zau.za0 (P:=P) q m) A)
          (zcU P ε G X +
            zav.displacement τ (zaB φ) A)):=by
  classical
  let b:ι→ ℕ→ ℝ:=fun i m=>
    zd6 m (I i m) (I i (m + 1)) * S m
  have hbn (i:ι) (m:ℕ):0≤ b i m:=
    mul_nonneg (zjc m (zero_le_one.trans (hI i m))
      (zero_le_one.trans (hI i (m + 1)))) (zero_le_one.trans (hS m))
  let V:ι→ ℕ→ ℝ:=fun i m=>
    zau.zBA P (C i) (D i) (J i) q m
  let R:ι→ ℕ→ ℝ:=fun i m=>
    zau.zBs P (C i) (D i) (J i) q m
  have hV (i:ι) (m:ℕ):0≤ V i m:=
    zau.ZfQ P (C i) (D i) (J i) (hC i)
      (fun m=>zero_le_one.trans (hJ i m)) q m
  have hR (i:ι) (m:ℕ):0≤ R i m:=
    zau.ZeB P (C i) (D i) (J i) (hC i)
      (fun m=>zero_le_one.trans (hJ i m)) q m
  let Cv:=fun m=> ∑ i,V i m * b i (zau.za0 (P:=P) q m)
  let Ct:=fun m=> ∑ i,R i m * b i (zau.za0 (P:=P) q m)
  refine ⟨Cv,Ct,?_,?_,?_⟩
  · intro m
    exact Finset.sum_nonneg (fun i _=>mul_nonneg (hV i m) (hbn i _))
  · intro m
    exact Finset.sum_nonneg (fun i _=>mul_nonneg (hR i m) (hbn i _))
  · intro G hG φ τ ε s hτ hs hτs hs1 hε hsmall c hc hd hj hi A
    obtain ⟨X,hX,hsp,hb,hr⟩:=zt3 P ε hG
      (fun _:ι=>φ) L c hτ hs hτs hs1 hε hsmall (fun i=>T i A) q
    have hn (i:ι) (m:ℕ):(c i).norm (T i A) m≤
        b i m * zal K s m A:=by
      have hbound:=(c i).zAp hs hs1 (I i) (hI i) (hi i) m
        (mul_nonneg (zero_le_one.trans (hS m)) (apply_nonneg _ _)) (T i A)
        ((zdl s m (T i A)).mono_const
          (hT s hs hs1 m i A))
      simpa only [b,mul_assoc] using hbound
    have hsz (i:ι) (m:ℕ):(c i).size (T i A) q m≤
        (V i m * b i (zau.za0 (P:=P) q m)) *
          zal K s (zau.za0 (P:=P) q m) A:=by
      rw [(c i).zxM,(c i).zGF (hc i) (hd i) (hj i)]
      exact (mul_le_mul_of_nonneg_left (hn i _) (hV i m)).trans_eq (mul_assoc _ _ _).symm
    have hres (i:ι) (m:ℕ):(c i).residual (T i A) q m≤
        (τ / s + ε/τ^zaK P) ^ (q + 1) * (R i m * b i (zau.za0 (P:=P) q m)) *
          zal K s (zau.za0 (P:=P) q m) A:=by
      rw [(c i).zxA,(c i).zGt (hc i) (hd i) (hj i)]
      calc
        _≤ ((τ / s + ε/τ^zaK P) ^ (q + 1) * R i m) *
            (b i (zau.za0 (P:=P) q m) *
              zal K s (zau.za0 (P:=P) q m) A):=
          mul_le_mul_of_nonneg_left (hn i _)
            (mul_nonneg (pow_nonneg (add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))) _) (hR i m))
        _=_:=by ring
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
        _≤ ∑ i,(V i m * b i (zau.za0 (P:=P) q m)) *
              zal K s (zau.za0 (P:=P) q m) A:=
          Finset.sum_le_sum (fun i _=>hsz i m)
        _=_:=(Finset.sum_mul _ _ _).symm
    · intro m
      have hbound:(∑ i,(c i).residual (T i A) q m)≤
          (τ / s + ε/τ^zaK P) ^ (q + 1) * Ct m *
            zal K s (zau.za0 (P:=P) q m) A:=by
        calc
          _≤ ∑ i,(τ / s + ε/τ^zaK P) ^ (q + 1) *
              (R i m * b i (zau.za0 (P:=P) q m)) *
              zal K s (zau.za0 (P:=P) q m) A:=
            Finset.sum_le_sum (fun i _=>hres i m)
          _=_:=by rw [← Finset.sum_mul,← Finset.mul_sum]
      simpa only [hdisp,Pi.add_def] using
        (hr m).mono_const hbound
end SR.zai
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR.zai
open JP JP.Perturbation WE RM zai
lemma zhX.zQd {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k j,(P k j).zam univ)
    {F:JP.Base→ JP.Space} (hF:ContDiff ℝ ∞ F)
    {φ:JP.Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    (g:zhX (F ∘ pI.symm) (zaB φ))
    (S:Compacts JP.Base) (hS:(zad S:Set SM.Base) ⊆ g.chart.source)
    {U₀:Set JP.Base} (hU₀:IsOpen U₀) (K₀:Compacts JP.Base)
    (hU₀K:U₀ ⊆ K₀) (hSU₀:(S:Set JP.Base) ⊆ U₀)
    :
    ∃ ρ₀:ℝ,0 < ρ₀∧ ∀ (H Pjet:ℕ→ ℝ),
      (∀ m,1≤ H m)→ (∀ m,0≤ Pjet m)→
      ∃ (Qjet:Set LowJet) (C D J I:ℕ→ ℝ),IsCompact Qjet∧
      (∀ m,0≤ C m)∧(∀ m,0≤ D m)∧
      (∀ m,1≤ J m)∧(∀ m,1≤ I m)∧
      ∀ (G:JP.Base→ JP.Space) (hG:ContDiff ℝ ∞ G) (C₀:ℝ),
      0≤ C₀→ C₀ < ρ₀→
      SR.WE.WB univ 1 2 C₀
        ((G ∘ pI.symm) - (F ∘ pI.symm))→
      ∀ s:ℝ≥0,0 < (s:ℝ)→ s≤ 1→
      (∀ m,WB g.chart.target s (m + 1) (H (m + 1))
        (zbY ((G ∘ pI.symm) ∘
          g.chart.symm)))→
      (∀ m j,j≤ m + 2→ WB U₀ 1 j
        (Pjet m / (s:ℝ) ^ (j - 2)) G)→
      ∀ τ ε:ℝ,0 < τ→ τ≤ s→ 0≤ ε→ ε≤ 1→
      MapsTo (lowJet G) U₀ Qjet∧
      ∃ c:zau P ε G hG φ S τ s,
        c.U=U₀∧c.O=univ∧c.e=g.chart∧
        c.C=C∧c.D=D∧c.J=J∧
        ∀ m j,1≤ j→ j≤ m→ ∀ x∈ c.e.target,
          ‖iteratedFDerivWithin ℝ j c.e.symm c.e.target x‖ ≤ I m:=by
  classical
  let e:=g.chart
  have hsm:=And.intro g.smooth g.smoothInverse
  obtain ⟨ρ₀,R,N,hρ₀,hR,_hN,hnear⟩:=
    g.zQc (hF.comp pI.symm.contDiff)
  choose J hJ hj using fun m=>zeX e.open_source isOpen_univ
    g.sourceCompact.isCompact g.sourceBound (subset_univ _) hsm.1.contDiffOn m
  choose I hI hi using fun m=>zeX e.open_target isOpen_univ
    g.targetCompact.isCompact g.targetBound (subset_univ _) hsm.2.contDiffOn (m + 1)
  have hJb (m j:ℕ) (_:1≤ j) (hjm:j≤ m)
      (x:SM.Base) (hx:x∈ e.source):
      ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ J m:=by
    simpa only [one_pow,one_mul] using hj m 1 zero_le_one le_rfl j hjm x hx
  have hIb (m j:ℕ) (_:1≤ j) (hjm:j≤ m + 1)
      (x:SM.Base) (hx:x∈ e.target):
      ‖iteratedFDerivWithin ℝ j e.symm e.target x‖ ≤ I m:=by
    simpa only [one_pow,one_mul] using hi m 1 zero_le_one le_rfl j hjm x hx
  have hφd (v:Fin 2):ContDiff ℝ ∞ (fun x=>fderiv ℝ φ x (cvV v)):=
    (hφ.fderiv_right (m:= ∞) (by simp)).clm_apply contDiff_const
  choose Fp hFp hf using fun m v=>zeX hU₀ isOpen_univ
    K₀.isCompact hU₀K (subset_univ _) (hφd v).contDiffOn (m + zat P)
  let Ph:ℕ→ ℝ:=fun m=> ∑ v:Fin 2,Fp m v
  have hPh (m:ℕ):0≤ Ph m:=
    Finset.sum_nonneg (fun v _=>zero_le_one.trans (hFp m v))
  refine ⟨ρ₀,hρ₀,?_⟩
  intro H Pjet hH hPjet
  choose B₀ hB₀ hb using fun m=>zts hU₀ K₀ hU₀K (m + zat P)
  let B:ℕ→ ℝ:=fun m=>B₀ m + Pjet (m + zat P)
  have hB (m:ℕ):1≤ B m:=
    (hB₀ m).trans (le_add_of_nonneg_right (hPjet _))
  obtain ⟨Qjet,hQjet,hQrange⟩:=zyD hU₀ K₀ hU₀K (hPjet 0)
  obtain ⟨D,hD,hd⟩:=zAF hU₀ isOpen_univ hQjet
    (subset_univ _) P hP S hSU₀ e hsm.1.contDiffOn hsm.2.contDiffOn hS
    B Ph J I hB hPh hJ hI hJb hIb
  let C:ℕ→ ℝ:=fun m=>((m + 1).factorial:ℝ) * R (m + 1) * H (m + 1) ^ (m + 1)
  have hC (m:ℕ):0≤ C m:=mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (hR _)))
    (pow_nonneg (zero_le_one.trans (hH _)) _)
  refine ⟨Qjet,C,D,J,I,hQjet,hC,hD,hJ,hI,?_⟩
  intro G hG C₀ hC₀ hCρ hclose s hs hs1 hjet hpref τ ε hτ hτs hε hε1
  have hGQ:MapsTo (lowJet G) U₀ Qjet:=by
    apply hQrange G hG
    simpa only [Nat.sub_self,pow_zero,div_one] using hpref 0 2 (by omega)
  have hGb (m:ℕ):WB U₀ s (m + zat P) (B m) (lowJet G):=
    hb m G hG s (Pjet (m + zat P)) hs hs1 (hPjet _) (hpref _)
  have hφb (m:ℕ) (v:Fin 2):WB U₀ s (m + zat P) (Ph m)
      (fun x=>fderiv ℝ φ x (cvV v)):=
    (hf m v s s.coe_nonneg hs1).mono_const (Finset.single_le_sum
      (fun w _=>zero_le_one.trans (hFp m w)) (Finset.mem_univ v))
  obtain ⟨hdom,hbounds⟩:=hnear (G ∘ pI.symm)
    (hG.comp pI.symm.contDiff) C₀ hC₀ hCρ hclose
  have hmap:ContDiff ℝ ∞ ((G ∘ pI.symm) ∘ e.symm):=
    (hG.comp pI.symm.contDiff).comp hsm.2
  let c:zau P ε G hG φ S τ s:={
    U:=U₀
    O:=univ
    openU:=hU₀
    openO:=isOpen_univ
    smoothP:=hP
    mapsG:=mapsTo_univ _ _
    supportU:=hSU₀
    smoothPhase:=hφ
    e:=e
    smoothForward:=hsm.1.contDiffOn
    smoothInverse:=hsm.2.contDiffOn
    supportChart:=hS
    phase:=fun x _=>g.phase x
    smoothMap:=hmap
    domain:=by simpa only [Function.comp_def] using hdom.zet hmap
    C:=C
    D:=D
    J:=J
    nonnegC:=hC
    nonnegD:=hD
    oneLEJ:=hJ
    coordinates:=hJb
    coefficients:=by
      intro m
      simpa only [C,Function.comp_def] using
        (hbounds (m + 1) s (H (m + 1)) hs (hH _) (hjet m)).1
    polynomial:=hd G φ hG hφ hGQ s τ ε hτ hs hτs hs1 hε hε1 hGb hφb
  }
  refine ⟨hGQ,c,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro m j hj hjm x hx
  exact hIb m j hj (hjm.trans (Nat.le_succ m)) x hx
end SR.zai
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace SR.zai
open JP JP.Perturbation WE zae RM zai
lemma zhX.ZV7 {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k j,(P k j).zam univ)
    {F:JP.Base→ JP.Space} (hF:ContDiff ℝ ∞ F)
    {φ:JP.Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    (e:zhX (F ∘ pI.symm) (zaB φ))
    (K:Compacts JP.Base) (hK:(zad K:Set SM.Base) ⊆ e.chart.source)
    {U:Set JP.Base} (hU:IsOpen U) (KU:Compacts JP.Base)
    (hUK:U ⊆ KU) (hKU:(K:Set JP.Base) ⊆ U):
    ∃ ρ:ℝ,0 < ρ∧ ∀ R:ℕ→ ℝ,(∀ m,0≤ R m)→
    ∃ C D J I:ℕ→ ℝ,(∀ m,0≤ C m)∧(∀ m,0≤ D m)∧
      (∀ m,1≤ J m)∧(∀ m,1≤ I m)∧
      ∀ (G:JP.Base→ JP.Space) (hG:ContDiff ℝ ∞ G) (B:ℝ),
      0≤ B→ B < ρ→ SR.WE.WB univ 1 2 B
        ((G ∘ pI.symm)-(F ∘ pI.symm))→
      ∀ (τ ε:ℝ) (s:ℝ≥0),0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      0≤ ε→ ε≤ 1→
      (∀ m j,j≤ m+2→ SR.WE.WB univ 1 j (R m/(s:ℝ)^(j-2))
        (G ∘ pI.symm))→
      ∃ c:zau P ε G hG φ K τ s,
        c.e=e.chart∧c.C=C∧c.D=D∧c.J=J∧
        ∀ m j,1≤ j→ j≤ m→ ∀ x∈ c.e.target,
          ‖iteratedFDerivWithin ℝ j c.e.symm c.e.target x‖ ≤ I m:=by
  obtain ⟨ρ,hρ,hall⟩:=e.zQd P hP hF hφ K hK hU KU hUK hKU
  refine ⟨ρ,hρ,?_⟩
  intro R hR
  choose E hE he using fun m=>zJg e.smoothInverse
    e.targetCompact e.chart.open_target e.targetBound m
  let H:=fun m=>1+E m*R m
  have hH (m):1≤ H m:=le_add_of_nonneg_right
    (mul_nonneg (zero_le_one.trans (hE m)) (hR m))
  obtain ⟨Q,C,D,J,I,_,hC,hD,hJ,hI,hsolve⟩:=hall H R hH hR
  refine ⟨C,D,J,I,hC,hD,hJ,hI,?_⟩
  intro G hG B hB hBρ hb τ ε s hτ hs hτs hs1 hε hε1 hp
  have hjet (m):WB e.chart.target s (m+1) (H (m+1))
      (zbY ((G ∘ pI.symm) ∘ e.chart.symm)):=by
    apply (he (m+1) (G ∘ pI.symm)
      (hG.comp pI.symm.contDiff) s (R (m+1)) hs hs1 (hR _) (hp _)).mono_const
    exact le_add_of_nonneg_left zero_le_one
  have hpref (m j) (hj:j≤ m+2):WB U 1 j (R m/(s:ℝ)^(j-2)) G:=by
    have hh:=zeF pI
      (hG.comp pI.symm.contDiff) (hp m j hj)
    have hcomp:(G ∘ pI.symm) ∘ pI=G:=by
      funext x
      simp only [Function.comp_apply,pI.symm_apply_apply]
    rw [hcomp] at hh
    exact hh.zcr hU
  obtain ⟨_,c,_,_,heq,hc,hd,hj,hi⟩:=
    hsolve G hG B hB hBρ hb s hs hs1 hjet hpref τ ε hτ hτs hε hε1
  exact ⟨c,heq,hc,hd,hj,hi⟩
end SR.zai
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR.zai
open JP JP.Perturbation zae WE
lemma zov.zQd {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k j,(P k j).zam univ)
    {F:JP.Base→ JP.Space} (hF:ContDiff ℝ ∞ F)
    {φ:JP.Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    {K:Compacts SM.Base} (a:zov F φ K)
    {U:Set JP.Base} (hU:IsOpen U) (KU:Compacts JP.Base)
    (hUK:U ⊆ KU) (hKU:(zmS K:Set JP.Base) ⊆ U):
    ∃ ρ:ℝ,0 < ρ∧ ∀ R:ℕ→ ℝ,(∀ m,0≤ R m)→
    ∃ C D J I:a.centers→ ℕ→ ℝ,
      (∀ i m,0≤ C i m)∧(∀ i m,0≤ D i m)∧
      (∀ i m,1≤ J i m)∧(∀ i m,1≤ I i m)∧
      ∀ (G:JP.Base→ JP.Space) (hG:ContDiff ℝ ∞ G) (B:ℝ),
      0≤ B→ B < ρ→ SR.WE.WB univ 1 2 B
        ((G ∘ pI.symm)-(F ∘ pI.symm))→
      ∀ (τ ε:ℝ) (s:ℝ≥0),0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      0≤ ε→ ε≤ 1→
      (∀ m j,j≤ m+2→ SR.WE.WB univ 1 j (R m/(s:ℝ)^(j-2))
        (G ∘ pI.symm))→
      ∃ c:(i:a.centers)→ zau P ε G hG φ (a.support i) τ s,
        (∀ i,(c i).C=C i)∧(∀ i,(c i).D=D i)∧(∀ i,(c i).J=J i)∧
        ∀ i m j,1≤ j→ j≤ m→ ∀ x∈ (c i).e.target,
          ‖iteratedFDerivWithin ℝ j (c i).e.symm (c i).e.target x‖ ≤ I i m:=by
  classical
  have hs (i:a.centers):(a.support i:Set JP.Base) ⊆ U:=by
    intro x hx
    apply hKU
    have hp:pI x∈ (K:Set SM.Base):=
      a.support_subset i ⟨x,hx,rfl⟩
    exact ⟨pI x,hp,pI.symm_apply_apply x⟩
  choose r hr hall using fun i=>(a.charts i).ZV7
    P hP hF hφ (a.support i) (a.ZgJ i) hU KU hUK (hs i)
  obtain ⟨ρ,hρ,_,hρr⟩:=zgo r hr
  refine ⟨ρ,hρ,?_⟩
  intro R hR
  choose C D J I hC hD hJ hI hsolve using fun i=>hall i R hR
  refine ⟨C,D,J,I,hC,hD,hJ,hI,?_⟩
  intro G hG B hB hBρ hb τ ε s hτ hs hτs hs1 hε hε1 hp
  choose c _ hc hd hj hi using fun i=>hsolve i G hG B hB (hBρ.trans_le (hρr i))
    hb τ ε s hτ hs hτs hs1 hε hε1 hp
  exact ⟨c,hc,hd,hj,hi⟩
end SR.zai
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR.zai
open JP JP.Perturbation zae WE
lemma ZV6 {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k j,(P k j).zam univ)
    {F:JP.Base→ JP.Space} (hF:ContDiff ℝ ∞ F)
    {φ:JP.Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (K:Compacts SM.Base)
    (hImm: ∀ x∈ (K:Set SM.Base),
      Function.Injective (fderiv ℝ (F ∘ pI.symm) x))
    (hgood: ∀ x∈ (K:Set SM.Base),
      Good (RM.zak (F ∘ pI.symm) x)
        (zaz (zaB φ) x))
    {U:Set JP.Base} (hU:IsOpen U) (KU:Compacts JP.Base)
    (hUK:U ⊆ KU) (hKU:(zmS K:Set JP.Base) ⊆ U):
    ∃ ρ:ℝ,0 < ρ∧ ∀ R:ℕ→ ℝ,(∀ m,0≤ R m)→ ∀ q:ℕ,
    ∃ Cv Ct:ℕ→ ℝ,(∀ m,0≤ Cv m)∧(∀ m,0≤ Ct m)∧
      ∀ (G:JP.Base→ JP.Space) (_hG:ContDiff ℝ ∞ G) (B:ℝ),
      0≤ B→ B < ρ→ SR.WE.WB univ 1 2 B
        ((G ∘ pI.symm)-(F ∘ pI.symm))→
      ∀ (τ ε:ℝ) (s:ℝ≥0),0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      0≤ ε→ ε≤ 1→ τ/s+ε/τ^zaK P≤ 1→
      (∀ m j,j≤ m+2→ SR.WE.WB univ 1 j (R m/(s:ℝ)^(j-2))
        (G ∘ pI.symm))→
      ∀ A:zah (F:=zbg) K,
      ∃ X:RM.RField 4,ContDiff ℝ ∞ X∧tsupport X ⊆ K∧
        (∀ m,SR.WE.WB univ τ m (Cv m * zal K s
          (zau.za0 (P:=P) q m) A) X)∧
        (∀ m,SR.WE.WB univ τ m ((τ/s+ε/τ^zaK P)^(q+1)*Ct m *
          zal K s (zau.za0 (P:=P) q m) A)
          (zcU P ε G X+zav.displacement τ (zaB φ) A)):=by
  classical
  obtain ⟨a⟩:=zWr hF hφ K hImm hgood
  obtain ⟨ρ,hρ,hall⟩:=a.zQd P hP hF hφ hU KU hUK hKU
  refine ⟨ρ,hρ,?_⟩
  intro R hR q
  obtain ⟨C,D,J,I,hC,_,hJ,hI,hsol⟩:=hall R hR
  obtain ⟨Cv,Ct,hCv,hCt,hcancel⟩:=ZKs P K
    a.support a.split a.support_subset C D J I hC hJ hI a.partition.zqV
    a.partition.zMP a.ZgA a.ZgB q
  refine ⟨Cv,Ct,hCv,hCt,?_⟩
  intro G hG B hB hBρ hb τ ε s hτ hs hτs hs1 hε hε1 hsmall hp A
  obtain ⟨c,hc,hd,hj,hi⟩:=hsol G hG B hB hBρ hb τ ε s hτ hs hτs hs1 hε hε1 hp
  exact hcancel G hG φ τ ε s hτ hs hτs hs1 hε hsmall c hc hd hj hi A
end SR.zai
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae WE
local instance Xtu:NormedAddCommGroup TF:=inferInstance
local instance Xtv:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xts: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xtt: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xtw (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xtx (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zld
    {ι:A.centers→ Type*} [∀ i,Fintype (ι i)]
    {n:A.centers→ ℕ} {nq:ℕ}
    (P: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression)
    (Q:A.centers→ Fin 3→ Fin nq→ Expression)
    (hQ: ∀ i k l,(Q i k l).zam univ)
    (hrepr:A.zow P Q)
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
    (φ:(i:A.centers)→ ι i→ JP.Base→ ℝ)
    (hφ: ∀ i j,ContDiff ℝ ∞ (φ i j))
    (K:(i:A.centers)→ ι i→ TopologicalSpace.Compacts JP.Base)
    (hK: ∀ i j,(zad (K i j):Set SM.Base) ⊆
      (zad (A.zan i):Set SM.Base))
    (hImm: ∀ i j p,p∈ (zad (K i j):Set SM.Base)→
      Function.Injective (fderiv ℝ (sC ∘ A.zab i F) p))
    (hgood: ∀ i j p,p∈ (zad (K i j):Set SM.Base)→
      zai.Good (RM.zak (sC ∘ A.zab i F) p)
        (zaz (zaB (φ i j)) p))
    (U:A.centers→ Set JP.Base) (hU: ∀ i,IsOpen (U i))
    (KU:A.centers→ TopologicalSpace.Compacts JP.Base)
    (hUK: ∀ i,U i ⊆ KU i) (hKU: ∀ i j,(K i j:Set JP.Base) ⊆ U i)
    : ∃ ρ:(i:A.centers)→ ι i→ ℝ,(∀ i j,0 < ρ i j)∧
      ∀ (R:A.centers→ ℕ→ ℝ),(∀ i m,0≤ R i m)→ ∀ q:ℕ,
      ∃ C D:(i:A.centers)→ ι i→ ℕ→ ℝ,
      (∀ i j m,0≤ C i j m)∧(∀ i j m,0≤ D i j m)∧
      ∀ (G:M→ Space) (_hG:ContMDiff pM sM ∞ G)
        (B:(i:A.centers)→ ι i→ ℝ),
        (∀ i j,0≤ B i j)→ (∀ i j,B i j < ρ i j)→
        (∀ i j,WE.WB univ 1 2 (B i j)
          ((sC ∘ A.zab i G) -
            (sC ∘ A.zab i F)))→
      ∀ (τ ε η:ℝ) (s:ℝ≥0),0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
        0≤ ε→ ε≤ 1→ 0≤ η→ η≤ 1→
        (∀ i,τ/s+ε/τ^zaK (Q i)≤ η)→
        (∀ i m l,l≤ m + 2→ WE.WB univ 1 l
          (R i m / (s:ℝ) ^ (l - 2)) (sC ∘ A.zab i G))→
      ∀ target: ∀ i j,zah (F:=zbg) (zad (K i j)),
      ∃ W:M→ RM.RVec 4,ContMDiff pM 𝓘(ℝ,RM.RVec 4) ∞ W∧
        (∀ m,A.WB τ m
          (∑ i:A.centers,∑ j,C i j m * zal (zad (K i j))
            s (zau.za0 (P:=Q i) q m) (target i j)) W)∧
        (∀ m,A.TW τ m
          (η ^ (q + 1) * ∑ i:A.centers,∑ j,D i j m *
            zal (zad (K i j)) s
              (zau.za0 (P:=Q i) q m) (target i j))
          (zbN G (sC.symm ∘ W) +
            A.zdP P ε G (sC.symm ∘ W) +
            A.zba (fun i x=> ∑ j,
              zav.displacement τ (zaB (φ i j)) (target i j) x))):=by
  classical
  have hlocal (i:A.centers) (j:ι i):=
    zai.ZV6 (Q i) (hQ i) (A.za3 i hF)
      (hφ i j) (zad (K i j))
      (by simpa only [A.zei] using hImm i j)
      (by simpa only [A.zei] using hgood i j)
      (hU i) (KU i) (hUK i) (by
        rintro x ⟨y,⟨z,hz,rfl⟩,rfl⟩
        simpa only [pI.symm_apply_apply] using hKU i j hz)
  choose ρ hρ hall using hlocal
  refine ⟨ρ,hρ,?_⟩
  intro R hR q
  choose Cv Ct hCv hCt solve using fun i j=>hall i j (R i) (hR i) q
  choose Dv hDv hv using fun m=>A.ztf (V:=RM.RVec 4) m
  choose Dt hDt ht using fun m=>A.zk3 m
  refine ⟨fun i j m=>Dv m * Cv i j m,fun i j m=>Dt m * Ct i j m,
    fun i j m=>mul_nonneg (hDv m) (hCv i j m),
    fun i j m=>mul_nonneg (hDt m) (hCt i j m),?_⟩
  intro G hG B hB hBρ hnear τ ε η s hτ hs hτs hs1 hε hε1 hη hη1 hsmall hprefix target
  choose X hX hsp hb hr using fun i j=>solve i j (A.zaj i G)
    (A.za3 i hG) (B i j) (hB i j) (hBρ i j)
    (by simpa only [A.zei] using hnear i j) τ ε s hτ hs hτs hs1 hε hε1 ((hsmall i).trans hη1)
    (by simpa only [A.zei] using hprefix i) (target i j)
  let Y:A.centers→ RM.RField 4:=fun i x=> ∑ j,X i j x
  have hY (i:A.centers):ContDiff ℝ ∞ (Y i):=
    ContDiff.sum (fun j _=>hX i j)
  have hYs (i:A.centers):tsupport (Y i) ⊆
      (zad (A.zan i):Set SM.Base):=by
    apply closure_minimal _ (zad (A.zan i)).isCompact.isClosed
    intro x hx
    by_contra hn
    apply hx
    apply Finset.sum_eq_zero
    intro j _
    exact image_eq_zero_of_notMem_tsupport (fun hxj=>hn (hK i j (hsp i j hxj)))
  let T:A.centers→ SM.Base→ Tensor:=fun i x=> ∑ j,
    zav.displacement τ (zaB (φ i j)) (target i j) x
  have hd (i:A.centers) (j:ι i):ContDiff ℝ ∞
      (zav.displacement τ (zaB (φ i j)) (target i j)):=
    contDiffOn_univ.mp (RM.zjq
      ((hφ i j).comp pI.symm.contDiff).contDiffOn
      (target i j).contDiff.contDiffOn τ)
  have hT (i:A.centers):ContDiff ℝ ∞ (T i):=ContDiff.sum (fun j _=>hd i j)
  let v:A.centers→ ℕ→ ℝ:=fun i m=> ∑ j,Cv i j m *
    zal (zad (K i j)) s
      (zau.za0 (P:=Q i) q m) (target i j)
  let t:A.centers→ ℕ→ ℝ:=fun i m=> ∑ j,Ct i j m *
    zal (zad (K i j)) s
      (zau.za0 (P:=Q i) q m) (target i j)
  have hvn (i:A.centers) (m:ℕ):0≤ v i m:=
    Finset.sum_nonneg (fun j _=>mul_nonneg (hCv i j m) (apply_nonneg _ _))
  have htn (i:A.centers) (m:ℕ):0≤ t i m:=
    Finset.sum_nonneg (fun j _=>mul_nonneg (hCt i j m) (apply_nonneg _ _))
  have hsize (i:A.centers) (m:ℕ):WE.WB univ τ m (v i m) (Y i):=
    WE.WB.finset_sum uniqueDiffOn_univ hτ.le Finset.univ _ _
      (fun j _=>(hX i j).contDiffOn) (fun j _=>hb i j m)
  have hlin (i:A.centers):
      zcU (Q i) ε (A.zaj i G) (Y i)=
        fun x=> ∑ j,zcU (Q i) ε (A.zaj i G) (X i j) x:=by
    exact ztK (Q i) ε (A.zaj i G)
        Finset.univ (X i) (hX i)
  have hres (i:A.centers) (m:ℕ):WE.WB univ τ m
      (η ^ (q + 1) * t i m)
      (zcU (Q i) ε (A.zaj i G) (Y i) + T i):=by
    have he:(zcU (Q i) ε (A.zaj i G) (Y i) + T i)=
        fun x=> ∑ j,(zcU (Q i) ε (A.zaj i G) (X i j) x +
            zav.displacement τ (zaB (φ i j)) (target i j) x):=by
      funext x
      rw [Pi.add_apply,hlin]
      exact Finset.sum_add_distrib.symm
    rw [he]
    have hsum:=WE.WB.finset_sum uniqueDiffOn_univ hτ.le Finset.univ
      (fun j=>η ^ (q + 1) * Ct i j m *
        zal (zad (K i j)) s
          (zau.za0 (P:=Q i) q m) (target i j))
      (fun j=>zcU (Q i) ε (A.zaj i G) (X i j) +
        zav.displacement τ (zaB (φ i j)) (target i j))
      (fun j _=>(ztJ isOpen_univ isOpen_univ (Q i) (hQ i)
        (A.za3 i hG) (fun _ _=>mem_univ _) (A.zan i)
        (subset_univ _) (hX i j) ((hsp i j).trans (hK i j)) ε).contDiffOn.add (hd i j).contDiffOn)
      (fun j _=>(hr i j m).mono_const (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
          (add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _)))
          (hsmall i) (q+1)) (hCt i j m)) (apply_nonneg _ _)))
    simpa only [t,Finset.mul_sum,mul_assoc,Pi.add_apply] using hsum
  refine ⟨A.zff Y,A.ztg Y hY,?_,?_⟩
  · intro m
    have hh:=hv m Y τ (∑ i,v i m) hτ (hτs.trans hs1)
      (Finset.sum_nonneg (fun i _=>hvn i m)) hY
      (fun i=>(hsize i m).mono_const
        (Finset.single_le_sum (fun k _=>hvn k m) (Finset.mem_univ i)))
    simpa only [v,Finset.mul_sum,mul_assoc] using hh
  · intro m
    have hηpow:0≤ η ^ (q + 1):=pow_nonneg hη _
    rw [hrepr G hG Y hY hYs ε,← A.zh9]
    have hh:=ht m (fun i=>zcU (Q i) ε (A.zaj i G) (Y i)+T i)
      τ (η^(q+1) * ∑ i,t i m) hτ (hτs.trans hs1)
      (mul_nonneg hηpow (Finset.sum_nonneg (fun i _=>htn i m)))
      (fun i=>(ztJ isOpen_univ isOpen_univ (Q i) (hQ i)
        (A.za3 i hG) (fun _ _=>mem_univ _) (A.zan i)
        (subset_univ _) (hY i) (hYs i) ε).add (hT i))
      (fun i=>(hres i m).mono_const (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun k _=>htn k m) (Finset.mem_univ i)) hηpow))
    have he:Dt m * (η^(q+1) * ∑ i,t i m)=
        η^(q+1) * ∑ i:A.centers,∑ j,(Dt m * Ct i j m) *
          zal (zad (K i j)) s
            (zau.za0 (P:=Q i) q m) (target i j):=by
      calc
        _=η^(q+1) * (Dt m * ∑ i,t i m):=by ring
        _=_:=by simp only [t,Finset.mul_sum,mul_assoc]
    rw [he] at hh
    exact hh
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae WE
local instance Xo7:NormedAddCommGroup TF:=inferInstance
local instance Xo8:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xo5: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xo6: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xo9 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xpa (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zk9
    {ι:A.centers→ Type*} [∀ i,Fintype (ι i)]
    {n:A.centers→ ℕ} {nq:ℕ}
    (Pol: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression)
    (Q:A.centers→ Fin 3→ Fin nq→ Expression)
    (hQ: ∀ i k l,(Q i k l).zam univ)
    (hrepr:A.zow Pol Q)
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
    (φ:(i:A.centers)→ ι i→ JP.Base→ ℝ)
    (hφ: ∀ i j,ContDiff ℝ ∞ (φ i j))
    (K:(i:A.centers)→ ι i→ TopologicalSpace.Compacts JP.Base)
    (hK: ∀ i j,(zad (K i j):Set SM.Base) ⊆
      (zad (A.zan i):Set SM.Base))
    (hImm: ∀ i j p,p∈ (zad (K i j):Set SM.Base)→
      Function.Injective (fderiv ℝ (sC ∘ A.zab i F) p))
    (hgood: ∀ i j p,p∈ (zad (K i j):Set SM.Base)→
      zai.Good (RM.zak (sC ∘ A.zab i F) p)
        (zaz (zaB (φ i j)) p))
    (U:A.centers→ Set JP.Base) (hU: ∀ i,IsOpen (U i))
    (KU:A.centers→ TopologicalSpace.Compacts JP.Base)
    (hUK: ∀ i,U i ⊆ KU i) (hKU: ∀ i j,(K i j:Set JP.Base) ⊆ U i)
    : ∃ ρ:ℝ,0 < ρ∧ ∀ (P:ℕ→ ℝ),(∀ m,0≤ P m)→ ∀ q:ℕ,
    ∃ C D:(i:A.centers)→ ι i→ ℕ→ ℝ,
      (∀ i j m,0≤ C i j m)∧(∀ i j m,0≤ D i j m)∧
      ∀ (G:M→ Space) (_hG:ContMDiff pM sM ∞ G) (B:ℝ),
        0≤ B→ B < ρ→ A.WB 1 2 B (G-F)→
      ∀ (τ ε η:ℝ) (s:ℝ≥0),0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
        0≤ ε→ ε≤ 1→ 0≤ η→ η≤ 1→
        (∀ i,τ/s+ε/τ^zaK (Q i)≤ η)→
        (∀ m,A.za1 2 m s (P m) G)→
      ∀ target: ∀ i j,zah (F:=zbg) (zad (K i j)),
      ∃ W:M→ RM.RVec 4,ContMDiff pM 𝓘(ℝ,RM.RVec 4) ∞ W∧
        (∀ m,A.WB τ m
          (∑ i:A.centers,∑ j,C i j m * zal (zad (K i j))
            s (zau.za0 (P:=Q i) q m) (target i j)) W)∧
        (∀ m,A.TW τ m
          (η^(q+1) * ∑ i:A.centers,∑ j,D i j m *
            zal (zad (K i j)) s
              (zau.za0 (P:=Q i) q m) (target i j))
          (zbN G (sC.symm ∘ W) +
            A.zdP Pol ε G (sC.symm ∘ W) +
            A.zba (fun i x=> ∑ j,
              zav.displacement τ (zaB (φ i j)) (target i j) x))):=by
  classical
  choose E hE he using fun (i:A.centers) m=>A.zpx (V:=Space) i 2 m
  choose E₀ hE₀ he₀ using fun i:A.centers=>A.ziW (V:=Space) i 2
  let L:ℝ:=‖sC.toContinuousLinearMap‖
  obtain ⟨r,hr,hall⟩:=A.Zld Pol Q hQ hrepr F hF φ hφ K hK
    hImm hgood U hU KU hUK hKU
  have hL₀ (i):0≤ L*E₀ i:=mul_nonneg (norm_nonneg _) (hE₀ i)
  obtain ⟨ρ,hρ,_,hρr⟩:=zgo
    (fun a:(i:A.centers) × ι i=>r a.1 a.2/(1+L*E₀ a.1))
    (fun a=>div_pos (hr a.1 a.2) (by linarith [hL₀ a.1]))
  refine ⟨ρ,hρ,?_⟩
  intro P hP q
  let R:=fun i m=>L*E i m*P m
  have hR (i m):0≤ R i m:=mul_nonneg (mul_nonneg (norm_nonneg _) (hE i m)) (hP m)
  obtain ⟨C,D,hC,hD,hsolve⟩:=hall R hR q
  refine ⟨C,D,hC,hD,?_⟩
  intro G hG B hB hBρ hb τ ε η s hτ hs hτs hs1 hε hε1 hη hη1 hsmall hp target
  have hbnd (i j):L*E₀ i*B < r i j:=by
    have hh:=(lt_div_iff₀ (show 0 < 1+L*E₀ i by linarith [hL₀ i])).mp
      (hBρ.trans_le (hρr ⟨i,j⟩))
    nlinarith
  apply hsolve G hG (fun i _=>L*E₀ i*B)
    (fun i _=>mul_nonneg (hL₀ i) hB) hbnd _ τ ε η s hτ hs hτs hs1 hε hε1 hη hη1 hsmall _ target
  · intro i _
    have hh:=(he₀ i (G-F) 1 B zero_lt_one le_rfl hB (hG.sub hF) hb).linear
      uniqueDiffOn_univ zero_le_one (A.zbl i (hG.sub hF)).contDiffOn
      sC.toContinuousLinearMap
    simp only [ContinuousLinearEquiv.coe_coe] at hh
    change WE.WB univ 1 2 _
      (sC ∘ A.zab i (G-F)) at hh
    have hsub:sC ∘ A.zab i (G-F)=
        (sC ∘ A.zab i G) -
          (sC ∘ A.zab i F):=by
      rw [A.zor]
      funext x
      exact map_sub sC _ _
    rw [hsub] at hh
    simpa only [L,mul_assoc] using hh
  · intro i m j hj
    have hh:=(he i m G s (P m) hs hs1 (hP m) hG (hp m) j (by omega)).linear
      uniqueDiffOn_univ zero_le_one (A.zbl i hG).contDiffOn
      sC.toContinuousLinearMap
    simpa only [R,L,mul_assoc,mul_div_assoc,ContinuousLinearEquiv.coe_coe] using hh
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae
local instance XxP:NormedAddCommGroup TF:=inferInstance
local instance XxQ:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XxN: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XxO: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XxR (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XxS (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
omit [Fintype ι] [DecidableEq ι] in
lemma ZzT {m:ℕ}
    (Q:A.centers→ Fin 3→ Fin m→ Expression)
    (hQ: ∀ i k l,(Q i k l).zam univ)
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F) (ε τ:ℝ)
    (φ:ι→ M→ ℝ) (Z:ι→ M→ Fin 4→ ℂ)
    (hφ: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (φ a))
    (hZ: ∀ a,ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z a))
    (S:ι→ Set M) (hS: ∀ a,IsClosed (S a)) (hSZ: ∀ a,tsupport (Z a) ⊆ S a)
    (k:A.centers) (l:RM.zb4 ι):
    tsupport (A.zt9 Q hQ F hF ε τ φ Z hφ hZ k l) ⊆
      (zad (A.zcT S hS k l):Set SM.Base):=by
  intro x hx
  let V:=zry (Q k) ε (A.zaj k F)
    (fun a=>A.zay k (φ a)) (fun a=>A.zay k (Z a)) τ 0 l
  have hw:x∈ tsupport (fun y=>(A.zaY k y)^2):=
    tsupport_smul_subset_left (fun y=>(A.zaY k y)^2) V hx
  have hw':x∈ tsupport (A.zaY k):=by
    have hs:tsupport (fun y=>(A.zaY k y)^2) ⊆ tsupport (A.zaY k):=by
      simpa only [pow_two] using
        (tsupport_mul_subset_left (f:=A.zaY k) (g:=A.zaY k))
    exact hs hw
  have hkx:=(A.zer k).tsupport_subset hw'
  have hv:x∈ tsupport V:=tsupport_smul_subset_right (fun y=>(A.zaY k y)^2) V hx
  have hqq:x∈ RM.zpi (fun a=>tsupport (A.zab k (Z a))) l:=by
    have hadd:=tsupport_add
      (RM.zeD τ (fun a=>A.zab k (φ a))
        (fun a=>A.zab k (Z a)) l)
      (zoQ (Q k) ε (A.zaj k F)
        (fun a=>A.zay k (φ a)) (fun a=>A.zay k (Z a)) τ 0 l) hv
    rcases hadd with hm | hp
    · exact RM.zF3 τ _ _ (fun _=>Subset.rfl) l hm
    · have hc:=zs8
        (zA8 (Q k) ε (A.zaj k F)
          (fun a=>A.zay k (φ a)) (fun a=>A.zay k (Z a)) τ 0 l)
        pI.symm pI.symm.continuous hp
      have hh:=ZdE (Q k) ε (A.zaj k F)
        (fun a=>A.zay k (φ a)) (fun a=>A.zay k (Z a)) τ 0
        (fun a=>isClosed_tsupport (A.zay k (Z a))) (fun _=>Subset.rfl) l hc
      have hread (a) (ha:pI.symm x∈ tsupport (A.zay k (Z a))):
          x∈ tsupport (A.zab k (Z a)):=by
        have he:A.zab k (Z a) ∘ pI=A.zay k (Z a):=by
          funext y
          simp only [zab,Function.comp_apply,pI.symm_apply_apply]
        rw [← he] at ha
        have hv:=zs8 (A.zab k (Z a)) pI
          pI.continuous ha
        simpa only [Set.mem_preimage,pI.apply_symm_apply] using hv
      rcases l with a | ⟨a,b,c⟩
      · exact hread a hh
      · exact ⟨hread a hh.1,hread b hh.2⟩
  have hpx:(chart (k:M)).symm (pI.symm x)∈ zr6 S l:=by
    rcases l with a | ⟨a,b,c⟩
    · exact hSZ a (A.zvq k (Z a) hkx hqq)
    · exact ⟨hSZ a (A.zvq k (Z a) hkx hqq.1),
        hSZ b (A.zvq k (Z b) hkx hqq.2)⟩
  obtain ⟨y,⟨p,hp,rfl⟩,rfl⟩:=hkx
  have hpS:p∈ zr6 S l:=by
    simpa only [pI.symm_apply_apply,
      (chart (k:M)).left_inv (A.weight_support k hp)] using hpx
  exact ⟨chart (k:M) p,⟨p,⟨hp,hpS⟩,rfl⟩,rfl⟩
public def ZzQ {m:ℕ}
    (Q:A.centers→ Fin 3→ Fin m→ Expression)
    (hQ: ∀ i k l,(Q i k l).zam univ)
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F) (ε τ:ℝ)
    (φ:ι→ M→ ℝ) (Z:ι→ M→ Fin 4→ ℂ)
    (hφ: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (φ a))
    (hZ: ∀ a,ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z a))
    (S:ι→ Set M) (hS: ∀ a,IsClosed (S a)) (hSZ: ∀ a,tsupport (Z a) ⊆ S a)
    (k:A.centers) (l:RM.zb4 ι):
    zah (F:=zbg) (zad (A.zcT S hS k l)):=
  ContDiffMapSupportedIn.of_support_subset
    (A.zt9 Q hQ F hF ε τ φ Z hφ hZ k l).contDiff
    (subset_closure.trans
      (A.ZzT Q hQ F hF ε τ φ Z hφ hZ S hS hSZ k l))
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae
local instance Xvk:NormedAddCommGroup TF:=inferInstance
local instance Xvl:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xvi: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xvj: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xvm (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xvn (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZI1 {ι:Type*} [Fintype ι]
    (φ:ι→ M→ ℝ) (hφ: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (φ a)) (m:ℕ):
    ∃ P:ℝ,0≤ P∧ ∀ k a (s:ℝ),0≤ s→ s≤ 1→ ∀ v:Fin 2,
      WE.WB univ s m P
        (fun x=>fderiv ℝ (A.zay k (φ a)) x (cvV v)):=by
  classical
  choose C hC hc using fun (k:A.centers) (a:ι)=>zoH
    (A.zcx k (hφ a))
    (zjW (k:M) (A.outer_support k) (φ a)) (m+1)
  let P:= ∑ k:A.centers,∑ a:ι,C k a
  have hP:0≤ P:=Finset.sum_nonneg (fun k _=>Finset.sum_nonneg (fun a _=>hC k a))
  refine ⟨P,hP,?_⟩
  intro k a s hs hs1 v
  have hd:=(hc k a).directional isOpen_univ (by norm_num:(0:ℝ)<1)
    (A.zcx k (hφ a)).contDiffOn (cvV v)
  have hv:‖cvV v‖ =1:=by simp only [cvV,Pi.norm_single,norm_one]
  have hd':=hd.mono_const (show ‖cvV v‖*(C k a/1)≤ C k a by rw [hv]; simp)
  apply (hd'.zdg hs hs1).mono_const
  exact (Finset.single_le_sum (fun b _=>hC k b) (Finset.mem_univ a)).trans
    (Finset.single_le_sum (fun j _=>Finset.sum_nonneg (fun b _=>hC j b)) (Finset.mem_univ k))
end SmoothingAtlas
end SR.FS
end
section
open scoped ContDiff BigOperators
namespace SR.JP.Perturbation
open WE zbi zeU
lemma ZML {n:ℕ} {U:Set Base} {O Q:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (P:Fin n→ Expression) (hP: ∀ l,(P l).zam O)
    (m:ℕ) (B F:ℝ) (hB:1≤ B) (hF:0≤ F):
    ∃ E:ℝ,0≤ E∧ ∀ (G:Base→ Space) (φ ψ:Base→ ℝ)
      (H K:Base→ Fin 4→ ℂ) (s τ ε C D:ℝ),
      0 < τ→ 0 < s→ τ≤ s→ s≤ 1→ 0≤ ε→ ε≤ 1→ 0 < C→ 0 < D→
      ContDiff ℝ ∞ G→ ContDiff ℝ ∞ φ→ ContDiff ℝ ∞ ψ→
      ContDiff ℝ ∞ H→ ContDiff ℝ ∞ K→
      Set.MapsTo (lowJet G) U Q→ WB U s (m + order P) B (lowJet G)→
      WB U s (m + order P) C H→ WB U s (m + order P) D K→
      (∀ v,WB U s (m + order P) F (fun p=>fderiv ℝ φ p (cvV v)))→
      (∀ v,WB U s (m + order P) F (fun p=>fderiv ℝ ψ p (cvV v)))→
      ∀ t∈ Set.Icc (0:ℝ) 1,
        WB U s m (E * ε * C * D / τ ^ loss P)
          (zgQ P ε G φ ψ H K τ t):=by
  obtain ⟨E,hE,he⟩:=zC2 hU hO hQ hQO P hP m B F hB hF
  refine ⟨E / 4,div_nonneg hE (by norm_num),?_⟩
  intro G φ ψ H K s τ ε C D hτ hs hτs hs1 hε hε1 hC hD hG hφ hψ hH hK hGQ hGb hHb hKb hφb hψb t ht
  have hpb: ∀ j v,WB U s (m + order P) F
      (fun p=>fderiv ℝ (zgs φ ψ j) p (cvV v)):=by
    intro j v
    fin_cases j
    · exact hφb v
    · exact hψb v
    · change WB U s (m + order P) F
        (fun p=>fderiv ℝ (fun _:Base=>(0:ℝ)) p (cvV v))
      simpa only [fderiv_fun_const,Pi.zero_apply,zero_apply] using
        (zdF U s (m + order P)).mono_const hF
  have hhb: ∀ j,WB U s (m + order P) (![C,D,1] j) (zg5 H K j):=by
    intro j
    fin_cases j
    · exact hHb
    · exact hKb
    · exact (zdF U s (m + order P)).mono_const zero_le_one
  have hh:=he G (zgs φ ψ) (zg5 H K) s τ ε ![C,D,1]
    hτ hs hτs hs1 hε hε1 (fun j=>by fin_cases j; exact hC; exact hD; norm_num)
    hG (zqx hφ hψ) (zqw hH hK) hGQ hGb hhb hpb t ht 1
  have hsm:ContDiffOn ℝ ∞ (fun p=>conjugated P ε G
      (zgs φ ψ) (zg5 H K) τ 1 (p,t)) U:=
    ContDiffOn.sum fun l _=>
      (zrB (hP l) hG (zqx hφ hψ)
        (zqw hH hK) hO (fun _ hp=>hQO (hGQ hp)) τ 1 t).const_smul _
  have hf:=hh.const_smul hU.uniqueDiffOn hsm (1 / 4:ℝ)
  convert hf using 1
  · simp only [Matrix.cons_val_zero,Matrix.cons_val_one,show (1:Fin 3)≤ 1 by decide,
      show ¬ (2:Fin 3)≤ 1 by decide,↓reduceIte,abs_of_pos (by norm_num:(0:ℝ) < 1 / 4)]
    ring
  · funext p
    simp only [zgQ,Complex.real_smul,Complex.ofReal_div,
      Complex.ofReal_one,Complex.ofReal_ofNat]
    ring
end SR.JP.Perturbation
end
section
open scoped ContDiff BigOperators
namespace SR.JP.Perturbation
open WE
lemma ZMw {n:ℕ} {ι:Type*}
    {U:Set Base} {O Q:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (P:Fin n→ Expression) (hP: ∀ l,(P l).zam O)
    (m:ℕ) (B F:ℝ) (hB:1≤ B) (hF:0≤ F):
    ∃ E:ℝ,0≤ E∧ ∀ (G:Base→ Space) (φ:ι→ Base→ ℝ)
      (H:ι→ Base→ Fin 4→ ℂ) (s τ ε C:ℝ),
      0 < τ→ 0 < s→ τ≤ s→ s≤ 1→ 0≤ ε→ ε≤ 1→ 0 < C→
      ContDiff ℝ ∞ G→ (∀ i,ContDiff ℝ ∞ (φ i))→ (∀ i,ContDiff ℝ ∞ (H i))→
      Set.MapsTo (lowJet G) U Q→ WB U s (m + order P) B (lowJet G)→
      (∀ i,WB U s (m + order P) C (H i))→
      (∀ i v,WB U s (m + order P) F
        (fun p=>fderiv ℝ (φ i) p (cvV v)))→
      ∀ (l:RM.zb4 ι),∀ t∈ Set.Icc (0:ℝ) 1,
        WB U s m (E * ε * C ^ 2 / τ ^ loss P)
          (zmc P ε G φ H τ t l):=by
  obtain ⟨E,hE,he⟩:=ZML hU hO hQ hQO P hP m B F hB hF
  refine ⟨E,hE,?_⟩
  intro G φ H s τ ε C hτ hs hτs hs1 hε hε1 hC hG hφ hH hGQ hGb hHb hφb l t ht
  have hneg (i:ι) (v:Fin 2):WB U s (m + order P) F
      (fun p=>fderiv ℝ (fun x=> -φ i x) p (cvV v)):=by
    have hh:=(hφb i v).neg hU.uniqueDiffOn
      (((hφ i).fderiv_right (m:= ∞) (by simp)).clm_apply contDiff_const).contDiffOn
    simpa only [fderiv_fun_neg,neg_apply] using hh
  rcases l with i | ⟨i,j,b⟩
  · simpa only [zmc,pow_two,mul_assoc] using
      he G (φ i) (φ i) (H i) (H i) s τ ε C C hτ hs hτs hs1 hε hε1 hC hC
        hG (hφ i) (hφ i) (hH i) (hH i) hGQ hGb (hHb i) (hHb i) (hφb i) (hφb i) t ht
  · cases b
    · simpa only [zmc,Bool.false_eq_true,↓reduceIte,pow_two,mul_assoc] using
        he G (φ i) (φ j) (H i) (H j) s τ ε C C hτ hs hτs hs1 hε hε1 hC hC
          hG (hφ i) (hφ j) (hH i) (hH j) hGQ hGb (hHb i) (hHb j) (hφb i) (hφb j) t ht
    · simpa only [zmc,↓reduceIte,pow_two,mul_assoc] using
        he G (φ i) (fun x=> -φ j x) (H i) (zfa (H j)) s τ ε C C hτ hs hτs hs1 hε hε1 hC hC
          hG (hφ i) (hφ j).neg (hH i) (zsZ (hH j)) hGQ hGb (hHb i)
          (zQy hU.uniqueDiffOn hs hC.le (hH j) (hHb j)) (hφb i) (hneg j) t ht
end SR.JP.Perturbation
end
section
open scoped ContDiff BigOperators
namespace SR.JP.Perturbation
open WE
lemma ZMy {n:ℕ} {ι:Type*}
    {U:Set Base} {O Q:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k l,(P k l).zam O)
    (m:ℕ) (B F:ℝ) (hB:1≤ B) (hF:0≤ F):
    ∃ E:ℝ,0≤ E∧ ∀ (G:Base→ Space) (φ:ι→ Base→ ℝ)
      (H:ι→ Base→ Fin 4→ ℂ) (s τ ε C:ℝ),
      0 < τ→ 0 < s→ τ≤ s→ s≤ 1→ 0≤ ε→ ε≤ 1→ 0 < C→
      ContDiff ℝ ∞ G→ (∀ i,ContDiff ℝ ∞ (φ i))→ (∀ i,ContDiff ℝ ∞ (H i))→
      Set.MapsTo (lowJet G) U Q→ WB U s (m + zat P) B (lowJet G)→
      (∀ i,WB U s (m + zat P) C (H i))→
      (∀ i v,WB U s (m + zat P) F
        (fun p=>fderiv ℝ (φ i) p (cvV v)))→
      ∀ (l:RM.zb4 ι),∀ t∈ Set.Icc (0:ℝ) 1,
        WB U s m (E * ε * C ^ 2 / τ ^ zaK P)
          (zA8 P ε G φ H τ t l):=by
  have hex (k:Fin 3):=ZMw (ι:=ι)
    hU hO hQ hQO (P k) (hP k) m B F hB hF
  choose E hE he using hex
  let E₀:= ∑ k,E k
  have hE₀:0≤ E₀:=Finset.sum_nonneg (fun k _=>hE k)
  refine ⟨E₀,hE₀,?_⟩
  intro G φ H s τ ε C hτ hs hτs hs1 hε hε1 hC hG hφ hH hGQ hGb hHb hφb l t ht
  apply WB.pi hU.uniqueDiffOn hs (by positivity)
  · intro k
    exact zF7 hO (hP k) hG hφ hH
      (fun _ hp=>hQO (hGQ hp)) ε τ t l
  · intro k
    have hord:order (P k)≤ zat P:=
      Finset.le_sup (f:=fun j=>order (P j)) (Finset.mem_univ k)
    have hloss:loss (P k)≤ zaK P:=
      Finset.le_sup (f:=fun j=>loss (P j)) (Finset.mem_univ k)
    have hb:=he k G φ H s τ ε C hτ hs hτs hs1 hε hε1 hC hG hφ hH hGQ
      (hGb.zaH (Nat.add_le_add_left hord m))
      (fun i=>(hHb i).zaH (Nat.add_le_add_left hord m))
      (fun i v=>(hφb i v).zaH (Nat.add_le_add_left hord m)) l t ht
    apply hb.mono_const
    calc
      _≤ E k * ε * C ^ 2 / τ ^ zaK P:=
        div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (hE k) hε) (sq_nonneg C)) (pow_pos hτ _)
          (pow_le_pow_of_le_one hτ.le (hτs.trans hs1) hloss)
      _≤ _:=by
        apply div_le_div_of_nonneg_right _ (pow_nonneg hτ.le _)
        gcongr
        exact Finset.single_le_sum (fun j _=>hE j) (Finset.mem_univ k)
end SR.JP.Perturbation
end
section
open scoped ContDiff
namespace SR.JP.Perturbation
open WE
lemma ZMX {δ τ s ε E A:ℝ} {r p:ℕ}
    (hδ:0 < δ) (hτ:0 < τ) (hs:0 < s) (hτ1:τ≤ 1)
    (hε:0≤ ε) (hE:0≤ E) (hA:0≤ A) (hp:r≤ p):
    E * ε * (A * (δ * τ)) ^ 2 / τ ^ r≤
      δ ^ 2 * (τ / s + ε / τ ^ p) * E * A ^ 2:=by
  have hh:=zMM hδ hτ hs hτ1 hε hE hA hA hp
  calc
    _=δ ^ 2 * (δ⁻¹ ^ 2 * (E * ε * (A * (δ * τ)) * (A * (δ * τ)) / τ ^ r)):=by
      field_simp [hδ.ne']
    _≤ δ ^ 2 * ((τ / s + ε / τ ^ p) * E * A * A):=
      mul_le_mul_of_nonneg_left hh (sq_nonneg δ)
    _=_:=by ring
lemma ZQk {n:ℕ} {ι:Type*}
    {U:Set Base} {O Q:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k l,(P k l).zam O)
    (m:ℕ) (B F:ℝ) (hB:1≤ B) (hF:0≤ F):
    ∃ E:ℝ,0≤ E∧ ∀ (G:Base→ Space) (φ:ι→ Base→ ℝ)
      (H:ι→ Base→ Fin 4→ ℂ) (s δ τ ε A:ℝ) (p:ℕ),
      0 < δ→ 0 < τ→ 0 < s→ τ≤ s→ s≤ 1→ 0≤ ε→ ε≤ 1→ 0 < A→
      zaK P≤ p→ ContDiff ℝ ∞ G→ (∀ i,ContDiff ℝ ∞ (φ i))→
      (∀ i,ContDiff ℝ ∞ (H i))→ Set.MapsTo (lowJet G) U Q→
      WB U s (m + zat P) B (lowJet G)→
      (∀ i,WB U s (m + zat P) (A * (δ * τ)) (H i))→
      (∀ i v,WB U s (m + zat P) F
        (fun x=>fderiv ℝ (φ i) x (cvV v)))→
      ∀ (l:RM.zb4 ι),∀ t∈ Set.Icc (0:ℝ) 1,
        WB U s m (δ ^ 2 * (τ / s + ε / τ ^ p) * E * A ^ 2)
          (zA8 P ε G φ H τ t l):=by
  obtain ⟨E,hE,he⟩:=ZMy (ι:=ι) hU hO hQ hQO P hP m B F hB hF
  refine ⟨E,hE,?_⟩
  intro G φ H s δ τ ε A p hδ hτ hs hτs hs1 hε hε1 hA hp hG hφ hH hGQ hGb hHb hφb l t ht
  exact (he G φ H s τ ε (A * (δ * τ)) hτ hs hτs hs1 hε hε1 (by positivity)
    hG hφ hH hGQ hGb hHb hφb l t ht).mono_const
      (ZMX hδ hτ hs (hτs.trans hs1) hε hE hA.le hp)
end SR.JP.Perturbation
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae
local instance XxW:NormedAddCommGroup TF:=inferInstance
local instance XxX:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XxU: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XxV: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XxY (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XxZ (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
omit [Fintype ι] [DecidableEq ι] in
lemma ZzR {n:ℕ}
    (Q:A.centers→ Fin 3→ Fin n→ Expression)
    (hQ: ∀ i k l,(Q i k l).zam univ) (k:A.centers)
    {U:Set Base} (hU:IsOpen U) (hKU:(A.zan k:Set Base) ⊆ U)
    {K:Set LowJet} (hK:IsCompact K) (m:ℕ)
    (B F₀ A₀ P₀:ℝ) (hB:1≤ B) (hF₀:0≤ F₀) (hA₀:0 < A₀) (hP₀:0≤ P₀):
    ∃ E:ℝ,0≤ E∧ ∀ (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
      (φ:ι→ M→ ℝ) (Z:ι→ M→ Fin 4→ ℂ)
      (hφ: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (φ a))
      (hZ: ∀ a,ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z a))
      (s δ τ ε:ℝ),0 < δ→ 0 < τ→ 0 < s→ τ≤ s→ s≤ 1→
      0≤ ε→ ε≤ 1→ τ/s+ε/τ^zaK (Q k)≤ 1→
      MapsTo (lowJet (A.zaj k F)) U K→
      WE.WB U s (m+zat (Q k)) B (lowJet (A.zaj k F))→
      (∀ a,WE.WB univ s (m+zat (Q k)+1)
        (A₀*(δ*τ)) (A.zay k (Z a)))→
      (∀ a v,WE.WB U s (m+zat (Q k)) F₀
        (fun x=>fderiv ℝ (A.zay k (φ a)) x (cvV v)))→
      (∀ a v,‖v‖ ≤ 1→ WE.WB univ s m P₀
        (SM.zaa v (A.zab k (φ a))))→
      ∀ l:RM.zb4 ι,WE.WB univ s m (E*δ^2)
        (A.zt9 Q hQ F hF ε τ φ Z hφ hZ k l):=by
  obtain ⟨M,hM,hm⟩:=A.zLs (ι:=ι) k m A₀ P₀
  obtain ⟨D,hD,hd⟩:=A.zAU k m
  obtain ⟨E,hE,he⟩:=ZQk (ι:=ι)
    hU isOpen_univ hK (subset_univ _) (Q k) (hQ k) m B F₀ hB hF₀
  let C:=2^m*D*(E*A₀^2)
  have hC:0≤ C:=by dsimp [C]; positivity
  refine ⟨M+C,add_nonneg hM hC,?_⟩
  intro F hF φ Z hφ hZ s δ τ ε hδ hτ hs hτs hs1 hε hε1 hsmall hjet hb hZb hφb hφm l
  have hpoly:=he (A.zaj k F) (fun a=>A.zay k (φ a))
    (fun a=>A.zay k (Z a)) s δ τ ε A₀ (zaK (Q k))
    hδ hτ hs hτs hs1 hε hε1 hA₀ le_rfl (A.za3 k hF)
    (fun a=>A.zcx k (hφ a)) (fun a=>A.zcx k (hZ a))
    hjet hb (fun a=>((hZb a).zaH (by omega)).zcr hU) hφb l 0 (by simp)
  have hpoly':=hpoly.mono_const
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsmall (sq_nonneg δ)) hE) (sq_nonneg A₀))
  simp only [mul_one] at hpoly'
  have hsm:ContDiff ℝ ∞ (zA8 (Q k) ε (A.zaj k F)
      (fun a=>A.zay k (φ a)) (fun a=>A.zay k (Z a)) τ 0 l):=by
    apply contDiff_pi.mpr
    intro j
    exact contDiffOn_univ.mp (zF7 isOpen_univ (hQ k j)
      (A.za3 k hF) (fun a=>A.zcx k (hφ a))
      (fun a=>A.zcx k (hZ a)) (fun _ _=>mem_univ _) ε τ 0 l)
  let V:=pI.symm ⁻¹' U
  have hV:IsOpen V:=hU.preimage pI.symm.continuous
  have hpc:=zyh pI.symm hU hsm hpoly'
  have hcs:ContDiff ℝ ∞ (zoQ (Q k) ε (A.zaj k F)
      (fun a=>A.zay k (φ a)) (fun a=>A.zay k (Z a)) τ 0 l):=
    hsm.comp pI.symm.contDiff
  let T:=fun x=>(A.zaY k x)^2 •
    zoQ (Q k) ε (A.zaj k F)
      (fun a=>A.zay k (φ a)) (fun a=>A.zay k (Z a)) τ 0 l x
  have hT:ContDiff ℝ ∞ T:=((A.zjy k).pow 2).smul hcs
  have hprod:=((hd s hs hs1).zcr hV).smul_real hV.uniqueDiffOn hs.le hD
    (by positivity:0≤ δ^2*E*A₀^2) ((A.zjy k).pow 2).contDiffOn hcs.contDiffOn hpc
  have hsp:tsupport T ⊆ V:=by
    intro x hx
    have hw:=tsupport_smul_subset_left (fun x=>(A.zaY k x)^2) _ hx
    have hw':x∈ tsupport (A.zaY k):=by
      apply (show tsupport (fun x=>(A.zaY k x)^2) ⊆ tsupport (A.zaY k) from ?_) hw
      simpa only [pow_two] using (tsupport_mul_subset_left (f:=A.zaY k) (g:=A.zaY k))
    obtain ⟨y,hy,heq⟩:=(A.zer k).tsupport_subset hw'
    change pI.symm x∈ U
    rw [← heq,pI.symm_apply_apply]
    exact hKU hy
  have hpg:WE.WB univ s m (C*δ^2) T:=by
    have hh:=hprod.zeO hV hsp (by positivity)
    convert hh using 1
    dsimp [C]
    ring
  have hmetric:=hm τ s δ φ Z hφ hZ hτ hs hτs hs1 hδ.le hA₀.le hP₀
    (fun a=>zeF pI.symm
      (A.zcx k (hZ a)) ((hZb a).zaH (by omega))) hφm l
  have hms:=(A.zn0 τ φ Z hφ hZ k l).contDiff
  have hadd:=hmetric.add uniqueDiffOn_univ hs.le hms.contDiffOn hT.contDiffOn hpg
  have heq:A.zt9 Q hQ F hF ε τ φ Z hφ hZ k l=
      (fun x=>A.zn0 τ φ Z hφ hZ k l x+T x):=by
    funext x
    exact smul_add ((A.zaY k x)^2)
      (RM.zeD τ (fun a=>A.zab k (φ a))
        (fun a=>A.zab k (Z a)) l x)
      (zoQ (Q k) ε (A.zaj k F)
        (fun a=>A.zay k (φ a)) (fun a=>A.zay k (Z a)) τ 0 l x)
  rw [heq]
  convert hadd using 1
  ring
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology NNReal BigOperators
namespace SR.FS
open JP JP.Perturbation zae
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zlh {n:ℕ} {ι:Type*} [Fintype ι] [DecidableEq ι]
    (Q:A.centers→ Fin 3→ Fin n→ Expression)
    (hQ: ∀ i k l,(Q i k l).zam univ)
    (φ:ι→ M→ ℝ) (hφ: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (φ a))
    (U:A.centers→ Set JP.Base) (hU: ∀ i,IsOpen (U i))
    (KU:A.centers→ TopologicalSpace.Compacts JP.Base) (hUK: ∀ i,U i ⊆ KU i)
    (hweight: ∀ i,(A.zan i:Set JP.Base) ⊆ U i)
    (R a:ℕ→ ℝ) (hR: ∀ m,0≤ R m) (ha: ∀ m,0≤ a m):
    ∃ E:A.centers→ ℕ→ ℝ,(∀ i m,0≤ E i m)∧
      ∀ (G:M→ Space) (hG:ContMDiff pM sM ∞ G)
        (Z:ι→ M→ Fin 4→ ℂ) (hZ: ∀ b,ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z b))
        (s:ℝ≥0) (δ τ ε:ℝ),0 < δ→ 0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      0≤ ε→ ε≤ 1→ (∀ i,τ/s+ε/τ^zaK (Q i)≤ 1)→
      (∀ m,A.za1 2 m s (R m) G)→
      (∀ i b m,WE.WB univ s m (a m*(δ*τ)) (A.zab i (Z b)))→
      ∀ i m l,WE.WB univ s m (E i m*δ^2)
        (A.zt9 Q hQ G hG ε τ φ Z hφ hZ i l):=by
  classical
  obtain ⟨K,B,hK,hB,hjet⟩:=A.zCz U hU KU hUK R hR
  choose Fp hFp hfp using fun m=>A.ZI1 φ hφ m
  choose Mp hMp hmp using fun m=>A.Zcz φ hφ m
  let Ap:=fun i m=>1+a (m+zat (Q i)+1)
  have hAp (i m):0 < Ap i m:=by dsimp [Ap]; linarith [ha (m+zat (Q i)+1)]
  choose E hE he using fun i m=>A.ZzR Q hQ i
    (hU i) (hweight i) (hK i) m (B i (m+zat (Q i)))
    (Fp (m+zat (Q i))) (Ap i m) (Mp m)
    (hB i _) (hFp _) (hAp i m) (hMp m)
  refine ⟨E,hE,?_⟩
  intro G hG Z hZ s δ τ ε hδ hτ hs hτs hs1 hε hε1 hsmall hr hz i m l
  obtain ⟨hmap,hbound⟩:=hjet G hG s hs hs1 hr
  apply he i m G hG φ Z hφ hZ s δ τ ε hδ hτ hs hτs hs1 hε hε1 (hsmall i)
    (hmap i) (hbound i _) _ _ _ l
  · intro b
    have hh:=zeF pI
      (A.zbl i (hZ b)) (hz i b (m+zat (Q i)+1))
    have heq:A.zab i (Z b) ∘ pI=A.zay i (Z b):=by
      funext x
      simp only [zab,Function.comp_apply,pI.symm_apply_apply]
    rw [heq] at hh
    apply hh.mono_const
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (mul_nonneg hδ.le hτ.le)
  · intro b v
    exact (hfp (m+zat (Q i)) i b s s.coe_nonneg hs1 v).zcr (hU i)
  · intro b v hv
    exact hmp m i b s s.coe_nonneg hs1 v hv
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae WE
local instance Xpl:NormedAddCommGroup TF:=inferInstance
local instance Xpm:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xpj: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xpk: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xpn (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xpo (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M) {ι:Type*} [Fintype ι] [DecidableEq ι]
lemma ZBH
    {n:A.centers→ ℕ} {nq:ℕ}
    (Pol: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression)
    (Q:A.centers→ Fin 3→ Fin nq→ Expression)
    (hQ: ∀ i k l,(Q i k l).zam univ)
    (hquad:A.zk6 Pol Q)
    (hlin:A.zow Pol Q)
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
    (φ:ι→ M→ ℝ) (hφ: ∀ i,ContMDiff pM 𝓘(ℝ) ∞ (φ i))
    (S:ι→ Set M) (hS: ∀ i,IsClosed (S i))
    (hImm: ∀ k l x,x∈ (zad (A.zcT S hS k l):Set SM.Base)→
      Function.Injective (fderiv ℝ (sC ∘ A.zab k F) x))
    (hgood: ∀ k l x,x∈ (zad (A.zcT S hS k l):Set SM.Base)→
      zai.Good (RM.zak (sC ∘ A.zab k F) x)
        (zaz (zaB (A.zc8 φ k l)) x))
    (U:A.centers→ Set JP.Base) (hU: ∀ i,IsOpen (U i))
    (KU:A.centers→ TopologicalSpace.Compacts JP.Base)
    (hUK: ∀ i,U i ⊆ KU i)
    (hweight: ∀ i,(A.zan i:Set JP.Base) ⊆ U i)
    : ∃ ρ:ℝ,0 < ρ∧ ∀ (P a:ℕ→ ℝ),
      (∀ m,0≤ P m)→ (∀ m,0≤ a m)→ ∀ q:ℕ,
    ∃ Cv Ct:ℕ→ ℝ,(∀ m,0≤ Cv m)∧(∀ m,0≤ Ct m)∧
      ∀ (G:M→ Space),ContMDiff pM sM ∞ G→ ∀ B:ℝ,
        0≤ B→ B < ρ→ A.WB 1 2 B (G-F)→
      ∀ (τ δ ε η:ℝ) (s:ℝ≥0),0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ 0 < δ→
        0≤ ε→ ε≤ 1→ 0≤ η→ η≤ 1→ (∀ i,τ/s+ε/τ^zaK (Q i)≤ η)→
        (∀ m,A.za1 2 m s (P m) G)→
      ∀ (Z:ι→ M→ Fin 4→ ℂ) (_hZ: ∀ i,ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z i)),
        (∀ i,tsupport (Z i) ⊆ S i)→
        (∀ k i m,WE.WB univ s (m+1) (a m*(δ*τ)) (A.zab k (Z i)))→
      ∃ W:M→ RM.RVec 4,ContMDiff pM 𝓘(ℝ,RM.RVec 4) ∞ W∧
        (∀ m,A.WB τ m (δ^2*Cv m) W)∧
        (∀ m,A.TW τ m (δ^2*η^(q+1)*Ct m)
          (zbN G (sC.symm ∘ W) +
            A.zdP Pol ε G (sC.symm ∘ W) +
            (zaA (sC.symm ∘ ∑ b,zdh τ (φ b) (Z b))+
              A.zdq Pol ε G
                (sC.symm ∘ ∑ b,zdh τ (φ b) (Z b)) -
              A.zr5 Q G ε τ φ Z))):=by
  classical
  obtain ⟨ρ,hρ,hall⟩:=A.Zk9 Pol Q hQ hlin F hF
    (A.zc8 φ) (A.zLr φ hφ)
    (A.zcT S hS)
    (fun k l=>Set.image_mono (A.zph S hS k l))
    hImm hgood U hU KU hUK
    (fun k l=>(A.zph S hS k l).trans (hweight k))
  refine ⟨ρ,hρ,?_⟩
  intro P a hP ha q
  obtain ⟨T,hT,ht⟩:=A.Zlh Q hQ φ hφ U hU KU hUK hweight P a hP ha
  obtain ⟨C,D,hC,hD,hcancel⟩:=hall P hP q
  let N:=fun k=>zau.za0 (P:=Q k) q
  let Cv:=fun m=> ∑ k:A.centers,∑ l,C k l m*T k (N k m)
  let Ct:=fun m=> ∑ k:A.centers,∑ l,D k l m*T k (N k m)
  have hCv (m):0≤ Cv m:=Finset.sum_nonneg fun k _=>
    Finset.sum_nonneg fun l _=>mul_nonneg (hC k l m) (hT k (N k m))
  have hCt (m):0≤ Ct m:=Finset.sum_nonneg fun k _=>
    Finset.sum_nonneg fun l _=>mul_nonneg (hD k l m) (hT k (N k m))
  refine ⟨Cv,Ct,hCv,hCt,?_⟩
  intro G hG B hB hBρ hb τ δ ε η s hτ hs hτs hs1 hδ hε hε1 hη hη1 hsmall hp Z hZ hSZ hz
  let target:=A.ZzQ Q hQ G hG ε τ φ Z hφ hZ S hS hSZ
  have htarget (k l m):zal
      (zad (A.zcT S hS k l)) s m (target k l)≤ T k m*δ^2:=by
    apply zdL hs (mul_nonneg (hT k m) (sq_nonneg δ))
    exact ht G hG Z hZ s δ τ ε hδ hτ hs hτs hs1 hε hε1
      (fun i=>(hsmall i).trans hη1) hp (fun i b m=>(hz i b m).zaH (Nat.le_succ m)) k m l
  obtain ⟨W,hW,hsize,hres⟩:=hcancel G hG B hB hBρ hb τ ε η s hτ hs hτs hs1 hε hε1 hη hη1 hsmall hp target
  have hsum (E:(k:A.centers)→ RM.zb4 ι→ ℝ)
      (hE: ∀ k l,0≤ E k l) (m:ℕ):
      (∑ k:A.centers,∑ l,E k l*zal
        (zad (A.zcT S hS k l)) s (N k m) (target k l))≤
      δ^2*∑ k:A.centers,∑ l,E k l*T k (N k m):=by
    calc
      _≤ ∑ k:A.centers,∑ l,E k l*(T k (N k m)*δ^2):=
        Finset.sum_le_sum fun k _=>Finset.sum_le_sum fun l _=>
          mul_le_mul_of_nonneg_left (htarget k l (N k m)) (hE k l)
      _=_:=by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro l _
        ring
  refine ⟨W,hW,?_,?_⟩
  · intro m k
    exact (hsize m k).mono_const (hsum (fun k l=>C k l m) (fun k l=>hC k l m) m)
  · intro m k
    have hh:=(hres m k).mono_const
      (mul_le_mul_of_nonneg_left (hsum (fun k l=>D k l m) (fun k l=>hD k l m) m)
        (pow_nonneg hη _))
    have he:η^(q+1)*(δ^2*Ct m)=δ^2*η^(q+1)*Ct m:=by ring
    rw [he] at hh
    have hsplit:zaA (sC.symm ∘ ∑ b,zdh τ (φ b) (Z b))+
        A.zdq Pol ε G (sC.symm ∘ ∑ b,zdh τ (φ b) (Z b)) -
        A.zr5 Q G ε τ φ Z=
        A.zba (fun k x=> ∑ l:RM.zb4 ι,
          zav.displacement τ (zaB (A.zc8 φ k l))
            (target k l) x):=by
      rw [A.Zz2 Pol Q hQ hquad G hG ε τ φ Z hφ hZ]
      exact add_sub_cancel_left _ _
    rw [hsplit]
    exact hh
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae WE
local instance Xpf:NormedAddCommGroup TF:=inferInstance
local instance Xpg:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xpd: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xpe: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xph (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xpi (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZBI
    {n:A.centers→ ℕ} {nq:ℕ}
    (Pol: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression)
    (Q:A.centers→ Fin 3→ Fin nq→ Expression)
    (hQ: ∀ i k l,(Q i k l).zam univ)
    (hquad:A.zk6 Pol Q)
    (hlin:A.zow Pol Q)
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
    (φ:A.centers × Fin 3→ M→ ℝ)
    (hφ: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (φ a))
    (hImm: ∀ k l x,x∈ (zad
      (A.zcT (fun a:A.centers × Fin 3=>tsupport (A.weight a.1))
        (fun a=>isClosed_tsupport (A.weight a.1)) k l):Set SM.Base)→
      Function.Injective (fderiv ℝ (sC ∘ A.zab k F) x))
    (hgood: ∀ k l x,x∈ (zad
      (A.zcT (fun a:A.centers × Fin 3=>tsupport (A.weight a.1))
        (fun a=>isClosed_tsupport (A.weight a.1)) k l):Set SM.Base)→
      zai.Good (RM.zak (sC ∘ A.zab k F) x)
        (zaz (zaB (A.zc8
          φ k l)) x))
    (U:A.centers→ Set JP.Base) (hU: ∀ i,IsOpen (U i))
    (KU:A.centers→ TopologicalSpace.Compacts JP.Base) (hUK: ∀ i,U i ⊆ KU i)
    (hweight: ∀ i,(A.zan i:Set JP.Base) ⊆ U i)
    : ∃ ρ₀:ℝ,0 < ρ₀∧
      ∀ (p: ∀ i,Fin 3→ zc7 (Q i)) {ρ R:ℝ} (hρ:0 < ρ),
      ∀ (r:A.centers→ ℝ) (reference:A.centers→ SM.Base→ Tensor)
      (D:ℕ→ ℝ) (_hD: ∀ m,0≤ D m)
    (C:ℕ→ ℝ) (_hC: ∀ m,0≤ C m) (q:ℕ),
    ∃ Cv Ct:ℕ→ ℝ,
      (∀ m,0≤ Cv m)∧(∀ m,0≤ Ct m)∧
      ∀ (G:M→ Space),ContMDiff pM sM ∞ G→ ∀ B:ℝ,
        0≤ B→ B < ρ₀→ A.WB 1 2 B (G-F)→
      ∀ {ε τ:ℝ} {s:ℝ≥0}
      (d: ∀ i,zcs (Q i) ε τ s (r i) ρ R (reference i)),
      (∀ i,(d i).Fits (p i))→ (∀ a:A.centers × Fin 3,A.zdX d a.1 a.2=φ a)→
      (∀ i,(d i).G=A.zaj i G)→
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      0≤ ε→ ε≤ 1→ ∀ η:ℝ,0≤ η→ η≤ 1→
      (∀ i,τ/s+ε/τ^zaK (Q i)≤ η)→
      (∀ m,A.za1 2 m s (D m) G)→
      (∀ i j,(zad ((d i).support j):Set SM.Base) ⊆
        (zad (A.zan i):Set SM.Base))→
      ∀ δ:ℝ,0 < δ→ ∀ u: ∀ x:M,CT x,
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (u x))→
      (∀ i,zbx.zaW univ (reference i) (r i) (A.zaw i u))→
      (∀ m,A.TW s m (C m) u)→
      ∃ W:M→ RM.RVec 4,ContMDiff pM 𝓘(ℝ,RM.RVec 4) ∞ W∧
        (∀ m,A.WB τ m (δ^2 * Cv m) W)∧
        (∀ m,A.TW τ m (δ^2 * η^(q+1) * Ct m)
          (zbN G (sC.symm ∘ W) +
            A.zdP Pol ε G (sC.symm ∘ W) +
            (zaA (sC.symm ∘ A.zid d hρ δ q u) +
              A.zdq Pol ε G (sC.symm ∘ A.zid d hρ δ q u) -
              A.zba (fun i=>(d i).zf1 hρ δ q (A.zaw i u))))):=by
  classical
  obtain ⟨ρ₀,hρ₀,hall⟩:=A.ZBH Pol Q hQ hquad hlin F hF φ hφ
    (fun a:A.centers × Fin 3=>tsupport (A.weight a.1))
    (fun a=>isClosed_tsupport (A.weight a.1)) hImm hgood U hU KU hUK hweight
  refine ⟨ρ₀,hρ₀,?_⟩
  intro p ρ R hρ r reference D hD C hC q
  let N:=fun m=>Finset.univ.sup
    (fun i:A.centers=>zau.za0 (P:=Q i) q (m+1))
  choose a ha hamp using fun m=>
    A.ZV2 p hρ r reference q (m+1) (C (N m)) (hC (N m))
  obtain ⟨Cv,Ct,hCv,hCt,hcorr⟩:=hall D a hD
    (fun m=>zero_le_one.trans (ha m)) q
  refine ⟨Cv,Ct,hCv,hCt,?_⟩
  intro G hG B hB hBρ hb ε τ s d hfit hphase hdG hτ hs hτs hs1 hε hε1 η hη hη1 hsmall hd hK δ hδ u hu hball hbu
  let Z:=fun a:A.centers × Fin 3=>A.zf6 d hρ δ q u a.1 a.2
  have hZ (a):ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z a):=
    A.zzJ d hρ δ q u a.1 a.2
  have hsp (a):tsupport (Z a) ⊆ tsupport (A.weight a.1):=
    A.zXB d hρ δ q u hK a.1 a.2
  have hreads (k a₀ m):WE.WB univ s (m+1)
      (a m*(δ*τ)) (A.zab k (Z a₀)):=
    hamp m d hfit hτ hs hτs hs1 hε (fun i=>(hsmall i).trans hη1) δ hδ.le u hu hball (hbu (N m)) k a₀.1 a₀.2
  obtain ⟨W,hW,hsize,hres⟩:=hcorr G hG B hB hBρ hb τ δ ε η s hτ hs hτs hs1 hδ hε hε1 hη hη1 hsmall hd Z hZ hsp hreads
  have hph (i:A.centers) (j:Fin 3):A.zdX d i j=φ (i,j):=hphase (i,j)
  have hmode:(∑ a:A.centers × Fin 3,zdh τ (φ a) (Z a))=
      A.zid d hρ δ q u:=by
    rw [Fintype.sum_prod_type]
    simpa only [Z,hph] using (A.zRt d hρ δ q u hK).symm
  have hmean:A.zr5 Q G ε τ φ Z=
      A.zba (fun i=>(d i).zf1 hρ δ q (A.zaw i u)):=by
    have hh:=A.Zk5 Pol Q hquad G hG d hdG hρ δ q u hK
    simpa only [hphase,Z] using hh
  refine ⟨W,hW,hsize,?_⟩
  intro m
  simpa only [hmode,hmean] using hres m
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae WE
local instance Xya:NormedAddCommGroup TF:=inferInstance
local instance Xyb:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xx8: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xx9: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xyc (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xyd (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZBJ
    {n:A.centers→ ℕ} {nq:ℕ}
    (Pol: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression)
    (hPol: ∀ i k l,(Pol i k l).zam univ)
    (Q:A.centers→ Fin 3→ Fin nq→ Expression)
    (hQ: ∀ i k l,(Q i k l).zam univ)
    (hquad:A.zk6 Pol Q)
    (hlin:A.zow Pol Q)
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
    (φ:A.centers × Fin 3→ M→ ℝ)
    (hφ: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (φ a))
    (hImm: ∀ k l x,x∈ (zad
      (A.zcT (fun a:A.centers × Fin 3=>tsupport (A.weight a.1))
        (fun a=>isClosed_tsupport (A.weight a.1)) k l):Set SM.Base)→
      Function.Injective (fderiv ℝ (sC ∘ A.zab k F) x))
    (hgood: ∀ k l x,x∈ (zad
      (A.zcT (fun a:A.centers × Fin 3=>tsupport (A.weight a.1))
        (fun a=>isClosed_tsupport (A.weight a.1)) k l):Set SM.Base)→
      zai.Good (RM.zak (sC ∘ A.zab k F) x)
        (zaz (zaB (A.zc8
          φ k l)) x))
    (Ω:A.centers→ Set JP.Base) (hΩ: ∀ i,IsOpen (Ω i))
    (KΩ:A.centers→ TopologicalSpace.Compacts JP.Base) (hΩK: ∀ i,Ω i ⊆ KΩ i)
    (hweight: ∀ i,(A.zan i:Set JP.Base) ⊆ Ω i)
    (houter: ∀ i:A.centers,(chart (i:M)) '' tsupport (A.outer i) ⊆ Ω i)
    : ∃ ρ₀:ℝ,0 < ρ₀∧
      ∀ (p: ∀ i,Fin 3→ zc7 (Q i)) {ρ R:ℝ} (hρ:0 < ρ),
      ∀ (r:A.centers→ ℝ) (reference:A.centers→ SM.Base→ Tensor)
      (D:ℕ→ ℝ) (_hD: ∀ m,0≤ D m)
    (C E:ℕ→ ℝ) (_hC: ∀ m,0≤ C m) (_hE: ∀ m,0≤ E m) (q:ℕ),
    ∃ B T:ℕ→ ℝ,
      (∀ m,0≤ B m)∧(∀ m,0≤ T m)∧
      ∀ (G:M→ Space),ContMDiff pM sM ∞ G→ ∀ b:ℝ,
        0≤ b→ b < ρ₀→ A.WB 1 2 b (G-F)→
      ∀ {ε τ:ℝ} {s:ℝ≥0}
      (d: ∀ i,zcs (Q i) ε τ s (r i) ρ R (reference i)),
      (∀ i,(d i).Fits (p i))→ (∀ a:A.centers × Fin 3,A.zdX d a.1 a.2=φ a)→
      (∀ i,(d i).G=A.zaj i G)→
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      0≤ ε→ ε≤ 1→ ∀ η:ℝ,0≤ η→ η≤ 1→
      τ/s+ε/τ^(max (Finset.univ.sup (fun i:A.centers=>zaK (Q i)))
        (Finset.univ.sup (fun i:A.centers=>zaK (Pol i))))≤ η→
      (∀ m,A.za1 2 m s (D m) G)→
      (∀ i j,(zad ((d i).support j):Set SM.Base) ⊆
        (zad (A.zan i):Set SM.Base))→
      ∀ δ:ℝ,0 < δ→ δ≤ τ→ ∀ u H: ∀ x:M,CT x,
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (u x))→
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (H x))→
      (∀ i,zbx.zaW univ (reference i) (r i) (A.zaw i u))→
      (∀ m,A.TW s m (C m) u)→
      (∀ m,A.TW τ m (E m*δ^2*η^(q+1))
        (A.zba (fun i=>(d i).zf1 hρ δ q (A.zaw i u)) - δ^2 • H))→
      ∃ X:M→ Space,ContMDiff pM sM ∞ X∧
        (∀ m,A.WB τ m (B m*(δ*τ)) X)∧
        (∀ m,A.TW τ m (T m*(δ*η^(q+1)+δ^3/τ))
          (A.zcK Pol ε (G+X)-A.zcK Pol ε G-δ^2 • H)):=by
  classical
  obtain ⟨ρ₀,hρ₀,hall⟩:=A.ZBI Pol Q hQ hquad hlin
    F hF φ hφ hImm hgood Ω hΩ KΩ hΩK hweight
  refine ⟨ρ₀,hρ₀,?_⟩
  intro p ρ R hρ r reference D hD C E hC hE q
  let N:=fun m=>Finset.univ.sup
    (fun i:A.centers=>zau.za0 (P:=Q i) q m)
  choose Af hAf hfree using fun m=>A.ZhY p hρ r reference q m (C (N m)) (hC (N m))
  choose Ef hEf hfreeRes using fun m=>A.ZVE Pol Q hQ hlin
    p hρ r reference q m (C (N m)) (hC (N m))
  obtain ⟨Cv,Ct,hCv,hCt,hcorr⟩:=hall p hρ r reference D hD C hC q
  let L:ℝ:=‖sC.symm.toContinuousLinearMap‖
  have hL:0≤ L:=norm_nonneg _
  let A₀:=fun m=>L*Af m
  let B₀:=fun m=>L*Cv m
  have hA₀ (m):0≤ A₀ m:=mul_nonneg hL (zero_le_one.trans (hAf m))
  have hB₀ (m):0≤ B₀ m:=mul_nonneg hL (hCv m)
  obtain ⟨E₁,E₂,hE₁,hE₂,hnonlinear⟩:=A.Zle Pol hPol
    Ω hΩ KΩ hΩK houter D A₀ B₀ hD hA₀ hB₀
  choose Dm hDm hincrement using fun m=>A.Zk8 m
    (A₀ (m+1)) (B₀ (m+1)) (hA₀ (m+1)) (hB₀ (m+1))
  let B:=fun m=>A₀ m+B₀ m
  let T:=fun m=>Ef m+Ct m+E m+Dm m+E₁ m+E₂ m
  have hB (m):0≤ B m:=add_nonneg (hA₀ m) (hB₀ m)
  have hT (m):0≤ T m:=by
    dsimp [T]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (add_nonneg (zero_le_one.trans (hEf m)) (hCt m)) (hE m)) (hDm m)) (hE₁ m)) (hE₂ m)
  refine ⟨B,T,hB,hT,?_⟩
  intro G hG b hb hbρ hclose ε τ s d hfit hphase hdG hτ hs hτs hs1 hε hε1
    η hη hη1 hsmall hd hK δ hδ hδτ u H hu hH hball hbu hmean
  have hτ1:τ≤ 1:=hτs.trans hs1
  let loss:=max (Finset.univ.sup (fun i:A.centers=>zaK (Q i)))
    (Finset.univ.sup (fun i:A.centers=>zaK (Pol i)))
  have hle (k:ℕ) (hk:k≤ loss):τ/s+ε/τ^k≤ η:=by
    apply le_trans _ hsmall
    apply add_le_add le_rfl
    apply div_le_div_of_nonneg_left hε (pow_pos hτ _)
    exact pow_le_pow_of_le_one hτ.le hτ1 hk
  have hQsmall (i):τ/s+ε/τ^zaK (Q i)≤ η:=hle _
    ((Finset.le_sup (f:=fun i:A.centers=>zaK (Q i)) (Finset.mem_univ i)).trans (le_max_left _ _))
  have hPsmall (i):ε/τ^zaK (Pol i)≤ 1:=by
    have hh:=hle _ ((Finset.le_sup (f:=fun i:A.centers=>zaK (Pol i))
      (Finset.mem_univ i)).trans (le_max_right _ _))
    linarith [div_nonneg hτ.le hs.le]
  have hfreeSmall:τ/s+ε/τ^(Finset.univ.sup (fun i:A.centers=>zaK (Q i)))≤ 1:=
    (hle _ (le_max_left _ _)).trans hη1
  obtain ⟨W,hW,hwsize,hwres⟩:=hcorr G hG b hb hbρ hclose d hfit hphase hdG hτ hs hτs hs1
    hε hε1 η hη hη1 hQsmall hd hK δ hδ u hu hball hbu
  let U:=sC.symm ∘ A.zid d hρ δ q u
  let V:=sC.symm ∘ W
  have hUr:=A.zCy d hρ δ q u
  have hU:ContMDiff pM sM ∞ U:=sC.symm.contDiff.contMDiff.comp hUr
  have hV:ContMDiff pM sM ∞ V:=sC.symm.contDiff.contMDiff.comp hW
  have hbU (m):A.WB τ m (A₀ m*(δ*τ)) U:=by
    have hh:=A.zyg sC.symm.toContinuousLinearMap hUr hτ.le
      (hfree m d hfit hτ hs hτs hs1 hε hfreeSmall δ hδ.le u hu hball (hbu (N m)))
    convert hh using 1 <;> dsimp [U,A₀,L]
    all_goals ring
  have hbV (m):A.WB τ m (B₀ m*δ^2) V:=by
    have hh:=A.zyg sC.symm.toContinuousLinearMap hW hτ.le (hwsize m)
    convert hh using 1 <;> dsimp [V,B₀,L]
    all_goals ring
  have hfreeResidual (m):A.TW τ m (Ef m*(δ*τ)*η^(q+1))
      (zbN G U+A.zdP Pol ε G U):=
    hfreeRes m G hG d hdG hfit hτ hs hτs hs1 hε hη hη1 hQsmall hK δ hδ.le u hu hball (hbu (N m))
  obtain ⟨hinter,hremainder⟩:=hnonlinear G U V hG hU hV s τ ε δ hτ hs hτs hs1
    hε hε1 hδ hδτ hPsmall hd hbU hbV
  let H₀:=A.zba (fun i=>(d i).zf1 hρ δ q (A.zaw i u))
  have hH₀:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (H₀ x)):=by
    apply A.zmn
    intro i
    exact zSG (hQ i) (d i).smoothG
      (fun j=>((d i).solver j).smoothPhase)
      (fun j=>((d i).data j |>.zcj hρ δ q (A.zaw i u)).contDiff) ε τ
  refine ⟨U+V,hU.add hV,?_,?_⟩
  · intro m k
    apply ((A.zhE hU hV hτ.le (hbU m) (hbV m)) k).mono_const
    have hδ2:δ^2≤ δ*τ:=by nlinarith
    dsimp [B]
    nlinarith [mul_le_mul_of_nonneg_left hδ2 (hB₀ m)]
  · intro m k
    have hforced:A.TW τ m (Ct m*δ^2*η^(q+1))
        (zbN G V+A.zdP Pol ε G V+
          (zaA U+A.zdq Pol ε G U)-H₀):=by
      have hh:=hwres m
      have heq:zbN G V+A.zdP Pol ε G V+
          (zaA U+A.zdq Pol ε G U-H₀)=
          zbN G V+A.zdP Pol ε G V+
          (zaA U+A.zdq Pol ε G U)-H₀:=by abel
      change A.TW τ m _ (zbN G V+
        A.zdP Pol ε G V+(zaA U+A.zdq Pol ε G U-H₀)) at hh
      rw [heq] at hh
      convert hh using 1
      ring
    have hh:=hincrement m Pol hPol G U V hG hU hV (δ^2 • H) H₀
      (hH.const_smul_section (a:=δ^2)) hH₀ τ ε δ
      (Ef m*(δ*τ)*η^(q+1)) (Ct m*δ^2*η^(q+1)) (E m*δ^2*η^(q+1)) (E₁ m) (E₂ m)
      hτ hτ1 hδ.le hδτ (hbU (m+1)) (hbV (m+1)) (hfreeResidual m) hforced (hmean m)
      (hinter m) (hremainder m)
    apply (hh k).mono_const
    have hδ1:δ≤ 1:=hδτ.trans hτ1
    have hδt:δ*τ≤ δ:=mul_le_of_le_one_right hδ.le hτ1
    have hδ2:δ^2≤ δ:=by nlinarith
    have hp:0≤ η^(q+1):=pow_nonneg hη _
    have hx:0≤ δ^3/τ:=by positivity
    have h1:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδt (zero_le_one.trans (hEf m))) hp
    have h2:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ2 (hCt m)) hp
    have h3:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ2 (hE m)) hp
    have h4:0≤ Ef m+Ct m+E m:=add_nonneg (add_nonneg (zero_le_one.trans (hEf m)) (hCt m)) (hE m)
    have h5:0≤ Dm m+E₁ m+E₂ m:=add_nonneg (add_nonneg (hDm m) (hE₁ m)) (hE₂ m)
    dsimp [T]
    nlinarith [mul_nonneg h4 hx,mul_nonneg h5 (mul_nonneg hδ.le hp)]
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae zai WE zbx
local instance XAP:NormedAddCommGroup TF:=inferInstance
local instance XAQ:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XAN: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XAO: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XAR (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XAS (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZLZ
    {n:A.centers→ ℕ} {nq:ℕ}
    (Pol: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression)
    (hPol: ∀ i k l,(Pol i k l).zam univ)
    (P:A.centers→ Fin 3→ Fin nq→ Expression)
    (hP: ∀ i k l,(P i k l).zam univ)
    (hquad:A.zk6 Pol P)
    (hlin:A.zow Pol P)
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
    {r₁ ρ R:ℝ} (hr₁:0 < r₁) (hρ:0 < ρ)
    (reference: ∀ x:M,CT x)
    (href:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (reference x)))
    (p: ∀ i,Fin 3→ zc7 (P i))
    (d₀: ∀ i,zcs (P i) 0 1 1 r₁ ρ R (A.zaw i reference))
    (Q:A.centers→ zaT) (w:A.centers→ Fin 3→ ℝ)
    (hw: ∀ i j,w i j≠ 0)
    (hphase₀: ∀ i j,zaB ((d₀ i).phase j)=za5 (w i j • (Q i).ξ j))
    (hImm: ∀ k l x,x∈ (zad
      (A.zcT (fun a:A.centers × Fin 3=>tsupport (A.weight a.1))
        (fun a=>isClosed_tsupport (A.weight a.1)) k l):Set SM.Base)→
      Function.Injective (fderiv ℝ (sC ∘ A.zab k F) x))
    (hgood: ∀ k l x,x∈ (zad
      (A.zcT (fun a:A.centers × Fin 3=>tsupport (A.weight a.1))
        (fun a=>isClosed_tsupport (A.weight a.1)) k l):Set SM.Base)→
      zai.Good (RM.zak (sC ∘ A.zab k F) x)
        (zaz (zaB (A.zc8
          (fun a:A.centers × Fin 3=>A.zdX d₀ a.1 a.2) k l)) x))
    (Ω:A.centers→ Set JP.Base) (hΩ: ∀ i,IsOpen (Ω i))
    (KΩ:A.centers→ TopologicalSpace.Compacts JP.Base) (hΩK: ∀ i,Ω i ⊆ KΩ i)
    (hweight: ∀ i,(A.zan i:Set JP.Base) ⊆ Ω i)
    (houter: ∀ i:A.centers,(chart (i:M)) '' tsupport (A.outer i) ⊆ Ω i)
    (D:ℕ→ ℝ) (hD: ∀ m,0≤ D m)
    (q:ℕ):
    ∃ r D₀:ℝ,0 < r∧1≤ D₀∧D₀*r≤ r₁∧
      ∀ C:ℕ→ ℝ,(∀ m,1≤ C m)→
      ∃ (ρ₀ η₀:ℝ) (B T:ℕ→ ℝ),0 < ρ₀∧0 < η₀∧η₀≤ 1∧
        (∀ m,0≤ B m)∧(∀ m,0≤ T m)∧
      ∀ (G:M→ Space),ContMDiff pM sM ∞ G→ ∀ b:ℝ,
        0≤ b→ b < ρ₀→ A.WB 1 2 b (G-F)→
      ∀ (s:ℝ≥0),0 < (s:ℝ)→ s≤ 1→
        (∀ m,A.za1 2 m s (D m) G)→
      ∀ (H: ∀ x:M,CT x),
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (H x))→
      (∀ x v v',H x v v'=H x v' v)→
      (∀ x,‖A.zaC H x - A.zaC reference x‖ ≤ r/2)→
      (∀ m,A.TW s m (C m) H)→
      ∀ τ δ ε:ℝ,0 < τ→ τ≤ s→ 0≤ ε→ ε≤ 1→
      τ/s+ε/τ^(max (Finset.univ.sup (fun i:A.centers=>zaK (P i)))
        (Finset.univ.sup (fun i:A.centers=>zaK (Pol i))))≤ η₀→ 0 < δ→ δ≤ τ→
      ∀ d: ∀ i,zcs (P i) ε τ s (D₀*r) ρ R (A.zaw i reference),
        (∀ i,(d i).Fits (p i))→
        (∀ i,(d i).phase=(d₀ i).phase)→
        (∀ i,(d i).G=A.zaj i G)→
        (∀ i j x,x∈ ((d i).solver j).e.source→
          ((d i).data j).cutoff (((d i).solver j).e x)=A.zaY i x / w i j)→
        (∀ i j x,x∈ ((d i).solver j).e.source→
          ((d i).data j).form (((d i).solver j).e x)=(Q i).Q j)→
        (∀ i j,tsupport (A.zaY i) ⊆ ((d i).solver j).e.source)→
        (∀ i j,(zad ((d i).support j):Set SM.Base) ⊆
          (zad (A.zan i):Set SM.Base))→
      ∃ X:M→ Space,ContMDiff pM sM ∞ X∧
        (∀ m,A.WB τ m (B m*(δ*τ)) X)∧
        (∀ m,A.TW τ m (T m*(δ*(τ/s+ε/τ^(max (Finset.univ.sup (fun i:A.centers=>zaK (P i)))
            (Finset.univ.sup (fun i:A.centers=>zaK (Pol i)))))^(q+1)+δ^3/τ))
          (A.zcK Pol ε (G+X)-A.zcK Pol ε G-δ^2 • H)):=by
  obtain ⟨r,D₀,hr,hD₀,hDr,β,κ,hmean⟩:=A.Zdq
    p hr₁ hρ reference href Q w hw q
  refine ⟨r,D₀,hr,hD₀,hDr,?_⟩
  intro C hC
  let L:=Finset.univ.sup (fun i:A.centers=>zat (P i)+1+(q+1)*(zat (P i)+1))
  let Cu:=fun m=>max 1 (zdy L C β q m)
  let E:=fun m=>max 1 (zdR L C β κ q m)
  have hCu (m):0≤ Cu m:=zero_le_one.trans (le_max_left _ _)
  have hE (m):0≤ E m:=zero_le_one.trans (le_max_left _ _)
  obtain ⟨ρ₀,hρ₀,hall⟩:=A.ZBJ Pol hPol P hP hquad hlin F hF
    (fun a:A.centers × Fin 3=>A.zdX d₀ a.1 a.2)
    (fun a=>A.zEm d₀ a.1 a.2) hImm hgood Ω hΩ KΩ hΩK hweight houter
  obtain ⟨B,T,hB,hT,hsmall⟩:=hall p hρ (fun _=>D₀*r)
    (fun i=>A.zaw i reference) D hD Cu E hCu hE q
  obtain ⟨η₀,hη₀,hη₁,hmeanUniform⟩:=hmean C hC q
  refine ⟨ρ₀,η₀,B,T,hρ₀,hη₀,hη₁,hB,hT,?_⟩
  intro G hG b hb hbρ hclose s hs hs1 hd H hH hsym hnear hbC τ δ ε hτ hτs hε hε1 hη hδ hδτ d hfit hphase hmap hcut hform hsup hK
  have hbuild:=hmeanUniform s hs hs1 H hH hsym hnear hbC
  have hphase' (i j):zaB ((d i).phase j)=za5 (w i j • (Q i).ξ j):=by
    rw [hphase i]
    exact hphase₀ i j
  let lossP:=Finset.univ.sup (fun i:A.centers=>zaK (P i))
  let loss:=max lossP (Finset.univ.sup (fun i:A.centers=>zaK (Pol i)))
  let η:=τ/s+ε/τ^loss
  have hηP:τ/s+ε/τ^lossP≤ η:=by
    apply add_le_add le_rfl
    apply div_le_div_of_nonneg_left hε (pow_pos hτ _)
    exact pow_le_pow_of_le_one hτ.le (hτs.trans hs1) (le_max_left _ _)
  have hη0:0≤ η:=add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  have hηP0:0≤ τ/s+ε/τ^lossP:=add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  obtain ⟨u,hu,_,_,hball,hsize,herror⟩:=hbuild ε τ hτ hτs hε hε1 (hηP.trans hη)
    d hfit hphase' hcut hform hsup δ hδ q le_rfl
  have hbu (m):A.TW s m (Cu m) u:=
    fun k=>(hsize m k).mono_const (le_max_right _ _)
  have hmu (m):A.TW τ m (E m*δ^2*η^(q+1))
      (A.zba (fun i=>(d i).zf1 hρ δ q (A.zaw i u)) - δ^2 • H):=by
    intro k
    have hh:=(herror m k).zdg hτ.le hτs
    apply hh.mono_const
    have hp:=pow_le_pow_left₀ hηP0 hηP (q+1)
    calc
      δ^2*(zdR L C β κ q m*(τ/s+ε/τ^lossP)^(q+1))≤
          δ^2*(E m*η^(q+1)):=mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hηP0 _)).trans
              (mul_le_mul_of_nonneg_left hp (hE m))) (sq_nonneg δ)
      _=_:=by ring
  apply hsmall G hG b hb hbρ hclose d hfit _ hmap hτ hs hτs hs1 hε hε1 η hη0 (hη.trans hη₁)
    le_rfl hd hK δ hδ hδτ u H hu hH hball hbu hmu
  intro a
  unfold zdX
  rw [hphase a.1]
end SmoothingAtlas
end SR.FS
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
open zae RM WE
namespace zau
public def zkk {n:ℕ} {G:Base→ Space} {hG:ContDiff ℝ ∞ G}
    {φ:Base→ ℝ} {K:Compacts Base} {τ:ℝ} {s:ℝ≥0}
    (c₀:zau za8 0 G hG φ K τ s)
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) {O:Set LowJet}
    (hO:IsOpen O) (hP: ∀ k j,(P k j).zam O)
    (hGO:Set.MapsTo (lowJet G) c₀.U O) (D:ℕ→ ℝ) (hD: ∀ m,0≤ D m)
    (hpoly: ∀ m Z,zal
      (zbv c₀.e (zad K) c₀.supportChart) s m
      (zkR hO c₀.openU P hP hG hGO K c₀.supportU
        c₀.smoothPhase τ ε c₀.e c₀.smoothForward c₀.smoothInverse c₀.supportChart Z)≤
      ε / τ ^ zaK P * D m * zal
        (zbv c₀.e (zad K) c₀.supportChart) s (m + zat P) Z):
    zau P ε G hG φ K τ s where
  U:=c₀.U
  O:=O
  openU:=c₀.openU
  openO:=hO
  smoothP:=hP
  mapsG:=hGO
  supportU:=c₀.supportU
  smoothPhase:=c₀.smoothPhase
  e:=c₀.e
  smoothForward:=c₀.smoothForward
  smoothInverse:=c₀.smoothInverse
  supportChart:=c₀.supportChart
  phase:=c₀.phase
  smoothMap:=c₀.smoothMap
  domain:=c₀.domain
  C:=c₀.C
  D:=D
  J:=c₀.J
  nonnegC:=c₀.nonnegC
  nonnegD:=hD
  oneLEJ:=c₀.oneLEJ
  coordinates:=c₀.coordinates
  coefficients:=c₀.coefficients
  polynomial:=hpoly
end zau
lemma XIh {n:ℕ} {U:Set Base}
    {O Q:Set LowJet} (hU:IsOpen U) (hO:IsOpen O)
    (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k j,(P k j).zam O)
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
    ∃ D:ℕ→ ℝ,(∀ m,0≤ D m)∧
      ∀ (G:Base→ Space) (hG:ContDiff ℝ ∞ G) (φ:Base→ ℝ)
        (τ ε:ℝ) (s:ℝ≥0),
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ 0≤ ε→ ε≤ 1→
      Set.MapsTo (lowJet G) U Q→
      (∀ m,WB U s (m + zat P) (B m) (lowJet G))→
      (∀ m v,WB U s (m + zat P) (F m)
        (fun x=>fderiv ℝ φ x (cvV v)))→
      ∀ (c₀:zau za8 0 G hG φ K τ s),
      c₀.U=U→ c₀.e=e→
      ∃ c:zau P ε G hG φ K τ s,
        c.U=U∧c.O=O∧c.e=e∧c.C=c₀.C∧c.D=D∧c.J=c₀.J:=by
  obtain ⟨D,hD,hd⟩:=zAF hU hO hQ hQO
    P hP K hKU e he hi hKe B F J I hB hF hJ hI hebound hibound
  refine ⟨D,hD,?_⟩
  intro G hG φ τ ε s hτ hs hτs hs1 hε hε1 hGQ hGb hφb c₀ hU₀ he₀
  subst U
  subst e
  let c:=c₀.zkk P ε hO hP (fun _ hx=>hQO (hGQ hx)) D hD
    (hd G φ hG c₀.smoothPhase hGQ s τ ε hτ hs hτs hs1 hε hε1 hGb hφb)
  exact ⟨c,rfl,rfl,rfl,rfl,rfl,rfl⟩
end SR.JP.Perturbation
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
open zae RM WE
private lemma zDX:zat za8=0:=by
  simp [zat,order,za8]
public def zc7.zkk {n:ℕ}
    (p₀:zc7 za8)
    (P:Fin 3→ Fin n→ Expression) {O:Set LowJet} (hO:IsOpen O)
    (hP: ∀ k j,(P k j).zam O) (hQO:p₀.Q ⊆ O) (D:ℕ→ ℝ):
    zc7 P where
  U:=p₀.U
  O:=O
  Q:=p₀.Q
  V:=p₀.V
  openU:=p₀.openU
  openO:=hO
  openV:=p₀.openV
  compact:=p₀.compact
  subsetDomain:=hQO
  smoothP:=hP
  C:=p₀.C
  D:=D
  J:=p₀.J
  inv:=p₀.inv
  forms:=p₀.forms
  psi:=p₀.psi
  normal:=p₀.normal
  B:=fun m=>p₀.B (m + zat P)
  F:=fun m=>p₀.F (m + zat P)
  nonnegC:=p₀.nonnegC
  oneLEJ:=p₀.oneLEJ
  oneLEInv:=p₀.oneLEInv
  oneLEForms:=p₀.oneLEForms
  oneLEPsi:=p₀.oneLEPsi
  oneLENormal:=p₀.oneLENormal
  oneLEB:=fun m=>p₀.oneLEB (m + zat P)
  nonnegF:=fun m=>p₀.nonnegF (m + zat P)
namespace zbM
variable {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {τ:ℝ} {s:ℝ≥0}
    {c₀:zau za8 0 G hG φ K τ s}
    {r ρ R:ℝ} {reference:SM.Base→ Tensor}
public def zkk {n:ℕ} (d₀:zbM c₀ r ρ R reference)
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) {O:Set LowJet}
    (hO:IsOpen O) (hP: ∀ k j,(P k j).zam O)
    (hGO:Set.MapsTo (lowJet G) c₀.U O) (D:ℕ→ ℝ) (hD: ∀ m,0≤ D m)
    (hpoly: ∀ m Z,zal
      (zbv c₀.e (zad K) c₀.supportChart) s m
      (zkR hO c₀.openU P hP hG hGO K c₀.supportU
        c₀.smoothPhase τ ε c₀.e c₀.smoothForward c₀.smoothInverse c₀.supportChart Z)≤
      ε / τ ^ zaK P * D m * zal
        (zbv c₀.e (zad K) c₀.supportChart) s (m + zat P) Z)
    (hQO:d₀.compactJets ⊆ O):
    zbM (c₀.zkk P ε hO hP hGO D hD hpoly) r ρ R reference where
  cutoff:=d₀.cutoff
  form:=d₀.form
  localBounds:=d₀.localBounds
  budgets:=d₀.budgets
  compactJets:=d₀.compactJets
  compact:=d₀.compact
  subsetDomain:=hQO
  mapsJets:=d₀.mapsJets
  B:=fun m=>d₀.B (m + zat P)
  F:=fun m=>d₀.F (m + zat P)
  oneLEB:=fun m=>d₀.oneLEB (m + zat P)
  nonnegF:=fun m=>d₀.nonnegF (m + zat P)
  jetsBound:=by
    intro m
    change WB c₀.U s (m + zat P)
      (d₀.B (m + zat P)) (lowJet G)
    simpa only [zDX,Nat.add_zero] using d₀.jetsBound (m + zat P)
  phaseBound:=by
    intro m v
    change WB c₀.U s (m + zat P)
      (d₀.F (m + zat P)) (fun x=>fderiv ℝ φ x (cvV v))
    simpa only [zDX,Nat.add_zero] using d₀.phaseBound (m + zat P) v
end zbM
lemma zc7.Fits.zkk {n:ℕ}
    {p₀:zc7 za8}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {τ:ℝ} {s:ℝ≥0}
    {c₀:zau za8 0 G hG φ K τ s}
    {r ρ R:ℝ} {reference:SM.Base→ Tensor}
    {d₀:zbM c₀ r ρ R reference} (hf:p₀.Fits d₀)
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) {O:Set LowJet}
    (hO:IsOpen O) (hP: ∀ k j,(P k j).zam O)
    (hGO:Set.MapsTo (lowJet G) c₀.U O) (D:ℕ→ ℝ) (hD: ∀ m,0≤ D m)
    (hpoly: ∀ m Z,zal
      (zbv c₀.e (zad K) c₀.supportChart) s m
      (zkR hO c₀.openU P hP hG hGO K c₀.supportU
        c₀.smoothPhase τ ε c₀.e c₀.smoothForward c₀.smoothInverse c₀.supportChart Z)≤
      ε / τ ^ zaK P * D m * zal
        (zbv c₀.e (zad K) c₀.supportChart) s (m + zat P) Z)
    (hQO:p₀.Q ⊆ O):
    (p₀.zkk P hO hP hQO D).Fits
      (d₀.zkk P ε hO hP hGO D hD hpoly
        (fun _ hx=>hQO (by simpa only [hf.range] using hx))):=by
  refine ⟨hf.domain,hf.coefficients,rfl,hf.coordinates,hf.target,
    hf.inverse,hf.forms,hf.cutoff,hf.normal,?_,?_,hf.range⟩
  · funext m
    exact congrFun hf.jets (m + zat P)
  · funext m
    exact congrFun hf.phase (m + zat P)
lemma XIg {n:ℕ}
    (p₀:zc7 za8)
    (P:Fin 3→ Fin n→ Expression) {O:Set LowJet} (hO:IsOpen O)
    (hP: ∀ k j,(P k j).zam O) (hQO:p₀.Q ⊆ O)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ p₀.U)
    (e:OpenPartialHomeomorph SM.Base SM.Base)
    (he:ContDiffOn ℝ ∞ e e.source) (hi:ContDiffOn ℝ ∞ e.symm e.target)
    (hKe:(zad K:Set SM.Base) ⊆ e.source)
    (hebound: ∀ m j,1≤ j→ j≤ m→ ∀ x∈ e.source,
      ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ p₀.J m)
    (hibound: ∀ m j,1≤ j→ j≤ m + 1→ ∀ x∈ e.target,
      ‖iteratedFDerivWithin ℝ j e.symm e.target x‖ ≤ p₀.inv (m + 1)):
    ∃ D:ℕ→ ℝ,(∀ m,0≤ D m)∧
      ∀ (G:Base→ Space) (hG:ContDiff ℝ ∞ G) (φ:Base→ ℝ)
        (τ ε:ℝ) (s:ℝ≥0),
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ 0≤ ε→ ε≤ 1→
      ∀ (c₀:zau za8 0 G hG φ K τ s),
      c₀.e=e→ ∀ {r ρ R:ℝ} {reference:SM.Base→ Tensor}
        (d₀:zbM c₀ r ρ R reference),p₀.Fits d₀→
      ∃ c:zau P ε G hG φ K τ s,
      ∃ d:zbM c r ρ R reference,
        (p₀.zkk P hO hP hQO D).Fits d∧c.e=e∧
        (∀ x,d.cutoff x=d₀.cutoff x)∧d.form=d₀.form:=by
  obtain ⟨D,hD,hd⟩:=zAF
    p₀.openU hO p₀.compact hQO P hP K hKU e he hi hKe
    (fun m=>p₀.B (m + zat P)) (fun m=>p₀.F (m + zat P))
    p₀.J (fun m=>p₀.inv (m + 1))
    (fun m=>p₀.oneLEB (m + zat P))
    (fun m=>p₀.nonnegF (m + zat P)) p₀.oneLEJ
    (fun m=>p₀.oneLEInv (m + 1)) hebound hibound
  refine ⟨D,hD,?_⟩
  intro G hG φ τ ε s hτ hs hτs hs1 hε hε1 c₀ he₀ r ρ R reference d₀ hf
  subst e
  have hGQ:Set.MapsTo (lowJet G) p₀.U p₀.Q:=by
    simpa only [hf.domain,hf.range] using d₀.mapsJets
  have hGb (m:ℕ):WB p₀.U s (m + zat P)
      (p₀.B (m + zat P)) (lowJet G):=by
    simpa only [zDX,Nat.add_zero,hf.domain,hf.jets] using
      d₀.jetsBound (m + zat P)
  have hφb (m:ℕ) (v:Fin 2):WB p₀.U s (m + zat P)
      (p₀.F (m + zat P)) (fun x=>fderiv ℝ φ x (cvV v)):=by
    simpa only [zDX,Nat.add_zero,hf.domain,hf.phase] using
      d₀.phaseBound (m + zat P) v
  have hGO:Set.MapsTo (lowJet G) c₀.U O:=by
    intro x hx
    exact hQO (hGQ (by simpa only [hf.domain] using hx))
  have hpoly: ∀ m Z,zal
      (zbv c₀.e (zad K) c₀.supportChart) s m
      (zkR hO c₀.openU P hP hG hGO K c₀.supportU
        c₀.smoothPhase τ ε c₀.e c₀.smoothForward c₀.smoothInverse c₀.supportChart Z)≤
      ε / τ ^ zaK P * D m * zal
        (zbv c₀.e (zad K) c₀.supportChart) s (m + zat P) Z:=by
    simpa only [← hf.domain] using
      hd G φ hG c₀.smoothPhase hGQ s τ ε hτ hs hτs hs1 hε hε1 hGb hφb
  let c:=c₀.zkk P ε hO hP hGO D hD hpoly
  let d:=d₀.zkk P ε hO hP hGO D hD hpoly
    (fun _ hx=>hQO (by simpa only [hf.range] using hx))
  exact ⟨c,d,hf.zkk P ε hO hP hGO D hD hpoly hQO,rfl,
    (fun _=>rfl),rfl⟩
end SR.JP.Perturbation
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
open WE RM zae zai
lemma ZV1 {n:ℕ}
    (p₀:zc7 za8)
    (P:Fin 3→ Fin n→ Expression) {O:Set LowJet} (hO:IsOpen O)
    (hP: ∀ k j,(P k j).zam O) (hQO:p₀.Q ⊆ O)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ p₀.U)
    (e:OpenPartialHomeomorph SM.Base SM.Base)
    (he:ContDiffOn ℝ ∞ e e.source) (hi:ContDiffOn ℝ ∞ e.symm e.target)
    (hKe:(zad K:Set SM.Base) ⊆ e.source)
    (J I:ℕ→ ℝ) (hJ: ∀ m,1≤ J m) (hI: ∀ m,1≤ I m)
    (hebound: ∀ m j,1≤ j→ j≤ m→ ∀ x∈ e.source,
      ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ J m)
    (hibound: ∀ m j,1≤ j→ j≤ m + 1→ ∀ x∈ e.target,
      ‖iteratedFDerivWithin ℝ j e.symm e.target x‖ ≤ I m):
    ∃ D:ℕ→ ℝ,(∀ m,0≤ D m)∧
      ∀ (G:Base→ Space) (hG:ContDiff ℝ ∞ G) (φ:Base→ ℝ)
        (τ ε:ℝ) (s:ℝ≥0),
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ 0≤ ε→ ε≤ 1→
      ∀ (c₀:zau za8 0 G hG φ K τ s),
      c₀.e=e→ ∀ {r ρ R:ℝ} {reference:SM.Base→ Tensor}
        (d₀:zbM c₀ r ρ R reference),p₀.Fits d₀→
      ∃ c:zau P ε G hG φ K τ s,
      ∃ d:zbM c r ρ R reference,
        (p₀.zkk P hO hP hQO D).Fits d∧c.e=e∧
        (∀ x,d.cutoff x=d₀.cutoff x)∧d.form=d₀.form:=by
  obtain ⟨D,hD,hd⟩:=zAF
    p₀.openU hO p₀.compact hQO P hP K hKU e he hi hKe
    (fun m=>p₀.B (m + zat P)) (fun m=>p₀.F (m + zat P))
    J I (fun m=>p₀.oneLEB (m + zat P))
    (fun m=>p₀.nonnegF (m + zat P)) hJ hI hebound hibound
  refine ⟨D,hD,?_⟩
  intro G hG φ τ ε s hτ hs hτs hs1 hε hε1 c₀ he₀ r ρ R reference d₀ hf
  subst e
  have hGQ:Set.MapsTo (lowJet G) p₀.U p₀.Q:=by
    simpa only [hf.domain,hf.range] using d₀.mapsJets
  have hGb (m:ℕ):WB p₀.U s (m + zat P)
      (p₀.B (m + zat P)) (lowJet G):=by
    simpa only [zk2,Nat.add_zero,hf.domain,hf.jets] using
      d₀.jetsBound (m + zat P)
  have hφb (m:ℕ) (v:Fin 2):WB p₀.U s (m + zat P)
      (p₀.F (m + zat P)) (fun x=>fderiv ℝ φ x (cvV v)):=by
    simpa only [zk2,Nat.add_zero,hf.domain,hf.phase] using
      d₀.phaseBound (m + zat P) v
  have hGO:Set.MapsTo (lowJet G) c₀.U O:=by
    intro x hx
    exact hQO (hGQ (by simpa only [hf.domain] using hx))
  have hpoly: ∀ m Z,zal
      (zbv c₀.e (zad K) c₀.supportChart) s m
      (zkR hO c₀.openU P hP hG hGO K c₀.supportU
        c₀.smoothPhase τ ε c₀.e c₀.smoothForward c₀.smoothInverse c₀.supportChart Z)≤
      ε / τ ^ zaK P * D m * zal
        (zbv c₀.e (zad K) c₀.supportChart) s (m + zat P) Z:=by
    simpa only [← hf.domain] using
      hd G φ hG c₀.smoothPhase hGQ s τ ε hτ hs hτs hs1 hε hε1 hGb hφb
  let c:=c₀.zkk P ε hO hP hGO D hD hpoly
  let d:=d₀.zkk P ε hO hP hGO D hD hpoly
    (fun _ hx=>hQO (by simpa only [hf.range] using hx))
  exact ⟨c,d,hf.zkk P ε hO hP hGO D hD hpoly hQO,rfl,
    (fun _=>rfl),rfl⟩
lemma ZVU {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k j,(P k j).zam univ)
    {F:Base→ Space} (hF:ContDiff ℝ ∞ F)
    {Ω U K:Set SM.Base} (hΩ:IsOpen Ω) (hU:IsOpen U) (hK:IsCompact K)
    (hUK:U ⊆ K) (hKΩ:K ⊆ Ω) {ξ:SM.Base} (hξ:ξ≠ 0)
    (hImm: ∀ x∈ Ω,Function.Injective
      (fderiv ℝ (F ∘ pI.symm) x))
    (hgood: ∀ x∈ Ω,Good (zak (F ∘ pI.symm) x) ξ)
    (S:Compacts Base) (hS:(zad S:Set SM.Base) ⊆ U)
    {U₀:Set Base} (hU₀:IsOpen U₀) (K₀:Compacts Base)
    (hU₀K:U₀ ⊆ K₀) (hSU₀:(S:Set Base) ⊆ U₀)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    (hphase:zaB φ=za5 ξ)
    (ψ:zah (F:=ℝ)
      (zbv (zby ξ hξ U hU) (zad S) hS))
    (Q:Tensor→L[ℝ] ℝ) {r ρ R:ℝ} {reference:SM.Base→ Tensor}
    (hmargin: ∀ x∈ U,ρ + ‖Q‖ * r≤ Q (reference x)∧
      Q (reference x)≤ R - ‖Q‖ * r):
    ∃ ρ₀:ℝ,0 < ρ₀∧ ∀ (H Pjet:ℕ→ ℝ),
      (∀ m,1≤ H m)→ (∀ m,0≤ Pjet m)→
      ∃ p:zc7 P,
      p.U=U₀∧p.O=univ∧(∀ m,0≤ p.D m)∧
      ∀ (G:Base→ Space) (hG:ContDiff ℝ ∞ G) (C₀:ℝ),
        0≤ C₀→ C₀ < ρ₀→
        SR.WE.WB univ 1 2 C₀
          ((G ∘ pI.symm) - (F ∘ pI.symm))→
        ∀ s:ℝ≥0,0 < (s:ℝ)→ s≤ 1→
        (∀ m,WB (zby ξ hξ U hU).target s m (H m)
          (zbY ((G ∘ pI.symm) ∘
            (zby ξ hξ U hU).symm)))→
        (∀ m j,j≤ m + 2→ WB U₀ 1 j
          (Pjet m / (s:ℝ) ^ (j - 2)) G)→
        ∀ τ ε:ℝ,0 < τ→ τ≤ s→ 0≤ ε→ ε≤ 1→
        ∃ c:zau P ε G hG φ S τ s,
        ∃ d:zbM c r ρ R reference,
          p.Fits d∧c.e=zby ξ hξ U hU∧
          (∀ x,d.cutoff x=ψ x)∧d.form=fun _=>Q:=by
  classical
  obtain ⟨ρ₀,hρ₀,hbase⟩:=zQb
    hF hΩ hU hK hUK hKΩ hξ hImm hgood S hS hU₀ K₀ hU₀K hSU₀ hφ hphase ψ Q hmargin
  let e:=zby ξ hξ U hU
  have hsm:=zh3 ξ hξ U hU
  have hsource:e.source ⊆ K:=hUK
  let KV:=(zbf ξ hξ) '' K
  have hKV:IsCompact KV:=hK.image (zbf ξ hξ).continuous
  have htarget:e.target ⊆ KV:=image_mono hUK
  choose J hJ hj using fun m=>zeX e.open_source isOpen_univ
    hK hsource (subset_univ K) hsm.1.contDiffOn m
  choose I hI hi using fun m=>zeX e.open_target isOpen_univ
    hKV htarget (subset_univ KV) hsm.2.contDiffOn (m + 1)
  have hJb (m j:ℕ) (_:1≤ j) (hjm:j≤ m)
      (x:SM.Base) (hx:x∈ e.source):
      ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ J m:=by
    simpa only [one_pow,one_mul] using hj m 1 zero_le_one le_rfl j hjm x hx
  have hIb (m j:ℕ) (_:1≤ j) (hjm:j≤ m + 1)
      (x:SM.Base) (hx:x∈ e.target):
      ‖iteratedFDerivWithin ℝ j e.symm e.target x‖ ≤ I m:=by
    simpa only [one_pow,one_mul] using hi m 1 zero_le_one le_rfl j hjm x hx
  refine ⟨ρ₀,hρ₀,?_⟩
  intro H Pjet hH hPjet
  obtain ⟨p₀,hpU,_hpO,_hpD,hdata⟩:=hbase H Pjet hH hPjet
  have hSp:(S:Set Base) ⊆ p₀.U:=by simpa only [hpU] using hSU₀
  obtain ⟨D,hD,ht⟩:=ZV1
    p₀ P isOpen_univ hP (subset_univ _) S hSp e hsm.1.contDiffOn hsm.2.contDiffOn
    hS J I hJ hI hJb hIb
  let p:=p₀.zkk P isOpen_univ hP (subset_univ _) D
  refine ⟨p,hpU,rfl,hD,?_⟩
  intro G hG C₀ hC₀ hCρ hclose s hs hs1 hjet hpref τ ε hτ hτs hε hε1
  obtain ⟨c₀,d₀,hfit,hce,hcut,hform⟩:=hdata G hG C₀ hC₀ hCρ hclose s hs hs1 hjet hpref τ
  obtain ⟨c,d,hfit',hce',hcut',hform'⟩:=
    ht G hG φ τ ε s hτ hs hτs hs1 hε hε1 c₀ hce d₀ hfit
  exact ⟨c,d,hfit',hce',(fun x=>(hcut' x).trans (hcut x)),hform'.trans hform⟩
end SR.JP.Perturbation
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
open WE RM zae zai
lemma ZVV {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k j,(P k j).zam univ)
    {F:Base→ Space} (hF:ContDiff ℝ ∞ F)
    (Ω U K:Fin 3→ Set SM.Base)
    (hΩ: ∀ j,IsOpen (Ω j)) (hU: ∀ j,IsOpen (U j))
    (hK: ∀ j,IsCompact (K j)) (hUK: ∀ j,U j ⊆ K j) (hKΩ: ∀ j,K j ⊆ Ω j)
    (ξ:Fin 3→ SM.Base) (hξ: ∀ j,ξ j≠ 0)
    (hImm: ∀ j x,x∈ Ω j→ Function.Injective
      (fderiv ℝ (F ∘ pI.symm) x))
    (hgood: ∀ j x,x∈ Ω j→
      Good (zak (F ∘ pI.symm) x) (ξ j))
    (S:Fin 3→ Compacts Base)
    (hS: ∀ j,(zad (S j):Set SM.Base) ⊆ U j)
    {U₀:Set Base} (hU₀:IsOpen U₀) (K₀:Compacts Base)
    (hU₀K:U₀ ⊆ K₀) (hSU₀: ∀ j,(S j:Set Base) ⊆ U₀)
    (φ:Fin 3→ Base→ ℝ) (hφ: ∀ j,ContDiff ℝ ∞ (φ j))
    (hphase: ∀ j,zaB (φ j)=za5 (ξ j))
    (ψ: ∀ j,zah (F:=ℝ)
      (zbv (zby (ξ j) (hξ j) (U j) (hU j))
        (zad (S j)) (hS j)))
    (Q:Fin 3→ Tensor→L[ℝ] ℝ) {r ρ R:ℝ}
    {reference:SM.Base→ Tensor}
    (hmargin: ∀ j x,x∈ U j→ ρ + ‖Q j‖ * r≤ Q j (reference x)∧
      Q j (reference x)≤ R - ‖Q j‖ * r):
    ∃ ρ₀:ℝ,0 < ρ₀∧ ∀ (H:Fin 3→ ℕ→ ℝ) (Pjet:ℕ→ ℝ),
      (∀ j m,1≤ H j m)→ (∀ m,0≤ Pjet m)→
      ∃ p:Fin 3→ zc7 P,
        (∀ j,(p j).U=U₀)∧(∀ j,(p j).O=univ)∧
        (∀ j m,0≤ (p j).D m)∧
      ∀ (G:Base→ Space) (_hG:ContDiff ℝ ∞ G) (C₀:ℝ),
      0≤ C₀→ C₀ < ρ₀→
      SR.WE.WB univ 1 2 C₀
        ((G ∘ pI.symm) - (F ∘ pI.symm))→
      ∀ s:ℝ≥0,0 < (s:ℝ)→ s≤ 1→
      (∀ j m,WB (zby (ξ j) (hξ j) (U j) (hU j)).target
        s m (H j m) (zbY ((G ∘ pI.symm) ∘
          (zby (ξ j) (hξ j) (U j) (hU j)).symm)))→
      (∀ m j,j≤ m + 2→ WB U₀ 1 j
        (Pjet m / (s:ℝ) ^ (j - 2)) G)→
      ∀ (τ ε r':ℝ),r'≤ r→ 0 < τ→ τ≤ s→ 0≤ ε→ ε≤ 1→
      ∃ d:zcs P ε τ s r' ρ R reference,
        d.Fits p∧d.G=G∧d.phase=φ∧d.support=S∧
        (∀ j,(d.solver j).e=zby (ξ j) (hξ j) (U j) (hU j))∧
        (∀ j x,(d.data j).cutoff x=ψ j x)∧
        (∀ j,(d.data j).form=fun _=>Q j):=by
  classical
  choose a ha hall using fun j=>ZVU
    P hP hF (hΩ j) (hU j) (hK j) (hUK j) (hKΩ j) (hξ j) (hImm j) (hgood j)
    (S j) (hS j) hU₀ K₀ hU₀K (hSU₀ j) (hφ j) (hphase j) (ψ j) (Q j) (hmargin j)
  let ρ₀:=min (a 0) (min (a 1) (a 2))
  have hρ₀:0 < ρ₀:=lt_min (ha 0) (lt_min (ha 1) (ha 2))
  have hρa (j:Fin 3):ρ₀≤ a j:=by
    fin_cases j
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ₀,hρ₀,?_⟩
  intro H Pjet hH hPjet
  choose p hpU hpO hpD hdata using fun j=>hall j (H j) Pjet (hH j) hPjet
  refine ⟨p,hpU,hpO,hpD,?_⟩
  intro G hG C₀ hC₀ hCρ hclose s hs hs1 hjet hpref τ ε r' hr hτ hτs hε hε1
  choose c d hfit he hcut hform using fun j=>hdata j G hG C₀ hC₀
    (hCρ.trans_le (hρa j)) hclose s hs hs1 (hjet j) hpref τ ε hτ hτs hε hε1
  refine ⟨{
    G:=G
    smoothG:=hG
    phase:=φ
    support:=S
    solver:=c
    data:=fun j=>(d j).zpF r' hr
  },?_,rfl,rfl,rfl,he,hcut,hform⟩
  exact fun j=>(hfit j).zpF r' hr
end SR.JP.Perturbation
end
section
open Set Manifold TopologicalSpace
open scoped ContDiff Manifold Topology NNReal
namespace SR.FS
open JP JP.Perturbation zae zai WE RM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZV5 {n:A.centers→ ℕ}
    (P: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression)
    (hP: ∀ i k j,(P i k j).zam univ)
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
    (Ω U K:A.centers→ Fin 3→ Set SM.Base)
    (hΩ: ∀ i j,IsOpen (Ω i j)) (hU: ∀ i j,IsOpen (U i j))
    (hK: ∀ i j,IsCompact (K i j))
    (hUK: ∀ i j,U i j ⊆ K i j) (hKΩ: ∀ i j,K i j ⊆ Ω i j)
    (ξ:A.centers→ Fin 3→ SM.Base) (hξ: ∀ i j,ξ i j≠ 0)
    (hImm: ∀ i j x,x∈ Ω i j→ Function.Injective
      (fderiv ℝ (sC ∘ A.zab i F) x))
    (hgood: ∀ i j x,x∈ Ω i j→
      Good (zak (sC ∘ A.zab i F) x) (ξ i j))
    (S:A.centers→ Fin 3→ Compacts JP.Base)
    (hS: ∀ i j,(zad (S i j):Set SM.Base) ⊆ U i j)
    (U₀:A.centers→ Set JP.Base) (hU₀: ∀ i,IsOpen (U₀ i))
    (K₀:A.centers→ Compacts JP.Base)
    (hU₀K: ∀ i,U₀ i ⊆ K₀ i) (hSU₀: ∀ i j,(S i j:Set JP.Base) ⊆ U₀ i)
    (φ:A.centers→ Fin 3→ JP.Base→ ℝ)
    (hφ: ∀ i j,ContDiff ℝ ∞ (φ i j))
    (hphase: ∀ i j,zaB (φ i j)=za5 (ξ i j))
    (ψ: ∀ i j,zah (F:=ℝ)
      (JP.zbv (zby (ξ i j) (hξ i j) (U i j) (hU i j))
        (zad (S i j)) (hS i j)))
    (Q:A.centers→ Fin 3→ Tensor→L[ℝ] ℝ) {r ρ R:ℝ}
    (reference:A.centers→ SM.Base→ Tensor)
    (hmargin: ∀ i j x,x∈ U i j→ ρ + ‖Q i j‖*r≤ Q i j (reference i x)∧
      Q i j (reference i x)≤ R - ‖Q i j‖*r)
    : ∃ ρ₀:ℝ,0 < ρ₀∧ ∀ (Pinput:ℕ→ ℝ),(∀ m,0≤ Pinput m)→
    ∃ p: ∀ i:A.centers,Fin 3→ zc7 (P i),
      ∀ (G:M→ Space) (_hG:ContMDiff pM sM ∞ G) (B:ℝ),
        0≤ B→ B < ρ₀→ A.WB 1 2 B (G-F)→
        ∀ s:ℝ≥0,0 < (s:ℝ)→ s≤ 1→
        (∀ m,A.za1 2 m s (Pinput m) G)→
        ∀ (τ ε r':ℝ),r'≤ r→ 0 < τ→ τ≤ s→ 0≤ ε→ ε≤ 1→
        ∃ d: ∀ i,zcs (P i) ε τ s r' ρ R (reference i),
          (∀ i,(d i).Fits (p i))∧
          (∀ i,(d i).G=A.zaj i G)∧
          (∀ i,(d i).phase=φ i)∧(∀ i,(d i).support=S i)∧
          (∀ i j,((d i).solver j).e=
            zby (ξ i j) (hξ i j) (U i j) (hU i j))∧
          (∀ i j x,((d i).data j).cutoff x=ψ i j x)∧
          (∀ i j,((d i).data j).form=fun _=>Q i j):=by
  classical
  let e:=fun i j=>zby (ξ i j) (hξ i j) (U i j) (hU i j)
  let KV:A.centers→ Fin 3→ Compacts SM.Base:=fun i j=>
    ⟨(zbf (ξ i j) (hξ i j)) '' K i j,
      (hK i j).image (zbf (ξ i j) (hξ i j)).continuous⟩
  have htarget (i j):(e i j).target ⊆ KV i j:=image_mono (hUK i j)
  choose E hE he using fun (i:A.centers) (j:Fin 3) (m:ℕ)=>
    A.Zb2 i (zh3 (ξ i j) (hξ i j) (U i j) (hU i j)).2
      (KV i j) (e i j).open_target (htarget i j) m
  choose V hV hv using fun (i:A.centers) (m:ℕ)=>
    A.zpx (V:=Space) i 2 m
  choose V₀ hV₀ hv₀ using fun i:A.centers=>A.ziW (V:=Space) i 2
  let L:ℝ:=‖sC.toContinuousLinearMap‖
  choose a ha hall using fun i:A.centers=>ZVV
    (P i) (hP i) (A.za3 i hF) (Ω i) (U i) (K i) (hΩ i) (hU i) (hK i) (hUK i) (hKΩ i)
    (ξ i) (hξ i)
    (by simpa only [A.zei] using hImm i)
    (by simpa only [A.zei] using hgood i)
    (S i) (hS i) (hU₀ i) (K₀ i) (hU₀K i) (hSU₀ i) (φ i) (hφ i) (hphase i)
    (ψ i) (Q i) (hmargin i)
  have hL₀ (i):0≤ L * V₀ i:=mul_nonneg (norm_nonneg _) (hV₀ i)
  obtain ⟨ρ₀,hρ₀,_,hρa⟩:=zgo
    (fun i:A.centers=>a i / (1 + L * V₀ i))
    (fun i=>div_pos (ha i) (by linarith [hL₀ i]))
  refine ⟨ρ₀,hρ₀,?_⟩
  intro Pinput hPinput
  let H:A.centers→ Fin 3→ ℕ→ ℝ:=fun i j m=>1 + E i j m * Pinput m
  let Pjet:A.centers→ ℕ→ ℝ:=fun i m=>L * V i m * Pinput m
  have hH (i j m):1≤ H i j m:=
    le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans (hE i j m)) (hPinput m))
  have hPjet (i m):0≤ Pjet i m:=
    mul_nonneg (mul_nonneg (norm_nonneg _) (hV i m)) (hPinput m)
  choose p _ _ _ hdata using fun i=>hall i (H i) (Pjet i) (hH i) (hPjet i)
  refine ⟨p,?_⟩
  intro G hG B hB hBρ hclose s hs hs1 hp τ ε r' hr hτ hτs hε hε1
  have hsmall (i):L * V₀ i * B < a i:=by
    have hh:=(lt_div_iff₀ (show 0 < 1 + L * V₀ i by linarith [hL₀ i])).mp
      (hBρ.trans_le (hρa i))
    nlinarith
  have hlocalClose (i):WE.WB univ 1 2 (L * V₀ i * B)
      ((A.zaj i G ∘ pI.symm) -
        (A.zaj i F ∘ pI.symm)):=by
    have hh:=(hv₀ i (G-F) 1 B zero_lt_one le_rfl hB (hG.sub hF) hclose).linear
      uniqueDiffOn_univ zero_le_one (A.zbl i (hG.sub hF)).contDiffOn
      sC.toContinuousLinearMap
    simp only [ContinuousLinearEquiv.coe_coe] at hh
    change WE.WB univ 1 2 _
      (sC ∘ A.zab i (G-F)) at hh
    have hsub:sC ∘ A.zab i (G-F)=
        (sC ∘ A.zab i G) -
          (sC ∘ A.zab i F):=by
      rw [A.zor]
      funext x
      exact map_sub sC _ _
    rw [hsub] at hh
    simpa only [A.zei,L,mul_assoc] using hh
  have hlocalJets (i j m):WE.WB (e i j).target s m (H i j m)
      (zbY ((A.zaj i G ∘ pI.symm) ∘ (e i j).symm)):=by
    have hh:=he i j m G s (Pinput m) hs hs1 (hPinput m) hG (hp m)
    apply (show WE.WB (e i j).target s m (E i j m * Pinput m)
      (zbY ((A.zaj i G ∘ pI.symm) ∘ (e i j).symm)) from
      by simpa only [A.zei] using hh).mono_const
    exact le_add_of_nonneg_left zero_le_one
  have hprefix (i m j) (hj:j≤ m+2):WE.WB (U₀ i) 1 j
      (Pjet i m / (s:ℝ)^(j-2)) (A.zaj i G):=by
    have hread:=(hv i m G s (Pinput m) hs hs1 (hPinput m) hG (hp m) j (by omega)).linear
      uniqueDiffOn_univ zero_le_one (A.zbl i hG).contDiffOn
      sC.toContinuousLinearMap
    have hcoordinate:=zeF pI
      (sC.contDiff.comp (A.zbl i hG)) hread
    have heq:(sC ∘ A.zab i G) ∘ pI=
        A.zaj i G:=by
      funext x
      have hx:=congrFun (A.zei i G) (pI x)
      simpa only [Function.comp_apply,LinearIsometryEquiv.symm_apply_apply] using hx.symm
    rw [heq] at hcoordinate
    have hjet:WE.WB univ 1 j
        (Pjet i m / (s:ℝ)^(j-2)) (A.zaj i G):=by
      simpa only [Pjet,L,mul_div_assoc,mul_assoc] using hcoordinate
    exact hjet.zcr (hU₀ i)
  choose d hfit hmap hphase' hsupp he' hcut hform using fun i:A.centers=>
    hdata i (A.zaj i G) (A.za3 i hG) (L * V₀ i * B)
      (mul_nonneg (hL₀ i) hB) (hsmall i) (hlocalClose i) s hs hs1 (hlocalJets i)
      (hprefix i) τ ε r' hr hτ hτs hε hε1
  exact ⟨d,hfit,hmap,hphase',hsupp,he',hcut,hform⟩
lemma ZV3 {n:A.centers→ ℕ}
    (P: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression)
    (hP: ∀ i k j,(P i k j).zam univ)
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
      Good (zak (sC ∘ A.zab i F) x) ((Q i).ξ j))
    (hsupport: ∀ i j,(zad (A.zan i):Set SM.Base) ⊆ U i j)
    (U₀:A.centers→ Set JP.Base) (hU₀: ∀ i,IsOpen (U₀ i))
    (K₀:A.centers→ Compacts JP.Base)
    (hU₀K: ∀ i,U₀ i ⊆ K₀ i)
    (hSU₀: ∀ i,(A.zan i:Set JP.Base) ⊆ U₀ i)
    {r ρ R:ℝ} (reference:A.centers→ SM.Base→ Tensor)
    (hmargin: ∀ i j x,x∈ U i j→
      ρ + ‖(Q i).Q j‖*r≤ (Q i).Q j (reference i x)∧
      (Q i).Q j (reference i x)≤ R - ‖(Q i).Q j‖*r)
    : ∃ ρ₀:ℝ,0 < ρ₀∧ ∀ (Pinput:ℕ→ ℝ),(∀ m,0≤ Pinput m)→
    ∃ p: ∀ i:A.centers,Fin 3→ zc7 (P i),
      ∀ (G:M→ Space) (_hG:ContMDiff pM sM ∞ G) (B:ℝ),
        0≤ B→ B < ρ₀→ A.WB 1 2 B (G-F)→
        ∀ s:ℝ≥0,0 < (s:ℝ)→ s≤ 1→
        (∀ m,A.za1 2 m s (Pinput m) G)→
        ∀ (τ ε r':ℝ),r'≤ r→ 0 < τ→ τ≤ s→ 0≤ ε→ ε≤ 1→
        ∃ d: ∀ i,zcs (P i) ε τ s r' ρ R (reference i),
          (∀ i,(d i).Fits (p i))∧
          (∀ i,(d i).G=A.zaj i G)∧
          (∀ i,(d i).phase=fun j=>
            za5 (w i j • (Q i).ξ j) ∘ pI)∧
          (∀ i,(d i).support=fun _=>A.zan i)∧
          (∀ i j,zaB ((d i).phase j)=za5 (w i j • (Q i).ξ j))∧
          (∀ i j x,x∈ ((d i).solver j).e.source→
            ((d i).data j).cutoff (((d i).solver j).e x)=A.zaY i x / w i j)∧
          (∀ i j x,x∈ ((d i).solver j).e.source→
            ((d i).data j).form (((d i).solver j).e x)=(Q i).Q j)∧
          (∀ i j,tsupport (A.zaY i) ⊆ ((d i).solver j).e.source):=by
  classical
  let ξ:=fun i j=>w i j • (Q i).ξ j
  have hξ (i j):ξ i j≠ 0:=smul_ne_zero (hw i j) ((Q i).nonzero j)
  let e:=fun i j=>zby (ξ i j) (hξ i j) (U i j) (hU i j)
  let φ:A.centers→ Fin 3→ JP.Base→ ℝ:=
    fun i j=>za5 (ξ i j) ∘ pI
  have hφ (i j):ContDiff ℝ ∞ (φ i j):=
    (za5 (ξ i j)).contDiff.comp pI.contDiff
  have hphase (i j):zaB (φ i j)=za5 (ξ i j):=by
    funext x
    change za5 (ξ i j) (pI (pI.symm x))=_
    rw [LinearIsometryEquiv.apply_symm_apply]
  let ψ:=fun i j=>A.zNm i (e i j)
    (zh3 (ξ i j) (hξ i j) (U i j) (hU i j)).2.contDiffOn
    (hsupport i j) (w i j)
  obtain ⟨ρ₀,hρ₀,hall⟩:=A.ZV5 P hP F hF Ω U K hΩ hU hK hUK hKΩ
    ξ hξ hImm (fun i j x hx=>zqg (hw i j) (hgood i j x hx))
    (fun i _=>A.zan i) hsupport U₀ hU₀ K₀ hU₀K (fun i _=>hSU₀ i)
    φ hφ hphase ψ (fun i j=>(Q i).Q j) reference hmargin
  refine ⟨ρ₀,hρ₀,?_⟩
  intro Pinput hPinput
  obtain ⟨p,hdata⟩:=hall Pinput hPinput
  refine ⟨p,?_⟩
  intro G hG B hB hBρ hclose s hs hs1 hp τ ε r' hr hτ hτs hε hε1
  obtain ⟨d,hfit,hmap,hphases,hsupp,he,hcut,hform⟩:=
    hdata G hG B hB hBρ hclose s hs hs1 hp τ ε r' hr hτ hτs hε hε1
  refine ⟨d,hfit,hmap,hphases,hsupp,?_,?_,?_,?_⟩
  · intro i j
    rw [hphases i]
    exact hphase i j
  · intro i j x hx
    have hx':x∈ (e i j).source:=by simpa only [he i j] using hx
    calc
      ((d i).data j).cutoff (((d i).solver j).e x)=ψ i j (((d i).solver j).e x):=
        hcut i j _
      _=ψ i j (e i j x):=congrArg (ψ i j)
        (congrArg (fun e:OpenPartialHomeomorph SM.Base SM.Base=>e x) (he i j))
      _=A.zaY i x / w i j:=A.Zch i (e i j)
        (zh3 (ξ i j) (hξ i j) (U i j) (hU i j)).2.contDiffOn
        (hsupport i j) (w i j) hx'
  · intro i j x _
    rw [hform i j]
  · intro i j x hx
    have hx':x∈ (e i j).source:=
      A.ZcE i (e i j) (hsupport i j) hx
    simpa only [he i j] using hx'
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae zai WE zbx
local instance XHv:NormedAddCommGroup TF:=inferInstance
local instance XHw:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XHt: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XHu: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XHx (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XHy (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZV4
    {n:A.centers→ ℕ} {nq:ℕ}
    (Pol: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression)
    (hPol: ∀ i k l,(Pol i k l).zam univ)
    (Ql:A.centers→ Fin 3→ Fin nq→ Expression)
    (hQl: ∀ i k l,(Ql i k l).zam univ)
    (hquad:A.zk6 Pol Ql)
    (hlin:A.zow Pol Ql)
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
    (Ωp:A.centers→ Set JP.Base) (hΩp: ∀ i,IsOpen (Ωp i))
    (KΩp:A.centers→ TopologicalSpace.Compacts JP.Base) (hΩpK: ∀ i,Ωp i ⊆ KΩp i)
    (hweight: ∀ i,(A.zan i:Set JP.Base) ⊆ Ωp i)
    (houter: ∀ i:A.centers,(chart (i:M)) '' tsupport (A.outer i) ⊆ Ωp i)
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
      ∀ τ δ ε:ℝ,0 < τ→ τ≤ s→ 0≤ ε→ ε≤ 1→
      τ/s+ε/τ^(max (Finset.univ.sup (fun i:A.centers=>zaK (Ql i)))
        (Finset.univ.sup (fun i:A.centers=>zaK (Pol i))))≤ η₀→ 0 < δ→ δ≤ τ→
      ∃ X:M→ Space,ContMDiff pM sM ∞ X∧
        (∀ m,A.WB τ m (B m*(δ*τ)) X)∧
        (∀ m,A.TW τ m (T m*(δ*(τ/s+ε/τ^(max (Finset.univ.sup (fun i:A.centers=>zaK (Ql i)))
            (Finset.univ.sup (fun i:A.centers=>zaK (Pol i)))))^(q+1)+δ^3/τ))
          (A.zcK Pol ε (G+X)-A.zcK Pol ε G-δ^2 • H)):=by
  classical
  obtain ⟨ρd,hρd,halldata⟩:=A.ZV3 Ql hQl F hF Q w hw Ω U K
    hΩ hU hK hUK hKΩ hImm hgood hsupport U₀ hU₀ K₀ hU₀K hSU₀
    (fun i=>A.zaw i reference) hmargin
  obtain ⟨p,hdata⟩:=halldata P hP
  have hzero:A.WB 1 2 0 (F-F):=by
    simp only [sub_self]
    intro i
    have he:localize (i:M) (A.weight i) (0:M→ Space)=
        (fun _:JP.Base=>(0:Space)):=by
      funext x
      simp [localize]
    rw [he]
    exact zdF (univ:Set JP.Base) 1 2
  obtain ⟨d₀,_,_,hphase₀,_,hlinear₀,_,_,_⟩:=hdata F hF 0 le_rfl hρd hzero
    1 zero_lt_one le_rfl hPF 1 0 r₁ le_rfl zero_lt_one le_rfl le_rfl zero_le_one
  have hφ₀:(fun a:A.centers × Fin 3=>A.zdX d₀ a.1 a.2)=
      A.zej Q w:=by
    funext a
    unfold zdX zej
    rw [hphase₀ a.1]
  have hgoodQ': ∀ k l x,x∈ (zad
      (A.zcT (fun a:A.centers × Fin 3=>tsupport (A.weight a.1))
        (fun a=>isClosed_tsupport (A.weight a.1)) k l):Set SM.Base)→
      Good (RM.zak (sC ∘ A.zab k F) x)
        (zaz (zaB (A.zc8
          (fun a:A.centers × Fin 3=>A.zdX d₀ a.1 a.2) k l)) x):=by
    simpa only [hφ₀] using hgoodQ
  obtain ⟨r,D₀,hr,hD₀,hDr,hsmall⟩:=A.ZLZ Pol hPol Ql hQl hquad hlin
    F hF hr₁ hρ reference href p d₀ Q w hw hlinear₀ hImmQ hgoodQ' Ωp hΩp KΩp hΩpK hweight houter P hP q
  refine ⟨r,hr,?_⟩
  intro C hC
  obtain ⟨ρs,η₀,B,T,hρs,hη₀,hη₁,hB,hT,hstep⟩:=hsmall C hC
  refine ⟨min ρd ρs,η₀,B,T,lt_min hρd hρs,hη₀,hη₁,hB,hT,?_⟩
  intro G hG b hb hbr hclose s hs hs1 hp H hH hsym hnear hHC τ δ ε hτ hτs hε hε1 hη hδ hδτ
  have hrealize:=hstep G hG b hb (hbr.trans_le (min_le_right _ _)) hclose
    s hs hs1 hp H hH hsym hnear hHC
  obtain ⟨d,hfit,hmap,hphase,hsupport',_,hcut,hform,hsup⟩:=
    hdata G hG b hb (hbr.trans_le (min_le_left _ _)) hclose s hs hs1 hp τ ε (D₀*r) hDr hτ hτs hε hε1
  have hph (i):(d i).phase=(d₀ i).phase:=(hphase i).trans (hphase₀ i).symm
  have hK' (i j):(zad ((d i).support j):Set SM.Base) ⊆
      (zad (A.zan i):Set SM.Base):=by
    rw [hsupport' i]
  exact hrealize τ δ ε hτ hτs hε hε1 hη hδ hδτ d hfit hph hmap hcut hform hsup hK'
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae zai WE zbx
local instance XdM:NormedAddCommGroup TF:=inferInstance
local instance XdN:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XdK: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XdL: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XdO (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XdP (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZoV
    {n:A.centers→ ℕ}
    (Pol: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression)
    (hPol: ∀ i k l,(Pol i k l).zam univ)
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
    : ∃ loss:ℕ,∀ (P:ℕ→ ℝ),(∀ m,0≤ P m)→
    (∀ m,A.za1 2 m 1 (P m) F)→ ∀ q:ℕ,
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
      ∀ τ δ ε:ℝ,0 < τ→ τ≤ s→ 0≤ ε→ ε≤ 1→ τ/s+ε/τ^loss≤ η₀→ 0 < δ→ δ≤ τ→
      ∃ X:M→ Space,ContMDiff pM sM ∞ X∧
        (∀ m,A.WB τ m (B m*(δ*τ)) X)∧
        (∀ m,A.TW τ m (T m*(δ*(τ/s+ε/τ^loss)^(q+1)+δ^3/τ))
          (A.zcK Pol ε (G+X)-A.zcK Pol ε G-δ^2 • H)):=by
  obtain ⟨Ql,hQl,hquad,hlin⟩:=A.zXO Pol hPol
  obtain ⟨Ωp,KΩp,hΩp,hΩpK,hweight,houter⟩:=A.zKU
  refine ⟨max (Finset.univ.sup (fun i:A.centers=>zaK (Ql i)))
    (Finset.univ.sup (fun i:A.centers=>zaK (Pol i))),?_⟩
  intro P hP hPF q
  obtain ⟨d⟩:=A.zKV F hF Q hImm hgood
    (fun i=>A.zaw i reference)
    (fun i=>(A.zkg i href).continuous) hpos
  apply A.ZV4 Pol hPol Ql hQl hquad hlin F hF Q w hw d.Ω d.U d.K
    d.openΩ d.openU d.compactK d.UK d.KΩ d.immersion d.good d.support
    d.U₀ d.openU₀ d.K₀ d.U₀K₀ d.supportU₀ d.r_pos d.ρ_pos reference href d.margin
    ?_ hgoodQ Ωp hΩp KΩp hΩpK hweight houter P hP hPF q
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
local instance Xr6:NormedAddCommGroup TF:=inferInstance
local instance Xr7:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xr4: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xr5: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xr8 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xr9 (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZKz (d:zaI g F)
    {n:d.A.centers→ ℕ}
    (Pol: ∀ i:d.A.centers,Fin 3→ Fin (n i)→ Expression)
    (hPol: ∀ i k l,(Pol i k l).zam univ)
    (hF:ContMDiff pM sM ∞ F):
    ∃ loss:ℕ,∀ (P:ℕ→ ℝ),(∀ m,0≤ P m)→
    (∀ m,d.A.za1 2 m 1 (P m) F)→ ∀ q:ℕ,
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
      ∀ τ δ ε:ℝ,0 < τ→ τ≤ s→ 0≤ ε→ ε≤ 1→ τ/s+ε/τ^loss≤ η₀→ 0 < δ→ δ≤ τ→
      ∃ X:M→ Space,ContMDiff pM sM ∞ X∧
        (∀ m,d.A.WB τ m (B m*(δ*τ)) X)∧
        (∀ m,d.A.TW τ m (T m*(δ*(τ/s+ε/τ^loss)^(q+1)+δ^3/τ))
          (d.A.zcK Pol ε (G+X)-d.A.zcK Pol ε G-δ^2 • H)):=by
  exact d.A.ZoV Pol hPol F hF d.Q d.w
    (fun i j=>(d.weight_pos i j).ne') d.immersion d.pure_good g.inner
    g.contMDiff d.metric_positive d.quadratic_good
end zaI
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation
local instance Xbl:NormedAddCommGroup TF:=inferInstance
local instance Xbm:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xbj: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xbk: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xbn (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xbo (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M) {n:A.centers→ ℕ}
public def zh5
    (P:(i:A.centers)→ Fin 3→ Fin (n i)→ Expression) (ε δ:ℝ)
    (γ: ∀ x:M,CT x) (G:M→ Space): ∀ x:M,CT x:=
  (δ^2)⁻¹ • (γ-A.zcK P ε G)-γ
public def zsJ
    (P:(i:A.centers)→ Fin 3→ Fin (n i)→ Expression) (ε δ δ':ℝ)
    (γ: ∀ x:M,CT x) (G:M→ Space): ∀ x:M,CT x:=
  (δ^2)⁻¹ • (γ-A.zcK P ε G-δ'^2 • γ)
omit [CompactSpace M] in
lemma ZcL
    (P:(i:A.centers)→ Fin 3→ Fin (n i)→ Expression) (ε δ δ':ℝ)
    (γ: ∀ x:M,CT x) (G:M→ Space):
    A.zsJ P ε δ δ' γ G=
      γ+A.zh5 P ε δ γ G-(δ'^2/δ^2) • γ:=by
  funext x
  ext v w
  change (δ^2)⁻¹*(γ x v w-A.zcK P ε G x v w-δ'^2*γ x v w)=
    γ x v w+((δ^2)⁻¹*(γ x v w-A.zcK P ε G x v w)-γ x v w)-
      (δ'^2/δ^2)*γ x v w
  ring
lemma zMH
    {P:(i:A.centers)→ Fin 3→ Fin (n i)→ Expression}
    (hP: ∀ i k l,(P i k l).zam univ) {ε δ:ℝ}
    {γ: ∀ x:M,CT x}
    (hγ:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (γ x)))
    {G:M→ Space} (hG:ContMDiff pM sM ∞ G):
    ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (A.zh5 P ε δ γ G x)):=
  (((hγ.sub_section (A.zrk hP hG ε)).const_smul_section).sub_section hγ)
lemma ZcM
    {P:(i:A.centers)→ Fin 3→ Fin (n i)→ Expression}
    (hP: ∀ i k l,(P i k l).zam univ) {ε δ δ':ℝ}
    {γ: ∀ x:M,CT x}
    (hγ:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (γ x)))
    {G:M→ Space} (hG:ContMDiff pM sM ∞ G):
    ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (A.zsJ P ε δ δ' γ G x)):=
  ((hγ.sub_section (A.zrk hP hG ε)).sub_section
    (hγ.const_smul_section (a:=δ'^2))).const_smul_section
omit [CompactSpace M] in
lemma ZGy
    (P:(i:A.centers)→ Fin 3→ Fin (n i)→ Expression) (ε:ℝ)
    {F:M→ Space} (hF:ContMDiff pM sM ∞ F)
    {δ:ℝ} (hδ:δ≠ 0) (hδ1:δ^2≤ 1):
    A.zh5 P ε δ (zaA F) (Real.sqrt (1-δ^2) • F)=
      (-(δ^2)⁻¹) • A.zen P ε (Real.sqrt (1-δ^2) • F):=by
  unfold zh5 zcK
  rw [zr9 hF,Real.sq_sqrt (sub_nonneg.mpr hδ1)]
  funext x
  ext v w
  change (δ^2)⁻¹*(zaA F x v w-
    ((1-δ^2)*zaA F x v w+
      A.zen P ε (Real.sqrt (1-δ^2) • F) x v w))-zaA F x v w=
        -(δ^2)⁻¹*A.zen P ε (Real.sqrt (1-δ^2) • F) x v w
  field_simp
  ring
lemma ZGx
    {P:(i:A.centers)→ Fin 3→ Fin (n i)→ Expression}
    (hP: ∀ i k l,(P i k l).zam univ)
    {ε δ δ' s C:ℝ} {m:ℕ} (hδ:δ≠ 0) (hδ':δ'≠ 0)
    {γ: ∀ x:M,CT x}
    (hγ:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (γ x)))
    {G G':M→ Space} (hG:ContMDiff pM sM ∞ G)
    (hG':ContMDiff pM sM ∞ G')
    (hb:A.TW s m C
      (A.zcK P ε G'-A.zcK P ε G-
        δ^2 • A.zsJ P ε δ δ' γ G)):
    A.TW s m (C/δ'^2) (A.zh5 P ε δ' γ G'):=by
  have he:A.zh5 P ε δ' γ G'=
      (-(δ'^2)⁻¹) • (A.zcK P ε G'-A.zcK P ε G-
        δ^2 • A.zsJ P ε δ δ' γ G):=by
    funext x
    ext v w
    change (δ'^2)⁻¹*(γ x v w-A.zcK P ε G' x v w)-γ x v w=
      -(δ'^2)⁻¹*(A.zcK P ε G' x v w-A.zcK P ε G x v w-
        δ^2*((δ^2)⁻¹*(γ x v w-A.zcK P ε G x v w-δ'^2*γ x v w)))
    field_simp
    ring
  have hT:=A.ZcM (ε:=ε) (δ:=δ) (δ':=δ') hP hγ hG
  have hsmooth:=((A.zrk hP hG' ε).sub_section
    (A.zrk hP hG ε)).sub_section
      (hT.const_smul_section (a:=δ^2))
  have hh:=A.ziV hsmooth hb (-(δ'^2)⁻¹)
  rw [← he] at hh
  convert hh using 1
  rw [abs_neg,abs_of_pos (inv_pos.mpr (sq_pos_of_ne_zero hδ'))]
  ring
lemma ZJO
    {P:(i:A.centers)→ Fin 3→ Fin (n i)→ Expression}
    (hP: ∀ i k l,(P i k l).zam univ)
    {ε δ δ' s A₀ B₀:ℝ} {m:ℕ} (hδ:0 < δ) (hδ':0≤ δ')
    (hδδ:δ'≤ δ) (hs:0≤ s) (hA₀:0≤ A₀)
    {γ: ∀ x:M,CT x}
    (hγ:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (γ x)))
    {G:M→ Space} (hG:ContMDiff pM sM ∞ G)
    (hγb:A.TW s m A₀ γ)
    (hDb:A.TW s m B₀ (A.zh5 P ε δ γ G)):
    A.TW s m (2*A₀+B₀) (A.zsJ P ε δ δ' γ G):=by
  have hr:0≤ δ'^2/δ^2:=div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hr1:δ'^2/δ^2≤ 1:=(div_le_one (sq_pos_of_pos hδ)).2 (by nlinarith)
  have hscaled:=A.ziV hγ hγb (δ'^2/δ^2)
  have hscaled':A.TW s m A₀ ((δ'^2/δ^2) • γ):=by
    intro i
    apply (hscaled i).mono_const
    rw [abs_of_nonneg hr]
    exact mul_le_of_le_one_left hA₀ hr1
  have hD:=A.zMH (ε:=ε) (δ:=δ) hP hγ hG
  have hsum:=A.zia hγ hD hs hγb hDb
  have hsub:=A.zx3 (hγ.add_section hD)
    (hγ.const_smul_section (a:=δ'^2/δ^2)) hs hsum hscaled'
  rw [A.ZcL]
  convert hsub using 1
  ring
omit [CompactSpace M] in
lemma ZJP
    (P:(i:A.centers)→ Fin 3→ Fin (n i)→ Expression) (ε δ δ':ℝ)
    (γ: ∀ x:M,CT x) (G:M→ Space)
    (x:JP.Base) {a b:ℝ}
    (hD:‖A.zaC (A.zh5 P ε δ γ G) x‖ ≤ a)
    (hγ:‖A.zaC γ x‖ ≤ b):
    ‖A.zaC (A.zsJ P ε δ δ' γ G) x-A.zaC γ x‖ ≤
      a+(δ'^2/δ^2)*b:=by
  rw [A.ZcL,A.zq4,A.zPH,A.zHc]
  change ‖(A.zaC γ x+A.zaC (A.zh5 P ε δ γ G) x-
    (δ'^2/δ^2) • A.zaC γ x)-A.zaC γ x‖ ≤ _
  have he:(A.zaC γ x+A.zaC (A.zh5 P ε δ γ G) x-
    (δ'^2/δ^2) • A.zaC γ x)-A.zaC γ x=
    A.zaC (A.zh5 P ε δ γ G) x-
      (δ'^2/δ^2) • A.zaC γ x:=by abel
  rw [he]
  calc
    _≤ ‖A.zaC (A.zh5 P ε δ γ G) x‖+
        ‖(δ'^2/δ^2) • A.zaC γ x‖ :=norm_sub_le _ _
    _=‖A.zaC (A.zh5 P ε δ γ G) x‖+
        (δ'^2/δ^2)*‖A.zaC γ x‖ :=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
    _≤ _:=add_le_add hD (mul_le_mul_of_nonneg_left hγ
      (div_nonneg (sq_nonneg _) (sq_nonneg _)))
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation WE
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma ZiX {X:M→ Space} {τ C:ℝ} {m:ℕ}
    (hτ:0 < τ) (hτ1:τ≤ 1) (hC:0≤ C)
    (hX:A.WB τ m C X):A.WB 1 m (C/τ^m) X:=by
  intro i j hj x hx
  simp only [one_pow,one_mul]
  exact ((hX i).zgn hτ hj hx).trans
    (div_le_div_of_nonneg_left hC (pow_pos hτ _)
      (pow_le_pow_of_le_one hτ.le hτ1 hj))
lemma ZJ9 {n:A.centers→ ℕ}
    {Pol: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression}
    (hPol: ∀ i k l,(Pol i k l).zam univ)
    {γ: ∀ x:M,CT x}
    (hγ:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (γ x)))
    {F G X:M→ Space} (hF:ContMDiff pM sM ∞ F)
    (hG:ContMDiff pM sM ∞ G) (hX:ContMDiff pM sM ∞ X)
    {s τ δ δ' ε c:ℝ} (hs:0 < s) (hτ:0 < τ) (hτs:τ≤ s) (hτ1:τ≤ 1)
    (hδ:0 < δ) (hδ':0 < δ')
    (P B E:ℕ→ ℝ) (hP: ∀ m,0≤ P m) (hB: ∀ m,0≤ B m)
    (hclose:A.WB 1 2 c (G-F))
    (hmap: ∀ m,A.za1 2 m s (P m) G)
    (hinc: ∀ m,A.WB τ m (B m*(δ*τ)) X)
    (herr: ∀ m,A.TW τ m (E m)
      (A.zcK Pol ε (G+X)-A.zcK Pol ε G-
        δ^2 • A.zsJ Pol ε δ δ' γ G)):
    A.WB 1 2 (c+B 2*δ/τ) (G+X-F)∧
    (∀ m,A.za1 2 m τ (P 0+P m+B (2+m)*δ/τ) (G+X))∧
    (∀ m,A.TW τ m (E m/δ'^2)
      (A.zh5 Pol ε δ' γ (G+X))):=by
  have htC (m:ℕ):0≤ B m*(δ*τ):=mul_nonneg (hB m) (mul_nonneg hδ.le hτ.le)
  have hcX:=A.ZiX hτ hτ1 (htC 2) (hinc 2)
  have hcX':A.WB 1 2 (B 2*δ/τ) X:=by
    convert hcX using 1
    field_simp
  have hc:=A.zhE (hG.sub hF) hX zero_le_one hclose hcX'
  have heq:G+X-F=(G-F)+X:=by abel
  rw [heq]
  refine ⟨hc,?_,?_⟩
  · intro m
    have hx:=A.zym hτ hτ1 (htC (2+m)) (hinc (2+m))
    have hx':A.za1 2 m τ (B (2+m)*δ/τ) X:=by
      convert hx using 1
      field_simp
    have hm:=A.zxK hG hX (hmap 0) (hmap m) hx'
      hs hτ.le hτs (hP 0) (hP m)
    intro i j hj x
    exact (hm i j hj x).trans (by
      have hr:τ/s≤ 1:=(div_le_one hs).2 hτs
      have hh:=mul_le_of_le_one_left (hP m) hr
      linarith)
  · intro m
    exact A.ZGx hPol hδ.ne' hδ'.ne'
      hγ hG (hG.add hX) (herr m)
end SmoothingAtlas
end SR.FS
end
section
namespace SR.zgC
public def zfS (j:ℕ):ℝ:=(1/4)*(6/5:ℝ)^j
public def zhz (σ:ℝ) (steps j:ℕ):ℝ:=(j:ℝ)*σ/(steps:ℝ)
lemma Zkd (j:ℕ):0 < zfS j:=by
  unfold zfS
  positivity
lemma zRd:zfS 0=1/4:=by
  simp [zfS]
lemma zCr (j:ℕ):
    zfS (j+1)=(6/5)*zfS j:=by
  simp only [zfS,pow_succ]
  ring
lemma zRc (j:ℕ):1/4≤ zfS j:=by
  induction j with
  | zero=>rw [zRd]
  | succ j ih=>rw [zCr]; linarith
lemma ZvV (R N:ℕ):
    ∃ steps:ℕ,1≤ steps∧(N:ℝ)+R+1 < 2*zfS steps:=by
  obtain ⟨j,hj⟩:=exists_nat_gt (10*((N:ℝ)+R+1))
  have hpow:1+(j:ℝ)/5≤ (6/5:ℝ)^j:=by
    have h:=one_add_mul_le_pow (a:=(1/5:ℝ)) (by norm_num) j
    rw [show 1 + (j:ℝ) / 5=1 + (j:ℝ) * (1 / 5) by ring,
        show (6 / 5:ℝ) ^ j=(1 + 1 / 5) ^ j by norm_num]
    exact h
  refine ⟨j+1,by omega,?_⟩
  rw [zCr]
  have hp:0 < (6/5:ℝ)^j:=by positivity
  dsimp [zfS]
  nlinarith
lemma ZwX (R N L:ℕ) (hL:N+R < L) (p p₁:ℝ):
    ∃ σ:ℝ,0 < σ∧σ < 1∧σ*(p₁+2) < 1∧σ*p < 1/2∧
      σ < 1/16∧(L:ℝ)-R-σ*p₁ > N:=by
  have hgap:0 < (L:ℝ)-R-N:=by
    have hh:(N:ℝ)+R < L:=by exact_mod_cast hL
    linarith
  obtain ⟨η₁,hη₁,_,hb₁⟩:=zbr.zdK (p₁+2) 1 1
    zero_lt_one zero_lt_one
  obtain ⟨η₂,hη₂,_,hb₂⟩:=zbr.zdK p 1 (1/2)
    zero_lt_one (by norm_num)
  obtain ⟨η₃,hη₃,_,hb₃⟩:=zbr.zdK p₁ 1
    ((L:ℝ)-R-N) zero_lt_one hgap
  let η:=min (1/32) (min η₁ (min η₂ η₃))
  have hη:0 < η:=lt_min (by norm_num) (lt_min hη₁ (lt_min hη₂ hη₃))
  let σ:=η/2
  have hσ:0 < σ:=half_pos hη
  have hση:σ < η:=half_lt_self hη
  have hσ32:σ < 1/32:=hση.trans_le (min_le_left _ _)
  have hσ₁:σ < η₁:=hση.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hσ₂:σ < η₂:=hση.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hσ₃:σ < η₃:=hση.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have h₁:=hb₁ σ hσ hσ₁
  have h₂:=hb₂ σ hσ hσ₂
  have h₃:=hb₃ σ hσ hσ₃
  simp only [Real.rpow_one] at h₁ h₂ h₃
  refine ⟨σ,hσ,by linarith,by linarith,by linarith,by linarith,by linarith⟩
lemma zxG {σ:ℝ} (hσ:0 < σ) {steps j:ℕ}
    (hs:1≤ steps) (hj:j≤ steps):
    0≤ zhz σ steps j∧zhz σ steps j≤ σ:=by
  have hs':0 < (steps:ℝ):=by exact_mod_cast (by omega:0 < steps)
  have hj':(j:ℝ)≤ steps:=by exact_mod_cast hj
  unfold zhz
  constructor
  · positivity
  · apply (div_le_iff₀ hs').mpr
    nlinarith
lemma Zfe {σ:ℝ} {steps j:ℕ}:
    zhz σ steps (j+1)-zhz σ steps j=σ/(steps:ℝ):=by
  simp only [zhz,Nat.cast_add,Nat.cast_one]
  ring
lemma ZRo {σ:ℝ} (hσ:0 < σ) (hσsmall:σ < 1/16)
    {steps j:ℕ} (hs:1≤ steps) (hj:j < steps):
    0 < 3*zfS j-zhz σ steps (j+1)-2*zfS (j+1)∧
    0 < zfS j-2*zhz σ steps (j+1)∧
    0 < min (σ/(steps:ℝ)) (1/2):=by
  have he:=(zxG hσ hs (Nat.succ_le_of_lt hj)).2
  have hd:=zRc j
  have hs':0 < (steps:ℝ):=by exact_mod_cast (by omega:0 < steps)
  rw [zCr]
  refine ⟨by linarith,by linarith,lt_min (div_pos hσ hs') (by norm_num)⟩
lemma XiK {κ:ℝ} (hκ:0 < κ) (j:ℕ):
    ∃ q:ℕ,zfS j+κ*q > 2*zfS (j+1):=by
  obtain ⟨q,hq⟩:=exists_nat_gt ((2*zfS (j+1)-zfS j)/κ)
  refine ⟨q,?_⟩
  have hh:=(div_lt_iff₀ hκ).mp hq
  nlinarith
lemma XEs {σ p z:ℝ} (hσ:0 < σ) (hp:0≤ p)
    (hσp:σ*p < 1/2) (hz:0 < z) (hz1:z≤ 1)
    {steps j:ℕ} (hs:1≤ steps) (hj:j < steps):
    z^(zhz σ steps (j+1))/z^(zhz σ steps j)+
      z/(z^(zhz σ steps (j+1)))^p≤
        2*z^(min (σ/(steps:ℝ)) (1/2)):=by
  let κ:=min (σ/(steps:ℝ)) (1/2)
  have hscale:=(zxG hσ hs (Nat.succ_le_of_lt hj)).2
  have hgap:κ≤ 1-zhz σ steps (j+1)*p:=by
    have hm:=mul_le_mul_of_nonneg_right hscale hp
    have hk:κ≤ 1/2:=min_le_right _ _
    linarith
  have hfirst:z^(σ/(steps:ℝ))≤ z^κ:=
    Real.rpow_le_rpow_of_exponent_ge hz hz1 (min_le_left _ _)
  have hsecond:z^(1-zhz σ steps (j+1)*p)≤ z^κ:=
    Real.rpow_le_rpow_of_exponent_ge hz hz1 hgap
  rw [← Real.rpow_sub hz,Zfe,← Real.rpow_mul hz.le]
  have hratio (a:ℝ):z/z^a=z^(1-a):=by
    rw [Real.rpow_sub hz,Real.rpow_one]
  rw [hratio]
  linarith
lemma Xt6 {d d' b κ C e:ℝ} {q:ℕ}
    (hC:0≤ C) (he:0 < e)
    (ha:0 < d+κ*q-2*d') (hb:0 < 3*d-b-2*d'):
    ∃ ζ:ℝ,0 < ζ∧ζ≤ 1∧ ∀ z:ℝ,0 < z→ z < ζ→
      ∀ η:ℝ,0≤ η→ η≤ 2*z^κ→
      (C*(z^d*η^q+(z^d)^3/z^b))/(z^d')^2 < e:=by
  obtain ⟨ζ₁,hζ₁,hζ₁1,h₁⟩:=zbr.zdK
    (C*2^q) (d+κ*q-2*d') (e/2) ha (half_pos he)
  obtain ⟨ζ₂,hζ₂,_,h₂⟩:=zbr.zdK
    C (3*d-b-2*d') (e/2) hb (half_pos he)
  refine ⟨min ζ₁ ζ₂,lt_min hζ₁ hζ₂,(min_le_left _ _).trans hζ₁1,?_⟩
  intro z hz hzζ η hη hηb
  have hpa:z^d*(z^κ)^q/(z^d')^2=z^(d+κ*q-2*d'):=by
    simpa only [Real.rpow_zero,div_one,Real.rpow_natCast,sub_zero] using
      zbr.zGy hz d κ 0 (q:ℝ) d'
  have hpb:=zbr.zOJ hz d b d'
  have hbound:(C*(z^d*η^q+(z^d)^3/z^b))/(z^d')^2≤
      (C*2^q)*z^(d+κ*q-2*d')+C*z^(3*d-b-2*d'):=by
    calc
      _≤ (C*(z^d*(2*z^κ)^q+(z^d)^3/z^b))/(z^d')^2:=by
        gcongr
      _=(C*2^q)*(z^d*(z^κ)^q/(z^d')^2)+
          C*(((z^d)^3/z^b)/(z^d')^2):=by rw [mul_pow]; ring
      _=_:=by rw [hpa,hpb]
  exact hbound.trans_lt (by
    have h₁':=h₁ z hz (hzζ.trans_le (min_le_left _ _))
    have h₂':=h₂ z hz (hzζ.trans_le (min_le_right _ _))
    linarith)
end SR.zgC
end
section
namespace SR.zgC
lemma ZGK {z d d' b κ a η C:ℝ} {q:ℕ}
    (hz:0 < z) (hz1:z≤ 1) (hC:0≤ C) (hη:0≤ η)
    (hηb:η≤ 2*z^κ)
    (ha:a≤ d+κ*q-2*d') (hb:a≤ 3*d-b-2*d'):
    (C*(z^d*η^q+(z^d)^3/z^b))/(z^d')^2≤ C*(2^q+1)*z^a:=by
  have hpa:z^d*(z^κ)^q/(z^d')^2=z^(d+κ*q-2*d'):=by
    simpa only [Real.rpow_zero,div_one,Real.rpow_natCast,sub_zero] using
      zbr.zGy hz d κ 0 (q:ℝ) d'
  have hpb:=zbr.zOJ hz d b d'
  calc
    _≤ (C*(z^d*(2*z^κ)^q+(z^d)^3/z^b))/(z^d')^2:=by gcongr
    _=C*2^q*z^(d+κ*q-2*d')+C*z^(3*d-b-2*d'):=by
      rw [mul_pow]
      calc
        _=(C*2^q)*(z^d*(z^κ)^q/(z^d')^2)+C*(((z^d)^3/z^b)/(z^d')^2):=by ring
        _=_:=by rw [hpa,hpb]
    _≤ C*2^q*z^a+C*z^a:=add_le_add
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hz hz1 ha)
        (mul_nonneg hC (pow_nonneg (by norm_num) _)))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hz hz1 hb) hC)
    _=_:=by ring
lemma ZRn {z b b':ℝ} {loss:ℕ}
    (hz:0 < z) (hz1:z≤ 1):
    z^b'/z^b+z/(z^b')^loss≤ 2*z^(min (b'-b) (1-b'*loss)):=by
  have hfirst:z^b'/z^b=z^(b'-b):=(Real.rpow_sub hz _ _).symm
  have hsecond:z/(z^b')^loss=z^(1-b'*(loss:ℝ)):=by
    rw [← Real.rpow_natCast,← Real.rpow_mul hz.le,Real.rpow_sub hz,Real.rpow_one]
  rw [hfirst,hsecond]
  have h₁:=Real.rpow_le_rpow_of_exponent_ge hz hz1
    (min_le_left (b'-b) (1-b'*loss))
  have h₂:=Real.rpow_le_rpow_of_exponent_ge hz hz1
    (min_le_right (b'-b) (1-b'*loss))
  linarith
end SR.zgC
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation WE zgC
local instance XEn:NormedAddCommGroup TF:=inferInstance
local instance XEo:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XEl: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XEm: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XEp (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XEq (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZKy (data:zaI g F)
    {n:data.A.centers→ ℕ}
    (Pol: ∀ i:data.A.centers,Fin 3→ Fin (n i)→ Expression)
    (hPol: ∀ i k l,(Pol i k l).zam univ)
    (hF:ContMDiff pM sM ∞ F):
    ∃ loss:ℕ,∀ (b b' d d' a u:ℝ),0≤ b→ b < b'→ b'*(loss:ℝ) < 1→
      2*b' < d→ d < d'→ 2*d' < 3*d-b'→ 0 < a→ 0 < u→
    ∀ (P D:ℕ→ ℝ) (L:ℝ),(∀ m,0≤ P m)→ (∀ m,0≤ D m)→ 0≤ L→
      (∀ m,data.A.za1 2 m 1 (P m) F)→
    ∃ (a' η L':ℝ) (P' D':ℕ→ ℝ),0 < a'∧0 < η∧η≤ 1∧0≤ L'∧
      (∀ m,0≤ P' m)∧(∀ m,0≤ D' m)∧
    ∀ z:ℝ,0 < z→ z < η→ ∀ G:M→ Space,
      ContMDiff pM sM ∞ G→
      data.A.WB 1 3 (L*z^u) (G-F)→
      (∀ m,data.A.za1 2 m (z^b) (P m) G)→
      (∀ m,data.A.TW (z^b) m (D m*z^a)
        (data.A.zh5 Pol z (z^d) g.inner G))→
      ∃ G':M→ Space,ContMDiff pM sM ∞ G'∧
        data.A.WB 1 3 (L'*z^(min u (d-2*b'))) (G'-F)∧
        (∀ m,data.A.za1 2 m (z^b') (P' m) G')∧
        (∀ m,data.A.TW (z^b') m (D' m*z^a')
          (data.A.zh5 Pol z (z^d') g.inner G')):=by
  classical
  obtain ⟨loss,hstep⟩:=data.ZKz Pol hPol hF
  refine ⟨loss,?_⟩
  intro b b' d d' a u hb hbb hloss hbd2 hdd hcubic ha hu P D L hP hD hL hPF
  have hbd:b' < d:=by linarith
  let κ:ℝ:=min (b'-b) (1-b'*(loss:ℝ))
  have hκ:0 < κ:=lt_min (sub_pos.mpr hbb) (sub_pos.mpr hloss)
  obtain ⟨q,hq⟩:=exists_nat_gt ((2*d'-d)/κ)
  have hlinear:0 < d+κ*(q+1)-2*d':=by
    have hh:=(div_lt_iff₀ hκ).mp hq
    nlinarith
  let a':=min (d+κ*(q+1)-2*d') (3*d-b'-2*d')
  have ha':0 < a':=lt_min hlinear (by linarith)
  choose K hK hKg using fun m=>data.A.zlW data.A.zap
    data.A.zb1 m g.contMDiff
  let C:ℕ→ ℝ:=fun m=>1+2*K m+D m
  have hC (m:ℕ):1≤ C m:=by
    dsimp [C]
    linarith [hK m,hD m]
  obtain ⟨r,hr,hprof⟩:=hstep P hP hPF q
  obtain ⟨ρ,η₀,B,T,hρ,hη₀,hη₀1,hB,hT,hsolve⟩:=hprof C hC
  obtain ⟨η₁,hη₁,_,h₁⟩:=zbr.zdK L u ρ hu hρ
  obtain ⟨η₂,hη₂,_,h₂⟩:=zbr.zdK (D 0) a (r/4) ha (by positivity)
  obtain ⟨η₃,hη₃,_,h₃⟩:=zbr.zdK (K 0) (2*d'-2*d)
    (r/4) (by linarith) (by positivity)
  obtain ⟨η₄,hη₄,_,h₄⟩:=zbr.zdK 2 κ η₀ hκ hη₀
  let η:=min 1 (min η₁ (min η₂ (min η₃ η₄)))
  have hη:0 < η:=lt_min zero_lt_one (lt_min hη₁ (lt_min hη₂ (lt_min hη₃ hη₄)))
  let P':ℕ→ ℝ:=fun m=>P 0+P m+B (2+m)
  let D':ℕ→ ℝ:=fun m=>T m*(2^(q+1)+1)
  refine ⟨a',η,L+B 3,P',D',ha',hη,min_le_left _ _,add_nonneg hL (hB 3),
    fun m=>add_nonneg (add_nonneg (hP 0) (hP m)) (hB (2+m)),
    fun m=>mul_nonneg (hT m) (by positivity),?_⟩
  intro z hz hzη G hG hclose hmap hdefect
  have hclose2:data.A.WB 1 2 (L*z^u) (G-F):=
    fun i=>(hclose i).zaH (by omega)
  have hz1:z≤ 1:=hzη.le.trans (min_le_left _ _)
  have hzη₁:z < η₁:=hzη.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hzη₂:z < η₂:=hzη.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hzη₃:z < η₃:=hzη.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hzη₄:z < η₄:=hzη.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hs:0 < z^b:=Real.rpow_pos_of_pos hz _
  have hτ:0 < z^b':=Real.rpow_pos_of_pos hz _
  have hδ:0 < z^d:=Real.rpow_pos_of_pos hz _
  have hδ':0 < z^d':=Real.rpow_pos_of_pos hz _
  have hs1:z^b≤ 1:=Real.rpow_le_one hz.le hz1 hb
  have hτs:z^b'≤ z^b:=Real.rpow_le_rpow_of_exponent_ge hz hz1 hbb.le
  have hτ1:z^b'≤ 1:=hτs.trans hs1
  have hδτ:z^d≤ z^b':=Real.rpow_le_rpow_of_exponent_ge hz hz1 hbd.le
  have hδδ:z^d'≤ z^d:=Real.rpow_le_rpow_of_exponent_ge hz hz1 hdd.le
  have hza:z^a≤ 1:=Real.rpow_le_one hz.le hz1 ha.le
  let H:=data.A.zsJ Pol z (z^d) (z^d') g.inner G
  have hH:=data.A.ZcM (ε:=z) (δ:=z^d) (δ':=z^d') hPol g.contMDiff hG
  have hHs: ∀ x v w,H x v w=H x w v:=by
    intro x v w
    change ((z^d)^2)⁻¹*(g.inner x v w-data.A.zcK Pol z G x v w-
      (z^d')^2*g.inner x v w)=
      ((z^d)^2)⁻¹*(g.inner x w v-data.A.zcK Pol z G x w v-
        (z^d')^2*g.inner x w v)
    rw [g.symm x v w,data.A.ZkS Pol z G x v w]
  have hHbound (m:ℕ):data.A.TW (z^b) m (C m) H:=by
    have hbase:data.A.TW (z^b) m (K m) g.inner:=
      fun i=>(hKg m i).zdg hs.le hs1
    have hd:=data.A.ZJO hPol hδ hδ'.le hδδ hs.le (hK m)
      g.contMDiff hG hbase (hdefect m)
    intro i
    apply (hd i).mono_const
    dsimp [C]
    have hh:=mul_le_of_le_one_right (hD m) hza
    linarith
  have hratio:(z^d')^2/(z^d)^2=z^(2*d'-2*d):=by
    rw [← Real.rpow_mul_natCast hz.le,← Real.rpow_mul_natCast hz.le,← Real.rpow_sub hz]
    congr 1
    ring
  have hHnear (x:JP.Base):
      ‖data.A.zaC H x-data.A.zaC g.inner x‖ ≤ r/2:=by
    have hnorm:=(data.A.zk1
      (data.A.zMH (ε:=z) (δ:=z^d) hPol g.contMDiff hG)
      hs (mul_nonneg (hD 0) (Real.rpow_nonneg hz.le _)) (hdefect 0)).norm_le (mem_univ x)
    have hnormg:=(data.A.zk1 g.contMDiff zero_lt_one (hK 0) (hKg 0)).norm_le (mem_univ x)
    have hh:=data.A.ZJP Pol z (z^d) (z^d') g.inner G x hnorm hnormg
    rw [hratio] at hh
    dsimp [H]
    exact hh.trans (by
      have hd:=h₂ z hz hzη₂
      have hg:=h₃ z hz hzη₃
      nlinarith)
  let ratio:=z^b'/z^b+z/(z^b')^loss
  have hratio0:0≤ ratio:=add_nonneg (div_nonneg hτ.le hs.le)
    (div_nonneg hz.le (pow_nonneg hτ.le _))
  have hratioB:ratio≤ 2*z^κ:=ZRn hz hz1
  have hratioη:ratio≤ η₀:=hratioB.trans (h₄ z hz hzη₄).le
  obtain ⟨X,hX,hXb,hXe⟩:=hsolve G hG (L*z^u)
    (mul_nonneg hL (Real.rpow_nonneg hz.le _)) (h₁ z hz hzη₁) hclose2
    ⟨z^b,hs.le⟩ hs hs1 hmap H hH hHs hHnear hHbound
    (z^b') (z^d) z hτ hτs hz.le hz1 hratioη hδ hδτ
  have hprop:=data.A.ZJ9 hPol g.contMDiff hF hG hX
    hs hτ hτs hτ1 hδ hδ' P B
    (fun m=>T m*(z^d*ratio^(q+1)+(z^d)^3/z^b')) hP hB hclose2 hmap hXb hXe
  have hX3:=data.A.ZiX hτ hτ1
    (mul_nonneg (hB 3) (mul_nonneg hδ.le hτ.le)) (hXb 3)
  have hX3':data.A.WB 1 3 (B 3*z^(d-2*b')) X:=by
    have heq:B 3*(z^d*z^b')/(z^b')^3=B 3*z^(d-2*b'):=by
      rw [← Real.rpow_mul_natCast hz.le,← Real.rpow_add hz,mul_div_assoc,← Real.rpow_sub hz]
      congr 2
      ring
    simpa only [heq] using hX3
  have hclose3:=data.A.zhE (hG.sub hF) hX zero_le_one hclose hX3'
  change data.A.WB 1 3 (L*z^u+B 3*z^(d-2*b')) ((G-F)+X) at hclose3
  have hadd:(G-F)+X=G+X-F:=by abel
  rw [hadd] at hclose3
  refine ⟨G+X,hG.add hX,?_,?_,?_⟩
  · intro i
    apply (hclose3 i).mono_const
    have hu':=Real.rpow_le_rpow_of_exponent_ge hz hz1 (min_le_left u (d-2*b'))
    have hd':=Real.rpow_le_rpow_of_exponent_ge hz hz1 (min_le_right u (d-2*b'))
    exact (add_le_add (mul_le_mul_of_nonneg_left hu' hL)
      (mul_le_mul_of_nonneg_left hd' (hB 3))).trans_eq (by ring)
  · intro m i j hj x
    apply (hprop.2.1 m i j hj x).trans
    change P 0+P m+B (2+m)*z^d/z^b'≤ P 0+P m+B (2+m)
    rw [mul_div_assoc,← Real.rpow_sub hz]
    have hh:=Real.rpow_le_one hz.le hz1 (sub_nonneg.mpr hbd.le)
    linarith [mul_le_of_le_one_right (hB (2+m)) hh]
  · intro m i
    apply (hprop.2.2 m i).mono_const
    exact ZGK hz hz1 (hT m) hratio0 hratioB
      (by simpa only [Nat.cast_add,Nat.cast_one] using
        (min_le_left (d+κ*(q+1)-2*d') (3*d-b'-2*d')))
      (min_le_right _ _)
end zaI
end SR.FS
end
section
open scoped ContDiff
namespace SR.zgC
open WE zae
public def zkM (δ:ℝ) (γ P:SM.Base→ Tensor):
    SM.Base→ Tensor:=fun x=>(δ^2)⁻¹ • (γ x-P x)-γ x
public def zma (δ δ':ℝ) (γ P:SM.Base→ Tensor):
    SM.Base→ Tensor:=fun x=>(δ^2)⁻¹ • (γ x-P x-δ'^2 • γ x)
lemma Zdg (δ δ':ℝ) (γ P:SM.Base→ Tensor):
    zma δ δ' γ P=fun x=>
      γ x + zkM δ γ P x - (δ'^2 / δ^2) • γ x:=by
  ext x k
  simp only [zma,zkM,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul]
  ring
lemma ZLA {δ δ':ℝ} {γ P:SM.Base→ Tensor}
    (hγ:ContDiff ℝ ∞ γ) (hP:ContDiff ℝ ∞ P):
    ContDiff ℝ ∞ (zma δ δ' γ P):=
  ((hγ.sub hP).sub (hγ.const_smul (δ'^2))).const_smul _
lemma ZGu {δ:ℝ} {γ P:SM.Base→ Tensor}
    (hγ:ContDiff ℝ ∞ γ) (hP:ContDiff ℝ ∞ P):
    ContDiff ℝ ∞ (zkM δ γ P):=
  ((hγ.sub hP).const_smul _).sub hγ
lemma XzT {δ δ':ℝ} (hδ:δ≠ 0)
    (γ P:SM.Base→ Tensor):
    (δ^2:ℝ) • zma δ δ' γ P=γ-P-(δ'^2:ℝ) • γ:=by
  ext x k
  simp only [zma,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
lemma XzS {δ δ':ℝ} {γ P:SM.Base→ Tensor}
    {x:SM.Base} {a b:ℝ}
    (hD:‖zkM δ γ P x‖ ≤ a) (hγ:‖γ x‖ ≤ b):
    ‖zma δ δ' γ P x - γ x‖ ≤ a + (δ'^2 / δ^2) * b:=by
  have hid:zma δ δ' γ P x - γ x=
      zkM δ γ P x - (δ'^2 / δ^2) • γ x:=by
    rw [Zdg]
    ext k
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [hid]
  calc
    _≤ ‖zkM δ γ P x‖ + ‖(δ'^2 / δ^2) • γ x‖ :=norm_sub_le _ _
    _=‖zkM δ γ P x‖ + (δ'^2 / δ^2) * ‖γ x‖ :=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sq_nonneg δ') (sq_nonneg δ))]
    _≤ _:=add_le_add hD (mul_le_mul_of_nonneg_left hγ
      (div_nonneg (sq_nonneg δ') (sq_nonneg δ)))
lemma XzR {U:Set SM.Base} (hU:IsOpen U)
    {γ P:SM.Base→ Tensor} (hγ:ContDiff ℝ ∞ γ) (hP:ContDiff ℝ ∞ P)
    {δ δ' s A B:ℝ} {m:ℕ} (hδ:0 < δ) (hδ':0≤ δ') (hδδ:δ'≤ δ)
    (hs:0≤ s) (hA:0≤ A)
    (hγb:WB U s m A γ)
    (hDb:WB U s m B (zkM δ γ P)):
    WB U s m (2*A+B) (zma δ δ' γ P):=by
  have hr:0≤ δ'^2 / δ^2:=div_nonneg (sq_nonneg δ') (sq_nonneg δ)
  have hr1:δ'^2 / δ^2≤ 1:=(div_le_one (sq_pos_of_pos hδ)).2 (by nlinarith)
  have hscaled:=hγb.const_smul hU.uniqueDiffOn hγ.contDiffOn (δ'^2 / δ^2)
  have hscaled':WB U s m A (fun x=>(δ'^2 / δ^2) • γ x):=by
    apply hscaled.mono_const
    rw [abs_of_nonneg hr]
    exact mul_le_of_le_one_left hA hr1
  have hD:=ZGu (δ:=δ) hγ hP
  have hb:=(hγb.add hU.uniqueDiffOn hs hγ.contDiffOn hD.contDiffOn hDb).sub
    hU.uniqueDiffOn hs (hγ.add hD).contDiffOn (hγ.const_smul _).contDiffOn hscaled'
  have he:A+B+A=2*A+B:=by ring
  rw [he] at hb
  exact hb.congr (fun x _=>congrFun (Zdg δ δ' γ P) x)
lemma ZGt {U:Set SM.Base} (hU:IsOpen U)
    {γ P Q:SM.Base→ Tensor} (hγ:ContDiff ℝ ∞ γ)
    (hP:ContDiff ℝ ∞ P) (hQ:ContDiff ℝ ∞ Q)
    {δ δ' s C:ℝ} {m:ℕ} (hδ:δ≠ 0) (hδ':δ'≠ 0)
    (hb:WB U s m C (Q-P-(δ^2:ℝ) • zma δ δ' γ P)):
    WB U s m (C / δ'^2) (zkM δ' γ Q):=by
  have hT:=ZLA (δ:=δ) (δ':=δ') hγ hP
  have hsmooth:ContDiff ℝ ∞ (Q-P-(δ^2:ℝ) • zma δ δ' γ P):=
    (hQ.sub hP).sub (by
      change ContDiff ℝ ∞ (fun x=>(δ^2:ℝ) • zma δ δ' γ P x)
      exact hT.const_smul _)
  have hh:=hb.const_smul hU.uniqueDiffOn hsmooth.contDiffOn (-(δ'^2)⁻¹)
  have hc: |-(δ'^2)⁻¹| * C=C/δ'^2:=by
    rw [abs_neg,abs_of_pos (inv_pos.mpr (sq_pos_of_ne_zero hδ'))]
    ring
  rw [hc] at hh
  apply hh.congr
  intro x _
  ext k
  simp only [zkM,zma,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring
lemma Xt2 {U:Set SM.Base} (hU:IsOpen U)
    {γ P Q H:SM.Base→ Tensor} (hγ:ContDiff ℝ ∞ γ)
    (hP:ContDiff ℝ ∞ P) (hQ:ContDiff ℝ ∞ Q)
    {δ δ' s C:ℝ} {m:ℕ} (hδ:δ≠ 0) (hδ':δ'≠ 0)
    (hH: ∀ x∈ U,H x=zma δ δ' γ P x)
    (hb:WB U s m C (Q-P-(δ^2:ℝ) • H)):
    WB U s m (C / δ'^2) (zkM δ' γ Q):=by
  apply ZGt hU hγ hP hQ hδ hδ'
  exact hb.congr (fun x hx=>by simp only [Pi.sub_apply,Pi.smul_apply,hH x hx])
end SR.zgC
end
section
open scoped ContDiff
namespace SR.zgC
open JP JP.Perturbation WE zae
public def zi9 (δ:ℝ) (F:JP.Base→ JP.Space):
    JP.Base→ JP.Space:=fun x=>Real.sqrt (1-δ^2) • F x
lemma zFU (δ:ℝ) {F:JP.Base→ JP.Space}
    (hF:ContDiff ℝ ∞ F):ContDiff ℝ ∞ (zi9 δ F):=hF.const_smul _
lemma ZNy {F:RM.RField 4}
    (hF:ContDiff ℝ ∞ F) (a:ℝ):
    RM.za7 (fun x=>a • F x)=
      fun x=>a^2 • RM.za7 F x:=by
  have hd (p v:SM.Base):SM.zaa v (fun x=>a • F x) p=
      a • SM.zaa v F p:=by
    change (fderiv ℝ (fun x=>a • F x) p) v=a • (fderiv ℝ F p) v
    rw [fderiv_fun_const_smul (hF.differentiable (by simp) p),smul_apply]
  ext x k
  simp only [RM.zmg,RM.zaq,hd,Pi.smul_apply,
    smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring
lemma ZLG {F:JP.Base→ JP.Space}
    (hF:ContDiff ℝ ∞ F) {δ:ℝ} (hδ:δ^2≤ 1):
    RM.za7 (zi9 δ F ∘ pI.symm)=
      fun x=>(1-δ^2) • RM.za7 (F ∘ pI.symm) x:=by
  have hh:=ZNy (hF.comp pI.symm.contDiff)
    (Real.sqrt (1-δ^2))
  rw [Real.sq_sqrt (sub_nonneg.mpr hδ)] at hh
  exact hh
lemma ZLE {n:ℕ} (P:Fin 3→ Fin n→ Expression) (ε:ℝ)
    {F:JP.Base→ JP.Space} (hF:ContDiff ℝ ∞ F)
    {δ:ℝ} (hδ:δ≠ 0) (hδ1:δ^2≤ 1):
    zkM δ (RM.za7 (F ∘ pI.symm))
      (zfk P ε (zi9 δ F))=
        fun x=>(-(δ^2)⁻¹) • zb5 P ε (zi9 δ F) 0 x:=by
  ext x k
  simp only [zkM,zfk,ZLG hF hδ1,
    Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring
lemma ZLF {n:ℕ} {Q:Set LowJet} (hQ:IsCompact Q)
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k l,(P k l).zam Set.univ)
    (m:ℕ) (B:ℝ) (hB:1≤ B):
    ∃ C:ℝ,0≤ C∧ ∀ (U:Set JP.Base),IsOpen U→
      ∀ {F:JP.Base→ JP.Space},ContDiff ℝ ∞ F→
      ∀ (δ ε:ℝ),δ≠ 0→ δ^2≤ 1→ 0≤ ε→ ε≤ 1→
      Set.MapsTo (lowJet (zi9 δ F)) U Q→
      WB U 1 (m + zat P) B (lowJet (zi9 δ F))→
      WB (pI.symm ⁻¹' U) 1 m (C*ε/δ^2)
        (zkM δ (RM.za7 (F ∘ pI.symm))
          (zfk P ε (zi9 δ F))):=by
  obtain ⟨C,hC,hb⟩:=zUv hQ P hP m B hB
  refine ⟨C,hC,?_⟩
  intro U hU F hF δ ε hδ hδ1 hε hε1 hGQ hGb
  have hSeed:=zFU δ hF
  have hvalue:=hb U hU hSeed hGQ 1 ε zero_lt_one le_rfl hε hε1 hGb
  have hvalueS:=zwf hP hSeed ε
  have hscaled:=hvalue.const_smul (hU.preimage pI.symm.continuous).uniqueDiffOn
    hvalueS.contDiffOn (-(δ^2)⁻¹)
  have hc: |-(δ^2)⁻¹| * (C*ε/1^zaK P)=C*ε/δ^2:=by
    rw [abs_neg,abs_of_pos (inv_pos.mpr (sq_pos_of_ne_zero hδ))]
    simp only [one_pow,div_one]
    ring
  rw [hc]
    at hscaled
  exact hscaled.congr (fun x _=>congrFun (ZLE P ε hF hδ hδ1) x)
end SR.zgC
end
section
open TopologicalSpace
open scoped ContDiff
namespace SR.zgC
open JP WE
lemma Zdj {δ:ℝ} (hδ:δ^2≤ 1):
    |Real.sqrt (1-δ^2)| ≤ 1∧ |Real.sqrt (1-δ^2)-1| ≤ δ^2:=by
  have hs:=Real.sq_sqrt (sub_nonneg.mpr hδ)
  have hn:=Real.sqrt_nonneg (1-δ^2)
  have hu:Real.sqrt (1-δ^2)≤ 1:=by nlinarith [sq_nonneg δ]
  rw [abs_of_nonneg hn,abs_of_nonpos (sub_nonpos.mpr hu)]
  exact ⟨hu,by nlinarith⟩
lemma zS5 {U:Set Base} (hU:IsOpen U)
    (K:Compacts Base) (hUK:U ⊆ K) {F:JP.Base→ JP.Space}
    (hF:ContDiff ℝ ∞ F):
    ∃ Q:Set LowJet,IsCompact Q∧ ∃ A B:ℕ→ ℝ,
      (∀ m,1≤ A m)∧(∀ m,1≤ B m)∧
      ∀ δ:ℝ,δ^2≤ 1→ Set.MapsTo (lowJet (zi9 δ F)) U Q∧
        (∀ m,WB U 1 m (B m) (lowJet (zi9 δ F)))∧
        (∀ m,WB U 1 (m+2) (A m) (zi9 δ F))∧
        (∀ m,WB U 1 m (A m * δ^2) (zi9 δ F-F)):=by
  choose A hA ha using fun m=>zeX hU isOpen_univ K.isCompact
    hUK (Set.subset_univ _) hF.contDiffOn (m+2)
  choose D hD hd using fun m=>zts hU K hUK m
  obtain ⟨Q,hQ,hQG⟩:=zyD hU K hUK (zero_le_one.trans (hA 0))
  refine ⟨Q,hQ,A,(fun m=>D m+A m),hA,?_,?_⟩
  · intro m
    exact (hD m).trans (le_add_of_nonneg_right (zero_le_one.trans (hA m)))
  · intro δ hδ
    have hfactor:=Zdj hδ
    have hseed (m:ℕ):WB U 1 (m+2) (A m) (zi9 δ F):=by
      apply ((ha m 1 zero_le_one le_rfl).const_smul hU.uniqueDiffOn hF.contDiffOn
        (Real.sqrt (1-δ^2))).mono_const
      exact mul_le_of_le_one_left (zero_le_one.trans (hA m)) hfactor.1
    refine ⟨hQG _ (zFU δ hF) (hseed 0),?_,hseed,?_⟩
    · intro m
      apply hd m _ (zFU δ hF) 1 (A m) zero_lt_one le_rfl
        (zero_le_one.trans (hA m))
      intro j hj
      simpa only [one_pow,div_one] using (hseed m).zaH hj
    · intro m
      have hb:=((ha m 1 zero_le_one le_rfl).zaH (by omega:m≤ m+2)).const_smul
        hU.uniqueDiffOn hF.contDiffOn (Real.sqrt (1-δ^2)-1)
      apply (hb.mono_const (by
        calc
          |Real.sqrt (1-δ^2)-1| * A m≤ δ^2 * A m:=
            mul_le_mul_of_nonneg_right hfactor.2 (zero_le_one.trans (hA m))
          _=A m * δ^2:=mul_comm _ _)).congr
      intro x _
      ext k
      simp only [zi9,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
end SR.zgC
end
section
open Set Manifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open JP JP.Perturbation WE zgC
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XAl:NormedAddCommGroup TF:=inferInstance
local instance XAm:NormedSpace ℝ TF:=inferInstance
local instance XAj: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XAk: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XAn (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XAo (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma ZCo (i:A.centers) (c:ℝ) (F:M→ Space):
    A.zaj i (c • F)=c • A.zaj i F:=by
  funext x
  change sC (localize (i:M) (A.outer i) (c • F) x)=
    c • sC (localize (i:M) (A.outer i) F x)
  rw [zuk]
  exact map_smul sC c _
omit [CompactSpace M] in
lemma ZCq (i:A.centers) (δ:ℝ) (F:M→ Space):
    A.zaj i (Real.sqrt (1-δ^2) • F)=zi9 δ (A.zaj i F):=by
  rw [A.ZCo]
  rfl
lemma Zll
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
    (U:A.centers→ Set JP.Base) (hU: ∀ i,IsOpen (U i))
    (K:A.centers→ Compacts JP.Base) (hUK: ∀ i,U i ⊆ K i):
    ∃ Q:Set LowJet,IsCompact Q∧
    ∃ J B:A.centers→ ℕ→ ℝ,∃ D:ℕ→ ℝ,
      (∀ i m,1≤ J i m)∧(∀ i m,1≤ B i m)∧(∀ m,0≤ D m)∧
      ∀ δ:ℝ,δ^2≤ 1→
        ContMDiff pM sM ∞ (Real.sqrt (1-δ^2) • F)∧
        (∀ i,MapsTo (lowJet (A.zaj i (Real.sqrt (1-δ^2) • F))) (U i) Q)∧
        (∀ i m,WE.WB (U i) 1 m (B i m)
          (lowJet (A.zaj i (Real.sqrt (1-δ^2) • F))))∧
        (∀ i m,WE.WB (U i) 1 (m+2) (J i m)
          (A.zaj i (Real.sqrt (1-δ^2) • F)))∧
        (∀ m,A.WB 1 m (D m * δ^2) (Real.sqrt (1-δ^2) • F-F)):=by
  classical
  choose Q hQ J B hJ hB hlocal using fun i=>
    zS5 (hU i) (K i) (hUK i) (A.za3 i hF)
  choose D hD hglobal using fun m=>A.zp7 m 0 hF
  let Q₀:Set LowJet:= ⋃ i,Q i
  refine ⟨Q₀,isCompact_iUnion hQ,J,B,D,hJ,hB,hD,?_⟩
  intro δ hδ
  have hseed (i):=hlocal i δ hδ
  have hid (i):=A.ZCq i δ F
  refine ⟨zqU hF _,?_,?_,?_,?_⟩
  · intro i x hx
    rw [hid i]
    exact mem_iUnion.mpr ⟨i,(hseed i).1 hx⟩
  · intro i m
    rw [hid i]
    exact (hseed i).2.1 m
  · intro i m
    rw [hid i]
    exact (hseed i).2.2.1 m
  · intro m
    have hb:A.WB 1 m (D m) F:=A.zOP (hglobal m)
    have hh:=A.zB4 hF hb (Real.sqrt (1-δ^2)-1)
    have heq:Real.sqrt (1-δ^2) • F-F=(Real.sqrt (1-δ^2)-1) • F:=by
      rw [sub_smul,one_smul]
    rw [heq]
    intro i
    apply (hh i).mono_const
    calc
      |Real.sqrt (1-δ^2)-1| * D m≤ δ^2 * D m:=
        mul_le_mul_of_nonneg_right (Zdj hδ).2 (hD m)
      _=D m * δ^2:=mul_comm _ _
lemma Zlm {n:A.centers→ ℕ}
    (P: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression)
    (hP: ∀ i k l,(P i k l).zam univ)
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
    (U:A.centers→ Set JP.Base) (hU: ∀ i,IsOpen (U i))
    (K:A.centers→ Compacts JP.Base) (hUK: ∀ i,U i ⊆ K i)
    (houter: ∀ i:A.centers,(chart (i:M)) '' tsupport (A.outer i) ⊆ U i):
    ∃ D E:ℕ→ ℝ,(∀ m,0≤ D m)∧(∀ m,0≤ E m)∧
      ∀ (δ ε:ℝ),δ≠ 0→ δ^2≤ 1→ 0≤ ε→ ε≤ 1→
        (∀ m,A.WB 1 m (D m * δ^2) (Real.sqrt (1-δ^2) • F-F))∧
        (∀ m,A.TW 1 m (E m * ε / δ^2)
          (A.zh5 P ε δ (zaA F)
            (Real.sqrt (1-δ^2) • F))):=by
  obtain ⟨Q,hQ,J,B,D,hJ,hB,hD,hseed⟩:=A.Zll F hF U hU K hUK
  obtain ⟨E,hE,hvalue⟩:=A.Zlk P hP U hU houter (fun _=>Q)
    (fun _=>hQ) (fun i m=>B i (m+zat (P i)))
    (fun i m=>hB i (m+zat (P i)))
  refine ⟨D,E,hD,hE,?_⟩
  intro δ ε hδ hδ1 hε hε1
  obtain ⟨hG,hGQ,hGb,_,hdisp⟩:=hseed δ hδ1
  refine ⟨hdisp,?_⟩
  intro m
  have hv:=hvalue (Real.sqrt (1-δ^2) • F) hG hGQ 1 ε zero_lt_one le_rfl hε hε1
    (fun i m=>hGb i (m+zat (P i))) m
  have hh:=A.ziV (A.zIa hP hG ε) hv
    (-(δ^2)⁻¹)
  rw [← A.ZGy P ε hF hδ hδ1] at hh
  convert hh using 1
  rw [abs_neg,abs_of_pos (inv_pos.mpr (sq_pos_of_ne_zero hδ))]
  simp only [one_pow,div_one]
  ring
end SmoothingAtlas
end SR.FS
end
section
open TopologicalSpace
open scoped ContDiff
namespace SR.zgC
open JP JP.Perturbation WE
lemma zzU {z:ℝ} (hz:0 < z):
    (z^(1/4:ℝ))^2=z^(1/2:ℝ):=by
  rw [← Real.rpow_mul_natCast hz.le]
  norm_num
lemma zYH {z:ℝ} (hz:0 < z):
    z/(z^(1/4:ℝ))^2=z^(1/2:ℝ):=by
  rw [zzU hz]
  calc
    z / z^(1/2:ℝ)=z^(1:ℝ)/z^(1/2:ℝ):=by rw [Real.rpow_one]
    _=z^((1:ℝ)-1/2):=(Real.rpow_sub hz _ _).symm
    _=z^(1/2:ℝ):=by norm_num
lemma XAr {n:ℕ} {U:Set JP.Base}
    (hU:IsOpen U) (K:Compacts JP.Base) (hUK:U ⊆ K)
    {F:JP.Base→ JP.Space} (hF:ContDiff ℝ ∞ F)
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k l,(P k l).zam Set.univ):
    ∃ A:ℝ,1≤ A∧ ∃ B E:ℕ→ ℝ,(∀ m,1≤ B m)∧(∀ m,1≤ E m)∧
      ∀ z:ℝ,0 < z→ z≤ 1→
      ContDiff ℝ ∞ (zi9 (z^(1/4:ℝ)) F)∧
      WB U 1 2 (A*z^(1/2:ℝ)) (zi9 (z^(1/4:ℝ)) F-F)∧
      (∀ m,WB U 1 m (B m) (lowJet (zi9 (z^(1/4:ℝ)) F)))∧
      (∀ m,WB (pI.symm ⁻¹' U) 1 m (E m*z^(1/2:ℝ))
        (zkM (z^(1/4:ℝ))
          (RM.za7 (F ∘ pI.symm))
          (zfk P z (zi9 (z^(1/4:ℝ)) F)))):=by
  obtain ⟨Q,hQ,A,B,hA,hB,hseed⟩:=zS5 hU K hUK hF
  choose E hE he using fun m=>ZLF hQ P hP m
    (B (m+zat P)) (hB (m+zat P))
  refine ⟨A 2,hA 2,B,(fun m=>1+E m),hB,?_,?_⟩
  · intro m
    exact le_add_of_nonneg_right (hE m)
  · intro z hz hz1
    have hδ:0 < z^(1/4:ℝ):=Real.rpow_pos_of_pos hz _
    have hδ1:(z^(1/4:ℝ))^2≤ 1:=by
      rw [zzU hz]
      exact Real.rpow_le_one hz.le hz1 (by norm_num)
    obtain ⟨hGQ,hGb,_,hclose⟩:=hseed (z^(1/4:ℝ)) hδ1
    refine ⟨zFU _ hF,?_,hGb,?_⟩
    · simpa only [zzU hz] using hclose 2
    · intro m
      have hb:=he m U hU hF (z^(1/4:ℝ)) z hδ.ne' hδ1 hz.le hz1 hGQ
        (hGb (m+zat P))
      apply hb.mono_const
      calc
        E m*z/(z^(1/4:ℝ))^2=E m*(z/(z^(1/4:ℝ))^2):=by ring
        _=E m*z^(1/2:ℝ):=by rw [zYH hz]
        _≤ (1+E m)*z^(1/2:ℝ):=mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left zero_le_one) (Real.rpow_pos_of_pos hz _).le
end SR.zgC
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation zgC
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zQQ {n:A.centers→ ℕ}
    (Pol: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression)
    (γ: ∀ x:M,CT x) (F:M→ Space) (d b:ℝ):Prop:=
  ∃ (a u η L:ℝ) (P D:ℕ→ ℝ),0 < a∧0 < u∧0 < η∧η≤ 1∧0≤ L∧
    (∀ m,0≤ P m)∧(∀ m,0≤ D m)∧
    (∀ m,A.za1 2 m 1 (P m) F)∧
    ∀ z:ℝ,0 < z→ z < η→ ∃ G:M→ Space,
      ContMDiff pM sM ∞ G∧
      A.WB 1 3 (L*z^u) (G-F)∧
      (∀ m,A.za1 2 m (z^b) (P m) G)∧
      (∀ m,A.TW (z^b) m (D m*z^a)
        (A.zh5 Pol z (z^d) γ G))
lemma ZKx {n:A.centers→ ℕ}
    (Pol: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression)
    (hPol: ∀ i k l,(Pol i k l).zam univ)
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F):
    A.zQQ Pol (zaA F) F (1/4) 0:=by
  classical
  obtain ⟨U,K,hU,hUK,_,houter⟩:=A.zKU
  obtain ⟨L,D,hL,hD,hseed⟩:=A.Zlm Pol hPol F hF U hU K hUK houter
  choose P hP hPF using fun m=>A.zp7 2 m hF
  refine ⟨1/2,1/2,1,L 3,P,D,by norm_num,by norm_num,zero_lt_one,le_rfl,
    hL 3,hP,hD,hPF,?_⟩
  intro z hz hz1
  have hδ:0 < z^(1/4:ℝ):=Real.rpow_pos_of_pos hz _
  have hδ1:(z^(1/4:ℝ))^2≤ 1:=by
    rw [zzU hz]
    exact Real.rpow_le_one hz.le hz1.le (by norm_num)
  obtain ⟨hclose,hdefect⟩:=hseed (z^(1/4:ℝ)) z hδ.ne' hδ1 hz.le hz1.le
  have hsqrt: |Real.sqrt (1-(z^(1/4:ℝ))^2)| ≤ 1:=by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [Real.sq_sqrt (sub_nonneg.mpr hδ1),Real.sqrt_nonneg (1-(z^(1/4:ℝ))^2)]
  refine ⟨Real.sqrt (1-(z^(1/4:ℝ))^2) • F,zqU hF _,?_,?_,?_⟩
  · simpa only [zzU hz] using hclose 3
  · intro m
    simpa only [Real.rpow_zero] using
      A.ZfC hF zero_le_one (hP m) hsqrt (hPF m)
  · intro m
    have he:D m*z/(z^(1/4:ℝ))^2=D m*z^(1/2:ℝ):=by
      rw [mul_div_assoc,zYH hz]
    simpa only [Real.rpow_zero,he] using hdefect m
end SmoothingAtlas
namespace zaI
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZJ6 (data:zaI g F)
    {n:data.A.centers→ ℕ}
    (Pol: ∀ i:data.A.centers,Fin 3→ Fin (n i)→ Expression)
    (hPol: ∀ i k l,(Pol i k l).zam univ)
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (steps:ℕ) (hsteps:1≤ steps) (σmax:ℝ) (hσmax:0 < σmax):
    ∃ σ:ℝ,0 < σ∧σ < 1/16∧σ < σmax∧ ∀ j:ℕ,j≤ steps→
      data.A.zQQ Pol g.inner F (zfS j) (zhz σ steps j):=by
  obtain ⟨loss,hstep⟩:=data.ZKy Pol hPol hF
  obtain ⟨σ₀,hσ₀,_,_,hσ₀loss,hσ₀16,_⟩:=ZwX 0 0 1 (by norm_num) (loss:ℝ) 0
  let σ:=min σ₀ (σmax/2)
  have hσ:0 < σ:=lt_min hσ₀ (half_pos hσmax)
  have hσ16:σ < 1/16:=(min_le_left _ _).trans_lt hσ₀16
  have hσσmax:σ < σmax:=(min_le_right _ _).trans_lt (half_lt_self hσmax)
  have hσloss:σ*(loss:ℝ) < 1/2:=(mul_le_mul_of_nonneg_right
    (min_le_left σ₀ (σmax/2)) (Nat.cast_nonneg loss:(0:ℝ)≤ loss)).trans_lt hσ₀loss
  refine ⟨σ,hσ,hσ16,hσσmax,?_⟩
  intro j hj
  induction j with
  | zero=>
      simpa only [zRd,zhz,Nat.cast_zero,zero_mul,zero_div,hmetric] using
        data.A.ZKx Pol hPol F hF
  | succ j ih=>
      have hjlt:j < steps:=by omega
      obtain ⟨a,u,η,L,P,D,ha,hu,hη,hη1,hL,hP,hD,hPF,hfamily⟩:=ih (by omega)
      have hb:=(zxG hσ hsteps (by omega:j≤ steps)).1
      have hb':=(zxG hσ hsteps (by omega:j+1≤ steps)).2
      have hscale:zhz σ steps j < zhz σ steps (j+1):=by
        have hdiff:=Zfe (σ:=σ) (steps:=steps) (j:=j)
        have hd:0 < σ/(steps:ℝ):=div_pos hσ (by exact_mod_cast (by omega:0 < steps))
        linarith
      have hloss:zhz σ steps (j+1)*(loss:ℝ) < 1:=by
        have hh:=mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg loss:(0:ℝ)≤ loss)
        linarith
      have hpositives:=ZRo hσ hσ16 hsteps hjlt
      have hbd:2*zhz σ steps (j+1) < zfS j:=by
        have hd:=zRc j
        linarith
      have hdd:zfS j < zfS (j+1):=by
        rw [zCr]
        linarith [Zkd j]
      obtain ⟨a',η',L',P',D',ha',hη',hη'1,hL',hP',hD',hnext⟩:=
        hstep (zhz σ steps j) (zhz σ steps (j+1))
          (zfS j) (zfS (j+1)) a u hb hscale hloss hbd hdd
          (by linarith [hpositives.1]) ha hu P D L hP hD hL hPF
      let R:ℕ→ ℝ:=fun m=>max (P' m) (P m)
      refine ⟨a',min u (zfS j-2*zhz σ steps (j+1)),min η η',L',R,D',
        ha',lt_min hu (sub_pos.mpr hbd),lt_min hη hη',
        (min_le_left _ _).trans hη1,hL',?_,hD',?_,?_⟩
      · intro m
        exact (hP' m).trans (le_max_left _ _)
      · intro m i k hk x
        exact (hPF m i k hk x).trans (le_max_right _ _)
      · intro z hz hzmin
        obtain ⟨G,hG,hclose,hmap,hdefect⟩:=hfamily z hz (hzmin.trans_le (min_le_left _ _))
        obtain ⟨G',hG',hclose',hmap',hdefect'⟩:=hnext z hz
          (hzmin.trans_le (min_le_right _ _)) G hG hclose hmap hdefect
        refine ⟨G',hG',hclose',?_,hdefect'⟩
        intro m i k hk x
        exact (hmap' m i k hk x).trans (le_max_left _ _)
end zaI
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation zgC WE
local instance Xrj:NormedAddCommGroup TF:=inferInstance
local instance Xrk:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xrh: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xri: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xrl (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xrm (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma zBR {H: ∀ x:M,CT x}
    {s C:ℝ} {m:ℕ} (hs:0 < s) (hs1:s≤ 1) (hC:0≤ C)
    (hH:A.TW s m C H):A.TW 1 m (C/s^m) H:=by
  intro i j hj x hx
  simp only [one_pow,one_mul]
  exact ((hH i).zgn hs hj hx).trans (div_le_div_of_nonneg_left hC (pow_pos hs _)
    (pow_le_pow_of_le_one hs.le hs1 hj))
lemma ZKl {n:A.centers→ ℕ}
    {Pol: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression}
    (hPol: ∀ i k l,(Pol i k l).zam univ)
    {γ: ∀ x:M,CT x}
    (hγ:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (γ x)))
    {G:M→ Space} (hG:ContMDiff pM sM ∞ G)
    {ε δ s C D:ℝ} {m:ℕ} (hs:0≤ s) (hδ:δ≠ 0)
    (hbase:A.TW s m C γ)
    (hdefect:A.TW s m D (A.zh5 Pol ε δ γ G)):
    A.TW s m (δ^2*(C+D)) (A.zcK Pol ε G-γ):=by
  have hd:=A.zMH (ε:=ε) (δ:=δ) hPol hγ hG
  have hh:=A.ziV (hγ.add_section hd)
    (A.zia hγ hd hs hbase hdefect) (-(δ^2))
  have heq:A.zcK Pol ε G-γ=
      (-(δ^2)) • (γ+A.zh5 Pol ε δ γ G):=by
    funext x
    ext v w
    change A.zcK Pol ε G x v w-γ x v w=
      -(δ^2)*(γ x v w+((δ^2)⁻¹*(γ x v w-A.zcK Pol ε G x v w)-γ x v w))
    field_simp
    ring
  rw [heq]
  simpa only [abs_neg,abs_of_nonneg (sq_nonneg δ)] using hh
end SmoothingAtlas
namespace zaI
variable {g:SmoothMetric M} {F:M→ Space}
lemma zFL (data:zaI g F)
    {n:data.A.centers→ ℕ}
    (Pol: ∀ i:data.A.centers,Fin 3→ Fin (n i)→ Expression)
    (hPol: ∀ i k l,(Pol i k l).zam univ)
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (R N:ℕ) (σmax:ℝ) (hσmax:0 < σmax):
    ∃ (b u η L C:ℝ) (P:ℕ→ ℝ),0≤ b∧b < 1/16∧b < σmax∧0 < u∧
      0 < η∧η≤ 1∧0≤ L∧0≤ C∧(∀ m,0≤ P m)∧
    ∀ z:ℝ,0 < z→ z < η→ ∃ G:M→ Space,
      ContMDiff pM sM ∞ G∧
      data.A.WB 1 3 (L*z^u) (G-F)∧
      (∀ m,data.A.za1 2 m (z^b) (P m) G)∧
      data.A.TW 1 R (C*z^N) (data.A.zcK Pol z G-g.inner):=by
  obtain ⟨steps,hsteps,horder⟩:=ZvV R N
  obtain ⟨σ,hσ,hσ16,hσσmax,hfamily⟩:=
    data.ZJ6 Pol hPol hF hmetric steps hsteps σmax hσmax
  obtain ⟨a,u,η,L,P,D,ha,hu,hη,hη1,hL,hP,hD,_,hfamily⟩:=hfamily steps le_rfl
  obtain ⟨K,hK,hbase⟩:=data.A.zlW data.A.zap data.A.zb1 R g.contMDiff
  let b:=zhz σ steps steps
  have hb:=(zxG hσ hsteps (le_refl steps)).1
  have hbσ:=(zxG hσ hsteps (le_refl steps)).2
  have hpow:(N:ℝ)≤ 2*zfS steps-b*(R:ℝ):=by
    have hR:0≤ (R:ℝ):=Nat.cast_nonneg R
    have hb1:b≤ 1:=by dsimp [b]; linarith
    have hh:b*(R:ℝ)≤ R:=by nlinarith
    linarith
  refine ⟨b,u,η,L,K+D R,P,hb,hbσ.trans_lt hσ16,hbσ.trans_lt hσσmax,hu,hη,hη1,hL,add_nonneg hK (hD R),hP,?_⟩
  intro z hz hzη
  have hz1:=hzη.le.trans hη1
  have hs:0 < z^b:=Real.rpow_pos_of_pos hz _
  have hs1:z^b≤ 1:=Real.rpow_le_one hz.le hz1 hb
  obtain ⟨G,hG,hclose,hmap,hdefect⟩:=hfamily z hz hzη
  have hδ:0 < z^zfS steps:=Real.rpow_pos_of_pos hz _
  have hDb:data.A.TW (z^b) R (D R)
      (data.A.zh5 Pol z (z^zfS steps) g.inner G):=by
    intro i
    apply (hdefect R i).mono_const
    exact mul_le_of_le_one_right (hD R) (Real.rpow_le_one hz.le hz1 ha.le)
  have herror:=data.A.ZKl hPol g.contMDiff hG hs.le hδ.ne'
    (fun i=>(hbase i).zdg hs.le hs1) hDb
  have he:=data.A.zBR hs hs1
    (mul_nonneg (sq_nonneg _) (add_nonneg hK (hD R))) herror
  refine ⟨G,hG,hclose,hmap,fun i=>(he i).mono_const ?_⟩
  have heq:(z^zfS steps)^2*(K+D R)/(z^b)^R=
      (K+D R)*z^(2*zfS steps-b*R):=by
    rw [← Real.rpow_mul_natCast hz.le,← Real.rpow_mul_natCast hz.le]
    rw [mul_comm (z^_) _,mul_div_assoc,← Real.rpow_sub hz]
    congr 2
    ring
  rw [heq]
  simpa only [Real.rpow_natCast] using mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hz hz1 hpow) (add_nonneg hK (hD R))
end zaI
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP WE
local instance XEd:NormedAddCommGroup TF:=inferInstance
local instance XEe:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XEb: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XEc: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XEf (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XEg (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
local instance XEa:DecidableEq A.centers:=Classical.decEq _
omit [CompactSpace M] in
lemma ZhC (i:A.centers) (f:SM.Base→ zae.Tensor):
    A.zba (fun j=>if j=i then f else 0)=
      A.zaL A.zap i (fun y=>zaU (f (pI y))):=by
  classical
  funext p
  unfold zba
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji,zaL]
  · exact fun hi=>False.elim (hi (Finset.mem_univ _))
lemma ZfP (i:A.centers) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (f:SM.Base→ zae.Tensor) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContDiff ℝ ∞ f→ SR.WE.WB univ s m C f→
      A.TW s m (D*C)
        (A.zaL A.zap i (fun y=>zaU (f (pI y)))):=by
  classical
  obtain ⟨D,hD,hd⟩:=A.zk3 m
  refine ⟨D,hD,?_⟩
  intro f s C hs hs1 hC hf hb
  rw [← A.ZhC i f]
  apply hd _ s C hs hs1 hC
  · intro j
    split_ifs
    · exact hf
    · exact contDiff_const
  · intro j
    split_ifs
    · exact hb
    · exact (zdF univ s m).mono_const hC
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP WE
local instance XqO:NormedAddCommGroup TF:=inferInstance
local instance XqP:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XqM: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XqN: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XqQ (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XqR (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZRb (i:A.centers)
    {U:Set JP.Base} (hU:IsOpen U)
    (houter:(chart (i:M)) '' tsupport (A.outer i) ⊆ U) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (f:SM.Base→ zae.Tensor) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContDiff ℝ ∞ f→
      WE.WB (pI.symm ⁻¹' U) s m C f→
      A.TW s m (D*C)
        (A.zaL A.zap i (fun y=>zaU (f (pI y)))):=by
  classical
  let V:A.centers→ Set JP.Base:=fun j=>if j=i then U else univ
  have hV: ∀ j,IsOpen (V j):=by
    intro j
    by_cases hji:j=i <;> simp [V,hji,hU]
  have hout: ∀ j:A.centers,(chart (j:M)) '' tsupport (A.outer j) ⊆ V j:=by
    intro j
    by_cases hji:j=i
    · subst j
      simpa only [V,ite_true] using houter
    · simp only [V,if_neg hji]
      exact subset_univ _
  obtain ⟨D,hD,hd⟩:=A.zPO V hV hout m
  refine ⟨D,hD,?_⟩
  intro f s C hs hs1 hC hf hb
  rw [← A.ZhC i f]
  apply hd _ (by intro j; split_ifs; exact hf; exact contDiff_const) s C hs hs1 hC
  intro j
  by_cases hji:j=i
  · subst j
    simpa only [V,ite_true] using hb
  · simp only [if_neg hji]
    exact (zdF _ s m).mono_const hC
end SmoothingAtlas
end SR.FS
end
section
open Set
open scoped ContDiff
namespace SR.SV.Loop
open RM JP zaE zbm zaR
open WE
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
public def ziP (n:ℕ) (b c:Bool) (z:ℝ) (G:JP.Base→ JP.Space) (p:Base):ℝ:=
  inner ℝ
    (fderiv ℝ (fun q=>zaE.toEuclidean (G q)) p
      (zbq.zfn (cvV 0) (cvV 1) b))
    (fderiv ℝ (fun q=>zaE.toEuclidean (G q)) p
      (zbq.zfn (cvV 0) (cvV 1) c)) +
  Perturbation.eval (l.zkJ n b c) z G (p,0)
lemma zMd {S:TopologicalSpace.Opens Base}
    {G:JP.Base→ JP.Space} (hG:ContDiff ℝ ∞ G) (hGO:MapsTo (lowJet G) S O)
    (n:ℕ) (b c:Bool) (z:ℝ):ContDiffOn ℝ ∞ (l.ziP n b c z G) S:=by
  have hF:=zaE.toEuclidean.contDiff.comp hG
  have hd:=hF.fderiv_right (m:= ∞) (by simp)
  apply ((hd.clm_apply contDiff_const).inner ℝ (hd.clm_apply contDiff_const)).contDiffOn.add
  have he:=Perturbation.zmJ (fun r=>l.zMe n b c r) z hG hGO
  exact he.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun p hp=>⟨hp,mem_univ _⟩)
lemma zZ4 {a:Base→ ℝ} (ha:l.zdG a)
    {S:TopologicalSpace.Opens Base} {G:JP.Base→ JP.Space} (hG:ContDiff ℝ ∞ G)
    (hGO:MapsTo (lowJet G) S O) (n:ℕ) (b c:Bool) (z:ℝ)
    (U:ℕ→ Family S Euclidean)
    (hU: ∀ i,zaD.Represents G (l.zf5 n i) (U i))
    {p:Base} (hp:p∈ S):
    zbq.zkI (l.geometry G hG hGO) (cvV 0) U n b c z p=
      l.ziP n b c z G p+(if b && c then a p^2 else 0):=by
  rw [l.ZEB ha hG hGO n b c U hU z hp]
  unfold ziP
  ring
lemma Zpw {a:Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    (hamp:l.zdG a) {S:TopologicalSpace.Opens Base}
    {K:Set LowJet} (hK:IsCompact K) (hKO:K ⊆ O)
    (n:ℕ) (b c:Bool) (ℓ:Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0):
    ∃ d:ℕ,∀ (m:ℕ) (B:ℝ),1≤ B→ ∃ D:ℝ,0≤ D∧
      ∀ (G:JP.Base→ JP.Space) (hG:ContDiff ℝ ∞ G) (hGK:MapsTo (lowJet G) S K)
        (s z:ℝ),0 < z→ z≤ s→ s≤ 1→
      WB S s (m+(2*(n+1)+1)) B (lowJet G)→
      let g:=l.geometry G hG (fun _ hp=>hKO (hGK hp))
      ∀ U:ℕ→ Family S Euclidean,
        (∀ i,zaD.Represents G (l.zf5 n i) (U i))→
        U 0=g.initial→ (g.zdT U 1).fluct=0→
        (∀ r,1≤ r→ r≤ n→
          (g.zfB (cvV 0) U r).fluct=0∧
          (g.zfs (cvV 0) U r).fluct=0∧
          (g.zdT U (r+1)).fluct=0)→
      ∀ (H:Base→ ℝ),ContDiffOn ℝ ∞ H S→ ∀ E:ℝ,
      WB S s m E (l.ziP n b c z G-H)→
      WB S z m (D*z^(n+1)/s^d+E)
        (fun p=>inner ℝ
          (fderiv ℝ (zbp (fun q=>zaE.toEuclidean (G q))
            U ℓ (n+1) z) p
            (zbq.zfn (cvV 0) (cvV 1) b))
          (fderiv ℝ (zbp (fun q=>zaE.toEuclidean (G q))
            U ℓ (n+1) z) p
            (zbq.zfn (cvV 0) (cvV 1) c)) -
          (H p+(if b && c then a p^2 else 0))):=by
  obtain ⟨d,hd⟩:=l.ZpS (S:=S) hK hKO n b c ℓ hℓx hℓy
  refine ⟨d,?_⟩
  intro m B hB
  obtain ⟨D,hD,hbound⟩:=hd m B hB
  refine ⟨D,hD,?_⟩
  intro G hG hGK s z hz hzs hs1 hGb g U hU hinit hy hc H hH E hErr
  have hGO:MapsTo (lowJet G) S O:=fun _ hp=>hKO (hGK hp)
  have htail:=hbound G hG hGK s z hz hzs hs1 hGb U hU hinit hy hc
  have hbase:ContDiffOn ℝ ∞ (fun q=>zaE.toEuclidean (G q)) S:=
    (zaE.toEuclidean.contDiff.comp hG).contDiffOn
  have hfinite:=zK5 hbase U ℓ (n+1) z
  have hfd:=hfinite.fderiv_of_isOpen S.isOpen (m:= ∞) (by simp)
  have hmetric:ContDiffOn ℝ ∞ (fun p=>inner ℝ
      (fderiv ℝ (zbp (fun q=>zaE.toEuclidean (G q))
        U ℓ (n+1) z) p
        (zbq.zfn (cvV 0) (cvV 1) b))
      (fderiv ℝ (zbp (fun q=>zaE.toEuclidean (G q))
        U ℓ (n+1) z) p
        (zbq.zfn (cvV 0) (cvV 1) c))) S:=
    (hfd.clm_apply contDiffOn_const).inner ℝ (hfd.clm_apply contDiffOn_const)
  have hmean:=l.zMd hG hGO n b c z
  have hAmp:ContDiffOn ℝ ∞ (fun p=>if b && c then a p^2 else 0) S:=by
    split_ifs
    · exact (ha.pow 2).contDiffOn
    · exact contDiffOn_const
  have hMeanMetric:ContDiffOn ℝ ∞
      (zbq.zkI g (cvV 0) U n b c z) S:=by
    apply (hmean.add hAmp).congr
    intro p hp
    exact l.zZ4 hamp hG hGO n b c z U hU hp
  have hsErr:=hErr.zdg hz.le hzs
  have hb:=htail.add S.isOpen.uniqueDiffOn hz.le (hmetric.sub hMeanMetric)
    (hmean.sub hH) hsErr
  apply hb.congr
  intro p hp
  dsimp only [g]
  rw [l.zZ4 hamp hG hGO n b c z U hU hp]
  ring
end SR.SV.Loop
end
section
open scoped ContDiff Matrix
namespace SR.SV.Loop
open RM JP zaE zbm
open zaR
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
public def zur (n:ℕ):Fin 3→ Fin n→ Expression:=
  ![l.zkJ n true true,l.zkJ n true false,l.zkJ n false false]
public def zuq (n:ℕ) (z:ℝ) (G:JP.Base→ JP.Space):
    SM.Base→ zae.Tensor:=fun p=>
  ![l.ziP n true true z G (pI.symm p),
    l.ziP n true false z G (pI.symm p),
    l.ziP n false false z G (pI.symm p)]
lemma ZEG (n:ℕ) (k:Fin 3) (r:Fin n):
    (l.zur n k r).zam O:=by
  fin_cases k <;> exact l.zMe n _ _ r
lemma Xrs (n:ℕ) (k:Fin 3) (r:Fin n):
    (l.zur n k r).order≤ 2*(n+1)+1:=by
  fin_cases k <;> exact l.ZEF n _ _ r
private lemma zN4 {G:JP.Base→ JP.Space}
    (hG:ContDiff ℝ ∞ G) (p:SM.Base) (b c:Bool):
    RM.zaq (G ∘ pI.symm)
        (if b then SM.dx else SM.dy)
        (if c then SM.dx else SM.dy) p=
      inner ℝ
        (fderiv ℝ (fun q=>zaE.toEuclidean (G q))
          (pI.symm p)
          (zbq.zfn (cvV 0) (cvV 1) b))
        (fderiv ℝ (fun q=>zaE.toEuclidean (G q))
          (pI.symm p)
          (zbq.zfn (cvV 0) (cvV 1) c)):=by
  have hcomp (v:SM.Base):
      fderiv ℝ (G ∘ pI.symm) p v=
        fderiv ℝ G (pI.symm p) (pI.symm v):=by
    rw [fderiv_comp p (hG.differentiable (by simp) _) pI.symm.differentiableAt]
    change (fderiv ℝ G (pI.symm p))
      ((fderiv ℝ pI.symm.toContinuousLinearEquiv.toContinuousLinearMap p) v)=_
    rw [pI.symm.toContinuousLinearEquiv.toContinuousLinearMap.fderiv]
    rfl
  have heuc (v:JP.Base):
      fderiv ℝ (fun q=>zaE.toEuclidean (G q))
        (pI.symm p) v=
      zaE.toEuclidean (fderiv ℝ G (pI.symm p) v):=by
    change (fderiv ℝ ((zaE.toEuclidean:JP.Space→ Euclidean) ∘ G)
      (pI.symm p)) v=_
    rw [fderiv_comp (pI.symm p)
      zaE.toEuclidean.differentiableAt (hG.differentiable (by simp) _)]
    change (fderiv ℝ zaE.toEuclidean.toContinuousLinearMap
      (G (pI.symm p))) ((fderiv ℝ G (pI.symm p)) v)=_
    rw [zaE.toEuclidean.toContinuousLinearMap.fderiv]
    rfl
  have hdir (d:Bool):
      pI.symm (if d then SM.dx else SM.dy)=
        zbq.zfn (cvV 0) (cvV 1) d:=by
    cases d <;> ext i <;> fin_cases i <;> rfl
  change (fderiv ℝ (G ∘ pI.symm) p
    (if b then SM.dx else SM.dy)) ⬝ᵥ
    (fderiv ℝ (G ∘ pI.symm) p
      (if c then SM.dx else SM.dy))=_
  rw [hcomp,hcomp,heuc,heuc,zsa,hdir,hdir]
lemma ZrK
    {G:JP.Base→ JP.Space} (hG:ContDiff ℝ ∞ G)
    (n:ℕ) (z:ℝ):
    Perturbation.zfk (l.zur n) z G=
      l.zuq n z G:=by
  funext p k
  fin_cases k
  all_goals
    dsimp only [Perturbation.zfk,RM.za7,
      Perturbation.zb5,zuq,zur,
      ziP,Perturbation.eval,Pi.add_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two]
  · change RM.zaq (G ∘ pI.symm)
      SM.dx SM.dx p + _=_
    have hh:=zN4 hG p true true
    simp only [↓reduceIte] at hh
    rw [hh]
    rfl
  · change RM.zaq (G ∘ pI.symm)
      SM.dx SM.dy p + _=_
    have hh:=zN4 hG p true false
    simp only [Bool.false_eq_true,↓reduceIte] at hh
    rw [hh]
    rfl
  · change RM.zaq (G ∘ pI.symm)
      SM.dy SM.dy p + _=_
    have hh:=zN4 hG p false false
    simp only [Bool.false_eq_true,↓reduceIte] at hh
    rw [hh]
    rfl
end SR.SV.Loop
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.SV.Loop
open JP JP.Perturbation
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
lemma zZ7 {Q:Set LowJet} (hQ:IsCompact Q)
    (hQO:Q ⊆ O) (n:ℕ):
    ∃ P:Fin 3→ Fin n→ Expression,
      (∀ k r,(P k r).zam univ)∧
      (∀ k r,(P k r).order=(l.zur n k r).order)∧
      (∀ k r,(P k r).loss=(l.zur n k r).loss)∧
      ∀ (G:JP.Base→ JP.Space),ContDiff ℝ ∞ G→
        ∀ (z:ℝ) (p:JP.Base),lowJet G p∈ Q→
        zfk P z G (pI p)=
          l.zuq n z G (pI p):=by
  classical
  choose P hs ho hl he using fun k r=>Expression.zWv O.isOpen
    (l.ZEG n k r) hQ hQO
  refine ⟨P,hs,ho,hl,?_⟩
  intro G hG z p hp
  rw [← l.ZrK hG]
  have hpoly:zb5 P z G 0 (pI p)=
      zb5 (l.zur n) z G 0 (pI p):=by
    funext k
    unfold zb5
    apply Finset.sum_congr rfl
    intro r _
    rw [he k r G (pI.symm (pI p),0)
      (by simpa only [pI.symm_apply_apply] using hp)]
  change RM.za7 (G ∘ pI.symm) (pI p)+
    zb5 P z G 0 (pI p)=_
  rw [hpoly]
  rfl
end SR.SV.Loop
namespace SR.FS
open JP JP.Perturbation
local instance Xz3:NormedAddCommGroup TF:=inferInstance
local instance Xz4:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xz1: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xz2: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xz5 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xz6 (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zhy {n:ℕ} (i:A.centers) (P:Fin 3→ Fin n→ Expression)
    (j:A.centers):Fin 3→ Fin n→ Expression:=by
  classical
  exact if j=i then P else fun _ _=>Expression.coeff (fun _=>0)
omit [CompactSpace M] in
lemma zuQ {n:ℕ} (i:A.centers)
    {P:Fin 3→ Fin n→ Expression} (hP: ∀ k r,(P k r).zam univ):
    ∀ j k r,(A.zhy i P j k r).zam univ:=by
  classical
  intro j k r
  by_cases hji:j=i
  · simpa only [zhy,if_pos hji] using hP k r
  · simp only [zhy,if_neg hji,Expression.zam]
    exact contDiffOn_const
omit [CompactSpace M] in
lemma zRo {n:ℕ} (i:A.centers)
    (P:Fin 3→ Fin n→ Expression) (z:ℝ) (G:M→ Space):
    A.zen (A.zhy i P) z G=
      A.zaL A.zap i (fun y=>zaU
        (zb5 P z (A.zaj i G) 0 (pI y))):=by
  classical
  funext p
  unfold zen zba
  rw [Finset.sum_eq_single i]
  · simp [zhy]
  · intro j _ hji
    have hz:zb5 (A.zhy i P j) z (A.zaj j G) 0=0:=by
      funext x k
      simp only [zhy,if_neg hji,zb5,Expression.eval,
        mul_zero,Finset.sum_const_zero,Pi.zero_apply]
    simp only [hz,Pi.zero_apply,map_zero,zaL,smul_zero]
  · exact fun hi=>False.elim (hi (Finset.mem_univ _))
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation zbm zaR
local instance Xu5:NormedAddCommGroup TF:=inferInstance
local instance Xu6:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xu3: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xu4: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xu7 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xu8 (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZeO (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (f:SM.Base→ Space)
    (hf:ContDiff ℝ ∞ f)
    (hsp:tsupport f ⊆ (zad (A.zan i):Set SM.Base)):
    zaA (F+restore (i:M) (A.outer i) (f ∘ pI))-zaA F=
      A.zaL A.zap i (fun y=>zaU
        (RM.za7 (sC ∘ (A.zab i F+f)) (pI y)-
          RM.za7 (sC ∘ A.zab i F) (pI y))):=by
  have hrest:=ze2 (i:M) (A.outer_smooth i) (A.outer_support i)
    (hf.comp pI.contDiff)
  rw [zwI hF hrest]
  have he:(zaA F+zbN F (restore (i:M) (A.outer i) (f ∘ pI))+
      zaA (restore (i:M) (A.outer i) (f ∘ pI)))-zaA F=
      zbN F (restore (i:M) (A.outer i) (f ∘ pI))+
        zaA (restore (i:M) (A.outer i) (f ∘ pI)):=by abel
  rw [he,A.ZeN i hF f hf hsp,A.zOA i f hf hsp,
    ← A.zvJ]
  congr 1
  funext y
  have hcoord:sC ∘ (A.zab i F+f)=
      (fun x=>sC (A.zab i F x)+sC (f x)):=by
    funext x
    exact map_add sC _ _
  rw [hcoord]
  have hadd:=RM.zqI
    ((sC.contDiff.comp (A.zbl i hF)).differentiable
      (by simp) (pI y))
    ((sC.contDiff.comp hf).differentiable (by simp) (pI y))
  change RM.za7
    (fun x=>sC (A.zab i F x)+sC (f x))
    (pI y)=_ at hadd
  rw [hadd]
  simp only [Pi.add_apply]
  rw [← map_add]
  congr 1
  abel
lemma ZHY (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    {O:TopologicalSpace.Opens JP.Base} (U:ℕ→ Family O Space)
    {K:Set JP.Base} (hK:IsClosed K) (hKO:K ⊆ O)
    (hKA:K ⊆ (A.zan i:Set JP.Base))
    (hzero: ∀ j x,x ∉ K→ (U j).val x=0)
    (ℓ:JP.Base→L[ℝ] ℝ) (L:ℕ) (z:ℝ):
    zaA (A.zj4 i F U ℓ L z)-zaA F=
      A.zaL A.zap i (fun y=>zaU
        (RM.za7
          (sC ∘ zbp (A.zay i F) U ℓ L z ∘ pI.symm)
          (pI y)-
          RM.za7 (sC ∘ A.zab i F) (pI y))):=by
  let H:=zbp (A.zay i F) U ℓ L z-A.zay i F
  have hH:=(zoT (A.zcx i hF) U hK hKO
    (fun j x _ hx=>hzero j x hx) ℓ L z).sub (A.zcx i hF)
  have hs:=(zp8 (A.zay i F) U hK hzero ℓ L z).trans hKA
  have hsp:tsupport (H ∘ pI.symm) ⊆
      (zad (A.zan i):Set SM.Base):=by
    intro x hx
    have hh:=hs (zs8 H pI.symm
      pI.symm.continuous hx)
    exact ⟨pI.symm x,hh,pI.apply_symm_apply x⟩
  have hr:=A.ZeO i hF (H ∘ pI.symm)
    (hH.comp pI.symm.contDiff) hsp
  have he:(H ∘ pI.symm) ∘ pI=H:=by
    funext x
    simp
  have hb:A.zab i F+H ∘ pI.symm=
      zbp (A.zay i F) U ℓ L z ∘ pI.symm:=by
    funext x
    change A.zay i F (pI.symm x)+
      (zbp (A.zay i F) U ℓ L z (pI.symm x)-
        A.zay i F (pI.symm x))=_
    simp only [Function.comp_apply]
    abel
  rw [he,hb] at hr
  exact hr
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation zbm zaR
local instance Xzw:NormedAddCommGroup TF:=inferInstance
local instance Xzx:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xzu: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xzv: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xzy (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xzz (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZbI (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    {O:TopologicalSpace.Opens JP.Base} (U:ℕ→ Family O Space)
    {K:Set JP.Base} (hK:IsClosed K) (hKO:K ⊆ O)
    (hKA:K ⊆ (A.zan i:Set JP.Base))
    (hzero: ∀ j x,x ∉ K→ (U j).val x=0)
    (ℓ:JP.Base→L[ℝ] ℝ) (L:ℕ) (z:ℝ)
    {n:ℕ} (P:Fin 3→ Fin n→ Expression)
    (γ: ∀ x:M,CT x) (H:SM.Base→ zae.Tensor):
    zaA (A.zj4 i F U ℓ L z)-
        (γ+A.zaL A.zap i (fun y=>zaU (H (pI y))))=
      (A.zcK (A.zhy i P) z F-γ)+
        A.zaL A.zap i (fun y=>zaU
          (RM.za7
            (sC ∘ zbp (A.zay i F) U ℓ L z ∘ pI.symm)
              (pI y)-
            RM.za7 (sC ∘ A.zab i F) (pI y)-
            zb5 P z (A.zaj i F) 0 (pI y)-
            H (pI y))):=by
  have hm:=A.ZHY i hF U hK hKO hKA hzero ℓ L z
  have hp:=A.zRo i P z F
  have he:zaA (A.zj4 i F U ℓ L z)=zaA F+
      A.zaL A.zap i (fun y=>zaU
        (RM.za7
          (sC ∘ zbp (A.zay i F) U ℓ L z ∘ pI.symm)
            (pI y)-
          RM.za7 (sC ∘ A.zab i F) (pI y))):=by
    rw [← hm]
    abel
  rw [he,zcK,hp]
  funext p
  simp only [Pi.add_apply,Pi.sub_apply,zaL,map_sub,smul_sub]
  abel
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation zbm zaR WE
local instance Xzp:NormedAddCommGroup TF:=inferInstance
local instance Xzq:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xzn: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xzo: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xzr (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xzs (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zqA (i:A.centers) (F:M→ Space)
    {O:TopologicalSpace.Opens JP.Base} (U:ℕ→ Family O Space)
    (ℓ:JP.Base→L[ℝ] ℝ) (L:ℕ) (z:ℝ)
    {n:ℕ} (P:Fin 3→ Fin n→ Expression) (H:SM.Base→ zae.Tensor):
    SM.Base→ zae.Tensor:=
  RM.za7
    (sC ∘ zbp (A.zay i F) U ℓ L z ∘ pI.symm)-
    RM.za7 (sC ∘ A.zab i F)-
    zb5 P z (A.zaj i F) 0-H
lemma zM3 (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    {O:TopologicalSpace.Opens JP.Base} (U:ℕ→ Family O Space)
    {K:Set JP.Base} (hK:IsClosed K) (hKO:K ⊆ O)
    (hzero: ∀ j x,x ∉ K→ (U j).val x=0)
    (ℓ:JP.Base→L[ℝ] ℝ) (L:ℕ) (z:ℝ)
    {n:ℕ} {P:Fin 3→ Fin n→ Expression} (hP: ∀ k r,(P k r).zam univ)
    {H:SM.Base→ zae.Tensor} (hH:ContDiff ℝ ∞ H):
    ContDiff ℝ ∞ (A.zqA i F U ℓ L z P H):=by
  have ha:=zoT (A.zcx i hF) U hK hKO
    (fun j x _ hx=>hzero j x hx) ℓ L z
  have hmetric (f:SM.Base→ RM.RVec 4) (hf:ContDiff ℝ ∞ f):
      ContDiff ℝ ∞ (RM.za7 f):=
    contDiffOn_univ.mp (RM.zlg isOpen_univ hf.contDiffOn)
  exact (((hmetric _ (sC.contDiff.comp (ha.comp pI.symm.contDiff))).sub
    (hmetric _ (sC.contDiff.comp (A.zbl i hF)))).sub
    (zwf hP (A.za3 i hF) z)).sub hH
lemma Xu1 (i:A.centers) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (F:M→ Space),ContMDiff pM sM ∞ F→
    ∀ (O:TopologicalSpace.Opens JP.Base) (U:ℕ→ Family O Space)
      (K:Set JP.Base),IsClosed K→ K ⊆ O→
      K ⊆ (A.zan i:Set JP.Base)→
      (∀ j x,x ∉ K→ (U j).val x=0)→
    ∀ (ℓ:JP.Base→L[ℝ] ℝ) (L:ℕ) (z:ℝ) (n:ℕ)
      (P:Fin 3→ Fin n→ Expression),(∀ k r,(P k r).zam univ)→
    ∀ (γ: ∀ x:M,CT x),
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (γ x))→
    ∀ (H:SM.Base→ zae.Tensor),ContDiff ℝ ∞ H→
    ∀ (s C E:ℝ),0 < s→ s≤ 1→ 0≤ E→
      A.TW s m C (A.zcK (A.zhy i P) z F-γ)→
      WE.WB univ s m E (A.zqA i F U ℓ L z P H)→
      A.TW s m (C+D*E)
        (zaA (A.zj4 i F U ℓ L z)-
          (γ+A.zaL A.zap i (fun y=>zaU (H (pI y))))):=by
  obtain ⟨D,hD,hd⟩:=A.ZfP i m
  refine ⟨D,hD,?_⟩
  intro F hF O U K hK hKO hKA hzero ℓ L z n P hP γ hγ H hH s C E hs hs1 hE hmean hrem
  have hR:=A.zM3 i hF U hK hKO hzero ℓ L z hP hH
  have hr:=hd _ s E hs hs1 hE hR hrem
  have hRs:=A.zmy A.zap A.zb1 i
    (zaU.contDiff.comp (hR.comp pI.contDiff))
  have hm:=(A.zrk (A.zuQ i hP) hF z).sub_section hγ
  have hb:=A.zia hm hRs hs.le hmean hr
  rw [A.ZbI i hF U hK hKO hKA hzero ℓ L z P γ H]
  exact hb
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation zbm zaR WE
local instance XzN:NormedAddCommGroup TF:=inferInstance
local instance XzO:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XzL: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XzM: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XzP (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XzQ (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZHW (i:A.centers)
    {V:Set JP.Base} (hV:IsOpen V)
    (houter:(chart (i:M)) '' tsupport (A.outer i) ⊆ V) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (F:M→ Space),ContMDiff pM sM ∞ F→
    ∀ (O:TopologicalSpace.Opens JP.Base) (U:ℕ→ Family O Space)
      (K:Set JP.Base),IsClosed K→ K ⊆ O→
      K ⊆ (A.zan i:Set JP.Base)→
      (∀ j x,x ∉ K→ (U j).val x=0)→
    ∀ (ℓ:JP.Base→L[ℝ] ℝ) (L:ℕ) (z:ℝ) (n:ℕ)
      (P:Fin 3→ Fin n→ Expression),(∀ k r,(P k r).zam univ)→
    ∀ (γ: ∀ x:M,CT x),
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (γ x))→
    ∀ (H:SM.Base→ zae.Tensor),ContDiff ℝ ∞ H→
    ∀ (s C E:ℝ),0 < s→ s≤ 1→ 0≤ E→
      A.TW s m C (A.zcK (A.zhy i P) z F-γ)→
      WE.WB (pI.symm ⁻¹' V) s m E (A.zqA i F U ℓ L z P H)→
      A.TW s m (C+D*E)
        (zaA (A.zj4 i F U ℓ L z)-
          (γ+A.zaL A.zap i (fun y=>zaU (H (pI y))))):=by
  obtain ⟨D,hD,hd⟩:=A.ZRb i hV houter m
  refine ⟨D,hD,?_⟩
  intro F hF O U K hK hKO hKA hzero ℓ L z n P hP γ hγ H hH s C E hs hs1 hE hmean hrem
  have hR:=A.zM3 i hF U hK hKO hzero ℓ L z hP hH
  have hr:=hd _ s E hs hs1 hE hR hrem
  have hRs:=A.zmy A.zap A.zb1 i
    (zaU.contDiff.comp (hR.comp pI.contDiff))
  have hm:=(A.zrk (A.zuQ i hP) hF z).sub_section hγ
  have hb:=A.zia hm hRs hs.le hmean hr
  rw [A.ZbI i hF U hK hKO hKA hzero ℓ L z P γ H]
  exact hb
end SmoothingAtlas
end SR.FS
end
section
open scoped ContDiff Matrix
namespace SR.zbm
open JP JP.Perturbation SM
lemma zMo {f:JP.Base→ SR.Space}
    (hf:ContDiff ℝ ∞ f) (p:JP.Base) (b c:Bool):
    RM.zaq (sC ∘ f ∘ pI.symm)
      (if b then dx else dy) (if c then dx else dy) (pI p)=
      inner ℝ
        (fderiv ℝ f p (zbq.zfn (cvV 0) (cvV 1) b))
        (fderiv ℝ f p (zbq.zfn (cvV 0) (cvV 1) c)):=by
  have he:=zzv (f ∘ pI.symm)
    ((hf.comp pI.symm.contDiff).differentiable (by simp) (pI p))
    (if b then dx else dy) (if c then dx else dy)
  rw [RM.zKO] at he
  have hd (v:SM.Base):
      fderiv ℝ (f ∘ pI.symm) (pI p) v=
        fderiv ℝ f p (pI.symm v):=by
    rw [fderiv_comp _ (hf.differentiable (by simp) _)
      pI.symm.differentiableAt]
    simp only [ContinuousLinearMap.comp_apply,pI.symm_apply_apply]
    change (fderiv ℝ f p)
      ((fderiv ℝ pI.symm.toContinuousLinearEquiv.toContinuousLinearMap
        (pI p)) v)=_
    rw [pI.symm.toContinuousLinearEquiv.toContinuousLinearMap.fderiv]
    rfl
  have hdir (d:Bool):pI.symm (if d then dx else dy)=
      zbq.zfn (cvV 0) (cvV 1) d:=by
    cases d <;> ext i <;> fin_cases i <;> rfl
  simpa only [Function.comp_assoc,hd,hdir] using he
lemma ZFb {f:JP.Base→ SR.Space}
    (hf:ContDiff ℝ ∞ f) (p:JP.Base):
    RM.za7 (sC ∘ f ∘ pI.symm)
      (pI p)=
    ![inner ℝ (fderiv ℝ f p (cvV 0)) (fderiv ℝ f p (cvV 0)),
      inner ℝ (fderiv ℝ f p (cvV 0)) (fderiv ℝ f p (cvV 1)),
      inner ℝ (fderiv ℝ f p (cvV 1)) (fderiv ℝ f p (cvV 1))]:=by
  ext k
  fin_cases k
  · exact zMo hf p true true
  · exact zMo hf p true false
  · exact zMo hf p false false
end SR.zbm
end
section
open Set
open scoped ContDiff BigOperators
namespace SR.SV.Loop
open RM JP zaE zbm zaR WE
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
lemma ZWa {a:JP.Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    (hamp:l.zdG a) {S:TopologicalSpace.Opens JP.Base}
    {K:Set LowJet} (hK:IsCompact K) (hKO:K ⊆ O)
    (n:ℕ) (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0):
    ∃ loss:ℕ,∀ (m:ℕ) (B:ℝ),1≤ B→ ∃ D:ℝ,0≤ D∧
      ∀ (G:JP.Base→ JP.Space) (hG:ContDiff ℝ ∞ G)
        (hGK:MapsTo (lowJet G) S K) (s z:ℝ),0 < z→ z≤ s→ s≤ 1→
      WB S s (m+(2*(n+1)+1)) B (lowJet G)→
      let g:=l.geometry G hG (fun _ hp=>hKO (hGK hp))
      ∀ U:ℕ→ Family S Euclidean,
        (∀ i,zaD.Represents G (l.zf5 n i) (U i))→
        U 0=g.initial→ (g.zdT U 1).fluct=0→
        (∀ r,1≤ r→ r≤ n→
          (g.zfB (cvV 0) U r).fluct=0∧
          (g.zfs (cvV 0) U r).fluct=0∧
          (g.zdT U (r+1)).fluct=0)→
      ∀ b c:Bool,WB S z m (D*z^(n+1)/s^loss)
        (fun p=>inner ℝ
          (fderiv ℝ (zbp (fun q=>zaE.toEuclidean (G q))
            U ℓ (n+1) z) p
            (zbq.zfn (cvV 0) (cvV 1) b))
          (fderiv ℝ (zbp (fun q=>zaE.toEuclidean (G q))
            U ℓ (n+1) z) p
            (zbq.zfn (cvV 0) (cvV 1) c))-
          (l.ziP n b c z G p+(if b && c then a p^2 else 0))):=by
  classical
  choose d hd using fun bc:Bool × Bool=>l.Zpw ha hamp hK hKO n bc.1 bc.2 ℓ hℓx hℓy
  let loss:=Finset.univ.sup d
  refine ⟨loss,?_⟩
  intro m B hB
  choose C hC hc using fun bc:Bool × Bool=>hd bc m B hB
  let D:= ∑ bc:Bool × Bool,C bc
  have hD:0≤ D:=Finset.sum_nonneg (fun bc _=>hC bc)
  have hCD (bc:Bool × Bool):C bc≤ D:=
    Finset.single_le_sum (fun bc _=>hC bc) (Finset.mem_univ _)
  refine ⟨D,hD,?_⟩
  intro G hG hGK s z hz hzs hs1 hGb g U hU hinit hy hcoeff b c
  have hs:0 < s:=hz.trans_le hzs
  have hmean:=l.zMd hG (fun _ hp=>hKO (hGK hp)) n b c z
  have hzero:WB S s m 0
      (l.ziP n b c z G-l.ziP n b c z G):=by
    have he:l.ziP n b c z G-l.ziP n b c z G=(fun _=>(0:ℝ)):=by
      funext p
      exact sub_self _
    rw [he]
    exact zdF (S:Set JP.Base) s m (F:=ℝ)
  have hb:=hc (b,c) G hG hGK s z hz hzs hs1 hGb U hU hinit hy hcoeff
    (l.ziP n b c z G) hmean 0 hzero
  simp only [add_zero] at hb
  apply hb.mono_const
  have hdl:d (b,c)≤ loss:=Finset.le_sup (Finset.mem_univ _)
  have hp:s^loss≤ s^d (b,c):=pow_le_pow_of_le_one hs.le hs1 hdl
  calc
    C (b,c)*z^(n+1)/s^d (b,c)≤ D*z^(n+1)/s^d (b,c):=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hCD (b,c)) (pow_nonneg hz.le _)) (pow_nonneg hs.le _)
    _≤ D*z^(n+1)/s^loss:=div_le_div_of_nonneg_left
      (mul_nonneg hD (pow_nonneg hz.le _)) (pow_pos hs _) hp
end SR.SV.Loop
end
section
open Set
open scoped ContDiff Matrix
namespace SR.SV.Loop
open RM JP zaE zbm zaR WE
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
lemma ZV8 {a:JP.Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    (hamp:l.zdG a) {S:TopologicalSpace.Opens JP.Base}
    {K:Set LowJet} (hK:IsCompact K) (hKO:K ⊆ O)
    (n:ℕ) (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0):
    ∃ loss:ℕ,∀ (m:ℕ) (B:ℝ),1≤ B→ ∃ D:ℝ,0≤ D∧
      ∀ (G:JP.Base→ JP.Space) (hG:ContDiff ℝ ∞ G)
        (hGK:MapsTo (lowJet G) S K) (s z:ℝ),0 < z→ z≤ s→ s≤ 1→
      WB S s (m+(2*(n+1)+1)) B (lowJet G)→
      let g:=l.geometry G hG (fun _ hp=>hKO (hGK hp))
      ∀ U:ℕ→ Family S Euclidean,
        (∀ i,zaD.Represents G (l.zf5 n i) (U i))→
        (∀ i,ContDiff ℝ ∞ (fun y:JP.Base × ℝ=>(U i).val y.1 (y.2:Period)))→
        U 0=g.initial→ (g.zdT U 1).fluct=0→
        (∀ r,1≤ r→ r≤ n→
          (g.zfB (cvV 0) U r).fluct=0∧
          (g.zfs (cvV 0) U r).fluct=0∧
          (g.zdT U (r+1)).fluct=0)→
      WB S z m (D*z^(n+1)/s^loss)
        (fun p=>RM.za7
          (sC ∘ zbp (fun q=>zaE.toEuclidean (G q)) U ℓ (n+1) z ∘
            pI.symm) (pI p)-
          l.zuq n z G (pI p)-![a p^2,0,0]):=by
  obtain ⟨loss,hb⟩:=l.ZWa ha hamp hK hKO n ℓ hℓx hℓy
  refine ⟨loss,?_⟩
  intro m B hB
  obtain ⟨D,hD,hd⟩:=hb m B hB
  refine ⟨D,hD,?_⟩
  intro G hG hGK s z hz hzs hs1 hGb g U hrep hU hinit hy hcoeff
  have hs:0 < s:=hz.trans_le hzs
  have hGO:MapsTo (lowJet G) S O:=fun _ hp=>hKO (hGK hp)
  let f:=zbp (fun q=>zaE.toEuclidean (G q)) U ℓ (n+1) z
  have hf:ContDiff ℝ ∞ f:=by
    exact zbz.zK5 (zaE.toEuclidean.contDiff.comp hG)
      (zqf U hU) ℓ (n+1) z
  let E:Bool→ Bool→ JP.Base→ ℝ:=fun b c p=>
    inner ℝ
      (fderiv ℝ f p (zbq.zfn (cvV 0) (cvV 1) b))
      (fderiv ℝ f p (zbq.zfn (cvV 0) (cvV 1) c))-
      (l.ziP n b c z G p+(if b && c then a p^2 else 0))
  have hEs (b c:Bool):ContDiffOn ℝ ∞ (E b c) S:=by
    have hdf:=hf.fderiv_right (m:= ∞) (by simp)
    apply ((hdf.clm_apply contDiff_const).inner ℝ (hdf.clm_apply contDiff_const)).contDiffOn.sub
    apply (l.zMd hG hGO n b c z).add
    split_ifs
    · exact (ha.pow 2).contDiffOn
    · exact contDiffOn_const
  have hEb (b c:Bool):WB S z m (D*z^(n+1)/s^loss) (E b c):=
    hd G hG hGK s z hz hzs hs1 hGb U hrep hinit hy hcoeff b c
  let bf:Fin 3→ Bool:= ![true,true,false]
  let cf:Fin 3→ Bool:= ![true,false,false]
  have hbvec:=WB.pi S.isOpen.uniqueDiffOn hz
    (div_nonneg (mul_nonneg hD (pow_nonneg hz.le _)) (pow_nonneg hs.le _))
    (fun k:Fin 3=>hEs (bf k) (cf k)) (fun k=>hEb (bf k) (cf k))
  have heq:(fun p=>RM.za7
      (sC ∘ f ∘ pI.symm) (pI p)-
      l.zuq n z G (pI p)-![a p^2,0,0])=
        (fun p k=>E (bf k) (cf k) p):=by
    funext p k
    rw [ZFb hf p]
    fin_cases k <;>
      simp [E,bf,cf,zuq,zbq.zfn]
    ring
  rw [heq]
  exact hbvec
end SR.SV.Loop
end
section
open Set
open scoped ContDiff Matrix
namespace SR.SV.Loop
open RM JP zaE zbm zaR WE
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
lemma ZgU {a:JP.Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    (hamp:l.zdG a) {S:TopologicalSpace.Opens JP.Base}
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (n:ℕ) (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0):
    ∃ loss:ℕ,∀ (m:ℕ) (B:ℝ),1≤ B→ ∃ C D:ℝ,0≤ C∧0≤ D∧
      ∀ (G:JP.Base→ JP.Space) (_hG:ContDiff ℝ ∞ G)
        (_hGQ:MapsTo (lowJet G) S Q),
      ∀ K:Set JP.Base,IsClosed K→ K ⊆ S→
        (∀ p∈ S,p ∉ K→ ∀ t,l.velocity (lowJet G p,t)=normal (lowJet G p))→
      ∃ U:ℕ→ Family S Euclidean,
        (∀ i,ContDiff ℝ ∞ (fun y:JP.Base × ℝ=>(U i).val y.1 (y.2:Period)))∧
        (∀ i p,p ∉ K→ (U i).val p=0)∧
        (∀ i,zaD.Represents G (l.zf5 n i) (U i))∧
        U 0=(l.geometry G _hG (fun _ hp=>hQO (_hGQ hp))).initial∧
        ∀ (s z:ℝ),0 < z→ z≤ s→ s≤ 1→
          WB S s (m+(2*(n+1)+1)) B (lowJet G)→
          WB S z m (C*z/s^loss)
            (fun p=>zbp (fun q=>zaE.toEuclidean (G q))
              U ℓ (n+1) z p-zaE.toEuclidean (G p))∧
          WB S z m (D*z^(n+1)/s^loss)
            (fun p=>RM.za7
              (sC ∘ zbp (fun q=>zaE.toEuclidean (G q))
                U ℓ (n+1) z ∘ pI.symm) (pI p)-
              l.zuq n z G (pI p)-![a p^2,0,0]):=by
  obtain ⟨dc,hc⟩:=l.ZlV (S:=S) hQ hQO n ℓ
  obtain ⟨de,he⟩:=l.ZV8 (S:=S) ha hamp hQ hQO n ℓ hℓx hℓy
  refine ⟨max dc de,?_⟩
  intro m B hB
  obtain ⟨C,hC,hcb⟩:=hc m B hB
  obtain ⟨D,hD,heb⟩:=he m B hB
  refine ⟨C,D,hC,hD,?_⟩
  intro G hG hGQ K hK hKS hv
  obtain ⟨U,hinit,_,hU,hzero,hy,hcoeff,hrep,hbound⟩:=hcb G hG hGQ K hK hKS hv
  refine ⟨U,hU,hzero,hrep,hinit,?_⟩
  intro s z hz hzs hs1 hb
  have hs:0 < s:=hz.trans_le hzs
  have hden (d:ℕ) (hd:d≤ max dc de):s^(max dc de)≤ s^d:=
    pow_le_pow_of_le_one hs.le hs1 hd
  constructor
  · exact (hbound s z hz hzs hs1 (hb.zaH (by omega))).mono_const
      (div_le_div_of_nonneg_left (mul_nonneg hC hz.le)
        (pow_pos hs _) (hden dc (le_max_left _ _)))
  · exact (heb G hG hGQ s z hz hzs hs1 hb U hrep hU hinit hy hcoeff).mono_const
      (div_le_div_of_nonneg_left (mul_nonneg hD (pow_nonneg hz.le _))
        (pow_pos hs _) (hden de (le_max_right _ _)))
end SR.SV.Loop
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation zbm zaR WE
local instance XzC:NormedAddCommGroup TF:=inferInstance
local instance XzD:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XzA: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XzB: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XzE (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XzF (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma zKI (i:A.centers) (G:M→ Space):
    (fun p=>zaE.toEuclidean (A.zaj i G p))=
      A.zay i G:=by
  funext p
  exact sC.symm_apply_apply _
omit [CompactSpace M] in
lemma ZH0 (i:A.centers) (G:M→ Space)
    {S:TopologicalSpace.Opens JP.Base} (U:ℕ→ Family S Space)
    (ℓ:JP.Base→L[ℝ] ℝ) (L:ℕ) (z:ℝ)
    {n:ℕ} (P:Fin 3→ Fin n→ Expression) (H:SM.Base→ zae.Tensor)
    (p:SM.Base):
    A.zqA i G U ℓ L z P H p=
      RM.za7
        (sC ∘ zbp (A.zay i G) U ℓ L z ∘ pI.symm) p-
      zfk P z (A.zaj i G) p-H p:=by
  unfold zqA zfk
  rw [A.zei]
  simp only [Pi.sub_apply,Pi.add_apply]
  abel
lemma ZgW (i:A.centers)
    {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
    {a:JP.Base→ ℝ} (ha:ContDiff ℝ ∞ a) (hamp:l.zdG a)
    (S:TopologicalSpace.Opens JP.Base)
    (houter:(chart (i:M)) '' tsupport (A.outer i) ⊆ S)
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (n:ℕ) (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0):
    ∃ P:Fin 3→ Fin n→ Expression,(∀ k r,(P k r).zam univ)∧
    ∃ loss:ℕ,∀ (m:ℕ) (B:ℝ),1≤ B→ ∃ Dv D:ℝ,0≤ Dv∧0≤ D∧
      ∀ (G:M→ Space) (hG:ContMDiff pM sM ∞ G)
        (hGQ:MapsTo (lowJet (A.zaj i G)) S Q),
      ∀ K:Set JP.Base,IsClosed K→ K ⊆ S→
      K ⊆ (A.zan i:Set JP.Base)→
      (∀ p∈ S,p ∉ K→ ∀ t,
        l.velocity (lowJet (A.zaj i G) p,t)=SV.normal (lowJet (A.zaj i G) p))→
      ∃ U:ℕ→ Family S Space,
        (∀ j p,p ∉ K→ (U j).val p=0)∧
        (∀ j,ContDiff ℝ ∞ (fun y:JP.Base × ℝ=>(U j).val y.1 (y.2:Period)))∧
        (∀ j,zaD.Represents (A.zaj i G) (l.zf5 n j) (U j))∧
        U 0=(l.geometry (A.zaj i G) (A.za3 i hG)
          (fun _ hp=>hQO (hGQ hp))).initial∧
        (∀ z,ContMDiff pM sM ∞ (A.zj4 i G U ℓ (n+1) z))∧
      ∀ (s z:ℝ),0 < z→ z≤ s→ s≤ 1→
        WE.WB S s (m+(2*(n+1)+1)) B (lowJet (A.zaj i G))→
      A.WB z m (Dv*z/s^loss) (A.zj4 i G U ℓ (n+1) z-G)∧
      ∀ (γ: ∀ x:M,CT x),
        ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
          (fun x=>TotalSpace.mk' TF x (γ x))→
      ∀ C:ℝ,A.TW z m C
        (A.zcK (A.zhy i P) z G-γ)→
      A.TW z m (C+D*z^(n+1)/s^loss)
        (zaA (A.zj4 i G U ℓ (n+1) z)-
          (γ+A.zaL A.zap i (fun y=>zaU ![a y^2,0,0]))):=by
  obtain ⟨P,hP,_,_,hmean⟩:=l.zZ7 hQ hQO n
  obtain ⟨loss,hloss⟩:=l.ZgU (S:=S) ha hamp hQ hQO n ℓ hℓx hℓy
  refine ⟨P,hP,loss,?_⟩
  intro m B hB
  obtain ⟨C₀,D₀,hC₀,hD₀,hconstruct⟩:=hloss m B hB
  obtain ⟨Dr,hDr,hr⟩:=A.ZHW i S.isOpen houter m
  obtain ⟨Dv,hDv,hvb⟩:=A.ZHX i m
  refine ⟨Dv*C₀,Dr*D₀,mul_nonneg hDv hC₀,mul_nonneg hDr hD₀,?_⟩
  intro G hG hGQ K hK hKS hKA hv
  have hGj:=A.za3 i hG
  obtain ⟨U,hU,hzero,hrep,hinit,hrem⟩:=hconstruct (A.zaj i G) hGj hGQ K hK hKS hv
  refine ⟨U,hzero,hU,hrep,hinit,
    fun z=>A.ZHZ i hG U hK hKS hzero ℓ (n+1) z,?_⟩
  intro s z hz hzs hs1 hGb
  have hs:0 < s:=hz.trans_le hzs
  have hz1:z≤ 1:=hzs.trans hs1
  have hlocalIncrement:WE.WB S z m (C₀*z/s^loss)
      (zbp (A.zay i G) U ℓ (n+1) z-A.zay i G):=by
    apply (hrem s z hz hzs hs1 hGb).1.congr
    intro p _
    simp only [zaE.toEuclidean,zaj,Function.comp_apply,
      ContinuousLinearEquiv.symm_apply_apply,Pi.sub_apply]
  refine ⟨?_,?_⟩
  · have hv:=hvb G hG S U K hK hKS hzero ℓ (n+1) z z (C₀*z/s^loss) hz hz1
      (div_nonneg (mul_nonneg hC₀ hz.le) (pow_nonneg hs.le _)) hlocalIncrement
    simpa only [mul_div_assoc,mul_assoc] using hv
  intro γ hγ C hsolved
  let H:SM.Base→ zae.Tensor:=fun x=> ![a (pI.symm x)^2,0,0]
  have hH:ContDiff ℝ ∞ H:=by
    apply contDiff_pi.mpr
    intro k
    fin_cases k
    · exact (ha.comp pI.symm.contDiff).pow 2
    · exact contDiff_const
    · exact contDiff_const
  have hR:=A.zM3 i hG U hK hKS hzero ℓ (n+1) z hP hH
  have hlocal:WE.WB S z m (D₀*z^(n+1)/s^loss)
      (A.zqA i G U ℓ (n+1) z P H ∘ pI):=by
    apply (hrem s z hz hzs hs1 hGb).2.congr
    intro p hp
    rw [Function.comp_apply,A.ZH0,
      hmean _ hGj z p (hGQ hp),← A.zKI i G]
    simp only [H,pI.symm_apply_apply]
  have htransport:=zyh pI.symm S.isOpen
    (hR.comp pI.contDiff) hlocal
  have heq:(A.zqA i G U ℓ (n+1) z P H ∘ pI) ∘
      pI.symm=A.zqA i G U ℓ (n+1) z P H:=by
    funext p
    simp
  change WE.WB (pI.symm ⁻¹' (S:Set JP.Base))
    z m (D₀*z^(n+1)/s^loss) ((A.zqA i G U ℓ (n+1) z P H ∘
      pI) ∘ pI.symm) at htransport
  rw [heq] at htransport
  have hb:=hr G hG S U K hK hKS hKA hzero ℓ (n+1) z n P hP γ hγ H hH
    z C (D₀*z^(n+1)/s^loss) hz hz1
    (div_nonneg (mul_nonneg hD₀ (pow_nonneg hz.le _)) (pow_nonneg hs.le _)) hsolved htransport
  simpa only [H,pI.symm_apply_apply,mul_div_assoc,mul_assoc] using hb
end SmoothingAtlas
end SR.FS
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR.RM
open SM WE
lemma ZCd (c:ℝ):IsOpen
    {J:zeL | NF.gramDet (J 0) (J 1)≠ 0∧c < ‖zqS J‖}:=by
  apply isOpen_iff_mem_nhds.mpr
  intro J hJ
  have hd:Continuous (fun K:zeL=>NF.gramDet (K 0) (K 1)):=by
    unfold NF.gramDet dotProduct
    fun_prop
  exact (hd.continuousAt.eventually_ne hJ.1).and
    ((zJw hJ.1).continuousAt.norm.preimage_mem_nhds
      (isOpen_Ioi.mem_nhds hJ.2))
lemma ZpO {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {K:Set Base} (hK:IsCompact K)
    (hI: ∀ p∈ K,Function.Injective (fderiv ℝ F p))
    (hB: ∀ p∈ K,zak F p≠ 0):
    ∃ ε c:ℝ,0 < ε∧0 < c∧ ∀ G:RField 4,
      (∀ p∈ K,‖zbY G p-zbY F p‖ < ε)→
      ∀ p∈ K,Function.Injective (fderiv ℝ G p)∧c < ‖zak G p‖ :=by
  let Q:=zbY F '' K
  have hQ:IsCompact Q:=hK.image (zrG hF).continuous
  have hD: ∀ J∈ Q,NF.gramDet (J 0) (J 1)≠ 0:=by
    rintro J ⟨p,hp,rfl⟩
    exact zfX _ (hI p hp)
  have hN: ∀ J∈ Q,0 < ‖zqS J‖ :=by
    rintro J ⟨p,hp,rfl⟩
    exact norm_pos_iff.mpr (hB p hp)
  by_cases hQne:Q.Nonempty
  · have hcont:ContinuousOn (fun J=>‖zqS J‖) Q:=
      fun J hJ=>((zJw (hD J hJ)).continuousAt.norm).continuousWithinAt
    obtain ⟨J,hJ,hmin⟩:=hQ.exists_isMinOn hQne hcont
    let c:=‖zqS J‖/2
    have hc:0 < c:=half_pos (hN J hJ)
    have hsub:Q ⊆ {H:zeL |
        NF.gramDet (H 0) (H 1)≠ 0∧c < ‖zqS H‖}:=by
      intro H hH
      exact ⟨hD H hH,(half_lt_self (hN J hJ)).trans_le (hmin hH)⟩
    obtain ⟨ε,hε,he⟩:=hQ.exists_thickening_subset_open (ZCd c) hsub
    refine ⟨ε,c,hε,hc,?_⟩
    intro G hGF p hp
    have hmem:=he (Metric.mem_thickening_iff.mpr
      ⟨zbY F p,mem_image_of_mem _ hp,by simpa only [dist_eq_norm] using hGF p hp⟩)
    exact ⟨zmP _ hmem.1,hmem.2⟩
  · refine ⟨1,1,zero_lt_one,zero_lt_one,?_⟩
    intro G _ p hp
    exact False.elim (hQne ⟨zbY F p,mem_image_of_mem _ hp⟩)
lemma ZpN {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {K:Set Base} (hK:IsCompact K)
    (hI: ∀ p∈ K,Function.Injective (fderiv ℝ F p))
    (hB: ∀ p∈ K,zak F p≠ 0):
    ∃ ε c:ℝ,0 < ε∧0 < c∧ ∀ G:RField 4,ContDiff ℝ ∞ G→
      ∀ b:ℝ,0≤ b→ b < ε→ SR.WE.WB univ 1 2 b (G-F)→
      ∀ p∈ K,Function.Injective (fderiv ℝ G p)∧c < ‖zak G p‖ :=by
  obtain ⟨ε,c,hε,hc,he⟩:=ZpO hF hK hI hB
  refine ⟨ε,c,hε,hc,?_⟩
  intro G hG b hb hbε hclose
  apply he G
  intro p _
  have hh:=zMA (hG.sub hF) hb hclose p
  change ‖zbY (G-F) p‖ ≤ b at hh
  rw [zGm hG hF] at hh
  exact hh.trans_lt hbε
end SR.RM
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR.FS
open SM RM zai WE JP.Perturbation
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZpB {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (i:A.centers)
    (K:TopologicalSpace.Compacts SM.Base)
    (hI: ∀ x∈ (K:Set SM.Base),
      Function.Injective (fderiv ℝ (sC ∘ A.zab i F) x))
    (hB: ∀ x∈ (K:Set SM.Base),
      zak (sC ∘ A.zab i F) x≠ 0):
    ∃ ρ c:ℝ,0 < ρ∧0 < c∧ ∀ G:M→ Space,
      ContMDiff pM sM ∞ G→ ∀ b:ℝ,0≤ b→ b < ρ→
      A.WB 1 2 b (G-F)→ ∀ x∈ (K:Set SM.Base),
      c < ‖zak (sC ∘ A.zab i G) x‖ :=by
  obtain ⟨r,c,hr,hc,hmargin⟩:=ZpN
    (sC.contDiff.comp (A.zbl i hF)) K.isCompact hI hB
  obtain ⟨D,hD,hd⟩:=A.ziW (V:=Space) i 2
  let L:=‖sC.toContinuousLinearMap‖*D
  have hL:0≤ L:=mul_nonneg (norm_nonneg _) hD
  have hLp:0 < 1+L:=by linarith
  refine ⟨r/(1+L),c,div_pos hr hLp,hc,?_⟩
  intro G hG b hb hbr hclose x hx
  have hread:=hd (G-F) 1 b zero_lt_one le_rfl hb (hG.sub hF) hclose
  have hlocal:=hread.linear uniqueDiffOn_univ zero_le_one
    (A.zbl i (hG.sub hF)).contDiffOn sC.toContinuousLinearMap
  change WE.WB univ 1 2 _
    (sC ∘ A.zab i (G-F)) at hlocal
  have he:sC ∘ A.zab i (G-F)=
      (sC ∘ A.zab i G)-(sC ∘ A.zab i F):=by
    rw [A.zor]
    funext y
    exact map_sub sC _ _
  rw [he] at hlocal
  have hsize:L*b < r:=by
    have hh:=(lt_div_iff₀ hLp).mp hbr
    nlinarith
  exact (hmargin (sC ∘ A.zab i G)
    (sC.contDiff.comp (A.zbl i hG)) (L*b)
    (mul_nonneg hL hb) hsize (by simpa only [L,mul_assoc] using hlocal) x hx).2
end SmoothingAtlas
namespace zaI
lemma Zig {g:SmoothMetric M} {F:M→ Space}
    (data:zaI g F) (hF:ContMDiff pM sM ∞ F):
    ∃ ρ c:ℝ,0 < ρ∧0 < c∧ ∀ G:M→ Space,
      ContMDiff pM sM ∞ G→ ∀ b:ℝ,0≤ b→ b < ρ→
      data.A.WB 1 2 b (G-F)→ ∀ i x,
      x∈ (zad (data.A.zan i):Set SM.Base)→
      c < ‖zak (sC ∘ data.A.zab i G) x‖ :=by
  have hlocal (i:data.A.centers):=data.A.ZpB hF i
    (zad (data.A.zan i)) (data.immersion i) (fun x hx=>by
      intro hz
      have hh:=(data.pure_good i 0 x hx).2
      simp only [hz,zaF,Pi.zero_apply,smul_zero,add_zero,ne_eq,not_true_eq_false] at hh)
  choose ρ c hρ hc hmargin using hlocal
  obtain ⟨ρ₀,hρ₀,_,hρall⟩:=zgo ρ hρ
  obtain ⟨c₀,hc₀,_,hcall⟩:=zgo c hc
  refine ⟨ρ₀,c₀,hρ₀,hc₀,?_⟩
  intro G hG b hb hbρ hclose i x hx
  exact (hcall i).trans_lt (hmargin i G hG b hb (hbρ.trans_le (hρall i)) hclose x hx)
end zaI
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open SM RM zai JP JP.Perturbation
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace zaI
variable {g:SmoothMetric M} {F:M→ Space}
lemma zNK (data:zaI g F)
    (hF:ContMDiff pM sM ∞ F) (i:data.A.centers) {c:ℝ} (hc:0 < c):
    ∃ ρ c₀:ℝ,0 < ρ∧0 < c₀∧
      ∀ (G V:M→ Space),ContMDiff pM sM ∞ G→
        ContMDiff pM sM ∞ V→
      (∀ p,Function.Injective (mfderiv pM sM V p))→
      ∀ b:ℝ,0≤ b→ b < ρ→ data.A.WB 1 2 b (G-F)→
      (∀ p∈ tsupport (data.A.weight i),
        c < ‖zak (sC ∘ data.A.zab i V)
          (pI (chart (i:M) p))‖)→
      (∀ p ∉ tsupport (data.A.weight i),V=ᶠ[𝓝 p] G)→
      ∀ j x,x∈ (zad (data.A.zan j):Set SM.Base)→
        c₀ < ‖zak (sC ∘ data.A.zab j V) x‖ :=by
  classical
  obtain ⟨ρ,ce,hρ,hce,hextbound⟩:=data.Zig hF
  let K (j:data.A.centers):=tsupport (data.A.weight j) ∩ tsupport (data.A.weight i)
  have hK (j:data.A.centers):IsCompact (K j):=
    ((isClosed_tsupport _).inter (isClosed_tsupport _)).isCompact
  have hKs (j:data.A.centers):K j ⊆ (ccV (i:M)).source:=by
    intro p hp
    simpa only [zcD,chart_source] using data.A.weight_support i hp.2
  have hKt (j:data.A.centers):K j ⊆ (ccV (j:M)).source:=by
    intro p hp
    simpa only [zcD,chart_source] using data.A.weight_support j hp.1
  choose C hC hcompare using fun j=>zSX (hK j)
    (j:M) (i:M) (hKs j) (hKt j)
  let C₀:=1+∑ j,C j
  have hsum:0≤ ∑ j,C j:=Finset.sum_nonneg (fun j _=>(hC j).le)
  have hC₀:0 < C₀:=by
    change 0 < 1+∑ j,C j
    linarith
  have hCC (j:data.A.centers):C j≤ C₀:=by
    have hh:=Finset.single_le_sum (fun k _=>(hC k).le) (Finset.mem_univ j)
    change C j≤ 1+∑ j,C j
    linarith
  refine ⟨ρ,min ce (c/C₀),hρ,lt_min hce (div_pos hc hC₀),?_⟩
  intro G V hG hV hI b hb hbρ hclose hlocal hexterior j x hx
  obtain ⟨y,⟨p,hp,rfl⟩,rfl⟩:=hx
  have hpoint (k:data.A.centers):
      ccV (k:M) p=pI (chart (k:M) p):=by
    rw [zuL]
    rfl
  by_cases hpi:p∈ tsupport (data.A.weight i)
  · have hxi:ccV (j:M) p∈ zeA (j:M):=by
      rw [← zjr]
      exact (ccV (j:M)).map_source (by
        simpa only [zcD,chart_source] using data.A.weight_support j hp)
    have hcmp:=hcompare j V hV p ⟨hp,hpi⟩
      (ztL hV hI (j:M) hxi)
    have hei:=(zg8
      (data.A.zki V i (data.outer_locally_one i) hpi)).eq_of_nhds
    have hej:=(zg8
      (data.A.zki V j (data.outer_locally_one j) hp)).eq_of_nhds
    rw [hpoint i,hpoint j,← hei,← hej] at hcmp
    have hnorm:=(hlocal p hpi).trans_le (hcmp.trans
      (mul_le_mul_of_nonneg_right (hCC j) (norm_nonneg _)))
    exact (min_le_right _ _).trans_lt ((div_lt_iff₀ hC₀).mpr (by
      simpa only [mul_comm] using hnorm))
  · have he:=data.A.zxk (hexterior p hpi) j hp
      (data.outer_locally_one j)
    rw [(zg8 he).eq_of_nhds]
    exact (min_le_left _ _).trans_lt (hextbound G hG b hb hbρ hclose j _
      ⟨chart (j:M) p,⟨p,hp,rfl⟩,rfl⟩)
end zaI
end SR.FS
end
section
namespace SR.zgC
lemma zFZ {z b:ℝ} {N R loss:ℕ}
    (hz:0 < z) (hz1:z≤ 1) (hb:0≤ b) (hbl:b < 1/(1+(loss:ℝ))):
    z^(N+R+1)/(z^b)^loss/z^R≤ z^N:=by
  have hl:0≤ (loss:ℝ):=Nat.cast_nonneg _
  have hbl':b*(1+(loss:ℝ)) < 1:=(lt_div_iff₀ (by positivity)).mp hbl
  have he:(N:ℝ)≤ (N+R+1:ℕ)-b*(loss:ℝ)-(R:ℝ):=by
    push_cast
    nlinarith
  have hid:z^(N+R+1)/(z^b)^loss/z^R=
      z^((N+R+1:ℕ)-b*(loss:ℝ)-(R:ℝ)):=by
    rw [← Real.rpow_natCast z (N+R+1),← Real.rpow_mul_natCast hz.le,
      ← Real.rpow_natCast z R,← Real.rpow_sub hz,← Real.rpow_sub hz]
  rw [hid]
  simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_ge hz hz1 he
end SR.zgC
end
section
namespace SR.zgC
lemma zGG {z b:ℝ} {loss:ℕ}
    (hz:0 < z) (hz1:z≤ 1) (hb:0≤ b) (hbl:b < 1/(1+(loss:ℝ))):
    z≤ (z^b)^loss:=by
  have hbl':b*(1+(loss:ℝ)) < 1:=(lt_div_iff₀ (by positivity)).mp hbl
  have hpow:b*(loss:ℝ)≤ 1:=by nlinarith
  rw [← Real.rpow_mul_natCast hz.le]
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hz hz1 hpow
lemma zFY {z s P Q D:ℝ}
    (hz:0 < z) (hz1:z≤ 1) (hzs:z≤ s)
    (hP:0≤ P) (hQ:0≤ Q) (_hD:0≤ D):
    P+(z/s)*Q+D/z^2≤ (P+Q+D)/z^2:=by
  have hs:0 < s:=hz.trans_le hzs
  have hratio:z/s≤ 1:=(div_le_one hs).mpr hzs
  have hbase:P+(z/s)*Q≤ P+Q:=by
    exact add_le_add le_rfl (mul_le_of_le_one_left hQ hratio)
  have hbase0:0≤ P+(z/s)*Q:=add_nonneg hP (mul_nonneg (div_nonneg hz.le hs.le) hQ)
  have hzsq:z^2≤ 1:=by nlinarith
  apply (le_div_iff₀ (sq_pos_of_pos hz)).mpr
  calc
    (P+(z/s)*Q+D/z^2)*z^2=(P+(z/s)*Q)*z^2+D:=by field_simp
    _≤ P+(z/s)*Q+D:=add_le_add (mul_le_of_le_one_right hbase0 hzsq) le_rfl
    _≤ P+Q+D:=add_le_add hbase le_rfl
lemma zqG {b ε:ℝ} {loss:ℕ} (hb:0≤ b)
    (hbl:b < 1/(1+(loss:ℝ))) (hε:0 < ε) (D:ℝ):
    ∃ η:ℝ,0 < η∧η≤ 1∧ ∀ z:ℝ,0 < z→ z < η→
      D*z/(z^b)^loss < ε:=by
  have hbl':b*(1+(loss:ℝ)) < 1:=(lt_div_iff₀ (by positivity)).mp hbl
  have he:0 < 1-b*(loss:ℝ):=by nlinarith
  obtain ⟨η,hη,hη1,hh⟩:=zbr.zdK D (1-b*(loss:ℝ)) ε he hε
  refine ⟨η,hη,hη1,?_⟩
  intro z hz hzη
  have hid:D*z/(z^b)^loss=D*z^(1-b*(loss:ℝ)):=by
    rw [← Real.rpow_mul_natCast hz.le,Real.rpow_sub hz,Real.rpow_one,mul_div_assoc]
  rw [hid]
  exact hh z hz hzη
end SR.zgC
end
section
open Set Manifold
open scoped ContDiff Manifold
namespace SR.FS
open JP
variable {M V:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma zHN {F:M→ V} {z s C:ℝ} {m:ℕ}
    (hz:0≤ z) (hzs:z≤ s) (hs1:s≤ 1)
    (hb:A.za1 2 m s C F):A.WB z m C F:=by
  intro i j hj x _
  rw [iteratedFDerivWithin_univ]
  have hp:z^j≤ s^(j-2):=
    (pow_le_pow_left₀ hz hzs j).trans
      (pow_le_pow_of_le_one (hz.trans hzs) hs1 (Nat.sub_le j 2))
  exact (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans
    (hb i j (by omega) x)
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation zbm zaR WE
local instance XAf:NormedAddCommGroup TF:=inferInstance
local instance XAg:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XAd: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XAe: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XAh (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XAi (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
open zgC
variable {g:SmoothMetric M} {F:M→ Space}
lemma XAs (data:zaI g F)
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (i:data.A.centers) {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
    {a:JP.Base→ ℝ} (ha:ContDiff ℝ ∞ a) (hamp:l.zdG a)
    (S:TopologicalSpace.Opens JP.Base)
    (T:TopologicalSpace.Compacts JP.Base) (hST:(S:Set JP.Base) ⊆ T)
    (houter:(chart (i:M)) '' tsupport (data.A.outer i) ⊆ S)
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (hFQ:MapsTo (lowJet (data.A.zaj i F)) S Q)
    (K:Set JP.Base) (hK:IsClosed K) (hKS:K ⊆ S)
    (hKA:K ⊆ (data.A.zan i:Set JP.Base))
    (hv: ∀ J∈ O,zdJ J ∉ K→ ∀ t,l.velocity (J,t)=SV.normal J)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0)
    (R N:ℕ):
    ∃ (b u η L C Cv c cB:ℝ) (P:ℕ→ ℝ),0≤ b∧b < 1/16∧0 < u∧
      0 < η∧η≤ 1∧0≤ L∧0≤ C∧0≤ Cv∧0 < c∧0 < cB∧(∀ m,0≤ P m)∧
      ∀ z:ℝ,0 < z→ z < η→ ∃ G V:M→ Space,
        ContMDiff pM sM ∞ G∧ContMDiff pM sM ∞ V∧
        data.A.WB 1 3 (L*z^u) (G-F)∧
        (∀ m,data.A.za1 2 m (z^b) (P m) G)∧
        data.A.WB z R Cv V∧
        data.A.za1 2 R z (Cv/z^2) V∧
        data.A.TW 1 R (C*z^N)
          (zaA V-(g.inner+data.A.zaL data.A.zap i
            (fun y=>zaU ![a y^2,0,0])))∧
        (∀ p,Function.Injective (mfderiv pM sM V p))∧
        (∀ p,∃ v w:SM.Base,
          RM.zaf (zaG V p) v w (zbd p)≠ 0)∧
        (∀ j x,x∈ (zad (data.A.zan j):Set SM.Base)→
          cB < ‖RM.zak (sC ∘ data.A.zab j V) x‖)∧
        (∀ p∈ S,
          let H:=SV.Loop.zeC (data.A.zay i V) p
          NF.gramDet (H 0) (H 1)≠ 0∧
            c < ‖RM.zaQ (H 0) (H 1) (H 2)‖)∧
        ∀ p ∉ tsupport (data.A.weight i),V=ᶠ[𝓝 p] G:=by
  obtain ⟨ρg,hρg,hgeometry⟩:=data.ZgV hF i
  obtain ⟨ρ,Q',hρ,hQ',hQ'O,hnear⟩:=data.A.zZY i hF S.isOpen hQ O.isOpen hQO hFQ
  obtain ⟨Pol,hPol,lm,hconstruct⟩:=data.A.ZgW i l ha hamp S houter
    hQ' hQ'O (N+(R+2)) ℓ hℓx hℓy
  obtain ⟨ln,ε,c,hε,hc,hnb⟩:=l.ZV9 (S:=S)
    hQ' hQ'O (N+(R+2)) ℓ hℓx hℓy
  obtain ⟨ρB,cB,hρB,hcB,hmargin⟩:=data.zNK hF i hc
  let loss:=max lm ln
  have hcap:0 < 1/(1+(loss:ℝ)):=by positivity
  obtain ⟨b,u,η,L,C,P,hb,hb16,hbl,hu,hη,hη1,hL,hC,hP,hmean⟩:=
    data.zFL (data.A.zhy i Pol)
      (data.A.zuQ i hPol) hF hmetric (R+2) (N+(R+2))
      (1/(1+(loss:ℝ))) hcap
  have hblm:b < 1/(1+(lm:ℝ)):=hbl.trans_le
    (one_div_le_one_div_of_le (by positivity)
      (by dsimp [loss]; exact_mod_cast Nat.add_le_add_left (Nat.le_max_left lm ln) 1))
  have hbln:b < 1/(1+(ln:ℝ)):=hbl.trans_le
    (one_div_le_one_div_of_le (by positivity)
      (by dsimp [loss]; exact_mod_cast Nat.add_le_add_left (Nat.le_max_right lm ln) 1))
  obtain ⟨η₀,hη₀,_,hsmall⟩:=zbr.zdK L u ρ hu hρ
  obtain ⟨ηg,hηg,_,hgsmall⟩:=zbr.zdK L u ρg hu hρg
  obtain ⟨ηB,hηB,_,hBsmall⟩:=zbr.zdK L u ρB hu hρB
  obtain ⟨_,B,_,hB,hprofiles⟩:=data.A.zCz
    (fun _=>(S:Set JP.Base)) (fun _=>S.isOpen) (fun _=>T) (fun _=>hST) P hP
  obtain ⟨Dmap,D,hDmap,hD,hprimitive⟩:=hconstruct (R+2) (B i ((R+2)+(2*(N+(R+2)+1)+1))) (hB _ _)
  obtain ⟨Dn,_,hnormal⟩:=hnb (B i ((2*(N+(R+2))+2)+2)) (hB _ _)
  obtain ⟨ηn,hηn,_,hnsmall⟩:=zqG hb hbln hε Dn
  refine ⟨b,u,min η (min η₀ (min ηn (min ηg ηB))),L,C+D,P 0+P R+Dmap,c,cB,P,hb,hb16,hu,
    lt_min hη (lt_min hη₀ (lt_min hηn (lt_min hηg hηB))),
    (min_le_left _ _).trans hη1,hL,add_nonneg hC hD,
    add_nonneg (add_nonneg (hP 0) (hP R)) hDmap,hc,hcB,hP,?_⟩
  intro z hz hzη
  have hzη':z < η:=hzη.trans_le (min_le_left _ _)
  have hz1:z≤ 1:=hzη'.le.trans hη1
  have hs:0 < z^b:=Real.rpow_pos_of_pos hz _
  have hs1:z^b≤ 1:=Real.rpow_le_one hz.le hz1 hb
  have hzs:z≤ z^b:=by
    have hb1:b≤ 1:=by linarith
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hz hz1 hb1
  obtain ⟨G,hG,hclose,hmap,hmean⟩:=hmean z hz hzη'
  have hGQ:MapsTo (lowJet (data.A.zaj i G)) S Q':=
    hnear G hG (fun j=>((hclose j).zaH (by omega)).mono_const
      (hsmall z hz (hzη.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).le)
  have hGv: ∀ p∈ S,p ∉ K→ ∀ t,
      l.velocity (lowJet (data.A.zaj i G) p,t)=
        SV.normal (lowJet (data.A.zaj i G) p):=by
    intro p hp hpK t
    exact hv _ (hQ'O (hGQ hp)) (by simpa only [zqq] using hpK) t
  obtain ⟨U,hzero,hUs,hrep,hinit,hVs,herror⟩:=hprimitive G hG hGQ K hK hKS hKA hGv
  let V:=data.A.zj4 i G U ℓ (N+(R+2)+1) z
  have hjet:=(hprofiles G hG ⟨z^b,hs.le⟩ hs hs1 hmap).2 i ((R+2)+(2*(N+(R+2)+1)+1))
  have hsolved:data.A.TW z (R+2) (C*z^(N+(R+2)))
      (data.A.zcK (data.A.zhy i Pol) z G-g.inner):=
    fun j=>(hmean j).zdg hz.le hz1
  have herr:=(herror (z^b) z hz hzs hs1 hjet).2 g.inner g.contMDiff (C*z^(N+(R+2))) hsolved
  have htot:0≤ C*z^(N+(R+2))+D*z^(N+(R+2)+1)/(z^b)^lm:=by positivity
  have hfinal:=data.A.zBR hz hz1 htot herr
  have hincrement:=(herror (z^b) z hz hzs hs1 hjet).1
  have hsmallinc:Dmap*z/(z^b)^lm≤ Dmap:=by
    apply (div_le_iff₀ (pow_pos hs _)).mpr
    exact mul_le_mul_of_nonneg_left (zGG hz hz1 hb hblm) hDmap
  have hGweighted:=data.A.zHN hz.le hzs hs1 (hmap R)
  have hincweighted:data.A.WB z R Dmap (V-G):=
    fun j=>((hincrement j).zaH (by omega)).mono_const hsmallinc
  have hVweighted:=data.A.zhE hG ((hVs z).sub hG) hz.le hGweighted hincweighted
  have hvadd:G+(V-G)=V:=by abel
  change data.A.WB z R (P R+Dmap) (G+(V-G)) at hVweighted
  rw [hvadd] at hVweighted
  have hVweighted':data.A.WB z R (P 0+P R+Dmap) V:=
    fun j=>(hVweighted j).mono_const (by linarith [hP 0])
  have hshift:=data.A.zym (q:=2) (m:=R) hz hz1
    (show 0≤ Dmap*z/(z^b)^lm by positivity)
    (show data.A.WB z (2+R) (Dmap*z/(z^b)^lm) (V-G) from by
      simpa only [V,Nat.add_comm R 2] using hincrement)
  have hshift':data.A.za1 2 R z (Dmap/z^2) (V-G):=by
    intro j k hk x
    exact (hshift j k hk x).trans (div_le_div_of_nonneg_right hsmallinc (sq_nonneg z))
  have hvmap:=data.A.zxK hG ((hVs z).sub hG)
    (hmap 0) (hmap R) hshift' hs hz.le hzs (hP 0) (hP R)
  change data.A.za1 2 R z (P 0+(z/(z^b))*P R+Dmap/z^2) (G+(V-G)) at hvmap
  rw [hvadd] at hvmap
  have hvmap':data.A.za1 2 R z ((P 0+P R+Dmap)/z^2) V:=by
    intro j k hk x
    exact (hvmap j k hk x).trans (zFY hz hz1 hzs (hP 0) (hP R) hDmap)
  have hnall: ∀ p∈ S,
      let H:=SV.Loop.zeC (data.A.zay i V) p
      NF.gramDet (H 0) (H 1)≠ 0∧
        c < ‖RM.zaQ (H 0) (H 1) (H 2)‖ :=by
    have hcoord:data.A.zay i V=
        zbp (fun q=>zaE.toEuclidean (data.A.zaj i G q))
          U ℓ (N+(R+2)+1) z:=by
      rw [data.A.zKI]
      funext q
      apply sC.injective
      exact congrFun (data.A.ZbH i G U hK hKA hzero ℓ
        (N+(R+2)+1) z) q
    rw [hcoord]
    exact hnormal (data.A.zaj i G) (data.A.za3 i hG) hGQ
      (z^b) z hz hzs hs1
      ((hprofiles G hG ⟨z^b,hs.le⟩ hs hs1 hmap).2 i ((2*(N+(R+2))+2)+2))
      (hnsmall z hz (hzη.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))) U hUs hrep hinit
  have hext: ∀ p ∉ tsupport (data.A.weight i),V=ᶠ[𝓝 p] G:=by
    intro p hp
    exact data.A.ZbJ i G U hK hKA hzero ℓ (N+(R+2)+1) z hp
  have hglobal:=hgeometry G V hG (hVs z) (L*z^u) (by positivity)
    (hgsmall z hz (hzη.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
    (fun j=>(hclose j).zaH (by omega)) (fun p hp=>by
      have hpouter:p∈ tsupport (data.A.outer i):=subset_tsupport _ (by
        change data.A.outer i p≠ 0
        rw [data.A.outer_one i p hp]
        norm_num)
      have hh:=hnall (chart (i:M) p) (houter ⟨p,hpouter,rfl⟩)
      exact ⟨hh.1,norm_pos_iff.mp (hc.trans hh.2)⟩) hext
  have hBglobal:=hmargin G V hG (hVs z) hglobal.1 (L*z^u) (by positivity)
    (hBsmall z hz (hzη.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))
    (fun j=>(hclose j).zaH (by omega)) (fun p hp=>by
      have hpouter:p∈ tsupport (data.A.outer i):=subset_tsupport _ (by
        change data.A.outer i p≠ 0
        rw [data.A.outer_one i p hp]
        norm_num)
      have hh:=hnall (chart (i:M) p) (houter ⟨p,hpouter,rfl⟩)
      exact data.A.Zfp i (hVs z)
        (chart (i:M) p) hc hh.1 hh.2) hext
  refine ⟨G,V,hG,hVs z,hclose,hmap,hVweighted',hvmap',
    fun j=>((hfinal j).zaH (by omega)).mono_const ?_,
    hglobal.1,hglobal.2,hBglobal,hnall,hext⟩
  · have hlead:C*z^(N+(R+2))/z^(R+2)=C*z^N:=by
      rw [pow_add,← mul_assoc,mul_div_cancel_right₀ _ (pow_ne_zero _ hz.ne')]
    rw [add_div,hlead]
    have htail:=mul_le_mul_of_nonneg_left
      (zFZ (N:=N) (R:=R+2) hz hz1 hb hblm) hD
    have heq:D*z^(N+(R+2)+1)/(z^b)^lm/z^(R+2)=D*(z^(N+(R+2)+1)/(z^b)^lm/z^(R+2)):=by ring
    rw [heq]
    calc
      C*z^N+D*(z^(N+(R+2)+1)/(z^b)^lm/z^(R+2))≤ C*z^N+D*z^N:=add_le_add le_rfl htail
      _=(C+D)*z^N:=by ring
end zaI
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.SV.Loop
open RM JP zaE zbm zaR
open WE NF
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
lemma zH0 {S:TopologicalSpace.Opens JP.Base}
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hx:ℓ (cvV 0)=1) (hy:ℓ (cvV 1)=0):
    ∃ ε c:ℝ,0 < ε∧0 < c∧ ∀ n:ℕ,∃ loss:ℕ,
      ∀ B:ℝ,1≤ B→ ∃ D:ℝ,0≤ D∧
      ∀ (G:JP.Base→ JP.Space) (hG:ContDiff ℝ ∞ G)
        (hGQ:MapsTo (lowJet G) S Q),
      ∀ (s z:ℝ),0 < z→ z≤ s→ s≤ 1→
      WB S s ((2*n+2)+2) B (lowJet G)→ D*z/s^loss < ε→
      ∀ U:ℕ→ Family S Euclidean,
        (∀ i,ContDiff ℝ ∞ (fun y:JP.Base × ℝ=>(U i).val y.1 (y.2:Period)))→
        (∀ i,zaD.Represents G (l.zf5 n i) (U i))→
        U 0=(l.geometry G hG (fun _ hp=>hQO (hGQ hp))).initial→
      ∀ p∈ S,
        let H:=zeC (zbp (fun q=>zaE.toEuclidean (G q))
          U ℓ (n+1) z) p
        gramDet (H 0) (H 1)≠ 0∧c < ‖zaQ (H 0) (H 1) (H 2)‖ :=by
  obtain ⟨ε,c,hε,hc,hn⟩:=l.zSV hQ hQO
  refine ⟨ε,c,hε,hc,?_⟩
  intro n
  obtain ⟨loss,hb⟩:=l.Zif (S:=S) hQ hQO n ℓ hx hy
  refine ⟨loss,?_⟩
  intro B hB
  obtain ⟨D,hD,hd⟩:=hb B hB
  refine ⟨D,hD,?_⟩
  intro G hG hGQ s z hz hzs hs1 hbound hsmall U hU hrep hinit p hp
  exact hn _ (hGQ hp) (ℓ p/z) _
    ((hd G hG hGQ s z hz hzs hs1 hbound U hU hrep hinit p hp).trans_lt hsmall)
end SR.SV.Loop
namespace SR.FS
open JP JP.Perturbation zbm zaR WE
local instance XHB:NormedAddCommGroup TF:=inferInstance
local instance XHC:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XHz: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XHA: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XHD (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XHE (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
open zgC
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZL0 (data:zaI g F)
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (i:data.A.centers) {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
    {a:JP.Base→ ℝ} (ha:ContDiff ℝ ∞ a) (hamp:l.zdG a)
    (S:TopologicalSpace.Opens JP.Base)
    (T:TopologicalSpace.Compacts JP.Base) (hST:(S:Set JP.Base) ⊆ T)
    (houter:(chart (i:M)) '' tsupport (data.A.outer i) ⊆ S)
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (hFQ:MapsTo (lowJet (data.A.zaj i F)) S Q)
    (K:Set JP.Base) (hK:IsClosed K) (hKS:K ⊆ S)
    (hKA:K ⊆ (data.A.zan i:Set JP.Base))
    (hv: ∀ J∈ O,zdJ J ∉ K→ ∀ t,l.velocity (J,t)=SV.normal J)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0)
    :
    ∃ c cB V₀:ℝ,0 < c∧0 < cB∧0≤ V₀∧ ∀ R N:ℕ,
    ∃ lp:ℕ,∃ (b u η L C Cv Dp:ℝ) (P:ℕ→ ℝ),0≤ b∧b < 1/16∧0 < u∧
      0 < η∧η≤ 1∧0≤ L∧0≤ C∧0≤ Cv∧0≤ Dp∧
      b < 1/(1+(lp:ℝ))∧(∀ m,0≤ P m)∧
      ∀ z:ℝ,0 < z→ z < η→ ∃ G V:M→ Space,
        ContMDiff pM sM ∞ G∧ContMDiff pM sM ∞ V∧
        data.A.WB 1 3 (L*z^u) (G-F)∧
        (∀ m,data.A.za1 2 m (z^b) (P m) G)∧
        data.A.WB z R Cv V∧
        data.A.WB 1 0 V₀ V∧
        data.A.za1 2 R z (Cv/z^2) V∧
        data.A.TW 1 R (C*z^N)
          (zaA V-(g.inner+data.A.zaL data.A.zap i
            (fun y=>zaU ![a y^2,0,0])))∧
        (∀ p,Function.Injective (mfderiv pM sM V p))∧
        (∀ p,∃ v w:SM.Base,
          RM.zaf (zaG V p) v w (zbd p)≠ 0)∧
        (∀ j x,x∈ (zad (data.A.zan j):Set SM.Base)→
          cB < ‖RM.zak (sC ∘ data.A.zab j V) x‖)∧
        (∀ p∈ S,
          let H:=SV.Loop.zeC (data.A.zay i V) p
          NF.gramDet (H 0) (H 1)≠ 0∧
            c < ‖RM.zaQ (H 0) (H 1) (H 2)‖)∧
        (∀ p ∉ tsupport (data.A.weight i),V=ᶠ[𝓝 p] G)∧
        ∃ hGs:ContMDiff pM sM ∞ G,
        ∃ hGO:MapsTo (lowJet (data.A.zaj i G)) S O,
          ∀ p∈ S,
            let geom:=l.geometry (data.A.zaj i G) (data.A.za3 i hGs) hGO
            let t:Period:=((ℓ p/z:ℝ):Period)
            ‖SV.Loop.zdO (data.A.zay i V) z p-
              ![geom.longitudinal.val p t,geom.Y p,geom.C p,
                (geom.longitudinal.slow (cvV 1)).val p t,geom.V.angle.val p t]‖ ≤
              Dp*z/(z^b)^lp:=by
  obtain ⟨ρg,hρg,hgeometry⟩:=data.ZgV hF i
  obtain ⟨ρ,Q',hρ,hQ',hQ'O,hnear⟩:=data.A.zZY i hF S.isOpen hQ O.isOpen hQO hFQ
  obtain ⟨ε,c,hε,hc,hnallOrders⟩:=l.zH0 (S:=S)
    hQ' hQ'O ℓ hℓx hℓy
  obtain ⟨ρB,cB,hρB,hcB,hmargin⟩:=data.zNK hF i hc
  obtain ⟨V₀,hV₀,hF₀⟩:=data.A.zp7 2 0 hF
  refine ⟨c,cB,V₀+1,hc,hcB,by positivity,?_⟩
  intro R N
  obtain ⟨Pol,hPol,lm,hconstruct⟩:=data.A.ZgW i l ha hamp S houter
    hQ' hQ'O (N+(R+2)) ℓ hℓx hℓy
  obtain ⟨ln,hnb⟩:=hnallOrders (N+(R+2))
  obtain ⟨lp,hpb⟩:=l.zQe (S:=S) hQ' hQ'O
    (N+(R+2)) ℓ hℓx hℓy
  let loss:=max (max lm ln) lp
  have hcap:0 < 1/(1+(loss:ℝ)):=by positivity
  obtain ⟨b,u,η,L,C,P,hb,hb16,hbl,hu,hη,hη1,hL,hC,hP,hmean⟩:=
    data.zFL (data.A.zhy i Pol)
      (data.A.zuQ i hPol) hF hmetric (R+2) (N+(R+2))
      (1/(1+(loss:ℝ))) hcap
  have hblm:b < 1/(1+(lm:ℝ)):=hbl.trans_le
    (one_div_le_one_div_of_le (by positivity)
      (by dsimp [loss]; exact_mod_cast Nat.add_le_add_left ((Nat.le_max_left lm ln).trans (Nat.le_max_left _ _)) 1))
  have hbln:b < 1/(1+(ln:ℝ)):=hbl.trans_le
    (one_div_le_one_div_of_le (by positivity)
      (by dsimp [loss]; exact_mod_cast Nat.add_le_add_left ((Nat.le_max_right lm ln).trans (Nat.le_max_left _ _)) 1))
  have hblp:b < 1/(1+(lp:ℝ)):=hbl.trans_le
    (one_div_le_one_div_of_le (by positivity)
      (by dsimp [loss]; exact_mod_cast Nat.add_le_add_left (Nat.le_max_right (max lm ln) lp) 1))
  obtain ⟨η₀,hη₀,_,hsmall⟩:=zbr.zdK L u ρ hu hρ
  obtain ⟨ηg,hηg,_,hgsmall⟩:=zbr.zdK L u ρg hu hρg
  obtain ⟨ηB,hηB,_,hBsmall⟩:=zbr.zdK L u ρB hu hρB
  obtain ⟨_,B,_,hB,hprofiles⟩:=data.A.zCz
    (fun _=>(S:Set JP.Base)) (fun _=>S.isOpen) (fun _=>T) (fun _=>hST) P hP
  obtain ⟨Dmap,D,hDmap,hD,hprimitive⟩:=hconstruct (R+2) (B i ((R+2)+(2*(N+(R+2)+1)+1))) (hB _ _)
  obtain ⟨Dn,_,hnormal⟩:=hnb (B i ((2*(N+(R+2))+2)+2)) (hB _ _)
  obtain ⟨Dp,hDp,hprofile⟩:=hpb (B i ((2*(N+(R+2))+2)+2)) (hB _ _)
  obtain ⟨ηn,hηn,_,hnsmall⟩:=zqG hb hbln hε Dn
  obtain ⟨ηs,hηs,_,hslowzero⟩:=zbr.zdK L u (1/2) hu (by norm_num)
  obtain ⟨ηv,hηv,_,hinczero⟩:=zqG hb hblm (by norm_num:(0:ℝ) < 1/2) Dmap
  let ηold:=min η (min η₀ (min ηn (min ηg ηB)))
  have hηold:0 < ηold:=lt_min hη (lt_min hη₀ (lt_min hηn (lt_min hηg hηB)))
  refine ⟨lp,b,u,min ηold (min ηs ηv),L,C+D,P 0+P R+Dmap,Dp,P,hb,hb16,hu,
    lt_min hηold (lt_min hηs hηv),
    (min_le_left _ _).trans ((min_le_left _ _).trans hη1),hL,add_nonneg hC hD,
    add_nonneg (add_nonneg (hP 0) (hP R)) hDmap,hDp,hblp,hP,?_⟩
  intro z hz hznew
  have hzη:z < ηold:=hznew.trans_le (min_le_left _ _)
  have hzs0:z < ηs:=hznew.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hzv0:z < ηv:=hznew.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hzη':z < η:=hzη.trans_le (min_le_left _ _)
  have hz1:z≤ 1:=hzη'.le.trans hη1
  have hs:0 < z^b:=Real.rpow_pos_of_pos hz _
  have hs1:z^b≤ 1:=Real.rpow_le_one hz.le hz1 hb
  have hzs:z≤ z^b:=by
    have hb1:b≤ 1:=by linarith
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hz hz1 hb1
  obtain ⟨G,hG,hclose,hmap,hmean⟩:=hmean z hz hzη'
  have hGQ:MapsTo (lowJet (data.A.zaj i G)) S Q':=
    hnear G hG (fun j=>((hclose j).zaH (by omega)).mono_const
      (hsmall z hz (hzη.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).le)
  have hGv: ∀ p∈ S,p ∉ K→ ∀ t,
      l.velocity (lowJet (data.A.zaj i G) p,t)=
        SV.normal (lowJet (data.A.zaj i G) p):=by
    intro p hp hpK t
    exact hv _ (hQ'O (hGQ hp)) (by simpa only [zqq] using hpK) t
  obtain ⟨U,hzero,hUs,hrep,hinit,hVs,herror⟩:=hprimitive G hG hGQ K hK hKS hKA hGv
  let V:=data.A.zj4 i G U ℓ (N+(R+2)+1) z
  have hjet:=(hprofiles G hG ⟨z^b,hs.le⟩ hs hs1 hmap).2 i ((R+2)+(2*(N+(R+2)+1)+1))
  have hsolved:data.A.TW z (R+2) (C*z^(N+(R+2)))
      (data.A.zcK (data.A.zhy i Pol) z G-g.inner):=
    fun j=>(hmean j).zdg hz.le hz1
  have herr:=(herror (z^b) z hz hzs hs1 hjet).2 g.inner g.contMDiff (C*z^(N+(R+2))) hsolved
  have htot:0≤ C*z^(N+(R+2))+D*z^(N+(R+2)+1)/(z^b)^lm:=by positivity
  have hfinal:=data.A.zBR hz hz1 htot herr
  have hincrement:=(herror (z^b) z hz hzs hs1 hjet).1
  have hsmallinc:Dmap*z/(z^b)^lm≤ Dmap:=by
    apply (div_le_iff₀ (pow_pos hs _)).mpr
    exact mul_le_mul_of_nonneg_left (zGG hz hz1 hb hblm) hDmap
  have hGweighted:=data.A.zHN hz.le hzs hs1 (hmap R)
  have hincweighted:data.A.WB z R Dmap (V-G):=
    fun j=>((hincrement j).zaH (by omega)).mono_const hsmallinc
  have hVweighted:=data.A.zhE hG ((hVs z).sub hG) hz.le hGweighted hincweighted
  have hvadd:G+(V-G)=V:=by abel
  change data.A.WB z R (P R+Dmap) (G+(V-G)) at hVweighted
  rw [hvadd] at hVweighted
  have hVweighted':data.A.WB z R (P 0+P R+Dmap) V:=
    fun j=>(hVweighted j).mono_const (by linarith [hP 0])
  have hshift:=data.A.zym (q:=2) (m:=R) hz hz1
    (show 0≤ Dmap*z/(z^b)^lm by positivity)
    (show data.A.WB z (2+R) (Dmap*z/(z^b)^lm) (V-G) from by
      simpa only [V,Nat.add_comm R 2] using hincrement)
  have hshift':data.A.za1 2 R z (Dmap/z^2) (V-G):=by
    intro j k hk x
    exact (hshift j k hk x).trans (div_le_div_of_nonneg_right hsmallinc (sq_nonneg z))
  have hvmap:=data.A.zxK hG ((hVs z).sub hG)
    (hmap 0) (hmap R) hshift' hs hz.le hzs (hP 0) (hP R)
  change data.A.za1 2 R z (P 0+(z/(z^b))*P R+Dmap/z^2) (G+(V-G)) at hvmap
  rw [hvadd] at hvmap
  have hvmap':data.A.za1 2 R z ((P 0+P R+Dmap)/z^2) V:=by
    intro j k hk x
    exact (hvmap j k hk x).trans (zFY hz hz1 hzs (hP 0) (hP R) hDmap)
  have hcoord:data.A.zay i V=
      zbp (fun q=>zaE.toEuclidean (data.A.zaj i G q))
        U ℓ (N+(R+2)+1) z:=by
    rw [data.A.zKI]
    funext q
    apply sC.injective
    exact congrFun (data.A.ZbH i G U hK hKA hzero ℓ
      (N+(R+2)+1) z) q
  have hnall: ∀ p∈ S,
      let H:=SV.Loop.zeC (data.A.zay i V) p
      NF.gramDet (H 0) (H 1)≠ 0∧
        c < ‖RM.zaQ (H 0) (H 1) (H 2)‖ :=by
    rw [hcoord]
    exact hnormal (data.A.zaj i G) (data.A.za3 i hG) hGQ
      (z^b) z hz hzs hs1
      ((hprofiles G hG ⟨z^b,hs.le⟩ hs hs1 hmap).2 i ((2*(N+(R+2))+2)+2))
      (hnsmall z hz (hzη.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))) U hUs hrep hinit
  have hext: ∀ p ∉ tsupport (data.A.weight i),V=ᶠ[𝓝 p] G:=by
    intro p hp
    exact data.A.ZbJ i G U hK hKA hzero ℓ (N+(R+2)+1) z hp
  have hglobal:=hgeometry G V hG (hVs z) (L*z^u) (by positivity)
    (hgsmall z hz (hzη.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
    (fun j=>(hclose j).zaH (by omega)) (fun p hp=>by
      have hpouter:p∈ tsupport (data.A.outer i):=subset_tsupport _ (by
        change data.A.outer i p≠ 0
        rw [data.A.outer_one i p hp]
        norm_num)
      have hh:=hnall (chart (i:M) p) (houter ⟨p,hpouter,rfl⟩)
      exact ⟨hh.1,norm_pos_iff.mp (hc.trans hh.2)⟩) hext
  have hBglobal:=hmargin G V hG (hVs z) hglobal.1 (L*z^u) (by positivity)
    (hBsmall z hz (hzη.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))
    (fun j=>(hclose j).zaH (by omega)) (fun p hp=>by
      have hpouter:p∈ tsupport (data.A.outer i):=subset_tsupport _ (by
        change data.A.outer i p≠ 0
        rw [data.A.outer_one i p hp]
        norm_num)
      have hh:=hnall (chart (i:M) p) (houter ⟨p,hpouter,rfl⟩)
      exact data.A.Zfp i (hVs z)
        (chart (i:M) p) hc hh.1 hh.2) hext
  have hFzero:data.A.WB 1 0 V₀ F:=by
    intro j k hk x hx
    have hk0:k=0:=by omega
    subst k
    simpa only [one_pow,one_mul,iteratedFDerivWithin_univ] using hF₀ j 0 (by omega) x
  have hslow0:data.A.WB 1 0 (1/2) (G-F):=fun j=>
    ((hclose j).zaH (Nat.zero_le _)).mono_const (hslowzero z hz hzs0).le
  have hinc0:data.A.WB 1 0 (1/2) (V-G):=by
    intro j k hk x hx
    have hk0:k=0:=by omega
    subst k
    have hh:=hincrement j 0 (by omega) x hx
    simp only [pow_zero,one_mul] at hh ⊢
    exact hh.trans (hinczero z hz hzv0).le
  have hsum0:=data.A.zhE hF (hG.sub hF) zero_le_one hFzero hslow0
  have hsum1:=data.A.zhE (hF.add (hG.sub hF)) ((hVs z).sub hG)
    zero_le_one hsum0 hinc0
  have hVzero:data.A.WB 1 0 (V₀+1) V:=by
    change data.A.WB 1 0 (V₀+1/2+1/2) (F+(G-F)+(V-G)) at hsum1
    have hsumid:F+(G-F)+(V-G)=V:=by abel
    rw [hsumid] at hsum1
    convert hsum1 using 1; ring
  refine ⟨G,V,hG,hVs z,hclose,hmap,hVweighted',hVzero,hvmap',
    fun j=>((hfinal j).zaH (by omega)).mono_const ?_,
    hglobal.1,hglobal.2,hBglobal,hnall,hext,?_⟩
  · have hlead:C*z^(N+(R+2))/z^(R+2)=C*z^N:=by
      rw [pow_add,← mul_assoc,mul_div_cancel_right₀ _ (pow_ne_zero _ hz.ne')]
    rw [add_div,hlead]
    have htail:=mul_le_mul_of_nonneg_left
      (zFZ (N:=N) (R:=R+2) hz hz1 hb hblm) hD
    have heq:D*z^(N+(R+2)+1)/(z^b)^lm/z^(R+2)=D*(z^(N+(R+2)+1)/(z^b)^lm/z^(R+2)):=by ring
    rw [heq]
    calc
      C*z^N+D*(z^(N+(R+2)+1)/(z^b)^lm/z^(R+2))≤ C*z^N+D*z^N:=add_le_add le_rfl htail
      _=(C+D)*z^N:=by ring
  · refine ⟨hG,fun p hp=>hQ'O (hGQ hp),?_⟩
    intro p hp
    rw [hcoord]
    exact hprofile (data.A.zaj i G) (data.A.za3 i hG) hGQ
      (z^b) z hz hzs hs1
      ((hprofiles G hG ⟨z^b,hs.le⟩ hs hs1 hmap).2 i ((2*(N+(R+2))+2)+2))
      U hUs hrep hinit p hp
lemma XIj (data:zaI g F)
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (i:data.A.centers) {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
    {a:JP.Base→ ℝ} (ha:ContDiff ℝ ∞ a) (hamp:l.zdG a)
    (S:TopologicalSpace.Opens JP.Base)
    (T:TopologicalSpace.Compacts JP.Base) (hST:(S:Set JP.Base) ⊆ T)
    (houter:(chart (i:M)) '' tsupport (data.A.outer i) ⊆ S)
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (hFQ:MapsTo (lowJet (data.A.zaj i F)) S Q)
    (K:Set JP.Base) (hK:IsClosed K) (hKS:K ⊆ S)
    (hKA:K ⊆ (data.A.zan i:Set JP.Base))
    (hv: ∀ J∈ O,zdJ J ∉ K→ ∀ t,l.velocity (J,t)=SV.normal J)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0)
    :
    ∃ c cB V₀:ℝ,0 < c∧0 < cB∧0≤ V₀∧ ∀ R N:ℕ,
    ∃ (b u η L C Cv:ℝ) (P:ℕ→ ℝ),0≤ b∧b < 1/16∧0 < u∧
      0 < η∧η≤ 1∧0≤ L∧0≤ C∧0≤ Cv∧(∀ m,0≤ P m)∧
      ∀ z:ℝ,0 < z→ z < η→ ∃ G V:M→ Space,
        ContMDiff pM sM ∞ G∧ContMDiff pM sM ∞ V∧
        data.A.WB 1 3 (L*z^u) (G-F)∧
        (∀ m,data.A.za1 2 m (z^b) (P m) G)∧
        data.A.WB z R Cv V∧
        data.A.WB 1 0 V₀ V∧
        data.A.za1 2 R z (Cv/z^2) V∧
        data.A.TW 1 R (C*z^N)
          (zaA V-(g.inner+data.A.zaL data.A.zap i
            (fun y=>zaU ![a y^2,0,0])))∧
        (∀ p,Function.Injective (mfderiv pM sM V p))∧
        (∀ p,∃ v w:SM.Base,
          RM.zaf (zaG V p) v w (zbd p)≠ 0)∧
        (∀ j x,x∈ (zad (data.A.zan j):Set SM.Base)→
          cB < ‖RM.zak (sC ∘ data.A.zab j V) x‖)∧
        (∀ p∈ S,
          let H:=SV.Loop.zeC (data.A.zay i V) p
          NF.gramDet (H 0) (H 1)≠ 0∧
            c < ‖RM.zaQ (H 0) (H 1) (H 2)‖)∧
        ∀ p ∉ tsupport (data.A.weight i),V=ᶠ[𝓝 p] G:=by
  obtain ⟨c,cB,V₀,hc,hcB,hV₀,hall⟩:=data.ZL0
    hF hmetric i l ha hamp S T hST houter hQ hQO hFQ K hK hKS hKA hv ℓ hℓx hℓy
  refine ⟨c,cB,V₀,hc,hcB,hV₀,?_⟩
  intro R N
  obtain ⟨lp,b,u,η,L,C,Cv,Dp,P,hb,hb16,hu,hη,hη1,hL,hC,hCv,_,_,hP,hfamily⟩:=hall R N
  refine ⟨b,u,η,L,C,Cv,P,hb,hb16,hu,hη,hη1,hL,hC,hCv,hP,?_⟩
  intro z hz hzη
  obtain ⟨G,V,hG,hV,hclose,hmap,hvb,hv0,hshift,herr,himm,hB,hglobal,hlocal,hext,_⟩:=hfamily z hz hzη
  exact ⟨G,V,hG,hV,hclose,hmap,hvb,hv0,hshift,herr,himm,hB,hglobal,hlocal,hext⟩
end zaI
end SR.FS
end
section
open Set
open scoped ContDiff
namespace SR.JP
open WE
lemma zSK {T:Base→ Base} (hT:ContDiff ℝ ∞ T)
    {S:Set Base} (hS:IsOpen S) (hSc:IsCompact (closure S)) (m:ℕ):
    ∃ D:ℝ,1≤ D∧ ∀ (f:Base→ Space) (s C:ℝ),
      0 < s→ 0≤ C→ ContDiff ℝ ∞ f→
      (∀ j,j≤ m+2→ SR.WE.WB univ 1 j (C/s^(j-2)) f)→
      ∀ j,j≤ m+2→ WB S 1 j (D*C/s^(j-2)) (f ∘ T):=by
  obtain ⟨B,hB,hTb⟩:=zeX hS isOpen_univ hSc
    subset_closure (subset_univ _) hT.contDiffOn (m+2)
  let D:ℝ:=((m+2).factorial:ℝ)*B^(m+2)
  have hD:1≤ D:=one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.factorial_pos (m+2)) (one_le_pow₀ hB)
  refine ⟨D,hD,?_⟩
  intro f s C hs hC hf hb j hj
  have hcoord: ∀ k,1≤ k→ k≤ j→ ∀ x∈ S,
      ‖iteratedFDerivWithin ℝ k T S x‖ ≤ B:=by
    intro k _ hk x hx
    simpa only [one_pow,one_mul] using hTb 1 zero_le_one le_rfl k (hk.trans hj) x hx
  have hh:=(hb j hj).zgY hS.uniqueDiffOn uniqueDiffOn_univ zero_lt_one le_rfl
    hB (div_nonneg hC (pow_nonneg hs.le _)) hT.contDiffOn hf.contDiffOn
    (fun _ _=>mem_univ _) hcoord
  have hc:(j.factorial:ℝ)*B^j≤ D:=mul_le_mul
    (by exact_mod_cast Nat.factorial_le hj)
    (pow_le_pow_right₀ hB hj) (by positivity) (by positivity)
  apply hh.mono_const
  calc
    (j.factorial:ℝ)*(C/s^(j-2))*B^j=((j.factorial:ℝ)*B^j)*(C/s^(j-2)):=by ring
    _≤ D*(C/s^(j-2)):=mul_le_mul_of_nonneg_right hc (by positivity)
    _=D*C/s^(j-2):=by ring
end SR.JP
end
section
open Set Manifold
open scoped ContDiff Manifold
namespace SR.FS
open JP WE
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZaE (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    {T:JP.Base→ JP.Base} (hT:ContDiff ℝ ∞ T)
    {S:Set JP.Base} (hS:IsOpen S) (hSc:IsCompact (closure S))
    {Q O:Set LowJet} (hQ:IsCompact Q) (hO:IsOpen O) (hQO:Q ⊆ O)
    (hFQ:MapsTo (lowJet (A.zaj i F ∘ T)) S Q):
    ∃ (ρ:ℝ) (Q':Set LowJet),0 < ρ∧IsCompact Q'∧Q' ⊆ O∧
      ∀ (G:M→ Space),ContMDiff pM sM ∞ G→
        A.WB 1 2 ρ (G-F)→ MapsTo (lowJet (A.zaj i G ∘ T)) S Q':=by
  obtain ⟨r,Q',hr,hQ',_,hQ'O,hnear⟩:=zKT hQ hO hQO
  obtain ⟨Dr,hDr,hd⟩:=A.zLT i 2
  obtain ⟨Dc,hDc,hc⟩:=zSK hT hS hSc 0
  let ρ:=r/(1+Dc*Dr)
  have hDc0:0≤ Dc:=zero_le_one.trans hDc
  have hρ:0 < ρ:=div_pos hr (by positivity)
  refine ⟨ρ,Q',hρ,hQ',hQ'O,?_⟩
  intro G hG hclose
  have hdiff:=hd (G-F) (hG.sub hF) 1 ρ zero_lt_one le_rfl hρ.le hclose
  have hglobal:=zeF pI
    ((A.za3 i (hG.sub hF)).comp pI.symm.contDiff) hdiff
  have heq:(A.zaj i (G-F) ∘ pI.symm) ∘
      pI=A.zaj i (G-F):=by funext x; simp
  change WE.WB univ 1 2 (Dr*ρ)
    ((A.zaj i (G-F) ∘ pI.symm) ∘ pI) at hglobal
  rw [heq] at hglobal
  have hcomp:=hc (A.zaj i (G-F)) 1 (Dr*ρ) zero_lt_one (by positivity)
    (A.za3 i (hG.sub hF)) (fun j hj=>by
      simpa only [one_pow,div_one] using hglobal.zaH (by omega:j≤ 2)) 2 (by omega)
  have hsmall:Dc*(Dr*ρ)/1^2≤ r:=by
    simp only [one_pow,div_one]
    calc
      Dc*(Dr*ρ)≤ (1+Dc*Dr)*ρ:=by nlinarith [hρ.le]
      _=r:=by dsimp [ρ]; field_simp
  have hh:=hnear hS ((A.za3 i hF).comp hT)
    ((A.za3 i (hG.sub hF)).comp hT) hFQ zero_lt_one le_rfl
    (show 0≤ Dc*(Dr*ρ) by positivity) hsmall
    (by simpa only [one_pow,div_one,Pi.sub_def] using hcomp) 1 ⟨by norm_num,le_rfl⟩
  have hsum:(fun p=>(A.zaj i F ∘ T) p+
      (1:ℝ) • (A.zaj i (G-F) ∘ T) p)=A.zaj i G ∘ T:=by
    have had:=A.zql i F (G-F)
    have hfg:F+(G-F)=G:=by abel
    rw [hfg] at had
    funext p
    simpa only [one_smul,Pi.add_apply,Function.comp_apply] using congrFun had.symm (T p)
  change MapsTo (lowJet (fun p=>(A.zaj i F ∘ T) p+
    (1:ℝ) • (A.zaj i (G-F) ∘ T) p)) S Q' at hh
  rw [hsum] at hh
  exact hh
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
namespace FS
open JP JP.Perturbation zaE zbh SV.Loop
variable [CompactSpace M]
namespace zaI
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZS5 (data:zaI g F)
    (hF:ContMDiff pM sM ∞ F) (i:data.A.centers):
    ∃ ρ:ℝ,0 < ρ∧
      ∀ (G V:M→ Space),ContMDiff pM sM ∞ G→
        ContMDiff pM sM ∞ V→ ∀ b:ℝ,0≤ b→ b < ρ→
      data.A.WB 1 2 b (G-F)→
      (∀ p∈ tsupport (data.A.weight i),
        Function.Injective (fderiv ℝ (sC ∘ data.A.zab i V)
          (pI (chart (i:M) p)))∧
        zak (sC ∘ data.A.zab i V)
          (pI (chart (i:M) p))≠ 0)→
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
    obtain ⟨ξ,Q,_,_,hgood,_⟩:=zai.zuP hN
      (H₀:= ![(1:ℝ),0,1]) (by simp) (by simp)
    exact ⟨i,hp,hD,ξ 0,hgood 0⟩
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
open Set Manifold
open scoped ContDiff Manifold NNReal
namespace SR.FS
open JP WE
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZaD (i:A.centers) {T:JP.Base→ JP.Base}
    (hT:ContDiff ℝ ∞ T) {S:Set JP.Base} (hS:IsOpen S)
    (hSc:IsCompact (closure S)) (R:ℕ→ ℝ) (hR: ∀ m,0≤ R m):
    ∃ (Q:Set LowJet) (B:ℕ→ ℝ),IsCompact Q∧(∀ m,1≤ B m)∧
      ∀ (G:M→ Space),ContMDiff pM sM ∞ G→
      ∀ s:ℝ≥0,0 < (s:ℝ)→ s≤ 1→
      (∀ m,A.za1 2 m s (R m) G)→
      MapsTo (lowJet (A.zaj i G ∘ T)) S Q∧
      ∀ m,WE.WB S s m (B m) (lowJet (A.zaj i G ∘ T)):=by
  choose E hE he using fun m=>A.zpx (V:=Space) i 2 m
  choose D hD hd using fun m=>zSK hT hS hSc m
  let C:=fun m=>D m * (‖sC.toContinuousLinearMap‖ * E m * R m)
  have hC (m):0≤ C m:=mul_nonneg (zero_le_one.trans (hD m))
    (mul_nonneg (mul_nonneg (norm_nonneg _) (hE m)) (hR m))
  have hpref (G:M→ Space) (hG:ContMDiff pM sM ∞ G)
      (s:ℝ≥0) (hs:0 < (s:ℝ)) (hs1:s≤ 1)
      (hb: ∀ m,A.za1 2 m s (R m) G) (m j) (hj:j≤ m+2):
      WE.WB S 1 j (C m/(s:ℝ)^(j-2)) (A.zaj i G ∘ T):=by
    apply hd m (A.zaj i G) s (‖sC.toContinuousLinearMap‖ * E m * R m)
      hs (mul_nonneg (mul_nonneg (norm_nonneg _) (hE m)) (hR m))
      (A.za3 i hG) ?_ j hj
    intro k hk
    have hh:=(he m G s (R m) hs hs1 (hR m) hG (hb m) k (by omega)).linear
      uniqueDiffOn_univ zero_le_one (A.zbl i hG).contDiffOn
      sC.toContinuousLinearMap
    have hc:=zeF pI
      (sC.contDiff.comp (A.zbl i hG)) hh
    have heq:(sC ∘ A.zab i G) ∘ pI=
        A.zaj i G:=by
      funext x
      have hx:=congrFun (A.zei i G) (pI x)
      simpa only [Function.comp_apply,LinearIsometryEquiv.symm_apply_apply] using hx.symm
    change WE.WB univ 1 k _
      ((sC ∘ A.zab i G) ∘ pI) at hc
    rw [heq] at hc
    simpa only [mul_div_assoc,mul_assoc] using hc
  let K:TopologicalSpace.Compacts JP.Base:=⟨closure S,hSc⟩
  obtain ⟨Q,hQ,hmaps⟩:=zyD hS K subset_closure (hC 0)
  choose J hJ hj using fun m=>zts hS K subset_closure m
  refine ⟨Q,fun m=>J m+C m,hQ,fun m=>(hJ m).trans (le_add_of_nonneg_right (hC m)),?_⟩
  intro G hG s hs hs1 hb
  refine ⟨?_,fun m=>hj m _ ((A.za3 i hG).comp hT) s (C m) hs hs1 (hC m)
    (hpref G hG s hs hs1 hb m)⟩
  apply hmaps _ ((A.za3 i hG).comp hT)
  simpa only [Nat.sub_self,pow_zero,div_one] using hpref G hG s hs hs1 hb 0 2 (by omega)
end SmoothingAtlas
end SR.FS
end
section
open Set
open scoped ContDiff BigOperators
namespace SR.JP.Perturbation
public def zlS {n:ℕ} (χ:Base→ ℝ)
    (P:Fin 3→ Fin n→ Expression):Fin 3→ Fin n→ Expression:=
  fun k r=>(Expression.coeff (fun z=>χ (zjX z.1))).mul (P k r)
lemma zKk {n:ℕ} {χ:Base→ ℝ}
    (hχ:ContDiff ℝ ∞ χ) {P:Fin 3→ Fin n→ Expression}
    (hP: ∀ k r,(P k r).zam univ) (k:Fin 3) (r:Fin n):
    (zlS χ P k r).zam univ:=
  Expression.zlA
    ((hχ.comp (zjX.contDiff.comp contDiff_fst)).contDiffOn) (hP k r)
lemma ZtU {n:ℕ} (χ:Base→ ℝ)
    (P:Fin 3→ Fin n→ Expression) (G:Base→ Space) (z t:ℝ) (x:Base):
    zb5 (zlS χ P) z G t (pI x)=
      χ x • zb5 P z G t (pI x):=by
  ext k
  simp only [zb5,zlS,Expression.eval_mul,
    Expression.eval,zwY,LinearIsometryEquiv.symm_apply_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  ring
end SR.JP.Perturbation
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR.JP
open RM
lemma ZrO {H W:Base→ Space} {x:Base}
    (hx:x ∉ tsupport (W-H)):
    za7 (W ∘ pI.symm) (pI x)=
      za7 (H ∘ pI.symm) (pI x):=by
  have he:W=ᶠ[𝓝 x] H:=by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    exact sub_eq_zero.mp hy
  have hh:W ∘ pI.symm=ᶠ[𝓝 (pI x)]
      H ∘ pI.symm:=
    he.comp_tendsto (by simpa only [LinearIsometryEquiv.symm_apply_apply] using
      (pI.symm.continuous.tendsto (pI x)))
  ext k
  simp only [zmg,zaq,SM.zaa,hh.fderiv_eq]
namespace Perturbation
lemma ZDS {n:ℕ} (P:Fin 3→ Fin n→ Expression)
    (e:OpenPartialHomeomorph Base Base) (he:ContDiff ℝ ∞ e)
    (hi:ContDiff ℝ ∞ e.symm) {χ:Base→ ℝ}
    (hχ:tsupport χ ⊆ e.source)
    {G H V W:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    (hV:ContDiff ℝ ∞ V)
    (hbase: ∀ x∈ e.source,H x=G (e x))
    (hvalue: ∀ x∈ e.source,W x=V (e x))
    (hone: ∀ x∈ tsupport (W-H),χ x=1)
    (B:Base→ zae.Tensor) (z:ℝ) (x:Base):
    za7 (W ∘ pI.symm) (pI x) -
        za7 (H ∘ pI.symm) (pI x) -
        zb5
          (zlS χ (zk4 P e e.symm))
          z H 0 (pI x) - zcP e χ B x=
      zcP e χ
        (fun y=>za7 (V ∘ pI.symm) (pI y) -
          zfk P z G (pI y) - B y) x:=by
  rw [ZtU]
  have hfix:χ x •
      (za7 (W ∘ pI.symm) (pI x) -
       za7 (H ∘ pI.symm) (pI x))=
      za7 (W ∘ pI.symm) (pI x) -
       za7 (H ∘ pI.symm) (pI x):=by
    by_cases hx:x∈ tsupport (W-H)
    · rw [hone x hx,one_smul]
    · rw [ZrO hx,sub_self,smul_zero]
  by_cases hzero:χ x=0
  · rw [hzero,zero_smul] at hfix
    simp only [zcP,hzero,zero_smul,sub_zero]
    exact hfix.symm
  have hx:x∈ e.source:=hχ (subset_tsupport χ hzero)
  have hTS: ∀ y∈ e.source,e ∘ e.symm=ᶠ[𝓝 (e y)] id:=by
    intro y hy
    filter_upwards [e.open_target.mem_nhds (e.map_source hy)] with q hq
    exact e.right_inv hq
  have hr:=Zsf P he hi e.open_source
    (fun _ hx=>e.left_inv hx) hTS hG hH hV hbase hvalue B z hx
  have hp:=congrArg (fun a:zae.Tensor=>χ x • a) hr
  simp only [zfk,Pi.add_apply,smul_sub,smul_add] at hp
  dsimp only [zcP]
  rw [← hfix]
  simpa only [smul_sub,sub_add_eq_sub_sub,zfk,Pi.add_apply] using hp
end Perturbation
end SR.JP
end
section
open Set
open scoped ContDiff Topology
namespace SR.FS
open JP JP.Perturbation
lemma ZS6 {n:ℕ} (P:Fin 3→ Fin n→ Expression)
    (e:OpenPartialHomeomorph Base Base) (he:ContDiff ℝ ∞ e)
    (hi:ContDiff ℝ ∞ e.symm) {χ:Base→ ℝ}
    (hχ:tsupport χ ⊆ e.source) {K:Set Base} (hK:IsCompact K)
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    {H V:Base→ JP.Space} (hH:ContDiff ℝ ∞ H) (hV:ContDiff ℝ ∞ V)
    (hs:tsupport (V-H ∘ e.symm) ⊆ K)
    (B:Base→ zae.Tensor) (z:ℝ) (x:Base):
    let W:=H + zkY e χ (V-H ∘ e.symm)
    RM.za7 (W ∘ pI.symm) (pI x) -
        RM.za7 (H ∘ pI.symm) (pI x) -
        zb5
          (zlS χ (zk4 P e e.symm))
          z H 0 (pI x) - zcP e χ B x=
      zcP e χ
        (fun y=>RM.za7 (V ∘ pI.symm) (pI y) -
          zfk P z (H ∘ e.symm) (pI y) - B y) x:=by
  let f:=zkY e χ (V-H ∘ e.symm)
  have hsf:tsupport f ⊆ e.symm '' K:=ZgM e hi hK hχ hs
  have hsub:(H+f)-H=f:=by funext y; simp
  apply ZDS P e he hi hχ (hH.comp hi) hH hV
  · intro y hy
    simp only [Function.comp_apply,e.left_inv hy]
  · intro y hy
    have hh:=ZgK e hs hone hy
    change H y + zkY e χ (V-H ∘ e.symm) y=V (e y)
    rw [hh]
    simp only [Pi.sub_apply,Function.comp_apply,e.left_inv hy]
    abel
  · intro y hy
    rw [hsub] at hy
    exact hone y (hsf hy)
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation zbm zaR
local instance XFu:NormedAddCommGroup TF:=inferInstance
local instance XFv:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XFs: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XFt: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XFw (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XFx (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZS4 (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (f:JP.Base→ Space)
    (hf:ContDiff ℝ ∞ f) (hs:tsupport f ⊆ (A.zan i:Set JP.Base))
    {n:ℕ} (P:Fin 3→ Fin n→ Expression) (z:ℝ)
    (γ: ∀ x:M,CT x) (H:SM.Base→ zae.Tensor):
    zaA (F + restore (i:M) (A.outer i) f) -
        (γ + A.zaL A.zap i (fun y=>zaU (H (pI y))))=
      (A.zcK (A.zhy i P) z F - γ) +
        A.zaL A.zap i (fun y=>zaU
          (RM.za7
              (sC ∘ (A.zay i F + f) ∘ pI.symm)
                (pI y) -
            zfk P z (A.zaj i F) (pI y) -
            H (pI y))):=by
  have hsp:tsupport (f ∘ pI.symm) ⊆
      (zad (A.zan i):Set SM.Base):=by
    intro x hx
    have hh:=hs (zs8 f pI.symm
      pI.symm.continuous hx)
    exact ⟨pI.symm x,hh,pI.apply_symm_apply x⟩
  have hm:=A.ZeO i hF (f ∘ pI.symm)
    (hf.comp pI.symm.contDiff) hsp
  have he:(f ∘ pI.symm) ∘ pI=f:=by
    funext x
    simp
  rw [he] at hm
  have hp:=A.zRo i P z F
  have hmetric:zaA (F+restore (i:M) (A.outer i) f)=zaA F +
      A.zaL A.zap i (fun y=>zaU
        (RM.za7
            (sC ∘ (A.zay i F + f) ∘ pI.symm)
              (pI y) -
          RM.za7 (sC ∘ A.zab i F)
            (pI y))):=by
    have heq:sC ∘ (A.zab i F + f ∘ pI.symm)=
        sC ∘ (A.zay i F + f) ∘ pI.symm:=rfl
    rw [heq] at hm
    rw [← hm]
    abel
  rw [hmetric,zcK,hp]
  funext p
  simp only [zfk,Pi.add_apply,Pi.sub_apply,zaL,map_sub,map_add,smul_sub,smul_add]
  have heq:A.zaj i F ∘ pI.symm=
      sC ∘ A.zab i F:=rfl
  rw [heq]
  abel
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation zbm zaR
local instance XtP:NormedAddCommGroup TF:=inferInstance
local instance XtQ:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XtN: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XtO: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XtR (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XtS (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zsE (i:A.centers) (F:M→ Space)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    {O:TopologicalSpace.Opens JP.Base} (U:ℕ→ Family O Space)
    (ℓ:JP.Base→L[ℝ] ℝ) (L:ℕ) (z:ℝ)
    {n:ℕ} (P:Fin 3→ Fin n→ Expression) (B:JP.Base→ zae.Tensor):
    JP.Base→ zae.Tensor:=fun y=>
  RM.za7
    (sC ∘ zbp (A.zay i F ∘ e.symm) U ℓ L z ∘ pI.symm)
    (pI y) -
  zfk P z (A.zaj i F ∘ e.symm) (pI y) - B y
lemma ZIf (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχs:tsupport χ ⊆ e.source)
    {O:TopologicalSpace.Opens JP.Base} (U:ℕ→ Family O Space)
    {K:Set JP.Base} (hK:IsCompact K) (hKO:K ⊆ O)
    (hKA:e.symm '' K ⊆ (A.zan i:Set JP.Base))
    (hzero: ∀ j x,x ∉ K→ (U j).val x=0)
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (ℓ:JP.Base→L[ℝ] ℝ) (L:ℕ) (z:ℝ)
    {n:ℕ} (P:Fin 3→ Fin n→ Expression)
    (γ: ∀ x:M,CT x) (B:JP.Base→ zae.Tensor):
    zaA (A.zir i F e χ U ℓ L z) -
        (γ + A.zaL A.zap i (fun y=>zaU (zcP e χ B y)))=
      (A.zcK (A.zhy i
        (zlS χ (zk4 P e e.symm))) z F - γ) +
      A.zaL A.zap i (fun y=>zaU
        (zcP e χ (A.zsE i F e U ℓ L z P B) y)):=by
  let f:=A.zsD i F e χ U ℓ L z
  have hf:=A.Zb0 i hF e he hi hχ U hK.isClosed hKO hzero ℓ L z
  have hs:=(A.zFs i F e hi hχs U hK hzero ℓ L z).trans hKA
  have hd:=A.ZS4 i hF f hf hs
    (zlS χ (zk4 P e e.symm)) z γ
    (fun y=>zcP e χ B (pI.symm y))
  simp only [LinearIsometryEquiv.symm_apply_apply] at hd
  change zaA (F+restore (i:M) (A.outer i) f) - _=_
  rw [hd]
  congr 1
  congr 1
  funext y
  apply congrArg zaU
  let V:=sC ∘ zbp (A.zay i F ∘ e.symm) U ℓ L z
  let H:=A.zaj i F
  have hH:ContDiff ℝ ∞ H:=A.za3 i hF
  have hV:ContDiff ℝ ∞ V:=sC.contDiff.comp
    (zoT ((A.zcx i hF).comp hi) U hK.isClosed hKO
      (fun j x _ hx=>hzero j x hx) ℓ L z)
  have hsupport:tsupport (V-H ∘ e.symm) ⊆ K:=by
    have hz:=zp8 (A.zay i F ∘ e.symm) U hK.isClosed hzero ℓ L z
    have hmaps:V-H ∘ e.symm=sC ∘
        (zbp (A.zay i F ∘ e.symm) U ℓ L z - A.zay i F ∘ e.symm):=by
      funext x
      exact (map_sub sC _ _).symm
    rw [hmaps]
    exact (tsupport_comp_subset (map_zero sC) _).trans hz
  have hv:=ZS6 P e he hi hχs hK hone hH hV hsupport B z y
  have hW:H + zkY e χ (V-H ∘ e.symm)=
      sC ∘ (A.zay i F + f):=by
    funext x
    simp only [Pi.add_apply,Pi.sub_apply,Function.comp_apply,zkY,
      V,H,zaj,f,zsD,map_add,map_sub,map_smul]
  rw [hW] at hv
  dsimp only [V,H] at hv
  dsimp only [zcP,zsE] at hv ⊢
  simpa only [zfk,Pi.add_apply,sub_add_eq_sub_sub,
    Function.comp_assoc] using hv
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation zbm zaR
local instance XtJ:NormedAddCommGroup TF:=inferInstance
local instance XtK:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XtH: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XtI: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XtL (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XtM (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZIk (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (hi:ContDiff ℝ ∞ e.symm)
    {O:TopologicalSpace.Opens JP.Base} (U:ℕ→ Family O Space)
    {K:Set JP.Base} (hK:IsClosed K) (hKO:K ⊆ O)
    (hzero: ∀ j x,x ∉ K→ (U j).val x=0)
    (ℓ:JP.Base→L[ℝ] ℝ) (L:ℕ) (z:ℝ)
    {n:ℕ} {P:Fin 3→ Fin n→ Expression} (hP: ∀ k r,(P k r).zam univ)
    {B:JP.Base→ zae.Tensor} (hB:ContDiff ℝ ∞ B):
    ContDiff ℝ ∞ (A.zsE i F e U ℓ L z P B):=by
  have hbase:=(A.za3 i hF).comp hi
  have hV:=sC.contDiff.comp
    (zoT ((A.zcx i hF).comp hi) U hK hKO
      (fun j x _ hx=>hzero j x hx) ℓ L z)
  have hm (f:JP.Base→ JP.Space) (hf:ContDiff ℝ ∞ f):
      ContDiff ℝ ∞ (fun y=>RM.za7 (f ∘ pI.symm)
        (pI y)):=
    (contDiffOn_univ.mp (RM.zlg isOpen_univ
      (hf.comp pI.symm.contDiff).contDiffOn)).comp pI.contDiff
  have hh:=(((hm _ hV).sub (hm _ hbase)).sub
    ((zwf hP hbase z).comp pI.contDiff)).sub hB
  convert hh using 1
  funext y
  simp only [zsE,zfk,Pi.add_apply,Function.comp_apply,Function.comp_assoc]
  rw [sub_add_eq_sub_sub]
lemma ZIg (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    {W:Set JP.Base} (hW:IsOpen W) (hTW:MapsTo e e.source W) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (F:M→ Space),ContMDiff pM sM ∞ F→
    ∀ (O:TopologicalSpace.Opens JP.Base) (U:ℕ→ Family O Space)
      (K:Set JP.Base),IsCompact K→ K ⊆ O→
      e.symm '' K ⊆ (A.zan i:Set JP.Base)→
      (∀ j x,x ∉ K→ (U j).val x=0)→
      (∀ x∈ e.symm '' K,χ x=1)→
    ∀ (ℓ:JP.Base→L[ℝ] ℝ) (L:ℕ) (z:ℝ) (n:ℕ)
      (P:Fin 3→ Fin n→ Expression),(∀ k r,(P k r).zam univ)→
    ∀ (γ: ∀ x:M,CT x),
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (γ x))→
    ∀ (B:JP.Base→ zae.Tensor),ContDiff ℝ ∞ B→
    ∀ (s C E:ℝ),0 < s→ s≤ 1→ 0≤ E→
      A.TW s m C (A.zcK (A.zhy i
        (zlS χ (zk4 P e e.symm))) z F-γ)→
      WE.WB W s m E (A.zsE i F e U ℓ L z P B)→
      A.TW s m (C+D*E)
        (zaA (A.zir i F e χ U ℓ L z)-
          (γ+A.zaL A.zap i (fun y=>zaU (zcP e χ B y)))):=by
  obtain ⟨Dt,hDt,ht⟩:=ZDU he hχ hχc e.open_source hW hχs hTW m
  obtain ⟨Dr,hDr,hr⟩:=A.ZfP i m
  refine ⟨Dr*Dt,mul_nonneg hDr hDt,?_⟩
  intro F hF O U K hK hKO hKA hzero hone ℓ L z n P hP γ hγ B hB s C E hs hs1 hE hmean hrem
  have hR:=A.ZIk i hF e hi U hK.isClosed hKO hzero ℓ L z hP hB
  have hpull:=zZV he hχ hR
  have hb:=ht _ s E hs hs1 hE hR hrem
  have htensor:=zyh pI.symm isOpen_univ hpull hb
  have hrb:=hr (zcP e χ (A.zsE i F e U ℓ L z P B) ∘
      pI.symm) s (Dt*E) hs hs1 (mul_nonneg hDt hE)
    (hpull.comp pI.symm.contDiff) (by simpa only [preimage_univ] using htensor)
  simp only [Function.comp_apply,LinearIsometryEquiv.symm_apply_apply] at hrb
  have hRs:=A.zmy A.zap A.zb1 i
    (zaU.contDiff.comp hpull)
  have hPm:=zKk hχ (zHk hP he hi)
  have hms:=(A.zrk (A.zuQ i hPm) hF z).sub_section hγ
  have hadd:=A.zia hms hRs hs.le hmean hrb
  rw [A.ZIf i hF e he hi hχ hχs U hK hKO hKA hzero hone ℓ L z P γ B]
  simpa only [Function.comp_def,LinearIsometryEquiv.symm_apply_apply,mul_assoc] using hadd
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
lemma ZIh (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ) (hc:HasCompactSupport χ) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (F:M→ Space),ContMDiff pM sM ∞ F→
    ∀ (S:TopologicalSpace.Opens JP.Base) (U:ℕ→ Family S Space)
      (K:Set JP.Base),IsClosed K→ K ⊆ S→
      (∀ j x,x ∉ K→ (U j).val x=0)→
    ∀ (ℓ:JP.Base→L[ℝ] ℝ) (L:ℕ) (z s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→
      WE.WB S s m C
        (zbp (A.zay i F ∘ e.symm) U ℓ L z-A.zay i F ∘ e.symm)→
      A.WB s m (D*C) (A.zir i F e χ U ℓ L z-F):=by
  obtain ⟨Dt,hDt,ht⟩:=ZSY (V:=Space) e he hχ hc m
  obtain ⟨Dr,hDr,hr⟩:=A.ZfN i m
  refine ⟨Dr*Dt,mul_nonneg hDr hDt,?_⟩
  intro F hF S U K hK hKS hzero ℓ L z s C hs hs1 hC hb
  let f:=zbp (A.zay i F ∘ e.symm) U ℓ L z-A.zay i F ∘ e.symm
  have hbase:=(A.zcx i hF).comp hi
  have hf:ContDiff ℝ ∞ f:=
    (zoT hbase U hK hKS (fun j x _ hx=>hzero j x hx) ℓ L z).sub hbase
  have hsp:tsupport f ⊆ S:=(zp8 _ U hK hzero ℓ L z).trans hKS
  have hglobal:=hb.zeO S.isOpen hsp hC
  have hpull:=ht f s C hs hs1 hC hf hglobal
  have hrest:=hr (zkY e χ f) (ZgL e he hχ hf)
    s (Dt*C) hs hs1 (mul_nonneg hDt hC) hpull
  have heq:A.zir i F e χ U ℓ L z-F=
      restore (i:M) (A.outer i) (zkY e χ f):=by
    funext p
    exact add_sub_cancel_left _ _
  rw [heq]
  simpa only [mul_assoc] using hrest
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation zbm zaR
local instance XvF:NormedAddCommGroup TF:=inferInstance
local instance XvG:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XvD: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XvE: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XvH (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XvI (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZgT (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
    {a:JP.Base→ ℝ} (ha:ContDiff ℝ ∞ a) (hamp:l.zdG a)
    (S:TopologicalSpace.Opens JP.Base) (hTS:MapsTo e e.source S)
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (n:ℕ) (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0):
    ∃ P:Fin 3→ Fin n→ Expression,(∀ k r,(P k r).zam univ)∧
    ∃ loss:ℕ,∀ (m:ℕ) (B:ℝ),1≤ B→ ∃ Dv D:ℝ,0≤ Dv∧0≤ D∧
      ∀ (G:M→ Space) (hG:ContMDiff pM sM ∞ G)
        (hGQ:MapsTo (lowJet (A.zaj i G ∘ e.symm)) S Q),
      ∀ K:Set JP.Base,IsCompact K→ K ⊆ S→
      e.symm '' K ⊆ (A.zan i:Set JP.Base)→
      (∀ x∈ e.symm '' K,χ x=1)→
      (∀ p∈ S,p ∉ K→ ∀ t,
        l.velocity (lowJet (A.zaj i G ∘ e.symm) p,t)=
          SV.normal (lowJet (A.zaj i G ∘ e.symm) p))→
      ∃ U:ℕ→ Family S Space,
        (∀ j p,p ∉ K→ (U j).val p=0)∧
        (∀ j,ContDiff ℝ ∞ (fun y:JP.Base × ℝ=>(U j).val y.1 (y.2:Period)))∧
        (∀ j,zaD.Represents (A.zaj i G ∘ e.symm) (l.zf5 n j) (U j))∧
        U 0=(l.geometry (A.zaj i G ∘ e.symm) ((A.za3 i hG).comp hi)
          (fun _ hp=>hQO (hGQ hp))).initial∧
        (∀ z,ContMDiff pM sM ∞ (A.zir i G e χ U ℓ (n+1) z))∧
      ∀ (s z:ℝ),0 < z→ z≤ s→ s≤ 1→
        WE.WB S s (m+(2*(n+1)+1)) B (lowJet (A.zaj i G ∘ e.symm))→
        A.WB z m (Dv*z/s^loss) (A.zir i G e χ U ℓ (n+1) z-G)∧
        ∀ (γ: ∀ x:M,CT x),
          ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
            (fun x=>TotalSpace.mk' TF x (γ x))→
        ∀ C:ℝ,A.TW z m C
          (A.zcK (A.zhy i
            (zlS χ (zk4 P e e.symm))) z G-γ)→
        A.TW z m (C+D*z^(n+1)/s^loss)
          (zaA (A.zir i G e χ U ℓ (n+1) z)-
            (γ+A.zaL A.zap i (fun y=>zaU
              (zcP e χ (fun q=> ![a q^2,0,0]) y)))):=by
  obtain ⟨P,hP,_,_,hmean⟩:=l.zZ7 hQ hQO n
  obtain ⟨loss,hloss⟩:=l.ZgU (S:=S) ha hamp hQ hQO n ℓ hℓx hℓy
  refine ⟨P,hP,loss,?_⟩
  intro m B hB
  obtain ⟨C₀,D₀,hC₀,hD₀,hconstruct⟩:=hloss m B hB
  obtain ⟨Dr,hDr,hr⟩:=A.ZIg i e he hi hχ hχc hχs S.isOpen hTS m
  obtain ⟨Dv,hDv,hvb⟩:=A.ZIh i e he hi hχ hχc m
  refine ⟨Dv*C₀,Dr*D₀,mul_nonneg hDv hC₀,mul_nonneg hDr hD₀,?_⟩
  intro G hG hGQ K hK hKS hKA hone hv
  have hGj:=(A.za3 i hG).comp hi
  obtain ⟨U,hU,hzero,hrep,hinit,hrem⟩:=hconstruct (A.zaj i G ∘ e.symm) hGj hGQ
    K hK.isClosed hKS hv
  have heuc:(fun q=>zaE.toEuclidean ((A.zaj i G ∘ e.symm) q))=
      A.zay i G ∘ e.symm:=by
    funext q
    exact sC.symm_apply_apply _
  rw [heuc] at hrem
  refine ⟨U,hzero,hU,hrep,hinit,
    fun z=>A.ZIi i hG e he hi hχ U hK.isClosed hKS hzero ℓ (n+1) z,?_⟩
  intro s z hz hzs hs1 hGb
  have hs:0 < s:=hz.trans_le hzs
  have hz1:z≤ 1:=hzs.trans hs1
  have hlocalIncrement:=(hrem s z hz hzs hs1 hGb).1
  refine ⟨?_,?_⟩
  · have hh:=hvb G hG S U K hK.isClosed hKS hzero ℓ (n+1) z z (C₀*z/s^loss)
      hz hz1 (by positivity) hlocalIncrement
    simpa only [mul_div_assoc,mul_assoc] using hh
  intro γ hγ C hsolved
  let B₀:JP.Base→ zae.Tensor:=fun q=> ![a q^2,0,0]
  have hB₀:ContDiff ℝ ∞ B₀:=by
    apply contDiff_pi.mpr
    intro k
    fin_cases k
    · exact ha.pow 2
    · exact contDiff_const
    · exact contDiff_const
  have hlocal:WE.WB S z m (D₀*z^(n+1)/s^loss)
      (A.zsE i G e U ℓ (n+1) z P B₀):=by
    apply (hrem s z hz hzs hs1 hGb).2.congr
    intro p hp
    dsimp only [zsE,B₀]
    rw [hmean _ hGj z p (hGQ hp)]
  have hh:=hr G hG S U K hK hKS hKA hzero hone ℓ (n+1) z n P hP γ hγ B₀ hB₀
    z C (D₀*z^(n+1)/s^loss) hz hz1 (by positivity) hsolved hlocal
  simpa only [B₀,mul_div_assoc,mul_assoc] using hh
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace SR.SV.Loop
open JP zaE
lemma ZLz {f g:Base→ Euclidean} {p:Base}
    (h:f=ᶠ[𝓝 p] g) (z:ℝ):zdO f z p=zdO g z p:=by
  have hd (v:Base):zbz.zaM f v=ᶠ[𝓝 p]
      zbz.zaM g v:=
    h.fderiv.mono (fun _ hh=>congrArg (fun L:Base→L[ℝ] Euclidean=>L v) hh)
  ext k a
  fin_cases k <;> simp only [zdO,
    zbz.zaM,h.fderiv_eq,(hd (cvV 0)).fderiv_eq,
    (hd (cvV 1)).fderiv_eq]
end SR.SV.Loop
namespace SR.FS
open JP zbm zaR SV.Loop
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZbY (i:A.centers) (F:M→ Space)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (hi:ContDiff ℝ ∞ e.symm) {χ:JP.Base→ ℝ} (hχ:tsupport χ ⊆ e.source)
    {O:TopologicalSpace.Opens JP.Base} (U:ℕ→ Family O Space)
    {K:Set JP.Base} (hK:IsCompact K)
    (hKA:e.symm '' K ⊆ (A.zan i:Set JP.Base))
    (hzero: ∀ j x,x ∉ K→ (U j).val x=0)
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (ℓ:JP.Base→L[ℝ] ℝ) (L:ℕ) (z:ℝ)
    {p:JP.Base} (hp:p∈ e.target):
    zdO (A.zay i (A.zir i F e χ U ℓ L z) ∘ e.symm) z p=
      zdO (zbp (A.zay i F ∘ e.symm) U ℓ L z) z p:=
  ZLz
    (A.ZbX i F e hi hχ U hK hKA hzero hone ℓ L z hp) z
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation zbm zaR WE
local instance XAJ:NormedAddCommGroup TF:=inferInstance
local instance XAK:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XAH: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XAI: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XAL (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XAM (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
open zgC
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZLY (data:zaI g F)
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (i:data.A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    (hcover:(data.A.zan i:Set JP.Base) ⊆ e.source)
    {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
    {a:JP.Base→ ℝ} (ha:ContDiff ℝ ∞ a) (hamp:l.zdG a)
    (S:TopologicalSpace.Opens JP.Base)
    (hSc:IsCompact (closure (S:Set JP.Base))) (hTS:MapsTo e e.source S)
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (hFQ:MapsTo (lowJet (data.A.zaj i F ∘ e.symm)) S Q)
    (K:Set JP.Base) (hK:IsCompact K) (hKS:K ⊆ S)
    (hKA:e.symm '' K ⊆ (data.A.zan i:Set JP.Base))
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (hv: ∀ J∈ O,zdJ J ∉ K→ ∀ t,l.velocity (J,t)=SV.normal J)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0)
    :
    ∃ c cB V₀:ℝ,0 < c∧0 < cB∧0≤ V₀∧ ∀ R N:ℕ,
    ∃ lp:ℕ,∃ (b u η L C Cv Dp:ℝ) (P:ℕ→ ℝ),0≤ b∧b < 1/16∧0 < u∧
      0 < η∧η≤ 1∧0≤ L∧0≤ C∧0≤ Cv∧0≤ Dp∧
      b < 1/(1+(lp:ℝ))∧(∀ m,0≤ P m)∧
      ∀ z:ℝ,0 < z→ z < η→ ∃ G V:M→ Space,
        ContMDiff pM sM ∞ G∧ContMDiff pM sM ∞ V∧
        data.A.WB 1 3 (L*z^u) (G-F)∧
        (∀ m,data.A.za1 2 m (z^b) (P m) G)∧
        data.A.WB z R Cv V∧
        data.A.WB 1 0 V₀ V∧
        data.A.za1 2 R z (Cv/z^2) V∧
        data.A.TW 1 R (C*z^N)
          (zaA V-(g.inner+data.A.zaL data.A.zap i
            (fun y=>zaU (zcP e χ (fun q=> ![a q^2,0,0]) y))))∧
        (∀ p,Function.Injective (mfderiv pM sM V p))∧
        (∀ p,∃ v w:SM.Base,
          RM.zaf (zaG V p) v w (zbd p)≠ 0)∧
        (∀ j x,x∈ (zad (data.A.zan j):Set SM.Base)→
          cB < ‖RM.zak (sC ∘ data.A.zab j V) x‖)∧
        (∀ p∈ (S:Set JP.Base) ∩ e.target,
          let H:=SV.Loop.zeC (data.A.zay i V ∘ e.symm) p
          NF.gramDet (H 0) (H 1)≠ 0∧
            c < ‖RM.zaQ (H 0) (H 1) (H 2)‖)∧
        (∀ p ∉ tsupport (data.A.weight i),V=ᶠ[𝓝 p] G)∧
        (∀ p ∉ data.A.zev i e K,V=ᶠ[𝓝 p] G)∧
        ∃ hGs:ContMDiff pM sM ∞ G,
        ∃ hGO:MapsTo (lowJet (data.A.zaj i G ∘ e.symm)) S O,
          ∀ p∈ (S:Set JP.Base) ∩ e.target,
            let geom:=l.geometry (data.A.zaj i G ∘ e.symm)
              ((data.A.za3 i hGs).comp hi) hGO
            let t:Period:=((ℓ p/z:ℝ):Period)
            ‖SV.Loop.zdO
                (data.A.zay i V ∘ e.symm) z p-
              ![geom.longitudinal.val p t,geom.Y p,geom.C p,
                (geom.longitudinal.slow (cvV 1)).val p t,geom.V.angle.val p t]‖ ≤
              Dp*z/(z^b)^lp:=by
  obtain ⟨ρ,Q',hρ,hQ',hQ'O,hnear⟩:=data.A.ZaE i hF hi
    S.isOpen hSc hQ O.isOpen hQO hFQ
  obtain ⟨ε,c,hε,hc,hnallOrders⟩:=l.zH0 (S:=S)
    hQ' hQ'O ℓ hℓx hℓy
  obtain ⟨Dt,hDt,htransport⟩:=data.A.Zcx i e he hi hcover
  have hcLocal:0 < c/Dt:=div_pos hc hDt
  obtain ⟨ρg,hρg,hgeometry⟩:=data.ZS5 hF i
  obtain ⟨ρB,cB,hρB,hcB,hmargin⟩:=data.zNK hF i hcLocal
  obtain ⟨V₀,hV₀,hF₀⟩:=data.A.zp7 2 0 hF
  refine ⟨c,cB,V₀+1,hc,hcB,by positivity,?_⟩
  intro R N
  obtain ⟨Pol,hPol,lm,hconstruct⟩:=data.A.ZgT i e he hi hχ hχc hχs
    l ha hamp S hTS hQ' hQ'O (N+(R+2)) ℓ hℓx hℓy
  obtain ⟨ln,hnb⟩:=hnallOrders (N+(R+2))
  obtain ⟨lp,hpb⟩:=l.zQe (S:=S) hQ' hQ'O
    (N+(R+2)) ℓ hℓx hℓy
  let loss:=max (max lm ln) lp
  have hcap:0 < 1/(1+(loss:ℝ)):=by positivity
  have hPol':=zKk hχ (zHk hPol he hi)
  obtain ⟨b,u,η,L,C,P,hb,hb16,hbl,hu,hη,hη1,hL,hC,hP,hmean⟩:=
    data.zFL (data.A.zhy i
      (zlS χ (zk4 Pol e e.symm)))
      (data.A.zuQ i hPol') hF hmetric (R+2) (N+(R+2))
      (1/(1+(loss:ℝ))) hcap
  have hblm:b < 1/(1+(lm:ℝ)):=hbl.trans_le
    (one_div_le_one_div_of_le (by positivity)
      (by dsimp [loss]; exact_mod_cast Nat.add_le_add_left ((Nat.le_max_left lm ln).trans (Nat.le_max_left _ _)) 1))
  have hbln:b < 1/(1+(ln:ℝ)):=hbl.trans_le
    (one_div_le_one_div_of_le (by positivity)
      (by dsimp [loss]; exact_mod_cast Nat.add_le_add_left ((Nat.le_max_right lm ln).trans (Nat.le_max_left _ _)) 1))
  have hblp:b < 1/(1+(lp:ℝ)):=hbl.trans_le
    (one_div_le_one_div_of_le (by positivity)
      (by dsimp [loss]; exact_mod_cast Nat.add_le_add_left (Nat.le_max_right (max lm ln) lp) 1))
  obtain ⟨η₀,hη₀,_,hsmall⟩:=zbr.zdK L u ρ hu hρ
  obtain ⟨ηg,hηg,_,hgsmall⟩:=zbr.zdK L u ρg hu hρg
  obtain ⟨ηB,hηB,_,hBsmall⟩:=zbr.zdK L u ρB hu hρB
  obtain ⟨_,B,_,hB,hprofiles⟩:=data.A.ZaD i hi S.isOpen hSc P hP
  obtain ⟨Dmap,D,hDmap,hD,hprimitive⟩:=hconstruct (R+2) (B ((R+2)+(2*(N+(R+2)+1)+1))) (hB _)
  obtain ⟨Dn,_,hnormal⟩:=hnb (B ((2*(N+(R+2))+2)+2)) (hB _)
  obtain ⟨Dp,hDp,hprofile⟩:=hpb (B ((2*(N+(R+2))+2)+2)) (hB _)
  obtain ⟨ηn,hηn,_,hnsmall⟩:=zqG hb hbln hε Dn
  obtain ⟨ηs,hηs,_,hslowzero⟩:=zbr.zdK L u (1/2) hu (by norm_num)
  obtain ⟨ηv,hηv,_,hinczero⟩:=zqG hb hblm (by norm_num:(0:ℝ) < 1/2) Dmap
  let ηold:=min η (min η₀ (min ηn (min ηg ηB)))
  have hηold:0 < ηold:=lt_min hη (lt_min hη₀ (lt_min hηn (lt_min hηg hηB)))
  refine ⟨lp,b,u,min ηold (min ηs ηv),L,C+D,P 0+P R+Dmap,Dp,P,hb,hb16,hu,
    lt_min hηold (lt_min hηs hηv),
    (min_le_left _ _).trans ((min_le_left _ _).trans hη1),hL,add_nonneg hC hD,
    add_nonneg (add_nonneg (hP 0) (hP R)) hDmap,hDp,hblp,hP,?_⟩
  intro z hz hznew
  have hzη:z < ηold:=hznew.trans_le (min_le_left _ _)
  have hzs0:z < ηs:=hznew.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hzv0:z < ηv:=hznew.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hzη':z < η:=hzη.trans_le (min_le_left _ _)
  have hz1:z≤ 1:=hzη'.le.trans hη1
  have hs:0 < z^b:=Real.rpow_pos_of_pos hz _
  have hs1:z^b≤ 1:=Real.rpow_le_one hz.le hz1 hb
  have hzs:z≤ z^b:=by
    have hb1:b≤ 1:=by linarith
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hz hz1 hb1
  obtain ⟨G,hG,hclose,hmap,hmean⟩:=hmean z hz hzη'
  have hGQ:MapsTo (lowJet (data.A.zaj i G ∘ e.symm)) S Q':=
    hnear G hG (fun j=>((hclose j).zaH (by omega)).mono_const
      (hsmall z hz (hzη.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).le)
  have hGv: ∀ p∈ S,p ∉ K→ ∀ t,
      l.velocity (lowJet (data.A.zaj i G ∘ e.symm) p,t)=
        SV.normal (lowJet (data.A.zaj i G ∘ e.symm) p):=by
    intro p hp hpK t
    exact hv _ (hQ'O (hGQ hp)) (by simpa only [zqq] using hpK) t
  obtain ⟨U,hzero,hUs,hrep,hinit,hVs,herror⟩:=hprimitive G hG hGQ K hK hKS hKA hone hGv
  let V:=data.A.zir i G e χ U ℓ (N+(R+2)+1) z
  have hjet:=(hprofiles G hG ⟨z^b,hs.le⟩ hs hs1 hmap).2 ((R+2)+(2*(N+(R+2)+1)+1))
  have hsolved:data.A.TW z (R+2) (C*z^(N+(R+2)))
      (data.A.zcK (data.A.zhy i
        (zlS χ (zk4 Pol e e.symm))) z G-g.inner):=
    fun j=>(hmean j).zdg hz.le hz1
  have herr:=(herror (z^b) z hz hzs hs1 hjet).2 g.inner g.contMDiff (C*z^(N+(R+2))) hsolved
  have htot:0≤ C*z^(N+(R+2))+D*z^(N+(R+2)+1)/(z^b)^lm:=by positivity
  have hfinal:=data.A.zBR hz hz1 htot herr
  have hincrement:=(herror (z^b) z hz hzs hs1 hjet).1
  have hsmallinc:Dmap*z/(z^b)^lm≤ Dmap:=by
    apply (div_le_iff₀ (pow_pos hs _)).mpr
    exact mul_le_mul_of_nonneg_left (zGG hz hz1 hb hblm) hDmap
  have hGweighted:=data.A.zHN hz.le hzs hs1 (hmap R)
  have hincweighted:data.A.WB z R Dmap (V-G):=
    fun j=>((hincrement j).zaH (by omega)).mono_const hsmallinc
  have hVweighted:=data.A.zhE hG ((hVs z).sub hG) hz.le hGweighted hincweighted
  have hvadd:G+(V-G)=V:=by abel
  change data.A.WB z R (P R+Dmap) (G+(V-G)) at hVweighted
  rw [hvadd] at hVweighted
  have hVweighted':data.A.WB z R (P 0+P R+Dmap) V:=
    fun j=>(hVweighted j).mono_const (by linarith [hP 0])
  have hshift:=data.A.zym (q:=2) (m:=R) hz hz1
    (show 0≤ Dmap*z/(z^b)^lm by positivity)
    (show data.A.WB z (2+R) (Dmap*z/(z^b)^lm) (V-G) from by
      simpa only [V,Nat.add_comm R 2] using hincrement)
  have hshift':data.A.za1 2 R z (Dmap/z^2) (V-G):=by
    intro j k hk x
    exact (hshift j k hk x).trans (div_le_div_of_nonneg_right hsmallinc (sq_nonneg z))
  have hvmap:=data.A.zxK hG ((hVs z).sub hG)
    (hmap 0) (hmap R) hshift' hs hz.le hzs (hP 0) (hP R)
  change data.A.za1 2 R z (P 0+(z/(z^b))*P R+Dmap/z^2) (G+(V-G)) at hvmap
  rw [hvadd] at hvmap
  have hvmap':data.A.za1 2 R z ((P 0+P R+Dmap)/z^2) V:=by
    intro j k hk x
    exact (hvmap j k hk x).trans (zFY hz hz1 hzs (hP 0) (hP R) hDmap)
  have hnall: ∀ p∈ (S:Set JP.Base) ∩ e.target,
      let H:=SV.Loop.zeC (data.A.zay i V ∘ e.symm) p
      NF.gramDet (H 0) (H 1)≠ 0∧c < ‖RM.zaQ (H 0) (H 1) (H 2)‖ :=by
    intro p hp
    have heq:=data.A.ZbZ i G e hi hχs U hK hKA hzero hone ℓ
      (N+(R+2)+1) z hp.2
    change NF.gramDet _ _≠ 0∧c < ‖_‖
    rw [show SV.Loop.zeC (data.A.zay i V ∘ e.symm) p=
      SV.Loop.zeC
        (zbp (data.A.zay i G ∘ e.symm) U ℓ (N+(R+2)+1) z) p from heq]
    have hh:=hnormal (data.A.zaj i G ∘ e.symm) ((data.A.za3 i hG).comp hi)
      hGQ (z^b) z hz hzs hs1
      ((hprofiles G hG ⟨z^b,hs.le⟩ hs hs1 hmap).2 ((2*(N+(R+2))+2)+2))
      (hnsmall z hz (hzη.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
      U hUs hrep hinit p hp.1
    have heuc:(fun q=>zaE.toEuclidean ((data.A.zaj i G ∘ e.symm) q))=
      data.A.zay i G ∘ e.symm:=by
      funext q
      exact sC.symm_apply_apply _
    rw [heuc] at hh
    exact hh
  have hext: ∀ p ∉ tsupport (data.A.weight i),V=ᶠ[𝓝 p] G:=by
    intro p hp
    exact data.A.ZbV i G e hi hχs U hK hKA hzero ℓ (N+(R+2)+1) z hp
  have hextK: ∀ p ∉ data.A.zev i e K,V=ᶠ[𝓝 p] G:=by
    intro p hp
    exact data.A.ZbW i G e hi hχs U hK hzero ℓ
      (N+(R+2)+1) z hp
  have hlocal: ∀ p∈ tsupport (data.A.weight i),
      Function.Injective (fderiv ℝ (sC ∘ data.A.zab i V)
        (pI (chart (i:M) p)))∧
      c/Dt < ‖RM.zak (sC ∘ data.A.zab i V)
        (pI (chart (i:M) p))‖ :=by
    intro p hp
    have hx:chart (i:M) p∈ (data.A.zan i:Set JP.Base):=⟨p,hp,rfl⟩
    exact htransport V (hVs z) _ hx c hc
      (hnall _ ⟨hTS (hcover hx),e.map_source (hcover hx)⟩)
  have hglobal:=hgeometry G V hG (hVs z) (L*z^u) (by positivity)
    (hgsmall z hz (hzη.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
    (fun j=>(hclose j).zaH (by omega))
    (fun p hp=>⟨(hlocal p hp).1,norm_pos_iff.mp (hcLocal.trans (hlocal p hp).2)⟩) hext
  have hBglobal:=hmargin G V hG (hVs z) hglobal.1 (L*z^u) (by positivity)
    (hBsmall z hz (hzη.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))
    (fun j=>(hclose j).zaH (by omega)) (fun p hp=>(hlocal p hp).2) hext
  have hFzero:data.A.WB 1 0 V₀ F:=by
    intro j k hk x hx
    have hk0:k=0:=by omega
    subst k
    simpa only [one_pow,one_mul,iteratedFDerivWithin_univ] using hF₀ j 0 (by omega) x
  have hslow0:data.A.WB 1 0 (1/2) (G-F):=fun j=>
    ((hclose j).zaH (Nat.zero_le _)).mono_const (hslowzero z hz hzs0).le
  have hinc0:data.A.WB 1 0 (1/2) (V-G):=by
    intro j k hk x hx
    have hk0:k=0:=by omega
    subst k
    have hh:=hincrement j 0 (by omega) x hx
    simp only [pow_zero,one_mul] at hh ⊢
    exact hh.trans (hinczero z hz hzv0).le
  have hsum0:=data.A.zhE hF (hG.sub hF) zero_le_one hFzero hslow0
  have hsum1:=data.A.zhE (hF.add (hG.sub hF)) ((hVs z).sub hG)
    zero_le_one hsum0 hinc0
  have hVzero:data.A.WB 1 0 (V₀+1) V:=by
    change data.A.WB 1 0 (V₀+1/2+1/2) (F+(G-F)+(V-G)) at hsum1
    have hsumid:F+(G-F)+(V-G)=V:=by abel
    rw [hsumid] at hsum1
    convert hsum1 using 1; ring
  refine ⟨G,V,hG,hVs z,hclose,hmap,hVweighted',hVzero,hvmap',?_,hglobal.1,hglobal.2,hBglobal,hnall,hext,hextK,?_⟩
  · intro j
    apply ((hfinal j).zaH (by omega)).mono_const
    have hlead:C*z^(N+(R+2))/z^(R+2)=C*z^N:=by
      rw [pow_add,← mul_assoc,mul_div_cancel_right₀ _ (pow_ne_zero _ hz.ne')]
    rw [add_div,hlead]
    have htail:=mul_le_mul_of_nonneg_left
      (zFZ (N:=N) (R:=R+2) hz hz1 hb hblm) hD
    have heq:D*z^(N+(R+2)+1)/(z^b)^lm/z^(R+2)=D*(z^(N+(R+2)+1)/(z^b)^lm/z^(R+2)):=by ring
    rw [heq]
    calc
      C*z^N+D*(z^(N+(R+2)+1)/(z^b)^lm/z^(R+2))≤ C*z^N+D*z^N:=add_le_add le_rfl htail
      _=(C+D)*z^N:=by ring
  · refine ⟨hG,fun p hp=>hQ'O (hGQ hp),?_⟩
    intro p hp
    change ‖SV.Loop.zdO
      (data.A.zay i V ∘ e.symm) z p - _‖ ≤ _
    rw [show SV.Loop.zdO
        (data.A.zay i V ∘ e.symm) z p=
        SV.Loop.zdO
          (zbp (data.A.zay i G ∘ e.symm) U ℓ (N+(R+2)+1) z) z p from
      data.A.ZbY i G e hi hχs U hK hKA hzero hone ℓ
        (N+(R+2)+1) z hp.2]
    have hh:=hprofile (data.A.zaj i G ∘ e.symm)
      ((data.A.za3 i hG).comp hi) hGQ (z^b) z hz hzs hs1
      ((hprofiles G hG ⟨z^b,hs.le⟩ hs hs1 hmap).2 ((2*(N+(R+2))+2)+2))
      U hUs hrep hinit p hp.1
    have heuc:(fun q=>zaE.toEuclidean ((data.A.zaj i G ∘ e.symm) q))=
        data.A.zay i G ∘ e.symm:=by
      funext q
      exact sC.symm_apply_apply _
    rw [heuc] at hh
    exact hh
end zaI
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation RM zgC zaR
local instance XAD:NormedAddCommGroup TF:=inferInstance
local instance XAE:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XAB: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XAC: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XAF (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XAG (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
public def zvD (A:SmoothingAtlas M) (F:M→ Space) (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (hi:ContDiff ℝ ∞ e.symm)
    {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
    (S:TopologicalSpace.Opens JP.Base) (ℓ:JP.Base→L[ℝ] ℝ)
    (K:Set JP.Base) (ε z:ℝ) (V:M→ Space):Prop:=
  ∃ G:M→ Space,∃ hG:ContMDiff pM sM ∞ G,
    ∃ hGO:MapsTo (lowJet (A.zaj i G ∘ e.symm)) S O,
    A.WB 1 3 ε (G-F)∧
    (∀ p∈ (S:Set JP.Base) ∩ e.target,
      let geom:=l.geometry (A.zaj i G ∘ e.symm) ((A.za3 i hG).comp hi) hGO
      let t:Period:=((ℓ p/z:ℝ):Period)
      ‖SV.Loop.zdO (A.zay i V ∘ e.symm) z p-
        ![geom.longitudinal.val p t,geom.Y p,geom.C p,
          (geom.longitudinal.slow (cvV 1)).val p t,geom.V.angle.val p t]‖ ≤ ε)∧
    (∀ p ∉ tsupport (A.weight i),V=ᶠ[𝓝 p] G)∧
    ∀ p ∉ A.zev i e K,V=ᶠ[𝓝 p] G
end SmoothingAtlas
namespace zaI
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZLX (data:zaI g F)
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (i:data.A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    (hcover:(data.A.zan i:Set JP.Base) ⊆ e.source)
    {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
    {a:JP.Base→ ℝ} (ha:ContDiff ℝ ∞ a) (hamp:l.zdG a)
    (S:TopologicalSpace.Opens JP.Base)
    (hSc:IsCompact (closure (S:Set JP.Base))) (hTS:MapsTo e e.source S)
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (hFQ:MapsTo (lowJet (data.A.zaj i F ∘ e.symm)) S Q)
    (K:Set JP.Base) (hK:IsCompact K) (hKS:K ⊆ S)
    (hKA:e.symm '' K ⊆ (data.A.zan i:Set JP.Base))
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (hv: ∀ J∈ O,zdJ J ∉ K→ ∀ t,l.velocity (J,t)=SV.normal J)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0)
    (h:SmoothMetric M)
    (htarget:h.inner=g.inner + data.A.zaL data.A.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![a q^2,0,0]) y))):
    ∃ V₀ R₁ c₁ c₂:ℝ,0≤ V₀∧0 < R₁∧0 < c₁∧0 < c₂∧ ∀ ε:ℝ,0 < ε→
      data.A.ztn h R₁ c₁ c₂ V₀
        (data.A.zvD F i e hi l S ℓ K ε):=by
  obtain ⟨ρ,R₁,c₁,hρ,hR₁,hc₁,hjet⟩:=data.A.Zaj h
  obtain ⟨c,c₂,V₀,hc,hc₂,hV₀,hfamilies⟩:=data.ZLY
    hF hmetric i e he hi hχ hχc hχs hcover l ha hamp S hSc hTS
    hQ hQO hFQ K hK hKS hKA hone hv ℓ hℓx hℓy
  refine ⟨V₀,R₁,c₁,c₂,hV₀,hR₁,hc₁,hc₂,?_⟩
  intro ε hε N
  obtain ⟨lp,b,u,η,L,C,Cv,Dp,P,hb,_,hu,hη,hη1,hL,hC,hCv,_,hblp,hP,hfamily⟩:=
    hfamilies 442 (N+1)
  obtain ⟨η₀,hη₀,_,hsmall⟩:=zbr.zdK C (N+1) ρ
    (by positivity) hρ
  obtain ⟨ηs,hηs,_,hslow⟩:=zbr.zdK L u ε hu hε
  obtain ⟨ηp,hηp,_,hprofile⟩:=zqG hb hblp hε Dp
  refine ⟨min η (min η₀ (min ηs ηp)),C,Cv,
    lt_min hη (lt_min hη₀ (lt_min hηs hηp)),hC,hCv,?_⟩
  intro z hz hzη
  have hzbase:=hzη.trans_le (min_le_left _ _)
  have hzother:=hzη.trans_le (min_le_right _ _)
  have hzmetric:=hzother.trans_le (min_le_left _ _)
  have hzprofiles:=hzother.trans_le (min_le_right _ _)
  have hzslow:=hzprofiles.trans_le (min_le_left _ _)
  have hzprofile:=hzprofiles.trans_le (min_le_right _ _)
  obtain ⟨G,V,hG,hV,hclose,hmap,hweighted,hzeroV,hshift,herror,hI,hB,hBmargin,hN,hext,hextK,hGs,hGO,hprof⟩:=
    hfamily z hz hzbase
  have herr:data.A.TW 1 440 (C*z^(N+1)) (zaA V-h.inner):=by
    rw [htarget]
    exact fun j=>(herror j).zaH (by omega)
  have hexp:(N:ℝ)+1=((N+1:ℕ):ℝ):=by norm_num
  have hjet':=hjet V hV (C*z^(N+1)) (by positivity)
    (by simpa only [hexp,Real.rpow_natCast] using hsmall z hz hzmetric)
    (fun j=>(herr j).zaH (by omega))
  refine ⟨V,hV,?_,hzeroV,hweighted,(fun j k hk x=>hshift j k (by omega) x),herr,?_⟩
  · refine ⟨G,hGs,hGO,?_,?_,hext,hextK⟩
    · exact fun j=>(hclose j).mono_const (hslow z hz hzslow).le
    · intro p hp
      exact (hprof p hp).trans (hprofile z hz hzprofile).le
  · intro j x hx
    exact ⟨(hjet' j x hx).1,(hjet' j x hx).2,(hBmargin j x hx).le⟩
end zaI
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation RM
local instance Xik:NormedAddCommGroup TF:=inferInstance
local instance Xil:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xii: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xij: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xim (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xin (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZvU [T2Space M] (data:zaI g F)
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (i:data.A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    (hcover:(data.A.zan i:Set JP.Base) ⊆ e.source)
    {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
    {a:JP.Base→ ℝ} (ha:ContDiff ℝ ∞ a) (hamp:l.zdG a)
    (S:TopologicalSpace.Opens JP.Base)
    (hSc:IsCompact (closure (S:Set JP.Base))) (hTS:MapsTo e e.source S)
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (hFQ:MapsTo (lowJet (data.A.zaj i F ∘ e.symm)) S Q)
    (K:Set JP.Base) (hK:IsCompact K) (hKS:K ⊆ S)
    (hKA:e.symm '' K ⊆ (data.A.zan i:Set JP.Base))
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (hv: ∀ J∈ O,zdJ J ∉ K→ ∀ t,l.velocity (J,t)=SV.normal J)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0)
    (h:SmoothMetric M)
    (htarget:h.inner=g.inner + data.A.zaL data.A.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![a q^2,0,0]) y))):
    ∀ ε:ℝ,0 < ε→ ∀ ζ:ℝ,0 < ζ→
    ∃ z:ℝ,0 < z∧z < ζ∧z≤ 1∧ ∃ V G:M→ Space,
      ContMDiff pM sM ∞ V∧
      data.A.zvD F i e hi l S ℓ K ε z V∧
      IsSmoothIsometricImmersion M h G∧Nonempty (zaI h G)∧
      data.A.WB 1 2 (z^8) (G-V):=by
  obtain ⟨V₀,R,c,b,hV₀,hR,hc,hb,hfamily⟩:=data.ZLX
    hF hmetric i e he hi hχ hχc hχs hcover l ha hamp S hSc hTS
    hQ hQO hFQ K hK hKS hKA hone hv ℓ hℓx hℓy h htarget
  intro ε hε ζ hζ
  exact data.A.zWm h data.outer_locally_one R c b V₀ hc hb hV₀
    (data.A.zvD F i e hi l S ℓ K ε) (hfamily ε hε) ζ hζ
end zaI
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation RM zaR
local instance ZYM:NormedAddCommGroup TF:=inferInstance
local instance ZYN:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance ZYK: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance ZYL: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance ZYO (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance ZYP (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZvS [T2Space M] (data:zaI g F)
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (i:data.A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    (hcover:(data.A.zan i:Set JP.Base) ⊆ e.source)
    {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
    {a:JP.Base→ ℝ} (ha:ContDiff ℝ ∞ a) (hamp:l.zdG a)
    (S:TopologicalSpace.Opens JP.Base)
    (hSc:IsCompact (closure (S:Set JP.Base))) (hTS:MapsTo e e.source S)
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (hFQ:MapsTo (lowJet (data.A.zaj i F ∘ e.symm)) S Q)
    (K:Set JP.Base) (hK:IsCompact K) (hKS:K ⊆ S)
    (hKA:e.symm '' K ⊆ (data.A.zan i:Set JP.Base))
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (hv: ∀ J∈ O,zdJ J ∉ K→ ∀ t,l.velocity (J,t)=SV.normal J)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0)
    (h:SmoothMetric M)
    (htarget:h.inner=g.inner + data.A.zaL data.A.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![a q^2,0,0]) y))):
    ∀ ε:ℝ,0 < ε→ ∀ ζ:ℝ,0 < ζ→
    ∃ z:ℝ,0 < z∧z < ζ∧z≤ 1∧ ∃ W:M→ Space,
      IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W)∧
      ∃ G:M→ Space,∃ hG:ContMDiff pM sM ∞ G,
      ∃ hGO:MapsTo (lowJet (data.A.zaj i G ∘ e.symm)) S O,
      data.A.WB 1 3 ε (G-F)∧
      (∀ p∈ (S:Set JP.Base) ∩ e.target,
        let geom:=l.geometry (data.A.zaj i G ∘ e.symm) ((data.A.za3 i hG).comp hi) hGO
        let t:Period:=((ℓ p/z:ℝ):Period)
        ‖SV.Loop.zdO (data.A.zay i W ∘ e.symm) z p-
          ![geom.longitudinal.val p t,geom.Y p,geom.C p,
            (geom.longitudinal.slow (cvV 1)).val p t,geom.V.angle.val p t]‖ ≤ ε)∧
      ∃ V:M→ Space,ContMDiff pM sM ∞ V∧
        data.A.WB 1 2 (z^8) (W-V)∧
        (∀ p ∉ tsupport (data.A.weight i),V=ᶠ[𝓝 p] G)∧
        ∀ p ∉ data.A.zev i e K,V=ᶠ[𝓝 p] G:=by
  have hall:=data.ZvU hF hmetric i e he hi hχ hχc hχs hcover
    l ha hamp S hSc hTS hQ hQO hFQ K hK hKS hKA hone hv ℓ hℓx hℓy h htarget
  obtain ⟨D,hD,hprofile⟩:=data.A.zNp i hi S.isOpen hSc
  intro ε hε ζ hζ
  obtain ⟨η,hη,_,hsmall⟩:=zbr.zdK D 8 (ε/2)
    (by norm_num) (half_pos hε)
  obtain ⟨z,hz,hzcap,hz1,V,W,hV,hnear,hW,hgeometry,hclose⟩:=
    hall (ε/2) (half_pos hε) (min η ζ) (lt_min hη hζ)
  obtain ⟨G,hG,hGO,hslow,hprof,hext,hextK⟩:=hnear
  have hzη:=hzcap.trans_le (min_le_left _ _)
  have hzζ:=hzcap.trans_le (min_le_right _ _)
  have herror:D*z^8 < ε/2:=by
    simpa only [Real.rpow_ofNat] using hsmall z hz hzη
  have hcorrection:=hprofile V W hV hW.1 (z^8) z (pow_nonneg hz.le _) hz.le hz1 hclose
  refine ⟨z,hz,hzζ,hz1,W,hW,hgeometry,G,hG,hGO,?_,?_,V,hV,hclose,hext,hextK⟩
  · exact fun j=>(hslow j).mono_const (by linarith)
  · intro p hp
    dsimp only
    have htriangle:=dist_triangle
      (SV.Loop.zdO (data.A.zay i W ∘ e.symm) z p)
      (SV.Loop.zdO (data.A.zay i V ∘ e.symm) z p)
      (![((l.geometry (data.A.zaj i G ∘ e.symm) ((data.A.za3 i hG).comp hi) hGO).longitudinal.val p
          ((ℓ p/z:ℝ):Period)),
        (l.geometry (data.A.zaj i G ∘ e.symm) ((data.A.za3 i hG).comp hi) hGO).Y p,
        (l.geometry (data.A.zaj i G ∘ e.symm) ((data.A.za3 i hG).comp hi) hGO).C p,
        ((l.geometry (data.A.zaj i G ∘ e.symm) ((data.A.za3 i hG).comp hi) hGO).longitudinal.slow
          (cvV 1)).val p ((ℓ p/z:ℝ):Period),
        (l.geometry (data.A.zaj i G ∘ e.symm) ((data.A.za3 i hG).comp hi) hGO).V.angle.val p
          ((ℓ p/z:ℝ):Period)])
    simp only [dist_eq_norm] at htriangle
    exact htriangle.trans ((add_le_add (hcorrection p hp.1) (hprof p hp)).trans (by linarith))
end zaI
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation RM zaR
local instance Xie:NormedAddCommGroup TF:=inferInstance
local instance Xif:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xic: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xid: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xig (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xih (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZvT [T2Space M] (data:zaI g F)
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (i:data.A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    (hcover:(data.A.zan i:Set JP.Base) ⊆ e.source)
    {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
    {a:JP.Base→ ℝ} (ha:ContDiff ℝ ∞ a) (hamp:l.zdG a)
    (S:TopologicalSpace.Opens JP.Base)
    (hSc:IsCompact (closure (S:Set JP.Base))) (hTS:MapsTo e e.source S)
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (hFQ:MapsTo (lowJet (data.A.zaj i F ∘ e.symm)) S Q)
    (K:Set JP.Base) (hK:IsCompact K) (hKS:K ⊆ S)
    (hKA:e.symm '' K ⊆ (data.A.zan i:Set JP.Base))
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (hv: ∀ J∈ O,zdJ J ∉ K→ ∀ t,l.velocity (J,t)=SV.normal J)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0)
    (h:SmoothMetric M)
    (htarget:h.inner=g.inner + data.A.zaL data.A.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![a q^2,0,0]) y)))
    {C:Set JP.Base} (hC:IsCompact C)
    (hCS:C ⊆ (S:Set JP.Base) ∩ e.target):
    ∀ ε:ℝ,0 < ε→ ∀ ζ:ℝ,0 < ζ→
    ∃ z:ℝ,0 < z∧z < ζ∧z≤ 1∧ ∃ W:M→ Space,
      IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W)∧
      (∀ p∈ C,
        ‖SV.Loop.zdO (data.A.zay i W ∘ e.symm) z p-
          l.zfv (data.A.zaj i F ∘ e.symm) ((data.A.za3 i hF).comp hi)
            (fun _ hp=>hQO (hFQ hp)) p ((ℓ p/z:ℝ):Period)‖ < ε)∧
      ∃ G:M→ Space,∃ _hG:ContMDiff pM sM ∞ G,
        data.A.WB 1 3 ε (G-F)∧
        ∃ V:M→ Space,ContMDiff pM sM ∞ V∧
          data.A.WB 1 2 (z^8) (W-V)∧
          (∀ p ∉ tsupport (data.A.weight i),V=ᶠ[𝓝 p] G)∧
        ∀ p ∉ data.A.zev i e K,V=ᶠ[𝓝 p] G:=by
  have hall:=data.ZvS hF hmetric i e he hi hχ hχc hχs hcover
    l ha hamp S hSc hTS hQ hQO hFQ K hK hKS hKA hone hv ℓ hℓx hℓy h htarget
  intro ε hε ζ hζ
  obtain ⟨ρ,hρ,hstable⟩:=data.A.Zcu i hF hi l hSc
    (fun _ hp=>hQO (hFQ hp)) hC (fun _ hp=>(hCS hp).1) (ε/2) (half_pos hε)
  obtain ⟨z,hz,hzζ,hz1,W,hW,hgeometry,G,hG,hGO,hslow,hprofile,V,hV,hcorrection,hexterior⟩:=
    hall (min (ε/2) ρ) (lt_min (half_pos hε) hρ) ζ hζ
  have hslowρ:data.A.WB 1 3 ρ (G-F):=
    fun j=>(hslow j).mono_const (min_le_right _ _)
  refine ⟨z,hz,hzζ,hz1,W,hW,hgeometry,?_,G,hG,?_,V,hV,hcorrection,hexterior⟩
  · intro p hp
    have hfirst:
        ‖SV.Loop.zdO (data.A.zay i W ∘ e.symm) z p-
          l.zfv (data.A.zaj i G ∘ e.symm) ((data.A.za3 i hG).comp hi)
            hGO p ((ℓ p/z:ℝ):Period)‖ ≤ ε/2:=
      (hprofile p (hCS hp)).trans (min_le_left _ _)
    have hsecond:=hstable G hG hGO hslowρ p hp ((ℓ p/z:ℝ):Period)
    have htriangle:=dist_triangle
      (SV.Loop.zdO (data.A.zay i W ∘ e.symm) z p)
      (l.zfv (data.A.zaj i G ∘ e.symm) ((data.A.za3 i hG).comp hi)
        hGO p ((ℓ p/z:ℝ):Period))
      (l.zfv (data.A.zaj i F ∘ e.symm) ((data.A.za3 i hF).comp hi)
        (fun _ hp=>hQO (hFQ hp)) p ((ℓ p/z:ℝ):Period))
    simp only [dist_eq_norm] at htriangle
    linarith
  · exact fun j=>(hslow j).mono_const ((min_le_left _ _).trans (by linarith))
end zaI
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation RM zaR za2
local instance Xh8:NormedAddCommGroup TF:=inferInstance
local instance Xh9:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xh6: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xh7: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xia (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xib (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZvR [T2Space M] (data:zaI g F)
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (i:data.A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    (hcover:(data.A.zan i:Set JP.Base) ⊆ e.source)
    {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
    {a:JP.Base→ ℝ} (ha:ContDiff ℝ ∞ a) (hamp:l.zdG a)
    (S:TopologicalSpace.Opens JP.Base)
    (hSc:IsCompact (closure (S:Set JP.Base))) (hTS:MapsTo e e.source S)
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (hFQ:MapsTo (lowJet (data.A.zaj i F ∘ e.symm)) S Q)
    (K:Set JP.Base) (hK:IsCompact K) (hKS:K ⊆ S)
    (hKA:e.symm '' K ⊆ (data.A.zan i:Set JP.Base))
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (hv: ∀ J∈ O,zdJ J ∉ K→ ∀ t,l.velocity (J,t)=SV.normal J)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0)
    (h:SmoothMetric M)
    (htarget:h.inner=g.inner + data.A.zaL data.A.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![a q^2,0,0]) y)))
    {C:Set JP.Base} (hC:IsCompact C)
    (hCS:C ⊆ (S:Set JP.Base) ∩ e.target):
    ∀ ε:ℝ,0 < ε→ ∀ ζ:ℝ,0 < ζ→
    ∃ z:ℝ,0 < z∧z < ζ∧z≤ 1∧ ∃ W:M→ Space,
      IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W)∧
      (∀ p∈ C,
        ‖zaO (data.A.zao i e.symm W) z (zbh.zac p)-
          zc0 (l.zfv (data.A.zaj i F ∘ e.symm)
            ((data.A.za3 i hF).comp hi)
            (fun _ hp=>hQO (hFQ hp)) p ((ℓ p/z:ℝ):Period))‖ < ε)∧
      ∃ G:M→ Space,∃ _hG:ContMDiff pM sM ∞ G,
        data.A.WB 1 3 ε (G-F)∧
        ∃ V:M→ Space,ContMDiff pM sM ∞ V∧
          data.A.WB 1 2 (z^8) (W-V)∧
          (∀ p ∉ tsupport (data.A.weight i),V=ᶠ[𝓝 p] G)∧
        ∀ p ∉ data.A.zev i e K,V=ᶠ[𝓝 p] G:=by
  have hall:=data.ZvT hF hmetric i e he hi hχ hχc hχs hcover
    l ha hamp S hSc hTS hQ hQO hFQ K hK hKS hKA hone hv ℓ hℓx hℓy h htarget hC hCS
  intro ε hε ζ hζ
  let δ:=ε/(‖zc0‖+1)
  have hδ:0 < δ:=div_pos hε (by positivity)
  obtain ⟨z,hz,hzζ,hz1,W,hW,hgeometry,hprofiles,G,hG,hslow,V,hV,hcorrection,hext⟩:=
    hall δ hδ ζ hζ
  refine ⟨z,hz,hzζ,hz1,W,hW,hgeometry,?_,G,hG,?_,V,hV,hcorrection,hext⟩
  · intro p hp
    exact data.A.Zcd i hi hW.1 z p _ hε (hprofiles p hp)
  · exact fun j=>(hslow j).mono_const (div_le_self hε.le (by linarith [norm_nonneg zc0]))
end zaI
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Topology Manifold
namespace SR.FS
open RM zbh za2 SV VF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma zFv (i:A.centers) (T:JP.Base→ JP.Base)
    (F:M→ Space):A.zao i T F ∘ zac=A.zaj i F ∘ T:=by
  funext p
  simp only [Function.comp_apply,zao,zac.symm_apply_apply]
private lemma zXR {O:TopologicalSpace.Opens JP.LowJet}
    (l:Loop O) {S:TopologicalSpace.Opens JP.Base}
    {G H:JP.Base→ JP.Space} (he:G=H)
    (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    (hGO:MapsTo (JP.lowJet G) S O) (hHO:MapsTo (JP.lowJet H) S O)
    (p:JP.Base) (t:zaR.Period):
    l.zfv G hG hGO p t=l.zfv H hH hHO p t:=by
  subst H
  rfl
lemma zFz (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    {T:JP.Base→ JP.Base} (hT:ContDiff ℝ ∞ T)
    {a:SM.Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    {Z:TopologicalSpace.Opens zbo} {O:TopologicalSpace.Opens JP.LowJet}
    (hOZ:(O:Set JP.LowJet) ⊆ zg1 Z) (l:Loop O)
    (hamp:l.zdG (a ∘ zac))
    {e₁ e₂:zbo→ NF.Vec}
    (h₁:ContDiffOn ℝ ∞ e₁ Z) (h₂:ContDiffOn ℝ ∞ e₂ Z)
    {α:zbo × ℝ→ ℝ} (hα:ContDiffOn ℝ ∞ α (Z ×ˢ univ))
    (hvel: ∀ J∈ O,∀ t,l.velocity (J,t)=
      zcY (normal J) (a (decode J).1) •
        VF.direction (e₁ (decode J)) (e₂ (decode J)) (α (decode J,t)))
    {S:TopologicalSpace.Opens JP.Base}
    (hGO:MapsTo (JP.lowJet (A.zaj i F ∘ T)) S O)
    {p:JP.Base} (hp:p∈ S) (t:ℝ):
    zc0 (l.zfv (A.zaj i F ∘ T)
        ((A.za3 i hF).comp hT) hGO p (t:zaR.Period))=
      zfr (A.zao i T F) a e₁ e₂ α (zac p,t):=by
  have hcomp:=A.zFv i T F
  have hGO':MapsTo (JP.lowJet (A.zao i T F ∘ zac)) S O:=by
    simpa only [hcomp] using hGO
  have he:=l.zQW (A.zfM i hT hF)
    ha hOZ hamp h₁ h₂ hα hvel hGO' hp t
  have heq:=zXR l hcomp
    ((A.zfM i hT hF).comp zac.contDiff)
    ((A.za3 i hF).comp hT) hGO' hGO p (t:zaR.Period)
  exact (congrArg zc0 heq).symm.trans he
lemma Zco (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    {T:JP.Base→ JP.Base} (hT:ContDiff ℝ ∞ T)
    {a:SM.Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    {Z:TopologicalSpace.Opens zbo} {O:TopologicalSpace.Opens JP.LowJet}
    (hOZ:(O:Set JP.LowJet) ⊆ zg1 Z) (l:Loop O)
    (hamp:l.zdG (a ∘ zac))
    {e₁ e₂:zbo→ NF.Vec}
    (h₁:ContDiffOn ℝ ∞ e₁ Z) (h₂:ContDiffOn ℝ ∞ e₂ Z)
    {α:zbo × ℝ→ ℝ} (hα:ContDiffOn ℝ ∞ α (Z ×ˢ univ))
    (hvel: ∀ J∈ O,∀ t,l.velocity (J,t)=
      zcY (normal J) (a (decode J).1) •
        VF.direction (e₁ (decode J)) (e₂ (decode J)) (α (decode J,t)))
    {S:TopologicalSpace.Opens JP.Base}
    (hGO:MapsTo (JP.lowJet (A.zaj i F ∘ T)) S O)
    {p:JP.Base} (hp:p∈ S) (t:zaR.Period):
    ∃ s:ℝ,s∈ Icc (0:ℝ) 1∧
      zc0 (l.zfv (A.zaj i F ∘ T)
        ((A.za3 i hF).comp hT) hGO p t)=
      zfr (A.zao i T F) a e₁ e₂ α (zac p,s):=by
  have hcomp:=A.zFv i T F
  have hGO':MapsTo (JP.lowJet (A.zao i T F ∘ zac)) S O:=by
    simpa only [hcomp] using hGO
  obtain ⟨s,hs,he⟩:=l.ZjH (A.zfM i hT hF)
    ha hOZ hamp h₁ h₂ hα hvel hGO' hp t
  have heq:=zXR l hcomp
    ((A.zfM i hT hF).comp zac.contDiff)
    ((A.za3 i hF).comp hT) hGO' hGO p t
  exact ⟨s,hs,(congrArg zc0 heq).symm.trans he⟩
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation RM zaR za2
local instance XhK:NormedAddCommGroup TF:=inferInstance
local instance XhL:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XhI: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XhJ: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XhM (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XhN (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
open zbh SV VF
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZvM [T2Space M] (data:zaI g F)
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (i:data.A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    (hcover:(data.A.zan i:Set JP.Base) ⊆ e.source)
    {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
    {a:SM.Base→ ℝ} (ha:ContDiff ℝ ∞ a) (hamp:l.zdG (a ∘ zac))
    {Z:TopologicalSpace.Opens zbo} (hOZ:(O:Set LowJet) ⊆ zg1 Z)
    {e₁ e₂:zbo→ NF.Vec}
    (h₁:ContDiffOn ℝ ∞ e₁ Z) (h₂:ContDiffOn ℝ ∞ e₂ Z)
    {α:zbo × ℝ→ ℝ} (hα:ContDiffOn ℝ ∞ α (Z ×ˢ univ))
    (hvel: ∀ J∈ O,∀ t,l.velocity (J,t)=
      zcY (normal J) (a (decode J).1) •
        VF.direction (e₁ (decode J)) (e₂ (decode J)) (α (decode J,t)))
    (S:TopologicalSpace.Opens JP.Base)
    (hSc:IsCompact (closure (S:Set JP.Base))) (hTS:MapsTo e e.source S)
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (hFQ:MapsTo (lowJet (data.A.zaj i F ∘ e.symm)) S Q)
    (K:Set JP.Base) (hK:IsCompact K) (hKS:K ⊆ S)
    (hKA:e.symm '' K ⊆ (data.A.zan i:Set JP.Base))
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (hv: ∀ J∈ O,zdJ J ∉ K→ ∀ t,l.velocity (J,t)=SV.normal J)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0)
    (h:SmoothMetric M)
    (htarget:h.inner=g.inner + data.A.zaL data.A.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![(a (zac q))^2,0,0]) y)))
    {C:Set JP.Base} (hC:IsCompact C)
    (hCS:C ⊆ (S:Set JP.Base) ∩ e.target):
    ∀ ε:ℝ,0 < ε→ ∀ ζ:ℝ,0 < ζ→
    ∃ z:ℝ,0 < z∧z < ζ∧z≤ 1∧ ∃ W:M→ Space,
      IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W)∧
      (∀ p∈ C,∃ t:ℝ,t∈ Icc (0:ℝ) 1∧
        ‖zaO (data.A.zao i e.symm W) z (zac p)-
          zfr (data.A.zao i e.symm F) a e₁ e₂ α (zac p,t)‖ < ε)∧
      ∃ G:M→ Space,∃ _hG:ContMDiff pM sM ∞ G,
        data.A.WB 1 3 ε (G-F)∧
        ∃ V:M→ Space,ContMDiff pM sM ∞ V∧
          data.A.WB 1 2 (z^8) (W-V)∧
          (∀ p ∉ tsupport (data.A.weight i),V=ᶠ[𝓝 p] G)∧
        ∀ p ∉ data.A.zev i e K,V=ᶠ[𝓝 p] G:=by
  intro ε hε ζ hζ
  obtain ⟨z,hz,hzζ,hz1,W,hW,hgeometry,hprofiles,G,hG,hslow,V,hV,hcorrection,hext⟩:=
    data.ZvR hF hmetric i e he hi hχ hχc hχs hcover
      l (ha.comp zac.contDiff) hamp S hSc hTS hQ hQO hFQ K hK hKS hKA hone hv ℓ hℓx hℓy
      h htarget hC hCS ε hε ζ hζ
  refine ⟨z,hz,hzζ,hz1,W,hW,hgeometry,?_,G,hG,hslow,V,hV,hcorrection,hext⟩
  intro p hp
  obtain ⟨t,ht,heq⟩:=data.A.Zco i hF hi ha hOZ l hamp h₁ h₂ hα hvel
    (fun _ hp=>hQO (hFQ hp)) (hCS hp).1 ((ℓ p/z:ℝ):Period)
  refine ⟨t,ht,?_⟩
  rw [← heq]
  exact hprofiles p hp
end zaI
end SR.FS
end
section
open Set
open scoped ContDiff Topology
namespace SR.SV.Loop
open JP za2
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
lemma ZzJ {S:TopologicalSpace.Opens JP.Base}
    {G:JP.Base→ JP.Space} (hG:ContDiff ℝ ∞ G)
    (hGO:MapsTo (lowJet G) S O):
    ContinuousOn (fun z:JP.Base × ℝ=>zc0
      (l.zfv G hG hGO z.1 (z.2:zaR.Period))) (S ×ˢ univ):=by
  have hd:ContDiff ℝ ∞ (zgM G 1):=by
    convert ((zep hG).fderiv_right (m:= ∞) (by simp)).clm_apply
      (contDiff_const (c:=cvV 1)) using 1
    funext p
    exact (zuo hG 1 p).symm
  let f:JP.Base × ℝ→ zmt:=
    fun z=>((lowJet G z.1,z.2),zgM G 1 z.1)
  have hf:Continuous f:=
    (((zep hG).continuous.comp continuous_fst).prodMk continuous_snd).prodMk
      (hd.continuous.comp continuous_fst)
  have hmaps:MapsTo f (S ×ˢ univ) ((O ×ˢ univ) ×ˢ univ):=
    fun z hz=>⟨⟨hGO hz.1,mem_univ _⟩,mem_univ _⟩
  have hh:=zc0.continuous.comp_continuousOn
    (l.zZq.continuousOn.comp hf.continuousOn hmaps)
  apply hh.congr
  intro z hz
  exact congrArg zc0 (l.zEM hG hGO hz.1 z.2).symm
lemma ZpE {X:Type*} [TopologicalSpace X]
    {K:Set X} (hK:IsCompact K) {J:X→ zbI}
    (hJ:ContinuousOn J K) (hreg: ∀ x∈ K,J x∈ zcG):
    ∃ δ:ℝ,0 < δ∧ ∀ x∈ K,∀ H:zbI,‖H-J x‖ < δ→
      H∈ zcG:=by
  have hc:IsCompact (J '' K):=hK.image_of_continuousOn hJ
  have hr:J '' K ⊆ zcG:=by
    rintro _ ⟨x,hx,rfl⟩
    exact hreg x hx
  obtain ⟨δ,hδ,hnear⟩:=zvY hc hr 1 zero_lt_one
  exact ⟨δ,hδ,fun x hx H herr=>(hnear _ (mem_image_of_mem J hx) H herr).1⟩
lemma zSQ {S:TopologicalSpace.Opens JP.Base}
    {G:JP.Base→ JP.Space} (hG:ContDiff ℝ ∞ G)
    (hGO:MapsTo (lowJet G) S O) {C:Set JP.Base}
    (hC:IsCompact C) (hCS:C ⊆ S)
    (hreg: ∀ p∈ C,∀ t∈ Icc (0:ℝ) 1,
      zc0 (l.zfv G hG hGO p (t:zaR.Period))∈
        zcG):
    ∃ δ:ℝ,0 < δ∧ ∀ p∈ C,∀ t∈ Icc (0:ℝ) 1,∀ H:zbI,
      ‖H-zc0 (l.zfv G hG hGO p (t:zaR.Period))‖ < δ→
      H∈ zcG:=by
  let f:JP.Base × ℝ→ zbI:=fun z=>
    zc0 (l.zfv G hG hGO z.1 (z.2:zaR.Period))
  have hf:ContinuousOn f (C ×ˢ Icc (0:ℝ) 1):=
    (l.ZzJ hG hGO).mono (fun z hz=>⟨hCS hz.1,mem_univ _⟩)
  obtain ⟨δ,hδ,hnear⟩:=ZpE (hC.prod isCompact_Icc) hf
    (fun z hz=>hreg z.1 hz.1 z.2 hz.2)
  exact ⟨δ,hδ,fun p hp t ht H herr=>hnear (p,t) ⟨hp,ht⟩ H herr⟩
end SR.SV.Loop
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation RM zaR za2
local instance XhE:NormedAddCommGroup TF:=inferInstance
local instance XhF:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XhC: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XhD: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XhG (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XhH (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
open zbh SV VF
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZvL [T2Space M] (data:zaI g F)
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (i:data.A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    (hcover:(data.A.zan i:Set JP.Base) ⊆ e.source)
    {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
    {a:SM.Base→ ℝ} (ha:ContDiff ℝ ∞ a) (hamp:l.zdG (a ∘ zac))
    {Z:TopologicalSpace.Opens zbo} (hOZ:(O:Set LowJet) ⊆ zg1 Z)
    {e₁ e₂:zbo→ NF.Vec}
    (h₁:ContDiffOn ℝ ∞ e₁ Z) (h₂:ContDiffOn ℝ ∞ e₂ Z)
    {α:zbo × ℝ→ ℝ} (hα:ContDiffOn ℝ ∞ α (Z ×ˢ univ))
    (hvel: ∀ J∈ O,∀ t,l.velocity (J,t)=
      zcY (normal J) (a (decode J).1) •
        VF.direction (e₁ (decode J)) (e₂ (decode J)) (α (decode J,t)))
    (S:TopologicalSpace.Opens JP.Base)
    (hSc:IsCompact (closure (S:Set JP.Base))) (hTS:MapsTo e e.source S)
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (hFQ:MapsTo (lowJet (data.A.zaj i F ∘ e.symm)) S Q)
    (K:Set JP.Base) (hK:IsCompact K) (hKS:K ⊆ S)
    (hKA:e.symm '' K ⊆ (data.A.zan i:Set JP.Base))
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (hv: ∀ J∈ O,zdJ J ∉ K→ ∀ t,l.velocity (J,t)=SV.normal J)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0)
    (h:SmoothMetric M)
    (htarget:h.inner=g.inner + data.A.zaL data.A.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![(a (zac q))^2,0,0]) y)))
    {C:Set JP.Base} (hC:IsCompact C)
    (hCS:C ⊆ (S:Set JP.Base) ∩ e.target)
    {ι:Type*} {Curves:ι→ Set SM.Base} {b c k:ι→ SM.Base→ ℝ}
    (hCurveC: ∀ j x,x∈ Curves j→ zac.symm x∈ C)
    (hactive: ∀ j x,x∈ Curves j→ data.A.zbk i (e.symm (zac.symm x))≠ 0)
    (hcurv: ∀ j x,x∈ Curves j→ k j x≤
      RM.zco (fun y=>data.A.zbC i e.symm h y 0)
        (fun y=>data.A.zbC i e.symm h y 1)
        (fun y=>data.A.zbC i e.symm h y 2) x)
    (η:ℝ) (hη:0 < η)
    (havoid: ∀ z:ℝ,0 < z→ z < η→ ∀ j x,x∈ Curves j→
      ∀ t∈ Icc (0:ℝ) 1,∀ G:RField 4,ContDiff ℝ ∞ G→ ∀ p:SM.Base,
      ‖zaO G z p-zfr (data.A.zao i e.symm F)
        a e₁ e₂ α (x,t)‖ < η→
      k j x≤ RM.zco (RM.zaq G SM.dx SM.dx)
        (RM.zaq G SM.dx SM.dy) (RM.zaq G SM.dy SM.dy) p→
      RM.zaf G (b j x,c j x) (b j x,c j x) p≠ 0∧
      VF.normalize (RM.zaf G (b j x,c j x) (b j x,c j x) p)≠
        -zbt (zaO G z p))
    {E:Set SM.Base}
    (hEC: ∀ x∈ E,zac.symm x∈ C)
    (hactiveE: ∀ x∈ E,data.A.zbk i (e.symm (zac.symm x))≠ 0)
    (hdetE: ∀ x∈ E,data.A.zbC i e.symm h x 0 * data.A.zbC i e.symm h x 2 -
      (data.A.zbC i e.symm h x 1)^2≠ 0)
    (B slopeBound:ℝ)
    (hcurvE: ∀ x∈ E,-B≤ RM.zco
      (fun y=>data.A.zbC i e.symm h y 0)
      (fun y=>data.A.zbC i e.symm h y 1)
      (fun y=>data.A.zbC i e.symm h y 2) x)
    (hcross: ∀ z:ℝ,0 < z→ z < η→ ∀ x∈ E,∀ t∈ Icc (0:ℝ) 1,
      ∀ G:RField 4,ContDiff ℝ ∞ G→ ∀ p:SM.Base,
      ‖zaO G z p-zfr (data.A.zao i e.symm F)
        a e₁ e₂ α (x,t)‖ < η→ ∀ κ:ℝ,
      RM.zco (RM.zaq G SM.dx SM.dx)
        (RM.zaq G SM.dx SM.dy) (RM.zaq G SM.dy SM.dy) p=
        κ*NF.gramDet (SM.zaa SM.dx G p) (SM.zaa SM.dy G p)→
      -B≤ RM.zco (RM.zaq G SM.dx SM.dx)
        (RM.zaq G SM.dx SM.dy) (RM.zaq G SM.dy SM.dy) p→
      ∀ r s:ℝ,|r| ≤ slopeBound→ |s| ≤ slopeBound→
        0 < zbs G (1,r) (1,s) p κ∧0 < zbs G (1,s) (1,r) p κ∧
        ((0 < RM.zaf G (1,r) (1,r) p ⬝ᵥ zbt (zaO G z p)∧
          0 < RM.zaf G (1,s) (1,s) p ⬝ᵥ zbt (zaO G z p)) ∨
         (0 < RM.zaf G (1,r) (1,r) p ⬝ᵥ RM.zaf G (1,s) (1,s) p∧
          ∃ w:NF.Vec,zbt (zaO G z p) ⬝ᵥ w=0∧
            0 < RM.zaf G (1,r) (1,r) p ⬝ᵥ w∧
            0 < RM.zaf G (1,s) (1,s) p ⬝ᵥ w)))
    (hregular: ∀ p∈ C,∀ t∈ Icc (0:ℝ) 1,
      zfr (data.A.zao i e.symm F) a e₁ e₂ α (zac p,t)∈
        zcG):
    ∀ ε:ℝ,0 < ε→ ∀ ζ:ℝ,0 < ζ→
    ∃ z:ℝ,0 < z∧z < ζ∧z≤ 1∧ ∃ W:M→ Space,
      IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W)∧
      (∀ p∈ C,zaO (data.A.zao i e.symm W) z (zac p)∈
        zcG)∧
      (∀ j x,x∈ Curves j→
        RM.zaf (data.A.zao i e.symm W) (b j x,c j x) (b j x,c j x) x≠ 0∧
        VF.normalize (RM.zaf (data.A.zao i e.symm W)
          (b j x,c j x) (b j x,c j x) x)≠
          -zbt (zaO (data.A.zao i e.symm W) z x))∧
      (∀ x∈ E,∀ r s:ℝ,|r| ≤ slopeBound→ |s| ≤ slopeBound→
        let H:=data.A.zao i e.symm W
        let κ:=RM.zcu
          (RM.zaq H SM.dx SM.dx)
          (RM.zaq H SM.dx SM.dy)
          (RM.zaq H SM.dy SM.dy) x
        0 < zbs H (1,r) (1,s) x κ∧0 < zbs H (1,s) (1,r) x κ∧
        ((0 < RM.zaf H (1,r) (1,r) x ⬝ᵥ zbt (zaO H z x)∧
          0 < RM.zaf H (1,s) (1,s) x ⬝ᵥ zbt (zaO H z x)) ∨
         (0 < RM.zaf H (1,r) (1,r) x ⬝ᵥ RM.zaf H (1,s) (1,s) x∧
          ∃ w:NF.Vec,zbt (zaO H z x) ⬝ᵥ w=0∧
            0 < RM.zaf H (1,r) (1,r) x ⬝ᵥ w∧
            0 < RM.zaf H (1,s) (1,s) x ⬝ᵥ w)))∧
      ∃ G:M→ Space,∃ _hG:ContMDiff pM sM ∞ G,
        data.A.WB 1 3 ε (G-F)∧
        ∃ V:M→ Space,ContMDiff pM sM ∞ V∧
          data.A.WB 1 2 (z^8) (W-V)∧
          (∀ p ∉ tsupport (data.A.weight i),V=ᶠ[𝓝 p] G)∧
        ∀ p ∉ data.A.zev i e K,V=ᶠ[𝓝 p] G:=by
  intro ε hε ζ hζ
  let hGO:MapsTo (lowJet (data.A.zaj i F ∘ e.symm)) S O:=fun _ hp=>hQO (hFQ hp)
  have hreg: ∀ p∈ C,∀ t∈ Icc (0:ℝ) 1,
      zc0 (l.zfv (data.A.zaj i F ∘ e.symm)
        ((data.A.za3 i hF).comp hi) hGO p (t:Period))∈ zcG:=by
    intro p hp t ht
    rw [data.A.zFz i hF hi ha hOZ l hamp h₁ h₂ hα hvel hGO (hCS hp).1 t]
    exact hregular p hp t ht
  obtain ⟨δreg,hδreg,hnearreg⟩:=l.zSQ
    ((data.A.za3 i hF).comp hi) hGO hC (fun p hp=>(hCS hp).1) hreg
  let δ:=min ε (min η δreg)
  have hδ:0 < δ:=lt_min hε (lt_min hη hδreg)
  have hδη:δ≤ η:=(min_le_right _ _).trans (min_le_left _ _)
  have hδr:δ≤ δreg:=(min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨z,hz,hzζ,hz1,W,hW,hgeometry,hprofiles,G,hG,hslow,V,hV,hcorrection,hext⟩:=
    data.ZvM hF hmetric i e he hi hχ hχc hχs hcover
      l ha hamp hOZ h₁ h₂ hα hvel S hSc hTS hQ hQO hFQ K hK hKS hKA hone hv ℓ hℓx hℓy
      h htarget hC hCS δ hδ (min ζ η) (lt_min hζ hη)
  refine ⟨z,hz,hzζ.trans_le (min_le_left _ _),hz1,W,hW,hgeometry,?_,?_,?_,G,hG,?_,V,hV,hcorrection,hext⟩
  · intro p hp
    obtain ⟨t,ht,herror⟩:=hprofiles p hp
    have heq:=data.A.zFz i hF hi ha hOZ l hamp h₁ h₂ hα hvel hGO (hCS hp).1 t
    rw [← heq] at herror
    exact hnearreg p hp t ht _ (herror.trans_le hδr)
  · intro j x hx
    obtain ⟨t,ht,herror⟩:=hprofiles (zac.symm x) (hCurveC j x hx)
    rw [zac.apply_symm_apply] at herror
    apply havoid z hz (hzζ.trans_le (min_le_right _ _)) j x hx t ht
      (data.A.zao i e.symm W) (data.A.zfM i hi hW.1) x
      (herror.trans_le hδη)
    rw [data.A.zsF i hi hW (hactive j x hx)]
    exact hcurv j x hx
  · intro x hx r s hr hs
    obtain ⟨t,ht,herror⟩:=hprofiles (zac.symm x) (hEC x hx)
    rw [zac.apply_symm_apply] at herror
    let H:=data.A.zao i e.symm W
    have hDH:NF.gramDet (SM.zaa SM.dx H x)
        (SM.zaa SM.dy H x)≠ 0:=by
      rw [data.A.zNg i hi hW (hactiveE x hx)]
      exact hdetE x hx
    apply hcross z hz (hzζ.trans_le (min_le_right _ _)) x hx t ht H
      (data.A.zfM i hi hW.1) x (herror.trans_le hδη)
      _ (RM.zzh H x hDH) _ r s hr hs
    rw [data.A.zsF i hi hW (hactiveE x hx)]
    exact hcurvE x hx
  · exact fun j=>(hslow j).mono_const (min_le_left _ _)
end zaI
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation RM zaR za2
local instance Xew:NormedAddCommGroup TF:=inferInstance
local instance Xex:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xeu: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xev: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xey (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xez (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
open zbh SV VF
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZqE [T2Space M] (data:zaI g F)
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (i:data.A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    (hcover:(data.A.zan i:Set JP.Base) ⊆ e.source)
    {a:SM.Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    {n:SM.Base→ NF.Vec} {T U:Set SM.Base}
    (hT:IsCompact T) (hU:IsOpen U) (hTU:T ⊆ U)
    (hn:ContDiffOn ℝ ∞ n U)
    (hI: ∀ p∈ U,Function.Injective (fderiv ℝ (data.A.zao i e.symm F) p))
    (hN: ∀ p∈ U,SM.zaa SM.dx (data.A.zao i e.symm F) p ⬝ᵥ n p=0∧
      SM.zaa SM.dy (data.A.zao i e.symm F) p ⬝ᵥ n p=0∧n p ⬝ᵥ n p=1)
    (hHess: ∀ p∈ U,0 < zai.zcp
      (RM.zcB (data.A.zao i e.symm F)) Prod.fst p SM.dy SM.dy)
    (haT: ∀ p∈ T,0≤ a p)
    (hboundary: ∀ p∈ T,a p=0→
      zaf (data.A.zao i e.symm F) SM.dy SM.dy p≠ 0∧
      normalize (zaf (data.A.zao i e.symm F) SM.dy SM.dy p)≠ -n p)
    {ι:Type*} [Finite ι] {Curves:ι→ Set SM.Base}
    (hCurves: ∀ j,IsCompact (Curves j)) (hCurvesT: ∀ j,Curves j ⊆ T)
    {P:Set SM.Base} (hP:P.Finite)
    (hlocal: ∀ p∈ (⋃ j,Curves j) \ P,∃ N:Set SM.Base,IsOpen N∧p∈ N∧
      ∃ f:SM.Base→ ℝ,ContDiffOn ℝ ∞ f N∧
        (∀ x∈ (⋃ j,Curves j) ∩ N,f x=0)∧fderiv ℝ f p (0,1)≠ 0)
    {E:Set SM.Base} (hE:E.Finite) (hET:E ⊆ T) (haE: ∀ x∈ E,0 < a x)
    (slopeBound:ℝ) (hSlope:0≤ slopeBound)
    {b c k:ι→ SM.Base→ ℝ}
    (hb: ∀ j,ContDiff ℝ ∞ (b j)) (hc: ∀ j,ContDiff ℝ ∞ (c j))
    (hk: ∀ j,ContDiff ℝ ∞ (k j))
    (hbc: ∀ j,∀ x∈ Curves j,b j x≠ 0 ∨ c j x≠ 0)
    (B:ℝ) (hB:0≤ B) (hkb: ∀ j,∀ x∈ Curves j,-B≤ k j x)
    (hold: ∀ j,∀ x∈ Curves j,a x=0→
      0 < ((SM.zaa SM.dy (SM.zaa SM.dx
        (data.A.zao i e.symm F)) x ⬝ᵥ
        normalize (zaf (data.A.zao i e.symm F) SM.dy SM.dy x))*b j x +
        Real.sqrt (zaf (data.A.zao i e.symm F) SM.dy SM.dy x ⬝ᵥ
          zaf (data.A.zao i e.symm F) SM.dy SM.dy x)*c j x)^2 + k j x*(b j x)^2)
    (S:TopologicalSpace.Opens JP.Base)
    (hSc:IsCompact (closure (S:Set JP.Base))) (hTS:MapsTo e e.source S)
    (hST:zac '' closure (S:Set JP.Base) ⊆ T)
    (K:Set JP.Base) (hK:IsCompact K) (hKS:K ⊆ S)
    (hKA:e.symm '' K ⊆ (data.A.zan i:Set JP.Base))
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (haoff: ∀ p ∉ K,a (zac p)=0)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0)
    (h:SmoothMetric M)
    (htarget:h.inner=g.inner + data.A.zaL data.A.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![(a (zac q))^2,0,0]) y)))
    {C:Set JP.Base} (hC:IsCompact C)
    (hCS:C ⊆ (S:Set JP.Base) ∩ e.target)
    (hCurveC: ∀ j x,x∈ Curves j→ zac.symm x∈ C)
    (hactive: ∀ j x,x∈ Curves j→ data.A.zbk i (e.symm (zac.symm x))≠ 0)
    (hcurv: ∀ j x,x∈ Curves j→ k j x≤
      RM.zco (fun y=>data.A.zbC i e.symm h y 0)
        (fun y=>data.A.zbC i e.symm h y 1)
        (fun y=>data.A.zbC i e.symm h y 2) x)
    (hEC: ∀ x∈ E,zac.symm x∈ C)
    (hactiveE: ∀ x∈ E,data.A.zbk i (e.symm (zac.symm x))≠ 0)
    (hcurvE: ∀ x∈ E,-B≤ RM.zco
      (fun y=>data.A.zbC i e.symm h y 0)
      (fun y=>data.A.zbC i e.symm h y 1)
      (fun y=>data.A.zbC i e.symm h y 2) x):
    ∀ ε:ℝ,0 < ε→ ∀ ζ:ℝ,0 < ζ→
    ∃ z:ℝ,0 < z∧z < ζ∧z≤ 1∧ ∃ W:M→ Space,
      IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W)∧
      (∀ p∈ C,zaO (data.A.zao i e.symm W) z (zac p)∈
        zcG)∧
      (∀ j x,x∈ Curves j→
        RM.zaf (data.A.zao i e.symm W) (b j x,c j x) (b j x,c j x) x≠ 0∧
        VF.normalize (RM.zaf (data.A.zao i e.symm W)
          (b j x,c j x) (b j x,c j x) x)≠
          -zbt (zaO (data.A.zao i e.symm W) z x))∧
      (∀ x∈ E,∀ r s:ℝ,|r| ≤ slopeBound→ |s| ≤ slopeBound→
        let H:=data.A.zao i e.symm W
        let κ:=RM.zcu
          (RM.zaq H SM.dx SM.dx)
          (RM.zaq H SM.dx SM.dy)
          (RM.zaq H SM.dy SM.dy) x
        0 < zbs H (1,r) (1,s) x κ∧0 < zbs H (1,s) (1,r) x κ∧
        ((0 < RM.zaf H (1,r) (1,r) x ⬝ᵥ zbt (zaO H z x)∧
          0 < RM.zaf H (1,s) (1,s) x ⬝ᵥ zbt (zaO H z x)) ∨
         (0 < RM.zaf H (1,r) (1,r) x ⬝ᵥ RM.zaf H (1,s) (1,s) x∧
          ∃ w:NF.Vec,zbt (zaO H z x) ⬝ᵥ w=0∧
            0 < RM.zaf H (1,r) (1,r) x ⬝ᵥ w∧
            0 < RM.zaf H (1,s) (1,s) x ⬝ᵥ w)))∧
      ∃ G:M→ Space,∃ _hG:ContMDiff pM sM ∞ G,
        data.A.WB 1 3 ε (G-F)∧
        ∃ V:M→ Space,ContMDiff pM sM ∞ V∧
          data.A.WB 1 2 (z^8) (W-V)∧
          (∀ p ∉ tsupport (data.A.weight i),V=ᶠ[𝓝 p] G)∧
        ∀ p ∉ data.A.zev i e K,V=ᶠ[𝓝 p] G:=by
  have hFr:=data.A.zfM i hi hF
  obtain ⟨Z,hTZ,hZU,O,hOZ,l,hQc,hQO,hamp,hzero,e₁,e₂,α,h₁,h₂,hα,hper,hvel,hreg,η,hη,havoid,hcross⟩:=
    zQU hFr ha hT hU hTU hn hI hN hHess haT hboundary
      hCurves hCurvesT hP hlocal hE hET haE slopeBound hSlope hb hc hk hbc B hB hkb hold
  let Q:=lowJet (data.A.zaj i F ∘ e.symm) '' closure (S:Set JP.Base)
  have heq:data.A.zao i e.symm F ∘ zac=data.A.zaj i F ∘ e.symm:=
    data.A.zFv i e.symm F
  have hQT:Q ⊆ lowJet (data.A.zao i e.symm F ∘ zac) '' (zac ⁻¹' T):=by
    rintro _ ⟨p,hp,rfl⟩
    rw [heq]
    exact mem_image_of_mem _ (hST (mem_image_of_mem _ hp))
  have hQ:IsCompact Q:=hSc.image (zep ((data.A.za3 i hF).comp hi)).continuous
  have hFQ:MapsTo (lowJet (data.A.zaj i F ∘ e.symm)) S Q:=
    fun p hp=>mem_image_of_mem _ (subset_closure hp)
  have hv: ∀ J∈ O,zdJ J ∉ K→ ∀ t,l.velocity (J,t)=normal J:=by
    intro J hJ hp
    exact hzero J hJ (haoff _ hp)
  have hdetE (x:SM.Base) (hx:x∈ E):
      data.A.zbC i e.symm h x 0 * data.A.zbC i e.symm h x 2 -
        (data.A.zbC i e.symm h x 1)^2≠ 0:=by
    have hh:=(data.A.zAL i h e he hi (hCS (hEC x hx)).2 (hactiveE x hx)).2
    rw [zac.apply_symm_apply] at hh
    exact ne_of_gt hh
  exact data.ZvL hF hmetric i e he hi hχ hχc hχs hcover
    l ha hamp hOZ h₁ h₂ hα (fun J hJ t=>hvel J t) S hSc hTS hQ
    (hQT.trans hQO) hFQ K hK hKS hKA hone hv ℓ hℓx hℓy h htarget hC hCS
    hCurveC hactive hcurv η hη havoid hEC hactiveE hdetE B slopeBound hcurvE hcross
    (fun p hp t _=>hreg _ (hST (mem_image_of_mem _ (subset_closure (hCS hp).1))) t)
end zaI
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open RM JP JP.Perturbation
local instance XfW:NormedAddCommGroup TF:=inferInstance
local instance XfX:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XfU: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XfV: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XfY (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XfZ (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZvP [T2Space M] (B₀:SmoothingAtlas M) (g:SmoothMetric M)
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    (R c b V₀:ℝ) (hc:0 < c) (hb:0 < b) (hV₀:0≤ V₀)
    (property:ℝ→ (M→ Space)→ Prop)
    (hfamily:A.ztn g R c b V₀ property)
    (ζ:ℝ) (hζ:0 < ζ):
    ∃ z:ℝ,0 < z∧z < ζ∧z≤ 1∧ ∃ F G:M→ Space,
      ContMDiff pM sM ∞ F∧property z F∧
      IsSmoothIsometricImmersion M g G∧Nonempty (zaI g G)∧
      B₀.WB 1 2 (z^8) (G-F):=by
  obtain ⟨B,hB,hall⟩:=A.zKP g houter R c b V₀ hc hb hV₀ property hfamily
  obtain ⟨η,hη,hη1,hnormal⟩:=Zh7 R c B b hc (zero_le_one.trans hB) hb
  obtain ⟨D,hD,hball⟩:=A.zN2
  obtain ⟨E,hE,hchange⟩:=A.zti (V:=Space) B₀ 2
  have hDpos:0 < D:=zero_lt_one.trans_le hD
  have hK:0 < D+E+1:=by positivity
  obtain ⟨z,hz,hzcap,hz1,F,G,hF,hproperty,hG,hclose,hread,hgeom⟩:=
    hall (min η ζ) (lt_min hη hζ) (D+E+1) hK
  have hzη:=hzcap.trans_le (min_le_left _ _)
  have hzζ:=hzcap.trans_le (min_le_right _ _)
  have hcloseA:A.WB 1 2 (z^8/D) (G-F):=fun i=>
    (hclose i).mono_const (div_le_div_of_nonneg_left (pow_nonneg hz.le _) hDpos (by linarith))
  have hclose':A.WB 1 2 ((z^2)^4/D) (G-F):=by
    convert hcloseA using 1; ring
  have hjet:=hball (z^2) F G hF hG.1 hclose'
  have hsη:z^2≤ η:=(show z^2≤ z from by
    simpa only [pow_one] using pow_le_pow_of_le_one hz.le hz1 (by norm_num:1≤ 2)).trans hzη.le
  have hlocal:=fun i x hx=>hnormal (z^2) (pow_pos hz 2) hsη
    (sC ∘ A.zab i F) (sC ∘ A.zab i G)
    (sC.contDiff.comp (A.zbl i hF)) (hread i) x
    (hgeom i x hx).1 (hgeom i x hx).2.1 (hgeom i x hx).2.2
    (hjet.2 i x hx).1 (hjet.2 i x hx).2
  have hgeometry:=A.zEo hG.1 houter (by
    intro p
    obtain ⟨i,hi⟩: ∃ i:A.centers,A.weight i p≠ 0:=by
      by_contra! hz
      have hh:=A.partition p
      simp only [hz,zero_pow (by decide:2≠ 0),Finset.sum_const_zero] at hh
      norm_num at hh
    have hp:p∈ tsupport (A.weight i):=subset_tsupport _ hi
    have hx:pI (chart (i:M) p)∈
        (zad (A.zan i):Set SM.Base):=
      ⟨chart (i:M) p,⟨p,hp,rfl⟩,rfl⟩
    obtain ⟨hI,hN⟩:=hlocal i _ hx
    have hNZ:zak (sC ∘ A.zab i G)
        (pI (chart (i:M) p))≠ 0:=
      norm_pos_iff.mp ((half_pos hb).trans_le hN)
    obtain ⟨ξ,Q,_,_,hgood,_⟩:=zai.zuP hNZ
      (H₀:= ![(1:ℝ),0,1]) (by simp) (by simp)
    exact ⟨i,hp,hI,ξ 0,hgood 0⟩)
  refine ⟨z,hz,hzζ,hz1,F,G,hF,hproperty,hG,
    zaI.nonempty g hG.1 hgeometry.1 hgeometry.2,?_⟩
  have hbclose:=hchange (G-F) 1 (z^8/(D+E+1)) zero_lt_one le_rfl
    (div_nonneg (pow_nonneg hz.le _) hK.le) (hG.1.sub hF) hclose
  intro i
  apply (hbclose i).mono_const
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hK).mpr
  nlinarith [pow_nonneg hz.le 8]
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
lemma ZfB (q m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (F:M→ V) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContMDiff pM 𝓘(ℝ,V) ∞ F→
      A.za1 q m s C F→ B.za1 q m s (D*C) F:=by
  classical
  choose D hD hd using fun j:ℕ=>A.zti (V:=V) B j
  refine ⟨∑ j∈ Finset.range (q+m+1),D j,Finset.sum_nonneg (fun j _=>hD j),?_⟩
  intro F s C hs hs1 hC hF hb i j hj x
  have hpow:0 < s^(j-q):=pow_pos hs _
  have hh:=hd j F 1 (C/s^(j-q)) zero_lt_one le_rfl (div_nonneg hC hpow.le) hF
    (fun k=>(hb k).pfx hs hs1 hC hj)
  have hi:=hh i j le_rfl x (mem_univ x)
  simp only [one_pow,one_mul,iteratedFDerivWithin_univ] at hi
  calc
    _≤ s^(j-q)*(D j*(C/s^(j-q))):=mul_le_mul_of_nonneg_left hi hpow.le
    _=D j*C:=by field_simp
    _≤ (∑ k∈ Finset.range (q+m+1),D k)*C:=
      mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun k _=>hD k) (Finset.mem_range.mpr (by omega))) hC
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Filter
open scoped ContDiff Manifold Topology
namespace SR.FS
open SM RM zai JP JP.Perturbation
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zXS {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (houter: ∀ i x,x∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 x] (fun _=>1))
    (i:A.centers) (p:M) (hp:p∈ tsupport (A.weight i))
    (hI:Function.Injective (fderiv ℝ (sC ∘ A.zab i F)
      (pI (chart (i:M) p))))
    {ξ:SM.Base} (hg:Good (zak (sC ∘ A.zab i F)
      (pI (chart (i:M) p))) ξ):
    Function.Injective (mfderiv pM sM F p)∧
      ∃ v w:SM.Base,zaf (zaG F p) v w (zbd p)≠ 0:=by
  refine ⟨A.zYp i hF hp hI,?_⟩
  have he:=A.zki F i (houter i) hp
  have hpoint:ccV (i:M) p=pI (chart (i:M) p):=by
    rw [zuL]
    rfl
  apply ZaI hF (i:M) p
    (by simpa [zcD,chart] using A.weight_support i hp)
  · rw [hpoint,← he.fderiv_eq]
    exact hI
  · rw [hpoint,← (zg8 he).eq_of_nhds]
    exact hg
end SmoothingAtlas
namespace zaI
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZBf (data:zaI g F)
    (B:SmoothingAtlas M)
    (houter: ∀ i x,x∈ tsupport (B.weight i)→ B.outer i=ᶠ[𝓝 x] (fun _=>1))
    (hF:ContMDiff pM sM ∞ F) (i:B.centers):
    ∃ ρ:ℝ,0 < ρ∧
      ∀ (G V:M→ Space),ContMDiff pM sM ∞ G→
        ContMDiff pM sM ∞ V→ ∀ b:ℝ,0≤ b→ b < ρ→
      B.WB 1 2 b (G-F)→
      (∀ p∈ tsupport (B.weight i),
        Function.Injective (fderiv ℝ (sC ∘ B.zab i V)
          (pI (chart (i:M) p)))∧
        zak (sC ∘ B.zab i V)
          (pI (chart (i:M) p))≠ 0)→
      (∀ p ∉ tsupport (B.weight i),V=ᶠ[𝓝 p] G)→
      (∀ p,Function.Injective (mfderiv pM sM V p))∧
      (∀ p,∃ v w:SM.Base,
        zaf (zaG V p) v w (zbd p)≠ 0):=by
  obtain ⟨ρ,hρ,hnear⟩:=data.zP6 hF
  obtain ⟨D,hD,hchange⟩:=B.zti (V:=Space) data.A 2
  have hDp:0 < D+1:=by positivity
  refine ⟨ρ/(D+1),div_pos hρ hDp,?_⟩
  intro G V hG hV b hb hbr hclose hnormal hexterior
  have hDb:D*b < ρ:=by
    have hh:=(lt_div_iff₀ hDp).mp hbr
    nlinarith
  obtain ⟨hImm,hgood,_⟩:=hnear G hG (D*b) (mul_nonneg hD hb) hDb
    (hchange (G-F) 1 b zero_lt_one le_rfl hb (hG.sub hF) hclose)
  have hpoint (p:M):Function.Injective (mfderiv pM sM V p)∧
      ∃ v w:SM.Base,zaf (zaG V p) v w (zbd p)≠ 0:=by
    by_cases hp:p∈ tsupport (B.weight i)
    · obtain ⟨hI,hN⟩:=hnormal p hp
      obtain ⟨ξ,_,_,_,hg,_⟩:=zai.zuP hN
        (H₀:= ![(1:ℝ),0,1]) (by simp) (by simp)
      exact B.zXS hV houter i p hp hI (hg 0)
    · obtain ⟨j,hj⟩: ∃ j:data.A.centers,data.A.weight j p≠ 0:=by
        by_contra! hz
        have hh:=data.A.partition p
        simp only [hz,zero_pow (by decide:2≠ 0),Finset.sum_const_zero] at hh
        norm_num at hh
      have hjp:p∈ tsupport (data.A.weight j):=subset_tsupport _ hj
      have hx:pI (chart (j:M) p)∈
          (zad (data.A.zan j):Set SM.Base):=
        ⟨chart (j:M) p,⟨p,hjp,rfl⟩,rfl⟩
      have he:=data.A.zxk (hexterior p hp) j hjp
        (data.outer_locally_one j)
      apply data.A.zXS hV data.outer_locally_one j p hjp
      · rw [he.fderiv_eq]
        exact hImm j _ hx
      · rw [(zg8 he).eq_of_nhds]
        exact hgood j 0 _ hx
  exact ⟨fun p=>(hpoint p).1,fun p=>(hpoint p).2⟩
end zaI
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open JP (Base pI)
local instance XBu:NormedAddCommGroup TF:=inferInstance
local instance XBv:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance XBs: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XBt: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XBw (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XBx (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZUh (i:A.centers) (u: ∀ x:M,CT x) (x:Base):
    zdx (A.zaC u x i)=
      (A.zbk i x)^2 • A.zbw i u x:=by
  by_cases hx:x∈ (chart (i:M)).target
  · have hp:(chart (i:M)).symm x∈ (chart (i:M)).source:=(chart (i:M)).map_target hx
    have hh:=A.zHb i u hp
    simpa only [(chart (i:M)).right_inv hx,zbk,indicator_of_mem hx] using hh
  · simp only [zaC,zcd,localize,indicator_of_notMem hx,
      map_zero,zbk,zero_pow (by decide:2≠ 0),zero_smul]
lemma ZUA (u: ∀ x:M,CT x)
    (hu: ∀ p v w,u p v w=u p w v):
    A.zba (fun i x=>(A.zaY i x)^2 • A.zaw i u x)=u:=by
  have heq (i:A.centers) (y:Base):
      zaU ((A.zbk i y)^2 • A.zbw i u y)=A.zaC u y i:=by
    rw [← A.ZUh i u y]
    exact ztZ _ (A.zHd hu y i)
  have hrestore:A.zba
      (fun i x=>(A.zaY i x)^2 • A.zaw i u x)=
      A.zdt (A.zaC u):=by
    funext p
    apply Finset.sum_congr rfl
    intro i _
    have hf:(fun y=>zaU ((A.zaY i (pI y))^2 •
        A.zaw i u (pI y)))=(fun y=>A.zaC u y i):=by
      funext y
      simpa only [zaY,zaw,Function.comp_apply,
        pI.symm_apply_apply] using heq i y
    change A.zaL A.zap i _ p=A.zaL A.zap i _ p
    rw [hf]
  rw [hrestore,A.zlC]
end SmoothingAtlas
end SR.FS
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
variable (A B:SmoothingAtlas M)
lemma ZsO (i:A.centers) (j:B.centers) {n:ℕ}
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
                zb5 P ε (B.zaj j F) t
                  (JP.pI (transition (i:M) (j:M) x)):=by
  let e:=transition (i:M) (j:M)
  have hei:ContDiffOn ℝ ∞ e.symm e.target:=by
    have hs:e.symm=transition (j:M) (i:M):=by
      simp [e,transition,OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm]
    rw [hs]
    exact zjd (j:M) (i:M)
  obtain ⟨U₁,hU₁,hKU₁,hU₁e,T,S,hT,hS,hTe,hST,hTS⟩:=
    JP.zI9 e (zjd (i:M) (j:M)) hei hK hKe
  obtain ⟨U₂,hU₂,hKU₂,hU₂e,a,ha,hae,_,hrel⟩:=A.ZsN B i j hK hKe
  let U:=U₁ ∩ U₂
  refine ⟨U,hU₁.inter hU₂,fun x hx=>⟨hKU₁ hx,hKU₂ hx⟩,
    fun x hx=>hU₁e hx.1,zAc P T S a,
    zZT hP hT hS ha,?_⟩
  intro F hF x hx hw ε t
  have hgerm:(fun y=>a y • A.zaj i F y)=ᶠ[𝓝 x]
      (B.zaj j F ∘ T):=by
    filter_upwards [hrel F x hx.2 hw,hU₁.mem_nhds hx.1] with y hy hyU
    change a y • A.zaj i F y=B.zaj j F (T y)
    rw [hTe hyU]
    exact hy.symm
  have hv:=zZS P hT hS ha hU₁ hST hTS
    (B.za3 j hF) (A.za3 i hF) hx.1 hgerm ε t
  simpa only [hTe hx.1] using hv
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
namespace OMA.R_mo_78026_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold I₂ ∞ M] [CompactSpace M] (g : SmoothMetric M) (A : SmoothingAtlas M),
    ∀ (p:M) (w:M → ℝ) (a b:ℝ), tsupport (zd5 p w a b) ⊆ tsupport w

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
    (∀ (n m:ℕ) (T:Type) (e:Fin m ≃ T) (k:Fin n) (u:T),
     (finProdFinEquiv (k,e.symm u)).divNat = k ∧ e (finProdFinEquiv (k,e.symm u)).modNat = u) →
    (∀ (p:M) (w:M → ℝ) (a b:ℝ), tsupport (zd5 p w a b) ⊆ tsupport w) →
    ∃ F : M → Space, IsSmoothIsometricImmersion M g F

theorem main : H1 → H2 → OMA.R_mo_78026_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hp h M _ _ _ _ _ _ g A p2 p3 p4 p5 p6 p7 => h M g A p2 p3 p4 p5 p6 p7 (hp M g A)

end OMA.R_mo_78026_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
