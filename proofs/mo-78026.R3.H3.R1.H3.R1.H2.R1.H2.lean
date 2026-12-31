import OMAReductions.R_mo_78026_R3_H3_R1_H3_R1_H2_R1
/- Apache-2.0. Adapted from mo-78026.R1 (laurilehtinen), mo-78026.R2, openai/math and sphere-eversion.
See mo-78026.R3 for the full attribution and shallow-tree reorganization. -/

noncomputable section
section R3WithFacts
variable [_hfact0 : Fact OAI.SR.FS.SmoothingAtlas.R3Prop_GFF]
variable [_hfact1 : Fact OAI.SR.FS.SmoothingAtlas.R3Prop_PFT]
variable [_hfact2 : Fact OAI.SR.FS.SmoothingAtlas.R3Prop_PGM]

section
namespace OAI.SR.FS.SmoothingAtlas
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
open JP JP.Perturbation zae
open zai zbj
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
local instance {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance {M : Type} [TopologicalSpace M] [ChartedSpace Plane M] (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance {M : Type} [TopologicalSpace M] [ChartedSpace Plane M] (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
local instance {M : Type} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M] {A : SmoothingAtlas M} {s:A.centers→ Finset Index}:DecidableEq (A.zem s):=Classical.decEq _
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M] [CompactSpace M] (A:SmoothingAtlas M)
lemma ZAx (V:Finset SM.Base)
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    {ε κ b D₀:ℝ} (hε:0 < ε) (hκ:0 < κ) (hb:0 < b)
    (FJ C J N B:ℕ→ ℝ→ ℝ)
    (hFJ: ∀ m,RM.zar (FJ m))
    (hFJ1: ∀ m x,1≤ x→ 1≤ FJ m x)
    (hC: ∀ m,RM.zar (C m))
    (hJ: ∀ m,RM.zar (J m))
    (hN: ∀ m,RM.zar (N m))
    (hB: ∀ m,RM.zar (B m))
    (hC1: ∀ m x,1≤ x→ 1≤ C m x)
    (hB1: ∀ m x,1≤ x→ 1≤ B m x) (q:ℕ) :
    ∃ α β γ ζ:ℕ→ ℝ→ ℝ,∃ D:ℕ→ ℝ,
      (∀ m,RM.zar (α m))∧
      (∀ m,RM.zar (β m))∧
      (∀ m,RM.zar (γ m))∧
      (∀ m,RM.zar (ζ m))∧(∀ m,0≤ D m)∧
      ∀ (h:ℝ) (a:A.centers→ Finset Index)
        (ξ:zcQ (ι:=A.centers)→ SM.Base)
        (w:zcQ (ι:=A.centers)→ ℝ),
      (∀ l,1≤ w l)→
      (∀ l:A.zem a,w (A.zhK l) • ξ (A.zhK l)∈ V)→
      ∀ n:ℕ,Fintype.card (A.zem a)≤ n→ ∀ x:ℝ,1≤ x→
      ∀ (F:M→ Space) (hF:ContMDiff pM sM ∞ F),
      (∀ l p,zhb (fun i:A.centers=>(i:M)) A.weight a h l p→
        zk9 F (l.1:M) p≠ 0∧zcc F (l.1:M) p≠ 0∧
        ε*‖zcc F (l.1:M) p‖ ≤
          ‖zaF (zcc F (l.1:M) p) (-(ξ l).2,(ξ l).1)‖)→
      zk5 (fun i:A.centers=>(i:M)) A.weight a h κ ξ w F→
      (∀ k y,y∈ (zad (A.zan k):Set SM.Base)→
        Function.Injective (fderiv ℝ (sC ∘ A.zab k F) y))→
      (∀ k y,y∈ (zad (A.zan k):Set SM.Base)→
        b≤ ‖RM.zak (sC ∘ A.zab k F) y‖)→
      (∀ k y,y∈ (zad (A.zan k):Set SM.Base)→
        ‖(NF.gramDet
          (SM.zaa SM.dx (sC ∘ A.zab k F) y)
          (SM.zaa SM.dy (sC ∘ A.zab k F) y))⁻¹‖ ≤ D₀)→
      ∀ {φ: ∀ i,((a i) × Fin 3)→ JP.Base→ ℝ}
        {τ:ℝ} {s:ℝ≥0}
        {c: ∀ i j,zau za8 0
          (A.zaj i F) (A.za3 i hF) (φ i j)
          (A.zif i (a i) h j.1.val) τ s}
        {r:A.centers→ ℝ} {ρ R:ℝ} {reference:A.centers→ SM.Base→ Tensor}
        (d: ∀ i j,zbM (c i j) (r i) ρ R (reference i)),
      (∀ i j,φ i j=za5 (w (i,j.1.val,j.2) • ξ (i,j.1.val,j.2)) ∘
        pI)→
      (∀ i j,(c i j).C=(fun m=>C m x)∧(c i j).J=(fun m=>J m x)∧
        ∀ m,(c i j).D m=0)→
      ∀ hρ:0 < ρ,0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      (∀ m,ρ⁻¹≤ B m x)→
      (∀ i j m,(d i j).budgets.inv m≤ B m x∧(d i j).budgets.forms m≤ B m x∧
        (d i j).budgets.psi m≤ B m x∧(d i j).budgets.normal m≤ N m x)→
      (∀ k m j,j≤ m+3→ WE.WB univ 1 j
        (FJ m x/(s:ℝ)^(j-2)) (sC ∘ A.zab k F))→
      ∀ δ:ℝ,0 < δ→ δ≤ τ→ ∀ u: ∀ y:M,CT y,
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun y=>TotalSpace.mk' TF y (u y))→
      (∀ i,zbx.zaW univ (reference i) (r i) (A.zaw i u))→
      (∀ i m,WE.WB univ s m (B m x) (A.zaw i u))→
      ∀ H: ∀ y:M,CT y,
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun y=>TotalSpace.mk' TF y (H y))→
      ∀ Rm:ℕ→ ℝ,
      (∀ m,A.TW τ m (Rm m)
        (A.zrZ d hρ δ q u-δ^2 • H))→
      ∃ U:M→ Space,ContMDiff pM sM ∞ U∧
        (∀ m,A.WB τ m
          ((α m x*(n:ℝ)+β m x*((n:ℝ)+2*(n:ℝ)^2))*(δ*τ)) U)∧
        (∀ m,A.TW τ m
          ((τ/s)^(q+1)*(ζ m x*(n:ℝ)*(δ*τ)+γ m x*((n:ℝ)+2*(n:ℝ)^2)*δ^2)+Rm m+
            D m*(2*(α (m+1) x*(n:ℝ))*(β (m+1) x*((n:ℝ)+2*(n:ℝ)^2))+
              (β (m+1) x*((n:ℝ)+2*(n:ℝ)^2))^2)*(δ^3/τ))
          (zaA (F+U)-zaA F-δ^2 • H)) := by
  have _hcut : OAI.SR.FS.SmoothingAtlas.R3Prop_GFF := @Fact.out OAI.SR.FS.SmoothingAtlas.R3Prop_GFF _
  exact _hcut A V houter hε hκ hb FJ C J N B hFJ hFJ1 hC hJ hN hB hC1 hB1 q
end OAI.SR.FS.SmoothingAtlas
end

section
namespace OAI.SR.FS.SmoothingAtlas
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
open JP JP.Perturbation zae RM
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
local instance {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance {M : Type} [TopologicalSpace M] [ChartedSpace Plane M] (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance {M : Type} [TopologicalSpace M] [ChartedSpace Plane M] (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M] [CompactSpace M] (A:SmoothingAtlas M)
lemma ZJ4 (q:ℕ) (B H Y:ℕ→ ℝ→ ℝ)
    (hB: ∀ m,zar (B m)) (hH: ∀ m,zar (H m))
    (hY: ∀ m,zar (Y m)) :
    ∃ e:ℕ,∃ E:ℝ,∃ S T:ℕ→ ℝ→ ℝ,1≤ E∧
      (∀ m,zar (S m))∧(∀ m,zar (T m))∧
    ∀ x:ℝ,1≤ x→
    ∀ (reference: ∀ y:M,CT y),
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun y=>TotalSpace.mk' TF y (reference y))→
    ∀ r:ℝ,0 < r→ ∀ {ι:A.centers→ Type} [∀ i,Fintype (ι i)]
      {n:A.centers→ ℕ} {P: ∀ i,Fin 3→ Fin (n i)→ Expression}
      {G:A.centers→ Base→ JP.Space} {hG: ∀ i,ContDiff ℝ ∞ (G i)}
      {φ: ∀ i,ι i→ Base→ ℝ} {K: ∀ i,ι i→ TopologicalSpace.Compacts Base}
      {τ:ℝ} {s:ℝ≥0}
      {c: ∀ i j,zau (P i) 0 (G i) (hG i) (φ i j) (K i j) τ s}
      {ρ R:ℝ}
      (d: ∀ i j,zbM (c i j) (A.zeR*r) ρ R
        (A.zaw i reference)),
      ∀ hρ:0 < ρ,0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      (∀ m,1≤ H m x)→ (∀ m,1≤ Y m x)→
      (∀ i m,(Fintype.card (ι i):ℝ)≤ H m x∧ρ⁻¹≤ H m x)→
      (∀ i j m,(d i j).budgets.inv m≤ B m x∧(d i j).budgets.chi m≤ B m x∧
        (d i j).budgets.forms m≤ B m x∧(d i j).budgets.pull m≤ B m x∧
        (d i j).budgets.psi m≤ B m x∧(d i j).budgets.normal m≤ B m x∧
        (d i j).budgets.mode m≤ B m x)→
      (τ/s)≤ min 1 ((r-r/2)/(2*(E*x^e)))→
      ∀ f: ∀ y:M,CT y,
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun y=>TotalSpace.mk' TF y (f y))→
      (∀ y v w,f y v w=f y w v)→
      (∀ y,‖A.zaC f y-A.zaC reference y‖ ≤ r/2)→
      (∀ m,A.TW s m (Y m x) f)→
      ∀ δ:ℝ,0 < δ→ ∃ u: ∀ y:M,CT y,
        ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
          (fun y=>TotalSpace.mk' TF y (u y))∧
        (∀ y v w,u y v w=u y w v)∧
        zbx.zaW univ (A.zaC reference) r (A.zaC u)∧
        (∀ i,zbx.zaW univ (A.zaw i reference)
          (A.zeR*r) (A.zaw i u))∧
        (∀ m,A.TW s m (S m x) u)∧
        (∀ m,A.TW s m (T m x*(τ/s)^(q+1))
          (u+A.zgj (fun i=>zez (d i) hρ δ q) u-f)) := by
  have _hcut : OAI.SR.FS.SmoothingAtlas.R3Prop_PFT := @Fact.out OAI.SR.FS.SmoothingAtlas.R3Prop_PFT _
  exact _hcut A q B H Y hB hH hY
end OAI.SR.FS.SmoothingAtlas
end

section
namespace OAI.SR.FS.SmoothingAtlas
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
open JP JP.Perturbation zae zbj zai RM
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
local instance {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance {M : Type} [TopologicalSpace M] [ChartedSpace Plane M] (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance {M : Type} [TopologicalSpace M] [ChartedSpace Plane M] (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M] [CompactSpace M] (A:SmoothingAtlas M)
lemma ZJ8 (g:SmoothMetric M) {a₀ C₀ H:ℝ}
    (ha₀:0 < a₀) (hC₀:0≤ C₀) (hH:0≤ H) :
    ∃ (p p':ℕ→ ℕ) (C C' L:ℕ→ ℝ),
      (∀ m,1≤ C m)∧(∀ m,1≤ C' m)∧(∀ m,1≤ L m)∧
    ∃ r ρ R:ℝ,0 < r∧0 < ρ∧0 < R∧
    ∀ (z:ℝ) (hz:0 < z),z≤ 1→ ∀ a:A.centers→ Finset Index,
      (hcover: ∀ i,(zad (A.zan i):Set SM.Base) ⊆ zcN (a i) (z^6))→
    ∀ (Q: ∀ i,(a i)→ zaT) (w: ∀ i,(a i)→ Fin 3→ ℝ),
      (∀ i k j,1≤ w i k j)→ (∀ i k j,‖(Q i k).Q j‖ ≤ C₀)→
      (∀ i k j x,(Q i k).Q j (A.zaw i g.inner x)≤ H)→
      (∀ i k j x,x∈ (zad (A.zif i (a i) (z^6) k.val):Set SM.Base)→
        a₀≤ (Q i k).Q j (A.zaw i g.inner x))→
    ∀ (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
      (τ:ℝ) (s:ℝ≥0),0 < (s:ℝ)→ s≤ 1→ ∀ D:ℝ,0 < D→
    ∀ B:ℕ→ ℝ,(∀ m,1≤ B m)→ (∀ m,2*D≤ B m∧C₀≤ B m)→
      (∀ i k j m,‖w i k j • (Q i k).ξ j‖ ≤ B m∧
        ∀ hξ:w i k j • (Q i k).ξ j≠ 0,
          ‖(zbf (w i k j • (Q i k).ξ j) hξ).symm.toContinuousLinearMap‖ ≤ B m)→
      (∀ i m l,l≤ m+3→ WE.WB univ 1 l
        (B m/(s:ℝ)^(l-2)) (sC ∘ A.zab i F))→
      (∀ i k j x,x∈ (zad (A.zif i (a i) (z^6) k.val):Set SM.Base)→
        Function.Injective (fderiv ℝ (sC ∘ A.zab i F) x)∧
        Good (zak (sC ∘ A.zab i F) x)
          (w i k j • (Q i k).ξ j)∧
        ‖(NF.gramDet
          (SM.zaa SM.dx (sC ∘ A.zab i F) x)
          (SM.zaa SM.dy (sC ∘ A.zab i F) x))⁻¹‖ ≤ D∧
        ‖zaF (zak (sC ∘ A.zab i F) x)
          (-(w i k j • (Q i k).ξ j).2,(w i k j • (Q i k).ξ j).1)‖⁻¹≤ D)→
      ∃ c: ∀ i (j:(a i) × Fin 3),zau za8 0
        (A.zaj i F) (A.za3 i hF)
        (za5 (w i j.1 j.2 • (Q i j.1).ξ j.2) ∘ pI)
        (A.zif i (a i) (z^6) j.1.val) τ s,
      ∃ d: ∀ i j,zbM (c i j) (A.zeR*r) ρ R (A.zaw i g.inner),
        (∀ i j m,(c i j).C m=C m*(B m)^(p m)∧
          (c i j).J m=1+2*B m∧(c i j).D m=0)∧
        (∀ i j x,x∈ (c i j).e.source→ (d i j).cutoff ((c i j).e x)=
          zhB (A.zer i) (pow_pos hz 6)
            (hcover i) j.1.val x / w i j.1 j.2)∧
        (∀ i j,(d i j).form=fun _=>(Q i j.1).Q j.2)∧
        (∀ i j,tsupport (fun x=>A.zaY i x * zd4 (a i) (z^6) j.1.val x) ⊆
          (c i j).e.source)∧
        ∀ i j m,let b:=zhN p' C' B (fun l=>
          1+zm6 l (L l/z^(6*l)) (B l) 1) m;
          (d i j).budgets.inv m≤ b∧(d i j).budgets.chi m≤ b∧
          (d i j).budgets.forms m≤ b∧(d i j).budgets.pull m≤ b∧
          (d i j).budgets.psi m≤ b∧(d i j).budgets.normal m≤ b∧(d i j).budgets.mode m≤ b := by
  have _hcut : OAI.SR.FS.SmoothingAtlas.R3Prop_PGM := @Fact.out OAI.SR.FS.SmoothingAtlas.R3Prop_PGM _
  exact _hcut A g ha₀ hC₀ hH
end OAI.SR.FS.SmoothingAtlas
end


namespace OAI
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zbj
open Set
public def quantize (h:ℝ) (x:Base):Index:=
  (⌊x.1/h⌋,⌊x.2/h⌋)
lemma zUD {h:ℝ} (hh:0 < h) (x:ℝ):
    |x - h * (⌊x/h⌋ :ℤ)| < h:=by
  have hl:=Int.floor_le (x/h)
  have hu:=Int.lt_floor_add_one (x/h)
  have hlo:h * (⌊x/h⌋ :ℤ)≤ x:=by
    simpa [mul_comm] using (le_div_iff₀ hh).mp hl
  have hup:x < h * ((⌊x/h⌋ :ℤ) + 1):=by
    have ht:=(div_lt_iff₀ hh).mp hu
    nlinarith
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith
lemma ZM1 {h:ℝ} (hh:0 < h) (x:Base):
    x∈ cell h 1 (quantize h x):=by
  exact ⟨by simpa [quantize] using zUD hh x.1,
    by simpa [quantize] using zUD hh x.2⟩
public def box (N:ℕ):Finset Index:=
  (Finset.Icc (-(N:ℤ)) N).product (Finset.Icc (-(N:ℤ)) N)
lemma zXv {A h:ℝ} {N:ℕ} (hh:0 < h)
    (hN:A/h + 1≤ N) {x:ℝ} (hx: |x| ≤ A):
    ⌊x/h⌋ ∈ Finset.Icc (-(N:ℤ)) N:=by
  rw [Finset.mem_Icc]
  have hlo: -A≤ x:=(abs_le.mp hx).1
  have hup:x≤ A:=(abs_le.mp hx).2
  have hfl:=Int.floor_le (x/h)
  have hfu:=Int.lt_floor_add_one (x/h)
  have hdlo: -A/h≤ x/h:=div_le_div_of_nonneg_right hlo hh.le
  have hdup:x/h≤ A/h:=div_le_div_of_nonneg_right hup hh.le
  constructor
  · have hr: -(N:ℝ)≤ (⌊x/h⌋ :ℤ):=by rw [neg_div] at hdlo; linarith
    exact_mod_cast hr
  · have hr:((⌊x/h⌋ :ℤ):ℝ)≤ N:=by linarith
    exact_mod_cast hr
lemma ZxZ {A h:ℝ} {N:ℕ} (hh:0 < h) (hN:A/h + 1≤ N)
    {x:Base} (hx: |x.1| ≤ A∧ |x.2| ≤ A):
    ∃ a∈ box N,x∈ cell h 1 a:=by
  refine ⟨quantize h x,?_,ZM1 hh x⟩
  exact Finset.mem_product.mpr ⟨zXv hh hN hx.1,
    zXv hh hN hx.2⟩
lemma ZlW (N:ℕ):(box N).card=(2 * N + 1)^2:=by
  have hi:(Finset.Icc (-(N:ℤ)) N).card=2*N+1:=by
    rw [Int.card_Icc]
    omega
  simp [box,hi,pow_two]
lemma ZlX {A h:ℝ} {N:ℕ} (hA:0≤ A) (hh:0 < h) (hh1:h≤ 1)
    (hN:(N:ℝ)≤ A/h + 2):
    ((box N).card:ℝ)≤ ((2*A+5)/h)^2:=by
  rw [ZlW]
  push_cast
  have hb:2*(N:ℝ)+1≤ (2*A+5)/h:=by
    apply (le_div_iff₀ hh).mpr
    have ht:(N:ℝ)*h≤ A+2*h:=by
      have hz:=mul_le_mul_of_nonneg_right hN hh.le
      rw [add_mul,div_mul_cancel₀ _ hh.ne'] at hz
      linarith
    nlinarith
  have hlo:0≤ (2*(N:ℝ)+1):=by positivity
  have hhi:0≤ (2*A+5)/h:=div_nonneg (by linarith only [hA]) hh.le
  exact (sq_le_sq₀ hlo hhi).mpr hb
end zbj
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zbj
open Set
lemma zMB {h R:ℝ} {a:Index} {x:Base}
    (hx:x∈ cell h R a):‖x-h • center a‖ < R*h:=by
  change max |x.1-h*a.1| |x.2-h*a.2| < R*h
  exact max_lt hx.1 hx.2
lemma ZpQ {K U:Set Base} (hK:IsCompact K) (hU:IsOpen U)
    (hKU:K ⊆ U):
    ∃ h₀ C:ℝ,0 < h₀∧h₀≤ 1∧0 < C∧
      ∀ h:ℝ,0 < h→ h≤ h₀→ ∃ s:Finset Index,
        (s.card:ℝ)≤ C/h^2∧
        (∀ x∈ K,∃ a∈ s,x∈ cell h 1 a)∧
        (∀ a∈ s,h • center a∈ U∧tsupport (cutoff h a) ⊆ U):=by
  classical
  obtain ⟨δ,hδ,hthick⟩:=hK.exists_cthickening_subset_open hU hKU
  obtain ⟨A,hA,hbound⟩:=hK.isBounded.exists_pos_norm_le
  refine ⟨min 1 (δ/5),(2*A+5)^2,lt_min zero_lt_one (by positivity),
    min_le_left _ _,by positivity,?_⟩
  intro h hh hsmall
  have hh1:h≤ 1:=hsmall.trans (min_le_left _ _)
  have hδh:4*h≤ δ:=by
    have ht:h≤ δ/5:=hsmall.trans (min_le_right _ _)
    linarith
  let N:ℕ:= ⌈A/h+1⌉₊
  have hNlo:A/h+1≤ (N:ℝ):=Nat.le_ceil _
  have hNhi:(N:ℝ)≤ A/h+2:=by
    have ht:=Nat.ceil_lt_add_one (show 0≤ A/h+1 by positivity)
    dsimp [N]
    linarith
  let s:=(box N).filter (fun a=> ∃ x∈ K,x∈ cell h 1 a)
  refine ⟨s,?_,?_,?_⟩
  · calc
      (s.card:ℝ)≤ ((box N).card:ℝ):=by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      _≤ ((2*A+5)/h)^2:=ZlX hA.le hh hh1 hNhi
      _=(2*A+5)^2/h^2:=div_pow _ _ _
  · intro x hx
    have hnorm:=hbound x hx
    have hcoords: |x.1| ≤ A∧ |x.2| ≤ A:=
      ⟨(le_max_left _ _).trans hnorm,(le_max_right _ _).trans hnorm⟩
    obtain ⟨a,ha,hxa⟩:=ZxZ hh hNlo hcoords
    exact ⟨a,Finset.mem_filter.mpr ⟨ha,x,hx,hxa⟩,hxa⟩
  · intro a ha
    obtain ⟨_,x,hx,hxa⟩:=Finset.mem_filter.mp ha
    have hxc:‖x-h • center a‖ < h:=by
      simpa using zMB hxa
    constructor
    · apply hthick
      apply Metric.mem_cthickening_of_dist_le _ x δ K hx
      rw [dist_eq_norm,norm_sub_rev]
      linarith
    · intro y hy
      have hyc:‖y-h • center a‖ < 3*h:=zMB (zDP hh a hy)
      have hxy:‖y-x‖ ≤ ‖y-h • center a‖+‖x-h • center a‖ :=by
        simpa [dist_eq_norm,norm_sub_rev] using dist_triangle y (h • center a) x
      apply hthick
      apply Metric.mem_cthickening_of_dist_le _ x δ K hx
      rw [dist_eq_norm]
      linarith
lemma zTe {K U:Set Base}
    (hK:IsCompact K) (hU:IsOpen U) (hKU:K ⊆ U):
    ∃ z₀ C:ℝ,0 < z₀∧z₀≤ 1∧0 < C∧
      ∀ z:ℝ,0 < z→ z≤ z₀→ ∃ s:Finset Index,
        (s.card:ℝ)≤ C/z^12∧
        (∀ x∈ K,∃ a∈ s,x∈ cell (z^6) 1 a)∧
        (∀ a∈ s,z^6 • center a∈ U∧tsupport (cutoff (z^6) a) ⊆ U):=by
  obtain ⟨h₀,C,hh₀,hh₀1,hC,hgrid⟩:=ZpQ hK hU hKU
  refine ⟨h₀,C,hh₀,hh₀1,hC,fun z hz hzsmall=> ?_⟩
  have hz1:z≤ 1:=hzsmall.trans hh₀1
  have hp:z^5≤ 1:=by simpa using pow_le_pow_left₀ hz.le hz1 5
  have hzpow:z^6≤ h₀:=by
    have hm:=mul_le_mul_of_nonneg_left hp hz.le
    nlinarith [hm]
  obtain ⟨s,hcard,hcover,hsub⟩:=hgrid (z^6) (pow_pos hz _) hzpow
  refine ⟨s,?_,hcover,hsub⟩
  simpa only [← pow_mul] using hcard
end zbj
end SR
namespace SR
namespace zbj
open Set
open scoped Classical
public abbrev Label:=(ZMod 6 × ZMod 6) × Fin 3
public def zkS (a:Index × Fin 3):Fin (Fintype.card Label):=
  Fintype.equivFin Label (color 6 a.1,a.2)
lemma zKv {h:ℝ} (hh:0 < h)
    {a b:Index × Fin 3} (hab:a≠ b) {x:Base}
    (ha:x∈ tsupport (cutoff h a.1)) (hb:x∈ tsupport (cutoff h b.1)):
    zkS a≠ zkS b:=by
  intro he
  have hp:=(Fintype.equivFin Label).injective he
  have hc:color 6 a.1=color 6 b.1:=congrArg Prod.fst hp
  have hi:a.2=b.2:=congrArg (fun p:Label=>p.2) hp
  by_cases hcelleq:a.1=b.1
  · exact hab (Prod.ext hcelleq hi)
  · exact (Set.disjoint_left.mp (zVt hh hcelleq hc)) ha hb
end zbj
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zbj
open Set Function WE
open scoped Classical
lemma zMF {s:Finset Index} {h:ℝ} {x:Base}
    (hp:0 < zjH s h x): ∑ a∈ s,(zd4 s h a x)^2=1:=by
  calc
    _=zjH s h x / (Real.sqrt (zjH s h x))^2:=by
      simp only [zd4,div_pow,Finset.sum_div,zjH]
    _=1:=by rw [Real.sq_sqrt hp.le,div_self hp.ne']
end zbj
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM Set Bundle Manifold
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
public def zbd (p:M):Base:=za9 (extChartAt pM p p)
lemma zzb (p:M):zbd p∈ zeA p:=by
  simp [zbd,zeA]
lemma Zaq {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (p:M):
    fderiv ℝ (zaG F p) (zbd p)=
      sC.toContinuousLinearMap.comp
        ((mfderiv pM sM F p).comp
          za9.symm.toContinuousLinearMap):=by
  have hd:=(hF p).mdifferentiableAt (by simp)
  have heq:mfderiv pM sM F p=
      fderiv ℝ (F ∘ (extChartAt pM p).symm) (extChartAt pM p p):=by
    exact (if_pos hd).trans (by
      simp [writtenInExtChartAt,pM,sM,chartAt_self_eq,fderivWithin_univ]
      rfl)
  have h0:DifferentiableAt ℝ (F ∘ (extChartAt pM p).symm)
      (extChartAt pM p p):=by
    simpa [writtenInExtChartAt,pM,sM,chartAt_self_eq,
      differentiableWithinAt_univ] using
      hd.differentiableWithinAt_writtenInExtChartAt
  have h1:HasFDerivAt (sC ∘ F ∘ (extChartAt pM p).symm)
      (sC.toContinuousLinearMap.comp
        (fderiv ℝ (F ∘ (extChartAt pM p).symm) (extChartAt pM p p)))
      (za9.symm (zbd p)):=by
    simpa [zbd] using sC.hasFDerivAt.comp
      (extChartAt pM p p) h0.hasFDerivAt
  have hc:=h1.comp (zbd p) za9.symm.hasFDerivAt
  rw [heq]
  have hc':=hc.fderiv
  simp only [zaG,Function.comp_assoc,ContinuousLinearMap.comp_assoc] at hc' ⊢
  exact hc'
lemma zJO {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (p:M)
    (hImm:Function.Injective (mfderiv pM sM F p)):
    Function.Injective (fderiv ℝ (zaG F p) (zbd p)):=by
  rw [Zaq hF p]
  exact sC.injective.comp (hImm.comp za9.symm.injective)
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM Set Bundle Manifold
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma Zad (g:SmoothMetric M) {φ:Base→ M} {O:Set Base}
    (hO:IsOpen O) (hφ:ContMDiffOn 𝓘(ℝ,Base) pM ∞ φ O) (v w:Base):
    ContinuousOn (fun x=>zAk g φ x v w) O:=by
  let:RiemannianBundle (fun p:M=>TangentSpace pM p):=⟨g.toRiemannianMetric⟩
  let:IsContinuousRiemannianBundle Plane (fun p:M=>TangentSpace pM p):=
    ⟨⟨g.inner,g.contMDiff.continuous,fun _ _ _=>rfl⟩⟩
  have htm:=hφ.continuousOn_tangentMapWithin (by simp) hO.uniqueMDiffOn
  have hs (v:Base):Continuous (fun x:Base=>
      (⟨x,v⟩:TangentBundle 𝓘(ℝ,Base) Base)):=by
    exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,Base)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hv (v:Base):ContinuousOn (fun x:Base=>
      (⟨φ x,mfderiv 𝓘(ℝ,Base) pM φ x v⟩:TangentBundle pM M)) O:=by
    have hh:=htm.comp (hs v).continuousOn (fun x hx=>hx)
    apply hh.congr
    intro x hx
    simp only [Function.comp_apply,tangentMapWithin]
    rw [mfderivWithin_of_mem_nhds (hO.mem_nhds hx)]
  exact (hv v).inner_bundle (hv w)
lemma Zae (g:SmoothMetric M) {φ:Base→ M} {x:Base}
    (hi:Function.Injective (mfderiv 𝓘(ℝ,Base) pM φ x)) {v:Base} (hv:v≠ 0):
    0 < zAk g φ x v v:=by
  apply g.pos
  intro hz
  apply hv
  apply hi
  exact hz.trans (map_zero _).symm
lemma ZFk (p:M):
    mfderiv 𝓘(ℝ,Base) pM (zdn p) (zbd p)=
      za9.symm.toContinuousLinearMap:=by
  have hcenter:za9.symm (zbd p)=extChartAt pM p p:=by
    simp [zbd]
  have hchart:MDifferentiableAt 𝓘(ℝ,Plane) pM
      (extChartAt pM p).symm (za9.symm (zbd p)):=by
    rw [hcenter]
    simpa [pM,mdifferentiableWithinAt_univ] using
      (contMDiffWithinAt_extChartAt_symm_range_self (I:=pM)
        (n:=(∞ :ℕ∞ω)) p).mdifferentiableWithinAt (by simp)
  rw [zdn,mfderiv_comp _ hchart
    ((za9.symm.contDiff (n:=(∞ :ℕ∞ω))).contMDiff.mdifferentiable (by simp)).mdifferentiableAt]
  rw [hcenter]
  have hid:mfderiv 𝓘(ℝ,Plane) pM (extChartAt pM p).symm
      (extChartAt pM p p)=ContinuousLinearMap.id ℝ Plane:=by
    simpa [pM] using! mfderivWithin_range_extChartAt_symm (I:=pM) (x:=p)
  rw [hid]
  ext v
  change mfderiv 𝓘(ℝ,Base) 𝓘(ℝ,Plane) za9.symm (zbd p) v=
    za9.symm v
  rw [mfderiv_eq_fderiv,za9.symm.fderiv]
  rfl
lemma zDq (g:SmoothMetric M) (p:M):
    ContinuousAt (zbP g p) (zbd p):=by
  apply continuousAt_pi.mpr
  intro i
  exact (Zad g (zhJ p)
    (zrJ p) _ _).continuousAt
      ((zhJ p).mem_nhds (zzb p))
lemma zwe (g:SmoothMetric M) (p:M) (x v w:Base):
    zae.evaluate (zbP g p x) v w=
      zAk g (zdn p) x v w:=by
  let D:Base→L[ℝ] TangentSpace pM (zdn p x):=
    mfderiv 𝓘(ℝ,Base) pM (zdn p) x
  change zae.evaluate (fun i=>g.inner (zdn p x)
      (D (zae.zbV i)) (D (zae.zbW i))) v w=
    g.inner (zdn p x) (D v) (D w)
  have he (v:Base):v=v.1 • dx + v.2 • dy:=by
    ext <;> simp [dx,dy]
  conv_rhs=>rw [he v,he w]
  simp only [zae.evaluate,
    zae.zbV,zae.zbW,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.vecTail,Matrix.vecHead,Function.comp_apply,
    map_add,map_smul,add_apply,
    smul_apply,smul_eq_mul]
  rw [g.symm _
    (D dy) (D dx)]
  dsimp
  ring
lemma zvo (H:zae.Tensor):
    (∀ v:Base,v≠ 0→ 0 < zae.evaluate H v v)↔
      0 < H 0∧0 < H 0 * H 2 - (H 1)^2:=by
  constructor
  · intro h
    have h₀:0 < H 0:=by
      simpa [zae.evaluate] using h (1,0) (by simp)
    have hv:(-H 1,H 0)≠ (0:Base):=by
      intro he
      have he':=congrArg Prod.snd he
      exact h₀.ne' he'
    have hh:=h (-H 1,H 0) hv
    have he:zae.evaluate H (-H 1,H 0) (-H 1,H 0)=H 0 * (H 0 * H 2 - (H 1)^2):=by
      simp only [zae.evaluate]
      ring
    rw [he] at hh
    exact ⟨h₀,(mul_pos_iff_of_pos_left h₀).mp hh⟩
  · rintro ⟨h₀,hd⟩ v hv
    have he:H 0 * zae.evaluate H v v=
        (H 0 * v.1 + H 1 * v.2)^2 + (H 0 * H 2 - (H 1)^2) * v.2^2:=by
      simp only [zae.evaluate]
      ring
    apply (mul_pos_iff_of_pos_left h₀).mp
    rw [he]
    by_cases hv₂:v.2=0
    · have hv₁:v.1≠ 0:=by
        intro hz
        apply hv
        exact Prod.ext hz hv₂
      simp only [hv₂,mul_zero,add_zero,zero_pow (by decide:2≠ 0)]
      exact sq_pos_of_ne_zero (mul_ne_zero h₀.ne' hv₁)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (mul_pos hd (sq_pos_of_ne_zero hv₂))
lemma zrK (g:SmoothMetric M) (p:M):
    0 < zbP g p (zbd p) 0∧
    0 < zbP g p (zbd p) 0 *
      zbP g p (zbd p) 2 -
      (zbP g p (zbd p) 1)^2:=by
  apply (zvo _).mp
  intro v hv
  rw [zwe]
  apply Zae g _ hv
  rw [ZFk]
  exact za9.symm.injective
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zai
open SR.SM SR.RM
open Set Polynomial
lemma zW3 {n:ℕ} {B:Fin 3→ RVec n} (hB:B≠ 0):
    Set.Finite {t:ℝ | zaF B (-t,1)=0}:=by
  classical
  have hex: ∃ j i,B j i≠ 0:=by
    by_contra hn
    push Not at hn
    exact hB (funext fun j=>funext fun i=>hn j i)
  obtain ⟨j,i,hji⟩:=hex
  let p:ℝ[X]:=C (B 0 i) * X ^ 2 - C (2 * B 1 i) * X + C (B 2 i)
  have hp:p≠ 0:=by
    intro hz
    have h0:=congrArg (fun P:ℝ[X]=>P.coeff 0) hz
    have h1:=congrArg (fun P:ℝ[X]=>P.coeff 1) hz
    have h2:=congrArg (fun P:ℝ[X]=>P.coeff 2) hz
    simp [p,coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow] at h0 h1 h2
    fin_cases j <;> simp_all
  apply (Polynomial.finite_setOfPred_isRoot hp).subset
  intro t ht
  have hi:=congrFun ht i
  simp only [zaF,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
    neg_sq,one_pow,mul_one,one_mul] at hi
  change p.eval t=0
  simp only [p,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X]
  nlinarith [hi]
lemma zKS {a b:ℝ} (hab:a < b) {T:Set ℝ} (hT:T.Finite):
    ∃ t∈ Ioo a b,t ∉ T:=by
  by_contra hn
  push Not at hn
  exact (Set.Ioo_infinite hab) (hT.subset hn)
lemma zt2 {T:Set ℝ} (hT:T.Finite) {a b:ℝ} (ha:a≠ 0):
    ( (fun t:ℝ=>a * t + b) ⁻¹' T).Finite:=by
  apply hT.preimage
  intro x hx y hy he
  exact mul_left_cancel₀ ha (by linarith)
lemma zSa {T:Set ℝ} (hT:T.Finite)
    {a₀ a₁ a₂ b₀ b₁ b₂:ℝ} (h₀:a₀ < b₀) (h₁:a₁ < b₁) (h₂:a₂ < b₂):
    ∃ t₀∈ Ioo a₀ b₀,∃ t₁∈ Ioo a₁ b₁,∃ t₂∈ Ioo a₂ b₂,
      t₀ ∉ T∧t₁ ∉ T∧t₂ ∉ T∧(t₀ + 2*t₁)/3 ∉ T∧2*t₁-t₀ ∉ T∧
      (t₀ + 4*t₂)/5 ∉ T∧(4*t₂-t₀)/3 ∉ T∧(t₁ + 2*t₂)/3 ∉ T∧2*t₂-t₁ ∉ T:=by
  obtain ⟨t₀,ht₀,hn₀⟩:=zKS h₀ hT
  let T₁:=T ∪ ((fun t:ℝ=>(2/3)*t + t₀/3) ⁻¹' T) ∪
    ((fun t:ℝ=>2*t + (-t₀)) ⁻¹' T)
  have hT₁:T₁.Finite:=(hT.union (zt2 hT (by norm_num))).union
    (zt2 hT (by norm_num))
  obtain ⟨t₁,ht₁,hn₁⟩:=zKS h₁ hT₁
  have hn₁a:t₁ ∉ T:=fun hh=>hn₁ (Or.inl (Or.inl hh))
  have hn₁b:(t₀ + 2*t₁)/3 ∉ T:=by
    intro hh
    apply hn₁
    left; right
    change (2/3)*t₁ + t₀/3∈ T
    convert hh using 1; ring
  have hn₁c:2*t₁-t₀ ∉ T:=by
    intro hh
    apply hn₁
    right
    change 2*t₁ + (-t₀)∈ T
    simpa only [sub_eq_add_neg] using hh
  let T₂:=T ∪ ((fun t:ℝ=>(4/5)*t + t₀/5) ⁻¹' T) ∪
    ((fun t:ℝ=>(4/3)*t + (-t₀/3)) ⁻¹' T) ∪
    ((fun t:ℝ=>(2/3)*t + t₁/3) ⁻¹' T) ∪
    ((fun t:ℝ=>2*t + (-t₁)) ⁻¹' T)
  have hT₂:T₂.Finite:=(((hT.union (zt2 hT (by norm_num))).union
    (zt2 hT (by norm_num))).union
    (zt2 hT (by norm_num))).union (zt2 hT (by norm_num))
  obtain ⟨t₂,ht₂,hn₂⟩:=zKS h₂ hT₂
  have hn₂a:t₂ ∉ T:=fun hh=>hn₂ (Or.inl (Or.inl (Or.inl (Or.inl hh))))
  have hn₂b:(t₀ + 4*t₂)/5 ∉ T:=by
    intro hh
    apply hn₂
    left; left; left; right
    change (4/5)*t₂ + t₀/5∈ T
    convert hh using 1; ring
  have hn₂c:(4*t₂-t₀)/3 ∉ T:=by
    intro hh
    apply hn₂
    left; left; right
    change (4/3)*t₂ + (-t₀/3)∈ T
    convert hh using 1; ring
  have hn₂d:(t₁ + 2*t₂)/3 ∉ T:=by
    intro hh
    apply hn₂
    left; right
    change (2/3)*t₂ + t₁/3∈ T
    convert hh using 1; ring
  have hn₂e:2*t₂-t₁ ∉ T:=by
    intro hh
    apply hn₂
    right
    change 2*t₂ + (-t₁)∈ T
    simpa only [sub_eq_add_neg] using hh
  exact ⟨t₀,ht₀,t₁,ht₁,t₂,ht₂,hn₀,hn₁a,hn₂a,hn₁b,hn₁c,
    hn₂b,hn₂c,hn₂d,hn₂e⟩
end zai
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zai
open SR.SM SR.RM SR.zae
open Set
public def zjj (t u v:ℝ):zae.Tensor→L[ℝ] ℝ:=
  (((t - u) * (t - v))⁻¹) •
    ((ContinuousLinearMap.proj 2:zae.Tensor→L[ℝ] ℝ) -
      (u + v) • ContinuousLinearMap.proj 1 + (u * v) • ContinuousLinearMap.proj 0)
lemma zRC (t u v:ℝ) (H:zae.Tensor):
    zjj t u v H=(H 2 - (u + v) * H 1 + u * v * H 0) / ((t - u) * (t - v)):=by
  simp only [zjj,smul_apply,add_apply,
    sub_apply,ContinuousLinearMap.proj_apply,smul_eq_mul,div_eq_mul_inv]
  ring
lemma zDC (w:ℝ) (ξ:Base):
    zdC (w • ξ)=w ^ 2 • zdC ξ:=by
  ext i
  fin_cases i <;> simp [zdC,smul_eq_mul] <;> ring
lemma ZhN {t₀ t₁ t₂:ℝ} (h₀₁:t₀≠ t₁)
    (h₀₂:t₀≠ t₂) (h₁₂:t₁≠ t₂) (H:zae.Tensor):
    zjj t₀ t₁ t₂ H • zdC (1,t₀) +
      zjj t₁ t₀ t₂ H • zdC (1,t₁) +
      zjj t₂ t₀ t₁ H • zdC (1,t₂)=H:=by
  have h10:t₁ - t₀≠ 0:=sub_ne_zero.mpr h₀₁.symm
  have h20:t₂ - t₀≠ 0:=sub_ne_zero.mpr h₀₂.symm
  have h21:t₂ - t₁≠ 0:=sub_ne_zero.mpr h₁₂.symm
  have h01:t₀ - t₁≠ 0:=sub_ne_zero.mpr h₀₁
  have h02:t₀ - t₂≠ 0:=sub_ne_zero.mpr h₀₂
  have h12:t₁ - t₂≠ 0:=sub_ne_zero.mpr h₁₂
  ext i
  fin_cases i <;>
    simp [Pi.add_apply,zRC,zdC] <;>
    field_simp [h10,h20,h21,h01,h02,h12] <;> ring
lemma ZGH {x₀ x₁ x₂:ℝ}
    (h₀:x₀∈ Ioo (-3:ℝ) (-2)) (h₁:x₁∈ Ioo (-(1/4):ℝ) (1/4))
    (h₂:x₂∈ Ioo (2:ℝ) 3):
    0 < 1 + x₁*x₂∧1 + x₀*x₂ < 0∧0 < 1 + x₀*x₁:=by
  have hx₂:0 < x₂:=by linarith [h₂.1]
  have hx₀:0 < -x₀:=by linarith [h₀.2]
  have hp₁:=mul_pos (show 0 < x₁ + 1/4 by linarith [h₁.1]) hx₂
  have hp₂:=mul_pos (show 0 < -x₀ - 2 by linarith [h₀.2]) hx₂
  have hp₃:=mul_pos (show 0 < 1/4 - x₁ by linarith [h₁.2]) hx₀
  constructor
  · nlinarith [h₂.2]
  constructor
  · nlinarith [h₂.1]
  · nlinarith [h₀.1]
lemma Zc3 {H:zae.Tensor} (h₀:0 < H 0)
    (hdet:0 < H 0 * H 2 - (H 1) ^ 2):
    ∃ β r:ℝ,0 < r∧H 1=H 0 * β∧H 2=H 0 * (β ^ 2 + r ^ 2):=by
  let β:=H 1 / H 0
  let D:=H 2 / H 0 - β ^ 2
  have hD:0 < D:=by
    have he:D=(H 0 * H 2 - (H 1) ^ 2) / (H 0) ^ 2:=by
      dsimp [D,β]
      field_simp
    rw [he]
    exact div_pos hdet (sq_pos_of_pos h₀)
  refine ⟨β,Real.sqrt D,Real.sqrt_pos.2 hD,?_,?_⟩
  · dsimp [β]
    field_simp
  · rw [Real.sq_sqrt hD.le]
    dsimp [D]
    field_simp
    ring
lemma ZQU (H:zae.Tensor) {β r:ℝ}
    (h₁:H 1=H 0 * β) (h₂:H 2=H 0 * (β ^ 2 + r ^ 2)) (u v:ℝ):
    H 2 - ((β + r*u) + (β + r*v)) * H 1 + (β + r*u)*(β + r*v)*H 0=
      H 0 * r ^ 2 * (1 + u*v):=by
  rw [h₁,h₂]
  ring
lemma ZfE {H:zae.Tensor} (h₀:0 < H 0)
    {β r x₀ x₁ x₂:ℝ} (hr:0 < r)
    (h₁:H 1=H 0 * β) (h₂:H 2=H 0 * (β ^ 2 + r ^ 2))
    (hx₀:x₀∈ Ioo (-3:ℝ) (-2)) (hx₁:x₁∈ Ioo (-(1/4):ℝ) (1/4))
    (hx₂:x₂∈ Ioo (2:ℝ) 3):
    0 < zjj (β+r*x₀) (β+r*x₁) (β+r*x₂) H∧
    0 < zjj (β+r*x₁) (β+r*x₀) (β+r*x₂) H∧
    0 < zjj (β+r*x₂) (β+r*x₀) (β+r*x₁) H:=by
  have hnum:=ZGH hx₀ hx₁ hx₂
  have h01:β+r*x₀ < β+r*x₁:=by nlinarith [hx₀.2,hx₁.1]
  have h12:β+r*x₁ < β+r*x₂:=by nlinarith [hx₁.2,hx₂.1]
  have hp:0 < H 0 * r ^ 2:=mul_pos h₀ (sq_pos_of_pos hr)
  simp only [zRC,ZQU H h₁ h₂]
  refine ⟨div_pos (mul_pos hp hnum.1) (mul_pos_of_neg_of_neg (sub_neg.mpr h01)
    (sub_neg.mpr (h01.trans h12))),?_,?_⟩
  · exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hp hnum.2.1)
      (mul_neg_of_pos_of_neg (sub_pos.mpr h01) (sub_neg.mpr h12))
  · exact div_pos (mul_pos hp hnum.2.2)
      (mul_pos (sub_pos.mpr (h01.trans h12)) (sub_pos.mpr h12))
end zai
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zai
open SR.SM SR.RM SR.zae Set
lemma zqh {n:ℕ} {B:Fin 3→ RVec n} {t w:ℝ}
    (hw:w≠ 0) (ht:zaF B (-t,1)≠ 0):Good B (w,w*t):=by
  constructor
  · intro hz
    exact hw (congrArg Prod.fst hz)
  · have he:(-(w*t),w)=w • (-t,(1:ℝ)):=by
      ext <;> simp
    rw [he,zu4]
    exact smul_ne_zero (pow_ne_zero 2 hw) ht
lemma ZKQ {n:ℕ} {B:Fin 3→ RVec n} (hB:B≠ 0)
    {H:zae.Tensor} (h₀:0 < H 0) (hdet:0 < H 0 * H 2 - (H 1)^2):
    ∃ t₀ t₁ t₂:ℝ,t₀ < t₁∧t₁ < t₂∧
      0 < zjj t₀ t₁ t₂ H∧0 < zjj t₁ t₀ t₂ H∧
      0 < zjj t₂ t₀ t₁ H∧
      zaF B (-t₀,1)≠ 0∧zaF B (-t₁,1)≠ 0∧
      zaF B (-t₂,1)≠ 0∧
      zaF B (-((t₀ + 2*t₁)/3),1)≠ 0∧
      zaF B (-(2*t₁-t₀),1)≠ 0∧
      zaF B (-((t₀ + 4*t₂)/5),1)≠ 0∧
      zaF B (-((4*t₂-t₀)/3),1)≠ 0∧
      zaF B (-((t₁ + 2*t₂)/3),1)≠ 0∧
      zaF B (-(2*t₂-t₁),1)≠ 0:=by
  obtain ⟨β,r,hr,h₁,h₂⟩:=Zc3 h₀ hdet
  let T:Set ℝ:=(fun x:ℝ=>r*x + β) ⁻¹' {t:ℝ | zaF B (-t,1)=0}
  have hT:T.Finite:=zt2 (zW3 hB) hr.ne'
  obtain ⟨x₀,hx₀,x₁,hx₁,x₂,hx₂,hn₀,hn₁,hn₂,hn₃,hn₄,hn₅,hn₆,hn₇,hn₈⟩:=
    zSa hT (show (-3:ℝ) < -2 by norm_num)
      (show (-(1/4):ℝ) < 1/4 by norm_num) (show (2:ℝ) < 3 by norm_num)
  have hn: ∀ {x:ℝ},x ∉ T→ zaF B (-(β+r*x),1)≠ 0:=by
    intro x hx
    simpa only [T,mem_preimage,mem_ofPred_eq,add_comm] using hx
  have hpos:=ZfE h₀ hr h₁ h₂ hx₀ hx₁ hx₂
  refine ⟨β+r*x₀,β+r*x₁,β+r*x₂,?_,?_,hpos.1,hpos.2.1,hpos.2.2,
    hn hn₀,hn hn₁,hn hn₂,?_,?_,?_,?_,?_,?_⟩
  · nlinarith [hx₀.2,hx₁.1]
  · nlinarith [hx₁.2,hx₂.1]
  · convert hn hn₃ using 1
    congr 2
    ring
  · convert hn hn₄ using 1
    congr 2
    ring
  · convert hn hn₅ using 1
    congr 2
    ring
  · convert hn hn₆ using 1
    congr 2
    ring
  · convert hn hn₇ using 1
    congr 2
    ring
  · convert hn hn₈ using 1
    congr 2
    ring
end zai
end SR
namespace SR
namespace zai
open SR.SM SR.RM SR.zae Set
lemma zub {n:ℕ} {B:Fin 3→ RVec n} {ξ:Base} (h:Good B ξ):Good B (-ξ):=by
  constructor
  · exact neg_ne_zero.mpr h.1
  · have he:(-(-ξ).2,(-ξ).1)=(-1:ℝ) • (-ξ.2,ξ.1):=by ext <;> simp
    rw [he,zu4]
    simpa using h.2
lemma zuP {n:ℕ} {B:Fin 3→ RVec n} (hB:B≠ 0)
    {H₀:zae.Tensor} (h₀:0 < H₀ 0) (hdet:0 < H₀ 0 * H₀ 2 - (H₀ 1)^2):
    ∃ (ξ:Fin 3→ Base) (Q:Fin 3→ zae.Tensor→L[ℝ] ℝ),
      (∀ H,∑ i:Fin 3,Q i H • zdC (ξ i)=H)∧
      (∀ i,0 < Q i H₀)∧(∀ i,Good B (ξ i))∧
      (∀ i j,i≠ j→ Good B (ξ i + ξ j)∧Good B (ξ i - ξ j)):=by
  obtain ⟨t₀,t₁,t₂,h01,h12,hp₀,hp₁,hp₂,hg₀,hg₁,hg₂,hg₃,hg₄,hg₅,hg₆,hg₇,hg₈⟩:=
    ZKQ hB h₀ hdet
  let ξ:Fin 3→ Base:= ![(1,t₀),(2,2*t₁),(4,4*t₂)]
  let Q:Fin 3→ zae.Tensor→L[ℝ] ℝ:=
    ![zjj t₀ t₁ t₂,(1/4:ℝ) • zjj t₁ t₀ t₂,
      (1/16:ℝ) • zjj t₂ t₀ t₁]
  have hξ₁:ξ 1=(2:ℝ) • (1,t₁):=by ext <;> simp [ξ]
  have hξ₂:ξ 2=(4:ℝ) • (1,t₂):=by ext <;> simp [ξ]
  have h03:Good B (ξ 0 + ξ 1):=by
    convert zqh (B:=B) (w:=3) (by norm_num) hg₃ using 1
    ext <;> simp [ξ] <;> ring
  have h04:Good B (ξ 1 - ξ 0):=by
    convert zqh (B:=B) (w:=1) (by norm_num) hg₄ using 1
    ext <;> simp [ξ]
    ring
  have h05:Good B (ξ 0 + ξ 2):=by
    convert zqh (B:=B) (w:=5) (by norm_num) hg₅ using 1
    ext <;> simp [ξ] <;> ring
  have h06:Good B (ξ 2 - ξ 0):=by
    convert zqh (B:=B) (w:=3) (by norm_num) hg₆ using 1
    ext <;> simp [ξ] <;> ring
  have h07:Good B (ξ 1 + ξ 2):=by
    convert zqh (B:=B) (w:=6) (by norm_num) hg₇ using 1
    ext <;> simp [ξ] <;> ring
  have h08:Good B (ξ 2 - ξ 1):=by
    convert zqh (B:=B) (w:=2) (by norm_num) hg₈ using 1
    ext <;> simp [ξ] <;> ring
  refine ⟨ξ,Q,?_,?_,?_,?_⟩
  · intro H
    rw [Fin.sum_univ_three,hξ₁,hξ₂,zDC,zDC]
    convert ZhN h01.ne (h01.trans h12).ne h12.ne H using 1
    ext i
    simp [Q,ξ,Pi.smul_apply,smul_smul,smul_eq_mul]
    ring
  · intro i
    fin_cases i <;> simp [Q]
    · exact hp₀
    · positivity
    · positivity
  · intro i
    fin_cases i
    · simpa [ξ] using zqh (w:=1) (by norm_num) hg₀
    · simpa [ξ] using zqh (w:=2) (by norm_num) hg₁
    · simpa [ξ] using zqh (w:=4) (by norm_num) hg₂
  · intro i j hij
    have h40:=zub h04
    have h60:=zub h06
    have h80:=zub h08
    simp only [neg_sub] at h40 h60 h80
    fin_cases i <;> fin_cases j <;> simp_all [add_comm]
end zai
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
open SR.SM SR.zai Set
lemma ZNL {F:RField 4} (hF:ContDiff ℝ ∞ F) (p:Base):
    zak F p≠ 0↔ ∃ v w:Base,zaf F v w p≠ 0:=by
  constructor
  · intro hB
    by_contra hh
    push Not at hh
    apply hB
    ext i
    fin_cases i <;> simp [zak,hh]
  · rintro ⟨v,w,hvw⟩ hB
    apply hvw
    rw [zoi hF,hB]
    simp
lemma ZjQ {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (p:Base) (hB: ∃ v w:Base,zaf F v w p≠ 0)
    (H:zae.Tensor) (hH0:0 < H 0) (hHdet:0 < H 0 * H 2 - (H 1)^2):
    ∃ (ξ:Fin 3→ Base) (Q:Fin 3→ zae.Tensor→L[ℝ] ℝ),
      (∀ A,∑ i,Q i A • zdC (ξ i)=A)∧
      (∀ i,0 < Q i H)∧
      (∀ i,Good (zak F p) (ξ i))∧
      (∀ i j,i≠ j→ Good (zak F p) (ξ i + ξ j)∧
        Good (zak F p) (ξ i - ξ j)):=
  zuP ((ZNL hF p).mpr hB) hH0 hHdet
end RM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
open SR.SM SR.zai Set Filter
lemma ZjM {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {H:Base→ zae.Tensor} {p:Base} (hH:ContinuousAt H p)
    (hImm:Function.Injective (fderiv ℝ F p))
    (hB: ∃ v w:Base,zaf F v w p≠ 0)
    (hH0:0 < H p 0) (hHdet:0 < H p 0 * H p 2 - (H p 1)^2):
    ∃ (ξ:Fin 3→ Base) (Q:Fin 3→ zae.Tensor→L[ℝ] ℝ) (U:Set Base),
      IsOpen U∧p∈ U∧
      (∀ A,∑ i,Q i A • zdC (ξ i)=A)∧
      (∀ x∈ U,Function.Injective (fderiv ℝ F x)∧
        (∀ i,0 < Q i (H x))∧(∀ i,Good (zak F x) (ξ i))∧
        (∀ i j,i≠ j→ Good (zak F x) (ξ i + ξ j)∧
          Good (zak F x) (ξ i - ξ j))):=by
  obtain ⟨ξ,Q,hdec,hpos,hgood,hcross⟩:=ZjQ hF p hB (H p) hH0 hHdet
  have hD:NF.gramDet (zaa dx F p) (zaa dy F p)≠ 0:=
    zfX (fderiv ℝ F p) hImm
  have hbc:=(zv4 hF p hD).continuousAt
  have hde: ∀ᶠ x in 𝓝 p,NF.gramDet (zaa dx F x) (zaa dy F x)≠ 0:=
    (zy7 hF).continuousAt.eventually_ne hD
  have hpe: ∀ᶠ x in 𝓝 p,∀ i,0 < Q i (H x):=by
    rw [Filter.eventually_all]
    intro i
    exact (show ContinuousAt (fun x=>Q i (H x)) p from
      (Q i).continuous.continuousAt.comp hH).eventually_const_lt (hpos i)
  have hge: ∀ᶠ x in 𝓝 p,∀ i,Good (zak F x) (ξ i):=by
    rw [Filter.eventually_all]
    intro i
    exact zua hbc continuousAt_const (hgood i)
  have hce: ∀ᶠ x in 𝓝 p,∀ i j,i≠ j→ Good (zak F x) (ξ i + ξ j)∧
      Good (zak F x) (ξ i - ξ j):=by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    rw [Filter.eventually_all]
    intro hij
    exact (zua hbc continuousAt_const (hcross i j hij).1).and
      (zua hbc continuousAt_const (hcross i j hij).2)
  have he:=hde.and (hpe.and (hge.and hce))
  obtain ⟨U,hUs,hU,hpU⟩:=mem_nhds_iff.mp he
  refine ⟨ξ,Q,U,hU,hpU,hdec,fun x hx=> ?_⟩
  obtain ⟨hd,hp,hg,hc⟩:=hUs hx
  exact ⟨zmP (fderiv ℝ F x) hd,hp,hg,hc⟩
end RM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
open SR.SM SR.zai Set Filter
lemma ZjN {F:RField 4} {O:Set Base}
    (hO:IsOpen O) (hF:ContDiffOn ℝ ∞ F O)
    {H:Base→ zae.Tensor} {p:Base} (hp:p∈ O) (hH:ContinuousAt H p)
    (hImm:Function.Injective (fderiv ℝ F p))
    (hB: ∃ v w:Base,zaf F v w p≠ 0)
    (hH0:0 < H p 0) (hHdet:0 < H p 0 * H p 2 - (H p 1)^2):
    ∃ (G:RField 4) (ξ:Fin 3→ Base)
      (Q:Fin 3→ zae.Tensor→L[ℝ] ℝ) (U:Set Base),
      ContDiff ℝ ∞ G∧HasCompactSupport G∧
      IsOpen U∧p∈ U∧U ⊆ O∧EqOn G F U∧
      (∀ A,∑ i,Q i A • zdC (ξ i)=A)∧
      (∀ x∈ U,Function.Injective (fderiv ℝ F x)∧
        (∀ i,0 < Q i (H x))∧(∀ i,Good (zak F x) (ξ i))∧
        (∀ i j,i≠ j→ Good (zak F x) (ξ i + ξ j)∧
          Good (zak F x) (ξ i - ξ j))):=by
  obtain ⟨G,hG,hGc,hGsp,he⟩:=znl hO hF.contMDiffOn hp
  have heir:=he.fderiv_eq (𝕜:=ℝ)
  have hGi:Function.Injective (fderiv ℝ G p):=by rw [heir]; exact hImm
  have hGB: ∃ v w:Base,zaf G v w p≠ 0:=by
    obtain ⟨v,w,hvw⟩:=hB
    exact ⟨v,w,by rwa [(zjC he v w).eq_of_nhds]⟩
  obtain ⟨ξ,Q,V,hV,hpV,hdec,hdata⟩:=ZjM hG.contDiff hH hGi hGB hH0 hHdet
  have hnb: ∀ᶠ x in 𝓝 p,x∈ O∧x∈ V∧G x=F x∧
      fderiv ℝ G x=fderiv ℝ F x∧zak G x=zak F x:=by
    filter_upwards [hO.mem_nhds hp,hV.mem_nhds hpV,he,he.fderiv (𝕜:=ℝ),
      zg8 he] with x hxO hxV hx hd hb
    exact ⟨hxO,hxV,hx,hd,hb⟩
  obtain ⟨U,hUs,hU,hpU⟩:=mem_nhds_iff.mp hnb
  refine ⟨G,ξ,Q,U,hG.contDiff,hGc,hU,hpU,fun x hx=>(hUs hx).1,
    fun x hx=>(hUs hx).2.2.1,hdec,?_⟩
  intro x hx
  obtain ⟨hxO,hxV,he,hd,hb⟩:=hUs hx
  have hh:=hdata x hxV
  rwa [hd,hb] at hh
end RM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zai
open Set Function
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {M:Type} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M]
  {ι:Type} [Fintype ι]
lemma Zw4 (U:ι→ Set M) (hU: ∀ i,IsOpen (U i))
    (hcover:(Set.univ:Set M) ⊆ ⋃ i,U i):
    ∃ ψ:ι→ M→ ℝ,
      (∀ i,ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ (ψ i))∧
      (∀ i,tsupport (ψ i) ⊆ U i)∧
      (∀ i,HasCompactSupport (ψ i))∧
      (∀ i p,0≤ ψ i p)∧(∀ p,∑ i,(ψ i p)^2=1):=by
  classical
  obtain ⟨ρ,hρ⟩:=SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ,E) isClosed_univ U hU hcover
  let σ:M→ ℝ:=fun p=> ∑ i,(ρ i p)^2
  have hsum (p:M): ∑ i,ρ i p=1:=by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ p)
  have hσ (p:M):0 < σ p:=by
    have hnon:0≤ σ p:=Finset.sum_nonneg (fun i _=>sq_nonneg (ρ i p))
    by_contra hn
    have hz:σ p=0:=le_antisymm (not_lt.mp hn) hnon
    have hi: ∀ i,ρ i p=0:=by
      intro i
      have hs:=(Finset.sum_eq_zero_iff_of_nonneg
        (fun j (_:j∈ Finset.univ)=>sq_nonneg (ρ j p))).mp hz i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hs
    have hf:=hsum p
    simp only [hi,Finset.sum_const_zero] at hf
    norm_num at hf
  have hsmoothσ:ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ σ:=by
    exact contMDiff_finsetSum (fun i _=>(ρ i).contMDiff.pow 2)
  have hsmoothsqrt:ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ (fun p=>Real.sqrt (σ p)):=by
    intro p
    exact (Real.contDiffAt_sqrt (hσ p).ne').contMDiffAt.comp p (hsmoothσ p)
  let ψ:ι→ M→ ℝ:=fun i p=>ρ i p / Real.sqrt (σ p)
  have hψsupp (i:ι):tsupport (ψ i) ⊆ tsupport (ρ i):=by
    apply closure_mono
    intro p hp
    simp only [Function.mem_support] at hp ⊢
    exact fun hn=>hp (by simp [ψ,hn])
  refine ⟨ψ,?_,?_,?_,?_,?_⟩
  · intro i
    exact (ρ i).contMDiff.div₀ hsmoothsqrt (fun p=>(Real.sqrt_pos.mpr (hσ p)).ne')
  · intro i
    exact (hψsupp i).trans (hρ i)
  · intro i
    exact (isClosed_tsupport (ψ i)).isCompact
  · intro i p
    exact div_nonneg (ρ.nonneg i p) (Real.sqrt_nonneg _)
  · intro p
    calc
      ∑ i,(ψ i p)^2=(∑ i,(ρ i p)^2) / (Real.sqrt (σ p))^2:=by
        simp only [ψ,div_pow,Finset.sum_div]
      _=σ p / σ p:=by rw [Real.sq_sqrt (hσ p).le]
      _=1:=div_self (hσ p).ne'
end zai
end SR
namespace SR
namespace zai
open Set Function
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {M:Type} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M]
lemma zwr (U:M→ Set M)
    (hU: ∀ p,IsOpen (U p)) (hp: ∀ p,p∈ U p):
    ∃ (t:Finset M) (ψ:t→ M→ ℝ),
      (∀ i,ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ (ψ i))∧
      (∀ i,tsupport (ψ i) ⊆ U i)∧
      (∀ i,HasCompactSupport (ψ i))∧
      (∀ i p,0≤ ψ i p)∧(∀ p,∑ i,(ψ i p)^2=1):=by
  classical
  have hc:(univ:Set M) ⊆ ⋃ p,U p:=fun p _=>mem_iUnion.mpr ⟨p,hp p⟩
  obtain ⟨t,ht⟩:=isCompact_univ.elim_finite_subcover U hU hc
  have hct:(univ:Set M) ⊆ ⋃ i:t,U i:=by
    intro p _
    obtain ⟨i,hi,hpi⟩:=mem_iUnion₂.mp (ht (mem_univ p))
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hpi⟩
  obtain ⟨ψ,hψ⟩:=Zw4 (E:=E) (fun i:t=>U i)
    (fun i=>hU i) hct
  exact ⟨t,ψ,hψ⟩
end zai
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM zai Set Bundle Manifold
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
public structure zpC (F:M→ Space) (H:Base→ zae.Tensor) (p:M) where
  G:RField 4
  ξ:Fin 3→ Base
  Q:Fin 3→ zae.Tensor→L[ℝ] ℝ
  O:Set Base
  V:Set M
  smooth:ContDiff ℝ ∞ G
  compact:HasCompactSupport G
  openO:IsOpen O
  centerO:zbd p∈ O
  subdomain:O ⊆ zeA p
  agrees:EqOn G (zaG F p) O
  openV:IsOpen V
  centerV:p∈ V
  sourceV:V ⊆ (chartAt Plane p).source
  mapsV: ∀ q∈ V,za9 (chartAt Plane p q)∈ O
  decomposition: ∀ A,∑ i,Q i A • zdC (ξ i)=A
  admissible: ∀ x∈ O,Function.Injective (fderiv ℝ (zaG F p) x)∧
    (∀ i,0 < Q i (H x))∧(∀ i,Good (zak (zaG F p) x) (ξ i))∧
    (∀ i j,i≠ j→ Good (zak (zaG F p) x) (ξ i + ξ j)∧
      Good (zak (zaG F p) x) (ξ i - ξ j))
lemma zWw {F:M→ Space} (hF:ContMDiff pM sM ∞ F)
    (p:M) (hImm:Function.Injective (mfderiv pM sM F p))
    (hB: ∃ v w:Base,zaf (zaG F p) v w (zbd p)≠ 0)
    {H:Base→ zae.Tensor} (hH:ContinuousAt H (zbd p))
    (hH0:0 < H (zbd p) 0)
    (hHdet:0 < H (zbd p) 0 * H (zbd p) 2 -
      (H (zbd p) 1)^2):Nonempty (zpC F H p):=by
  obtain ⟨G,ξ,Q,O,hG,hGc,hO,hpO,hsub,heq,hdec,ha⟩:=ZjN
    (zhJ p) (zpX hF p) (zzb p)
    hH (zJO hF p hImm) hB hH0 hHdet
  let V:Set M:=(chartAt Plane p).source ∩
    (chartAt Plane p) ⁻¹' (za9 ⁻¹' O)
  refine ⟨⟨G,ξ,Q,O,V,hG,hGc,hO,hpO,hsub,heq,?_,?_,?_,?_,hdec,ha⟩⟩
  · exact (chartAt Plane p).isOpen_inter_preimage (hO.preimage za9.continuous)
  · refine ⟨mem_chart_source Plane p,?_⟩
    simpa [zbd,pM] using hpO
  · exact fun q hq=>hq.1
  · exact fun q hq=>hq.2
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open Set zai SM RM
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [CompactSpace M]
omit [IsManifold pM ∞ M] [T2Space M] [CompactSpace M] in
lemma zRX (p:M):
    ContinuousOn (ziE p) (chartAt Plane p).source:=
  za9.continuous.comp_continuousOn (chartAt Plane p).continuousOn
omit [IsManifold pM ∞ M] [T2Space M] [CompactSpace M] in
lemma zIF (p:M):ziE p p=zbd p:=by
  simp [ziE,zbd,pM]
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open Set Function Filter zai SM RM zbj
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [CompactSpace M]
omit [IsManifold pM ∞ M] [T2Space M] [CompactSpace M] in
lemma zqL (p:M) {ψ:M→ ℝ}
    (hsource:tsupport ψ ⊆ (chartAt Plane p).source)
    (s:Finset Index) (h:ℝ) (a:Index):
    tsupport (zds p ψ s h a) ⊆
      (ziE p) ⁻¹' tsupport (zd4 s h a):=by
  intro q hq
  have hqψ:=zj8 p ψ s h a hq
  have hc:=(zRX p q (hsource hqψ)).continuousAt
    ((chartAt Plane p).open_source.mem_nhds (hsource hqψ))
  by_contra hn
  have heq:=(notMem_tsupport_iff_eventuallyEq.mp hn).comp_tendsto hc
  have hz:zds p ψ s h a=ᶠ[𝓝 q] 0:=by
    filter_upwards [heq] with x hx
    simp only [zds,Pi.zero_apply,Function.comp_apply] at hx ⊢
    rw [hx,mul_zero]
  exact (notMem_tsupport_iff_eventuallyEq.mpr hz) hq
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM zai Set Filter
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
lemma zzd (p q:M):ccV p q=ziE p q:=rfl
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
open SR.SM SR.zae SR.zdV
open SR.WE Set
open SR.zav (zdo zca)
public def zpM (b:Base→ ℝ) (χ:Base→ Base):Base→ zae.Tensor:=
  fun p=>zcS χ p
    (fun i=>b (χ p) ^ 2 * (zbV i).1 * (zbW i).1)
end RM
end SR
end
section
open scoped ContDiff Convolution
namespace SR
namespace FS
open MeasureTheory ContinuousLinearMap
open JP (Base)
lemma zo4 (r:ℕ):ContDiff ℝ ∞ (kernel r):=
  (Classical.choose_spec (zzA r)).1
lemma zn5 (r:ℕ):HasCompactSupport (kernel r):=
  (Classical.choose_spec (zzA r)).2.1
lemma zLV (r:ℕ):(∫ x,kernel r x)=1:=
  (Classical.choose_spec (zzA r)).2.2.1
lemma zEW (K:Base→ ℝ) {s:ℝ} (hs:0 < s):
    (∫ x,dilate K s x)= ∫ x,K x:=by
  simpa only [monomial,degree,Finset.sum_const_zero,pow_zero,
    Finset.prod_const_one,one_mul] using Zax K (fun _=>0) hs
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
omit [CompleteSpace E] in
lemma zol (r:ℕ) {s:ℝ} (hs:0 < s) {f:Base→ E}
    (hf:LocallyIntegrable f volume):ContDiff ℝ ∞ (smooth r s f):=
  (zmA (zn5 r) hs.ne').contDiff_convolution_left (lsmul ℝ ℝ)
    (zpq (zo4 r) s) hf
end FS
end SR
end
section
open scoped ContDiff
namespace SR
namespace FS
open MeasureTheory
open JP (Base)
lemma ZaK (K:Base→ ℝ) (s:ℝ) (x:Base):
    ‖dilate K s x‖ =dilate (fun y=>‖K y‖) s x:=by
  simp only [dilate,norm_mul,Real.norm_eq_abs,abs_inv,
    abs_of_nonneg (sq_nonneg s)]
lemma ZaP (K:Base→ ℝ) {s:ℝ} (hs:0 < s):
    (∫ x,‖dilate K s x‖)= ∫ x,‖K x‖ :=by
  simp_rw [ZaK]
  exact zEW (fun x=>‖K x‖) hs
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma Zgg (r:ℕ) {s C:ℝ} (hs:0 < s) {f:Base→ E}
    (hf: ∀ x,‖f x‖ ≤ C) (x:Base):
    ‖smooth r s f x‖ ≤ (∫ y,‖kernel r y‖) * C:=by
  have hk:=zmA (zn5 r) hs.ne'
  have hcont:=(zpq (zo4 r) s).continuous
  have hi:=(hcont.integrable_of_hasCompactSupport (μ:=volume) hk).norm.mul_const C
  change ‖∫ y,dilate (kernel r) s y • f (x - y)‖ ≤ _
  calc
    _≤ ∫ y,‖dilate (kernel r) s y‖ * C:=
      norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall fun y=>by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hf (x - y)) (norm_nonneg _))
    _=(∫ y,‖kernel r y‖) * C:=by rw [integral_mul_const,ZaP _ hs]
end FS
end SR
end
section
open scoped ContDiff Convolution
namespace SR
namespace FS
open MeasureTheory ContinuousLinearMap
open JP (Base)
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma zWH (r:ℕ) {s:ℝ} (hs:0 < s) {f:Base→ E}
    (hf:ContDiff ℝ ∞ f) (hfc:HasCompactSupport f) (x:Base):
    fderiv ℝ (smooth r s f) x=smooth r s (fderiv ℝ f) x:=by
  let L:ℝ→L[ℝ] E→L[ℝ] E:=lsmul ℝ ℝ
  have hk:LocallyIntegrable (dilate (kernel r) s) volume:=
    (((zpq (zo4 r) s).continuous).integrable_of_hasCompactSupport
      (zmA (zn5 r) hs.ne')).locallyIntegrable
  have h:=hfc.hasFDerivAt_convolution_right L hk (hf.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)) x
  have heq:((dilate (kernel r) s) ⋆[L.precompR Base,volume] fderiv ℝ f) x=
      smooth r s (fderiv ℝ f) x:=by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun y=>by ext v; rfl)
  exact h.fderiv.trans heq
end FS
end SR
end
section
open scoped ContDiff Convolution
universe u v w
namespace SR
namespace FS
open MeasureTheory ContinuousLinearMap
open JP (Base)
variable {E:Type u} {F:Type v} {H:Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
lemma Zrq (L:E→L[ℝ] F→L[ℝ] H) (n:ℕ)
    {f:Base→ E} (hf:ContDiff ℝ ∞ f) (hfc:HasCompactSupport f)
    {g:Base→ F} (hg:Continuous g) {C:ℝ} (hb: ∀ x,‖g x‖ ≤ C) (x:Base):
    ‖iteratedFDeriv ℝ n (f ⋆[L,volume] g) x‖ ≤
      ‖L‖ * (∫ y,‖iteratedFDeriv ℝ n f y‖) * C:=by
  have hC:0≤ C:=(norm_nonneg (g 0)).trans (hb 0)
  induction n generalizing E H with
  | zero=>
    simp only [norm_iteratedFDeriv_zero]
    have hi:=(hf.continuous.integrable_of_hasCompactSupport (μ:=volume) hfc).norm
    change ‖∫ y,L (f y) (g (x - y))‖ ≤ _
    calc
      _≤ ∫ y,‖L‖ * ‖f y‖ * C:=by
        apply norm_integral_le_of_norm_le ((hi.const_mul ‖L‖).mul_const C)
        exact Filter.Eventually.of_forall fun y=>
          (L.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_left (hb (x - y))
            (mul_nonneg (norm_nonneg L) (norm_nonneg (f y))))
      _=_:=by rw [integral_mul_const,integral_const_mul]
  | succ n ih=>
    rw [← norm_iteratedFDeriv_fderiv]
    have heq:fderiv ℝ (f ⋆[L,volume] g)=
        (fderiv ℝ f ⋆[L.precompL Base,volume] g):=by
      funext y
      exact (hfc.hasFDerivAt_convolution_left L (hf.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)) hg.locallyIntegrable y).fderiv
    rw [heq]
    have h:=ih (L.precompL Base) (hf.fderiv_right (m:= ∞) (by simp))
      (hfc.fderiv ℝ)
    simp_rw [norm_iteratedFDeriv_fderiv] at h
    apply h.trans
    gcongr
    exact L.norm_precompL_le Base
end FS
end SR
end
section
open scoped ContDiff Convolution
namespace SR
namespace FS
open MeasureTheory ContinuousLinearMap
open JP (Base)
lemma ZFI {K:Base→ ℝ} (hK:ContDiff ℝ ∞ K)
    {s:ℝ} (hs:0 < s) (n:ℕ) (x:Base):
    ‖iteratedFDeriv ℝ n (dilate K s) x‖ =
      (s ^ 2)⁻¹ * (s ^ n)⁻¹ * ‖iteratedFDeriv ℝ n K (s⁻¹ • x)‖ :=by
  have heq:dilate K s=(s ^ 2)⁻¹ • (fun y:Base=>K (s⁻¹ • y)):=rfl
  have hc:ContDiff ℝ (n:ℕ∞ω) (fun y:Base=>K (s⁻¹ • y)):=
    (hK.comp (contDiff_id.const_smul s⁻¹)).of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)
  rw [heq,iteratedFDeriv_const_smul_apply (f:=fun y:Base=>K (s⁻¹ • y)) hc.contDiffAt]
  rw [congrFun (iteratedFDeriv_comp_const_smul s⁻¹ (hK.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top))) x]
  simp only [norm_smul,Real.norm_eq_abs,abs_inv,abs_pow,
    abs_of_pos hs,inv_pow]
  ring
lemma ZBP {K:Base→ ℝ} (hK:ContDiff ℝ ∞ K)
    {s:ℝ} (hs:0 < s) (n:ℕ):
    (∫ x,‖iteratedFDeriv ℝ n (dilate K s) x‖)=
      (s ^ n)⁻¹ * ∫ x,‖iteratedFDeriv ℝ n K x‖ :=by
  have hdim:Module.finrank ℝ Base=2:=by simp [Base]
  simp_rw [ZFI hK hs]
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume
      (fun x=>‖iteratedFDeriv ℝ n K x‖) hs.le,hdim,smul_eq_mul]
  field_simp
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma ZRL (r n:ℕ) {s C:ℝ} (hs:0 < s)
    {f:Base→ E} (hf:Continuous f) (hb: ∀ x,‖f x‖ ≤ C) (x:Base):
    ‖iteratedFDeriv ℝ n (smooth r s f) x‖ ≤
      (s ^ n)⁻¹ * (∫ y,‖iteratedFDeriv ℝ n (kernel r) y‖) * C:=by
  have hC:0≤ C:=(norm_nonneg (f 0)).trans (hb 0)
  have h:=Zrq (lsmul ℝ ℝ)
    n (zpq (zo4 r) s) (zmA (zn5 r) hs.ne') hf hb x
  change ‖iteratedFDeriv ℝ n (smooth r s f) x‖ ≤ _ at h
  apply h.trans
  rw [ZBP (zo4 r) hs]
  calc
    _≤ 1 * ((s ^ n)⁻¹ * ∫ y,‖iteratedFDeriv ℝ n (kernel r) y‖) * C:=by
      gcongr
      exact opNorm_lsmul_le
    _=_:=by rw [one_mul]
end FS
end SR
end
section
open scoped ContDiff
namespace SR
namespace FS
open MeasureTheory
open JP (Base)
public def zmL (K:Base→ ℝ):ℝ:= ∫ x,‖K x‖ * ‖x‖
lemma ZyP (K:Base→ ℝ):0≤ zmL K:=
  integral_nonneg fun _x=>mul_nonneg (norm_nonneg _) (norm_nonneg _)
lemma ZyO (K:Base→ ℝ) {s:ℝ} (hs:0 < s):
    zmL (dilate K s)=s * zmL K:=by
  have hdim:Module.finrank ℝ Base=2:=by simp [Base]
  have hn (x:Base):‖x‖ =s * ‖s⁻¹ • x‖ :=by
    rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos hs]
    field_simp
  have heq:(fun x=>‖dilate K s x‖ * ‖x‖)=
      fun x=>(s / s ^ 2) * ((fun y=>‖K y‖ * ‖y‖) (s⁻¹ • x)):=by
    funext x
    rw [hn x,ZaK]
    unfold dilate
    ring
  unfold zmL
  rw [heq,integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume (fun x=>‖K x‖ * ‖x‖) hs.le]
  rw [hdim,smul_eq_mul]
  field_simp
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
lemma ZR0 (r:ℕ) {s C:ℝ} (hs:0 < s)
    {f:Base→ E} (hf:ContDiff ℝ ∞ f)
    (hb: ∀ x,‖fderiv ℝ f x‖ ≤ C) (x:Base):
    ‖f x - smooth r s f x‖ ≤ s * zmL (kernel r) * C:=by
  let K:=dilate (kernel r) s
  have hk:HasCompactSupport K:=zmA (zn5 r) hs.ne'
  have hkc:Continuous K:=(zpq (zo4 r) s).continuous
  have hi₁:Integrable (fun y=>K y • f x):=by
    exact ((hkc.smul continuous_const).integrable_of_hasCompactSupport
      (hk.smul_right (f':=fun _=>f x)))
  have hi₂:Integrable (fun y=>K y • f (x - y)):=by
    exact ((hkc.smul (hf.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (hk.smul_right (f':=fun y=>f (x - y))))
  have heq:f x - smooth r s f x= ∫ y,K y • (f x - f (x - y)):=by
    simp_rw [smul_sub]
    rw [integral_sub hi₁ hi₂,integral_smul_const]
    change f x - smooth r s f x=(∫ y,dilate (kernel r) s y) • f x - smooth r s f x
    rw [zEW _ hs,zLV,one_smul]
  have him:Integrable (fun y=>‖K y‖ * ‖y‖ * C):=by
    exact ((hkc.norm.mul continuous_norm).integrable_of_hasCompactSupport
      (hk.norm.mul_right (f':=fun y=>‖y‖))).mul_const C
  rw [heq]
  calc
    _≤ ∫ y,‖K y‖ * ‖y‖ * C:=by
      apply norm_integral_le_of_norm_le him
      exact Filter.Eventually.of_forall fun y=>by
        rw [norm_smul]
        have h:=Convex.norm_image_sub_le_of_norm_fderiv_le
          (s:=Set.univ) (fun z _=>hf.differentiable (by simp) z)
          (fun z _=>hb z) convex_univ (Set.mem_univ (x - y)) (Set.mem_univ x)
        have hd:‖f x - f (x - y)‖ ≤ C * ‖y‖ :=by
          simpa only [sub_sub_cancel] using h
        nlinarith [mul_le_mul_of_nonneg_left hd (norm_nonneg (K y))]
    _=zmL K * C:=by rw [integral_mul_const]; rfl
    _=s * zmL (kernel r) * C:=by rw [ZyO _ hs]
end FS
end SR
end
section
open scoped ContDiff
namespace SR
namespace FS
open MeasureTheory
open JP (Base)
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma ZRE (r:ℕ) {s:ℝ} (hs:0 < s) {f:Base→ E}
    (hfc:HasCompactSupport f):HasCompactSupport (smooth r s f):=
  (zmA (zn5 r) hs.ne').convolution (ContinuousLinearMap.lsmul ℝ ℝ) hfc
lemma zlx {s:ℝ} (hs:0 < s) (n:ℕ) {f:Base→ E}
    (hf:ContDiff ℝ ∞ f):ContDiff ℝ ∞ (residual s n f):=by
  induction n with
  | zero=>exact hf
  | succ n ih=>exact ih.sub (zol 0 hs ih.continuous.locallyIntegrable)
lemma zOs {s:ℝ} (hs:0 < s) (n:ℕ) {f:Base→ E}
    (hfc:HasCompactSupport f):HasCompactSupport (residual s n f):=by
  induction n with
  | zero=>exact hfc
  | succ n ih=>exact ih.sub (ZRE 0 hs ih)
lemma zEd {s:ℝ} (hs:0 < s) (n:ℕ) {f:Base→ E}
    (hf:ContDiff ℝ ∞ f) (hfc:HasCompactSupport f):
    fderiv ℝ (residual s n f)=residual s n (fderiv ℝ f):=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    funext x
    have hr:=zlx hs n hf
    change fderiv ℝ (residual s n f - smooth 0 s (residual s n f)) x=_
    rw [fderiv_sub (hr.differentiable (by simp) x)
      ((zol 0 hs hr.continuous.locallyIntegrable).differentiable (by simp) x)]
    rw [zWH 0 hs hr (zOs hs n hfc),ih]
    rfl
end FS
end SR
end
section
open scoped ContDiff
namespace SR
namespace FS
open MeasureTheory
open JP (Base)
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
lemma ZO9 {s C:ℝ} (hs:0 < s) (n:ℕ)
    {f:Base→ E} (hf:ContDiff ℝ ∞ f) (hfc:HasCompactSupport f)
    (hb: ∀ x,‖iteratedFDeriv ℝ n f x‖ ≤ C) (x:Base):
    ‖residual s n f x‖ ≤ (s * zmL (kernel 0)) ^ n * C:=by
  induction n generalizing E x with
  | zero=>simpa only [residual,pow_zero,one_mul,norm_iteratedFDeriv_zero] using hb x
  | succ n ih=>
    have hb': ∀ y,‖fderiv ℝ (residual s n f) y‖ ≤
        (s * zmL (kernel 0)) ^ n * C:=by
      intro y
      rw [zEd hs n hf hfc]
      apply ih (hf.fderiv_right (m:= ∞) (by simp)) (hfc.fderiv ℝ) (x:=y)
      intro z
      rw [norm_iteratedFDeriv_fderiv]
      exact hb z
    have h:=ZR0 0 hs (zlx hs n hf) hb' x
    change ‖residual s n f x - smooth 0 s (residual s n f) x‖ ≤ _
    apply h.trans_eq
    rw [pow_succ]
    ring
lemma ZCj {s C:ℝ} (hs:0 < s) (n m:ℕ)
    {f:Base→ E} (hf:ContDiff ℝ ∞ f) (hfc:HasCompactSupport f)
    (hb: ∀ x,‖iteratedFDeriv ℝ (n + m) f x‖ ≤ C) (x:Base):
    ‖iteratedFDeriv ℝ m (residual s n f) x‖ ≤
      (s * zmL (kernel 0)) ^ n * C:=by
  induction m generalizing E with
  | zero=>
    rw [norm_iteratedFDeriv_zero]
    exact ZO9 hs n hf hfc (by simpa only [Nat.add_zero] using hb) x
  | succ m ih=>
    rw [← norm_iteratedFDeriv_fderiv,zEd hs n hf hfc]
    apply ih (hf.fderiv_right (m:= ∞) (by simp)) (hfc.fderiv ℝ)
    intro y
    rw [norm_iteratedFDeriv_fderiv]
    rw [Nat.add_assoc]
    exact hb y
end FS
end SR
end
section
open scoped ContDiff
namespace SR
namespace FS
open MeasureTheory
open JP (Base)
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma ZeD {s C:ℝ} (hs:0 < s) (n:ℕ)
    {f:Base→ E} (hb: ∀ x,‖f x‖ ≤ C) (x:Base):
    ‖residual s n f x‖ ≤ (1 + ∫ y,‖kernel 0 y‖) ^ n * C:=by
  induction n generalizing x with
  | zero=>simpa only [residual,pow_zero,one_mul] using hb x
  | succ n ih=>
    change ‖residual s n f x - smooth 0 s (residual s n f) x‖ ≤ _
    calc
      _≤ ‖residual s n f x‖ + ‖smooth 0 s (residual s n f) x‖ :=norm_sub_le _ _
      _≤ (1 + ∫ y,‖kernel 0 y‖) ^ n * C +
          (∫ y,‖kernel 0 y‖) * ((1 + ∫ y,‖kernel 0 y‖) ^ n * C):=
        add_le_add (ih x) (Zgg 0 hs ih x)
      _=_:=by rw [pow_succ]; ring
lemma zEG {s C:ℝ} (hs:0 < s) (n m:ℕ)
    {f:Base→ E} (hf:ContDiff ℝ ∞ f) (hfc:HasCompactSupport f)
    (hb: ∀ x,‖iteratedFDeriv ℝ m f x‖ ≤ C) (x:Base):
    ‖iteratedFDeriv ℝ m (residual s n f) x‖ ≤
      (1 + ∫ y,‖kernel 0 y‖) ^ n * C:=by
  induction m generalizing E with
  | zero=>
    simp only [norm_iteratedFDeriv_zero] at hb ⊢
    exact ZeD hs n hb x
  | succ m ih=>
    rw [← norm_iteratedFDeriv_fderiv,zEd hs n hf hfc]
    apply ih (hf.fderiv_right (m:= ∞) (by simp)) (hfc.fderiv ℝ)
    intro y
    rw [norm_iteratedFDeriv_fderiv]
    exact hb y
end FS
end SR
end
section
open scoped ContDiff
namespace SR
namespace FS
open MeasureTheory
open JP (Base)
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma zp9 (n:ℕ) (s:ℝ) (f:Base→ E):
    zd3 n s f=f - residual s n f:=by
  induction n with
  | zero=>simp [zd3,residual]
  | succ n ih=>
    unfold zd3 at ih ⊢
    rw [Finset.sum_range_succ,ih]
    funext x
    simp only [Pi.sub_apply,Pi.add_apply,residual]
    abel
lemma zr1 (n:ℕ) {s:ℝ} (hs:0 < s)
    {f:Base→ E} (hf:ContDiff ℝ ∞ f):ContDiff ℝ ∞ (zd3 n s f):=by
  rw [zp9]
  exact hf.sub (zlx hs n hf)
lemma Zxr (n:ℕ) {s:ℝ} (hs:0 < s)
    {f:Base→ E} (hf:ContDiff ℝ ∞ f) (hfc:HasCompactSupport f):
    fderiv ℝ (zd3 n s f)=zd3 n s (fderiv ℝ f):=by
  rw [zp9,zp9]
  funext x
  rw [fderiv_sub (hf.differentiable (by simp) x)
    ((zlx hs n hf).differentiable (by simp) x),
    zEd hs n hf hfc]
  rfl
end FS
end SR
end
section
open scoped ContDiff
namespace SR
namespace FS
open MeasureTheory
open JP (Base)
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma zK8 (n m:ℕ) {s C:ℝ} (hs:0 < s)
    {f:Base→ E} (hf:ContDiff ℝ ∞ f) (hfc:HasCompactSupport f)
    (hb: ∀ x,‖iteratedFDeriv ℝ m f x‖ ≤ C) (x:Base):
    ‖iteratedFDeriv ℝ m (zd3 n s f) x‖ ≤
      (1 + (1 + ∫ y,‖kernel 0 y‖) ^ n) * C:=by
  rw [zp9,iteratedFDeriv_sub_apply
    ((hf.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt)
    (((zlx hs n hf).of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt)]
  calc
    _≤ ‖iteratedFDeriv ℝ m f x‖ + ‖iteratedFDeriv ℝ m (residual s n f) x‖ :=norm_sub_le _ _
    _≤ C + (1 + ∫ y,‖kernel 0 y‖) ^ n * C:=
      add_le_add (hb x) (zEG hs n m hf hfc hb x)
    _=_:=by ring
public def zoY (n m:ℕ):ℝ:=
  ∑ i∈ Finset.range n,(∫ y,‖iteratedFDeriv ℝ m (kernel 0) y‖) *
    (1 + ∫ y,‖kernel 0 y‖) ^ i
lemma zLp (n m:ℕ):0≤ zoY n m:=by
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (integral_nonneg fun _=>norm_nonneg _)
    (pow_nonneg (add_nonneg zero_le_one (integral_nonneg fun _=>norm_nonneg _)) _)
lemma zWW (n m:ℕ) {s C:ℝ} (hs:0 < s)
    {f:Base→ E} (hf:ContDiff ℝ ∞ f) (hb: ∀ x,‖f x‖ ≤ C) (x:Base):
    ‖iteratedFDeriv ℝ m (zd3 n s f) x‖ ≤
      (s ^ m)⁻¹ * zoY n m * C:=by
  unfold zd3
  rw [iteratedFDeriv_sum_apply (fun i _=>
    ((zol 0 hs (zlx hs i hf).continuous.locallyIntegrable).of_le
      (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt)]
  calc
    _≤ ∑ i∈ Finset.range n,‖iteratedFDeriv ℝ m (smooth 0 s (residual s i f)) x‖ :=
      norm_sum_le _ _
    _≤ ∑ i∈ Finset.range n,(s ^ m)⁻¹ *
        ((∫ y,‖iteratedFDeriv ℝ m (kernel 0) y‖) *
          (1 + ∫ y,‖kernel 0 y‖) ^ i) * C:=by
      apply Finset.sum_le_sum
      intro i _
      have h:=ZRL 0 m hs (zlx hs i hf).continuous
        (fun y=>ZeD hs i hb y) x
      simpa only [mul_assoc,mul_left_comm,mul_comm] using h
    _=_:=by rw [← Finset.sum_mul,← Finset.mul_sum]; rfl
lemma ZxO (n q m:ℕ) {s C:ℝ} (hs:0 < s)
    {f:Base→ E} (hf:ContDiff ℝ ∞ f) (hfc:HasCompactSupport f)
    (hb: ∀ x,‖iteratedFDeriv ℝ q f x‖ ≤ C) (x:Base):
    ‖iteratedFDeriv ℝ (q + m) (zd3 n s f) x‖ ≤
      (s ^ m)⁻¹ * zoY n m * C:=by
  induction q generalizing E with
  | zero=>
    rw [Nat.zero_add]
    simp only [norm_iteratedFDeriv_zero] at hb
    exact zWW n m hs hf hb x
  | succ q ih=>
    rw [show q + 1 + m=(q + m) + 1 by omega,← norm_iteratedFDeriv_fderiv,
      Zxr n hs hf hfc]
    apply ih (hf.fderiv_right (m:= ∞) (by simp)) (hfc.fderiv ℝ)
    intro y
    rw [norm_iteratedFDeriv_fderiv]
    exact hb y
end FS
end SR
end
section
open scoped ContDiff
namespace SR
namespace FS
open MeasureTheory
open JP (Base)
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma ZO5 (s:ℝ) (n m:ℕ) (f:Base→ E):
    residual s (n + m) f=residual s n (residual s m f):=by
  induction n with
  | zero=>simp only [Nat.zero_add,residual]
  | succ n ih=>
    rw [show n + 1 + m=(n + m) + 1 by omega]
    simp only [residual,ih]
lemma zrW (n:ℕ) (s:ℝ) (f:Base→ E):
    f - zd3 n s f=residual s n f:=by
  rw [zp9]
  abel
public def zkt (r j:ℕ):ℝ:=
  (1 + ∫ y,‖kernel 0 y‖) ^ j * zmL (kernel 0) ^ (r - j)
lemma zyy (r j:ℕ):0≤ zkt r j:=
  mul_nonneg
    (pow_nonneg (add_nonneg zero_le_one (integral_nonneg fun _=>norm_nonneg _)) _)
    (pow_nonneg (ZyP _) _)
variable [CompleteSpace E]
lemma zWV (r q j:ℕ) (hj:j≤ r)
    {s C:ℝ} (hs:0 < s) {f:Base→ E}
    (hf:ContDiff ℝ ∞ f) (hfc:HasCompactSupport f)
    (hb: ∀ x,‖iteratedFDeriv ℝ (q + r) f x‖ ≤ C) (x:Base):
    ‖iteratedFDeriv ℝ (q + j) (f - zd3 r s f) x‖ ≤
      zkt r j * s ^ (r - j) * C:=by
  rw [zrW]
  have heq:residual s r f=residual s j (residual s (r - j) f):=by
    rw [← ZO5,Nat.add_sub_of_le hj]
  rw [heq]
  have hb': ∀ y,‖iteratedFDeriv ℝ (q + j) (residual s (r - j) f) y‖ ≤
      (s * zmL (kernel 0)) ^ (r - j) * C:=by
    intro y
    apply ZCj hs (r - j) (q + j) hf hfc
    intro z
    rw [show r - j + (q + j)=q + r by omega]
    exact hb z
  have h:=zEG hs j (q + j)
    (zlx hs (r - j) hf) (zOs hs (r - j) hfc) hb' x
  apply h.trans_eq
  unfold zkt
  rw [mul_pow]
  ring
end FS
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zai
open SR.SM SR.RM SR.zae Set
lemma zqg {n:ℕ} {B:Fin 3→ RVec n} {ξ:Base} {w:ℝ}
    (hw:w≠ 0) (h:Good B ξ):Good B (w • ξ):=by
  constructor
  · exact smul_ne_zero hw h.1
  · have he:(-(w • ξ).2,(w • ξ).1)=w • (-ξ.2,ξ.1):=by ext <;> simp
    rw [he,zu4]
    exact smul_ne_zero (pow_ne_zero 2 hw) h.2
lemma zP9 {X:Type} [TopologicalSpace X] {n:ℕ}
    {K:Set X} (hK:IsCompact K) {B:X→ Fin 3→ RVec n} {ξ υ:X→ Base}
    (hB:Continuous B) (hξ:Continuous ξ) (hυ:Continuous υ)
    (hgood: ∀ p∈ K,Good (B p) (ξ p)):
    ∃ ε:ℝ,0 < ε∧ ∀ t:ℝ,|t| < ε→ ∀ p∈ K,Good (B p) (ξ p + t • υ p):=by
  let U:Set (X × ℝ):={z | Good (B z.1) (ξ z.1 + z.2 • υ z.1)}
  have hU:IsOpen U:=zz0 (hB.comp continuous_fst)
    ((hξ.comp continuous_fst).add (continuous_snd.smul (hυ.comp continuous_fst)))
  have hKU:K ×ˢ ({0}:Set ℝ) ⊆ U:=by
    rintro ⟨p,t⟩ ⟨hp,ht⟩
    simp only [mem_singleton_iff] at ht
    subst t
    simpa [U] using hgood p hp
  obtain ⟨V,W,hV,hW,hKV,h0W,hprod⟩:=
    generalized_tube_lemma hK isCompact_singleton hU hKU
  obtain ⟨ε,hε,heW⟩:=Metric.isOpen_iff.mp hW 0 (h0W (by simp))
  refine ⟨ε,hε,fun t ht p hp=> ?_⟩
  change (p,t)∈ U
  apply hprod ⟨hKV hp,heW ?_⟩
  simpa [Metric.mem_ball,Real.dist_eq] using ht
lemma zWs {ι:Type} [Fintype ι]
    {X:ι→ Type} [∀ i,TopologicalSpace (X i)] [∀ i,CompactSpace (X i)]
    {n:ℕ} (B: ∀ i,X i→ Fin 3→ RVec n) (ξ υ: ∀ i,X i→ Base)
    (hB: ∀ i,Continuous (B i)) (hξ: ∀ i,Continuous (ξ i))
    (hυ: ∀ i,Continuous (υ i)) (hgood: ∀ i p,Good (B i p) (ξ i p))
    (c:ι→ ℝ):
    ∃ w:ℝ,0 < w∧ ∀ i p,
      Good (B i p) (w • ξ i p + c i • υ i p)∧
      Good (B i p) (w • ξ i p - c i • υ i p):=by
  classical
  have hsmall: ∀ i,∃ ε:ℝ,0 < ε∧ ∀ t:ℝ,|t| < ε→ ∀ p,
      Good (B i p) (ξ i p + t • υ i p):=by
    intro i
    obtain ⟨ε,hε,ht⟩:=zP9 (K:=univ) isCompact_univ
      (hB i) (hξ i) (hυ i) (fun p _=>hgood i p)
    exact ⟨ε,hε,fun t htp p=>ht t htp p (mem_univ p)⟩
  choose ε hε hsmall using hsmall
  let w:=1 + ∑ i,|c i| / ε i
  have hw:0 < w:=by
    dsimp [w]
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _=>div_nonneg (abs_nonneg _) (hε i).le)
  have hc: ∀ i,|c i / w| < ε i:=by
    intro i
    have hsum:=Finset.single_le_sum (fun j (_:j∈ (Finset.univ:Finset ι))=>
      div_nonneg (abs_nonneg (c j)) (hε j).le) (Finset.mem_univ i)
    have hb: |c i| / ε i < w:=by dsimp [w]; linarith
    rw [abs_div,abs_of_pos hw,div_lt_iff₀ hw]
    have ht:=(div_lt_iff₀ (hε i)).mp hb
    nlinarith
  refine ⟨w,hw,fun i p=>⟨?_,?_⟩⟩
  · have hg:=zqg hw.ne' (hsmall i (c i / w) (hc i) p)
    convert hg using 1
    rw [smul_add,smul_smul,mul_div_cancel₀ _ hw.ne']
  · have hg:=zqg hw.ne' (hsmall i (-(c i / w)) (by simpa using hc i) p)
    convert hg using 1
    rw [smul_add,smul_smul]
    simp only [mul_neg,mul_div_cancel₀ _ hw.ne',neg_smul,sub_eq_add_neg]
end zai
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zai
open SM RM zae Set
lemma ZoS {X ι:Type} [TopologicalSpace X]
    {K:Set X} (hK:IsCompact K) (f:ι→ X→ ℝ)
    (hf: ∀ i,Continuous (f i)) (hpos: ∀ x∈ K,∃ i,0 < f i x):
    ∃ (s:Finset ι) (ε:ℝ),0 < ε∧ ∀ x∈ K,∃ i∈ s,ε < f i x:=by
  classical
  choose i hi using fun x:K=>hpos x x.property
  let d (p:K):ℝ:=f (i p) p / 2
  have hd (p:K):0 < d p:=half_pos (hi p)
  let U (p:K):Set X:={x | d p < f (i p) x}
  have hU (p:K):IsOpen (U p):=isOpen_lt continuous_const (hf (i p))
  have hcover:K ⊆ ⋃ p:K,U p:=by
    intro x hx
    apply mem_iUnion.mpr
    refine ⟨⟨x,hx⟩,?_⟩
    change f (i ⟨x,hx⟩) x / 2 < f (i ⟨x,hx⟩) x
    linarith [hi ⟨x,hx⟩]
  obtain ⟨t,ht⟩:=hK.elim_finite_subcover U hU hcover
  by_cases htn:t.Nonempty
  · let ε:ℝ:=t.inf' htn d
    have hε:0 < ε:=(Finset.lt_inf'_iff htn).mpr (fun p _=>hd p)
    refine ⟨t.image i,ε,hε,?_⟩
    intro x hx
    obtain ⟨p,hp,hxp⟩:=mem_iUnion₂.mp (ht hx)
    refine ⟨i p,Finset.mem_image.mpr ⟨p,hp,rfl⟩,?_⟩
    exact lt_of_le_of_lt (Finset.inf'_le d hp) hxp
  · refine ⟨∅,1,zero_lt_one,?_⟩
    intro x hx
    obtain ⟨p,hp,_⟩:=mem_iUnion₂.mp (ht hx)
    exact (htn ⟨p,hp⟩).elim
public abbrev zvC (n:ℕ):=(Fin 3→ RVec n) × zae.Tensor
public def zaT.margin {n:ℕ} (P:zaT) (z:zvC n):ℝ:=
  Finset.univ.inf' Finset.univ_nonempty (fun i:Fin 3=>
    min (P.Q i z.2) ‖zaF z.1 (-(P.ξ i).2,(P.ξ i).1)‖)
lemma zaT.zZ2 {n:ℕ} (P:zaT) (z:zvC n) (ε:ℝ):
    ε < P.margin z↔ ∀ i,ε < P.Q i z.2∧
      ε < ‖zaF z.1 (-(P.ξ i).2,(P.ξ i).1)‖ :=by
  simp [zaT.margin,Finset.lt_inf'_iff,lt_min_iff]
lemma zaT.ZEt {n:ℕ} (P:zaT):
    Continuous (P.margin (n:=n)):=by
  apply Continuous.finset_inf'_apply
  intro i _
  exact ((P.Q i).continuous.comp continuous_snd).min
    (ztH.comp (continuous_fst.prodMk continuous_const)).norm
lemma ZKR {n:ℕ} {z:zvC n}
    (hB:z.1≠ 0) (hH0:0 < z.2 0) (hdet:0 < z.2 0 * z.2 2 - (z.2 1)^2):
    ∃ P:zaT,0 < P.margin z:=by
  obtain ⟨ξ,Q,hdec,hpos,hgood,_⟩:=zuP hB hH0 hdet
  let P:zaT:=⟨ξ,Q,hdec,fun i=>(hgood i).1⟩
  refine ⟨P,(P.zZ2 z 0).mpr (fun i=> ?_)⟩
  exact ⟨hpos i,norm_pos_iff.mpr (hgood i).2⟩
lemma Zpu {n:ℕ} {K:Set (zvC n)}
    (hK:IsCompact K)
    (hB: ∀ z∈ K,z.1≠ 0)
    (hH0: ∀ z∈ K,0 < z.2 0)
    (hdet: ∀ z∈ K,0 < z.2 0 * z.2 2 - (z.2 1)^2):
    ∃ (s:Finset zaT) (ε:ℝ),0 < ε∧ ∀ z∈ K,
      ∃ P∈ s,∀ i,ε < P.Q i z.2∧
        ε < ‖zaF z.1 (-(P.ξ i).2,(P.ξ i).1)‖ :=by
  obtain ⟨s,ε,hε,hs⟩:=ZoS hK
    (fun P:zaT=>P.margin) (fun P=>P.ZEt)
    (fun z hz=>ZKR (hB z hz) (hH0 z hz) (hdet z hz))
  refine ⟨s,ε,hε,fun z hz=> ?_⟩
  obtain ⟨P,hP,hpm⟩:=hs z hz
  exact ⟨P,hP,(P.zZ2 z ε).mp hpm⟩
end zai
end SR
namespace SR
namespace zai
open SM RM zae Set
lemma zxI {n:ℕ} (B:Fin 3→ RVec n) (v:Base) (a:ℝ):
    zaF (a • B) v=a • zaF B v:=by
  ext i
  simp only [zaF,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring
lemma ZGJ {n:ℕ} {T:Set zae.Tensor}
    (hT:IsCompact T) (hT0: ∀ H∈ T,0 < H 0)
    (hTd: ∀ H∈ T,0 < H 0 * H 2 - (H 1)^2):
    ∃ (s:Finset zaT) (ε:ℝ),0 < ε∧
      ∀ (B:Fin 3→ RVec n) (H:zae.Tensor),B≠ 0→ H∈ T→
      ∃ P∈ s,∀ i,ε < P.Q i H∧
        ε * ‖B‖ < ‖zaF B (-(P.ξ i).2,(P.ξ i).1)‖ :=by
  let K:Set (zvC n):=Metric.sphere 0 1 ×ˢ T
  have hK:IsCompact K:=(isCompact_sphere (0:Fin 3→ RVec n) 1).prod hT
  have hnorm (z:zvC n) (hz:z∈ K):‖z.1‖ =1:=by
    simpa [Metric.mem_sphere,dist_zero_right] using hz.1
  obtain ⟨s,ε,hε,hs⟩:=Zpu hK
    (fun z hz=>norm_ne_zero_iff.mp (by rw [hnorm z hz]; norm_num))
    (fun z hz=>hT0 z.2 hz.2) (fun z hz=>hTd z.2 hz.2)
  refine ⟨s,ε,hε,fun B H hB hH=> ?_⟩
  have hn:0 < ‖B‖ :=norm_pos_iff.mpr hB
  have hunit:‖(‖B‖⁻¹:ℝ) • B‖ =1:=by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hn,inv_mul_cancel₀ hn.ne']
  have hz:((‖B‖⁻¹:ℝ) • B,H)∈ K:=
    ⟨by simpa [Metric.mem_sphere,dist_zero_right] using hunit,hH⟩
  obtain ⟨P,hPs,hP⟩:=hs _ hz
  refine ⟨P,hPs,fun i=>⟨(hP i).1,?_⟩⟩
  have hi:=(hP i).2
  simp only [zxI,norm_smul,Real.norm_eq_abs,
    abs_inv,abs_of_pos hn] at hi
  have ht:=mul_lt_mul_of_pos_right hi hn
  simpa only [mul_assoc,mul_comm,mul_left_comm,mul_inv_cancel₀ hn.ne',mul_one,one_mul] using ht
end zai
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zai
open SM RM
lemma zVV {ε a:ℝ} (ha:1≤ a) (haε:1 < ε * a)
    {i j:ℕ} (hij:i < j): |a^i / a^j| < ε:=by
  have ha0:0 < a:=lt_of_lt_of_le zero_lt_one ha
  have hp:a^(i+1)≤ a^j:=pow_le_pow_right₀ ha hij
  have ht:a^i / a^j≤ 1 / a:=by
    rw [div_le_div_iff₀ (pow_pos ha0 j) ha0]
    simpa [pow_succ] using hp
  have hε:1 / a < ε:=by
    rw [div_lt_iff₀ ha0]
    exact haε
  rw [abs_of_pos (div_pos (pow_pos ha0 i) (pow_pos ha0 j))]
  exact ht.trans_lt hε
end zai
end SR
namespace SR
namespace zai
open SM RM Set Metric
lemma Zir {n:ℕ} {ε C:ℝ} (hε:0 < ε):
    ∃ δ:ℝ,0 < δ∧ ∀ (B:Fin 3→ RVec n) (ξ υ:Base),
      ‖B‖ =1→ ‖ξ‖ ≤ C→ ‖υ‖ ≤ C→
      ε≤ ‖zaF B (-ξ.2,ξ.1)‖ →
      ∀ t:ℝ,|t| < δ→ Good B (ξ+t • υ):=by
  let K₀:Set ((Fin 3→ RVec n) × Base):=
    (sphere 0 1 ×ˢ closedBall 0 C) ∩
      {p | ε≤ ‖zaF p.1 (-p.2.2,p.2.1)‖}
  have hc:Continuous (fun p:(Fin 3→ RVec n) × Base=>
      zaF p.1 (-p.2.2,p.2.1)):=
    ztH.comp
      (continuous_fst.prodMk ((continuous_snd.snd.neg).prodMk continuous_snd.fst))
  have hK₀:IsCompact K₀:=((isCompact_sphere _ _).prod (isCompact_closedBall _ _)).inter_right
    (isClosed_le continuous_const hc.norm)
  let K:Set (((Fin 3→ RVec n) × Base) × Base):=K₀ ×ˢ closedBall 0 C
  have hgood (p:((Fin 3→ RVec n) × Base) × Base) (hp:p∈ K):Good p.1.1 p.1.2:=by
    have hn:zaF p.1.1 (-p.1.2.2,p.1.2.1)≠ 0:=
      norm_pos_iff.mp (hε.trans_le hp.1.2)
    refine ⟨?_,hn⟩
    intro hz
    apply hn
    simp [hz,zaF]
  obtain ⟨δ,hδ,hd⟩:=zP9 (K:=K)
    (hK₀.prod (isCompact_closedBall _ _)) continuous_fst.fst continuous_fst.snd continuous_snd hgood
  refine ⟨δ,hδ,fun B ξ υ hB hξ hυ hm t ht=>hd t ht ((B,ξ),υ) ?_⟩
  exact ⟨⟨⟨by simpa [mem_sphere,dist_zero_right] using hB,
    by simpa [mem_closedBall,dist_zero_right] using hξ⟩,hm⟩,
    by simpa [mem_closedBall,dist_zero_right] using hυ⟩
end zai
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zai
open SM RM Set Metric
lemma ZWE {n:ℕ} {ε C:ℝ} (hε:0 < ε):
    ∃ δ κ:ℝ,0 < δ∧0 < κ∧ ∀ (B:Fin 3→ RVec n) (ξ υ:Base),
      ‖B‖ =1→ ‖ξ‖ ≤ C→ ‖υ‖ ≤ C→
      ε≤ ‖zaF B (-ξ.2,ξ.1)‖ →
      ∀ t:ℝ,|t| ≤ δ→ κ≤ ‖zaF B (-(ξ+t • υ).2,(ξ+t • υ).1)‖ :=by
  obtain ⟨d,hd,hgood⟩:=Zir (n:=n) (C:=C) hε
  let δ:=d/2
  have hδ:0 < δ:=half_pos hd
  let K₀:Set ((Fin 3→ RVec n) × Base):=
    (sphere 0 1 ×ˢ closedBall 0 C) ∩ {p | ε≤ ‖zaF p.1 (-p.2.2,p.2.1)‖}
  have hc:Continuous (fun p:(Fin 3→ RVec n) × Base=>
      zaF p.1 (-p.2.2,p.2.1)):=
    ztH.comp
      (continuous_fst.prodMk ((continuous_snd.snd.neg).prodMk continuous_snd.fst))
  have hK₀:IsCompact K₀:=((isCompact_sphere _ _).prod (isCompact_closedBall _ _)).inter_right
    (isClosed_le continuous_const hc.norm)
  let K:Set (((Fin 3→ RVec n) × Base) × (Base × ℝ)):=
    K₀ ×ˢ (closedBall 0 C ×ˢ Icc (-δ) δ)
  have hK:IsCompact K:=hK₀.prod ((isCompact_closedBall _ _).prod isCompact_Icc)
  let f:(((Fin 3→ RVec n) × Base) × (Base × ℝ))→ ℝ:=fun p=>
    ‖zaF p.1.1 (-(p.1.2+p.2.2 • p.2.1).2,(p.1.2+p.2.2 • p.2.1).1)‖
  have hg:Continuous (fun p:(((Fin 3→ RVec n) × Base) × (Base × ℝ))=>
      (p.1.1,(-(p.1.2+p.2.2 • p.2.1).2,(p.1.2+p.2.2 • p.2.1).1))):=by fun_prop
  have hf:Continuous f:=(ztH.comp hg).norm
  have hpos: ∀ p∈ K,0 < f p:=by
    intro p hp
    have hb:‖p.1.1‖ =1:=by simpa only [mem_sphere,dist_zero_right] using hp.1.1.1
    have hξ:‖p.1.2‖ ≤ C:=by simpa only [mem_closedBall,dist_zero_right] using hp.1.1.2
    have hυ:‖p.2.1‖ ≤ C:=by simpa only [mem_closedBall,dist_zero_right] using hp.2.1
    have ht: |p.2.2| < d:=(abs_le.mpr hp.2.2).trans_lt (by dsimp [δ]; linarith)
    exact norm_pos_iff.mpr (hgood p.1.1 p.1.2 p.2.1 hb hξ hυ hp.1.2 p.2.2 ht).2
  obtain ⟨κ,hκ,hb⟩:=hK.exists_forall_le' hf.continuousOn hpos
  refine ⟨δ,κ,hδ,hκ,fun B ξ υ hB hξ hυ hm t ht=> ?_⟩
  apply hb ((B,ξ),(υ,t))
  exact ⟨⟨⟨by simpa [mem_sphere,dist_zero_right] using hB,
    by simpa [mem_closedBall,dist_zero_right] using hξ⟩,hm⟩,
    by simpa [mem_closedBall,dist_zero_right] using hυ,abs_le.mp ht⟩
lemma zQi {n:ℕ} {ε C:ℝ} (hε:0 < ε):
    ∃ δ κ:ℝ,0 < δ∧0 < κ∧ ∀ (B:Fin 3→ RVec n) (ξ υ:Base),
      B≠ 0→ ‖ξ‖ ≤ C→ ‖υ‖ ≤ C→
      ε*‖B‖ ≤ ‖zaF B (-ξ.2,ξ.1)‖ →
      ∀ t:ℝ,|t| ≤ δ→ κ*‖B‖ ≤ ‖zaF B (-(ξ+t • υ).2,(ξ+t • υ).1)‖ :=by
  obtain ⟨δ,κ,hδ,hκ,hm⟩:=ZWE (n:=n) (C:=C) hε
  refine ⟨δ,κ,hδ,hκ,fun B ξ υ hB hξ hυ hmargin t ht=> ?_⟩
  have hn:0 < ‖B‖ :=norm_pos_iff.mpr hB
  have hu:‖(‖B‖⁻¹:ℝ) • B‖ =1:=by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hn,inv_mul_cancel₀ hn.ne']
  have hmargin':ε≤ ‖zaF ((‖B‖⁻¹:ℝ) • B) (-ξ.2,ξ.1)‖ :=by
    rw [zxI,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hn]
    have hl:=mul_le_mul_of_nonneg_left hmargin (inv_nonneg.mpr hn.le)
    simpa [mul_assoc,← mul_assoc (‖B‖⁻¹) ε,mul_comm (‖B‖⁻¹) ε,
      mul_assoc,inv_mul_cancel₀ hn.ne'] using hl
  have hh:=hm _ ξ υ hu hξ hυ hmargin' t ht
  rw [zxI,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hn] at hh
  have hl:=mul_le_mul_of_nonneg_left hh hn.le
  simpa [← mul_assoc,mul_inv_cancel₀ hn.ne',mul_comm κ ‖B‖] using hl
end zai
end SR
namespace SR
namespace zai
open SM RM
lemma zE5 {n:ℕ} (B:Fin 3→ RVec n) (ξ:Base):
    ‖zaF B (-(-ξ).2,(-ξ).1)‖ =‖zaF B (-ξ.2,ξ.1)‖ :=by
  simpa only [neg_one_smul,neg_sq,one_pow,one_mul] using
    zAq B ξ (-1)
lemma zND {n:ℕ} (B:Fin 3→ RVec n) (ξ υ:Base)
    {δ a κ:ℝ} (ha:1≤ a) (haδ:1 < δ*a)
    (hmargin: ∀ t:ℝ,|t| < δ→ κ*‖B‖ ≤ ‖zaF B (-(ξ+t • υ).2,(ξ+t • υ).1)‖)
    {i j:ℕ} (hij:i < j):
    κ*‖B‖ ≤ ‖zaF B (-(a^i • υ+a^j • ξ).2,(a^i • υ+a^j • ξ).1)‖ ∧
    κ*‖B‖ ≤ ‖zaF B (-(a^i • υ-a^j • ξ).2,(a^i • υ-a^j • ξ).1)‖ :=by
  have ha0:0 < a:=zero_lt_one.trans_le ha
  have hp:=zVV ha haδ hij
  have hpj:1≤ a^j:=one_le_pow₀ ha
  have hsq:1≤ (a^j)^2:=by nlinarith
  have lift (v:Base):‖zaF B (-v.2,v.1)‖ ≤
      ‖zaF B (-(a^j • v).2,(a^j • v).1)‖ :=by
    rw [zAq]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hsq (norm_nonneg (zaF B (-v.2,v.1)))
  have heplus:a^j • (ξ+(a^i/a^j) • υ)=a^i • υ+a^j • ξ:=by
    rw [smul_add,smul_smul,mul_div_cancel₀ _ (pow_ne_zero j ha0.ne')]
    exact add_comm _ _
  have heminus:a^j • (ξ+(-(a^i/a^j)) • υ)= -(a^i • υ-a^j • ξ):=by
    rw [smul_add,smul_smul,mul_neg,mul_div_cancel₀ _ (pow_ne_zero j ha0.ne')]
    simp only [neg_smul]
    abel
  constructor
  · have hh:=(hmargin _ hp).trans (lift _)
    simpa only [heplus] using hh
  · have hh:=(hmargin (-(a^i/a^j)) (by simpa only [abs_neg] using hp)).trans (lift _)
    simpa only [heminus,zE5] using hh
lemma ZdO {ι X:Type} {n N:ℕ}
    (label:ι→ Fin N) {ε C:ℝ} (hε:0 < ε):
    ∃ stock:Finset ℝ,∃ W κ:ℝ,0 < W∧0 < κ∧
      ∀ (B:X→ Fin 3→ RVec n) (ξ:ι→ X→ Base) (active:ι→ X→ Prop),
      (∀ i j x,i≠ j→ active i x→ active j x→ label i≠ label j)→
      (∀ i x,active i x→ B x≠ 0∧‖ξ i x‖ ≤ C∧
        ε*‖B x‖ ≤ ‖zaF (B x) (-(ξ i x).2,(ξ i x).1)‖)→
      ∃ w:ι→ ℝ,(∀ i,w i∈ stock)∧(∀ i,1≤ w i∧w i≤ W)∧
      ∀ i j x,i≠ j→ active i x→ active j x→
        κ*‖B x‖ ≤ ‖zaF (B x) (-(w i • ξ i x+w j • ξ j x).2,(w i • ξ i x+w j • ξ j x).1)‖ ∧
        κ*‖B x‖ ≤ ‖zaF (B x) (-(w i • ξ i x-w j • ξ j x).2,(w i • ξ i x-w j • ξ j x).1)‖ ∧
        Good (B x) (w i • ξ i x+w j • ξ j x)∧Good (B x) (w i • ξ i x-w j • ξ j x):=by
  classical
  obtain ⟨δ,κ,hδ,hκ,hm⟩:=zQi (n:=n) (C:=C) hε
  let a:ℝ:=1+1/δ
  have ha:1≤ a:=by dsimp [a]; linarith [one_div_pos.mpr hδ]
  have ha0:0 < a:=zero_lt_one.trans_le ha
  have haδ:1 < δ*a:=by
    dsimp [a]
    rw [mul_add,mul_one,mul_one_div_cancel hδ.ne']
    linarith
  let stock:Finset ℝ:=Finset.univ.image (fun j:Fin N=>a^j.val)
  refine ⟨stock,a^N,κ,pow_pos ha0 N,hκ,?_⟩
  intro B ξ active hlabels hdata
  let w:ι→ ℝ:=fun i=>a^(label i).val
  refine ⟨w,(fun i=>Finset.mem_image.mpr ⟨label i,Finset.mem_univ _,rfl⟩),fun i=>⟨one_le_pow₀ ha,pow_le_pow_right₀ ha (label i).isLt.le⟩,?_⟩
  intro i j x hij hi hj
  have hw (i j:ι) (hi:active i x) (hj:active j x) (hl:(label i).val < (label j).val):
      κ*‖B x‖ ≤ ‖zaF (B x) (-(w i • ξ i x+w j • ξ j x).2,(w i • ξ i x+w j • ξ j x).1)‖ ∧
      κ*‖B x‖ ≤ ‖zaF (B x) (-(w i • ξ i x-w j • ξ j x).2,(w i • ξ i x-w j • ξ j x).1)‖ :=by
    exact zND (B x) (ξ j x) (ξ i x) ha haδ
      (fun t ht=>hm (B x) (ξ j x) (ξ i x) (hdata j x hj).1
        (hdata j x hj).2.1 (hdata i x hi).2.1 (hdata j x hj).2.2 t ht.le) hl
  have hlengths:
      κ*‖B x‖ ≤ ‖zaF (B x) (-(w i • ξ i x+w j • ξ j x).2,(w i • ξ i x+w j • ξ j x).1)‖ ∧
      κ*‖B x‖ ≤ ‖zaF (B x) (-(w i • ξ i x-w j • ξ j x).2,(w i • ξ i x-w j • ξ j x).1)‖ :=by
    have hne:(label i).val≠ (label j).val:=fun he=>hlabels i j x hij hi hj (Fin.ext he)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hw i j hi hj hlt
    · obtain ⟨hp,hm⟩:=hw j i hj hi hgt
      constructor
      · simpa only [add_comm] using hp
      · have he:w j • ξ j x-w i • ξ i x= -(w i • ξ i x-w j • ξ j x):=by abel
        simpa only [he,zE5] using hm
  have hn:0 < κ*‖B x‖ :=mul_pos hκ (norm_pos_iff.mpr (hdata i x hi).1)
  exact ⟨hlengths.1,hlengths.2,zr7 _ _ (hn.trans_le hlengths.1),
    zr7 _ _ (hn.trans_le hlengths.2)⟩
end zai
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM zai Set Filter
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma Zph {K:Set M} (hK:IsCompact K) (q p:M)
    (hKp:K ⊆ (ccV p).source) (hKq:K ⊆ (ccV q).source):
    ∃ η L:ℝ,0 < η∧0 < L∧
      ∀ (F:M→ Space),ContMDiff pM sM ∞ F→
      ∀ x∈ ccV p '' K,∀ ξ:SM.Base,∀ ε:ℝ,0 < ε→
      NF.gramDet (zaa dx (zaG F q) (zbL q p x))
        (zaa dy (zaG F q) (zbL q p x))≠ 0→
      zak (zaG F q) (zbL q p x)≠ 0→
      ε*‖zak (zaG F q) (zbL q p x)‖ ≤
        ‖zaF (zak (zaG F q) (zbL q p x)) (-ξ.2,ξ.1)‖ →
      ‖zc6 (fderiv ℝ (zbL q p) x) ξ‖ ≤ L*‖ξ‖ ∧
      η*ε*‖zak (zaG F p) x‖ ≤
        ‖zaF (zak (zaG F p) x)
          (-(zc6 (fderiv ℝ (zbL q p) x) ξ).2,
            (zc6 (fderiv ℝ (zbL q p) x) ξ).1)‖ ∧
      Good (zak (zaG F p) x)
        (zc6 (fderiv ℝ (zbL q p) x) ξ)∧
      zak (zaG F p) x≠ 0:=by
  obtain ⟨d,L,hd,hL,hbound⟩:=zDv q p
    (zJI hK p hKp) (zDo q p hKp hKq)
  refine ⟨d^2/(4*L^2),2*L,div_pos (sq_pos_of_pos hd)
    (mul_pos (by norm_num) (sq_pos_of_pos hL)),mul_pos (by norm_num) hL,?_⟩
  intro F hF x hx ξ ε hε hD hB hm
  have h:=zHV hF q p
    (zDo q p hKp hKq hx) ξ hd hL hε hD
    (hbound x hx).1 (hbound x hx).2 hB hm
  have he:d^2/(4*L^2)*ε=d^2*ε/(4*L^2):=by ring
  simpa only [he] using h
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold
open JP (Base)
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
variable {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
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
lemma ZgG (r:ℕ) (s:ℝ) (f:M→ V):
    f - A.smooth r s f=A.error r s f:=by
  conv_lhs=>lhs; rw [← A.zGT f]
  unfold smooth error
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← ZeM,zrW]
end SmoothingAtlas
end FS
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold Bundle
open JP (Base)
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
variable {F:Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {E:M→ Type} [∀ x,TopologicalSpace (E x)]
  [∀ x,AddCommGroup (E x)] [∀ x,Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContMDiffVectorBundle ∞ F E pM]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
variable (e:A.centers→ Trivialization F (TotalSpace.proj:TotalSpace F E→ M))
  [∀ i,MemTrivializationAtlas (e i)]
variable (hdomain: ∀ i:A.centers,(chart (i:M)).source ⊆ (e i).baseSet)
include hdomain
variable [CompactSpace M]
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
end FS
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold Bundle
open JP (Base)
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
variable {F:Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {E:M→ Type} [∀ x,TopologicalSpace (E x)]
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
end FS
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold
open JP (Base)
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
variable {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma zwS (p:M) (ψ:M→ ℝ) (f g:M→ V):
    localize p ψ (f + g)=localize p ψ f + localize p ψ g:=by
  funext x
  by_cases hx:x∈ (chart p).target <;> simp [localize,hx,smul_add]
lemma zuk (p:M) (ψ:M→ ℝ) (a:ℝ) (f:M→ V):
    localize p ψ (a • f)=a • localize p ψ f:=by
  funext x
  by_cases hx:x∈ (chart p).target <;> simp [localize,hx,smul_smul,mul_comm]
lemma ZeL (p:M) (χ:M→ ℝ) (a:ℝ) (f:Base→ V):
    restore p χ (a • f)=a • restore p χ f:=by
  funext x
  by_cases hx:x∈ (chart p).source <;> simp [restore,hx,smul_smul,mul_comm]
end FS
end SR
end
section
open scoped ContDiff
namespace SR
namespace FS
open MeasureTheory WE
open JP (Base)
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
end FS
end SR
end
section
open scoped ContDiff
namespace SR
namespace FS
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
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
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
end FS
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold Bundle MeasureTheory
open JP (Base)
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
variable {F:Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {E:M→ Type} [∀ x,TopologicalSpace (E x)]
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
end FS
end SR
end
section
open scoped ContDiff
namespace SR
namespace FS
open WE MeasureTheory
open JP (Base)
variable {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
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
end FS
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold MeasureTheory
open JP (Base)
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
variable {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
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
end FS
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold Bundle WE
open JP (Base)
variable {F:Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
variable {E:M→ Type} [∀ x,TopologicalSpace (E x)]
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
end FS
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold Bundle MeasureTheory
open JP (Base)
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
local instance XGg:CompleteSpace TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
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
lemma zK3 (B:TF) (k:Fin 3):
    zdx B k=B (za9.symm (zbV k))
      (za9.symm (zbW k)):=rfl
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
open scoped ContDiff Convolution
namespace SR
namespace FS
open MeasureTheory ContinuousLinearMap
open JP (Base)
variable {E F:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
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
end FS
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold Bundle
open JP (Base)
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
local instance XFT:CompleteSpace TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XFS: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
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
end FS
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
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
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
end SmoothingAtlas
end FS
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold Bundle WE zae
open JP (Base)
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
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
end SmoothingAtlas
end FS
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold Bundle zae
open JP (Base pI)
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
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
end SmoothingAtlas
end FS
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold Bundle zae WE
open JP (Base pI)
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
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
end SmoothingAtlas
end FS
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM zai Set Filter Bundle Manifold
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
lemma ZrC (p:M) {q:M}
    (hq:q∈ (ccV p).source):
    (mfderiv 𝓘(ℝ,SM.Base) pM (zdn p) (ccV p q)).comp
      (mfderiv pM 𝓘(ℝ,SM.Base) (ccV p) q)=
    ContinuousLinearMap.id ℝ (TangentSpace pM q):=by
  have hx:ccV p q∈ zeA p:=by
    rw [← zjr]
    exact (ccV p).map_source hq
  have hi:=((zrJ p) _ hx).contMDiffAt
    ((zhJ p).mem_nhds hx)
  have hc:=((zoO p) q hq).contMDiffAt
    ((ccV p).open_source.mem_nhds hq)
  have he:zdn p ∘ ccV p=ᶠ[𝓝 q] id:=by
    filter_upwards [(ccV p).open_source.mem_nhds hq] with a ha
    change zdn p (ccV p a)=a
    rw [← zoP]
    exact (ccV p).left_inv ha
  rw [← mfderiv_comp q (hi.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp)),
    he.mfderiv_eq,mfderiv_id]
omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
lemma zDr (g:SmoothMetric M) (p:M) {q:M}
    (hq:q∈ (ccV p).source) (v w:TangentSpace pM q):
    zae.evaluate (zbP g p (ccV p q))
      (mfderiv pM 𝓘(ℝ,SM.Base) (ccV p) q v)
      (mfderiv pM 𝓘(ℝ,SM.Base) (ccV p) q w)=g.inner q v w:=by
  let D:TangentSpace pM q→L[ℝ] SM.Base:=
    mfderiv pM 𝓘(ℝ,SM.Base) (ccV p) q
  change zae.evaluate (zbP g p (ccV p q)) (D v) (D w)=
    g.inner q v w
  rw [zwe]
  have hinv:zdn p (ccV p q)=q:=by
    rw [← zoP]
    exact (ccV p).left_inv hq
  let I:SM.Base→L[ℝ] TangentSpace pM q:=
    mfderiv 𝓘(ℝ,SM.Base) pM (zdn p) (ccV p q)
  have hcomp:I.comp D=ContinuousLinearMap.id ℝ (TangentSpace pM q):=
    ZrC p hq
  have hv:I (D v)=v:=congrArg (fun L=>L v) hcomp
  have hw:I (D w)=w:=congrArg (fun L=>L w) hcomp
  change g.inner (zdn p (ccV p q)) (I (D v)) (I (D w))=
    g.inner q v w
  calc
    _=g.inner (zdn p (ccV p q)) v w:=
      congrArg₂ (fun a b:TangentSpace pM q=>
        g.inner (zdn p (ccV p q)) a b) hv hw
    _=g.inner q v w:=congrArg (fun r=>g.inner r v w) hinv
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
local instance (p:M):NormedAddCommGroup (TangentSpace pM p):=
  inferInstanceAs (NormedAddCommGroup Plane)
local instance (p:M):NormedSpace ℝ (TangentSpace pM p):=
  inferInstanceAs (NormedSpace ℝ Plane)
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
lemma zzT (F:M→ Space) (p:M) (v w:TangentSpace pM p):
    zaA F p v w=zaA F p w v:=by
  change inner ℝ (zbB F p v) (zbB F p w)=
    inner ℝ (zbB F p w) (zbB F p v)
  exact real_inner_comm _ _
end FS
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace RM
open SM zai WE
lemma zy9 {F G:RField 4} (hF:ContDiff ℝ ∞ F)
    (hG:ContDiff ℝ ∞ G) (v:Base):
    zaa v (F-G)=zaa v F - zaa v G:=by
  funext p
  simp only [zaa,fderiv_sub (hF.differentiable (by simp) p)
    (hG.differentiable (by simp) p),sub_apply,Pi.sub_apply]
lemma zGm {F G:RField 4} (hF:ContDiff ℝ ∞ F) (hG:ContDiff ℝ ∞ G):
    zbY (F-G)=zbY F - zbY G:=by
  have hx:=zy9 hF hG dx
  have hy:=zy9 hF hG dy
  have hxx:=zy9 (zbK hF dx)
    (zbK hG dx) dx
  have hxy:=zy9 (zbK hF dy)
    (zbK hG dy) dx
  have hyy:=zy9 (zbK hF dy)
    (zbK hG dy) dy
  funext p i
  fin_cases i <;> simp [zbY,hx,hy,hxx,hxy,hyy]
lemma zMA {F:RField 4} (hF:ContDiff ℝ ∞ F) {C:ℝ} (hC:0≤ C)
    (hb:SR.WE.WB univ 1 2 C F) (p:Base):‖zbY F p‖ ≤ C:=by
  have h1 (v:Base) (hv:‖v‖ =1):SR.WE.WB univ 1 1 C (zaa v F):=by
    change SR.WE.WB univ 1 1 C (fun x=>fderiv ℝ F x v)
    simpa only [hv,div_one,one_mul] using hb.directional isOpen_univ zero_lt_one hF.contDiffOn v
  have h2 (v w:Base) (hv:‖v‖ =1) (hw:‖w‖ =1):
      ‖zaa v (zaa w F) p‖ ≤ C:=by
    have hd:=(h1 w hw).directional isOpen_univ zero_lt_one
      (zbK hF w).contDiffOn v
    simpa only [zaa,hv,div_one,one_mul] using hd.norm_le (mem_univ p)
  have hx:‖dx‖ =1:=by simp [dx]
  have hy:‖dy‖ =1:=by simp [dy]
  apply (pi_norm_le_iff_of_nonneg hC).mpr
  intro i
  fin_cases i
  · exact (h1 dx hx).norm_le (mem_univ p)
  · exact (h1 dy hy).norm_le (mem_univ p)
  · exact h2 dx dx hx hx
  · exact h2 dx dy hx hy
  · exact h2 dy dy hy hy
end RM
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP WE
variable {M V:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma ZQO {q q' m m':ℕ} {s C:ℝ} {F:M→ V}
    (hb:A.za1 q m s C F) (hs:0≤ s) (hs1:s≤ 1)
    (hq:q'≤ q) (hm:q'+m'≤ q+m):A.za1 q' m' s C F:=by
  intro i j hj x
  apply le_trans _ (hb i j (hj.trans hm) x)
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hs hs1 (Nat.sub_le_sub_left hq j)) (norm_nonneg _)
end SmoothingAtlas
end FS
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR
namespace JP
namespace Perturbation
open zae RM WE zbx
variable {n:ℕ} {ι:Type} [Fintype ι]
    {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:ι→ Base→ ℝ}
    {K:ι→ Compacts Base} {s:ℝ≥0}
    {c: ∀ i,zau P ε G hG (φ i) (K i) τ s}
    {r ρ R:ℝ} {reference:SM.Base→ Tensor}
    (d: ∀ i,zbM (c i) r ρ R reference)
lemma zIJ (hρ:0 < ρ) (δ:ℝ) (q:ℕ)
    (A:SM.Base→ Tensor):ContDiff ℝ ∞ (zez d hρ δ q A):=
  ContDiff.sum (fun i _=>((c i).zh0 δ q ((d i).amplitude hρ A)).contDiff)
end Perturbation
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR
namespace JP
namespace Perturbation
open zae RM zdV WE zbx
lemma ZmH (b:SM.Base→ ℝ) (e:SM.Base→ SM.Base)
    (x:SM.Base) (k:Fin 3):
    zpM b e x k=b (e x) ^ 2 *
      (fderiv ℝ e x (zbV k)).1 * (fderiv ℝ e x (zbW k)).1:=by
  change evaluate (fun i=>b (e x) ^ 2 * (zbV i).1 * (zbW i).1)
    (fderiv ℝ e x (zbV k)) (fderiv ℝ e x (zbW k))=_
  simp [evaluate,zbV,zbW,SM.dx,SM.dy]
namespace zau
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {s:ℝ≥0} (c:zau P ε G hG φ K τ s)
lemma Zcr {x:SM.Base} (hx:x∈ c.e.source) (v:SM.Base):
    (fderiv ℝ c.e x v).1=fderiv ℝ (zaB φ) x v:=by
  have he:(fun y=>(c.e y).1)=ᶠ[nhds x] zaB φ:=by
    filter_upwards [c.e.open_source.mem_nhds hx] with y hy using c.phase y hy
  have hd:=(c.smoothForward.contDiffAt (c.e.open_source.mem_nhds hx)).differentiableAt (by simp)
  rw [← he.fderiv_eq,fderiv.fst hd]
  rfl
lemma ZCX (b:zah (F:=ℝ) c.zbG) (x:SM.Base):
    c.zqo b x=c.e.source.indicator (fun y k=>b (c.e y) ^ 2 *
      fderiv ℝ (zaB φ) y (zbV k) *
      fderiv ℝ (zaB φ) y (zbW k)) x:=by
  by_cases hx:x∈ c.e.source
  · simp only [zqo,zBk,Set.indicator_of_mem hx]
    change zpM b c.e x=_
    ext k
    rw [ZmH,c.Zcr hx,c.Zcr hx]
  · simp only [zqo,zBk,Set.indicator_of_notMem hx]
end zau
namespace zbM
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {s:ℝ≥0} {c:zau P ε G hG φ K τ s}
    {r ρ R:ℝ} {reference:SM.Base→ Tensor}
    (d:zbM c r ρ R reference)
lemma ZC3 (hρ:0 < ρ) {A:SM.Base→ Tensor}
    (hA:ContDiff ℝ ∞ A) (hball:zaW Set.univ reference r A) (x:SM.Base):
    d.leading hρ A x=c.e.source.indicator (fun y k=>d.cutoff (c.e y) ^ 2 *
      d.form (c.e y) (A y) * fderiv ℝ (zaB φ) y (zbV k) *
      fderiv ℝ (zaB φ) y (zbW k)) x:=by
  change c.zqo (d.amplitude hρ A) x=_
  rw [c.ZCX]
  by_cases hx:x∈ c.e.source
  · simp only [Set.indicator_of_mem hx]
    have ha:=c.zs7 d.cutoff d.form d.localBounds hρ hA.contDiffOn
      (fun y _=>hball y (Set.mem_univ y)) (c.e x)
    have hpos:=zoG d.localBounds.invInto d.localBounds.margin
      (fun y _=>hball y (Set.mem_univ y)) (c.e.map_source hx)
    have hn:0≤ coefficient d.form c.e.symm A (c.e x):=hρ.le.trans hpos.1
    have hn':0≤ d.form (c.e x) (A x):=by
      simpa only [coefficient,c.e.left_inv hx] using hn
    ext k
    change c.ziA d.cutoff d.form d.localBounds hρ A (c.e x) ^ 2 * _ * _=_
    rw [ha]
    simp only [zb0,mul_pow,coefficient,c.e.left_inv hx,Real.sq_sqrt hn']
  · simp only [Set.indicator_of_notMem hx]
end zbM
end Perturbation
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR
namespace JP
namespace Perturbation
open zae RM zdV WE zbx zai
lemma ZsI (ξ:SM.Base) (k:Fin 3):
    zdC ξ k=za5 ξ (zbV k) * za5 ξ (zbW k):=by
  fin_cases k <;> simp [zdC,zbV,zbW,zg6,
    SM.dx,SM.dy] <;> ring
lemma ZmV {n:ℕ} {P:Fin 3→ Fin n→ Expression}
    {ε τ:ℝ} {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {s:ℝ≥0} {c:zau P ε G hG φ K τ s}
    {r ρ R:ℝ} {reference:SM.Base→ Tensor}
    (d:zbM c r ρ R reference) (hρ:0 < ρ)
    (χ:SM.Base→ ℝ) (Q:Tensor→L[ℝ] ℝ) (ξ:SM.Base) (w:ℝ)
    (hw:w≠ 0) (hphase:zaB φ=za5 (w • ξ))
    (hcutoff: ∀ x∈ c.e.source,d.cutoff (c.e x)=χ x / w)
    (hform: ∀ x∈ c.e.source,d.form (c.e x)=Q)
    (hsupport:tsupport χ ⊆ c.e.source) {A:SM.Base→ Tensor}
    (hA:ContDiff ℝ ∞ A) (hball:zaW Set.univ reference r A) (x:SM.Base):
    d.leading hρ A x=(χ x)^2 • (Q (A x) • zdC ξ):=by
  rw [d.ZC3 hρ hA hball]
  by_cases hx:x∈ c.e.source
  · rw [Set.indicator_of_mem hx]
    have hd (v:SM.Base):fderiv ℝ (zaB φ) x v=w * za5 ξ v:=by
      rw [hphase,(za5 (w • ξ)).fderiv]
      simp only [zg6,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
    ext k
    simp only [hcutoff x hx,hform x hx,hd,Pi.smul_apply,smul_eq_mul,
      ZsI]
    field_simp [hw]
  · have hz:χ x=0:=image_eq_zero_of_notMem_tsupport (fun h=>hx (hsupport h))
    simp only [Set.indicator_of_notMem hx,hz,zero_pow (by decide:2≠ 0),zero_smul]
lemma zR8 {n:ℕ} {P:Fin 3→ Fin n→ Expression}
    {ε τ:ℝ} {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Fin 3→ Base→ ℝ}
    {K:Fin 3→ Compacts Base} {s:ℝ≥0}
    {c: ∀ j,zau P ε G hG (φ j) (K j) τ s}
    {r ρ R:ℝ} {reference:SM.Base→ Tensor}
    (d: ∀ j,zbM (c j) r ρ R reference) (hρ:0 < ρ)
    (χ:SM.Base→ ℝ) (Q:zaT) (w:Fin 3→ ℝ)
    (hw: ∀ j,w j≠ 0) (hphase: ∀ j,zaB (φ j)=za5 (w j • Q.ξ j))
    (hcutoff: ∀ j x,x∈ (c j).e.source→ (d j).cutoff ((c j).e x)=χ x / w j)
    (hform: ∀ j x,x∈ (c j).e.source→ (d j).form ((c j).e x)=Q.Q j)
    (hsupport: ∀ j,tsupport χ ⊆ (c j).e.source) {A:SM.Base→ Tensor}
    (hA:ContDiff ℝ ∞ A) (hball:zaW Set.univ reference r A):
    zlb d hρ A=fun x=>(χ x)^2 • A x:=by
  funext x
  change (∑ j:Fin 3,(d j).leading hρ A x)=_
  simp_rw [ZmV _ hρ χ _ _ _ (hw _) (hphase _) (hcutoff _) (hform _)
    (hsupport _) hA hball]
  rw [← Finset.smul_sum,Q.decomposition]
end Perturbation
end JP
end SR
end
section
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open Set Manifold Bundle zae zai WE zbx
open JP (Base)
open JP.Perturbation
local instance XBc:NormedAddCommGroup TF:=inferInstance
local instance XBd:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XBa: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XBb: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ziV
    {u: ∀ x:M,CT x}
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (u x)))
    {s C:ℝ} {m:ℕ}
    (hb:A.TW s m C u) (a:ℝ):
    A.TW s m (|a| * C) (a • u):=by
  intro i
  have hb':=(hb i).const_smul uniqueDiffOn_univ
    (A.zgW A.zap A.zb1 i hu).contDiffOn a
  change SR.WE.WB univ s m (|a| * C) (A.zcd A.zap i (a • u))
  rw [A.zIu]
  exact hb'
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Filter
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open zai
open JP (pI)
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZDa (Q:A.centers→ zaT)
    (w:A.centers→ Fin 3→ ℝ) (a:A.centers × Fin 3)
    (houter: ∀ x∈ tsupport (A.weight a.1),A.outer a.1=ᶠ[𝓝 x] (fun _=>1))
    {p:M} (hp:p∈ tsupport (A.weight a.1)):
    A.zej Q w a=ᶠ[𝓝 p]
      zdH (a.1:M) (w a.1 a.2 • (Q a.1).ξ a.2):=by
  filter_upwards [houter p hp,
    (chart (a.1:M)).open_source.mem_nhds (A.weight_support a.1 hp)] with x ho hx
  rw [zej,restore,indicator_of_mem hx,ho,one_smul]
  rfl
lemma ZDc (Q:A.centers→ zaT)
    (w:A.centers→ Fin 3→ ℝ) (a:A.centers × Fin 3) (k:A.centers)
    (houter: ∀ i x,x∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 x] (fun _=>1))
    {p:M} (hpa:p∈ tsupport (A.weight a.1)) (hpk:p∈ tsupport (A.weight k)):
    A.zab k (A.zej Q w a)=ᶠ[𝓝 (ccV (k:M) p)]
      zdH (a.1:M) (w a.1 a.2 • (Q a.1).ξ a.2) ∘ (ccV (k:M)).symm:=by
  have hpK:p∈ (ccV (k:M)).source:=by
    simpa only [zcD,chart_source] using A.weight_support k hpk
  have hc:=(ccV (k:M)).continuousAt_symm
    ((ccV (k:M)).map_source hpK)
  have ht:Tendsto (ccV (k:M)).symm
      (𝓝 (ccV (k:M) p)) (𝓝 p):=by
    simpa only [ContinuousAt,(ccV (k:M)).left_inv hpK] using hc
  exact (A.ZiI
    (A.zej Q w a) k (houter k) hpk).trans
    ((A.ZDa Q w a (houter a.1) hpa).comp_tendsto ht)
lemma ZDd (Q:A.centers→ zaT)
    (w:A.centers→ Fin 3→ ℝ) (a:A.centers × Fin 3) (k:A.centers)
    (houter: ∀ i x,x∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 x] (fun _=>1))
    {p:M} (hpa:p∈ tsupport (A.weight a.1)) (hpk:p∈ tsupport (A.weight k)):
    zaz (A.zab k (A.zej Q w a)) (ccV (k:M) p)=
      w a.1 a.2 • zcE (a.1:M) (k:M) ((Q a.1).ξ a.2) p:=by
  have he:=A.ZDc Q w a k houter hpa hpk
  have hd:zaz (A.zab k (A.zej Q w a))
      (ccV (k:M) p)=
      zaz (zdH (a.1:M) (w a.1 a.2 • (Q a.1).ξ a.2) ∘
        (ccV (k:M)).symm) (ccV (k:M) p):=by
    unfold zaz
    rw [he.fderiv_eq (𝕜:=ℝ)]
  rw [hd]
  have hpK:p∈ (ccV (k:M)).source:=by
    simpa only [zcD,chart_source] using A.weight_support k hpk
  have hpA:p∈ (ccV (a.1:M)).source:=by
    simpa only [zcD,chart_source] using A.weight_support a.1 hpa
  have hscale:zdH (a.1:M) (w a.1 a.2 • (Q a.1).ξ a.2)=
      w a.1 a.2 • zdH (a.1:M) ((Q a.1).ξ a.2):=by
    funext x
    simp only [zdH,Function.comp_apply,zg6,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Pi.smul_apply]
    ring
  rw [hscale]
  change zaz (w a.1 a.2 •
    (zdH (a.1:M) ((Q a.1).ξ a.2) ∘ (ccV (k:M)).symm))
      (ccV (k:M) p)=_
  exact zqB
    (zvF (a.1:M) (k:M) ((Q a.1).ξ a.2) hpK hpA) _
end SmoothingAtlas
end FS
end SR
end
section
namespace SR
namespace zbr
open Filter
open scoped Topology ContDiff
variable {E V:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
public def zm4 (F:E→ V) (U:ℕ→ E→ V) (N:ℕ) (x:E):V:=
  F x + ∑ n∈ Finset.range N,U n x
public def zjv (F:E→ V) (U:ℕ→ E→ V) (x:E):V:=
  F x + ∑' n,U n x
end zbr
end SR
end
section
namespace SR
namespace zbr
open Filter Manifold
open scoped Topology ContDiff
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
public def zjY (F:M→ Space) (U:ℕ→ M→ Space) (N:ℕ) (x:M):Space:=
  F x + ∑ n∈ Finset.range N,U n x
public def zhj (F:M→ Space) (U:ℕ→ M→ Space) (x:M):Space:=
  F x + ∑' n,U n x
end zbr
end SR
end
section
open Filter Manifold
open scoped Topology ContDiff
namespace SR
namespace zbr
variable {E V:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
lemma ZRU {F:E→ V} {U:ℕ→ E→ V} {ρ:ℕ→ ℕ→ ℝ}
    (hF:ContDiff ℝ ∞ F) (hU: ∀ n,ContDiff ℝ ∞ (U n))
    (hρ: ∀ m,Summable (ρ m))
    (hbound: ∀ m:ℕ,∀ᶠ n in atTop,
      ∀ x,‖iteratedFDeriv ℝ m (U n) x‖ ≤ ρ m n):
    ContDiff ℝ ∞ (zjv F U):=by
  apply hF.add
  apply contDiff_tsum_of_eventually (N:= ⊤) hU (fun m _=>hρ m)
  intro m _
  simpa only [Nat.cofinite_eq_atTop] using hbound m
lemma ZAN
    {F:E→ V} {U:ℕ→ E→ V} {ρ:ℕ→ ℕ→ ℝ}
    (hF:ContDiff ℝ ∞ F) (hU: ∀ n,ContDiff ℝ ∞ (U n))
    (hρ: ∀ m,Summable (ρ m))
    (hbound: ∀ m:ℕ,∀ᶠ n in atTop,
      ∀ x,‖iteratedFDeriv ℝ m (U n) x‖ ≤ ρ m n) (x:E):
    HasFDerivAt (zjv F U)
      (fderiv ℝ F x + ∑' n,fderiv ℝ (U n) x) x:=by
  have hb0: ∀ᶠ n in atTop,∀ y∈ (Set.univ:Set E),‖U n y‖ ≤ ρ 0 n:=by
    filter_upwards [hbound 0] with n hn y _
    simpa only [norm_iteratedFDeriv_zero] using hn y
  have hb1: ∀ᶠ n in atTop,∀ y∈ (Set.univ:Set E),
      ‖fderiv ℝ (U n) y‖ ≤ ρ 1 n:=by
    filter_upwards [hbound 1] with n hn y _
    simpa only [norm_iteratedFDeriv_one] using hn y
  have hval:=tendstoUniformlyOn_tsum_nat_eventually (hρ 0) hb0
  have hder:=tendstoUniformlyOn_tsum_nat_eventually (hρ 1) hb1
  have hs:HasFDerivAt (fun y=> ∑' n,U n y)
      (∑' n,fderiv ℝ (U n) x) x:=by
    apply hasFDerivAt_of_tendstoUniformlyOn isOpen_univ hder
    · intro N y _
      exact HasFDerivAt.fun_sum fun n _=>
        ((hU n).differentiable (by simp) y).hasFDerivAt
    · intro y hy
      exact hval.tendsto_at hy
    · exact Set.mem_univ x
  exact ((hF.differentiable (by simp) x).hasFDerivAt.add hs)
lemma ZTZ
    {F:E→ V} {U:ℕ→ E→ V} {ρ:ℕ→ ℕ→ ℝ}
    (hF:ContDiff ℝ ∞ F) (hU: ∀ n,ContDiff ℝ ∞ (U n))
    (hρ: ∀ m,Summable (ρ m))
    (hbound: ∀ m:ℕ,∀ᶠ n in atTop,
      ∀ x,‖iteratedFDeriv ℝ m (U n) x‖ ≤ ρ m n) (x:E):
    Tendsto (fun N=>fderiv ℝ (zm4 F U N) x) atTop
      (𝓝 (fderiv ℝ (zjv F U) x)):=by
  have hb1: ∀ᶠ n in atTop,∀ y∈ (Set.univ:Set E),
      ‖fderiv ℝ (U n) y‖ ≤ ρ 1 n:=by
    filter_upwards [hbound 1] with n hn y _
    simpa only [norm_iteratedFDeriv_one] using hn y
  have hder:=(tendstoUniformlyOn_tsum_nat_eventually (hρ 1) hb1).tendsto_at (Set.mem_univ x)
  have hfinite (N:ℕ):fderiv ℝ (zm4 F U N) x=
      fderiv ℝ F x + ∑ n∈ Finset.range N,fderiv ℝ (U n) x:=by
    exact ((hF.differentiable (by simp) x).hasFDerivAt.add
      (HasFDerivAt.fun_sum fun n _=>
        ((hU n).differentiable (by simp) x).hasFDerivAt)).fderiv
  simp_rw [hfinite]
  rw [(ZAN hF hU hρ hbound x).fderiv]
  exact tendsto_const_nhds.add hder
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
omit [IsManifold pM ∞ M] in
lemma zZM
    {c:M→ E} {G:M→ Space} {K:E→ Space} (p:M)
    (hc:ContMDiffAt pM 𝓘(ℝ,E) ∞ c p) (hK:ContDiff ℝ ∞ K)
    (heq:G=ᶠ[𝓝 p] K ∘ c):
    ContMDiffAt pM sM ∞ G p∧
      mfderiv pM sM G p=
        (fderiv ℝ K (c p)).comp (mfderiv pM 𝓘(ℝ,E) c p):=by
  have hs:ContMDiffAt pM sM ∞ (K ∘ c) p:=
    hK.contMDiff.contMDiffAt.comp p hc
  refine ⟨hs.congr_of_eventuallyEq heq,?_⟩
  have hd:=heq.mfderiv_eq (I:=pM) (I':=sM)
  rw [mfderiv_comp p (hK.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
    (hc.mdifferentiableAt (by simp)),mfderiv_eq_fderiv] at hd
  change (mfderiv pM sM G p:Plane→L[ℝ] Space)=
    (ContinuousLinearMap.id ℝ Space).comp
      ((fderiv ℝ K (c p)).comp (mfderiv pM 𝓘(ℝ,E) c p)) at hd
  simpa only [ContinuousLinearMap.id_comp] using hd
omit [IsManifold pM ∞ M] in
lemma ZDw
    {F:M→ Space} {U:ℕ→ M→ Space} {c:M→ E}
    {K:E→ Space} {A:ℕ→ E→ Space} {ρ:ℕ→ ℕ→ ℝ} (p:M)
    (hc:ContMDiffAt pM 𝓘(ℝ,E) ∞ c p)
    (hK:ContDiff ℝ ∞ K) (hA: ∀ n,ContDiff ℝ ∞ (A n))
    (hρ: ∀ m,Summable (ρ m))
    (hbound: ∀ m:ℕ,∀ᶠ n in atTop,
      ∀ x,‖iteratedFDeriv ℝ m (A n) x‖ ≤ ρ m n)
    (heq: ∀ᶠ x in 𝓝 p,F x=K (c x)∧ ∀ n,U n x=A n (c x)):
    ContMDiffAt pM sM ∞ (zhj F U) p∧
      Tendsto (fun N=>mfderiv pM sM (zjY F U N) p) atTop
        (𝓝 (mfderiv pM sM (zhj F U) p)):=by
  have hl:zhj F U=ᶠ[𝓝 p] zjv K A ∘ c:=by
    filter_upwards [heq] with x hx
    simp only [zhj,zjv,Function.comp_apply,hx.1,hx.2]
  have hs:=zZM p hc
    (ZRU hK hA hρ hbound) hl
  refine ⟨hs.1,?_⟩
  have hf (N:ℕ):mfderiv pM sM (zjY F U N) p=
      (fderiv ℝ (zm4 K A N) (c p)).comp (mfderiv pM 𝓘(ℝ,E) c p):=by
    apply (zZM p hc
      (hK.add (ContDiff.sum (fun n _=>hA n))) ?_).2
    filter_upwards [heq] with x hx
    simp only [zjY,Function.comp_apply,hx.1,hx.2]
  simp_rw [hf,hs.2]
  let compose:(E→L[ℝ] Space)→L[ℝ] (Plane→L[ℝ] Space):=
    (ContinuousLinearMap.compL ℝ Plane E Space).flip
      (mfderiv pM 𝓘(ℝ,E) c p)
  exact (compose.continuous.tendsto _).comp
    (ZTZ hK hA hρ hbound (c p))
end zbr
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP JP.Perturbation WE
open zbr
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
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
omit [CompactSpace M] in
lemma ZiH (i:A.centers) (V:M→ Space)
    {x:M} (hx:x∈ (chart (i:M)).source) (ho:A.outer i x=1):
    V x=A.zab i V (ccV (i:M) x):=by
  change V x=localize (i:M) (A.outer i) V
    (pI.symm (pI (chart (i:M) x)))
  rw [LinearIsometryEquiv.symm_apply_apply,zsh _ _ _ hx,ho,one_pow,one_smul]
lemma zJ4
    {F:M→ Space} {U:ℕ→ M→ Space} {ρ:ℕ→ ℝ}
    (hF:ContMDiff pM sM ∞ F)
    (hU: ∀ n,ContMDiff pM sM ∞ (U n))
    (hρ:Summable ρ)
    (hbound: ∀ m:ℕ,∀ᶠ n in atTop,A.WB 1 m (ρ n) (U n))
    (houter: ∀ i x,x∈ tsupport (A.weight i)→
      A.outer i=ᶠ[𝓝 x] (fun _=>1)):
    ContMDiff pM sM ∞ (zhj F U)∧
      ∀ p,Tendsto (fun N=>mfderiv pM sM (zjY F U N) p)
        atTop (𝓝 (mfderiv pM sM (zhj F U) p)):=by
  have hpoint (p:M):ContMDiffAt pM sM ∞ (zhj F U) p∧
      Tendsto (fun N=>mfderiv pM sM (zjY F U N) p)
        atTop (𝓝 (mfderiv pM sM (zhj F U) p)):=by
    obtain ⟨i,hi⟩:=A.zK0 p
    have hp:p∈ tsupport (A.weight i):=subset_tsupport _ hi
    have hpS:=A.weight_support i hp
    have hpC:p∈ (ccV (i:M)).source:=by
      simpa only [zcD,chart_source] using hpS
    have hc:=((zoO (i:M)) p hpC).contMDiffAt
      ((ccV (i:M)).open_source.mem_nhds hpC)
    choose C hC hread using fun m=>A.ziW (V:=Space) i m
    have hlocal (m:ℕ): ∀ᶠ n in atTop,∀ x,
        ‖iteratedFDeriv ℝ m (A.zab i (U n)) x‖ ≤ C m*ρ n:=by
      filter_upwards [hbound m] with n hn x
      have hρn:0≤ ρ n:=
        (norm_nonneg _).trans ((hn i).norm_le (mem_univ (0:JP.Base)))
      have hb:=hread m (U n) 1 (ρ n) zero_lt_one le_rfl hρn (hU n) hn
      simpa only [one_pow,one_mul,iteratedFDerivWithin_univ] using
        hb m le_rfl x (mem_univ x)
    have heq: ∀ᶠ x in 𝓝 p,
        F x=A.zab i F (ccV (i:M) x)∧
        ∀ n,U n x=A.zab i (U n) (ccV (i:M) x):=by
      filter_upwards [houter i p hp,(chart (i:M)).open_source.mem_nhds hpS] with x ho hx
      exact ⟨A.ZiH i F hx ho,
        fun n=>A.ZiH i (U n) hx ho⟩
    exact ZDw
      (A:=fun n=>A.zab i (U n)) (ρ:=fun m n=>C m*ρ n) p hc
      (A.zbl i hF) (fun n=>A.zbl i (hU n))
      (fun m=>hρ.mul_left (C m)) hlocal heq
  exact ⟨fun p=>(hpoint p).1,fun p=>(hpoint p).2⟩
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP (Base)
open zae
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XGL: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
local instance XsR: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XsV (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
lemma ZDk {F G:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hG:ContMDiff pM sM ∞ G)
    (U:M→ Space):zbN (F-G) U=zbN F U - zbN G U:=by
  funext p
  ext v w
  change zg3 (F-G) U p v w=zg3 F U p v w - zg3 G U p v w
  have hd:zbB (F-G) p=zbB F p - zbB G p:=
    mfderiv_sub ((hF p).mdifferentiableAt (by simp)) ((hG p).mdifferentiableAt (by simp))
  simp only [zg3,hd,sub_apply,inner_sub_left,inner_sub_right]
  ring
lemma ZFd {F G U:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hG:ContMDiff pM sM ∞ G)
    (hU:ContMDiff pM sM ∞ U):
    (zaA (F+U)-zaA F) - (zaA (G+U)-zaA G)=
      zbN (F-G) U:=by
  rw [zwI hF hU,zwI hG hU,ZDk hF hG]
  abel
public def zbZ (target: ∀ p:M,CT p) (δ:ℝ) (F:M→ Space):
    ∀ p:M,CT p:=(δ^2)⁻¹ • (target - zaA F)
public def zlt (target Hs: ∀ p:M,CT p)
    (δ δ':ℝ) (G U:M→ Space): ∀ p:M,CT p:=
  zaA (G+U)-zaA G-(δ^2 • Hs-δ'^2 • target)
lemma zO9 (target: ∀ p:M,CT p)
    {δ:ℝ} (hδ:δ≠ 0) (F:M→ Space):
    δ^2 • zbZ target δ F=target - zaA F:=by
  rw [zbZ,smul_smul,mul_inv_cancel₀ (pow_ne_zero 2 hδ),one_smul]
lemma Zz3
    (target Hs: ∀ p:M,CT p) {δ δ':ℝ} (hδ:δ≠ 0) (hδ':δ'≠ 0)
    {F G U:M→ Space} (hF:ContMDiff pM sM ∞ F)
    (hG:ContMDiff pM sM ∞ G) (hU:ContMDiff pM sM ∞ U):
    δ'^2 • (zbZ target δ' (F+U)-target)=
      δ^2 • (zbZ target δ F-Hs) - zlt target Hs δ δ' G U -
        zbN (F-G) U:=by
  rw [smul_sub,smul_sub,zO9 target hδ',
    zO9 target hδ]
  rw [← ZFd hF hG hU]
  unfold zlt
  abel
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open WE
local instance XFi:NormedAddCommGroup TF:=inferInstance
local instance XFj:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XFg: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XFh: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XFk (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zx3 {T S: ∀ p:M,CT p}
    (hT:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (T p)))
    (hS:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (S p)))
    {s C D:ℝ} {m:ℕ} (hs:0≤ s)
    (hbT:A.TW s m C T) (hbS:A.TW s m D S):
    A.TW s m (C+D) (T-S):=by
  intro i
  have he:A.zcd A.zap i (T-S)=
      A.zcd A.zap i T - A.zcd A.zap i S:=by
    funext x
    by_cases hx:x∈ (chart (i:M)).target <;>
      simp [zcd,localize,zdm,hx,smul_sub]
  change WE.WB univ s m (C+D) (A.zcd A.zap i (T-S))
  rw [he]
  exact (hbT i).sub uniqueDiffOn_univ hs
    (A.zgW A.zap A.zb1 i hT).contDiffOn
    (A.zgW A.zap A.zb1 i hS).contDiffOn (hbS i)
include A in
lemma zo9 {target: ∀ p:M,CT p}
    (ht:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (target p)))
    (δ:ℝ) {F:M→ Space} (hF:ContMDiff pM sM ∞ F):
    ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (zbZ target δ F p)):=
  (ht.sub_section (A.zgL hF)).const_smul_section
include A in
lemma ZNZ {target Hs: ∀ p:M,CT p}
    (ht:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (target p)))
    (hs:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (Hs p)))
    (δ δ':ℝ) {G U:M→ Space}
    (hG:ContMDiff pM sM ∞ G) (hU:ContMDiff pM sM ∞ U):
    ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (zlt target Hs δ δ' G U p)):=
  ((A.zgL (hG.add hU)).sub_section (A.zgL hG)).sub_section
    (hs.const_smul_section.sub_section ht.const_smul_section)
lemma Zz4 {target Hs: ∀ p:M,CT p}
    (ht:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (target p)))
    (hs:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (Hs p)))
    {δ δ' τ BH BE BC:ℝ} (hδ:δ≠ 0) (hδ':δ'≠ 0) (hτ:0≤ τ) (m:ℕ)
    {F G U:M→ Space} (hF:ContMDiff pM sM ∞ F)
    (hG:ContMDiff pM sM ∞ G) (hU:ContMDiff pM sM ∞ U)
    (hbH:A.TW τ m BH (zbZ target δ F-Hs))
    (hbE:A.TW τ m BE (zlt target Hs δ δ' G U))
    (hbC:A.TW τ m BC (zbN (F-G) U)):
    A.TW τ m ((δ'^2)⁻¹*(δ^2*BH+BE+BC))
      (zbZ target δ' (F+U)-target):=by
  have hHs:=(A.zo9 ht δ hF).sub_section hs
  have hEs:=A.ZNZ ht hs δ δ' hG hU
  have hCs:=A.zn7 (hF.sub hG) hU
  have h₁:=A.ziV hHs hbH (δ^2)
  rw [abs_of_nonneg (sq_nonneg δ)] at h₁
  have h₂:=A.zx3 hHs.const_smul_section hEs hτ h₁ hbE
  have h₃:=A.zx3 (hHs.const_smul_section.sub_section hEs) hCs hτ h₂ hbC
  have h₄:=A.ziV
    ((hHs.const_smul_section.sub_section hEs).sub_section hCs) h₃ ((δ'^2)⁻¹)
  rw [abs_inv,abs_of_nonneg (sq_nonneg δ')] at h₄
  have heq:zbZ target δ' (F+U)-target=(δ'^2)⁻¹ •
      (δ^2 • (zbZ target δ F-Hs) - zlt target Hs δ δ' G U -
        zbN (F-G) U):=by
    rw [← Zz3 target Hs hδ hδ' hF hG hU,
      smul_smul,inv_mul_cancel₀ (pow_ne_zero 2 hδ'),one_smul]
  rw [heq]
  exact h₄
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
local instance XoB:NormedAddCommGroup TF:=inferInstance
local instance XoC:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
local instance Xoz: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XoA: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
lemma zr9 {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (a:ℝ):
    zaA (a • F)=a^2 • zaA F:=by
  funext p
  ext v w
  have hd:(mfderiv pM sM (a • F) p:Plane→L[ℝ] Space)=
      a • (mfderiv pM sM F p:Plane→L[ℝ] Space):=
    const_smul_mfderiv ((hF p).mdifferentiableAt (by simp)) a
  change inner ℝ ((mfderiv pM sM (a • F) p:Plane→L[ℝ] Space) v)
    ((mfderiv pM sM (a • F) p:Plane→L[ℝ] Space) w)=
    a^2*inner ℝ (mfderiv pM sM F p v) (mfderiv pM sM F p w)
  have hv:=congrArg (fun L:Plane→L[ℝ] Space=>L (show Plane from v)) hd
  have hw:=congrArg (fun L:Plane→L[ℝ] Space=>L (show Plane from w)) hd
  change (mfderiv pM sM (a • F) p v:Space)=
    a • (mfderiv pM sM F p v:Space) at hv
  change (mfderiv pM sM (a • F) p w:Space)=
    a • (mfderiv pM sM F p w:Space) at hw
  calc
    _=inner ℝ (a • (mfderiv pM sM F p v:Space))
        (a • (mfderiv pM sM F p w:Space)):=
      congrArg₂ (fun x y:Space=>inner ℝ x y) hv hw
    _=_:=by rw [real_inner_smul_left,real_inner_smul_right]; ring
lemma ZGB {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (target: ∀ p:M,CT p) {δ:ℝ} (hδ:δ≠ 0) (hδ1:δ^2≤ 1):
    zbZ target δ (Real.sqrt (1-δ^2) • F)=
      target+(1-(δ^2)⁻¹) • (zaA F-target):=by
  rw [zbZ,zr9 hF,Real.sq_sqrt (sub_nonneg.mpr hδ1)]
  funext p
  ext v w
  change (δ^2)⁻¹*(target p v w-(1-δ^2)*zaA F p v w)=
    target p v w+(1-(δ^2)⁻¹)*(zaA F p v w-target p v w)
  field_simp
  ring
lemma zYG {δ:ℝ} (hδ1:δ^2≤ 1):
    |Real.sqrt (1-δ^2)-1| ≤ δ^2:=by
  have hsq:=Real.sq_sqrt (sub_nonneg.mpr hδ1)
  have hn:=Real.sqrt_nonneg (1-δ^2)
  have hu:Real.sqrt (1-δ^2)≤ 1:=by nlinarith [sq_nonneg δ]
  rw [abs_of_nonpos (sub_nonpos.mpr hu)]
  nlinarith
lemma ZBu {δ C:ℝ} (hδ:δ≠ 0)
    (hδ1:δ^2≤ 1) (hC:0≤ C):
    |1-(δ^2)⁻¹| * (δ^2*C)≤ C:=by
  have hinv:1≤ (δ^2)⁻¹:=(one_le_inv₀ (sq_pos_of_ne_zero hδ)).mpr hδ1
  rw [abs_of_nonpos (sub_nonpos.mpr hinv)]
  have he: -(1-(δ^2)⁻¹)*(δ^2*C)=(1-δ^2)*C:=by
    field_simp
    ring
  rw [he]
  nlinarith [sq_nonneg δ]
variable [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
lemma Za9 (A:SmoothingAtlas M)
    {F:M→ Space} (hF:ContMDiff pM sM ∞ F)
    {target: ∀ p:M,CT p}
    (htarget:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (target p)))
    {δ C s:ℝ} {m:ℕ} (hδ:δ≠ 0) (hδ1:δ^2≤ 1) (hC:0≤ C)
    (hb:A.TW s m (δ^2*C) (zaA F-target)):
    A.TW s m C
      (zbZ target δ (Real.sqrt (1-δ^2) • F)-target):=by
  have he:zbZ target δ (Real.sqrt (1-δ^2) • F)-target=
      (1-(δ^2)⁻¹) • (zaA F-target):=by
    rw [ZGB hF target hδ hδ1]
    abel
  rw [he]
  have hh:=A.ziV
    ((A.zgL hF).sub_section htarget) hb (1-(δ^2)⁻¹)
  intro i
  exact (hh i).mono_const (ZBu hδ hδ1 hC)
end SmoothingAtlas
end FS
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM zai Set Filter
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma zUr (p:M) {x:SM.Base}
    (hx:x∈ zeA p):
    Function.Injective (mfderiv 𝓘(ℝ,SM.Base) pM (zdn p) x):=by
  have hxt:x∈ (ccV p).target:=by rwa [zjr]
  have hs:zdn p x∈ (ccV p).source:=by
    rw [← zoP]
    exact (ccV p).map_target hxt
  have hi:=((zrJ p) x hx).contMDiffAt
    ((zhJ p).mem_nhds hx)
  have hc:=((zoO p) (zdn p x) hs).contMDiffAt
    ((ccV p).open_source.mem_nhds hs)
  have he:ccV p ∘ zdn p=ᶠ[𝓝 x] id:=by
    filter_upwards [(zhJ p).mem_nhds hx] with y hy
    change ccV p (zdn p y)=y
    rw [← zoP]
    exact (ccV p).right_inv (by rwa [zjr])
  have hd:(mfderiv pM 𝓘(ℝ,SM.Base) (ccV p) (zdn p x)).comp
      (mfderiv 𝓘(ℝ,SM.Base) pM (zdn p) x)=
      ContinuousLinearMap.id ℝ SM.Base:=by
    rw [← mfderiv_comp x (hc.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp)),
      he.mfderiv_eq,mfderiv_id]
    rfl
  intro v w hv
  have hvw:=congrArg (mfderiv pM 𝓘(ℝ,SM.Base)
    (ccV p) (zdn p x)) hv
  have hdv:=congrArg (fun L:SM.Base→L[ℝ] SM.Base=>L v) hd
  have hdw:=congrArg (fun L:SM.Base→L[ℝ] SM.Base=>L w) hd
  exact hdv.symm.trans (hvw.trans hdw)
lemma zzi (g:SmoothMetric M) (p:M) {x:SM.Base}
    (hx:x∈ zeA p):
    0 < zbP g p x 0∧
      0 < zbP g p x 0 * zbP g p x 2 - (zbP g p x 1)^2:=by
  apply (zvo _).mp
  intro v hv
  rw [zwe]
  exact Zae g (zUr p hx) hv
end SR
end
section
open Set Manifold Filter
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [CompactSpace M]
lemma zWB (V:M→ Set M)
    (hV: ∀ p,IsOpen (V p)) (hpV: ∀ p,p∈ V p):
    ∃ A:SmoothingAtlas M,
      (∀ i:A.centers,tsupport (A.weight i) ⊆ V (i:M))∧
      ∀ (i:A.centers) (x:M),x∈ tsupport (A.weight i)→
        A.outer i=ᶠ[𝓝 x] (fun _=>1):=by
  classical
  obtain ⟨t,ψ,hψ,hsupp,_,_,hsum⟩:=
    zai.zwr (E:=Plane)
      (fun p:M=>V p ∩ (chart p).source)
      (fun p=>(hV p).inter (chart p).open_source)
      (fun p=>⟨hpV p,by rw [chart_source]; exact mem_chart_source Plane p⟩)
  have hchart (i:t):tsupport (ψ i) ⊆ (chart (i:M)).source:=
    fun x hx=>(hsupp i hx).2
  have hout: ∀ i:t,∃ χ:M→ ℝ,
      ContMDiff pM 𝓘(ℝ) ∞ χ∧
      tsupport χ ⊆ (chart (i:M)).source∧
      ∀ x∈ tsupport (ψ i),χ=ᶠ[𝓝 x] (fun _=>1):=by
    intro i
    have hc:IsCompact (tsupport (ψ i)):=(isClosed_tsupport _).isCompact
    obtain ⟨B,hB,hKB,hBc⟩:=hc.exists_isOpen_closure_subset
      (((hV (i:M)).inter (chart (i:M)).open_source).mem_nhdsSet.mpr (hsupp i))
    obtain ⟨O,hO,hKO,hOc⟩:=hc.exists_isOpen_closure_subset (hB.mem_nhdsSet.mpr hKB)
    obtain ⟨χ,hχ,_,hχs,hχone⟩:=
      exists_contMDiff_support_eq_eq_one_iff (I:=pM) (n:=(⊤ :ℕ∞))
        hB isClosed_closure hOc
    refine ⟨χ,hχ,?_,?_⟩
    · change closure (Function.support χ) ⊆ _
      rw [hχs]
      exact fun x hx=>(hBc hx).2
    · intro x hx
      filter_upwards [hO.mem_nhds (hKO hx)] with y hy
      exact (hχone y).mp (subset_closure hy)
  choose χ hχ hχs hχone using hout
  let A:SmoothingAtlas M:=
    ⟨t,ψ,χ,hψ,hchart,hχ,hχs,fun i x hx=>(hχone i x hx).eq_of_nhds,hsum⟩
  exact ⟨A,(fun i x hx=>(hsupp i hx).1),hχone⟩
end FS
end SR
end
section
open Set Manifold Filter TopologicalSpace
open scoped ContDiff Manifold Topology BigOperators
namespace SR
open SM RM zai
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
public def zpC.zuG {F:M→ Space} {H:Base→ zae.Tensor} {p:M}
    (P:zpC F H p):zaT where
  ξ:=P.ξ
  Q:=P.Q
  decomposition:=P.decomposition
  nonzero:=fun j=>((P.admissible _ P.centerO).2.2.1 j).1
namespace FS
open JP JP.Perturbation
omit [IsManifold pM ∞ M] in
lemma zuL (p x:M):
    pI (chart p x)=za9 (chartAt Plane p x):=rfl
variable [T2Space M] [CompactSpace M]
lemma Zwu {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (hImm: ∀ p,Function.Injective (mfderiv pM sM F p))
    (hB: ∀ p,∃ v w:SM.Base,
      zaf (zaG F p) v w (zbd p)≠ 0)
    (H:M→ SM.Base→ zae.Tensor)
    (hH: ∀ p,ContinuousAt (H p) (zbd p))
    (hH0: ∀ p,0 < H p (zbd p) 0)
    (hHdet: ∀ p,0 < H p (zbd p) 0 * H p (zbd p) 2 -
      (H p (zbd p) 1)^2):
    ∃ (A:SmoothingAtlas M) (P: ∀ p,zpC F (H p) p),
      (∀ i:A.centers,tsupport (A.weight i) ⊆ (P (i:M)).V)∧
      (∀ i x,x∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 x] (fun _=>1))∧
      ∀ (i:A.centers) (x:SM.Base),
        x∈ (zad (A.zan i):Set SM.Base)→
        Function.Injective (fderiv ℝ (sC ∘ A.zab i F) x)∧
        (∀ j,0 < (P (i:M)).Q j (H (i:M) x))∧
        (∀ j,Good (zak (sC ∘ A.zab i F) x)
          ((P (i:M)).ξ j))∧
        (∀ j k,j≠ k→
          Good (zak (sC ∘ A.zab i F) x)
            ((P (i:M)).ξ j + (P (i:M)).ξ k)∧
          Good (zak (sC ∘ A.zab i F) x)
            ((P (i:M)).ξ j - (P (i:M)).ξ k)):=by
  classical
  let P: ∀ p,zpC F (H p) p:=fun p=>
    Classical.choice (zWw hF p (hImm p) (hB p) (hH p) (hH0 p) (hHdet p))
  obtain ⟨A,hsub,houter⟩:=zWB
    (fun p=>(P p).V) (fun p=>(P p).openV) (fun p=>(P p).centerV)
  refine ⟨A,P,hsub,houter,?_⟩
  intro i x hx
  change x∈ pI '' ((chart (i:M)) '' tsupport (A.weight i)) at hx
  rcases hx with ⟨y,⟨p,hp,rfl⟩,rfl⟩
  have hO:pI (chart (i:M) p)∈ (P (i:M)).O:=by
    simpa only [zuL] using (P (i:M)).mapsV p (hsub i hp)
  have he:=A.zki F i (houter i) hp
  have hder:=he.fderiv_eq (𝕜:=ℝ)
  have hsecond:=(zg8 he).eq_of_nhds
  have ha:=(P (i:M)).admissible _ hO
  rw [← hder,← hsecond] at ha
  exact ha
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace SR
namespace FS
open JP (Base)
variable {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
omit [CompactSpace M] in
lemma zjK (p:M):(chart p).MDifferentiable pM 𝓘(ℝ,Base):=
  ⟨(chart_smooth p).mdifferentiableOn (by simp),
    (zd1 p).mdifferentiableOn (by simp)⟩
end FS
end SR
end
section
open Set Manifold Filter
open scoped ContDiff Manifold Topology Matrix
namespace SR
open SM RM zai
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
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
namespace FS
namespace SmoothingAtlas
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
end SmoothingAtlas
end FS
end SR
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
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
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
namespace SR
namespace FS
open SM RM zai
open JP (pI)
open JP.Perturbation (zad)
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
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
end FS
end SR
end
section
open Set
namespace SR
namespace zai
open SM RM
lemma Zyy {ι X:Type} [TopologicalSpace X] {n:ℕ}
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
lemma Zx4 {ι X:Type} [Finite ι] [TopologicalSpace X] {n:ℕ}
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
end zai
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open SM RM zai
open JP.Perturbation (zad)
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZwD {ι:Type} [Finite ι]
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
end FS
end SR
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
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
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
lemma ZW7 {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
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
namespace SR
namespace FS
open SM RM zai
open JP JP.Perturbation
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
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
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open zae
open JP (pI)
open JP.Perturbation (zad)
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance XsF: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):
    NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):
    NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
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
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open SM RM zai
open JP.Perturbation (zad)
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [CompactSpace M]
local instance: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):
    NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):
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
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open SM RM zai
open JP JP.Perturbation
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):
    NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):
    NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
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
end FS
end SR
end
section
namespace SR
namespace zbr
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
end zbr
end SR
end
section
namespace SR
namespace zbr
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
end zbr
end SR
end
section
open Set Filter
open scoped Topology BigOperators
namespace SR
namespace zbr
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
end zbr
end SR
end
section
namespace SR
namespace zbr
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
end zbr
end SR
end
section
namespace SR
namespace RM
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
end RM
end SR
end
section
namespace SR
namespace zbr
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
end zbr
end SR
end
section
namespace SR
namespace zbr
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
end zbr
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold Bundle
open JP (Base)
local instance XfR:NormedAddCommGroup TF:=inferInstance
local instance XfS:NormedSpace ℝ TF:=inferInstance
local instance:CompleteSpace TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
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
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open WE
local instance Xpz:NormedAddCommGroup TF:=inferInstance
local instance XpA:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xpx: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xpy: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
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
end FS
end SR
end
section
namespace SR
namespace zbr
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
end zbr
end SR
end
section
namespace SR
namespace zbr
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
end zbr
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace RM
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
end RM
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
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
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
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
local instance XEB:NormedAddCommGroup TF:=inferInstance
local instance XEC:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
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
end FS
end SR
end
section
open scoped ContDiff
namespace SR
namespace FS
open JP (Base)
variable {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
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
end FS
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold
open JP (Base)
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
variable {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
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
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open WE JP
variable {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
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
lemma ZX2 {E W:Type}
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
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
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
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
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
end FS
end SR
end
section
namespace SR
namespace zbr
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
end zbr
end SR
end
section
namespace SR
namespace zbr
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
end zbr
end SR
end
section
namespace SR
namespace zbr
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
end zbr
end SR
end
section
open scoped BigOperators
namespace SR
namespace zbr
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
end zbr
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open WE
local instance XoR:NormedAddCommGroup TF:=inferInstance
local instance XoS:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XoP: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XoQ: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):
    NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):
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
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open WE
local instance ZZf:NormedAddCommGroup TF:=inferInstance
local instance ZZg:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance ZZe: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):
    NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):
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
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open JP JP.Perturbation zae zai WE zbx
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
variable {g:SmoothMetric M} {F:M→ Space}
public def zuB (r q:ℕ) (B₀ D E V W C δ δ' τ s t:ℝ):ℝ:=
  (δ'^2)⁻¹ * ((δ^2 + E*(V*(δ*τ))/τ) *
    (D*ze3 r*(B₀*(s/t)^r+C*(τ/t)^r)) +
      W*(δ*(τ/s)^(q+1)+δ^3/τ))
end zaI
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
local instance Xy7:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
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
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xot: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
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
end SmoothingAtlas
end FS
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
open SM Set Metric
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
end RM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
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
end RM
end SR
namespace SR
namespace RM
open SM zai Set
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
end RM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open Set zai SM RM zbj
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [CompactSpace M]
  {ι:Type} [Fintype ι]
public abbrev ztl:=ι × Fin (Fintype.card zbj.Label)
public def zyA (a:ι × (Index × Fin 3)):Fin (Fintype.card (ztl (ι:=ι))):=
  Fintype.equivFin (ztl (ι:=ι)) (a.1,zkS a.2)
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
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM zai Set Filter zbj
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [CompactSpace M]
  {ι:Type} [Fintype ι]
omit [T2Space M] [CompactSpace M] in
lemma zIc (p:ι→ M) (ψ:ι→ M→ ℝ)
    (hsource: ∀ i,tsupport (ψ i) ⊆ (chartAt Plane (p i)).source)
    (hcompact: ∀ i,HasCompactSupport (ψ i))
    {ε C:ℝ} (hε:0 < ε) (σ:Type):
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
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zai
open SM RM
lemma ZQq {n:ℕ} (B C:Fin 3→ RVec n) (v:Base):
    zaF (B-C) v=zaF B v-zaF C v:=by
  simp only [zaF,Pi.sub_apply,smul_sub]
  abel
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
end zai
end SR
namespace SR
namespace WE
open Set
lemma WB.zUe {E G:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
end WE
end SR
namespace SR
namespace RM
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
end RM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zai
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
end zai
end SR
namespace SR
namespace zai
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
end zai
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zai
open SM RM WE Set
lemma zVr {h:ℝ} (hh:0 < h) (a:zbj.Index) {p:Base}
    (hp:p∈ tsupport (zbj.cutoff h a)):‖p-h • zbj.center a‖ ≤ 3*h:=by
  obtain ⟨hp1,hp2⟩:=zbj.zDP hh a hp
  change max |p.1-h*a.1| |p.2-h*a.2| ≤ 3*h
  exact max_le hp1.le hp2.le
end zai
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zai
open SM RM
lemma ZsJ (ξ:Base):‖ξ‖^2≤ ξ.1^2 + ξ.2^2:=by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  rcases le_total |ξ.1| |ξ.2| with h | h
  · rw [max_eq_right h,sq_abs]
    linarith [sq_nonneg ξ.1]
  · rw [max_eq_left h,sq_abs]
    linarith [sq_nonneg ξ.2]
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
end zai
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP WE
variable {M V:Type} [TopologicalSpace M] [ChartedSpace Plane M]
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
end FS
end SR
end
section
open scoped BigOperators
namespace SR
namespace zbr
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
end zbr
end SR
end
section
namespace SR
namespace zbr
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
end zbr
end SR
end
section
namespace SR
namespace FS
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
end FS
end SR
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
open WE zai RM
lemma ZIw (m:ℕ) {C J W:ℝ→ ℝ}
    (hC:zar C) (hJ:zar J) (hW:zar W):
    zar (fun x=>zm6 m (C x) (J x) (W x)):=
  hW.mul (((za4 (Nat.cast_nonneg m.factorial)).mul hC).mul (hJ.pow m))
end JP
end SR
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR
namespace zbj
open JP
lemma ZSX {K:Compacts Base}
    (f:zah (F:=ℝ) K) {a:Finset Index} {h:ℝ}
    (hh:0 < h) (hK:(K:Set Base) ⊆ zcN a h) (x:Base):
    (∑ k:a,(zhB f hh hK k.val x)^2)=(f x)^2:=by
  classical
  by_cases hf:f x=0
  · simp [zPd,hf]
  have hxK:x∈ (K:Set Base):=by
    by_contra hx
    exact hf (by simpa only [Pi.zero_apply] using f.zero_on_compl hx)
  have hsum:=zMF
    (zero_lt_one.trans_le (zBH hh (znO a h (hK hxK))))
  have hco:(∑ k:a,(zd4 a h k.val x)^2)=
      ∑ k∈ a,(zd4 a h k x)^2:=
    Finset.sum_coe_sort a (fun k=>(zd4 a h k x)^2)
  simp only [zPd,mul_pow]
  rw [← Finset.mul_sum,hco,hsum,mul_one]
end zbj
end SR
namespace SR
namespace JP
namespace Perturbation
open zae zai RM zbx zbj
lemma ZmZ {n:ℕ} {P:Fin 3→ Fin n→ Expression}
    {ε τ:ℝ} {G:Base→ Space} {hG:ContDiff ℝ ∞ G}
    {a:Finset Index} {h:ℝ} {K₀:Compacts SM.Base}
    (χ:zah (F:=ℝ) K₀) (hh:0 < h)
    (hK₀:(K₀:Set SM.Base) ⊆ zcN a h)
    {φ:a→ Fin 3→ Base→ ℝ} {K:a→ Fin 3→ Compacts Base} {s:ℝ≥0}
    {c: ∀ k j,zau P ε G hG (φ k j) (K k j) τ s}
    {r ρ R:ℝ} {reference:SM.Base→ Tensor}
    (d: ∀ k j,zbM (c k j) r ρ R reference) (hρ:0 < ρ)
    (Q:a→ zaT) (w:a→ Fin 3→ ℝ)
    (hw: ∀ k j,w k j≠ 0)
    (hphase: ∀ k j,zaB (φ k j)=za5 (w k j • (Q k).ξ j))
    (hcutoff: ∀ k j x,x∈ (c k j).e.source→
      (d k j).cutoff ((c k j).e x)=zhB χ hh hK₀ k.val x / w k j)
    (hform: ∀ k j x,x∈ (c k j).e.source→ (d k j).form ((c k j).e x)=(Q k).Q j)
    (hsupport: ∀ k j,tsupport (zhB χ hh hK₀ k.val) ⊆ (c k j).e.source)
    {A:SM.Base→ Tensor} (hA:ContDiff ℝ ∞ A)
    (hball:zaW univ reference r A):
    zlb (fun t:a × Fin 3=>d t.1 t.2) hρ A=
      fun x=>(χ x)^2 • A x:=by
  classical
  have hcell (k:a):=zR8 (d k) hρ
    (zhB χ hh hK₀ k.val) (Q k) (w k) (hw k) (hphase k)
    (hcutoff k) (hform k) (hsupport k) hA hball
  funext x
  change (∑ t:a × Fin 3,(d t.1 t.2).leading hρ A x)=_
  rw [Fintype.sum_prod_type]
  simp_rw [show ∀ k:a,(∑ j:Fin 3,(d k j).leading hρ A x)=
    (zhB χ hh hK₀ k.val x)^2 • A x from fun k=>congrFun (hcell k) x]
  rw [← Finset.sum_smul,ZSX]
end Perturbation
end JP
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open JP JP.Perturbation zae zai
open zbj (Index zcN zhB)
local instance XlJ:NormedAddCommGroup TF:=inferInstance
local instance XlK:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XlH: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XlI: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
local instance {a:A.centers→ Finset Index}:DecidableEq (Σ i,((a i) × Fin 3)):=
  Classical.decEq _
lemma ZAv
    {a:A.centers→ Finset Index} {h:ℝ} (hh:0 < h)
    (hcover: ∀ i,(zad (A.zan i):Set SM.Base) ⊆
      zcN (a i) h)
    {n:A.centers→ ℕ} {P: ∀ i,Fin 3→ Fin (n i)→ Expression}
    {G:A.centers→ Base→ JP.Space} {hG: ∀ i,ContDiff ℝ ∞ (G i)}
    {φ: ∀ i,((a i) × Fin 3)→ Base→ ℝ}
    {K: ∀ i,((a i) × Fin 3)→ TopologicalSpace.Compacts Base}
    {τ:ℝ} {s:ℝ≥0}
    {c: ∀ i j,zau (P i) 0 (G i) (hG i) (φ i j) (K i j) τ s}
    {r:A.centers→ ℝ} {ρ R:ℝ}
    {reference:A.centers→ SM.Base→ Tensor}
    (d: ∀ i j,zbM (c i j) (r i) ρ R (reference i)) (hρ:0 < ρ)
    (Q: ∀ i,(a i)→ zaT) (w: ∀ i,(a i)→ Fin 3→ ℝ)
    (hw: ∀ i k j,w i k j≠ 0)
    (hphase: ∀ i k j,zaB (φ i (k,j))=za5 (w i k j • (Q i k).ξ j))
    (hcutoff: ∀ i k j x,x∈ (c i (k,j)).e.source→
      (d i (k,j)).cutoff ((c i (k,j)).e x)=
        zhB (A.zer i) hh (hcover i) k.val x / w i k j)
    (hform: ∀ i k j x,x∈ (c i (k,j)).e.source→
      (d i (k,j)).form ((c i (k,j)).e x)=(Q i k).Q j)
    (hsupport: ∀ i k j,tsupport (zhB
      (A.zer i) hh (hcover i) k.val) ⊆ (c i (k,j)).e.source)
    (hK: ∀ i j,(zad (K i j):Set SM.Base) ⊆
      (zad (A.zan i):Set SM.Base))
    (u: ∀ x:M,CT x)
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (u x)))
    (hsym: ∀ p v v',u p v v'=u p v' v)
    (hball: ∀ i,zbx.zaW univ (reference i) (r i) (A.zaw i u))
    {δ:ℝ} (hδ:δ≠ 0) (hτ:τ≠ 0) (q:ℕ):
    zaA (sC.symm ∘ A.zjT d hρ δ q u)=
      δ^2 • (u + A.zba (fun i=>
        zez (d i) hρ δ q (A.zaw i u))) +
      A.zba (fun k x=>(A.zaY k x)^2 • RM.zgO τ
        (fun b:Σ i,((a i) × Fin 3)=>A.zab k (A.ziN (φ:=φ) b.1 b.2))
        (fun b:Σ i,((a i) × Fin 3)=>A.zab k
          (A.ziM d hρ δ q u b.1 b.2)) x):=by
  classical
  have hleading (i:A.centers):
      zlb (d i) hρ (A.zaw i u)=A.zq5 u i:=by
    have hi:=ZmZ (A.zer i) hh (hcover i)
      (fun k j=>d i (k,j)) hρ (Q i) (w i) (hw i) (hphase i) (hcutoff i)
      (hform i) (hsupport i) (A.zkg i hu) (hball i)
    rw [hi]
    funext x
    exact (A.zHg i u x).symm
  have he:(fun i=>zlb (d i) hρ (A.zaw i u) +
      zez (d i) hρ δ q (A.zaw i u))=
      A.zq5 u + (fun i=>zez (d i) hρ δ q (A.zaw i u)):=by
    funext i
    rw [hleading]
    rfl
  rw [A.zW0 d hρ hδ hτ q u hK,he,
    A.zh9,A.zHj u hsym]
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open JP JP.Perturbation zae zai
open zbj (Index zcN zhB)
local instance XlV:NormedAddCommGroup TF:=inferInstance
local instance XlW:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XlT: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XlU: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XlX (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
local instance {a:A.centers→ Finset Index}:DecidableEq (Σ i,((a i) × Fin 3)):=
  Classical.decEq _
lemma ZAy
    {a:A.centers→ Finset Index} {h:ℝ} (hh:0 < h)
    (hcover: ∀ i,(zad (A.zan i):Set SM.Base) ⊆
      zcN (a i) h)
    {n:A.centers→ ℕ} {P: ∀ i,Fin 3→ Fin (n i)→ Expression}
    {G:A.centers→ Base→ JP.Space} {hG: ∀ i,ContDiff ℝ ∞ (G i)}
    {φ: ∀ i,((a i) × Fin 3)→ Base→ ℝ}
    {K: ∀ i,((a i) × Fin 3)→ TopologicalSpace.Compacts Base}
    {τ:ℝ} {s:ℝ≥0}
    {c: ∀ i j,zau (P i) 0 (G i) (hG i) (φ i j) (K i j) τ s}
    {r:A.centers→ ℝ} {ρ R:ℝ}
    {reference:A.centers→ SM.Base→ Tensor}
    (d: ∀ i j,zbM (c i j) (r i) ρ R (reference i)) (hρ:0 < ρ)
    (Q: ∀ i,(a i)→ zaT) (w: ∀ i,(a i)→ Fin 3→ ℝ)
    (hw: ∀ i k j,w i k j≠ 0)
    (hphase: ∀ i k j,zaB (φ i (k,j))=za5 (w i k j • (Q i k).ξ j))
    (hcutoff: ∀ i k j x,x∈ (c i (k,j)).e.source→
      (d i (k,j)).cutoff ((c i (k,j)).e x)=
        zhB (A.zer i) hh (hcover i) k.val x / w i k j)
    (hform: ∀ i k j x,x∈ (c i (k,j)).e.source→
      (d i (k,j)).form ((c i (k,j)).e x)=(Q i k).Q j)
    (hsupport: ∀ i k j,tsupport (zhB
      (A.zer i) hh (hcover i) k.val) ⊆ (c i (k,j)).e.source)
    (hK: ∀ i j,(zad (K i j):Set SM.Base) ⊆
      (zad (A.zan i):Set SM.Base))
    (u: ∀ x:M,CT x)
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (u x)))
    (hsym: ∀ p v v',u p v v'=u p v' v)
    (hball: ∀ i,zbx.zaW univ (reference i) (r i) (A.zaw i u))
    {δ:ℝ} (hδ:δ≠ 0) (hτ:τ≠ 0) (q:ℕ):
    A.zrZ d hρ δ q u=
      δ^2 • (u+A.zgj (fun i=>zez (d i) hρ δ q) u):=by
  have hg:=A.ZAv hh hcover d hρ Q w hw hphase hcutoff hform
    hsupport hK u hu hsym hball hδ hτ q
  have hs:=A.zW1 d hρ hδ hτ q u hK
  change zaA (sC.symm ∘ A.zjT d hρ δ q u)=
    δ^2 • (u+A.zgj (fun i=>zez (d i) hρ δ q) u) +
      A.zr0 d hρ δ q u at hg
  exact add_right_cancel (hs.symm.trans hg)
lemma ZAz
    {a:A.centers→ Finset Index} {h:ℝ} (hh:0 < h)
    (hcover: ∀ i,(zad (A.zan i):Set SM.Base) ⊆
      zcN (a i) h)
    {n:A.centers→ ℕ} {P: ∀ i,Fin 3→ Fin (n i)→ Expression}
    {G:A.centers→ Base→ JP.Space} {hG: ∀ i,ContDiff ℝ ∞ (G i)}
    {φ: ∀ i,((a i) × Fin 3)→ Base→ ℝ}
    {K: ∀ i,((a i) × Fin 3)→ TopologicalSpace.Compacts Base}
    {τ:ℝ} {s:ℝ≥0}
    {c: ∀ i j,zau (P i) 0 (G i) (hG i) (φ i j) (K i j) τ s}
    {r:A.centers→ ℝ} {ρ R:ℝ}
    {reference:A.centers→ SM.Base→ Tensor}
    (d: ∀ i j,zbM (c i j) (r i) ρ R (reference i)) (hρ:0 < ρ)
    (Q: ∀ i,(a i)→ zaT) (w: ∀ i,(a i)→ Fin 3→ ℝ)
    (hw: ∀ i k j,w i k j≠ 0)
    (hphase: ∀ i k j,zaB (φ i (k,j))=za5 (w i k j • (Q i k).ξ j))
    (hcutoff: ∀ i k j x,x∈ (c i (k,j)).e.source→
      (d i (k,j)).cutoff ((c i (k,j)).e x)=
        zhB (A.zer i) hh (hcover i) k.val x / w i k j)
    (hform: ∀ i k j x,x∈ (c i (k,j)).e.source→
      (d i (k,j)).form ((c i (k,j)).e x)=(Q i k).Q j)
    (hsupport: ∀ i k j,tsupport (zhB
      (A.zer i) hh (hcover i) k.val) ⊆ (c i (k,j)).e.source)
    (hK: ∀ i j,(zad (K i j):Set SM.Base) ⊆
      (zad (A.zan i):Set SM.Base))
    (u: ∀ x:M,CT x)
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (u x)))
    (hsym: ∀ p v v',u p v v'=u p v' v)
    (hball: ∀ i,zbx.zaW univ (reference i) (r i) (A.zaw i u))
    {δ:ℝ} (hδ:δ≠ 0) (hτ:τ≠ 0) (q:ℕ)
    (f: ∀ x:M,CT x)
    (hf:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (f x)))
    {m:ℕ} {C:ℝ} (hτpos:0 < τ) (hτs:τ≤ s)
    (hres:A.TW s m C
      (u+A.zgj (fun i=>zez (d i) hρ δ q) u-f)):
    A.TW τ m (δ^2*C) (A.zrZ d hρ δ q u-δ^2 • f):=by
  have hmean:=A.ZAy hh hcover d hρ Q w hw hphase hcutoff hform
    hsupport hK u hu hsym hball hδ hτ q
  have hμ:=A.zmn
    (fun i=>zIJ (d i) hρ δ q (A.zaw i u))
  have hr:=(hu.add_section hμ).sub_section hf
  have hb:A.TW τ m C
      (u+A.zgj (fun i=>zez (d i) hρ δ q) u-f):=
    fun i=>(hres i).zdg hτpos.le hτs
  have hh:=A.ziV hr hb (δ^2)
  rw [abs_of_nonneg (sq_nonneg δ)] at hh
  rw [hmean,← smul_sub]
  exact hh
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open JP zae RM
local instance Xyy:NormedAddCommGroup TF:=inferInstance
local instance Xyz:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xyx: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZKE (B:ℕ→ ℝ→ ℝ)
    (hB: ∀ m,zar (B m)):
    ∃ R:ℕ→ ℝ→ ℝ,(∀ m,zar (R m))∧
      (∀ m x,1≤ x→ 1≤ R m x∧B m x≤ R m x)∧
    ∀ x:ℝ,1≤ x→ ∀ s:ℝ,0 < s→ s≤ 1→
    ∀ u: ∀ y:M,CT y,
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun y=>TotalSpace.mk' TF y (u y))→
      (∀ m,A.TW s m (B m x) u)→
      ∀ i m,WE.WB univ s m (R m x) (A.zaw i u):=by
  classical
  choose D hD hread using A.zHh
  let R:=fun m x=>1+B m x+D m*B m x
  have hR (m:ℕ):zar (R m):=
    ((za4 zero_le_one).add (hB m)).add
      ((za4 (zero_le_one.trans (hD m))).mul (hB m))
  have hB0 (m:ℕ) (x:ℝ) (hx:1≤ x):0≤ B m x:=by
    obtain ⟨_,_,_,hh⟩:=hB m
    exact (hh x hx).1
  refine ⟨R,hR,?_,?_⟩
  · intro m x hx
    have hb:=hB0 m x hx
    have hd:=zero_le_one.trans (hD m)
    dsimp [R]
    constructor <;> nlinarith
  · intro x hx s hs hs1 u hu hb i m
    have he:=A.zk1 hu hs (hB0 m x hx) (hb m)
    have hh:=hread m i (A.zaC u) s (B m x) hs hs1 (hB0 m x hx)
      (A.zop hu) he
    rw [A.zlC] at hh
    apply hh.mono_const
    dsimp [R]
    linarith [hB0 m x hx]
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open JP JP.Perturbation zae
local instance XlD:NormedAddCommGroup TF:=inferInstance
local instance XlE:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XlC: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
open zai zbj
local instance {s:A.centers→ Finset Index}:DecidableEq (A.zem s):=Classical.decEq _
lemma ZAu (g:SmoothMetric M) (V:Finset SM.Base)
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    {ε κ b D₀:ℝ} (hε:0 < ε) (hκ:0 < κ) (hb:0 < b)
    (FJ C J B Y:ℕ→ ℝ→ ℝ) (H:ℝ→ ℝ)
    (hFJ: ∀ m,RM.zar (FJ m))
    (hFJ1: ∀ m x,1≤ x→ 1≤ FJ m x)
    (hC: ∀ m,RM.zar (C m))
    (hJ: ∀ m,RM.zar (J m))
    (hB: ∀ m,RM.zar (B m))
    (hY: ∀ m,RM.zar (Y m)) (hH:RM.zar H)
    (hH1: ∀ x,1≤ x→ 1≤ H x) (hY1: ∀ m x,1≤ x→ 1≤ Y m x)
    (hC1: ∀ m x,1≤ x→ 1≤ C m x)
    (hB1: ∀ m x,1≤ x→ 1≤ B m x) (q:ℕ):
    ∃ e:ℕ,∃ E:ℝ,∃ P Q:ℕ→ ℝ→ ℝ,1≤ E∧
      (∀ m,RM.zar (P m))∧
      (∀ m,RM.zar (Q m))∧
      ∀ (h:ℝ) (a:A.centers→ Finset Index)
        (ξ:zcQ (ι:=A.centers)→ SM.Base)
        (w:zcQ (ι:=A.centers)→ ℝ),
      (∀ l,1≤ w l)→
      (∀ l:A.zem a,w (A.zhK l) • ξ (A.zhK l)∈ V)→
      ∀ n:ℕ,Fintype.card (A.zem a)≤ n→ ∀ x:ℝ,1≤ x→ (n:ℝ)≤ H x→ ∀ r:ℝ,0 < r→
      ∀ (F:M→ Space) (hF:ContMDiff pM sM ∞ F),
      (∀ l p,zhb (fun i:A.centers=>(i:M)) A.weight a h l p→
        zk9 F (l.1:M) p≠ 0∧zcc F (l.1:M) p≠ 0∧
        ε*‖zcc F (l.1:M) p‖ ≤
          ‖zaF (zcc F (l.1:M) p) (-(ξ l).2,(ξ l).1)‖)→
      zk5 (fun i:A.centers=>(i:M)) A.weight a h κ ξ w F→
      (∀ k y,y∈ (zad (A.zan k):Set SM.Base)→
        Function.Injective (fderiv ℝ (sC ∘ A.zab k F) y))→
      (∀ k y,y∈ (zad (A.zan k):Set SM.Base)→
        b≤ ‖RM.zak (sC ∘ A.zab k F) y‖)→
      (∀ k y,y∈ (zad (A.zan k):Set SM.Base)→
        ‖(NF.gramDet
          (SM.zaa SM.dx (sC ∘ A.zab k F) y)
          (SM.zaa SM.dy (sC ∘ A.zab k F) y))⁻¹‖ ≤ D₀)→
      ∀ {φ: ∀ i,((a i) × Fin 3)→ JP.Base→ ℝ}
        {τ:ℝ} {s:ℝ≥0}
        {c: ∀ i j,zau za8 0
          (A.zaj i F) (A.za3 i hF) (φ i j)
          (A.zif i (a i) h j.1.val) τ s}
        {ρ R:ℝ}
        (d: ∀ i j,zbM (c i j) (A.zeR*r) ρ R (A.zaw i g.inner)),
      (∀ i j,φ i j=za5 (w (i,j.1.val,j.2) • ξ (i,j.1.val,j.2)) ∘
        pI)→
      (∀ i j,(c i j).C=(fun m=>C m x)∧(c i j).J=(fun m=>J m x)∧
        ∀ m,(c i j).D m=0)→
      ∀ _hρ:0 < ρ,0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      (∀ m,ρ⁻¹≤ B m x)→
      ρ⁻¹≤ H x→
      (∀ i j m,(d i j).budgets.inv m≤ B m x∧(d i j).budgets.chi m≤ B m x∧
        (d i j).budgets.forms m≤ B m x∧(d i j).budgets.pull m≤ B m x∧
        (d i j).budgets.psi m≤ B m x∧(d i j).budgets.normal m≤ B m x∧
        (d i j).budgets.mode m≤ B m x)→
      (∀ k m j,j≤ m+3→ WE.WB univ 1 j
        (FJ m x/(s:ℝ)^(j-2)) (sC ∘ A.zab k F))→
      (hh:0 < h)→
      (hcover: ∀ i,(zad (A.zan i):Set SM.Base) ⊆
        zcN (a i) h)→
      ∀ Qb: ∀ i,(a i)→ zaT,
      (∀ i k j,zaB (φ i (k,j))=za5 (w (i,k.val,j) • (Qb i k).ξ j))→
      (∀ i k j y,y∈ (c i (k,j)).e.source→ (d i (k,j)).cutoff ((c i (k,j)).e y)=
        zhB (A.zer i) hh (hcover i) k.val y / w (i,k.val,j))→
      (∀ i k j y,y∈ (c i (k,j)).e.source→
        (d i (k,j)).form ((c i (k,j)).e y)=(Qb i k).Q j)→
      (∀ i k j,tsupport (zhB (A.zer i) hh (hcover i) k.val) ⊆
        (c i (k,j)).e.source)→
      (τ/s)≤ min 1 ((r-r/2)/(2*(E*x^e)))→
      ∀ f: ∀ y:M,CT y,
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun y=>TotalSpace.mk' TF y (f y))→
      (∀ y v v',f y v v'=f y v' v)→
      (∀ y,‖A.zaC f y-A.zaC g.inner y‖ ≤ r/2)→
      (∀ m,A.TW s m (Y m x) f)→
      ∀ δ:ℝ,0 < δ→ δ≤ τ→
      ∃ U:M→ Space,ContMDiff pM sM ∞ U∧
        (∀ m,A.WB τ m (P m x*(δ*τ)) U)∧
        (∀ m,A.TW τ m (Q m x*(δ*(τ/s)^(q+1)+δ^3/τ))
          (zaA (F+U)-zaA F-δ^2 • f)):=by
  classical
  obtain ⟨e,E,S,T,hE,hS,hT,htrial⟩:=
    A.ZJ4 q B (fun _=>H) Y hB (fun _=>hH) hY
  obtain ⟨Rb,hRb,hRb1,hread⟩:=A.ZKE S hS
  let B':=fun m x=>1+B m x+Rb m x
  have hB' (m:ℕ):RM.zar (B' m):=
    ((RM.za4 zero_le_one).add (hB m)).add (hRb m)
  have hB'1 (m:ℕ) (x:ℝ) (hx:1≤ x):1≤ B' m x:=by
    have hb:=hB1 m x hx
    have hr:=(hRb1 m x hx).1
    dsimp [B']; linarith
  have hBB' (m:ℕ) (x:ℝ) (hx:1≤ x):B m x≤ B' m x:=by
    have hr:=(hRb1 m x hx).1
    dsimp [B']; linarith
  have hRB' (m:ℕ) (x:ℝ) (hx:1≤ x):Rb m x≤ B' m x:=by
    have hb:=hB1 m x hx
    dsimp [B']; linarith
  obtain ⟨α,β,γ,ζ,D,hα,hβ,hγ,hζ,hD,hinc⟩:=A.ZAx V houter hε hκ hb
    FJ C J B B' hFJ hFJ1 hC hJ hB hB' hC1 hB'1 q
  let P:=zYd α β H
  let Q:=zYc α β γ ζ T D H
  refine ⟨e,E,P,Q,hE,ZAr α β H hα hβ hH,
    ZAp α β γ ζ T D H hα hβ hγ hζ hT hD hH,?_⟩
  intro h a ξ w hw hV n hn x hx hnH r hr F hF hlocal hpairs hImm hnormal hgram
    φ τ s c ρ R d hφ hc hρ hτ hs hτs hs1 hρB hρH hbud hFjets hh hcover Qb hphase
    hcut hform hsup hsmall f hf hsym hnear hsize δ hδ hδτ
  have hK (i:A.centers) (j:(a i) × Fin 3):
      (zad (A.zif i (a i) h j.1.val):Set SM.Base) ⊆
      (zad (A.zan i):Set SM.Base):=
    Set.image_mono (A.zyG i (a i) h j.1.val)
  have hcard (i:A.centers):(Fintype.card ((a i) × Fin 3):ℝ)≤ H x:=by
    have hi:Fintype.card ((a i) × Fin 3)≤ n:=
      (Fintype.card_le_of_injective (fun j:(a i) × Fin 3=>(⟨i,j⟩:A.zem a))
        (by intro j k he; exact eq_of_heq (Sigma.mk.inj he).2)).trans hn
    exact (Nat.cast_le.mpr hi).trans hnH
  obtain ⟨u,hu,husym,_,huball,husize,hures⟩:=htrial x hx g.inner g.contMDiff r hr d hρ
    hτ hs hτs hs1 (fun _=>hH1 x hx) (fun m=>hY1 m x hx)
    (fun i _=>⟨hcard i,hρH⟩) hbud hsmall f hf hsym hnear hsize δ hδ
  have hub (i:A.centers) (m:ℕ):=hread x hx s hs hs1 u hu husize i m
  have hbud' (i:A.centers) (j:(a i) × Fin 3) (m:ℕ):
      (d i j).budgets.inv m≤ B' m x∧(d i j).budgets.forms m≤ B' m x∧
      (d i j).budgets.psi m≤ B' m x∧(d i j).budgets.normal m≤ B m x:=
    ⟨(hbud i j m).1.trans (hBB' m x hx),
      (hbud i j m).2.2.1.trans (hBB' m x hx),
      (hbud i j m).2.2.2.2.1.trans (hBB' m x hx),(hbud i j m).2.2.2.2.2.1⟩
  have hmean (m:ℕ):A.TW τ m (δ^2*T m x*(τ/s)^(q+1))
      (A.zrZ d hρ δ q u-δ^2 • f):=by
    have he:=A.ZAz hh hcover d hρ Qb (fun i k j=>w (i,k.val,j))
      (fun i k j=>(zero_lt_one.trans_le (hw (i,k.val,j))).ne') hphase hcut hform hsup hK
      u hu husym huball hδ.ne' hτ.ne' q f hf hτ hτs (hures m)
    convert he using 1
    ring
  obtain ⟨U,hU,hUb,hUe⟩:=hinc h a ξ w hw hV n hn x hx F hF hlocal hpairs hImm hnormal
    hgram d hφ hc hρ hτ hs hτs hs1 (fun m=>(hρB m).trans (hBB' m x hx)) hbud' hFjets
    δ hδ hδτ u hu huball (fun i m=>(hub i m).mono_const (hRB' m x hx)) f hf
    (fun m=>δ^2*T m x*(τ/s)^(q+1)) hmean
  have hn0:0≤ (n:ℝ):=Nat.cast_nonneg _
  have hnon (Z:ℕ→ ℝ→ ℝ) (hz: ∀ m,RM.zar (Z m)) (m:ℕ):
      0≤ Z m x:=by obtain ⟨_,_,_,hp⟩:=hz m; exact (hp x hx).1
  refine ⟨U,hU,?_,?_⟩
  · intro m i
    apply (hUb m i).mono_const
    exact ZAq (hnon α hα m) (hnon β hβ m) hn0 hnH hδ.le hτ.le
  · intro m i
    apply (hUe m i).mono_const
    exact ZAo (hnon α hα (m+1)) (hnon β hβ (m+1))
      (hnon γ hγ m) (hnon ζ hζ m) (hnon T hT m) (hD m) hn0 hnH hδ.le hτ hδτ
      (hτs.trans hs1) (pow_nonneg (div_nonneg hτ.le hs.le) _)
end SmoothingAtlas
end FS
end SR
end
section
open scoped BigOperators ContDiff Manifold
namespace SR
namespace FS
open zbj
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zYi (s:A.centers→ Finset Index):
    (Fintype.card (A.zem s):ℝ)=3*∑ i:A.centers,((s i).card:ℝ):=by
  classical
  simp only [zem,Fintype.card_sigma,Fintype.card_prod,Fintype.card_coe,
    Fintype.card_fin,Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
end SmoothingAtlas
end FS
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zae
open SM RM zai WE
lemma ZDi (p:ℕ→ ℕ) (A:ℕ→ ℝ)
    (B P:ℕ→ ℝ→ ℝ) (hA: ∀ m,0≤ A m)
    (hB: ∀ m,zar (B m)) (hP: ∀ m,zar (P m)) (m:ℕ):
    zar (fun x=>zhN p A
      (fun r=>B r x) (fun r=>P r x) m):=
  ((((za4 zero_le_one).add
      ((za4 (show (0:ℝ)≤ 3 by norm_num)).mul (hB m))).add
      ((za4 (show (0:ℝ)≤ 16 by norm_num)).mul ((hB m).pow 2))).add (hP m)).add
    ((za4 (hA m)).mul ((hB m).pow (p m)))
end zae
end SR
end
section
namespace SR
namespace zae
open RM JP
public def zzO (p:ℕ→ ℕ) (A L:ℕ→ ℝ) (B:ℕ→ ℝ→ ℝ)
    (m:ℕ) (x:ℝ):ℝ:=
  zhN p A (fun j=>B j x)
    (fun j=>1+zm6 j (L j*x^(6*j)) (B j x) 1) m
lemma zYh (p:ℕ→ ℕ) (A L:ℕ→ ℝ)
    (B:ℕ→ ℝ→ ℝ) (hA: ∀ m,0≤ A m) (hL: ∀ m,0≤ L m)
    (hB: ∀ m,zar (B m)) (m:ℕ):
    zar (zzO p A L B m):=by
  apply ZDi p A B _ hA hB
  intro j
  exact (za4 zero_le_one).add
    (ZIw j
      ((za4 (hL j)).mul (zga.pow (6*j)))
      (hB j) (za4 zero_le_one))
lemma ZAs (p:ℕ→ ℕ) (A L:ℕ→ ℝ)
    (B:ℕ→ ℝ→ ℝ) (m:ℕ) (z:ℝ):
    zzO p A L B m z⁻¹=
      zhN p A (fun j=>B j z⁻¹)
        (fun j=>1+zm6 j (L j/z^(6*j)) (B j z⁻¹) 1) m:=by
  simp only [zzO,inv_pow,div_eq_mul_inv]
end zae
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open JP JP.Perturbation zae
local instance Xl7:NormedAddCommGroup TF:=inferInstance
local instance Xl8:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xl6: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
open zai zbj
local instance {s:A.centers→ Finset Index}:DecidableEq (A.zem s):=Classical.decEq _
lemma ZAB (g:SmoothMetric M) (V:Finset SM.Base)
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    {ε κ b a₀ C₀ H₀ K D:ℝ} (hε:0 < ε) (hκ:0 < κ) (hb:0 < b)
    (ha₀:0 < a₀) (hC₀:0≤ C₀) (hH₀:0≤ H₀) (hK:0≤ K) (hD:0 < D)
:
    ∃ r:ℝ,0 < r∧ ∀ (FJ Y:ℕ→ ℝ→ ℝ),
    (∀ m,RM.zar (FJ m))→
    (∀ m,RM.zar (Y m))→
    (∀ m x,1≤ x→ 1≤ FJ m x)→
    (∀ m x,1≤ x→ 1≤ Y m x)→ ∀ q:ℕ,
    ∃ e:ℕ,∃ E:ℝ,∃ P Q:ℕ→ ℝ→ ℝ,1≤ E∧
      (∀ m,RM.zar (P m))∧
      (∀ m,RM.zar (Q m))∧
    ∀ z:ℝ,∀ _hz:0 < z,z≤ 1→ ∀ a:A.centers→ Finset Index,
      (∑ i,((a i).card:ℝ))≤ K/z^12→
      (hcover: ∀ i,(zad (A.zan i):Set SM.Base) ⊆
        zcN (a i) (z^6))→
    ∀ (Qb: ∀ i,(a i)→ zaT)
      (ξ:zcQ (ι:=A.centers)→ SM.Base)
      (w:zcQ (ι:=A.centers)→ ℝ),
      (∀ i k j,ξ (i,k.val,j)=(Qb i k).ξ j)→ (∀ l,1≤ w l)→
      (∀ l:A.zem a,w (A.zhK l) • ξ (A.zhK l)∈ V)→
      (∀ i k j,‖(Qb i k).Q j‖ ≤ C₀)→
      (∀ i k j y,(Qb i k).Q j (A.zaw i g.inner y)≤ H₀)→
      (∀ i k j y,y∈ (zad (A.zif i (a i) (z^6) k.val):Set SM.Base)→
        a₀≤ (Qb i k).Q j (A.zaw i g.inner y))→
    ∀ (F:M→ Space) (_hF:ContMDiff pM sM ∞ F),
      (∀ l p,zhb (fun i:A.centers=>(i:M)) A.weight a (z^6) l p→
        zk9 F (l.1:M) p≠ 0∧zcc F (l.1:M) p≠ 0∧
        ε*‖zcc F (l.1:M) p‖ ≤
          ‖zaF (zcc F (l.1:M) p) (-(ξ l).2,(ξ l).1)‖)→
      zk5 (fun i:A.centers=>(i:M)) A.weight a (z^6) κ ξ w F→
      (∀ i y,y∈ (zad (A.zan i):Set SM.Base)→
        Function.Injective (fderiv ℝ (sC ∘ A.zab i F) y))→
      (∀ i y,y∈ (zad (A.zan i):Set SM.Base)→
        b≤ ‖RM.zak (sC ∘ A.zab i F) y‖)→
      (∀ i y,y∈ (zad (A.zan i):Set SM.Base)→
        ‖(NF.gramDet
          (SM.zaa SM.dx (sC ∘ A.zab i F) y)
          (SM.zaa SM.dy (sC ∘ A.zab i F) y))⁻¹‖ ≤ D)→
      (∀ i k j y,y∈ (zad (A.zif i (a i) (z^6) k.val):Set SM.Base)→
        Good (RM.zak (sC ∘ A.zab i F) y)
          (w (i,k.val,j) • (Qb i k).ξ j)∧
        ‖zaF (RM.zak (sC ∘ A.zab i F) y)
          (-(w (i,k.val,j) • (Qb i k).ξ j).2,(w (i,k.val,j) • (Qb i k).ξ j).1)‖⁻¹≤ D)→
    ∀ (τ:ℝ) (s:ℝ≥0),0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      (∀ m,2*D≤ FJ m z⁻¹∧C₀≤ FJ m z⁻¹)→
      (∀ i k j m,‖w (i,k.val,j) • (Qb i k).ξ j‖ ≤ FJ m z⁻¹∧
        ∀ hξ:w (i,k.val,j) • (Qb i k).ξ j≠ 0,
          ‖(zbf (w (i,k.val,j) • (Qb i k).ξ j) hξ).symm.toContinuousLinearMap‖ ≤ FJ m z⁻¹)→
      (∀ i m l,l≤ m+3→ WE.WB univ 1 l
        (FJ m z⁻¹/(s:ℝ)^(l-2)) (sC ∘ A.zab i F))→
      (τ/s)≤ min 1 ((r-r/2)/(2*(E*(z⁻¹)^e)))→
    ∀ f: ∀ y:M,CT y,
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun y=>TotalSpace.mk' TF y (f y))→
      (∀ y v v',f y v v'=f y v' v)→
      (∀ y,‖A.zaC f y-A.zaC g.inner y‖ ≤ r/2)→
      (∀ m,A.TW s m (Y m z⁻¹) f)→
    ∀ δ:ℝ,0 < δ→ δ≤ τ→
      ∃ U:M→ Space,ContMDiff pM sM ∞ U∧
        (∀ m,A.WB τ m (P m z⁻¹*(δ*τ)) U)∧
        (∀ m,A.TW τ m (Q m z⁻¹*(δ*(τ/s)^(q+1)+δ^3/τ))
          (zaA (F+U)-zaA F-δ^2 • f)):=by
  classical
  obtain ⟨p,p',C,C',L,hC,hC',hL,r,ρ,R,hr,hρ,hR,hdata⟩:=
    A.ZJ8 g ha₀ hC₀ hH₀
  refine ⟨r,hr,?_⟩
  intro FJ Y hFJ hY hFJ1 hY1 q
  let Cs:=fun m x=>C m*(FJ m x)^(p m)
  let Js:=fun m x=>1+2*FJ m x
  let B:=fun m x=>1+ρ⁻¹+zzO p' C' L FJ m x
  let H:=fun x=>1+ρ⁻¹+3*K*x^12
  have hCs (m:ℕ):RM.zar (Cs m):=
    (RM.za4 (zero_le_one.trans (hC m))).mul ((hFJ m).pow (p m))
  have hJs (m:ℕ):RM.zar (Js m):=
    (RM.za4 zero_le_one).add
      ((RM.za4 (by norm_num:(0:ℝ)≤ 2)).mul (hFJ m))
  have hB (m:ℕ):RM.zar (B m):=
    ((RM.za4 zero_le_one).add (RM.za4 (inv_nonneg.mpr hρ.le))).add
      (zYh p' C' L FJ (fun m=>zero_le_one.trans (hC' m))
        (fun m=>zero_le_one.trans (hL m)) hFJ m)
  have hH:RM.zar H:=
    ((RM.za4 zero_le_one).add (RM.za4 (inv_nonneg.mpr hρ.le))).add
      ((RM.za4 (by positivity:0≤ 3*K)).mul (RM.zga.pow 12))
  have hBn (m:ℕ) (x:ℝ) (hx:1≤ x):0≤ zzO p' C' L FJ m x:=
    (zYh p' C' L FJ (fun m=>zero_le_one.trans (hC' m))
      (fun m=>zero_le_one.trans (hL m)) hFJ m).nonneg hx
  have hB1 (m:ℕ) (x:ℝ) (hx:1≤ x):1≤ B m x:=by
    have hh:=hBn m x hx
    have hi:=inv_nonneg.mpr hρ.le
    dsimp [B]; linarith
  have hCs1 (m:ℕ) (x:ℝ) (hx:1≤ x):1≤ Cs m x:=
    one_le_mul_of_one_le_of_one_le (hC m) (one_le_pow₀ (hFJ1 m x hx))
  have hH1 (x:ℝ) (hx:1≤ x):1≤ H x:=by
    have hi:=inv_nonneg.mpr hρ.le
    have hp:0≤ 3*K*x^12:=by positivity
    dsimp [H]; linarith
  obtain ⟨e,E,P,Q,hE,hP,hQ,hstep⟩:=A.ZAu g V houter hε hκ hb
    FJ Cs Js B Y H hFJ hFJ1 hCs hJs hB hY hH hH1 hY1 hCs1 hB1 q
  refine ⟨e,E,P,Q,hE,hP,hQ,?_⟩
  intro z hz hz1 a hcard hcover Qb ξ w hξ hw hV hQnorm hQup hQlow F hF
    hlocal hpairs hImm hnormal hgram hcell τ s hτ hs hτs hs1 hBD hphases hFjets
    hsmall f hf hsym hnear hsize δ hδ hδτ
  have hx:1≤ z⁻¹:=(one_le_inv₀ hz).mpr hz1
  let n:=Fintype.card (A.zem a)
  have hnH:(n:ℝ)≤ H z⁻¹:=by
    change (Fintype.card (A.zem a):ℝ)≤ _
    rw [A.zYi]
    have hc:3*∑ i,((a i).card:ℝ)≤ 3*K*(z⁻¹)^12:=by
      have hh:=mul_le_mul_of_nonneg_left hcard (by norm_num:(0:ℝ)≤ 3)
      simpa only [inv_pow,div_eq_mul_inv,mul_assoc] using hh
    have hi:=inv_nonneg.mpr hρ.le
    change 3*∑ i:A.centers,((a i).card:ℝ)≤ 1+ρ⁻¹+3*K*(z⁻¹)^12
    linarith
  have hgeom (i:A.centers) (k:a i) (j:Fin 3) (y:SM.Base)
      (hy:y∈ (zad (A.zif i (a i) (z^6) k.val):Set SM.Base)):=
    let hy':=(Set.image_mono (A.zyG i (a i) (z^6) k.val)) hy
    And.intro (hImm i y hy') (And.intro (hcell i k j y hy).1
      (And.intro (hgram i y hy') (hcell i k j y hy).2))
  obtain ⟨c,d,hsolver,hcut,hform,hsupp,hbud⟩:=hdata z hz hz1 a hcover Qb
    (fun i k j=>w (i,k.val,j)) (fun i k j=>hw (i,k.val,j)) hQnorm hQup hQlow F hF τ s hs hs1
    D hD (fun m=>FJ m z⁻¹) (fun m=>hFJ1 m z⁻¹ hx) hBD hphases hFjets hgeom
  have hbud' (i:A.centers) (j:(a i) × Fin 3) (m:ℕ):
      (d i j).budgets.inv m≤ B m z⁻¹∧(d i j).budgets.chi m≤ B m z⁻¹∧
      (d i j).budgets.forms m≤ B m z⁻¹∧(d i j).budgets.pull m≤ B m z⁻¹∧
      (d i j).budgets.psi m≤ B m z⁻¹∧(d i j).budgets.normal m≤ B m z⁻¹∧
      (d i j).budgets.mode m≤ B m z⁻¹:=by
    have he:zhN p' C' (fun m=>FJ m z⁻¹)
        (fun l=>1+zm6 l (L l/z^(6*l)) (FJ l z⁻¹) 1) m≤ B m z⁻¹:=by
      rw [← ZAs]
      have hi:=inv_nonneg.mpr hρ.le
      dsimp [B]; linarith
    obtain ⟨hi,hc,hf,hp,hψ,hn,hm⟩:=hbud i j m
    exact ⟨hi.trans he,hc.trans he,hf.trans he,hp.trans he,hψ.trans he,hn.trans he,hm.trans he⟩
  refine hstep (z^6) a ξ w hw hV n le_rfl z⁻¹ hx hnH r hr F hF
    hlocal hpairs hImm hnormal hgram d ?_ ?_ hρ hτ hs hτs hs1 ?_ ?_
    hbud' hFjets (pow_pos hz 6) hcover Qb ?_ ?_ ?_ ?_
    hsmall f hf hsym hnear hsize δ hδ hδτ
  · intro i j
    rw [hξ i j.1 j.2]
  · intro i j
    exact ⟨funext (fun m=>(hsolver i j m).1),funext (fun m=>(hsolver i j m).2.1),
      fun m=>(hsolver i j m).2.2⟩
  · intro m
    have hh:=hBn m z⁻¹ hx
    dsimp [B]; linarith
  · have hp:0≤ 3*K*(z⁻¹)^12:=by positivity
    dsimp [H]; linarith
  · intro i k j
    funext y
    simp only [zaB,Function.comp_apply,LinearIsometryEquiv.apply_symm_apply]
  · intro i k j y hy
    exact hcut i (k,j) y hy
  · intro i k j y _
    exact congrFun (hform i (k,j)) _
  · intro i k j
    change tsupport (fun y=>A.zaY i y * zd4 (a i) (z^6) k.val y) ⊆ _
    exact hsupp i (k,j)
end SmoothingAtlas
end FS
end SR
end
section
open Set
namespace SR
namespace zbj
 theorem compact_anchored_polynomial_grid {K:Set Base} (hK:IsCompact K):
    ∃ z₀ C:ℝ,0 < z₀∧z₀≤ 1∧0 < C∧
      ∀ z:ℝ,0 < z→ z≤ z₀→ ∃ s:Finset Index,
        (s.card:ℝ)≤ C/z^12∧K ⊆ zcN s (z^6)∧
        (∀ a∈ s,∃ x∈ K,‖x-z^6 • center a‖ ≤ 3*z^6):=by
  classical
  obtain ⟨z₀,C,hz₀,hz₀1,hC,hgrid⟩:=
    zTe hK isOpen_univ (subset_univ _)
  refine ⟨z₀,C,hz₀,hz₀1,hC,?_⟩
  intro z hz hzsmall
  obtain ⟨s,hcard,hcover,_⟩:=hgrid z hz hzsmall
  let t:=s.filter (fun a=> ∃ x∈ K,x∈ cell (z^6) 1 a)
  refine ⟨t,?_,?_,?_⟩
  · exact (show (t.card:ℝ)≤ (s.card:ℝ) by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)).trans hcard
  · intro x hx
    obtain ⟨a,ha,hxa⟩:=hcover x hx
    exact mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨ha,x,hx,hxa⟩,hxa⟩⟩
  · intro a ha
    obtain ⟨_,x,hx,hxa⟩:=Finset.mem_filter.mp ha
    refine ⟨x,hx,?_⟩
    have hd:=zMB hxa
    have hp:=pow_pos hz 6
    nlinarith
end zbj
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace RM
open SM WE
lemma ZyN (R c A Q:ℝ) (hc:0 < c) (hA:0≤ A) (hQ:0≤ Q):
    ∃ η:ℝ,0 < η∧η≤ 1∧
    ∀ z:ℝ,0 < z→ z≤ η→ ∀ F:RField 4,ContDiff ℝ ∞ F→
      SR.WE.WB univ z 3 A F→ ∀ x:Base,
      ‖zaX F x‖ ≤ R→ c≤ NF.gramDet (zaX F x).1 (zaX F x).2→
      ∀ y:Base,‖y-x‖ ≤ Q*z^6→
      ‖zaX F y‖ ≤ R+1∧
        c/2≤ NF.gramDet (zaX F y).1 (zaX F y).2:=by
  obtain ⟨ε,hε,hε1,hgram⟩:=zHy R c hc
  let η:=min 1 (ε/(A*Q+1))
  have hη:0 < η:=lt_min zero_lt_one (div_pos hε (by positivity))
  refine ⟨η,hη,min_le_left _ _,?_⟩
  intro z hz hzη F hF hb x hx hxg y hy
  have hz1:z≤ 1:=hzη.trans (min_le_left _ _)
  have hze:z≤ ε/(A*Q+1):=hzη.trans (min_le_right _ _)
  have hz4:z^4≤ z:=by
    calc
      z^4≤ z^1:=pow_le_pow_of_le_one hz.le hz1 (by omega)
      _=z:=pow_one z
  have hsmall:A*Q*z^4≤ ε:=by
    have hh:=(le_div_iff₀ (by positivity:0 < A*Q+1)).mp hze
    nlinarith [mul_le_mul_of_nonneg_left hz4 (mul_nonneg hA hQ)]
  have hv:=(zDw isOpen_univ (convex_univ:Convex ℝ (univ:Set Base))
    hF.contDiffOn hz hA hb (mem_univ x) (mem_univ y)).1
  have hclose:‖zaX F x-zaX F y‖ ≤ ε:=by
    calc
      _≤ (A/z^2)*‖x-y‖ :=hv
      _=(A/z^2)*‖y-x‖ :=by rw [norm_sub_rev x y]
      _≤ (A/z^2)*(Q*z^6):=mul_le_mul_of_nonneg_left hy (div_nonneg hA (sq_nonneg z))
      _=A*Q*z^4:=by field_simp [hz.ne']
      _≤ ε:=hsmall
  exact hgram _ _ hx hxg hclose
end RM
end SR
namespace SR
namespace zai
open SM RM WE
lemma Zkp {T:Set zae.Tensor}
    (hT:IsCompact T) (hT0: ∀ H∈ T,0 < H 0)
    (hTd: ∀ H∈ T,0 < H 0*H 2-(H 1)^2)
    (R c A b K:ℝ) (hc:0 < c) (hA:0≤ A) (hb:0 < b) (hK:0≤ K):
    ∃ stock:Finset zaT,∃ ε C δ z₀:ℝ,
      0 < ε∧1≤ C∧0 < δ∧0 < z₀∧z₀≤ 1∧
      (∀ P∈ stock,∀ i,‖P.ξ i‖ ≤ C∧‖P.Q i‖ ≤ C)∧
    ∀ z:ℝ,0 < z→ z≤ z₀→ ∀ F:RField 4,ContDiff ℝ ∞ F→
      SR.WE.WB univ z 3 A F→ ∀ (H:Base→ zae.Tensor) (x:Base),
      ‖zaX F x‖ ≤ R→ c≤ NF.gramDet (zaX F x).1 (zaX F x).2→
      b≤ ‖zak F x‖ → H x∈ T→
      (∀ y,‖H y-H x‖ ≤ K*‖y-x‖)→
      ∃ P∈ stock,∀ (y:Base) (G:RField 4) (H':zae.Tensor),
        ‖y-x‖ ≤ 6*z^6→
        ‖zaX F y-zaX G y‖ ≤ z^4→
        ‖zd0 F y-zd0 G y‖ ≤ z^4→ ‖H'-H y‖ ≤ δ→
        c/4≤ NF.gramDet (zaX G y).1 (zaX G y).2∧
        b/2≤ ‖zak G y‖ ∧ ∀ i,ε/2≤ P.Q i H'∧
          (ε/4)*‖zak G y‖ ≤ ‖zaF (zak G y) (-(P.ξ i).2,(P.ξ i).1)‖ ∧
          ε*b/8≤ ‖zaF (zak G y) (-(P.ξ i).2,(P.ξ i).1)‖ ∧
          Good (zak G y) (P.ξ i):=by
  obtain ⟨η,hη,hη1,hanchor⟩:=ZyN R c A 7 hc hA (by norm_num)
  obtain ⟨stock,ε,C,δ,z₁,hε,hC,hδ,hz₁,hz₁1,hstock,hcell⟩:=
    zQ2 hT hT0 hTd (R+1) (c/2) A b K 6
      (half_pos hc) hA hb hK (by norm_num)
  refine ⟨stock,ε,C,δ,min η z₁,hε,hC,hδ,lt_min hη hz₁,
    (min_le_left _ _).trans hη1,hstock,?_⟩
  intro z hz hz0 F hF hbF H x hx hxg hxB hxH hLip
  let U:Set Base:=Metric.ball x (7*z^6)
  have hxU:x∈ U:=Metric.mem_ball_self (by positivity)
  have hmetric (y:Base) (hy:y∈ U):‖zaX F y‖ ≤ R+1∧
      c/2≤ NF.gramDet (zaX F y).1 (zaX F y).2:=by
    apply hanchor z hz (hz0.trans (min_le_left _ _)) F hF hbF x hx hxg y
    exact (show ‖y-x‖ < 7*z^6 from by simpa only [U,Metric.mem_ball,dist_eq_norm] using hy).le
  obtain ⟨P,hPs,hp⟩:=hcell z hz (hz0.trans (min_le_right _ _)) F U Metric.isOpen_ball
    (convex_ball _ _) hF.contDiffOn
    (hbF.zcr Metric.isOpen_ball) hmetric H x hxU hxH hxB (fun y _=>hLip y)
  refine ⟨P,hPs,?_⟩
  intro y G H' hy h1 h2 hHH
  have hyU:y∈ U:=by
    change dist y x < 7*z^6
    rw [dist_eq_norm]
    exact hy.trans_lt (by nlinarith [pow_pos hz 6])
  have hh:=hp y G H' hyU hy h1 h2 hHH
  simpa only [div_div,show (2:ℝ)*2=4 by norm_num] using hh
end zai
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zai
open SM RM WE Set
lemma Zkq {T:Set zae.Tensor}
    (hT:IsCompact T) (hT0: ∀ H∈ T,0 < H 0)
    (hTd: ∀ H∈ T,0 < H 0*H 2-(H 1)^2)
    (R c A b K:ℝ) (hc:0 < c) (hA:0≤ A) (hb:0 < b) (hK:0≤ K):
    ∃ stock:Finset zaT,∃ ε C δ z₀ W κ:ℝ,
      0 < ε∧1≤ C∧0 < δ∧0 < z₀∧z₀≤ 1∧0 < W∧0 < κ∧
      ∀ z:ℝ,0 < z→ z≤ z₀→
      ∀ F:RField 4,ContDiff ℝ ∞ F→ SR.WE.WB univ z 3 A F→
      ∀ H:Base→ zae.Tensor,
        (∀ x y,‖H y-H x‖ ≤ K*‖y-x‖)→
      ∀ s:Finset zbj.Index,
        (∀ a∈ s,∃ x:Base,‖x-z^6 • zbj.center a‖ ≤ 3*z^6∧
          ‖zaX F x‖ ≤ R∧
          c≤ NF.gramDet (zaX F x).1 (zaX F x).2∧
          b≤ ‖zak F x‖ ∧H x∈ T)→
      ∃ (P:{a // a∈ s}→ zaT) (w:{a // a∈ s} × Fin 3→ ℝ),
        (∀ a,P a∈ stock)∧
        (∀ a i,‖(P a).ξ i‖ ≤ C∧‖(P a).Q i‖ ≤ C)∧
        (∀ a,1≤ w a∧w a≤ W)∧
        (∀ a y G H',y∈ tsupport (zbj.cutoff (z^6) a.val)→
          ‖zaX F y-zaX G y‖ ≤ z^4→
          ‖zd0 F y-zd0 G y‖ ≤ z^4→ ‖H'-H y‖ ≤ δ→
          c/4≤ NF.gramDet (zaX G y).1 (zaX G y).2∧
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
    Zkp hT hT0 hTd R c A b K hc hA hb hK
  obtain ⟨d,k,hd,hk,hm⟩:=zQi (n:=4) (C:=C) (by positivity:0 < ε/4)
  let aa:ℝ:=1+1/d
  let WW:ℝ:=aa^(Fintype.card zbj.Label)
  have haa:1≤ aa:=by dsimp [aa]; linarith [one_div_pos.mpr hd]
  have haa0:0 < aa:=zero_lt_one.trans_le haa
  have had:1 < d*aa:=by dsimp [aa]; rw [mul_add,mul_one,mul_one_div_cancel hd.ne']; linarith
  refine ⟨stock,ε,C,δ,z₀,WW,k,hε,hC,hδ,hz₀,hz₀1,pow_pos haa0 _,hk,?_⟩
  intro z hz hzsmall F hF hFbound H hHLip s hanchors
  let I:={a // a∈ s}
  choose anchor hdist hjet hgram hnormal htarget using
    fun a:I=>hanchors a.val a.property
  have hselection (a:I):=hcell z hz hzsmall F hF hFbound H (anchor a)
    (hjet a) (hgram a) (hnormal a) (htarget a) (hHLip (anchor a))
  choose P hPs hP using hselection
  let w (a:I × Fin 3):ℝ:=aa^(zbj.zkS (a.1.val,a.2)).val
  have hw (a:I × Fin 3):1≤ w a∧w a≤ WW:=
    ⟨one_le_pow₀ haa,pow_le_pow_right₀ haa (zbj.zkS (a.1.val,a.2)).isLt.le⟩
  have hpoint (a:I) (y:Base) (G:RField 4) (H':zae.Tensor)
      (hy:y∈ tsupport (zbj.cutoff (z^6) a.val))
      (h1:‖zaX F y-zaX G y‖ ≤ z^4)
      (h2:‖zd0 F y-zd0 G y‖ ≤ z^4) (hh:‖H'-H y‖ ≤ δ):=
    hP a y G H' (by
      have hy:=zVr (pow_pos hz 6) a.val hy
      calc
        ‖y-anchor a‖ ≤ ‖y-z^6 • zbj.center a.val‖+
            ‖z^6 • zbj.center a.val-anchor a‖ :=by
              simpa only [dist_eq_norm] using dist_triangle y (z^6 • zbj.center a.val) (anchor a)
        _=‖y-z^6 • zbj.center a.val‖+
            ‖anchor a-z^6 • zbj.center a.val‖ :=by rw [norm_sub_rev (z^6 • zbj.center a.val)]
        _≤ 6*z^6:=by linarith [hdist a]) h1 h2 hh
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
end zai
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP JP.Perturbation RM WE
local instance Xsj:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xsh: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZFa (i:A.centers):
    (zad (A.zan i):Set SM.Base) ⊆ zeA (i:M):=by
  rintro x ⟨y,⟨p,hp,rfl⟩,rfl⟩
  have hs:p∈ (ccV (i:M)).source:=by
    simpa only [zcD,chart_source] using A.weight_support i hp
  rw [← zjr]
  exact (ccV (i:M)).map_source hs
lemma zAl (g:SmoothMetric M):
    ∃ T:Set zae.Tensor,∃ B:ℝ,IsCompact T∧
      (∀ H∈ T,0 < H 0)∧(∀ H∈ T,0 < H 0*H 2-(H 1)^2)∧1≤ B∧
      (∀ i x,x∈ (zad (A.zan i):Set SM.Base)→
        A.zaw i g.inner x∈ T)∧
      (∀ i x,‖A.zaw i g.inner x‖ ≤ B)∧
      (∀ i x y,‖A.zaw i g.inner y-A.zaw i g.inner x‖ ≤ B*‖y-x‖):=by
  classical
  let T:Set zae.Tensor:= ⋃ i:A.centers,
    A.zaw i g.inner '' (zad (A.zan i):Set SM.Base)
  have hT:IsCompact T:=isCompact_iUnion (fun i=>
    (zad (A.zan i)).isCompact.image (A.zPN g i).continuous)
  have hpos (H:zae.Tensor) (hH:H∈ T):
      0 < H 0∧0 < H 0*H 2-(H 1)^2:=by
    obtain ⟨i,x,hx,rfl⟩:=mem_iUnion.mp hH
    rw [A.zxZ g i hx]
    exact zzi g (i:M) (A.ZFa i hx)
  obtain ⟨C,hC,hbound⟩:=A.zlW A.zap A.zb1 1 g.contMDiff
  choose D hD hd using fun i:A.centers=>A.zq6 i 1
  let B:ℝ:=1+∑ i:A.centers,D i*C
  have hB:1≤ B:=by
    have hh:=Finset.sum_nonneg (s:=Finset.univ) (fun i _=>mul_nonneg (hD i) hC)
    change 1≤ 1+∑ i:A.centers,D i*C
    linarith
  have hb (i:A.centers):WE.WB univ 1 1 B (A.zaw i g.inner):=by
    apply (hd i g.inner 1 C zero_lt_one le_rfl hC g.contMDiff hbound).mono_const
    have hh:=Finset.single_le_sum (s:=Finset.univ)
      (fun i _=>mul_nonneg (hD i) hC) (Finset.mem_univ i)
    change D i*C≤ 1+∑ i:A.centers,D i*C
    linarith
  refine ⟨T,B,hT,fun H hH=>(hpos H hH).1,fun H hH=>(hpos H hH).2,hB,
    fun i x hx=>mem_iUnion.mpr ⟨i,mem_image_of_mem _ hx⟩,
    fun i x=>(hb i).norm_le (mem_univ x),?_⟩
  intro i x y
  apply Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜:=ℝ) _ _
    (convex_univ:Convex ℝ (univ:Set SM.Base)) (mem_univ x) (mem_univ y)
  · intro a _
    exact (A.zPN g i).differentiable (by simp) a
  · intro a _
    have hh:=(hb i).zgn zero_lt_one (le_refl 1) (mem_univ a)
    simpa only [iteratedFDerivWithin_univ,one_pow,div_one,norm_iteratedFDeriv_one] using hh
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP JP.Perturbation RM WE zai zbj
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zrh (z:ℝ) (F G:M→ Space):Prop:=
  ContMDiff pM sM ∞ G∧ ∀ i x,
    x∈ (zad (A.zan i):Set SM.Base)→
    ‖zaX (sC ∘ A.zab i F) x-
      zaX (sC ∘ A.zab i G) x‖ ≤ z^4∧
    ‖zd0 (sC ∘ A.zab i F) x-
      zd0 (sC ∘ A.zab i G) x‖ ≤ z^4
lemma ZNh (z:ℝ) {F:M→ Space} (hF:ContMDiff pM sM ∞ F):
    A.zrh z F F:=by
  refine ⟨hF,fun i x hx=> ?_⟩
  simp only [sub_self,norm_zero]
  exact ⟨by positivity,by positivity⟩
omit [CompactSpace M] in
lemma ZdS (F:M→ Space) (i:A.centers)
    (houter: ∀ p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    {p:M} (hp:p∈ tsupport (A.weight i)):
    NF.gramDet
      (zaX (sC ∘ A.zab i F) (ccV (i:M) p)).1
      (zaX (sC ∘ A.zab i F) (ccV (i:M) p)).2=
      zk9 F (i:M) p:=by
  have he:=(A.zki F i houter hp).fderiv_eq (𝕜:=ℝ)
  change NF.gramDet
    (fderiv ℝ (sC ∘ A.zab i F) (pI (chart (i:M) p)) SM.dx)
    (fderiv ℝ (sC ∘ A.zab i F) (pI (chart (i:M) p)) SM.dy)=_
  exact
    congrArg (fun L:SM.Base→L[ℝ] RVec 4=>NF.gramDet (L SM.dx) (L SM.dy)) he
omit [CompactSpace M] in
lemma ZdT (F:M→ Space) (i:A.centers)
    (houter: ∀ p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    {p:M} (hp:p∈ tsupport (A.weight i)):
    zak (sC ∘ A.zab i F) (ccV (i:M) p)=
      zcc F (i:M) p:=
  (zg8 (A.zki F i houter hp)).eq_of_nhds
lemma Zkm (g:SmoothMetric M)
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    (R c B b:ℝ) (hc:0 < c) (hB:0≤ B) (hb:0 < b):
    ∃ phaseStock:Finset zaT,∃ weightStock:Finset ℝ,
    ∃ z₀ K C ε W κ:ℝ,0 < z₀∧z₀≤ 1∧0 < K∧1≤ C∧
      0 < ε∧0 < W∧0 < κ∧
    ∀ z:ℝ,0 < z→ z≤ z₀→ ∀ F:M→ Space,
      ContMDiff pM sM ∞ F→
      (∀ i,WE.WB univ z 3 B (sC ∘ A.zab i F))→
      (∀ i x,x∈ (zad (A.zan i):Set SM.Base)→
        ‖zaX (sC ∘ A.zab i F) x‖ ≤ R∧
        c≤ NF.gramDet
          (zaX (sC ∘ A.zab i F) x).1
          (zaX (sC ∘ A.zab i F) x).2∧
        b≤ ‖zak (sC ∘ A.zab i F) x‖)→
    ∃ (s:A.centers→ Finset Index) (P: ∀ i,(s i)→ zaT)
      (ξ:zcQ (ι:=A.centers)→ SM.Base)
      (w:zcQ (ι:=A.centers)→ ℝ),
      (∀ i a,P i a∈ phaseStock)∧(∀ a,w a∈ weightStock)∧
      (∑ i,((s i).card:ℝ))≤ K/z^12∧
      (∀ i,(zad (A.zan i):Set SM.Base) ⊆ zcN (s i) (z^6))∧
      (∀ i a j,ξ (i,a.val,j)=(P i a).ξ j∧
        ‖(P i a).ξ j‖ ≤ C∧‖(P i a).Q j‖ ≤ C)∧
      (∀ a,1≤ w a∧w a≤ W)∧
      (∀ G,A.zrh z F G→ ∀ i (a:s i) x,
        x∈ (zad (A.zan i):Set SM.Base)→
        x∈ tsupport (cutoff (z^6) a.val)→
        c/4≤ NF.gramDet
          (zaX (sC ∘ A.zab i G) x).1
          (zaX (sC ∘ A.zab i G) x).2∧
        b/2≤ ‖zak (sC ∘ A.zab i G) x‖ ∧ ∀ j,
          ε/2≤ (P i a).Q j (A.zaw i g.inner x)∧
          (ε/4)*‖zak (sC ∘ A.zab i G) x‖ ≤
            ‖zaF (zak (sC ∘ A.zab i G) x)
              (-((P i a).ξ j).2,((P i a).ξ j).1)‖ ∧
          Good (zak (sC ∘ A.zab i G) x) ((P i a).ξ j))∧
      (∀ G,A.zrh z F G→
        zk5 (fun i:A.centers=>(i:M)) A.weight s (z^6) κ ξ w G):=by
  classical
  obtain ⟨T,L,hT,hT0,hTd,hL,hTrange,_,hLip⟩:=A.zAl g
  obtain ⟨stock,ε,C,δ,z₁,W₁,κ₁,hε,hC,hδ,hz₁,hz₁1,_hW₁,_hκ₁,hselect⟩:=
    Zkq hT hT0 hTd R c B b L hc hB hb (zero_le_one.trans hL)
  obtain ⟨weightStock,W,κ,hW,hκ,hweight⟩:=
    zIc (fun i:A.centers=>(i:M)) A.weight
      (fun i=>by simpa only [chart_source] using A.weight_support i)
      (fun i=>(isClosed_tsupport _).isCompact) (C:=C)
      (by positivity:0 < ε/4) (M→ Space)
  choose zi Ki hzi hzi1 hKi hgrid using fun i:A.centers=>
    compact_anchored_polynomial_grid (zad (A.zan i)).isCompact
  obtain ⟨z₂,hz₂,hz₂1,hz₂i⟩:=zgo zi hzi
  let K:ℝ:=1+∑ i,Ki i
  have hK:0 < K:=by
    have hh:=Finset.sum_nonneg (s:=Finset.univ) (fun i _=>(hKi i).le)
    change 0 < 1+∑ i:A.centers,Ki i
    linarith
  refine ⟨stock,weightStock,min z₁ z₂,K,C,ε,W,κ,lt_min hz₁ hz₂,
    (min_le_left _ _).trans hz₁1,hK,hC,hε,hW,hκ,?_⟩
  intro z hz hzsmall F hF hFb hFm
  choose s hcard hcover hanchors using fun i:A.centers=>
    hgrid i z hz ((hzsmall.trans (min_le_right _ _)).trans (hz₂i i))
  have hchoose (i:A.centers):=hselect z hz (hzsmall.trans (min_le_left _ _))
    (sC ∘ A.zab i F)
    (sC.contDiff.comp (A.zbl i hF)) (hFb i)
    (A.zaw i g.inner) (hLip i) (s i) (by
      intro a ha
      obtain ⟨x,hx,hd⟩:=hanchors i a ha
      exact ⟨x,hd,(hFm i x hx).1,(hFm i x hx).2.1,(hFm i x hx).2.2,hTrange i x hx⟩)
  choose P wlocal hPstock hPB hwlocal hpoint hlocalPair using hchoose
  let ξ:zcQ (ι:=A.centers)→ SM.Base:=fun a=>
    if ha:a.2.1∈ s a.1 then (P a.1 ⟨a.2.1,ha⟩).ξ a.2.2 else SM.dx
  have hξ (a:zcQ (ι:=A.centers)):‖ξ a‖ ≤ C:=by
    dsimp [ξ]
    split_ifs with ha
    · exact (hPB a.1 ⟨a.2.1,ha⟩ a.2.2).1
    · simpa [SM.dx,Prod.norm_def] using hC
  have hpt (G:M→ Space) (hG:A.zrh z F G) (i:A.centers) (a:s i)
      (x:SM.Base) (hx:x∈ (zad (A.zan i):Set SM.Base))
      (ha:x∈ tsupport (cutoff (z^6) a.val)):=
    hpoint i a x (sC ∘ A.zab i G) (A.zaw i g.inner x)
      ha (hG.2 i x hx).1 (hG.2 i x hx).2 (by simpa using hδ.le)
  let family:(M→ Space)→ M→ Space:=fun G=>if A.zrh z F G then G else F
  have hfamily (G:M→ Space):A.zrh z F (family G):=by
    dsimp [family]
    split_ifs with h
    · exact h
    · exact A.ZNh z hF
  have hmarg (G:M→ Space) (a:zcQ (ι:=A.centers)) (p:M)
      (ha:zhb (fun i:A.centers=>(i:M)) A.weight s (z^6) a p):
      zk9 (family G) (a.1:M) p≠ 0∧zcc (family G) (a.1:M) p≠ 0∧
      (ε/4)*‖zcc (family G) (a.1:M) p‖ ≤
        ‖zaF (zcc (family G) (a.1:M) p) (-(ξ a).2,(ξ a).1)‖ :=by
    have hp:=zj8 (a.1:M) (A.weight a.1) (s a.1) (z^6) a.2.1 ha.2
    have hx:ccV (a.1:M) p∈
        (zad (A.zan a.1):Set SM.Base):=
      ⟨chart (a.1:M) p,⟨p,hp,rfl⟩,rfl⟩
    have hcutt:=zl4 (s a.1) (z^6) a.2.1
      (zqL (a.1:M)
        (by simpa only [chart_source] using A.weight_support a.1) (s a.1) (z^6) a.2.1 ha.2)
    have hh:=hpt (family G) (hfamily G) a.1 ⟨a.2.1,ha.1⟩ _ hx hcutt
    rw [A.ZdS (family G) a.1 (houter a.1) hp,
      A.ZdT (family G) a.1 (houter a.1) hp] at hh
    refine ⟨ne_of_gt ((by positivity:0 < c/4).trans_le hh.1),
      norm_pos_iff.mp ((half_pos hb).trans_le hh.2.1),?_⟩
    simpa only [ξ,dif_pos ha.1] using (hh.2.2 a.2.2).2.1
  obtain ⟨w,hwStock,hw,hpairs⟩:=hweight (z^6) (pow_pos hz _) s ξ hξ family
    (fun G=>(hfamily G).1) hmarg
  refine ⟨s,P,ξ,w,hPstock,hwStock,?_,hcover,?_,hw,hpt,?_⟩
  · calc
      (∑ i,((s i).card:ℝ))≤ ∑ i,Ki i/z^12:=Finset.sum_le_sum (fun i _=>hcard i)
      _=(∑ i,Ki i)/z^12:=(Finset.sum_div _ _ _).symm
      _≤ K/z^12:=div_le_div_of_nonneg_right (by
        change (∑ i:A.centers,Ki i)≤ 1+∑ i:A.centers,Ki i
        linarith) (pow_pos hz _).le
  · intro i a j
    exact ⟨by simp only [ξ,dif_pos a.property],hPB i a j⟩
  · intro G hG a d j p had ha hd hp
    have he:family G=G:=if_pos hG
    simpa only [he] using hpairs G a d j p had ha hd hp
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP JP.Perturbation RM zai zbj
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zCl (g:SmoothMetric M) (z:ℝ)
    (s:A.centers→ Finset Index) (P: ∀ i,(s i)→ zaT)
    (G:M→ Space) (c b ε:ℝ):Prop:=
  ∀ i (a:s i) x,
    x∈ (zad (A.zan i):Set SM.Base)→
    x∈ tsupport (cutoff (z^6) a.val)→
    c/4≤ NF.gramDet
      (zaX (sC ∘ A.zab i G) x).1
      (zaX (sC ∘ A.zab i G) x).2∧
    b/2≤ ‖zak (sC ∘ A.zab i G) x‖ ∧ ∀ j,
      ε/2≤ (P i a).Q j (A.zaw i g.inner x)∧
      (ε/4)*‖zak (sC ∘ A.zab i G) x‖ ≤
        ‖zaF (zak (sC ∘ A.zab i G) x)
          (-((P i a).ξ j).2,((P i a).ξ j).1)‖ ∧
      Good (zak (sC ∘ A.zab i G) x) ((P i a).ξ j)
lemma Zmg {z:ℝ} (s:A.centers→ Finset Index)
    (i:A.centers) (a:s i) {x:SM.Base}
    (hx:x∈ (zad (A.zif i (s i) (z^6) a.val):Set SM.Base)):
    x∈ tsupport (cutoff (z^6) a.val):=by
  obtain ⟨y,⟨p,hp,rfl⟩,rfl⟩:=hx
  exact zl4 (s i) (z^6) a.val
    (zqL (i:M)
      (by simpa only [chart_source] using A.weight_support i) (s i) (z^6) a.val hp)
lemma ZQF {g:SmoothMetric M} {z c b ε:ℝ} (hz:0 < z)
    (hc:0 < c) {s:A.centers→ Finset Index} {P: ∀ i,(s i)→ zaT}
    {G:M→ Space}
    (hcover: ∀ i,(zad (A.zan i):Set SM.Base) ⊆ zcN (s i) (z^6))
    (hp:A.zCl g z s P G c b ε):
    ∀ i x,x∈ (zad (A.zan i):Set SM.Base)→
      Function.Injective (fderiv ℝ (sC ∘ A.zab i G) x)∧
      b/2≤ ‖zak (sC ∘ A.zab i G) x‖ ∧
      ‖(NF.gramDet
        (SM.zaa SM.dx (sC ∘ A.zab i G) x)
        (SM.zaa SM.dy (sC ∘ A.zab i G) x))⁻¹‖ ≤ 4/c:=by
  intro i x hx
  obtain ⟨a,ha,hxa⟩:=znO (s i) (z^6) (hcover i hx)
  have hcut:x∈ tsupport (cutoff (z^6) a):=by
    apply subset_tsupport
    change cutoff (z^6) a x≠ 0
    rw [zKl (pow_pos hz 6) a hxa]
    exact one_ne_zero
  have hh:=hp i ⟨a,ha⟩ x hx hcut
  have hDpos:0 < NF.gramDet
      (zaX (sC ∘ A.zab i G) x).1
      (zaX (sC ∘ A.zab i G) x).2:=
    (by positivity:0 < c/4).trans_le hh.1
  refine ⟨zmP _ hDpos.ne',hh.2.1,?_⟩
  have hi:=one_div_le_one_div_of_le (by positivity:0 < c/4) hh.1
  change 0 < NF.gramDet
    (SM.zaa SM.dx (sC ∘ A.zab i G) x)
    (SM.zaa SM.dy (sC ∘ A.zab i G) x) at hDpos
  rw [norm_inv,Real.norm_eq_abs,abs_of_pos hDpos]
  calc
    _≤ (c/4)⁻¹:=by simpa only [one_div,zaX] using hi
    _=4/c:=inv_div c 4
lemma ZQE {g:SmoothMetric M} {z c b ε C W:ℝ}
    (hε:0 < ε) (hb:0 < b) (hC:0≤ C)
    {s:A.centers→ Finset Index} {P: ∀ i,(s i)→ zaT} {G:M→ Space}
    (w:zcQ (ι:=A.centers)→ ℝ)
    (hp:A.zCl g z s P G c b ε)
    (hP: ∀ i a j,‖(P i a).ξ j‖ ≤ C)
    (hw: ∀ a,1≤ w a∧w a≤ W):
    ∀ i (a:s i) j x,
      x∈ (zad (A.zif i (s i) (z^6) a.val):Set SM.Base)→
      ε/2≤ (P i a).Q j (A.zaw i g.inner x)∧
      Good (zak (sC ∘ A.zab i G) x) (w (i,a.val,j) • (P i a).ξ j)∧
      ‖zaF (zak (sC ∘ A.zab i G) x)
        (-(w (i,a.val,j) • (P i a).ξ j).2,(w (i,a.val,j) • (P i a).ξ j).1)‖⁻¹≤ 8/(ε*b)∧
      ∃ hn:w (i,a.val,j) • (P i a).ξ j≠ 0,
        ‖(zbf (w (i,a.val,j) • (P i a).ξ j) hn).symm.toContinuousLinearMap‖ ≤ 32*W*C/ε:=by
  intro i a j x hx
  have hxA:=(Set.image_mono (A.zyG i (s i) (z^6) a.val)) hx
  have hh:=hp i a x hxA (A.Zmg s i a hx)
  have hd:=Zjg _ ((P i a).ξ j) hε hb hC hh.2.1
    (hP i a j) (hw (i,a.val,j)).1 (hw (i,a.val,j)).2 (hh.2.2 j).2.1
  exact ⟨(hh.2.2 j).1,zqg (by linarith [(hw (i,a.val,j)).1]:w (i,a.val,j)≠ 0)
    (hh.2.2 j).2.2,hd⟩
lemma ZQG {g:SmoothMetric M} {z c b ε:ℝ}
    (hc:0 < c) (hb:0 < b)
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    {s:A.centers→ Finset Index} {P: ∀ i,(s i)→ zaT} {G:M→ Space}
    (ξ:zcQ (ι:=A.centers)→ SM.Base)
    (hξ: ∀ i a j,ξ (i,a.val,j)=(P i a).ξ j)
    (hp:A.zCl g z s P G c b ε):
    ∀ a p,zhb (fun i:A.centers=>(i:M)) A.weight s (z^6) a p→
      zk9 G (a.1:M) p≠ 0∧zcc G (a.1:M) p≠ 0∧
      (ε/4)*‖zcc G (a.1:M) p‖ ≤
        ‖zaF (zcc G (a.1:M) p) (-(ξ a).2,(ξ a).1)‖ :=by
  intro a p ha
  have hpw:=zj8 (a.1:M) (A.weight a.1) (s a.1) (z^6) a.2.1 ha.2
  have hx:ccV (a.1:M) p∈
      (zad (A.zan a.1):Set SM.Base):=
    ⟨chart (a.1:M) p,⟨p,hpw,rfl⟩,rfl⟩
  have hcut:=zl4 (s a.1) (z^6) a.2.1
    (zqL (a.1:M)
      (by simpa only [chart_source] using A.weight_support a.1) (s a.1) (z^6) a.2.1 ha.2)
  have hh:=hp a.1 ⟨a.2.1,ha.1⟩ _ hx hcut
  rw [A.ZdS G a.1 (houter a.1) hpw,
    A.ZdT G a.1 (houter a.1) hpw] at hh
  refine ⟨ne_of_gt ((by positivity:0 < c/4).trans_le hh.1),
    norm_pos_iff.mp ((half_pos hb).trans_le hh.2.1),?_⟩
  rw [hξ a.1 ⟨a.2.1,ha.1⟩ a.2.2]
  exact (hh.2.2 a.2.2).2.1
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace zai
open SM
lemma ZIp (V:Finset Base):
    ∃ D:ℝ,1≤ D∧ ∀ ξ∈ V,∀ hξ:ξ≠ 0,
      ‖(zbf ξ hξ).symm.toContinuousLinearMap‖ ≤ D:=by
  classical
  let f:=fun ξ:Base=>if hξ:ξ≠ 0 then ‖(zbf ξ hξ).symm.toContinuousLinearMap‖ else 0
  have hf (ξ:Base):0≤ f ξ:=by dsimp [f]; split_ifs <;> positivity
  refine ⟨1+∑ ξ∈ V,f ξ,le_add_of_nonneg_right (Finset.sum_nonneg (fun ξ _=>hf ξ)),?_⟩
  intro ξ hξ hn
  have hh:=Finset.single_le_sum (fun η (_:η∈ V)=>hf η) hξ
  have he:f ξ=‖(zbf ξ hn).symm.toContinuousLinearMap‖ :=dif_pos hn
  rw [he] at hh
  linarith
end zai
end SR
namespace SR
namespace FS
open JP JP.Perturbation RM zai zbj
local instance ZZ8:NormedAddCommGroup TF:=inferInstance
local instance ZZ9:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance ZZ7: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zkl (g:SmoothMetric M)
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    (R c B b:ℝ) (hc:0 < c) (hB:0≤ B) (hb:0 < b):
    ∃ z₀ r:ℝ,0 < z₀∧z₀≤ 1∧0 < r∧
    ∀ FJ Y:ℕ→ ℝ→ ℝ,
      (∀ m,zar (FJ m))→ (∀ m,zar (Y m))→
      (∀ m x,1≤ x→ 1≤ FJ m x)→ (∀ m x,1≤ x→ 1≤ Y m x)→ ∀ q:ℕ,
    ∃ e:ℕ,∃ E:ℝ,∃ P Q:ℕ→ ℝ→ ℝ,1≤ E∧
      (∀ m,zar (P m))∧(∀ m,zar (Q m))∧
    ∀ z:ℝ,0 < z→ z≤ z₀→ ∀ F:M→ Space,
      ContMDiff pM sM ∞ F→
      (∀ i,WE.WB univ z 3 B (sC ∘ A.zab i F))→
      (∀ i x,x∈ (zad (A.zan i):Set SM.Base)→
        ‖zaX (sC ∘ A.zab i F) x‖ ≤ R∧
        c≤ NF.gramDet
          (zaX (sC ∘ A.zab i F) x).1
          (zaX (sC ∘ A.zab i F) x).2∧
        b≤ ‖zak (sC ∘ A.zab i F) x‖)→
    ∀ G:M→ Space,A.zrh z F G→
    ∀ (τ:ℝ) (s:ℝ≥0),0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      (∀ i m l,l≤ m+3→ WE.WB univ 1 l
        (FJ m z⁻¹/(s:ℝ)^(l-2)) (sC ∘ A.zab i G))→
      (τ/s)≤ min 1 ((r-r/2)/(2*(E*(z⁻¹)^e)))→
    ∀ f: ∀ y:M,CT y,
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun y=>TotalSpace.mk' TF y (f y))→
      (∀ y v v',f y v v'=f y v' v)→
      (∀ y,‖A.zaC f y-A.zaC g.inner y‖ ≤ r/2)→
      (∀ m,A.TW s m (Y m z⁻¹) f)→
    ∀ δ:ℝ,0 < δ→ δ≤ τ→
      ∃ U:M→ Space,ContMDiff pM sM ∞ U∧
        (∀ m,A.WB τ m (P m z⁻¹*(δ*τ)) U)∧
        (∀ m,A.TW τ m (Q m z⁻¹*(δ*(τ/s)^(q+1)+δ^3/τ))
          (zaA (G+U)-zaA G-δ^2 • f)):=by
  classical
  obtain ⟨stock,weights,z₀,K,C,ε,W,κ,hz₀,hz₀1,hK,hC,hε,hW,hκ,hselect⟩:=
    A.Zkm g houter R c B b hc hB hb
  obtain ⟨_,H,_,_,_,hH,_,hHnorm,_⟩:=A.zAl g
  let V:Finset SM.Base:=stock.biUnion (fun P=>
    Finset.univ.biUnion (fun j:Fin 3=>weights.image (fun w=>w • P.ξ j)))
  obtain ⟨D₁,hD₁,hDinv⟩:=ZIp V
  let D:=1+4/c+8/(ε*b)
  have hD:0 < D:=by dsimp [D]; positivity
  have hgramD:4/c≤ D:=by
    have hh:0≤ 8/(ε*b):=by positivity
    dsimp [D]; linarith
  have hnormalD:8/(ε*b)≤ D:=by
    have hh:0≤ 4/c:=by positivity
    dsimp [D]; linarith
  obtain ⟨r,hr,hstep⟩:=A.ZAB g V houter
    (by positivity:0 < ε/4) hκ (half_pos hb) (half_pos hε)
    (zero_le_one.trans hC) (mul_nonneg (zero_le_one.trans hC) (zero_le_one.trans hH)) hK.le hD
  refine ⟨z₀,r,hz₀,hz₀1,hr,?_⟩
  intro FJ Y hFJ hY hFJ1 hY1 q
  let M₀:=1+2*D+C+W*C+D₁
  have hM₀:0≤ M₀:=by dsimp [M₀]; positivity
  let J:=fun m x=>FJ m x+M₀
  have hJ (m:ℕ):zar (J m):=(hFJ m).add (za4 hM₀)
  have hJ1 (m:ℕ) (x:ℝ) (hx:1≤ x):1≤ J m x:=by
    have hh:=hFJ1 m x hx
    dsimp [J]; linarith
  obtain ⟨e,E,P,Q,hE,hP,hQ,hbuild⟩:=hstep J Y hJ hY hJ1 hY1 q
  refine ⟨e,E,P,Q,hE,hP,hQ,?_⟩
  intro z hz hzsmall F hF hFb hFm G hG τ s hτ hs hτs hs1 hjets hsmall f hf hsym hnear hfsize δ hδ hδτ
  obtain ⟨a,Pa,ξ,w,hstock,hweights,hcard,hcover,hPa,hw,hpoint,hpairs⟩:=
    hselect z hz hzsmall F hF hFb hFm
  have hx:1≤ z⁻¹:=(one_le_inv₀ hz).mpr (hzsmall.trans hz₀1)
  have hpt:A.zCl g z a Pa G c b ε:=hpoint G hG
  have hV (l:A.zem a):w (A.zhK l) • ξ (A.zhK l)∈ V:=by
    rcases l with ⟨i,k,j⟩
    change w (i,k.val,j) • ξ (i,k.val,j)∈ V
    rw [(hPa i k j).1]
    exact Finset.mem_biUnion.mpr ⟨Pa i k,hstock i k,
      Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_image.mpr ⟨w (i,k.val,j),hweights _,rfl⟩⟩⟩
  have hgeom:=A.ZQF hz hc hcover hpt
  have hcell:=A.ZQE hε hb (zero_le_one.trans hC) w hpt
    (fun i k j=>(hPa i k j).2.1) hw
  have hJbig (m:ℕ):2*D≤ J m z⁻¹∧C≤ J m z⁻¹∧W*C≤ J m z⁻¹∧D₁≤ J m z⁻¹:=by
    have hj:=hFJ1 m z⁻¹ hx
    have hd0:=hD.le
    have hc0:=zero_le_one.trans hC
    have hwc:=mul_nonneg hW.le hc0
    have hdi:=zero_le_one.trans hD₁
    dsimp [J,M₀]
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> linarith
  apply hbuild z hz (hzsmall.trans hz₀1) a hcard hcover Pa ξ w
    (fun i k j=>(hPa i k j).1) (fun l=>(hw l).1) hV
    (fun i k j=>(hPa i k j).2.2)
    (fun i k j y=>by
      calc
        (Pa i k).Q j (A.zaw i g.inner y)≤
            ‖(Pa i k).Q j (A.zaw i g.inner y)‖ :=Real.le_norm_self _
        _≤ ‖(Pa i k).Q j‖*‖A.zaw i g.inner y‖ :=ContinuousLinearMap.le_opNorm _ _
        _≤ C*H:=mul_le_mul (hPa i k j).2.2 (hHnorm i y)
          (norm_nonneg _) (zero_le_one.trans hC))
    (fun i k j y hy=>(hcell i k j y hy).1) G hG.1
    (A.ZQG hc hb houter ξ (fun i k j=>(hPa i k j).1) hpt)
    (hpairs G hG) (fun i y hy=>(hgeom i y hy).1)
    (fun i y hy=>(hgeom i y hy).2.1)
    (fun i y hy=>(hgeom i y hy).2.2.trans hgramD)
    (fun i k j y hy=>⟨(hcell i k j y hy).2.1,(hcell i k j y hy).2.2.1.trans hnormalD⟩)
    τ s hτ hs hτs hs1 (fun m=>⟨(hJbig m).1,(hJbig m).2.1⟩)
    (fun i k j m=>⟨?_,?_⟩) (fun i m l hl=> ?_) hsmall f hf hsym hnear hfsize δ hδ hδτ
  · have hw0:0≤ w (i,k.val,j):=zero_le_one.trans (hw _).1
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hw0]
    exact ((mul_le_mul_of_nonneg_left (hPa i k j).2.1 hw0).trans
      (mul_le_mul_of_nonneg_right (hw _).2 (zero_le_one.trans hC))).trans (hJbig m).2.2.1
  · intro hn
    have hv:=hV ⟨i,k,j⟩
    change w (i,k.val,j) • ξ (i,k.val,j)∈ V at hv
    rw [(hPa i k j).1] at hv
    exact (hDinv _ hv hn).trans (hJbig m).2.2.2
  · apply (hjets i m l hl).mono_const
    apply div_le_div_of_nonneg_right _ (pow_nonneg hs.le _)
    dsimp [J]
    linarith
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open RM WE
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZKq (P:ℕ→ ℝ→ ℝ)
    (hP: ∀ m,zar (P m)):
    ∃ J:ℕ→ ℝ→ ℝ,(∀ m,zar (J m))∧
      (∀ m x,1≤ x→ 1≤ J m x)∧
    ∀ x:ℝ,1≤ x→ ∀ G:M→ Space,ContMDiff pM sM ∞ G→
    ∀ s:ℝ,0 < s→ s≤ 1→ (∀ m,A.za1 2 m s (P m x) G)→
    ∀ i m l,l≤ m+3→ WE.WB univ 1 l
      (J m x/s^(l-2)) (sC ∘ A.zab i G):=by
  classical
  choose D hD hd using fun (i:A.centers) m=>
    A.zpx (V:=Space) i 2 (m+1)
  let L:=‖sC.toContinuousLinearMap‖
  have hL:0≤ L:=norm_nonneg _
  let J:=fun m x=>1+∑ i:A.centers,L*D i m*P (m+1) x
  have hterms (m:ℕ) (x:ℝ) (hx:1≤ x) (i:A.centers):
      0≤ L*D i m*P (m+1) x:=mul_nonneg (mul_nonneg hL (hD i m)) ((hP _).nonneg hx)
  refine ⟨J,?_,?_,?_⟩
  · intro m
    exact (za4 zero_le_one).add
      (zar.sum Finset.univ (fun i x=>L*D i m*P (m+1) x)
        (fun i _=>(za4 (mul_nonneg hL (hD i m))).mul (hP _)))
  · intro m x hx
    have hh:=Finset.sum_nonneg (s:=Finset.univ) (fun i _=>hterms m x hx i)
    change 1≤ 1+∑ i:A.centers,L*D i m*P (m+1) x
    linarith
  · intro x hx G hG s hs hs1 hb i m l hl
    have hread:=hd i m G s (P (m+1) x) hs hs1 ((hP _).nonneg hx) hG (hb (m+1)) l (by omega)
    have hr:=hread.linear uniqueDiffOn_univ zero_le_one
      (A.zbl i hG).contDiffOn sC.toContinuousLinearMap
    change WE.WB univ 1 l
      (L*(D i m*P (m+1) x/s^(l-2))) (sC ∘ A.zab i G) at hr
    apply hr.mono_const
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (pow_nonneg hs.le _)
    have hh:=Finset.single_le_sum (s:=Finset.univ)
      (fun i _=>hterms m x hx i) (Finset.mem_univ i)
    change L*(D i m*P (m+1) x)≤ 1+∑ i:A.centers,L*D i m*P (m+1) x
    nlinarith
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle MeasureTheory
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open WE RM
local instance Xwn:NormedAddCommGroup TF:=inferInstance
local instance Xwo:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xwm: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZKA (r:ℕ) (B:ℝ→ ℝ) (hB:zar B):
    ∃ P C:ℕ→ ℝ→ ℝ,
      (∀ m,zar (P m))∧(∀ m,zar (C m))∧
      (∀ m x,1≤ x→ 1≤ C m x)∧
    ∀ x:ℝ,1≤ x→
      ∀ (G:M→ Space) (H: ∀ y:M,CT y) (t s:ℝ),
      0 < t→ t≤ 1→ 0 < s→ s≤ 1→
      ContMDiff pM sM ∞ G→
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun y=>TotalSpace.mk' TF y (H y))→
      A.zcZ t r (B x) G H→
      (∀ m,A.za1 2 m s (P m x) (A.smooth r s G))∧
      (∀ m,A.TW s m (C m x) (A.zdD r s H)):=by
  classical
  choose DG hDG hg using fun m=>A.Zgo (V:=Space) r 2 m
  choose DH hDH hh using fun m=>A.ZhJ r m
  let U:=fun m=>DG m*((1+(1+∫ y,‖kernel 0 y‖)^r)+ziX r m)
  let V:=fun m=>DH m*ziX r m
  have hker:0≤ ∫ y,‖kernel 0 y‖ :=integral_nonneg (fun _=>norm_nonneg _)
  have hU (m:ℕ):0≤ U m:=by
    have hd:=hDG m
    have hg:=ztj r m
    dsimp [U]; positivity
  have hV (m:ℕ):0≤ V m:=mul_nonneg (hDH m) (ztj r m)
  let P:=fun m x=>U m*B x
  let C:=fun m x=>1+V m*B x
  refine ⟨P,C,fun m=>(za4 (hU m)).mul hB,
    fun m=>(za4 zero_le_one).add ((za4 (hV m)).mul hB),?_,?_⟩
  · intro m x hx
    have hh:=mul_nonneg (hV m) (hB.nonneg hx)
    dsimp [C]; linarith
  · intro x hx G H t s _ht _ht1 hs hs1 hG hH hinput
    have hb:=hB.nonneg hx
    have hprefix:A.za1 2 0 1 (B x) G:=by
      intro i j hj y
      have hj2:j≤ 2:=by omega
      have hjr:j≤ 2+r:=by omega
      simpa only [Nat.sub_eq_zero_of_le hj2,pow_zero,one_mul] using hinput.1 i j hjr y
    refine ⟨fun m=>hg m G s (B x) hs hs1 hb hG hprefix,?_⟩
    intro m i
    have hzero:A.TW t 0 (B x) H:=
      fun k=>(hinput.2 k).zaH (Nat.zero_le r)
    apply (((hh m).2 H s t (B x) hs hs1 hb hH hzero) i).mono_const
    change V m*B x≤ 1+V m*B x
    linarith
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace RM
open SM WE
lemma ZyX {F G:RField 4}
    (hF:ContDiff ℝ ∞ F) (hG:ContDiff ℝ ∞ G) {C:ℝ} (hC:0≤ C)
    (hb:SR.WE.WB univ 1 2 C (F-G)) (p:Base):
    ‖zaX F p-zaX G p‖ ≤ C∧
      ‖zd0 F p-zd0 G p‖ ≤ C:=by
  have hp:=zMA (hF.sub hG) hC hb p
  change ‖zbY (F-G) p‖ ≤ C at hp
  rw [zGm hF hG] at hp
  have hc (i:Fin 5):‖zbY F p i-zbY G p i‖ ≤ C:=
    (norm_le_pi_norm (zbY F p-zbY G p) i).trans hp
  constructor
  · change max ‖zaa dx F p-zaa dx G p‖
      ‖zaa dy F p-zaa dy G p‖ ≤ C
    exact max_le (hc 0) (hc 1)
  · apply (pi_norm_le_iff_of_nonneg hC).mpr
    intro i
    fin_cases i
    · exact hc 2
    · exact hc 3
    · exact hc 4
end RM
end SR
namespace SR
namespace FS
open JP RM WE
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zN2: ∃ D:ℝ,1≤ D∧
    ∀ z:ℝ,∀ F G:M→ Space,
      ContMDiff pM sM ∞ F→ ContMDiff pM sM ∞ G→
      A.WB 1 2 (z^4/D) (G-F)→ A.zrh z F G:=by
  classical
  choose E hE hread using fun i:A.centers=>A.ziW (V:=Space) i 2
  let L:=‖sC.toContinuousLinearMap‖
  have hL:0≤ L:=norm_nonneg _
  let D:ℝ:=1+∑ i:A.centers,L*E i
  have hD:1≤ D:=by
    have hh:=Finset.sum_nonneg (s:=Finset.univ) (fun i _=>mul_nonneg hL (hE i))
    change 1≤ 1+∑ i:A.centers,L*E i
    linarith
  have hED (i:A.centers):L*E i≤ D:=by
    have hh:=Finset.single_le_sum (s:=Finset.univ)
      (fun i _=>mul_nonneg hL (hE i)) (Finset.mem_univ i)
    change L*E i≤ 1+∑ i:A.centers,L*E i
    linarith
  refine ⟨D,hD,?_⟩
  intro z F G hF hG hb
  have hD0:0 < D:=zero_lt_one.trans_le hD
  have hρ:0≤ z^4/D:=div_nonneg (by positivity:0≤ z^4) hD0.le
  refine ⟨hG,?_⟩
  intro i x _hx
  have hr:=(hread i (G-F) 1 (z^4/D) zero_lt_one le_rfl hρ (hG.sub hF) hb).linear
    uniqueDiffOn_univ zero_le_one (A.zbl i (hG.sub hF)).contDiffOn
    sC.toContinuousLinearMap
  have heq:sC ∘ A.zab i (G-F)=
      (sC ∘ A.zab i G)-(sC ∘ A.zab i F):=by
    funext y
    change sC (localize (i:M) (A.outer i) (G-F)
      (pI.symm y))=_
    simp only [Function.comp_apply,Pi.sub_apply,zab,zay,localize]
    by_cases hy:pI.symm y∈ (chart (i:M)).target
    · simp only [indicator_of_mem hy,smul_sub,map_sub]
    · simp only [indicator_of_notMem hy,map_zero,sub_self]
  change WE.WB univ 1 2 (L*(E i*(z^4/D)))
    (sC ∘ A.zab i (G-F)) at hr
  rw [heq] at hr
  have hsmall:L*(E i*(z^4/D))≤ z^4:=by
    calc
      _=(L*E i)*(z^4/D):=by ring
      _≤ D*(z^4/D):=mul_le_mul_of_nonneg_right (hED i) hρ
      _=z^4:=by field_simp
  have hj:=ZyX
    (sC.contDiff.comp (A.zbl i hG))
    (sC.contDiff.comp (A.zbl i hF))
    (by positivity:0≤ z^4) (hr.mono_const hsmall) x
  simpa only [norm_sub_rev] using hj
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open JP JP.Perturbation RM zai
local instance Xaq:NormedAddCommGroup TF:=inferInstance
local instance Xar:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xao: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xap: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xas (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zks (g:SmoothMetric M)
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    (R c B b:ℝ) (hc:0 < c) (hB:0≤ B) (hb:0 < b):
    ∃ z₀ a D:ℝ,0 < z₀∧z₀≤ 1∧0 < a∧1≤ D∧
    ∀ (r q:ℕ) (Budget:ℝ→ ℝ),zar Budget→
    ∃ e:ℕ,∃ E:ℝ,∃ P Q:ℕ→ ℝ→ ℝ,1≤ E∧
      (∀ m,zar (P m))∧(∀ m,zar (Q m))∧
    ∀ z:ℝ,0 < z→ z≤ z₀→ ∀ F:M→ Space,
      ContMDiff pM sM ∞ F→
      (∀ i,WE.WB univ z 3 B (sC ∘ A.zab i F))→
      (∀ i x,x∈ (zad (A.zan i):Set SM.Base)→
        ‖zaX (sC ∘ A.zab i F) x‖ ≤ R∧
        c≤ NF.gramDet
          (zaX (sC ∘ A.zab i F) x).1
          (zaX (sC ∘ A.zab i F) x).2∧
        b≤ ‖zak (sC ∘ A.zab i F) x‖)→
    ∀ (G:M→ Space) (H: ∀ y:M,CT y),
      ContMDiff pM sM ∞ G→
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun y=>TotalSpace.mk' TF y (H y))→
      (∀ y v w,H y v w=H y w v)→
    ∀ t s:ℝ,0 < t→ t≤ 1→ 0 < s→ s≤ 1→
      A.zcZ t r (Budget z⁻¹) G H→
      A.WB 1 2 (z^4/D) (A.smooth r s G-F)→
    ∀ δ δ' τ:ℝ,0 < δ→ 0≤ δ'→ δ'≤ δ→ 0 < τ→ τ≤ s→ δ≤ τ→
      τ/s≤ min 1 ((a-a/2)/(2*(E*(z⁻¹)^e)))→
      (∀ y,‖A.zaC (A.zdD r s H-(δ'/δ)^2 • g.inner) y-
        A.zaC g.inner y‖ ≤ a/2)→
      ∃ U:M→ Space,ContMDiff pM sM ∞ U∧
        (∀ m,A.WB τ m (P m z⁻¹*(δ*τ)) U)∧
        (∀ m,A.TW τ m (Q m z⁻¹*(δ*(τ/s)^(q+1)+δ^3/τ))
          (zlt g.inner (A.zdD r s H) δ δ' (A.smooth r s G) U)):=by
  classical
  obtain ⟨z₀,a,hz₀,hz₀1,ha,hstep⟩:=A.Zkl g houter R c B b hc hB hb
  obtain ⟨D,hD,hball⟩:=A.zN2
  refine ⟨z₀,a,D,hz₀,hz₀1,ha,hD,?_⟩
  intro r q Budget hBudget
  obtain ⟨PG,CH,hPG,hCH,hCH1,hprofiles⟩:=A.ZKA r Budget hBudget
  obtain ⟨FJ,hFJ,hFJ1,hreads⟩:=A.ZKq PG hPG
  choose CG hCG hgb using fun m=>A.zlW A.zap A.zb1 m g.contMDiff
  let Y:=fun m x=>CH m x+CG m
  have hY (m:ℕ):zar (Y m):=(hCH m).add (za4 (hCG m))
  have hY1 (m:ℕ) (x:ℝ) (hx:1≤ x):1≤ Y m x:=
    (hCH1 m x hx).trans (le_add_of_nonneg_right (hCG m))
  obtain ⟨e,E,P,Q,hE,hP,hQ,hbuild⟩:=hstep FJ Y hFJ hY hFJ1 hY1 q
  refine ⟨e,E,P,Q,hE,hP,hQ,?_⟩
  intro z hz hzsmall F hF hFb hFm G H hG hH hsym t s ht ht1 hs hs1
    hinput hnear δ δ' τ hδ hδ' hδ'δ hτ hτs hδτ hsmall hTensorNear
  have hx:1≤ z⁻¹:=(one_le_inv₀ hz).mpr (hzsmall.trans hz₀1)
  obtain ⟨hPG',hCH'⟩:=hprofiles z⁻¹ hx G H t s ht ht1 hs hs1 hG hH hinput
  let α:=(δ'/δ)^2
  have hα:0≤ α:=sq_nonneg _
  have hα1:α≤ 1:=by
    have hdiv:0≤ δ'/δ:=div_nonneg hδ' hδ.le
    have hdiv1:δ'/δ≤ 1:=(div_le_one hδ).mpr hδ'δ
    dsimp [α]; nlinarith
  have hGs:=A.zol r hs hG
  have hHs:=A.zBO r hs hH
  have htarget:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun y=>TotalSpace.mk' TF y ((A.zdD r s H-α • g.inner) y)):=
    hHs.sub_section g.contMDiff.const_smul_section
  have htargetBound (m:ℕ):A.TW s m (Y m z⁻¹)
      (A.zdD r s H-α • g.inner):=by
    have hmetric:A.TW s m (CG m) g.inner:=
      fun i=>(hgb m i).zdg hs.le hs1
    have hscaled:=A.ziV g.contMDiff hmetric α
    have hscaled':A.TW s m (CG m) (α • g.inner):=by
      intro i
      apply (hscaled i).mono_const
      rw [abs_of_nonneg hα]
      exact mul_le_of_le_one_left (hCG m) hα1
    exact A.zx3 hHs g.contMDiff.const_smul_section hs.le (hCH' m) hscaled'
  have htargetSym: ∀ y v w,
      (A.zdD r s H-α • g.inner) y v w=(A.zdD r s H-α • g.inner) y w v:=by
    intro y v w
    simp only [Pi.sub_apply,Pi.smul_apply,sub_apply,smul_apply,smul_eq_mul]
    rw [A.zPS r hs hH hsym y v w,g.symm y v w]
  obtain ⟨U,hU,hsize,herror⟩:=hbuild z hz hzsmall F hF hFb hFm
    (A.smooth r s G) (hball z F (A.smooth r s G) hF hGs hnear)
    τ ⟨s,hs.le⟩ hτ hs hτs hs1 (hreads z⁻¹ hx (A.smooth r s G) hGs s hs hs1 hPG')
    hsmall (A.zdD r s H-α • g.inner) htarget htargetSym hTensorNear htargetBound δ hδ hδτ
  refine ⟨U,hU,hsize,?_⟩
  have hαδ:δ^2*α=δ'^2:=by dsimp [α]; field_simp [hδ.ne']
  have he:δ^2 • (A.zdD r s H-α • g.inner)=
      δ^2 • A.zdD r s H-δ'^2 • g.inner:=by
    rw [smul_sub,smul_smul,hαδ]
  intro m
  convert herror m using 1 <;> first | rfl | simp only [zlt,he]
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open JP JP.Perturbation RM zai zaI
local instance ZZW:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance ZZU: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zkk (g:SmoothMetric M)
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    (R c B b:ℝ) (hc:0 < c) (hB:0≤ B) (hb:0 < b):
    ∃ z₀ a D K:ℝ,0 < z₀∧z₀≤ 1∧0 < a∧1≤ D∧0≤ K∧
    ∀ r:ℕ,∃ T:ℝ,0≤ T∧
    ∀ (q:ℕ) (Budget:ℝ→ ℝ),zar Budget→
    ∃ e:ℕ,∃ E:ℝ,∃ P Q:ℕ→ ℝ→ ℝ,∃ Dm Em:ℕ→ ℝ,1≤ E∧
      (∀ m,zar (P m))∧(∀ m,zar (Q m))∧
      (∀ m,0≤ Dm m)∧(∀ m,0≤ Em m)∧
    ∀ z:ℝ,0 < z→ z≤ z₀→ ∀ F:M→ Space,
      ContMDiff pM sM ∞ F→
      (∀ i,WE.WB univ z 3 B (sC ∘ A.zab i F))→
      (∀ i x,x∈ (zad (A.zan i):Set SM.Base)→
        ‖zaX (sC ∘ A.zab i F) x‖ ≤ R∧
        c≤ NF.gramDet
          (zaX (sC ∘ A.zab i F) x).1
          (zaX (sC ∘ A.zab i F) x).2∧
        b≤ ‖zak (sC ∘ A.zab i F) x‖)→
    ∀ G:M→ Space,ContMDiff pM sM ∞ G→
    ∀ δ δ' t s τ:ℝ,0 < δ→ 0 < δ'→ δ'≤ δ→
      0 < t→ t≤ 1→ 0 < s→ s≤ t→ 0 < τ→ τ≤ s→ δ≤ τ→
      τ/s≤ min 1 ((a-a/2)/(2*(E*(z⁻¹)^e)))→
      A.zcZ t r (Budget z⁻¹) G (zbZ g.inner δ G)→
      A.WB 1 2 ((z^4/D)/4) (G-F)→
      (∀ x,‖A.zaC (zbZ g.inner δ G) x-A.zaC g.inner x‖ ≤ a/8)→
      T*(Budget z⁻¹)*(s/t)^r≤ min ((z^4/D)/4) (a/8)→ (δ'/δ)^2*K≤ a/8→
      ∃ U:M→ Space,ContMDiff pM sM ∞ U∧
        (∀ m,A.WB τ m (P m z⁻¹*(δ*τ)) U)∧
        ∀ m C,0≤ C→ A.zcZ t m C G (zbZ g.inner δ G)→
          A.TW τ m
            (zuB r q (Budget z⁻¹) (Dm m) (Em m) (P (m+1) z⁻¹) (Q m z⁻¹) C δ δ' τ s t)
            (zbZ g.inner δ' (G+U)-g.inner):=by
  classical
  obtain ⟨z₀,a,D,hz₀,hz₀1,ha,hD,hall⟩:=A.Zks g houter R c B b hc hB hb
  obtain ⟨K,hK,hKb⟩:=A.zlW A.zap A.zb1 0 g.contMDiff
  have hKn (x:JP.Base):‖A.zaC g.inner x‖ ≤ K:=
    (A.zk1 g.contMDiff zero_lt_one hK hKb).norm_le (mem_univ x)
  refine ⟨z₀,a,D,K,hz₀,hz₀1,ha,hD,hK,?_⟩
  intro r
  obtain ⟨T,hT,hadmissible⟩:=A.zO2 r
  refine ⟨T,hT,?_⟩
  intro q Budget hBudget
  obtain ⟨e,E,P,Q,hE,hP,hQ,hbuild⟩:=hall r q Budget hBudget
  choose Dm Em hDm hEm hmetric using fun m=>A.zO3 r m
  refine ⟨e,E,P,Q,Dm,Em,hE,hP,hQ,hDm,hEm,?_⟩
  intro z hz hzsmall F hF hFb hFm G hG δ δ' t s τ hδ hδ' hδ'δ ht ht1 hs hst hτ hτs hδτ
    hsmall hinput hnear hHnear htail hratio
  have hx:1≤ z⁻¹:=(one_le_inv₀ hz).mpr (hzsmall.trans hz₀1)
  let H:=zbZ g.inner δ G
  have hH:=A.zo9 g.contMDiff δ hG
  have hsym: ∀ y v w,H y v w=H y w v:=by
    intro y v w
    change (δ^2)⁻¹*(g.inner y v w-zaA G y v w)=
      (δ^2)⁻¹*(g.inner y w v-zaA G y w v)
    rw [g.symm y v w,zzT G y v w]
  have hρ:0 < z^4/D:=div_pos (pow_pos hz 4) (zero_lt_one.trans_le hD)
  have had:=hadmissible g F G H (z^4/D) a ((z^4/D)/4) (Budget z⁻¹) t s ((δ'/δ)^2) K
    hρ ha (hBudget.nonneg hx) hs hst ht1 hF hG hH hinput hnear le_rfl hHnear htail
    (sq_nonneg _) hKn hratio
  have hsnear:A.WB 1 2 (z^4/D) (A.smooth r s G-F):=
    fun i=>(had.1 i).mono_const (by linarith)
  obtain ⟨U,hU,hUB,hUE⟩:=hbuild z hz hzsmall F hF hFb hFm G H hG hH hsym t s ht ht1 hs
    (hst.trans ht1) hinput hsnear δ δ' τ hδ hδ'.le hδ'δ hτ hτs hδτ hsmall had.2
  refine ⟨U,hU,hUB,?_⟩
  intro m C hC hCm
  exact hmetric m g.inner g.contMDiff G U hG hU δ δ' τ s t (Budget z⁻¹) C
    (P (m+1) z⁻¹*(δ*τ)) (Q m z⁻¹*(δ*(τ/s)^(q+1)+δ^3/τ))
    hδ.ne' hδ'.ne' hτ hτs hst ht1 (hBudget.nonneg hx) hC
    (mul_nonneg ((hP _).nonneg hx) (mul_nonneg hδ.le hτ.le)) hinput hCm (hUB (m+1)) (hUE m)
end SmoothingAtlas
end FS
end SR
end
section
namespace SR
namespace zbr
open RM
public def zwF (a E:ℝ) (e:ℕ) (x:ℝ):ℝ:=
  min 1 ((a-a/2)/(2*(E*x^e)))
lemma zXP {a E:ℝ} (ha:0 < a) (hE:0 < E)
    (e:ℕ) {x:ℝ} (hx:1≤ x):0 < zwF a E e x:=by
  have hx0:0 < x:=zero_lt_one.trans_le hx
  unfold zwF
  exact lt_min zero_lt_one (div_pos (by linarith) (by positivity))
lemma ZzK {a E:ℝ} (ha:0 < a) (hE:0 < E) (e:ℕ):
    zar (fun x=>(zwF a E e x)⁻¹):=by
  have hp:zar (fun x:ℝ=>1+(4*E/a)*x^e):=
    (za4 zero_le_one).add
      ((za4 (by positivity:0≤ 4*E/a)).mul (zga.pow e))
  apply zar.of_le hp
  · intro x hx
    exact inv_nonneg.mpr (zXP ha hE e hx).le
  · intro x hx
    have hx0:0 < x:=zero_lt_one.trans_le hx
    have hv:0 < (a-a/2)/(2*(E*x^e)):=div_pos (by linarith) (by positivity)
    calc
      (zwF a E e x)⁻¹≤ 1+((a-a/2)/(2*(E*x^e)))⁻¹:=by
        simpa only [inv_one,zwF] using zE2 zero_lt_one hv
      _=1+(4*E/a)*x^e:=by
        rw [inv_div]
        have hhalf:a-a/2=a/2:=by ring
        rw [hhalf]
        field_simp
        ring
end zbr
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open JP JP.Perturbation RM zai zaI
local instance ZZ2:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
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
lemma Zkn (g:SmoothMetric M)
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    (R c B b:ℝ) (hc:0 < c) (hB:0≤ B) (hb:0 < b):
    ∃ z₀ a D:ℝ,0 < z₀∧z₀≤ 1∧0 < a∧1≤ D∧
    ∀ k:ℕ,10≤ k→ ∀ Budget:ℝ→ ℝ,zar Budget→
    ∃ ε:ℝ→ ℝ,∃ P L:ℕ→ ℝ→ ℝ,
      zar (fun x=>(ε x)⁻¹)∧
      (∀ m,zar (P m))∧(∀ m,zar (L m))∧
      (∀ x,1≤ x→ 0 < ε x∧ε x≤ 1)∧
    ∀ z:ℝ,0 < z→ z≤ z₀→ ∀ F:M→ Space,
      ContMDiff pM sM ∞ F→
      (∀ i,WE.WB univ z 3 B (sC ∘ A.zab i F))→
      (∀ i x,x∈ (zad (A.zan i):Set SM.Base)→
        ‖zaX (sC ∘ A.zab i F) x‖ ≤ R∧
        c≤ NF.gramDet
          (zaX (sC ∘ A.zab i F) x).1
          (zaX (sC ∘ A.zab i F) x).2∧
        b≤ ‖zak (sC ∘ A.zab i F) x‖)→
    ∀ G:M→ Space,ContMDiff pM sM ∞ G→
    ∀ t:ℝ,0 < t→ t < ε z⁻¹→ ∀ j:ℕ,k≤ j→ j≤ k+1→
      A.zcZ t (40*(k+1)) (Budget z⁻¹) G (zbZ g.inner (t^(k:ℝ)) G)→
      A.WB 1 2 ((z^4/D)/4) (G-F)→
      (∀ x,‖A.zaC (zbZ g.inner (t^(k:ℝ)) G) x-A.zaC g.inner x‖ ≤ a/8)→
      ∃ U:M→ Space,ContMDiff pM sM ∞ U∧
        (∀ m,A.WB (t^(6/5:ℝ)) m (P m z⁻¹*(t^(k:ℝ)*t^(6/5:ℝ))) U)∧
        (∀ m≤ k/2,A.WB 1 m ((z^4/D)*t) U)∧
        ∀ m C,0≤ C→ A.zcZ t m C G (zbZ g.inner (t^(k:ℝ)) G)→
          A.TW (t^(6/5:ℝ)) m (L m z⁻¹*(1+Budget z⁻¹+C)*t^(1/5:ℝ))
            (zbZ g.inner (t^((6/5:ℝ)*(j:ℝ))) (G+U)-g.inner):=by
  classical
  obtain ⟨z₀,a,D,K,hz₀,hz₀1,ha,hD,hK,hall⟩:=A.Zkk g houter R c B b hc hB hb
  refine ⟨z₀,a,D,hz₀,hz₀1,ha,hD,?_⟩
  intro k hk Budget hBudget
  let r:=40*(k+1)
  obtain ⟨T,hT,hr⟩:=hall r
  obtain ⟨e,E,P,Q,Dm,Em,hE,hP,hQ,hDm,hEm,hbuild⟩:=hr r Budget hBudget
  let ρ:=fun x:ℝ=>1/(D*x^4)
  let η:=zbr.zwF a E e
  have hD0:0 < D:=zero_lt_one.trans_le hD
  have hE0:0 < E:=zero_lt_one.trans_le hE
  have hρ (x:ℝ) (hx:1≤ x):0 < ρ x:=by
    have hx0:0 < x:=zero_lt_one.trans_le hx
    dsimp [ρ]; positivity
  have hη (x:ℝ) (hx:1≤ x):0 < η x:=zbr.zXP ha hE0 e hx
  let ε:=fun x=>zbr.zwz k (ρ x) a (η x) T (Budget x) K (fun m=>P m x)
  have hε (x:ℝ) (hx:1≤ x):=zbr.zXq k hk
    (ρ x) a (η x) T (Budget x) K (hρ x hx) ha (hη x hx) hT (hBudget.nonneg hx) hK (fun m=>P m x)
  have hρinv:zar (fun x=>(ρ x)⁻¹):=by
    have hp:=(za4 hD0.le).mul (zga.pow 4)
    simpa only [ρ,one_div,inv_inv] using hp
  have hηinv:zar (fun x=>(η x)⁻¹):=
    zbr.ZzK ha hE0 e
  have hεpoly:zar (fun x=>(ε x)⁻¹):=
    zbr.Zy3 k ρ (fun _=>a) η
      (fun _=>T) Budget (fun _=>K) P (fun x=>(ρ x)⁻¹) (fun _=>a⁻¹) (fun x=>(η x)⁻¹)
      (za4 hT) hBudget (za4 hK) hP hρinv
      (za4 (inv_nonneg.mpr ha.le)) hηinv hρ (fun _ _=>ha) hη
      (fun _ _=>le_rfl) (fun _ _=>le_rfl) (fun _ _=>le_rfl)
  let L:=fun m x=>Dm m*ze3 r+Em m*P (m+1) x*(Dm m*ze3 r)+2*Q m x
  have hL (m:ℕ):zar (L m):=by
    exact ((za4 (mul_nonneg (hDm m) (ziz r))).add
      (((za4 (hEm m)).mul (hP (m+1))).mul
        (za4 (mul_nonneg (hDm m) (ziz r))))).add
      ((za4 (by norm_num:(0:ℝ)≤ 2)).mul (hQ m))
  refine ⟨ε,P,L,hεpoly,hP,hL,fun x hx=>⟨(hε x hx).1,(hε x hx).2.1⟩,?_⟩
  intro z hz hzsmall F hF hFb hFm G hG t ht htε j hkj hjk hinput hnear hmetric
  have hx:1≤ z⁻¹:=(one_le_inv₀ hz).mpr (hzsmall.trans hz₀1)
  have hρform:ρ z⁻¹=z^4/D:=by
    dsimp [ρ]
    rw [inv_pow]
    field_simp
  have ht1:t≤ 1:=htε.le.trans (hε z⁻¹ hx).2.1
  obtain ⟨hτη,htail,hratio,hlow,hδ'δ,hmin⟩:=(hε z⁻¹ hx).2.2 t ht htε j hkj hjk
  rw [hρform] at htail hlow
  obtain ⟨hminpos,hδ,hτ,hs⟩:=zbr.zWo ht k
  have hδ':0 < t^((6/5:ℝ)*(j:ℝ)):=Real.rpow_pos_of_pos ht _
  obtain ⟨_,hδτ,hτs,hst⟩:=zbr.zKQ ht ht1 hk
  obtain ⟨U,hU,hUB,herror⟩:=hbuild z hz hzsmall F hF hFb hFm G hG (t^(k:ℝ))
    (t^((6/5:ℝ)*(j:ℝ))) t (t^(11/10:ℝ)) (t^(6/5:ℝ))
    hδ hδ' hδ'δ ht ht1 hs hst hτ hτs hδτ hτη hinput hnear hmetric htail hratio
  refine ⟨U,hU,hUB,?_,?_⟩
  · intro m hm i j hj x hx'
    have hb':=(hUB j i).zgn hτ (le_refl j) hx'
    have hh:=hb'.trans (hlow j (hj.trans hm))
    simpa only [one_pow,one_mul] using hh
  · intro m C hC hCm i
    apply (herror m C hC hCm i).mono_const
    have he:zuB r r (Budget z⁻¹) (Dm m) (Em m) ((P (m+1) z⁻¹)) ((Q m z⁻¹)) C
        (t^(k:ℝ)) (t^((6/5:ℝ)*(j:ℝ)))
        (t^(6/5:ℝ)) (t^(11/10:ℝ)) t=
      ((t^((6/5:ℝ)*(j:ℝ)))^2)⁻¹ *
        (((t^(k:ℝ))^2 + Em m*(P (m+1) z⁻¹)*t^(k:ℝ)) * (Dm m*ze3 r) *
          ((Budget z⁻¹)*(t^(11/10:ℝ)/t)^r+C*(t^(6/5:ℝ)/t)^r) +
          (Q m z⁻¹)*(t^(k:ℝ)*(t^(6/5:ℝ)/t^(11/10:ℝ))^(r+1)+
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
    have hbm:=((hP (m+1)).nonneg hx)
    have htm:=((hQ m).nonneg hx)
    have htc:=ziz r
    have hB₀:=hBudget.nonneg hx
    have hnum:0≤
        (((t^(k:ℝ))^2 + Em m*(P (m+1) z⁻¹)*t^(k:ℝ)) * (Dm m*ze3 r) *
          ((Budget z⁻¹)*(t^(11/10:ℝ)/t)^r+C*(t^(6/5:ℝ)/t)^r) +
          (Q m z⁻¹)*(t^(k:ℝ)*(t^(6/5:ℝ)/t^(11/10:ℝ))^(r+1)+
            (t^(k:ℝ))^3/t^(6/5:ℝ))):=by positivity
    exact (mul_le_mul_of_nonneg_right hden hnum).trans
      (zbr.Zbb ht ht1 hk (hBudget.nonneg hx) hC
        (mul_nonneg (hDm m) (ziz r)) (hEm m) (((hP (m+1)).nonneg hx)) (((hQ m).nonneg hx)))
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open JP JP.Perturbation RM zai
local instance Xae:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xac: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zko (g:SmoothMetric M)
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    (R c B b:ℝ) (hc:0 < c) (hB:0≤ B) (hb:0 < b):
    ∃ z₀ a D:ℝ,0 < z₀∧z₀≤ 1∧0 < a∧1≤ D∧
    ∀ Base:ℝ→ ℝ,zar Base→
    ∃ A₀:ℝ→ ℝ,zar A₀∧
    ∀ Budget:ℝ→ ℝ,zar Budget→ ∀ k:ℕ,10≤ k→
    ∃ ε L:ℝ→ ℝ,∃ N:ℕ→ ℝ→ ℝ,
      zar (fun x=>(ε x)⁻¹)∧zar L∧
      (∀ m,zar (N m))∧
      (∀ x,1≤ x→ 0 < ε x∧ε x≤ 1)∧
    ∀ z:ℝ,0 < z→ z≤ z₀→ ∀ F:M→ Space,
      ContMDiff pM sM ∞ F→
      (∀ i,WE.WB univ z 3 B (sC ∘ A.zab i F))→
      (∀ i x,x∈ (zad (A.zan i):Set SM.Base)→
        ‖zaX (sC ∘ A.zab i F) x‖ ≤ R∧
        c≤ NF.gramDet
          (zaX (sC ∘ A.zab i F) x).1
          (zaX (sC ∘ A.zab i F) x).2∧
        b≤ ‖zak (sC ∘ A.zab i F) x‖)→
      A.za1 2 0 1 (Base z⁻¹) F→
    ∀ G:M→ Space,ContMDiff pM sM ∞ G→
    ∀ t:ℝ,0 < t→ t < ε z⁻¹→ ∀ j:ℕ,k≤ j→ j≤ k+1→
      A.zcZ t (40*(k+1)) (Budget z⁻¹) G (zbZ g.inner (t^(k:ℝ)) G)→
      A.WB 1 2 ((z^4/D)/4) (G-F)→
      (∀ x,‖A.zaC (zbZ g.inner (t^(k:ℝ)) G) x-A.zaC g.inner x‖ ≤ a/8)→
      ∃ U:M→ Space,ContMDiff pM sM ∞ U∧
        (∀ m≤ k/2,A.WB 1 m ((z^4/D)*t) U)∧
        A.TW (t^(6/5:ℝ)) 0 (L z⁻¹*(1+2*Budget z⁻¹)*t^(1/5:ℝ))
          (zbZ g.inner (t^((6/5:ℝ)*(j:ℝ))) (G+U)-g.inner)∧
        ∀ m C,0≤ C→ A.zcZ t m C G (zbZ g.inner (t^(k:ℝ)) G)→
          A.zcZ (t^(6/5:ℝ)) m (A₀ z⁻¹+N m z⁻¹*t^(1/5:ℝ)*(1+C))
            (G+U) (zbZ g.inner (t^((6/5:ℝ)*(j:ℝ))) (G+U)):=by
  classical
  obtain ⟨z₀,a,D,hz₀,hz₀1,ha,hD,hall⟩:=A.Zkn g houter R c B b hc hB hb
  choose Pg hPg hgb using fun m=>A.zlW A.zap A.zb1 m g.contMDiff
  refine ⟨z₀,a,D,hz₀,hz₀1,ha,hD,?_⟩
  intro Base hBase
  let A₀:=fun x=>Base x+1+Pg 0
  have hA₀:zar A₀:=((hBase.add (za4 zero_le_one)).add
    (za4 (hPg 0)))
  refine ⟨A₀,hA₀,?_⟩
  intro Budget hBudget k hk
  obtain ⟨ε,P,L,hε,hP,hL,hεp,hstep⟩:=hall k hk Budget hBudget
  let N:=fun m x=>Pg m+P (m+2) x+L m x*(1+Budget x)+1+L m x
  have hN (m:ℕ):zar (N m):=
    ((((za4 (hPg m)).add (hP (m+2))).add
      ((hL m).mul ((za4 zero_le_one).add hBudget))).add
      (za4 zero_le_one)).add (hL m)
  refine ⟨ε,L 0,N,hε,hL 0,hN,hεp,?_⟩
  intro z hz hzsmall F hF hFb hFm hbase G hG t ht htε j hkj hjk hinput hnear hmetric
  have hx:1≤ z⁻¹:=(one_le_inv₀ hz).mpr (hzsmall.trans hz₀1)
  have hBaseN:=hBase.nonneg hx
  have ht1:t≤ 1:=htε.le.trans (hεp z⁻¹ hx).2
  obtain ⟨U,hU,hUB,hsmall,herror⟩:=hstep z hz hzsmall F hF hFb hFm G hG t ht htε j hkj hjk hinput hnear hmetric
  have hbase':A.WB 1 2 (Base z⁻¹) F:=by
    intro i l hl x _
    simpa only [one_pow,one_mul,iteratedFDerivWithin_univ] using hbase i l (by omega) x
  have hsum:=A.zhE hF (hG.sub hF) zero_le_one hbase' hnear
  change A.WB 1 2 (Base z⁻¹+(z^4/D)/4) (F+(G-F)) at hsum
  have heG:F+(G-F)=G:=by abel
  rw [heG] at hsum
  have hρ1:(z^4/D)/4≤ 1:=by
    have hz1:=hzsmall.trans hz₀1
    have hz4:z^4≤ 1:=pow_le_one₀ hz.le hz1
    have hd0:0 < D:=zero_lt_one.trans_le hD
    have hh:z^4/D≤ 1:=(div_le_one hd0).mpr (hz4.trans hD)
    linarith
  have hGbase:A.WB 1 2 (Base z⁻¹+1) G:=
    fun i=>(hsum i).mono_const (by linarith)
  have hbaseline:A.za1 2 0 t (Base z⁻¹+1) G:=by
    intro i l hl x
    have hl2:l≤ 2:=by omega
    have hh:=hGbase i l hl2 x (mem_univ x)
    simpa only [one_pow,one_mul,iteratedFDerivWithin_univ,Nat.sub_eq_zero_of_le hl2,pow_zero] using hh
  refine ⟨U,hU,hsmall,?_,?_⟩
  · have hi0:=A.zLH hinput (show 0≤ 40*(k+1) from Nat.zero_le _)
    simpa only [show 1+Budget z⁻¹+Budget z⁻¹=1+2*Budget z⁻¹ by ring] using
      herror 0 (Budget z⁻¹) (hBudget.nonneg hx) hi0
  · intro m C hC hCm
    have hUB':A.WB (t^(6/5:ℝ)) (2+m)
        (P (m+2) z⁻¹*(t^(k:ℝ)*t^(6/5:ℝ))) U:=by
      simpa only [Nat.add_comm] using hUB (m+2)
    exact A.zWn hG hU ht ht1 hk
      (by positivity) (hPg 0) (hPg m) ((hP (m+2)).nonneg hx) hC ((hL m).nonneg hx)
      (hBudget.nonneg hx) hbaseline hCm.1 hUB' (hgb 0) (hgb m) (herror m C hC hCm)
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open JP JP.Perturbation RM zai
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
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
lemma Zkr (g:SmoothMetric M)
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    (R c B b:ℝ) (hc:0 < c) (hB:0≤ B) (hb:0 < b):
    ∃ z₀ a D:ℝ,0 < z₀∧z₀≤ 1∧0 < a∧1≤ D∧
    ∀ Base Wish:ℝ→ ℝ,zar Base→ zar Wish→
    ∃ Budget EpsInv:ℝ→ ℝ,zar Budget∧zar EpsInv∧
    ∀ z:ℝ,0 < z→ z≤ z₀→ ∀ F:M→ Space,
      ContMDiff pM sM ∞ F→
      (∀ i,WE.WB univ z 3 B (sC ∘ A.zab i F))→
      (∀ i x,x∈ (zad (A.zan i):Set SM.Base)→
        ‖zaX (sC ∘ A.zab i F) x‖ ≤ R∧
        c≤ NF.gramDet
          (zaX (sC ∘ A.zab i F) x).1
          (zaX (sC ∘ A.zab i F) x).2∧
        b≤ ‖zak (sC ∘ A.zab i F) x‖)→
      A.za1 2 0 1 (Base z⁻¹) F→
      ∃ p:zgB (⟨A,houter⟩:znv g F),
        p.a=a∧p.ρ=z^4/D∧p.budget=Budget z⁻¹∧
        Wish z⁻¹ < p.budget/4∧(p.ε 0)⁻¹≤ EpsInv z⁻¹:=by
  classical
  obtain ⟨z₀,a,D,hz₀,hz₀1,ha,hD,hall⟩:=A.Zko g houter R c B b hc hB hb
  refine ⟨z₀,a,D,hz₀,hz₀1,ha,hD,?_⟩
  intro Base Wish hBase hWish
  obtain ⟨A₀,hA₀,hsteps⟩:=hall Base hBase
  let Budget:=fun x=>4*(A₀ x+Wish x+1)
  have hBudget:zar Budget:=(za4 (by norm_num:(0:ℝ)≤ 4)).mul
    ((hA₀.add hWish).add (za4 zero_le_one))
  have hgap (x:ℝ) (hx:1≤ x):1≤ Budget x-A₀ x:=by
    have hA:=hA₀.nonneg hx
    have hW:=hWish.nonneg hx
    dsimp [Budget]; linarith
  have hBp (x:ℝ) (hx:1≤ x):0 < Budget x:=by
    have hA:=hA₀.nonneg hx
    have hW:=hWish.nonneg hx
    dsimp [Budget]; linarith
  have horders (k:ℕ):=hsteps Budget hBudget (ze4 k) (by unfold ze4; omega)
  choose ε L N hε hL hN hεp hstep using horders
  let η:=fun k x=>zbr.zwj (A₀ x) (Budget x) a
    (N k (zi2 k) x) (L k x)
  have hpres (k:ℕ) (x:ℝ) (hx:1≤ x):=
    zbr.zUL (A:=A₀ x) (B:=Budget x)
      (N:=N k (zi2 k) x) (L:=L k x) (by linarith [hgap x hx]) ha
  have hη (k:ℕ):zar (fun x=>(η k x)⁻¹):=
    zbr.Zsv A₀ Budget
      (N k (zi2 k)) (L k) a ha hBudget (hN k _) (hL k) hgap
  let EpsInv:=fun x=>(min (ε 0 x) (η 0 x))⁻¹
  have hEpsInv:zar EpsInv:=zbr.ZcQ
    (hε 0) (hη 0) (fun x hx=>(hεp 0 x hx).1) (fun x hx=>(hpres 0 x hx).1)
  refine ⟨Budget,EpsInv,hBudget,hEpsInv,?_⟩
  intro z hz hzsmall F hF hFb hFm hbase
  have hx:1≤ z⁻¹:=(one_le_inv₀ hz).mpr (hzsmall.trans hz₀1)
  let p:zgB (⟨A,houter⟩:znv g F):={
    a:=a
    ρ:=z^4/D
    baseline:=A₀ z⁻¹
    budget:=Budget z⁻¹
    a_pos:=ha
    ρ_pos:=div_pos (pow_pos hz 4) (zero_lt_one.trans_le hD)
    baseline_nonneg:=hA₀.nonneg hx
    budget_pos:=hBp z⁻¹ hx
    baseline_lt:=by
      have hw:=hWish.nonneg hx
      dsimp [Budget]; linarith
    ε:=fun k=>min (ε k z⁻¹) (η k z⁻¹)
    L:=fun k=>L k z⁻¹
    N:=fun k m=>N k m z⁻¹
    ε_pos:=fun k=>lt_min (hεp k z⁻¹ hx).1 (hpres k z⁻¹ hx).1
    ε_le_one:=fun k=>(min_le_left _ _).trans (hεp k z⁻¹ hx).2
    L_nonneg:=fun k=>(hL k).nonneg hx
    N_nonneg:=fun k m=>(hN k m).nonneg hx
    preserve:=by
      intro k t ht htε
      exact (hpres k z⁻¹ hx).2.2 t ht (htε.trans_le (min_le_right _ _))
    step:=by
      intro k G hG t ht htε j hj hj' hin hnear hmetric
      exact hstep k z hz hzsmall F hF hFb hFm hbase G hG t ht
        (htε.trans_le (min_le_left _ _)) j hj hj' hin hnear hmetric
  }
  refine ⟨p,rfl,rfl,rfl,?_,le_rfl⟩
  change Wish z⁻¹ < Budget z⁻¹/4
  have hA:=hA₀.nonneg hx
  dsimp [Budget]; linarith
end SmoothingAtlas
end FS
end SR
end
section
section
open Set Filter Manifold Bundle
open scoped ContDiff Topology BigOperators
namespace SR
namespace FS
open zbr
local instance XrO:NormedAddCommGroup TF:=inferInstance
local instance XrP:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XrM:
    ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance:
    ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XrQ (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma ZUR
    {H:ℕ→ ∀ p:M,CT p}
    (hH: ∀ i x,Tendsto (fun n=>A.zaC (H n) x i) atTop (𝓝 0))
    (p:M):Tendsto (fun n=>H n p) atTop (𝓝 0):=by
  have hi (i:A.centers):Tendsto
      (fun n=>A.zaL A.zap i
        (A.zcd A.zap i (H n)) p) atTop (𝓝 0):=by
    have h:=((A.zap i).symmL ℝ p).continuous.tendsto 0 |>.comp
      (hH i (chart (i:M) p))
    simpa only [Function.comp_apply,zaL,zaC,map_zero,smul_zero] using
      h.const_smul (A.outer i p)
  have hs:=tendsto_finsetSum Finset.univ (fun i _=>hi i)
  simpa only [A.zyF A.zap A.zb1,
    Finset.sum_const_zero] using hs
omit [CompactSpace M] in
lemma Zao
    {G:ℕ→ M→ Space} {δ:ℕ→ ℝ} {B:ℝ}
    (target: ∀ p:M,CT p)
    (hδ: ∀ n,δ n≠ 0) (hδ0:Tendsto δ atTop (𝓝 0))
    (hbound: ∀ n i x,
      ‖A.zaC (zbZ target (δ n) (G n)) x i-
        A.zaC target x i‖ ≤ B)
    (p:M) (v w:TangentSpace pM p):
    Tendsto (fun n=>inner ℝ (mfderiv pM sM (G n) p v)
      (mfderiv pM sM (G n) p w)) atTop (𝓝 (target p v w)):=by
  have hlocal (i:A.centers) (x:JP.Base):Tendsto
      (fun n=>A.zaC (target-zaA (G n)) x i) atTop (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun n=>norm_nonneg _)
      (fun n=>show ‖A.zaC (target-zaA (G n)) x i‖ ≤
        (δ n)^2*(B+‖A.zaC target x i‖) from ?_)
      (by simpa only [zero_pow (by decide:2≠ 0),zero_mul] using
        (hδ0.pow 2).mul_const (B+‖A.zaC target x i‖))
    have hb:=hbound n i x
    have hn:‖A.zaC (zbZ target (δ n) (G n)) x i‖ ≤
        B+‖A.zaC target x i‖ :=by
      calc
        _=‖(A.zaC (zbZ target (δ n) (G n)) x i-
          A.zaC target x i)+A.zaC target x i‖ :=by rw [sub_add_cancel]
        _≤ ‖A.zaC (zbZ target (δ n) (G n)) x i-
          A.zaC target x i‖+‖A.zaC target x i‖ :=norm_add_le _ _
        _≤ B+‖A.zaC target x i‖ :=add_le_add hb le_rfl
    have heq:=congrArg (fun T=>A.zaC T x i)
      (zO9 target (hδ n) (G n))
    rw [A.zHc] at heq
    change (δ n)^2 • A.zaC (zbZ target (δ n) (G n)) x i=
      A.zaC (target-zaA (G n)) x i at heq
    rw [← heq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (δ n))]
    exact mul_le_mul_of_nonneg_left hn (sq_nonneg (δ n))
  have ht:=A.ZUR hlocal p
  have ht':Tendsto (fun n=>(target-zaA (G n)) p:ℕ→ TF)
      atTop (𝓝 0):=ht
  have hv:=((ContinuousLinearMap.apply ℝ (Plane→L[ℝ] ℝ) (show Plane from v)).continuous.tendsto 0).comp ht'
  have hvw:=((ContinuousLinearMap.apply ℝ ℝ (show Plane from w)).continuous.tendsto 0).comp hv
  have hmetric:Tendsto (fun n=>target p v w-
      (target-zaA (G n)) p v w) atTop (𝓝 (target p v w-0)):=
    tendsto_const_nhds.sub hvw
  convert hmetric using 1
  · ext n
    change inner ℝ (mfderiv pM sM (G n) p v)
      (mfderiv pM sM (G n) p w)=
      target p v w-(target p v w-zaA (G n) p v w)
    rw [sub_sub_cancel]
    rfl
  · simp
omit [CompactSpace M] in
lemma ZFh
    {G:ℕ→ M→ Space} {δ:ℕ→ ℝ} {B:ℝ}
    (target: ∀ p:M,CT p)
    (hδ: ∀ n,δ n≠ 0) (hδ0:Tendsto δ atTop (𝓝 0))
    (hbound: ∀ n x,
      ‖A.zaC (zbZ target (δ n) (G n)) x-
        A.zaC target x‖ ≤ B)
    (p:M) (v w:TangentSpace pM p):
    Tendsto (fun n=>inner ℝ (mfderiv pM sM (G n) p v)
      (mfderiv pM sM (G n) p w)) atTop (𝓝 (target p v w)):=by
  apply A.Zao (B:=B) target hδ hδ0 ?_ p v w
  intro n i x
  exact (norm_le_pi_norm _ i).trans (hbound n x)
lemma ZsA
    {F:M→ Space} {U:ℕ→ M→ Space} {ρ δ:ℕ→ ℝ} {B:ℝ}
    (hF:ContMDiff pM sM ∞ F)
    (hU: ∀ n,ContMDiff pM sM ∞ (U n))
    (hρ:Summable ρ)
    (hbound: ∀ m:ℕ,∀ᶠ n in atTop,A.WB 1 m (ρ n) (U n))
    (houter: ∀ i x,x∈ tsupport (A.weight i)→
      A.outer i=ᶠ[𝓝 x] (fun _=>1))
    (g:SmoothMetric M) (hδ: ∀ n,δ n≠ 0) (hδ0:Tendsto δ atTop (𝓝 0))
    (hdefect: ∀ n x,
      ‖A.zaC (zbZ g.inner (δ n) (zjY F U n)) x-
        A.zaC g.inner x‖ ≤ B):
    IsSmoothIsometricImmersion M g (zhj F U):=by
  obtain ⟨hs,hd⟩:=A.zJ4 hF hU hρ hbound houter
  refine ⟨hs,?_⟩
  intro p v w
  have hv:=((ContinuousLinearMap.apply ℝ Space (show Plane from v)).continuous.tendsto _).comp (hd p)
  have hw:=((ContinuousLinearMap.apply ℝ Space (show Plane from w)).continuous.tendsto _).comp (hd p)
  exact tendsto_nhds_unique (hv.inner hw)
    (A.ZFh g.inner hδ hδ0 hdefect p v w)
end SmoothingAtlas
end FS
end SR
end
end
section
namespace SR
namespace zbr
open Filter
open scoped Topology
public noncomputable def zda (t:ℝ):ℕ→ ℝ
  | 0=>t
  | n + 1=>(zda t n) ^ (6 / 5:ℝ)
lemma zJ3 {t:ℝ} (ht:0≤ t) (n:ℕ):
    0≤ zda t n:=by
  induction n with
  | zero=>exact ht
  | succ n hn=>exact Real.rpow_nonneg hn _
lemma Zfh {t:ℝ} (ht:0≤ t) (hsmall:t≤ 1 / 32):
    t ^ (6 / 5:ℝ)≤ t / 2:=by
  have hfifth:t ^ (1 / 5:ℝ)≤ 1 / 2:=by
    calc
      _≤ ((1 / 2:ℝ) ^ (5:ℕ)) ^ (1 / 5:ℝ):=by
        apply Real.rpow_le_rpow ht _ (by norm_num)
        norm_num at hsmall ⊢
        exact hsmall
      _=1 / 2:=by
        rw [← Real.rpow_natCast_mul (by norm_num:0≤ (1 / 2:ℝ))]
        norm_num
  by_cases hzero:t=0
  · subst t
    norm_num
  · have hpos:0 < t:=lt_of_le_of_ne ht (Ne.symm hzero)
    rw [show (6 / 5:ℝ)=1 + 1 / 5 by norm_num,Real.rpow_add hpos,
      Real.rpow_one]
    nlinarith [mul_le_mul_of_nonneg_left hfifth ht]
lemma zDy {t:ℝ} (ht:0≤ t) (hsmall:t≤ 1 / 32)
    (n:ℕ):zda t n≤ t * (1 / 2:ℝ) ^ n:=by
  induction n with
  | zero=>simp [zda]
  | succ n hn=>
    have hhalf:(1 / 2:ℝ) ^ n≤ 1:=pow_le_one₀ (by norm_num) (by norm_num)
    have hnt:zda t n≤ t:=hn.trans (by nlinarith)
    have hstep:=Zfh (zJ3 ht n) (hnt.trans hsmall)
    change (zda t n) ^ (6 / 5:ℝ)≤ _
    calc
      _≤ zda t n / 2:=hstep
      _≤ (t * (1 / 2:ℝ) ^ n) / 2:=by linarith
      _=t * (1 / 2:ℝ) ^ (n + 1):=by rw [pow_succ]; ring
lemma zwk {t:ℝ} (ht:0≤ t) (hsmall:t≤ 1 / 32):
    Summable (zda t)∧(∑' n,zda t n) < 1 / 4:=by
  have hgeom:Summable (fun n:ℕ=>t * (1 / 2:ℝ) ^ n):=
    (summable_geometric_of_abs_lt_one (by norm_num: |(1 / 2:ℝ)| < 1)).mul_left t
  have hs:Summable (zda t):=
    Summable.of_nonneg_of_le (zJ3 ht)
      (zDy ht hsmall) hgeom
  refine ⟨hs,?_⟩
  have hle:=hs.tsum_le_tsum (zDy ht hsmall) hgeom
  have hsum:(∑' n:ℕ,t * (1 / 2:ℝ) ^ n)=2 * t:=by
    rw [tsum_mul_left,tsum_geometric_of_abs_lt_one (by norm_num: |(1 / 2:ℝ)| < 1)]
    ring
  rw [hsum] at hle
  linarith
end zbr
end SR
end
section
open Filter
open scoped Topology BigOperators
namespace SR
namespace zbr
lemma ztO {t:ℝ} (ht:0 < t) (n:ℕ):
    0 < zda t n:=by
  induction n with
  | zero=>exact ht
  | succ n hn=>exact Real.rpow_pos_of_pos hn _
lemma zDz {t:ℝ} (ht:0≤ t) (hsmall:t≤ 1/32) (n:ℕ):
    zda t n≤ t:=by
  apply (zDy ht hsmall n).trans
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (pow_le_one₀ (by norm_num:(0:ℝ)≤ 1/2) (by norm_num):(1/2:ℝ)^n≤ 1) ht
lemma zUM {t:ℝ} (ht:0≤ t) (hsmall:t≤ 1/32):
    Tendsto (zda t) atTop (𝓝 0):=
  (zwk ht hsmall).1.tendsto_atTop_zero
lemma zUN {t:ℝ} (ht:0≤ t) (hsmall:t≤ 1/32):
    (∑' n,zda t n)≤ 2*t:=by
  have hgeom:Summable (fun n:ℕ=>t*(1/2:ℝ)^n):=
    (summable_geometric_of_abs_lt_one (by norm_num: |(1/2:ℝ)| < 1)).mul_left t
  have hh:=(zwk ht hsmall).1.tsum_le_tsum
    (zDy ht hsmall) hgeom
  rw [tsum_mul_left,tsum_geometric_of_abs_lt_one (by norm_num: |(1/2:ℝ)| < 1)] at hh
  linarith
lemma Zsw {t:ℝ} (ht:0≤ t) (hsmall:t≤ 1/32) (N:ℕ):
    ∑ n∈ Finset.range N,zda t n≤ 2*t:=by
  apply le_trans _ (zUN ht hsmall)
  exact (zwk ht hsmall).1.sum_le_tsum (Finset.range N)
    (fun n _=>zJ3 ht n)
lemma Zsz {t ρ:ℝ} (ht:0≤ t) (hsmall:t≤ 1/32)
    (hρ:0≤ ρ) (N:ℕ):
    ρ/8 + ρ*(∑ n∈ Finset.range N,zda t n)≤ ρ/4:=by
  have hh:=mul_le_mul_of_nonneg_left (Zsw ht hsmall N) hρ
  have hs:=mul_le_mul_of_nonneg_left hsmall hρ
  nlinarith
end zbr
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open zbr WE
local instance (p:Prop):Decidable p:=Classical.propDecidable p
local instance ZY9:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance ZY7: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
variable {g:SmoothMetric M} {F:M→ Space} {d:znv g F}
namespace zgB
variable (c:zgB d)
public def zvd (t:ℝ) (n:ℕ):ℝ:=
  c.ρ/8+c.ρ*(∑ i∈ Finset.range n,zda t i)
public structure Stage (t:ℝ) (n:ℕ) where
  order:ℕ
  map:M→ Space
  smooth:ContMDiff pM sM ∞ map
  scale_small:zda t n < c.ε order
  input:d.A.zcZ (zda t n) (zi2 order) c.budget map
    (zbZ g.inner ((zda t n)^(ze4 order:ℝ)) map)
  near:d.A.WB 1 2 (c.zvd t n) (map-F)
  metric: ∀ x,‖d.A.zaC (zbZ g.inner
    ((zda t n)^(ze4 order:ℝ)) map) x-
    d.A.zaC g.inner x‖ ≤ c.a/8
namespace Stage
variable {c} {t:ℝ} {n:ℕ}
public def defect (s:c.Stage t n): ∀ p:M,CT p:=
  zbZ g.inner ((zda t n)^(ze4 s.order:ℝ)) s.map
lemma zK7 (s:c.Stage t n) (ht:0 < t) (htsmall:t≤ 1/32) (m:ℕ):
    ∃ C:ℝ,0≤ C∧d.A.zcZ (zda t n) m C s.map s.defect:=by
  exact d.A.Zwv (ztO ht n).le
    ((zDz ht.le htsmall n).trans (by linarith)) m s.smooth
    (d.A.zo9 g.contMDiff _ s.smooth)
public def size (s:c.Stage t n) (m:ℕ):ℝ:=
  d.A.zue (zda t n) m s.map s.defect
public def zyq (s:c.Stage t n):Prop:=
  zda t n < c.ε (s.order+1)∧
  c.baseline+c.N s.order (zi2 (s.order+1))*
    (zda t n)^(1/5:ℝ)*(1+s.size (zi2 (s.order+1)))≤ c.budget
end Stage
public structure Transition {t:ℝ} {n:ℕ} (s:c.Stage t n) where
  next:c.Stage t (n+1)
  increment:M→ Space
  smooth:ContMDiff pM sM ∞ increment
  map_eq:next.map=s.map+increment
  order_eq:next.order=if s.zyq then s.order+1 else s.order
  small: ∀ m≤ ze4 s.order/2,
    d.A.WB 1 m (c.ρ*zda t n) increment
  recurrence: ∀ m C,0≤ C→
    d.A.zcZ (zda t n) m C s.map s.defect→
    d.A.zcZ (zda t (n+1)) m
      (c.baseline+c.N s.order m*(zda t n)^(1/5:ℝ)*(1+C)) next.map next.defect
lemma ZU9 (hF:ContMDiff pM sM ∞ F)
    {t:ℝ} (ht:0 < t) (htsmall:t≤ 1/32) {n:ℕ} (s:c.Stage t n):
    Nonempty (c.Transition s):=by
  classical
  let k:=if s.zyq then s.order+1 else s.order
  have hk:s.order≤ k∧k≤ s.order+1:=by dsimp [k]; split_ifs <;> omega
  have htime:=ztO ht n
  have htime1:zda t n≤ 1:=
    (zDz ht.le htsmall n).trans (by linarith)
  have hnext:zda t (n+1)≤ zda t n:=by
    exact (Zfh htime.le
      ((zDz ht.le htsmall n).trans htsmall)).trans (by linarith)
  have hnear:d.A.WB 1 2 (c.ρ/4) (s.map-F):=by
    intro i
    exact (s.near i).mono_const (Zsz ht.le htsmall c.ρ_pos.le n)
  obtain ⟨U,hU,hsmall,herror,hinput⟩:=c.step s.order s.map s.smooth
    (zda t n) htime s.scale_small (ze4 k)
    (by unfold ze4; omega) (by unfold ze4; omega)
    s.input hnear s.metric
  have he:(zda t n)^((6/5:ℝ)*(ze4 k:ℝ))=
      (zda t (n+1))^(ze4 k:ℝ):=by
    rw [zda,← Real.rpow_mul htime.le]
  have hε:zda t (n+1) < c.ε k:=by
    dsimp [k]
    split_ifs with h
    · exact hnext.trans_lt h.1
    · exact hnext.trans_lt s.scale_small
  have hin:d.A.zcZ (zda t (n+1)) (zi2 k)
      c.budget (s.map+U)
      (zbZ g.inner
        ((zda t (n+1))^(ze4 k:ℝ)) (s.map+U)):=by
    by_cases hadv:s.zyq
    · have hk':k=s.order+1:=if_pos hadv
      obtain ⟨C,hC,hCb⟩:=s.zK7 ht htsmall (zi2 (s.order+1))
      have hsize:=d.A.zEC ⟨C,hC,hCb⟩
      have hnsize:=d.A.zED ⟨C,hC,hCb⟩
      have hh:=hinput (zi2 (s.order+1)) _ hnsize hsize
      rw [he] at hh
      rw [hk'] at hh ⊢
      exact d.A.zLG hh hadv.2
    · have hk':k=s.order:=if_neg hadv
      have hh:=hinput (zi2 s.order) c.budget c.budget_pos.le s.input
      rw [he] at hh
      rw [hk'] at hh ⊢
      exact d.A.zLG hh (c.preserve s.order _ htime s.scale_small).1
  have hmet: ∀ x,‖d.A.zaC (zbZ g.inner
      ((zda t (n+1))^(ze4 k:ℝ)) (s.map+U)) x-
      d.A.zaC g.inner x‖ ≤ c.a/8:=by
    have hL:=c.L_nonneg s.order
    have hB:=c.budget_pos
    have hb:=d.A.zk1
      ((d.A.zo9 g.contMDiff _ (s.smooth.add hU)).sub_section g.contMDiff)
      (Real.rpow_pos_of_pos htime _) (by positivity) herror
    intro x
    have hh:=hb.norm_le (mem_univ x)
    rw [he] at hh
    simpa only [d.A.zq4,Pi.sub_apply] using
      hh.trans (c.preserve s.order _ htime s.scale_small).2
  have hmap:d.A.WB 1 2 (c.zvd t (n+1)) (s.map+U-F):=by
    have hu:=hsmall 2 (by unfold ze4; omega)
    have hb:=d.A.zhE (s.smooth.sub hF) hU zero_le_one s.near hu
    have heq:s.map+U-F=(s.map-F)+U:=by abel
    rw [heq]
    have hb':d.A.WB 1 2 (c.zvd t n + c.ρ * zda t n) (s.map - F + U):=
      fun i=>(hb i).congr (fun _ _=>rfl)
    convert hb' using 1
    simp only [zvd,Finset.sum_range_succ]
    ring
  refine ⟨⟨⟨k,s.map+U,s.smooth.add hU,hε,hin,hmap,hmet⟩,U,hU,rfl,rfl,hsmall,?_⟩⟩
  intro m C hC hb
  have hh:=hinput m C hC hb
  rw [he] at hh
  exact hh
end zgB
end FS
end SR
end
section
open Filter
open scoped Topology
namespace SR
namespace zbr
lemma ZvI
    {x c:ℕ→ ℝ} {A L:ℝ} (hx: ∀ n,0≤ x n) (hA:0≤ A)
    (hc:Tendsto c atTop (𝓝 0))
    (hstep: ∀ᶠ n in atTop,x (n+1)≤ A+c n*(1+x n)) (hAL:A < L):
    ∀ᶠ n in atTop,x n < L:=by
  let a:ℝ:=(L-A)/(2*(L+1))
  have hL:0 < L:=lt_of_le_of_lt hA hAL
  have hden:0 < 2*(L+1):=by positivity
  have ha:0 < a:=div_pos (sub_pos.mpr hAL) hden
  have ha1:a < 1:=by
    dsimp [a]
    apply (div_lt_one hden).mpr
    linarith
  have hafix:(A+a)/(1-a) < L:=by
    apply (div_lt_iff₀ (sub_pos.mpr ha1)).mpr
    have heq:a*(L+1)=(L-A)/2:=by dsimp [a]; field_simp
    nlinarith
  obtain ⟨N,hN⟩:=eventually_atTop.mp (hstep.and (hc.eventually (gt_mem_nhds ha)))
  apply zWl ha.le ha1 hafix N
  intro n hn
  have h1:=(hN n hn).1
  have h2:=mul_le_mul_of_nonneg_right (hN n hn).2.le (by linarith [hx n]:0≤ 1+x n)
  nlinarith
lemma ZHe {k:ℕ→ ℕ} (hmono:Monotone k)
    (hno: ∀ j N,¬ ∀ n≥ N,k n=j):Tendsto k atTop atTop:=by
  apply hmono.tendsto_atTop_atTop_iff.mpr
  intro m
  induction m with
  | zero=>exact ⟨0,Nat.zero_le _⟩
  | succ m ih=>
    obtain ⟨N,hN⟩:=ih
    by_contra h
    push Not at h
    apply hno m N
    intro n hn
    have hupper:=h n
    have hlower:=hN.trans (hmono hn)
    omega
lemma ZjZ
    {k:ℕ→ ℕ} {x:ℕ→ ℕ→ ℝ} {t:ℕ→ ℝ}
    {A B:ℝ} {N:ℕ→ ℕ→ ℝ} {ε:ℕ→ ℝ} {r:ℕ→ ℕ}
    (hA:0≤ A) (hAB:A < B) (_hB:0 < B)
    (hN: ∀ j m,0≤ N j m) (hε: ∀ j,0 < ε j)
    (ht: ∀ n,0 < t n) (ht0:Tendsto t atTop (𝓝 0))
    (hx: ∀ m n,0≤ x m n)
    (hstep: ∀ m n,x m (n+1)≤ A+N (k n) m*(t n)^(1/5:ℝ)*(1+x m n))
    (hmono:Monotone k)
    (hadvance: ∀ n,t n < ε (k n+1)→
      A+N (k n) (r (k n+1))*(t n)^(1/5:ℝ)*(1+x (r (k n+1)) n)≤ B→
      k (n+1)=k n+1):Tendsto k atTop atTop:=by
  apply ZHe hmono
  intro j K hconstant
  have hpow:Tendsto (fun n=>(t n)^(1/5:ℝ)) atTop (𝓝 0):=by
    simpa only [Real.zero_rpow (by norm_num:(1/5:ℝ)≠ 0)] using
      ht0.rpow_const (Or.inr (by norm_num:(0:ℝ)≤ 1/5))
  have hc:Tendsto (fun n=>N j (r (j+1))*(t n)^(1/5:ℝ)) atTop (𝓝 0):=by
    simpa only [mul_zero] using hpow.const_mul (N j (r (j+1)))
  have hrec: ∀ᶠ n in atTop,
      x (r (j+1)) (n+1)≤ A+N j (r (j+1))*(t n)^(1/5:ℝ)*(1+x (r (j+1)) n):=by
    filter_upwards [eventually_ge_atTop K] with n hn
    simpa only [hconstant n hn] using hstep (r (j+1)) n
  have hxB:=ZvI (hx (r (j+1))) hA hc hrec hAB
  obtain ⟨η,hη,_,hηbound⟩:=Zsy
    (N:=N j (r (j+1))) (L:=(0:ℝ)) hAB (by norm_num:(0:ℝ) < 1)
  have hsmall:=ht0.eventually (gt_mem_nhds (lt_min (hε (j+1)) hη))
  obtain ⟨n,hnK,hnB,hnt⟩:=(eventually_ge_atTop K |>.and (hxB.and hsmall)).exists
  have hkn:=hconstant n hnK
  have hknext:=hconstant (n+1) (by omega)
  have hb:=(hηbound (t n) (ht n) (hnt.trans_le (min_le_right _ _))).1
  have hxle:x (r (j+1)) n≤ B:=hnB.le
  have hmul:N j (r (j+1))*(t n)^(1/5:ℝ)*(1+x (r (j+1)) n)≤
      N j (r (j+1))*(t n)^(1/5:ℝ)*(1+B):=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl hxle)
      (mul_nonneg (hN j (r (j+1))) (Real.rpow_nonneg (ht n).le _))
  have hadv:=hadvance n (by rw [hkn]; exact hnt.trans_le (min_le_left _ _))
    (by rw [hkn]; linarith)
  omega
end zbr
end SR
end
section
open Set Filter Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open zbr WE
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
local instance (p:Prop):Decidable p:=Classical.propDecidable p
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
variable {g:SmoothMetric M} {F:M→ Space} {d:znv g F}
namespace zgB
variable (c:zgB d) (hF:ContMDiff pM sM ∞ F)
  {t:ℝ} (ht:0 < t) (htsmall:t≤ 1/32)
public def zrr {n:ℕ} (s:c.Stage t n):c.Transition s:=
  Classical.choice (c.ZU9 hF ht htsmall s)
public def sequence (seed:c.Stage t 0):(n:ℕ)→ c.Stage t n
  | 0=>seed
  | n+1=>(c.zrr hF ht htsmall (sequence seed n)).next
public def increment (seed:c.Stage t 0) (n:ℕ):M→ Space:=
  (c.zrr hF ht htsmall (c.sequence hF ht htsmall seed n)).increment
lemma ZQN (seed:c.Stage t 0) (n:ℕ):
    (c.sequence hF ht htsmall seed (n+1)).map=
    (c.sequence hF ht htsmall seed n).map+c.increment hF ht htsmall seed n:=
  (c.zrr hF ht htsmall (c.sequence hF ht htsmall seed n)).map_eq
lemma ZfA (seed:c.Stage t 0) (n:ℕ):
    (c.sequence hF ht htsmall seed (n+1)).order=
      if (c.sequence hF ht htsmall seed n).zyq then
        (c.sequence hF ht htsmall seed n).order+1 else
        (c.sequence hF ht htsmall seed n).order:=
  (c.zrr hF ht htsmall (c.sequence hF ht htsmall seed n)).order_eq
lemma ZQJ (seed:c.Stage t 0):
    Monotone (fun n=>(c.sequence hF ht htsmall seed n).order):=by
  apply monotone_nat_of_le_succ
  intro n
  rw [c.ZfA hF ht htsmall seed n]
  split_ifs <;> omega
lemma zLD (seed:c.Stage t 0) (n:ℕ):
    ContMDiff pM sM ∞ (c.increment hF ht htsmall seed n):=
  (c.zrr hF ht htsmall (c.sequence hF ht htsmall seed n)).smooth
lemma ZQL (seed:c.Stage t 0) (n:ℕ):
    (c.sequence hF ht htsmall seed n).map=
    zjY seed.map (c.increment hF ht htsmall seed) n:=by
  induction n with
  | zero=>funext x; simp [sequence,zjY]
  | succ n ih=>
    rw [c.ZQN hF ht htsmall seed n,ih]
    funext x
    simp only [Pi.add_apply,zjY,Finset.sum_range_succ]
    abel
lemma ZQM (seed:c.Stage t 0) (m n:ℕ):
    (c.sequence hF ht htsmall seed (n+1)).size m≤ c.baseline+
      c.N (c.sequence hF ht htsmall seed n).order m*(zda t n)^(1/5:ℝ)*
        (1+(c.sequence hF ht htsmall seed n).size m):=by
  let s:=c.sequence hF ht htsmall seed n
  have hex:=s.zK7 ht htsmall m
  have hx:0≤ s.size m:=d.A.zED hex
  have hbound:=(c.zrr hF ht htsmall s).recurrence m (s.size m)
    hx (d.A.zEC hex)
  exact d.A.zLI (add_nonneg c.baseline_nonneg
    (mul_nonneg (mul_nonneg (c.N_nonneg s.order m)
      (Real.rpow_nonneg (ztO ht n).le _)) (by linarith))) hbound
lemma ZQK (seed:c.Stage t 0):
    Tendsto (fun n=>(c.sequence hF ht htsmall seed n).order) atTop atTop:=by
  apply ZjZ (x:=fun m n=>(c.sequence hF ht htsmall seed n).size m)
    (t:=zda t) (N:=c.N) (ε:=c.ε) (r:=zi2)
    c.baseline_nonneg (lt_trans c.baseline_lt (by linarith [c.budget_pos])) c.budget_pos
    c.N_nonneg c.ε_pos (ztO ht)
    (zUM ht.le htsmall)
  · intro m n
    exact d.A.zED ((c.sequence hF ht htsmall seed n).zK7 ht htsmall m)
  · exact c.ZQM hF ht htsmall seed
  · exact c.ZQJ hF ht htsmall seed
  · intro n hε hb
    have ha:(c.sequence hF ht htsmall seed n).zyq:=⟨hε,hb⟩
    rw [c.ZfA hF ht htsmall seed n,if_pos ha]
lemma zYv (seed:c.Stage t 0) (m:ℕ):
    ∀ᶠ n in atTop,d.A.WB 1 m (c.ρ*zda t n)
      (c.increment hF ht htsmall seed n):=by
  filter_upwards [(c.ZQK hF ht htsmall seed).eventually
    (eventually_ge_atTop (2*m))] with n hn
  exact (c.zrr hF ht htsmall (c.sequence hF ht htsmall seed n)).small m
    (by unfold ze4; omega)
lemma ZQI (seed:c.Stage t 0):
    Tendsto (fun n=>(zda t n)^
      (ze4 (c.sequence hF ht htsmall seed n).order:ℝ)) atTop (𝓝 0):=by
  apply squeeze_zero (fun n=>Real.rpow_nonneg (ztO ht n).le _)
    (fun n=> ?_) (zUM ht.le htsmall)
  have hsn:=ztO ht n
  have hs1:zda t n≤ 1:=
    (zDz ht.le htsmall n).trans (by linarith)
  have hexp:(1:ℝ)≤ (ze4 (c.sequence hF ht htsmall seed n).order:ℝ):=by
    unfold ze4
    exact_mod_cast (show 1≤ (c.sequence hF ht htsmall seed n).order+10 by omega)
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hsn hs1 hexp
end zgB
end FS
end SR
end
section
open Set Filter Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open zbr
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
variable {g:SmoothMetric M} {F:M→ Space} {d:znv g F}
namespace zgB
lemma Zfz (c:zgB d)
    (hF:ContMDiff pM sM ∞ F) {t:ℝ} (ht:0 < t) (htsmall:t≤ 1/32)
    (seed:c.Stage t 0):IsSmoothIsometricImmersion M g
      (zhj seed.map (c.increment hF ht htsmall seed)):=by
  let U:=c.increment hF ht htsmall seed
  let δ:=fun n=>(zda t n)^
    (ze4 (c.sequence hF ht htsmall seed n).order:ℝ)
  change IsSmoothIsometricImmersion M g (zhj seed.map U)
  apply d.A.ZsA seed.smooth
    (c.zLD hF ht htsmall seed)
    ((zwk ht.le htsmall).1.mul_left c.ρ)
    (c.zYv hF ht htsmall seed) d.outer_locally_one g
    (δ:=δ) (B:=c.a/8)
  · intro n
    exact ne_of_gt (Real.rpow_pos_of_pos (ztO ht n) _)
  · exact c.ZQI hF ht htsmall seed
  · intro n x
    have hh:=(c.sequence hF ht htsmall seed n).metric x
    rw [c.ZQL hF ht htsmall seed n] at hh
    exact hh
end zgB
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology BigOperators
namespace SR
namespace FS
open zbr WE
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
omit [IsManifold pM ∞ M] [CompactSpace M] in
lemma ZDJ (p:M) (χ:M→ ℝ) (U:ℕ→ M→ Space):
    localize p χ (fun x=> ∑' n,U n x)=fun x=> ∑' n,localize p χ (U n) x:=by
  funext x
  by_cases hx:x∈ (chart p).target
  · simp only [localize,indicator_of_mem hx]
    exact (tsum_const_smul'' _).symm
  · simp only [localize,indicator_of_notMem hx,tsum_zero]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZXi {U:ℕ→ M→ Space} {ρ:ℕ→ ℝ} {m:ℕ}
    (hU: ∀ n,ContMDiff pM sM ∞ (U n)) (hρ:Summable ρ)
    (hbound: ∀ n,A.WB 1 m (ρ n) (U n)):
    A.WB 1 m (∑' n,ρ n) (fun x=> ∑' n,U n x):=by
  intro i
  rw [ZDJ]
  have hs (n:ℕ):ContDiff ℝ ∞ (localize (i:M) (A.weight i) (U n)):=
    zdf (i:M) (A.weight_smooth i) (A.weight_support i) (hU n)
  have hb (j:ℕ) (hj:j≤ m) (n:ℕ) (x:JP.Base):
      ‖iteratedFDeriv ℝ j (localize (i:M) (A.weight i) (U n)) x‖ ≤ ρ n:=by
    simpa only [one_pow,one_mul,iteratedFDerivWithin_univ] using
      hbound n i j hj x (mem_univ x)
  intro j hj x _
  simp only [one_pow,one_mul,iteratedFDerivWithin_univ]
  rw [iteratedFDeriv_tsum_apply (N:=(m:ℕ∞))
    (v:=fun _=>ρ) (fun n=>(hs n).of_le (by exact WithTop.coe_le_coe.mpr (le_top:(m:ℕ∞)≤ ⊤)))
    (fun _ _=>hρ) (fun k n y hk=>hb k (by exact_mod_cast hk) n y)
    (by exact_mod_cast hj) x]
  exact tsum_of_norm_bounded hρ.hasSum (fun n=>hb j hj n x)
end SmoothingAtlas
namespace zgB
variable {g:SmoothMetric M} {F:M→ Space} {d:znv g F}
variable (c:zgB d) (hF:ContMDiff pM sM ∞ F)
  {t:ℝ} (ht:0 < t) (htsmall:t≤ 1/32)
lemma ZAW (seed:c.Stage t 0) (n:ℕ):
    d.A.WB 1 2 (c.ρ*zda t n)
      (c.increment hF ht htsmall seed n):=
  (c.zrr hF ht htsmall (c.sequence hF ht htsmall seed n)).small 2
    (by unfold ze4; omega)
lemma zZw (seed:c.Stage t 0):
    d.A.WB 1 2 (2*c.ρ*t)
      (zhj seed.map (c.increment hF ht htsmall seed)-seed.map):=by
  have hsum:=(zwk ht.le htsmall).1.mul_left c.ρ
  have hb:=d.A.ZXi (c.zLD hF ht htsmall seed)
    hsum (c.ZAW hF ht htsmall seed)
  have he:zhj seed.map (c.increment hF ht htsmall seed)-seed.map=
      (fun x=> ∑' n,c.increment hF ht htsmall seed n x):=by
    funext x
    simp only [Pi.sub_apply,zhj,add_sub_cancel_left]
  rw [he]
  intro i
  apply (hb i).mono_const
  rw [tsum_mul_left]
  calc
    c.ρ*(∑' n,zda t n)≤ c.ρ*(2*t):=
      mul_le_mul_of_nonneg_left (zUN ht.le htsmall) c.ρ_pos.le
    _=2*c.ρ*t:=by ring
lemma ZC7 (seed:c.Stage t 0):
    d.A.WB 1 2 (c.ρ/4)
      (zhj seed.map (c.increment hF ht htsmall seed)-F):=by
  have hsum:=(zwk ht.le htsmall).1.mul_left c.ρ
  have hs:=(d.A.zJ4 seed.smooth (c.zLD hF ht htsmall seed)
    hsum (c.zYv hF ht htsmall seed) d.outer_locally_one).1
  have hseed:d.A.WB 1 2 (c.ρ/8) (seed.map-F):=by
    simpa only [zvd,Finset.range_zero,Finset.sum_empty,mul_zero,add_zero] using seed.near
  have hb:=d.A.zhE (seed.smooth.sub hF) (hs.sub seed.smooth)
    zero_le_one hseed (c.zZw hF ht htsmall seed)
  have he:zhj seed.map (c.increment hF ht htsmall seed)-F=
      (seed.map-F)+(zhj seed.map (c.increment hF ht htsmall seed)-seed.map):=by
    abel
  rw [he]
  intro i
  apply (hb i).mono_const
  have hρ:=c.ρ_pos.le
  nlinarith [mul_le_mul_of_nonneg_left htsmall c.ρ_pos.le]
end zgB
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open zbr
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
variable {g:SmoothMetric M} {F:M→ Space} {d:znv g F}
namespace zgB
lemma ZvO (c:zgB d)
    (hF:ContMDiff pM sM ∞ F) {t:ℝ} (ht:0 < t) (htsmall:t≤ 1/32)
    (seed:c.Stage t 0):
    ∃ G:M→ Space,IsSmoothIsometricImmersion M g G∧
      d.A.WB 1 2 (2*c.ρ*t) (G-seed.map)∧
      d.A.WB 1 2 (c.ρ/4) (G-F):=by
  exact ⟨_,c.Zfz hF ht htsmall seed,
    c.zZw hF ht htsmall seed,
    c.ZC7 hF ht htsmall seed⟩
end zgB
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
local instance XoI:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XoG: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
variable {g:SmoothMetric M} {F:M→ Space} {d:znv g F}
namespace zgB
lemma zYP (c:zgB d)
    (hF:ContMDiff pM sM ∞ F)
    {t σ P Q C D e:ℝ} (ht:0 < t) (htsmall:t≤ 1/32) (htε:t < c.ε 0)
    (hσ:0 < σ) (htσ:t≤ σ)
    (hP:0≤ P) (hC:0≤ C) (hD:0≤ D) (he:0≤ e)
    (hmap0:d.A.za1 2 0 1 P F) (hmap:d.A.za1 2 440 σ C F)
    (hmetric0:d.A.TW 1 0 Q g.inner)
    (hmetric:d.A.TW 1 440 D g.inner)
    (herror:d.A.TW t 440 ((t^(10:ℝ))^2*e) (zaA F-g.inner))
    (hMB:P+(t/σ)*C≤ c.budget) (hHB:Q+t*D+e≤ c.budget)
    (hnear:(t^(10:ℝ))^2*P≤ c.ρ/8) (hemetric:e≤ c.a/8):
    ∃ seed:c.Stage t 0,seed.map=Real.sqrt (1-(t^(10:ℝ))^2) • F:=by
  let δ:=t^(10:ℝ)
  let G:=Real.sqrt (1-δ^2) • F
  have ht1:t≤ 1:=by linarith
  have hδ:0 < δ:=Real.rpow_pos_of_pos ht _
  have hδle:δ≤ 1:=Real.rpow_le_one ht.le ht1 (by norm_num)
  have hδsq:δ^2≤ 1:=pow_le_one₀ hδ.le hδle
  have hG:ContMDiff pM sM ∞ G:=zqU hF _
  have hmap0σ:d.A.za1 2 0 σ P F:=by
    intro i j hj x
    have hj2:j - 2=0:=by omega
    simpa only [hj2,pow_zero,one_mul] using hmap0 i j hj x
  have hin:=d.A.zT7 hF (ne_of_gt hδ) hδsq ht.le ht1
    hσ htσ hP hC hD he hmap0σ hmap hmetric0 hmetric herror hMB hHB
  have hdisp:d.A.WB 1 2 (c.ρ/8) (G-F):=by
    have hbase:=d.A.zOP hmap0
    have hh:=d.A.zB4 hF hbase (Real.sqrt (1-δ^2)-1)
    have hid:G-F=(Real.sqrt (1-δ^2)-1) • F:=by
      dsimp [G]
      rw [sub_smul,one_smul]
    rw [hid]
    intro i
    apply (hh i).mono_const
    exact (mul_le_mul_of_nonneg_right (zYG hδsq) hP).trans hnear
  have hdef:=d.A.Za9 hF g.contMDiff
    (ne_of_gt hδ) hδsq he herror
  have hencoded:=d.A.zk1
    ((d.A.zo9 g.contMDiff δ hG).sub_section g.contMDiff)
    ht he (fun i=>(hdef i).zaH (show 0≤ 440 from Nat.zero_le _))
  have hm: ∀ x,‖d.A.zaC (zbZ g.inner δ G) x-
      d.A.zaC g.inner x‖ ≤ c.a/8:=by
    intro x
    have hh:=(hencoded.norm_le (mem_univ x)).trans hemetric
    simpa only [d.A.zq4,Pi.sub_apply] using hh
  refine ⟨⟨0,G,hG,?_,?_,?_,?_⟩,rfl⟩
  · exact htε
  · simpa only [zbr.zda,zi2,ze4,
      Nat.zero_add,Nat.cast_ofNat,show 40*(10+1)=440 from rfl] using hin
  · simpa only [zvd,Finset.range_zero,Finset.sum_empty,mul_zero,add_zero] using hdisp
  · simpa only [zbr.zda,ze4,Nat.zero_add,Nat.cast_ofNat] using hm
lemma ZvN (c:zgB d)
    (hF:ContMDiff pM sM ∞ F) {t P:ℝ}
    (ht:0 < t) (htsmall:t≤ 1/32) (hP:0≤ P)
    (hmap:d.A.za1 2 0 1 P F)
    (seed:c.Stage t 0)
    (hseed:seed.map=Real.sqrt (1-(t^(10:ℝ))^2) • F):
    ∃ G:M→ Space,IsSmoothIsometricImmersion M g G∧
      d.A.WB 1 2 ((t^(10:ℝ))^2*P+2*c.ρ*t) (G-F):=by
  have ht1:t≤ 1:=by linarith
  have hδle:t^(10:ℝ)≤ 1:=Real.rpow_le_one ht.le ht1 (by norm_num)
  have hδsq:(t^(10:ℝ))^2≤ 1:=
    pow_le_one₀ (Real.rpow_nonneg ht.le _) hδle
  have hbase:=d.A.zOP hmap
  have hh:=d.A.zB4 hF hbase (Real.sqrt (1-(t^(10:ℝ))^2)-1)
  have hsf:d.A.WB 1 2 ((t^(10:ℝ))^2*P) (seed.map-F):=by
    have hid:seed.map-F=(Real.sqrt (1-(t^(10:ℝ))^2)-1) • F:=by
      rw [hseed,sub_smul,one_smul]
    rw [hid]
    intro i
    exact (hh i).mono_const
      (mul_le_mul_of_nonneg_right (zYG hδsq) hP)
  obtain ⟨G,hG,hGs,_⟩:=c.ZvO hF ht htsmall seed
  refine ⟨G,hG,?_⟩
  have hb:=d.A.zhE (seed.smooth.sub hF) (hG.1.sub seed.smooth)
    zero_le_one hsf hGs
  have hid:G-F=(seed.map-F)+(G-seed.map):=by abel
  rw [hid]
  exact hb
end zgB
end FS
end SR
end
section
namespace SR
namespace zbr
lemma ZBx {μ N C a:ℝ} (hμ:1 < μ)
    (hN:20*μ < N) (ha:0 < a):
    ∃ η:ℝ,0 < η∧η≤ 1∧ ∀ z:ℝ,0 < z→ z < η→
      C*z^(20*μ-2)≤ z^4/8∧C*z^(N-20*μ) < a:=by
  obtain ⟨η₁,hη₁,hη₁1,h₁⟩:=zdK C (20*μ-6) (1/8)
    (by linarith) (by norm_num)
  obtain ⟨η₂,hη₂,_,h₂⟩:=zdK C (N-20*μ) a
    (by linarith) ha
  refine ⟨min η₁ η₂,lt_min hη₁ hη₂,(min_le_left _ _).trans hη₁1,?_⟩
  intro z hz hzη
  refine ⟨?_,h₂ z hz (hzη.trans_le (min_le_right _ _))⟩
  have hh:=mul_le_mul_of_nonneg_right (h₁ z hz (hzη.trans_le (min_le_left _ _))).le
    (pow_nonneg hz.le 4)
  have he:C*z^(20*μ-2)=(C*z^(20*μ-6))*z^4:=by
    rw [show 20*μ-2=(20*μ-6)+4 by ring,Real.rpow_add hz,Real.rpow_ofNat]
    ring
  rw [he]
  linarith
lemma ZBw {μ N C D e:ℝ} (hμ:1 < μ)
    (hN:20*μ < N) (hC:0≤ C) (hD:0≤ D) (he:0 < e):
    ∃ η:ℝ,0 < η∧η≤ 1/32∧ ∀ z:ℝ,0 < z→ z < η→
      z^μ≤ z∧z^μ≤ 1/32∧
      C/z^2+(z^μ/z)*(C/z^2)≤ 1/z^4∧
      D+z^μ*D+e≤ 1/z^4∧
      z^(20*μ)*(C/z^2)≤ z^4/8∧
      C*z^N≤ z^(20*μ)*e:=by
  obtain ⟨η₀,hη₀,_,hp⟩:=ZBx (C:=C) hμ hN he
  obtain ⟨η₁,hη₁,_,h₁⟩:=zdK (2*C) 2 1 (by norm_num) zero_lt_one
  obtain ⟨η₂,hη₂,_,h₂⟩:=zdK (2*D+e) 4 1 (by norm_num) zero_lt_one
  let η:=min (1/32) (min η₀ (min η₁ η₂))
  refine ⟨η,lt_min (by norm_num) (lt_min hη₀ (lt_min hη₁ hη₂)),min_le_left _ _,?_⟩
  intro z hz hzη
  have hz32:z≤ 1/32:=hzη.le.trans (min_le_left _ _)
  have hz1:z≤ 1:=by linarith
  have hη:=hzη.trans_le (min_le_right _ _)
  have hz₀:z < η₀:=hη.trans_le (min_le_left _ _)
  have hη':=hη.trans_le (min_le_right _ _)
  have hz₁:z < η₁:=hη'.trans_le (min_le_left _ _)
  have hz₂:z < η₂:=hη'.trans_le (min_le_right _ _)
  have ht:z^μ≤ z:=by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hz hz1 hμ.le
  have hratio:z^μ/z≤ 1:=(div_le_one hz).mpr ht
  have hsmall₁:(2*C)*z^2≤ 1:=by
    simpa only [Real.rpow_ofNat] using (h₁ z hz hz₁).le
  have hsmall₂:(2*D+e)*z^4≤ 1:=by
    simpa only [Real.rpow_ofNat] using (h₂ z hz hz₂).le
  have hbudget:2*C/z^2≤ 1/z^4:=by
    apply (div_le_div_iff₀ (pow_pos hz 2) (pow_pos hz 4)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hsmall₁) (sq_nonneg z)]
  have hmetric:2*D+e≤ 1/z^4:=(le_div_iff₀ (pow_pos hz 4)).mpr hsmall₂
  obtain ⟨hdisp,herr⟩:=hp z hz hz₀
  have hpower:z^(20*μ)*(C/z^2)=C*z^(20*μ-2):=by
    rw [Real.rpow_sub hz,Real.rpow_ofNat]
    ring
  have herror:C*z^N=(C*z^(N-20*μ))*z^(20*μ):=by
    rw [mul_assoc,← Real.rpow_add hz]
    congr 2
    ring
  refine ⟨ht,ht.trans hz32,?_,?_,?_,?_⟩
  · calc
      C/z^2+(z^μ/z)*(C/z^2)≤ C/z^2+1*(C/z^2):=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hratio (div_nonneg hC (sq_nonneg z)))
      _=2*C/z^2:=by ring
      _≤ 1/z^4:=hbudget
  · exact (by nlinarith [mul_le_mul_of_nonneg_right (ht.trans hz1) hD]:
      D+z^μ*D+e≤ 2*D+e).trans hmetric
  · rwa [hpower]
  · rw [herror]
    exact (mul_le_mul_of_nonneg_right herr.le (Real.rpow_nonneg hz.le _)).trans_eq (mul_comm _ _)
end zbr
end SR
end
section
namespace SR
namespace zbr
open RM
lemma ZKr (E:ℝ→ ℝ) (hE:zar E):
    ∃ ν:ℝ,1 < ν∧ ∃ N:ℕ,∀ B D e r K:ℝ,
      0≤ B→ 0≤ D→ 0 < e→ 1≤ r→ 0 < K→
      ∃ η:ℝ,0 < η∧η≤ 1∧ ∀ z:ℝ,0 < z→ z < η→
        z^ν≤ z∧z^ν≤ 1/32∧
        (∀ ε:ℝ,0 < ε→ ε⁻¹≤ E ((z^2)⁻¹)→ z^ν < ε)∧
        B/z^2+(z^ν/z)*(B/z^2)≤ 1/z^4∧
        D+z^ν*D+e≤ 1/z^4∧
        ((z^ν)^(10:ℝ))^2*(B/z^2)≤ (z^8/r)/8∧
        B*z^(N+1)≤ ((z^ν)^(10:ℝ))^2*e∧
        ((z^ν)^(10:ℝ))^2*(B/z^2)+2*(z^8/r)*z^ν≤ z^8/K:=by
  obtain ⟨d,hd⟩:=hE.ZkK 2
  obtain ⟨C,hC,hbound⟩:=hd 1 le_rfl
  let ν:ℝ:=(d:ℝ)+2
  have hν:1 < ν:=by dsimp [ν]; linarith [show (0:ℝ)≤ (d:ℝ) from Nat.cast_nonneg d]
  obtain ⟨N,hN⟩:=exists_nat_gt (20*ν)
  have hN':20*ν < (N:ℝ)+1:=by linarith
  refine ⟨ν,hν,N,?_⟩
  intro B D e r K hB hD he hr hK
  have hrp:0 < r:=zero_lt_one.trans_le hr
  obtain ⟨ηb,hηb,hηb32,hbudget⟩:=ZBw hν hN' hB hD he
  obtain ⟨ηe,hηe,_,heps⟩:=zdK C (ν-d) 1 (by dsimp [ν]; linarith) zero_lt_one
  let a:=min (1/(8*r)) (1/(2*K))
  have ha:0 < a:=lt_min (by positivity) (by positivity)
  obtain ⟨ηp,hηp,_,hnear⟩:=zdK B (20*ν-10) a (by linarith) ha
  obtain ⟨ηt,hηt,_,htail⟩:=zdK (2/r) ν (1/(2*K)) (by linarith) (by positivity)
  let η:=min ηb (min ηe (min ηp ηt))
  refine ⟨η,lt_min hηb (lt_min hηe (lt_min hηp hηt)),
    (min_le_left _ _).trans (hηb32.trans (by norm_num)),?_⟩
  intro z hz hzη
  have hzb:z < ηb:=hzη.trans_le (min_le_left _ _)
  have hze:z < ηe:=hzη.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hzp:z < ηp:=hzη.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hzt:z < ηt:=hzη.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hz1:z≤ 1:=hzη.le.trans ((min_le_left _ _).trans (hηb32.trans (by norm_num)))
  obtain ⟨htz,ht32,hMB,hHB,_,herr⟩:=hbudget z hz hzb
  have hδ:((z^ν)^(10:ℝ))^2=z^(20*ν):=by
    rw [← Real.rpow_natCast,← Real.rpow_mul (Real.rpow_nonneg hz.le _),← Real.rpow_mul hz.le]
    congr 1
    norm_num
    ring
  have hdisp:z^(20*ν)*(B/z^2)=(B*z^(20*ν-10))*z^8:=by
    rw [Real.rpow_sub hz,Real.rpow_ofNat]
    have hp:z^10=z^2*z^8:=by ring
    rw [hp]
    field_simp
  have hsmall:=mul_le_mul_of_nonneg_right (hnear z hz hzp).le (pow_nonneg hz.le 8)
  have hsmallr:z^(20*ν)*(B/z^2)≤ (z^8/r)/8:=by
    rw [hdisp]
    calc
      _≤ a*z^8:=hsmall
      _≤ (1/(8*r))*z^8:=mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg hz.le _)
      _=(z^8/r)/8:=by ring
  have hsmallK:z^(20*ν)*(B/z^2)≤ z^8/(2*K):=by
    rw [hdisp]
    exact hsmall.trans (by
      calc
        a*z^8≤ (1/(2*K))*z^8:=mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg hz.le _)
        _=z^8/(2*K):=by ring)
  have htailK:2*(z^8/r)*z^ν≤ z^8/(2*K):=by
    have hh:=mul_le_mul_of_nonneg_right (htail z hz hzt).le (pow_nonneg hz.le 8)
    calc 2 * (z ^ 8 / r) * z ^ ν=2 / r * z ^ ν * z ^ 8:=by ring
      _≤ 1 / (2 * K) * z ^ 8:=hh
      _=z ^ 8 / (2 * K):=by ring
  refine ⟨htz,ht32,?_,hMB,hHB,?_,?_,?_⟩
  · intro ε hε hεb
    have hEbound:E ((z^2)⁻¹)≤ C/z^d:=by
      simpa only [one_div] using (hbound z hz hz1).2
    have heq:z^ν*(C/z^d)=C*z^(ν-d):=by
      rw [Real.rpow_sub hz,Real.rpow_natCast]
      ring
    have hh:z^ν*ε⁻¹ < 1:=(mul_le_mul_of_nonneg_left (hεb.trans hEbound)
      (Real.rpow_nonneg hz.le _)).trans_lt (by rw [heq]; exact heps z hz hze)
    exact (div_lt_one hε).mp (by simpa only [div_eq_mul_inv] using hh)
  · rwa [hδ]
  · rw [hδ]
    have hexp:(N:ℝ)+1=((N+1:ℕ):ℝ):=by norm_num
    simpa only [hexp,Real.rpow_natCast] using herr
  · rw [hδ]
    calc
      _≤ z^8/(2*K)+z^8/(2*K):=add_le_add hsmallK htailK
      _=z^8/K:=by ring
end zbr
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace WE
variable {E V:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma WB.ZSE {f:E→ V} {z B C:ℝ} {m:ℕ}
    (hb:SR.WE.WB univ z m C f) (hzero:SR.WE.WB univ 1 0 B f)
    (hz:0 < z) (hz1:z≤ 1) (hC:0≤ C) (hsmall:C*z≤ 1):
    SR.WE.WB univ (z^2) m (B+1) f:=by
  have hB:0≤ B:=(norm_nonneg (f 0)).trans (hzero.norm_le (mem_univ 0))
  intro j hj x hx
  by_cases hj0:j=0
  · subst j
    simpa only [pow_zero,one_mul,norm_iteratedFDerivWithin_zero] using
      (hzero.norm_le hx).trans (le_add_of_nonneg_right zero_le_one)
  · have hj1:1≤ j:=by omega
    have hp:z^j≤ z:=by
      simpa only [pow_one] using pow_le_pow_of_le_one hz.le hz1 hj1
    calc
      (z^2)^j*‖iteratedFDerivWithin ℝ j f univ x‖ =
          z^j*(z^j*‖iteratedFDerivWithin ℝ j f univ x‖):=by rw [pow_two,mul_pow]; ring
      _≤ z^j*C:=mul_le_mul_of_nonneg_left (hb j hj x hx) (pow_nonneg hz.le _)
      _≤ z*C:=mul_le_mul_of_nonneg_right hp hC
      _≤ 1:=by simpa only [mul_comm] using hsmall
      _≤ B+1:=by linarith
end WE
end SR
namespace SR
namespace FS
open WE
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZWk (V₀:ℝ) (hV₀:0≤ V₀):
    ∃ B:ℝ,1≤ B∧ ∀ C:ℝ,0≤ C→ ∃ η:ℝ,0 < η∧η≤ 1∧
    ∀ z:ℝ,0 < z→ z < η→ ∀ F:M→ Space,
      ContMDiff pM sM ∞ F→ A.WB 1 0 V₀ F→
      A.WB z 3 C F→ ∀ i,
      WE.WB univ (z^2) 3 B
        (sC ∘ A.zab i F):=by
  classical
  choose D₀ hD₀ hd₀ using fun i=>A.ziW (V:=Space) i 0
  choose D₃ hD₃ hd₃ using fun i=>A.ziW (V:=Space) i 3
  let L:=‖sC.toContinuousLinearMap‖
  let B:=1+∑ i:A.centers,L*D₀ i*V₀
  let K:=1+∑ i:A.centers,L*D₃ i
  have hL:0≤ L:=norm_nonneg _
  have hsum₀:0≤ ∑ i:A.centers,L*D₀ i*V₀:=
    Finset.sum_nonneg (fun i _=>mul_nonneg (mul_nonneg hL (hD₀ i)) hV₀)
  have hsum₃:0≤ ∑ i:A.centers,L*D₃ i:=
    Finset.sum_nonneg (fun i _=>mul_nonneg hL (hD₃ i))
  refine ⟨B,by change 1≤ 1+∑ i:A.centers,L*D₀ i*V₀; linarith,?_⟩
  intro C hC
  obtain ⟨η,hη,hη1,hh⟩:=zbr.zdK (K*C) 1 1
    zero_lt_one zero_lt_one
  refine ⟨η,hη,hη1,?_⟩
  intro z hz hzη F hF hzero hb i
  have hz1:=hzη.le.trans hη1
  have hread0:=(hd₀ i F 1 V₀ zero_lt_one le_rfl hV₀ hF hzero).linear
    uniqueDiffOn_univ zero_le_one (A.zbl i hF).contDiffOn
    sC.toContinuousLinearMap
  have hread3:=(hd₃ i F z C hz hz1 hC hF hb).linear
    uniqueDiffOn_univ hz.le (A.zbl i hF).contDiffOn
    sC.toContinuousLinearMap
  have hiK:L*D₃ i≤ K:=by
    have hi:=Finset.single_le_sum (s:=Finset.univ)
      (fun j _=>mul_nonneg hL (hD₃ j)) (Finset.mem_univ i)
    change L*D₃ i≤ 1+∑ j:A.centers,L*D₃ j
    linarith
  have hsmall:(L*(D₃ i*C))*z≤ 1:=by
    have hh':(K*C)*z≤ 1:=by simpa only [Real.rpow_one] using (hh z hz hzη).le
    exact (mul_le_mul_of_nonneg_right
      (by nlinarith [mul_le_mul_of_nonneg_right hiK hC]:L*(D₃ i*C)≤ K*C) hz.le).trans hh'
  apply (hread3.ZSE hread0 hz hz1 (mul_nonneg hL (mul_nonneg (hD₃ i) hC)) hsmall).mono_const
  have hi:=Finset.single_le_sum (s:=Finset.univ)
    (fun j _=>mul_nonneg (mul_nonneg hL (hD₀ j)) hV₀) (Finset.mem_univ i)
  change L*(D₀ i*V₀)+1≤ 1+∑ j:A.centers,L*D₀ j*V₀
  nlinarith
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open RM JP JP.Perturbation
local instance XhS:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XhQ: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zKP (g:SmoothMetric M)
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    (R c b V₀:ℝ) (hc:0 < c) (hb:0 < b) (hV₀:0≤ V₀)
    (property:ℝ→ (M→ Space)→ Prop)
    (hfamily:A.ztn g R c b V₀ property):
    ∃ B:ℝ,1≤ B∧ ∀ ζ:ℝ,0 < ζ→ ∀ K:ℝ,0 < K→
    ∃ z:ℝ,0 < z∧z < ζ∧z≤ 1∧ ∃ F G:M→ Space,
      ContMDiff pM sM ∞ F∧property z F∧IsSmoothIsometricImmersion M g G∧
      A.WB 1 2 (z^8/K) (G-F)∧
      (∀ i,WE.WB univ (z^2) 3 B
        (sC ∘ A.zab i F))∧
      ∀ i x,x∈ (zad (A.zan i):Set SM.Base)→
        ‖zaX (sC ∘ A.zab i F) x‖ ≤ R∧
        c≤ NF.gramDet
          (zaX (sC ∘ A.zab i F) x).1
          (zaX (sC ∘ A.zab i F) x).2∧
        b≤ ‖zak (sC ∘ A.zab i F) x‖ :=by
  obtain ⟨B,hB,hreads⟩:=A.ZWk V₀ hV₀
  refine ⟨B,hB,?_⟩
  intro ζ hζ
  obtain ⟨z₀,a,D,hz₀,hz₀1,ha,hD,hprep⟩:=
    A.Zkr g houter R c B b hc (zero_le_one.trans hB) hb
  let P:ℝ→ ℝ:=fun x=>x^2
  have hP:zar P:=zga.pow 2
  obtain ⟨Budget,EpsInv,hBudget,hEpsInv,hdata⟩:=hprep P P hP hP
  obtain ⟨ν,hν,N,hinit⟩:=zbr.ZKr EpsInv hEpsInv
  obtain ⟨ηf,C,Cv,hηf,hC,hCv,hf⟩:=hfamily N
  obtain ⟨Dg,hDg,hg⟩:=A.zlW A.zap A.zb1 440 g.contMDiff
  let H:=max C Cv
  have hH:0≤ H:=hC.trans (le_max_left _ _)
  have hCH:C≤ H:=le_max_left _ _
  have hCvH:Cv≤ H:=le_max_right _ _
  obtain ⟨ηr,hηr,hηr1,hr⟩:=hreads Cv hCv
  obtain ⟨ηb,hηb,_,hbase⟩:=zbr.zdK Cv 2 1 (by norm_num) zero_lt_one
  intro K hK
  obtain ⟨ηi,hηi,hηi1,hi⟩:=hinit H Dg (a/16) D K hH hDg (by positivity) hD hK
  let η:=min z₀ (min ηf (min ηr (min ηb (min ηi ζ))))
  have hη:0 < η:=lt_min hz₀ (lt_min hηf (lt_min hηr (lt_min hηb (lt_min hηi hζ))))
  let z:=η/2
  have hz:0 < z:=half_pos hη
  have hzη:z < η:=half_lt_self hη
  have hzz₀:z < z₀:=hzη.trans_le (min_le_left _ _)
  have hzf:z < ηf:=hzη.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hzr:z < ηr:=hzη.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hzb:z < ηb:=hzη.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hziζ:z < min ηi ζ:=hzη.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hzi:=hziζ.trans_le (min_le_left _ _)
  have hzζ:=hziζ.trans_le (min_le_right _ _)
  have hz1:z≤ 1:=hzz₀.le.trans hz₀1
  have hzsq:z^2≤ z:=by simpa only [pow_one] using pow_le_pow_of_le_one hz.le hz1 (by norm_num:1≤ 2)
  obtain ⟨F,hF,hproperty,hFzero,hFwb,hFshift,herr,hgeom⟩:=hf z hz hzf
  have hFread:=hr z hz hzr F hF hFzero (fun i=>(hFwb i).zaH (by omega))
  have hsmall:Cv*z^2≤ 1:=by
    simpa only [Real.rpow_ofNat] using (hbase z hz hzb).le
  have hFbase:A.za1 2 0 1 (P ((z^2)⁻¹)) F:=by
    intro i j hj x
    have hj0:j-2=0:=by omega
    have hh:=hFshift i j (by omega) x
    simp only [hj0,pow_zero,one_mul] at hh ⊢
    apply hh.trans
    change Cv/z^2≤ ((z^2)⁻¹)^2
    apply (div_le_iff₀ (pow_pos hz 2)).mpr
    have heq:((z^2)⁻¹)^2*z^2=1/z^2:=by field_simp
    rw [heq]
    exact (le_div_iff₀ (pow_pos hz 2)).mpr hsmall
  obtain ⟨p,hpa,hprho,hpbudget,hpWish,hpε⟩:=hdata (z^2) (pow_pos hz 2)
    (hzsq.trans hzz₀.le)
    F hF hFread hgeom hFbase
  have hρ:p.ρ=z^8/D:=by rw [hprho]; congr 1; ring
  have hbudget:1/z^4≤ p.budget:=by
    have hPval:P ((z^2)⁻¹)=1/z^4:=by dsimp [P]; field_simp
    rw [hPval] at hpWish
    linarith [p.budget_pos]
  obtain ⟨htz,ht32,htε,hMB,hHB,hnear,herror,hcontrol⟩:=hi z hz hzi
  have ht:0 < z^ν:=Real.rpow_pos_of_pos hz _
  have ht1:z^ν≤ 1:=by linarith
  have hmap:A.za1 2 440 z (H/z^2) F:=by
    intro i j hj x
    exact (hFshift i j hj x).trans (div_le_div_of_nonneg_right hCvH (sq_nonneg z))
  have hmap0:A.za1 2 0 1 (H/z^2) F:=by
    intro i j hj x
    have hj0:j-2=0:=by omega
    simpa only [hj0,pow_zero,one_mul] using hmap i j (by omega) x
  have hmetric0:A.TW 1 0 Dg g.inner:=fun i=>(hg i).zaH (by omega)
  have herror':A.TW (z^ν) 440 (((z^ν)^(10:ℝ))^2*(a/16))
      (zaA F-g.inner):=by
    intro i
    apply ((herr i).zdg ht.le ht1).mono_const
    exact (mul_le_mul_of_nonneg_right hCH (pow_nonneg hz.le _)).trans herror
  obtain ⟨seed,hseed⟩:=p.zYP hF ht ht32
    (htε _ (p.ε_pos 0) hpε) hz htz (by positivity) (by positivity) hDg (by positivity)
    hmap0 hmap hmetric0 hg herror' (hMB.trans hbudget) (hHB.trans hbudget)
    (by rwa [hρ]) (by rw [hpa]; linarith)
  obtain ⟨G,hG,hclose⟩:=p.ZvN hF ht ht32
    (by positivity) hmap0 seed hseed
  rw [hρ] at hclose
  exact ⟨z,hz,hzζ,hz1,F,G,hF,hproperty,hG,(fun i=>(hclose i).mono_const hcontrol),hFread,hgeom⟩
end SmoothingAtlas
end FS
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace RM
open SM WE zai
lemma Zh7 (R c A b:ℝ) (hc:0 < c) (hA:0≤ A) (hb:0 < b):
    ∃ η:ℝ,0 < η∧η≤ 1∧ ∀ s:ℝ,0 < s→ s≤ η→
    ∀ F G:RField 4,ContDiff ℝ ∞ F→ SR.WE.WB univ s 3 A F→ ∀ x:Base,
      ‖zaX F x‖ ≤ R→
      c≤ NF.gramDet (zaX F x).1 (zaX F x).2→
      b≤ ‖zak F x‖ →
      ‖zaX F x-zaX G x‖ ≤ s^4→
      ‖zd0 F x-zd0 G x‖ ≤ s^4→
      Function.Injective (fderiv ℝ G x)∧b/2≤ ‖zak G x‖ :=by
  obtain ⟨ηn,C,hηn,hC,hn⟩:=Zfq R c A hc hA
  obtain ⟨ηg,hηg,_,hg⟩:=zHy R c hc
  let η:=min 1 (min ηn (min ηg (b/(2*(C+1)))))
  have hη:0 < η:=lt_min zero_lt_one (lt_min hηn (lt_min hηg (by positivity)))
  refine ⟨η,hη,min_le_left _ _,?_⟩
  intro s hs hsη F G hF hFb x hR hcF hbF hdiff hsecond
  have hs1:s≤ 1:=hsη.trans (min_le_left _ _)
  have hs4:s^4≤ s:=by simpa only [pow_one] using pow_le_pow_of_le_one hs.le hs1 (by norm_num:1≤ 4)
  have hs2:s^2≤ s:=by simpa only [pow_one] using pow_le_pow_of_le_one hs.le hs1 (by norm_num:1≤ 2)
  have hsn:s^4≤ ηn:=hs4.trans (hsη.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hsg:s^4≤ ηg:=hs4.trans (hsη.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hsb:s≤ b/(2*(C+1)):=hsη.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hsmall:C*s^2≤ b/2:=by
    have hh:=(le_div_iff₀ (by positivity:0 < 2*(C+1))).mp hsb
    nlinarith [mul_le_mul_of_nonneg_left hs2 hC]
  have hnormjet:=(zDw isOpen_univ (convex_univ:Convex ℝ (univ:Set Base))
    hF.contDiffOn hs hA hFb (mem_univ x) (mem_univ x)).2.1
  have hbound:=hn s hs hs1 hsn F G x hR hcF hdiff hnormjet hsecond
  have hgram:=(hg _ _ hR hcF (hdiff.trans hsg)).2
  refine ⟨zmP _ ((half_pos hc).trans_le hgram).ne',?_⟩
  have hh:=norm_sub_norm_le (zak F x) (zak G x)
  linarith [hbound.trans hsmall]
end RM
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open RM JP JP.Perturbation
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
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
end FS
end SR
end
end OAI

section
namespace OAI.SR.FS.SmoothingAtlas
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
open RM JP JP.Perturbation
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
local instance {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance {M : Type} [TopologicalSpace M] [ChartedSpace Plane M] (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance {M : Type} [TopologicalSpace M] [ChartedSpace Plane M] (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
include _hfact0 _hfact1 _hfact2 in
lemma prove_R3Prop_ExactMetric : R3Prop_ExactMetric := by
  intro M _ _ _ _ A _ B₀ g houter R c b V₀ hc hb hV₀ property hfamily ζ hζ
  exact ZvP A B₀ g houter R c b V₀ hc hb hV₀ property hfamily ζ hζ
end OAI.SR.FS.SmoothingAtlas
end

end R3WithFacts
end

theorem OMA.solution : OMA.R_mo_78026_R3_H3_R1_H3_R1_H2_R1.H2 :=
  fun h12 hgff =>
    @OAI.SR.FS.SmoothingAtlas.prove_R3Prop_ExactMetric ⟨hgff⟩ ⟨h12.1⟩ ⟨h12.2⟩
