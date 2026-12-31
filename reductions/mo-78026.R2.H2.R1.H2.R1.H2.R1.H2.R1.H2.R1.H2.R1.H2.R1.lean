import OMAReductions.R_mo_78026_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/- Apache-2.0. Adapted from mo-78026.R1 (laurilehtinen), openai/math and sphere-eversion.
See mo-78026.R2 for the revisions and changes. -/

noncomputable section
namespace OAI
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae
local instance XHj:NormedAddCommGroup TF:=inferInstance
local instance XHk:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XHh: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XHi: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XHl (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XHm (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZVS
    {n:A.centers→ ℕ}
    (P:(i:A.centers)→ Fin 3→ Fin (n i)→ JP.Expression):
    ∃ Dv Dt:ℕ→ ℝ,(∀ m,0≤ Dv m)∧(∀ m,0≤ Dt m)∧
      ∀ {ι:Type*} [Fintype ι] [DecidableEq ι],
      ∀ (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
        (φ:ι→ M→ ℝ) (Z:ι→ M→ Fin 4→ ℂ)
        (hφ: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (φ a))
        (hZ: ∀ a,ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z a))
        (S:ι→ Set M) (hS: ∀ a,IsClosed (S a)) (hSZ: ∀ a,tsupport (Z a) ⊆ S a)
        {τ:ℝ} {s:ℝ≥0}
        (c: ∀ k l,zau (P k) 0 (A.zaj k F)
          (A.za3 k hF) (A.zc8 φ k l)
          (A.zcT S hS k l) τ s),
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ ∀ q:ℕ,
      ∃ W:M→ RM.RVec 4,ContMDiff pM 𝓘(ℝ,RM.RVec 4) ∞ W∧
        (∀ m,A.WB τ m
          (Dv m * ∑ k:A.centers,∑ l,(c k l).size (A.zo0 τ φ Z hφ hZ S hS hSZ k l) q m) W)∧
        (∀ m,A.TW τ m
          (Dt m * ∑ k:A.centers,∑ l,(c k l).residual (A.zo0 τ φ Z hφ hZ S hS hSZ k l) q m)
          (zbN F (sC.symm ∘ W) +
            A.zba (fun k x=>(A.zaY k x)^2 •
              RM.zgO τ (fun a=>A.zab k (φ a))
                (fun a=>A.zab k (Z a)) x))):=by
  classical
  obtain ⟨Dv,Dt,hDv,hDt,h⟩:=A.ZVQ P
  refine ⟨Dv,Dt,hDv,hDt,?_⟩
  intro ι inst dec F hF φ Z hφ hZ S hS hSZ τ s c hτ hs hτs hs1 q
  obtain ⟨W,hW,hsize,hres⟩:=h (ι:=fun _=>RM.zb4 ι) F hF (A.zc8 φ)
    (A.zcT S hS) c hτ hs hτs hs1
    (fun k l=>Set.image_mono (A.zph S hS k l))
    (A.zo0 τ φ Z hφ hZ S hS hSZ) q
  refine ⟨W,hW,hsize,?_⟩
  intro m
  rw [A.zEp τ φ Z hφ hZ]
  exact hres m
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae
local instance Xct:NormedAddCommGroup TF:=inferInstance
local instance Xcu:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xcr: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xcs: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xcv (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xcw (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma zNX {ι:Type*} [Fintype ι] [DecidableEq ι]
    {n:ℕ} (hn:Fintype.card ι≤ n) {B:ℝ} (hB:0≤ B)
    (f:A.centers→ RM.zb4 ι→ ℝ) (hf: ∀ k l,f k l≤ B):
    (∑ k:A.centers,∑ l,f k l)≤
      (Fintype.card A.centers:ℝ)*((n:ℝ)+2*(n:ℝ)^2)*B:=by
  have hc:Fintype.card (RM.zb4 ι)≤ n+2*n^2:=by
    apply (RM.Zme ι).trans
    gcongr
  have hcr:(Fintype.card (RM.zb4 ι):ℝ)≤ (n:ℝ)+2*(n:ℝ)^2:=by
    exact_mod_cast hc
  calc
    (∑ k:A.centers,∑ l,f k l)≤ ∑ _k:A.centers,∑ _l:RM.zb4 ι,B:=
      Finset.sum_le_sum (fun k _=>Finset.sum_le_sum (fun l _=>hf k l))
    _=(Fintype.card A.centers:ℝ)*(Fintype.card (RM.zb4 ι):ℝ)*B:=by simp; ring
    _≤ _:=by gcongr
lemma Xcx:
    ∃ Dv Dt:ℕ→ ℝ,(∀ m,0≤ Dv m)∧(∀ m,0≤ Dt m)∧
      ∀ {ι:Type*} [Fintype ι] [DecidableEq ι],∀ n:ℕ,Fintype.card ι≤ n→
      ∀ (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
        (φ:ι→ M→ ℝ) (Z:ι→ M→ Fin 4→ ℂ)
        (hφ: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (φ a))
        (hZ: ∀ a,ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z a))
        (S:ι→ Set M) (hS: ∀ a,IsClosed (S a)) (hSZ: ∀ a,tsupport (Z a) ⊆ S a)
        {τ:ℝ} {s:ℝ≥0}
        (c: ∀ k l,zau za8 0 (A.zaj k F)
          (A.za3 k hF) (A.zc8 φ k l)
          (A.zcT S hS k l) τ s),
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ ∀ δ:ℝ,∀ q:ℕ,
      ∀ Sv St N:ℕ→ ℝ,(∀ m,0≤ Sv m)→ (∀ m,0≤ St m)→ (∀ m,0≤ N m)→
      (∀ k l m,(c k l).zfO q m≤ Sv m)→
      (∀ k l m,(c k l).zjE q m≤ St m)→
      (∀ k l m,(c k l).norm (A.zo0 τ φ Z hφ hZ S hS hSZ k l) m
        ≤ δ^2*N m)→
      ∃ W:M→ RM.RVec 4,ContMDiff pM 𝓘(ℝ,RM.RVec 4) ∞ W∧
        (∀ m,A.WB τ m
          (δ^2*(Dv m*(Fintype.card A.centers:ℝ)*((n:ℝ)+2*(n:ℝ)^2)*Sv m*N (m+q+1))) W)∧
        (∀ m,A.TW τ m
          (δ^2*(τ/s)^(q+1)*(Dt m*(Fintype.card A.centers:ℝ)*((n:ℝ)+2*(n:ℝ)^2)*St m*N (m+q+1)))
          (zbN F (sC.symm ∘ W) +
            A.zba (fun k x=>(A.zaY k x)^2 •
              RM.zgO τ (fun a=>A.zab k (φ a))
                (fun a=>A.zab k (Z a)) x))):=by
  classical
  obtain ⟨Dv,Dt,hDv,hDt,h⟩:=A.ZVS (fun _=>za8)
  refine ⟨Dv,Dt,hDv,hDt,?_⟩
  intro ι inst dec n hn F hF φ Z hφ hZ S hS hSZ τ s c hτ hs hτs hs1 δ q Sv St N hSv hSt hN hcv hct hcn
  obtain ⟨W,hW,hsize,hres⟩:=h F hF φ Z hφ hZ S hS hSZ c hτ hs hτs hs1 q
  have horder (m:ℕ):zau.za0 (P:=za8) q m=m+q+1:=by
    simp only [zau.za0,zk2]
    omega
  have hsz (m:ℕ):=A.zNX hn
    (mul_nonneg (sq_nonneg δ) (mul_nonneg (hSv m) (hN (m+q+1))))
    (fun k l=>(c k l).size (A.zo0 τ φ Z hφ hZ S hS hSZ k l) q m)
    (fun k l=>((c k l).ZRe (sq_nonneg δ) _ q m (hcn k l _)).trans (by
      rw [horder]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hcv k l m) (hN _)) (sq_nonneg δ)))
  have hr (m:ℕ):=A.zNX hn
    (mul_nonneg (mul_nonneg (sq_nonneg δ) (pow_nonneg (div_nonneg hτ.le hs.le) _))
      (mul_nonneg (hSt m) (hN (m+q+1))))
    (fun k l=>(c k l).residual (A.zo0 τ φ Z hφ hZ S hS hSZ k l) q m)
    (fun k l=>((c k l).ZO7
      (by simpa only [zero_div,add_zero] using div_nonneg hτ.le hs.le) _ q m (hcn k l _)).trans (by
      simp only [zero_div,add_zero,horder]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hct k l m) (hN _))
        (mul_nonneg (sq_nonneg δ) (pow_nonneg (div_nonneg hτ.le hs.le) _))))
  refine ⟨W,hW,?_,?_⟩
  · intro m k
    apply (hsize m k).mono_const
    apply (mul_le_mul_of_nonneg_left (hsz m) (hDv m)).trans
    apply le_of_eq
    ring
  · intro m k
    apply (hres m k).mono_const
    apply (mul_le_mul_of_nonneg_left (hr m) (hDt m)).trans
    apply le_of_eq
    ring
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae
local instance XcG:NormedAddCommGroup TF:=inferInstance
local instance XcH:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XcE: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XcF: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XcI (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XcJ (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zmf
    (V:Finset SM.Base) {ε b D:ℝ}
    (hε:0 < ε) (hb:0 < b) (hD:1≤ D) (hDB:(ε*b)⁻¹≤ D)
    (B α β:ℕ→ ℝ→ ℝ)
    (hB: ∀ m,RM.zar (B m))
    (hB1: ∀ m x,1≤ x→ 1≤ B m x)
    (hα: ∀ m,RM.zar (α m))
    (hβ: ∀ m,RM.zar (β m)) (q:ℕ):
    ∃ (d:ℕ→ ℕ) (E:ℕ→ ℝ),(∀ m,1≤ E m)∧
      ∀ {ι:Type*} [Fintype ι] [DecidableEq ι],∀ n:ℕ,Fintype.card ι≤ n→
      ∀ x:ℝ,1≤ x→
      ∀ (F:M→ Space) (_hF:ContMDiff pM sM ∞ F)
        (φ:ι→ M→ ℝ) (Z:ι→ M→ Fin 4→ ℂ)
        (_hφ: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (φ a))
        (_hZ: ∀ a,ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z a))
        (S:ι→ Set M) (hS: ∀ a,IsClosed (S a)),
      (∀ a,φ a∈ A.zn8 V)→ (∀ a,tsupport (Z a) ⊆ S a)→
      (∀ k l y,y∈ (zad (A.zcT S hS k l):Set SM.Base)→
        Function.Injective (fderiv ℝ (sC ∘ A.zab k F) y))→
      (∀ k l y,y∈ (zad (A.zcT S hS k l):Set SM.Base)→
        b≤ ‖RM.zak (sC ∘ A.zab k F) y‖)→
      (∀ k l y,y∈ (zad (A.zcT S hS k l):Set SM.Base)→
        ε*‖RM.zak (sC ∘ A.zab k F) y‖ ≤
          ‖zai.zaF
            (RM.zak (sC ∘ A.zab k F) y)
            (-(zaz (zaB (A.zc8 φ k l)) y).2,
              (zaz (zaB (A.zc8 φ k l)) y).1)‖)→
      (∀ k l y,y∈ (zad (A.zcT S hS k l):Set SM.Base)→
        ‖(NF.gramDet
          (SM.zaa SM.dx (sC ∘ A.zab k F) y)
          (SM.zaa SM.dy (sC ∘ A.zab k F) y))⁻¹‖ ≤ D)→
      ∀ (τ δ:ℝ) (s:ℝ≥0),0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ 0≤ δ→
      (∀ k m j,j≤ m+3→ WE.WB univ 1 j
        (B m x/(s:ℝ)^(j-2)) (sC ∘ A.zab k F))→
      (∀ k a m,WE.WB univ s (m+1)
        (α m x*(δ*τ)) (A.zab k (Z a)))→
      (∀ k a m v,‖v‖ ≤ 1→ WE.WB univ s m
        (β m x) (SM.zaa v (A.zab k (φ a))))→
      ∃ W:M→ RM.RVec 4,ContMDiff pM 𝓘(ℝ,RM.RVec 4) ∞ W∧
        (∀ m,A.WB τ m (δ^2*((n:ℝ)+2*(n:ℝ)^2)*(E m*x^(d m))) W)∧
        (∀ m,A.TW τ m
          ((τ/s)^(q+1)*(δ^2*((n:ℝ)+2*(n:ℝ)^2)*(E m*x^(d m))))
          (zbN F (sC.symm ∘ W) +
            A.zba (fun k y=>(A.zaY k y)^2 •
              RM.zgO τ (fun a=>A.zab k (φ a))
                (fun a=>A.zab k (Z a)) y))):=by
  classical
  obtain ⟨e,C,hC,hcancel⟩:=A.Zx0
    (A.zL4 V) (A.ZDv V)
    hε hb hD hDB B hB hB1 q
  choose T hT ht using fun (k:A.centers) m=>
    zVu (A.zer k) m
  let T₀:=fun m=> ∑ k:A.centers,T k m
  have hT₀ (m:ℕ):0≤ T₀ m:=Finset.sum_nonneg (fun k _=>hT k m)
  have hTT (k:A.centers) (m:ℕ):T k m≤ T₀ m:=
    Finset.single_le_sum (fun i _=>hT i m) (Finset.mem_univ k)
  let N:=fun m=>zau.za0 (P:=za8) q m
  let H:=fun m x=>(Fintype.card A.centers:ℝ)*(C m*x^(e m))*
    zpj (N m) (T₀ (N m)) (α (N m) x) (β (N m) x)
  have hH (m:ℕ):RM.zar (H m):=
    ((RM.za4 (Nat.cast_nonneg _)).mul
      ((RM.za4 (zero_le_one.trans (hC m))).mul
        (RM.zga.pow (e m)))).mul
      (ZMO (N m) _ _ _
        (RM.za4 (hT₀ _)) (hα _) (hβ _))
  choose d E hE hbound using hH
  refine ⟨d,E,hE,?_⟩
  intro ι inst dec n hn x hx F hF φ Z hφ hZ S hS hcat hSZ hImm hnormal hrel hgram
    τ δ s hτ hs hτs hs1 hδ hFj hz hp
  let:DecidableEq ι:=dec
  let K:=fun k l=>zad (A.zcT S hS k l)
  let target:=A.zo0 τ φ Z hφ hZ S hS hSZ
  have hα0 (m:ℕ):0≤ α m x:=by
    obtain ⟨_,_,_,hh⟩:=hα m
    exact (hh x hx).1
  have hβ0 (m:ℕ):0≤ β m x:=by
    obtain ⟨_,_,_,hh⟩:=hβ m
    exact (hh x hx).1
  have htarget (k:A.centers) (l:RM.zb4 ι) (m:ℕ):
      zal (K k l) s m (target k l)≤
        zpj m (T₀ m) (α m x) (β m x)*δ^2:=by
    have hcut: ∀ t:ℝ,0 < t→ t≤ 1→ WE.WB univ t m (T₀ m)
        (fun y=>((A.zer k y*A.zer k y:ℝ):ℂ)):=
      fun t htpos ht1=>(ht k m t htpos ht1).mono_const (hTT k m)
    apply zdL hs (by
      have hTn:=hT₀ m
      dsimp [zpj]
      positivity)
    exact ZtY (A.zer k) m (hT₀ m) hcut
      (α m x) (β m x) τ s δ (fun a=>A.zab k (φ a))
      (fun a=>A.zab k (Z a))
      (fun a=>A.zbl k (hφ a))
      (fun a=>A.zbl k (hZ a)) hτ hs hτs hs1 hδ
      (hα0 m) (hβ0 m) (fun a=>hz k a m) (fun a v hv=>hp k a m v hv) l
  obtain ⟨W,hW,hv,hr⟩:=hcancel x hx F hF
    (fun k l=>zaB (A.zc8 φ k l))
    (A.ZzU V φ hcat) K
    (fun k l=>Set.image_mono (A.zph S hS k l))
    hImm hnormal hrel hgram τ s hτ hs hτs hs1 hFj target
  have hsum (m:ℕ):
      (∑ k:A.centers,∑ l:RM.zb4 ι,
        zal (K k l) s (N m) (target k l))≤
      (Fintype.card A.centers:ℝ)*((n:ℝ)+2*(n:ℝ)^2)*
        (zpj (N m) (T₀ (N m)) (α (N m) x) (β (N m) x)*δ^2):=by
    apply A.zNX hn _ _ (fun k l=>htarget k l (N m))
    have ht0:=hT₀ (N m)
    dsimp [zpj]
    positivity
  have hcoefficient (m:ℕ):
      (C m*x^(e m))*(∑ k:A.centers,∑ l:RM.zb4 ι,
        zal (K k l) s (N m) (target k l))≤
      δ^2*((n:ℝ)+2*(n:ℝ)^2)*(E m*x^(d m)):=by
    have hc0:0≤ C m*x^(e m):=
      mul_nonneg (zero_le_one.trans (hC m)) (pow_nonneg (zero_le_one.trans hx) _)
    calc
      _≤ (C m*x^(e m))*((Fintype.card A.centers:ℝ)*((n:ℝ)+2*(n:ℝ)^2)*
          (zpj (N m) (T₀ (N m)) (α (N m) x) (β (N m) x)*δ^2)):=
        mul_le_mul_of_nonneg_left (hsum m) hc0
      _=δ^2*((n:ℝ)+2*(n:ℝ)^2)*H m x:=by dsimp [H]; ring
      _≤ _:=mul_le_mul_of_nonneg_left (hbound m x hx).2 (by positivity)
  refine ⟨W,hW,?_,?_⟩
  · intro m k
    exact (hv m k).mono_const (hcoefficient m)
  · intro m k
    have hh:=(hr m k).mono_const (by
      have h:=mul_le_mul_of_nonneg_left (hcoefficient m)
        (pow_nonneg (div_nonneg hτ.le hs.le) (q+1))
      simpa only [mul_assoc] using h)
    have he:=A.zEp τ φ Z hφ hZ
    have hrest:A.zba (fun i y=>
        ∑ j:RM.zb4 ι,zav.displacement τ
          (zaB (A.zc8 φ i j)) (target i j) y)=
        A.zba (fun i y=>
        ∑ j:RM.zb4 ι,zav.displacement τ
          (zaB (A.zc8 φ i j))
          (A.zn0 τ φ Z hφ hZ i j) y):=by
      congr 1
    rw [hrest] at hh
    rw [he]
    simpa only [mul_assoc] using hh
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae
local instance Xmd:NormedAddCommGroup TF:=inferInstance
local instance Xme:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xmb: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xmc: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xmf (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xmg (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
open zai zbj
local instance {s:A.centers→ Finset Index}:DecidableEq (A.zem s):=Classical.decEq _
lemma ZAC (V:Finset SM.Base)
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    {ε κ b D₀:ℝ} (hε:0 < ε) (hκ:0 < κ) (hb:0 < b)
    (B α β:ℕ→ ℝ→ ℝ)
    (hB: ∀ m,RM.zar (B m))
    (hB1: ∀ m x,1≤ x→ 1≤ B m x)
    (hα: ∀ m,RM.zar (α m))
    (hβ: ∀ m,RM.zar (β m)) (q:ℕ):
    ∃ (d:ℕ→ ℕ) (E:ℕ→ ℝ),(∀ m,1≤ E m)∧
      ∀ (h:ℝ) (s₀:A.centers→ Finset Index)
        (ξ:zcQ (ι:=A.centers)→ SM.Base)
        (w:zcQ (ι:=A.centers)→ ℝ),
      (∀ a,1≤ w a)→
      (∀ a:A.zem s₀,w (A.zhK a) • ξ (A.zhK a)∈ V)→
      ∀ n:ℕ,Fintype.card (A.zem s₀)≤ n→ ∀ x:ℝ,1≤ x→
      ∀ (F:M→ Space) (_hF:ContMDiff pM sM ∞ F),
      (∀ a p,zhb (fun i:A.centers=>(i:M)) A.weight s₀ h a p→
        zk9 F (a.1:M) p≠ 0∧zcc F (a.1:M) p≠ 0∧
        ε*‖zcc F (a.1:M) p‖ ≤
          ‖zaF (zcc F (a.1:M) p) (-(ξ a).2,(ξ a).1)‖)→
      zk5 (fun i:A.centers=>(i:M)) A.weight s₀ h κ ξ w F→
      (∀ k y,y∈ (zad (A.zan k):Set SM.Base)→
        Function.Injective (fderiv ℝ (sC ∘ A.zab k F) y))→
      (∀ k y,y∈ (zad (A.zan k):Set SM.Base)→
        b≤ ‖RM.zak (sC ∘ A.zab k F) y‖)→
      (∀ k y,y∈ (zad (A.zan k):Set SM.Base)→
        ‖(NF.gramDet
          (SM.zaa SM.dx (sC ∘ A.zab k F) y)
          (SM.zaa SM.dy (sC ∘ A.zab k F) y))⁻¹‖ ≤ D₀)→
      ∀ (τ δ:ℝ) (s:ℝ≥0),0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ 0≤ δ→
      (∀ k m j,j≤ m+3→ WE.WB univ 1 j
        (B m x/(s:ℝ)^(j-2)) (sC ∘ A.zab k F))→
      ∀ (Z:A.zem s₀→ M→ Fin 4→ ℂ)
        (_hZ: ∀ a,ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z a)),
      (∀ a,tsupport (Z a) ⊆ A.zo1 h a)→
      (∀ k a m,WE.WB univ s (m+1)
        (α m x*(δ*τ)) (A.zab k (Z a)))→
      (∀ k a m v,‖v‖ ≤ 1→ WE.WB univ s m
        (β m x) (SM.zaa v (A.zab k (A.zn1 (s:=s₀) ξ w a))))→
      ∃ W:M→ RM.RVec 4,ContMDiff pM 𝓘(ℝ,RM.RVec 4) ∞ W∧
        (∀ m,A.WB τ m (δ^2*((n:ℝ)+2*(n:ℝ)^2)*(E m*x^(d m))) W)∧
        (∀ m,A.TW τ m
          ((τ/s)^(q+1)*(δ^2*((n:ℝ)+2*(n:ℝ)^2)*(E m*x^(d m))))
          (zbN F (sC.symm ∘ W) +
            A.zba (fun k y=>(A.zaY k y)^2 •
              RM.zgO τ
                (fun a=>A.zab k (A.zn1 (s:=s₀) ξ w a))
                (fun a=>A.zab k (Z a)) y))):=by
  classical
  obtain ⟨e,he,hmargin⟩:=A.ZAD houter hε hκ
  let D:=max 1 (max D₀ (e*b)⁻¹)
  have hD:1≤ D:=le_max_left _ _
  have hD₀:D₀≤ D:=(le_max_left _ _).trans (le_max_right _ _)
  have hDB:(e*b)⁻¹≤ D:=(le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨d,E,hE,hcancel⟩:=A.Zmf V he hb hD hDB
    B α β hB hB1 hα hβ q
  refine ⟨d,E,hE,?_⟩
  intro h s₀ ξ w hw hV n hn x hx F hF hlocal hpairs hImm hnormal hgram
    τ δ s hτ hs hτs hs1 hδ hFj Z hZ hSZ hz hp
  have hcat (a:A.zem s₀):A.zn1 (s:=s₀) ξ w a∈ A.zn8 V:=
    A.zOz V a.1 (hV a)
  have hφ (a:A.zem s₀):ContMDiff pM 𝓘(ℝ) ∞ (A.zn1 (s:=s₀) ξ w a):=
    A.zEO V _ (hcat a)
  have hsub (k:A.centers) (l:RM.zb4 (A.zem s₀)):
      (zad (A.zcT (A.zo1 h)
        (fun _=>isClosed_tsupport _) k l):Set SM.Base) ⊆
        zad (A.zan k):=
    Set.image_mono (A.zph (A.zo1 h)
      (fun _=>isClosed_tsupport _) k l)
  exact hcancel n hn x hx F hF (A.zn1 (s:=s₀) ξ w) Z hφ hZ
    (A.zo1 h) (fun _=>isClosed_tsupport _) hcat hSZ
    (fun k l y hy=>hImm k y (hsub k l hy))
    (fun k l y hy=>hnormal k y (hsub k l hy))
    (hmargin h s₀ ξ w hw F hF hlocal hpairs)
    (fun k l y hy=>(hgram k y (hsub k l hy)).trans hD₀)
    τ δ s hτ hs hτs hs1 hδ hFj hz hp
end SmoothingAtlas
end SR.FS
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
open RM SM
public def zin (C J N:ℕ→ ℝ) (q m:ℕ):ℝ:=
  (m.factorial:ℝ)*2^m*zi1 0 C (fun _=>0) q m (N (m+q+1))*J m^m
public def zmY (C J N:ℕ→ ℝ) (q m:ℕ):ℝ:=
  zd6 m (J m) (J (m+1))*2^m*
    (zch.zdi 1 (fun r=>zcO r (C r))
      (fun r=>zck 4 r (C r)) q m * (Real.sqrt 2*2^(m+q+1)*N (m+q+1)))
lemma Zaa (C J N:ℕ→ ℝ→ ℝ)
    (hC: ∀ m,zar (C m)) (hJ: ∀ m,zar (J m))
    (hN: ∀ m,zar (N m))
    (hC1: ∀ m x,1≤ x→ 1≤ C m x) (q m:ℕ):
    zar (fun x=>zin
      (fun r=>C r x) (fun r=>J r x) (fun r=>N r x) q m):=by
  have hz: ∀ m:ℕ,zar (fun _:ℝ=>(0:ℝ)):=
    fun _=>za4 le_rfl
  exact (((za4 (Nat.cast_nonneg m.factorial)).mul
    (za4 (show (0:ℝ)≤ 2^m by positivity))).mul
      (Zsr 0 C (fun _ _=>0) (N (m+q+1)) hC hz
        (hN (m+q+1)) hC1 q m)).mul ((hJ m).pow m)
lemma ZET (C J N:ℕ→ ℝ→ ℝ)
    (hC: ∀ m,zar (C m)) (hJ: ∀ m,zar (J m))
    (hN: ∀ m,zar (N m))
    (hC1: ∀ m x,1≤ x→ 1≤ C m x) (q m:ℕ):
    zar (fun x=>zmY
      (fun r=>C r x) (fun r=>J r x) (fun r=>N r x) q m):=by
  have he (r:ℕ):=(zD1 r).comp (hC r) (hC1 r)
  have hf (r:ℕ):=(zLo 4 r).comp (hC r) (hC1 r)
  have hb:=zch.zCJ 1
    (fun r x=>zcO r (C r x)) (fun r x=>zck 4 r (C r x)) he hf q m
  have ht:zar (fun x=>zd6 m (J m x) (J (m+1) x)):=by
    unfold zd6
    repeat first
      | exact hJ _
      | apply zar.mul
      | apply zar.pow
      | (apply za4; positivity)
  exact (ht.mul (za4 (show (0:ℝ)≤ 2^m by positivity))).mul
    (hb.mul (((za4 (Real.sqrt_nonneg 2)).mul
      (za4 (show (0:ℝ)≤ 2^(m+q+1) by positivity))).mul (hN (m+q+1))))
namespace zau
variable {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {τ:ℝ} {s:ℝ≥0}
lemma Zal (c:zau za8 0 G hG φ K τ s)
    (hD: ∀ m,c.D m=0) (N:ℕ→ ℝ) (q m:ℕ):
    c.zt7 q m (N (m+q+1))=zin c.C c.J N q m:=by
  have hD':c.D=fun _=>0:=funext hD
  simp only [zt7,zin,zk2,hD']
lemma ZFc (c:zau za8 0 G hG φ K τ s)
    (hD: ∀ m,c.D m=0) (N:ℕ→ ℝ) (q m:ℕ):
    c.zwC q m (N (m+q+1))=zmY c.C c.J N q m:=by
  have hκ:c.κ=fun r=>zcO r (c.C r):=by
    funext r
    simp only [κ,hD r,zero_mul,max_eq_left (zhv r (c.nonnegC r))]
  have hγ:c.zqd=fun r=>zck 4 r (c.C r):=by
    funext r
    simp only [zqd,hD r,zero_mul,
      max_eq_left (zf7 4 r (c.nonnegC r))]
  simp only [zwC,zwA,zmY,hκ,hγ,
    zk2,za0,Nat.zero_add,Nat.mul_one]
  congr 3
end zau
end SR.JP.Perturbation
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
open zae RM zdV WE zbx
 theorem polynomial_trial_amplitude_bounds (m:ℕ):
    ∃ p:ℕ,∃ C:ℝ,1≤ C∧
    ∀ {n:ℕ} {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
      {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
      {K:Compacts Base} {s:ℝ≥0}
      {c:zau P ε G hG φ K τ s}
      {r ρ R:ℝ} {reference:SM.Base→ Tensor}
      (d:zbM c r ρ R reference),
      ∀ hρ:0 < ρ,0 < (s:ℝ)→ s≤ 1→ ∀ B:ℝ,1≤ B→ ρ⁻¹≤ B→
      d.budgets.inv m≤ B→ d.budgets.forms m≤ B→ d.budgets.psi m≤ B→
      ∀ (f g:SM.Base→ Tensor) (D:ℝ),0≤ D→
      ContDiffOn ℝ ∞ f c.e.source→ ContDiffOn ℝ ∞ g c.e.source→
      zaW c.e.source reference r f→ zaW c.e.source reference r g→
      WB c.e.source s m B f→ WB c.e.source s m B g→
      WB c.e.source s m D (f-g)→
      zal c.zbG s m (d.amplitude hρ f)≤ C*B^p∧
      zal c.zbG s m (d.amplitude hρ g)≤ C*B^p∧
      zal c.zbG s m
        (d.amplitude hρ f-d.amplitude hρ g)≤ C*B^p*D:=by
  obtain ⟨p,C,hC,hamp⟩:=ZcR m
  refine ⟨p,C,hC,?_⟩
  intro n P ε τ G hG φ K s c r ρ R reference d hρ hs hs1 B hB hρB hi hf hp f g D hD
    hfs hgs hfb hgb hbf hbg hdiff
  obtain ⟨hu,hv,hd⟩:=hamp d.localBounds d.budgets hs hs1 hρ B hB hρB hi hf hp
    f g D hD hfs hgs hfb hgb hbf hbg hdiff
  have hef:(d.amplitude hρ f:SM.Base→ ℝ)=
      zb0 d.cutoff (coefficient d.form c.e.symm f):=
    funext (c.zs7 d.cutoff d.form d.localBounds hρ hfs hfb)
  have heg:(d.amplitude hρ g:SM.Base→ ℝ)=
      zb0 d.cutoff (coefficient d.form c.e.symm g):=
    funext (c.zs7 d.cutoff d.form d.localBounds hρ hgs hgb)
  have hC0:0≤ C*B^p:=mul_nonneg (zero_le_one.trans hC) (pow_nonneg (zero_le_one.trans hB) _)
  have hsp:=zgG c.e (zad K) c.supportChart
  have hb1:WB c.e.target s m (C*B^p) (d.amplitude hρ f):=by
    simpa only [hef] using hu
  have hb2:WB c.e.target s m (C*B^p) (d.amplitude hρ g):=by
    simpa only [heg] using hv
  have hb3:WB c.e.target s m (C*B^p*D) (d.amplitude hρ f-d.amplitude hρ g):=by
    change WB c.e.target s m _ (fun x=>d.amplitude hρ f x-d.amplitude hρ g x)
    simpa only [hef,heg] using hd
  exact ⟨zdL hs hC0 _
      (hb1.zeO c.e.open_target ((d.amplitude hρ f).tsupport_subset.trans hsp) hC0),
    zdL hs hC0 _
      (hb2.zeO c.e.open_target ((d.amplitude hρ g).tsupport_subset.trans hsp) hC0),
    zdL hs (mul_nonneg hC0 hD) _
      (hb3.zeO c.e.open_target
        ((d.amplitude hρ f-d.amplitude hρ g).tsupport_subset.trans hsp) (mul_nonneg hC0 hD))⟩
end SR.JP.Perturbation
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
open zae RM WE zbx
lemma ZJZ (q m:ℕ):
    ∃ p:ℕ,∃ A:ℝ,1≤ A∧
    ∀ {τ:ℝ} {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
      {K:Compacts Base} {s:ℝ≥0}
      {c:zau za8 0 G hG φ K τ s}
      {r ρ R:ℝ} {reference:SM.Base→ Tensor}
      (d:zbM c r ρ R reference),
      (∀ j,c.D j=0)→ ∀ hρ:0 < ρ,
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      ∀ B:ℝ,1≤ B→ ρ⁻¹≤ B→
      d.budgets.inv (m+q+1)≤ B→ d.budgets.forms (m+q+1)≤ B→
      d.budgets.psi (m+q+1)≤ B→
      ∀ N:ℕ→ ℝ,(∀ j,0≤ N j)→ d.budgets.normal (m+q+1)≤ N (m+q+1)→
      ∀ δ:ℝ,0≤ δ→ ∀ f:SM.Base→ Tensor,
      ContDiff ℝ ∞ f→ zaW univ reference r f→
      SR.WE.WB univ s (m+q+1) B f→
      SR.WE.WB univ s m
        (zin c.C c.J N q m*(A*B^p)*(δ*τ))
        (d.zcj hρ δ q f):=by
  obtain ⟨p,A,hA,hamp⟩:=polynomial_trial_amplitude_bounds (m+q+1)
  refine ⟨p,A,hA,?_⟩
  intro τ G hG φ K s c r ρ R reference d hD hρ hτ hs hτs hs1 B hB hρB hi hf hp N hN hn δ hδ f hfs hfb hbf
  have hz:WB c.e.source s (m+q+1) 0 (f-f):=by
    apply (zdF c.e.source s (m+q+1) (F:=Tensor)).congr
    intro x _
    exact sub_self (f x)
  have hball:zaW c.e.source reference r f:=fun x _=>hfb x (mem_univ x)
  have ha:=(hamp d hρ hs hs1 B hB hρB hi hf hp f f 0 le_rfl hfs.contDiffOn hfs.contDiffOn
    hball hball (hbf.zcr c.e.open_source) (hbf.zcr c.e.open_source) hz).1
  have hj:zau.za0 (P:=za8) q m=m+q+1:=by
    simp only [zau.za0,zk2,Nat.zero_add,Nat.mul_one]
    omega
  have ha':zal c.zbG s
      (zau.za0 (P:=za8) q m) (d.amplitude hρ f)≤ A*B^p:=by
    simpa only [hj] using ha
  have hn':WB c.e.target s
      (zau.za0 (P:=za8) q m) (N (m+q+1)) (zdb c.realMap):=by
    rw [hj]
    exact (d.budgets.normal_bound (m+q+1)).mono_const hn
  have hAp:0≤ A*B^p:=mul_nonneg (zero_le_one.trans hA) (pow_nonneg (zero_le_one.trans hB) _)
  have hsmall:τ/s + (0:ℝ)/τ^zaK za8≤ 1:=by
    simp only [zero_div,add_zero]
    exact (div_le_one₀ hs).mpr hτs
  have hb:=c.zsz hδ hτ hs hτs hs1 le_rfl hsmall q m
    hAp (hN _) hn' (d.amplitude hρ f) ha'
  have hbudget:=zwi (zat za8)
    c.C c.D c.nonnegC q m (hN (m+q+1))
  have htwo:(1:ℝ)≤ 2^m:=one_le_pow₀ (by norm_num)
  have hJ:0≤ c.J m^m:=pow_nonneg (zero_le_one.trans (c.oneLEJ m)) _
  have hcoeff:(m.factorial:ℝ) * c.J m^m *
      zi1 (zat za8) c.C c.D q m (N (m+q+1))≤
      c.zt7 q m (N (m+q+1)):=by
    calc
      _=(m.factorial:ℝ) * 1 *
          zi1 (zat za8) c.C c.D q m (N (m+q+1)) *
          c.J m^m:=by ring
      _≤ _:=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg _)) hbudget) hJ
  rw [c.Zal hD N q m] at hcoeff
  apply (zdl s m (d.zcj hρ δ q f)).mono_const
  exact hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoeff hAp) (mul_nonneg hδ hτ.le))
end SR.JP.Perturbation
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae RM
local instance XwR:NormedAddCommGroup TF:=inferInstance
local instance XwS:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XwP: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XwQ: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XwT (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XwU (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZJ3 (q m:ℕ):
    ∃ (p:ℕ) (E D:ℝ),1≤ E∧0≤ D∧
    ∀ {ι:A.centers→ Type*} [∀ i,Fintype (ι i)],
    ∀ (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
      {φ: ∀ i,ι i→ Base→ ℝ} {K: ∀ i,ι i→ TopologicalSpace.Compacts Base}
      {τ:ℝ} {s:ℝ≥0}
      {c: ∀ i j,zau za8 0
        (A.zaj i F) (A.za3 i hF) (φ i j) (K i j) τ s}
      {r:A.centers→ ℝ} {ρ R:ℝ} {reference:A.centers→ SM.Base→ Tensor}
      (d: ∀ i j,zbM (c i j) (r i) ρ R (reference i)),
      ∀ C J:ℕ→ ℝ,
      (∀ i j,(c i j).C=C∧(c i j).J=J∧ ∀ k,(c i j).D k=0)→
      ∀ hρ:0 < ρ,0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      ∀ B:ℝ,1≤ B→ ρ⁻¹≤ B→
      (∀ i j,(d i j).budgets.inv (m+q+1)≤ B∧(d i j).budgets.forms (m+q+1)≤ B∧
        (d i j).budgets.psi (m+q+1)≤ B)→
      ∀ N:ℕ→ ℝ,(∀ k,0≤ N k)→
      (∀ i j,(d i j).budgets.normal (m+q+1)≤ N (m+q+1))→
      ∀ δ:ℝ,0≤ δ→ ∀ u: ∀ x:M,CT x,
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (u x))→
      (∀ i,zbx.zaW univ (reference i) (r i) (A.zaw i u))→
      (∀ i,WE.WB univ s (m+q+1) B (A.zaw i u))→
      ∀ k i j,WE.WB univ s m
        (D*zin C J N q m*(E*B^p)*(δ*τ))
        (A.zab k (A.ziM d hρ δ q u i j)):=by
  classical
  obtain ⟨p,E,hE,hseed⟩:=ZJZ q m
  choose D hD hd using fun k i:A.centers=>
    A.zES (V:=Fin 4→ ℂ) k i m
  let D₀:= ∑ k:A.centers,∑ i:A.centers,D k i
  have hD₀:0≤ D₀:=Finset.sum_nonneg fun k _=>Finset.sum_nonneg fun i _=>hD k i
  refine ⟨p,E,D₀,hE,hD₀,?_⟩
  intro ι _ F hF φ K τ s c r ρ R reference d C J hc hρ hτ hs hτs hs1 B hB hρB hb N hN hnormal δ hδ u hu hball hbu k i j
  have hh:=hseed (d i j) (hc i j).2.2 hρ hτ hs hτs hs1 B hB hρB
    (hb i j).1 (hb i j).2.1 (hb i j).2.2 N hN (hnormal i j) δ hδ
    (A.zaw i u) (A.zkg i hu) (hball i) (hbu i)
  have hC:(c i j).C=C:=(hc i j).1
  have hJ:(c i j).J=J:=(hc i j).2.1
  rw [hC,hJ] at hh
  have hsize:0≤ zin C J N q m*(E*B^p)*(δ*τ):=by
    have hbgt:=zwi 0 (c i j).C (fun _=>0)
      (c i j).nonnegC q m (hN (m+q+1))
    have hjgt:=(c i j).oneLEJ m
    rw [hC] at hbgt
    rw [hJ] at hjgt
    unfold zin
    positivity
  have hout:=hd k i ((d i j).zcj hρ δ q (A.zaw i u)) s
    (zin C J N q m*(E*B^p)*(δ*τ)) hs hs1 hsize
    (((d i j).zcj hρ δ q (A.zaw i u)).contDiff) hh
  have hsm:=ze2 (i:M) (A.outer_smooth i) (A.outer_support i)
    (((d i j).zcj hρ δ q (A.zaw i u)).contDiff)
  have hplane:=zeF pI.symm
    (A.zcx k hsm) hout
  change WE.WB univ s m
    (D k i*(zin C J N q m*(E*B^p)*(δ*τ)))
    (A.zab k (A.ziM d hρ δ q u i j)) at hplane
  apply hplane.mono_const
  have hDi:D k i≤ D₀:=(Finset.single_le_sum (fun j _=>hD k j)
    (Finset.mem_univ i)).trans (Finset.single_le_sum
      (fun k _=>Finset.sum_nonneg fun j _=>hD k j) (Finset.mem_univ k))
  calc
    _≤ D₀*(zin C J N q m*(E*B^p)*(δ*τ)):=
      mul_le_mul_of_nonneg_right hDi hsize
    _=_:=by ring
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae RM
local instance Xx4:NormedAddCommGroup TF:=inferInstance
local instance Xx5:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xx2: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xx3: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xx6 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xx7 (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZJU (q:ℕ) (C J N B:ℕ→ ℝ→ ℝ)
    (hC: ∀ m,zar (C m)) (hJ: ∀ m,zar (J m))
    (hN: ∀ m,zar (N m)) (hB: ∀ m,zar (B m))
    (hC1: ∀ m x,1≤ x→ 1≤ C m x) (hB1: ∀ m x,1≤ x→ 1≤ B m x):
    ∃ α:ℕ→ ℝ→ ℝ,(∀ m,zar (α m))∧
    ∀ x:ℝ,1≤ x→ ∀ {ι:A.centers→ Type*} [∀ i,Fintype (ι i)]
      (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
      {φ: ∀ i,ι i→ Base→ ℝ} {K: ∀ i,ι i→ TopologicalSpace.Compacts Base}
      {τ:ℝ} {s:ℝ≥0}
      {c: ∀ i j,zau za8 0
        (A.zaj i F) (A.za3 i hF) (φ i j) (K i j) τ s}
      {r:A.centers→ ℝ} {ρ R:ℝ} {reference:A.centers→ SM.Base→ Tensor}
      (d: ∀ i j,zbM (c i j) (r i) ρ R (reference i)),
      (∀ i j,(c i j).C=(fun m=>C m x)∧
        (c i j).J=(fun m=>J m x)∧ ∀ m,(c i j).D m=0)→
      ∀ hρ:0 < ρ,0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      (∀ m,ρ⁻¹≤ B m x)→
      (∀ i j m,(d i j).budgets.inv m≤ B m x∧(d i j).budgets.forms m≤ B m x∧
        (d i j).budgets.psi m≤ B m x∧(d i j).budgets.normal m≤ N m x)→
      ∀ δ:ℝ,0≤ δ→ ∀ u: ∀ y:M,CT y,
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun y=>TotalSpace.mk' TF y (u y))→
      (∀ i,zbx.zaW univ (reference i) (r i) (A.zaw i u))→
      (∀ i m,WE.WB univ s m (B m x) (A.zaw i u))→
      ∀ k i j m,WE.WB univ s (m+1) (α m x*(δ*τ))
        (A.zab k (A.ziM d hρ δ q u i j)):=by
  classical
  choose p E D hE hD hseed using fun m=>A.ZJ3 q (m+1)
  let α:=fun m x=>D m*zin (fun j=>C j x) (fun j=>J j x)
    (fun j=>N j x) q (m+1) * (E m*(B ((m+1)+q+1) x)^(p m))
  have hα (m:ℕ):zar (α m):=
    ((za4 (hD m)).mul
      (Zaa C J N hC hJ hN hC1 q (m+1))).mul
        ((za4 (zero_le_one.trans (hE m))).mul
          ((hB ((m+1)+q+1)).pow (p m)))
  refine ⟨α,hα,?_⟩
  intro x hx ι _ F hF φ K τ s c r ρ R reference d hc hρ hτ hs hτs hs1 hρB hb
    δ hδ u hu hball hbu k i j m
  have hN0 (l:ℕ):0≤ N l x:=by
    obtain ⟨_,_,_,hh⟩:=hN l
    exact (hh x hx).1
  exact hseed m F hF d (fun l=>C l x) (fun l=>J l x) hc hρ hτ hs hτs hs1
    (B ((m+1)+q+1) x) (hB1 _ x hx) (hρB _)
    (fun i j=>⟨(hb i j _).1,(hb i j _).2.1,(hb i j _).2.2.1⟩)
    (fun l=>N l x) hN0 (fun i j=>(hb i j _).2.2.2)
    δ hδ u hu hball (fun i=>hbu i _) k i j
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae
local instance XlP:NormedAddCommGroup TF:=inferInstance
local instance XlQ:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XlN: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XlO: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XlR (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XlS (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
open zai zbj
local instance {s:A.centers→ Finset Index}:DecidableEq (A.zem s):=Classical.decEq _
lemma ZAA (V:Finset SM.Base)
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
    (hB1: ∀ m x,1≤ x→ 1≤ B m x) (q:ℕ):
    ∃ (e:ℕ→ ℕ) (E:ℕ→ ℝ),(∀ m,1≤ E m)∧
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
      ∀ δ:ℝ,0≤ δ→ ∀ u: ∀ y:M,CT y,
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun y=>TotalSpace.mk' TF y (u y))→
      (∀ i,zbx.zaW univ (reference i) (r i) (A.zaw i u))→
      (∀ i m,WE.WB univ s m (B m x) (A.zaw i u))→
      ∃ W:M→ RM.RVec 4,ContMDiff pM 𝓘(ℝ,RM.RVec 4) ∞ W∧
        (∀ m,A.WB τ m (δ^2*((n:ℝ)+2*(n:ℝ)^2)*(E m*x^(e m))) W)∧
        (∀ m,A.TW τ m
          ((τ/s)^(q+1)*(δ^2*((n:ℝ)+2*(n:ℝ)^2)*(E m*x^(e m))))
          (zbN F (sC.symm ∘ W) + A.zr0 d hρ δ q u)):=by
  obtain ⟨α,hα,hamp⟩:=A.ZJU q C J N B hC hJ hN hB hC1 hB1
  obtain ⟨P,hP,hphase⟩:=A.ZDl V
  obtain ⟨e,E,hE,hquad⟩:=A.ZAC V houter hε hκ hb
    FJ α (fun m _=>P m) hFJ hFJ1 hα (fun m=>RM.za4
      (zero_le_one.trans (hP m))) q
  refine ⟨e,E,hE,?_⟩
  intro h a ξ w hw hV n hn x hx F hF hlocal hpairs hImm hnormal hgram
    φ τ s c r ρ R reference d hφ hc hρ hτ hs hτs hs1 hρB hbud hFjets δ hδ u hu hball hbu
  let Z:=fun l:A.zem a=>A.ziM d hρ δ q u l.1 l.2
  have hZ (l:A.zem a):ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z l):=
    ze2 (l.1:M) (A.outer_smooth l.1) (A.outer_support l.1)
      ((d l.1 l.2).zcj hρ δ q (A.zaw l.1 u)).contDiff
  have hSZ (l:A.zem a):tsupport (Z l) ⊆ A.zo1 h l:=
    A.ZxI d hρ δ q u l.1 l.2
  have hbound:=hamp x hx F hF d hc hρ hτ hs hτs hs1 hρB hbud δ hδ u hu hball hbu
  have hder (k:A.centers) (l:A.zem a) (m:ℕ) (v:SM.Base) (hv:‖v‖ ≤ 1):=
    hphase (A.zn1 (s:=a) ξ w l)
      (A.zOz V l.1 (hV l)) k s hs hs1 m v hv
  obtain ⟨W,hW,hsize,hres⟩:=hquad h a ξ w hw hV n hn x hx F hF
    hlocal hpairs hImm hnormal hgram τ δ s hτ hs hτs hs1 hδ hFjets Z hZ hSZ
    (fun k l m=>hbound k l.1 l.2 m) hder
  have hphases:A.zn1 (s:=a) ξ w=
      (fun l:A.zem a=>A.ziN (ι:=fun i=>(a i) × Fin 3) (φ:=φ) l.1 l.2):=by
    funext l
    exact (A.ZxJ φ ξ w hφ l.1 l.2).symm
  refine ⟨W,hW,hsize,?_⟩
  intro m
  simpa only [hphases,zr0,Z] using hres m
end SmoothingAtlas
end SR.FS
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR.zbj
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
end SR.zbj
namespace SR.JP.Perturbation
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
end SR.JP.Perturbation
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae zai
open zbj (Index zcN zhB)
local instance XlJ:NormedAddCommGroup TF:=inferInstance
local instance XlK:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XlH: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XlI: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XlL (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XlM (p:M):NormedSpace ℝ (CT p):=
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
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae zai
open zbj (Index zcN zhB)
local instance XlV:NormedAddCommGroup TF:=inferInstance
local instance XlW:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XlT: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XlU: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XlX (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XlY (p:M):NormedSpace ℝ (CT p):=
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
end SR.FS
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
open zae RM WE zbx
lemma ZJV (q m:ℕ):
    ∃ p:ℕ,∃ A:ℝ,1≤ A∧
    ∀ {τ:ℝ} {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
      {K:Compacts Base} {s:ℝ≥0}
      {c:zau za8 0 G hG φ K τ s}
      {r ρ R:ℝ} {reference:SM.Base→ Tensor}
      (d:zbM c r ρ R reference),
      (∀ j,c.D j=0)→ ∀ hρ:0 < ρ,
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      ∀ B:ℝ,1≤ B→ ρ⁻¹≤ B→
      d.budgets.inv (m+q+1)≤ B→ d.budgets.forms (m+q+1)≤ B→
      d.budgets.psi (m+q+1)≤ B→
      ∀ N:ℕ→ ℝ,(∀ j,0≤ N j)→ d.budgets.normal (m+q+1)≤ N (m+q+1)→
      ∀ δ:ℝ,0≤ δ→ ∀ f:SM.Base→ Tensor,
      ContDiff ℝ ∞ f→ zaW univ reference r f→
      SR.WE.WB univ s (m+q+1) B f→
      SR.WE.WB univ τ m
        (zin c.C c.J N q m*(A*B^p)*(δ*τ))
        (d.displacement hρ δ q f)∧
      SR.WE.WB univ τ m
        ((τ/s)^(q+1)*zmY c.C c.J N q m*(A*B^p)*(δ*τ))
        (zcU za8 0 G (d.displacement hρ δ q f)):=by
  obtain ⟨p,A,hA,hamp⟩:=polynomial_trial_amplitude_bounds (m+q+1)
  refine ⟨p,A,hA,?_⟩
  intro τ G hG φ K s c r ρ R reference d hD hρ hτ hs hτs hs1 B hB hρB hi hf hp N hN hn δ hδ f hfs hfb hbf
  have hz:WB c.e.source s (m+q+1) 0 (f-f):=by
    apply (zdF c.e.source s (m+q+1) (F:=Tensor)).congr
    intro x _
    exact sub_self (f x)
  have hball:zaW c.e.source reference r f:=fun x _=>hfb x (mem_univ x)
  have ha:=(hamp d hρ hs hs1 B hB hρB hi hf hp f f 0 le_rfl hfs.contDiffOn hfs.contDiffOn
    hball hball (hbf.zcr c.e.open_source) (hbf.zcr c.e.open_source) hz).1
  have hj:zau.za0 (P:=za8) q m=m+q+1:=by
    simp only [zau.za0,zk2,Nat.zero_add,Nat.mul_one]
    omega
  have ha':zal c.zbG s
      (zau.za0 (P:=za8) q m) (d.amplitude hρ f)≤ A*B^p:=by
    simpa only [hj] using ha
  have hn':WB c.e.target s
      (zau.za0 (P:=za8) q m) (N (m+q+1)) (zdb c.realMap):=by
    rw [hj]
    exact (d.budgets.normal_bound (m+q+1)).mono_const hn
  have hAp:0≤ A*B^p:=mul_nonneg (zero_le_one.trans hA) (pow_nonneg (zero_le_one.trans hB) _)
  have hsmall:τ/s + (0:ℝ)/τ^zaK za8≤ 1:=by
    simp only [zero_div,add_zero]
    exact (div_le_one₀ hs).mpr hτs
  have hsize:=c.zXy hδ hτ hs hτs hs1 le_rfl hsmall q m
    hAp (hN _) hn' (d.amplitude hρ f) ha'
  have hres:=c.zXz hδ hτ hs hτs hs1 le_rfl q m
    hAp (hN _) hn' (d.amplitude hρ f) ha'
  rw [c.Zal hD N q m] at hsize
  rw [c.ZFc hD N q m] at hres
  exact ⟨hsize,by simpa only [zero_div,add_zero,zbM.displacement] using hres⟩
end SR.JP.Perturbation
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR.JP.Perturbation
open zae RM WE zbx
lemma ZJW (q m:ℕ):
    ∃ p:ℕ,∃ A:ℝ,1≤ A∧
    ∀ {ι:Type*} [Fintype ι] {τ:ℝ} {G:Base→ Space} {hG:ContDiff ℝ ∞ G}
      {φ:ι→ Base→ ℝ} {K:ι→ Compacts Base} {s:ℝ≥0}
      {c: ∀ i,zau za8 0 G hG (φ i) (K i) τ s}
      {r ρ R:ℝ} {reference:SM.Base→ Tensor}
      (d: ∀ i,zbM (c i) r ρ R reference),
      ∀ C J:ℕ→ ℝ,(∀ i,(c i).C=C∧(c i).J=J∧ ∀ j,(c i).D j=0)→
      ∀ hρ:0 < ρ,0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      ∀ B:ℝ,1≤ B→ ρ⁻¹≤ B→
      (∀ i,(d i).budgets.inv (m+q+1)≤ B∧(d i).budgets.forms (m+q+1)≤ B∧
        (d i).budgets.psi (m+q+1)≤ B)→
      ∀ N:ℕ→ ℝ,(∀ j,0≤ N j)→
      (∀ i,(d i).budgets.normal (m+q+1)≤ N (m+q+1))→
      ∀ δ:ℝ,0≤ δ→ ∀ f:SM.Base→ Tensor,
      ContDiff ℝ ∞ f→ zaW univ reference r f→
      SR.WE.WB univ s (m+q+1) B f→
      SR.WE.WB univ τ m
        ((Fintype.card ι:ℝ)*zin C J N q m*(A*B^p)*(δ*τ))
        (zgX d hρ δ q f)∧
      SR.WE.WB univ τ m
        ((Fintype.card ι:ℝ)*(τ/s)^(q+1)*zmY C J N q m*(A*B^p)*(δ*τ))
        (zcU za8 0 G (zgX d hρ δ q f)):=by
  classical
  obtain ⟨p,A,hA,hfree⟩:=ZJV q m
  refine ⟨p,A,hA,?_⟩
  intro ι _ τ G hG φ K s c r ρ R reference d C J hc hρ hτ hs hτs hs1 B hB hρB hb N hN hn δ hδ f hfs hfb hbf
  have hi (i:ι):=hfree (d i) (hc i).2.2 hρ hτ hs hτs hs1 B hB hρB
    (hb i).1 (hb i).2.1 (hb i).2.2 N hN (hn i) δ hδ f hfs hfb hbf
  have hsize (i:ι):SR.WE.WB univ τ m
      (zin C J N q m*(A*B^p)*(δ*τ)) ((d i).displacement hρ δ q f):=by
    simpa only [(hc i).1,(hc i).2.1] using (hi i).1
  have hres (i:ι):SR.WE.WB univ τ m
      ((τ/s)^(q+1)*zmY C J N q m*(A*B^p)*(δ*τ))
      (zcU za8 0 G ((d i).displacement hρ δ q f)):=by
    simpa only [(hc i).1,(hc i).2.1] using (hi i).2
  rw [zyL]
  constructor
  · have hh:=WB.finset_sum uniqueDiffOn_univ hτ.le Finset.univ
      (fun _:ι=>zin C J N q m*(A*B^p)*(δ*τ))
      (fun i=>(d i).displacement hρ δ q f)
      (fun i _=>((d i).zlk hρ δ q f).1.contDiffOn)
      (fun i _=>hsize i)
    convert hh using 1
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    ring
  · rw [ztK za8 0 G Finset.univ _
      (fun i=>((d i).zlk hρ δ q f).1)]
    have hh:=WB.finset_sum uniqueDiffOn_univ hτ.le Finset.univ
      (fun _:ι=>(τ/s)^(q+1)*zmY C J N q m*(A*B^p)*(δ*τ))
      (fun i=>zcU za8 0 G ((d i).displacement hρ δ q f))
      (fun i _=>(ztJ (c i).openO (c i).openU za8
        (c i).smoothP hG (c i).mapsG (K i) (c i).supportU
        ((d i).zlk hρ δ q f).1
        ((d i).zlk hρ δ q f).2 0).contDiffOn)
      (fun i _=>hres i)
    convert hh using 1
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    ring
end SR.JP.Perturbation
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae
local instance XwF:NormedAddCommGroup TF:=inferInstance
local instance XwG:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XwD: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XwE: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XwH (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XwI (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZJ1 (q m:ℕ):
    ∃ (p:ℕ) (E Dv Dt:ℝ),1≤ E∧0≤ Dv∧0≤ Dt∧
    ∀ {ι:A.centers→ Type*} [∀ i,Fintype (ι i)],∀ n:ℕ,
      (∀ i,Fintype.card (ι i)≤ n)→
    ∀ (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
      {φ: ∀ i,ι i→ Base→ ℝ} {K: ∀ i,ι i→ TopologicalSpace.Compacts Base}
      {τ:ℝ} {s:ℝ≥0}
      {c: ∀ i j,zau za8 0
        (A.zaj i F) (A.za3 i hF) (φ i j) (K i j) τ s}
      {r:A.centers→ ℝ} {ρ R:ℝ} {reference:A.centers→ SM.Base→ Tensor}
      (d: ∀ i j,zbM (c i j) (r i) ρ R (reference i)),
      ∀ C J:ℕ→ ℝ,
      (∀ i j,(c i j).C=C∧(c i j).J=J∧ ∀ k,(c i j).D k=0)→
      ∀ hρ:0 < ρ,0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      (∀ i j,(zad (K i j):Set SM.Base) ⊆
        (zad (A.zan i):Set SM.Base))→
      ∀ B:ℝ,1≤ B→ ρ⁻¹≤ B→
      (∀ i j,(d i j).budgets.inv (m+q+1)≤ B∧(d i j).budgets.forms (m+q+1)≤ B∧
        (d i j).budgets.psi (m+q+1)≤ B)→
      ∀ N:ℕ→ ℝ,(∀ k,0≤ N k)→
      (∀ i j,(d i j).budgets.normal (m+q+1)≤ N (m+q+1))→
      ∀ δ:ℝ,0≤ δ→ ∀ u: ∀ x:M,CT x,
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (u x))→
      (∀ i,zbx.zaW univ (reference i) (r i) (A.zaw i u))→
      (∀ i,WE.WB univ s (m+q+1) B (A.zaw i u))→
      A.WB τ m
        (Dv*(n:ℝ)*max 1 (zin C J N q m)*(E*B^p)*(δ*τ))
        (A.zjT d hρ δ q u)∧
      A.TW τ m
        (Dt*(n:ℝ)*(τ/s)^(q+1)*max 1 (zmY C J N q m)*(E*B^p)*(δ*τ))
        (zbN F (sC.symm ∘ A.zjT d hρ δ q u)):=by
  classical
  obtain ⟨p,E,hE,hfree⟩:=ZJW q m
  obtain ⟨Dv,hDv,hv⟩:=A.ztf (V:=RM.RVec 4) m
  obtain ⟨Dt,hDt,ht⟩:=A.zk3 m
  refine ⟨p,E,Dv,Dt,hE,hDv,hDt,?_⟩
  intro ι _ n hn F hF φ K τ s c r ρ R reference d C J hc hρ hτ hs hτs hs1 hK B hB hρB hb N hN hnormal δ hδ u hu hball hbu
  let f:=fun i=>zgX (d i) hρ δ q (A.zaw i u)
  have hf (i):ContDiff ℝ ∞ (f i):=(zoA (d i) hρ δ q _).1
  have hsp (i):tsupport (f i) ⊆ (zad (A.zan i):Set SM.Base):=by
    intro x hx
    obtain ⟨j,hj⟩:=mem_iUnion.mp ((zoA (d i) hρ δ q _).2 hx)
    exact hK i j hj
  have hi (i):=hfree (d i) C J (hc i) hρ hτ hs hτs hs1 B hB hρB (hb i) N hN (hnormal i)
    δ hδ (A.zaw i u) (A.zkg i hu) (hball i) (hbu i)
  have hn' (i):(Fintype.card (ι i):ℝ)≤ n:=Nat.cast_le.mpr (hn i)
  have hEB:0≤ E*B^p:=mul_nonneg (zero_le_one.trans hE) (pow_nonneg (zero_le_one.trans hB) _)
  have hdt:0≤ δ*τ:=mul_nonneg hδ hτ.le
  have hη:0≤ (τ/s)^(q+1):=pow_nonneg (div_nonneg hτ.le hs.le) _
  have hsize (i):WE.WB univ τ m
      ((n:ℝ)*max 1 (zin C J N q m)*(E*B^p)*(δ*τ)) (f i):=by
    apply (hi i).1.mono_const
    apply mul_le_mul_of_nonneg_right _ hdt
    apply mul_le_mul_of_nonneg_right _ hEB
    calc
      _≤ (Fintype.card (ι i):ℝ)*max 1 (zin C J N q m):=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)
      _≤ _:=mul_le_mul_of_nonneg_right (hn' i) (zero_le_one.trans (le_max_left _ _))
  have hres (i):WE.WB univ τ m
      ((n:ℝ)*(τ/s)^(q+1)*max 1 (zmY C J N q m)*(E*B^p)*(δ*τ))
      (RM.zbA (sC ∘ A.zab i F) (f i)):=by
    have hh:=(hi i).2
    simp only [zpW,A.zei] at hh
    apply hh.mono_const
    apply mul_le_mul_of_nonneg_right _ hdt
    apply mul_le_mul_of_nonneg_right _ hEB
    calc
      _≤ (Fintype.card (ι i):ℝ)*(τ/s)^(q+1)*max 1 (zmY C J N q m):=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_nonneg (Nat.cast_nonneg _) hη)
      _≤ _:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hn' i) hη)
        (zero_le_one.trans (le_max_left _ _))
  rw [A.ZxE d hρ δ q u hK]
  constructor
  · have hh:=hv f τ ((n:ℝ)*max 1 (zin C J N q m)*(E*B^p)*(δ*τ))
      hτ (hτs.trans hs1) (by positivity) hf hsize
    convert hh using 1
    ring
  · rw [A.zD4 hF f hf hsp]
    have hh:=ht _ τ ((n:ℝ)*(τ/s)^(q+1)*max 1 (zmY C J N q m)*(E*B^p)*(δ*τ))
      hτ (hτs.trans hs1) (by positivity)
      (fun i=>contDiffOn_univ.mp (RM.zgJ isOpen_univ
        (sC.contDiff.comp (A.zbl i hF)).contDiffOn (hf i).contDiffOn)) hres
    convert hh using 1
    ring
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae RM
local instance Xxl:NormedAddCommGroup TF:=inferInstance
local instance Xxm:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xxj: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xxk: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xxn (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xxo (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZJT (q:ℕ) (C J N B:ℕ→ ℝ→ ℝ)
    (hC: ∀ m,zar (C m)) (hJ: ∀ m,zar (J m))
    (hN: ∀ m,zar (N m)) (hB: ∀ m,zar (B m))
    (hC1: ∀ m x,1≤ x→ 1≤ C m x) (hB1: ∀ m x,1≤ x→ 1≤ B m x):
    ∃ α β:ℕ→ ℝ→ ℝ,(∀ m,zar (α m))∧
      (∀ m,zar (β m))∧
    ∀ x:ℝ,1≤ x→ ∀ {ι:A.centers→ Type*} [∀ i,Fintype (ι i)]
      (n:ℕ),(∀ i,Fintype.card (ι i)≤ n)→
      ∀ (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
      {φ: ∀ i,ι i→ Base→ ℝ} {K: ∀ i,ι i→ TopologicalSpace.Compacts Base}
      {τ:ℝ} {s:ℝ≥0}
      {c: ∀ i j,zau za8 0
        (A.zaj i F) (A.za3 i hF) (φ i j) (K i j) τ s}
      {r:A.centers→ ℝ} {ρ R:ℝ} {reference:A.centers→ SM.Base→ Tensor}
      (d: ∀ i j,zbM (c i j) (r i) ρ R (reference i)),
      (∀ i j,(c i j).C=(fun m=>C m x)∧
        (c i j).J=(fun m=>J m x)∧ ∀ m,(c i j).D m=0)→
      ∀ hρ:0 < ρ,0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      (∀ i j,(zad (K i j):Set SM.Base) ⊆
        (zad (A.zan i):Set SM.Base))→
      (∀ m,ρ⁻¹≤ B m x)→
      (∀ i j m,(d i j).budgets.inv m≤ B m x∧(d i j).budgets.forms m≤ B m x∧
        (d i j).budgets.psi m≤ B m x∧(d i j).budgets.normal m≤ N m x)→
      ∀ δ:ℝ,0≤ δ→ ∀ u: ∀ y:M,CT y,
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun y=>TotalSpace.mk' TF y (u y))→
      (∀ i,zbx.zaW univ (reference i) (r i) (A.zaw i u))→
      (∀ i m,WE.WB univ s m (B m x) (A.zaw i u))→
      ∀ m,A.WB τ m (α m x*(n:ℝ)*(δ*τ))
          (A.zjT d hρ δ q u)∧
        A.TW τ m ((τ/s)^(q+1)*(β m x*(n:ℝ)*(δ*τ)))
          (zbN F (sC.symm ∘ A.zjT d hρ δ q u)):=by
  classical
  choose p E Dv Dt hE hDv hDt hfree using fun m=>A.ZJ1 q m
  let α:=fun m x=>Dv m*max 1 (zin (fun j=>C j x) (fun j=>J j x)
    (fun j=>N j x) q m)*(E m*(B (m+q+1) x)^(p m))
  let β:=fun m x=>Dt m*max 1 (zmY (fun j=>C j x) (fun j=>J j x)
    (fun j=>N j x) q m)*(E m*(B (m+q+1) x)^(p m))
  have hα (m:ℕ):zar (α m):=
    ((za4 (hDv m)).mul
      ((za4 zero_le_one).max
        (Zaa C J N hC hJ hN hC1 q m))).mul
          ((za4 (zero_le_one.trans (hE m))).mul ((hB (m+q+1)).pow (p m)))
  have hβ (m:ℕ):zar (β m):=
    ((za4 (hDt m)).mul
      ((za4 zero_le_one).max
        (ZET C J N hC hJ hN hC1 q m))).mul
          ((za4 (zero_le_one.trans (hE m))).mul ((hB (m+q+1)).pow (p m)))
  refine ⟨α,β,hα,hβ,?_⟩
  intro x hx ι _ n hn F hF φ K τ s c r ρ R reference d hc hρ hτ hs hτs hs1 hK hρB hb
    δ hδ u hu hball hbu m
  have hN0 (l:ℕ):0≤ N l x:=by
    obtain ⟨_,_,_,hh⟩:=hN l
    exact (hh x hx).1
  have hh:=hfree m n hn F hF d (fun l=>C l x) (fun l=>J l x) hc hρ hτ hs hτs hs1
    hK (B (m+q+1) x) (hB1 _ x hx) (hρB _)
    (fun i j=>⟨(hb i j _).1,(hb i j _).2.1,(hb i j _).2.2.1⟩)
    (fun l=>N l x) hN0 (fun i j=>(hb i j _).2.2.2)
    δ hδ u hu hball (fun i=>hbu i _)
  constructor
  · convert hh.1 using 1
    dsimp [α]
    ring
  · convert hh.2 using 1
    dsimp [β]
    ring
end SmoothingAtlas
end SR.FS
end
section
open Set
open scoped ContDiff
namespace SR.zae
open RM zbx WE
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma XjL (L:ℕ) (p:ℕ→ ℕ) (C:ℕ→ ℝ)
    (G H:ℕ→ ℝ→ ℝ) (hC: ∀ m,0≤ C m)
    (hG: ∀ m,zar (G m)) (hH: ∀ m,zar (H m)) (n:ℕ):
    ∃ d:ℕ,∃ A:ℝ,1≤ A∧ ∀ x:ℝ,1≤ x→
    ∀ {U:Set E},UniqueDiffOn ℝ U→ ∀ {s:ℝ},0≤ s→
    ∀ {reference f:E→ F} {r0 r1:ℝ},r0 < r1→
    ∀ {T:ℝ→ (E→ F)→ E→ F},
      zdd U s reference r1 L T
        (zek p C (fun m=>G m x))
        (zek p C (fun m=>G m x))→
      (∀ m,1≤ H m x)→ ContDiffOn ℝ ∞ f U→
      (∀ y∈ U,‖f y-reference y‖ ≤ r0)→
      (∀ m,WB U s m (H m x) f)→
      0 < min 1 ((r1-r0)/(2*(A*x^d)))∧
      ∀ η:ℝ,0 < η→ η≤ min 1 ((r1-r0)/(2*(A*x^d)))→
      ∀ j≤ n,ContDiffOn ℝ ∞ (trial f T η j) U∧
        zaW U reference r1 (trial f T η j)∧
        (∀ m,WB U s m (zxn L p C G H j m x) (trial f T η j))∧
        (∀ m,WB U s m (zFI L p C G H j m x*η^(j+1))
          (trial f T η j+T η (trial f T η j)-f)):=by
  obtain ⟨d,A,hA,hvalue⟩:=ZcN L p C G H hC hG hH n
  refine ⟨d,A,hA,?_⟩
  intro x hx U hU s hs reference f r0 r1 hgap T hT hH1 hf hnear hnorm
  exact zXi hU hs hgap hT hH1 hf hnear hnorm n
    (mul_pos (zero_lt_one.trans_le hA) (pow_pos (zero_lt_one.trans_le hx) d)) (hvalue x hx)
end SR.zae
end
section
open Set
open scoped ContDiff BigOperators
namespace SR.zbx
open WE
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma zdd.Zaz {U:Set E} {s r:ℝ} {reference:E→ F}
    {L:ℕ} {T:ℝ→ (E→ F)→ E→ F} {B K B' K':ℕ→ ℝ→ ℝ}
    (h:zdd U s reference r L T B K)
    (hB: ∀ m C,1≤ C→ B m C≤ B' m C)
    (hK: ∀ m C,1≤ C→ K m C≤ K' m C):
    zdd U s reference r L T B' K':=by
  refine ⟨fun m C hC=>(h.B_pos m C hC).trans (hB m C hC),
    fun m C hC=>(h.K_pos m C hC).trans (hK m C hC),h.smooth,?_,?_⟩
  · intro η hη hη1 m C f hC hf hb hnorm
    exact (h.value η hη hη1 m C f hC hf hb hnorm).mono_const
      (mul_le_mul_of_nonneg_left (hB m C hC) hη.le)
  · intro η hη hη1 m C D f g hC hD hf hg hbf hbg hnf hng hnd
    exact (h.difference η hη hη1 m C D f g hC hD hf hg hbf hbg hnf hng hnd).mono_const
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hK m C hC) hη.le) hD)
end SR.zbx
namespace SR.zae
open WE zbx
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma ZcJ {ι:Type*} (a:Finset ι)
    (p:ℕ→ ℕ) (C G:ℕ→ ℝ) (m:ℕ) (A:ℝ)
    (hC:0≤ C m) (hG:1≤ G m) (ha:(a.card:ℝ)≤ G m):
    1 + ∑ _i∈ a,zek p C G m A≤
      zek (fun m=>p m+1) (fun m=>1+C m) G m A:=by
  classical
  let u:=G m+max 1 A
  have hu:1≤ u:=hG.trans
    (le_add_of_nonneg_right (zero_le_one.trans (le_max_left 1 A)))
  have hau:(a.card:ℝ)≤ u:=ha.trans
    (le_add_of_nonneg_right (zero_le_one.trans (le_max_left 1 A)))
  have hp:0≤ C m*u^(p m):=mul_nonneg hC (pow_nonneg (zero_le_one.trans hu) _)
  have hone:1≤ u^(p m+1):=one_le_pow₀ hu
  simp only [zek,Finset.sum_const,nsmul_eq_mul]
  change 1+(a.card:ℝ)*(C m*u^(p m))≤ (1+C m)*u^(p m+1)
  calc
    _≤ 1+u*(C m*u^(p m)):=by linarith [mul_le_mul_of_nonneg_right hau hp]
    _=1+C m*u^(p m+1):=by rw [pow_succ]; ring
    _≤ u^(p m+1)+C m*u^(p m+1):=by linarith
    _=_:=by ring
lemma ZJ5 {ι:Type*} {U:Set E}
    (hU:UniqueDiffOn ℝ U) {s:ℝ} (hs:0≤ s)
    {reference:E→ F} {r:ℝ} {L:ℕ} (a:Finset ι)
    (T:ι→ ℝ→ (E→ F)→ E→ F) (p:ℕ→ ℕ) (C G:ℕ→ ℝ)
    (hC: ∀ m,0≤ C m) (hG: ∀ m,1≤ G m)
    (ha: ∀ m,(a.card:ℝ)≤ G m)
    (hT: ∀ i∈ a,zdd U s reference r L (T i)
      (zek p C G) (zek p C G)):
    zdd U s reference r L (fun η f x=> ∑ i∈ a,T i η f x)
      (zek (fun m=>p m+1) (fun m=>1+C m) G)
      (zek (fun m=>p m+1) (fun m=>1+C m) G):=by
  apply (zdd.finset_sum hU hs a T (fun _=>zek p C G)
    (fun _=>zek p C G) hT).Zaz
  · intro m A _
    exact ZcJ a p C G m A (hC m) (hG m) (ha m)
  · intro m A _
    exact ZcJ a p C G m A (hC m) (hG m) (ha m)
end SR.zae
end
section
namespace SR.zae
open RM
public def zs5 (L:ℕ) (G D E:ℕ→ ℝ) (m:ℕ):ℝ:=
  1+G m+D (m+L)+E m
lemma ZcK (p:ℕ) {C G D E A:ℝ}
    (hC:0≤ C) (hG:1≤ G) (hD:1≤ D) (hE:0≤ E) (hA:1≤ A):
    max 1 (E*(C*(G+max 1 (D*A))^p)*D)≤
      (1+C)*(1+G+D+E+max 1 A)^(2*p+2):=by
  let u:=1+G+D+E+max 1 A
  have hG0:0≤ G:=zero_le_one.trans hG
  have hD0:0≤ D:=zero_le_one.trans hD
  have hA0:0≤ A:=zero_le_one.trans hA
  have hDA:1≤ D*A:=one_le_mul_of_one_le_of_one_le hD hA
  have hu:1≤ u:=by dsimp [u]; rw [max_eq_right hA]; linarith
  have hGD:G+D≤ u:=by dsimp [u]; rw [max_eq_right hA]; linarith
  have hDu:D≤ u:=by dsimp [u]; rw [max_eq_right hA]; linarith
  have hEu:E≤ u:=by dsimp [u]; rw [max_eq_right hA]; linarith
  have hAu:A≤ u:=by dsimp [u]; rw [max_eq_right hA]; linarith
  have hbase:G+max 1 (D*A)≤ u^2:=by
    rw [max_eq_right hDA]
    calc
      G+D*A≤ (G+D)*A:=by nlinarith
      _≤ u*u:=mul_le_mul hGD hAu hA0 (zero_le_one.trans hu)
      _=u^2:=by ring
  have hp:(G+max 1 (D*A))^p≤ (u^2)^p:=
    pow_le_pow_left₀ (by positivity) hbase p
  have hED:E*D≤ u^2:=by
    simpa only [pow_two] using mul_le_mul hEu hDu hD0 (zero_le_one.trans hu)
  have hb:E*(C*(G+max 1 (D*A))^p)*D≤ C*u^(2*p+2):=by
    calc
      _=C*(E*D)*(G+max 1 (D*A))^p:=by ring
      _≤ C*(u^2)*(u^2)^p:=mul_le_mul
        (mul_le_mul_of_nonneg_left hED hC) hp (by positivity) (by positivity)
      _=C*u^(2*p+2):=by rw [← pow_mul,mul_assoc,← pow_add,Nat.add_comm 2 (2*p)]
  have hone:1≤ u^(2*p+2):=one_le_pow₀ hu
  apply max_le
  · nlinarith [pow_nonneg (zero_le_one.trans hu) (2*p+2)]
  · exact hb.trans (by nlinarith [pow_nonneg (zero_le_one.trans hu) (2*p+2)])
lemma ZJN (p:ℕ) {C G D E A:ℝ}
    (hC:0≤ C) (hG:1≤ G) (hD:1≤ D) (hE:0≤ E) (hA:1≤ A):
    max 1 (E*(C*(G+max 1 (D*A))^p))≤
      (1+C)*(1+G+D+E+max 1 A)^(2*p+2):=by
  have h:E*(C*(G+max 1 (D*A))^p)≤ E*(C*(G+max 1 (D*A))^p)*D:=by
    exact le_mul_of_one_le_right (by positivity) hD
  exact (max_le_max_left 1 h).trans
    (ZcK p hC hG hD hE hA)
lemma ZVa (L:ℕ) (G D E:ℕ→ ℝ→ ℝ)
    (hG: ∀ m,zar (G m)) (hD: ∀ m,zar (D m))
    (hE: ∀ m,zar (E m)) (m:ℕ):
    zar (fun x=>zs5 L
      (fun r=>G r x) (fun r=>D r x) (fun r=>E r x) m):=
  (((za4 zero_le_one).add (hG m)).add (hD (m+L))).add (hE m)
end SR.zae
end
section
open scoped ContDiff Manifold Topology
namespace SR.FS
open Set Manifold Bundle zae WE zbx
open JP (Base)
local instance XiO:NormedAddCommGroup TF:=inferInstance
local instance XiP:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XiM: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XiN: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XiQ (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XiR (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZkM
    (reference: ∀ x:M,CT x)
    (href:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (reference x)))
    (L:ℕ) (B K:ℕ→ ℝ→ ℝ)
    (hB: ∀ m C,1≤ C→ 1≤ B m C) (hK: ∀ m C,1≤ C→ 1≤ K m C)
    (D E:ℕ→ ℝ) (hD: ∀ m,1≤ D m) (hE: ∀ m,0≤ E m)
    (hd: ∀ m (i:A.centers) (f:Base→ A.centers→ TF) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContDiff ℝ ∞ f→ SR.WE.WB univ s m C f→
      SR.WE.WB univ s m (D m*C) (A.zaw i (A.zdt f)))
    (he: ∀ m (f:A.centers→ SM.Base→ Tensor) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ (∀ i,ContDiff ℝ ∞ (f i))→
      (∀ i,SR.WE.WB univ s m C (f i))→
      A.TW s m (E m*C) (A.zba f)):
    ∀ r:ℝ,0≤ r→
      (∀ f:Base→ A.centers→ TF,ContDiff ℝ ∞ f→
        zaW univ (A.zaC reference) r f→ ∀ i:A.centers,
        zaW univ (A.zaw i reference) (A.zeR*r)
          (A.zaw i (A.zdt f)))∧ ∃ β κ:ℕ→ ℝ→ ℝ,
      β=(fun m C=>max 1 (E m * B m (D (m+L)*C)))∧
      κ=(fun m C=>max 1 (E m * K m (D (m+L)*C) * D (m+L)))∧
      ∀ {s:ℝ},0 < s→ s≤ 1→ ∀ η:ℝ,0 < η→
      ∀ μ:A.centers→ (SM.Base→ Tensor)→ SM.Base→ Tensor,
      (∀ i f,ContDiff ℝ ∞ f→ zaW univ (A.zaw i reference) (A.zeR*r) f→
        ContDiff ℝ ∞ (μ i f))→
      (∀ i m C f,1≤ C→ ContDiff ℝ ∞ f→
        zaW univ (A.zaw i reference) (A.zeR*r) f→
        SR.WE.WB univ s (m+L) C f→ SR.WE.WB univ s m (η * B m C) (μ i f))→
      (∀ i m C D f g,1≤ C→ 0≤ D→ ContDiff ℝ ∞ f→ ContDiff ℝ ∞ g→
        zaW univ (A.zaw i reference) (A.zeR*r) f→
        zaW univ (A.zaw i reference) (A.zeR*r) g→
        SR.WE.WB univ s (m+L) C f→ SR.WE.WB univ s (m+L) C g→
        SR.WE.WB univ s (m+L) D (f-g)→
        SR.WE.WB univ s m (K m C * η * D) (μ i f - μ i g))→
      zdd univ s (A.zaC reference) r L
        (zee η (A.zfy (A.zgj μ))) β κ:=by
  classical
  have hball:=A.zPR
  intro r hr
  let β:ℕ→ ℝ→ ℝ:=fun m C=>max 1 (E m * B m (D (m+L)*C))
  let κ:ℕ→ ℝ→ ℝ:=fun m C=>max 1 (E m * K m (D (m+L)*C) * D (m+L))
  refine ⟨(fun f hf hb i=>hball reference href f r hr hf hb i),β,κ,rfl,rfl,?_⟩
  intro s hs hs1 η hη μ hsm hv hdiff
  have hb0 (f:Base→ A.centers→ TF) (hf:ContDiff ℝ ∞ f)
      (hb:zaW univ (A.zaC reference) r f) (i:A.centers):=
    hball reference href f r hr hf hb i
  have hf0 (f:Base→ A.centers→ TF) (hf:ContDiff ℝ ∞ f) (i:A.centers):=
    A.zkg i (A.zxX hf)
  have hms (f:Base→ A.centers→ TF) (hf:ContDiff ℝ ∞ f)
      (hb:zaW univ (A.zaC reference) r f):
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (A.zgj μ (A.zdt f) x)):=
    A.zmn (fun i=>hsm i _ (hf0 f hf i) (hb0 f hf hb i))
  apply zxz uniqueDiffOn_univ hη
  · exact fun m C _=>le_max_left _ _
  · exact fun m C _=>le_max_left _ _
  · intro f hf hb
    exact (A.zop (hms f (contDiffOn_univ.mp hf) hb)).contDiffOn
  · intro m C f hC hf hb hbf
    have hfs:=contDiffOn_univ.mp hf
    have hDC:1≤ D (m+L)*C:=one_le_mul_of_one_le_of_one_le (hD _) hC
    have hl (i:A.centers):=hv i m (D (m+L)*C) _ hDC (hf0 f hfs i) (hb0 f hfs hb i)
      (hd (m+L) i f s C hs hs1 (zero_le_one.trans hC) hfs hbf)
    have hg:=he m (fun i=>μ i (A.zaw i (A.zdt f))) s
      (η * B m (D (m+L)*C)) hs hs1 (mul_nonneg hη.le (zero_le_one.trans (hB _ _ hDC)))
      (fun i=>hsm i _ (hf0 f hfs i) (hb0 f hfs hb i)) hl
    have henc:=A.zk1 (hms f hfs hb) hs
      (mul_nonneg (hE m) (mul_nonneg hη.le (zero_le_one.trans (hB _ _ hDC)))) hg
    apply henc.mono_const
    calc
      _=η * (E m * B m (D (m+L)*C)):=by ring
      _≤ η * β m C:=mul_le_mul_of_nonneg_left (le_max_right _ _) hη.le
  · intro m C D' f g hC hD' hf hg hbf hbg hbf' hbg' hfg
    have hfs:=contDiffOn_univ.mp hf
    have hgs:=contDiffOn_univ.mp hg
    have hDC:1≤ D (m+L)*C:=one_le_mul_of_one_le_of_one_le (hD _) hC
    have hl (i:A.centers):=hdiff i m (D (m+L)*C) (D (m+L)*D') _ _ hDC
      (mul_nonneg (zero_le_one.trans (hD _)) hD') (hf0 f hfs i) (hf0 g hgs i)
      (hb0 f hfs hbf i) (hb0 g hgs hbg i)
      (hd (m+L) i f s C hs hs1 (zero_le_one.trans hC) hfs hbf')
      (hd (m+L) i g s C hs hs1 (zero_le_one.trans hC) hgs hbg')
      (by rw [← A.zPM]; exact
        hd (m+L) i (f-g) s D' hs hs1 hD' (hfs.sub hgs) hfg)
    have hnon:0≤ K m (D (m+L)*C) * η * (D (m+L)*D'):=
      mul_nonneg (mul_nonneg (zero_le_one.trans (hK _ _ hDC)) hη.le)
        (mul_nonneg (zero_le_one.trans (hD _)) hD')
    have hb:=he m (fun i=>μ i (A.zaw i (A.zdt f)) -
      μ i (A.zaw i (A.zdt g))) s _ hs hs1 hnon
      (fun i=>(hsm i _ (hf0 f hfs i) (hb0 f hfs hbf i)).sub
        (hsm i _ (hf0 g hgs i) (hb0 g hgs hbg i))) hl
    rw [← A.zRm μ] at hb
    have hsec:=(hms f hfs hbf).sub_section (hms g hgs hbg)
    have henc:=A.zk1 hsec hs (mul_nonneg (hE m) hnon) hb
    rw [A.zq4] at henc
    apply henc.mono_const
    calc
      _=(E m * K m (D (m+L)*C) * D (m+L)) * η * D':=by ring
      _≤ κ m C * η * D':=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hη.le) hD'
end SmoothingAtlas
end SR.FS
end
section
open scoped ContDiff Manifold Topology
namespace SR.FS
open Set Manifold Bundle zae WE zbx
open JP (Base)
local instance XwL:NormedAddCommGroup TF:=inferInstance
local instance XwM:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XwJ: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XwK: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XwN (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XwO (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZkN
    (reference: ∀ x:M,CT x)
    (href:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (reference x)))
    (L:ℕ) (p:ℕ→ ℕ) (c G:ℕ→ ℝ)
    (hc: ∀ m,1≤ c m) (hG: ∀ m,1≤ G m)
    (D E:ℕ→ ℝ) (hD: ∀ m,1≤ D m) (hE: ∀ m,0≤ E m)
    (hd: ∀ m (i:A.centers) (f:Base→ A.centers→ TF) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContDiff ℝ ∞ f→ SR.WE.WB univ s m C f→
      SR.WE.WB univ s m (D m*C) (A.zaw i (A.zdt f)))
    (he: ∀ m (f:A.centers→ SM.Base→ Tensor) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ (∀ i,ContDiff ℝ ∞ (f i))→
      (∀ i,SR.WE.WB univ s m C (f i))→
      A.TW s m (E m*C) (A.zba f)):
    ∀ r:ℝ,0≤ r→
      (∀ f:Base→ A.centers→ TF,ContDiff ℝ ∞ f→
        zaW univ (A.zaC reference) r f→ ∀ i:A.centers,
        zaW univ (A.zaw i reference) (A.zeR*r)
          (A.zaw i (A.zdt f)))∧
      ∀ {s:ℝ},0 < s→ s≤ 1→ ∀ η:ℝ,0 < η→
      ∀ μ:A.centers→ (SM.Base→ Tensor)→ SM.Base→ Tensor,
      (∀ i f,ContDiff ℝ ∞ f→ zaW univ (A.zaw i reference) (A.zeR*r) f→
        ContDiff ℝ ∞ (μ i f))→
      (∀ i m C f,1≤ C→ ContDiff ℝ ∞ f→
        zaW univ (A.zaw i reference) (A.zeR*r) f→
        SR.WE.WB univ s (m+L) C f→ SR.WE.WB univ s m (η * zek p c G m C) (μ i f))→
      (∀ i m C D f g,1≤ C→ 0≤ D→ ContDiff ℝ ∞ f→ ContDiff ℝ ∞ g→
        zaW univ (A.zaw i reference) (A.zeR*r) f→
        zaW univ (A.zaw i reference) (A.zeR*r) g→
        SR.WE.WB univ s (m+L) C f→ SR.WE.WB univ s (m+L) C g→
        SR.WE.WB univ s (m+L) D (f-g)→
        SR.WE.WB univ s m (zek p c G m C * η * D) (μ i f - μ i g))→
      zdd univ s (A.zaC reference) r L
        (zee η (A.zfy (A.zgj μ)))
        (zek (fun m=>2*p m+2) (fun m=>1+c m)
          (zs5 L G D E))
        (zek (fun m=>2*p m+2) (fun m=>1+c m)
          (zs5 L G D E)):=by
  have hB (m:ℕ) (C:ℝ) (_hC:1≤ C):1≤ zek p c G m C:=by
    apply one_le_mul_of_one_le_of_one_le (hc m)
    apply one_le_pow₀
    exact (hG m).trans (le_add_of_nonneg_right (zero_le_one.trans (le_max_left 1 C)))
  intro r hr
  obtain ⟨hball,β,κ,hβ,hκ,hm⟩:=A.ZkM reference href L
    (zek p c G) (zek p c G) hB hB D E hD hE hd he r hr
  subst β κ
  refine ⟨hball,?_⟩
  intro s hs hs1 η hη μ hsm hv hdiff
  apply (hm hs hs1 η hη μ hsm hv hdiff).Zaz
  · intro m C hC
    simpa only [zek,zs5] using
      ZJN (p m) (zero_le_one.trans (hc m))
        (hG m) (hD (m+L)) (hE m) hC
  · intro m C hC
    simpa only [zek,zs5] using
      ZcK (p m) (zero_le_one.trans (hc m))
        (hG m) (hD (m+L)) (hE m) hC
end SmoothingAtlas
end SR.FS
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR.SM
open JP
variable {n:ℕ} {G:Field n} {U:Set Base}
lemma ZIa (τ:ℝ) (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    (V:zah (F:=Ambient n) K) (q:ℕ):
    (zkP τ hG h K hKU 0 V q:Field n)=zbR τ G V (fun _=>0) q:=by
  induction q with
  | zero=>rfl
  | succ q ih=>
    have he:(fun p=>zfj τ G
        (zkP τ hG h K hKU 0 V q) p)=
        residual τ G (fun _=>0) (zbR τ G V (fun _=>0) q):=by
      rw [ih]
      funext p
      simp only [residual,sub_zero]
    funext p
    change (zkP τ hG h K hKU 0 V q) p -
      zeu τ G (fun _=>0)
        (fun y=>zfj τ G (zkP τ hG h K hKU 0 V q) y + 0 - 0) p=_
    simp only [add_zero,sub_zero,he]
    rw [show (zkP τ hG h K hKU 0 V q) p=
      zbR τ G V (fun _=>0) q p from congrFun ih p]
    rfl
lemma ZH7 (τ:ℝ) (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    (V:zah (F:=Ambient n) K) (q:ℕ):
    (zfL τ hG h K hKU 0 q V:Field n)=zbR τ G V (fun _=>0) q:=by
  rw [zFq]
  exact ZIa τ hG h K hKU V q
end SR.SM
namespace SR.RM
open SM
open JP (zah)
variable {F:RField 4} {U:Set Base}
lemma ZGw (δ τ:ℝ) (hF:ContDiff ℝ ∞ F) (h:zb6 F U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    (q:ℕ) (b:zah (F:=ℝ) K) (v w p:Base):
    zh4 δ τ hF h K hKU 0 q b v w p=
      zob δ τ F b q v w p:=by
  have he:=ZH7 τ (zfV hF) (h.zet hF)
    K hKU (zfP δ τ hF h K hKU b) q
  change δ⁻¹ ^ 2 *
    (zav.zca
      (zcv τ (zfL τ (zfV hF) (h.zet hF)
        K hKU 0 q (zfP δ τ hF h K hKU b)) v p)
      (zcv τ (zfL τ (zfV hF) (h.zet hF)
        K hKU 0 q (zfP δ τ hF h K hKU b)) w p) -
      zav.zca (zfm τ (zc1 δ τ b F) v p)
        (zfm τ (zc1 δ τ b F) w p))=_
  rw [he]
  simp only [zob,zhQ,inv_pow]
  rfl
end SR.RM
namespace SR.JP.Perturbation.zau
open zae RM
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {s:ℝ≥0}
    (c:zau P 0 G hG φ K τ s)
lemma ZG5:c.operator=0:=
  zuH c.openO c.openU P c.smoothP hG c.mapsG K c.supportU
    c.smoothPhase τ c.e c.smoothForward c.smoothInverse c.supportChart
lemma ZEW (δ:ℝ) (q:ℕ)
    (b:zah (F:=ℝ) c.zbG):
    c.zw1 δ q b=zhP δ τ c.realMap b q:=by
  funext y k
  unfold zw1
  rw [c.ZG5]
  exact ZGw δ τ c.smoothMap c.zmd c.zbG
    (zgG c.e (zad K) c.supportChart) q b (zbV k) (zbW k) y
lemma Zn2 (δ:ℝ) (q:ℕ)
    (b:zah (F:=ℝ) c.zbG) (x:SM.Base):
    c.zh0 δ q b x=c.e.source.indicator
      (fun p=>zcS c.e p (zhP δ τ c.realMap b q (c.e p))) x:=by
  have hz:c.zeI δ q b=0:=by
    ext y k
    change zfo (P k) δ 0 G φ (c.zed δ q b) τ 0 y=0
    simp [zfo,zeK,conjugated]
  change c.zhk δ q b x + (zuV pI K (c.zeI δ q b)) x=_
  rw [hz]
  change c.zhk δ q b x + (0:Tensor)=_
  rw [add_zero,zMl,c.ZEW]
end SR.JP.Perturbation.zau
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
open zae RM zdV WE zbx
namespace zbM
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {s:ℝ≥0}
    {c:zau P 0 G hG φ K τ s}
    {r ρ R:ℝ} {reference:SM.Base→ Tensor}
lemma zMk (d:zbM c r ρ R reference) (hρ:0 < ρ)
    (hs:0 < (s:ℝ)) (δ:ℝ) (q:ℕ) {f:SM.Base→ Tensor}
    (hf:ContDiffOn ℝ ∞ f c.e.source) (hball:zaW c.e.source reference r f):
    d.mean hρ δ q f=c.e.source.indicator
      (zj0 δ s c.realMap d.cutoff d.form c.e c.e.symm q (τ/s) f):=by
  have hamp:(d.amplitude hρ f:SM.Base→ ℝ)=
      zb0 d.cutoff (coefficient d.form c.e.symm f):=
    funext (c.zs7 d.cutoff d.form d.localBounds hρ hf hball)
  funext x
  rw [mean,c.Zn2]
  simp only [hamp]
  apply congrArg (fun a:SM.Base→ Tensor=>c.e.source.indicator a x)
  funext y
  simp only [zj0,div_mul_cancel₀ τ hs.ne']
end zbM
lemma ZJX (q:ℕ):
    ∃ (p:ℕ→ ℕ) (C:ℕ→ ℝ),(∀ m,1≤ C m)∧
    ∀ {n:ℕ} {P:Fin 3→ Fin n→ Expression} {τ:ℝ}
      {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
      {K:Compacts Base} {s:ℝ≥0} (c:zau P 0 G hG φ K τ s)
      {r ρ R:ℝ} {reference:SM.Base→ Tensor}
      (d:zbM c r ρ R reference),
      ∀ hρ:0 < ρ,0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      ∀ J:ℕ→ ℝ,(∀ m,1≤ J m)→
      (∀ m,ρ⁻¹≤ J m∧d.budgets.inv (m+q+2)≤ J m∧
        d.budgets.forms (m+q+2)≤ J m∧d.budgets.psi (m+q+2)≤ J m∧
        d.budgets.mode (m+q+2)≤ J m∧d.budgets.normal (m+q+2)≤ J m∧
        d.budgets.chi m≤ J m∧d.budgets.pull m≤ J m)→
      ∀ δ:ℝ,0 < δ→
      zdd univ s reference r (q+2) (zee (τ/s) (d.mean hρ δ q))
        (zek p C J) (zek p C J):=by
  obtain ⟨p,C,hC,hm⟩:=ZKh q
  refine ⟨p,C,hC,?_⟩
  intro n P τ G hG φ K s c r ρ R reference d hρ hτ hs hτs hs1 J hJ hbounds δ hδ
  have hη:0 < τ/(s:ℝ):=div_pos hτ hs
  have hη1:τ/(s:ℝ)≤ 1:=(div_le_one₀ hs).mpr hτs
  have hl:=hm d.localBounds d.budgets hs hs1 hρ J hJ hbounds δ hδ
  apply zxz uniqueDiffOn_univ hη _ _ _ hl.B_pos hl.K_pos
  · intro f _ _
    exact (c.zh0 δ q (d.amplitude hρ f)).contDiff.contDiffOn
  · intro m A f hA hf hball hbf
    have hfs:=hf.mono (subset_univ c.e.source)
    have hb:=fun x (_hx:x∈ c.e.source)=>hball x (mem_univ x)
    have hv:=hl.value _ hη hη1 m A f hA hfs hb (hbf.zcr c.e.open_source)
    have heq:=d.zMk hρ hs δ q hfs hb
    have hv':WB c.e.source s m ((τ/s)*zek p C J m A)
        (d.mean hρ δ q f):=by
      rw [heq]
      exact hv.congr (fun x hx=>indicator_of_mem hx _)
    apply hv'.zeO c.e.open_source
      ((c.zh0 δ q (d.amplitude hρ f)).tsupport_subset.trans c.supportChart)
    exact mul_nonneg hη.le (zero_le_one.trans (hl.B_pos m A hA))
  · intro m A D f g hA hD hf hg hballf hballg hbf hbg hbd
    have hfs:=hf.mono (subset_univ c.e.source)
    have hgs:=hg.mono (subset_univ c.e.source)
    have hballf':=fun x (_hx:x∈ c.e.source)=>hballf x (mem_univ x)
    have hballg':=fun x (_hx:x∈ c.e.source)=>hballg x (mem_univ x)
    have hv:=hl.difference _ hη hη1 m A D f g hA hD hfs hgs hballf' hballg'
      (hbf.zcr c.e.open_source) (hbg.zcr c.e.open_source)
      (hbd.zcr c.e.open_source)
    have heqf:=d.zMk hρ hs δ q hfs hballf'
    have heqg:=d.zMk hρ hs δ q hgs hballg'
    have hv':WB c.e.source s m (zek p C J m A*(τ/s)*D)
        (d.mean hρ δ q f-d.mean hρ δ q g):=by
      rw [heqf,heqg]
      exact hv.congr (fun x hx=>by simp only [Pi.sub_apply,indicator_of_mem hx])
    have hsupport:tsupport (d.mean hρ δ q f-d.mean hρ δ q g) ⊆ c.e.source:=
      (tsupport_sub _ _).trans (union_subset
        ((c.zh0 δ q (d.amplitude hρ f)).tsupport_subset.trans c.supportChart)
        ((c.zh0 δ q (d.amplitude hρ g)).tsupport_subset.trans c.supportChart))
    exact hv'.zeO c.e.open_source hsupport
      (mul_nonneg (mul_nonneg (zero_le_one.trans (hl.K_pos m A hA)) hη.le) hD)
end SR.JP.Perturbation
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR.JP.Perturbation
open zae RM zdV WE zbx
lemma ZJY (q:ℕ):
    ∃ (p:ℕ→ ℕ) (C:ℕ→ ℝ),(∀ m,1≤ C m)∧
    ∀ {ι:Type*} [Fintype ι] {n:ℕ} {P:Fin 3→ Fin n→ Expression} {τ:ℝ}
      {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:ι→ Base→ ℝ}
      {K:ι→ Compacts Base} {s:ℝ≥0}
      (c: ∀ i,zau P 0 G hG (φ i) (K i) τ s)
      {r ρ R:ℝ} {reference:SM.Base→ Tensor}
      (d: ∀ i,zbM (c i) r ρ R reference),
      ∀ hρ:0 < ρ,0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      ∀ J:ℕ→ ℝ,(∀ m,1≤ J m)→ (∀ m,(Fintype.card ι:ℝ)≤ J m)→
      (∀ i m,ρ⁻¹≤ J m∧(d i).budgets.inv (m+q+2)≤ J m∧
        (d i).budgets.forms (m+q+2)≤ J m∧(d i).budgets.psi (m+q+2)≤ J m∧
        (d i).budgets.mode (m+q+2)≤ J m∧(d i).budgets.normal (m+q+2)≤ J m∧
        (d i).budgets.chi m≤ J m∧(d i).budgets.pull m≤ J m)→
      ∀ δ:ℝ,0 < δ→
      zdd univ s reference r (q+2)
        (zee (τ/s) (zez d hρ δ q))
        (zek p C J) (zek p C J):=by
  classical
  obtain ⟨p,C,hC,hm⟩:=ZJX q
  refine ⟨fun m=>p m+1,fun m=>1+C m,fun m=>by linarith [hC m],?_⟩
  intro ι _ n P τ G hG φ K s c r ρ R reference d hρ hτ hs hτs hs1 J hJ hcard hb δ hδ
  have hlocal (i:ι):=hm (c i) (d i) hρ hτ hs hτs hs1 J hJ (hb i) δ hδ
  have hfamily:=ZJ5 uniqueDiffOn_univ hs.le
    (reference:=reference) (r:=r) (L:=q+2) (Finset.univ:Finset ι)
    (fun i=>zee (τ/s) ((d i).mean hρ δ q)) p C J
    (fun m=>zero_le_one.trans (hC m)) hJ (by simpa using hcard)
    (fun i _=>hlocal i)
  have he:zee (τ/s) (zez d hρ δ q)=
      (fun θ f x=> ∑ i∈ (Finset.univ:Finset ι),
        zee (τ/s) ((d i).mean hρ δ q) θ f x):=by
    funext θ f x k
    simp [zee,zez,Finset.mul_sum]
  rw [he]
  exact hfamily
end SR.JP.Perturbation
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
open zae RM WE zbx
public def zjZ (q:ℕ) (H B:ℕ→ ℝ) (m:ℕ):ℝ:=
  1+H m+B (m+q+2)+B m
lemma ZEy (q:ℕ) (H B:ℕ→ ℝ→ ℝ)
    (hH: ∀ m,zar (H m)) (hB: ∀ m,zar (B m))
    (m:ℕ):zar (fun x=>
      zjZ q (fun k=>H k x) (fun k=>B k x) m):=
  (((za4 zero_le_one).add (hH m)).add (hB (m+q+2))).add (hB m)
lemma ZKk (q:ℕ):
    ∃ (p:ℕ→ ℕ) (C:ℕ→ ℝ),(∀ m,1≤ C m)∧
    ∀ {ι:Type*} [Fintype ι] {n:ℕ} {P:Fin 3→ Fin n→ Expression} {τ:ℝ}
      {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:ι→ Base→ ℝ}
      {K:ι→ Compacts Base} {s:ℝ≥0}
      (c: ∀ i,zau P 0 G hG (φ i) (K i) τ s)
      {r ρ R:ℝ} {reference:SM.Base→ Tensor}
      (d: ∀ i,zbM (c i) r ρ R reference),
      ∀ hρ:0 < ρ,0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      ∀ H B:ℕ→ ℝ,(∀ m,1≤ H m)→ (∀ m,0≤ B m)→
      (∀ m,(Fintype.card ι:ℝ)≤ H m∧ρ⁻¹≤ H m)→
      (∀ i m,(d i).budgets.inv m≤ B m∧(d i).budgets.chi m≤ B m∧
        (d i).budgets.forms m≤ B m∧(d i).budgets.pull m≤ B m∧
        (d i).budgets.psi m≤ B m∧(d i).budgets.normal m≤ B m∧
        (d i).budgets.mode m≤ B m)→
      ∀ δ:ℝ,0 < δ→ zdd univ s reference r (q+2)
        (zee (τ/s) (zez d hρ δ q))
        (zek p C (zjZ q H B))
        (zek p C (zjZ q H B)):=by
  obtain ⟨p,C,hC,hmean⟩:=ZJY q
  refine ⟨p,C,hC,?_⟩
  intro ι _ n P τ G hG φ K s c r ρ R reference d hρ hτ hs hτs hs1 H B hH hB hHB hb δ hδ
  have henv (m:ℕ):1≤ zjZ q H B m∧
      H m≤ zjZ q H B m∧
      B (m+q+2)≤ zjZ q H B m∧
      B m≤ zjZ q H B m:=by
    dsimp [zjZ]
    have h₀:=hB m
    have h₁:=hB (m+q+2)
    have h₂:=hH m
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> linarith
  apply hmean c d hρ hτ hs hτs hs1 (zjZ q H B)
    (fun m=>(henv m).1) (fun m=>(hHB m).1.trans (henv m).2.1) _ δ hδ
  intro i m
  obtain ⟨hi,hχ,hQ,hpull,hψ,hn,hm⟩:=hb i (m+q+2)
  obtain ⟨_,hχ₀,_,hpull₀,_,_,_⟩:=hb i m
  exact ⟨(hHB m).2.trans (henv m).2.1,
    hi.trans (henv m).2.2.1,hQ.trans (henv m).2.2.1,
    hψ.trans (henv m).2.2.1,hm.trans (henv m).2.2.1,
    hn.trans (henv m).2.2.1,hχ₀.trans (henv m).2.2.2,hpull₀.trans (henv m).2.2.2⟩
end SR.JP.Perturbation
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae WE zbx
local instance Xw9:NormedAddCommGroup TF:=inferInstance
local instance Xxa:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xw7: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xw8: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xxb (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xxc (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZJ2 (q:ℕ):
    ∃ (p:ℕ→ ℕ) (C D E:ℕ→ ℝ),
      (∀ m,1≤ C m)∧(∀ m,1≤ D m)∧(∀ m,0≤ E m)∧
    ∀ (reference: ∀ x:M,CT x),
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (reference x))→
    ∀ r:ℝ,0≤ r→ ∀ {ι:A.centers→ Type*} [∀ i,Fintype (ι i)]
      {n:A.centers→ ℕ} {P: ∀ i,Fin 3→ Fin (n i)→ Expression}
      {G:A.centers→ Base→ JP.Space} {hG: ∀ i,ContDiff ℝ ∞ (G i)}
      {φ: ∀ i,ι i→ Base→ ℝ} {K: ∀ i,ι i→ TopologicalSpace.Compacts Base}
      {τ:ℝ} {s:ℝ≥0}
      {c: ∀ i j,zau (P i) 0 (G i) (hG i) (φ i j) (K i j) τ s}
      {ρ R:ℝ}
      (d: ∀ i j,zbM (c i j) (A.zeR*r) ρ R (A.zaw i reference)),
      ∀ hρ:0 < ρ,0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      ∀ H B:ℕ→ ℝ,(∀ m,1≤ H m)→ (∀ m,0≤ B m)→
      (∀ i m,(Fintype.card (ι i):ℝ)≤ H m∧ρ⁻¹≤ H m)→
      (∀ i j m,(d i j).budgets.inv m≤ B m∧(d i j).budgets.chi m≤ B m∧
        (d i j).budgets.forms m≤ B m∧(d i j).budgets.pull m≤ B m∧
        (d i j).budgets.psi m≤ B m∧(d i j).budgets.normal m≤ B m∧
        (d i j).budgets.mode m≤ B m)→
      ∀ δ:ℝ,0 < δ→ zdd univ s (A.zaC reference) r (q+2)
        (zee (τ/s) (A.zfy
          (A.zgj (fun i=>zez (d i) hρ δ q))))
        (zek (fun m=>2*p m+2) (fun m=>1+C m)
          (zs5 (q+2) (zjZ q H B) D E))
        (zek (fun m=>2*p m+2) (fun m=>1+C m)
          (zs5 (q+2) (zjZ q H B) D E)):=by
  classical
  obtain ⟨p,C,hC,hmean⟩:=ZKk q
  choose D hD hd using A.zHh
  choose E hE he using A.zk3
  refine ⟨p,C,D,E,hC,hD,hE,?_⟩
  intro reference href r hr ι _ n P G hG φ K τ s c ρ R d hρ hτ hs hτs hs1 H B hH hB hHB hb δ hδ
  have henv (m:ℕ):1≤ zjZ q H B m:=by
    dsimp [zjZ]
    linarith [hH m,hB m,hB (m+q+2)]
  have hlocal (i:A.centers):=hmean (c i) (d i) hρ hτ hs hτs hs1 H B hH hB (hHB i) (hb i) δ hδ
  have hg:=(A.ZkN reference href (q+2) p C
    (zjZ q H B) hC henv D E hD hE hd he r hr).2 (s:=(s:ℝ))
  have hη:0 < τ/(s:ℝ):=div_pos hτ hs
  have hη1:τ/(s:ℝ)≤ 1:=(div_le_one₀ hs).mpr hτs
  apply hg hs hs1 (τ/s) hη (fun i=>zez (d i) hρ δ q)
  · intro i f hf hball
    have hh:=(hlocal i).smooth (τ/s) hη hη1 f hf.contDiffOn hball
    rw [zlw hη.ne'] at hh
    exact contDiffOn_univ.mp hh
  · intro i m C₀ f hC₀ hf hball hbf
    have hh:=(hlocal i).value (τ/s) hη hη1 m C₀ f hC₀ hf.contDiffOn hball hbf
    rwa [zlw hη.ne'] at hh
  · intro i m C₀ D₀ f g hC₀ hD₀ hf hg hballf hballg hbf hbg hdiff
    have hh:=(hlocal i).difference (τ/s) hη hη1 m C₀ D₀ f g hC₀ hD₀
      hf.contDiffOn hg.contDiffOn hballf hballg hbf hbg hdiff
    rwa [zlw hη.ne'] at hh
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
open zae RM WE zbx
open JP (Base)
local instance Xys:NormedAddCommGroup TF:=inferInstance
local instance Xyt:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xyq: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xyr: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xyu (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xyv (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZKD (L:ℕ) (p:ℕ→ ℕ) (C:ℕ→ ℝ)
    (G H:ℕ→ ℝ→ ℝ) (hC: ∀ m,0≤ C m)
    (hG: ∀ m,zar (G m)) (hH: ∀ m,zar (H m)) (steps:ℕ):
    ∃ d:ℕ,∃ E:ℝ,1≤ E∧ ∀ x:ℝ,1≤ x→
      ∀ {s:ℝ},0 < s→ ∀ reference f: ∀ y:M,CT y,
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun y=>TotalSpace.mk' TF y (f y))→
      ∀ r₀ r:ℝ,r₀ < r→
      (∀ y,‖A.zaC f y-A.zaC reference y‖ ≤ r₀)→
      (∀ m,1≤ H m x)→ (∀ m,A.TW s m (H m x) f)→
      ∀ η:ℝ,0 < η→ η≤ min 1 ((r-r₀)/(2*(E*x^d)))→
      ∀ T:(∀ y:M,CT y)→ ∀ y:M,CT y,
      zdd univ s (A.zaC reference) r L
        (zee η (A.zfy T))
        (zek p C (fun m=>G m x))
        (zek p C (fun m=>G m x))→
      ∀ j≤ steps,
        ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
          (fun y=>TotalSpace.mk' TF y (A.zfz f T j y))∧
        zaW univ (A.zaC reference) r (A.zaC (A.zfz f T j))∧
        (∀ m,A.TW s m (zxn L p C G H j m x)
          (A.zfz f T j))∧
        (∀ m,A.TW s m (zFI L p C G H j m x*η^(j+1))
          (A.zfz f T j+T (A.zfz f T j)-f)):=by
  obtain ⟨d,E,hE,hvalue⟩:=ZcN L p C G H hC hG hH steps
  refine ⟨d,E,hE,?_⟩
  intro x hx s hs reference f hf r₀ r hgap hnear hH1 hbound η hη hsmall T hT j hj
  have henc:=A.zop hf
  have hh:=zXi uniqueDiffOn_univ hs.le hgap hT hH1 henc.contDiffOn
    (fun y _=>hnear y)
    (fun m=>A.zk1 hf hs (zero_le_one.trans (hH1 m)) (hbound m)) steps
    (mul_pos (zero_lt_one.trans_le hE) (pow_pos (zero_lt_one.trans_le hx) d)) (hvalue x hx)
  obtain ⟨ha,hb,hc,hd⟩:=hh.2 η hη hsmall j hj
  rw [znt hη.ne'] at ha hb hc hd
  rw [zlw hη.ne'] at hd
  have htrial:ContDiff ℝ ∞ (zfc (A.zaC f) (A.zfy T) j):=
    contDiffOn_univ.mp ha
  have hη1:η≤ 1:=hsmall.trans (min_le_left _ _)
  have hmean:ContDiff ℝ ∞ (A.zfy T
      (zfc (A.zaC f) (A.zfy T) j)):=by
    have h:=hT.smooth η hη hη1 _ ha hb
    rw [zlw hη.ne'] at h
    exact contDiffOn_univ.mp h
  have hres:ContDiff ℝ ∞ (A.zaC
      (A.zfz f T j+T (A.zfz f T j)-f)):=by
    rw [A.zHa]
    exact (htrial.add hmean).sub henc
  refine ⟨A.zxX htrial,?_,?_,?_⟩
  · rw [A.zvk]
    exact hb
  · intro m
    apply A.zG9 (by rw [A.zvk]; exact htrial) hs.le
      (zero_le_one.trans (znk hH1 hT.B_pos j m))
    rw [A.zvk]
    exact hc m
  · intro m
    apply A.zG9 hres hs.le
      (mul_nonneg (zzr hH1 hT.B_pos hT.K_pos j m) (pow_nonneg hη.le _))
    rw [A.zHa]
    exact hd m
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae RM
local instance Xxf:NormedAddCommGroup TF:=inferInstance
local instance Xxg:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xxd: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xxe: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xxh (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xxi (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZJ4 (q:ℕ) (B H Y:ℕ→ ℝ→ ℝ)
    (hB: ∀ m,zar (B m)) (hH: ∀ m,zar (H m))
    (hY: ∀ m,zar (Y m)):
    ∃ e:ℕ,∃ E:ℝ,∃ S T:ℕ→ ℝ→ ℝ,1≤ E∧
      (∀ m,zar (S m))∧(∀ m,zar (T m))∧
    ∀ x:ℝ,1≤ x→
    ∀ (reference: ∀ y:M,CT y),
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun y=>TotalSpace.mk' TF y (reference y))→
    ∀ r:ℝ,0 < r→ ∀ {ι:A.centers→ Type*} [∀ i,Fintype (ι i)]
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
          (u+A.zgj (fun i=>zez (d i) hρ δ q) u-f)):=by
  classical
  obtain ⟨p,C,D,E,hC,hD,hE,hmean⟩:=A.ZJ2 q
  let p':=fun m=>2*p m+2
  let C':=fun m=>1+C m
  let Z:=fun m x=>zs5 (q+2)
    (zjZ q (fun j=>H j x) (fun j=>B j x)) D E m
  have hC' (m:ℕ):0≤ C' m:=by dsimp [C']; linarith [hC m]
  have hZ (m:ℕ):zar (Z m):=
    ZVa (q+2)
      (fun m x=>zjZ q (fun j=>H j x) (fun j=>B j x) m)
      (fun m _=>D m) (fun m _=>E m)
      (ZEy q H B hH hB)
      (fun m=>za4 (zero_le_one.trans (hD m)))
      (fun m=>za4 (hE m)) m
  obtain ⟨e,A₀,hA₀,htrial⟩:=A.ZKD (q+2) p' C' Z Y hC' hZ hY q
  let S:=zxn (q+2) p' C' Z Y q
  let T:=zFI (q+2) p' C' Z Y q
  have hS (m:ℕ):zar (S m):=
    zFK (q+2) p' C' Z Y hC' hZ hY q m
  have hT (m:ℕ):zar (T m):=
    ZJM (q+2) p' C' Z Y hC' hZ hY q m
  refine ⟨e,A₀,S,T,hA₀,hS,hT,?_⟩
  intro x hx reference href r hr ι _ n P G hG φ K τ s c ρ R d hρ hτ hs hτs hs1
    hHx hYx hcard hbud hsmall f hf hsym hnear hsize δ hδ
  have hBx (m:ℕ):0≤ B m x:=by
    obtain ⟨_,_,_,hh⟩:=hB m
    exact (hh x hx).1
  let μ:=A.zgj (fun i=>zez (d i) hρ δ q)
  have hm:=hmean reference href r hr.le d hρ hτ hs hτs hs1
    (fun m=>H m x) (fun m=>B m x) hHx hBx hcard hbud δ hδ
  have ht:=htrial x hx hs reference f hf (r/2) r (by linarith)
    hnear hYx hsize (τ/s) (div_pos hτ hs) hsmall μ hm q le_rfl
  let u:=A.zfz f μ q
  have hu:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun y=>TotalSpace.mk' TF y (u y)):=ht.1
  have hb:=ht.2.1
  have hlocal (i:A.centers):=A.zPR reference href
    (A.zaC u) r hr.le (A.zop hu) hb i
  simp only [A.zlC] at hlocal
  exact ⟨u,hu,A.zPK f μ hsym
    (fun v _=>A.zH7 _ v) q,hb,hlocal,ht.2.2.1,ht.2.2.2⟩
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP zae RM
local instance Xyy:NormedAddCommGroup TF:=inferInstance
local instance Xyz:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xyw: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xyx: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XyA (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XyB (p:M):NormedSpace ℝ (CT p):=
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
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae
local instance Xmj:NormedAddCommGroup TF:=inferInstance
local instance Xmk:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xmh: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xmi: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xml (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xmm (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
open zai zbj
local instance {s:A.centers→ Finset Index}:DecidableEq (A.zem s):=Classical.decEq _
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
    (hB1: ∀ m x,1≤ x→ 1≤ B m x) (q:ℕ):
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
          (zaA (F+U)-zaA F-δ^2 • H)):=by
  classical
  obtain ⟨Af,Rf,hAf,hRf,hfree⟩:=A.ZJT q C J N B hC hJ hN hB hC1 hB1
  obtain ⟨e,E,hE,hquad⟩:=A.ZAA V houter hε hκ hb
    FJ C J N B hFJ hFJ1 hC hJ hN hB hC1 hB1 q
  choose D hD hinc using A.ZxV
  let L:=‖sC.symm.toContinuousLinearMap‖
  let α:=fun m x=>L*Af m x
  let γ:=fun m x=>E m*x^(e m)
  let β:=fun m x=>L*γ m x
  have hL:0≤ L:=norm_nonneg _
  have hα (m:ℕ):RM.zar (α m):=
    (RM.za4 hL).mul (hAf m)
  have hγ (m:ℕ):RM.zar (γ m):=
    (RM.za4 (zero_le_one.trans (hE m))).mul
      (RM.zga.pow (e m))
  have hβ (m:ℕ):RM.zar (β m):=
    (RM.za4 hL).mul (hγ m)
  refine ⟨α,β,γ,Rf,D,hα,hβ,hγ,hRf,hD,?_⟩
  intro h a ξ w hw hV n hn x hx F hF hlocal hpairs hImm hnormal hgram
    φ τ s c r ρ R reference d hφ hc hρ hτ hs hτs hs1 hρB hbud hFjets δ hδ hδτ u hu hball hbu
    H hH Rm hRm
  have hτ1:τ≤ 1:=hτs.trans hs1
  have hK (i:A.centers) (j:(a i) × Fin 3):
      (zad (A.zif i (a i) h j.1.val):Set SM.Base) ⊆
      (zad (A.zan i):Set SM.Base):=
    Set.image_mono (A.zyG i (a i) h j.1.val)
  have hcard (i:A.centers):Fintype.card ((a i) × Fin 3)≤ n:=
    (Fintype.card_le_of_injective (fun j:(a i) × Fin 3=>(⟨i,j⟩:A.zem a))
      (by intro j k he; exact eq_of_heq (Sigma.mk.inj he).2)).trans hn
  have hfr:=hfree x hx n hcard F hF d hc hρ hτ hs hτs hs1 hK hρB hbud
    δ hδ.le u hu hball hbu
  obtain ⟨W,hW,hWb,hWe⟩:=hquad h a ξ w hw hV n hn x hx F hF hlocal hpairs
    hImm hnormal hgram d hφ hc hρ hτ hs hτs hs1 hρB hbud hFjets δ hδ.le u hu hball hbu
  let U₀:=sC.symm ∘ A.zjT d hρ δ q u
  let V₀:=sC.symm ∘ W
  have hU₀:ContMDiff pM sM ∞ U₀:=
    sC.symm.contDiff.contMDiff.comp (A.zK6 d hρ δ q u)
  have hV₀:ContMDiff pM sM ∞ V₀:=
    sC.symm.contDiff.contMDiff.comp hW
  have hUb (m:ℕ):A.WB τ m (α m x*(n:ℝ)*(δ*τ)) U₀:=by
    have hh:=A.zyg sC.symm.toContinuousLinearMap
      (A.zK6 d hρ δ q u) hτ.le (hfr m).1
    convert hh using 1
    · dsimp [α,L]
      ring
    · rfl
  have hVb (m:ℕ):A.WB τ m
      (β m x*((n:ℝ)+2*(n:ℝ)^2)*δ^2) V₀:=by
    have hh:=A.zyg sC.symm.toContinuousLinearMap hW hτ.le (hWb m)
    convert hh using 1
    · dsimp [β,γ,L]
      ring
    · rfl
  have hα0 (m:ℕ):0≤ α m x:=by
    obtain ⟨_,_,_,hh⟩:=hα m
    exact (hh x hx).1
  have hβ0 (m:ℕ):0≤ β m x:=by
    obtain ⟨_,_,_,hh⟩:=hβ m
    exact (hh x hx).1
  refine ⟨U₀+V₀,hU₀.add hV₀,?_,?_⟩
  · intro m
    have hδsq:δ^2≤ δ*τ:=by nlinarith
    have hVb':A.WB τ m
        (β m x*((n:ℝ)+2*(n:ℝ)^2)*(δ*τ)) V₀:=
      fun i=>(hVb m i).mono_const (mul_le_mul_of_nonneg_left hδsq (mul_nonneg (hβ0 m) (by positivity)))
    have hh:=A.zhE hU₀ hV₀ hτ.le (hUb m) hVb'
    convert hh using 1
    ring
  · intro m
    have hh:=hinc m d hρ δ q u hK F V₀ hF hV₀ H hH hτ hτ1 hδ hδτ
      (α (m+1) x*(n:ℝ)) (β (m+1) x*((n:ℝ)+2*(n:ℝ)^2))
      ((τ/s)^(q+1)*(Rf m x*(n:ℝ)*(δ*τ)))
      ((τ/s)^(q+1)*(γ m x*((n:ℝ)+2*(n:ℝ)^2)*δ^2)) (Rm m)
      (mul_nonneg (hα0 _) (Nat.cast_nonneg _)) (mul_nonneg (hβ0 _) (by positivity))
      (hUb (m+1)) (hVb (m+1)) (hfr m).2
      (by convert hWe m using 1; dsimp [γ]; ring) (hRm m)
    convert hh using 1
    ring
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae
local instance XlD:NormedAddCommGroup TF:=inferInstance
local instance XlE:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XlB: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XlC: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XlF (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XlG (p:M):NormedSpace ℝ (CT p):=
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
end SR.FS
end
section
open scoped BigOperators ContDiff Manifold
namespace SR.FS
open zbj
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
lemma Xmt (s:A.centers→ Finset Index) {D x:ℝ}
    (hD:0≤ D) (hx:1≤ x)
    (hcard:(∑ i:A.centers,((s i).card:ℝ))≤ D*x^12):
    (Fintype.card (A.zem s):ℝ)+
      2*(Fintype.card (A.zem s):ℝ)^2≤ (3*D+18*D^2)*x^24:=by
  have hcount:(Fintype.card (A.zem s):ℝ)≤ 3*D*x^12:=by
    rw [A.zYi]
    nlinarith
  have hn:0≤ (Fintype.card (A.zem s):ℝ):=Nat.cast_nonneg _
  have hp:x^12≤ x^24:=pow_le_pow_right₀ hx (by omega)
  calc
    _≤ 3*D*x^12+2*(3*D*x^12)^2:=by gcongr
    _=3*D*x^12+18*D^2*x^24:=by ring
    _≤ (3*D+18*D^2)*x^24:=by nlinarith
end SmoothingAtlas
end SR.FS
end
section
namespace SR.zae
open SM
lemma ZaM (A:Tensor) (v w:Base):
    ‖evaluate A v w‖ ≤ 4*‖A‖*‖v‖*‖w‖ :=by
  have hA (i:Fin 3):‖A i‖ ≤ ‖A‖ :=norm_le_pi_norm A i
  have hv1:=norm_fst_le v
  have hv2:=norm_snd_le v
  have hw1:=norm_fst_le w
  have hw2:=norm_snd_le w
  have hmid:‖v.1*w.2+v.2*w.1‖ ≤ ‖v‖*‖w‖+‖v‖*‖w‖ :=by
    calc
      _≤ ‖v.1*w.2‖+‖v.2*w.1‖ :=norm_add_le _ _
      _≤ _:=by simp only [norm_mul]; gcongr
  have h0:‖A 0*v.1*w.1‖ ≤ ‖A‖*‖v‖*‖w‖ :=by
    simp only [norm_mul]
    gcongr
    exact hA 0
  have h1:‖A 1*(v.1*w.2+v.2*w.1)‖ ≤ ‖A‖*(‖v‖*‖w‖+‖v‖*‖w‖):=by
    rw [norm_mul]
    exact mul_le_mul (hA 1) hmid (norm_nonneg _) (norm_nonneg _)
  have h2:‖A 2*v.2*w.2‖ ≤ ‖A‖*‖v‖*‖w‖ :=by
    simp only [norm_mul]
    gcongr
    exact hA 2
  calc
    _≤ ‖A 0*v.1*w.1‖ + ‖A 1*(v.1*w.2+v.2*w.1)‖ + ‖A 2*v.2*w.2‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _≤ ‖A‖*‖v‖*‖w‖ + ‖A‖*(‖v‖*‖w‖+‖v‖*‖w‖) + ‖A‖*‖v‖*‖w‖ :=
      add_le_add (add_le_add h0 h1) h2
    _=_:=by ring
lemma ZFM (L:Base→L[ℝ] Base):‖pullback L‖ ≤ 4*‖L‖^2:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro A
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖evaluate A (L (zbV i)) (L (zbW i))‖ ≤ _
  have hv:‖L (zbV i)‖ ≤ ‖L‖ :=
    (L.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_left (zr2 i) (norm_nonneg L))
  have hw:‖L (zbW i)‖ ≤ ‖L‖ :=
    (L.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_left (zsT i) (norm_nonneg L))
  calc
    _≤ 4*‖A‖*‖L (zbV i)‖*‖L (zbW i)‖ :=ZaM _ _ _
    _≤ 4*‖A‖*‖L‖*‖L‖ :=by gcongr
    _=_:=by ring
end SR.zae
end
section
open Set
open scoped ContDiff
namespace SR.zae
open SM RM zai WE
public noncomputable def ZDh
    {U:Set Base} (hU:IsOpen U) {ξ:Base} (hξ:ξ≠ 0)
    (s:ℝ) (F:RField 4) (ψ:Base→ ℝ) (Q:Tensor→L[ℝ] ℝ)
    (C N P:ℕ→ ℝ) (hC: ∀ m,1≤ C m) (hN: ∀ m,1≤ N m) (hP: ∀ m,1≤ P m)
    (hc: ∀ m,zbX (fun x=>complexify (F x))
      (zby ξ hξ U hU).target s m (C m))
    (hn: ∀ m,WB (zby ξ hξ U hU).target s m (N m) (zdb F))
    (hψ: ∀ m,WB (zby ξ hξ U hU).target s m (P m) ψ):
    Budgets U (zby ξ hξ U hU).target s F ψ (fun _=>Q)
      (zby ξ hξ U hU) (zby ξ hξ U hU).symm where
  inv:=fun _=>max 1 ‖(zbf ξ hξ).symm.toContinuousLinearMap‖
  chi:=fun _=>max 1 (2*‖ξ‖)
  forms:=fun _=>max 1 ‖Q‖
  pull:=fun _=>max 1 (16*‖ξ‖^2)
  psi:=P
  normal:=N
  mode:=C
  inv_pos:=fun _=>le_max_left _ _
  chi_pos:=fun _=>le_max_left _ _
  forms_pos:=fun _=>le_max_left _ _
  pull_pos:=fun _=>le_max_left _ _
  psi_pos:=hP
  normal_pos:=hN
  mode_pos:=hC
  inv_bound:=by
    intro m j hj _ x hx
    exact (zNB (zbf ξ hξ).symm.toContinuousLinearMap
      (zby ξ hξ U hU).open_target hj hx).trans (le_max_right _ _)
  chi_bound:=by
    intro m j hj _ x hx
    exact (zZE hξ hU hj hx).trans (le_max_right _ _)
  psi_bound:=hψ
  normal_bound:=hn
  mode_bound:=hc
  forms_bound:=fun m=>(zyi _ s m Q).mono_const (le_max_right _ _)
  pull_bound:=by
    intro m
    have hL:=Zb6 ξ hξ
    have hP:‖pullback (zbf ξ hξ).toContinuousLinearMap‖ ≤ 16*‖ξ‖^2:=by
      have hsq:=pow_le_pow_left₀ (norm_nonneg (zbf ξ hξ).toContinuousLinearMap) hL 2
      exact (ZFM _).trans (by nlinarith [hsq])
    have he:zcS (zby ξ hξ U hU)=
        fun _=>pullback (zbf ξ hξ).toContinuousLinearMap:=
      funext (zA2 hξ hU)
    rw [he]
    exact (zyi U s m _).mono_const (hP.trans (le_max_right _ _))
end SR.zae
end
section
open Set
open scoped ContDiff
namespace SR.zae
open SM RM zai WE
public def zhN (p:ℕ→ ℕ) (A B P:ℕ→ ℝ) (m:ℕ):ℝ:=
  1+3*B m+16*(B m)^2+P m+A m*(B m)^(p m)
lemma ZDi (p:ℕ→ ℕ) (A:ℕ→ ℝ)
    (B P:ℕ→ ℝ→ ℝ) (hA: ∀ m,0≤ A m)
    (hB: ∀ m,zar (B m)) (hP: ∀ m,zar (P m)) (m:ℕ):
    zar (fun x=>zhN p A
      (fun r=>B r x) (fun r=>P r x) m):=
  ((((za4 zero_le_one).add
      ((za4 (show (0:ℝ)≤ 3 by norm_num)).mul (hB m))).add
      ((za4 (show (0:ℝ)≤ 16 by norm_num)).mul ((hB m).pow 2))).add (hP m)).add
    ((za4 (hA m)).mul ((hB m).pow (p m)))
lemma ZKd:
    ∃ (p:ℕ→ ℕ) (A:ℕ→ ℝ),(∀ m,1≤ A m)∧
    ∀ {F:RField 4} {U:Set Base},ContDiff ℝ ∞ F→ ∀ hU:IsOpen U,
    ∀ {ξ:Base} (hξ:ξ≠ 0) {s:ℝ},0 < s→ s≤ 1→
    ∀ (ψ:Base→ ℝ) (Q:Tensor→L[ℝ] ℝ) (B P:ℕ→ ℝ),
      (∀ m,1≤ B m)→ (∀ m,1≤ P m)→
      (∀ m,‖ξ‖ ≤ B m∧‖(zbf ξ hξ).symm.toContinuousLinearMap‖ ≤ B m∧
        ‖Q‖ ≤ B m∧
        (∀ j≤ m+2,WB U 1 j (B m/s^(j-2)) F)∧
        (∀ x∈ U,‖(NF.gramDet (zaa dx F x) (zaa dy F x))⁻¹‖ ≤ B m)∧
        (∀ x∈ U,‖zaF (zak F x) (-ξ.2,ξ.1)‖⁻¹≤ B m))→
      (∀ x∈ U,Function.Injective (fderiv ℝ F x))→
      (∀ x∈ U,Good (zak F x) ξ)→
      (∀ m,WB (zby ξ hξ U hU).target s m (P m) ψ)→
      ∃ d:Budgets U (zby ξ hξ U hU).target s
        (F ∘ (zby ξ hξ U hU).symm) ψ (fun _=>Q)
        (zby ξ hξ U hU) (zby ξ hξ U hU).symm,
        ∀ m,d.inv m≤ zhN p A B P m∧
          d.chi m≤ zhN p A B P m∧
          d.forms m≤ zhN p A B P m∧
          d.pull m≤ zhN p A B P m∧
          d.psi m≤ zhN p A B P m∧
          d.normal m≤ zhN p A B P m∧
          d.mode m≤ zhN p A B P m:=by
  classical
  choose p A hA hframe using fun m=>ZcU m
  refine ⟨p,A,hA,?_⟩
  intro F U hF hU ξ hξ s hs hs1 ψ Q B P hB hP hb hImm hgood hψ
  have hset:(zbf ξ hξ) '' U=(zbf ξ hξ).symm ⁻¹' U:=by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa only [mem_preimage,ContinuousLinearEquiv.symm_apply_apply] using hy
    · intro hx
      exact ⟨(zbf ξ hξ).symm x,hx,(zbf ξ hξ).apply_symm_apply x⟩
  let C:=fun m=>A m*(B m)^(p m)
  have hC (m:ℕ):1≤ C m:=
    one_le_mul_of_one_le_of_one_le (hA m) (one_le_pow₀ (hB m))
  have hf (m:ℕ):=hframe m hF hU hξ hs hs1 (hB m)
    (hb m).1 (hb m).2.1 (hb m).2.2.2.1 hImm hgood (hb m).2.2.2.2.1 (hb m).2.2.2.2.2
  have hc: ∀ m,zbX
      (fun x=>complexify ((F ∘ (zby ξ hξ U hU).symm) x))
      (zby ξ hξ U hU).target s m (C m):=by
    intro m
    simpa only [zL1,zL0,hset,Function.comp_def] using (hf m).1
  have hn: ∀ m,WB (zby ξ hξ U hU).target s m (C m)
      (zdb (F ∘ (zby ξ hξ U hU).symm)):=by
    intro m
    simpa only [zL1,zL0,hset,Function.comp_def] using (hf m).2
  let d:=ZDh hU hξ s (F ∘ (zby ξ hξ U hU).symm)
    ψ Q C C P hC hC hP hc hn hψ
  refine ⟨d,?_⟩
  intro m
  have hB0:0≤ B m:=zero_le_one.trans (hB m)
  have hP0:0≤ P m:=zero_le_one.trans (hP m)
  have hC0:0≤ C m:=zero_le_one.trans (hC m)
  have hξB:=(hb m).1
  have hiB:=(hb m).2.1
  have hQB:=(hb m).2.2.1
  have hsq:‖ξ‖^2≤ (B m)^2:=pow_le_pow_left₀ (norm_nonneg ξ) hξB 2
  change max 1 ‖(zbf ξ hξ).symm.toContinuousLinearMap‖ ≤ _∧
    max 1 (2*‖ξ‖)≤ _∧max 1 ‖Q‖ ≤ _∧max 1 (16*‖ξ‖^2)≤ _∧
    P m≤ _∧C m≤ _∧C m≤ _
  unfold zhN
  change _≤ 1+3*B m+16*(B m)^2+P m+C m∧_
  refine ⟨max_le (by nlinarith [sq_nonneg (B m)]) (by nlinarith),
    max_le (by nlinarith [sq_nonneg (B m)]) (by nlinarith),
    max_le (by nlinarith [sq_nonneg (B m)]) (by nlinarith),
    max_le (by nlinarith [sq_nonneg (B m)]) (by nlinarith),by nlinarith [sq_nonneg (B m)],by nlinarith [sq_nonneg (B m)],by nlinarith [sq_nonneg (B m)]⟩
end SR.zae
end
section
namespace SR.zae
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
end SR.zae
end
section
open Set Manifold TopologicalSpace
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zKU:
    ∃ (U:A.centers→ Set JP.Base) (K:A.centers→ Compacts JP.Base),
      (∀ i,IsOpen (U i))∧(∀ i,U i ⊆ K i)∧
      (∀ i,(A.zan i:Set JP.Base) ⊆ U i)∧
      (∀ i:A.centers,(chart (i:M)) '' tsupport (A.outer i) ⊆ U i):=by
  classical
  have hc (i:A.centers):IsCompact ((chart (i:M)) '' tsupport (A.outer i)):=
    (isClosed_tsupport (A.outer i)).isCompact.image_of_continuousOn
      ((chart (i:M)).continuousOn.mono (A.outer_support i))
  choose U hU hKU hUc _ using fun i=>zax.zjM
    (hc i) isOpen_univ (subset_univ _)
  refine ⟨U,fun i=>⟨closure (U i),hUc i⟩,hU,fun _=>subset_closure,?_,hKU⟩
  intro i x hx
  obtain ⟨p,hp,rfl⟩:=hx
  apply hKU i
  refine ⟨p,subset_tsupport (A.outer i) ?_,rfl⟩
  change A.outer i p≠ 0
  rw [A.outer_one i p hp]
  exact one_ne_zero
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Manifold Topology NNReal BigOperators
namespace SR.FS
open JP JP.Perturbation zbj WE
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZAw:
    ∃ P:ℕ→ ℝ,(∀ m,1≤ P m)∧ ∀ (i:A.centers)
      {a:Finset Index} {z:ℝ} (hz:0 < z),z≤ 1→
      ∀ hcover:(zad (A.zan i):Set SM.Base) ⊆
        zcN a (z^6),
      ∀ (k:Index) (s:ℝ≥0),0 < (s:ℝ)→ s≤ 1→
      ∀ w:ℝ,1≤ w→ ∀ m,
      WE.WB univ s m (P m/z^(6*m))
        (w⁻¹ • A.ztY i (pow_pos hz 6) hcover k):=by
  classical
  obtain ⟨C,hC,hcut⟩:=ZgS
  let B:=fun m=>1+∑ i:A.centers,
    zal (zad (A.zan i)) 1 m (A.zer i)
  have hB (m:ℕ):1≤ B m:=le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _=>apply_nonneg _ _)
  have hb (i:A.centers) (m:ℕ):
      WE.WB univ 1 m (B m) (A.zer i):=by
    apply (zdl 1 m (A.zer i)).mono_const
    have hh:zal (zad (A.zan i)) 1 m
        (A.zer i)≤ ∑ j:A.centers,
          zal (zad (A.zan j)) 1 m
            (A.zer j):=
      Finset.single_le_sum (fun j _=>show 0≤
        zal (zad (A.zan j)) 1 m
          (A.zer j) from apply_nonneg _ _) (Finset.mem_univ i)
    exact hh.trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨fun m=>C m*B m,fun m=>one_le_mul_of_one_le_of_one_le (hC m) (hB m),?_⟩
  intro i a z hz hz1 hcover k s hs hs1 w hw m
  have hraw:=(hcut (A.zer i) (pow_pos hz 6)
    (pow_le_one₀ hz.le hz1) hcover B (fun m=>zero_le_one.trans (hB m)) (hb i) k m).zdg
      s.coe_nonneg hs1
  have he:(A.ztY i (pow_pos hz 6) hcover k:SM.Base→ ℝ)=
      zvf (A.zer i) (pow_pos hz 6) hcover k:=rfl
  have hraw':WE.WB univ s m (C m*B m/z^(6*m))
      (A.ztY i (pow_pos hz 6) hcover k):=by
    simpa only [he,pow_mul] using hraw
  have hbound: |w⁻¹| ≤ 1:=by
    rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hw))]
    exact inv_le_one_of_one_le₀ hw
  have hh:=hraw'.const_smul uniqueDiffOn_univ
    (A.ztY i (pow_pos hz 6) hcover k).contDiff.contDiffOn w⁻¹
  apply hh.mono_const
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hbound
    (div_nonneg (mul_nonneg (zero_le_one.trans (hC m)) (zero_le_one.trans (hB m)))
      (pow_nonneg hz.le _))
end SmoothingAtlas
end SR.FS
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
namespace zau
variable {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {τ:ℝ} {s:ℝ≥0}
public def zFf (c:zau za8 0 G hG φ K τ s)
    (U:Set Base) (hU:IsOpen U) (hKU:(K:Set Base) ⊆ U):
    zau za8 0 G hG φ K τ s where
  U:=U
  O:=univ
  openU:=hU
  openO:=isOpen_univ
  smoothP:=fun _ j=>Fin.elim0 j
  mapsG:=mapsTo_univ _ _
  supportU:=hKU
  smoothPhase:=c.smoothPhase
  e:=c.e
  smoothForward:=c.smoothForward
  smoothInverse:=c.smoothInverse
  supportChart:=c.supportChart
  phase:=c.phase
  smoothMap:=c.smoothMap
  domain:=c.domain
  C:=c.C
  D:=fun _=>0
  J:=c.J
  nonnegC:=c.nonnegC
  nonnegD:=fun _=>le_rfl
  oneLEJ:=c.oneLEJ
  coordinates:=c.coordinates
  coefficients:=c.coefficients
  polynomial:=by
    intro m Z
    rw [zuH]
    simp
end zau
end SR.JP.Perturbation
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
open WE zae
lemma ZWN
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {τ:ℝ} {s:ℝ≥0}
    (c:zau za8 0 G hG φ K τ s)
    {U:Set Base} (hU:IsOpen U) (K₀:Compacts Base)
    (hUK:U ⊆ K₀) (hKU:(K:Set Base) ⊆ U)
    (hs:0 < (s:ℝ)) (hs1:s≤ 1)
    (ψ:zah (F:=ℝ) c.zbG)
    (Q:SM.Base→ Tensor→L[ℝ] ℝ)
    {r ρ R:ℝ} {reference:SM.Base→ Tensor}
    (loc:zdu c.e.source c.e.target s r ρ R reference
      c.realMap ψ Q c.e c.e.symm)
    (b:Budgets c.e.source c.e.target s c.realMap ψ Q c.e c.e.symm)
    (Pjet:ℕ→ ℝ) (hPjet: ∀ m,0≤ Pjet m)
    (hpref: ∀ m j,j≤ m+2→ WB U 1 j
      (Pjet m/(s:ℝ)^(j-2)) G):
    ∃ d:zbM (c.zFf U hU hKU) r ρ R reference,
      d.cutoff=ψ∧d.form=Q∧
      d.budgets.inv=b.inv∧d.budgets.chi=b.chi∧
      d.budgets.forms=b.forms∧d.budgets.pull=b.pull∧
      d.budgets.psi=b.psi∧d.budgets.normal=b.normal∧d.budgets.mode=b.mode:=by
  classical
  choose D hD hd using fun m=>zts hU K₀ hUK m
  have hφ (v:Fin 2):ContDiff ℝ ∞ (fun x=>fderiv ℝ φ x (cvV v)):=
    (c.smoothPhase.fderiv_right (m:= ∞) (by simp)).clm_apply contDiff_const
  choose A hA ha using fun (m:ℕ) (v:Fin 2)=>zeX
    hU isOpen_univ K₀.isCompact hUK (subset_univ _) (hφ v).contDiffOn m
  let B:=fun m=>D m+Pjet m
  let F:=fun m=> ∑ v:Fin 2,A m v
  refine ⟨{
    cutoff:=ψ
    form:=Q
    localBounds:=loc
    budgets:=b
    compactJets:=lowJet G '' (K₀:Set Base)
    compact:=K₀.isCompact.image (zep hG).continuous
    subsetDomain:=subset_univ _
    mapsJets:=fun x hx=>⟨x,hUK hx,rfl⟩
    B:=B
    F:=F
    oneLEB:=fun m=>(hD m).trans (le_add_of_nonneg_right (hPjet m))
    nonnegF:=fun m=>Finset.sum_nonneg (fun v _=>zero_le_one.trans (hA m v))
    jetsBound:= ?_
    phaseBound:= ?_
  },rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · intro m
    change WB U s (m+zat za8) (B m) (lowJet G)
    simpa only [zk2,Nat.add_zero] using
      hd m G hG s (Pjet m) hs hs1 (hPjet m) (hpref m)
  · intro m v
    change WB U s (m+zat za8) (F m)
      (fun x=>fderiv ℝ φ x (cvV v))
    have hv:A m v≤ F m:=Finset.single_le_sum
      (fun w _=>zero_le_one.trans (hA m w)) (Finset.mem_univ v)
    simpa only [zk2,Nat.add_zero] using
      (ha m v s s.coe_nonneg hs1).mono_const hv
end SR.JP.Perturbation
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
open WE zae RM zai
lemma ZKc:
    ∃ (p:ℕ→ ℕ) (A:ℕ→ ℝ),(∀ m,1≤ A m)∧
    ∀ {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
      {K:Compacts Base} {τ:ℝ} {s:ℝ≥0}
      (c:zau za8 0 G hG φ K τ s)
      {U:Set SM.Base} (hU:IsOpen U) {ξ:SM.Base} (hξ:ξ≠ 0),
      c.e=zby ξ hξ U hU→
      ∀ {U₀:Set Base} (hU₀:IsOpen U₀) (K₀:Compacts Base),
      U₀ ⊆ K₀→ ∀ hKU₀:(K:Set Base) ⊆ U₀,0 < (s:ℝ)→ s≤ 1→
      ∀ (ψ:zah (F:=ℝ) c.zbG) (Q:Tensor→L[ℝ] ℝ)
        {r ρ R:ℝ} {reference:SM.Base→ Tensor},
      (∀ x∈ U,ρ+‖Q‖*r≤ Q (reference x)∧Q (reference x)≤ R-‖Q‖*r)→
      (∀ x∈ U,Function.Injective (fderiv ℝ (G ∘ pI.symm) x))→
      (∀ x∈ U,Good (zak (G ∘ pI.symm) x) ξ)→
      ∀ B P Pjet:ℕ→ ℝ,(∀ m,1≤ B m)→ (∀ m,1≤ P m)→
      (∀ m,0≤ Pjet m)→
      (∀ m,‖ξ‖ ≤ B m∧‖(zbf ξ hξ).symm.toContinuousLinearMap‖ ≤ B m∧
        ‖Q‖ ≤ B m∧
        (∀ j≤ m+2,WB U 1 j (B m/(s:ℝ)^(j-2))
          (G ∘ pI.symm))∧
        (∀ x∈ U,‖(NF.gramDet
          (SM.zaa SM.dx (G ∘ pI.symm) x)
          (SM.zaa SM.dy (G ∘ pI.symm) x))⁻¹‖ ≤ B m)∧
        (∀ x∈ U,‖zaF (zak (G ∘ pI.symm) x)
          (-ξ.2,ξ.1)‖⁻¹≤ B m))→
      (∀ m,WB c.e.target s m (P m) ψ)→
      (∀ m j,j≤ m+2→ WB U₀ 1 j (Pjet m/(s:ℝ)^(j-2)) G)→
      ∃ d:zbM (c.zFf U₀ hU₀ hKU₀)
          r ρ R reference,
        d.cutoff=ψ∧d.form=(fun _=>Q)∧
        ∀ m,d.budgets.inv m≤ zhN p A B P m∧
          d.budgets.chi m≤ zhN p A B P m∧
          d.budgets.forms m≤ zhN p A B P m∧
          d.budgets.pull m≤ zhN p A B P m∧
          d.budgets.psi m≤ zhN p A B P m∧
          d.budgets.normal m≤ zhN p A B P m∧
          d.budgets.mode m≤ zhN p A B P m:=by
  obtain ⟨p,A,hA,hbudgets⟩:=ZKd
  refine ⟨p,A,hA,?_⟩
  intro G hG φ K τ s c U hU ξ hξ hce U₀ hU₀ K₀ hU₀K hKU₀ hs hs1
    ψ Q r ρ R reference hmargin hImm hgood B P Pjet hB hP hPjet hb hψ hpref
  have hGc:ContDiff ℝ ∞ (G ∘ pI.symm):=
    hG.comp pI.symm.contDiff
  have hψ': ∀ m,WB (zby ξ hξ U hU).target s m (P m) ψ:=by
    simpa only [hce] using hψ
  obtain ⟨b,hb⟩:=hbudgets hGc hU hξ hs hs1 ψ Q B P hB hP hb hImm hgood hψ'
  have loc:zdu c.e.source c.e.target s r ρ R reference
      c.realMap ψ (fun _=>Q) c.e c.e.symm:=by
    simpa only [hce,zAa,zau.realMap] using
      ZDm hGc hU hξ hImm hgood ψ.contDiff Q hmargin
  let b':Budgets c.e.source c.e.target s c.realMap ψ (fun _=>Q) c.e c.e.symm:={
    inv:=b.inv
    chi:=b.chi
    psi:=b.psi
    forms:=b.forms
    pull:=b.pull
    normal:=b.normal
    mode:=b.mode
    inv_pos:=b.inv_pos
    chi_pos:=b.chi_pos
    psi_pos:=b.psi_pos
    forms_pos:=b.forms_pos
    pull_pos:=b.pull_pos
    normal_pos:=b.normal_pos
    mode_pos:=b.mode_pos
    inv_bound:=by simpa only [hce] using b.inv_bound
    chi_bound:=by simpa only [hce,zAa] using b.chi_bound
    psi_bound:=by simpa only [hce] using b.psi_bound
    normal_bound:=by simpa only [hce,zau.realMap] using b.normal_bound
    mode_bound:=by simpa only [hce,zau.realMap] using b.mode_bound
    forms_bound:=by simpa only [hce] using b.forms_bound
    pull_bound:=by simpa only [hce,zAa] using b.pull_bound
  }
  obtain ⟨d,hcut,hform,hi,hχ,hQ,hpull,hpsi,hn,hm⟩:=
    ZWN c hU₀ K₀ hU₀K hKU₀ hs hs1 ψ (fun _=>Q)
      loc b' Pjet hPjet hpref
  refine ⟨d,hcut,hform,?_⟩
  intro m
  rw [hi,hχ,hQ,hpull,hpsi,hn,hm]
  exact hb m
end SR.JP.Perturbation
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
open WE zae RM zai
lemma ZKe:
    ∃ (p:ℕ→ ℕ) (A:ℕ→ ℝ),(∀ m,1≤ A m)∧
    ∀ {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (K:Compacts Base)
      {U:Set SM.Base} (hU:IsOpen U)
      {ξ:SM.Base} (hξ:ξ≠ 0)
      {φ:Base→ ℝ} (_hφ:ContDiff ℝ ∞ φ)
      (_hphase:zaB φ=za5 ξ),
      (zad K:Set SM.Base) ⊆ U→
      (∀ x∈ U,Function.Injective (fderiv ℝ (G ∘ pI.symm) x))→
      (∀ x∈ U,Good (zak (G ∘ pI.symm) x) ξ)→
      ∀ (τ:ℝ) (s:ℝ≥0),0 < (s:ℝ)→ s≤ 1→
      ∀ B:ℕ→ ℝ,(∀ m,1≤ B m)→
      (∀ m,‖ξ‖ ≤ B m∧‖(zbf ξ hξ).symm.toContinuousLinearMap‖ ≤ B m∧
        (∀ j≤ m+3,WB U 1 j (B m/(s:ℝ)^(j-2))
          (G ∘ pI.symm))∧
        (∀ x∈ U,‖(NF.gramDet
          (SM.zaa SM.dx (G ∘ pI.symm) x)
          (SM.zaa SM.dy (G ∘ pI.symm) x))⁻¹‖ ≤ B m)∧
        (∀ x∈ U,‖zaF (zak (G ∘ pI.symm) x)
          (-ξ.2,ξ.1)‖⁻¹≤ B m))→
      ∃ c:zau za8 0 G hG φ K τ s,
        c.e=zby ξ hξ U hU∧
        (∀ m,c.C m=A m*(B m)^(p m))∧
        (∀ m,c.D m=0)∧(∀ m,c.J m=1+2*B m):=by
  classical
  choose p A hA hframe using fun m=>ZcU (m+1)
  refine ⟨p,A,hA,?_⟩
  intro G hG K U hU ξ hξ φ hφ hphase hKU hImm hgood τ s hs hs1 B hB hb
  let e:=zby ξ hξ U hU
  have hsmooth:=zh3 ξ hξ U hU
  have hF:ContDiff ℝ ∞ (G ∘ pI.symm):=
    hG.comp pI.symm.contDiff
  have hdom:=zZF hF hU hξ hImm hgood
  have hset:(zbf ξ hξ) '' U=(zbf ξ hξ).symm ⁻¹' U:=by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa only [mem_preimage,ContinuousLinearEquiv.symm_apply_apply] using hy
    · intro hx
      exact ⟨(zbf ξ hξ).symm x,hx,(zbf ξ hξ).apply_symm_apply x⟩
  have hc (m:ℕ):SM.zbX
      (fun x=>complexify (G (pI.symm (e.symm x))))
      e.target s (m+1) (A m*(B m)^(p m)):=by
    obtain ⟨hξB,hiB,hpref,hgram,hnormal⟩:=hb m
    have hpref': ∀ j≤ (m+1)+2,WB U 1 j (B m/(s:ℝ)^(j-2))
        (G ∘ pI.symm):=by
      intro j hj
      exact hpref j (by omega)
    have hh:=(hframe m hF hU hξ hs hs1 (hB m) hξB hiB hpref' hImm hgood hgram hnormal).1
    simpa only [e,zL1,zL0,hset,Function.comp_def] using hh
  have hC (m:ℕ):0≤ A m*(B m)^(p m):=
    mul_nonneg (zero_le_one.trans (hA m)) (pow_nonneg (zero_le_one.trans (hB m)) _)
  have hJ (m:ℕ):1≤ 1+2*B m:=by linarith [hB m]
  have hj (m j:ℕ) (hj:1≤ j) (_hjm:j≤ m) (x:SM.Base)
      (hx:x∈ e.source):‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ 1+2*B m:=by
    exact (zZE hξ hU hj hx).trans (by linarith [(hb m).1])
  let c:=Zix hG K hφ e hsmooth.1 hsmooth.2 hKU
    (fun x _=>by rw [hphase]; rfl) hdom τ s (fun m=>A m*(B m)^(p m))
      (fun m=>1+2*B m) hC hJ hc hj
  exact ⟨c,rfl,fun _=>rfl,fun _=>rfl,fun _=>rfl⟩
end SR.JP.Perturbation
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace SR.JP.Perturbation
open WE zae RM zai
private lemma zL2 (ξ x:SM.Base):
    zaz (za5 ξ) x=ξ:=by
  unfold zaz
  rw [(za5 ξ).hasFDerivAt.fderiv]
  ext <;> simp [zg6,SM.dx,SM.dy]
lemma ZKC:
    ∃ (p p':ℕ→ ℕ) (C C':ℕ→ ℝ),(∀ m,1≤ C m)∧(∀ m,1≤ C' m)∧
    ∀ {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (K:Compacts Base)
      {ξ:SM.Base} (hξ:ξ≠ 0)
      {W:Set SM.Base} (_hW:IsOpen W)
      (_hKW:(zad K:Set SM.Base) ⊆ W)
      {U₀:Set Base} (_hU₀:IsOpen U₀) (K₀:Compacts Base)
      (_hU₀K:U₀ ⊆ K₀) (_hKU₀:(K:Set Base) ⊆ U₀)
      {D:ℝ} (_hD:0 < D),
      (∀ x∈ (zad K:Set SM.Base),
        Function.Injective (fderiv ℝ (G ∘ pI.symm) x))→
      (∀ x∈ (zad K:Set SM.Base),
        Good (zak (G ∘ pI.symm) x) ξ)→
      (∀ x∈ (zad K:Set SM.Base),
        ‖(NF.gramDet
          (SM.zaa SM.dx (G ∘ pI.symm) x)
          (SM.zaa SM.dy (G ∘ pI.symm) x))⁻¹‖ ≤ D)→
      (∀ x∈ (zad K:Set SM.Base),
        ‖zaF (zak (G ∘ pI.symm) x)
          (-ξ.2,ξ.1)‖⁻¹≤ D)→
      ∀ (Q:Tensor→L[ℝ] ℝ) {r ρ R:ℝ} {reference:SM.Base→ Tensor},
      (∀ x∈ W,ρ+‖Q‖*r≤ Q (reference x)∧Q (reference x)≤ R-‖Q‖*r)→
      ∀ (τ:ℝ) (s:ℝ≥0),0 < (s:ℝ)→ s≤ 1→
      ∀ B P:ℕ→ ℝ,(∀ m,1≤ B m)→ (∀ m,1≤ P m)→
      (∀ m,2*D≤ B m∧‖ξ‖ ≤ B m∧
        ‖(zbf ξ hξ).symm.toContinuousLinearMap‖ ≤ B m∧‖Q‖ ≤ B m)→
      (∀ m j,j≤ m+3→ SR.WE.WB univ 1 j (B m/(s:ℝ)^(j-2))
        (G ∘ pI.symm))→
      ∀ f:zah (F:=ℝ) (zad K),
      (∀ m,SR.WE.WB univ s m (P m) f)→
      ∃ (U:Set SM.Base) (hU:IsOpen U),
      ∃ c:zau za8 0 G hG
          (za5 ξ ∘ pI) K τ s,
      ∃ d:zbM c r ρ R reference,
        c.e=zby ξ hξ U hU∧
        (∀ m,c.C m=C m*(B m)^(p m))∧(∀ m,c.J m=1+2*B m)∧
        (∀ m,c.D m=0)∧
        (∀ x∈ c.e.source,d.cutoff (c.e x)=f x)∧d.form=(fun _=>Q)∧
        ∀ m,let b:=zhN p' C' B (fun j=>1+zm6 j (P j) (B j) 1) m;
          d.budgets.inv m≤ b∧d.budgets.chi m≤ b∧d.budgets.forms m≤ b∧
          d.budgets.pull m≤ b∧d.budgets.psi m≤ b∧d.budgets.normal m≤ b∧
          d.budgets.mode m≤ b:=by
  obtain ⟨p,C,hC,hsolver⟩:=ZKe
  obtain ⟨p',C',hC',hmean⟩:=ZKc
  refine ⟨p,p',C,C',hC,hC',?_⟩
  intro G hG K ξ hξ W hW hKW U₀ hU₀ K₀ hU₀K hKU₀ D hD hImm hgood hgram hnormal
    Q r ρ R reference hmargin τ s hs hs1 B P hB hP hb hjets f hf
  have hGc:=hG.comp pI.symm.contDiff
  obtain ⟨V,hV,hKV,hVdata⟩:=Zcq hGc
    (za5 ξ).contDiff (zad K) hD hImm
    (by simpa only [zL2] using hgood) hgram
    (by simpa only [zL2] using hnormal)
  let U:=V ∩ W
  have hU:IsOpen U:=hV.inter hW
  have hKU:(zad K:Set SM.Base) ⊆ U:=fun x hx=>⟨hKV hx,hKW hx⟩
  have hdata (x:SM.Base) (hx:x∈ U):
      Function.Injective (fderiv ℝ (G ∘ pI.symm) x)∧
      Good (zak (G ∘ pI.symm) x) ξ∧
      ‖(NF.gramDet
        (SM.zaa SM.dx (G ∘ pI.symm) x)
        (SM.zaa SM.dy (G ∘ pI.symm) x))⁻¹‖ ≤ 2*D∧
      ‖zaF (zak (G ∘ pI.symm) x)
        (-ξ.2,ξ.1)‖⁻¹≤ 2*D:=by
    simpa only [zL2] using hVdata x hx.1
  have hphase:zaB (za5 ξ ∘ pI)=za5 ξ:=by
    funext x
    simp only [zaB,Function.comp_apply,LinearIsometryEquiv.apply_symm_apply]
  have hsb (m:ℕ):=(hb m).1
  obtain ⟨c,hce,hcC,hcD,hcJ⟩:=hsolver hG K hU hξ
    ((za5 ξ).contDiff.comp pI.contDiff) hphase hKU
    (fun x hx=>(hdata x hx).1) (fun x hx=>(hdata x hx).2.1) τ s hs hs1 B hB
    (fun m=>⟨(hb m).2.1,(hb m).2.2.1,
      fun j hj=>(hjets m j hj).zcr hU,
      fun x hx=>(hdata x hx).2.2.1.trans (hsb m),
      fun x hx=>(hdata x hx).2.2.2.trans (hsb m)⟩)
  let e:=zby ξ hξ U hU
  let ψ:zah (F:=ℝ) c.zbG:=
    zla c.e c.smoothInverse (zad K) c.supportChart f
  have hψeq:(ψ:SM.Base→ ℝ)=
      zla e (zh3 ξ hξ U hU).2.contDiffOn (zad K) hKU f:=by
    funext x
    simp only [ψ,zvQ]
    rw [hce]
    rfl
  let P':=fun m=>1+zm6 m (P m) (B m) 1
  have hP' (m:ℕ):1≤ P' m:=by
    apply le_add_of_nonneg_right
    have hPm:=zero_le_one.trans (hP m)
    have hBm:=zero_le_one.trans (hB m)
    dsimp [zm6]
    positivity
  have hψ (m:ℕ):WB c.e.target s m (P' m) ψ:=by
    have hh:=zZI hU hξ (zad K) hKU hs hs1
      (zero_le_one.trans (hP m)) (hB m) (hb m).2.2.1
      (show |(1:ℝ)⁻¹| ≤ 1 by norm_num) f (hf m)
    simp only [inv_one,one_smul] at hh
    have hh':SR.WE.WB univ s m (zm6 m (P m) (B m) 1) ψ:=by
      exact hh.congr (fun x _=>congrFun hψeq x)
    exact (hh'.mono_const (le_add_of_nonneg_left zero_le_one)).zcr c.e.open_target
  have hpref (m j:ℕ) (hj:j≤ m+2):
      WB U₀ 1 j (B m/(s:ℝ)^(j-2)) G:=by
    have hh:=zeF pI hGc (hjets m j (by omega))
    have he:(G ∘ pI.symm) ∘ pI=G:=by
      funext x
      simp only [Function.comp_apply,LinearIsometryEquiv.symm_apply_apply]
    rw [he] at hh
    exact hh.zcr hU₀
  obtain ⟨d,hdψ,hdQ,hbd⟩:=hmean c hU hξ hce hU₀ K₀ hU₀K hKU₀ hs hs1 ψ Q
    (fun x hx=>hmargin x hx.2) (fun x hx=>(hdata x hx).1)
    (fun x hx=>(hdata x hx).2.1) B P' B hB hP'
    (fun m=>zero_le_one.trans (hB m))
    (fun m=>⟨(hb m).2.1,(hb m).2.2.1,(hb m).2.2.2,
      fun j hj=>(hjets m j (by omega)).zcr hU,
      fun x hx=>(hdata x hx).2.2.1.trans (hsb m),
      fun x hx=>(hdata x hx).2.2.2.trans (hsb m)⟩) hψ hpref
  refine ⟨U,hU,c.zFf U₀ hU₀ hKU₀,d,hce,hcC,hcJ,fun _=>rfl,?_,hdQ,hbd⟩
  intro x hx
  rw [hdψ]
  have hx':x∈ e.source:=by simpa only [zau.zFf,hce,e] using hx
  change ψ (c.e x)=f x
  rw [hce,congrFun hψeq (e x)]
  exact zIG e (zh3 ξ hξ U hU).2.contDiffOn
    (zad K) hKU f hx'
end SR.JP.Perturbation
end
section
open Set
namespace SR.zae
open SM (Base)
lemma ZVL {a C H:ℝ}
    (ha:0 < a) (hC:0≤ C) (hH:0≤ H):
    ∃ r ρ R:ℝ,0 < r∧0 < ρ∧0 < R∧
      ∀ (Q:Tensor→L[ℝ] ℝ),‖Q‖ ≤ C→
      ∀ reference:Base→ Tensor,Continuous reference→
      (∀ x,Q (reference x)≤ H)→ ∀ K:Set Base,
      (∀ x∈ K,a≤ Q (reference x))→
      ∃ W:Set Base,IsOpen W∧K ⊆ W∧
        ∀ x∈ W,ρ+‖Q‖*r≤ Q (reference x)∧
          Q (reference x)≤ R-‖Q‖*r:=by
  let r:ℝ:=(a/8)/(C+1)
  have hr:0 < r:=div_pos (by linarith) (by linarith)
  have hCr:(C+1)*r=a/8:=by
    dsimp [r]
    field_simp
  refine ⟨r,a/8,H+a/8+1,hr,by linarith,by linarith,?_⟩
  intro Q hQ reference href hu K hl
  let W:Set Base:={x | a/2 < Q (reference x)}
  have hW:IsOpen W:=isOpen_lt continuous_const (Q.continuous.comp href)
  have hKW:K ⊆ W:=fun x hx=>lt_of_lt_of_le (by linarith) (hl x hx)
  have hnr:‖Q‖*r≤ a/8:=
    (mul_le_mul_of_nonneg_right hQ hr.le).trans (by nlinarith)
  refine ⟨W,hW,hKW,?_⟩
  intro x hx
  have hlx:a/2 < Q (reference x):=hx
  have hux:=hu x
  constructor <;> linarith
end SR.zae
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae zbj zai RM
local instance Xmp:NormedAddCommGroup TF:=inferInstance
local instance Xmq:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xmn: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xmo: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xmr (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xms (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZJ8 (g:SmoothMetric M) {a₀ C₀ H:ℝ}
    (ha₀:0 < a₀) (hC₀:0≤ C₀) (hH:0≤ H):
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
          (d i j).budgets.psi m≤ b∧(d i j).budgets.normal m≤ b∧(d i j).budgets.mode m≤ b:=by
  classical
  obtain ⟨p,p',C,C',hC,hC',hmean⟩:=ZKC
  obtain ⟨L,hL,hcut⟩:=A.ZAw
  obtain ⟨r,ρ,R,hr,hρ,hR,hmargin⟩:=ZVL ha₀ hC₀ hH
  obtain ⟨U₀,K₀,hU₀,hUK,hKU,_⟩:=A.zKU
  have hball:=zero_lt_one.trans_le A.zw8
  have hballr:A.zeR*(r/A.zeR)=r:=
    mul_div_cancel₀ r hball.ne'
  refine ⟨p,p',C,C',L,hC,hC',hL,r/A.zeR,ρ,R,div_pos hr hball,hρ,hR,?_⟩
  intro z hz hz1 a hcover Q w hw hQ hup hlow F hF τ s hs hs1 D hD B hB hBD hphase hjets hgeom
  rw [hballr]
  let K:=fun i (j:(a i) × Fin 3)=>A.zif i (a i) (z^6) j.1.val
  let φ:=fun i (j:(a i) × Fin 3)=>
    za5 (w i j.1 j.2 • (Q i j.1).ξ j.2) ∘ pI
  have local_data (i:A.centers) (j:(a i) × Fin 3):
      ∃ c:zau za8 0 (A.zaj i F)
          (A.za3 i hF) (φ i j) (K i j) τ s,
      ∃ d:zbM c r ρ R (A.zaw i g.inner),
        (∀ m,c.C m=C m*(B m)^(p m))∧(∀ m,c.J m=1+2*B m)∧
        (∀ m,c.D m=0)∧
        (∀ x∈ c.e.source,d.cutoff (c.e x)=
          (w i j.1 j.2)⁻¹ * A.ztY i (pow_pos hz 6) (hcover i) j.1.val x)∧
        d.form=(fun _=>(Q i j.1).Q j.2)∧
        ∀ m,let b:=zhN p' C' B (fun l=>
          1+zm6 l (L l/z^(6*l)) (B l) 1) m;
          d.budgets.inv m≤ b∧d.budgets.chi m≤ b∧d.budgets.forms m≤ b∧
          d.budgets.pull m≤ b∧d.budgets.psi m≤ b∧d.budgets.normal m≤ b∧d.budgets.mode m≤ b:=by
    let ξ:=w i j.1 j.2 • (Q i j.1).ξ j.2
    have hξ:ξ≠ 0:=smul_ne_zero (ne_of_gt (zero_lt_one.trans_le (hw i j.1 j.2)))
      ((Q i j.1).nonzero j.2)
    obtain ⟨W,hW,hKW,hWmargin⟩:=hmargin ((Q i j.1).Q j.2) (hQ i j.1 j.2)
      (A.zaw i g.inner) (A.zPN g i).continuous
      (hup i j.1 j.2) (zad (K i j)) (hlow i j.1 j.2)
    let f:zah (F:=ℝ) (zad (K i j)):=
      (w i j.1 j.2)⁻¹ • A.ztY i (pow_pos hz 6) (hcover i) j.1.val
    have hP (m:ℕ):1≤ L m/z^(6*m):=
      (one_le_div (pow_pos hz _)).mpr ((pow_le_one₀ hz.le hz1).trans (hL m))
    obtain ⟨V,hV,c,d,_,hcC,hcJ,hcD,hψ,hform,hbudget⟩:=hmean
      (A.za3 i hF) (K i j) hξ hW hKW (hU₀ i) (K₀ i) (hUK i)
      ((A.zyG i (a i) (z^6) j.1.val).trans (hKU i)) hD
      (by simpa only [A.zei] using fun x hx=>(hgeom i j.1 j.2 x hx).1)
      (by simpa only [A.zei] using fun x hx=>(hgeom i j.1 j.2 x hx).2.1)
      (by simpa only [A.zei] using fun x hx=>(hgeom i j.1 j.2 x hx).2.2.1)
      (by simpa only [A.zei] using fun x hx=>(hgeom i j.1 j.2 x hx).2.2.2)
      ((Q i j.1).Q j.2) hWmargin τ s hs hs1 B (fun m=>L m/z^(6*m)) hB hP
      (fun m=>⟨(hBD m).1,(hphase i j.1 j.2 m).1,(hphase i j.1 j.2 m).2 hξ,
        (hQ i j.1 j.2).trans (hBD m).2⟩)
      (by simpa only [A.zei] using hjets i) f
      (hcut i hz hz1 (hcover i) j.1.val s hs hs1 (w i j.1 j.2) (hw i j.1 j.2))
    exact ⟨c,d,hcC,hcJ,hcD,hψ,hform,hbudget⟩
  choose c d hcC hcJ hcD hψ hform hbudget using local_data
  refine ⟨c,d,fun i j m=>⟨hcC i j m,hcJ i j m,hcD i j m⟩,?_,hform,?_,hbudget⟩
  · intro i j x hx
    rw [hψ i j x hx]
    change (w i j.1 j.2)⁻¹ *
      (A.zaY i x * zd4 (a i) (z^6) j.1.val x)=_
    simp only [zPd,ZgN,div_eq_mul_inv]
    ring
  · intro i j
    exact (A.zRL i (pow_pos hz 6) (hcover i) j.1.val).trans (c i j).supportChart
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae
local instance Xl7:NormedAddCommGroup TF:=inferInstance
local instance Xl8:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xl5: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xl6: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xl9 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xma (p:M):NormedSpace ℝ (CT p):=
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
end SR.FS
end
section
open Set
namespace SR.zbj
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
end SR.zbj
end
section
open Set
open scoped ContDiff
namespace SR.RM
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
end SR.RM
namespace SR.zai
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
end SR.zai
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.zai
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
end SR.zai
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP JP.Perturbation zbj zai RM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma XcK (i:A.centers) (a:Finset Index) (h:ℝ) (k:Index)
    (F:M→ Space)
    (houter: ∀ p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    (ξ:SM.Base) (D:ℝ)
    (hgood: ∀ p∈ tsupport (zds (i:M) (A.weight i) a h k),
      Good (zcc F (i:M) p) ξ)
    (hn: ∀ p∈ tsupport (zds (i:M) (A.weight i) a h k),
      ‖zaF (zcc F (i:M) p) (-ξ.2,ξ.1)‖⁻¹≤ D):
    ∀ x∈ (zad (A.zif i a h k):Set SM.Base),
      Good (zak (sC ∘ A.zab i F) x) ξ∧
      ‖zaF (zak (sC ∘ A.zab i F) x)
        (-ξ.2,ξ.1)‖⁻¹≤ D:=by
  rintro x ⟨y,⟨p,hp,rfl⟩,rfl⟩
  have hpw:=zj8 (i:M) (A.weight i) a h k hp
  have he:=(zg8
    (A.zki F i houter hpw)).eq_of_nhds
  change zak (sC ∘ A.zab i F)
    (pI (chart (i:M) p))=zcc F (i:M) p at he
  rw [he]
  exact ⟨hgood p hp,hn p hp⟩
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open JP JP.Perturbation RM WE
local instance Xsj:NormedAddCommGroup TF:=inferInstance
local instance Xsk:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xsh: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xsi: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xsl (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xsm (p:M):NormedSpace ℝ (CT p):=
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
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open JP JP.Perturbation RM WE zai zbj
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open JP JP.Perturbation RM zai zbj
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.zai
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
end SR.zai
namespace SR.FS
open JP JP.Perturbation RM zai zbj
local instance ZZ8:NormedAddCommGroup TF:=inferInstance
local instance ZZ9:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance ZZ6: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance ZZ7: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xaa (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xab (p:M):NormedSpace ℝ (CT p):=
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
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open RM WE
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
end SR.FS
end
section
open Set Manifold Bundle MeasureTheory
open scoped ContDiff Manifold Topology
namespace SR.FS
open WE RM
local instance Xwn:NormedAddCommGroup TF:=inferInstance
local instance Xwo:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xwl: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xwm: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xwp (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xwq (p:M):NormedSpace ℝ (CT p):=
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
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace SR.RM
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
end SR.RM
namespace SR.FS
open JP RM WE
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation RM zai
local instance Xaq:NormedAddCommGroup TF:=inferInstance
local instance Xar:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xao: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xap: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xas (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xat (p:M):NormedSpace ℝ (CT p):=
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
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation RM zai zaI
local instance ZZW:NormedAddCommGroup TF:=inferInstance
local instance ZZX:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance ZZU: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance ZZV: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance ZZY (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance ZZZ (p:M):NormedSpace ℝ (CT p):=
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
end SR.FS
end
section
namespace SR.zbr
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
end SR.zbr
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation RM zai zaI
local instance ZZ2:NormedAddCommGroup TF:=inferInstance
local instance ZZ3:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance ZZ0: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance ZZ1: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance ZZ4 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance ZZ5 (p:M):NormedSpace ℝ (CT p):=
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
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation RM zai
local instance Xae:NormedAddCommGroup TF:=inferInstance
local instance Xaf:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xac: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xad: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xag (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xah (p:M):NormedSpace ℝ (CT p):=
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
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation RM zai
local instance Xak:NormedAddCommGroup TF:=inferInstance
local instance Xal:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xai: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xaj: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xam (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xan (p:M):NormedSpace ℝ (CT p):=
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
end SR.FS
end
section
section
open Set Filter Manifold Bundle
open scoped ContDiff Topology BigOperators
namespace SR.FS
open zbr
local instance XrO:NormedAddCommGroup TF:=inferInstance
local instance XrP:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XrM:
    ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XrN:
    ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XrQ (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XrR (p:M):NormedSpace ℝ (CT p):=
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
lemma ZFi
    {G:ℕ→ M→ Space} {δ s:ℕ→ ℝ} {B:ℝ}
    (target: ∀ p:M,CT p)
    (hδ: ∀ n,δ n≠ 0) (hδ0:Tendsto δ atTop (𝓝 0))
    (hbound: ∀ n,A.TW (s n) 0 B
      (zbZ target (δ n) (G n)-target))
    (p:M) (v w:TangentSpace pM p):
    Tendsto (fun n=>inner ℝ (mfderiv pM sM (G n) p v)
      (mfderiv pM sM (G n) p w)) atTop (𝓝 (target p v w)):=by
  apply A.Zao (B:=B) target hδ hδ0 ?_ p v w
  intro n i x
  have hb:=(hbound n i).norm_le (mem_univ x)
  change ‖A.zaC (zbZ target (δ n) (G n)-target) x i‖ ≤ B at hb
  simpa only [A.zq4,Pi.sub_apply] using hb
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
lemma XfO
    {F:M→ Space} {U:ℕ→ M→ Space} {ρ δ s:ℕ→ ℝ} {B:ℝ}
    (hF:ContMDiff pM sM ∞ F)
    (hU: ∀ n,ContMDiff pM sM ∞ (U n))
    (hρ:Summable ρ)
    (hbound: ∀ m:ℕ,∀ᶠ n in atTop,A.WB 1 m (ρ n) (U n))
    (houter: ∀ i x,x∈ tsupport (A.weight i)→
      A.outer i=ᶠ[𝓝 x] (fun _=>1))
    (g:SmoothMetric M) (hδ: ∀ n,δ n≠ 0) (hδ0:Tendsto δ atTop (𝓝 0))
    (hdefect: ∀ n,A.TW (s n) 0 B
      (zbZ g.inner (δ n) (zjY F U n)-g.inner)):
    IsSmoothIsometricImmersion M g (zhj F U):=by
  obtain ⟨hs,hd⟩:=A.zJ4 hF hU hρ hbound houter
  refine ⟨hs,?_⟩
  intro p v w
  have hv:=((ContinuousLinearMap.apply ℝ Space (show Plane from v)).continuous.tendsto _).comp (hd p)
  have hw:=((ContinuousLinearMap.apply ℝ Space (show Plane from w)).continuous.tendsto _).comp (hd p)
  exact tendsto_nhds_unique (hv.inner hw)
    (A.ZFi g.inner hδ hδ0 hdefect p v w)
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
end SR.FS
end
end
section
namespace SR.zbr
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
end SR.zbr
end
section
open Filter
open scoped Topology BigOperators
namespace SR.zbr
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
end SR.zbr
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open zbr WE
local instance (p:Prop):Decidable p:=Classical.propDecidable p
local instance ZY9:NormedAddCommGroup TF:=inferInstance
local instance ZZa:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance ZY7: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance ZY8: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance ZZb (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance ZZc (p:M):NormedSpace ℝ (CT p):=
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
end SR.FS
end
section
open Filter
open scoped Topology
namespace SR.zbr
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
end SR.zbr
end
section
open Set Filter Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open zbr WE
local instance XDV:NormedAddCommGroup TF:=inferInstance
local instance XDW:NormedSpace ℝ TF:=inferInstance
local instance (p:Prop):Decidable p:=Classical.propDecidable p
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XDT: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XDU: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XDX (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XDY (p:M):NormedSpace ℝ (CT p):=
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
end SR.FS
end
section
open Set Filter Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open zbr
local instance XhW:NormedAddCommGroup TF:=inferInstance
local instance XhX:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XhO: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XhP: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xio (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xip (p:M):NormedSpace ℝ (CT p):=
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
lemma Zww (c:zgB d)
    (hF:ContMDiff pM sM ∞ F) {t:ℝ} (ht:0 < t) (htsmall:t≤ 1/32)
    (seed:c.Stage t 0): ∃ G:M→ Space,IsSmoothIsometricImmersion M g G:=
  ⟨_,c.Zfz hF ht htsmall seed⟩
end zgB
end SR.FS
namespace SR.FS
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
variable {g:SmoothMetric M} {F:M→ Space}
namespace zaI
lemma XjJ (d:zaI g F)
    (hF:ContMDiff pM sM ∞ F):
    ∃ a ρ B ε:ℝ,0 < a∧0 < ρ∧0 < B∧0 < ε∧ε≤ 1/32∧
    ∀ (t:ℝ),0 < t→ t < ε→ ∀ G:M→ Space,
    ContMDiff pM sM ∞ G→
    d.A.zcZ t 440 B G (zbZ g.inner (t^(10:ℝ)) G)→
    d.A.WB 1 2 (ρ/8) (G-F)→
    (∀ x,‖d.A.zaC (zbZ g.inner (t^(10:ℝ)) G) x-
      d.A.zaC g.inner x‖ ≤ a/8)→
    ∃ G':M→ Space,IsSmoothIsometricImmersion M g G':=by
  classical
  let c:=Classical.choice (d.ZLb hF)
  refine ⟨c.a,c.ρ,c.budget,min (c.ε 0) (1/32),c.a_pos,c.ρ_pos,c.budget_pos,
    lt_min (c.ε_pos 0) (by norm_num),min_le_right _ _,?_⟩
  intro t ht htε G hG hin hnear hmetric
  apply c.Zww hF ht (htε.le.trans (min_le_right _ _))
  refine ⟨0,G,hG,?_,?_,?_,?_⟩
  · exact htε.trans_le (min_le_left _ _)
  · simpa only [zbr.zda,zi2,ze4,
      Nat.zero_add,Nat.cast_ofNat,show 40*(10+1)=440 from rfl] using hin
  · simpa only [zgB.zvd,Finset.range_zero,Finset.sum_empty,
      mul_zero,add_zero] using hnear
  · simpa only [zbr.zda,ze4,Nat.zero_add,Nat.cast_ofNat] using hmetric
end zaI
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology BigOperators
namespace SR.FS
open zbr WE
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR.FS
open zbr
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
local instance XoI:NormedAddCommGroup TF:=inferInstance
local instance XoJ:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XoG: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XoH: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XoK (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XoL (p:M):NormedSpace ℝ (CT p):=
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
lemma XoM (c:zgB d)
    (hF:ContMDiff pM sM ∞ F)
    {t P Q C D e:ℝ} (ht:0 < t) (htsmall:t≤ 1/32) (htε:t < c.ε 0)
    (hP:0≤ P) (hC:0≤ C) (hD:0≤ D) (he:0≤ e)
    (hmap0:d.A.za1 2 0 1 P F) (hmap:d.A.za1 2 440 1 C F)
    (hmetric0:d.A.TW 1 0 Q g.inner)
    (hmetric:d.A.TW 1 440 D g.inner)
    (herror:d.A.TW t 440 ((t^(10:ℝ))^2*e) (zaA F-g.inner))
    (hMB:P+t*C≤ c.budget) (hHB:Q+t*D+e≤ c.budget)
    (hnear:(t^(10:ℝ))^2*P≤ c.ρ/8) (hemetric:e≤ c.a/8):
    ∃ seed:c.Stage t 0,seed.map=Real.sqrt (1-(t^(10:ℝ))^2) • F:=by
  exact c.zYP hF ht htsmall htε zero_lt_one
    (by linarith) hP hC hD he hmap0 hmap hmetric0 hmetric herror
    (by simpa only [div_one] using hMB) hHB hnear hemetric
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
end SR.FS
end
section
namespace SR.zbr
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
end SR.zbr
end
section
namespace SR.zbr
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
end SR.zbr
end
section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace SR.WE
variable {E V:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
end SR.WE
namespace SR.FS
open WE
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open RM JP JP.Perturbation
local instance XhS:NormedAddCommGroup TF:=inferInstance
local instance XhT:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XhQ: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XhR: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XhU (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XhV (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zQP (g:SmoothMetric M) (R c b V₀:ℝ):Prop:=
  ∀ N:ℕ,∃ η C Cv:ℝ,0 < η∧0≤ C∧0≤ Cv∧
      ∀ z:ℝ,0 < z→ z < η→ ∃ F:M→ Space,
        ContMDiff pM sM ∞ F∧
        A.WB 1 0 V₀ F∧A.WB z 442 Cv F∧
        A.za1 2 440 z (Cv/z^2) F∧
        A.TW 1 440 (C*z^(N+1)) (zaA F-g.inner)∧
        ∀ i x,x∈ (zad (A.zan i):Set SM.Base)→
          ‖zaX (sC ∘ A.zab i F) x‖ ≤ R∧
          c≤ NF.gramDet
            (zaX (sC ∘ A.zab i F) x).1
            (zaX (sC ∘ A.zab i F) x).2∧
          b≤ ‖zak (sC ∘ A.zab i F) x‖
public def ztn (g:SmoothMetric M) (R c b V₀:ℝ) (property:ℝ→ (M→ Space)→ Prop):Prop:=
  ∀ N:ℕ,∃ η C Cv:ℝ,0 < η∧0≤ C∧0≤ Cv∧
      ∀ z:ℝ,0 < z→ z < η→ ∃ F:M→ Space,
        ContMDiff pM sM ∞ F∧property z F∧
        A.WB 1 0 V₀ F∧A.WB z 442 Cv F∧
        A.za1 2 440 z (Cv/z^2) F∧
        A.TW 1 440 (C*z^(N+1)) (zaA F-g.inner)∧
        ∀ i x,x∈ (zad (A.zan i):Set SM.Base)→
          ‖zaX (sC ∘ A.zab i F) x‖ ≤ R∧
          c≤ NF.gramDet
            (zaX (sC ∘ A.zab i F) x).1
            (zaX (sC ∘ A.zab i F) x).2∧
          b≤ ‖zak (sC ∘ A.zab i F) x‖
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
lemma Xir (g:SmoothMetric M)
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    (R c b V₀:ℝ) (hc:0 < c) (hb:0 < b) (hV₀:0≤ V₀)
    (hfamily:A.zQP g R c b V₀):
    ∃ B:ℝ,1≤ B∧ ∀ ζ:ℝ,0 < ζ→ ∀ K:ℝ,0 < K→
    ∃ z:ℝ,0 < z∧z < ζ∧z≤ 1∧ ∃ F G:M→ Space,
      ContMDiff pM sM ∞ F∧IsSmoothIsometricImmersion M g G∧
      A.WB 1 2 (z^8/K) (G-F)∧
      (∀ i,WE.WB univ (z^2) 3 B
        (sC ∘ A.zab i F))∧
      ∀ i x,x∈ (zad (A.zan i):Set SM.Base)→
        ‖zaX (sC ∘ A.zab i F) x‖ ≤ R∧
        c≤ NF.gramDet
          (zaX (sC ∘ A.zab i F) x).1
          (zaX (sC ∘ A.zab i F) x).2∧
        b≤ ‖zak (sC ∘ A.zab i F) x‖ :=by
  have hdecorated:A.ztn g R c b V₀ (fun _ _=>True):=by
    intro N
    obtain ⟨η,C,Cv,hη,hC,hCv,hf⟩:=hfamily N
    refine ⟨η,C,Cv,hη,hC,hCv,?_⟩
    intro z hz hzη
    obtain ⟨F,hF,hFzero,hFwb,hFshift,herr,hgeom⟩:=hf z hz hzη
    exact ⟨F,hF,trivial,hFzero,hFwb,hFshift,herr,hgeom⟩
  obtain ⟨B,hB,hall⟩:=A.zKP g houter R c b V₀ hc hb hV₀
    (fun _ _=>True) hdecorated
  refine ⟨B,hB,?_⟩
  intro ζ hζ K hK
  obtain ⟨z,hz,hzζ,hz1,F,G,hF,_,hG,hclose,hread,hgeom⟩:=hall ζ hζ K hK
  exact ⟨z,hz,hzζ,hz1,F,G,hF,hG,hclose,hread,hgeom⟩
end SmoothingAtlas
end SR.FS
end
section
open Set
open scoped ContDiff
namespace SR.RM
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
end SR.RM
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open RM JP JP.Perturbation
local instance Xh0:NormedAddCommGroup TF:=inferInstance
local instance Xh1:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XhY: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XhZ: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xh2 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xh3 (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zWm [T2Space M] (g:SmoothMetric M)
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    (R c b V₀:ℝ) (hc:0 < c) (hb:0 < b) (hV₀:0≤ V₀)
    (property:ℝ→ (M→ Space)→ Prop)
    (hfamily:A.ztn g R c b V₀ property)
    (ζ:ℝ) (hζ:0 < ζ):
    ∃ z:ℝ,0 < z∧z < ζ∧z≤ 1∧ ∃ F G:M→ Space,
      ContMDiff pM sM ∞ F∧property z F∧
      IsSmoothIsometricImmersion M g G∧Nonempty (zaI g G)∧
      A.WB 1 2 (z^8) (G-F):=by
  obtain ⟨B,hB,hall⟩:=A.zKP g houter R c b V₀ hc hb hV₀ property hfamily
  obtain ⟨η,hη,hη1,hnormal⟩:=Zh7 R c B b hc (zero_le_one.trans hB) hb
  obtain ⟨D,hD,hball⟩:=A.zN2
  obtain ⟨z,hz,hzcap,hz1,F,G,hF,hproperty,hG,hclose,hread,hgeom⟩:=
    hall (min η ζ) (lt_min hη hζ) D (zero_lt_one.trans_le hD)
  have hzη:=hzcap.trans_le (min_le_left _ _)
  have hzζ:=hzcap.trans_le (min_le_right _ _)
  have hclose':A.WB 1 2 ((z^2)^4/D) (G-F):=by
    convert hclose using 1; ring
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
  intro i
  apply (hclose i).mono_const
  apply (div_le_iff₀ (zero_lt_one.trans_le hD)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hD (pow_nonneg hz.le 8)]
lemma Xiq [T2Space M] (g:SmoothMetric M)
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    (R c b V₀:ℝ) (hc:0 < c) (hb:0 < b) (hV₀:0≤ V₀)
    (hfamily:A.zQP g R c b V₀):
    ∃ G:M→ Space,IsSmoothIsometricImmersion M g G∧Nonempty (zaI g G):=by
  have hdecorated:A.ztn g R c b V₀ (fun _ _=>True):=by
    intro N
    obtain ⟨η,C,Cv,hη,hC,hCv,hf⟩:=hfamily N
    refine ⟨η,C,Cv,hη,hC,hCv,?_⟩
    intro z hz hzη
    obtain ⟨F,hF,hFzero,hFwb,hFshift,herr,hgeom⟩:=hf z hz hzη
    exact ⟨F,hF,trivial,hFzero,hFwb,hFshift,herr,hgeom⟩
  obtain ⟨z,hz,hz1,_,F,G,hF,_,hG,hgeometry,_⟩:=A.zWm
    g houter R c b V₀ hc hb hV₀ (fun _ _=>True) hdecorated 1 zero_lt_one
  exact ⟨G,hG,hgeometry⟩
end SmoothingAtlas
end SR.FS
end
section
open Set Filter
open scoped ContDiff Matrix Topology
namespace SR.za2
open SM RM NF VF
public def zIq:Set (zbI × Base):=
  {a | a.1∈ zcG∧0 < zgk a.1 a.2 a.2 ⬝ᵥ zbt a.1}
lemma ZB8:IsOpen zIq:=by
  apply isOpen_iff_mem_nhds.mpr
  intro a ha
  have hr:ContinuousAt (fun b:zbI × Base=>b.1) a:=continuous_fst.continuousAt
  have hp:=(zrH a.2 a.2 ha.1.1).comp
    (f:=fun b:zbI × Base=>(b.1,b.2,b.2)) (x:=a)
    (by fun_prop:ContinuousAt (fun b:zbI × Base=>(b.1,b.2,b.2)) a)
  have hn:=(zyX ha.1).continuousAt.comp hr
  have hdot:Continuous (fun p:Vec × Vec=>p.1 ⬝ᵥ p.2):=by
    unfold dotProduct
    fun_prop
  have hh:=hdot.continuousAt.comp (f:=fun b:zbI × Base=>
    (zgk b.1 b.2 b.2,zbt b.1)) (x:=a) (hp.prodMk hn)
  exact (hr.eventually (zz1.mem_nhds ha.1)).and
    (hh.eventually (isOpen_Ioi.mem_nhds ha.2))
lemma zF2 (F:RField 4) (z:ℝ) (p:Base):
    zbt (zaO F z p)=normalize (zaf F dy dy p):=rfl
lemma Zof {X:Type*} [TopologicalSpace X] [CompactSpace X]
    {F:RField 4} (hF:ContDiff ℝ ∞ F) {p:X→ Base} {v:X→ Base}
    (hp:Continuous p) (hv:Continuous v)
    (hD: ∀ x,NF.gramDet (zaa dx F (p x)) (zaa dy F (p x))≠ 0)
    (hB: ∀ x,zaf F dy dy (p x)≠ 0)
    (hpos: ∀ x,0 < zaf F (v x) (v x) (p x) ⬝ᵥ normalize (zaf F dy dy (p x))):
    ∃ δ:ℝ,0 < δ∧ ∀ x:X,∀ G:RField 4,ContDiff ℝ ∞ G→
      ‖zaO G 1 (p x)-zaO F 1 (p x)‖ < δ→
      ∀ z:ℝ,0 < zaf G (v x) (v x) (p x) ⬝ᵥ zbt (zaO G z (p x)):=by
  let f:=fun x=>(zaO F 1 (p x),v x)
  have hf:Continuous f:=((zpk hF 1).continuous.comp hp).prodMk hv
  have hmem (x:X):f x∈ zIq:=by
    refine ⟨ZNi 1 (hD x) (hB x),?_⟩
    simpa only [f,zjJ hF,zF2] using hpos x
  obtain ⟨δ,hδ,hsub⟩:=(isCompact_range hf).exists_cthickening_subset_open
    ZB8 (by rintro _ ⟨x,rfl⟩; exact hmem x)
  refine ⟨δ,hδ,?_⟩
  intro x G hG hclose z
  have hm:(zaO G 1 (p x),v x)∈ zIq:=by
    apply hsub
    apply Metric.thickening_subset_cthickening
    apply Metric.mem_thickening_iff.mpr
    refine ⟨f x,mem_range_self x,?_⟩
    change dist (zaO G 1 (p x),v x) (zaO F 1 (p x),v x) < δ
    rwa [dist_prod_same_right,dist_eq_norm]
  simpa only [zjJ hG,zF2] using hm.2
lemma Zoc {X:Type*} [TopologicalSpace X] [CompactSpace X]
    {F:RField 4} (hF:ContDiff ℝ ∞ F) {p:X→ Base} {v:X→ Base} {n:X→ Vec}
    (hp:Continuous p) (hv:Continuous v) (hn:Continuous n)
    (hD: ∀ x,NF.gramDet (zaa dx F (p x)) (zaa dy F (p x))≠ 0)
    (hB: ∀ x,zaf F dy dy (p x)≠ 0)
    (havoid: ∀ x,n x≠ -normalize (zaf F dy dy (p x)))
    (hpos: ∀ x,0 < zaf F (v x) (v x) (p x) ⬝ᵥ n x)
    (κ:X→ ℝ)
    (hGauss: ∀ x,zco (zaq F dx dx) (zaq F dx dy)
      (zaq F dy dy) (p x)=κ x * NF.gramDet (zaa dx F (p x)) (zaa dy F (p x)))
    (hQ: ∀ x,0 < zbs F dy (v x) (p x) (κ x)):
    ∃ δ:ℝ,0 < δ∧ ∀ x:X,∀ G:RField 4,ContDiff ℝ ∞ G→ ∀ m:Vec,
      ‖zaO G 1 (p x)-zaO F 1 (p x)‖ < δ→
      ‖m-n x‖ < δ→ ∀ z:ℝ,
      zaf G dy dy (p x)≠ 0∧
      m≠ -zbt (zaO G z (p x))∧
      0 < zaf G (v x) (v x) (p x) ⬝ᵥ m∧
      0 < zaf G (v x) (v x) (p x) ⬝ᵥ zbt (zaO G z (p x)):=by
  obtain ⟨δa,hδa,ha⟩:=zI6 hF hp hn continuous_const hD hB havoid
  obtain ⟨δp,hδp,hpair⟩:=zI7 hF hp hn hv hD hpos
  obtain ⟨δn,hδn,hpref⟩:=Zof hF hp hv hD hB
    (fun x=>ZHp hF (p x) dy (v x) (κ x) (hD x) (hB x) (hGauss x) (hQ x))
  let δ:=min δa (min δp δn)
  have hδa':δ≤ δa:=min_le_left _ _
  have hδp':δ≤ δp:=(min_le_right _ _).trans (min_le_left _ _)
  have hδn':δ≤ δn:=(min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,lt_min hδa (lt_min hδp hδn),?_⟩
  intro x G hG m hGclose hm z
  obtain ⟨hB',hanti⟩:=ha x G hG m (hGclose.trans_le hδa') (hm.trans_le hδa')
  exact ⟨hB',by simpa only [zF2] using hanti,
    hpair x G hG m (hGclose.trans_le hδp') (hm.trans_le hδp'),
    hpref x G hG (hGclose.trans_le hδn') z⟩
end SR.za2
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open JP zbh RM SM za2 VF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZpR
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    (n:zct F)
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    (i:A.centers) (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {C:Set M} (hC:IsCompact C)
    (hCs:C ⊆ ((chart (i:M)).trans e).source)
    (hw: ∀ p∈ C,A.weight i p≠ 0)
    (v:SM.Base→ SM.Base) (hv:Continuous v)
    (hB: ∀ p∈ C,zaf (A.zao i e.symm F) dy dy
      (zac (e (chart (i:M) p)))≠ 0)
    (havoid: ∀ p∈ C,sC (n.vector p)≠
      -normalize (zaf (A.zao i e.symm F) dy dy
        (zac (e (chart (i:M) p)))))
    (hpositive: ∀ p∈ C,
      let q:=zac (e (chart (i:M) p))
      0 < zaf (A.zao i e.symm F) (v q) (v q) q ⬝ᵥ
        sC (n.vector p))
    (hcross: ∀ p∈ C,
      let q:=zac (e (chart (i:M) p))
      let H:=A.zao i e.symm F
      0 < zbs H dy (v q) q
        (zcu (zaq H dx dx) (zaq H dx dy) (zaq H dy dy) q)):
    ∃ ρ:ℝ,0 < ρ∧ ∀ G V W:M→ Space,
      ContMDiff pM sM ∞ G→ ContMDiff pM sM ∞ V→
      ContMDiff pM sM ∞ W→ ∀ b c:ℝ,0≤ b→ 0≤ c→ b+c < ρ→
      A.WB 1 2 b (G-F)→ A.WB 1 2 c (W-V)→
      ∀ O:Set M,(∀ y∈ O,V=ᶠ[𝓝 y] G)→ ∀ p∈ C ∩ closure O,∀ z:ℝ,
      let q:=zac (e (chart (i:M) p))
      let H:=A.zao i e.symm W
      0 < zaf H (v q) (v q) q ⬝ᵥ sC (A.zef W n.vector p)∧
      0 < zaf H (v q) (v q) q ⬝ᵥ zbt (zaO H z q):=by
  have:CompactSpace C:=isCompact_iff_compactSpace.mp hC
  let Q:C→ JP.Base:=fun p=>e (chart (i:M) p)
  have hQ:Continuous Q:=((chart (i:M)).trans e).continuousOn.comp_continuous
    continuous_subtype_val (fun p=>hCs p.property)
  have hK:IsCompact (Set.range Q):=isCompact_range hQ
  obtain ⟨S,hS,hKS,hSc,_⟩:=zax.zjM hK isOpen_univ (subset_univ _)
  have hD (p:C):=A.zAP i e he hi hF (hCs p.property) (hw p p.property)
  let H:=A.zao i e.symm F
  let κ:C→ ℝ:=fun p=>zcu (zaq H dx dx)
    (zaq H dx dy) (zaq H dy dy) (zac (Q p))
  obtain ⟨δ,hδ,hstab⟩:=Zoc (A.zfM i hi hF.1)
    (zac.continuous.comp hQ) (hv.comp (zac.continuous.comp hQ))
    (sC.continuous.comp (n.smooth.continuous.comp continuous_subtype_val))
    hD (fun p:C=>hB p p.property) (fun p:C=>havoid p p.property)
    (fun p:C=>hpositive p p.property) κ
    (fun p=>zzh H _ (hD p))
    (fun p:C=>hcross p p.property)
  obtain ⟨ρ,hρ,hcontrol⟩:=A.zDE A hF.1
    (IsSmoothIsometricImmersion.mfderiv_injective hF) n houter i hi hS hSc hδ
  refine ⟨ρ,hρ,?_⟩
  intro G V W hG hV hW b c hb hc hbc hGF hWV O hext p hp z
  let P:=zAK (i:M) e O
  have hP:=zNe (i:M) e O
  obtain ⟨_,hn,hj⟩:=hcontrol G V W hG hV hW b c hb hc hbc hGF hWV O P
    (fun y hy=>(hP y hy).1) (fun y hy=>(hP y hy).2) hext p hp.2
    (Q ⟨p,hp.1⟩) ⟨zNd (i:M) e O (hCs hp.1) hp.2,
      hKS (mem_range_self (⟨p,hp.1⟩:C))⟩
  have hh:=hstab (⟨p,hp.1⟩:C) _ (A.zfM i hi hW) _ hj hn z
  exact ⟨hh.2.2.1,hh.2.2.2⟩
end SmoothingAtlas
end SR.FS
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
lemma Ztr (i:A.centers) {F n:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (hI: ∀ p,Function.Injective (zbB F p))
    (hn:ContMDiff pM sM ∞ n)
    (houter: ∀ j p,p∈ tsupport (A.weight j)→ A.outer j=ᶠ[𝓝 p] (fun _=>1))
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {D:Set M} (hD:IsOpen D)
    (E:Set M) (hE:E.Finite) (hEf:Disjoint E (frontier D))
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
    ∃ N:zct F,
      (∀ k p,p∈ C k→ sC (N.vector p)≠ -normalize (B k p))∧
      ∀ p∈ E,(p∈ D→ N.vector p=A.zm7 i e ν p)∧
        (p ∉ D→ N.vector p=A.zef F n p):=by
  have hf:frontier D ⊆ Eᶜ:=fun p hp he=>Set.disjoint_left.mp hEf he hp
  obtain ⟨W,hW,_,hWE,N,hNa,hNb,havoid⟩:=A.Zcs i hF hI
    hn houter e he hi Eᶜ hE.isClosed.isOpen_compl hD hf hU₀ hν hunit hnormal
    hDs hDe hDU hDw hproj hanti C hC B hB hin hout hpair
  refine ⟨N,havoid,?_⟩
  intro p hp
  have hpW:p ∉ W:=fun hw=>hWE hw hp
  refine ⟨fun hpD=>hNa p ⟨hpD,hpW⟩,?_⟩
  intro hpD
  have hpc:p ∉ closure D:=by
    intro hpc
    have hpf:p∈ frontier D:=by rw [hD.frontier_eq]; exact ⟨hpc,hpD⟩
    exact Set.disjoint_left.mp hEf hp hpf
  exact hNb p ⟨hpc,hpW⟩
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open JP zbh RM SM NF VF
variable {M κ:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M] [Fintype κ]
namespace SmoothingAtlas
variable (A B:SmoothingAtlas M)
lemma Zyd
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    (n:zct F)
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    (curves:κ→ zcb B)
    (hold: ∀ k p,p∈ (curves k).carrier→ (curves k).second F p≠ 0∧
      sC (n.vector p)≠ -normalize ((curves k).second F p))
    (i:A.centers) (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {D:Set M} (hD:IsOpen D) (hDr:interior (closure D)=D)
    (hDs:closure D ⊆ (chart (i:M)).source)
    (hDe:MapsTo (chart (i:M)) (closure D) e.source)
    (hDw: ∀ p∈ closure D,A.weight i p≠ 0)
    (E:Set M) (hE:E.Finite) (hEf:Disjoint E (frontier D)):
    ∃ ρ:ℝ,0 < ρ∧ ∀ G V W:M→ Space,
      ContMDiff pM sM ∞ G→ ContMDiff pM sM ∞ V→
      ∀ h:SmoothMetric M,IsSmoothIsometricImmersion M h W→
      ∀ b d:ℝ,0≤ b→ 0≤ d→ b+d < ρ→
      A.WB 1 2 b (G-F)→ A.WB 1 2 d (W-V)→
      (∀ p ∉ closure D,V=ᶠ[𝓝 p] G)→
      ∀ U₀:Set SM.Base,IsOpen U₀→ ∀ ν:SM.Base→ Vec,
      ContDiffOn ℝ ∞ ν U₀→
      (∀ x∈ U₀,ν x ⬝ᵥ ν x=1)→
      (∀ x∈ U₀,∀ v:SM.Base,
        SM.zaa v (A.zao i e.symm W) x ⬝ᵥ ν x=0)→
      MapsTo (fun p=>zac (e (chart (i:M) p))) (closure D) U₀→
      (∀ p∈ frontier D,sC (A.zef W n.vector p)≠
        -ν (zac (e (chart (i:M) p))))→
      (∀ k p,p∈ (curves k).carrier→ p∈ D→
        (curves k).second W p≠ 0∧
        ν (zac (e (chart (i:M) p)))≠ -normalize ((curves k).second W p))→
      (∀ k p,p∈ (curves k).carrier→ p∈ frontier D→
        0 < (curves k).second W p ⬝ᵥ ν (zac (e (chart (i:M) p)))∧
        0 < (curves k).second W p ⬝ᵥ sC (A.zef W n.vector p))→
      ∃ N:zct W,
        (∀ k p,p∈ (curves k).carrier→ (curves k).second W p≠ 0∧
          sC (N.vector p)≠ -normalize ((curves k).second W p))∧
        ∀ p∈ E,(p∈ D→ N.vector p=A.zm7 i e ν p)∧
          (p ∉ D→ N.vector p=A.zef W n.vector p):=by
  classical
  choose r hr hpres using fun k=>(curves k).Zxm A hF n houter
    (fun p hp=>(hold k p hp).1) (fun p hp=>(hold k p hp).2)
  obtain ⟨s,hs,_,hsr⟩:=zgo r hr
  obtain ⟨t,ht,hproj⟩:=A.zWD hF.1 n.smooth n.unit n.normal
    (fun j p hp=>A.zAS hF.1
      (IsSmoothIsometricImmersion.mfderiv_injective hF) houter j hp) zero_lt_one
  refine ⟨min s t,lt_min hs ht,?_⟩
  intro G V W hG hV h hW b d hb hd hbd hGF hWV hext U₀ hU₀ ν hν hunit hnormal hDU hanti hin hpair
  have hclosure (p:M) (hp:p ∉ D):p∈ closure (closure D)ᶜ:=by
    rwa [closure_compl,hDr]
  have hcurve (k:κ) (p:M) (hp:p∈ (curves k).carrier) (hpD:p ∉ D):=
    hpres k G V W hG hV hW.1 b d hb hd
      ((hbd.trans_le (min_le_left _ _)).trans_le (hsr k)) hGF hWV (closure D)ᶜ
      hext p ⟨hp,hclosure p hpD⟩
  have hpn (p:M) (hpD:p ∉ D):A.ze7 W n.vector p≠ 0:=
    (hproj G V W hG hV hW.1 b d hb hd (hbd.trans_le (min_le_right _ _)) hGF hWV
      (closure D)ᶜ hext p (hclosure p hpD)).1
  obtain ⟨N,havoid,hmatch⟩:=A.Ztr i hW.1
    (IsSmoothIsometricImmersion.mfderiv_injective hW) n.smooth houter e he hi hD E hE hEf
    hU₀ hν hunit hnormal hDs hDe hDU hDw hpn hanti
    (fun k=>(curves k).carrier) (fun k=>(curves k).compact.isClosed)
    (fun k=>(curves k).second W) (fun k=>((curves k).ZQA hW).continuous)
    (fun k p hp hpD=>(hin k p hp hpD).2)
    (fun k p hp hpD=>(hcurve k p hp (fun hpd=>hpD (subset_closure hpd))).2.2) hpair
  refine ⟨N,?_,hmatch⟩
  intro k p hp
  refine ⟨?_,havoid k p hp⟩
  by_cases hpD:p∈ D
  · exact (hin k p hp hpD).1
  · exact (hcurve k p hp hpD).2.1
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open JP zbh RM SM NF VF za2
variable {M κ:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M] [Fintype κ]
namespace SmoothingAtlas
variable (A B:SmoothingAtlas M)
lemma zXQ
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    (n:zct F)
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    (curves:κ→ zcb B)
    (hold: ∀ k p,p∈ (curves k).carrier→ (curves k).second F p≠ 0∧
      sC (n.vector p)≠ -normalize ((curves k).second F p))
    (i:A.centers) (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {D:Set M} (hD:IsOpen D) (hDr:interior (closure D)=D)
    (hDs:closure D ⊆ (chart (i:M)).source)
    (hDe:MapsTo (chart (i:M)) (closure D) e.source)
    (hDw: ∀ p∈ closure D,A.weight i p≠ 0)
    (E:Set M) (hE:E.Finite) (hEf:Disjoint E (frontier D))
    (v:κ→ SM.Base→ SM.Base) (hv: ∀ k,Continuous (v k))
    (hvector: ∀ k p,p∈ (curves k).carrier→ p∈ closure D→
      v k (zac (e (chart (i:M) p)))=
        fderiv ℝ (zbS ((curves k).index:M) (curves k).phase (i:M) e)
          ((curves k).coordinate p) dy)
    (hboundary: ∀ p∈ frontier D,
      zaf (A.zao i e.symm F) dy dy
        (zac (e (chart (i:M) p)))≠ 0∧
      sC (n.vector p)≠ -normalize (zaf (A.zao i e.symm F)
        dy dy (zac (e (chart (i:M) p)))))
    (hpositive: ∀ k p,p∈ (curves k).carrier→ p∈ frontier D→
      0 < (curves k).second F p ⬝ᵥ sC (n.vector p))
    (hcross: ∀ k p,p∈ (curves k).carrier→ p∈ frontier D→
      let q:=zac (e (chart (i:M) p))
      let H:=A.zao i e.symm F
      0 < zbs H dy (v k q) q
        (zcu (zaq H dx dx) (zaq H dx dy) (zaq H dy dy) q)):
    ∃ ρ:ℝ,0 < ρ∧ ∀ G V W:M→ Space,
      ContMDiff pM sM ∞ G→ ContMDiff pM sM ∞ V→
      ∀ h:SmoothMetric M,IsSmoothIsometricImmersion M h W→
      ∀ b d:ℝ,0≤ b→ 0≤ d→ b+d < ρ→
      A.WB 1 2 b (G-F)→ A.WB 1 2 d (W-V)→
      (∀ p ∉ closure D,V=ᶠ[𝓝 p] G)→
      ∀ z:ℝ,∀ U₀:Set SM.Base,IsOpen U₀→ ∀ ν:SM.Base→ Vec,
      ContDiffOn ℝ ∞ ν U₀→
      (∀ x∈ U₀,ν x ⬝ᵥ ν x=1)→
      (∀ x∈ U₀,∀ w:SM.Base,
        SM.zaa w (A.zao i e.symm W) x ⬝ᵥ ν x=0)→
      MapsTo (fun p=>zac (e (chart (i:M) p))) (closure D) U₀→
      (∀ p∈ frontier D,ν (zac (e (chart (i:M) p)))=
        zbt (zaO (A.zao i e.symm W) z
          (zac (e (chart (i:M) p)))))→
      (∀ k p,p∈ (curves k).carrier→ p∈ D→
        let q:=zac (e (chart (i:M) p))
        zaf (A.zao i e.symm W) (v k q) (v k q) q≠ 0∧
        ν q≠ -normalize (zaf (A.zao i e.symm W) (v k q) (v k q) q))→
      ∃ N:zct W,
        (∀ k p,p∈ (curves k).carrier→ (curves k).second W p≠ 0∧
          sC (N.vector p)≠ -normalize ((curves k).second W p))∧
        ∀ p∈ E,(p∈ D→ N.vector p=A.zm7 i e ν p)∧
          (p ∉ D→ N.vector p=A.zef W n.vector p):=by
  classical
  have hsource:closure D ⊆ ((chart (i:M)).trans e).source:=
    fun p hp=>⟨hDs hp,hDe hp⟩
  have hread {h:SmoothMetric M} {W:M→ Space} (hW:IsSmoothIsometricImmersion M h W)
      (k:κ) (p:M) (hp:p∈ (curves k).carrier) (hpD:p∈ closure D):
      (curves k).second W p=
        zaf (A.zao i e.symm W)
          (v k (zac (e (chart (i:M) p))))
          (v k (zac (e (chart (i:M) p))))
          (zac (e (chart (i:M) p))):=by
    rw [(curves k).zGE A i e he hi hW hp (hsource hpD) (hDw p hpD),
      hvector k p hp hpD]
  obtain ⟨r,hr,hglue⟩:=A.Zyd B hF n houter curves hold i e he hi
    hD hDr hDs hDe hDw E hE hEf
  obtain ⟨a,ha,hanti⟩:=A.zTj A hF n houter i e he hi
    (isClosed_frontier.isCompact) (fun p hp=>hsource (frontier_subset_closure hp))
    (fun p hp=>hDw p (frontier_subset_closure hp))
    (fun p hp=>(hboundary p hp).1) (fun p hp=>(hboundary p hp).2)
  have hpair (k:κ):=A.ZpR hF n houter i e he hi
    ((curves k).compact.inter_right isClosed_frontier)
    (fun p hp=>hsource (frontier_subset_closure hp.2))
    (fun p hp=>hDw p (frontier_subset_closure hp.2)) (v k) (hv k)
    (fun p hp=>(hboundary p hp.2).1) (fun p hp=>(hboundary p hp.2).2)
    (fun p hp=>by dsimp only; rw [← hread hF k p hp.1 (frontier_subset_closure hp.2)]; exact hpositive k p hp.1 hp.2)
    (fun p hp=>hcross k p hp.1 hp.2)
  choose t ht hpair' using hpair
  obtain ⟨s,hs,_,hst⟩:=zgo t ht
  refine ⟨min r (min a s),lt_min hr (lt_min ha hs),?_⟩
  intro G V W hG hV h hW b d hb hd hbd hGF hWV hext z U₀ hU₀ ν hν hunit hnormal hDU hcanonical hlocal
  have hbd_r:=hbd.trans_le (min_le_left r (min a s))
  have hbd_a:=hbd.trans_le ((min_le_right r (min a s)).trans (min_le_left a s))
  have hbd_s:=hbd.trans_le ((min_le_right r (min a s)).trans (min_le_right a s))
  have hclosure (p:M) (hp:p∈ frontier D):p∈ closure (closure D)ᶜ:=by
    rw [closure_compl,hDr]
    exact hD.frontier_eq ▸ hp |>.2
  apply hglue G V W hG hV h hW b d hb hd hbd_r hGF hWV hext U₀ hU₀ ν hν hunit hnormal hDU
  · intro p hp
    rw [hcanonical p hp,zF2]
    exact (hanti G V W hG hV hW.1 b d hb hd hbd_a hGF hWV (closure D)ᶜ hext p
      ⟨hp,hclosure p hp⟩).2.2
  · intro k p hp hpD
    rw [hread hW k p hp (subset_closure hpD)]
    exact hlocal k p hp hpD
  · intro k p hp hpD
    rw [hread hW k p hp (frontier_subset_closure hpD),hcanonical p hpD]
    have hh:=hpair' k G V W hG hV hW.1 b d hb hd (hbd_s.trans_le (hst k))
      hGF hWV (closure D)ᶜ hext p ⟨⟨hp,hpD⟩,hclosure p hpD⟩ z
    exact ⟨hh.2,hh.1⟩
end SmoothingAtlas
end SR.FS
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR.za2
open SM
lemma zSB {U K:Set Base} (hU:IsOpen U) (hKU:K ⊆ U)
    {α:Base × ℝ→ ℝ} (hα:ContDiffOn ℝ ∞ α (U ×ˢ univ))
    (hper: ∀ x∈ U,Function.Periodic (fun t=>α (x,t)) 1)
    {τ:Base→ ℝ} {Λ:ℝ}
    (hturn: ∀ x∈ K,∀ t∈ Ico (0:ℝ) 1,
      deriv (fun s=>α (x,s)) t=0↔t=0 ∨ t=τ x)
    (hlarge: ∀ x∈ K,
      Λ < fderiv ℝ (fun y=>α (y,0)) x dy∧
      Λ < fderiv ℝ (fun y=>α (y,τ x)) x dy):
    ∀ x∈ K,∀ t∈ Icc (0:ℝ) 1,
      fderiv ℝ α (x,t) (0,1)=0→ Λ < fderiv ℝ α (x,t) (dy,0):=by
  intro x hx t ht hz
  have hxU:=hKU hx
  have hs (t:ℝ):fderiv ℝ (fun y=>α (y,t)) x dy=fderiv ℝ α (x,t) (dy,0):=
    zEe
      ((hα.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hxU,mem_univ t⟩)).differentiableAt (by simp)) dy
  rw [← hs]
  rcases lt_or_eq_of_le ht.2 with ht1 | rfl
  · have hd:deriv (fun s=>α (x,s)) t=0:=by
      rw [(zeT.zji hU hα hxU t).deriv]
      exact hz
    rcases (hturn x hx t ⟨ht.1,ht1⟩).mp hd with rfl | rfl
    · exact (hlarge x hx).1
    · exact (hlarge x hx).2
  · have he:(fun y=>α (y,1))=ᶠ[𝓝 x] (fun y=>α (y,0)):=by
      filter_upwards [hU.mem_nhds hxU] with y hy
      simpa only [zero_add] using hper y hy 0
    rw [he.fderiv_eq]
    exact (hlarge x hx).1
end SR.za2
end
section
open Set Filter
open scoped ContDiff Topology Matrix
namespace SR.SV
open SM RM VF NF zai zbh za2
lemma ZjU {F n:Base→ Vec} {a:Base→ ℝ}
    (hF:ContDiff ℝ ∞ F) (ha:ContDiff ℝ ∞ a)
    {T U K P:Set Base} (hT:IsCompact T) (hU:IsOpen U) (hTU:T ⊆ U)
    (hn:ContDiffOn ℝ ∞ n U)
    (hI: ∀ p∈ U,Function.Injective (fderiv ℝ F p))
    (hN: ∀ p∈ U,zaa dx F p ⬝ᵥ n p=0∧zaa dy F p ⬝ᵥ n p=0∧
      n p ⬝ᵥ n p=1)
    (hHess: ∀ p∈ U,0 < zcp (zcB F) Prod.fst p dy dy)
    (haT: ∀ p∈ T,0≤ a p)
    (hboundary: ∀ p∈ T,a p=0→ zaf F dy dy p≠ 0∧
      normalize (zaf F dy dy p)≠ -n p)
    (hK:IsCompact K) (hKT:K ⊆ T) (haK: ∀ p∈ K,0 < a p)
    (hP:P.Finite) (hPK:P ⊆ K)
    (hlocal: ∀ p∈ K \ P,∃ N:Set Base,IsOpen N∧p∈ N∧
      ∃ f:Base→ ℝ,ContDiffOn ℝ ∞ f N∧(∀ x∈ K ∩ N,f x=0)∧
        fderiv ℝ f p (0,1)≠ 0):
    ∃ sLo sHi D:ℝ,0 < sLo∧0 < sHi∧0≤ D∧
    ∀ H:ℝ,0≤ H→
    ∃ Z:TopologicalSpace.Opens zbo,zax.zaZ F '' T ⊆ Z∧
      ∃ e₁ e₂:zbo→ Vec,
        ContDiffOn ℝ ∞ e₁ Z∧ContDiffOn ℝ ∞ e₂ Z∧
        (∀ j∈ Z,e₁ j ⬝ᵥ e₁ j=1∧e₂ j ⬝ᵥ e₂ j=1∧e₁ j ⬝ᵥ e₂ j=0∧
          j.2 1 ⬝ᵥ e₁ j=0∧j.2 4 ⬝ᵥ e₁ j=0∧j.2 1 ⬝ᵥ e₂ j=0∧j.2 4 ⬝ᵥ e₂ j=0)∧
      ∃ l:Loop (zg1 Z),
        (∀ J,l.amplitude J=a (decode J).1)∧
        (∃ W:Set zbo,IsOpen W∧
          zax.zaZ F '' {p∈ T | a p=0} ⊆ W∧
          ∀ J,decode J∈ W→ a (decode J).1=0→ ∀ t,l.velocity (J,t)=normal J)∧
        ∃ α:zbo × ℝ→ ℝ,ContDiffOn ℝ ∞ α (Z ×ˢ univ)∧
          (∀ j∈ Z,Function.Periodic (fun t=>α (j,t)) 1)∧
          (∀ J t,l.velocity (J,t)=zcY (normal J) (a (decode J).1) •
            direction (e₁ (decode J)) (e₂ (decode J)) (α (decode J,t)))∧
          ∀ x∈ K,∀ t∈ Icc (0:ℝ) 1,
            let J:=zfr F a e₁ e₂ α (x,t)
            J∈ zcG∧
            sLo≤ zbE J 0∧zbE J 0≤ sHi∧
            |zbE J 1| ≤ D∧
            (zbE J 3=0→ H+2 < |zbE J 2|):=by
  obtain ⟨Ω,hTΩ,hΩ,e₁,e₂,h₁,h₂,hframe,hloop⟩:=
    ZjT hF ha hT hU hTU hn hI hN hHess haT hboundary
      hK hKT haK hP hPK hlocal
  have hKΩ:zax.zaZ F '' K ⊆ Ω:=(image_mono hKT).trans hTΩ
  obtain ⟨sLo,sHi,D,hsLo,hsHi,hD0,hthreshold⟩:=
    zTf hF ha hΩ hK hKΩ h₁ h₂ hframe
  refine ⟨sLo,sHi,D,hsLo,hsHi,hD0,?_⟩
  intro H hH
  obtain ⟨Λ,hΛ,hprofile⟩:=hthreshold H hH
  obtain ⟨Z,hTZ,hZΩ,l,hamp,hzero,α,hα,hper,hvel,τ,hturn,hlarge⟩:=hloop Λ
  refine ⟨Z,hTZ,e₁,e₂,h₁.mono hZΩ,h₂.mono hZΩ,
    (fun j hj=>hframe j (hZΩ hj)),l,hamp,hzero,α,hα,hper,hvel,?_⟩
  have hKZ:zax.zaZ F '' K ⊆ Z:=(image_mono hKT).trans hTZ
  let W:Set Base:=zax.zaZ F ⁻¹' Z
  have hσ:=zax.zjU hF
  have hW:IsOpen W:=Z.isOpen.preimage hσ.continuous
  have hKW:K ⊆ W:=fun x hx=>hKZ (mem_image_of_mem _ hx)
  have hα':ContDiffOn ℝ ∞ (fun z:Base × ℝ=>α (zax.zaZ F z.1,z.2))
      (W ×ˢ univ):=
    hα.comp ((hσ.comp contDiff_fst).prodMk contDiff_snd).contDiffOn (fun _ hz=>⟨hz.1,hz.2⟩)
  have hturn':=zSB hW hKW hα'
    (fun x hx=>hper (zax.zaZ F x) hx) hturn hlarge
  intro x hx t ht
  obtain ⟨hreg,hlo,hhi,hd,hN⟩:=hprofile Z hKZ hZΩ α hα x hx t
  refine ⟨hreg,hlo,hhi,hd,?_⟩
  intro hz
  apply hN
  apply hturn' x hx t ht
  exact (Zg0 hΩ hframe α
    (hKΩ (mem_image_of_mem _ hx)) t).mp hz
end SR.SV
end
section
open Set
open scoped ContDiff
namespace SR.JP
public def zdJ:LowJet→L[ℝ] Base:=
  ContinuousLinearMap.pi (fun i=>ContinuousLinearMap.proj (.inl i))
@[simp] lemma Xq3 (J:LowJet) (i:Fin 2):
    zdJ J i=J (.inl i):=rfl
@[simp] lemma zqq (G:Base→ Space) (p:Base):
    zdJ (lowJet G p)=p:=by
  ext i
  rfl
@[simp] lemma ZEj (H:Base→ Space) (p:Base):
    zdJ (zeE H p)=0:=by
  ext i
  rfl
public def zvc (a:Base→ ℝ):LowJet→ ℝ:=fun J=>a (zdJ J)
lemma ZSj {a:Base→ ℝ} (ha:ContDiff ℝ ∞ a):
    ContDiff ℝ ∞ (zvc a):=ha.comp zdJ.contDiff
@[simp] lemma XE7 (a:Base→ ℝ) (G:Base→ Space) (p:Base):
    zvc a (lowJet G p)=a p:=by
  simp only [zvc,zqq]
lemma XE8 {a:Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    (J:LowJet) (H:Base→ Space) (p:Base):
    fderiv ℝ (zvc a) J (zeE H p)=0:=by
  change fderiv ℝ (a ∘ zdJ) J (zeE H p)=0
  rw [fderiv_comp J (ha.differentiable (by simp) (zdJ J))
    zdJ.differentiableAt,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.fderiv,ZEj,map_zero]
end SR.JP
namespace SR.SV.Loop
open RM JP zaE zbm zaR
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
public def zdG (a:Base→ ℝ):Prop:=
  ∀ J∈ O,l.amplitude J=a (zdJ J)
lemma zCt {a:Base→ ℝ} (ha:l.zdG a)
    (G:JP.Base→ JP.Space) {p:JP.Base}
    (hp:lowJet G p∈ O):
    l.amplitude (lowJet G p)=a p:=by
  simpa only [zqq] using ha (lowJet G p) hp
lemma ZZS {a:Base→ ℝ} (ha:l.zdG a)
    (G H:JP.Base→ JP.Space) {p:JP.Base}
    (hG:lowJet G p∈ O) (hH:lowJet H p∈ O):
    l.amplitude (lowJet G p)=l.amplitude (lowJet H p):=
  (l.zCt ha G hG).trans (l.zCt ha H hH).symm
public def Zjl (a:Base→ ℝ) (ha:ContDiff ℝ ∞ a)
    (he:l.zdG a):SV.Loop O where
  amplitude:=zvc a
  smoothAmplitude:=(ZSj ha).contDiffOn
  velocity:=l.velocity
  smoothVelocity:=l.smoothVelocity
  periodic:=l.periodic
  gram_ne:=l.gram_ne
  nonzero J hJ:=by
    rw [show zvc a J=l.amplitude J from (he J hJ).symm]
    exact l.nonzero J hJ
  perpY:=l.perpY
  perpC:=l.perpC
  length J hJ t:=by
    rw [show zvc a J=l.amplitude J from (he J hJ).symm]
    exact l.length J hJ t
  mean:=l.mean
@[simp] lemma XIO (a:Base→ ℝ) (ha:ContDiff ℝ ∞ a)
    (he:l.zdG a) (J:LowJet):
    (l.Zjl a ha he).amplitude J=a (zdJ J):=rfl
lemma XIP (a:Base→ ℝ) (ha:ContDiff ℝ ∞ a)
    (he:l.zdG a):(l.Zjl a ha he).zdG a:=
  fun _ _=>rfl
lemma ZEB {a:Base→ ℝ} (ha:l.zdG a)
    {S:TopologicalSpace.Opens JP.Base}
    {G:JP.Base→ JP.Space} (hG:ContDiff ℝ ∞ G)
    (hGO:MapsTo (lowJet G) S O) (n:ℕ) (b c:Bool)
    (U:ℕ→ Family S Euclidean)
    (hU: ∀ i,zaD.Represents G (l.zf5 n i) (U i))
    (z:ℝ) {p:JP.Base} (hp:p∈ S):
    zbq.zkI (l.geometry G hG hGO) (cvV 0) U n b c z p=
      inner ℝ
        (fderiv ℝ (fun q=>zaE.toEuclidean (G q)) p
          (zbq.zfn (cvV 0) (cvV 1) b))
        (fderiv ℝ (fun q=>zaE.toEuclidean (G q)) p
          (zbq.zfn (cvV 0) (cvV 1) c)) +
      (if b && c then a p^2 else 0) +
        Perturbation.eval (l.zkJ n b c) z G (p,0):=by
  rw [l.ZEA hG hGO n b c U hU z hp,
    l.zCt ha G (hGO hp)]
end SR.SV.Loop
end
section
open Set
open scoped ContDiff Topology
namespace SR.SV.Loop
open RM JP
variable {O:TopologicalSpace.Opens LowJet}
public def restrict (l:SV.Loop O) (V:TopologicalSpace.Opens LowJet)
    (hVO:(V:Set LowJet) ⊆ O):SV.Loop V where
  amplitude:=l.amplitude
  smoothAmplitude:=l.smoothAmplitude.mono hVO
  velocity:=l.velocity
  smoothVelocity:=l.smoothVelocity.mono (Set.prod_mono hVO Subset.rfl)
  periodic J hJ:=l.periodic J (hVO hJ)
  gram_ne J hJ:=l.gram_ne J (hVO hJ)
  nonzero J hJ:=l.nonzero J (hVO hJ)
  perpY J hJ:=l.perpY J (hVO hJ)
  perpC J hJ:=l.perpC J (hVO hJ)
  length J hJ:=l.length J (hVO hJ)
  mean J hJ:=l.mean J (hVO hJ)
lemma ZPv (l:SV.Loop O)
    (V:TopologicalSpace.Opens LowJet) (hVO:(V:Set LowJet) ⊆ O)
    {a:Base→ ℝ} (ha:l.zdG a):
    (l.restrict V hVO).zdG a:=fun J hJ=>ha J (hVO hJ)
lemma ZeR (l:SV.Loop O)
    {a:Base→ ℝ} (ha:ContDiff ℝ ∞ a) (hamp:l.zdG a)
    {Q W:Set LowJet} (hQ:Q ⊆ O) (hW:IsOpen W)
    (hQW: ∀ J∈ Q,a (zdJ J)=0→ J∈ W)
    (hzero: ∀ J∈ W,a (zdJ J)=0→ ∀ t,l.velocity (J,t)=normal J):
    ∃ V:TopologicalSpace.Opens LowJet,Q ⊆ V∧(V:Set LowJet) ⊆ O∧
      ∃ l':SV.Loop V,l'.zdG a∧
        (l'.velocity=l.velocity)∧
        ∀ J∈ V,a (zdJ J)=0→ ∀ t,l'.velocity (J,t)=normal J:=by
  let C:Set LowJet:={J | a (zdJ J)≠ 0} ∪ W
  have hC:IsOpen C:=(isClosed_eq ((ha.comp zdJ.contDiff).continuous)
    continuous_const).isOpen_compl.union hW
  let V:TopologicalSpace.Opens LowJet:=⟨(O:Set LowJet) ∩ C,O.isOpen.inter hC⟩
  have hVO:(V:Set LowJet) ⊆ O:=inter_subset_left
  refine ⟨V,?_,hVO,l.restrict V hVO,l.ZPv V hVO hamp,rfl,?_⟩
  · intro J hJ
    refine ⟨hQ hJ,?_⟩
    by_cases hz:a (zdJ J)=0
    · exact Or.inr (hQW J hJ hz)
    · exact Or.inl hz
  · intro J hJ hz t
    have hJW:J∈ W:=hJ.2.resolve_left (not_not_intro hz)
    exact hzero J hJW hz t
end SR.SV.Loop
end
section
open Set Filter
open scoped ContDiff Topology Matrix
namespace SR.SV
open SM RM VF NF zai zbh za2
lemma ZY2 {F n:Base→ Vec} {a:Base→ ℝ}
    (hF:ContDiff ℝ ∞ F) (ha:ContDiff ℝ ∞ a)
    {T U K P:Set Base} (hT:IsCompact T) (hU:IsOpen U) (hTU:T ⊆ U)
    (hn:ContDiffOn ℝ ∞ n U)
    (hI: ∀ p∈ U,Function.Injective (fderiv ℝ F p))
    (hN: ∀ p∈ U,zaa dx F p ⬝ᵥ n p=0∧zaa dy F p ⬝ᵥ n p=0∧
      n p ⬝ᵥ n p=1)
    (hHess: ∀ p∈ U,0 < zcp (zcB F) Prod.fst p dy dy)
    (haT: ∀ p∈ T,0≤ a p)
    (hboundary: ∀ p∈ T,a p=0→ zaf F dy dy p≠ 0∧
      normalize (zaf F dy dy p)≠ -n p)
    (hK:IsCompact K) (hKT:K ⊆ T) (haK: ∀ p∈ K,0 < a p)
    (hP:P.Finite) (hPK:P ⊆ K)
    (hlocal: ∀ p∈ K \ P,∃ N:Set Base,IsOpen N∧p∈ N∧
      ∃ f:Base→ ℝ,ContDiffOn ℝ ∞ f N∧(∀ x∈ K ∩ N,f x=0)∧
        fderiv ℝ f p (0,1)≠ 0):
    ∃ sLo sHi D:ℝ,0 < sLo∧0 < sHi∧0≤ D∧
    ∀ H:ℝ,0≤ H→
    ∃ Z:TopologicalSpace.Opens zbo,zax.zaZ F '' T ⊆ Z∧
      ∃ e₁ e₂:zbo→ Vec,
        ContDiffOn ℝ ∞ e₁ Z∧ContDiffOn ℝ ∞ e₂ Z∧
        (∀ j∈ Z,e₁ j ⬝ᵥ e₁ j=1∧e₂ j ⬝ᵥ e₂ j=1∧e₁ j ⬝ᵥ e₂ j=0∧
          j.2 1 ⬝ᵥ e₁ j=0∧j.2 4 ⬝ᵥ e₁ j=0∧j.2 1 ⬝ᵥ e₂ j=0∧j.2 4 ⬝ᵥ e₂ j=0)∧
      ∃ O:TopologicalSpace.Opens JP.LowJet,(O:Set JP.LowJet) ⊆ zg1 Z∧
      ∃ l:Loop O,
        IsCompact (JP.lowJet (F ∘ zac) '' (zac ⁻¹' T))∧
        JP.lowJet (F ∘ zac) '' (zac ⁻¹' T) ⊆ O∧
        l.zdG (a ∘ zac)∧
        (∀ J∈ O,a (zac (JP.zdJ J))=0→
          ∀ t,l.velocity (J,t)=normal J)∧
        ∃ α:zbo × ℝ→ ℝ,ContDiffOn ℝ ∞ α (Z ×ˢ univ)∧
          (∀ j∈ Z,Function.Periodic (fun t=>α (j,t)) 1)∧
          (∀ J t,l.velocity (J,t)=zcY (normal J) (a (decode J).1) •
            direction (e₁ (decode J)) (e₂ (decode J)) (α (decode J,t)))∧
          ∀ x∈ K,∀ t∈ Icc (0:ℝ) 1,
            let J:=zfr F a e₁ e₂ α (x,t)
            J∈ zcG∧
            sLo≤ zbE J 0∧zbE J 0≤ sHi∧
            |zbE J 1| ≤ D∧
            (zbE J 3=0→ H+2 < |zbE J 2|):=by
  obtain ⟨sLo,sHi,D,hsLo,hsHi,hD0,hloop⟩:=
    ZjU hF ha hT hU hTU hn hI hN hHess haT hboundary
      hK hKT haK hP hPK hlocal
  refine ⟨sLo,sHi,D,hsLo,hsHi,hD0,?_⟩
  intro H hH
  obtain ⟨Z,hTZ,e₁,e₂,h₁,h₂,hframe,l,hl,⟨W,hW,hCW,hzero⟩,α,hα,hper,hvel,hprofiles⟩:=hloop H hH
  let Q:=JP.lowJet (F ∘ zac) '' (zac ⁻¹' T)
  have hQ:Q ⊆ zg1 Z:=by
    rintro _ ⟨p,hp,rfl⟩
    exact zQY hF (hTZ (mem_image_of_mem _ hp))
  have hepos (J:JP.LowJet):
      (decode J).1=zac (JP.zdJ J):=rfl
  have hamp:l.zdG (a ∘ zac):=by
    intro J _
    exact hl J
  have hQW: ∀ J∈ Q,(a ∘ zac) (JP.zdJ J)=0→
      J∈ decode ⁻¹' W:=by
    rintro _ ⟨p,hp,rfl⟩ hz
    rw [JP.zqq] at hz
    change decode (JP.lowJet (F ∘ zac) p)∈ W
    rw [zkB hF]
    exact hCW (mem_image_of_mem _ ⟨hp,hz⟩)
  have hz: ∀ J∈ decode ⁻¹' W,
      (a ∘ zac) (JP.zdJ J)=0→
      ∀ t,l.velocity (J,t)=normal J:=by
    intro J hJ haJ t
    apply hzero J hJ _ t
    rw [hepos]
    exact haJ
  obtain ⟨O,hQO,hOZ,l',ha',hvel',hz'⟩:=l.ZeR (ha.comp zac.contDiff) hamp
    hQ (hW.preimage zp3.continuous) hQW hz
  refine ⟨Z,hTZ,e₁,e₂,h₁,h₂,hframe,O,hOZ,l',?_,hQO,ha',hz',α,hα,hper,?_,hprofiles⟩
  · have hc:IsCompact (zac ⁻¹' T):=zac.toHomeomorph.isCompact_preimage.mpr hT
    exact hc.image (JP.zep (hF.comp zac.contDiff)).continuous
  · intro J t
    rw [hvel']
    exact hvel J t
end SR.SV
end
section
open Set
open scoped ContDiff Matrix
namespace SR.SV.Loop
open SM RM VF NF za2 zbh
open zaE
lemma zQW {F:SM.Base→ Vec} (hF:ContDiff ℝ ∞ F)
    {a:SM.Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    {Z:TopologicalSpace.Opens zbo} {O:TopologicalSpace.Opens JP.LowJet}
    (hOZ:(O:Set JP.LowJet) ⊆ zg1 Z) (l:Loop O)
    (hamp:l.zdG (a ∘ zac))
    {e₁ e₂:zbo→ Vec} (h₁:ContDiffOn ℝ ∞ e₁ Z) (h₂:ContDiffOn ℝ ∞ e₂ Z)
    {α:zbo × ℝ→ ℝ} (hα:ContDiffOn ℝ ∞ α (Z ×ˢ univ))
    (hvel: ∀ J∈ O,∀ t,l.velocity (J,t)=
      zcY (normal J) (a (decode J).1) •
        direction (e₁ (decode J)) (e₂ (decode J)) (α (decode J,t)))
    {S:TopologicalSpace.Opens JP.Base}
    (hGO:MapsTo (JP.lowJet (F ∘ zac)) S O)
    {p:JP.Base} (hp:p∈ S) (t:ℝ):
    zc0 (l.zfv (F ∘ zac) (hF.comp zac.contDiff)
      hGO p (t:zaR.Period))=
      zfr F a e₁ e₂ α (zac p,t):=by
  let σ:=JP.lowJet (F ∘ zac)
  let R₀:JP.LowJet→ ℝ:=fun J=>zcY (normal J) (a (decode J).1)
  have hA:ContDiff ℝ ∞ (fun J:JP.LowJet=>a (decode J).1):=
    ha.comp (contDiff_fst.comp zp3)
  have hR₀:ContDiffOn ℝ ∞ R₀ O:=zth l.zxQ hA.contDiffOn (by
    intro J hJ
    have hh:=l.nonzero J hJ
    rw [hamp J hJ] at hh
    exact hh)
  have he₁:=h₁.comp zp3.contDiffOn hOZ
  have he₂:=h₂.comp zp3.contDiffOn hOZ
  have hα₀:ContDiffOn ℝ ∞ (fun z:JP.LowJet × ℝ=>α (decode z.1,z.2))
      (O ×ˢ univ):=hα.comp ((zp3.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
        (fun _ hz=>⟨hOZ hz.1,hz.2⟩)
  rw [l.ZnD hR₀ he₁ he₂ hα₀ hvel
    (hF.comp zac.contDiff) hGO hp t]
  let X:=zaa dx F
  let Y:=zaa dy F
  let C:=zaa dy (zaa dy F)
  let v:SM.Base→ Vec:=fun x=>zdj (zax.zaZ F x)
  let Q:=X-v
  let R:SM.Base→ ℝ:=fun x=>zcY (v x) (a x)
  let E₁:=e₁ ∘ zax.zaZ F
  let E₂:=e₂ ∘ zax.zaZ F
  let β:SM.Base × ℝ→ ℝ:=fun z=>α (zax.zaZ F z.1,z.2)
  have hq:tangent ∘ σ=Q ∘ zac:=by
    funext x
    change (decode (σ x)).2 0 - zdj (decode (σ x))=_
    rw [show decode (σ x)=zax.zaZ F (zac x) from zkB hF x]
    rfl
  have hx:(slot 1) ∘ σ=X ∘ zac:=by
    funext x
    change (decode (σ x)).2 0=_
    rw [show decode (σ x)=zax.zaZ F (zac x) from zkB hF x]
    rfl
  have hy:(slot 2) ∘ σ=Y ∘ zac:=by
    funext x
    change (decode (σ x)).2 1=_
    rw [show decode (σ x)=zax.zaZ F (zac x) from zkB hF x]
    rfl
  have hc:(slot 6) ∘ σ=C ∘ zac:=by
    funext x
    change (decode (σ x)).2 4=_
    rw [show decode (σ x)=zax.zaZ F (zac x) from zkB hF x]
    rfl
  have hr:R₀ ∘ σ=R ∘ zac:=by
    funext x
    change zcY (zdj (decode (σ x))) (a (decode (σ x)).1)=_
    rw [show decode (σ x)=zax.zaZ F (zac x) from zkB hF x]
    rfl
  have he1:(e₁ ∘ decode) ∘ σ=E₁ ∘ zac:=by
    funext x
    exact congrArg e₁ (zkB hF x)
  have he2:(e₂ ∘ decode) ∘ σ=E₂ ∘ zac:=by
    funext x
    exact congrArg e₂ (zkB hF x)
  have hb:(fun z:JP.Base × ℝ=>α (decode (σ z.1),z.2))=
      fun z=>β (zac z.1,z.2):=by
    funext z
    rw [show decode (σ z.1)=zax.zaZ F (zac z.1) from zkB hF z.1]
  change zld (tangent ∘ σ) ((slot 1) ∘ σ) ((slot 2) ∘ σ) ((slot 6) ∘ σ)
    (R₀ ∘ σ) ((e₁ ∘ decode) ∘ σ) ((e₂ ∘ decode) ∘ σ)
    (fun z=>α (decode (σ z.1),z.2)) (JP.cvV 1) (p,t)=_
  rw [hq,hx,hy,hc,hr,he1,he2,hb]
  have hJ:=hGO hp
  have hZp:zax.zaZ F (zac p)∈ Z:=by
    rw [← zkB hF p]
    exact hOZ hJ
  have hD:gramDet (Y (zac p)) (C (zac p))≠ 0:=by
    have hh:=l.gram_ne _ hJ
    change gramDet ((decode (σ p)).2 1) ((decode (σ p)).2 4)≠ 0 at hh
    rw [show decode (σ p)=zax.zaZ F (zac p) from zkB hF p] at hh
    exact hh
  have hv:ContDiffAt ℝ ∞ v (zac p):=
    zgI (zbK hF dy).contDiffAt
      (zbK (zbK hF dy) dy).contDiffAt
      (zbK hF dx).contDiffAt hD
  have hn:v (zac p)≠ 0 ∨ a (zac p)≠ 0:=by
    have hh:=l.nonzero _ hJ
    rw [hamp _ hJ] at hh
    change zdj (decode (σ p))≠ 0 ∨ a (zac p)≠ 0 at hh
    rw [show decode (σ p)=zax.zaZ F (zac p) from zkB hF p] at hh
    exact hh
  have hdot:ContDiffAt ℝ ∞ (fun x=>v x ⬝ᵥ v x) (zac p):=
    ContDiffAt.sum (fun i _=>(contDiffAt_pi.mp hv i).mul (contDiffAt_pi.mp hv i))
  have hR:ContDiffAt ℝ ∞ R (zac p):=
    (hdot.add (ha.contDiffAt.pow 2)).sqrt (Real.sqrt_pos.mp (zrd hn)).ne'
  have hσ:=zax.zjU hF
  have hE1:=(h₁.contDiffAt (Z.isOpen.mem_nhds hZp)).comp _ hσ.contDiffAt
  have hE2:=(h₂.contDiffAt (Z.isOpen.mem_nhds hZp)).comp _ hσ.contDiffAt
  have hβ:ContDiffAt ℝ ∞ β (zac p,t):=
    (hα.contDiffAt ((Z.isOpen.prod isOpen_univ).mem_nhds ⟨hZp,mem_univ t⟩)).comp _
      ((hσ.comp contDiff_fst).prodMk contDiff_snd).contDiffAt
  rw [zSj (Q:=Q) (X:=X) (Y:=Y) (C:=C) (R:=R)
    (e₁:=E₁) (e₂:=E₂) (α:=β) zac.differentiableAt
    (((zbK hF dx).contDiffAt.sub hv).differentiableAt (by simp))
    (hR.differentiableAt (by simp)) (hE1.differentiableAt (by simp))
    (hE2.differentiableAt (by simp)) (hβ.differentiableAt (by simp)),zac.fderiv]
  have hd:zac.toContinuousLinearMap (JP.cvV 1)=dy:=zCF
  rw [hd]
  rfl
end SR.SV.Loop
end
section
open Set
open scoped ContDiff Matrix
namespace SR.SV.Loop
open SM RM VF NF za2 zbh
open zaE
lemma ZjH {F:SM.Base→ Vec} (hF:ContDiff ℝ ∞ F)
    {a:SM.Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    {Z:TopologicalSpace.Opens zbo} {O:TopologicalSpace.Opens JP.LowJet}
    (hOZ:(O:Set JP.LowJet) ⊆ zg1 Z) (l:Loop O)
    (hamp:l.zdG (a ∘ zac))
    {e₁ e₂:zbo→ Vec} (h₁:ContDiffOn ℝ ∞ e₁ Z) (h₂:ContDiffOn ℝ ∞ e₂ Z)
    {α:zbo × ℝ→ ℝ} (hα:ContDiffOn ℝ ∞ α (Z ×ˢ univ))
    (hvel: ∀ J∈ O,∀ t,l.velocity (J,t)=
      zcY (normal J) (a (decode J).1) •
        direction (e₁ (decode J)) (e₂ (decode J)) (α (decode J,t)))
    {S:TopologicalSpace.Opens JP.Base}
    (hGO:MapsTo (JP.lowJet (F ∘ zac)) S O)
    {p:JP.Base} (hp:p∈ S) (t:zaR.Period):
    ∃ s:ℝ,s∈ Icc (0:ℝ) 1∧
      zc0 (l.zfv (F ∘ zac) (hF.comp zac.contDiff)
        hGO p t)=zfr F a e₁ e₂ α (zac p,s):=by
  have ht:t∈ ((↑):ℝ→ zaR.Period) '' Icc (0:ℝ) (0+1):=by
    rw [AddCircle.coe_image_Icc_eq]
    trivial
  obtain ⟨s,hs,hst⟩:=ht
  refine ⟨s,by simpa only [zero_add] using hs,?_⟩
  rw [← hst]
  exact l.zQW hF ha hOZ hamp h₁ h₂ hα hvel hGO hp s
end SR.SV.Loop
end
section
open Set
open scoped ContDiff Matrix
namespace SR.SV
open SM RM VF NF za2
lemma ZTe {F n:Base→ Vec} {a:Base→ ℝ}
    (hF:ContDiff ℝ ∞ F) (ha:ContDiff ℝ ∞ a)
    {U:Set Base} {Ω Z:TopologicalSpace.Opens zbo}
    (hΩ:(Ω:Set zbo) ⊆ zkZ U n a)
    (hZΩ:(Z:Set zbo) ⊆ Ω)
    {e₁ e₂:zbo→ Vec} (h₁:ContDiffOn ℝ ∞ e₁ Ω) (h₂:ContDiffOn ℝ ∞ e₂ Ω)
    (hframe: ∀ j∈ Ω,e₁ j ⬝ᵥ e₁ j=1∧e₂ j ⬝ᵥ e₂ j=1∧e₁ j ⬝ᵥ e₂ j=0∧
      j.2 1 ⬝ᵥ e₁ j=0∧j.2 4 ⬝ᵥ e₁ j=0∧j.2 1 ⬝ᵥ e₂ j=0∧j.2 4 ⬝ᵥ e₂ j=0)
    {α:zbo × ℝ→ ℝ} (hα:ContDiffOn ℝ ∞ α (Z ×ˢ univ))
    {x:Base} (hxZ:zax.zaZ F x∈ Z) (t:ℝ):
    zbE (zfr F a e₁ e₂ α (x,t)) 0=
      Zg4 F a e₁ e₂ (x,α (zax.zaZ F x,t))∧
    zbE (zfr F a e₁ e₂ α (x,t)) 1=
      Zg3 F a e₁ e₂ (x,α (zax.zaZ F x,t)):=by
  let V:Set Base:=zax.zaZ F ⁻¹' Z
  have hσ:=zax.zjU hF
  have hV:IsOpen V:=Z.isOpen.preimage hσ.continuous
  have hmaps:MapsTo (zax.zaZ F) V Ω:=fun _ hx=>hZΩ hx
  have hD: ∀ x∈ V,gramDet (zaa dy F x) (zaa dy (zaa dy F) x)≠ 0:=
    fun x hx=>zlr (hΩ (hZΩ hx)).1
  have hv:ContDiffOn ℝ ∞ (fun x=>zdj (zax.zaZ F x)) V:=
    (zwO (fun j hj=>zlr (hΩ hj).1)).comp hσ.contDiffOn hmaps
  have hnonzero: ∀ x∈ V,zdj (zax.zaZ F x)≠ 0 ∨ a x≠ 0:=
    fun _ hx=>(hΩ (hZΩ hx)).2
  have hR:=zth hv ha.contDiffOn hnonzero
  have hx:=(zbK hF dx).contDiffOn (s:=V)
  have hy:=(zbK hF dy).contDiffOn (s:=V)
  have hc:=(zbK (zbK hF dy) dy).contDiffOn (s:=V)
  have hα':ContDiffOn ℝ ∞ (fun z:Base × ℝ=>α (zax.zaZ F z.1,z.2))
      (V ×ˢ univ):=
    hα.comp ((hσ.comp contDiff_fst).prodMk contDiff_snd).contDiffOn (fun _ hz=>⟨hz.1,hz.2⟩)
  have hnb:=hV.mem_nhds hxZ
  exact Zng
    (X:=zaa dx F) (Y:=zaa dy F) (C:=zaa dy (zaa dy F))
    (((hx.sub hv).contDiffAt hnb).differentiableAt (by simp))
    ((hR.contDiffAt hnb).differentiableAt (by simp))
    (((h₁.comp hσ.contDiffOn hmaps).contDiffAt hnb).differentiableAt (by simp))
    (((h₂.comp hσ.contDiffOn hmaps).contDiffAt hnb).differentiableAt (by simp))
    ((hα'.contDiffAt ((hV.prod isOpen_univ).mem_nhds (show (x,t)∈ V ×ˢ univ from ⟨hxZ,mem_univ t⟩))).differentiableAt (by simp))
    (hframe _ (hZΩ hxZ)) dy
end SR.SV
end
section
open Set
open scoped ContDiff Matrix
namespace SR.za2
open SM RM NF VF
variable {X:Type*} [TopologicalSpace X] [CompactSpace X]
lemma Zok (sLo K d:ℝ)
    (hsLo:0 < sLo) (hK:0≤ K) (hd:0≤ d):
    ∃ H:ℝ,0 < H∧ ∀ J:X→ zbI,Continuous J→
      (∀ x,J x∈ zcG)→
      (∀ x,sLo≤ zbE (J x) 0)→
      (∀ x,|zbE (J x) 1| ≤ d)→
      (∀ x,zbE (J x) 3=0→ H+2 < |zbE (J x) 2|)→
      ∃ η:ℝ,0 < η∧ ∀ z:ℝ,0 < z→ z < η→ ∀ x:X,
      ∀ F:RField 4,ContDiff ℝ ∞ F→ ∀ p:Base,
      ‖zaO F z p-J x‖ < η→
      -K≤ zco (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) p→
      ∀ b c:ℝ,(b≠ 0 ∨ c≠ 0)→
        zaf F (b,c) (b,c) p≠ 0∧
        normalize (zaf F (b,c) (b,c) p)≠
          -zbt (zaO F z p):=by
  obtain ⟨H,hH,hcurve⟩:=ZoF (X:=X)
    (sLo/2) K (d+1) (half_pos hsLo) hK (by linarith)
  refine ⟨H,hH,?_⟩
  intro J hJ hreg hlo hD hturn
  have hc:Continuous (fun x=>zbE (J x)):=by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (zyV (hreg x)).continuousAt.comp hJ.continuousAt
  let A:X→ ℝ:=fun x=>zbE (J x) 3
  let N₀:X→ ℝ:=fun x=>zbE (J x) 2
  have hA:Continuous A:=(continuous_apply 3).comp hc
  have hN₀:Continuous N₀:=(continuous_apply 2).comp hc
  obtain ⟨η₀,hη₀,hpreserve⟩:=hcurve univ isCompact_univ A N₀ hA hN₀
    (fun x _ hx=>hturn x hx)
  let ε:=min 1 (min (sLo/2) η₀)
  have hε:0 < ε:=lt_min zero_lt_one (lt_min (half_pos hsLo) hη₀)
  obtain ⟨δ,hδ,hprofile⟩:=zvY
    (isCompact_univ.image hJ) (by rintro _ ⟨x,_,rfl⟩; exact hreg x) ε hε
  refine ⟨min δ η₀,lt_min hδ hη₀,?_⟩
  intro z hz hzη x F hF p herror hcurv b c hbc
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
  have hdbound: |f.D| ≤ d+1:=by
    have hh:=abs_sub_le f.D (zbE (J x) 1) 0
    simp only [sub_zero] at hh
    linarith [hD x]
  have hh:=hpreserve z hz (hzη.trans_le (min_le_right _ _)) x (mem_univ x)
    f.S f.D f.N f.L _ b c hsmin hcurv hdbound hbc hN hL
  simpa only [hn] using f.zQX hF b c hh
end SR.za2
end
section
open Set
open scoped ContDiff Matrix
namespace SR.za2
open SM RM NF VF
private def zI1 (J:zbI) (v:ℝ × ℝ × ℝ):ℝ:=
  (zbE J 1 * v.1 + zbE J 0 * v.2.1)^2 + v.2.2 * v.1^2
private lemma Zra {J:zbI}
    (hJ:J∈ zcG) (v:ℝ × ℝ × ℝ):
    ContinuousAt (fun w:zbI × (ℝ × ℝ × ℝ)=>zI1 w.1 w.2) (J,v):=by
  have hc:ContinuousAt (fun w:zbI × (ℝ × ℝ × ℝ)=>
      zbE w.1) (J,v):=
    ContinuousAt.comp (f:=fun w:zbI × (ℝ × ℝ × ℝ)=>w.1)
      (x:=(J,v)) (zyV hJ).continuousAt continuous_fst.continuousAt
  have hS:=(continuous_apply 0).continuousAt.comp hc
  have hD:=(continuous_apply 1).continuousAt.comp hc
  have hb:ContinuousAt (fun w:zbI × (ℝ × ℝ × ℝ)=>w.2.1) (J,v):=
    (continuous_fst.comp continuous_snd).continuousAt
  have hcc:ContinuousAt (fun w:zbI × (ℝ × ℝ × ℝ)=>w.2.2.1) (J,v):=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt
  have hk:ContinuousAt (fun w:zbI × (ℝ × ℝ × ℝ)=>w.2.2.2) (J,v):=
    (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousAt
  exact (((hD.mul hb).add (hS.mul hcc)).pow 2).add (hk.mul (hb.pow 2))
lemma Zpy {X:Type*} [TopologicalSpace X] [CompactSpace X]
    {J:X→ zbI} (hJ:Continuous J)
    (hreg: ∀ x,J x∈ zcG)
    {b c k:X→ ℝ} (hb:Continuous b) (hc:Continuous c) (hk:Continuous k)
    (hpos: ∀ x,0 < (zbE (J x) 1 * b x +
      zbE (J x) 0 * c x)^2 + k x * b x^2):
    ∃ η:ℝ,0 < η∧ ∀ x:X,∀ H:zbI,‖H-J x‖ < η→
      H∈ zcG∧
      0 < (zbE H 1 * b x + zbE H 0 * c x)^2 + k x * b x^2:=by
  let V:Set (zbI × (ℝ × ℝ × ℝ)):=zcG ×ˢ univ
  let O:Set (zbI × (ℝ × ℝ × ℝ)):=
    V ∩ (fun w=>zI1 w.1 w.2) ⁻¹' Ioi 0
  have hcont:ContinuousOn (fun w=>zI1 w.1 w.2) V:=by
    intro w hw
    exact (Zra hw.1 w.2).continuousWithinAt
  have hO:IsOpen O:=hcont.isOpen_inter_preimage
    (zz1.prod isOpen_univ) isOpen_Ioi
  let f:X→ zbI × (ℝ × ℝ × ℝ):=fun x=>(J x,b x,c x,k x)
  have hf:Continuous f:=hJ.prodMk (hb.prodMk (hc.prodMk hk))
  have hfO:range f ⊆ O:=by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨hreg x,mem_univ _⟩,hpos x⟩
  obtain ⟨η,hη,hsub⟩:=(isCompact_range hf).exists_cthickening_subset_open hO hfO
  refine ⟨η,hη,?_⟩
  intro x H hclose
  have hH:(H,b x,c x,k x)∈ Metric.cthickening η (range f):=by
    apply Metric.thickening_subset_cthickening
    apply Metric.mem_thickening_iff.mpr
    refine ⟨f x,mem_range_self x,?_⟩
    change dist (H,(b x,c x,k x)) (J x,(b x,c x,k x)) < η
    rw [dist_prod_same_right,dist_eq_norm]
    exact hclose
  exact ⟨(hsub hH).1.1,(hsub hH).2⟩
lemma Zog {X:Type*} [TopologicalSpace X] [CompactSpace X]
    {J:X→ zbI} (hJ:Continuous J)
    (hreg: ∀ x,J x∈ zcG)
    {b c k:X→ ℝ} (hb:Continuous b) (hc:Continuous c) (hk:Continuous k)
    (hpos: ∀ x,0 < (zbE (J x) 1 * b x +
      zbE (J x) 0 * c x)^2 + k x * b x^2):
    ∃ η:ℝ,0 < η∧ ∀ x:X,∀ F:RField 4,ContDiff ℝ ∞ F→
      ∀ z:ℝ,∀ p:Base,‖zaO F z p-J x‖ < η→
      k x≤ zco (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) p→
      zaf F (b x,c x) (b x,c x) p≠ 0∧
      normalize (zaf F (b x,c x) (b x,c x) p)≠
        -zbt (zaO F z p):=by
  obtain ⟨η,hη,hclose⟩:=Zpy hJ hreg hb hc hk hpos
  refine ⟨η,hη,?_⟩
  intro x F hF z p herr hcurv
  obtain ⟨hactual,hpositive⟩:=hclose x (zaO F z p) herr
  obtain ⟨f,hn,_,hcoef⟩:=zD9 hF z p hactual
  have hpositive':0 < (f.D*b x+f.S*c x)^2+k x*b x^2:=by
    simpa only [hcoef,Matrix.cons_val_zero,Matrix.cons_val_one] using hpositive
  have hactualpos:0 < (f.D*b x+f.S*c x)^2+
      zco (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) p*b x^2:=
    hpositive'.trans_le (add_le_add_right (mul_le_mul_of_nonneg_right hcurv (sq_nonneg _)) _)
  have hcomp:=ZMh (N:=f.N) (L:=f.L) f.size_pos hactualpos
  simpa only [hn] using f.zQX hF (b x) (c x) (Or.inl hcomp)
end SR.za2
end
section
open Set
open scoped ContDiff Matrix
namespace SR.za2
open SM RM NF VF
variable {X:Type*} [TopologicalSpace X] [CompactSpace X]
lemma Zoj {C D:Set X}
    (hC:IsClosed C) (hD:IsClosed D) (hcover: ∀ x,x∈ C ∨ x∈ D)
    (sLo K d:ℝ) (hsLo:0 < sLo) (hK:0≤ K) (hd:0≤ d):
    ∃ H:ℝ,0 < H∧ ∀ J:X→ zbI,Continuous J→
      (∀ x,J x∈ zcG)→
      (∀ x,sLo≤ zbE (J x) 0)→
      (∀ x,|zbE (J x) 1| ≤ d)→
      (∀ x∈ D,zbE (J x) 3=0→ H+2 < |zbE (J x) 2|)→
      ∀ b c k:X→ ℝ,Continuous b→ Continuous c→ Continuous k→
      (∀ x,b x≠ 0 ∨ c x≠ 0)→ (∀ x,-K≤ k x)→
      (∀ x∈ C,0 < (zbE (J x) 1 * b x +
        zbE (J x) 0 * c x)^2 + k x*b x^2)→
      ∃ η:ℝ,0 < η∧ ∀ z:ℝ,0 < z→ z < η→ ∀ x:X,
      ∀ F:RField 4,ContDiff ℝ ∞ F→ ∀ p:Base,
      ‖zaO F z p-J x‖ < η→
      k x≤ zco (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) p→
      zaf F (b x,c x) (b x,c x) p≠ 0∧
      normalize (zaf F (b x,c x) (b x,c x) p)≠
        -zbt (zaO F z p):=by
  let:CompactSpace C:=isCompact_iff_compactSpace.mp hC.isCompact
  let:CompactSpace D:=isCompact_iff_compactSpace.mp hD.isCompact
  obtain ⟨H,hH,hcurve⟩:=Zok (X:=D) sLo K d hsLo hK hd
  refine ⟨H,hH,?_⟩
  intro J hJ hreg hS hDb hturn b c k hb hc hk hbc hkb hcollar
  obtain ⟨ηd,hηd,hinterior⟩:=hcurve (fun x=>J x.val) (hJ.comp continuous_subtype_val)
    (fun x=>hreg x.val) (fun x=>hS x.val) (fun x=>hDb x.val)
    (fun x=>hturn x.val x.property)
  obtain ⟨ηc,hηc,hcollar'⟩:=Zog (X:=C)
    (hJ.comp continuous_subtype_val) (fun x=>hreg x.val)
    (hb.comp continuous_subtype_val) (hc.comp continuous_subtype_val) (hk.comp continuous_subtype_val)
    (fun x=>hcollar x.val x.property)
  refine ⟨min ηc ηd,lt_min hηc hηd,?_⟩
  intro z hz hzη x F hF p herr hcurv
  rcases hcover x with hx | hx
  · exact hcollar' ⟨x,hx⟩ F hF z p (herr.trans_le (min_le_left _ _)) hcurv
  · exact hinterior z hz (hzη.trans_le (min_le_right _ _)) ⟨x,hx⟩ F hF p
      (herr.trans_le (min_le_right _ _)) ((hkb x).trans hcurv) (b x) (c x) (hbc x)
end SR.za2
end
section
open Set
open scoped ContDiff
namespace SR.zax
lemma Zjy (a t:ℝ): |zfE a t| ≤ 2 * Real.arctan |a| :=by
  have hab: |a * Real.cos t| ≤ |a| :=by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg a) (Real.abs_cos_le_one t)
  have hl:=Real.arctan_strictMono.monotone (neg_le_of_abs_le hab)
  have hu:=Real.arctan_strictMono.monotone (le_of_abs_le hab)
  rw [Real.arctan_neg] at hl
  rw [zfE,abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hl,hu⟩) (by norm_num)
lemma ZjA (a A h t:ℝ):
    |zhp a A 0 h t| ≤ |h| + 2 * Real.arctan |a| :=by
  calc
    |zhp a A 0 h t| = |h + zfE a (2 * Real.pi * t)| :=by
      simp [zhp,zfF]
    _≤ |h| + |zfE a (2 * Real.pi * t)| :=abs_add_le _ _
    _≤ |h| + 2 * Real.arctan |a| :=add_le_add_right (Zjy _ _) _
variable {E:Type} [NormedAddCommGroup E]
lemma ZRp {C W:Set E} (hW:IsOpen W) (hCW:C ⊆ W)
    {b:E→ ℝ} (hb:Continuous b) (hbC: ∀ x∈ C,b x=0)
    {ε:ℝ} (hε:0 < ε):
    ∃ V:Set E,IsOpen V∧C ⊆ V∧V ⊆ W∧ ∃ δ:ℝ,0 < δ∧
      ∀ (A s h:E→ ℝ) (ρ:E × ℝ→ ℝ),
        (∀ x∈ W,s x=0)→ (∀ x,|h x| < δ)→
        ∀ x∈ V,∀ t:ℝ,
        |zcm.zel ρ
          (fun z=>zhp (b z.1) (A z.1) (s z.1) (h z.1) z.2) (x,t)| < ε:=by
  let V:=W ∩ {x | 2 * Real.arctan |b x| < ε/2}
  have hV:IsOpen V:=hW.inter (isOpen_lt
    (continuous_const.mul (Real.continuous_arctan.comp hb.abs)) continuous_const)
  have hCV:C ⊆ V:=by
    intro x hx
    refine ⟨hCW hx,?_⟩
    simp only [mem_ofPred_eq,hbC x hx,abs_zero,Real.arctan_zero,mul_zero]
    positivity
  refine ⟨V,hV,hCV,inter_subset_left,ε/2,half_pos hε,?_⟩
  intro A s h ρ hs hh x hx t
  change |zhp (b x) (A x) (s x) (h x) (zcm.zb3 ρ x t)| < ε
  rw [hs x hx.1]
  have hxsmall:2 * Real.arctan |b x| < ε/2:=hx.2
  exact (ZjA _ _ _ _).trans_lt (by linarith [hh x])
end SR.zax
end
section
open Set
open scoped ContDiff
namespace SR.zax
open RM zf4
lemma Zmc {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {C L U Ω:Set JetBase} (hC:IsCompact C) (hL:IsCompact L) (hCL:C ⊆ L)
    (hU:IsOpen U) (hΩ:IsOpen Ω) (hCU:C ⊆ U) (hUΩ:U ⊆ Ω) (hLΩ:L ⊆ Ω)
    {R u v a:JetBase→ ℝ} (hR:ContDiffOn ℝ ∞ R Ω)
    (hu:ContDiffOn ℝ ∞ u Ω) (hv:ContDiffOn ℝ ∞ v Ω)
    (ha:ContDiffOn ℝ ∞ a Ω) (hRp: ∀ j∈ Ω,0 < R j)
    (hquad: ∀ j∈ Ω,R j ^ 2=u j ^ 2 + v j ^ 2 + a j ^ 2)
    (hup: ∀ j∈ U,0 < u j) (hvz: ∀ j∈ U,v j=0)
    (hap: ∀ j∈ L \ C,0 < a j) (haC: ∀ j∈ C,a j=0):
    ∃ W:Set JetBase,IsOpen W∧C ⊆ W∧W ⊆ U∧
      ∀ ε:ℝ,0 < ε→ ∃ V:Set JetBase,IsOpen V∧C ⊆ V∧V ⊆ W∧
      ∀ (K O P:Set Base),IsCompact K→ MapsTo (zaZ F) K L→
        IsOpen O→ K ⊆ O→ (∀ j∈ C,j.1 ∉ closure O)→
        P.Finite→ P ⊆ K→
        (∀ p∈ K \ P,∃ N:Set Base,IsOpen N∧p∈ N∧
          ∃ f:Base→ ℝ,ContDiffOn ℝ ∞ f N∧(∀ x∈ K ∩ N,f x=0)∧
            fderiv ℝ f p (0,1)≠ 0)→
      ∀ T:ℝ,∃ Z:Set JetBase,IsOpen Z∧L ⊆ Z∧Z ⊆ Ω∧
        ∃ α:JetBase × ℝ→ ℝ,ContDiffOn ℝ ∞ α (Z ×ˢ univ)∧
          (∀ j∈ Z,Function.Periodic (fun t=>α (j,t)) 1)∧
          (∀ j∈ Z,(∫ t in 0..1,![Real.cos (α (j,t)),Real.sin (α (j,t))])=
            ![u j/R j,v j/R j])∧
          (∀ j∈ V,∀ t,|α (j,t)| < ε)∧
          (∃ W':Set JetBase,IsOpen W'∧C ⊆ W'∧W' ⊆ W∧
            ∀ j∈ W',a j=0→ ∀ t,α (j,t)=0)∧
          ∃ τ:Base→ ℝ,
            (∀ x∈ K,∀ θ∈ Ico (0:ℝ) 1,
              deriv (fun t=>α (zaZ F x,t)) θ=0↔θ=0 ∨ θ=τ x)∧
            ∀ x∈ K,
              T < fderiv ℝ (fun y=>α (zaZ F y,0)) x (0,1)∧
              T < fderiv ℝ (fun y=>α (zaZ F y,τ x)) x (0,1):=by
  obtain ⟨c,hc,V₀,hV₀,hLV₀,hV₀Ω,hcL,W,hW,hCW,hWU,b,s,hb,hs,hsr,hbp,hw,hshape⟩:=
    zIy hC hL hCL hU hΩ hCU hUΩ hLΩ hR hu hv ha hRp hquad hup hvz hap
  have hbC: ∀ j∈ C,b j=0:=by
    intro j hj
    rw [(hw j (hCW hj)).1,haC j hj]
    simp [amplitude]
  have hbpos: ∀ j∈ L \ C,0 < b j:=by
    intro j hj
    by_cases hjW:j∈ W
    · rw [(hw j hjW).1]
      exact div_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (hap j hj))
        (add_pos (hRp j (hLΩ hj.1)) (hup j (hWU hjW)))
    · exact hbp j ⟨hj.1,hjW⟩
  refine ⟨W,hW,hCW,hWU,?_⟩
  intro ε hε
  obtain ⟨V,hV,hCV,hVW,δ,hδ,hangle⟩:=ZRp hW hCW hb.continuous hbC hε
  refine ⟨V,hV,hCV,hVW,?_⟩
  intro K O P hK hKL hO hKO hCO hP hPK hlocal T
  let W':Set JetBase:=W ∩ (Prod.fst ⁻¹' closure O)ᶜ
  have hW':IsOpen W':=hW.inter (isClosed_closure.preimage continuous_fst).isOpen_compl
  have hCW':C ⊆ W':=fun j hj=>⟨hCW hj,hCO j hj⟩
  have hW'W:W' ⊆ W:=inter_subset_left
  have hOW': ∀ j∈ W',j.1 ∉ O:=fun j hj ho=>hj.2 (subset_closure ho)
  have hbK: ∀ x∈ K,0 < b (zaZ F x):=by
    intro x hx
    apply hbpos _ ⟨hKL hx,?_⟩
    intro hxc
    exact hCO _ hxc (subset_closure (hKO hx))
  have hshape': ∀ j∈ L \ W',
      (0 < b j∧2 * Real.arctan (b j)≤ Real.pi+1∧s j∈ Icc (0:ℝ) 1∧
        c j= ![(1-b j^2/2)/(1+b j^2/2),0]) ∨
      (s j=1∧Real.pi < Real.pi+1∧c j 0^2+c j 1^2 < 1):=by
    intro j hj
    by_cases hjW:j∈ W
    · left
      refine ⟨hbpos j ⟨hj.1,fun hc=>hj.2 (hCW' hc)⟩,?_,hsr j,(hw j hjW).2.2⟩
      linarith [Real.arctan_lt_pi_div_two (b j)]
    · exact hshape j ⟨hj.1,hjW⟩
  obtain ⟨h,_,_,hhs,hhδ,V₁,hV₁,hLV₁,ρ,_,_,_,_,_,hα,hper,hmean,hturn,hlarge⟩:=
    zT8 hF hK hL hKL hO hKO hOW' hW' hC.isClosed hCW'
      hP hPK hlocal hb (A:=fun _=>Real.pi+1) contDiff_const hs hc hbK
      (fun j hj=>⟨(hw j (hW'W hj)).2.1,(hw j (hW'W hj)).2.2⟩) hshape' T hδ
  let α:=zmR ρ b (fun _=>Real.pi+1) s (fun j=>h j.1)
  have hz (j:JetBase) (hj:j∈ W'):h j.1=0:=by
    by_contra hn
    exact hOW' j hj (hhs (subset_tsupport h (Function.mem_support.mpr hn)))
  refine ⟨V₁ ∩ V₀,hV₁.inter hV₀,subset_inter hLV₁ hLV₀,
    inter_subset_right.trans hV₀Ω,α,hα.mono (prod_mono inter_subset_left Subset.rfl),
    (fun j hj=>hper j hj.1),(fun j hj=>(hmean j hj.1).trans (hcL j hj.2)),?_,
    ⟨W',hW',hCW',hW'W,?_⟩,_,hturn,hlarge⟩
  · intro j hj t
    exact hangle (fun _=>Real.pi+1) s (fun j=>h j.1) ρ
      (fun j hj=>(hw j hj).2.1) (fun j=>hhδ j.1) j hj t
  · intro j hj haz t
    have hbz:b j=0:=by rw [(hw j (hW'W hj)).1]; simp [amplitude,haz]
    simp [α,zmR,zcm.zel,zhp,zfF,zfE,
      hbz,(hw j (hW'W hj)).2.1,hz j hj]
end SR.zax
end
section
open Set
open scoped ContDiff Matrix
namespace SR.SV
open RM JP zaE zbh
open VF NF zf4
lemma ZqJ {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {C₀ L U Ω:Set zax.JetBase}
    (hC₀:IsCompact C₀) (hL:IsCompact L) (hCL:C₀ ⊆ L)
    (hU:IsOpen U) (hΩ:IsOpen Ω) (hCU:C₀ ⊆ U) (hUΩ:U ⊆ Ω) (hLΩ:L ⊆ Ω)
    {e₁ e₂:zax.JetBase→ Vec} {a:zax.JetBase→ ℝ}
    (he₁:ContDiffOn ℝ ∞ e₁ Ω) (he₂:ContDiffOn ℝ ∞ e₂ Ω)
    (ha:ContDiffOn ℝ ∞ a Ω) (hD: ∀ j∈ Ω,gramDet (j.2 1) (j.2 4)≠ 0)
    (hframe: ∀ j∈ Ω,e₁ j ⬝ᵥ e₁ j=1∧e₂ j ⬝ᵥ e₂ j=1∧e₁ j ⬝ᵥ e₂ j=0∧
      j.2 1 ⬝ᵥ e₁ j=0∧j.2 4 ⬝ᵥ e₁ j=0∧j.2 1 ⬝ᵥ e₂ j=0∧j.2 4 ⬝ᵥ e₂ j=0)
    (hcollar: ∀ j∈ U,zdj j≠ 0∧e₁ j=normalize (zdj j))
    (hn: ∀ j∈ Ω,zdj j≠ 0 ∨ a j≠ 0)
    (hap: ∀ j∈ L \ C₀,0 < a j) (haC: ∀ j∈ C₀,a j=0):
    ∃ W:Set zax.JetBase,IsOpen W∧C₀ ⊆ W∧W ⊆ U∧
      ∀ ε:ℝ,0 < ε→ ∃ V:Set zax.JetBase,IsOpen V∧C₀ ⊆ V∧V ⊆ W∧
      ∀ (K O P:Set SM.Base),IsCompact K→ MapsTo (zax.zaZ F) K L→
        IsOpen O→ K ⊆ O→ (∀ j∈ C₀,j.1 ∉ closure O)→ P.Finite→ P ⊆ K→
        (∀ p∈ K \ P,∃ N:Set SM.Base,IsOpen N∧p∈ N∧
          ∃ f:SM.Base→ ℝ,ContDiffOn ℝ ∞ f N∧(∀ x∈ K ∩ N,f x=0)∧
            fderiv ℝ f p (0,1)≠ 0)→
      ∀ T:ℝ,∃ Z:TopologicalSpace.Opens zax.JetBase,
        L ⊆ Z∧(Z:Set zax.JetBase) ⊆ Ω∧
        ∃ l:Loop (zg1 Z),(∀ J,l.amplitude J=a (decode J))∧
          (∃ W':Set zax.JetBase,IsOpen W'∧C₀ ⊆ W'∧W' ⊆ W∧
            ∀ J,decode J∈ W'→ a (decode J)=0→ ∀ t,l.velocity (J,t)=normal J)∧
          ∃ α:zax.JetBase × ℝ→ ℝ,ContDiffOn ℝ ∞ α (Z ×ˢ univ)∧
            (∀ j∈ Z,Function.Periodic (fun t=>α (j,t)) 1)∧
            (∀ J t,l.velocity (J,t)=zcY (normal J) (a (decode J)) •
              direction (e₁ (decode J)) (e₂ (decode J)) (α (decode J,t)))∧
            (∀ j∈ V,∀ t,|α (j,t)| < ε)∧
            ∃ τ:SM.Base→ ℝ,
              (∀ x∈ K,∀ θ∈ Ico (0:ℝ) 1,
                deriv (fun t=>α (zax.zaZ F x,t)) θ=0↔θ=0 ∨ θ=τ x)∧
              ∀ x∈ K,T < fderiv ℝ (fun y=>α (zax.zaZ F y,0)) x (0,1)∧
                T < fderiv ℝ (fun y=>α (zax.zaZ F y,τ x)) x (0,1):=by
  let R:=fun j=>zcY (zdj j) (a j)
  let u:=fun j=>zdj j ⬝ᵥ e₁ j
  let w:=fun j=>zdj j ⬝ᵥ e₂ j
  have hv:=zwO hD
  have hR:=zth hv ha hn
  have hRp: ∀ j∈ Ω,0 < R j:=fun j hj=>zrd (hn j hj)
  have hvperp (j:zax.JetBase) (hj:j∈ Ω):
      j.2 1 ⬝ᵥ zdj j=0∧j.2 4 ⬝ᵥ zdj j=0:=
    zgb _ _ _ (hD j hj)
  have hreconstruct (j:zax.JetBase) (hj:j∈ Ω):
      zjx (e₁ j) (e₂ j) (VF.za9 (e₁ j) (e₂ j) (zdj j))=zdj j:=by
    obtain ⟨h1,h2,h12,hy1,hc1,hy2,hc2⟩:=hframe j hj
    exact zxl (hD j hj) h1 h2 h12 hy1 hy2 hc1 hc2
      (hvperp j hj).1 (hvperp j hj).2
  have hquad (j:zax.JetBase) (hj:j∈ Ω):
      R j^2=u j^2+w j^2+a j^2:=by
    obtain ⟨h1,h2,h12,hy1,hc1,hy2,hc2⟩:=hframe j hj
    have hlen:=zAV (hD j hj) h1 h2 h12 hy1 hy2 hc1 hc2
      (hvperp j hj).1 (hvperp j hj).2
    change zcY (zdj j) (a j)^2=_
    rw [zye,← hlen]
  have huc (j:zax.JetBase) (hj:j∈ U):0 < u j∧w j=0:=
    zI2 (hcollar j hj).1 (hcollar j hj).2 (hframe j (hUΩ hj)).2.2.1
  obtain ⟨W,hW,hCW,hWU,hfamily⟩:=zax.Zmc hF hC₀ hL hCL
    hU hΩ hCU hUΩ hLΩ hR (zjS hv he₁) (zjS hv he₂) ha hRp hquad
    (fun j hj=>(huc j hj).1) (fun j hj=>(huc j hj).2) hap haC
  refine ⟨W,hW,hCW,hWU,?_⟩
  intro ε hε
  obtain ⟨V,hV,hCV,hVW,hfamily'⟩:=hfamily ε hε
  refine ⟨V,hV,hCV,hVW,?_⟩
  intro K O P hK hKL hO hKO hCO hP hPK hlocal T
  obtain ⟨Z,hZ,hLZ,hZΩ,α,hα,hper,hmean,hsmall,hzero,τ,hturn,hlarge⟩:=
    hfamily' K O P hK hKL hO hKO hCO hP hPK hlocal T
  let V₀:zax.JetBase × ℝ→ Vec:=fun z=>
    R z.1 • direction (e₁ z.1) (e₂ z.1) (α z)
  have hVs:ContDiffOn ℝ ∞ V₀ (Z ×ˢ univ):=
    ((hR.mono hZΩ).comp contDiffOn_fst (fun z hz=>hz.1)).smul
      ((hα.cos.smul ((he₁.mono hZΩ).comp contDiffOn_fst (fun z hz=>hz.1))).add
        (hα.sin.smul ((he₂.mono hZΩ).comp contDiffOn_fst (fun z hz=>hz.1))))
  have hVy: ∀ j∈ Z,∀ t,j.2 1 ⬝ᵥ V₀ (j,t)=0:=by
    intro j hj t
    simp [V₀,direction,dotProduct_smul,dotProduct_add,(hframe j (hZΩ hj)).2.2.2.1,
      (hframe j (hZΩ hj)).2.2.2.2.2.1]
  have hVc: ∀ j∈ Z,∀ t,j.2 4 ⬝ᵥ V₀ (j,t)=0:=by
    intro j hj t
    simp [V₀,direction,dotProduct_smul,dotProduct_add,(hframe j (hZΩ hj)).2.2.2.2.1,
      (hframe j (hZΩ hj)).2.2.2.2.2.2]
  have hlen: ∀ j∈ Z,∀ t,V₀ (j,t) ⬝ᵥ V₀ (j,t)=zdj j ⬝ᵥ zdj j + a j^2:=by
    intro j hj t
    obtain ⟨h1,h2,h12,_,_,_,_⟩:=hframe j (hZΩ hj)
    exact (zNt (p:= ![Real.cos (α (j,t)),Real.sin (α (j,t))])
      h1 h2 h12 (Real.cos_sq_add_sin_sq (α (j,t))) (R j)).trans (zye _ _)
  have hmean': ∀ j∈ Z,(∫ t in 0..1,V₀ (j,t))=zdj j:=by
    intro j hj
    have hp:Continuous (fun t=> ![Real.cos (α (j,t)),Real.sin (α (j,t))]):=by
      apply continuous_pi
      intro i
      fin_cases i
      · exact Real.continuous_cos.comp (zeT.zjb hZ hα hj).continuous
      · exact Real.continuous_sin.comp (zeT.zjb hZ hα hj).continuous
    exact (zNs (e₁ j) (e₂ j) (R j) hp (hmean j hj)).trans
      (zOK (hRp j (hZΩ hj)).ne' (hreconstruct j (hZΩ hj)))
  let Z':TopologicalSpace.Opens zax.JetBase:=⟨Z,hZ⟩
  have hVp: ∀ j∈ Z,Function.Periodic (fun t=>V₀ (j,t)) 1:=by
    intro j hj
    have he:(fun t=>V₀ (j,t))=
        (fun θ=>R j • direction (e₁ j) (e₂ j) θ) ∘ (fun t=>α (j,t)):=rfl
    rw [he]
    exact (hper j hj).comp _
  let l:Loop (zg1 Z'):=Loop.Zbd (ha.mono hZΩ) hVs
    hVp (fun j hj=>hD j (hZΩ hj))
    (fun j hj=>hn j (hZΩ hj)) hVy hVc hlen hmean'
  refine ⟨Z',hLZ,hZΩ,l,(fun _=>rfl),?_,α,hα,hper,(fun _ _=>rfl),hsmall,τ,hturn,hlarge⟩
  obtain ⟨W',hW',hCW',hW'W,hzero'⟩:=hzero
  refine ⟨W',hW',hCW',hW'W,?_⟩
  intro J hJ haz t
  change R (decode J) • direction (e₁ (decode J)) (e₂ (decode J)) (α (decode J,t))=_
  rw [hzero' (decode J) hJ haz t]
  simp only [direction,Real.cos_zero,Real.sin_zero,one_smul,zero_smul,add_zero]
  change zcY (zdj (decode J)) (a (decode J)) • e₁ (decode J)=_
  rw [haz,(hcollar (decode J) (hWU (hW'W hJ))).2]
  change zcY (zdj (decode J)) 0 • normalize (zdj (decode J))=
    zdj (decode J)
  simpa only [zcY,zero_pow (by decide:2≠ 0),add_zero] using
    norm_smul_normalize (hcollar (decode J) (hWU (hW'W hJ))).1
end SR.SV
end
section
open Set Filter
open scoped ContDiff Topology Matrix
namespace SR.SV
open SM RM VF NF zai zbh
lemma ZjV {F n:Base→ Vec} {a:Base→ ℝ}
    (hF:ContDiff ℝ ∞ F) (ha:ContDiff ℝ ∞ a)
    {T U:Set Base} (hT:IsCompact T) (hU:IsOpen U) (hTU:T ⊆ U)
    (hn:ContDiffOn ℝ ∞ n U)
    (hI: ∀ p∈ U,Function.Injective (fderiv ℝ F p))
    (hN: ∀ p∈ U,zaa dx F p ⬝ᵥ n p=0∧zaa dy F p ⬝ᵥ n p=0∧
      n p ⬝ᵥ n p=1)
    (hHess: ∀ p∈ U,0 < zcp (zcB F) Prod.fst p dy dy)
    (haT: ∀ p∈ T,0≤ a p)
    (hboundary: ∀ p∈ T,a p=0→ zaf F dy dy p≠ 0∧
      normalize (zaf F dy dy p)≠ -n p)
    :
    ∃ Ω:TopologicalSpace.Opens zbo,zax.zaZ F '' T ⊆ Ω∧
      (Ω:Set zbo) ⊆ zkZ U n a∧
      ∃ e₁ e₂:zbo→ Vec,
        ContDiffOn ℝ ∞ e₁ Ω∧ContDiffOn ℝ ∞ e₂ Ω∧
        (∀ j∈ Ω,e₁ j ⬝ᵥ e₁ j=1∧e₂ j ⬝ᵥ e₂ j=1∧e₁ j ⬝ᵥ e₂ j=0∧
          j.2 1 ⬝ᵥ e₁ j=0∧j.2 4 ⬝ᵥ e₁ j=0∧j.2 1 ⬝ᵥ e₂ j=0∧j.2 4 ⬝ᵥ e₂ j=0)∧
      (∃ B:Set zbo,IsOpen B∧
        zax.zaZ F '' {p∈ T | a p=0} ⊆ B∧
        ∀ j∈ B,zdj j≠ 0∧e₁ j=normalize (zdj j))∧
      ∀ ε:ℝ,0 < ε→ ∃ V:Set Base,IsOpen V∧{p∈ T | a p=0} ⊆ V∧
      ∀ (K P:Set Base),IsCompact K→ K ⊆ T→ (∀ p∈ K,0 < a p)→
        P.Finite→ P ⊆ K→
        (∀ p∈ K \ P,∃ N:Set Base,IsOpen N∧p∈ N∧
          ∃ f:Base→ ℝ,ContDiffOn ℝ ∞ f N∧(∀ x∈ K ∩ N,f x=0)∧
            fderiv ℝ f p (0,1)≠ 0)→
      ∀ turn:ℝ,∃ Z:TopologicalSpace.Opens zbo,
        zax.zaZ F '' T ⊆ Z∧(Z:Set zbo) ⊆ Ω∧
      ∃ l:Loop (zg1 Z),
        (∀ J,l.amplitude J=a (decode J).1)∧
        (∃ W:Set zbo,IsOpen W∧
          zax.zaZ F '' {p∈ T | a p=0} ⊆ W∧
          ∀ J,decode J∈ W→ a (decode J).1=0→ ∀ t,l.velocity (J,t)=normal J)∧
        ∃ α:zbo × ℝ→ ℝ,ContDiffOn ℝ ∞ α (Z ×ˢ univ)∧
          (∀ j∈ Z,Function.Periodic (fun t=>α (j,t)) 1)∧
          (∀ J t,l.velocity (J,t)=zcY (normal J) (a (decode J).1) •
            direction (e₁ (decode J)) (e₂ (decode J)) (α (decode J,t)))∧
          (∀ x∈ V,∀ t,|α (zax.zaZ F x,t)| < ε)∧
          ∃ τ:Base→ ℝ,
            (∀ x∈ K,∀ θ∈ Ico (0:ℝ) 1,
              deriv (fun t=>α (zax.zaZ F x,t)) θ=0↔θ=0 ∨ θ=τ x)∧
            ∀ x∈ K,
              turn < fderiv ℝ (fun y=>α (zax.zaZ F y,0)) x dy∧
              turn < fderiv ℝ (fun y=>α (zax.zaZ F y,τ x)) x dy:=by
  let C₀:Set Base:={p∈ T | a p=0}
  have hC:IsCompact C₀:=hT.inter_right (isClosed_eq ha.continuous continuous_const)
  have hCU:C₀ ⊆ U:=fun _ hp=>hTU hp.1
  obtain ⟨W,hW,hCW,hWΩ,e₁,e₂,he₁,he₂,hframe,hcollar⟩:=zKW
    hF hU hn hC hCU hI hN hHess (fun p hp=>hboundary p hp.1 hp.2)
  let Ω:=zkZ U n a
  have hΩ:IsOpen Ω:=zPg hU hn ha
  let L:=zax.zaZ F '' T
  let Cj:=zax.zaZ F '' C₀
  have hL:IsCompact L:=hT.image (zax.zjU hF).continuous
  have hCj:IsCompact Cj:=hC.image (zax.zjU hF).continuous
  have hLΩ:L ⊆ Ω:=by
    rintro _ ⟨p,hp,rfl⟩
    exact zHX hF (hTU hp) (hI p (hTU hp))
      (hN p (hTU hp)) (hHess p (hTU hp)) (fun h=>(hboundary p hp h).1)
  let V₀:Set zbo:=W ∩ Ω
  have hV₀:IsOpen V₀:=hW.inter hΩ
  have hCV₀:Cj ⊆ V₀:=by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨hCW (mem_image_of_mem _ hp),hLΩ (mem_image_of_mem _ hp.1)⟩
  have hAmp: ∀ j∈ L \ Cj,0 < a j.1:=by
    rintro j ⟨⟨p,hp,rfl⟩,hj⟩
    apply lt_of_le_of_ne (haT p hp)
    intro hz
    exact hj (mem_image_of_mem _ ⟨hp,hz.symm⟩)
  have hCL:Cj ⊆ L:=image_mono (fun _ hp=>hp.1)
  have hV₀Ω:V₀ ⊆ Ω:=inter_subset_right
  have he1:ContDiffOn ℝ ∞ e₁ Ω:=he₁.mono (fun _ hj=>hj.1)
  have he2:ContDiffOn ℝ ∞ e₂ Ω:=he₂.mono (fun _ hj=>hj.1)
  have hfr:=fun j (hj:j∈ Ω)=>hframe j hj.1
  obtain ⟨W₀,hW₀,hCW₀,_,hfamily⟩:=ZqJ hF hCj hL hCL
    hV₀ hΩ hCV₀ hV₀Ω hLΩ he1 he2 (ha.comp contDiff_fst).contDiffOn
    (fun j hj=>zlr hj.1) hfr
    (fun j hj=>hcollar j hj.1) (fun j hj=>hj.2) hAmp
    (by rintro _ ⟨p,hp,rfl⟩; exact hp.2)
  refine ⟨⟨Ω,hΩ⟩,hLΩ,Subset.rfl,e₁,e₂,he1,he2,hfr,⟨W,hW,hCW,hcollar⟩,?_⟩
  intro ε hε
  obtain ⟨V,hV,hCV,_,hfamily'⟩:=hfamily ε hε
  refine ⟨zax.zaZ F ⁻¹' V,hV.preimage (zax.zjU hF).continuous,
    (fun p hp=>hCV (mem_image_of_mem _ hp)),?_⟩
  intro K P hK hKT haK hP hPK hlocal turn
  obtain ⟨O,hO,hKO,_,hOpos⟩:=zax.zjM hK
    (isOpen_lt continuous_const ha.continuous) haK
  have hCO: ∀ j∈ Cj,j.1 ∉ closure O:=by
    rintro _ ⟨p,hp,rfl⟩ hx
    have hh:=hOpos hx
    change 0 < a p at hh
    rw [hp.2] at hh
    exact lt_irrefl _ hh
  obtain ⟨Z,hLZ,hZΩ,l,hl,hzero,α,hα,hper,hvel,hsmall,τ,hturn,hlarge⟩:=
    hfamily' K O P hK (fun _ hx=>mem_image_of_mem _ (hKT hx)) hO hKO hCO hP hPK hlocal turn
  refine ⟨Z,hLZ,hZΩ,l,hl,?_,α,hα,hper,hvel,?_,τ,hturn,hlarge⟩
  · obtain ⟨W',hW',hCW',_,hzero'⟩:=hzero
    exact ⟨W',hW',hCW',hzero'⟩
  · exact fun x hx t=>hsmall _ hx t
end SR.SV
end
section
open Set Filter
open scoped ContDiff Topology Matrix
namespace SR.SV
open SM RM VF NF zai zbh za2
lemma ZjW {F n:Base→ Vec} {a:Base→ ℝ}
    (hF:ContDiff ℝ ∞ F) (ha:ContDiff ℝ ∞ a)
    {T U:Set Base} (hT:IsCompact T) (hU:IsOpen U) (hTU:T ⊆ U)
    (hn:ContDiffOn ℝ ∞ n U)
    (hI: ∀ p∈ U,Function.Injective (fderiv ℝ F p))
    (hN: ∀ p∈ U,zaa dx F p ⬝ᵥ n p=0∧zaa dy F p ⬝ᵥ n p=0∧
      n p ⬝ᵥ n p=1)
    (hHess: ∀ p∈ U,0 < zcp (zcB F) Prod.fst p dy dy)
    (haT: ∀ p∈ T,0≤ a p)
    (hboundary: ∀ p∈ T,a p=0→ zaf F dy dy p≠ 0∧
      normalize (zaf F dy dy p)≠ -n p)
    :
    ∃ Ω:TopologicalSpace.Opens zbo,zax.zaZ F '' T ⊆ Ω∧
      (Ω:Set zbo) ⊆ zkZ U n a∧
      ∃ e₁ e₂:zbo→ Vec,
        ContDiffOn ℝ ∞ e₁ Ω∧ContDiffOn ℝ ∞ e₂ Ω∧
        (∀ j∈ Ω,e₁ j ⬝ᵥ e₁ j=1∧e₂ j ⬝ᵥ e₂ j=1∧e₁ j ⬝ᵥ e₂ j=0∧
          j.2 1 ⬝ᵥ e₁ j=0∧j.2 4 ⬝ᵥ e₁ j=0∧j.2 1 ⬝ᵥ e₂ j=0∧j.2 4 ⬝ᵥ e₂ j=0)∧
      (∃ B:Set zbo,IsOpen B∧
        zax.zaZ F '' {p∈ T | a p=0} ⊆ B∧
        ∀ j∈ B,zdj j≠ 0∧e₁ j=normalize (zdj j))∧
      ∃ sLo sHi D:ℝ,0 < sLo∧0 < sHi∧0≤ D∧
      ∀ ε:ℝ,0 < ε→ ∃ V:Set Base,IsOpen V∧{p∈ T | a p=0} ⊆ V∧
      ∀ (K P:Set Base),IsCompact K→ K ⊆ T→ (∀ p∈ K,0 < a p)→
        P.Finite→ P ⊆ K→
        (∀ p∈ K \ P,∃ N:Set Base,IsOpen N∧p∈ N∧
          ∃ f:Base→ ℝ,ContDiffOn ℝ ∞ f N∧(∀ x∈ K ∩ N,f x=0)∧
            fderiv ℝ f p (0,1)≠ 0)→
      ∀ H:ℝ,0≤ H→ ∃ Z:TopologicalSpace.Opens zbo,
        zax.zaZ F '' T ⊆ Z∧(Z:Set zbo) ⊆ Ω∧
      ∃ l:Loop (zg1 Z),
        (∀ J,l.amplitude J=a (decode J).1)∧
        (∃ W:Set zbo,IsOpen W∧
          zax.zaZ F '' {p∈ T | a p=0} ⊆ W∧
          ∀ J,decode J∈ W→ a (decode J).1=0→ ∀ t,l.velocity (J,t)=normal J)∧
        ∃ α:zbo × ℝ→ ℝ,ContDiffOn ℝ ∞ α (Z ×ˢ univ)∧
          (∀ j∈ Z,Function.Periodic (fun t=>α (j,t)) 1)∧
          (∀ J t,l.velocity (J,t)=zcY (normal J) (a (decode J).1) •
            direction (e₁ (decode J)) (e₂ (decode J)) (α (decode J,t)))∧
          (∀ x∈ V,∀ t,|α (zax.zaZ F x,t)| < ε)∧
          (∀ x∈ T,∀ t:ℝ,
            let J:=zfr F a e₁ e₂ α (x,t)
            J∈ zcG∧sLo≤ zbE J 0∧
              zbE J 0≤ sHi∧ |zbE J 1| ≤ D)∧
          ∀ x∈ K,∀ t∈ Icc (0:ℝ) 1,
            zbE (zfr F a e₁ e₂ α (x,t)) 3=0→
              H+2 < |zbE (zfr F a e₁ e₂ α (x,t)) 2| :=by
  obtain ⟨Ω,hTΩ,hΩ,e₁,e₂,h₁,h₂,hframe,hcollar,hfamily⟩:=
    ZjV hF ha hT hU hTU hn hI hN hHess haT hboundary
  obtain ⟨sLo,sHi,D,hsLo,hsHi,hD0,hthreshold⟩:=
    zTf hF ha hΩ hT hTΩ h₁ h₂ hframe
  refine ⟨Ω,hTΩ,hΩ,e₁,e₂,h₁,h₂,hframe,hcollar,sLo,sHi,D,hsLo,hsHi,hD0,?_⟩
  intro ε hε
  obtain ⟨V,hV,hCV,hfamily'⟩:=hfamily ε hε
  refine ⟨V,hV,hCV,?_⟩
  intro K P hK hKT haK hP hPK hlocal H hH
  obtain ⟨Λ,_,hprofile⟩:=hthreshold H hH
  obtain ⟨Z,hTZ,hZΩ,l,hamp,hzero,α,hα,hper,hvel,hsmall,τ,hturn,hlarge⟩:=
    hfamily' K P hK hKT haK hP hPK hlocal Λ
  refine ⟨Z,hTZ,hZΩ,l,hamp,hzero,α,hα,hper,hvel,hsmall,?_,?_⟩
  · intro x hx t
    obtain ⟨hreg,hlo,hhi,hd,_⟩:=hprofile Z hTZ hZΩ α hα x hx t
    exact ⟨hreg,hlo,hhi,hd⟩
  · let W:Set Base:=zax.zaZ F ⁻¹' Z
    have hσ:=zax.zjU hF
    have hW:IsOpen W:=Z.isOpen.preimage hσ.continuous
    have hKW:K ⊆ W:=fun x hx=>hTZ (mem_image_of_mem _ (hKT hx))
    have hα':ContDiffOn ℝ ∞ (fun z:Base × ℝ=>α (zax.zaZ F z.1,z.2))
        (W ×ˢ univ):=
      hα.comp ((hσ.comp contDiff_fst).prodMk contDiff_snd).contDiffOn (fun _ hz=>⟨hz.1,hz.2⟩)
    have hturn':=zSB hW hKW hα'
      (fun x hx=>hper (zax.zaZ F x) hx) hturn hlarge
    intro x hx t ht hz
    apply (hprofile Z hTZ hZΩ α hα x (hKT hx) t).2.2.2.2
    apply hturn' x hx t ht
    exact (Zg0 hΩ hframe α
      (hTΩ (mem_image_of_mem _ (hKT hx))) t).mp hz
end SR.SV
end
section
open Set Filter
open scoped ContDiff Topology Matrix
namespace SR.SV
open SM RM VF NF za2 zax zai zbh
variable {ι:Type*} [Finite ι]
lemma ZjS {F n:Base→ Vec} {a:Base→ ℝ}
    (hF:ContDiff ℝ ∞ F) (ha:ContDiff ℝ ∞ a)
    {T U:Set Base} (hT:IsCompact T) (hU:IsOpen U) (hTU:T ⊆ U)
    (hn:ContDiffOn ℝ ∞ n U)
    (hI: ∀ p∈ U,Function.Injective (fderiv ℝ F p))
    (hN: ∀ p∈ U,zaa dx F p ⬝ᵥ n p=0∧zaa dy F p ⬝ᵥ n p=0∧n p ⬝ᵥ n p=1)
    (hHess: ∀ p∈ U,0 < zcp (zcB F) Prod.fst p dy dy)
    (haT: ∀ p∈ T,0≤ a p)
    (hboundary: ∀ p∈ T,a p=0→ zaf F dy dy p≠ 0∧
      normalize (zaf F dy dy p)≠ -n p)
    {K:ι→ Set Base} (hK: ∀ i,IsCompact (K i)) (hKT: ∀ i,K i ⊆ T)
    {P:Set Base} (hP:P.Finite)
    (hlocal: ∀ p∈ (⋃ i,K i) \ P,∃ N:Set Base,IsOpen N∧p∈ N∧
      ∃ f:Base→ ℝ,ContDiffOn ℝ ∞ f N∧(∀ x∈ (⋃ i,K i) ∩ N,f x=0)∧
        fderiv ℝ f p (0,1)≠ 0)
    {E:Set Base} (hE:E.Finite) (hET:E ⊆ T) (haE: ∀ x∈ E,0 < a x)
    (slopeBound:ℝ) (hSlope:0≤ slopeBound)
    {b c k:ι→ Base→ ℝ}
    (hb: ∀ i,ContDiff ℝ ∞ (b i)) (hc: ∀ i,ContDiff ℝ ∞ (c i))
    (hk: ∀ i,ContDiff ℝ ∞ (k i))
    (hbc: ∀ i,∀ x∈ K i,b i x≠ 0 ∨ c i x≠ 0)
    (B:ℝ) (hB:0≤ B) (hkb: ∀ i,∀ x∈ K i,-B≤ k i x)
    (hold: ∀ i,∀ x∈ K i,a x=0→
      0 < ((zaa dy (zaa dx F) x ⬝ᵥ normalize (zaf F dy dy x))*b i x +
        Real.sqrt (zaf F dy dy x ⬝ᵥ zaf F dy dy x)*c i x)^2 + k i x*(b i x)^2):
    ∃ Z:TopologicalSpace.Opens zbo,
      zaZ F '' T ⊆ Z∧(Z:Set zbo) ⊆ zkZ U n a∧
    ∃ l:Loop (zg1 Z),
      (∀ J,l.amplitude J=a (decode J).1)∧
      (∃ W:Set zbo,IsOpen W∧zaZ F '' {p∈ T | a p=0} ⊆ W∧
        ∀ J,decode J∈ W→ a (decode J).1=0→ ∀ t,l.velocity (J,t)=normal J)∧
    ∃ e₁ e₂:zbo→ Vec,∃ α:zbo × ℝ→ ℝ,
      ContDiffOn ℝ ∞ e₁ Z∧ContDiffOn ℝ ∞ e₂ Z∧ContDiffOn ℝ ∞ α (Z ×ˢ univ)∧
      (∀ j∈ Z,Function.Periodic (fun t=>α (j,t)) 1)∧
      (∀ J t,l.velocity (J,t)=zcY (normal J) (a (decode J).1) •
        direction (e₁ (decode J)) (e₂ (decode J)) (α (decode J,t)))∧
    (∀ x∈ T,∀ t:ℝ,zfr F a e₁ e₂ α (x,t)∈ zcG)∧
    ∃ η:ℝ,0 < η∧
      (∀ z:ℝ,0 < z→ z < η→
      ∀ i,∀ x∈ K i,∀ t∈ Icc (0:ℝ) 1,∀ G:RField 4,ContDiff ℝ ∞ G→ ∀ p:Base,
      ‖zaO G z p-zfr F a e₁ e₂ α (x,t)‖ < η→
      k i x≤ zco (zaq G dx dx) (zaq G dx dy) (zaq G dy dy) p→
      zaf G (b i x,c i x) (b i x,c i x) p≠ 0∧
      normalize (zaf G (b i x,c i x) (b i x,c i x) p)≠
        -zbt (zaO G z p))∧
      ∀ z:ℝ,0 < z→ z < η→ ∀ x∈ E,∀ t∈ Icc (0:ℝ) 1,
      ∀ G:RField 4,ContDiff ℝ ∞ G→ ∀ p:Base,
      ‖zaO G z p-zfr F a e₁ e₂ α (x,t)‖ < η→
      ∀ κ:ℝ,
      zco (zaq G dx dx) (zaq G dx dy) (zaq G dy dy) p=
        κ*gramDet (zaa dx G p) (zaa dy G p)→
      -B≤ zco (zaq G dx dx) (zaq G dx dy) (zaq G dy dy) p→
      ∀ r s:ℝ,|r| ≤ slopeBound→ |s| ≤ slopeBound→
        0 < zbs G (1,r) (1,s) p κ∧
        0 < zbs G (1,s) (1,r) p κ∧
        ((0 < zaf G (1,r) (1,r) p ⬝ᵥ zbt (zaO G z p)∧
          0 < zaf G (1,s) (1,s) p ⬝ᵥ zbt (zaO G z p)) ∨
         (0 < zaf G (1,r) (1,r) p ⬝ᵥ zaf G (1,s) (1,s) p∧
           ∃ w:Vec,zbt (zaO G z p) ⬝ᵥ w=0∧
             0 < zaf G (1,r) (1,r) p ⬝ᵥ w∧
             0 < zaf G (1,s) (1,s) p ⬝ᵥ w)):=by
  classical
  let _:=Fintype.ofFinite ι
  obtain ⟨Ω,hTΩ,hΩ,e₁,e₂,h₁,h₂,hframe,hadapt,sLo,sHi,D,hsLo,hsHi,hD,hfamily⟩:=
    ZjW hF ha hT hU hTU hn hI hN hHess haT hboundary
  obtain ⟨A,hA,hCA,hAe⟩:=hadapt
  let C₀:Set Base:={p∈ T | a p=0}
  have hC:IsCompact C₀:=hT.inter_right (isClosed_eq ha.continuous continuous_const)
  have hcol (i:ι):=ZTP hF ha hΩ (hK i)
    (fun _ hx=>hTΩ (image_mono (hKT i) hx)) hC.isClosed (fun x hx=>hx.2) h₁ h₂ hframe hA hCA
    (fun j hj=>(hAe j hj).2) (hb i).contDiffOn (hc i).contDiffOn (hk i).contDiffOn
    (fun x hx=>hold i x hx.1 hx.2.2)
  choose W hW hCW ε hε hcollar using hcol
  obtain ⟨δ,hδ,hδε⟩:=zww hε
  obtain ⟨V,hV,hCV,hconstruct⟩:=hfamily δ hδ
  let W₀:Set Base:=V ∩ ⋂ i,W i
  have hW₀:IsOpen W₀:=hV.inter (isOpen_iInter_of_finite hW)
  have hCW₀:C₀ ⊆ W₀:=fun x hx=>⟨hCV hx,mem_iInter.mpr (fun i=>hCW i hx)⟩
  obtain ⟨V₀,hV₀,hCV₀,_,hV₀W⟩:=zjM hC hW₀ hCW₀
  let L:Set Base:= ⋃ i,K i
  have hL:IsCompact L:=isCompact_iUnion hK
  have hLT:L ⊆ T:=iUnion_subset hKT
  let I:Set Base:=(L \ V₀) ∪ E
  have hIc:IsCompact I:=(hL.diff hV₀).union hE.isCompact
  have hIT:I ⊆ T:=union_subset (fun _ hx=>hLT hx.1) hET
  have haI: ∀ x∈ I,0 < a x:=by
    intro x hx
    rcases hx with hx | hx
    · apply lt_of_le_of_ne (haT x (hLT hx.1))
      intro hz
      exact hx.2 (hCV₀ ⟨hLT hx.1,hz.symm⟩)
    · exact haE x hx
  let P₀:=(P ∩ I) ∪ E
  have hP₀:P₀.Finite:=(hP.inter_of_left I).union hE
  have hP₀I:P₀ ⊆ I:=union_subset inter_subset_right subset_union_right
  have hlocalI: ∀ p∈ I \ P₀,∃ N:Set Base,IsOpen N∧p∈ N∧
      ∃ f:Base→ ℝ,ContDiffOn ℝ ∞ f N∧(∀ x∈ I ∩ N,f x=0)∧
        fderiv ℝ f p (0,1)≠ 0:=by
    intro p hp
    have hpE:p ∉ E:=fun h=>hp.2 (Or.inr h)
    have hpL:p∈ L:=(hp.1.resolve_right hpE).1
    obtain ⟨N,hN,hpN,f,hf,hzero,hderiv⟩:=hlocal p ⟨hpL,fun h=>hp.2 (Or.inl ⟨h,hp.1⟩)⟩
    refine ⟨N ∩ Eᶜ,hN.inter hE.isClosed.isOpen_compl,⟨hpN,hpE⟩,f,hf.mono inter_subset_left,?_,hderiv⟩
    intro x hx
    have hxL:=hx.1.resolve_right hx.2.2
    exact hzero x ⟨hxL.1,hx.2.1⟩
  let X (i:ι):= ↥(K i ×ˢ Icc (0:ℝ) 1)
  let (i:ι):CompactSpace (X i):=isCompact_iff_compactSpace.mp ((hK i).prod isCompact_Icc)
  let C (i:ι):Set (X i):={w | w.val.1∈ closure V₀}
  let Q (i:ι):Set (X i):={w | w.val.1 ∉ V₀}
  have hC' (i:ι):IsClosed (C i):=isClosed_closure.preimage (continuous_fst.comp continuous_subtype_val)
  have hQ' (i:ι):IsClosed (Q i):=hV₀.isClosed_compl.preimage (continuous_fst.comp continuous_subtype_val)
  have hcover (i:ι): ∀ w:X i,w∈ C i ∨ w∈ Q i:=by
    intro w
    by_cases h:w.val.1∈ V₀
    · exact Or.inl (subset_closure h)
    · exact Or.inr h
  have hthreshold (i:ι):=Zoj (hC' i) (hQ' i) (hcover i)
    sLo B D hsLo hB hD
  choose H hH htransfer using hthreshold
  obtain ⟨Hbase,hHbase,hHHbase⟩:=Zyu H
  let Y:= ↥(E ×ˢ Icc (0:ℝ) 1)
  let:CompactSpace Y:=isCompact_iff_compactSpace.mp (hE.isCompact.prod isCompact_Icc)
  obtain ⟨Hcross,hHcross,hcross⟩:=Zoi (X:=Y)
    sLo sHi B D slopeBound hsLo hsHi hB hD hSlope
  obtain ⟨Hnormal,hHnormal,hnormal⟩:=Zoh (X:=Y)
    sLo sHi B D slopeBound hsLo hsHi hB hD hSlope
  let H₀:=max Hbase (max Hcross Hnormal)
  have hH₀:0 < H₀:=hHbase.trans_le (le_max_left _ _)
  have hHH₀ (i:ι):H i≤ H₀:=(hHHbase i).trans (le_max_left _ _)
  have hCrossH:Hcross≤ H₀:=(le_max_left _ _).trans (le_max_right _ _)
  have hNormalH:Hnormal≤ H₀:=(le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨Z,hTZ,hZΩ,l,hamp,hzero,α,hα,hper,hvel,hsmall,hprofile,hturn⟩:=
    hconstruct I P₀ hIc hIT haI hP₀ hP₀I hlocalI H₀ hH₀.le
  have hgood (i:ι): ∃ η:ℝ,0 < η∧ ∀ z:ℝ,0 < z→ z < η→
      ∀ w:X i,∀ G:RField 4,ContDiff ℝ ∞ G→ ∀ p:Base,
      ‖zaO G z p-zfr F a e₁ e₂ α w.val‖ < η→
      k i w.val.1≤ zco (zaq G dx dx) (zaq G dx dy) (zaq G dy dy) p→
      zaf G (b i w.val.1,c i w.val.1) (b i w.val.1,c i w.val.1) p≠ 0∧
      normalize (zaf G (b i w.val.1,c i w.val.1) (b i w.val.1,c i w.val.1) p)≠
        -zbt (zaO G z p):=by
    let J:X i→ zbI:=fun w=>zfr F a e₁ e₂ α w.val
    have hJ:Continuous J:=by
      exact ((ZgZ hF ha hΩ hZΩ h₁ h₂ hα).continuousOn.mono
        (fun w hw=>⟨hTZ (mem_image_of_mem _ (hKT i hw.1)),mem_univ _⟩)).domRestrict
    have hd (w:X i):=hprofile w.val.1 (hKT i w.property.1) w.val.2
    have hturn': ∀ w∈ Q i,zbE (J w) 3=0→
        H i+2 < |zbE (J w) 2| :=by
      intro w hw hz
      have hh:=hturn w.val.1 (Or.inl ⟨mem_iUnion.mpr ⟨i,w.property.1⟩,hw⟩) w.val.2 w.property.2 hz
      linarith [hHH₀ i]
    apply htransfer i J hJ (fun w=>(hd w).1) (fun w=>(hd w).2.1)
      (fun w=>(hd w).2.2.2) hturn'
      (fun w=>b i w.val.1) (fun w=>c i w.val.1) (fun w=>k i w.val.1)
      ((hb i).continuous.comp (continuous_fst.comp continuous_subtype_val))
      ((hc i).continuous.comp (continuous_fst.comp continuous_subtype_val))
      ((hk i).continuous.comp (continuous_fst.comp continuous_subtype_val))
      (fun w=>hbc i w.val.1 w.property.1) (fun w=>hkb i w.val.1 w.property.1)
    intro w hw
    have hWmem:w.val.1∈ W i:=mem_iInter.mp (hV₀W hw).2 i
    have hVmem:w.val.1∈ V:=(hV₀W hw).1
    have hθ:=(hsmall w.val.1 hVmem w.val.2).trans_le (hδε i)
    obtain ⟨hS,hD'⟩:=ZTe hF ha hΩ hZΩ h₁ h₂ hframe hα
      (hTZ (mem_image_of_mem _ (hKT i w.property.1))) w.val.2
    change 0 < (zbE _ 1 * _ + zbE _ 0 * _)^2 + _
    rw [hS,hD']
    exact hcollar i w.val.1 ⟨w.property.1,hWmem⟩ _ hθ
  choose η hη hgood' using hgood
  obtain ⟨η₀,hη₀,hη₀η⟩:=zww hη
  let J:Y→ zbI:=fun w=>zfr F a e₁ e₂ α w.val
  have hJ:Continuous J:=
    ((ZgZ hF ha hΩ hZΩ h₁ h₂ hα).continuousOn.mono
      (fun w hw=>⟨hTZ (mem_image_of_mem _ (hET hw.1)),mem_univ _⟩)).domRestrict
  have hd (w:Y):=hprofile w.val.1 (hET w.property.1) w.val.2
  have ht (w:Y) (hz:zbE (J w) 3=0):=
    hturn w.val.1 (Or.inr w.property.1) w.val.2 w.property.2 hz
  obtain ⟨ηc,hηc,hcross'⟩:=hcross J hJ (fun w=>(hd w).1) (fun w=>(hd w).2.1)
    (fun w=>(hd w).2.2.1) (fun w=>(hd w).2.2.2)
    (fun w hz=>lt_of_le_of_lt (add_le_add hCrossH le_rfl) (ht w hz))
  obtain ⟨ηn,hηn,hnormal'⟩:=hnormal J hJ (fun w=>(hd w).1) (fun w=>(hd w).2.1)
    (fun w=>(hd w).2.2.1) (fun w=>(hd w).2.2.2)
    (fun w hz=>lt_of_le_of_lt (add_le_add hNormalH le_rfl) (ht w hz))
  let ηall:=min η₀ (min ηc ηn)
  have hηall:0 < ηall:=lt_min hη₀ (lt_min hηc hηn)
  have hηcurve:ηall≤ η₀:=min_le_left _ _
  have hηcross:ηall≤ ηc:=(min_le_right _ _).trans (min_le_left _ _)
  have hηnormal:ηall≤ ηn:=(min_le_right _ _).trans (min_le_right _ _)
  refine ⟨Z,hTZ,fun j hj=>hΩ (hZΩ hj),l,hamp,hzero,e₁,e₂,α,h₁.mono hZΩ,h₂.mono hZΩ,
    hα,hper,hvel,(fun x hx t=>(hprofile x hx t).1),ηall,hηall,?_,?_⟩
  · intro z hz hzη i x hx t ht G hG p herr hcurv
    exact hgood' i z hz (hzη.trans_le (hηcurve.trans (hη₀η i))) ⟨(x,t),hx,ht⟩ G hG p
      (herr.trans_le (hηcurve.trans (hη₀η i))) hcurv
  · intro z hz hzη x hx t ht G hG p herr κ hκ hcurv r s hr hs
    obtain ⟨hleft,hright⟩:=hcross' z hz (hzη.trans_le hηcross) ⟨(x,t),hx,ht⟩
      G hG p (herr.trans_le hηcross) κ hκ hcurv r s hr hs
    exact ⟨hleft,hright,hnormal' z hz (hzη.trans_le hηnormal) ⟨(x,t),hx,ht⟩
      G hG p (herr.trans_le hηnormal) hcurv r s hr hs⟩
end SR.SV
end
section
open Set Filter
open scoped ContDiff Topology Matrix
namespace SR.SV
open SM RM VF NF za2 zax zai zbh
variable {ι:Type*} [Finite ι]
lemma zQU {F n:Base→ Vec} {a:Base→ ℝ}
    (hF:ContDiff ℝ ∞ F) (ha:ContDiff ℝ ∞ a)
    {T U:Set Base} (hT:IsCompact T) (hU:IsOpen U) (hTU:T ⊆ U)
    (hn:ContDiffOn ℝ ∞ n U)
    (hI: ∀ p∈ U,Function.Injective (fderiv ℝ F p))
    (hN: ∀ p∈ U,zaa dx F p ⬝ᵥ n p=0∧zaa dy F p ⬝ᵥ n p=0∧n p ⬝ᵥ n p=1)
    (hHess: ∀ p∈ U,0 < zcp (zcB F) Prod.fst p dy dy)
    (haT: ∀ p∈ T,0≤ a p)
    (hboundary: ∀ p∈ T,a p=0→ zaf F dy dy p≠ 0∧
      normalize (zaf F dy dy p)≠ -n p)
    {K:ι→ Set Base} (hK: ∀ i,IsCompact (K i)) (hKT: ∀ i,K i ⊆ T)
    {P:Set Base} (hP:P.Finite)
    (hlocal: ∀ p∈ (⋃ i,K i) \ P,∃ N:Set Base,IsOpen N∧p∈ N∧
      ∃ f:Base→ ℝ,ContDiffOn ℝ ∞ f N∧(∀ x∈ (⋃ i,K i) ∩ N,f x=0)∧
        fderiv ℝ f p (0,1)≠ 0)
    {E:Set Base} (hE:E.Finite) (hET:E ⊆ T) (haE: ∀ x∈ E,0 < a x)
    (slopeBound:ℝ) (hSlope:0≤ slopeBound)
    {b c k:ι→ Base→ ℝ}
    (hb: ∀ i,ContDiff ℝ ∞ (b i)) (hc: ∀ i,ContDiff ℝ ∞ (c i))
    (hk: ∀ i,ContDiff ℝ ∞ (k i))
    (hbc: ∀ i,∀ x∈ K i,b i x≠ 0 ∨ c i x≠ 0)
    (B:ℝ) (hB:0≤ B) (hkb: ∀ i,∀ x∈ K i,-B≤ k i x)
    (hold: ∀ i,∀ x∈ K i,a x=0→
      0 < ((zaa dy (zaa dx F) x ⬝ᵥ normalize (zaf F dy dy x))*b i x +
        Real.sqrt (zaf F dy dy x ⬝ᵥ zaf F dy dy x)*c i x)^2 + k i x*(b i x)^2):
    ∃ Z:TopologicalSpace.Opens zbo,
      zaZ F '' T ⊆ Z∧(Z:Set zbo) ⊆ zkZ U n a∧
    ∃ O:TopologicalSpace.Opens JP.LowJet,(O:Set JP.LowJet) ⊆ zg1 Z∧
    ∃ l:Loop O,
      IsCompact (JP.lowJet (F ∘ zac) '' (zac ⁻¹' T))∧
      JP.lowJet (F ∘ zac) '' (zac ⁻¹' T) ⊆ O∧
      l.zdG (a ∘ zac)∧
      (∀ J∈ O,a (zac (JP.zdJ J))=0→
        ∀ t,l.velocity (J,t)=normal J)∧
    ∃ e₁ e₂:zbo→ Vec,∃ α:zbo × ℝ→ ℝ,
      ContDiffOn ℝ ∞ e₁ Z∧ContDiffOn ℝ ∞ e₂ Z∧ContDiffOn ℝ ∞ α (Z ×ˢ univ)∧
      (∀ j∈ Z,Function.Periodic (fun t=>α (j,t)) 1)∧
      (∀ J t,l.velocity (J,t)=zcY (normal J) (a (decode J).1) •
        direction (e₁ (decode J)) (e₂ (decode J)) (α (decode J,t)))∧
    (∀ x∈ T,∀ t:ℝ,zfr F a e₁ e₂ α (x,t)∈ zcG)∧
    ∃ η:ℝ,0 < η∧
      (∀ z:ℝ,0 < z→ z < η→
      ∀ i,∀ x∈ K i,∀ t∈ Icc (0:ℝ) 1,∀ G:RField 4,ContDiff ℝ ∞ G→ ∀ p:Base,
      ‖zaO G z p-zfr F a e₁ e₂ α (x,t)‖ < η→
      k i x≤ zco (zaq G dx dx) (zaq G dx dy) (zaq G dy dy) p→
      zaf G (b i x,c i x) (b i x,c i x) p≠ 0∧
      normalize (zaf G (b i x,c i x) (b i x,c i x) p)≠
        -zbt (zaO G z p))∧
      ∀ z:ℝ,0 < z→ z < η→ ∀ x∈ E,∀ t∈ Icc (0:ℝ) 1,
      ∀ G:RField 4,ContDiff ℝ ∞ G→ ∀ p:Base,
      ‖zaO G z p-zfr F a e₁ e₂ α (x,t)‖ < η→
      ∀ κ:ℝ,
      zco (zaq G dx dx) (zaq G dx dy) (zaq G dy dy) p=
        κ*gramDet (zaa dx G p) (zaa dy G p)→
      -B≤ zco (zaq G dx dx) (zaq G dx dy) (zaq G dy dy) p→
      ∀ r s:ℝ,|r| ≤ slopeBound→ |s| ≤ slopeBound→
        0 < zbs G (1,r) (1,s) p κ∧
        0 < zbs G (1,s) (1,r) p κ∧
        ((0 < zaf G (1,r) (1,r) p ⬝ᵥ zbt (zaO G z p)∧
          0 < zaf G (1,s) (1,s) p ⬝ᵥ zbt (zaO G z p)) ∨
         (0 < zaf G (1,r) (1,r) p ⬝ᵥ zaf G (1,s) (1,s) p∧
           ∃ w:Vec,zbt (zaO G z p) ⬝ᵥ w=0∧
             0 < zaf G (1,r) (1,r) p ⬝ᵥ w∧
             0 < zaf G (1,s) (1,s) p ⬝ᵥ w)):=by
  obtain ⟨Z,hTZ,hZU,l,hl,⟨W,hW,hCW,hzero⟩,e₁,e₂,α,h₁,h₂,hα,hper,hvel,hreg,η,hη,hcurves,hcross⟩:=
    ZjS hF ha hT hU hTU hn hI hN hHess haT hboundary
      hK hKT hP hlocal hE hET haE slopeBound hSlope hb hc hk hbc B hB hkb hold
  let Q:=JP.lowJet (F ∘ zac) '' (zac ⁻¹' T)
  have hQ:Q ⊆ zg1 Z:=by
    rintro _ ⟨p,hp,rfl⟩
    exact zQY hF (hTZ (mem_image_of_mem _ hp))
  have hepos (J:JP.LowJet):
      (decode J).1=zac (JP.zdJ J):=rfl
  have hamp:l.zdG (a ∘ zac):=by
    intro J _
    exact hl J
  have hQW: ∀ J∈ Q,(a ∘ zac) (JP.zdJ J)=0→
      J∈ decode ⁻¹' W:=by
    rintro _ ⟨p,hp,rfl⟩ hz
    rw [JP.zqq] at hz
    change decode (JP.lowJet (F ∘ zac) p)∈ W
    rw [zkB hF]
    exact hCW (mem_image_of_mem _ ⟨hp,hz⟩)
  have hz: ∀ J∈ decode ⁻¹' W,
      (a ∘ zac) (JP.zdJ J)=0→
      ∀ t,l.velocity (J,t)=normal J:=by
    intro J hJ haJ t
    apply hzero J hJ _ t
    rw [hepos]
    exact haJ
  obtain ⟨O,hQO,hOZ,l',ha',hvel',hz'⟩:=l.ZeR (ha.comp zac.contDiff) hamp
    hQ (hW.preimage zp3.continuous) hQW hz
  refine ⟨Z,hTZ,hZU,O,hOZ,l',?_,hQO,ha',hz',e₁,e₂,α,h₁,h₂,hα,hper,?_,hreg,η,hη,hcurves,hcross⟩
  · exact (zac.toHomeomorph.isCompact_preimage.mpr hT).image
      (JP.zep (hF.comp zac.contDiff)).continuous
  · intro J t
    rw [hvel']
    exact hvel J t
end SR.SV
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology Matrix
namespace SR.SV.Loop
open JP zaE
lemma Zkh {O:TopologicalSpace.Opens LowJet}
    (l:SV.Loop O) {J:LowJet} (hJ:J∈ O)
    (hv:l.velocity (J,0)=SV.normal J):l.amplitude J=0:=by
  have hh:=l.length J hJ 0
  rw [hv] at hh
  nlinarith [sq_nonneg (l.amplitude J)]
end SR.SV.Loop
namespace SR.FS
open JP
local instance XzX:NormedAddCommGroup TF:=inferInstance
local instance XzY:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XzV: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XzW: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XzZ (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xz0 (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zpf (i:A.centers) (a:JP.Base→ ℝ): ∀ p:M,CT p:=
  A.zaL A.zap i (fun y=>zaU ![a y^2,0,0])
omit [CompactSpace M] in
lemma ZLH (i:A.centers) {a:JP.Base→ ℝ}
    (ha:ContDiff ℝ ∞ a):
    ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (A.zpf i a p)):=by
  apply A.zmy A.zap A.zb1 i
  apply zaU.contDiff.comp
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · exact ha.pow 2
  · exact contDiff_const
  · exact contDiff_const
omit [CompactSpace M] in
lemma ZLI (i:A.centers) (a:JP.Base→ ℝ)
    (p:M) (v w:TangentSpace pM p):
    A.zpf i a p v w=A.zpf i a p w v:=by
  by_cases hp:p∈ (chart (i:M)).source
  · rw [zpf,A.zoq i _ hp,A.zoq i _ hp,
      zWI]
  · have hz:A.outer i p=0:=image_eq_zero_of_notMem_tsupport
      (fun h=>hp (A.outer_support i h))
    simp [zpf,zaL,hz]
omit [CompactSpace M] in
lemma Zdk (i:A.centers) (a:JP.Base→ ℝ)
    (hzero: ∀ p∈ tsupport (A.outer i),p ∉ tsupport (A.weight i)→
      a (chart (i:M) p)=0) (p:M) (v:TangentSpace pM p):
    0≤ A.zpf i a p v v:=by
  by_cases ho:p∈ tsupport (A.outer i)
  · rw [zpf,A.zoq i _ (A.outer_support i ho),zlY]
    by_cases hw:p∈ tsupport (A.weight i)
    · rw [A.outer_one i p hw]
      have hsquare (r t:ℝ):0≤ r^2*t*t:=by nlinarith [sq_nonneg (r*t)]
      simpa [zae.evaluate] using hsquare (a (chart (i:M) p))
        (za9 ((trivializationAt Plane (TangentSpace pM) (i:M)).continuousLinearMapAt ℝ p v)).1
    · rw [hzero p ho hw]
      simp [zae.evaluate]
  · have hz:A.outer i p=0:=image_eq_zero_of_notMem_tsupport ho
    simp [zpf,zaL,hz]
public def XzU (g:SmoothMetric M) (i:A.centers) (a:JP.Base→ ℝ)
    (ha:ContDiff ℝ ∞ a)
    (hzero: ∀ p∈ tsupport (A.outer i),p ∉ tsupport (A.weight i)→
      a (chart (i:M) p)=0):SmoothMetric M where
  inner p:=g.inner p+A.zpf i a p
  symm p v w:=by
    change g.inner p v w+A.zpf i a p v w=_
    rw [g.symm p v w,A.ZLI i a p v w]
    rfl
  pos p v hv:=lt_of_lt_of_le (g.pos p v hv)
    (le_add_of_nonneg_right (A.Zdk i a hzero p v))
  isVonNBounded p:=(g.isVonNBounded p).subset (by
    intro v hv
    exact lt_of_le_of_lt (le_add_of_nonneg_right (A.Zdk i a hzero p v)) hv)
  contMDiff:=g.contMDiff.add_section (A.ZLH i ha)
lemma XAp (i:A.centers)
    {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
    {a:JP.Base→ ℝ} (hamp:l.zdG a)
    (S:TopologicalSpace.Opens JP.Base)
    (houter:(chart (i:M)) '' tsupport (A.outer i) ⊆ S)
    (G:JP.Base→ JP.Space) (hGO:MapsTo (lowJet G) S O)
    (K:Set JP.Base) (hKA:K ⊆ (A.zan i:Set JP.Base))
    (hv: ∀ J∈ O,zdJ J ∉ K→ ∀ t,l.velocity (J,t)=SV.normal J):
    ∀ p∈ tsupport (A.outer i),p ∉ tsupport (A.weight i)→ a (chart (i:M) p)=0:=by
  intro p hp hwp
  let x:=chart (i:M) p
  have hx:x∈ S:=houter ⟨p,hp,rfl⟩
  have hxK:x ∉ K:=by
    intro hk
    obtain ⟨q,hq,he⟩:=hKA hk
    have hqp:q=p:=(chart (i:M)).injOn (A.weight_support i hq) (A.outer_support i hp) he
    exact hwp (hqp ▸ hq)
  rw [← l.zCt hamp G (hGO hx)]
  exact l.Zkh (hGO hx)
    (hv _ (hGO hx) (by simpa only [zqq] using hxK) 0)
end SmoothingAtlas
end SR.FS
end
section
open Set Filter
open scoped ContDiff Topology Matrix
namespace SR.zai
open SM RM VF NF
lemma Xp4 {F n:Base→ Fin 4→ ℝ} {φ:Base→ ℝ}
    (hF:ContDiff ℝ ∞ F) (hφ:ContDiff ℝ ∞ φ)
    (e:OpenPartialHomeomorph Base Base) (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    (hphase: ∀ x,(e x).1=φ x)
    (hI: ∀ x∈ e.source,Function.Injective (fderiv ℝ F x))
    (hN: ∀ x∈ e.source,(∀ v,fderiv ℝ F x v ⬝ᵥ n x=0)∧n x ⬝ᵥ n x=1)
    (hH: ∀ x∈ e.source,∀ v:Base,v≠ 0→
      0 < zcp (zcB F) φ x v v):
    ∀ p∈ e.target,
      Function.Injective (fderiv ℝ (F ∘ e.symm) p)∧
      (zaa dx (F ∘ e.symm) p ⬝ᵥ (n ∘ e.symm) p=0∧
       zaa dy (F ∘ e.symm) p ⬝ᵥ (n ∘ e.symm) p=0∧
       (n ∘ e.symm) p ⬝ᵥ (n ∘ e.symm) p=1)∧
      0 < zcp (zcB (F ∘ e.symm)) Prod.fst p dy dy:=by
  intro p hp
  have hip:=zsd e he hi hp
  have hD:zbJ (fderiv ℝ e.symm p)≠ 0:=
    zkz e.open_target e.open_source hi.contDiffOn
      he.contDiffOn (fun _ hx=>e.map_target hx) (fun x hx=>e.right_inv hx) hp
  have hv:fderiv ℝ e.symm p dy≠ 0:=by
    intro hz
    have heq:=hip (hz.trans (map_zero (fderiv ℝ e.symm p)).symm)
    exact (show (dy:Base)≠ 0 from by simp [dy]) heq
  refine ⟨?_,?_,?_⟩
  · rw [fderiv_comp p (hF.differentiable (by simp) _) (hi.differentiable (by simp) _)]
    exact (hI _ (e.map_target hp)).comp hip
  · have hc (v:Base):
        zaa v (F ∘ e.symm) p ⬝ᵥ (n ∘ e.symm) p=0:=by
      rw [zwa hF hi]
      exact (hN _ (e.map_target hp)).1 _
    exact ⟨hc dx,hc dy,(hN _ (e.map_target hp)).2⟩
  · have hcomp:φ ∘ e.symm=ᶠ[𝓝 p] Prod.fst:=by
      filter_upwards [e.open_target.mem_nhds hp] with x hx
      change φ (e.symm x)=x.1
      rw [← hphase,e.right_inv hx]
    rw [zFy hF hφ hi p hcomp (hI _ (e.map_target hp)) hD]
    exact hH _ (e.map_target hp) _ hv
lemma Xp3 {F n:Base→ Fin 4→ ℝ}
    (hF:ContDiff ℝ ∞ F)
    (e:OpenPartialHomeomorph Base Base) (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {p:Base} (hp:p∈ e.target)
    (hI:Function.Injective (fderiv ℝ F (e.symm p)))
    (hB: ∀ v:Base,v≠ 0→ zaf F v v (e.symm p)≠ 0∧
      normalize (zaf F v v (e.symm p))≠ -n (e.symm p)):
    zaf (F ∘ e.symm) dy dy p≠ 0∧
      normalize (zaf (F ∘ e.symm) dy dy p)≠ -(n ∘ e.symm) p:=by
  have hD:zbJ (fderiv ℝ e.symm p)≠ 0:=
    zkz e.open_target e.open_source hi.contDiffOn
      he.contDiffOn (fun _ hx=>e.map_target hx) (fun x hx=>e.right_inv hx) hp
  have hv:fderiv ℝ e.symm p dy≠ 0:=by
    intro hz
    have heq:=zsd e he hi hp
      (hz.trans (map_zero (fderiv ℝ e.symm p)).symm)
    exact (show (dy:Base)≠ 0 from by simp [dy]) heq
  rw [zsO hF hi dy dy p (zfX _ hI) hD]
  exact hB _ hv
end SR.zai
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR.zai
open SM RM
lemma ZI3
    (e:OpenPartialHomeomorph Base Base) (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {W V:RField 4} (hW:ContDiff ℝ ∞ W) (hV:ContDiff ℝ ∞ V)
    (hrel: ∀ x∈ e.source,W x=V (e x)) {x:Base} (hx:x∈ e.source)
    (hI:Function.Injective (fderiv ℝ V (e x))):
    Function.Injective (fderiv ℝ W x)∧
      ‖zak V (e x)‖ ≤
        4*‖zak W x‖*‖fderiv ℝ e.symm (e x)‖^2:=by
  have hR:W=ᶠ[𝓝 x] V ∘ e:=by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact hrel y hy
  have hIx:Function.Injective (fderiv ℝ W x):=by
    rw [hR.fderiv_eq,fderiv_comp x (hV.differentiable (by simp) _) (he.differentiable (by simp) _)]
    exact hI.comp (zsd e.symm hi he hx)
  refine ⟨hIx,?_⟩
  have hVrel:V=ᶠ[𝓝 (e x)] W ∘ e.symm:=by
    filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with y hy
    simpa only [Function.comp_apply,e.right_inv hy] using (hrel (e.symm y) (e.map_target hy)).symm
  have hD:zbJ (fderiv ℝ e.symm (e x))≠ 0:=
    zkz e.open_target e.open_source hi.contDiffOn he.contDiffOn
      (fun _ hy=>e.map_target hy) (fun y hy=>e.right_inv hy) (e.map_source hx)
  have hh:=zMz hW hi (e x)
    (by simpa only [e.left_inv hx,zaa] using zfX _ hIx) hD
  rw [← (zg8 hVrel).eq_of_nhds,e.left_inv hx] at hh
  exact hh
lemma Zpo
    (e:OpenPartialHomeomorph Base Base) (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {K:Set Base} (hK:IsCompact K) (hKS:K ⊆ e.source):
    ∃ D:ℝ,0 < D∧ ∀ (W V:RField 4),ContDiff ℝ ∞ W→ ContDiff ℝ ∞ V→
      (∀ x∈ e.source,W x=V (e x))→
      ∀ x∈ K,Function.Injective (fderiv ℝ V (e x))→
      ∀ c:ℝ,c < ‖zak V (e x)‖ →
        Function.Injective (fderiv ℝ W x)∧c/D < ‖zak W x‖ :=by
  have hd:Continuous (fun x=>fderiv ℝ e.symm (e x)):=
    ((hi.fderiv_right (m:= ∞) (by simp)).continuous).comp he.continuous
  obtain ⟨B,hB⟩:=hK.exists_bound_of_continuousOn hd.continuousOn
  let D:ℝ:=4*(1+|B|)^2
  have hD:0 < D:=by dsimp [D]; positivity
  refine ⟨D,hD,?_⟩
  intro W V hW hV hrel x hx hI c hc
  obtain ⟨hIx,hbound⟩:=ZI3 e he hi hW hV hrel (hKS hx) hI
  refine ⟨hIx,(div_lt_iff₀ hD).mpr ?_⟩
  have hnorm:‖fderiv ℝ e.symm (e x)‖ ≤ 1+|B| :=(hB x hx).trans (by linarith [le_abs_self B])
  have hb:4*‖zak W x‖*‖fderiv ℝ e.symm (e x)‖^2≤
      ‖zak W x‖*D:=by
    dsimp [D]
    calc
      _≤ 4*‖zak W x‖*(1+|B|)^2:=by gcongr
      _=_:=by ring
  exact hc.trans_le (hbound.trans hb)
end SR.zai
end
section
open Set
open scoped ContDiff Topology
namespace SR.FS
open JP zaE SV.Loop zbh RM
lemma ZGe {F:SM.Base→ RM.RVec 4}
    (hF:ContDiff ℝ ∞ F) (p:JP.Base) {c:ℝ}
    (hN:c < ‖zaQ
      (zeC (fun q=>zaE.toEuclidean (F (zac q))) p 0)
      (zeC (fun q=>zaE.toEuclidean (F (zac q))) p 1)
      (zeC (fun q=>zaE.toEuclidean (F (zac q))) p 2)‖):
    c < ‖zak F (zac p)‖ :=by
  rw [zNI hF] at hN
  change c < ‖zaf F SM.dy SM.dy (zac p)‖ at hN
  exact hN.trans_le (norm_le_pi_norm (zak F (zac p)) (2:Fin 3))
lemma Zpr
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {K:Set JP.Base} (hK:IsCompact K) (hKS:K ⊆ e.source):
    ∃ D:ℝ,0 < D∧ ∀ (H:JP.Base→ Space),ContDiff ℝ ∞ H→
      ∀ x∈ K,∀ c:ℝ,0 < c→
        (let J:=zeC (H ∘ e.symm) (e x)
         NF.gramDet (J 0) (J 1)≠ 0∧c < ‖zaQ (J 0) (J 1) (J 2)‖)→
        Function.Injective (fderiv ℝ (sC ∘ H ∘ pI.symm)
          (pI x))∧
        c/D < ‖zak (sC ∘ H ∘ pI.symm)
          (pI x)‖ :=by
  let er:=zg7 e
  have her:=zBj e he
  have hir:=zxw e hi
  obtain ⟨D,hD,hd⟩:=zai.Zpo er her hir
    (hK.image pI.continuous) (by
      rintro _ ⟨x,hx,rfl⟩
      change pI.symm (pI x)∈ e.source
      simpa only [LinearIsometryEquiv.symm_apply_apply] using hKS hx)
  refine ⟨D,hD,?_⟩
  intro H hH x hx c hc hn
  let W:=sC ∘ H ∘ pI.symm
  let V:=W ∘ er.symm
  have hW:ContDiff ℝ ∞ W:=sC.contDiff.comp (hH.comp pI.symm.contDiff)
  have hV:ContDiff ℝ ∞ V:=hW.comp hir
  have hbase (q:JP.Base):zac q=pI q:=rfl
  have hrepr:(fun q=>zaE.toEuclidean (V (zac q)))=H ∘ e.symm:=by
    funext q
    simp only [V,W,er,hbase,zGi,Function.comp_apply,
      LinearIsometryEquiv.symm_apply_apply,zaE.toEuclidean,ContinuousLinearEquiv.symm_apply_apply]
  have htriple:=hn
  rw [← hrepr] at htriple
  have hgood:=zLw hV (e x) htriple.1
    (norm_pos_iff.mp (hc.trans htriple.2))
  have hmargin:=ZGe hV (e x) htriple.2
  rw [hbase] at hgood hmargin
  have hrel: ∀ y∈ er.source,W y=V (er y):=by
    intro y hy
    change W y=W (er.symm (er y))
    rw [er.left_inv hy]
  have hout:=hd W V hW hV hrel (pI x) ⟨x,hx,rfl⟩
    (by simpa only [er,Zd8,LinearIsometryEquiv.symm_apply_apply] using hgood.1)
    c (by simpa only [er,Zd8,LinearIsometryEquiv.symm_apply_apply] using hmargin)
  exact hout
end SR.FS
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR.FS
open JP RM SV.Loop
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zcx (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    (hcover:(A.zan i:Set JP.Base) ⊆ e.source):
    ∃ D:ℝ,0 < D∧ ∀ (V:M→ Space),ContMDiff pM sM ∞ V→
      ∀ x∈ (A.zan i:Set JP.Base),∀ c:ℝ,0 < c→
        (let J:=zeC (A.zay i V ∘ e.symm) (e x)
         NF.gramDet (J 0) (J 1)≠ 0∧c < ‖zaQ (J 0) (J 1) (J 2)‖)→
        Function.Injective (fderiv ℝ (sC ∘ A.zab i V)
          (pI x))∧
        c/D < ‖zak (sC ∘ A.zab i V)
          (pI x)‖ :=by
  obtain ⟨D,hD,hd⟩:=Zpr e he hi
    (A.zan i).isCompact hcover
  refine ⟨D,hD,?_⟩
  intro V hV x hx c hc hn
  have hh:=hd (A.zay i V) (A.zcx i hV) x hx c hc hn
  have heq:sC ∘ A.zay i V ∘ pI.symm=
      sC ∘ A.zab i V:=rfl
  rwa [heq] at hh
end SmoothingAtlas
end SR.FS
end
section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace SR.SV.Loop
open JP zaE
lemma ZLB {f g:Base→ Euclidean} {p:Base}
    (h:f=ᶠ[𝓝 p] g):zeC f p=zeC g p:=by
  have hd:(fun q=>fderiv ℝ f q (cvV 1))=ᶠ[𝓝 p]
      (fun q=>fderiv ℝ g q (cvV 1)):=
    h.fderiv.mono (fun _ hh=>congrArg (fun L:Base→L[ℝ] Euclidean=>L (cvV 1)) hh)
  ext k a
  fin_cases k <;> simp only [zeC,h.fderiv_eq,hd.fderiv_eq]
end SR.SV.Loop
namespace SR.FS
open JP zbm zaR SV.Loop
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZbX (i:A.centers) (F:M→ Space)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (hi:ContDiff ℝ ∞ e.symm) {χ:JP.Base→ ℝ} (hχ:tsupport χ ⊆ e.source)
    {O:TopologicalSpace.Opens JP.Base} (U:ℕ→ Family O Space)
    {K:Set JP.Base} (hK:IsCompact K)
    (hKA:e.symm '' K ⊆ (A.zan i:Set JP.Base))
    (hzero: ∀ j x,x ∉ K→ (U j).val x=0)
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (ℓ:JP.Base→L[ℝ] ℝ) (L:ℕ) (z:ℝ)
    {p:JP.Base} (hp:p∈ e.target):
    A.zay i (A.zir i F e χ U ℓ L z) ∘ e.symm=ᶠ[𝓝 p]
      zbp (A.zay i F ∘ e.symm) U ℓ L z:=by
  filter_upwards [e.open_target.mem_nhds hp] with y hy
  have hh:=A.ZIe i F e hi hχ U hK hKA hzero hone ℓ L z (e.map_target hy)
  apply sC.injective
  simpa only [zaj,Function.comp_apply,e.right_inv hy] using hh
lemma ZbZ (i:A.centers) (F:M→ Space)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (hi:ContDiff ℝ ∞ e.symm) {χ:JP.Base→ ℝ} (hχ:tsupport χ ⊆ e.source)
    {O:TopologicalSpace.Opens JP.Base} (U:ℕ→ Family O Space)
    {K:Set JP.Base} (hK:IsCompact K)
    (hKA:e.symm '' K ⊆ (A.zan i:Set JP.Base))
    (hzero: ∀ j x,x ∉ K→ (U j).val x=0)
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (ℓ:JP.Base→L[ℝ] ℝ) (L:ℕ) (z:ℝ)
    {p:JP.Base} (hp:p∈ e.target):
    zeC (A.zay i (A.zir i F e χ U ℓ L z) ∘ e.symm) p=
      zeC (zbp (A.zay i F ∘ e.symm) U ℓ L z) p:=
  ZLB
    (A.ZbX i F e hi hχ U hK hKA hzero hone ℓ L z hp)
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.JP.Perturbation
lemma ZrX {n:ℕ} (P:Fin 3→ Fin n→ Expression)
    (ε:ℝ) (G:Base→ Space) {X Y:RM.RField 4}
    (hX:ContDiff ℝ ∞ X) (hY:ContDiff ℝ ∞ Y) (t:ℝ):
    zeY P ε G (X+Y) t=
      zeY P ε G X t+zeY P ε G Y t:=by
  funext p k
  change linearized (P k) ε G (fun x=>X (pI x)+Y (pI x))
    t (pI.symm p)=_
  exact zZJ (P k) ε G (hX.comp pI.contDiff)
    (hY.comp pI.contDiff) t (pI.symm p)
end SR.JP.Perturbation
namespace SR.FS
open JP JP.Perturbation zae
local instance XxD:NormedAddCommGroup TF:=inferInstance
local instance XxE:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XxB: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XxC: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XxF (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XxG (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zRq {n:A.centers→ ℕ}
    (P: ∀ j:A.centers,Fin 3→ Fin (n j)→ Expression) (ε:ℝ) (F:M→ Space)
    {X Y:M→ Space} (hX:ContMDiff pM sM ∞ X)
    (hY:ContMDiff pM sM ∞ Y):
    A.zdP P ε F (X+Y)=
      A.zdP P ε F X+A.zdP P ε F Y:=by
  unfold zdP
  rw [← A.zh9]
  congr 1
  funext i
  have he:A.zaj i (X+Y) ∘ pI.symm=
      (A.zaj i X ∘ pI.symm)+
        (A.zaj i Y ∘ pI.symm):=by
    rw [A.zql]
    rfl
  rw [he,ZrX (P i) ε _
    ((A.za3 i hX).comp pI.symm.contDiff)
    ((A.za3 i hY).comp pI.symm.contDiff)]
  rfl
omit [CompactSpace M] in
lemma ZkZ {n:A.centers→ ℕ}
    (P: ∀ j:A.centers,Fin 3→ Fin (n j)→ Expression) (ε:ℝ) (F:M→ Space):
    A.zdP P ε F 0=0:=by
  funext p
  exact A.zRs P ε F 0 (by simp)
lemma ZkY {n:A.centers→ ℕ} {ι:Type*}
    (P: ∀ j:A.centers,Fin 3→ Fin (n j)→ Expression) (ε:ℝ) (F:M→ Space)
    (S:Finset ι) (X:ι→ M→ Space) (hX: ∀ i,ContMDiff pM sM ∞ (X i)):
    A.zdP P ε F (∑ i∈ S,X i)=
      ∑ i∈ S,A.zdP P ε F (X i):=by
  classical
  induction S using Finset.induction_on with
  | empty=>simp only [Finset.sum_empty,A.ZkZ]
  | @insert i S hi ih=>
    have hs:ContMDiff pM sM ∞ (∑ j∈ S,X j):=by
      convert ContMDiff.sum (t:=S) (fun j _=>hX j) using 1
      funext p
      simp only [Finset.sum_apply]
    rw [Finset.sum_insert hi,A.zRq P ε F (hX i) hs,ih,
      Finset.sum_insert hi]
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open JP JP.Perturbation zae
local instance Xwz:NormedAddCommGroup TF:=inferInstance
local instance XwA:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xwx: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xwy: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XwB (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XwC (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZKf {n:A.centers→ ℕ}
    (P: ∀ j:A.centers,Fin 3→ Fin (n j)→ Expression)
    (hP: ∀ j k r,(P j k r).zam univ):
    ∃ Q:A.centers→ Fin 3→ Fin (zl9 n)→ Expression,
      (∀ i k r,(Q i k r).zam univ)∧
      A.zk6 P Q∧
      ∀ (F:M→ Space),ContMDiff pM sM ∞ F→
      ∀ (X:A.centers→ RM.RField 4),(∀ i,ContDiff ℝ ∞ (X i))→
      (∀ i,tsupport (X i) ⊆ (zad (A.zan i):Set SM.Base))→
      ∀ ε:ℝ,
        A.zdP P ε F (sC.symm ∘ A.zff X)=
          A.zba (fun i=>zeY (Q i) ε (A.zaj i F) (X i) 0):=by
  classical
  choose Q hQ _ hfirst hsecond using fun i=>A.Zlb P hP i
  refine ⟨Q,hQ,?_,?_⟩
  · intro F X hF hX i x hx ε
    exact hsecond i F X hF hX x hx ε
  · intro F hF X hX hsp ε
    let Y:A.centers→ M→ Space:=fun i=>restore (i:M) (A.outer i)
      ((sC.symm ∘ X i) ∘ pI)
    have hY (i:A.centers):ContMDiff pM sM ∞ (Y i):=
      ze2 (i:M) (A.outer_smooth i) (A.outer_support i)
        ((sC.symm.contDiff.comp (hX i)).comp pI.contDiff)
    have hdir (i:A.centers):A.zdP P ε F (Y i)=
        A.zaL A.zap i (fun x=>zaU
          (zeY (Q i) ε (A.zaj i F) (X i) 0 (pI x))):=by
      apply A.ZPn P i (Q i) F (X i) (hsp i) ε
      intro x hx
      have hh:=hfirst i F (Y i) hF (hY i) x hx ε
      have he:A.zaj i (Y i) ∘ pI.symm=X i:=by
        rw [show Y i=restore (i:M) (A.outer i)
          ((sC.symm ∘ X i) ∘ pI) from rfl,
          A.zz4 i (X i) (hsp i)]
        funext y
        simp only [Function.comp_apply,pI.apply_symm_apply]
      rwa [he] at hh
    have he:sC.symm ∘ A.zff X= ∑ i:A.centers,Y i:=
      A.zKJ X
    rw [he,A.ZkY P ε F Finset.univ Y hY]
    funext p
    simp only [zba,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact congrFun (hdir i) p
public def zow {n:A.centers→ ℕ} {m:ℕ}
    (P: ∀ j:A.centers,Fin 3→ Fin (n j)→ Expression)
    (Q:A.centers→ Fin 3→ Fin m→ Expression):Prop:=
  ∀ (F:M→ Space),ContMDiff pM sM ∞ F→
      ∀ (X:A.centers→ RM.RField 4),(∀ i,ContDiff ℝ ∞ (X i))→
      (∀ i,tsupport (X i) ⊆ (zad (A.zan i):Set SM.Base))→
      ∀ ε:ℝ,
        zbN F (sC.symm ∘ A.zff X)+
            A.zdP P ε F (sC.symm ∘ A.zff X)=
          A.zba (fun i=>zcU (Q i) ε (A.zaj i F) (X i))
lemma zXO {n:A.centers→ ℕ}
    (P: ∀ j:A.centers,Fin 3→ Fin (n j)→ Expression)
    (hP: ∀ j k r,(P j k r).zam univ):
    ∃ Q:A.centers→ Fin 3→ Fin (zl9 n)→ Expression,
      (∀ i k r,(Q i k r).zam univ)∧
      A.zk6 P Q∧
      A.zow P Q:=by
  obtain ⟨Q,hQ,hquad,hpoly⟩:=A.ZKf P hP
  refine ⟨Q,hQ,hquad,?_⟩
  intro F hF X hX hsp ε
  rw [A.zD4 hF X hX hsp,hpoly F hF X hX hsp ε,
    ← A.zh9]
  congr 1
end SmoothingAtlas
end SR.FS
end
section
open scoped ContDiff
namespace SR.JP
open zbi WE
namespace zbi
lemma ZO2 (G:Fin 4→ Base→ Space) (c:Fin 3→ ℝ) (i:Fin 3):
    rescale G c i.succ=fun p=>c i • G i.succ p:=by
  fin_cases i <;> rfl
lemma ZO0 (G:Fin 4→ Base→ Space) (C:Fin 3→ ℝ)
    (hC: ∀ i,C i≠ 0):rescale (rescale G (fun i=>(C i)⁻¹)) C=G:=by
  funext i p
  fin_cases i <;> simp [rescale,smul_smul,hC]
end zbi
namespace Expression
lemma zSU {U:Set Base} {O K:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    (e:Expression) (he:e.zam O) (m:ℕ) (B:ℝ) (hB:1≤ B):
    ∃ D:ℝ,0≤ D∧ ∀ (G:Fin 4→ Base→ Space) (s:ℝ) (C:Fin 3→ ℝ),
      0 < s→ s≤ 1→ (∀ i,0 < C i)→
      (∀ i,ContDiff ℝ ∞ (G i))→ Set.MapsTo (lowJet (G 0)) U K→
      WB U s (m + e.order) B (lowJet (G 0))→
      (∀ i:Fin 3,WB U s (m + e.order) (C i) (G i.succ))→
      ∀ t∈ Set.Icc (0:ℝ) 1,∀ i:Fin 3,
        WB U s m
          (D * (C 0 * (if 1≤ i then C 1 else 1) * (if 2≤ i then C 2 else 1)) /
            s ^ (e.loss + 6)) (fun p=>(e.variations i).eval G (p,t)):=by
  obtain ⟨D,hD,hb⟩:=e.ZpW hU hO hK hKO he m B hB
  refine ⟨D,hD,?_⟩
  intro G s C hs hs1 hC hG hGK hGb hHb t ht i
  let H:=rescale G (fun j=>(C j)⁻¹)
  have hH:=ZO1 hG (fun j=>(C j)⁻¹)
  have hunit: ∀ j:Fin 3,WB U s (m + e.order) 1 (H j.succ):=by
    intro j
    have h:=(hHb j).const_smul hU.uniqueDiffOn (hG j.succ).contDiffOn (C j)⁻¹
    simpa only [H,ZO2,abs_of_pos (inv_pos.mpr (hC j)),
      inv_mul_cancel₀ (ne_of_gt (hC j))] using h
  have hnorm:=hb H s hs hs1 hH hGK hGb hunit t ht i
  let W:ℝ:=C 0 * (if 1≤ i then C 1 else 1) * (if 2≤ i then C 2 else 1)
  have hW:0 < W:=by
    have h₀:=hC 0
    have h₁:=hC 1
    have h₂:=hC 2
    dsimp only [W]
    split_ifs <;> positivity
  have heval:(fun p=>(e.variations i).eval G (p,t))=
      (fun p=>W • (e.variations i).eval H (p,t)):=by
    funext p
    have hr:=ZO0 G C (fun j=>ne_of_gt (hC j))
    have hv:=e.ZWU hH C (p,t) i
    rw [hr] at hv
    exact hv
  rw [heval]
  have hsmooth:=zbi.zkN hH
    (fun p hp=>hKO (hGK hp)) (e:=e.variations i) (e.zmr hO he i) t
  have h:=hnorm.const_smul hU.uniqueDiffOn hsmooth W
  convert h using 1
  rw [abs_of_pos hW]
  ring
end Expression
end SR.JP
end
section
open scoped ContDiff
namespace SR.JP.Expression
open zbi zyt zfg WE
lemma zJh {U:Set Base} {Q:Set LowJet}
    (hU:IsOpen U) (hQ:IsCompact Q) (e:Expression) (he:e.zam Set.univ)
    (m:ℕ) (B:ℝ) (hB:1≤ B):
    ∃ D:ℝ,0≤ D∧ ∀ (G H:Base→ Space) (s C:ℝ),
      0 < s→ s≤ 1→ 0 < C→ ContDiff ℝ ∞ G→ ContDiff ℝ ∞ H→
      (∀ t∈ Set.Icc (0:ℝ) 1,Set.MapsTo (lowJet (fun p=>G p + t • H p)) U Q)→
      (∀ t∈ Set.Icc (0:ℝ) 1,WB U s (m + e.order) B
        (lowJet (fun p=>G p + t • H p)))→
      WB U s (m + e.order) C H→
      ∀ θ∈ Set.Icc (0:ℝ) 1,
        WB U s m (D * C ^ 3 / s ^ (e.loss + 6) / 2) (e.zh8 G H θ):=by
  obtain ⟨D,hD,hd⟩:=e.zSU hU isOpen_univ hQ
    (Set.subset_univ Q) he m B hB
  refine ⟨D,hD,?_⟩
  intro G H s C hs hs1 hC hG hH hGQ hGb hHb θ hθ
  apply ZX4 he hG hH θ hU hs
    (show 0≤ D * C ^ 3 / s ^ (e.loss + 6) by positivity) m
  intro j hj p hp t ht
  let V:=zeS (zkC G H) H t
  have hV: ∀ i,ContDiff ℝ ∞ (V i):=
    ZiA (ztU hG hH) hH t
  have hVQ:Set.MapsTo (lowJet (V 0)) U Q:=hGQ t ht
  have hVb:WB U s (m + e.order) B (lowJet (V 0)):=hGb t ht
  have hdirs: ∀ i:Fin 3,WB U s (m + e.order) C (V i.succ):=by
    intro i
    simpa only [V,zyd _ _ _ (Fin.succ_ne_zero i),zVH] using hHb
  have hv:=hd V s (fun _=>C) hs hs1 (fun _=>hC) hV hVQ hVb hdirs θ hθ 2
  change WB U s m (D * (C * C * C) / s ^ (e.loss + 6))
    (fun p=>(e.variations 2).eval V (p,θ)) at hv
  have hcubic:D * (C * C * C) / s ^ (e.loss + 6)=D * C ^ 3 / s ^ (e.loss + 6):=by ring
  rw [hcubic] at hv
  have hval:=hv j hj p hp
  have hJ:=zKN (ztU hG hH) hH
    (e.zmr isOpen_univ he 2) θ
  have hslice:=hJ.comp (contDiff_id.prodMk (contDiff_const (c:=t)))
  change ContDiff ℝ ∞ (fun p=>(e.variations 2).eval V (p,θ)) at hslice
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
    ((hslice.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt) hp] at hval
  exact hval
end SR.JP.Expression
end
section
open scoped ContDiff BigOperators
namespace SR.JP.Perturbation
open zbi zyt WE
variable {n:ℕ}
public def zh8 (P:Fin n→ Expression) (ε:ℝ) (G H:Base→ Space) (θ:ℝ):Base→ ℝ:=
  fun p=> ∑ l,ε ^ (l.val + 1) * (P l).zh8 G H θ p
lemma XFY (P:Fin n→ Expression) (ε:ℝ) (G H:Base→ Space)
    (θ:ℝ) (p:Base):
    zh8 P ε G H θ p=
      eval P ε (fun q=>G q + H q) (p,θ) - eval P ε G (p,θ) - variation P ε G H (p,θ) -
        (1 / 2:ℝ) * ∑ l,ε ^ (l.val + 1) * ((P l).variations 1).eval (zkC G H) (p,θ):=by
  simp only [zh8,Expression.zh8,eval,variation,mul_sub,
    Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  ring
lemma zK2 {e:Expression} (he:e.zam Set.univ)
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H) (θ:ℝ):
    ContDiff ℝ ∞ (e.zh8 G H θ):=by
  rw [← Expression.zKf he hG hH θ]
  exact Zts (Expression.zHY he hG hH θ)
lemma zJh {U:Set Base} {Q:Set LowJet}
    (hU:IsOpen U) (hQ:IsCompact Q) (P:Fin n→ Expression)
    (hP: ∀ l,(P l).zam Set.univ) (m:ℕ) (B:ℝ) (hB:1≤ B):
    ∃ D:ℝ,0≤ D∧ ∀ (G H:Base→ Space) (s C ε:ℝ),
      0 < s→ s≤ 1→ 0 < C→ 0≤ ε→ ε≤ 1→ ContDiff ℝ ∞ G→ ContDiff ℝ ∞ H→
      (∀ t∈ Set.Icc (0:ℝ) 1,Set.MapsTo (lowJet (fun p=>G p + t • H p)) U Q)→
      (∀ t∈ Set.Icc (0:ℝ) 1,WB U s (m + order P) B
        (lowJet (fun p=>G p + t • H p)))→
      WB U s (m + order P) C H→
      ∀ θ∈ Set.Icc (0:ℝ) 1,
        WB U s m (D * ε * C ^ 3 / s ^ loss P) (zh8 P ε G H θ):=by
  classical
  have hex:=fun l=>(P l).zJh hU hQ (hP l) m B hB
  choose D hD hd using hex
  refine ⟨∑ l,D l / 2,Finset.sum_nonneg (fun l _=>div_nonneg (hD l) (by norm_num)),?_⟩
  intro G H s C ε hs hs1 hC hε hε1 hG hH hGQ hGb hHb θ hθ
  have hval (l:Fin n):WB U s m (D l / 2 * ε * C ^ 3 / s ^ loss P)
      (fun p=>ε ^ (l.val + 1) * (P l).zh8 G H θ p):=by
    have hDl:=hD l
    have hl:(P l).order≤ order P:=Finset.le_sup (f:=fun k=>(P k).order) (Finset.mem_univ l)
    have hp:=hd l G H s C hs hs1 hC hG hH hGQ
      (fun t ht=>(hGb t ht).zaH (Nat.add_le_add_left hl m))
      (hHb.zaH (Nat.add_le_add_left hl m)) θ hθ
    have hp':WB U s m (D l / 2 * C ^ 3 / s ^ loss P)
        ((P l).zh8 G H θ):=by
      apply hp.mono_const
      have hpow:=pow_le_pow_of_le_one hs.le hs1
        (Finset.le_sup (f:=fun k=>(P k).loss + 6) (Finset.mem_univ l))
      calc
        _=(D l / 2 * C ^ 3) / s ^ ((P l).loss + 6):=by ring
        _≤ _:=div_le_div_of_nonneg_left (by positivity) (pow_pos hs _) hpow
    have hsm:=zK2 (hP l) hG hH θ
    have hscaled:=hp'.const_smul hU.uniqueDiffOn hsm.contDiffOn (ε ^ (l.val + 1))
    apply hscaled.mono_const
    rw [abs_of_nonneg (pow_nonneg hε _)]
    have hpow:ε ^ (l.val + 1)≤ ε:=by
      simpa only [pow_one] using pow_le_pow_of_le_one hε hε1 (show 1≤ l.val + 1 by omega)
    calc
      _≤ ε * (D l / 2 * C ^ 3 / s ^ loss P):=mul_le_mul_of_nonneg_right hpow (by positivity)
      _=_:=by ring
  have hsum:=WB.finset_sum hU.uniqueDiffOn hs.le Finset.univ
    (fun l=>D l / 2 * ε * C ^ 3 / s ^ loss P)
    (fun l p=>ε ^ (l.val + 1) * (P l).zh8 G H θ p)
    (fun l _=>(contDiffOn_const.mul
      (zK2 (hP l) hG hH θ).contDiffOn)) (fun l _=>hval l)
  change WB U s m ((∑ l,D l / 2) * ε * C ^ 3 / s ^ loss P)
    (fun p=> ∑ l,ε ^ (l.val + 1) * (P l).zh8 G H θ p)
  simpa only [← Finset.sum_div,← Finset.sum_mul] using hsum
end SR.JP.Perturbation
end
section
open scoped ContDiff BigOperators
namespace SR.JP.Perturbation
open WE zbi
public def zuY {n:ℕ} (P:Fin n→ Expression) (ε:ℝ)
    (G:Fin 4→ Base→ Space) (i:Fin 3) (t:ℝ):Base→ ℝ:=
  fun p=> ∑ l,ε ^ (l.val + 1) * ((P l).variations i).eval G (p,t)
lemma ZpC {n:ℕ} {U:Set Base} {O Q:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (P:Fin n→ Expression) (hP: ∀ l,(P l).zam O)
    (m:ℕ) (B:ℝ) (hB:1≤ B):
    ∃ D:ℝ,0≤ D∧ ∀ (G:Fin 4→ Base→ Space) (s ε:ℝ) (C:Fin 3→ ℝ),
      0 < s→ s≤ 1→ 0≤ ε→ ε≤ 1→ (∀ j,0 < C j)→
      (∀ j,ContDiff ℝ ∞ (G j))→ Set.MapsTo (lowJet (G 0)) U Q→
      WB U s (m + order P) B (lowJet (G 0))→
      (∀ j:Fin 3,WB U s (m + order P) (C j) (G j.succ))→
      ∀ t∈ Set.Icc (0:ℝ) 1,∀ i:Fin 3,
        WB U s m
          (D * ε * (C 0 * (if 1≤ i then C 1 else 1) * (if 2≤ i then C 2 else 1)) / s ^ loss P)
          (zuY P ε G i t):=by
  have hex (l:Fin n):=(P l).zSU hU hO hQ hQO (hP l) m B hB
  choose D hD hd using hex
  refine ⟨∑ l,D l,Finset.sum_nonneg (fun l _=>hD l),?_⟩
  intro G s ε C hs hs1 hε hε1 hC hG hGQ hGb hHb t ht i
  let W:=C 0 * (if 1≤ i then C 1 else 1) * (if 2≤ i then C 2 else 1)
  have hW:0≤ W:=by
    have h0:=(hC 0).le
    have h1:=(hC 1).le
    have h2:=(hC 2).le
    dsimp only [W]
    split_ifs <;> positivity
  have hv (l:Fin n):WB U s m (D l * ε * W / s ^ loss P)
      (fun p=>ε ^ (l.val + 1) * ((P l).variations i).eval G (p,t)):=by
    have hDl:=hD l
    have ho:(P l).order≤ order P:=Finset.le_sup (f:=fun k=>(P k).order) (Finset.mem_univ l)
    have hh:=hd l G s C hs hs1 hC hG hGQ
      (hGb.zaH (Nat.add_le_add_left ho m))
      (fun j=>(hHb j).zaH (Nat.add_le_add_left ho m)) t ht i
    have hsmall:=hh.mono_const (div_le_div_of_nonneg_left (mul_nonneg (hD l) hW) (pow_pos hs _)
      (pow_le_pow_of_le_one hs.le hs1
        (Finset.le_sup (f:=fun k=>(P k).loss + 6) (Finset.mem_univ l))))
    have hsm:=zbi.zkN hG (fun p hp=>hQO (hGQ hp))
      (e:=(P l).variations i) ((P l).zmr hO (hP l) i) t
    have hscaled:=hsmall.const_smul hU.uniqueDiffOn hsm (ε ^ (l.val + 1))
    apply hscaled.mono_const
    rw [abs_of_nonneg (pow_nonneg hε _)]
    have he:ε ^ (l.val + 1)≤ ε:=by
      simpa only [pow_one] using pow_le_pow_of_le_one hε hε1 (show 1≤ l.val + 1 by omega)
    calc
      _≤ ε * (D l * W / s ^ loss P):=mul_le_mul_of_nonneg_right he (by positivity)
      _=_:=by ring
  have hh:=WB.finset_sum hU.uniqueDiffOn hs.le Finset.univ
    (fun l=>D l * ε * W / s ^ loss P)
    (fun l p=>ε ^ (l.val + 1) * ((P l).variations i).eval G (p,t))
    (fun l _=>contDiffOn_const.mul (zbi.zkN hG (fun p hp=>hQO (hGQ hp))
      (e:=(P l).variations i) ((P l).zmr hO (hP l) i) t))
    (fun l _=>hv l)
  change WB U s m ((∑ l,D l) * ε * W / s ^ loss P)
    (fun p=> ∑ l,ε ^ (l.val + 1) * ((P l).variations i).eval G (p,t))
  simpa only [← Finset.sum_div,← Finset.sum_mul] using hh
end SR.JP.Perturbation
end
section
open scoped ContDiff BigOperators
namespace SR.JP.Perturbation
open WE zbi
public def zA5 {n:ℕ} (P:Fin n→ Expression) (ε:ℝ)
    (G H K:Base→ Space) (t:ℝ):Base→ ℝ:=
  fun p=>(1 / 2:ℝ) * (zuY P ε ![G,H,K,0] 1 t p +
    zuY P ε ![G,K,H,0] 1 t p)
lemma zAB {G H K:Base→ Space} (hG:ContDiff ℝ ∞ G)
    (hH:ContDiff ℝ ∞ H) (hK:ContDiff ℝ ∞ K):
    ∀ i,ContDiff ℝ ∞ (![G,H,K,0] i):=by
  intro i
  fin_cases i
  · exact hG
  · exact hH
  · exact hK
  · exact contDiff_const
lemma zGn {n:ℕ} {P:Fin n→ Expression}
    {U:Set Base} {O:Set LowJet} (hO:IsOpen O) (hP: ∀ l,(P l).zam O)
    {G:Fin 4→ Base→ Space} (hG: ∀ j,ContDiff ℝ ∞ (G j))
    (hQ:Set.MapsTo (lowJet (G 0)) U O) (ε:ℝ) (i:Fin 3) (t:ℝ):
    ContDiffOn ℝ ∞ (zuY P ε G i t) U:=
  ContDiffOn.sum fun l _=>contDiffOn_const.mul
    (zbi.zkN hG hQ ((P l).zmr hO (hP l) i) t)
lemma ZMr {n:ℕ} {U:Set Base} {O Q:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (P:Fin n→ Expression) (hP: ∀ l,(P l).zam O)
    (m:ℕ) (B:ℝ) (hB:1≤ B):
    ∃ E:ℝ,0≤ E∧ ∀ (G H K:Base→ Space) (s ε C D:ℝ),
      0 < s→ s≤ 1→ 0≤ ε→ ε≤ 1→ 0 < C→ 0 < D→
      ContDiff ℝ ∞ G→ ContDiff ℝ ∞ H→ ContDiff ℝ ∞ K→
      Set.MapsTo (lowJet G) U Q→ WB U s (m + order P) B (lowJet G)→
      WB U s (m + order P) C H→ WB U s (m + order P) D K→
      ∀ t∈ Set.Icc (0:ℝ) 1,
        WB U s m (E * ε * C * D / s ^ loss P) (zA5 P ε G H K t):=by
  obtain ⟨E,hE,he⟩:=ZpC hU hO hQ hQO P hP m B hB
  refine ⟨E,hE,?_⟩
  intro G H K s ε C D hs hs1 hε hε1 hC hD hG hH hK hGQ hGb hHb hKb t ht
  have hh (X Y:Base→ Space) (A B:ℝ) (hA:0 < A) (hB:0 < B)
      (hX:ContDiff ℝ ∞ X) (hY:ContDiff ℝ ∞ Y)
      (hbX:WB U s (m + order P) A X)
      (hbY:WB U s (m + order P) B Y):
      WB U s m (E * ε * A * B / s ^ loss P) (zuY P ε ![G,X,Y,0] 1 t):=by
    have hb: ∀ j:Fin 3,WB U s (m + order P) (![A,B,1] j) (![G,X,Y,0] j.succ):=by
      intro j
      fin_cases j
      · exact hbX
      · exact hbY
      · exact (zdF U s (m + order P)).mono_const zero_le_one
    have hx:=he ![G,X,Y,0] s ε ![A,B,1] hs hs1 hε hε1
      (fun j=>by fin_cases j; exact hA; exact hB; norm_num)
      (zAB hG hX hY) hGQ hGb hb t ht 1
    simpa only [Matrix.cons_val_zero,Matrix.cons_val_one,show (1:Fin 3)≤ 1 by decide,
      show ¬ (2:Fin 3)≤ 1 by decide,↓reduceIte,mul_one,mul_assoc] using hx
  have hsHK:=zGn hO hP (zAB hG hH hK)
    (fun _ hp=>hQO (hGQ hp)) ε 1 t
  have hsKH:=zGn hO hP (zAB hG hK hH)
    (fun _ hp=>hQO (hGQ hp)) ε 1 t
  have hb:=(hh H K C D hC hD hH hK hHb hKb).add hU.uniqueDiffOn hs.le hsHK hsKH
    (hh K H D C hD hC hK hH hKb hHb)
  have hf:=hb.const_smul hU.uniqueDiffOn (hsHK.add hsKH) (1 / 2:ℝ)
  change WB U s m _ (zA5 P ε G H K t) at hf
  convert hf using 1
  rw [abs_of_pos (by norm_num:(0:ℝ) < 1 / 2)]
  ring
end SR.JP.Perturbation
end
section
open scoped ContDiff BigOperators
namespace SR.JP.Perturbation
open WE
public def zmo {n:ℕ} (P:Fin 3→ Fin n→ Expression) (ε:ℝ)
    (G H K:Base→ Space) (t:ℝ):Base→ zae.Tensor:=
  fun p k=>zA5 (P k) ε G H K t p
public def zPU {n:ℕ} (P:Fin 3→ Fin n→ Expression) (ε:ℝ)
    (G H:Base→ Space) (t:ℝ):Base→ zae.Tensor:=
  fun p k=>zh8 (P k) ε G H t p
lemma zq7 {n:ℕ} {P:Fin 3→ Fin n→ Expression}
    (hP: ∀ k l,(P k l).zam Set.univ)
    {G H K:Base→ Space} (hG:ContDiff ℝ ∞ G)
    (hH:ContDiff ℝ ∞ H) (hK:ContDiff ℝ ∞ K) (ε t:ℝ):
    ContDiff ℝ ∞ (zmo P ε G H K t):=by
  apply contDiff_pi.mpr
  intro k
  apply contDiffOn_univ.mp
  exact contDiffOn_const.mul
    ((zGn isOpen_univ (hP k) (zAB hG hH hK)
      (fun _ _=>Set.mem_univ _) ε 1 t).add
    (zGn isOpen_univ (hP k) (zAB hG hK hH)
      (fun _ _=>Set.mem_univ _) ε 1 t))
lemma zBQ {n:ℕ} {P:Fin 3→ Fin n→ Expression}
    (hP: ∀ k l,(P k l).zam Set.univ)
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H) (ε t:ℝ):
    ContDiff ℝ ∞ (zPU P ε G H t):=by
  apply contDiff_pi.mpr
  intro k
  change ContDiff ℝ ∞ (fun p=> ∑ l,ε ^ (l.val + 1) * (P k l).zh8 G H t p)
  exact ContDiff.sum fun l _=>contDiff_const.mul
    (zK2 (hP k l) hG hH t)
lemma ZUB {n:ℕ} {U:Set Base} {Q:Set LowJet}
    (hU:IsOpen U) (hQ:IsCompact Q)
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k l,(P k l).zam Set.univ)
    (m:ℕ) (B:ℝ) (hB:1≤ B):
    ∃ E:ℝ,0≤ E∧ ∀ (G H K:Base→ Space) (s ε C D:ℝ),
      0 < s→ s≤ 1→ 0≤ ε→ ε≤ 1→ 0 < C→ 0 < D→
      ContDiff ℝ ∞ G→ ContDiff ℝ ∞ H→ ContDiff ℝ ∞ K→
      Set.MapsTo (lowJet G) U Q→ WB U s (m + zat P) B (lowJet G)→
      WB U s (m + zat P) C H→
      WB U s (m + zat P) D K→ ∀ t∈ Set.Icc (0:ℝ) 1,
        WB U s m (E * ε * C * D / s ^ zaK P)
          (zmo P ε G H K t):=by
  have hex (k:Fin 3):=ZMr hU isOpen_univ hQ (Set.subset_univ Q)
    (P k) (hP k) m B hB
  choose E hE he using hex
  refine ⟨∑ k,E k,Finset.sum_nonneg (fun k _=>hE k),?_⟩
  intro G H K s ε C D hs hs1 hε hε1 hC hD hG hH hK hGQ hGb hHb hKb t ht
  have hsum:0≤ ∑ k,E k:=Finset.sum_nonneg (fun k _=>hE k)
  apply WB.pi hU.uniqueDiffOn hs (by positivity)
  · exact contDiffOn_pi.mp (zq7 hP hG hH hK ε t).contDiffOn
  · intro k
    have hEk:=hE k
    have ho:order (P k)≤ zat P:=
      Finset.le_sup (f:=fun j=>order (P j)) (Finset.mem_univ k)
    have hl:loss (P k)≤ zaK P:=
      Finset.le_sup (f:=fun j=>loss (P j)) (Finset.mem_univ k)
    have hb:=he k G H K s ε C D hs hs1 hε hε1 hC hD hG hH hK hGQ
      (hGb.zaH (Nat.add_le_add_left ho m))
      (hHb.zaH (Nat.add_le_add_left ho m)) (hKb.zaH (Nat.add_le_add_left ho m)) t ht
    apply hb.mono_const
    calc
      _≤ E k * ε * C * D / s ^ zaK P:=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hs _)
          (pow_le_pow_of_le_one hs.le hs1 hl)
      _≤ _:=by
        gcongr
        exact Finset.single_le_sum (fun j _=>hE j) (Finset.mem_univ k)
lemma ZUH {n:ℕ} {U:Set Base} {Q:Set LowJet}
    (hU:IsOpen U) (hQ:IsCompact Q)
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k l,(P k l).zam Set.univ)
    (m:ℕ) (B:ℝ) (hB:1≤ B):
    ∃ E:ℝ,0≤ E∧ ∀ (G H:Base→ Space) (s ε C:ℝ),
      0 < s→ s≤ 1→ 0≤ ε→ ε≤ 1→ 0 < C→
      ContDiff ℝ ∞ G→ ContDiff ℝ ∞ H→
      (∀ t∈ Set.Icc (0:ℝ) 1,Set.MapsTo (lowJet (fun p=>G p + t • H p)) U Q)→
      (∀ t∈ Set.Icc (0:ℝ) 1,WB U s (m + zat P) B
        (lowJet (fun p=>G p + t • H p)))→
      WB U s (m + zat P) C H→ ∀ t∈ Set.Icc (0:ℝ) 1,
        WB U s m (E * ε * C ^ 3 / s ^ zaK P)
          (zPU P ε G H t):=by
  have hex (k:Fin 3):=zJh hU hQ (P k) (hP k) m B hB
  choose E hE he using hex
  refine ⟨∑ k,E k,Finset.sum_nonneg (fun k _=>hE k),?_⟩
  intro G H s ε C hs hs1 hε hε1 hC hG hH hGQ hGb hHb t ht
  have hsum:0≤ ∑ k,E k:=Finset.sum_nonneg (fun k _=>hE k)
  apply WB.pi hU.uniqueDiffOn hs (by positivity)
  · exact contDiffOn_pi.mp (zBQ hP hG hH ε t).contDiffOn
  · intro k
    have hEk:=hE k
    have ho:order (P k)≤ zat P:=
      Finset.le_sup (f:=fun j=>order (P j)) (Finset.mem_univ k)
    have hl:loss (P k)≤ zaK P:=
      Finset.le_sup (f:=fun j=>loss (P j)) (Finset.mem_univ k)
    have hb:=he k G H s C ε hs hs1 hC hε hε1 hG hH hGQ
      (fun t ht=>(hGb t ht).zaH (Nat.add_le_add_left ho m))
      (hHb.zaH (Nat.add_le_add_left ho m)) t ht
    apply hb.mono_const
    calc
      _≤ E k * ε * C ^ 3 / s ^ zaK P:=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hs _)
          (pow_le_pow_of_le_one hs.le hs1 hl)
      _≤ _:=by
        gcongr
        exact Finset.single_le_sum (fun j _=>hE j) (Finset.mem_univ k)
end SR.JP.Perturbation
end
section
open scoped ContDiff BigOperators
namespace SR.JP.Perturbation
open WE
lemma zJY {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (X:RM.RField 4) (t:ℝ):
    zc5 P ε G X t=fun p=>(1 / 2:ℝ) •
      zmo P ε G (X ∘ pI) (X ∘ pI) t
        (pI.symm p):=by
  funext p k
  simp only [zc5,zmo,zA5,
    zuY,Pi.smul_apply,smul_eq_mul]
  simp_rw [mul_add,Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  ring
lemma zJX {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (X Y:RM.RField 4):
    zrL P ε G X Y=fun p=>
      (RM.zbA X Y p + RM.za7 Y p) +
      zmo P ε G (X ∘ pI) (Y ∘ pI) 0
        (pI.symm p) + zc5 P ε G Y 0 p:=by
  funext p k
  simp only [zrL,zmo,zA5,
    zuY,Pi.add_apply]
  congr 1
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  ring
lemma Zr3 {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (X:RM.RField 4):
    zmF P ε G X=
      zPU P ε G (X ∘ pI) 0 ∘ pI.symm:=rfl
lemma zUl {n:ℕ} {U:Set Base} {Q:Set LowJet}
    (hU:IsOpen U) (hQ:IsCompact Q)
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k l,(P k l).zam Set.univ)
    (m:ℕ) (B:ℝ) (hB:1≤ B):
    ∃ E:ℝ,0≤ E∧ ∀ (G:Base→ Space) (X Y:RM.RField 4)
      (s ε C D:ℝ),0 < s→ s≤ 1→ 0≤ ε→ ε≤ 1→ 0 < C→ 0 < D→
      ContDiff ℝ ∞ G→ ContDiff ℝ ∞ X→ ContDiff ℝ ∞ Y→
      Set.MapsTo (lowJet G) U Q→ WB U s (m + zat P) B (lowJet G)→
      SR.WE.WB Set.univ s (m + zat P) C X→
      SR.WE.WB Set.univ s (m + zat P) D Y→
        WB (pI.symm ⁻¹' U) s m (E * ε * C * D / s ^ zaK P)
          (zmo P ε G (X ∘ pI)
            (Y ∘ pI) 0 ∘ pI.symm):=by
  obtain ⟨E,hE,he⟩:=ZUB hU hQ P hP m B hB
  refine ⟨E,hE,?_⟩
  intro G X Y s ε C D hs hs1 hε hε1 hC hD hG hX hY hGQ hGb hXb hYb
  have hx:=zeF pI hX hXb
  have hy:=zeF pI hY hYb
  have hb:=he G (X ∘ pI) (Y ∘ pI)
    s ε C D hs hs1 hε hε1 hC hD hG (hX.comp pI.contDiff)
    (hY.comp pI.contDiff) hGQ hGb
    (fun j hj p hp=>by
      simpa only [iteratedFDerivWithin_of_isOpen j hU hp,iteratedFDerivWithin_univ]
        using hx j hj p (Set.mem_univ p))
    (fun j hj p hp=>by
      simpa only [iteratedFDerivWithin_of_isOpen j hU hp,iteratedFDerivWithin_univ]
        using hy j hj p (Set.mem_univ p)) 0 (by constructor <;> norm_num)
  exact zyh pI.symm hU
    (zq7 hP hG (hX.comp pI.contDiff)
      (hY.comp pI.contDiff) ε 0) hb
lemma Zr2 {n:ℕ} {U:Set Base} {Q:Set LowJet}
    (hU:IsOpen U) (hQ:IsCompact Q)
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k l,(P k l).zam Set.univ)
    (m:ℕ) (B:ℝ) (hB:1≤ B):
    ∃ E:ℝ,0≤ E∧ ∀ (G:Base→ Space) (X:RM.RField 4)
      (s ε C:ℝ),0 < s→ s≤ 1→ 0≤ ε→ ε≤ 1→ 0 < C→
      ContDiff ℝ ∞ G→ ContDiff ℝ ∞ X→
      (∀ t∈ Set.Icc (0:ℝ) 1,Set.MapsTo
        (lowJet (fun p=>G p + t • X (pI p))) U Q)→
      (∀ t∈ Set.Icc (0:ℝ) 1,WB U s (m + zat P) B
        (lowJet (fun p=>G p + t • X (pI p))))→
      SR.WE.WB Set.univ s (m + zat P) C X→
        WB (pI.symm ⁻¹' U) s m
          (E * ε * C ^ 3 / s ^ zaK P) (zmF P ε G X):=by
  obtain ⟨E,hE,he⟩:=ZUH hU hQ P hP m B hB
  refine ⟨E,hE,?_⟩
  intro G X s ε C hs hs1 hε hε1 hC hG hX hGQ hGb hXb
  have hx:=zeF pI hX hXb
  have hb:=he G (X ∘ pI) s ε C hs hs1 hε hε1 hC hG
    (hX.comp pI.contDiff) hGQ hGb
    (fun j hj p hp=>by
      simpa only [iteratedFDerivWithin_of_isOpen j hU hp,iteratedFDerivWithin_univ]
        using hx j hj p (Set.mem_univ p)) 0 (by constructor <;> norm_num)
  rw [Zr3]
  exact zyh pI.symm hU
    (zBQ hP hG (hX.comp pI.contDiff) ε 0) hb
end SR.JP.Perturbation
end
section
namespace SR.JP.Perturbation
lemma ZcS {E ε A B δ τ:ℝ} {p:ℕ}
    (hE:0≤ E) (_hε:0≤ ε) (hA:0≤ A) (hB:0≤ B)
    (hδ:0≤ δ) (hτ:0 < τ) (hτ1:τ≤ 1) (hsmall:ε / τ ^ p≤ 1):
    E * ε * (A * δ * τ) * (B * δ ^ 2) / τ ^ p≤ E * A * B * (δ ^ 3 / τ):=by
  have hτ2:τ ^ 2≤ 1:=pow_le_one₀ hτ.le hτ1
  calc
    _=(E * A * B * (δ ^ 3 / τ)) * ((ε / τ ^ p) * τ ^ 2):=by field_simp
    _≤ (E * A * B * (δ ^ 3 / τ)) * 1:=by gcongr; exact (mul_le_of_le_one_left (sq_nonneg τ) hsmall).trans hτ2
    _=_:=mul_one _
lemma ZcV {E ε B δ τ:ℝ} {p:ℕ}
    (hE:0≤ E) (_hε:0≤ ε) (_hB:0≤ B) (hδ:0≤ δ)
    (hτ:0 < τ) (hτ1:τ≤ 1) (hδτ:δ≤ τ) (hsmall:ε / τ ^ p≤ 1):
    E * ε * (B * δ ^ 2) * (B * δ ^ 2) / τ ^ p≤ E * B ^ 2 * (δ ^ 3 / τ):=by
  have hδ1:δ≤ 1:=hδτ.trans hτ1
  have hdt:δ * τ≤ 1:=(mul_le_of_le_one_left hτ.le hδ1).trans hτ1
  calc
    _=(E * B ^ 2 * (δ ^ 3 / τ)) * ((ε / τ ^ p) * (δ * τ)):=by field_simp
    _≤ (E * B ^ 2 * (δ ^ 3 / τ)) * 1:=by gcongr; exact (mul_le_of_le_one_left (mul_nonneg hδ hτ.le) hsmall).trans hdt
    _=_:=mul_one _
lemma ZJ0 {E ε A δ τ:ℝ} {p:ℕ}
    (hE:0≤ E) (_hε:0≤ ε) (hA:0≤ A) (hδ:0≤ δ)
    (hτ:0 < τ) (hτ1:τ≤ 1) (hsmall:ε / τ ^ p≤ 1):
    E * ε * (A * δ * τ) ^ 3 / τ ^ p≤ E * A ^ 3 * (δ ^ 3 / τ):=by
  have hτ4:τ ^ 4≤ 1:=pow_le_one₀ hτ.le hτ1
  calc
    _=(E * A ^ 3 * (δ ^ 3 / τ)) * ((ε / τ ^ p) * τ ^ 4):=by field_simp
    _≤ (E * A ^ 3 * (δ ^ 3 / τ)) * 1:=by gcongr; exact (mul_le_of_le_one_left (pow_nonneg hτ.le _) hsmall).trans hτ4
    _=_:=mul_one _
end SR.JP.Perturbation
end
section
open scoped ContDiff BigOperators
namespace SR.JP.Perturbation
open WE
lemma zwg {n:ℕ} {P:Fin 3→ Fin n→ Expression}
    (hP: ∀ k l,(P k l).zam Set.univ) {G:Base→ Space}
    {X:RM.RField 4} (hG:ContDiff ℝ ∞ G) (hX:ContDiff ℝ ∞ X) (ε t:ℝ):
    ContDiff ℝ ∞ (zc5 P ε G X t):=by
  rw [zJY]
  exact ((zq7 hP hG (hX.comp pI.contDiff)
    (hX.comp pI.contDiff) ε t).comp
    pI.symm.contDiff).const_smul (1 / 2:ℝ)
lemma ZQf {n:ℕ} {U:Set Base} {Q:Set LowJet}
    (hU:IsOpen U) (hQ:IsCompact Q)
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k l,(P k l).zam Set.univ)
    (m:ℕ) (B₀:ℝ) (hB₀:1≤ B₀):
    ∃ E:ℝ,0≤ E∧ ∀ (G:Base→ Space) (X Y:RM.RField 4)
      (τ ε δ A B:ℝ),0 < τ→ τ≤ 1→ 0≤ ε→ ε≤ 1→ 0 < δ→ δ≤ τ→
      0 < A→ 0 < B→ ε / τ ^ zaK P≤ 1→
      ContDiff ℝ ∞ G→ ContDiff ℝ ∞ X→ ContDiff ℝ ∞ Y→
      Set.MapsTo (lowJet G) U Q→ WB U τ (m + zat P) B₀ (lowJet G)→
      SR.WE.WB Set.univ τ (m + zat P + 1) (A * δ * τ) X→
      SR.WE.WB Set.univ τ (m + zat P + 1) (B * δ ^ 2) Y→
      WB (pI.symm ⁻¹' U) τ m
        ((4 * 2 ^ m * (2 * A * B + B ^ 2) + E * (A * B + B ^ 2)) * (δ ^ 3 / τ))
        (zrL P ε G X Y):=by
  obtain ⟨E,hE,he⟩:=zUl hU hQ P hP m B₀ hB₀
  refine ⟨E,hE,?_⟩
  intro G X Y τ ε δ A B hτ hτ1 hε hε1 hδ hδτ hA hB hsmall hG hX hY hGQ hGb hXb hYb
  let V:=pI.symm ⁻¹' U
  have hV:IsOpen V:=hU.preimage pI.symm.continuous
  have hX0:=hXb.zaH (show m + zat P≤ m + zat P + 1 by omega)
  have hY0:=hYb.zaH (show m + zat P≤ m + zat P + 1 by omega)
  have hc:=he G X Y τ ε (A * δ * τ) (B * δ ^ 2) hτ hτ1 hε hε1
    (by positivity) (by positivity) hG hX hY hGQ hGb hX0 hY0
  have hcc:=hc.mono_const (ZcS hE hε hA.le hB.le hδ.le hτ hτ1 hsmall)
  have hy:=he G Y Y τ ε (B * δ ^ 2) (B * δ ^ 2) hτ hτ1 hε hε1
    (by positivity) (by positivity) hG hY hY hGQ hGb hY0 hY0
  have hyy:=hy.mono_const (ZcV hE hε hB.le hδ.le hτ hτ1 hδτ hsmall)
  have hsYY:ContDiffOn ℝ ∞ (zmo P ε G (Y ∘ pI)
      (Y ∘ pI) 0 ∘ pI.symm) V:=((zq7 hP hG (hY.comp pI.contDiff)
    (hY.comp pI.contDiff) ε 0).comp pI.symm.contDiff).contDiffOn
  have hyhalf:=hyy.const_smul hV.uniqueDiffOn hsYY (1 / 2:ℝ)
  have hys:WB V τ m (E * B ^ 2 * (δ ^ 3 / τ))
      (zc5 P ε G Y 0):=by
    rw [zJY]
    apply hyhalf.mono_const
    norm_num only [abs_of_pos (by norm_num:(0:ℝ) < 1 / 2)]
    exact mul_le_of_le_one_left (by positivity) (by norm_num)
  have hm:=RM.zB9 (n:=4) (m:=m) isOpen_univ hτ hδ.le hδτ hA.le hB.le
    hX.contDiffOn hY.contDiffOn (hXb.zaH (by omega)) (hYb.zaH (by omega))
  have hsmetric:ContDiffOn ℝ ∞ (fun p=>RM.zbA X Y p +
      RM.za7 Y p) V:=
    (RM.zgJ hV hX.contDiffOn hY.contDiffOn).add
      (RM.zlg hV hY.contDiffOn)
  have hscross:ContDiffOn ℝ ∞ (zmo P ε G (X ∘ pI)
      (Y ∘ pI) 0 ∘ pI.symm) V:=((zq7 hP hG (hX.comp pI.contDiff)
    (hY.comp pI.contDiff) ε 0).comp pI.symm.contDiff).contDiffOn
  have hmV:=hm.zcr hV
  have hadd:=(hmV.add hV.uniqueDiffOn hτ.le hsmetric hscross hcc).add hV.uniqueDiffOn hτ.le
    (hsmetric.add hscross) (zwg hP hG hY ε 0).contDiffOn hys
  rw [zJX]
  convert hadd using 1 <;> first | rfl | ring
lemma Zfk {n:ℕ} {U:Set Base} {Q:Set LowJet}
    (hU:IsOpen U) (hQ:IsCompact Q)
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k l,(P k l).zam Set.univ)
    (m:ℕ) (B₀:ℝ) (hB₀:1≤ B₀):
    ∃ E:ℝ,0≤ E∧ ∀ (G:Base→ Space) (X:RM.RField 4)
      (τ ε δ A:ℝ),0 < τ→ τ≤ 1→ 0≤ ε→ ε≤ 1→ 0 < δ→ 0 < A→
      ε / τ ^ zaK P≤ 1→ ContDiff ℝ ∞ G→ ContDiff ℝ ∞ X→
      (∀ t∈ Set.Icc (0:ℝ) 1,Set.MapsTo
        (lowJet (fun p=>G p + t • X (pI p))) U Q)→
      (∀ t∈ Set.Icc (0:ℝ) 1,WB U τ (m + zat P) B₀
        (lowJet (fun p=>G p + t • X (pI p))))→
      SR.WE.WB Set.univ τ (m + zat P) (A * δ * τ) X→
      WB (pI.symm ⁻¹' U) τ m
        (E * A ^ 3 * (δ ^ 3 / τ)) (zmF P ε G X):=by
  obtain ⟨E,hE,he⟩:=Zr2 hU hQ P hP m B₀ hB₀
  refine ⟨E,hE,?_⟩
  intro G X τ ε δ A hτ hτ1 hε hε1 hδ hA hsmall hG hX hGQ hGb hXb
  exact (he G X τ ε (A * δ * τ) hτ hτ1 hε hε1 (by positivity) hG hX hGQ hGb hXb).mono_const
    (ZJ0 hE hε hA.le hδ.le hτ hτ1 hsmall)
end SR.JP.Perturbation
end
section
open scoped ContDiff
namespace SR.JP.Perturbation
open WE
lemma zLm {X Y:RM.RField 4}
    (hX:ContDiff ℝ ∞ X) (hY:ContDiff ℝ ∞ Y)
    {τ δ A B:ℝ} {m:ℕ} (hτ:0 < τ) (hδ:0≤ δ) (hδτ:δ≤ τ) (hB:0≤ B)
    (hXb:SR.WE.WB Set.univ τ m (A * δ * τ) X)
    (hYb:SR.WE.WB Set.univ τ m (B * δ ^ 2) Y):
    SR.WE.WB Set.univ τ m ((A + B) * δ * τ) (X + Y):=by
  have hb:=hXb.add isOpen_univ.uniqueDiffOn hτ.le hX.contDiffOn hY.contDiffOn hYb
  apply hb.mono_const
  calc
    _≤ A * δ * τ + B * (δ * τ):=by
      gcongr
      nlinarith
    _=_:=by ring
lemma XkN {U:Set Base} (hU:IsOpen U)
    {G:Base→ Space} {X Y:RM.RField 4}
    (hG:ContDiff ℝ ∞ G) (hX:ContDiff ℝ ∞ X) (hY:ContDiff ℝ ∞ Y)
    {τ δ A B B₀:ℝ} {m:ℕ} (hτ:0 < τ) (hτ1:τ≤ 1)
    (hδ:0≤ δ) (hδτ:δ≤ τ) (hA:0≤ A) (hB:0≤ B)
    (hGb:WB U τ m B₀ (lowJet G))
    (hXb:SR.WE.WB Set.univ τ (m + 2) (A * δ * τ) X)
    (hYb:SR.WE.WB Set.univ τ (m + 2) (B * δ ^ 2) Y):
    ∀ t∈ Set.Icc (0:ℝ) 1,WB U τ m (B₀ + A + B)
      (lowJet (fun p=>G p + t • (X + Y) (pI p))):=by
  have hs:=zLm hX hY hτ hδ hδτ hB hXb hYb
  have hsource:=(zeF pI (hX.add hY) hs).zcr hU
  intro t ht
  have hb:=zZ0 hU hG ((hX.add hY).comp pI.contDiff)
    hτ hτ1 (by positivity:0≤ (A + B) * δ * τ) hGb hsource ht
  apply hb.mono_const
  have he:(A + B) * δ * τ / τ ^ 2=(A + B) * (δ / τ):=by field_simp
  rw [he]
  have hratio:δ / τ≤ 1:=(div_le_one hτ).2 hδτ
  have hh:=mul_le_of_le_one_right (add_nonneg hA hB) hratio
  linarith
lemma XkO {Q O:Set LowJet}
    (hQ:IsCompact Q) (hO:IsOpen O) (hQO:Q ⊆ O):
    ∃ (ρ:ℝ) (Q':Set LowJet),0 < ρ∧IsCompact Q'∧Q ⊆ Q'∧Q' ⊆ O∧
      ∀ {U:Set Base},IsOpen U→ ∀ {G:Base→ Space} {X Y:RM.RField 4},
      ContDiff ℝ ∞ G→ ContDiff ℝ ∞ X→ ContDiff ℝ ∞ Y→ Set.MapsTo (lowJet G) U Q→
      ∀ {τ δ A B:ℝ},0 < τ→ τ≤ 1→ 0≤ δ→ δ≤ τ→ 0≤ A→ 0≤ B→
      (A + B) * (δ / τ)≤ ρ→
      SR.WE.WB Set.univ τ 2 (A * δ * τ) X→
      SR.WE.WB Set.univ τ 2 (B * δ ^ 2) Y→
      ∀ t∈ Set.Icc (0:ℝ) 1,Set.MapsTo
        (lowJet (fun p=>G p + t • (X + Y) (pI p))) U Q':=by
  obtain ⟨ρ,Q',hρ,hQ',hQQ',hQ'O,hm⟩:=zKT hQ hO hQO
  refine ⟨ρ,Q',hρ,hQ',hQQ',hQ'O,?_⟩
  intro U hU G X Y hG hX hY hGQ τ δ A B hτ hτ1 hδ hδτ hA hB hsmall hXb hYb t ht
  have hs:=zLm hX hY hτ hδ hδτ hB hXb hYb
  have hsource:=(zeF pI (hX.add hY) hs).zcr hU
  apply hm hU hG ((hX.add hY).comp pI.contDiff) hGQ hτ hτ1
    (by positivity:0≤ (A + B) * δ * τ) _ hsource t ht
  convert hsmall using 1
  field_simp
end SR.JP.Perturbation
end
section
open Set
open scoped ContDiff BigOperators
namespace SR.JP.Perturbation
open WE RM
lemma zJL {n:ℕ}
    {P:Fin 3→ Fin n→ Expression} (hP: ∀ k l,(P k l).zam univ)
    {G:Base→ Space} {X:RField 4} (hG:ContDiff ℝ ∞ G)
    (hX:ContDiff ℝ ∞ X) (ε:ℝ):
    ContDiff ℝ ∞ (zcU P ε G X):=by
  apply (contDiffOn_univ.mp (zgJ isOpen_univ
    (hG.comp pI.symm.contDiff).contDiffOn hX.contDiffOn)).add
  apply contDiff_pi.mpr
  intro k
  change ContDiff ℝ ∞ (fun p=> ∑ l,ε^(l.val+1) *
    (P k l).variation G (X ∘ pI) (pI.symm p,0))
  apply ContDiff.sum
  intro l _
  apply contDiff_const.mul
  have hs:=(P k l).zra (U:=univ) isOpen_univ hG
    (hX.comp pI.contDiff) (fun _ _=>mem_univ _) (hP k l)
  have hs':ContDiff ℝ ∞ ((P k l).variation G (X ∘ pI)):=by
    apply contDiffOn_univ.mp
    simpa only [univ_prod_univ] using hs
  exact hs'.comp (pI.symm.contDiff.prodMk contDiff_const)
lemma zSG {n:ℕ} {ι:Type*} [Fintype ι]
    {P:Fin 3→ Fin n→ Expression} (hP: ∀ k l,(P k l).zam univ)
    {G:Base→ Space} {φ:ι→ Base→ ℝ} {H:ι→ Base→ Fin 4→ ℂ}
    (hG:ContDiff ℝ ∞ G) (hφ: ∀ i,ContDiff ℝ ∞ (φ i))
    (hH: ∀ i,ContDiff ℝ ∞ (H i)) (ε τ:ℝ):
    ContDiff ℝ ∞ (zhe P ε G φ H τ 0):=by
  have hs:ContDiff ℝ ∞ (RM.zfC τ
      (fun i=>zaB (φ i)) (fun i=>zcM (H i))):=by
    apply contDiffOn_univ.mp
    apply ContDiffOn.sum
    intro i _
    apply contDiffOn_pi.mpr
    intro k
    exact zav.zrE
      (zav.zoK isOpen_univ
        ((hφ i).comp pI.symm.contDiff).contDiffOn
        ((hH i).comp pI.symm.contDiff).contDiffOn τ _)
      (zav.zoK isOpen_univ
        ((hφ i).comp pI.symm.contDiff).contDiffOn
        ((hH i).comp pI.symm.contDiff).contDiffOn τ _)
  apply hs.add
  apply contDiff_pi.mpr
  intro k
  apply ContDiff.sum
  intro i _
  exact (contDiffOn_univ.mp (zF8 isOpen_univ (hP k)
    hG (hφ i) (hH i) (fun _ _=>mem_univ _) ε τ 0)).comp
      pI.symm.contDiff
lemma ZrW {n:ℕ}
    {P:Fin 3→ Fin n→ Expression} (hP: ∀ k l,(P k l).zam univ)
    {G:Base→ Space} {X Y:RField 4} (hG:ContDiff ℝ ∞ G)
    (hX:ContDiff ℝ ∞ X) (hY:ContDiff ℝ ∞ Y) (ε:ℝ):
    ContDiff ℝ ∞ (zrL P ε G X Y):=by
  rw [zJX]
  exact (((contDiffOn_univ.mp (zgJ isOpen_univ
    hX.contDiffOn hY.contDiffOn)).add
    (contDiffOn_univ.mp (zlg isOpen_univ hY.contDiffOn))).add
    ((zq7 hP hG (hX.comp pI.contDiff)
      (hY.comp pI.contDiff) ε 0).comp
      pI.symm.contDiff)).add
    (zwg hP hG hY ε 0)
lemma Xvg {n:ℕ} {ι:Type*} [Fintype ι] [DecidableEq ι]
    {D:Set Base} {Q:Set LowJet} (hD:IsOpen D) (hQ:IsCompact Q)
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k l,(P k l).zam univ)
    (m:ℕ) (B₀ A B:ℝ) (hB₀:1≤ B₀) (hA:0 < A) (hB:0 < B):
    ∃ C:ℝ,0≤ C∧ ∀ (G:Base→ Space) (φ:ι→ Base→ ℝ)
      (H:ι→ Base→ Fin 4→ ℂ) (Y:RField 4) (T:SM.Base→ zae.Tensor),
      ContDiff ℝ ∞ G→ (∀ i,ContDiff ℝ ∞ (φ i))→
      (∀ i,ContDiff ℝ ∞ (H i))→ ContDiff ℝ ∞ Y→ ContDiff ℝ ∞ T→
      ∀ (τ ε δ η F E M:ℝ) (q:ℕ),
      0 < τ→ τ≤ 1→ 0≤ ε→ ε≤ 1→ 0 < δ→ δ≤ τ→ 0≤ η→
      0≤ F→ 0≤ E→ 0≤ M→ ε/τ^zaK P≤ 1→
      let X:=zav.zew τ (fun i=>zaB (φ i))
        (fun i=>zcM (H i))
      MapsTo (lowJet G) D Q→ WB D τ (m+zat P) B₀ (lowJet G)→
      (∀ t∈ Icc (0:ℝ) 1,MapsTo
        (lowJet (fun p=>G p+t • (X+Y) (pI p))) D Q)→
      (∀ t∈ Icc (0:ℝ) 1,WB D τ (m+zat P) B₀
        (lowJet (fun p=>G p+t • (X+Y) (pI p))))→
      SR.WE.WB univ τ (m+zat P+1) (A*δ*τ) X→
      SR.WE.WB univ τ (m+zat P+1) (B*δ^2) Y→
      WB (pI.symm ⁻¹' D) τ m
        (F*(δ*τ)*η^(q+1)) (zcU P ε G X)→
      WB (pI.symm ⁻¹' D) τ m
        (E*δ^2*η^(q+1))
        (zcU P ε G Y+zrx P ε G φ H τ)→
      WB (pI.symm ⁻¹' D) τ m
        (M*δ^2*η^(q+1)) (zhe P ε G φ H τ 0-T)→
      WB (pI.symm ⁻¹' D) τ m
        ((F+E+M+C)*(δ*η^(q+1)+δ^3/τ))
        (zfk P ε (fun p=>G p+(X+Y) (pI p))-
          zfk P ε G-T):=by
  obtain ⟨C₁,hC₁,h₁⟩:=ZQf hD hQ P hP m B₀ hB₀
  obtain ⟨C₂,hC₂,h₂⟩:=Zfk hD hQ P hP m B₀ hB₀
  let C:=4*2^m*(2*A*B+B^2)+C₁*(A*B+B^2)+C₂*(A+B)^3
  have hC:0≤ C:=by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro G φ H Y T hG hφ hH hY hT τ ε δ η F E M q
    hτ hτ1 hε hε1 hδ hδτ hη hF hE hM hsmall X hGQ hGb hseg hsegb hXb hYb hlin hforced hmean
  have hX:ContDiff ℝ ∞ X:=by
    apply ContDiff.sum
    intro i _
    exact contDiffOn_univ.mp (zjq
      ((hφ i).comp pI.symm.contDiff).contDiffOn
      ((hH i).comp pI.symm.contDiff).contDiffOn τ)
  let V:=pI.symm ⁻¹' D
  have hV:IsOpen V:=hD.preimage pI.symm.continuous
  have hsmX:=zJL hP hG hX ε
  have hsmY:=zJL hP hG hY ε
  have hsmMean:=zSG hP hG hφ hH ε τ
  have hsmNonzero:ContDiff ℝ ∞ (zrx P ε G φ H τ):=by
    have he:=zI4 P ε G φ H hφ hH τ 0
    have hs:=((contDiffOn_univ.mp (zlg isOpen_univ hX.contDiffOn)).add
      (zwg hP hG hX ε 0)).sub hsmMean
    have heq:zrx P ε G φ H τ=
        (za7 X + zc5 P ε G X 0) -
          zhe P ε G φ H τ 0:=by
      ext p k
      have hh:=congrArg (fun f=>f p k) he
      change za7 X p k + zc5 P ε G X 0 p k=
        zhe P ε G φ H τ 0 p k +
          zrx P ε G φ H τ p k at hh
      change zrx P ε G φ H τ p k=
        za7 X p k + zc5 P ε G X 0 p k -
          zhe P ε G φ H τ 0 p k
      linarith only [hh]
    rw [heq]
    exact hs
  have hint:=h₁ G X Y τ ε δ A B hτ hτ1 hε hε1 hδ hδτ hA hB hsmall
    hG hX hY hGQ hGb hXb hYb
  have hsum:=zLm hX hY hτ hδ.le hδτ hB.le hXb hYb
  have htaylor:=h₂ G (X+Y) τ ε δ (A+B) hτ hτ1 hε hε1 hδ
    (add_pos hA hB) hsmall hG (hX.add hY) hseg hsegb (hsum.zaH (by omega))
  have hsInt:=ZrW hP hG hX hY ε
  have hsTaylor:ContDiff ℝ ∞ (zmF P ε G (X+Y)):=
    (zBQ hP hG
      ((hX.add hY).comp pI.contDiff) ε 0).comp
      pI.symm.contDiff
  have hb:=(((hlin.add hV.uniqueDiffOn hτ.le hsmX.contDiffOn
    (hsmY.add hsmNonzero).contDiffOn hforced).add hV.uniqueDiffOn hτ.le
      (hsmX.add (hsmY.add hsmNonzero)).contDiffOn (hsmMean.sub hT).contDiffOn hmean).add
      hV.uniqueDiffOn hτ.le ((hsmX.add (hsmY.add hsmNonzero)).add (hsmMean.sub hT)).contDiffOn
      hsInt.contDiffOn hint).add hV.uniqueDiffOn hτ.le
      (((hsmX.add (hsmY.add hsmNonzero)).add (hsmMean.sub hT)).add hsInt).contDiffOn
      hsTaylor.contDiffOn htaylor
  have hi:=Zzy P ε hG φ H hφ hH τ hY T
  have hb':=hb.congr (fun p _=>congrFun hi p)
  apply hb'.mono_const
  have hd1:δ≤ 1:=hδτ.trans hτ1
  have hdt:δ*τ≤ δ:=mul_le_of_le_one_right hδ.le hτ1
  have hd2:δ^2≤ δ:=by nlinarith
  have hp:0≤ η^(q+1):=pow_nonneg hη _
  have hx:0≤ δ^3/τ:=by positivity
  have hf:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdt hF) hp
  have he:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd2 hE) hp
  have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd2 hM) hp
  change _≤ (F+E+M+C)*(δ*η^(q+1)+δ^3/τ)
  dsimp [C]
  nlinarith [mul_nonneg (add_nonneg (add_nonneg hF hE) hM) hx,
    mul_nonneg hC (mul_nonneg hδ.le hp)]
end SR.JP.Perturbation
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae
local instance Xxr:NormedAddCommGroup TF:=inferInstance
local instance Xxs:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xxp: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xxq: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xxt (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xxu (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZVE
    {n:A.centers→ ℕ} {mQ:ℕ}
    (Pglobal: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression)
    (P:A.centers→ Fin 3→ Fin mQ→ Expression)
    (hP: ∀ i k l,(P i k l).zam univ)
    (hrep:A.zow Pglobal P)
    (p: ∀ i,Fin 3→ zc7 (P i)) {ρ R:ℝ} (hρ:0 < ρ)
    (r:A.centers→ ℝ) (reference:A.centers→ SM.Base→ Tensor)
    (q m:ℕ) (C:ℝ) (hC:0≤ C):
    let N:=Finset.univ.sup (fun i:A.centers=>zau.za0 (P:=P i) q m)
    ∃ B:ℝ,1≤ B∧ ∀ (F:M→ Space) (_hF:ContMDiff pM sM ∞ F)
      {ε τ η:ℝ} {s:ℝ≥0}
      (d: ∀ i,zcs (P i) ε τ s (r i) ρ R (reference i)),
      (∀ i,(d i).G=A.zaj i F)→
      (∀ i,(d i).Fits (p i))→ 0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ 0≤ ε→ 0≤ η→ η≤ 1→
      (∀ i,τ/s + ε/τ^zaK (P i)≤ η)→
      (∀ i j,(zad ((d i).support j):Set SM.Base) ⊆
        (zad (A.zan i):Set SM.Base))→
      ∀ δ:ℝ,0≤ δ→ ∀ u: ∀ x:M,CT x,
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (u x))→
      (∀ i,zbx.zaW univ (reference i) (r i) (A.zaw i u))→
      A.TW s N C u→
      A.TW τ m (B*(δ*τ)*η^(q+1))
        (zbN F (sC.symm ∘ A.zid d hρ δ q u)+
          A.zdP Pglobal ε F
            (sC.symm ∘ A.zid d hρ δ q u)):=by
  classical
  dsimp only
  let N:=Finset.univ.sup (fun i:A.centers=>zau.za0 (P:=P i) q m)
  choose D hD hread using fun i:A.centers=>A.zq6 i
    (zau.za0 (P:=P i) q m)
  let C':=fun i=>max 1 (D i*C)
  choose B E hB hE hfree using fun i:A.centers=>
    zP7 (R:=R) (r:=r i) (reference:=reference i) (p i) hρ q m (C' i)
  let S:=1 + ∑ i:A.centers,E i
  have hS (i:A.centers):E i≤ S:=by
    have hh:=Finset.single_le_sum (s:=(Finset.univ:Finset A.centers))
      (f:=E) (fun i _=>zero_le_one.trans (hE i)) (Finset.mem_univ i)
    change E i≤ 1 + ∑ i:A.centers,E i
    linarith
  have hS0:0≤ S:=by
    have hh:0≤ ∑ i:A.centers,E i:=Finset.sum_nonneg (fun i _=>zero_le_one.trans (hE i))
    change 0≤ 1 + ∑ i:A.centers,E i
    linarith
  obtain ⟨D₀,hD₀,hrestore⟩:=A.zk3 m
  refine ⟨max 1 (D₀*S),le_max_left _ _,?_⟩
  intro F hF ε τ η s d hG hd hτ hs hτs hs1 hε hη hη1 hηle hK δ hδ u hu hball hbu
  have hlocal (i:A.centers):WE.WB univ s
      (zau.za0 (P:=P i) q m) (C' i) (A.zaw i u):=by
    have horder:zau.za0 (P:=P i) q m≤ N:=Finset.le_sup
      (f:=fun i:A.centers=>zau.za0 (P:=P i) q m)
      (Finset.mem_univ i)
    have hbu':A.TW s (zau.za0 (P:=P i) q m) C u:=
      fun k=>(hbu k).zaH horder
    exact (hread i u s C hs hs1 hC hu hbu').mono_const (le_max_right _ _)
  let f:=fun i=>zgX (d i).data hρ δ q (A.zaw i u)
  have hf (i:A.centers):ContDiff ℝ ∞ (f i):=
    (zoA (d i).data hρ δ q (A.zaw i u)).1
  have hsp (i:A.centers):tsupport (f i) ⊆
      (zad (A.zan i):Set SM.Base):=by
    intro x hx
    obtain ⟨j,hj⟩:=mem_iUnion.mp
      ((zoA (d i).data hρ δ q (A.zaw i u)).2 hx)
    exact hK i j hj
  have hres (i:A.centers):WE.WB univ τ m
      (S*(δ*τ)*η^(q+1))
      (zcU (P i) ε (A.zaj i F) (f i)):=by
    have hh:=(hfree i (d i).data (hd i) hτ hs hτs hs1 hε
      ((hηle i).trans hη1) δ hδ
      (A.zaw i u) (zero_le_one.trans (le_max_left _ _))
      (A.zkg i hu) (hball i) (hlocal i)).2
    change WE.WB univ τ m
      (E i*(δ*τ)*(τ/s+ε/τ^zaK (P i))^(q+1))
      (zcU (P i) ε (d i).G (f i)) at hh
    rw [hG i] at hh
    apply hh.mono_const
    have hlocalη:0≤ τ/s+ε/τ^zaK (P i):=
      add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hS i) (mul_nonneg hδ hτ.le))
      (pow_le_pow_left₀ hlocalη (hηle i) _) (pow_nonneg hlocalη _)
      (mul_nonneg hS0 (mul_nonneg hδ hτ.le))
  change A.TW τ m _
    (zbN F (sC.symm ∘ A.zff f)+
      A.zdP Pglobal ε F (sC.symm ∘ A.zff f))
  rw [hrep F hF f hf hsp ε]
  have hh:=hrestore _ τ (S*(δ*τ)*η^(q+1)) hτ (hτs.trans hs1)
    (by positivity) (fun i=>zJL (hP i)
      (A.za3 i hF) (hf i) ε) hres
  intro i
  apply (hh i).mono_const
  calc
    D₀*(S*(δ*τ)*η^(q+1))=(D₀*S)*(δ*τ)*η^(q+1):=by ring
    _≤ _:=mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hδ hτ.le))
      (pow_nonneg hη _)
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae WE
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xyg:NormedAddCommGroup TF:=inferInstance
local instance Xyh:NormedSpace ℝ TF:=inferInstance
local instance Xye: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xyf: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xyi (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xyj (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zRr {n:A.centers→ ℕ}
    {P: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression}
    (hP: ∀ i k l,(P i k l).zam univ) {F X:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hX:ContMDiff pM sM ∞ X)
    (ε:ℝ):
    ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (A.zdP P ε F X p)):=by
  apply A.zmn
  intro i
  apply contDiff_pi.mpr
  intro k
  change ContDiff ℝ ∞ (fun p=> ∑ l,ε^(l.val+1) *
    (P i k l).variation (A.zaj i F)
      ((A.zaj i X ∘ pI.symm) ∘ pI)
      (pI.symm p,0))
  apply ContDiff.sum
  intro l _
  apply contDiff_const.mul
  have hs:=(P i k l).zra (U:=univ) isOpen_univ
    (A.za3 i hF)
    (((A.za3 i hX).comp pI.symm.contDiff).comp
      pI.contDiff) (fun _ _=>mem_univ _) (hP i k l)
  have hs':ContDiff ℝ ∞ ((P i k l).variation (A.zaj i F)
      ((A.zaj i X ∘ pI.symm) ∘ pI)):=by
    apply contDiffOn_univ.mp
    simpa only [univ_prod_univ] using hs
  exact hs'.comp (pI.symm.contDiff.prodMk contDiff_const)
lemma zH9 {n:A.centers→ ℕ}
    {P: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression}
    (hP: ∀ i k l,(P i k l).zam univ) {F X:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hX:ContMDiff pM sM ∞ X)
    (ε:ℝ):
    ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (A.zdq P ε F X p)):=
  A.zmn (fun i=>zwg (hP i)
    (A.za3 i hF)
    ((A.za3 i hX).comp pI.symm.contDiff) ε 0)
lemma ZkV {n:A.centers→ ℕ}
    {P: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression}
    (hP: ∀ i k l,(P i k l).zam univ) {F X:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hX:ContMDiff pM sM ∞ X)
    (ε:ℝ):
    ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (A.zpG P ε F X p)):=
  A.zmn (fun i=>
    (zBQ (hP i) (A.za3 i hF)
      (((A.za3 i hX).comp pI.symm.contDiff).comp
        pI.contDiff) ε 0).comp pI.symm.contDiff)
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae WE
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xxx:NormedAddCommGroup TF:=inferInstance
local instance Xxy:NormedSpace ℝ TF:=inferInstance
local instance Xxv: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xxw: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xxz (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XxA (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zk8 (m:ℕ) (A₀ B₀:ℝ)
    (hA:0≤ A₀) (hB:0≤ B₀):
    ∃ D:ℝ,0≤ D∧ ∀ {n:A.centers→ ℕ}
      (P: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression)
      (_hP: ∀ i k l,(P i k l).zam univ)
      (F U V:M→ Space),ContMDiff pM sM ∞ F→
      ContMDiff pM sM ∞ U→ ContMDiff pM sM ∞ V→
      ∀ (T H: ∀ p:M,CT p),
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun p=>TotalSpace.mk' TF p (T p))→
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun p=>TotalSpace.mk' TF p (H p))→
      ∀ (τ ε δ C₁ C₂ C₃ E₁ E₂:ℝ),0 < τ→ τ≤ 1→ 0≤ δ→ δ≤ τ→
      A.WB τ (m+1) (A₀*(δ*τ)) U→
      A.WB τ (m+1) (B₀*δ^2) V→
      A.TW τ m C₁
        (zbN F U+A.zdP P ε F U)→
      A.TW τ m C₂
        (zbN F V+A.zdP P ε F V+
          (zaA U+A.zdq P ε F U)-H)→
      A.TW τ m C₃ (H-T)→
      A.TW τ m (E₁*(δ^3/τ))
        (A.zdq P ε F (U+V)-A.zdq P ε F U)→
      A.TW τ m (E₂*(δ^3/τ)) (A.zpG P ε F (U+V))→
      A.TW τ m (C₁+C₂+C₃+(D+E₁+E₂)*(δ^3/τ))
        (A.zcK P ε (F+(U+V))-A.zcK P ε F-T):=by
  obtain ⟨D,hD,hd⟩:=A.zLt m A₀ B₀ hA hB
  refine ⟨D,hD,?_⟩
  intro n P hP F U V hF hU hV T H hT hH τ ε δ C₁ C₂ C₃ E₁ E₂
    hτ hτ1 hδ hδτ hbU hbV h₁ h₂ h₃ h₄ h₅
  have hUV:=hU.add hV
  have hLU:=(A.zn7 hF hU).add_section
    (A.zRr hP hF hU ε)
  have hLV:=(A.zn7 hF hV).add_section
    (A.zRr hP hF hV ε)
  have hQU:=(A.zgL hU).add_section
    (A.zH9 hP hF hU ε)
  have hs₂:=(hLV.add_section hQU).sub_section hH
  have hs₃:=hH.sub_section hT
  have hM:=(A.zn7 hU hV).add_section (A.zgL hV)
  have hPol:=(A.zH9 hP hF hUV ε).sub_section
    (A.zH9 hP hF hU ε)
  have hRem:=A.ZkV hP hF hUV ε
  have hb₁:=A.zia hLU hs₂ hτ.le h₁ h₂
  have hb₂:=A.zia (hLU.add_section hs₂) hs₃ hτ.le hb₁ h₃
  have hb₃:=A.zia ((hLU.add_section hs₂).add_section hs₃) hM hτ.le hb₂
    (hd τ δ hτ hτ1 hδ hδτ U V hU hV hbU hbV)
  have hb₄:=A.zia
    (((hLU.add_section hs₂).add_section hs₃).add_section hM) hPol hτ.le hb₃ h₄
  have hb₅:=A.zia
    ((((hLU.add_section hs₂).add_section hs₃).add_section hM).add_section hPol) hRem hτ.le hb₄ h₅
  have hlin:zbN F (U+V)=zbN F U+zbN F V:=by
    have hh:=zZD F ![U,V] (by
      intro j
      fin_cases j
      · exact hU
      · exact hV)
    convert hh using 1
    · simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
    · funext p
      simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Pi.add_apply]
  have herr:A.zcK P ε (F+(U+V))-A.zcK P ε F-T=
      (((((zbN F U+A.zdP P ε F U)+
        (zbN F V+A.zdP P ε F V+
          (zaA U+A.zdq P ε F U)-H))+(H-T))+
        (zbN U V+zaA V))+
        (A.zdq P ε F (U+V)-A.zdq P ε F U))+
        A.zpG P ε F (U+V):=by
    rw [A.Zlc P ε hF hUV,
      A.zRq P ε F hU hV,hlin,zwI hU hV]
    abel
  rw [herr]
  convert hb₅ using 1
  ring
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae WE
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XyE:NormedAddCommGroup TF:=inferInstance
local instance XyF:NormedSpace ℝ TF:=inferInstance
local instance XyC: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XyD: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XyG (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XyH (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZcT (i:A.centers)
    {U:Set JP.Base} (hU:IsOpen U)
    (houter:(chart (i:M)) '' tsupport (A.outer i) ⊆ U):
    ∃ (K:Compacts JP.Base) (χ:zah (F:=ℝ) K),
      tsupport (χ:JP.Base→ ℝ) ⊆ U∧
      ∀ p∈ tsupport (A.outer i),χ (chart (i:M) p)=1:=by
  let S:Set JP.Base:=(chart (i:M)) '' tsupport (A.outer i)
  have hS:IsCompact S:=(isClosed_tsupport (A.outer i)).isCompact.image_of_continuousOn
    ((chart (i:M)).continuousOn.mono (A.outer_support i))
  obtain ⟨V,hV,hSV,hVU,hVc⟩:=exists_open_between_and_isCompact_closure hS hU houter
  have hχex: ∃ χ:JP.Base→ ℝ,ContDiff ℝ (⊤ :ℕ∞) χ∧range χ ⊆ Icc 0 1∧
      Function.support χ=V∧ ∀ x,χ x=1↔x∈ S:=by
    obtain ⟨f₀,hf₀s,hf₀,hf₀r⟩:=hV.exists_contDiff_support_eq (n:=(⊤ :ℕ∞))
    obtain ⟨g₀,hg₀s,hg₀,hg₀r⟩:=hS.isClosed.isOpen_compl.exists_contDiff_support_eq (n:=(⊤ :ℕ∞))
    have hpos: ∀ x,f₀ x + g₀ x≠ 0:=fun x hx=>by
      have hf0:f₀ x=0:=by linarith [(hf₀r ⟨x,rfl⟩).1,(hg₀r ⟨x,rfl⟩).1]
      have hg0:g₀ x=0:=by linarith [(hf₀r ⟨x,rfl⟩).1,(hg₀r ⟨x,rfl⟩).1]
      have hnv:x ∉ V:=by rw [← hf₀s]; exact not_not.mpr hf0
      have hnk:x ∉ Sᶜ:=by rw [← hg₀s]; exact not_not.mpr hg0
      exact hnv (hSV (not_not.mp hnk))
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
        have hnk:x ∉ Sᶜ:=by rw [← hg₀s]; exact not_not.mpr hg0
        exact not_not.mp hnk
      · intro hx
        have hg0:g₀ x=0:=by by_contra h; exact (hg₀s ▸ h:x∈ Sᶜ) hx
        simp only [hg0,add_zero]
        exact div_self (by simpa [hg0] using hpos x)
  obtain ⟨χ,hχ,_,hχs,hχone⟩:=hχex
  let K:Compacts JP.Base:=⟨closure V,hVc⟩
  let χ':zah (F:=ℝ) K:=ContDiffMapSupportedIn.of_support_subset hχ
    (by rw [hχs]; exact subset_closure)
  refine ⟨K,χ',?_,?_⟩
  · change closure (Function.support χ) ⊆ U
    rw [hχs]
    exact hVU
  · intro p hp
    exact (hχone (chart (i:M) p)).mpr ⟨p,hp,rfl⟩
lemma Zlj {n:A.centers→ ℕ}
    (P: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression)
    (hP: ∀ i k l,(P i k l).zam univ)
    (U:A.centers→ Set JP.Base) (hU: ∀ i,IsOpen (U i))
    (houter: ∀ i:A.centers,(chart (i:M)) '' tsupport (A.outer i) ⊆ U i)
    (Q:A.centers→ Set LowJet) (hQ: ∀ i,IsCompact (Q i))
    (m:ℕ) (B:A.centers→ ℝ) (hB: ∀ i,1≤ B i):
    ∃ D:ℝ,0≤ D∧ ∀ (G:M→ Space),ContMDiff pM sM ∞ G→
      (∀ i,MapsTo (lowJet (A.zaj i G)) (U i) (Q i))→
      ∀ (s ε:ℝ),0 < s→ s≤ 1→ 0≤ ε→ ε≤ 1→
      (∀ i,WE.WB (U i) s (m + zat (P i)) (B i)
        (lowJet (A.zaj i G)))→
      A.TW s m
        (D * ε / s ^ (Finset.univ.sup fun i:A.centers=>zaK (P i)))
        (A.zen P ε G):=by
  classical
  choose K χ hχU hχone using fun i=>A.ZcT i (hU i) (houter i)
  choose C hC hc using fun i=>zUv (hQ i) (P i) (hP i)
    m (B i) (hB i)
  obtain ⟨D,hD,hd⟩:=A.zk3 m
  let N:A.centers→ ℝ:=fun i=>zal (K i) 1 m (χ i)
  have hN (i):0≤ N i:=apply_nonneg _ _
  let E:A.centers→ ℝ:=fun i=>2 ^ m * N i * C i
  have hE (i):0≤ E i:=mul_nonneg (mul_nonneg (by positivity) (hN i)) (hC i)
  let E₀:ℝ:= ∑ i,E i
  have hE₀:0≤ E₀:=Finset.sum_nonneg (fun i _=>hE i)
  let loss:ℕ:=Finset.univ.sup fun i:A.centers=>zaK (P i)
  refine ⟨D * E₀,mul_nonneg hD hE₀,?_⟩
  intro G hG hGQ s ε hs hs1 hε hε1 hb
  let f:A.centers→ SM.Base→ Tensor:=
    fun i=>zb5 (P i) ε (A.zaj i G) 0
  let ψ:A.centers→ SM.Base→ ℝ:=
    fun i=>(χ i) ∘ pI.symm
  let g:A.centers→ SM.Base→ Tensor:=fun i x=>ψ i x • f i x
  have hf (i):ContDiff ℝ ∞ (f i):=
    zwf (hP i) (A.za3 i hG) ε
  have hψ (i):ContDiff ℝ ∞ (ψ i):=(χ i).contDiff.comp pI.symm.contDiff
  have hg (i):ContDiff ℝ ∞ (g i):=(hψ i).smul (hf i)
  have hψsp (i):tsupport (ψ i) ⊆ pI.symm ⁻¹' U i:=by
    apply (show tsupport (ψ i) ⊆
      pI.symm ⁻¹' tsupport (χ i) from ?_).trans (preimage_mono (hχU i))
    apply closure_minimal _ ((isClosed_tsupport (χ i)).preimage
      pI.symm.continuous)
    intro x hx
    exact subset_tsupport (χ i) hx
  have hψb (i):WE.WB univ s m (N i) (ψ i):=
    zeF pI.symm (χ i).contDiff
      ((zdl (1:ℝ≥0) m (χ i)).zdg hs.le hs1)
  have hgb (i):WE.WB univ s m (E i * ε / s ^ zaK (P i)) (g i):=by
    let V:=pI.symm ⁻¹' U i
    have hV:IsOpen V:=(hU i).preimage pI.symm.continuous
    have hlocal:=(hψb i).zcr hV
    have hpoly:=hc i (U i) (hU i) (A.za3 i hG) (hGQ i)
      s ε hs hs1 hε hε1 (hb i)
    have hprod:=hlocal.smul_real hV.uniqueDiffOn hs.le (hN i)
      (div_nonneg (mul_nonneg (hC i) hε) (pow_nonneg hs.le _))
      (hψ i).contDiffOn (hf i).contDiffOn hpoly
    have heq:2 ^ m * N i * (C i * ε / s ^ zaK (P i))=
        E i * ε / s ^ zaK (P i):=by dsimp [E]; ring
    rw [heq] at hprod
    exact hprod.zeO hV
      ((tsupport_smul_subset_left (ψ i) (f i)).trans (hψsp i))
      (div_nonneg (mul_nonneg (hE i) hε) (pow_nonneg hs.le _))
  have hglobal (i):WE.WB univ s m (E₀ * ε / s ^ loss) (g i):=by
    apply (hgb i).mono_const
    have hEi:E i≤ E₀:=Finset.single_le_sum (fun j _=>hE j) (Finset.mem_univ i)
    calc
      E i * ε / s ^ zaK (P i)≤ E₀ * ε / s ^ zaK (P i):=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hEi hε) (pow_nonneg hs.le _)
      _≤ E₀ * ε / s ^ loss:=div_le_div_of_nonneg_left (mul_nonneg hE₀ hε)
        (pow_pos hs _) (pow_le_pow_of_le_one hs.le hs1
          (Finset.le_sup (f:=fun i:A.centers=>zaK (P i)) (Finset.mem_univ i)))
  have hout:=hd g s (E₀ * ε / s ^ loss) hs hs1
    (div_nonneg (mul_nonneg hE₀ hε) (pow_nonneg hs.le _)) hg hglobal
  have heq:A.zba g=A.zen P ε G:=by
    funext p
    apply Finset.sum_congr rfl
    intro i _
    by_cases hp:p∈ tsupport (A.outer i)
    · have hχp:=hχone i p hp
      change A.outer i p • (A.zap i).symmL ℝ p
          (zaU ((χ i) (pI.symm
            (pI (chart (i:M) p))) • f i
              (pI (chart (i:M) p))))=_
      simp only [LinearIsometryEquiv.symm_apply_apply,hχp,one_smul]
      rfl
    · have hz:A.outer i p=0:=image_eq_zero_of_notMem_tsupport hp
      simp only [zaL,hz,zero_smul]
  rw [heq] at hout
  convert hout using 1
  dsimp [loss]
  ring
lemma Zlk {n:A.centers→ ℕ}
    (P: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression)
    (hP: ∀ i k l,(P i k l).zam univ)
    (U:A.centers→ Set JP.Base) (hU: ∀ i,IsOpen (U i))
    (houter: ∀ i:A.centers,(chart (i:M)) '' tsupport (A.outer i) ⊆ U i)
    (Q:A.centers→ Set LowJet) (hQ: ∀ i,IsCompact (Q i))
    (B:A.centers→ ℕ→ ℝ) (hB: ∀ i m,1≤ B i m):
    ∃ D:ℕ→ ℝ,(∀ m,0≤ D m)∧
      ∀ (G:M→ Space),ContMDiff pM sM ∞ G→
      (∀ i,MapsTo (lowJet (A.zaj i G)) (U i) (Q i))→
      ∀ (s ε:ℝ),0 < s→ s≤ 1→ 0≤ ε→ ε≤ 1→
      (∀ i m,WE.WB (U i) s (m + zat (P i)) (B i m)
        (lowJet (A.zaj i G)))→
      ∀ m,A.TW s m
        (D m * ε / s ^ (Finset.univ.sup fun i:A.centers=>zaK (P i)))
        (A.zen P ε G):=by
  choose D hD hb using fun m=>A.Zlj P hP U hU houter Q hQ
    m (fun i=>B i m) (fun i=>hB i m)
  refine ⟨D,hD,?_⟩
  intro G hG hGQ s ε hs hs1 hε hε1 hjet m
  exact hb m G hG hGQ s ε hs hs1 hε hε1 (fun i=>hjet i m)
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae WE
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XGc:NormedAddCommGroup TF:=inferInstance
local instance XGd:NormedSpace ℝ TF:=inferInstance
local instance XGa: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XGb: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XGe (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XGf (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zPO
    (U:A.centers→ Set JP.Base) (hU: ∀ i,IsOpen (U i))
    (houter: ∀ i:A.centers,(chart (i:M)) '' tsupport (A.outer i) ⊆ U i)
    (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (f:A.centers→ SM.Base→ Tensor),
      (∀ i,ContDiff ℝ ∞ (f i))→ ∀ (s C:ℝ),0 < s→ s≤ 1→ 0≤ C→
      (∀ i,WE.WB (pI.symm ⁻¹' U i) s m C (f i))→
      A.TW s m (D*C) (A.zba f):=by
  classical
  choose K χ hχU hχone using fun i=>A.ZcT i (hU i) (houter i)
  obtain ⟨D,hD,hd⟩:=A.zk3 m
  let N:A.centers→ ℝ:=fun i=>zal (K i) 1 m (χ i)
  have hN (i):0≤ N i:=apply_nonneg _ _
  let E:A.centers→ ℝ:=fun i=>2^m * N i
  have hE (i):0≤ E i:=mul_nonneg (by positivity) (hN i)
  let E₀:= ∑ i:A.centers,E i
  have hE₀:0≤ E₀:=Finset.sum_nonneg (fun i _=>hE i)
  refine ⟨D*E₀,mul_nonneg hD hE₀,?_⟩
  intro f hf s C hs hs1 hC hb
  let ψ:A.centers→ SM.Base→ ℝ:=fun i=>(χ i) ∘ pI.symm
  let g:A.centers→ SM.Base→ Tensor:=fun i x=>ψ i x • f i x
  have hψ (i):ContDiff ℝ ∞ (ψ i):=(χ i).contDiff.comp pI.symm.contDiff
  have hg (i):ContDiff ℝ ∞ (g i):=(hψ i).smul (hf i)
  have hψsp (i):tsupport (ψ i) ⊆ pI.symm ⁻¹' U i:=by
    apply (show tsupport (ψ i) ⊆ pI.symm ⁻¹' tsupport (χ i) from ?_).trans
      (preimage_mono (hχU i))
    apply closure_minimal _ ((isClosed_tsupport (χ i)).preimage pI.symm.continuous)
    intro x hx
    exact subset_tsupport (χ i) hx
  have hψb (i):WE.WB univ s m (N i) (ψ i):=
    zeF pI.symm (χ i).contDiff
      ((zdl (1:ℝ≥0) m (χ i)).zdg hs.le hs1)
  have hgb (i):WE.WB univ s m (E i*C) (g i):=by
    let V:=pI.symm ⁻¹' U i
    have hV:IsOpen V:=(hU i).preimage pI.symm.continuous
    have hprod:=((hψb i).zcr hV).smul_real hV.uniqueDiffOn hs.le (hN i) hC
      (hψ i).contDiffOn (hf i).contDiffOn (hb i)
    exact hprod.zeO hV
      ((tsupport_smul_subset_left (ψ i) (f i)).trans (hψsp i)) (mul_nonneg (hE i) hC)
  have hglobal (i):WE.WB univ s m (E₀*C) (g i):=by
    apply (hgb i).mono_const
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _=>hE j) (Finset.mem_univ i)) hC
  have hout:=hd g s (E₀*C) hs hs1 (mul_nonneg hE₀ hC) hg hglobal
  have heq:A.zba g=A.zba f:=by
    funext p
    apply Finset.sum_congr rfl
    intro i _
    by_cases hp:p∈ tsupport (A.outer i)
    · have hχp:=hχone i p hp
      change A.outer i p • (A.zap i).symmL ℝ p
        (zaU ((χ i) (pI.symm
          (pI (chart (i:M) p))) • f i
            (pI (chart (i:M) p))))=_
      simp only [pI.symm_apply_apply,hχp,one_smul]
      rfl
    · have hz:A.outer i p=0:=image_eq_zero_of_notMem_tsupport hp
      simp only [zaL,hz,zero_smul]
  rw [heq] at hout
  simpa only [mul_assoc] using hout
end SmoothingAtlas
end SR.FS
end
section
open scoped ContDiff BigOperators
namespace SR.JP.Perturbation
open WE
public def zzj {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (X Y:RM.RField 4):SM.Base→ zae.Tensor:=
  (zmo P ε G (X ∘ pI)
    (Y ∘ pI) 0 ∘ pI.symm)+
    zc5 P ε G Y 0
lemma ZrS {n:ℕ}
    {P:Fin 3→ Fin n→ Expression} (hP: ∀ k l,(P k l).zam Set.univ)
    {G:Base→ Space} {X Y:RM.RField 4}
    (hG:ContDiff ℝ ∞ G) (hX:ContDiff ℝ ∞ X) (hY:ContDiff ℝ ∞ Y) (ε:ℝ):
    ContDiff ℝ ∞ (zzj P ε G X Y):=
  ((zq7 hP hG (hX.comp pI.contDiff)
    (hY.comp pI.contDiff) ε 0).comp pI.symm.contDiff).add
    (zwg hP hG hY ε 0)
lemma Zsd {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    {X Y:RM.RField 4} (hX:ContDiff ℝ ∞ X) (hY:ContDiff ℝ ∞ Y):
    zc5 P ε G (X+Y) 0=
      zc5 P ε G X 0+zzj P ε G X Y:=by
  have hh:=zUn P ε G hX hY
  funext x k
  have he:=congrArg (fun f=>f x k) hh
  have hm:=congrFun (RM.zqI
    (hX.differentiable (by simp) x) (hY.differentiable (by simp) x)) k
  have hc:=congrArg (fun f=>f x k) (zJX P ε G X Y)
  change RM.za7 (X+Y) x k+_=
    (RM.za7 X x k+_)+zrL P ε G X Y x k at he
  change zc5 P ε G (X+Y) 0 x k=
    zc5 P ε G X 0 x k+
      (zmo P ε G (X ∘ pI) (Y ∘ pI) 0
        (pI.symm x) k+zc5 P ε G Y 0 x k)
  simp only [Pi.add_apply] at hm hc
  change RM.za7 (X+Y) x k=
    RM.za7 X x k+RM.zbA X Y x k+
      RM.za7 Y x k at hm
  linarith only [he,hm,hc]
lemma ZQj {n:ℕ} {U:Set Base} {Q:Set LowJet}
    (hU:IsOpen U) (hQ:IsCompact Q)
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k l,(P k l).zam Set.univ)
    (m:ℕ) (B₀:ℝ) (hB₀:1≤ B₀):
    ∃ E:ℝ,0≤ E∧ ∀ (G:Base→ Space) (X Y:RM.RField 4)
      (τ ε δ A B:ℝ),0 < τ→ τ≤ 1→ 0≤ ε→ ε≤ 1→ 0 < δ→ δ≤ τ→
      0 < A→ 0 < B→ ε/τ^zaK P≤ 1→
      ContDiff ℝ ∞ G→ ContDiff ℝ ∞ X→ ContDiff ℝ ∞ Y→
      Set.MapsTo (lowJet G) U Q→ WB U τ (m+zat P) B₀ (lowJet G)→
      SR.WE.WB Set.univ τ (m+zat P+1) (A*δ*τ) X→
      SR.WE.WB Set.univ τ (m+zat P+1) (B*δ^2) Y→
      WB (pI.symm ⁻¹' U) τ m
        (E*(A*B+B^2)*(δ^3/τ)) (zzj P ε G X Y):=by
  obtain ⟨E,hE,he⟩:=zUl hU hQ P hP m B₀ hB₀
  refine ⟨E,hE,?_⟩
  intro G X Y τ ε δ A B hτ hτ1 hε hε1 hδ hδτ hA hB hsmall hG hX hY hGQ hGb hXb hYb
  let V:=pI.symm ⁻¹' U
  have hV:IsOpen V:=hU.preimage pI.symm.continuous
  have hX0:=hXb.zaH (show m + zat P≤ m + zat P + 1 by omega)
  have hY0:=hYb.zaH (show m + zat P≤ m + zat P + 1 by omega)
  have hc:=he G X Y τ ε (A * δ * τ) (B * δ ^ 2) hτ hτ1 hε hε1
    (by positivity) (by positivity) hG hX hY hGQ hGb hX0 hY0
  have hcc:=hc.mono_const (ZcS hE hε hA.le hB.le hδ.le hτ hτ1 hsmall)
  have hy:=he G Y Y τ ε (B * δ ^ 2) (B * δ ^ 2) hτ hτ1 hε hε1
    (by positivity) (by positivity) hG hY hY hGQ hGb hY0 hY0
  have hyy:=hy.mono_const (ZcV hE hε hB.le hδ.le hτ hτ1 hδτ hsmall)
  have hsYY:ContDiffOn ℝ ∞ (zmo P ε G (Y ∘ pI)
      (Y ∘ pI) 0 ∘ pI.symm) V:=((zq7 hP hG (hY.comp pI.contDiff)
    (hY.comp pI.contDiff) ε 0).comp pI.symm.contDiff).contDiffOn
  have hyhalf:=hyy.const_smul hV.uniqueDiffOn hsYY (1 / 2:ℝ)
  have hys:WB V τ m (E * B ^ 2 * (δ ^ 3 / τ))
      (zc5 P ε G Y 0):=by
    rw [zJY]
    apply hyhalf.mono_const
    norm_num only [abs_of_pos (by norm_num:(0:ℝ) < 1 / 2)]
    exact mul_le_of_le_one_left (by positivity) (by norm_num)
  have hscross:ContDiffOn ℝ ∞ (zmo P ε G (X ∘ pI)
      (Y ∘ pI) 0 ∘ pI.symm) V:=
    ((zq7 hP hG (hX.comp pI.contDiff)
      (hY.comp pI.contDiff) ε 0).comp pI.symm.contDiff).contDiffOn
  have hadd:=hcc.add hV.uniqueDiffOn hτ.le hscross
    (zwg hP hG hY ε 0).contDiffOn hys
  convert hadd using 1 <;> first | rfl | ring
end SR.JP.Perturbation
end
section
open Set Manifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae WE
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XaO:NormedAddCommGroup TF:=inferInstance
local instance XaP:NormedSpace ℝ TF:=inferInstance
local instance XaM: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XaN: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XaQ (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XaR (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZkT {n:A.centers→ ℕ}
    (P: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression) (ε:ℝ)
    (F X Y:M→ Space) (hX:ContMDiff pM sM ∞ X)
    (hY:ContMDiff pM sM ∞ Y):
    A.zdq P ε F (X+Y)-A.zdq P ε F X=
      A.zba (fun i=>zzj (P i) ε (A.zaj i F)
        (A.zaj i X ∘ pI.symm)
        (A.zaj i Y ∘ pI.symm)):=by
  unfold zdq
  rw [← A.zPP]
  congr 1
  funext i
  have he:A.zaj i (X+Y) ∘ pI.symm=
      (A.zaj i X ∘ pI.symm)+
        (A.zaj i Y ∘ pI.symm):=by
    rw [A.zql]
    rfl
  simp only [Pi.sub_apply,he,Zsd (P i) ε (A.zaj i F)
    ((A.za3 i hX).comp pI.symm.contDiff)
    ((A.za3 i hY).comp pI.symm.contDiff),add_sub_cancel_left]
lemma Zla {n:A.centers→ ℕ}
    (P: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression)
    (hP: ∀ i k l,(P i k l).zam univ)
    (U:A.centers→ Set JP.Base) (hU: ∀ i,IsOpen (U i))
    (houter: ∀ i:A.centers,(chart (i:M)) '' tsupport (A.outer i) ⊆ U i)
    (Q:A.centers→ Set LowJet) (hQ: ∀ i,IsCompact (Q i))
    (m:ℕ) (B C D:A.centers→ ℝ) (hB: ∀ i,1≤ B i)
    (hC: ∀ i,0 < C i) (hD: ∀ i,0 < D i):
    ∃ E:ℝ,0≤ E∧ ∀ (F X Y:M→ Space),
      ContMDiff pM sM ∞ F→ ContMDiff pM sM ∞ X→
      ContMDiff pM sM ∞ Y→
      ∀ τ ε δ:ℝ,0 < τ→ τ≤ 1→ 0≤ ε→ ε≤ 1→ 0 < δ→ δ≤ τ→
      (∀ i,ε/τ^zaK (P i)≤ 1)→
      (∀ i,MapsTo (lowJet (A.zaj i F)) (U i) (Q i))→
      (∀ i,WE.WB (U i) τ (m+zat (P i)) (B i)
        (lowJet (A.zaj i F)))→
      (∀ i,WE.WB univ τ (m+zat (P i)+1)
        (C i*δ*τ) (A.zaj i X ∘ pI.symm))→
      (∀ i,WE.WB univ τ (m+zat (P i)+1)
        (D i*δ^2) (A.zaj i Y ∘ pI.symm))→
      A.TW τ m (E*(δ^3/τ))
        (A.zdq P ε F (X+Y)-A.zdq P ε F X):=by
  classical
  choose E hE he using fun i:A.centers=>ZQj (hU i) (hQ i)
    (P i) (hP i) m (B i) (hB i)
  obtain ⟨D₀,hD₀,hd⟩:=A.zPO U hU houter m
  let S:= ∑ i:A.centers,E i*(C i*D i+(D i)^2)
  have hS:0≤ S:=Finset.sum_nonneg (fun i _=>mul_nonneg (hE i)
    (add_nonneg (mul_nonneg (hC i).le (hD i).le) (sq_nonneg _)))
  refine ⟨D₀*S,mul_nonneg hD₀ hS,?_⟩
  intro F X Y hF hX hY τ ε δ hτ hτ1 hε hε1 hδ hδτ hsmall hGQ hGb hXb hYb
  have hlocal (i:A.centers):=he i (A.zaj i F)
    (A.zaj i X ∘ pI.symm)
    (A.zaj i Y ∘ pI.symm) τ ε δ (C i) (D i)
    hτ hτ1 hε hε1 hδ hδτ (hC i) (hD i) (hsmall i) (A.za3 i hF)
    ((A.za3 i hX).comp pI.symm.contDiff)
    ((A.za3 i hY).comp pI.symm.contDiff)
    (hGQ i) (hGb i) (hXb i) (hYb i)
  have hb (i:A.centers):WE.WB
      (pI.symm ⁻¹' U i) τ m (S*(δ^3/τ))
      (zzj (P i) ε (A.zaj i F)
        (A.zaj i X ∘ pI.symm)
        (A.zaj i Y ∘ pI.symm)):=
    (hlocal i).mono_const (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _=>mul_nonneg (hE j)
        (add_nonneg (mul_nonneg (hC j).le (hD j).le) (sq_nonneg _))) (Finset.mem_univ i))
      (div_nonneg (pow_nonneg hδ.le _) hτ.le))
  have hh:=hd _ (fun i=>ZrS (hP i)
    (A.za3 i hF)
    ((A.za3 i hX).comp pI.symm.contDiff)
    ((A.za3 i hY).comp pI.symm.contDiff) ε)
    τ (S*(δ^3/τ)) hτ hτ1 (mul_nonneg hS (div_nonneg (pow_nonneg hδ.le _) hτ.le)) hb
  rw [A.ZkT P ε F X Y hX hY]
  simpa only [mul_assoc] using hh
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae WE
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XbD:NormedAddCommGroup TF:=inferInstance
local instance XbE:NormedSpace ℝ TF:=inferInstance
local instance XbB: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XbC: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XbF (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XbG (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zlf {n:A.centers→ ℕ}
    (P: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression)
    (hP: ∀ i k l,(P i k l).zam univ)
    (U:A.centers→ Set JP.Base) (hU: ∀ i,IsOpen (U i))
    (houter: ∀ i:A.centers,(chart (i:M)) '' tsupport (A.outer i) ⊆ U i)
    (Q:A.centers→ Set LowJet) (hQ: ∀ i,IsCompact (Q i))
    (m:ℕ) (B C:A.centers→ ℝ) (hB: ∀ i,1≤ B i) (hC: ∀ i,0 < C i):
    ∃ E:ℝ,0≤ E∧ ∀ (F X:M→ Space),
      ContMDiff pM sM ∞ F→ ContMDiff pM sM ∞ X→
      ∀ τ ε δ:ℝ,0 < τ→ τ≤ 1→ 0≤ ε→ ε≤ 1→ 0 < δ→
      (∀ i,ε/τ^zaK (P i)≤ 1)→
      (∀ i t,t∈ Icc (0:ℝ) 1→ MapsTo
        (lowJet (fun x=>A.zaj i F x+t • A.zaj i X x)) (U i) (Q i))→
      (∀ i t,t∈ Icc (0:ℝ) 1→ WE.WB (U i) τ
        (m+zat (P i)) (B i)
        (lowJet (fun x=>A.zaj i F x+t • A.zaj i X x)))→
      (∀ i,WE.WB univ τ (m+zat (P i))
        (C i*δ*τ) (A.zaj i X ∘ pI.symm))→
      A.TW τ m (E*(δ^3/τ)) (A.zpG P ε F X):=by
  classical
  choose E hE he using fun i:A.centers=>Zfk (hU i) (hQ i)
    (P i) (hP i) m (B i) (hB i)
  obtain ⟨D,hD,hd⟩:=A.zPO U hU houter m
  let S:= ∑ i:A.centers,E i*(C i)^3
  have hS:0≤ S:=Finset.sum_nonneg (fun i _=>mul_nonneg (hE i) (pow_nonneg (hC i).le _))
  refine ⟨D*S,mul_nonneg hD hS,?_⟩
  intro F X hF hX τ ε δ hτ hτ1 hε hε1 hδ hsmall hseg hsegb hXb
  have hlocal (i:A.centers):=he i (A.zaj i F)
    (A.zaj i X ∘ pI.symm) τ ε δ (C i)
    hτ hτ1 hε hε1 hδ (hC i) (hsmall i) (A.za3 i hF)
    ((A.za3 i hX).comp pI.symm.contDiff)
  have hbound (i:A.centers):WE.WB
      (pI.symm ⁻¹' U i) τ m (S*(δ^3/τ))
      (zmF (P i) ε (A.zaj i F)
        (A.zaj i X ∘ pI.symm)):=by
    have hb:=hlocal i
      (by simpa only [Function.comp_apply,pI.symm_apply_apply] using hseg i)
      (by simpa only [Function.comp_apply,pI.symm_apply_apply] using hsegb i)
      (hXb i)
    exact hb.mono_const (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _=>mul_nonneg (hE j) (pow_nonneg (hC j).le _))
        (Finset.mem_univ i)) (div_nonneg (pow_nonneg hδ.le _) hτ.le))
  have hsmooth (i:A.centers):ContDiff ℝ ∞
      (zmF (P i) ε (A.zaj i F)
        (A.zaj i X ∘ pI.symm)):=by
    exact (zBQ (hP i) (A.za3 i hF)
      (((A.za3 i hX).comp pI.symm.contDiff).comp
        pI.contDiff) ε 0).comp pI.symm.contDiff
  have hh:=hd _ hsmooth τ (S*(δ^3/τ)) hτ hτ1
    (mul_nonneg hS (div_nonneg (pow_nonneg hδ.le _) hτ.le)) hbound
  simpa only [zpG,mul_assoc] using hh
end SmoothingAtlas
end SR.FS
end
section
open Set
open scoped ContDiff Pointwise
namespace SR.JP
open WE
lemma ZEp {U:Set Base} (hU:IsOpen U)
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    {K:Set LowJet} (hmap:MapsTo (lowJet G) U K)
    {τ δ C:ℝ} (hτ:0 < τ) (hτ1:τ≤ 1) (hδ:0≤ δ) (hδτ:δ≤ τ) (hC:0≤ C)
    (hHb:WB U τ 2 (C*δ*τ) H) {t:ℝ} (ht:t∈ Icc (0:ℝ) 1):
    MapsTo (lowJet (fun x=>G x+t • H x)) U (K+Metric.closedBall 0 C):=by
  have hc:(C*δ*τ)/τ^2≤ C:=by
    apply (div_le_iff₀ (sq_pos_of_pos hτ)).2
    nlinarith only [mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hδτ hτ.le) hC]
  have hv:=zCd hU hH hτ hτ1
    (mul_nonneg (mul_nonneg hC hδ) hτ.le) 0 hHb
  intro x hx
  rw [zwX hG hH t x]
  apply Set.add_mem_add (hmap hx)
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs]
  have ht1: |t| ≤ 1:=by rw [abs_of_nonneg ht.1]; exact ht.2
  exact (mul_le_of_le_one_left (norm_nonneg _) ht1).trans ((hv.norm_le hx).trans hc)
end SR.JP
end
section
open Set Manifold
open scoped ContDiff Manifold NNReal
namespace SR.FS
open JP JP.Perturbation WE
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zCz
    (U:A.centers→ Set JP.Base) (hU: ∀ i,IsOpen (U i))
    (KU:A.centers→ TopologicalSpace.Compacts JP.Base) (hUK: ∀ i,U i ⊆ KU i)
    (R:ℕ→ ℝ) (hR: ∀ m,0≤ R m):
    ∃ (Q:A.centers→ Set LowJet) (B:A.centers→ ℕ→ ℝ),
      (∀ i,IsCompact (Q i))∧(∀ i m,1≤ B i m)∧
      ∀ (G:M→ Space),ContMDiff pM sM ∞ G→
      ∀ s:ℝ≥0,0 < (s:ℝ)→ s≤ 1→
      (∀ m,A.za1 2 m s (R m) G)→
      (∀ i,MapsTo (lowJet (A.zaj i G)) (U i) (Q i))∧
      ∀ i m,WE.WB (U i) s m (B i m) (lowJet (A.zaj i G)):=by
  classical
  choose E hE he using fun i m=>A.zpx (V:=Space) i 2 m
  let C:=fun i m=>‖sC.toContinuousLinearMap‖ * E i m * R m
  have hC (i m):0≤ C i m:=mul_nonneg
    (mul_nonneg (norm_nonneg _) (hE i m)) (hR m)
  have hpref (G:M→ Space) (hG:ContMDiff pM sM ∞ G)
      (s:ℝ≥0) (hs:0 < (s:ℝ)) (hs1:s≤ 1)
      (hb: ∀ m,A.za1 2 m s (R m) G) (i m j) (hj:j≤ m+2):
      WE.WB (U i) 1 j (C i m/(s:ℝ)^(j-2)) (A.zaj i G):=by
    have hh:=(he i m G s (R m) hs hs1 (hR m) hG (hb m) j (by omega)).linear
      uniqueDiffOn_univ zero_le_one (A.zbl i hG).contDiffOn
      sC.toContinuousLinearMap
    have hc:=zeF pI
      (sC.contDiff.comp (A.zbl i hG)) hh
    have heq:(sC ∘ A.zab i G) ∘ pI=
        A.zaj i G:=by
      funext x
      have hx:=congrFun (A.zei i G) (pI x)
      simpa only [Function.comp_apply,LinearIsometryEquiv.symm_apply_apply] using hx.symm
    change WE.WB univ 1 j _
      ((sC ∘ A.zab i G) ∘ pI) at hc
    rw [heq] at hc
    have hb':WE.WB univ 1 j (C i m/(s:ℝ)^(j-2)) (A.zaj i G):=by
      simpa only [C,mul_div_assoc,mul_assoc] using hc
    exact hb'.zcr (hU i)
  choose Q hQ hmaps using fun i=>zyD (hU i) (KU i) (hUK i) (hC i 0)
  choose D hD hd using fun i m=>zts (hU i) (KU i) (hUK i) m
  refine ⟨Q,fun i m=>D i m+C i m,hQ,fun i m=>(hD i m).trans
    (le_add_of_nonneg_right (hC i m)),?_⟩
  intro G hG s hs hs1 hb
  constructor
  · intro i
    apply hmaps i _ (A.za3 i hG)
    simpa only [Nat.sub_self,pow_zero,div_one] using hpref G hG s hs hs1 hb i 0 2 (by omega)
  · intro i m
    exact hd i m (A.zaj i G) (A.za3 i hG) s (C i m)
      hs hs1 (hC i m) (hpref G hG s hs hs1 hb i m)
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology NNReal BigOperators Pointwise
namespace SR.FS
open JP JP.Perturbation zae WE
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zle {n:A.centers→ ℕ}
    (P: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression)
    (hP: ∀ i k l,(P i k l).zam univ)
    (Ω:A.centers→ Set JP.Base) (hΩ: ∀ i,IsOpen (Ω i))
    (KΩ:A.centers→ TopologicalSpace.Compacts JP.Base) (hΩK: ∀ i,Ω i ⊆ KΩ i)
    (houter: ∀ i:A.centers,(chart (i:M)) '' tsupport (A.outer i) ⊆ Ω i)
    (R U V:ℕ→ ℝ) (hR: ∀ m,0≤ R m) (hU: ∀ m,0≤ U m) (hV: ∀ m,0≤ V m):
    ∃ E₁ E₂:ℕ→ ℝ,(∀ m,0≤ E₁ m)∧(∀ m,0≤ E₂ m)∧
      ∀ (G X Y:M→ Space),ContMDiff pM sM ∞ G→
      ContMDiff pM sM ∞ X→ ContMDiff pM sM ∞ Y→
      ∀ (s:ℝ≥0) (τ ε δ:ℝ),0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      0≤ ε→ ε≤ 1→ 0 < δ→ δ≤ τ→
      (∀ i,ε/τ^zaK (P i)≤ 1)→
      (∀ m,A.za1 2 m s (R m) G)→
      (∀ m,A.WB τ m (U m*(δ*τ)) X)→
      (∀ m,A.WB τ m (V m*δ^2) Y)→
      (∀ m,A.TW τ m (E₁ m*(δ^3/τ))
        (A.zdq P ε G (X+Y)-A.zdq P ε G X))∧
      (∀ m,A.TW τ m (E₂ m*(δ^3/τ))
        (A.zpG P ε G (X+Y))):=by
  classical
  obtain ⟨K,B,hK,hB,hjet⟩:=A.zCz Ω hΩ KΩ hΩK R hR
  choose D hD hd using fun i m=>A.zLT i m
  let Cx:=fun i m=>1+D i m*U m
  let Cy:=fun i m=>1+D i m*V m
  let C:=fun i m=>Cx i m+Cy i m
  have hCx (i m):0 < Cx i m:=by
    dsimp [Cx]
    linarith [mul_nonneg (hD i m) (hU m)]
  have hCy (i m):0 < Cy i m:=by
    dsimp [Cy]
    linarith [mul_nonneg (hD i m) (hV m)]
  have hC (i m):0 < C i m:=add_pos (hCx i m) (hCy i m)
  let K':=fun i=>K i+Metric.closedBall (0:LowJet) (C i 2)
  have hK' (i):IsCompact (K' i):=(hK i).add (isCompact_closedBall _ _)
  choose E₁ hE₁ he₁ using fun m=>A.Zla P hP Ω hΩ houter K hK m
    (fun i=>B i (m+zat (P i)))
    (fun i=>Cx i (m+zat (P i)+1)) (fun i=>Cy i (m+zat (P i)+1))
    (fun i=>hB i _) (fun i=>hCx i _) (fun i=>hCy i _)
  choose E₂ hE₂ he₂ using fun m=>A.Zlf P hP Ω hΩ houter K' hK' m
    (fun i=>B i (m+zat (P i))+C i (m+zat (P i)+2))
    (fun i=>C i (m+zat (P i)))
    (fun i=>(hB i _).trans (le_add_of_nonneg_right (hC i _).le)) (fun i=>hC i _)
  refine ⟨E₁,E₂,hE₁,hE₂,?_⟩
  intro G X Y hG hX hY s τ ε δ hτ hs hτs hs1 hε hε1 hδ hδτ hsmall hGb hXb hYb
  have hτ1:τ≤ 1:=hτs.trans hs1
  have hδ2:δ^2≤ δ*τ:=by nlinarith
  obtain ⟨hmap,hbound⟩:=hjet G hG s hs hs1 hGb
  have hx (i m):WE.WB univ τ m (Cx i m*δ*τ)
      (A.zaj i X ∘ pI.symm):=by
    have hh:=hd i m X hX τ (U m*(δ*τ)) hτ hτ1 (mul_nonneg (hU m) (mul_nonneg hδ.le hτ.le)) (hXb m)
    apply hh.mono_const
    dsimp [Cx]
    nlinarith [mul_nonneg hδ.le hτ.le]
  have hy (i m):WE.WB univ τ m (Cy i m*δ^2)
      (A.zaj i Y ∘ pI.symm):=by
    have hh:=hd i m Y hY τ (V m*δ^2) hτ hτ1 (mul_nonneg (hV m) (sq_nonneg δ)) (hYb m)
    apply hh.mono_const
    dsimp [Cy]
    nlinarith [sq_nonneg δ]
  have hc (i m):WE.WB univ τ m (C i m*δ*τ)
      (A.zaj i (X+Y) ∘ pI.symm):=by
    have hh:=(hx i m).add uniqueDiffOn_univ hτ.le
      (((A.za3 i hX).comp pI.symm.contDiff).contDiffOn)
      (((A.za3 i hY).comp pI.symm.contDiff).contDiffOn) (hy i m)
    have he:A.zaj i (X+Y) ∘ pI.symm=
        (A.zaj i X ∘ pI.symm)+(A.zaj i Y ∘ pI.symm):=by
      rw [A.zql]
      rfl
    rw [he]
    apply hh.mono_const
    have hh':=mul_le_mul_of_nonneg_left hδ2 (hCy i m).le
    dsimp only [C]
    nlinarith only [hh']
  have hc' (i m):WE.WB (Ω i) τ m (C i m*δ*τ)
      (A.zaj i (X+Y)):=by
    have hh:=zeF pI
      ((A.za3 i (hX.add hY)).comp pI.symm.contDiff) (hc i m)
    have he:(A.zaj i (X+Y) ∘ pI.symm) ∘ pI=
        A.zaj i (X+Y):=by
      funext x
      simp only [Function.comp_apply,pI.symm_apply_apply]
    rw [he] at hh
    exact hh.zcr (hΩ i)
  have hseg (i t) (ht:t∈ Icc (0:ℝ) 1):MapsTo
      (lowJet (fun x=>A.zaj i G x+t • A.zaj i (X+Y) x)) (Ω i) (K' i):=
    ZEp (hΩ i) (A.za3 i hG)
      (A.za3 i (hX.add hY)) (hmap i) hτ hτ1 hδ.le hδτ (hC i 2).le (hc' i 2) ht
  have hsegb (i m t) (ht:t∈ Icc (0:ℝ) 1):WE.WB (Ω i) τ m
      (B i m+C i (m+2))
      (lowJet (fun x=>A.zaj i G x+t • A.zaj i (X+Y) x)):=by
    have hh:=zZ0 (hΩ i) (A.za3 i hG)
      (A.za3 i (hX.add hY)) hτ hτ1 (mul_nonneg (mul_nonneg (hC i (m+2)).le hδ.le) hτ.le)
      ((hbound i m).zdg hτ.le hτs) (hc' i (m+2)) ht
    apply hh.mono_const
    apply add_le_add le_rfl
    apply (div_le_iff₀ (sq_pos_of_pos hτ)).2
    nlinarith only [mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hδτ hτ.le) (hC i (m+2)).le]
  constructor
  · intro m
    exact he₁ m G X Y hG hX hY τ ε δ hτ hτ1 hε hε1 hδ hδτ hsmall hmap
      (fun i=>(hbound i _).zdg hτ.le hτs) (fun i=>hx i _) (fun i=>hy i _)
  · intro m
    exact he₂ m G (X+Y) hG (hX.add hY) τ ε δ hτ hτ1 hε hε1 hδ hsmall hseg
      (fun i t ht=>hsegb i _ t ht) (fun i=>hc i _)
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
namespace OMA.R_mo_78026_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold I₂ ∞ M] [CompactSpace M] (g : SmoothMetric M) (A : SmoothingAtlas M),
    ∀ (n m:ℕ) (T:Type) (e:Fin m ≃ T) (k:Fin n) (u:T),
     (finProdFinEquiv (k,e.symm u)).divNat = k ∧ e (finProdFinEquiv (k,e.symm u)).modNat = u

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
    ∃ F : M → Space, IsSmoothIsometricImmersion M g F

theorem main : H1 → H2 → OMA.R_mo_78026_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hp h M _ _ _ _ _ _ g A p2 p3 p4 p5 p6 => h M g A p2 p3 p4 p5 p6 (hp M g A)

end OMA.R_mo_78026_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
