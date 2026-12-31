import OMAReductions.R_mo_78026_R2_H2_R1_H2_R1
/- Apache-2.0. Adapted from mo-78026.R1 (laurilehtinen), openai/math and sphere-eversion.
See mo-78026.R2 for the revisions and changes. -/

noncomputable section
namespace OAI
public lemma zsw {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f:E→L[ℝ] E} (hf:f.IsInvertible):
    ∀ᶠ g:E→L[ℝ] E in nhds f,g.IsInvertible:=by
  obtain ⟨e,rfl⟩:=hf
  have hu:IsUnit (e:E→L[ℝ] E):=⟨ContinuousLinearEquiv.toUnit e,rfl⟩
  filter_upwards [Units.isOpen.mem_nhds hu] with g hg
  obtain ⟨u,rfl⟩:=hg
  exact ⟨ContinuousLinearEquiv.ofUnit u,rfl⟩
section
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae WE
local instance XoX:NormedAddCommGroup TF:=inferInstance
local instance XoY:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XoV: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XoW: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XoZ (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xo0 (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zYU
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
    : ∃ ρ₀:ℝ,0 < ρ₀∧
      ∀ {n:A.centers→ ℕ}
        {P:(k:A.centers)→ Fin 3→ Fin (n k)→ JP.Expression}
        (p: ∀ i,Fin 3→ zc7 (P i)) {ρ R:ℝ} (hρ:0 < ρ),
      ∀ (r:A.centers→ ℝ) (reference:A.centers→ SM.Base→ Tensor)
      (D:ℕ→ ℝ) (_hD: ∀ m,0≤ D m)
    (C:ℕ→ ℝ) (_hC: ∀ m,0≤ C m) (q:ℕ),
    ∃ Cv Ct:ℕ→ ℝ,
      (∀ m,0≤ Cv m)∧(∀ m,0≤ Ct m)∧
      ∀ (G:M→ Space),ContMDiff pM sM ∞ G→ ∀ B:ℝ,
        0≤ B→ B < ρ₀→ A.WB 1 2 B (G-F)→
      ∀ {τ:ℝ} {s:ℝ≥0}
      (d: ∀ i,zcs (P i) 0 τ s (r i) ρ R (reference i)),
      (∀ i,(d i).Fits (p i))→ (∀ a:A.centers × Fin 3,A.zdX d a.1 a.2=φ a)→
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      (∀ m,A.za1 2 m s (D m) G)→
      (∀ i j,(zad ((d i).support j):Set SM.Base) ⊆
        (zad (A.zan i):Set SM.Base))→
      ∀ δ:ℝ,0≤ δ→ ∀ u: ∀ x:M,CT x,
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (u x))→
      (∀ i,zbx.zaW univ (reference i) (r i) (A.zaw i u))→
      (∀ m,A.TW s m (C m) u)→
      ∃ W:M→ RM.RVec 4,ContMDiff pM 𝓘(ℝ,RM.RVec 4) ∞ W∧
        (∀ m,A.WB τ m (δ^2 * Cv m) W)∧
        (∀ m,A.TW τ m (δ^2 * (τ/s)^(q+1) * Ct m)
          (zbN G (sC.symm ∘ W) + A.zlL d hρ δ q u)):=by
  classical
  obtain ⟨ρ₀,hρ₀,hall⟩:=A.zYW F hF φ hφ
    (fun a:A.centers × Fin 3=>tsupport (A.weight a.1))
    (fun a=>isClosed_tsupport (A.weight a.1)) hImm hgood
  refine ⟨ρ₀,hρ₀,?_⟩
  intro n P p ρ R hρ r reference D hD C hC q
  let N:=fun m=>Finset.univ.sup
    (fun i:A.centers=>zau.za0 (P:=P i) q (m+1))
  choose a ha hamp using fun m=>
    A.ZVA p hρ r reference q (m+1) (C (N m)) (hC (N m))
  obtain ⟨Cv,Ct,hCv,hCt,hcorr⟩:=hall D a hD
    (fun m=>zero_le_one.trans (ha m)) q
  refine ⟨Cv,Ct,hCv,hCt,?_⟩
  intro G hG B hB hBρ hb τ s d hfit hphase hτ hs hτs hs1 hd hK δ hδ u hu hball hbu
  let Z:=fun a:A.centers × Fin 3=>A.zf6 d hρ δ q u a.1 a.2
  have hZ (a):ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z a):=
    A.zzJ d hρ δ q u a.1 a.2
  have hsp (a):tsupport (Z a) ⊆ tsupport (A.weight a.1):=
    A.zXB d hρ δ q u hK a.1 a.2
  have hreads (k a₀ m):WE.WB univ s (m+1)
      (a m*(δ*τ)) (A.zab k (Z a₀)):=
    hamp m d hfit hτ hs hτs hs1 δ hδ u hu hball (hbu (N m)) k a₀.1 a₀.2
  obtain ⟨W,hW,hsize,hres⟩:=hcorr G hG B hB hBρ hb τ δ s hτ hs hτs hs1 hδ hd Z hZ hsp hreads
  have hph (a:A.centers × Fin 3):A.zdX d a.1 a.2=φ a:=hphase a
  refine ⟨W,hW,hsize,?_⟩
  intro m
  rw [A.Zln d hρ δ q u hK]
  simpa only [zH6,hph] using hres m
lemma XpL
    {n:A.centers→ ℕ} {P:(k:A.centers)→ Fin 3→ Fin (n k)→ JP.Expression}
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
    (p: ∀ i,Fin 3→ zc7 (P i)) {ρ R:ℝ} (hρ:0 < ρ)
    (r r₀:A.centers→ ℝ) (reference:A.centers→ SM.Base→ Tensor)
    (d₀: ∀ i,zcs (P i) 0 1 1 (r₀ i) ρ R (reference i))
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
    (D:ℕ→ ℝ) (hD: ∀ m,0≤ D m)
    (C:ℕ→ ℝ) (hC: ∀ m,0≤ C m) (q:ℕ):
    ∃ (ρ₀:ℝ) (Cv Ct:ℕ→ ℝ),0 < ρ₀∧
      (∀ m,0≤ Cv m)∧(∀ m,0≤ Ct m)∧
      ∀ (G:M→ Space),ContMDiff pM sM ∞ G→ ∀ B:ℝ,
        0≤ B→ B < ρ₀→ A.WB 1 2 B (G-F)→
      ∀ {τ:ℝ} {s:ℝ≥0}
      (d: ∀ i,zcs (P i) 0 τ s (r i) ρ R (reference i)),
      (∀ i,(d i).Fits (p i))→ (∀ i,(d i).phase=(d₀ i).phase)→
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      (∀ m,A.za1 2 m s (D m) G)→
      (∀ i j,(zad ((d i).support j):Set SM.Base) ⊆
        (zad (A.zan i):Set SM.Base))→
      ∀ δ:ℝ,0≤ δ→ ∀ u: ∀ x:M,CT x,
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (u x))→
      (∀ i,zbx.zaW univ (reference i) (r i) (A.zaw i u))→
      (∀ m,A.TW s m (C m) u)→
      ∃ W:M→ RM.RVec 4,ContMDiff pM 𝓘(ℝ,RM.RVec 4) ∞ W∧
        (∀ m,A.WB τ m (δ^2 * Cv m) W)∧
        (∀ m,A.TW τ m (δ^2 * (τ/s)^(q+1) * Ct m)
          (zbN G (sC.symm ∘ W) + A.zlL d hρ δ q u)):=by
  obtain ⟨ρ₀,hρ₀,hall⟩:=A.zYU F hF
    (fun a:A.centers × Fin 3=>A.zdX d₀ a.1 a.2)
    (fun a=>A.zEm d₀ a.1 a.2) hImm hgood
  obtain ⟨Cv,Ct,hCv,hCt,hcorr⟩:=hall p hρ r reference D hD C hC q
  refine ⟨ρ₀,Cv,Ct,hρ₀,hCv,hCt,?_⟩
  intro G hG B hB hBρ hb τ s d hfit hphase hτ hs hτs hs1 hd hK δ hδ u hu hball hbu
  apply hcorr G hG B hB hBρ hb d hfit ?_ hτ hs hτs hs1 hd hK δ hδ u hu hball hbu
  intro a
  unfold zdX
  rw [hphase a.1]
end SmoothingAtlas
end SR.FS
end
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae WE
local instance XpH:NormedAddCommGroup TF:=inferInstance
local instance XpI:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XpF: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XpG: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XpJ (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XpK (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zYV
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
    : ∃ ρ₀:ℝ,0 < ρ₀∧
      ∀ {n:A.centers→ ℕ}
        {P:(k:A.centers)→ Fin 3→ Fin (n k)→ JP.Expression}
        (p: ∀ i,Fin 3→ zc7 (P i)) {ρ R:ℝ} (hρ:0 < ρ),
      ∀ (r:A.centers→ ℝ) (reference:A.centers→ SM.Base→ Tensor)
      (D:ℕ→ ℝ) (_hD: ∀ m,0≤ D m)
    (C E:ℕ→ ℝ) (_hC: ∀ m,0≤ C m) (_hE: ∀ m,0≤ E m) (q:ℕ),
    ∃ B T:ℕ→ ℝ,
      (∀ m,0≤ B m)∧(∀ m,0≤ T m)∧
      ∀ (G:M→ Space),ContMDiff pM sM ∞ G→ ∀ b:ℝ,
        0≤ b→ b < ρ₀→ A.WB 1 2 b (G-F)→
      ∀ {τ:ℝ} {s:ℝ≥0}
      (d: ∀ i,zcs (P i) 0 τ s (r i) ρ R (reference i)),
      (∀ i,(d i).Fits (p i))→ (∀ a:A.centers × Fin 3,A.zdX d a.1 a.2=φ a)→
      (∀ i,(d i).G=A.zaj i G)→
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      (∀ m,A.za1 2 m s (D m) G)→
      (∀ i j,(zad ((d i).support j):Set SM.Base) ⊆
        (zad (A.zan i):Set SM.Base))→
      ∀ δ:ℝ,0≤ δ→ δ≤ τ→ ∀ u H: ∀ x:M,CT x,
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (u x))→
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (H x))→
      (∀ i,zbx.zaW univ (reference i) (r i) (A.zaw i u))→
      (∀ m,A.TW s m (C m) u)→
      (∀ m,A.TW τ m (E m*δ^2*(τ/s)^(q+1))
        (A.zba (fun i=>(d i).zf1 hρ δ q (A.zaw i u)) - δ^2 • H))→
      ∃ X:M→ Space,ContMDiff pM sM ∞ X∧
        (∀ m,A.WB τ m (B m*(δ*τ)) X)∧
        (∀ m,A.TW τ m (T m*(δ*(τ/s)^(q+1)+δ^3/τ))
          (zaA (G+X) - zaA G - δ^2 • H)):=by
  classical
  obtain ⟨ρ₀,hρ₀,hall⟩:=A.zYU F hF φ hφ hImm hgood
  refine ⟨ρ₀,hρ₀,?_⟩
  intro n P p ρ R hρ r reference D hD C E hC hE q
  let N:=fun m=>Finset.univ.sup
    (fun i:A.centers=>zau.za0 (P:=P i) q m)
  choose Af hAf hfree using fun m=>A.ZhY p hρ r reference q m (C (N m)) (hC (N m))
  choose Ef hEf hfreeRes using fun m=>A.ZVC p hρ r reference q m (C (N m)) (hC (N m))
  obtain ⟨Cv,Ct,hCv,hCt,hcorr⟩:=hall p hρ r reference D hD C hC q
  let L:ℝ:=‖sC.symm.toContinuousLinearMap‖
  have hL:0≤ L:=norm_nonneg _
  choose D hD hincrement using fun m=>A.Zk3 m
    (L*Af (m+1)) (L*Cv (m+1))
    (mul_nonneg hL (zero_le_one.trans (hAf (m+1)))) (mul_nonneg hL (hCv (m+1)))
  let B:=fun m=>L*(Af m+Cv m)
  let T:=fun m=>Ef m+Ct m+E m+D m
  have hB (m):0≤ B m:=mul_nonneg hL (add_nonneg (zero_le_one.trans (hAf m)) (hCv m))
  have hT (m):0≤ T m:=by
    dsimp [T]
    exact add_nonneg (add_nonneg (add_nonneg (zero_le_one.trans (hEf m)) (hCt m)) (hE m)) (hD m)
  refine ⟨B,T,hB,hT,?_⟩
  intro G hG b hb hbρ hclose τ s d hfit hphase hdG hτ hs hτs hs1 hd hK δ hδ hδτ u H hu hH hball hbu hmean
  have hτ1:τ≤ 1:=hτs.trans hs1
  have hη:τ/s≤ 1:=(div_le_one₀ hs).mpr hτs
  obtain ⟨W,hW,hwsize,hwres⟩:=hcorr G hG b hb hbρ hclose d hfit hphase hτ hs hτs hs1 hd hK δ hδ u hu hball hbu
  let U:=sC.symm ∘ A.zid d hρ δ q u
  let V:=sC.symm ∘ W
  have hUr:=A.zCy d hρ δ q u
  have hU:ContMDiff pM sM ∞ U:=sC.symm.contDiff.contMDiff.comp hUr
  have hV:ContMDiff pM sM ∞ V:=sC.symm.contDiff.contMDiff.comp hW
  have hbU (m):A.WB τ m ((L*Af m)*(δ*τ)) U:=by
    have hh:=A.zyg sC.symm.toContinuousLinearMap hUr hτ.le
      (hfree m d hfit hτ hs hτs hs1 (le_refl 0)
        (by simpa only [zero_div,add_zero] using hη) δ hδ u hu hball (hbu (N m)))
    convert hh using 1 <;> dsimp [U,L]
    all_goals ring
  have hbV (m):A.WB τ m ((L*Cv m)*δ^2) V:=by
    have hh:=A.zyg sC.symm.toContinuousLinearMap hW hτ.le (hwsize m)
    convert hh using 1 <;> dsimp [V,L]
    all_goals ring
  have hlin (m):A.TW τ m (Ef m*(δ*τ)*(τ/s)^(q+1)) (zbN G U):=
    hfreeRes m G hG d hdG hfit hτ hs hτs hs1 hK δ hδ u hu hball (hbu (N m))
  refine ⟨U+V,hU.add hV,?_,?_⟩
  · intro m k
    apply ((A.zhE hU hV hτ.le (hbU m) (hbV m)) k).mono_const
    have hsmall:δ^2≤ δ*τ:=by nlinarith
    calc
      (L*Af m)*(δ*τ)+(L*Cv m)*δ^2≤ (L*Af m)*(δ*τ)+(L*Cv m)*(δ*τ):=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hsmall (mul_nonneg hL (hCv m)))
      _=B m*(δ*τ):=by dsimp [B]; ring
  · intro m k
    have hforced:A.TW τ m (Ct m*δ^2*(τ/s)^(q+1))
        (zbN G V + A.zlL d hρ δ q u):=by
      convert hwres m using 1
      ring
    have hh:=hincrement m d hρ δ q u hK G V hG hV H hH hτ hτ1 hδ hδτ
      (Ef m*(δ*τ)*(τ/s)^(q+1)) (Ct m*δ^2*(τ/s)^(q+1)) (E m*δ^2*(τ/s)^(q+1))
      (hbU (m+1)) (hbV (m+1)) (hlin m) hforced (hmean m)
    apply (hh k).mono_const
    have hd1:δ≤ 1:=hδτ.trans hτ1
    have hdt:δ*τ≤ δ:=mul_le_of_le_one_right hδ hτ1
    have hd2:δ^2≤ δ:=by nlinarith
    have hp:0≤ (τ/s)^(q+1):=pow_nonneg (div_nonneg hτ.le hs.le) _
    have hx:0≤ δ^3/τ:=by positivity
    calc
      Ef m*(δ*τ)*(τ/s)^(q+1) + Ct m*δ^2*(τ/s)^(q+1) + E m*δ^2*(τ/s)^(q+1) + D m*(δ^3/τ)
          ≤ (Ef m+Ct m+E m)*(δ*(τ/s)^(q+1))+D m*(δ^3/τ):=by
        have h1:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdt (zero_le_one.trans (hEf m))) hp
        have h2:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd2 (hCt m)) hp
        have h3:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd2 (hE m)) hp
        nlinarith only [h1,h2,h3]
      _≤ T m*(δ*(τ/s)^(q+1)+δ^3/τ):=by
        dsimp [T]
        have hmain:0≤ δ*(τ/s)^(q+1):=mul_nonneg hδ hp
        have hsum:0≤ Ef m+Ct m+E m:=add_nonneg (add_nonneg (zero_le_one.trans (hEf m)) (hCt m)) (hE m)
        nlinarith [mul_nonneg (hD m) hmain,mul_nonneg hsum hx]
lemma ZBG
    {n:A.centers→ ℕ} {P:(k:A.centers)→ Fin 3→ Fin (n k)→ JP.Expression}
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
    (p: ∀ i,Fin 3→ zc7 (P i)) {ρ R:ℝ} (hρ:0 < ρ)
    (r r₀:A.centers→ ℝ) (reference:A.centers→ SM.Base→ Tensor)
    (d₀: ∀ i,zcs (P i) 0 1 1 (r₀ i) ρ R (reference i))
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
    (D:ℕ→ ℝ) (hD: ∀ m,0≤ D m)
    (C E:ℕ→ ℝ) (hC: ∀ m,0≤ C m) (hE: ∀ m,0≤ E m) (q:ℕ):
    ∃ (ρ₀:ℝ) (B T:ℕ→ ℝ),0 < ρ₀∧
      (∀ m,0≤ B m)∧(∀ m,0≤ T m)∧
      ∀ (G:M→ Space),ContMDiff pM sM ∞ G→ ∀ b:ℝ,
        0≤ b→ b < ρ₀→ A.WB 1 2 b (G-F)→
      ∀ {τ:ℝ} {s:ℝ≥0}
      (d: ∀ i,zcs (P i) 0 τ s (r i) ρ R (reference i)),
      (∀ i,(d i).Fits (p i))→ (∀ i,(d i).phase=(d₀ i).phase)→
      (∀ i,(d i).G=A.zaj i G)→
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      (∀ m,A.za1 2 m s (D m) G)→
      (∀ i j,(zad ((d i).support j):Set SM.Base) ⊆
        (zad (A.zan i):Set SM.Base))→
      ∀ δ:ℝ,0≤ δ→ δ≤ τ→ ∀ u H: ∀ x:M,CT x,
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (u x))→
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (H x))→
      (∀ i,zbx.zaW univ (reference i) (r i) (A.zaw i u))→
      (∀ m,A.TW s m (C m) u)→
      (∀ m,A.TW τ m (E m*δ^2*(τ/s)^(q+1))
        (A.zba (fun i=>(d i).zf1 hρ δ q (A.zaw i u)) - δ^2 • H))→
      ∃ X:M→ Space,ContMDiff pM sM ∞ X∧
        (∀ m,A.WB τ m (B m*(δ*τ)) X)∧
        (∀ m,A.TW τ m (T m*(δ*(τ/s)^(q+1)+δ^3/τ))
          (zaA (G+X) - zaA G - δ^2 • H)):=by
  obtain ⟨ρ₀,hρ₀,hall⟩:=A.zYV F hF
    (fun a:A.centers × Fin 3=>A.zdX d₀ a.1 a.2)
    (fun a=>A.zEm d₀ a.1 a.2) hImm hgood
  obtain ⟨B,T,hB,hT,hstep⟩:=hall p hρ r reference D hD C E hC hE q
  refine ⟨ρ₀,B,T,hρ₀,hB,hT,?_⟩
  intro G hG b hb hbρ hclose τ s d hfit hphase hdG hτ hs hτs hs1 hd hK δ hδ hδτ u H
    hu hH hball hbu hmean
  apply hstep G hG b hb hbρ hclose d hfit ?_ hdG hτ hs hτs hs1 hd hK δ hδ hδτ u H
    hu hH hball hbu hmean
  intro a
  unfold zdX
  rw [hphase a.1]
end SmoothingAtlas
end SR.FS
end
section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR.JP.Perturbation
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
end SR.JP.Perturbation
end
section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR.JP.Perturbation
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
end SR.JP.Perturbation
end
section
open scoped ContDiff Manifold Topology
namespace SR.FS
open Set Manifold Bundle WE zbx
open JP (Base)
local instance Xp9:NormedAddCommGroup TF:=inferInstance
local instance Xqa:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance Xp7: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xp8: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xqb (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xqc (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def ZUg:(∀ x:M,CT x)→ₗ[ℝ] (Base→ A.centers→ TF) where
  toFun:=A.zaC
  map_add':=A.zPH
  map_smul':=A.zHc
public def ZUb:(Base→ A.centers→ TF)→ₗ[ℝ] (∀ x:M,CT x) where
  toFun:=A.zdt
  map_add':=A.ZUc
  map_smul':=A.ZUe
public def zBN:(Base→ A.centers→ TF)→ₗ[ℝ] (Base→ A.centers→ TF):=
  A.ZUg.comp A.ZUb
public def zfy
    (T:(∀ x:M,CT x)→ ∀ x:M,CT x)
    (f:Base→ A.centers→ TF):Base→ A.centers→ TF:=
  A.zaC (T (A.zdt f))
lemma ZUq
    (T:(∀ x:M,CT x)→ ∀ x:M,CT x)
    (f:Base→ A.centers→ TF):
    A.zBN (A.zfy T f)=A.zfy T f:=
  A.zHl _
lemma ZUt (H: ∀ x:M,CT x)
    (T:(∀ x:M,CT x)→ ∀ x:M,CT x) (j:ℕ):
    A.zBN (zfc (A.zaC H) (A.zfy T) j)=
      zfc (A.zaC H) (A.zfy T) j:=by
  induction j with
  | zero=>exact A.zHl H
  | succ j _=>
    change A.zBN (A.zaC H - A.zfy T
      (zfc (A.zaC H) (A.zfy T) j))=_
    rw [(A.zBN).map_sub,show A.zBN (A.zaC H)=A.zaC H from
      A.zHl H,A.ZUq]
    rfl
public def zfz (H: ∀ x:M,CT x)
    (T:(∀ x:M,CT x)→ ∀ x:M,CT x) (j:ℕ):
    ∀ x:M,CT x:=
  A.zdt (zfc (A.zaC H) (A.zfy T) j)
lemma zvk (H: ∀ x:M,CT x)
    (T:(∀ x:M,CT x)→ ∀ x:M,CT x) (j:ℕ):
    A.zaC (A.zfz H T j)=
      zfc (A.zaC H) (A.zfy T) j:=
  A.ZUt H T j
lemma ZUs (H: ∀ x:M,CT x)
    (T:(∀ x:M,CT x)→ ∀ x:M,CT x):
    A.zfz H T 0=H:=A.zlC H
lemma ZUr (H: ∀ x:M,CT x)
    (T:(∀ x:M,CT x)→ ∀ x:M,CT x) (j:ℕ):
    A.zfz H T (j + 1)=H - T (A.zfz H T j):=by
  change A.zdt (A.zaC H - A.zfy T
    (zfc (A.zaC H) (A.zfy T) j))=_
  rw [A.Zhv,A.zlC]
  change H - A.zdt (A.zaC (T (A.zfz H T j)))=_
  rw [A.zlC]
lemma zHa (H: ∀ x:M,CT x)
    (T:(∀ x:M,CT x)→ ∀ x:M,CT x) (j:ℕ):
    A.zaC (A.zfz H T j + T (A.zfz H T j) - H)=
      zfc (A.zaC H) (A.zfy T) j +
        A.zfy T (zfc (A.zaC H) (A.zfy T) j) -
        A.zaC H:=by
  rw [A.zq4,A.zPH,A.zvk]
  rfl
end SmoothingAtlas
end SR.FS
end
section
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open Set Manifold Bundle zae WE zbx
open JP (Base)
local instance Xhj:NormedAddCommGroup TF:=inferInstance
local instance Xhk:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xhh: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xhi: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xhl (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xhm (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma zPM (i:A.centers) (f g:Base→ A.centers→ TF):
    A.zaw i (A.zdt (f-g))=
      A.zaw i (A.zdt f) - A.zaw i (A.zdt g):=by
  rw [A.Zhv,A.ZhA]
lemma zHh (m:ℕ):
    ∃ D:ℝ,1≤ D∧ ∀ (i:A.centers) (f:Base→ A.centers→ TF) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContDiff ℝ ∞ f→ SR.WE.WB univ s m C f→
      SR.WE.WB univ s m (D*C) (A.zaw i (A.zdt f)):=by
  classical
  obtain ⟨E,hE,he⟩:=A.ZUd m
  choose D hD hd using fun i:A.centers=>A.zq6 i m
  let B:ℝ:=(∑ i:A.centers,D i) * E
  refine ⟨max 1 B,le_max_left _ _,?_⟩
  intro i f s C hs hs1 hC hf hb
  have hh:=hd i (A.zdt f) s (E*C) hs hs1 (mul_nonneg hE hC)
    (A.zxX hf) (he f s C hs hs1 hC hf hb)
  apply hh.mono_const
  have hi:D i≤ ∑ j:A.centers,D j:=
    Finset.single_le_sum (fun j _=>hD j) (Finset.mem_univ i)
  calc
    D i * (E*C)=(D i * E)*C:=by ring
    _≤ B*C:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi hE) hC
    _≤ _:=mul_le_mul_of_nonneg_right (le_max_right _ _) hC
lemma zPL: ∃ D:ℝ,1≤ D∧
    ∀ (reference: ∀ x:M,CT x),
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (reference x))→
    ∀ (f:Base→ A.centers→ TF) (r:ℝ),0≤ r→ ContDiff ℝ ∞ f→
      zaW univ (A.zaC reference) r f→ ∀ i:A.centers,
      zaW univ (A.zaw i reference) (D*r) (A.zaw i (A.zdt f)):=by
  obtain ⟨D,hD,hd⟩:=A.zHh 0
  refine ⟨D+1,by linarith,?_⟩
  intro reference href f r hr hf hb i x _
  have hdiff:ContDiff ℝ ∞ (f-A.zaC reference):=hf.sub (A.zop href)
  have hbound:SR.WE.WB univ 1 0 r (f-A.zaC reference):=by
    intro j hj y hy
    have hj0:j=0:=Nat.eq_zero_of_le_zero hj
    subst j
    simpa only [pow_zero,one_mul,norm_iteratedFDerivWithin_zero,Pi.sub_apply] using (hb y hy).le
  have hh:=(hd i (f-A.zaC reference) 1 r zero_lt_one le_rfl hr hdiff hbound).norm_le
    (mem_univ x)
  rw [A.zPM,A.zlC] at hh
  have hrpos:0 < r:=(norm_nonneg (f 0 - A.zaC reference 0)).trans_lt (hb 0 (mem_univ 0))
  exact hh.trans_lt (by nlinarith)
end SmoothingAtlas
end SR.FS
end
section
open scoped ContDiff Manifold Topology
namespace SR.FS
open Set Manifold Bundle zae WE zbx
open JP (Base)
local instance Xa0:NormedAddCommGroup TF:=inferInstance
local instance Xa1:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XaY: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XaZ: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xa2 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xa3 (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zgj (μ:A.centers→ (SM.Base→ Tensor)→ SM.Base→ Tensor)
    (u: ∀ x:M,CT x): ∀ x:M,CT x:=
  A.zba (fun i=>μ i (A.zaw i u))
omit [CompactSpace M] in
lemma zH7
    (μ:A.centers→ (SM.Base→ Tensor)→ SM.Base→ Tensor)
    (u: ∀ x:M,CT x): ∀ p v w,A.zgj μ u p v w=A.zgj μ u p w v:=
  A.zvm _
omit [CompactSpace M] in
lemma zRm
    (μ:A.centers→ (SM.Base→ Tensor)→ SM.Base→ Tensor)
    (u v: ∀ x:M,CT x):
    A.zgj μ u - A.zgj μ v=A.zba
      (fun i=>μ i (A.zaw i u) - μ i (A.zaw i v)):=
  (A.zPP _ _).symm
public def zeR:ℝ:=Classical.choose A.zPL
lemma zw8:1≤ A.zeR:=
  (Classical.choose_spec A.zPL).1
lemma zPR
    (reference: ∀ x:M,CT x)
    (href:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (reference x)))
    (f:Base→ A.centers→ TF) (r:ℝ) (hr:0≤ r)
    (hf:ContDiff ℝ ∞ f) (hb:zaW univ (A.zaC reference) r f)
    (i:A.centers):
    zaW univ (A.zaw i reference) (A.zeR*r)
      (A.zaw i (A.zdt f)):=
  (Classical.choose_spec A.zPL).2 reference href f r hr hf hb i
public def zvn (r₁:ℝ):ℝ:=r₁/(2*A.zeR)
lemma ZhG {r₁:ℝ} (hr₁:0 < r₁):0 < A.zvn r₁:=
  div_pos hr₁ (mul_pos (by norm_num)
    (zero_lt_one.trans_le A.zw8))
lemma ZhE (r₁:ℝ):
    A.zeR*A.zvn r₁=r₁/2:=by
  have hD:A.zeR≠ 0:=
    (zero_lt_one.trans_le A.zw8).ne'
  unfold zvn
  field_simp [hD]
lemma ZUJ {r₁:ℝ} (hr₁:0≤ r₁):
    A.zeR*A.zvn r₁≤ r₁:=by
  rw [A.ZhE]
  linarith
lemma zRl
    (reference: ∀ x:M,CT x)
    (href:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (reference x)))
    (L:ℕ) (B K:ℕ→ ℝ→ ℝ)
    (hB: ∀ m C,1≤ C→ 1≤ B m C) (hK: ∀ m C,1≤ C→ 1≤ K m C):
    ∀ r:ℝ,0≤ r→
      (∀ f:Base→ A.centers→ TF,ContDiff ℝ ∞ f→
        zaW univ (A.zaC reference) r f→ ∀ i:A.centers,
        zaW univ (A.zaw i reference) (A.zeR*r)
          (A.zaw i (A.zdt f)))∧ ∃ β κ:ℕ→ ℝ→ ℝ,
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
  choose D hD hd using A.zHh
  choose E hE he using A.zk3
  let β:ℕ→ ℝ→ ℝ:=fun m C=>max 1 (E m * B m (D (m+L)*C))
  let κ:ℕ→ ℝ→ ℝ:=fun m C=>max 1 (E m * K m (D (m+L)*C) * D (m+L))
  refine ⟨(fun f hf hb i=>hball reference href f r hr hf hb i),β,κ,?_⟩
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
lemma ZkL
    (reference: ∀ x:M,CT x)
    (href:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (reference x)))
    (L:ℕ) (B K:ℕ→ ℝ→ ℝ)
    (hB: ∀ m C,1≤ C→ 1≤ B m C) (hK: ∀ m C,1≤ C→ 1≤ K m C):
    ∃ D₀:ℝ,1≤ D₀∧ ∀ r:ℝ,0≤ r→
      (∀ f:Base→ A.centers→ TF,ContDiff ℝ ∞ f→
        zaW univ (A.zaC reference) r f→ ∀ i:A.centers,
        zaW univ (A.zaw i reference) (D₀*r)
          (A.zaw i (A.zdt f)))∧ ∃ β κ:ℕ→ ℝ→ ℝ,
      ∀ {s:ℝ},0 < s→ s≤ 1→ ∀ η:ℝ,0 < η→
      ∀ μ:A.centers→ (SM.Base→ Tensor)→ SM.Base→ Tensor,
      (∀ i f,ContDiff ℝ ∞ f→ zaW univ (A.zaw i reference) (D₀*r) f→
        ContDiff ℝ ∞ (μ i f))→
      (∀ i m C f,1≤ C→ ContDiff ℝ ∞ f→
        zaW univ (A.zaw i reference) (D₀*r) f→
        SR.WE.WB univ s (m+L) C f→ SR.WE.WB univ s m (η * B m C) (μ i f))→
      (∀ i m C D f g,1≤ C→ 0≤ D→ ContDiff ℝ ∞ f→ ContDiff ℝ ∞ g→
        zaW univ (A.zaw i reference) (D₀*r) f→
        zaW univ (A.zaw i reference) (D₀*r) g→
        SR.WE.WB univ s (m+L) C f→ SR.WE.WB univ s (m+L) C g→
        SR.WE.WB univ s (m+L) D (f-g)→
        SR.WE.WB univ s m (K m C * η * D) (μ i f - μ i g))→
      zdd univ s (A.zaC reference) r L
        (zee η (A.zfy (A.zgj μ))) β κ:=by
  exact ⟨A.zeR,A.zw8,
    A.zRl reference href L B K hB hK⟩
lemma Xa4 {r:ℝ} (hr:0≤ r)
    (reference: ∀ x:M,CT x)
    (href:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (reference x)))
    (L:ℕ) (B K:ℕ→ ℝ→ ℝ)
    (hB: ∀ m C,1≤ C→ 1≤ B m C) (hK: ∀ m C,1≤ C→ 1≤ K m C):
    ∃ D₀:ℝ,1≤ D₀∧
      (∀ f:Base→ A.centers→ TF,ContDiff ℝ ∞ f→
        zaW univ (A.zaC reference) r f→ ∀ i:A.centers,
        zaW univ (A.zaw i reference) (D₀*r)
          (A.zaw i (A.zdt f)))∧ ∃ β κ:ℕ→ ℝ→ ℝ,
      ∀ {s:ℝ},0 < s→ s≤ 1→ ∀ η:ℝ,0 < η→
      ∀ μ:A.centers→ (SM.Base→ Tensor)→ SM.Base→ Tensor,
      (∀ i f,ContDiff ℝ ∞ f→ zaW univ (A.zaw i reference) (D₀*r) f→
        ContDiff ℝ ∞ (μ i f))→
      (∀ i m C f,1≤ C→ ContDiff ℝ ∞ f→
        zaW univ (A.zaw i reference) (D₀*r) f→
        SR.WE.WB univ s (m+L) C f→ SR.WE.WB univ s m (η * B m C) (μ i f))→
      (∀ i m C D f g,1≤ C→ 0≤ D→ ContDiff ℝ ∞ f→ ContDiff ℝ ∞ g→
        zaW univ (A.zaw i reference) (D₀*r) f→
        zaW univ (A.zaw i reference) (D₀*r) g→
        SR.WE.WB univ s (m+L) C f→ SR.WE.WB univ s (m+L) C g→
        SR.WE.WB univ s (m+L) D (f-g)→
        SR.WE.WB univ s m (K m C * η * D) (μ i f - μ i g))→
      zdd univ s (A.zaC reference) r L
        (zee η (A.zfy (A.zgj μ))) β κ:=by
  obtain ⟨D₀,hD₀,h⟩:=A.ZkL reference href L B K hB hK
  obtain ⟨hball,β,κ,hm⟩:=h r hr
  exact ⟨D₀,hD₀,hball,β,κ,hm⟩
end SmoothingAtlas
end SR.FS
end
section
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open Set Manifold Bundle zae zai
open JP (Base)
open JP.Perturbation
local instance Xc3:NormedAddCommGroup TF:=inferInstance
local instance Xc4:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xc1: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xc2: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xc5 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xc6 (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZmU
    {n:A.centers→ ℕ} {P:(i:A.centers)→ Fin 3→ Fin (n i)→ JP.Expression}
    {ε τ:ℝ} {s:ℝ≥0} {G:A.centers→ Base→ JP.Space}
    {hG: ∀ i,ContDiff ℝ ∞ (G i)} {φ:A.centers→ Fin 3→ Base→ ℝ}
    {K:A.centers→ Fin 3→ TopologicalSpace.Compacts Base}
    {c: ∀ i j,zau (P i) ε (G i) (hG i) (φ i j) (K i j) τ s}
    {r:A.centers→ ℝ} {ρ R:ℝ} {reference:A.centers→ SM.Base→ Tensor}
    (d: ∀ i j,zbM (c i j) (r i) ρ R (reference i)) (hρ:0 < ρ)
    (Q:A.centers→ zaT) (w:A.centers→ Fin 3→ ℝ)
    (hw: ∀ i j,w i j≠ 0)
    (hphase: ∀ i j,zaB (φ i j)=za5 (w i j • (Q i).ξ j))
    (hcutoff: ∀ i j x,x∈ (c i j).e.source→
      (d i j).cutoff ((c i j).e x)=A.zaY i x / w i j)
    (hform: ∀ i j x,x∈ (c i j).e.source→ (d i j).form ((c i j).e x)=(Q i).Q j)
    (hsupport: ∀ i j,tsupport (A.zaY i) ⊆ (c i j).e.source)
    (u: ∀ x:M,CT x)
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (u x)))
    (hsym: ∀ p v v',u p v v'=u p v' v)
    (hball: ∀ i,zbx.zaW univ (reference i) (r i) (A.zaw i u))
    {δ:ℝ} (hδ:δ≠ 0) (hτ:τ≠ 0) (q:ℕ):
    A.zba (fun i=>zhe (P i) ε (G i) (φ i)
      (fun j=>(d i j).zcj hρ δ q (A.zaw i u)) τ 0)=
        δ^2 • (u + A.zgj (fun i=>zez (n:=n i) (ι:=Fin 3) (P:=P i) (ε:=ε) (τ:=τ) (s:=s) (G:=G i) (hG:=hG i) (φ:=φ i) (K:=K i) (c:=c i) (r:=r i) (ρ:=ρ) (R:=R) (reference:=reference i) (d i) hρ δ q) u):=by
  have hleading (i:A.centers):
      zlb (n:=n i) (ι:=Fin 3) (P:=P i) (ε:=ε) (τ:=τ) (s:=s) (G:=G i) (hG:=hG i) (φ:=φ i) (K:=K i) (c:=c i) (r:=r i) (ρ:=ρ) (R:=R) (reference:=reference i) (d i) hρ (A.zaw i u)=A.zq5 u i:=by
    rw [zR8 (d i) hρ (A.zaY i) (Q i) (w i)
      (hw i) (hphase i) (hcutoff i) (hform i) (hsupport i)
      (A.zkg i hu) (hball i)]
    funext x
    exact (A.zHg i u x).symm
  have he:(fun i=>zhe (P i) ε (G i) (φ i)
      (fun j=>(d i j).zcj hρ δ q (A.zaw i u)) τ 0)=
      δ^2 • (A.zq5 u +
        (fun i=>zez (n:=n i) (ι:=Fin 3) (P:=P i) (ε:=ε) (τ:=τ) (s:=s) (G:=G i) (hG:=hG i) (φ:=φ i) (K:=K i) (c:=c i) (r:=r i) (ρ:=ρ) (R:=R) (reference:=reference i) (d i) hρ δ q (A.zaw i u))):=by
    funext i
    rw [zIK (d i) hρ hδ hτ q,hleading i]
    rfl
  rw [he,A.zx0,A.zh9,A.zHj u hsym]
  rfl
end SmoothingAtlas
end SR.FS
end
section
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open Set Manifold Bundle zae zai WE zbx
open JP (Base)
open JP.Perturbation
local instance XBc:NormedAddCommGroup TF:=inferInstance
local instance XBd:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XBa: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XBb: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XBe (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XBf (p:M):NormedSpace ℝ (CT p):=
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
lemma ZmW
    {n:A.centers→ ℕ} {P:(i:A.centers)→ Fin 3→ Fin (n i)→ JP.Expression}
    {ε τ:ℝ} {s:ℝ≥0} {r:A.centers→ ℝ} {ρ R:ℝ}
    {reference:A.centers→ SM.Base→ Tensor}
    (d: ∀ i,zcs (P i) ε τ s (r i) ρ R (reference i)) (hρ:0 < ρ)
    (Q:A.centers→ zaT) (w:A.centers→ Fin 3→ ℝ)
    (hw: ∀ i j,w i j≠ 0)
    (hphase: ∀ i j,zaB ((d i).phase j)=za5 (w i j • (Q i).ξ j))
    (hcutoff: ∀ i j x,x∈ ((d i).solver j).e.source→
      ((d i).data j).cutoff (((d i).solver j).e x)=A.zaY i x / w i j)
    (hform: ∀ i j x,x∈ ((d i).solver j).e.source→
      ((d i).data j).form (((d i).solver j).e x)=(Q i).Q j)
    (hsupport: ∀ i j,tsupport (A.zaY i) ⊆ ((d i).solver j).e.source)
    (u: ∀ x:M,CT x)
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (u x)))
    (hsym: ∀ x v v',u x v v'=u x v' v)
    (hball: ∀ i,zaW univ (reference i) (r i) (A.zaw i u))
    {δ:ℝ} (hδ:δ≠ 0) (hτ:τ≠ 0) (q:ℕ):
    A.zba (fun i=>(d i).zf1 hρ δ q (A.zaw i u))=
      δ^2 • (u + A.zgj (fun i=>(d i).mean hρ δ q) u):=
  A.ZmU (fun i=>(d i).data) hρ Q w hw hphase hcutoff hform hsupport
    u hu hsym hball hδ hτ q
lemma zR7
    {n:A.centers→ ℕ} {P:(i:A.centers)→ Fin 3→ Fin (n i)→ JP.Expression}
    {ε τ:ℝ} {s:ℝ≥0} {r:A.centers→ ℝ} {ρ R:ℝ}
    {reference:A.centers→ SM.Base→ Tensor}
    (d: ∀ i,zcs (P i) ε τ s (r i) ρ R (reference i)) (hρ:0 < ρ)
    (Q:A.centers→ zaT) (w:A.centers→ Fin 3→ ℝ)
    (hw: ∀ i j,w i j≠ 0)
    (hphase: ∀ i j,zaB ((d i).phase j)=za5 (w i j • (Q i).ξ j))
    (hcutoff: ∀ i j x,x∈ ((d i).solver j).e.source→
      ((d i).data j).cutoff (((d i).solver j).e x)=A.zaY i x / w i j)
    (hform: ∀ i j x,x∈ ((d i).solver j).e.source→
      ((d i).data j).form (((d i).solver j).e x)=(Q i).Q j)
    (hsupport: ∀ i j,tsupport (A.zaY i) ⊆ ((d i).solver j).e.source)
    (u H: ∀ x:M,CT x)
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (u x)))
    (hH:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (H x)))
    (hsym: ∀ x v v',u x v v'=u x v' v)
    (hball: ∀ i,zaW univ (reference i) (r i) (A.zaw i u))
    {δ C:ℝ} {m:ℕ} (hδ:δ≠ 0) (hτ:τ≠ 0)
    (q:ℕ)
    (hb:A.TW s m C
      (u + A.zgj (fun i=>(d i).mean hρ δ q) u - H)):
    A.TW s m (δ^2*C)
      (A.zba (fun i=>(d i).zf1 hρ δ q (A.zaw i u)) - δ^2 • H):=by
  have hm:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (A.zgj (fun i=>(d i).mean hρ δ q) u x)):=
    A.zmn (fun i=>(d i).zAi hρ δ q _)
  have hr:=(hu.add_section hm).sub_section hH
  rw [A.ZmW d hρ Q w hw hphase hcutoff hform hsupport
    u hu hsym hball hδ hτ q,← smul_sub]
  have hh:=A.ziV hr hb (δ^2)
  rw [abs_of_nonneg (sq_nonneg δ)] at hh
  exact hh
end SmoothingAtlas
end SR.FS
end
section
open scoped ContDiff Manifold Topology
namespace SR.FS
open Set Manifold Bundle WE zbx
open JP (Base)
local instance Xjz:NormedAddCommGroup TF:=inferInstance
local instance XjA:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xjx: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xjy: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XjB (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XjC (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zPV {r₀ r:ℝ} (hgap:r₀ < r)
    {L:ℕ} {B K:ℕ→ ℝ→ ℝ} {C:ℕ→ ℝ} (hC: ∀ m,1≤ C m)
    (steps:ℕ):
    ∃ η₀:ℝ,0 < η₀∧η₀≤ 1∧ ∀ s:ℝ,0 < s→
      ∀ reference H: ∀ x:M,CT x,
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (H x))→
      (∀ x,‖A.zaC H x - A.zaC reference x‖ ≤ r₀)→
      (∀ m,A.TW s m (C m) H)→
      ∀ η:ℝ,0 < η→ η≤ η₀→
      ∀ T:(∀ x:M,CT x)→ ∀ x:M,CT x,
      zdd univ s (A.zaC reference) r L
        (zee η (A.zfy T)) B K→
      ∀ j≤ steps,
        ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
          (fun x=>TotalSpace.mk' TF x (A.zfz H T j x))∧
        zaW univ (A.zaC reference) r (A.zaC (A.zfz H T j))∧
        (∀ m,A.TW s m (zdy L C B j m) (A.zfz H T j))∧
        (∀ m,A.TW s m (zdR L C B K j m * η ^ (j + 1))
          (A.zfz H T j + T (A.zfz H T j) - H)):=by
  obtain ⟨η₀,hη₀,hη₁,ht⟩:=zXh
    (E:=Base) (F:=A.centers→ TF) (B:=B) (K:=K) hgap hC steps
  refine ⟨η₀,hη₀,hη₁,?_⟩
  intro s hs reference H hH hH0 hbH η hη hsmall T hm j hj
  have henc:=A.zop hH
  obtain ⟨ha,hb,hc,hd⟩:=ht univ uniqueDiffOn_univ s hs.le
    (A.zaC reference) (A.zaC H) henc.contDiffOn (fun x _=>hH0 x)
    (fun m=>A.zk1 hH hs (zero_le_one.trans (hC m)) (hbH m))
    _ hm η hη hsmall j hj
  rw [znt hη.ne'] at ha hb hc hd
  rw [zlw hη.ne'] at hd
  have htrial:ContDiff ℝ ∞ (zfc (A.zaC H) (A.zfy T) j):=
    contDiffOn_univ.mp ha
  have hmean:ContDiff ℝ ∞ (A.zfy T
      (zfc (A.zaC H) (A.zfy T) j)):=by
    have hh:=hm.smooth η hη (hsmall.trans hη₁) _ ha hb
    rw [zlw hη.ne'] at hh
    exact contDiffOn_univ.mp hh
  have hres:ContDiff ℝ ∞ (A.zaC
      (A.zfz H T j + T (A.zfz H T j) - H)):=by
    rw [A.zHa]
    exact (htrial.add hmean).sub henc
  refine ⟨A.zxX htrial,?_,?_,?_⟩
  · rw [A.zvk]
    exact hb
  · intro m
    apply A.zG9 (by rw [A.zvk]; exact htrial) hs.le
      (zero_le_one.trans (znk hC hm.B_pos j m))
    rw [A.zvk]
    exact hc m
  · intro m
    apply A.zG9 hres hs.le
      (mul_nonneg (zzr hC hm.B_pos hm.K_pos j m) (pow_nonneg hη.le _))
    rw [A.zHa]
    exact hd m
lemma XGz {s:ℝ} (hs:0 < s)
    {reference H: ∀ x:M,CT x} {r₀ r:ℝ} (hgap:r₀ < r)
    {L:ℕ} {B K:ℕ→ ℝ→ ℝ} {C:ℕ→ ℝ} (hC: ∀ m,1≤ C m)
    (hH:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (H x)))
    (hH0: ∀ x,‖A.zaC H x - A.zaC reference x‖ ≤ r₀)
    (hbH: ∀ m,A.TW s m (C m) H) (steps:ℕ):
    ∃ η₀:ℝ,0 < η₀∧η₀≤ 1∧ ∀ η:ℝ,0 < η→ η≤ η₀→
      ∀ T:(∀ x:M,CT x)→ ∀ x:M,CT x,
      zdd univ s (A.zaC reference) r L
        (zee η (A.zfy T)) B K→
      ∀ j≤ steps,
        ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
          (fun x=>TotalSpace.mk' TF x (A.zfz H T j x))∧
        zaW univ (A.zaC reference) r (A.zaC (A.zfz H T j))∧
        (∀ m,A.TW s m (zdy L C B j m) (A.zfz H T j))∧
        (∀ m,A.TW s m (zdR L C B K j m * η ^ (j + 1))
          (A.zfz H T j + T (A.zfz H T j) - H)):=by
  obtain ⟨η₀,hη₀,hη₁,ht⟩:=A.zPV
    (B:=B) (K:=K) hgap hC steps
  exact ⟨η₀,hη₀,hη₁,ht s hs reference H hH hH0 hbH⟩
end SmoothingAtlas
end SR.FS
end
section
open scoped ContDiff Manifold Topology
namespace SR.FS
open Set Manifold Bundle
local instance XFN:NormedAddCommGroup TF:=inferInstance
local instance XFO:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance XFL: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XFM: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XFP (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XFQ (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zPK (H: ∀ x:M,CT x)
    (T:(∀ x:M,CT x)→ ∀ x:M,CT x)
    (hH: ∀ p v w,H p v w=H p w v)
    (hT: ∀ u,(∀ p v w,u p v w=u p w v)→ ∀ p v w,T u p v w=T u p w v)
    (j:ℕ): ∀ p v w,A.zfz H T j p v w=A.zfz H T j p w v:=by
  induction j with
  | zero=>simpa only [A.ZUs] using hH
  | succ j ih=>
    rw [A.ZUr]
    intro p v w
    change H p v w - T (A.zfz H T j) p v w=
      H p w v - T (A.zfz H T j) p w v
    rw [hH p v w,hT _ ih p v w]
end SmoothingAtlas
end SR.FS
end
section
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open Set Manifold Bundle zae WE zbx
open JP (Base)
open JP.Perturbation
local instance XG1:NormedAddCommGroup TF:=inferInstance
local instance XG2:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XGZ: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XG0: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XG3 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XG4 (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zh0
    {n:A.centers→ ℕ} {P:(i:A.centers)→ Fin 3→ Fin (n i)→ JP.Expression}
    (p: ∀ i,Fin 3→ zc7 (P i)) {ρ R:ℝ} (hρ:0 < ρ)
    (reference: ∀ x:M,CT x)
    (href:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (reference x))) (q:ℕ):
    let L:=Finset.univ.sup (fun i:A.centers=>zat (P i)+1+(q+1)*(zat (P i)+1))
    let loss:=Finset.univ.sup (fun i:A.centers=>zaK (P i))
    ∀ r:ℝ,0≤ r→
      (∀ f:Base→ A.centers→ TF,ContDiff ℝ ∞ f→
        zaW univ (A.zaC reference) r f→ ∀ i:A.centers,
        zaW univ (A.zaw i reference) (A.zeR*r)
          (A.zaw i (A.zdt f)))∧ ∃ β κ:ℕ→ ℝ→ ℝ,
      ∀ {ε τ:ℝ} {s:ℝ≥0}
        (d: ∀ i,zcs (P i) ε τ s (A.zeR*r) ρ R (A.zaw i reference)),
      (∀ i,(d i).Fits (p i))→ 0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      0≤ ε→ ε≤ 1→ τ / s + ε / τ ^ loss≤ 1→ ∀ δ:ℝ,0 < δ→
      zdd univ s (A.zaC reference) r L
        (zee (τ / s + ε / τ ^ loss)
          (A.zfy (A.zgj (fun i=>(d i).mean hρ δ q)))) β κ:=by
  classical
  dsimp only
  let Ls:=fun i:A.centers=>zat (P i)+1+(q+1)*(zat (P i)+1)
  let L:=Finset.univ.sup Ls
  let loss:=Finset.univ.sup (fun i:A.centers=>zaK (P i))
  choose B K hlocal using fun i:A.centers=>ZVG (R:=R) (p i) hρ q
  let B':=fun m C=>1 + ∑ i:A.centers,max 1 (B i m C)
  let K':=fun m C=>1 + ∑ i:A.centers,max 1 (K i m C)
  have hB (m:ℕ) (C:ℝ) (_:1≤ C):1≤ B' m C:=by
    have hn:0≤ ∑ i:A.centers,max 1 (B i m C):=
      Finset.sum_nonneg (fun _ _=>zero_le_one.trans (le_max_left _ _))
    change 1≤ 1 + ∑ i:A.centers,max 1 (B i m C)
    linarith
  have hK (m:ℕ) (C:ℝ) (_:1≤ C):1≤ K' m C:=by
    have hn:0≤ ∑ i:A.centers,max 1 (K i m C):=
      Finset.sum_nonneg (fun _ _=>zero_le_one.trans (le_max_left _ _))
    change 1≤ 1 + ∑ i:A.centers,max 1 (K i m C)
    linarith
  have hBle (i:A.centers) (m:ℕ) (C:ℝ):B i m C≤ B' m C:=by
    have h:=Finset.single_le_sum (s:=(Finset.univ:Finset A.centers))
      (f:=fun j=>max 1 (B j m C)) (fun _ _=>zero_le_one.trans (le_max_left _ _)) (Finset.mem_univ i)
    change B i m C≤ 1 + ∑ j:A.centers,max 1 (B j m C)
    linarith [le_max_right 1 (B i m C)]
  have hKle (i:A.centers) (m:ℕ) (C:ℝ):K i m C≤ K' m C:=by
    have h:=Finset.single_le_sum (s:=(Finset.univ:Finset A.centers))
      (f:=fun j=>max 1 (K j m C)) (fun _ _=>zero_le_one.trans (le_max_left _ _)) (Finset.mem_univ i)
    change K i m C≤ 1 + ∑ j:A.centers,max 1 (K j m C)
    linarith [le_max_right 1 (K i m C)]
  have hall:=A.zRl reference href L B' K' hB hK
  intro r hr
  obtain ⟨hball,β,κ,hm⟩:=hall r hr
  refine ⟨hball,β,κ,?_⟩
  intro ε τ s d hd hτ hs hτs hs1 hε hε1 hsmall δ hδ
  let η:=τ / s + ε / τ ^ loss
  have hη:0 < η:=add_pos_of_pos_of_nonneg (div_pos hτ hs)
    (div_nonneg hε (pow_nonneg hτ.le _))
  have hηle (i:A.centers):τ / s + ε / τ ^ zaK (P i)≤ η:=by
    change τ / s + ε / τ ^ zaK (P i)≤ τ / s + ε / τ ^ loss
    apply add_le_add le_rfl
    apply div_le_div_of_nonneg_left hε (pow_pos hτ _)
    apply pow_le_pow_of_le_one hτ.le (hτs.trans hs1)
    exact Finset.le_sup (f:=fun i:A.centers=>zaK (P i)) (Finset.mem_univ i)
  have hηi (i:A.centers):0 < τ / s + ε / τ ^ zaK (P i):=
    add_pos_of_pos_of_nonneg (div_pos hτ hs) (div_nonneg hε (pow_nonneg hτ.le _))
  have hL (i:A.centers):Ls i≤ L:=Finset.le_sup (Finset.mem_univ i)
  have hmi (i:A.centers):=hlocal i (d i) (hd i) hτ hs hτs hs1 hε hε1
    ((hηle i).trans hsmall) δ hδ
  apply hm hs hs1 η hη (fun i=>(d i).mean hρ δ q)
  · intro i f _ _
    exact (d i).zAi hρ δ q f
  · intro i m C f hC hf hb hbf
    have hh:=(hmi i).value _ (hηi i) ((hηle i).trans hsmall) m C f hC hf.contDiffOn hb
      (hbf.zaH (Nat.add_le_add_left (hL i) m))
    rw [zlw (hηi i).ne'] at hh
    apply hh.mono_const
    calc
      _≤ η * B i m C:=mul_le_mul_of_nonneg_right (hηle i)
        (zero_le_one.trans ((hmi i).B_pos m C hC))
      _≤ _:=mul_le_mul_of_nonneg_left (hBle i m C) hη.le
  · intro i m C D f g hC hD hf hg hbf hbg hbf' hbg' hdiff
    have hh:=(hmi i).difference _ (hηi i) ((hηle i).trans hsmall) m C D f g hC hD
      hf.contDiffOn hg.contDiffOn hbf hbg
      (hbf'.zaH (Nat.add_le_add_left (hL i) m))
      (hbg'.zaH (Nat.add_le_add_left (hL i) m))
      (hdiff.zaH (Nat.add_le_add_left (hL i) m))
    rw [zlw (hηi i).ne'] at hh
    apply hh.mono_const
    apply mul_le_mul_of_nonneg_right _ hD
    exact mul_le_mul (hKle i m C) (hηle i)
      (hηi i).le (zero_le_one.trans (hK m C hC))
lemma ZhZ
    {n:A.centers→ ℕ} {P:(i:A.centers)→ Fin 3→ Fin (n i)→ JP.Expression}
    (p: ∀ i,Fin 3→ zc7 (P i)) {ρ R:ℝ} (hρ:0 < ρ)
    (reference: ∀ x:M,CT x)
    (href:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (reference x))) (q:ℕ):
    let L:=Finset.univ.sup (fun i:A.centers=>zat (P i)+1+(q+1)*(zat (P i)+1))
    let loss:=Finset.univ.sup (fun i:A.centers=>zaK (P i))
    ∃ D₀:ℝ,1≤ D₀∧ ∀ r:ℝ,0≤ r→
      (∀ f:Base→ A.centers→ TF,ContDiff ℝ ∞ f→
        zaW univ (A.zaC reference) r f→ ∀ i:A.centers,
        zaW univ (A.zaw i reference) (D₀*r)
          (A.zaw i (A.zdt f)))∧ ∃ β κ:ℕ→ ℝ→ ℝ,
      ∀ {ε τ:ℝ} {s:ℝ≥0}
        (d: ∀ i,zcs (P i) ε τ s (D₀*r) ρ R (A.zaw i reference)),
      (∀ i,(d i).Fits (p i))→ 0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      0≤ ε→ ε≤ 1→ τ / s + ε / τ ^ loss≤ 1→ ∀ δ:ℝ,0 < δ→
      zdd univ s (A.zaC reference) r L
        (zee (τ / s + ε / τ ^ loss)
          (A.zfy (A.zgj (fun i=>(d i).mean hρ δ q)))) β κ:=by
  exact ⟨A.zeR,A.zw8,
    A.Zh0 (R:=R) p hρ reference href q⟩
lemma XH5
    {n:A.centers→ ℕ} {P:(i:A.centers)→ Fin 3→ Fin (n i)→ JP.Expression}
    (p: ∀ i,Fin 3→ zc7 (P i)) {ρ R r:ℝ} (hρ:0 < ρ) (hr:0≤ r)
    (reference: ∀ x:M,CT x)
    (href:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (reference x))) (q:ℕ):
    let L:=Finset.univ.sup (fun i:A.centers=>zat (P i)+1+(q+1)*(zat (P i)+1))
    let loss:=Finset.univ.sup (fun i:A.centers=>zaK (P i))
    ∃ D₀:ℝ,1≤ D₀∧
      (∀ f:Base→ A.centers→ TF,ContDiff ℝ ∞ f→
        zaW univ (A.zaC reference) r f→ ∀ i:A.centers,
        zaW univ (A.zaw i reference) (D₀*r)
          (A.zaw i (A.zdt f)))∧ ∃ β κ:ℕ→ ℝ→ ℝ,
      ∀ {ε τ:ℝ} {s:ℝ≥0}
        (d: ∀ i,zcs (P i) ε τ s (D₀*r) ρ R (A.zaw i reference)),
      (∀ i,(d i).Fits (p i))→ 0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      0≤ ε→ ε≤ 1→ τ / s + ε / τ ^ loss≤ 1→ ∀ δ:ℝ,0 < δ→
      zdd univ s (A.zaC reference) r L
        (zee (τ / s + ε / τ ^ loss)
          (A.zfy (A.zgj (fun i=>(d i).mean hρ δ q)))) β κ:=by
  obtain ⟨D₀,hD₀,h⟩:=A.ZhZ (R:=R) p hρ reference href q
  obtain ⟨hball,β,κ,hm⟩:=h r hr
  exact ⟨D₀,hD₀,hball,β,κ,hm⟩
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open zae zai WE zbx
open JP (Base)
open JP.Perturbation
local instance XAx:NormedAddCommGroup TF:=inferInstance
local instance XAy:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XAv: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XAw: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XAz (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XAA (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zdq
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
    ∃ r D₀:ℝ,0 < r∧1≤ D₀∧D₀*r≤ r₁∧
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
  obtain ⟨D₀,hD₀,hall⟩:=A.ZhZ (R:=R) p hρ reference href q
  have hDpos:0 < D₀:=zero_lt_one.trans_le hD₀
  let r:=r₁/(2*D₀)
  have hr:0 < r:=div_pos hr₁ (mul_pos (by norm_num) hDpos)
  have hDr:D₀*r=r₁/2:=by dsimp [r]; field_simp
  obtain ⟨hball,β,κ,hm⟩:=hall r hr.le
  refine ⟨r,D₀,hr,hD₀,?_,β,κ,?_⟩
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
local instance XAV:NormedAddCommGroup TF:=inferInstance
local instance XAW:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XAT: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XAU: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XAX (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XAY (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZLW
    {n:A.centers→ ℕ} {P:(k:A.centers)→ Fin 3→ Fin (n k)→ JP.Expression}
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
      ∀ τ δ:ℝ,0 < τ→ τ≤ s→ τ/s≤ η₀→ 0 < δ→ δ≤ τ→
      ∀ d: ∀ i,zcs (P i) 0 τ s (D₀*r) ρ R (A.zaw i reference),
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
        (∀ m,A.TW τ m (T m*(δ*(τ/s)^(q+1)+δ^3/τ))
          (zaA (G+X) - zaA G - δ^2 • H)):=by
  obtain ⟨r,D₀,hr,hD₀,hDr,β,κ,hmean⟩:=A.Zdq
    p hr₁ hρ reference href Q w hw q
  refine ⟨r,D₀,hr,hD₀,hDr,?_⟩
  intro C hC
  let L:=Finset.univ.sup (fun i:A.centers=>zat (P i)+1+(q+1)*(zat (P i)+1))
  let Cu:=fun m=>max 1 (zdy L C β q m)
  let E:=fun m=>max 1 (zdR L C β κ q m)
  have hCu (m):0≤ Cu m:=zero_le_one.trans (le_max_left _ _)
  have hE (m):0≤ E m:=zero_le_one.trans (le_max_left _ _)
  obtain ⟨ρ₀,B,T,hρ₀,hB,hT,hsmall⟩:=A.ZBG F hF p hρ
    (fun _=>D₀*r) (fun _=>r₁) (fun i=>A.zaw i reference)
    d₀ hImm hgood D hD Cu E hCu hE q
  obtain ⟨η₀,hη₀,hη₁,hmeanUniform⟩:=hmean C hC q
  refine ⟨ρ₀,η₀,B,T,hρ₀,hη₀,hη₁,hB,hT,?_⟩
  intro G hG b hb hbρ hclose s hs hs1 hd H hH hsym hnear hbC τ δ hτ hτs hη hδ hδτ d hfit hphase hmap hcut hform hsup hK
  have hbuild:=hmeanUniform s hs hs1 H hH hsym hnear hbC
  have hphase' (i j):zaB ((d i).phase j)=za5 (w i j • (Q i).ξ j):=by
    rw [hphase i]
    exact hphase₀ i j
  obtain ⟨u,hu,_,_,hball,hsize,herror⟩:=hbuild 0 τ hτ hτs (le_refl 0) (by norm_num)
    (by simpa only [zero_div,add_zero] using hη) d hfit hphase' hcut hform hsup δ hδ q le_rfl
  have hbu (m):A.TW s m (Cu m) u:=
    fun k=>(hsize m k).mono_const (le_max_right _ _)
  have hmu (m):A.TW τ m (E m*δ^2*(τ/s)^(q+1))
      (A.zba (fun i=>(d i).zf1 hρ δ q (A.zaw i u)) - δ^2 • H):=by
    intro k
    have hh:=(herror m k).zdg hτ.le hτs
    simp only [zero_div,add_zero] at hh
    apply hh.mono_const
    calc
      δ^2*(zdR L C β κ q m*(τ/s)^(q+1))≤
          δ^2*(E m*(τ/s)^(q+1)):=mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (div_nonneg hτ.le hs.le) _)) (sq_nonneg δ)
      _=_:=by ring
  exact hsmall G hG b hb hbρ hclose d hfit hphase hmap hτ hs hτs hs1 hd hK
    δ hδ.le hδτ u H hu hH hball hbu hmu
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR.FS
open JP JP.Perturbation zae zai WE zbx
local instance XHp:NormedAddCommGroup TF:=inferInstance
local instance XHq:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XHn: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XHo: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XHr (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XHs (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zej (Q:A.centers→ zaT) (w:A.centers→ Fin 3→ ℝ)
    (a:A.centers × Fin 3):M→ ℝ:=
  restore (a.1:M) (A.outer a.1)
    (za5 (w a.1 a.2 • (Q a.1).ξ a.2) ∘ pI)
lemma ZVZ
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
  classical
  obtain ⟨ρd,p,hρd,hdata⟩:=A.ZVD F hF Q w hw Ω U K
    hΩ hU hK hUK hKΩ hImm hgood hsupport U₀ hU₀ K₀ hU₀K hSU₀
    (fun i=>A.zaw i reference) hmargin P hP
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
    1 zero_lt_one le_rfl hPF 1 r₁ le_rfl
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
  obtain ⟨r,D₀,hr,hD₀,hDr,hsmall⟩:=A.ZLW
    F hF hr₁ hρ reference href p d₀ Q w hw hlinear₀ hImmQ hgoodQ' P hP q
  refine ⟨r,hr,?_⟩
  intro C hC
  obtain ⟨ρs,η₀,B,T,hρs,hη₀,hη₁,hB,hT,hstep⟩:=hsmall C hC
  refine ⟨min ρd ρs,η₀,B,T,lt_min hρd hρs,hη₀,hη₁,hB,hT,?_⟩
  intro G hG b hb hbr hclose s hs hs1 hp H hH hsym hnear hHC τ δ hτ hτs hη hδ hδτ
  have hrealize:=hstep G hG b hb (hbr.trans_le (min_le_right _ _)) hclose
    s hs hs1 hp H hH hsym hnear hHC
  obtain ⟨d,hfit,hmap,hphase,hsupport',_,hcut,hform,hsup⟩:=
    hdata G hG b hb (hbr.trans_le (min_le_left _ _)) hclose s hs hs1 hp τ (D₀*r) hDr
  have hph (i):(d i).phase=(d₀ i).phase:=(hphase i).trans (hphase₀ i).symm
  have hK' (i j):(zad ((d i).support j):Set SM.Base) ⊆
      (zad (A.zan i):Set SM.Base):=by
    rw [hsupport' i]
  exact hrealize τ δ hτ hτs hη hδ hδτ d hfit hph hmap hcut hform hsup hK'
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Filter
open scoped ContDiff Manifold Topology
namespace SR.FS
open zai
open JP (pI)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
lemma ZiI
    {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F:M→ V) (k:A.centers)
    (houter: ∀ x∈ tsupport (A.weight k),A.outer k=ᶠ[𝓝 x] (fun _=>1))
    {p:M} (hp:p∈ tsupport (A.weight k)):
    A.zab k F=ᶠ[𝓝 (ccV (k:M) p)]
      F ∘ (ccV (k:M)).symm:=by
  let x:=pI (chart (k:M) p)
  let inv:SM.Base→ M:=fun z=>(chart (k:M)).symm (pI.symm z)
  have hpS:=A.weight_support k hp
  have hinv:inv x=p:=by
    dsimp [inv,x]
    rw [LinearIsometryEquiv.symm_apply_apply,(chart (k:M)).left_inv hpS]
  have hc:ContinuousAt inv x:=by
    apply ContinuousAt.comp
    · apply (chart (k:M)).continuousAt_symm
      simpa only [x,LinearIsometryEquiv.symm_apply_apply] using (chart (k:M)).map_source hpS
    · exact pI.symm.continuous.continuousAt
  have ht:Tendsto inv (𝓝 x) (𝓝 p):=by simpa only [ContinuousAt,hinv] using hc
  have ho: ∀ᶠ z in 𝓝 x,A.outer k (inv z)=1:=(houter p hp).comp_tendsto ht
  have htarget: ∀ᶠ z in 𝓝 x,
      pI.symm z∈ (chart (k:M)).target:=
    ((chart (k:M)).open_target.preimage pI.symm.continuous).mem_nhds
      (by simpa only [Set.mem_preimage,x,LinearIsometryEquiv.symm_apply_apply] using
        (chart (k:M)).map_source hpS)
  change ∀ᶠ z in 𝓝 x,A.zab k F z=F ((ccV (k:M)).symm z)
  filter_upwards [ho,htarget] with z hz htgt
  change localize (k:M) (A.outer k) F (pI.symm z)=_
  rw [localize,indicator_of_mem htgt]
  change A.outer k (inv z)^2 • F (inv z)=_
  rw [hz,one_pow,one_smul]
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
end SR.FS
end
section
namespace SR.zbr
open Filter
open scoped Topology ContDiff
variable {E V:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
public def zm4 (F:E→ V) (U:ℕ→ E→ V) (N:ℕ) (x:E):V:=
  F x + ∑ n∈ Finset.range N,U n x
public def zjv (F:E→ V) (U:ℕ→ E→ V) (x:E):V:=
  F x + ∑' n,U n x
lemma Zgc {F:E→ V} {U:ℕ→ E→ V} {ρ:ℕ→ ℝ}
    (hF:ContDiff ℝ ∞ F) (hU: ∀ n,ContDiff ℝ ∞ (U n)) (hρ:Summable ρ)
    (hbound: ∀ m:ℕ,∀ᶠ n in atTop,
      ∀ x,‖iteratedFDeriv ℝ m (U n) x‖ ≤ ρ n):
    ContDiff ℝ ∞ (zjv F U):=by
  apply hF.add
  apply contDiff_tsum_of_eventually (N:= ⊤) hU (fun _ _=>hρ)
  intro m _
  simpa only [Nat.cofinite_eq_atTop] using hbound m
lemma ZAM {F:E→ V} {U:ℕ→ E→ V} {ρ:ℕ→ ℝ}
    (hF:ContDiff ℝ ∞ F) (hU: ∀ n,ContDiff ℝ ∞ (U n)) (hρ:Summable ρ)
    (hbound: ∀ m:ℕ,∀ᶠ n in atTop,
      ∀ x,‖iteratedFDeriv ℝ m (U n) x‖ ≤ ρ n) (x:E):
    HasFDerivAt (zjv F U)
      (fderiv ℝ F x + ∑' n,fderiv ℝ (U n) x) x:=by
  have hb0: ∀ᶠ n in atTop,∀ y∈ (Set.univ:Set E),‖U n y‖ ≤ ρ n:=by
    filter_upwards [hbound 0] with n hn y _
    simpa only [norm_iteratedFDeriv_zero] using hn y
  have hb1: ∀ᶠ n in atTop,∀ y∈ (Set.univ:Set E),
      ‖fderiv ℝ (U n) y‖ ≤ ρ n:=by
    filter_upwards [hbound 1] with n hn y _
    simpa only [norm_iteratedFDeriv_one] using hn y
  have hval:=tendstoUniformlyOn_tsum_nat_eventually hρ hb0
  have hder:=tendstoUniformlyOn_tsum_nat_eventually hρ hb1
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
lemma Zhl {F:E→ V} {U:ℕ→ E→ V} {ρ:ℕ→ ℝ}
    (hF:ContDiff ℝ ∞ F) (hU: ∀ n,ContDiff ℝ ∞ (U n)) (hρ:Summable ρ)
    (hbound: ∀ m:ℕ,∀ᶠ n in atTop,
      ∀ x,‖iteratedFDeriv ℝ m (U n) x‖ ≤ ρ n) (x:E):
    Tendsto (fun N=>fderiv ℝ (zm4 F U N) x) atTop
      (𝓝 (fderiv ℝ (zjv F U) x)):=by
  have hb1: ∀ᶠ n in atTop,∀ y∈ (Set.univ:Set E),
      ‖fderiv ℝ (U n) y‖ ≤ ρ n:=by
    filter_upwards [hbound 1] with n hn y _
    simpa only [norm_iteratedFDeriv_one] using hn y
  have hder:=(tendstoUniformlyOn_tsum_nat_eventually hρ hb1).tendsto_at (Set.mem_univ x)
  have hfinite (N:ℕ):fderiv ℝ (zm4 F U N) x=
      fderiv ℝ F x + ∑ n∈ Finset.range N,fderiv ℝ (U n) x:=by
    exact ((hF.differentiable (by simp) x).hasFDerivAt.add
      (HasFDerivAt.fun_sum fun n _=>
        ((hU n).differentiable (by simp) x).hasFDerivAt)).fderiv
  simp_rw [hfinite]
  rw [(ZAM hF hU hρ hbound x).fderiv]
  exact tendsto_const_nhds.add hder
lemma zZv {F:E→ V} {U:ℕ→ E→ V} {ρ:ℕ→ ℝ}
    (hF:ContDiff ℝ ∞ F) (hU: ∀ n,ContDiff ℝ ∞ (U n)) (hρ:Summable ρ)
    (hbound: ∀ m:ℕ,∀ᶠ n in atTop,
      ∀ x,‖iteratedFDeriv ℝ m (U n) x‖ ≤ ρ n)
    (g:E→ E→ E→ ℝ)
    (hmetric: ∀ x v w,Tendsto
      (fun N=>inner ℝ (fderiv ℝ (zm4 F U N) x v)
        (fderiv ℝ (zm4 F U N) x w)) atTop (𝓝 (g x v w))):
    ∀ x v w,inner ℝ (fderiv ℝ (zjv F U) x v)
      (fderiv ℝ (zjv F U) x w)=g x v w:=by
  intro x v w
  have hd:=Zhl hF hU hρ hbound x
  have hv:=((ContinuousLinearMap.apply ℝ V v).continuous.tendsto _).comp hd
  have hw:=((ContinuousLinearMap.apply ℝ V w).continuous.tendsto _).comp hd
  exact tendsto_nhds_unique (hv.inner hw) (hmetric x v w)
lemma Xqh
    {F:E→ V} {U:ℕ→ E→ V} {ρ ε:ℕ→ ℝ}
    (hF:ContDiff ℝ ∞ F) (hU: ∀ n,ContDiff ℝ ∞ (U n)) (hρ:Summable ρ)
    (hbound: ∀ m:ℕ,∀ᶠ n in atTop,
      ∀ x,‖iteratedFDeriv ℝ m (U n) x‖ ≤ ρ n)
    (g:E→ E→ E→ ℝ) (hε:Tendsto ε atTop (𝓝 0))
    (herror: ∀ n x v w,
      |inner ℝ (fderiv ℝ (zm4 F U n) x v)
        (fderiv ℝ (zm4 F U n) x w) - g x v w| ≤ ε n * ‖v‖ * ‖w‖):
    ∀ x v w,inner ℝ (fderiv ℝ (zjv F U) x v)
      (fderiv ℝ (zjv F U) x w)=g x v w:=by
  apply zZv hF hU hρ hbound g
  intro x v w
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun n=>norm_nonneg _) (fun n=> ?_)
    (show Tendsto (fun n=>ε n * ‖v‖ * ‖w‖) atTop (𝓝 0) from by
      simpa only [zero_mul] using (hε.mul_const ‖v‖).mul_const ‖w‖)
  simpa only [Real.norm_eq_abs] using herror n x v w
lemma Xqg {F:E→ V} {U:ℕ→ E→ V} {ρ:ℕ→ ℝ}
    (hF:ContDiff ℝ ∞ F) (hU: ∀ n,ContDiff ℝ ∞ (U n)) (hρ:Summable ρ)
    (hbound: ∀ m:ℕ,∀ᶠ n in atTop,
      ∀ x,‖iteratedFDeriv ℝ m (U n) x‖ ≤ ρ n)
    (g:E→ E→ E→ ℝ)
    (hmetric: ∀ x v w,Tendsto
      (fun N=>inner ℝ (fderiv ℝ (zm4 F U N) x v)
        (fderiv ℝ (zm4 F U N) x w)) atTop (𝓝 (g x v w)))
    (hpos: ∀ x v,v≠ 0→ 0 < g x v v):
    ContDiff ℝ ∞ (zjv F U)∧
      ∀ x,Function.Injective (fderiv ℝ (zjv F U) x):=by
  refine ⟨Zgc hF hU hρ hbound,?_⟩
  have hm:=zZv hF hU hρ hbound g hmetric
  intro x v w hvw
  apply sub_eq_zero.mp
  by_contra hne
  have hz:fderiv ℝ (zjv F U) x (v - w)=0:=by
    rw [map_sub,hvw,sub_self]
  have hp:=hm x (v - w) (v - w)
  rw [hz,inner_zero_left] at hp
  exact (ne_of_gt (hpos x (v - w) hne)) hp.symm
end SR.zbr
end
section
namespace SR.zbr
open Filter Manifold
open scoped Topology ContDiff
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
public def zjY (F:M→ Space) (U:ℕ→ M→ Space) (N:ℕ) (x:M):Space:=
  F x + ∑ n∈ Finset.range N,U n x
public def zhj (F:M→ Space) (U:ℕ→ M→ Space) (x:M):Space:=
  F x + ∑' n,U n x
lemma zZP {F:M→ Space} {K:Plane→ Space} (p:M)
    (hK:ContDiff ℝ ∞ K)
    (heq:F=ᶠ[𝓝 p] K ∘ extChartAt pM p):
    ContMDiffAt pM sM ∞ F p∧
      mfderiv pM sM F p=
        fderiv ℝ K (extChartAt pM p p):=by
  have hs:ContMDiffAt pM sM ∞
      (K ∘ extChartAt pM p) p:=
    hK.contMDiff.contMDiffAt.comp p contMDiffAt_extChartAt
  refine ⟨hs.congr_of_eventuallyEq heq,?_⟩
  have hd:=heq.mfderiv_eq (I:=pM) (I':=sM)
  rw [mfderiv_comp p (hK.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
    ((contMDiffAt_extChartAt (I:=pM) (x:=p) (n:= ∞)).mdifferentiableAt
      (by simp)),mfderiv_eq_fderiv,mfderiv_extChartAt_self] at hd
  change (mfderiv pM sM F p:Plane→L[ℝ] Space)=
    (ContinuousLinearMap.id ℝ Space).comp
      ((fderiv ℝ K (extChartAt pM p p)).comp
        (ContinuousLinearMap.id ℝ Plane)) at hd
  simpa only [ContinuousLinearMap.id_comp,ContinuousLinearMap.comp_id] using hd
lemma ZEq
    {F:M→ Space} {U:ℕ→ M→ Space}
    (K:M→ Plane→ Space) (A:M→ ℕ→ Plane→ Space)
    (ρ:M→ ℕ→ ℝ)
    (hK: ∀ p,ContDiff ℝ ∞ (K p))
    (hA: ∀ p n,ContDiff ℝ ∞ (A p n))
    (hρ: ∀ p,Summable (ρ p))
    (hbound: ∀ p m,∀ᶠ n in atTop,
      ∀ x,‖iteratedFDeriv ℝ m (A p n) x‖ ≤ ρ p n)
    (heq: ∀ p,∀ᶠ x in 𝓝 p,
      F x=K p (extChartAt pM p x)∧
      ∀ n,U n x=A p n (extChartAt pM p x)):
    ContMDiff pM sM ∞ (zhj F U)∧
      ∀ p,Tendsto (fun N=>mfderiv pM sM
        (zjY F U N) p) atTop
        (𝓝 (mfderiv pM sM (zhj F U) p)):=by
  have hl (p:M):zhj F U=ᶠ[𝓝 p]
      zjv (K p) (A p) ∘ extChartAt pM p:=by
    filter_upwards [heq p] with x hx
    simp only [zhj,zjv,Function.comp_apply,hx.1,hx.2]
  have hs (p:M):=zZP p
    (Zgc (hK p) (hA p) (hρ p) (hbound p)) (hl p)
  refine ⟨fun p=>(hs p).1,?_⟩
  intro p
  have hf (N:ℕ):mfderiv pM sM
      (zjY F U N) p=
      fderiv ℝ (zm4 (K p) (A p) N) (extChartAt pM p p):=by
    apply (zZP p
      ((hK p).add (ContDiff.sum (fun n _=>hA p n))) ?_).2
    filter_upwards [heq p] with x hx
    simp only [zjY,Function.comp_apply,hx.1,hx.2]
  simp_rw [hf,(hs p).2]
  exact Zhl (hK p) (hA p) (hρ p) (hbound p) _
variable [T2Space M] [SecondCountableTopology M] [CompactSpace M]
omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
lemma Xre
    {F:M→ Space} {U:ℕ→ M→ Space}
    (K:M→ Plane→ Space) (A:M→ ℕ→ Plane→ Space)
    (ρ:M→ ℕ→ ℝ)
    (hK: ∀ p,ContDiff ℝ ∞ (K p))
    (hA: ∀ p n,ContDiff ℝ ∞ (A p n))
    (hρ: ∀ p,Summable (ρ p))
    (hbound: ∀ p m,∀ᶠ n in atTop,
      ∀ x,‖iteratedFDeriv ℝ m (A p n) x‖ ≤ ρ p n)
    (heq: ∀ p,∀ᶠ x in 𝓝 p,
      F x=K p (extChartAt pM p x)∧
      ∀ n,U n x=A p n (extChartAt pM p x))
    (g:SmoothMetric M)
    (hmetric: ∀ p (v w:TangentSpace pM p),Tendsto
      (fun N=>@inner ℝ Space _
        (mfderiv pM sM (zjY F U N) p v:Space)
        (mfderiv pM sM (zjY F U N) p w:Space))
      atTop (𝓝 (g.inner p v w))):
    IsSmoothIsometricImmersion M g (zhj F U):=by
  obtain ⟨hs,hd⟩:=ZEq K A ρ hK hA hρ hbound heq
  refine ⟨hs,?_⟩
  intro p v w
  have hd':Tendsto (fun N=>(mfderiv pM sM
      (zjY F U N) p:Plane→L[ℝ] Space)) atTop
      (𝓝 (mfderiv pM sM (zhj F U) p:Plane→L[ℝ] Space)):=hd p
  have hv:=((ContinuousLinearMap.apply ℝ Space (show Plane from v)).continuous.tendsto _).comp hd'
  have hw:=((ContinuousLinearMap.apply ℝ Space (show Plane from w)).continuous.tendsto _).comp hd'
  exact tendsto_nhds_unique (hv.inner hw) (hmetric p v w)
end SR.zbr
end
section
open Filter Manifold
open scoped Topology ContDiff
namespace SR.zbr
variable {E V:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
end SR.zbr
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open JP JP.Perturbation WE
open zbr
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
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR.FS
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
local instance Xp2 (p:M):NormedSpace ℝ (CT p):=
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
end SR.FS
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR.zai
open SM
public def ziq (P:zaT) (xi:Fin 3→ Base):
    zae.Tensor→L[ℝ] zae.Tensor:=
  ∑ i,(P.Q i).smulRight (zdC (xi i))
lemma ZbP (P:zaT) (xi:Fin 3→ Base)
    (H:zae.Tensor):
    ziq P xi H= ∑ i,P.Q i H • zdC (xi i):=by
  simp only [ziq,sum_apply,ContinuousLinearMap.smulRight_apply]
lemma zM7 (P:zaT):
    ziq P P.ξ=ContinuousLinearMap.id ℝ zae.Tensor:=by
  apply ContinuousLinearMap.ext
  intro H
  exact (ZbP P P.ξ H).trans (P.decomposition H)
lemma zFr (P:zaT):
    ContDiff ℝ ∞ (ziq P):=by
  apply ContDiff.sum
  intro i _
  apply contDiff_const.smulRight
  apply contDiff_pi.mpr
  intro j
  fin_cases j <;> simp only [zdC,Matrix.cons_val_zero',
    Matrix.cons_val_succ'] <;> fun_prop
public def zkQ (P:zaT) (xi:Fin 3→ Base) (i:Fin 3):
    zae.Tensor→L[ℝ] ℝ:=
  (P.Q i).comp (ziq P xi).inverse
lemma ZbO (P:zaT) (i:Fin 3):
    zkQ P P.ξ i=P.Q i:=by
  simp only [zkQ,zM7,
    ContinuousLinearMap.inverse_id,ContinuousLinearMap.comp_id]
lemma ZbQ (P:zaT) {xi:Fin 3→ Base}
    (hxi:(ziq P xi).IsInvertible) (H:zae.Tensor):
    ∑ i,zkQ P xi i H • zdC (xi i)=H:=by
  calc
    _=ziq P xi ((ziq P xi).inverse H):=
      (ZbP P xi _).symm
    _=H:=hxi.self_apply_inverse H
lemma zM6 (P:zaT) {xi:Fin 3→ Base}
    (hxi:(ziq P xi).IsInvertible) (i:Fin 3):
    ContDiffAt ℝ ∞ (fun z=>zkQ P z i) xi:=
  contDiffAt_const.clm_comp
    (hxi.contDiffAt_map_inverse.comp xi (zFr P).contDiffAt)
public def zFM (P:zaT):Set ((Fin 3→ Base) × zae.Tensor):=
  {z | (ziq P z.1).IsInvertible∧
    (∀ i,z.1 i≠ 0)∧ ∀ i,0 < zkQ P z.1 i z.2}
lemma ZcZ (P:zaT):IsOpen (zFM P):=by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hA: ∀ᶠ w in 𝓝 z,(ziq P w.1).IsInvertible:=
    ((zFr P).continuous.comp continuous_fst).continuousAt.eventually
      (zsw hz.1)
  have hxi: ∀ᶠ w in 𝓝 z,∀ i,w.1 i≠ 0:=by
    rw [Filter.eventually_all]
    intro i
    exact ((continuous_apply i).comp continuous_fst).continuousAt.eventually_ne (hz.2.1 i)
  have hQ: ∀ᶠ w in 𝓝 z,∀ i,0 < zkQ P w.1 i w.2:=by
    rw [Filter.eventually_all]
    intro i
    have hc:ContinuousAt (fun w:(Fin 3→ Base) × zae.Tensor=>
        zkQ P w.1 i w.2) z:=
      (((zM6 P hz.1 i).comp z contDiffAt_fst).clm_apply
        contDiffAt_snd).continuousAt
    exact hc.eventually (lt_mem_nhds (hz.2.2 i))
  exact hA.and (hxi.and hQ)
lemma zJf (P:zaT) {K:Set zae.Tensor}
    (hK:IsCompact K) (hpos: ∀ H∈ K,∀ i,0 < P.Q i H):
    ∃ eps:ℝ,0 < eps∧ ∀ xi:Fin 3→ Base,‖xi-P.ξ‖ < eps→
      (ziq P xi).IsInvertible∧(∀ i,xi i≠ 0)∧
        ∀ H∈ K,∀ i,0 < zkQ P xi i H:=by
  have hA0:(ziq P P.ξ).IsInvertible:=by
    rw [zM7]
    exact ⟨ContinuousLinearEquiv.refl ℝ zae.Tensor,rfl⟩
  have hbase: ∀ᶠ xi in 𝓝 P.ξ,
      (ziq P xi).IsInvertible∧ ∀ i,xi i≠ 0:=by
    apply Filter.Eventually.and
    · exact (zFr P).continuous.continuousAt.eventually (zsw hA0)
    · rw [Filter.eventually_all]
      intro i
      exact (continuous_apply i).continuousAt.eventually_ne (P.nonzero i)
  have hpositive: ∀ᶠ xi in 𝓝 P.ξ,∀ H∈ K,∀ i,
      0 < zkQ P xi i H:=by
    apply hK.eventually_forall_of_forall_eventually
    intro H hH
    have hmem:(P.ξ,H)∈ zFM P:=by
      refine ⟨hA0,P.nonzero,?_⟩
      intro i
      simpa only [ZbO] using hpos H hH i
    exact ((ZcZ P).eventually_mem hmem).mono
      (fun z hz=>hz.2.2)
  obtain ⟨eps,heps,hsmall⟩:=Metric.eventually_nhds_iff.mp (hbase.and hpositive)
  refine ⟨eps,heps,fun xi hnear=> ?_⟩
  have hxi:=hsmall (y:=xi) (by simpa only [dist_eq_norm] using hnear)
  exact ⟨hxi.1.1,hxi.1.2,hxi.2⟩
end SR.zai
end
section
open Set
open scoped ContDiff
namespace SR.zai
open SM
public def zoN (P:zaT) (L:ℝ) (p:Base):Fin 3→ Base:=
  fun i=>P.ξ i + L • p
lemma Zri (P:zaT) (L:ℝ):
    ContDiff ℝ ∞ (zoN P L):=by
  apply contDiff_pi.mpr
  intro i
  exact contDiff_const.add (contDiff_id.const_smul L)
lemma XeQ (P:zaT) (L:ℝ) (p:Base):
    zoN P L p=
      fun i=>zaz (zec (P.ξ i) L) p:=by
  funext i
  exact (zv8 (P.ξ i) L p).symm
lemma Zrh (P:zaT) {L:ℝ} (hL:0≤ L) (p:Base):
    ‖zoN P L p - P.ξ‖ ≤ L * ‖p‖ :=by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hL (norm_nonneg p))).mpr
  intro i
  simp only [zoN,Pi.sub_apply,add_sub_cancel_left,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg hL,le_refl]
public def zy8 (P:zaT) (L:ℝ) (p:Base) (i:Fin 3):
    zae.Tensor→L[ℝ] ℝ:=
  zkQ P (zoN P L p) i
lemma Zrg (P:zaT) (L:ℝ) {p:Base}
    (hp:(ziq P (zoN P L p)).IsInvertible)
    (i:Fin 3):
    ContDiffAt ℝ ∞ (fun x=>zy8 P L x i) p:=
  (zM6 P hp i).comp p
    (Zri P L).contDiffAt
lemma XeP (P:zaT) (L:ℝ) {p:Base}
    (hp:(ziq P (zoN P L p)).IsInvertible)
    (H:zae.Tensor):
    ∑ i,zy8 P L p i H •
      zdC (zaz (zec (P.ξ i) L) p)=H:=by
  simpa only [zy8,zv8,
    zoN] using ZbQ P hp H
lemma Xeh (P:zaT)
    {T:Set zae.Tensor} (hT:IsCompact T)
    (hTpos: ∀ H∈ T,∀ i,0 < P.Q i H)
    {J:Set ziY} (hJ:IsCompact J)
    (hdet: ∀ j∈ J,zj1 j≠ 0):
    ∃ L r:ℝ,0 < L∧0 < r∧
      (∀ p:Base,‖p‖ ≤ r→
        (ziq P (zoN P L p)).IsInvertible∧
        (∀ H∈ T,∀ i,0 < zy8 P L p i H)∧
        (∀ i,ContDiffAt ℝ ∞ (fun x=>zy8 P L x i) p))∧
      ∀ (h:Base→ zae.Tensor) (p:Base),‖p‖ ≤ r→
        (h p,fderiv ℝ h p)∈ J→ ∀ i,
          (∀ v:Base,v≠ 0→
            0 < zcp h (zec (P.ξ i) L) p v v)∧
          ∃ e:OpenPartialHomeomorph Base Base,p∈ e.source∧
            (∀ x,(e x).1=zec (P.ξ i) L x)∧
            ContDiff ℝ ∞ e∧ContDiffOn ℝ ∞ e.symm e.target:=by
  obtain ⟨eps,heps,hpert⟩:=zJf P hT hTpos
  obtain ⟨L,r,hL,hr,hchart⟩:=ZyH hJ hdet P.ξ P.nonzero
  let r':=min r (eps / (2 * L))
  have hr':0 < r':=lt_min hr (div_pos heps (mul_pos (by norm_num) hL))
  refine ⟨L,r',hL,hr',?_,?_⟩
  · intro p hp
    have hnorm:‖zoN P L p - P.ξ‖ < eps:=by
      calc
        _≤ L * ‖p‖ :=Zrh P hL.le p
        _≤ L * (eps / (2 * L)):=
          mul_le_mul_of_nonneg_left (hp.trans (min_le_right _ _)) hL.le
        _=eps / 2:=by field_simp [hL.ne']
        _ < eps:=by linarith
    obtain ⟨hinv,_,hpos⟩:=hpert _ hnorm
    exact ⟨hinv,hpos,fun i=>Zrg P L hinv i⟩
  · intro h p hp hj i
    exact hchart h p (hp.trans (min_le_left _ _)) hj i
lemma XeS (P:zaT) {L r₀:ℝ}
    (hL:0≤ L) (hr₀:0 < r₀):
    ∃ r:ℝ,0 < r∧r≤ r₀∧
      ∃ e:Fin 3→ OpenPartialHomeomorph Base Base,
        (∀ i x,(e i x).1=zec (P.ξ i) L x)∧
        (∀ i,ContDiff ℝ ∞ (e i)∧ContDiffOn ℝ ∞ (e i).symm (e i).target)∧
        ∀ i p,‖p‖ ≤ r→ p∈ (e i).source:=by
  have hcharts (i:Fin 3):
      ∃ e:OpenPartialHomeomorph Base Base,(0:Base)∈ e.source∧
        (∀ x,(e x).1=zec (P.ξ i) L x)∧
        ContDiff ℝ ∞ e∧ContDiffOn ℝ ∞ e.symm e.target:=by
    apply zT9 hL
    simpa only [norm_zero,mul_zero] using norm_pos_iff.mpr (P.nonzero i)
  choose e he0 hephase hesmooth heinverse using hcharts
  let U:Set Base:= ⋂ i,(e i).source
  have hU:IsOpen U:=isOpen_iInter_of_finite (fun i=>(e i).open_source)
  have h0:(0:Base)∈ U:=mem_iInter.mpr he0
  obtain ⟨eps,heps,hball⟩:=Metric.isOpen_iff.mp hU 0 h0
  refine ⟨min r₀ (eps / 2),lt_min hr₀ (half_pos heps),min_le_left _ _,
    e,hephase,fun i=>⟨hesmooth i,heinverse i⟩,?_⟩
  intro i p hp
  have hpball:p∈ Metric.ball (0:Base) eps:=by
    rw [Metric.mem_ball,dist_zero_right]
    exact (hp.trans (min_le_right _ _)).trans_lt (by linarith)
  exact mem_iInter.mp (hball hpball) i
lemma Xed (P:zaT)
    {T:Set zae.Tensor} (hT:IsCompact T)
    (hTpos: ∀ H∈ T,∀ i,0 < P.Q i H)
    {J:Set ziY} (hJ:IsCompact J)
    (hdet: ∀ j∈ J,zj1 j≠ 0):
    ∃ L r eps:ℝ,0 < L∧0 < r∧0 < eps∧
      ∀ ell:Fin 3→ Base,‖ell-P.ξ‖ < eps→ ∀ p:Base,‖p‖ ≤ r→
        let xi:=fun i=>zaz (zec (ell i) L) p
        (ziq P xi).IsInvertible∧(∀ i,xi i≠ 0)∧
        (∀ H∈ T,∀ i,0 < zkQ P xi i H)∧
        ∀ h:Base→ zae.Tensor,(h p,fderiv ℝ h p)∈ J→ ∀ i v,
          (L/2)*(v.1^2+v.2^2)≤
            zcp h (zec (ell i) L) p v v:=by
  obtain ⟨eta,heta,hpert⟩:=zJf P hT hTpos
  obtain ⟨L,r,hL,hr,hess⟩:=zTn hJ hdet
    (show 0≤ ‖P.ξ‖+1 by positivity)
  let r':=min r (eta/(4*L))
  let eps:=min (eta/4) 1
  have hr':0 < r':=lt_min hr (div_pos heta (mul_pos (by norm_num) hL))
  have heps:0 < eps:=lt_min (by positivity) zero_lt_one
  refine ⟨L,r',eps,hL,hr',heps,fun ell hell p hp=> ?_⟩
  dsimp only
  have hnorm:‖(fun i=>zaz (zec (ell i) L) p)-P.ξ‖ < eta:=by
    have hbound:‖(fun i=>zaz (zec (ell i) L) p)-P.ξ‖ ≤
        ‖ell-P.ξ‖+L*‖p‖ :=by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro i
      simp only [Pi.sub_apply,zv8]
      calc
        ‖ell i + L • p - P.ξ i‖ =‖(ell i-P.ξ i)+L • p‖ :=by congr 1; abel
        _≤ ‖ell i-P.ξ i‖+‖L • p‖ :=norm_add_le _ _
        _≤ ‖ell-P.ξ‖+L*‖p‖ :=by
          simpa only [Pi.sub_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg hL.le] using
            add_le_add (norm_le_pi_norm (ell-P.ξ) i) (le_refl ‖L • p‖)
    have hpbound:L*‖p‖ ≤ eta/4:=by
      calc
        _≤ L*(eta/(4*L)):=
          mul_le_mul_of_nonneg_left (hp.trans (min_le_right _ _)) hL.le
        _=eta/4:=by field_simp [hL.ne']
    have hellbound:‖ell-P.ξ‖ < eta/4:=hell.trans_le (min_le_left _ _)
    linarith
  obtain ⟨hinv,hnz,hpos⟩:=hpert _ hnorm
  refine ⟨hinv,hnz,hpos,fun h hj i v=> ?_⟩
  apply hess h (ell i) p _ (hp.trans (min_le_left _ _)) hj v
  calc
    ‖ell i‖ ≤ ‖ell i-P.ξ i‖+‖P.ξ i‖ :=by simpa using norm_add_le (ell i-P.ξ i) (P.ξ i)
    _≤ ‖ell-P.ξ‖+‖P.ξ‖ :=add_le_add (norm_le_pi_norm (ell-P.ξ) i) (norm_le_pi_norm P.ξ i)
    _≤ ‖P.ξ‖+1:=by
      have:‖ell-P.ξ‖ < 1:=hell.trans_le (min_le_right _ _)
      linarith
end SR.zai
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR.zai
open SM
public def zk8 (P:zaT) (xi:Fin 3→ Base):Prop:=
  (ziq P xi).IsInvertible∧ ∀ i,xi i≠ 0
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
public def zpm (P:zaT) (xi:Fin 3→ Base):zaT:=by
  classical
  exact if h:zk8 P xi then
    ⟨xi,zkQ P xi,ZbQ P h.1,h.2⟩
  else P
lemma ZPc (P:zaT) {xi:Fin 3→ Base}
    (hxi:zk8 P xi):(zpm P xi).ξ=xi:=by
  simp only [zpm,dif_pos hxi]
lemma zOu (P:zaT) {xi:Fin 3→ Base}
    (hxi:zk8 P xi) (i:Fin 3):
    (zpm P xi).Q i=zkQ P xi i:=by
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
public def Zrn (P:zaT) (ell:Fin 3→ Base) (L:ℝ) (p:Base):zaT:=
  zpm P (fun i=>zaz (zec (ell i) L) p)
lemma XeR (P:zaT) (ell:Fin 3→ Base) (L:ℝ)
    {p:Base}
    (hp:zk8 P (fun i=>zaz (zec (ell i) L) p))
    (i:Fin 3):
    ContDiffAt ℝ ∞ (fun x=>(Zrn P ell L x).Q i) p:=by
  have hs:ContDiffAt ℝ ∞
      (fun x:Base=>fun j:Fin 3=>zaz (zec (ell j) L) x) p:=by
    apply contDiffAt_pi.mpr
    intro j
    simp only [zv8]
    exact contDiffAt_const.add (contDiffAt_id.const_smul L)
  exact ZeH P hs hp i
end SR.zai
end
section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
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
lemma Zc1 (i:A.centers) (p:M):0≤ A.zof i p:=
  div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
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
lemma XyJ (i:A.centers) (p:M):
    0≤ A.zqE.weight i p:=A.Zc1 i p
lemma zNx (i:A.centers):
    tsupport (A.zqE.weight i)=tsupport (A.weight i):=
  A.zNA i
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open zae zai
local instance XyP:NormedAddCommGroup TF:=inferInstance
local instance XyQ:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance XyN: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XyO: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XyR (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XyS (p:M):NormedSpace ℝ (CT p):=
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
lemma ZKH (a:A.centers × Fin 3) (p:M):
    0≤ A.zkT P u a p:=by
  exact mul_nonneg (A.Zc1 a.1 p)
    (div_nonneg (Real.sqrt_nonneg _) zero_le_one)
lemma ZKJ (a:A.centers × Fin 3):
    tsupport (A.zkT P u a) ⊆ tsupport (A.weight a.1):=by
  simpa only [zkT,A.zNx] using
    A.zqE.ZeZ a.1 ((P a.1).Q a.2) 1 u
lemma Zc0
    (hpos: ∀ i j p,p∈ tsupport (A.weight i)→
      0 < (P i).Q j (A.zbw i u (chart (i:M) p)))
    (a:A.centers × Fin 3) (p:M):
    0 < A.zkT P u a p↔A.weight a.1 p≠ 0:=by
  constructor
  · intro hp hw
    have hz:A.zkT P u a p=0:=by
      simp only [zkT,zqO,zqE,
        zof,hw,zero_pow (by decide:2≠ 0),zero_div,zero_mul]
    exact (ne_of_gt hp) hz
  · intro hp
    have hq:=hpos a.1 a.2 p (subset_tsupport _ hp)
    exact mul_pos ((A.Zc2 a.1 p).mpr hp)
      (div_pos (Real.sqrt_pos.mpr hq) zero_lt_one)
lemma XyM
    (hpos: ∀ i j p,p∈ tsupport (A.weight i)→
      0 < (P i).Q j (A.zbw i u (chart (i:M) p)))
    (a:A.centers × Fin 3):
    tsupport (A.zkT P u a)=tsupport (A.weight a.1):=by
  change closure (Function.support _)=closure (Function.support _)
  congr 1
  ext p
  change A.zkT P u a p≠ 0↔A.weight a.1 p≠ 0
  constructor
  · intro ha
    exact (A.Zc0 P u hpos a p).mp
      (lt_of_le_of_ne (A.ZKH P u a p) (Ne.symm ha))
  · intro hw
    exact ne_of_gt ((A.Zc0 P u hpos a p).mpr hw)
lemma zNz (a:A.centers × Fin 3) (p:M)
    (v w:TangentSpace pM p):
    A.zuO P u a p v w=
      (A.zkT P u a p)^2 *
        (show ℝ from mfderiv pM 𝓘(ℝ) (zdH (a.1:M) ((P a.1).ξ a.2)) p v) *
        (show ℝ from mfderiv pM 𝓘(ℝ) (zdH (a.1:M) ((P a.1).ξ a.2)) p w):=by
  by_cases ha:A.zkT P u a p=0
  · simp only [zuO,ha,zero_pow (by decide:2≠ 0),
      zero_smul,zero_apply]
    let dv:ℝ:=mfderiv pM 𝓘(ℝ) (zdH (a.1:M) ((P a.1).ξ a.2)) p v
    let dw:ℝ:=mfderiv pM 𝓘(ℝ) (zdH (a.1:M) ((P a.1).ξ a.2)) p w
    change (0:ℝ)=(0:ℝ) * dv * dw
    exact ((congrArg (fun x:ℝ=>x * dw) (zero_mul dv)).trans (zero_mul dw)).symm
  · have hp:=A.ZKJ P u a (subset_tsupport _ ha)
    change (A.zkT P u a p)^2 *
      A.zaL A.zap a.1
        (fun _=>zaU (zdC ((P a.1).ξ a.2))) p v w=_
    rw [A.ZUD a.1 _ (A.weight_support a.1 hp),A.outer_one a.1 p hp]
    ring
lemma XyV (a:A.centers × Fin 3) (p:M)
    (v w:TangentSpace pM p):
    A.zuO P u a p v w=A.zuO P u a p w v:=by
  rw [A.zNz,A.zNz]
  ring
lemma XyT (a:A.centers × Fin 3) (p:M)
    (v:TangentSpace pM p):0≤ A.zuO P u a p v v:=by
  rw [A.zNz]
  nlinarith [sq_nonneg (A.zkT P u a p *
    (show ℝ from mfderiv pM 𝓘(ℝ) (zdH (a.1:M) ((P a.1).ξ a.2)) p v))]
lemma XFo
    (hu: ∀ p v w,u p v w=u p w v)
    (hpos: ∀ i j p,p∈ tsupport (A.weight i)→
      0≤ (P i).Q j (A.zbw i u (chart (i:M) p))) (p:M):
    (∑ a:A.centers × Fin 3,A.zuO P u a p)=u p:=by
  have hp: ∀ i j p,p∈ tsupport (A.zqE.weight i)→
      0≤ (P i).Q j (A.zqE.zbw i u (chart (i:M) p)):=by
    intro i j p hp
    exact hpos i j p ((A.zNx i) ▸ hp)
  rw [← Finset.univ_product_univ,Finset.sum_product]
  have hd:=A.zqE.Zz7 P (fun _ _=>1) u hu
    (fun _ _=>one_ne_zero) hp p
  simp only [one_pow,mul_one] at hd
  convert hd using 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rfl
variable [CompactSpace M]
lemma XyL (a:A.centers × Fin 3):
    HasCompactSupport (A.zkT P u a):=
  (isClosed_tsupport _).isCompact
lemma ZKI
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (u p)))
    (hpos: ∀ i j p,p∈ tsupport (A.weight i)→
      0 < (P i).Q j (A.zbw i u (chart (i:M) p)))
    (a:A.centers × Fin 3):
    ContMDiff pM 𝓘(ℝ) ∞ (A.zkT P u a):=by
  apply A.zqE.ZPA a.1 ((P a.1).Q a.2) 1 hu
  intro p hp
  exact hpos a.1 a.2 p ((A.zNx a.1) ▸ hp)
lemma XyU
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (u p)))
    (hpos: ∀ i j p,p∈ tsupport (A.weight i)→
      0 < (P i).Q j (A.zbw i u (chart (i:M) p)))
    (a:A.centers × Fin 3):
    ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (A.zuO P u a p)):=by
  exact ((A.ZKI P u hu hpos a).pow 2).smul_section
    (A.zmy A.zap A.zb1 a.1 contDiff_const)
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open zae zai
local instance XgO:NormedAddCommGroup TF:=inferInstance
local instance XgP:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance XgM: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XgN: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XgQ (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XgR (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M) (P:A.centers→ JP.Base→ zaT)
  (u: ∀ p:M,CT p)
public def zKh (i:A.centers) (j:Fin 3) (y:JP.Base):ℝ:=
  (P i y).Q j (zdx (A.zaC u y i))
public def zDN (i:A.centers) (j:Fin 3):JP.Base→ TF:=
  fun y=>A.zKh P u i j y • zaU (zdC ((P i y).ξ j))
public def zjt (a:A.centers × Fin 3) (p:M):ℝ:=
  A.weight a.1 p * Real.sqrt
    ((P a.1 (chart (a.1:M) p)).Q a.2 (A.zbw a.1 u (chart (a.1:M) p)))
public def zrR (a:A.centers × Fin 3) (p:M):CT p:=
  (A.zjt P u a p)^2 •
    A.zaL A.zap a.1
      (fun y=>zaU (zdC ((P a.1 y).ξ a.2))) p
lemma zVp (a:A.centers × Fin 3):
    tsupport (A.zjt P u a) ⊆ tsupport (A.weight a.1):=
  tsupport_mul_subset_left
lemma ZtN
    (hw: ∀ i p,0≤ A.weight i p) (a:A.centers × Fin 3) (p:M):
    0≤ A.zjt P u a p:=
  mul_nonneg (hw a.1 p) (Real.sqrt_nonneg _)
lemma zVo
    (hpos: ∀ i j p,p∈ tsupport (A.weight i)→
      0 < (P i (chart (i:M) p)).Q j (A.zbw i u (chart (i:M) p)))
    (a:A.centers × Fin 3) (p:M):
    0 < A.zjt P u a p↔0 < A.weight a.1 p:=by
  constructor
  · intro h
    exact (mul_pos_iff.mp h).resolve_right (fun hh=>(Real.sqrt_nonneg _).not_gt hh.2) |>.1
  · intro h
    exact mul_pos h (Real.sqrt_pos.mpr (hpos a.1 a.2 p (subset_tsupport _ h.ne')))
lemma ZtP (i:A.centers) (j:Fin 3)
    (hpos: ∀ p∈ tsupport (A.weight i),
      0≤ (P i (chart (i:M) p)).Q j (A.zbw i u (chart (i:M) p)))
    {p:M} (hp:p∈ (chart (i:M)).source):
    (A.zjt P u (i,j) p)^2=
      A.zKh P u i j (chart (i:M) p):=by
  unfold zKh
  rw [A.zHb i u hp,map_smul]
  by_cases hz:A.weight i p=0
  · simp only [zjt,hz,zero_mul,zero_pow (by decide:2≠ 0),zero_smul]
  · dsimp only [zjt]
    rw [mul_pow,Real.sq_sqrt (hpos p (subset_tsupport _ hz))]
    rfl
lemma ZST (hu: ∀ p v w,u p v w=u p w v)
    (y:JP.Base) (i:A.centers):
    ∑ j:Fin 3,A.zDN P u i j y=A.zaC u y i:=by
  change (∑ j:Fin 3,(P i y).Q j (zdx (A.zaC u y i)) •
    zaU (zdC ((P i y).ξ j)))=_
  calc
    _=zaU (∑ j:Fin 3,
        (P i y).Q j (zdx (A.zaC u y i)) • zdC ((P i y).ξ j)):=by
      simp only [map_sum,map_smul]
    _=_:=by
      rw [(P i y).decomposition,ztZ _ (A.zHd hu y i)]
lemma ZPl (i:A.centers) (j:Fin 3)
    (hpos: ∀ p∈ tsupport (A.weight i),
      0≤ (P i (chart (i:M) p)).Q j (A.zbw i u (chart (i:M) p))) (p:M):
    A.zrR P u (i,j) p=
      A.zaL A.zap i (A.zDN P u i j) p:=by
  by_cases hp:p∈ (chart (i:M)).source
  · unfold zrR
    rw [A.ZtP P u i j hpos hp]
    simp only [zaL,zDN,map_smul,smul_smul]
    rw [mul_comm]
  · have ho:A.outer i p=0:=
      image_eq_zero_of_notMem_tsupport (fun h=>hp (A.outer_support i h))
    simp only [zrR,zaL,ho,zero_smul,smul_zero]
lemma ZSU (hu: ∀ p v w,u p v w=u p w v)
    (hpos: ∀ i j p,p∈ tsupport (A.weight i)→
      0≤ (P i (chart (i:M) p)).Q j (A.zbw i u (chart (i:M) p))) (p:M):
    ∑ a:A.centers × Fin 3,A.zrR P u a p=u p:=by
  rw [← Finset.univ_product_univ,Finset.sum_product]
  simp_rw [A.ZPl P u _ _ (hpos _ _) p]
  have hi (i:A.centers):
      (∑ j:Fin 3,A.zaL A.zap i (A.zDN P u i j) p)=
        A.zaL A.zap i (fun y=>A.zaC u y i) p:=by
    simp only [zaL,← Finset.smul_sum,← map_sum]
    rw [A.ZST P u hu]
  simp_rw [hi]
  exact congrFun (A.zlC u) p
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
lemma ZtQ
    (phi:A.centers→ Fin 3→ SM.Base→ ℝ)
    (hphi: ∀ i j,ContDiff ℝ ∞ (phi i j))
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    (hfit: ∀ i j p,p∈ tsupport (A.weight i)→
      (P i (chart (i:M) p)).ξ j=zaz (phi i j) (ccV (i:M) p))
    (a:A.centers × Fin 3) (p:M) (v w:TangentSpace pM p):
    A.zrR P u a p v w=
      (A.zjt P u a p)^2 *
        (show ℝ from mfderiv pM 𝓘(ℝ) (A.zhf phi a) p v) *
        (show ℝ from mfderiv pM 𝓘(ℝ) (A.zhf phi a) p w):=by
  by_cases ha:A.zjt P u a p=0
  · simp only [zrR,ha,zero_pow (by decide:2≠ 0),zero_smul,zero_apply]
    let dv:ℝ:=mfderiv pM 𝓘(ℝ) (A.zhf phi a) p v
    let dw:ℝ:=mfderiv pM 𝓘(ℝ) (A.zhf phi a) p w
    change (0:ℝ)=(0:ℝ) * dv * dw
    exact ((congrArg (fun x:ℝ=>x * dw) (zero_mul dv)).trans (zero_mul dw)).symm
  · have hp:=A.zVp P u a (subset_tsupport _ ha)
    have hpS:=A.weight_support a.1 hp
    change (A.zjt P u a p)^2 *
      A.zaL A.zap a.1
        (fun y=>zaU (zdC ((P a.1 y).ξ a.2))) p v w=_
    rw [A.zoq a.1 _ hpS,A.outer_one a.1 p hp,one_mul,
      zlY,zzn,hfit a.1 a.2 p hp,
      zuJ,
      A.zVn phi hphi a (houter a.1) hp,
      A.zze a.1 hpS]
    let dv:ℝ:=(fderiv ℝ (phi a.1 a.2) (ccV (a.1:M) p))
      (za9 ((trivializationAt Plane (TangentSpace pM) (a.1:M)).continuousLinearMapAt ℝ p v))
    let dw:ℝ:=(fderiv ℝ (phi a.1 a.2) (ccV (a.1:M) p))
      (za9 ((trivializationAt Plane (TangentSpace pM) (a.1:M)).continuousLinearMapAt ℝ p w))
    change (A.zjt P u a p)^2 * (dv * dw)=
      (A.zjt P u a p)^2 * dv * dw
    ring
variable [CompactSpace M]
lemma ZtO
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (u p)))
    (hQ: ∀ i j p,p∈ tsupport (A.weight i)→
      ContDiffAt ℝ ∞ (fun y=>(P i y).Q j) (chart (i:M) p))
    (hpos: ∀ i j p,p∈ tsupport (A.weight i)→
      0 < (P i (chart (i:M) p)).Q j (A.zbw i u (chart (i:M) p)))
    (a:A.centers × Fin 3):
    ContMDiff pM 𝓘(ℝ) ∞ (A.zjt P u a):=by
  apply contMDiff_of_tsupport
  intro p hp
  have hpw:=A.zVp P u a hp
  have hc:=((chart_smooth (a.1:M)) p (A.weight_support a.1 hpw)).contMDiffAt
    ((chart (a.1:M)).open_source.mem_nhds (A.weight_support a.1 hpw))
  have hr:=(A.zq3 a.1 hu).contMDiff.contMDiffAt.comp p hc
  have hq:=(hQ a.1 a.2 p hpw).contMDiffAt.comp p hc
  have he:=hq.clm_apply hr
  have hroot:=(Real.contDiffAt_sqrt (hpos a.1 a.2 p hpw).ne').contMDiffAt.comp p he
  exact (A.weight_smooth a.1 p).mul hroot
end SmoothingAtlas
end SR.FS
end
section
open Set Filter
open scoped ContDiff Topology BigOperators
namespace SR.FS
local instance ZLw:NormedAddCommGroup TF:=inferInstance
local instance XzK:NormedSpace ℝ TF:=inferInstance
local instance XzI:CompleteSpace TF:=inferInstance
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
public abbrev zrg (ι:Type*):=(ι→ ℝ) × (ι→ Plane→L[ℝ] ℝ)
lemma Zqb (q:ι→ TF→L[ℝ] ℝ):
    ContDiff ℝ ∞ (fun z:zrg ι=>zhI q z.1 z.2):=by
  have hs:ContDiff ℝ ∞
      (fun z:zrg ι=>zlZ q z.1 z.2):=by
    apply ContDiff.sum
    intro i _
    have hp:ContDiff ℝ ∞ (fun z:zrg ι=>z.1 i):=
      (contDiff_apply ℝ ℝ i).comp contDiff_fst
    have hv:ContDiff ℝ ∞ (fun z:zrg ι=>z.2 i):=
      (contDiff_apply ℝ (Plane→L[ℝ] ℝ) i).comp contDiff_snd
    have hq:ContDiff ℝ ∞ (fun _:zrg ι=>(q i).comp zfA):=
      contDiff_const
    exact (hp.pow 2).smul (hq.smulRight (hv.smulRight hv))
  exact (hs.add contDiff_const).sub contDiff_const
lemma Xei
    (q:ι→ TF→L[ℝ] ℝ) (psi₀:ι→ ℝ) (xi₀:ι→ Plane→L[ℝ] ℝ)
    (hbase: ∀ B:TF,(∀ v w,B v w=B w v)→
      zlZ q psi₀ xi₀ B=B)
    {K:Set TF} (hK:IsCompact K)
    (hpos: ∀ H∈ K,∀ i,0 < q i H):
    ∃ eps:ℝ,0 < eps∧ ∀ z:zrg ι,
      ‖z-(psi₀,xi₀)‖ < eps→
      (zhI q z.1 z.2).IsInvertible∧
        ∀ H∈ K,∀ i,0 < q i ((zhI q z.1 z.2).inverse H):=by
  let z₀:zrg ι:=(psi₀,xi₀)
  have heq:=zTp q psi₀ xi₀ hbase
  have hi:(zhI q psi₀ xi₀).IsInvertible:=by
    rw [heq]
    exact ⟨ContinuousLinearEquiv.refl ℝ TF,rfl⟩
  have hs:=Zqb q
  have hiNear: ∀ᶠ z in 𝓝 z₀,(zhI q z.1 z.2).IsInvertible:=
    hs.continuous.continuousAt.eventually (zsw hi)
  have hpNear: ∀ᶠ z in 𝓝 z₀,∀ H∈ K,∀ i,
      0 < q i ((zhI q z.1 z.2).inverse H):=by
    apply hK.eventually_forall_of_forall_eventually
    intro H hH
    rw [Filter.eventually_all]
    intro i
    have hmaps:ContDiffAt ℝ ∞
        (fun z:zrg ι × TF=>
          zhI q z.1.1 z.1.2) (z₀,H):=
      hs.contDiffAt.comp (z₀,H) contDiffAt_fst
    have hv:=(hi.contDiffAt_map_inverse.comp (z₀,H) hmaps).clm_apply contDiffAt_snd
    have hq:=((q i).contDiff.contDiffAt.comp (z₀,H) hv).continuousAt
    have hp:0 < q i ((zhI q z₀.1 z₀.2).inverse H):=by
      simpa only [z₀,heq,ContinuousLinearMap.inverse_id,ContinuousLinearMap.id_apply] using hpos H hH i
    exact hq.eventually (lt_mem_nhds hp)
  obtain ⟨eps,heps,hsmall⟩:=Metric.eventually_nhds_iff.mp (hiNear.and hpNear)
  refine ⟨eps,heps,fun z hz=>hsmall (y:=z) ?_⟩
  simpa only [dist_eq_norm,z₀] using hz
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open zae zai
local instance Xbf:NormedAddCommGroup TF:=inferInstance
local instance Xbg:NormedSpace ℝ TF:=inferInstance
local instance Xbe:CompleteSpace TF:=inferInstance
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
local instance Xbi (p:M):NormedSpace ℝ (CT p):=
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
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR.FS
open zae zai
local instance Xui:NormedAddCommGroup TF:=inferInstance
local instance Xuj:NormedSpace ℝ TF:=inferInstance
local instance Xuh:CompleteSpace TF:=inferInstance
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
local instance Xug: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance ZG4 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xul (p:M):NormedSpace ℝ (CT p):=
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
public def zgt (phi:M→ ℝ) (p:M):CT p:=
  (show Plane→L[ℝ] ℝ from mfderiv pM 𝓘(ℝ) phi p).smulRight
    (show Plane→L[ℝ] ℝ from mfderiv pM 𝓘(ℝ) phi p)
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
end SR.FS
end
section
open Set Metric Manifold Bundle Bornology
open scoped ContDiff Topology Manifold
namespace SR.FS
lemma ZKO (B:Plane→L[ℝ] Plane→L[ℝ] ℝ)
    (hB: ∀ v:Plane,v≠ 0→ 0 < B v v):
    IsVonNBounded ℝ {v:Plane | B v v < 1}:=by
  have hcpt:IsCompact (sphere (0:Plane) 1):=isCompact_sphere _ _
  have hf:Continuous (fun v:Plane=>B v v):=by fun_prop
  have hp: ∀ v∈ sphere (0:Plane) 1,0 < B v v:=by
    intro v hv
    apply hB
    intro hz
    rw [hz] at hv
    norm_num [mem_sphere] at hv
  obtain ⟨c,hc,hbound⟩:=hcpt.exists_forall_le' hf.continuousOn hp
  have hlower (v:Plane):c*‖v‖^2≤ B v v:=by
    by_cases hv:v=0
    · simp [hv]
    have hn:0 < ‖v‖ :=norm_pos_iff.mpr hv
    have hu:‖‖v‖⁻¹ • v‖ =1:=by
      simp only [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm]
      exact inv_mul_cancel₀ hn.ne'
    have hh:=hbound (‖v‖⁻¹ • v) (by simpa only [mem_sphere,dist_zero_right] using hu)
    have he:B (‖v‖⁻¹ • v) (‖v‖⁻¹ • v)*‖v‖^2=B v v:=by
      simp only [map_smul,smul_apply,smul_eq_mul]
      field_simp
    exact (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans_eq he
  apply (NormedSpace.isVonNBounded_ball ℝ Plane (2+c⁻¹)).subset
  intro v hv
  rw [mem_ball,dist_zero_right]
  have hcv:c*‖v‖^2 < 1:=(hlower v).trans_lt hv
  have hinv:0 < c⁻¹:=inv_pos.mpr hc
  by_cases hn:‖v‖ ≤ 1
  · linarith
  · have hn1:1 < ‖v‖ :=lt_of_not_ge hn
    have hsq:‖v‖ ≤ ‖v‖^2:=by nlinarith
    have hcn:c*‖v‖ < 1:=(mul_le_mul_of_nonneg_left hsq hc.le).trans_lt hcv
    have hnorm:‖v‖ < c⁻¹:=by
      rw [← one_div]
      exact (lt_div_iff₀ hc).mpr (by simpa [mul_comm] using hcn)
    linarith
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XA5:NormedAddCommGroup TF:=inferInstance
local instance XA6:NormedSpace ℝ TF:=inferInstance
local instance XA3: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XA4: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XA7 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XA8 (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
public def zFN (T: ∀ p:M,CT p)
    (hT:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (T p)))
    (hsymm: ∀ p v w,T p v w=T p w v)
    (hpos: ∀ p v,v≠ 0→ 0 < T p v v):SmoothMetric M where
  inner:=T
  symm:=hsymm
  pos:=hpos
  isVonNBounded p:=ZKO (T p) (hpos p)
  contMDiff:=hT
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zr8 {F:M→ Space} (hF:ContMDiff pM sM ∞ F)
    (hI: ∀ p,Function.Injective (mfderiv pM sM F p)):SmoothMetric M:=
  zFN (zaA F) (A.zgL hF)
    (by
      intro p v w
      change inner ℝ (show Space from mfderiv pM sM F p v)
        (show Space from mfderiv pM sM F p w)=_
      exact real_inner_comm _ _)
    (by
      intro p v hv
      change 0 < inner ℝ (show Space from mfderiv pM sM F p v)
        (show Space from mfderiv pM sM F p v)
      apply real_inner_self_pos.mpr
      intro hz
      apply hv
      apply hI p
      rw [map_zero]
      exact hz)
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Topology Manifold
namespace SR.FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XuX:NormedAddCommGroup TF:=inferInstance
local instance XuY:NormedSpace ℝ TF:=inferInstance
local instance XuV: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XuW: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XuZ (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xu0 (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M) (g:SmoothMetric M) {F:M→ Space}
  (hF:ContMDiff pM sM ∞ F)
  (hshort: ∀ p v,zcy F p v v≤ (1/2:ℝ)*g.inner p v v)
public def znj:SmoothMetric M:=
  zFN (g.inner-zaA F)
    (g.contMDiff.sub_section (A.zgL hF))
    (by
      intro p v w
      change g.inner p v w-zaA F p v w=g.inner p w v-zaA F p w v
      rw [g.symm,zzT])
    (by
      intro p v hv
      change 0 < g.inner p v v-zcy F p v v
      have hp:=g.pos p v hv
      have hs:=hshort p v
      linarith)
lemma XD8 (p:M) (v:TangentSpace pM p):
    (1/2:ℝ)*g.inner p v v≤ (A.znj g hF hshort).inner p v v:=by
  change (1/2:ℝ)*g.inner p v v≤ g.inner p v v-zcy F p v v
  linarith [hshort p v]
public def zxL (hI: ∀ p,Function.Injective (mfderiv pM sM F p))
    (s:ℝ) (hs:0≤ s):SmoothMetric M:=
  zFN ((A.zr8 hF hI).inner+s • (A.znj g hF hshort).inner)
    ((A.zr8 hF hI).contMDiff.add_section
      (A.znj g hF hshort).contMDiff.const_smul_section)
    (by
      intro p v w
      change (A.zr8 hF hI).inner p v w+s*(A.znj g hF hshort).inner p v w=
        (A.zr8 hF hI).inner p w v+s*(A.znj g hF hshort).inner p w v
      rw [(A.zr8 hF hI).symm,(A.znj g hF hshort).symm])
    (by
      intro p v hv
      have h₀:=(A.zr8 hF hI).pos p v hv
      have h₁:=(A.znj g hF hshort).pos p v hv
      change 0 < (A.zr8 hF hI).inner p v v+s*(A.znj g hF hshort).inner p v v
      exact add_pos_of_pos_of_nonneg h₀ (mul_nonneg hs h₁.le))
lemma zOQ (hI: ∀ p,Function.Injective (mfderiv pM sM F p))
    (s:ℝ) (hs:0≤ s) (p:M) (v w:TangentSpace pM p):
    (A.zxL g hF hshort hI s hs).inner p v w=
      (1-s)*zcy F p v w+s*g.inner p v w:=by
  change zcy F p v w+s*(g.inner p v w-zcy F p v w)=_
  ring
lemma XD7 (hI: ∀ p,Function.Injective (mfderiv pM sM F p)):
    (A.zxL g hF hshort hI 0 le_rfl).inner=zaA F:=by
  funext p
  ext v w
  rw [A.zOQ]
  simp only [sub_zero,one_mul,zero_mul,add_zero,zEz]
lemma XD5 (hI: ∀ p,Function.Injective (mfderiv pM sM F p)):
    (A.zxL g hF hshort hI 1 zero_le_one).inner=g.inner:=by
  funext p
  ext v w
  rw [A.zOQ]
  simp
lemma XD6 (hI: ∀ p,Function.Injective (mfderiv pM sM F p))
    (s:ℝ) (hs:0≤ s) {c:ℝ}
    (hlower: ∀ p v,c*g.inner p v v≤ zcy F p v v)
    (p:M) (v:TangentSpace pM p):
    c*g.inner p v v≤ (A.zxL g hF hshort hI s hs).inner p v v:=by
  have hm:0≤ (A.znj g hF hshort).inner p v v:=by
    by_cases hv:v=0
    · simp [hv]
    · exact ((A.znj g hF hshort).pos p v hv).le
  change c*g.inner p v v≤ zcy F p v v+s*(A.znj g hF hshort).inner p v v
  exact (hlower p v).trans (le_add_of_nonneg_right (mul_nonneg hs hm))
end SmoothingAtlas
end SR.FS
end
section
open Set Manifold Bundle
open scoped ContDiff Topology Manifold BigOperators
namespace SR.FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XiY:NormedAddCommGroup TF:=inferInstance
local instance XiZ:NormedSpace ℝ TF:=inferInstance
local instance XiW: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XiX: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xi0 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xi1 (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
public structure zfh (ι:Type*) [Fintype ι]
    (u: ∀ p:M,CT p) where
  amplitude:ι→ M→ ℝ
  phase:ι→ M→ ℝ
  smoothAmplitude: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (amplitude a)
  smoothPhase: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (phase a)
  sum_eq: ∀ p,(∑ a,(amplitude a p)^2 •
    SmoothingAtlas.zgt (phase a) p)=u p
namespace zfh
variable {ι:Type*} [Fintype ι] {u: ∀ p:M,CT p}
  (d:zfh ι u)
public def term (a:ι) (p:M):CT p:=
  (d.amplitude a p)^2 • SmoothingAtlas.zgt (d.phase a) p
omit [IsManifold pM ∞ M] [CompactSpace M] in
lemma zHo (a:ι) (p:M) (v w:TangentSpace pM p):
    d.term a p v w=(d.amplitude a p)^2 *
      (show ℝ from mfderiv pM 𝓘(ℝ) (d.phase a) p v) *
      (show ℝ from mfderiv pM 𝓘(ℝ) (d.phase a) p w):=by
  change (d.amplitude a p)^2 *
    ((show ℝ from mfderiv pM 𝓘(ℝ) (d.phase a) p v) *
      (show ℝ from mfderiv pM 𝓘(ℝ) (d.phase a) p w))=_
  ring
omit [IsManifold pM ∞ M] [CompactSpace M] in
lemma ZhL (a:ι) (p:M) (v w:TangentSpace pM p):
    d.term a p v w=d.term a p w v:=by
  rw [d.zHo,d.zHo]
  ring
omit [IsManifold pM ∞ M] [CompactSpace M] in
lemma term_nonneg (a:ι) (p:M) (v:TangentSpace pM p):
    0≤ d.term a p v v:=by
  rw [d.zHo]
  nlinarith [sq_nonneg (d.amplitude a p),
    sq_nonneg (show ℝ from mfderiv pM 𝓘(ℝ) (d.phase a) p v)]
lemma zBS (A:SmoothingAtlas M) (a:ι):
    ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (d.term a p)):=
  ((d.smoothAmplitude a).pow 2).smul_section (A.zAJ _ (d.smoothPhase a))
include d in
omit [IsManifold pM ∞ M] [CompactSpace M] in
lemma ZUN (p:M) (v:TangentSpace pM p):0≤ u p v v:=by
  rw [← d.sum_eq p]
  simp only [sum_apply]
  exact Finset.sum_nonneg (fun a _=>d.term_nonneg a p v)
include d in
omit [IsManifold pM ∞ M] [CompactSpace M] in
lemma ZUQ (p:M) (v w:TangentSpace pM p):u p v w=u p w v:=by
  rw [← d.sum_eq p]
  simp only [sum_apply]
  exact Finset.sum_congr rfl (fun a _=>d.ZhL a p v w)
include d in
lemma ZhI (A:SmoothingAtlas M):
    ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (u p)):=by
  have he:u=fun p=> ∑ a,d.term a p:=funext (fun p=>(d.sum_eq p).symm)
  rw [he]
  exact ContMDiff.sum_section (fun a _=>d.zBS A a)
public def zht (N c:ℕ) (s:Finset ι) (p:M):CT p:=
  ((c:ℝ)/(N:ℝ)) • u p+(N:ℝ)⁻¹ • ∑ a∈ s,d.term a p
omit [IsManifold pM ∞ M] [CompactSpace M] in
lemma zKm (N c:ℕ) (p:M):
    d.zht N c ∅ p=((c:ℝ)/(N:ℝ)) • u p:=by
  simp only [zht,Finset.sum_empty,smul_zero,add_zero]
omit [IsManifold pM ∞ M] [CompactSpace M] in
lemma Zt5 (N c:ℕ) (p:M):
    d.zht N c Finset.univ p=(((c+1:ℕ):ℝ)/(N:ℝ)) • u p:=by
  change ((c:ℝ)/(N:ℝ)) • u p+(N:ℝ)⁻¹ • (∑ a,d.term a p)=_
  rw [show (∑ a,d.term a p)=u p from d.sum_eq p,← add_smul]
  congr 1
  simp only [Nat.cast_add,Nat.cast_one,div_eq_mul_inv,add_mul,one_mul]
omit [IsManifold pM ∞ M] [CompactSpace M] in
lemma Zt6 [DecidableEq ι] (N c:ℕ) (s:Finset ι) (a:ι) (ha:a ∉ s) (p:M):
    d.zht N c (insert a s) p=d.zht N c s p+(N:ℝ)⁻¹ • d.term a p:=by
  simp only [zht,Finset.sum_insert ha,smul_add]
  abel
omit [IsManifold pM ∞ M] [CompactSpace M] in
lemma zVx (N c:ℕ) (s:Finset ι) (p:M) (v:TangentSpace pM p):
    0≤ d.zht N c s p v v:=by
  change 0≤ (c:ℝ)/(N:ℝ)*u p v v+(N:ℝ)⁻¹*(∑ a∈ s,d.term a p) v v
  apply add_nonneg
  · exact mul_nonneg (by positivity) (d.ZUN p v)
  · apply mul_nonneg (by positivity)
    simp only [sum_apply]
    exact Finset.sum_nonneg (fun a _=>d.term_nonneg a p v)
omit [IsManifold pM ∞ M] [CompactSpace M] in
lemma Zt8 (N c:ℕ) (s:Finset ι) (p:M) (v w:TangentSpace pM p):
    d.zht N c s p v w=d.zht N c s p w v:=by
  change (c:ℝ)/(N:ℝ)*u p v w+(N:ℝ)⁻¹*(∑ a∈ s,d.term a p) v w=
    (c:ℝ)/(N:ℝ)*u p w v+(N:ℝ)⁻¹*(∑ a∈ s,d.term a p) w v
  simp only [sum_apply]
  rw [d.ZUQ p v w]
  congr 2
  exact Finset.sum_congr rfl (fun a _=>d.ZhL a p v w)
lemma Zt7 (A:SmoothingAtlas M) (N c:ℕ) (s:Finset ι):
    ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (d.zht N c s p)):=
  (d.ZhI A).const_smul_section.add_section
    ((ContMDiff.sum_section (fun a _=>d.zBS A a)).const_smul_section)
public def zlT (A:SmoothingAtlas M) (g:SmoothMetric M) (N c:ℕ) (s:Finset ι):SmoothMetric M:=
  zFN (g.inner+d.zht N c s)
    (g.contMDiff.add_section (d.Zt7 A N c s))
    (by
      intro p v w
      change g.inner p v w+d.zht N c s p v w=
        g.inner p w v+d.zht N c s p w v
      rw [g.symm,d.Zt8])
    (by
      intro p v hv
      exact add_pos_of_pos_of_nonneg (g.pos p v hv) (d.zVx N c s p v))
lemma Zt4 (A:SmoothingAtlas M) (g:SmoothMetric M)
    (N c:ℕ) (s:Finset ι) (p:M) (v:TangentSpace pM p):
    g.inner p v v≤ (d.zlT A g N c s).inner p v v:=
  le_add_of_nonneg_right (d.zVx N c s p v)
end zfh
namespace SmoothingAtlas
open zai
variable (A:SmoothingAtlas M)
public def XfF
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
    (hsymm: ∀ p v w,u p v w=u p w v)
    (hpos: ∀ a p,p∈ tsupport (psi a)→
      0 < A.zfw P a p (A.zli P psi phi u p)):
    zfh (A.centers × Fin 3) u where
  amplitude:=A.zhs P psi phi u
  phase:=phi
  smoothAmplitude:=A.zUK P psi phi
    hpsi hphi hsupport hQ houter hinv u hu hpos
  smoothPhase:=hphi
  sum_eq:=A.zUJ P psi phi hinv u hsymm
    (fun a p hp=>(hpos a p hp).le)
end SmoothingAtlas
end SR.FS
end
section
open Set Filter
open scoped ContDiff Topology BigOperators
namespace SR.FS
local instance Zt9:NormedAddCommGroup TF:=inferInstance
local instance Xhg:NormedSpace ℝ TF:=inferInstance
local instance Xhe:CompleteSpace TF:=inferInstance
local instance Xhc:ContinuousAdd (Plane→L[ℝ] ℝ):=inferInstance
local instance Xhd:ContinuousSMul ℝ (Plane→L[ℝ] ℝ):=inferInstance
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
lemma Xzt {z:ziC ι}
    (hz:(zeB z).IsInvertible) (H:TF):
    ContDiffAt ℝ ∞ (fun w:ziC ι × TF=>
      (zeB w.1).inverse w.2) (z,H):=by
  exact (hz.contDiffAt_map_inverse.comp (z,H)
    (zA0.contDiffAt.comp (z,H) contDiffAt_fst)).clm_apply contDiffAt_snd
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
lemma Xej (i:ι)
    {K:Set (ziC ι × TF)} (hK:IsCompact K)
    (hid: ∀ w∈ K,zeB w.1=ContinuousLinearMap.id ℝ TF)
    (hpos: ∀ w∈ K,0 < w.1.1.1 i w.2):
    ∃ eps:ℝ,0 < eps∧ ∀ w∈ K,∀ w':ziC ι × TF,
      ‖w'-w‖ < eps→ (zeB w'.1).IsInvertible∧
        0 < w'.1.1.1 i ((zeB w'.1).inverse w'.2):=by
  have hsub:K ⊆ {w:ziC ι × TF |
      (zeB w.1).IsInvertible∧
      0 < w.1.1.1 i ((zeB w.1).inverse w.2)}:=by
    intro w hw
    change (zeB w.1).IsInvertible∧
      0 < w.1.1.1 i ((zeB w.1).inverse w.2)
    rw [hid w hw,ContinuousLinearMap.inverse_id,ContinuousLinearMap.id_apply]
    exact ⟨⟨ContinuousLinearEquiv.refl ℝ TF,rfl⟩,hpos w hw⟩
  obtain ⟨eps,heps,hnear⟩:=hK.exists_thickening_subset_open
    (zY8 i) hsub
  refine ⟨eps,heps,fun w hw w' hdist=>hnear ?_⟩
  exact Metric.mem_thickening_iff.mpr ⟨w,hw,by simpa only [dist_eq_norm] using hdist⟩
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
end SR.FS
end
section
open Set
open scoped Topology
namespace SR.FS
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
end SR.FS
end
section
open scoped ContDiff Matrix
namespace SR.RM
open SM
lemma zBm {n:ℕ} {F G:RField n} {p:Base}
    (hF:DifferentiableAt ℝ F p) (hG:DifferentiableAt ℝ G p) (v:Base):
    zaa v (fun q=>F q ⬝ᵥ G q) p=
      zaa v F p ⬝ᵥ G p+F p ⬝ᵥ zaa v G p:=by
  have hf (i:Fin n):=((ContinuousLinearMap.proj i:RVec n→L[ℝ] ℝ).hasFDerivAt.comp p
    hF.hasFDerivAt)
  have hg (i:Fin n):=((ContinuousLinearMap.proj i:RVec n→L[ℝ] ℝ).hasFDerivAt.comp p
    hG.hasFDerivAt)
  have hs:=(HasFDerivAt.fun_sum fun i (_:i∈ Finset.univ)=>(hf i).fun_mul (hg i)).fderiv
  simp only [Function.comp_def,ContinuousLinearMap.proj_apply] at hs
  unfold zaa dotProduct
  rw [hs]
  simp only [sum_apply,add_apply,smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring
lemma zBl {n:ℕ} {F G:RField n}
    (hF:ContDiff ℝ ∞ F) (hG:ContDiff ℝ ∞ G):
    ContDiff ℝ ∞ (fun q=>F q ⬝ᵥ G q):=
  ContDiff.sum (fun i _=>(contDiff_pi.mp hF i).mul (contDiff_pi.mp hG i))
lemma zBe {F:RField 4} (hF:ContDiff ℝ ∞ F) (p d v w:Base):
    zaa d (zaq F v w) p=
      zaa d (zaa v F) p ⬝ᵥ zaa w F p+
      zaa v F p ⬝ᵥ zaa d (zaa w F) p:=
  zBm ((zbK hF v).differentiable (by simp) p)
    ((zbK hF w).differentiable (by simp) p) d
lemma ZNB {F:RField 4} (hF:ContDiff ℝ ∞ F) (p d e v w:Base):
    zaa d (zaa e (zaq F v w)) p=
      zaa d (zaa e (zaa v F)) p ⬝ᵥ zaa w F p+
      zaa e (zaa v F) p ⬝ᵥ zaa d (zaa w F) p+
      (zaa d (zaa v F) p ⬝ᵥ zaa e (zaa w F) p+
      zaa v F p ⬝ᵥ zaa d (zaa e (zaa w F)) p):=by
  have hv:=zbK hF v
  have hw:=zbK hF w
  have hev:=zbK hv e
  have hew:=zbK hw e
  have he:zaa e (zaq F v w)=fun q=>
      zaa e (zaa v F) q ⬝ᵥ zaa w F q+
      zaa v F q ⬝ᵥ zaa e (zaa w F) q:=
    funext fun q=>zBe hF q e v w
  rw [he,partial_add ((zBl hev hw).differentiable (by simp) p)
    ((zBl hv hew).differentiable (by simp) p),
    zBm (hev.differentiable (by simp) p) (hw.differentiable (by simp) p),
    zBm (hv.differentiable (by simp) p) (hew.differentiable (by simp) p)]
lemma ZNf {F:RField 4} (hF:ContDiff ℝ ∞ F) (p:Base):
    zaa dx (zaa dx F) p ⬝ᵥ zaa dy (zaa dy F) p-
      zaa dx (zaa dy F) p ⬝ᵥ zaa dx (zaa dy F) p=
    (2*zaa dx (zaa dy (zaq F dx dy)) p-
      zaa dy (zaa dy (zaq F dx dx)) p-
      zaa dx (zaa dx (zaq F dy dy)) p)/2:=by
  have hcomm:zaa dy (zaa dx F)=zaa dx (zaa dy F):=
    funext fun q=>zqK hF q dy dx
  have hthird:zaa dy (zaa dx (zaa dy F))=
      zaa dx (zaa dy (zaa dy F)):=
    funext fun q=>zqK (zbK hF dy) q dy dx
  simp only [ZNB hF,hcomm,hthird]
  rw [dotProduct_comm (zaa dx (zaa dx (zaa dy F)) p),
    dotProduct_comm (zaa dx (zaa dy (zaa dy F)) p)]
  ring
end SR.RM
end
section
open scoped ContDiff Matrix
namespace SR.RM
open SM NF
public def zug (E F G a b c d:ℝ):ℝ:=
  (G*a*c-F*(a*d+b*c)+E*b*d)/(E*G-F^2)
lemma ZaV (X Y U V:RVec 4) (hD:gramDet X Y≠ 0):
    zaQ X Y U ⬝ᵥ zaQ X Y V=U ⬝ᵥ V-
      zug (X ⬝ᵥ X) (X ⬝ᵥ Y) (Y ⬝ᵥ Y)
        (X ⬝ᵥ U) (Y ⬝ᵥ U) (X ⬝ᵥ V) (Y ⬝ᵥ V):=by
  have hperp:=zgb X Y U hD
  have hX:zaQ X Y U ⬝ᵥ X=0:=(dotProduct_comm _ _).trans hperp.1
  have hY:zaQ X Y U ⬝ᵥ Y=0:=(dotProduct_comm _ _).trans hperp.2
  have hcut:zaQ X Y U ⬝ᵥ zaQ X Y V=
      zaQ X Y U ⬝ᵥ V:=by
    conv_lhs=>arg 2; unfold zaQ
    simp only [dotProduct_sub,dotProduct_smul,hX,hY,smul_eq_mul,mul_zero,sub_zero]
  rw [hcut]
  simp only [zaQ,zug,NF.gramDet,sub_dotProduct,smul_dotProduct,
    smul_eq_mul]
  ring
public def zco (E F G:Base→ ℝ) (p:Base):ℝ:=
  (2*zaa dx (zaa dy F) p-
    zaa dy (zaa dy E) p-zaa dx (zaa dx G) p)/2-
  zug (E p) (F p) (G p)
    (zaa dx E p/2) (zaa dx F p-zaa dy E p/2)
    (zaa dy F p-zaa dx G p/2) (zaa dy G p/2)+
  zug (E p) (F p) (G p)
    (zaa dy E p/2) (zaa dx G p/2)
    (zaa dy E p/2) (zaa dx G p/2)
lemma zwE {F:RField 4} (hF:ContDiff ℝ ∞ F) (p:Base)
    (hD:gramDet (zaa dx F p) (zaa dy F p)≠ 0):
    zaf F dx dx p ⬝ᵥ zaf F dy dy p-
      zaf F dx dy p ⬝ᵥ zaf F dx dy p=
    zco (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) p:=by
  have hcomm:zaa dy (zaa dx F)=zaa dx (zaa dy F):=
    funext fun q=>zqK hF q dy dx
  unfold zaf
  rw [ZaV _ _ _ _ hD,ZaV _ _ _ _ hD]
  unfold zco
  rw [← ZNf hF p]
  simp only [zBe hF,hcomm,zaq,zug,dotProduct_comm]
  ring
end SR.RM
end
section
open Filter
open scoped Topology ContDiff Matrix
namespace SR.RM
open SM
lemma zlh {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g:Base→ E} {p:Base} (h:f=ᶠ[𝓝 p] g) (v:Base):
    zaa v f=ᶠ[𝓝 p] zaa v g:=
  h.fderiv.mono (fun _ he=>congrArg (fun L:Base→L[ℝ] E=>L v) he)
lemma zJN {E F G E' F' G':Base→ ℝ} {p:Base}
    (hE:E=ᶠ[𝓝 p] E') (hF:F=ᶠ[𝓝 p] F') (hG:G=ᶠ[𝓝 p] G'):
    zco E F G p=zco E' F' G' p:=by
  simp only [zco,hE.eq_of_nhds,hF.eq_of_nhds,hG.eq_of_nhds,
    (zlh hE dx).eq_of_nhds,(zlh hE dy).eq_of_nhds,
    (zlh hF dx).eq_of_nhds,(zlh hF dy).eq_of_nhds,
    (zlh hG dx).eq_of_nhds,(zlh hG dy).eq_of_nhds,
    (zlh (zlh hF dy) dx).eq_of_nhds,
    (zlh (zlh hE dy) dy).eq_of_nhds,
    (zlh (zlh hG dx) dx).eq_of_nhds]
lemma ZzI {H:RField 4} (hH:ContDiff ℝ ∞ H) (p:Base)
    (hD:NF.gramDet (zaa dx H p) (zaa dy H p)≠ 0)
    {E F G:Base→ ℝ} (hE:zaq H dx dx=ᶠ[𝓝 p] E)
    (hF:zaq H dx dy=ᶠ[𝓝 p] F) (hG:zaq H dy dy=ᶠ[𝓝 p] G):
    zaf H dx dx p ⬝ᵥ zaf H dy dy p-
      zaf H dx dy p ⬝ᵥ zaf H dx dy p=zco E F G p:=
  (zwE hH p hD).trans (zJN hE hF hG)
end SR.RM
end
section
open MeasureTheory
open scoped ContDiff BigOperators
namespace SR.zb2
public abbrev Plane:=Fin 2→ ℝ
public abbrev Moments:=Fin 3→ ℝ
public def augment (v:Plane):Moments:= ![1,v 0,v 1]
public def background (p:ℝ→ Plane):Moments:= ∫ t in 0..1,augment (p t)
public def column (p:ℝ→ Plane) (ψ:ℝ→ ℝ):Moments:=
  ∫ t in 0..1,ψ t • augment (p t)
public def zm0 (p:ℝ→ Plane) (ψ:Fin 3→ ℝ→ ℝ):Moments→L[ℝ] Moments:=
  ∑ i:Fin 3,(ContinuousLinearMap.proj i).smulRight (column p (ψ i))
lemma ZFu (p:ℝ→ Plane) (ψ:Fin 3→ ℝ→ ℝ) (w:Moments):
    zm0 p ψ w= ∑ i,w i • column p (ψ i):=by
  simp [zm0,ContinuousLinearMap.smulRight_apply]
lemma zvG:Continuous augment:=by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [augment] <;> fun_prop
public def density (ε:ℝ) (ψ:Fin 3→ ℝ→ ℝ) (w:Moments) (t:ℝ):ℝ:=
  ε + ∑ i,w i * ψ i t
lemma zp4 {ε:ℝ} (hε:0 < ε) {ψ:Fin 3→ ℝ→ ℝ} {w:Moments}
    (hψ: ∀ i t,0≤ ψ i t) (hw: ∀ i,0≤ w i) (t:ℝ):0 < density ε ψ w t:=by
  apply add_pos_of_pos_of_nonneg hε
  exact Finset.sum_nonneg (fun i _=>mul_nonneg (hw i) (hψ i t))
lemma zKn (ε:ℝ) (ψ:Fin 3→ ℝ→ ℝ) (w:Moments)
    (hp: ∀ i,Function.Periodic (ψ i) 1):Function.Periodic (density ε ψ w) 1:=by
  intro t
  simp only [density]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hp i t]
lemma Zui {p:ℝ→ Plane} (hp:Continuous p)
    {ψ:Fin 3→ ℝ→ ℝ} (hψ: ∀ i,Continuous (ψ i)) (ε:ℝ) (w:Moments):
    (∫ t in 0..1,density ε ψ w t • augment (p t))=
      ε • background p + zm0 p ψ w:=by
  have hc:Continuous (fun t=>augment (p t)):=zvG.comp hp
  have he:Continuous (fun t=>ε • augment (p t)):=hc.const_smul ε
  have hs:Continuous (fun t=>(∑ i,w i * ψ i t) • augment (p t)):=
    (continuous_finsetSum _ (fun i _=>continuous_const.mul (hψ i))).smul hc
  simp_rw [density,add_smul]
  rw [intervalIntegral.integral_add
    (f:=fun t=>ε • augment (p t))
    (g:=fun t=>(∑ i,w i * ψ i t) • augment (p t))
    (he.intervalIntegrable _ _)
    (hs.intervalIntegrable _ _),intervalIntegral.integral_smul]
  congr 1
  simp_rw [Finset.sum_smul]
  rw [intervalIntegral.integral_finsetSum]
  · rw [ZFu]
    apply Finset.sum_congr rfl
    intro i _
    simp only [mul_smul,intervalIntegral.integral_smul,column]
  · intro i _
    exact ((continuous_const.mul (hψ i)).smul hc).intervalIntegrable _ _
public def weights (p:ℝ→ Plane) (ψ:Fin 3→ ℝ→ ℝ) (ε:ℝ) (c:Plane):Moments:=
  (zm0 p ψ).inverse (augment c - ε • background p)
lemma ZSf {p:ℝ→ Plane} (hp:Continuous p)
    {ψ:Fin 3→ ℝ→ ℝ} (hψ: ∀ i,Continuous (ψ i))
    (hM:(zm0 p ψ).IsInvertible) (ε:ℝ) (c:Plane):
    (∫ t in 0..1,density ε ψ (weights p ψ ε c) t • augment (p t))=augment c:=by
  rw [Zui hp hψ]
  unfold weights
  rw [hM.self_apply_inverse]
  abel
end SR.zb2
end
section
namespace SR.zb2
lemma zMc {ρ:ℝ→ ℝ} {p:ℝ→ Plane} {c:Plane}
    (hρ:Continuous ρ) (hp:Continuous p)
    (hm:(∫ t in 0..1,ρ t • augment (p t))=augment c):
    (∫ t in 0..1,ρ t)=1∧(∫ t in 0..1,ρ t • p t)=c:=by
  have hi:IntervalIntegrable (fun t=>ρ t • augment (p t)) MeasureTheory.volume 0 1:=
    (hρ.smul (zvG.comp hp)).intervalIntegrable 0 1
  have hpi:IntervalIntegrable (fun t=>ρ t • p t) MeasureTheory.volume 0 1:=
    (hρ.smul hp).intervalIntegrable 0 1
  have hcoord (i:Fin 3):
      (∫ t in 0..1,(ρ t • augment (p t)) i)=(augment c) i:=by
    have he:=congrArg (fun x:Moments=>x i) hm
    have hev:(∫ t in 0..1,ρ t • augment (p t)) i=
        ∫ t in 0..1,(ρ t • augment (p t)) i:=
      ((ContinuousLinearMap.proj i:Moments→L[ℝ] ℝ).intervalIntegral_comp_comm hi).symm
    rwa [hev] at he
  constructor
  · simpa [augment] using hcoord 0
  · ext i
    have hev:(∫ t in 0..1,ρ t • p t) i= ∫ t in 0..1,(ρ t • p t) i:=
      ((ContinuousLinearMap.proj i:Plane→L[ℝ] ℝ).intervalIntegral_comp_comm hpi).symm
    rw [hev]
    fin_cases i
    · simpa [augment] using hcoord 1
    · simpa [augment] using hcoord 2
end SR.zb2
end
section
open scoped Matrix ContDiff
namespace SR.VF
open NF
public def normalize (v:Vec):Vec:=(Real.sqrt (v ⬝ᵥ v))⁻¹ • v
lemma zhu {v:Vec} (hv:v≠ 0):0 < v ⬝ᵥ v:=by
  have hn:0≤ v ⬝ᵥ v:=Finset.sum_nonneg (fun i _=>mul_self_nonneg (v i))
  exact hn.lt_of_ne' ((dotProduct_self_eq_zero).not.mpr hv)
lemma zo8 {v:Vec} (hv:v≠ 0):normalize v ⬝ᵥ normalize v=1:=by
  have hp:=zhu hv
  have hs:Real.sqrt (v ⬝ᵥ v)≠ 0:=(Real.sqrt_pos.mpr hp).ne'
  simp only [normalize,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  have heq:=Real.sq_sqrt hp.le
  field_simp
  nlinarith [heq]
lemma zjR {v w:Vec} (h:w ⬝ᵥ v=0):w ⬝ᵥ normalize v=0:=by
  simp [normalize,dotProduct_smul,h]
lemma zAr {v:Vec} (hv:v≠ 0):normalize v≠ 0:=by
  intro hz
  have hu:=zo8 hv
  rw [hz] at hu
  norm_num at hu
public def blend (u v:Vec) (t:ℝ):Vec:=(1 - t) • u + t • v
lemma ZlH {u v:Vec} {t:ℝ}
    (hv:v≠ 0) (ht:t∈ Set.Icc (0:ℝ) 1) (hu:t=0→ u≠ 0)
    (hanti:t < 1→ ∀ r:ℝ,0 < r→ u≠ -r • v):blend u v t≠ 0:=by
  by_cases ht0:t=0
  · simpa [blend,ht0] using hu ht0
  by_cases ht1:t=1
  · simpa [blend,ht1] using hv
  have htpos:0 < t:=lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have htlt:t < 1:=lt_of_le_of_ne ht.2 ht1
  have hden:0 < 1 - t:=sub_pos.mpr htlt
  intro hz
  apply hanti htlt (t / (1 - t)) (div_pos htpos hden)
  ext i
  have hi:(1 - t) * u i + t * v i=0:=congrFun hz i
  change u i= -(t / (1 - t)) * v i
  field_simp [hden.ne']
  linear_combination hi
lemma zRD {u v:Vec} (hu:u ⬝ᵥ u=1) (hv:v ⬝ᵥ v=1)
    (huv: -1 < u ⬝ᵥ v) {t:ℝ} (ht:t∈ Set.Icc (0:ℝ) 1):blend u v t≠ 0:=by
  by_cases ht0:t=0
  · intro hz
    have huz:u=0:=by simpa [blend,ht0] using hz
    rw [huz] at hu
    norm_num at hu
  by_cases ht1:t=1
  · intro hz
    have hvz:v=0:=by simpa [blend,ht1] using hz
    rw [hvz] at hv
    norm_num at hv
  have htpos:0 < t:=lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have htlt:t < 1:=lt_of_le_of_ne ht.2 ht1
  have hs:blend u v t ⬝ᵥ blend u v t=
      (1 - 2 * t) ^ 2 + 2 * t * (1 - t) * (1 + u ⬝ᵥ v):=by
    simp only [blend,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,hu,hv,dotProduct_comm v u]
    ring
  have hp:0 < (1 - 2 * t) ^ 2 + 2 * t * (1 - t) * (1 + u ⬝ᵥ v):=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos
      (mul_pos (mul_pos (by norm_num) htpos) (sub_pos.mpr htlt)) (by linarith))
  intro hz
  rw [hz] at hs
  simp only [dotProduct_zero] at hs
  linarith
public def first (u v:Vec) (t:ℝ):Vec:=normalize (blend u v t)
lemma zEi {u v:Vec} (hu:u ⬝ᵥ u=1) (hv:v ⬝ᵥ v=1)
    (huv: -1 < u ⬝ᵥ v) {t:ℝ} (ht:t∈ Set.Icc (0:ℝ) 1):
    first u v t ⬝ᵥ first u v t=1:=zo8 (zRD hu hv huv ht)
lemma zoU {u v w:Vec} (hu:w ⬝ᵥ u=0) (hv:w ⬝ᵥ v=0) (t:ℝ):
    w ⬝ᵥ first u v t=0:=by
  apply zjR
  simp [blend,dotProduct_add,dotProduct_smul,hu,hv]
lemma zFa {v:Vec} (hv:v ⬝ᵥ v=1):normalize v=v:=by
  simp [normalize,hv]
lemma zzF {u v:Vec} (hu:u ⬝ᵥ u=1):first u v 0=u:=by
  simpa [first,blend] using zFa hu
lemma zLc {u v:Vec} (hv:v ⬝ᵥ v=1):first u v 1=v:=by
  simpa [first,blend] using zFa hv
public def second (Y C u v:Vec) (t:ℝ):Vec:=zkh Y C (first u v t)
lemma Zzo {Y C u v:Vec} {t:ℝ}
    (hD:gramDet Y C≠ 0) (hn:blend u v t≠ 0)
    (hYu:Y ⬝ᵥ u=0) (hYv:Y ⬝ᵥ v=0)
    (hCu:C ⬝ᵥ u=0) (hCv:C ⬝ᵥ v=0):
    first u v t ⬝ᵥ first u v t=1∧
      second Y C u v t ⬝ᵥ second Y C u v t=1∧
      first u v t ⬝ᵥ second Y C u v t=0∧
      Y ⬝ᵥ first u v t=0∧C ⬝ᵥ first u v t=0∧
      Y ⬝ᵥ second Y C u v t=0∧C ⬝ᵥ second Y C u v t=0:=by
  have hfirst:=zo8 hn
  have hnonzero:=zAr hn
  have hY:=zoU hYu hYv t
  have hC:=zoU hCu hCv t
  have hsecond:=zBY hD hnonzero hY hC
  have horth:=zBX Y C (first u v t)
  exact ⟨hfirst,hsecond,horth.2.2,hY,hC,horth.1,horth.2.1⟩
lemma XkA {Y C u v:Vec} {t:ℝ}
    (hD:gramDet Y C≠ 0) (hu:u ⬝ᵥ u=1) (hv:v ⬝ᵥ v=1)
    (huv: -1 < u ⬝ᵥ v) (ht:t∈ Set.Icc (0:ℝ) 1)
    (hYu:Y ⬝ᵥ u=0) (hYv:Y ⬝ᵥ v=0)
    (hCu:C ⬝ᵥ u=0) (hCv:C ⬝ᵥ v=0):
    first u v t ⬝ᵥ first u v t=1∧
      second Y C u v t ⬝ᵥ second Y C u v t=1∧
      first u v t ⬝ᵥ second Y C u v t=0∧
      Y ⬝ᵥ first u v t=0∧C ⬝ᵥ first u v t=0∧
      Y ⬝ᵥ second Y C u v t=0∧C ⬝ᵥ second Y C u v t=0:=by
  have hfirst:=zEi hu hv huv ht
  have hnonzero:first u v t≠ 0:=by
    intro hz
    rw [hz] at hfirst
    norm_num at hfirst
  have hY:=zoU hYu hYv t
  have hC:=zoU hCu hCv t
  have hsecond:=zBY hD hnonzero hY hC
  have horth:=zBX Y C (first u v t)
  exact ⟨hfirst,hsecond,horth.2.2,hY,hC,horth.1,horth.2.1⟩
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma zoa {v:E→ Vec} {x:E} (hv:ContDiffAt ℝ ∞ v x) (hn:v x≠ 0):
    ContDiffAt ℝ ∞ (fun z=>normalize (v z)) x:=by
  have hd:ContDiffAt ℝ ∞ (fun z=>v z ⬝ᵥ v z) x:=
    ContDiffAt.sum (fun i _=>(contDiffAt_pi.mp hv i).mul (contDiffAt_pi.mp hv i))
  have hp:=zhu hn
  exact ((hd.sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne').smul hv
lemma zLd {u v:E→ Vec} {t:E→ ℝ} {x:E}
    (hu:ContDiffAt ℝ ∞ u x) (hv:ContDiffAt ℝ ∞ v x) (ht:ContDiffAt ℝ ∞ t x)
    (hu1:u x ⬝ᵥ u x=1) (hv1:v x ⬝ᵥ v x=1)
    (huv: -1 < u x ⬝ᵥ v x) (ht01:t x∈ Set.Icc (0:ℝ) 1):
    ContDiffAt ℝ ∞ (fun z=>first (u z) (v z) (t z)) x:=
  zoa (((contDiffAt_const.sub ht).smul hu).add (ht.smul hv))
    (zRD hu1 hv1 huv ht01)
lemma zXp {u v:E→ Vec} {t:E→ ℝ} {x:E}
    (hu:ContDiffAt ℝ ∞ u x) (hv:ContDiffAt ℝ ∞ v x) (ht:ContDiffAt ℝ ∞ t x)
    (hn:blend (u x) (v x) (t x)≠ 0):
    ContDiffAt ℝ ∞ (fun z=>first (u z) (v z) (t z)) x:=
  zoa (((contDiffAt_const.sub ht).smul hu).add (ht.smul hv)) hn
lemma XDK {Y C u v:E→ Vec} {t:E→ ℝ} {x:E}
    (hY:ContDiffAt ℝ ∞ Y x) (hC:ContDiffAt ℝ ∞ C x)
    (hu:ContDiffAt ℝ ∞ u x) (hv:ContDiffAt ℝ ∞ v x) (ht:ContDiffAt ℝ ∞ t x)
    (hD:gramDet (Y x) (C x)≠ 0)
    (hu1:u x ⬝ᵥ u x=1) (hv1:v x ⬝ᵥ v x=1)
    (huv: -1 < u x ⬝ᵥ v x) (ht01:t x∈ Set.Icc (0:ℝ) 1)
    (hYu:Y x ⬝ᵥ u x=0) (hYv:Y x ⬝ᵥ v x=0)
    (hCu:C x ⬝ᵥ u x=0) (hCv:C x ⬝ᵥ v x=0):
    ContDiffAt ℝ ∞ (fun z=>second (Y z) (C z) (u z) (v z) (t z)) x:=by
  have hfirst:=zLd hu hv ht hu1 hv1 huv ht01
  have hnonzero:first (u x) (v x) (t x)≠ 0:=by
    intro hz
    have he:=zEi hu1 hv1 huv ht01
    rw [hz] at he
    norm_num at he
  exact zy0 hY hC hfirst hD hnonzero
    (zoU hYu hYv _) (zoU hCu hCv _)
end SR.VF
end
section
open scoped Matrix
namespace SR.VF
open NF RM
lemma ZXd {X Y B C:Vec} {a b:ℝ}
    (hXB:X ⬝ᵥ B=0) (hYB:Y ⬝ᵥ B=0)
    (hC:C=a • X + b • Y + B):
    gramDet Y C=a ^ 2 * gramDet X Y + (Y ⬝ᵥ Y) * (B ⬝ᵥ B):=by
  rw [hC]
  simp only [gramDet,dotProduct_add,add_dotProduct,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,dotProduct_comm B X,dotProduct_comm B Y,dotProduct_comm Y X,
    hXB,hYB,mul_zero,add_zero,zero_add]
  ring
lemma zHG {X Y B C:Vec} {a b:ℝ}
    (hD:gramDet X Y≠ 0) (ha:a≠ 0)
    (hXB:X ⬝ᵥ B=0) (hYB:Y ⬝ᵥ B=0)
    (hC:C=a • X + b • Y + B):0 < gramDet Y C:=by
  rw [ZXd hXB hYB hC]
  exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero ha) (zLz hD))
    (mul_nonneg (Finset.sum_nonneg (fun i _=>mul_self_nonneg (Y i)))
      (Finset.sum_nonneg (fun i _=>mul_self_nonneg (B i))))
lemma Zds {X Y B C n:Vec} {a b:ℝ}
    (hD:gramDet X Y≠ 0) (ha:a≠ 0)
    (hXB:X ⬝ᵥ B=0) (hYB:Y ⬝ᵥ B=0)
    (hC:C=a • X + b • Y + B)
    (hXn:X ⬝ᵥ n=0) (hYn:Y ⬝ᵥ n=0)
    (hp:zaQ Y C n=0):n=0:=by
  let c:=((C ⬝ᵥ C) * (Y ⬝ᵥ n) - (Y ⬝ᵥ C) * (C ⬝ᵥ n)) / gramDet Y C
  let d:=((Y ⬝ᵥ Y) * (C ⬝ᵥ n) - (Y ⬝ᵥ C) * (Y ⬝ᵥ n)) / gramDet Y C
  have hspan:n=c • Y + d • C:=by
    apply sub_eq_zero.mp
    calc
      n - (c • Y + d • C)=n - c • Y - d • C:=by abel
      _=0:=hp
  have hx:c * (X ⬝ᵥ Y) + d * (a * (X ⬝ᵥ X) + b * (X ⬝ᵥ Y))=0:=by
    have he:=congrArg (fun w=>X ⬝ᵥ w) hspan
    rw [hXn,hC] at he
    simpa only [dotProduct_add,dotProduct_smul,smul_eq_mul,hXB,add_zero] using he.symm
  have hy:c * (Y ⬝ᵥ Y) + d * (a * (X ⬝ᵥ Y) + b * (Y ⬝ᵥ Y))=0:=by
    have he:=congrArg (fun w=>Y ⬝ᵥ w) hspan
    rw [hYn,hC] at he
    simpa only [dotProduct_add,dotProduct_smul,smul_eq_mul,hYB,add_zero,
      dotProduct_comm Y X] using he.symm
  have hd:d * a * gramDet X Y=0:=by
    unfold gramDet
    linear_combination (Y ⬝ᵥ Y) * hx - (X ⬝ᵥ Y) * hy
  have hd0:d=0:=(mul_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right hD)).resolve_right ha
  have hYY:Y ⬝ᵥ Y≠ 0:=by
    intro hz
    have hY:Y=0:=dotProduct_self_eq_zero.mp hz
    apply hD
    simp [gramDet,hY]
  have hc0:c=0:=by
    rw [hd0,zero_mul,add_zero] at hy
    exact (mul_eq_zero.mp hy).resolve_right hYY
  simpa only [hc0,hd0,zero_smul,add_zero] using hspan
lemma zNO {X Y B C n:Vec} {a b:ℝ}
    (hD:gramDet X Y≠ 0) (ha:a≠ 0)
    (hXB:X ⬝ᵥ B=0) (hYB:Y ⬝ᵥ B=0)
    (hC:C=a • X + b • Y + B)
    (hXn:X ⬝ᵥ n=0) (hYn:Y ⬝ᵥ n=0) (hn:n≠ 0):
    zaQ Y C n≠ 0:=
  fun hp=>hn (Zds hD ha hXB hYB hC hXn hYn hp)
end SR.VF
end
section
open scoped Matrix
namespace SR.VF
open NF RM
lemma ZAk {X Y:Vec} {P:Vec→ Vec}
    (hP:IsLinearMap ℝ P) (hPY:P Y=0) (hPX:P X≠ 0) (hY:Y≠ 0):
    gramDet X Y≠ 0:=by
  have hYY:Y ⬝ᵥ Y≠ 0:=(dotProduct_self_eq_zero).not.mpr hY
  intro hD
  let W:=(Y ⬝ᵥ Y) • X - (X ⬝ᵥ Y) • Y
  have hW:W ⬝ᵥ W=(Y ⬝ᵥ Y) * gramDet X Y:=by
    simp only [W,gramDet,sub_dotProduct,dotProduct_sub,smul_dotProduct,
      dotProduct_smul,smul_eq_mul,dotProduct_comm Y X]
    ring
  have hW0:W=0:=dotProduct_self_eq_zero.mp (by rw [hW,hD,mul_zero])
  have hpW:(Y ⬝ᵥ Y) • P X=0:=by
    have he:=congrArg P hW0
    simpa only [W,hP.map_sub,hP.map_smul,hPY,smul_zero,sub_zero,hP.map_zero] using he
  exact hPX ((smul_eq_zero.mp hpW).resolve_left hYY)
lemma ZGb {X Y C:Vec} {P:Vec→ Vec}
    (hP:IsLinearMap ℝ P) (hPY:P Y=0) (hPC:P C=0) (hPX:P X≠ 0)
    (hD:gramDet Y C≠ 0):zaQ X Y C≠ 0:=by
  intro hz
  let c:=((Y ⬝ᵥ Y) * (X ⬝ᵥ C) - (X ⬝ᵥ Y) * (Y ⬝ᵥ C)) / gramDet X Y
  let d:=((X ⬝ᵥ X) * (Y ⬝ᵥ C) - (X ⬝ᵥ Y) * (X ⬝ᵥ C)) / gramDet X Y
  have hspan:C=c • X + d • Y:=by
    apply sub_eq_zero.mp
    calc
      C - (c • X + d • Y)=C - c • X - d • Y:=by abel
      _=0:=hz
  have hc:c=0:=by
    have he:=congrArg P hspan
    have he':c • P X=0:=by
      simpa only [hPC,hP.map_add,hP.map_smul,hPY,smul_zero,add_zero] using he.symm
    exact (smul_eq_zero.mp he').resolve_right hPX
  have hC:C=d • Y:=by simpa only [hc,zero_smul,zero_add] using hspan
  apply hD
  rw [hC]
  simp only [gramDet,dotProduct_smul,smul_dotProduct,smul_eq_mul]
  ring
public def zg2 (X Y C V:Vec):Vec:=X - zaQ Y C X + V
lemma ZC1 {X Y C V:Vec} (hD:gramDet Y C≠ 0)
    (hYV:Y ⬝ᵥ V=0) (hCV:C ⬝ᵥ V=0):
    zaQ Y C (zg2 X Y C V)=V:=by
  have hP:=zmh Y C
  have hpX:=zgb Y C X hD
  change zaQ Y C (X - zaQ Y C X + V)=V
  rw [hP.map_add,hP.map_sub,
    zxv Y C (zaQ Y C X) hpX.1 hpX.2,
    zxv Y C V hYV hCV,sub_self,zero_add]
lemma zwQ {X Y C V:Vec} (hD:gramDet Y C≠ 0)
    (hYV:Y ⬝ᵥ V=0) (hCV:C ⬝ᵥ V=0) (hV:V≠ 0):
    gramDet (zg2 X Y C V) Y≠ 0∧
      zaQ (zg2 X Y C V) Y C≠ 0:=by
  have hP:=zmh Y C
  have hPY:=zBh Y C hD
  have hPC:=zBi Y C hD
  have hPX:zaQ Y C (zg2 X Y C V)≠ 0:=by
    rwa [ZC1 hD hYV hCV]
  have hY:Y≠ 0:=by
    intro hz
    apply hD
    simp [gramDet,hz]
  exact ⟨ZAk hP hPY hPX hY,
    ZGb hP hPY hPC hPX hD⟩
end SR.VF
end
section
open Set
open scoped Matrix ContDiff
namespace SR.VF
open NF RM
public def zln (X Y C V:Vec):Vec:=
  zaQ (zg2 X Y C V) Y C
public def zw5 (X Y C V:Vec):ℝ:=
  Real.sqrt (zln X Y C V ⬝ᵥ zln X Y C V)
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X Y C V:E→ Vec} {U:Set E}
lemma ZC2 (hU:IsOpen U)
    (hX:ContDiffOn ℝ ∞ X U) (hY:ContDiffOn ℝ ∞ Y U)
    (hC:ContDiffOn ℝ ∞ C U) (hV:ContDiffOn ℝ ∞ V U)
    (hD: ∀ x∈ U,gramDet (Y x) (C x)≠ 0):
    ContDiffOn ℝ ∞ (fun x=>zg2 (X x) (Y x) (C x) (V x)) U:=by
  intro x hx
  have hm:=hU.mem_nhds hx
  exact (((hX.contDiffAt hm).sub (zgI
    (hY.contDiffAt hm) (hC.contDiffAt hm) (hX.contDiffAt hm) (hD x hx))).add
      (hV.contDiffAt hm)).contDiffWithinAt
lemma zZp (hU:IsOpen U)
    (hX:ContDiffOn ℝ ∞ X U) (hY:ContDiffOn ℝ ∞ Y U)
    (hC:ContDiffOn ℝ ∞ C U) (hV:ContDiffOn ℝ ∞ V U)
    (hD: ∀ x∈ U,gramDet (Y x) (C x)≠ 0)
    (hYV: ∀ x∈ U,Y x ⬝ᵥ V x=0) (hCV: ∀ x∈ U,C x ⬝ᵥ V x=0)
    (hV0: ∀ x∈ U,V x≠ 0):
    ContDiffOn ℝ ∞ (fun x=>zln (X x) (Y x) (C x) (V x)) U:=by
  have hT:=ZC2 hU hX hY hC hV hD
  intro x hx
  have hm:=hU.mem_nhds hx
  exact (zgI (hT.contDiffAt hm) (hY.contDiffAt hm)
    (hC.contDiffAt hm) (zwQ (hD x hx)
      (hYV x hx) (hCV x hx) (hV0 x hx)).1).contDiffWithinAt
lemma ZaW {X Y C V:Vec} (hD:gramDet Y C≠ 0)
    (hYV:Y ⬝ᵥ V=0) (hCV:C ⬝ᵥ V=0) (hV:V≠ 0):
    0 < zw5 X Y C V:=
  Real.sqrt_pos.mpr (zhu (zwQ hD hYV hCV hV).2)
lemma Xec (hU:IsOpen U)
    (hX:ContDiffOn ℝ ∞ X U) (hY:ContDiffOn ℝ ∞ Y U)
    (hC:ContDiffOn ℝ ∞ C U) (hV:ContDiffOn ℝ ∞ V U)
    (hD: ∀ x∈ U,gramDet (Y x) (C x)≠ 0)
    (hYV: ∀ x∈ U,Y x ⬝ᵥ V x=0) (hCV: ∀ x∈ U,C x ⬝ᵥ V x=0)
    (hV0: ∀ x∈ U,V x≠ 0) {K:Set E} (hK:IsCompact K) (hKU:K ⊆ U):
    ∃ c D:ℝ,0 < c∧0 < D∧ ∀ x∈ K,
      c≤ zw5 (X x) (Y x) (C x) (V x)∧
      zw5 (X x) (Y x) (C x) (V x)≤ D∧
      1 / zw5 (X x) (Y x) (C x) (V x)≤ 1 / c:=by
  let S:E→ ℝ:=fun x=>zw5 (X x) (Y x) (C x) (V x)
  have hN:=(zZp hU hX hY hC hV hD hYV hCV hV0).continuousOn
  have hS:ContinuousOn S K:=by
    apply ContinuousOn.sqrt
    exact (continuousOn_finsetSum Finset.univ (fun i _=>
      ((continuous_apply i).comp_continuousOn (hN.mono hKU)).mul
        ((continuous_apply i).comp_continuousOn (hN.mono hKU))))
  have hpos (x:E) (hx:x∈ K):0 < S x:=
    ZaW (hD x (hKU hx)) (hYV x (hKU hx)) (hCV x (hKU hx)) (hV0 x (hKU hx))
  rcases K.eq_empty_or_nonempty with hzero | hne
  · refine ⟨1,1,zero_lt_one,zero_lt_one,?_⟩
    simp [hzero]
  obtain ⟨xmin,hxmin,hmin⟩:=hK.exists_isMinOn hne hS
  obtain ⟨xmax,hxmax,hmax⟩:=hK.exists_isMaxOn hne hS
  refine ⟨S xmin,S xmax,hpos xmin hxmin,hpos xmax hxmax,?_⟩
  intro x hx
  exact ⟨hmin hx,hmax hx,one_div_le_one_div_of_le (hpos xmin hxmin) (hmin hx)⟩
end SR.VF
end
section
open scoped Matrix
namespace SR.VF
open NF RM
public def direction (e₁ e₂:Vec) (α:ℝ):Vec:=Real.cos α • e₁ + Real.sin α • e₂
public def zgi (e₁ e₂:Vec) (α:ℝ):Vec:= -Real.sin α • e₁ + Real.cos α • e₂
lemma zKt {e₁ e₂:Vec} (h₁:e₁ ⬝ᵥ e₁=1) (h₂:e₂ ⬝ᵥ e₂=1)
    (horth:e₁ ⬝ᵥ e₂=0) (α:ℝ):direction e₁ e₂ α ⬝ᵥ direction e₁ e₂ α=1:=by
  have horth':e₂ ⬝ᵥ e₁=0:=(dotProduct_comm _ _).trans horth
  simp only [direction,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,h₁,h₂,horth,horth',mul_zero,mul_one,zero_add,add_zero]
  nlinarith [Real.sin_sq_add_cos_sq α]
lemma zRg {e₁ e₂:Vec} (h₁:e₁ ⬝ᵥ e₁=1) (h₂:e₂ ⬝ᵥ e₂=1)
    (horth:e₁ ⬝ᵥ e₂=0) (α:ℝ):
    zgi e₁ e₂ α ⬝ᵥ zgi e₁ e₂ α=1:=by
  have horth':e₂ ⬝ᵥ e₁=0:=(dotProduct_comm _ _).trans horth
  simp only [zgi,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,h₁,h₂,horth,horth',mul_zero,mul_one,zero_add,add_zero]
  nlinarith [Real.sin_sq_add_cos_sq α]
lemma zVK {e₁ e₂:Vec} (h₁:e₁ ⬝ᵥ e₁=1) (h₂:e₂ ⬝ᵥ e₂=1)
    (horth:e₁ ⬝ᵥ e₂=0) (α:ℝ):
    direction e₁ e₂ α ⬝ᵥ zgi e₁ e₂ α=0:=by
  have horth':e₂ ⬝ᵥ e₁=0:=(dotProduct_comm _ _).trans horth
  simp only [direction,zgi,add_dotProduct,dotProduct_add,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,h₁,h₂,horth,horth',mul_zero,mul_one,zero_add,add_zero]
  ring
lemma zCw {e₁ e₂ w:Vec} (h₁:w ⬝ᵥ e₁=0) (h₂:w ⬝ᵥ e₂=0) (α:ℝ):
    w ⬝ᵥ zgi e₁ e₂ α=0:=by
  simp [zgi,dotProduct_add,dotProduct_smul,h₁,h₂]
lemma zzs {X Y w m:Vec} (hX:m ⬝ᵥ X=0) (hY:m ⬝ᵥ Y=0):
    m ⬝ᵥ zaQ X Y w=m ⬝ᵥ w:=by
  simp [zaQ,dotProduct_sub,dotProduct_smul,hX,hY]
lemma zVW {X Y C V m:Vec}
    (hY:m ⬝ᵥ Y=0) (hC:m ⬝ᵥ C=0) (hV:m ⬝ᵥ V=0):
    m ⬝ᵥ zg2 X Y C V=0:=by
  simp only [zg2,dotProduct_add,dotProduct_sub,zzs hY hC,
    sub_self,hV,add_zero]
lemma zRf {X Y C e₁ e₂:Vec} (R α:ℝ)
    (h₁:e₁ ⬝ᵥ e₁=1) (h₂:e₂ ⬝ᵥ e₂=1) (horth:e₁ ⬝ᵥ e₂=0)
    (hY₁:Y ⬝ᵥ e₁=0) (hY₂:Y ⬝ᵥ e₂=0)
    (hC₁:C ⬝ᵥ e₁=0) (hC₂:C ⬝ᵥ e₂=0):
    zgi e₁ e₂ α ⬝ᵥ normalize (zln X Y C (R • direction e₁ e₂ α))=0:=by
  have hY:zgi e₁ e₂ α ⬝ᵥ Y=0:=
    (dotProduct_comm _ _).trans (zCw hY₁ hY₂ α)
  have hC:zgi e₁ e₂ α ⬝ᵥ C=0:=
    (dotProduct_comm _ _).trans (zCw hC₁ hC₂ α)
  have hV:zgi e₁ e₂ α ⬝ᵥ (R • direction e₁ e₂ α)=0:=by
    rw [dotProduct_smul,dotProduct_comm (zgi _ _ _) (direction _ _ _),
      zVK h₁ h₂ horth,smul_zero]
  have hT:=zVW (X:=X) hY hC hV
  apply zjR
  change zgi e₁ e₂ α ⬝ᵥ zaQ
    (zg2 X Y C (R • direction e₁ e₂ α)) Y C=0
  rw [zzs hT hY,hC]
lemma zXn {W m n:Vec} (hmn:m ⬝ᵥ n=0) (R d:ℝ):
    (W + (R * d) • m) ⬝ᵥ n=W ⬝ᵥ n:=by
  simp [add_dotProduct,smul_dotProduct,hmn]
lemma ZQy {W m:Vec} (hm:m ⬝ᵥ m=1) (R d:ℝ):
    (W + (R * d) • m) ⬝ᵥ m=R * d + W ⬝ᵥ m:=by
  simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,hm,mul_one]
  ring
end SR.VF
end
section
open scoped ContDiff Matrix
namespace SR.VF
open NF RM
public def zjx (e₁ e₂:Vec):zb2.Plane→L[ℝ] Vec:=
  (ContinuousLinearMap.proj 0).smulRight e₁ + (ContinuousLinearMap.proj 1).smulRight e₂
@[simp] lemma zuM (e₁ e₂:Vec) (p:zb2.Plane):
    zjx e₁ e₂ p=p 0 • e₁ + p 1 • e₂:=rfl
lemma ZJB {e₁ e₂:Vec} {p:zb2.Plane}
    (h₁:e₁ ⬝ᵥ e₁=1) (h₂:e₂ ⬝ᵥ e₂=1) (horth:e₁ ⬝ᵥ e₂=0)
    (hp:p 0 ^ 2 + p 1 ^ 2=1):
    zjx e₁ e₂ p ⬝ᵥ zjx e₁ e₂ p=1:=by
  have horth':e₂ ⬝ᵥ e₁=0:=(dotProduct_comm _ _).trans horth
  simp only [zuM,add_dotProduct,dotProduct_add,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,h₁,h₂,horth,horth',mul_zero,zero_add,add_zero,mul_one]
  nlinarith
lemma Xv1 {e₁ e₂ w:Vec} (h₁:w ⬝ᵥ e₁=0) (h₂:w ⬝ᵥ e₂=0)
    (p:zb2.Plane):w ⬝ᵥ zjx e₁ e₂ p=0:=by
  simp [zuM,dotProduct_add,dotProduct_smul,h₁,h₂]
lemma zNt {e₁ e₂:Vec} {p:zb2.Plane}
    (h₁:e₁ ⬝ᵥ e₁=1) (h₂:e₂ ⬝ᵥ e₂=1) (horth:e₁ ⬝ᵥ e₂=0)
    (hp:p 0 ^ 2 + p 1 ^ 2=1) (R:ℝ):
    (R • zjx e₁ e₂ p) ⬝ᵥ (R • zjx e₁ e₂ p)=R ^ 2:=by
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ZJB h₁ h₂ horth hp]
  ring
lemma zNs (e₁ e₂:Vec) (R:ℝ) {p:ℝ→ zb2.Plane}
    (hp:Continuous p) {c:zb2.Plane} (hmean:(∫ t in 0..1,p t)=c):
    (∫ t in 0..1,R • zjx e₁ e₂ (p t))=R • zjx e₁ e₂ c:=by
  rw [intervalIntegral.integral_smul]
  have hi:IntervalIntegrable p MeasureTheory.volume 0 1:=hp.intervalIntegrable 0 1
  have he:=(zjx e₁ e₂).intervalIntegral_comp_comm hi
  change R • (∫ t in 0..1,(zjx e₁ e₂) (p t))=_
  rw [he,hmean]
lemma Zeg {X Y C V:Vec} {a:ℝ}
    (hD:gramDet Y C≠ 0) (hYV:Y ⬝ᵥ V=0) (hCV:C ⬝ᵥ V=0)
    (hR:V ⬝ᵥ V=zaQ Y C X ⬝ᵥ zaQ Y C X + a ^ 2):
    zg2 X Y C V ⬝ᵥ zg2 X Y C V=X ⬝ᵥ X + a ^ 2∧
      zg2 X Y C V ⬝ᵥ Y=X ⬝ᵥ Y:=by
  let P:=zaQ Y C X
  have hP:=zgb Y C X hD
  have hVP:V ⬝ᵥ P=V ⬝ᵥ X:=
    zzs ((dotProduct_comm _ _).trans hYV) ((dotProduct_comm _ _).trans hCV)
  have hPP:P ⬝ᵥ P=P ⬝ᵥ X:=
    zzs ((dotProduct_comm _ _).trans hP.1) ((dotProduct_comm _ _).trans hP.2)
  constructor
  · change (X - P + V) ⬝ᵥ (X - P + V)=_
    simp only [add_dotProduct,sub_dotProduct,dotProduct_add,dotProduct_sub]
    have hPV:=(dotProduct_comm P V).trans hVP
    have hXP:=(dotProduct_comm X P).trans hPP.symm
    have hXV:=dotProduct_comm X V
    change V ⬝ᵥ V=P ⬝ᵥ P + a ^ 2 at hR
    linarith
  · change (X - P + V) ⬝ᵥ Y=_
    simp only [add_dotProduct,sub_dotProduct]
    rw [(dotProduct_comm P Y).trans hP.1,(dotProduct_comm V Y).trans hYV]
    ring
end SR.VF
end
section
open scoped Matrix
namespace SR.VF
open NF
lemma ZXc {Y C e₁ e₂:Vec}
    (hD:gramDet Y C≠ 0) (h₁:e₁ ⬝ᵥ e₁=1) (h₂:e₂ ⬝ᵥ e₂=1)
    (h12:e₁ ⬝ᵥ e₂=0) (hY1:Y ⬝ᵥ e₁=0) (hY2:Y ⬝ᵥ e₂=0)
    (hC1:C ⬝ᵥ e₁=0) (hC2:C ⬝ᵥ e₂=0):
    LinearIndependent ℝ ![Y,C,e₁,e₂]:=by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha
  have he:a 0 • Y + (a 1 • C + (a 2 • e₁ + a 3 • e₂))=0:=by
    simpa [Fin.sum_univ_succ] using ha
  have hy:=congrArg (fun w=>Y ⬝ᵥ w) he
  have hc:=congrArg (fun w=>C ⬝ᵥ w) he
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,hY1,hY2,hC1,hC2,
    mul_zero,add_zero,dotProduct_zero,dotProduct_comm C Y] at hy hc
  have haD:a 0 * gramDet Y C=0:=by
    unfold gramDet
    linear_combination (C ⬝ᵥ C) * hy - (Y ⬝ᵥ C) * hc
  have hbD:a 1 * gramDet Y C=0:=by
    unfold gramDet
    linear_combination (Y ⬝ᵥ Y) * hc - (Y ⬝ᵥ C) * hy
  have ha0:=(mul_eq_zero.mp haD).resolve_right hD
  have ha1:=(mul_eq_zero.mp hbD).resolve_right hD
  have hz:a 2 • e₁ + a 3 • e₂=0:=by simpa [ha0,ha1] using he
  have h2:=congrArg (fun w=>e₁ ⬝ᵥ w) hz
  have h3:=congrArg (fun w=>e₂ ⬝ᵥ w) hz
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,h₁,h₂,h12,
    dotProduct_comm e₂ e₁,mul_one,mul_zero,add_zero,zero_add,dotProduct_zero] at h2 h3
  intro i
  fin_cases i
  · exact ha0
  · exact ha1
  · exact h2
  · exact h3
lemma ZHx {Y C e₁ e₂ w:Vec}
    (hlin:LinearIndependent ℝ ![Y,C,e₁,e₂])
    (hY:Y ⬝ᵥ w=0) (hC:C ⬝ᵥ w=0)
    (h1:e₁ ⬝ᵥ w=0) (h2:e₂ ⬝ᵥ w=0):w=0:=by
  have hs:=hlin.span_eq_top_of_card_eq_finrank (by simp [Vec])
  have hw:w∈ Submodule.span ℝ (Set.range ![Y,C,e₁,e₂]):=by
    rw [hs]
    trivial
  obtain ⟨a,ha⟩:=(Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
  apply dotProduct_self_eq_zero.mp
  calc
    w ⬝ᵥ w=(∑ i,a i • (![Y,C,e₁,e₂] i)) ⬝ᵥ w:=by rw [ha]
    _=0:=by simp [Fin.sum_univ_succ,add_dotProduct,smul_dotProduct,hY,hC,h1,h2]
public def za9 (e₁ e₂ v:Vec):zb2.Plane:= ![v ⬝ᵥ e₁,v ⬝ᵥ e₂]
lemma zxl {Y C e₁ e₂ v:Vec}
    (hD:gramDet Y C≠ 0) (h₁:e₁ ⬝ᵥ e₁=1) (h₂:e₂ ⬝ᵥ e₂=1)
    (h12:e₁ ⬝ᵥ e₂=0) (hY1:Y ⬝ᵥ e₁=0) (hY2:Y ⬝ᵥ e₂=0)
    (hC1:C ⬝ᵥ e₁=0) (hC2:C ⬝ᵥ e₂=0)
    (hYv:Y ⬝ᵥ v=0) (hCv:C ⬝ᵥ v=0):
    zjx e₁ e₂ (za9 e₁ e₂ v)=v:=by
  apply sub_eq_zero.mp
  apply ZHx (ZXc hD h₁ h₂ h12 hY1 hY2 hC1 hC2)
  all_goals simp [zuM,za9,dotProduct_sub,dotProduct_add,
    dotProduct_smul,hY1,hY2,hC1,hC2,hYv,hCv,h₁,h₂,h12,
    dotProduct_comm e₂ e₁,dotProduct_comm e₁ v,dotProduct_comm e₂ v]
lemma zAV {Y C e₁ e₂ v:Vec}
    (hD:gramDet Y C≠ 0) (h₁:e₁ ⬝ᵥ e₁=1) (h₂:e₂ ⬝ᵥ e₂=1)
    (h12:e₁ ⬝ᵥ e₂=0) (hY1:Y ⬝ᵥ e₁=0) (hY2:Y ⬝ᵥ e₂=0)
    (hC1:C ⬝ᵥ e₁=0) (hC2:C ⬝ᵥ e₂=0)
    (hYv:Y ⬝ᵥ v=0) (hCv:C ⬝ᵥ v=0):
    (v ⬝ᵥ e₁) ^ 2 + (v ⬝ᵥ e₂) ^ 2=v ⬝ᵥ v:=by
  have hr:=zxl hD h₁ h₂ h12 hY1 hY2 hC1 hC2 hYv hCv
  have hd:=congrArg (fun w=>w ⬝ᵥ w) hr
  simpa [zuM,za9,add_dotProduct,dotProduct_add,
    smul_dotProduct,dotProduct_smul,h₁,h₂,h12,dotProduct_comm e₂ e₁,pow_two] using hd
end SR.VF
end
section
open Set
open scoped ContDiff Matrix
namespace SR.VF
open NF
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma zjS {f g:E→ Vec} {U:Set E}
    (hf:ContDiffOn ℝ ∞ f U) (hg:ContDiffOn ℝ ∞ g U):
    ContDiffOn ℝ ∞ (fun x=>f x ⬝ᵥ g x) U:=
  ContDiffOn.sum (fun i _=>(contDiffOn_pi.mp hf i).mul (contDiffOn_pi.mp hg i))
lemma Xv8 {v e₁ e₂:E→ Vec} {U:Set E}
    (hv:ContDiffOn ℝ ∞ v U) (h₁:ContDiffOn ℝ ∞ e₁ U)
    (h₂:ContDiffOn ℝ ∞ e₂ U):
    ContDiffOn ℝ ∞ (fun x=>za9 (e₁ x) (e₂ x) (v x)) U:=by
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · exact zjS hv h₁
  · exact zjS hv h₂
lemma norm_smul_normalize {v:Vec} (hv:v≠ 0):
    Real.sqrt (v ⬝ᵥ v) • normalize v=v:=by
  simp [normalize,smul_smul,(Real.sqrt_pos.mpr (zhu hv)).ne']
lemma zKA {v:Vec} (hv:v≠ 0):
    v ⬝ᵥ normalize v=Real.sqrt (v ⬝ᵥ v):=by
  have hp:=zhu hv
  have hn:=(Real.sqrt_pos.mpr hp).ne'
  simp only [normalize,dotProduct_smul,smul_eq_mul]
  apply (inv_mul_eq_iff_eq_mul₀ hn).mpr
  nlinarith [Real.sq_sqrt hp.le]
lemma zI2 {v e₁ e₂:Vec} (hv:v≠ 0)
    (he:e₁=normalize v) (horth:e₁ ⬝ᵥ e₂=0):
    0 < v ⬝ᵥ e₁∧v ⬝ᵥ e₂=0:=by
  refine ⟨?_,?_⟩
  · rw [he,zKA hv]
    exact Real.sqrt_pos.mpr (zhu hv)
  · calc
      v ⬝ᵥ e₂=(Real.sqrt (v ⬝ᵥ v) • e₁) ⬝ᵥ e₂:=by rw [he,norm_smul_normalize hv]
      _=0:=by rw [smul_dotProduct,horth,smul_zero]
public def zcY (v:Vec) (a:ℝ):ℝ:=Real.sqrt (v ⬝ᵥ v + a ^ 2)
lemma zye (v:Vec) (a:ℝ):
    zcY v a ^ 2=v ⬝ᵥ v + a ^ 2:=by
  apply Real.sq_sqrt
  exact add_nonneg (Finset.sum_nonneg fun i _=>mul_self_nonneg (v i)) (sq_nonneg a)
lemma zrd {v:Vec} {a:ℝ} (h:v≠ 0 ∨ a≠ 0):
    0 < zcY v a:=by
  apply Real.sqrt_pos.mpr
  rcases h with hv | ha
  · exact add_pos_of_pos_of_nonneg (zhu hv) (sq_nonneg a)
  · exact add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun i _=>mul_self_nonneg (v i)) (sq_pos_of_ne_zero ha)
lemma zth {v:E→ Vec} {a:E→ ℝ} {U:Set E}
    (hv:ContDiffOn ℝ ∞ v U) (ha:ContDiffOn ℝ ∞ a U)
    (hn: ∀ x∈ U,v x≠ 0 ∨ a x≠ 0):
    ContDiffOn ℝ ∞ (fun x=>zcY (v x) (a x)) U:=by
  apply ((zjS hv hv).add (ha.pow 2)).sqrt
  intro x hx
  have hp:=zrd (hn x hx)
  exact (Real.sqrt_pos.mp hp).ne'
end SR.VF
end
section
open scoped ContDiff Matrix
namespace SR.za2
open SM RM NF VF
public structure zkn (F:RField 4) (p:Base) (k:ℝ) where
  n:Vec
  m:Vec
  S:ℝ
  D:ℝ
  N:ℝ
  L:ℝ
  size_pos:0 < S
  unit_n:n ⬝ᵥ n=1
  unit_m:m ⬝ᵥ m=1
  orthogonal:n ⬝ᵥ m=0
  tangent_n:zaa dx F p ⬝ᵥ n=0∧zaa dy F p ⬝ᵥ n=0
  tangent_m:zaa dx F p ⬝ᵥ m=0∧zaa dy F p ⬝ᵥ m=0
  xx:zaf F dx dx p=((k+D^2+N^2)/S) • n+L • m
  xy:zaf F dx dy p=D • n+N • m
  yy:zaf F dy dy p=S • n
lemma zWy {F:RField 4} (hF:ContDiff ℝ ∞ F) (p:Base)
    (hD:gramDet (zaa dx F p) (zaa dy F p)≠ 0)
    (hB:zaf F dy dy p≠ 0):
    ∃ d:zkn F p
      (zco (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) p),
      d.n=normalize (zaf F dy dy p)∧
      d.m=zkh (zaa dx F p) (zaa dy F p) d.n∧
      d.S=Real.sqrt (zaf F dy dy p ⬝ᵥ zaf F dy dy p)∧
      d.D=zaf F dx dy p ⬝ᵥ d.n∧
      d.N=zaf F dx dy p ⬝ᵥ d.m∧
      d.L=zaf F dx dx p ⬝ᵥ d.m:=by
  let X:=zaa dx F p
  let Y:=zaa dy F p
  let B:=zaf F dy dy p
  let n:=normalize B
  let m:=zkh X Y n
  let S:=Real.sqrt (B ⬝ᵥ B)
  let Bxx:=zaf F dx dx p
  let Bxy:=zaf F dx dy p
  let D:=Bxy ⬝ᵥ n
  let N:=Bxy ⬝ᵥ m
  let L:=Bxx ⬝ᵥ m
  let k:=zco (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) p
  have hperp (v w:Base):X ⬝ᵥ zaf F v w p=0∧
      Y ⬝ᵥ zaf F v w p=0:=zgb X Y _ hD
  have hn:n ⬝ᵥ n=1:=zo8 hB
  have hnn:n≠ 0:=zAr hB
  have hXn:X ⬝ᵥ n=0:=zjR (hperp dy dy).1
  have hYn:Y ⬝ᵥ n=0:=zjR (hperp dy dy).2
  obtain ⟨hXm,hYm,hnm⟩:=zBX X Y n
  have hm:m ⬝ᵥ m=1:=zBY hD hnn hXn hYn
  have hS:0 < S:=Real.sqrt_pos.mpr (VF.zhu hB)
  have hyy:B=S • n:=(norm_smul_normalize hB).symm
  have hreconstruct (v w:Base):zaf F v w p=
      (zaf F v w p ⬝ᵥ n) • n+(zaf F v w p ⬝ᵥ m) • m:=by
    have hr:=zxl hD hn hm hnm hXn hXm hYn hYm
      (hperp v w).1 (hperp v w).2
    simpa only [zuM,VF.za9,Matrix.cons_val_zero,
      Matrix.cons_val_one] using hr.symm
  have hlength:D^2+N^2=Bxy ⬝ᵥ Bxy:=
    zAV hD hn hm hnm hXn hXm hYn hYm (hperp dx dy).1 (hperp dx dy).2
  have hgauss:Bxx ⬝ᵥ B-Bxy ⬝ᵥ Bxy=k:=zwE hF p hD
  rw [hyy,dotProduct_smul] at hgauss
  change S*(Bxx ⬝ᵥ n)-Bxy ⬝ᵥ Bxy=k at hgauss
  have hcoef:Bxx ⬝ᵥ n=(k+D^2+N^2)/S:=by
    apply (eq_div_iff hS.ne').mpr
    nlinarith
  refine ⟨{
    n:=n
    m:=m
    S:=S
    D:=D
    N:=N
    L:=L
    size_pos:=hS
    unit_n:=hn
    unit_m:=hm
    orthogonal:=hnm
    tangent_n:=⟨hXn,hYn⟩
    tangent_m:=⟨hXm,hYm⟩
    xx:= ?_
    xy:=hreconstruct dx dy
    yy:=hyy },rfl,rfl,rfl,rfl,rfl,rfl⟩
  rw [hreconstruct dx dx]
  change (Bxx ⬝ᵥ n) • n+L • m=_
  rw [hcoef]
lemma XiE {F:RField 4} (hF:ContDiff ℝ ∞ F) (p:Base)
    (hD:gramDet (zaa dx F p) (zaa dy F p)≠ 0)
    (hB:zaf F dy dy p≠ 0):
    Nonempty (zkn F p
      (zco (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) p)):=by
  obtain ⟨d,_⟩:=zWy hF p hD hB
  exact ⟨d⟩
end SR.za2
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR.VF
open NF RM
public abbrev zlJ:=Fin 3→ Vec
public def zx9 (J:zlJ):Vec:=zaQ (J 0) (J 1) (J 2)
lemma zTM {J:zlJ}
    (hJ:gramDet (J 0) (J 1)≠ 0):ContDiffAt ℝ ∞ zx9 J:=by
  have hslot (i:Fin 3):ContDiffAt ℝ ∞ (fun K:zlJ=>K i) J:=
    (ContinuousLinearMap.proj i:zlJ→L[ℝ] Vec).contDiff.contDiffAt
  exact zgI (hslot 0) (hslot 1) (hslot 2) hJ
public def ZaY (c:ℝ):Set zlJ:=
  {J | gramDet (J 0) (J 1)≠ 0∧c < ‖zx9 J‖}
lemma ZCc (c:ℝ):IsOpen (ZaY c):=by
  apply isOpen_iff_mem_nhds.mpr
  intro J hJ
  have hd:Continuous (fun K:zlJ=>gramDet (K 0) (K 1)):=by
    unfold gramDet dotProduct
    fun_prop
  exact (hd.continuousAt.eventually_ne hJ.1).and
    ((zTM hJ.1).continuousAt.norm.eventually
      (lt_mem_nhds hJ.2))
lemma Zpf {K:Set zlJ}
    (hK:IsCompact K)
    (hD: ∀ J∈ K,gramDet (J 0) (J 1)≠ 0)
    (hN: ∀ J∈ K,zx9 J≠ 0):
    ∃ ε c:ℝ,0 < ε∧0 < c∧ ∀ J∈ K,∀ H:zlJ,
      ‖H-J‖ < ε→ gramDet (H 0) (H 1)≠ 0∧c < ‖zx9 H‖ :=by
  rcases K.eq_empty_or_nonempty with hzero | hne
  · refine ⟨1,1,zero_lt_one,zero_lt_one,?_⟩
    simp [hzero]
  have hc:ContinuousOn (fun J=>‖zx9 J‖) K:=
    fun J hJ=>((zTM (hD J hJ)).continuousAt.norm).continuousWithinAt
  obtain ⟨J₀,hJ₀,hmin⟩:=hK.exists_isMinOn hne hc
  let c:=‖zx9 J₀‖/2
  have hcpos:0 < c:=half_pos (norm_pos_iff.mpr (hN J₀ hJ₀))
  have hsub:K ⊆ ZaY c:=by
    intro J hJ
    exact ⟨hD J hJ,lt_of_lt_of_le (by have hh:=hcpos; dsimp [c] at hh ⊢; linarith) (hmin hJ)⟩
  obtain ⟨ε,hε,he⟩:=hK.exists_thickening_subset_open
    (ZCc c) hsub
  refine ⟨ε,c,hε,hcpos,?_⟩
  intro J hJ H hHJ
  apply he
  exact Metric.mem_thickening_iff.mpr ⟨J,hJ,by simpa only [dist_eq_norm] using hHJ⟩
lemma Zo5 {E:Type*} [TopologicalSpace E]
    {K:Set E} (hK:IsCompact K) {X Y C V:E→ Vec}
    (hX:ContinuousOn X K) (hY:ContinuousOn Y K)
    (hC:ContinuousOn C K) (hV:ContinuousOn V K)
    (hD: ∀ p∈ K,gramDet (Y p) (C p)≠ 0)
    (hYV: ∀ p∈ K,Y p ⬝ᵥ V p=0)
    (hCV: ∀ p∈ K,C p ⬝ᵥ V p=0)
    (hV0: ∀ p∈ K,V p≠ 0):
    ∃ ε c:ℝ,0 < ε∧0 < c∧ ∀ p∈ K,∀ H:zlJ,
      ‖H-![zg2 (X p) (Y p) (C p) (V p),Y p,C p]‖ < ε→
      gramDet (H 0) (H 1)≠ 0∧c < ‖zaQ (H 0) (H 1) (H 2)‖ :=by
  let J:E→ zlJ:=fun p=>
    ![zg2 (X p) (Y p) (C p) (V p),Y p,C p]
  have hT:ContinuousOn (fun p=>zg2 (X p) (Y p) (C p) (V p)) K:=by
    intro p hp
    have hn:ContinuousAt (fun q:Vec × Vec × Vec=>
        zaQ q.1 q.2.1 q.2.2) (Y p,C p,X p):=
      (zgI (E:=Vec × Vec × Vec)
        (X:=fun q=>q.1) (Y:=fun q=>q.2.1) (W:=fun q=>q.2.2)
        (p:=(Y p,C p,X p)) (by fun_prop) (by fun_prop) (by fun_prop) (hD p hp)).continuousAt
    exact ((hX p hp).sub
      (hn.comp_continuousWithinAt (f:=fun q:E=>(Y q,C q,X q))
        ((hY p hp).prodMk ((hC p hp).prodMk (hX p hp))))).add (hV p hp)
  have hJ:ContinuousOn J K:=by
    apply continuousOn_pi.mpr
    intro i
    fin_cases i
    · exact hT
    · exact hY
    · exact hC
  obtain ⟨ε,c,hε,hc,hh⟩:=Zpf (hK.image_of_continuousOn hJ)
    (by rintro _ ⟨p,hp,rfl⟩; exact (zwQ (hD p hp) (hYV p hp) (hCV p hp) (hV0 p hp)).1)
    (by rintro _ ⟨p,hp,rfl⟩; exact (zwQ (hD p hp) (hYV p hp) (hCV p hp) (hV0 p hp)).2)
  exact ⟨ε,c,hε,hc,fun p hp H hH=>hh (J p) (mem_image_of_mem J hp) H hH⟩
end SR.VF
end
section
open Set Filter
open scoped ContDiff Matrix Topology
namespace SR.za2
open NF RM VF
public abbrev zbI:=Fin 5→ Vec
public def zpg (J:zbI):Vec:=
  zaQ (J 0) (J 1) (J 2)
public def zbt (J:zbI):Vec:=
  VF.normalize (zpg J)
public def zgu (J:zbI):Vec:=
  zkh (J 0) (J 1) (zbt J)
public def zcG:Set zbI:=
  {J | gramDet (J 0) (J 1)≠ 0∧zpg J≠ 0}
public def zbE (J:zbI):Fin 4→ ℝ:=
  ![Real.sqrt (zpg J ⬝ᵥ zpg J),
    J 3 ⬝ᵥ zbt J,J 3 ⬝ᵥ zgu J,
    J 4 ⬝ᵥ zgu J]
public def zjA (J:zbI):(Vec × Vec) × (Fin 4→ ℝ):=
  ((zbt J,zgu J),zbE J)
lemma zyW {J:zbI}
    (hJ:gramDet (J 0) (J 1)≠ 0):ContDiffAt ℝ ∞ zpg J:=by
  exact zgI
    (ContinuousLinearMap.proj 0:zbI→L[ℝ] Vec).contDiff.contDiffAt
    (ContinuousLinearMap.proj 1:zbI→L[ℝ] Vec).contDiff.contDiffAt
    (ContinuousLinearMap.proj 2:zbI→L[ℝ] Vec).contDiff.contDiffAt hJ
lemma zyX {J:zbI}
    (hJ:J∈ zcG):ContDiffAt ℝ ∞ zbt J:=
  zoa (zyW hJ.1) hJ.2
lemma zJu {J:zbI}
    (hJ:J∈ zcG):ContDiffAt ℝ ∞ zgu J:=by
  have hn:=zgb (J 0) (J 1) (J 2) hJ.1
  exact zy0
    (ContinuousLinearMap.proj 0:zbI→L[ℝ] Vec).contDiff.contDiffAt
    (ContinuousLinearMap.proj 1:zbI→L[ℝ] Vec).contDiff.contDiffAt
    (zyX hJ) hJ.1 (zAr hJ.2)
    (zjR hn.1) (zjR hn.2)
lemma zz1:IsOpen zcG:=by
  apply isOpen_iff_mem_nhds.mpr
  intro J hJ
  have hd:Continuous (fun K:zbI=>gramDet (K 0) (K 1)):=by
    unfold gramDet dotProduct
    fun_prop
  exact (hd.continuousAt.eventually_ne hJ.1).and
    ((zyW hJ.1).continuousAt.eventually_ne hJ.2)
lemma zyV {J:zbI}
    (hJ:J∈ zcG):ContDiffAt ℝ ∞ zbE J:=by
  have hslot (i:Fin 5):ContDiffAt ℝ ∞ (fun K:zbI=>K i) J:=
    (ContinuousLinearMap.proj i:zbI→L[ℝ] Vec).contDiff.contDiffAt
  have hdot {f g:zbI→ Vec}
      (hf:ContDiffAt ℝ ∞ f J) (hg:ContDiffAt ℝ ∞ g J):
      ContDiffAt ℝ ∞ (fun K=>f K ⬝ᵥ g K) J:=
    ContDiffAt.sum (fun i _=>(contDiffAt_pi.mp hf i).mul (contDiffAt_pi.mp hg i))
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact (hdot (zyW hJ.1)
      (zyW hJ.1)).sqrt (zhu hJ.2).ne'
  · exact hdot (hslot 3) (zyX hJ)
  · exact hdot (hslot 3) (zJu hJ)
  · exact hdot (hslot 4) (zJu hJ)
lemma ZqN {J:zbI}
    (hJ:J∈ zcG):ContDiffAt ℝ ∞ zjA J:=
  ((zyX hJ).prodMk (zJu hJ)).prodMk
    (zyV hJ)
lemma zvY {K:Set zbI}
    (hK:IsCompact K) (hregular:K ⊆ zcG):
    ∀ ε:ℝ,0 < ε→ ∃ δ:ℝ,0 < δ∧ ∀ J∈ K,∀ H:zbI,
      ‖H-J‖ < δ→ H∈ zcG∧
        ‖zjA H-zjA J‖ < ε:=by
  obtain ⟨r,hr,hsub⟩:=hK.exists_cthickening_subset_open
    zz1 hregular
  have hc:ContinuousOn zjA (Metric.cthickening r K):=
    fun J hJ=>(ZqN (hsub hJ)).continuousAt.continuousWithinAt
  have hu:=hK.cthickening.uniformContinuousOn_of_continuous hc
  intro ε hε
  obtain ⟨d,hd,hclose⟩:=Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨min r d,lt_min hr hd,?_⟩
  intro J hJ H hHJ
  have hH:H∈ Metric.cthickening r K:=
    Metric.thickening_subset_cthickening r K
      (Metric.mem_thickening_iff.mpr ⟨J,hJ,by
        simpa only [dist_eq_norm] using hHJ.trans_le (min_le_left r d)⟩)
  refine ⟨hsub hH,?_⟩
  have hJ':J∈ Metric.cthickening r K:=Metric.self_subset_cthickening K hJ
  simpa only [dist_eq_norm] using hclose H hH J hJ'
    (by simpa only [dist_eq_norm] using hHJ.trans_le (min_le_right r d))
end SR.za2
end
section
open scoped Matrix
namespace SR.za2
open NF RM VF
lemma zNM {J:zbI} (hJ:J∈ zcG):
    zbt J ⬝ᵥ zbt J=1:=zo8 hJ.2
lemma zF1 {J:zbI} (hJ:J∈ zcG):
    J 0 ⬝ᵥ zbt J=0∧J 1 ⬝ᵥ zbt J=0:=by
  have hh:=zgb (J 0) (J 1) (J 2) hJ.1
  exact ⟨zjR hh.1,zjR hh.2⟩
lemma Zdp {J:zbI} (hJ:J∈ zcG):
    zgu J ⬝ᵥ zgu J=1:=
  zBY hJ.1 (zAr hJ.2)
    (zF1 hJ).1 (zF1 hJ).2
lemma ZLT (J:zbI):
    J 0 ⬝ᵥ zgu J=0∧J 1 ⬝ᵥ zgu J=0∧
      zbt J ⬝ᵥ zgu J=0:=zBX _ _ _
lemma Zdo {J:zbI} (hJ:J∈ zcG)
    {u:Vec} (hu:u ⬝ᵥ u=1) (hXu:J 0 ⬝ᵥ u=0) (hYu:J 1 ⬝ᵥ u=0)
    (hnu:zbt J ⬝ᵥ u=0) (W:Vec):
    |W ⬝ᵥ zgu J| = |W ⬝ᵥ u| :=by
  have hp:=zF1 hJ
  have hm:=ZLT J
  have hr:=zxl hJ.1 (zNM hJ)
    (Zdp hJ) hm.2.2 hp.1 hm.1 hp.2 hm.2.1 hXu hYu
  have he:(u ⬝ᵥ zgu J) • zgu J=u:=by
    simpa only [zuM,VF.za9,Matrix.cons_val_zero,Matrix.cons_val_one,
      dotProduct_comm u (zbt J),hnu,zero_smul,zero_add] using hr
  have hl:=zAV hJ.1 (zNM hJ)
    (Zdp hJ) hm.2.2 hp.1 hm.1 hp.2 hm.2.1 hXu hYu
  have hs:(u ⬝ᵥ zgu J)^2=1:=by
    simpa only [dotProduct_comm u (zbt J),hnu,zero_pow (by decide:2≠ 0),
      zero_add,hu] using hl
  have ha: |u ⬝ᵥ zgu J| =1:=by
    nlinarith [sq_abs (u ⬝ᵥ zgu J),abs_nonneg (u ⬝ᵥ zgu J)]
  calc
    |W ⬝ᵥ zgu J| = |u ⬝ᵥ zgu J| * |W ⬝ᵥ zgu J| :=by rw [ha,one_mul]
    _= |W ⬝ᵥ ((u ⬝ᵥ zgu J) • zgu J)| :=by
      rw [dotProduct_smul,smul_eq_mul,abs_mul]
    _= |W ⬝ᵥ u| :=by rw [he]
end SR.za2
end
section
open scoped Matrix
namespace SR.za2
open NF RM VF
public def zrt (X Y C W e₁ e₂:Vec) (R α β:ℝ):zbI:=
  ![zg2 X Y C (R • direction e₁ e₂ α),Y,C,W,
    (R*β) • zgi e₁ e₂ α]
lemma zSd {X Y C W e₁ e₂:Vec} {R α β:ℝ}
    (hD:gramDet Y C≠ 0) (hR:R≠ 0)
    (h₁:e₁ ⬝ᵥ e₁=1) (h₂:e₂ ⬝ᵥ e₂=1) (horth:e₁ ⬝ᵥ e₂=0)
    (hY₁:Y ⬝ᵥ e₁=0) (hY₂:Y ⬝ᵥ e₂=0)
    (hC₁:C ⬝ᵥ e₁=0) (hC₂:C ⬝ᵥ e₂=0):
    zrt X Y C W e₁ e₂ R α β∈ zcG:=by
  have hYV:Y ⬝ᵥ (R • direction e₁ e₂ α)=0:=by
    simp [direction,dotProduct_smul,dotProduct_add,hY₁,hY₂]
  have hCV:C ⬝ᵥ (R • direction e₁ e₂ α)=0:=by
    simp [direction,dotProduct_smul,dotProduct_add,hC₁,hC₂]
  have hV:R • direction e₁ e₂ α≠ 0:=by
    apply smul_ne_zero hR
    intro hh
    have hu:=zKt h₁ h₂ horth α
    rw [hh] at hu
    norm_num at hu
  exact zwQ hD hYV hCV hV
lemma zSc {X Y C W e₁ e₂:Vec} {R α β:ℝ}
    (hD:gramDet Y C≠ 0) (hR:R≠ 0)
    (h₁:e₁ ⬝ᵥ e₁=1) (h₂:e₂ ⬝ᵥ e₂=1) (horth:e₁ ⬝ᵥ e₂=0)
    (hY₁:Y ⬝ᵥ e₁=0) (hY₂:Y ⬝ᵥ e₂=0)
    (hC₁:C ⬝ᵥ e₁=0) (hC₂:C ⬝ᵥ e₂=0):
    |zbE (zrt X Y C W e₁ e₂ R α β) 2| =
      |W ⬝ᵥ zgi e₁ e₂ α| ∧
    |zbE (zrt X Y C W e₁ e₂ R α β) 3| = |R*β| :=by
  let J:=zrt X Y C W e₁ e₂ R α β
  have hJ:J∈ zcG:=
    zSd hD hR h₁ h₂ horth hY₁ hY₂ hC₁ hC₂
  let u:=zgi e₁ e₂ α
  have hu:u ⬝ᵥ u=1:=zRg h₁ h₂ horth α
  have hy:Y ⬝ᵥ u=0:=zCw hY₁ hY₂ α
  have hc:C ⬝ᵥ u=0:=zCw hC₁ hC₂ α
  have hv:u ⬝ᵥ (R • direction e₁ e₂ α)=0:=by
    rw [dotProduct_smul,dotProduct_comm u (direction e₁ e₂ α),
      zVK h₁ h₂ horth,smul_zero]
  have hx:J 0 ⬝ᵥ u=0:=by
    rw [dotProduct_comm]
    exact zVW ((dotProduct_comm _ _).trans hy)
      ((dotProduct_comm _ _).trans hc) hv
  have hn:zbt J ⬝ᵥ u=0:=by
    rw [dotProduct_comm]
    exact zRf R α h₁ h₂ horth hY₁ hY₂ hC₁ hC₂
  have hW:=Zdo hJ hu hx hy hn W
  have hA:=Zdo hJ hu hx hy hn ((R*β) • u)
  refine ⟨hW,?_⟩
  change |((R*β) • u) ⬝ᵥ zgu J| = |R*β|
  rw [hA,smul_dotProduct,hu,smul_eq_mul,mul_one]
lemma Zm9 {X Y C W e₁ e₂:Vec} {R α β:ℝ}
    (hD:gramDet Y C≠ 0) (hR:R≠ 0)
    (h₁:e₁ ⬝ᵥ e₁=1) (h₂:e₂ ⬝ᵥ e₂=1) (horth:e₁ ⬝ᵥ e₂=0)
    (hY₁:Y ⬝ᵥ e₁=0) (hY₂:Y ⬝ᵥ e₂=0)
    (hC₁:C ⬝ᵥ e₁=0) (hC₂:C ⬝ᵥ e₂=0):
    zbE (zrt X Y C W e₁ e₂ R α β) 3=0↔β=0:=by
  have h:=(zSc (X:=X) (W:=W) (α:=α) (β:=β) hD hR h₁ h₂ horth hY₁ hY₂ hC₁ hC₂).2
  rw [← abs_eq_zero,h,abs_eq_zero,mul_eq_zero]
  simp [hR]
end SR.za2
end
section
open scoped Matrix BigOperators
namespace SR.VF
open NF
lemma ZWB {m:Vec} (hm:m ⬝ᵥ m=1) (i:Fin 4): |m i| ≤ 1:=by
  have hs:m i ^ 2≤ m ⬝ᵥ m:=by
    simpa only [dotProduct,pow_two] using
      (Finset.single_le_sum (fun j (_:j∈ (Finset.univ:Finset (Fin 4)))=>
        mul_self_nonneg (m j)) (Finset.mem_univ i))
  rw [hm] at hs
  exact (sq_le_one_iff_abs_le_one _).mp hs
lemma zQS (W:Vec) {m:Vec} (hm:m ⬝ᵥ m=1):
    |W ⬝ᵥ m| ≤ 4 * ‖W‖ :=by
  calc
    |W ⬝ᵥ m| ≤ ∑ i:Fin 4,|W i * m i| :=Finset.abs_sum_le_sum_abs _ _
    _≤ ∑ i:Fin 4,|W i| :=by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (ZWB hm i)
    _≤ 4 * ‖W‖ :=by
      simpa only [Real.norm_eq_abs,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using
        Pi.sum_norm_apply_le_norm W
lemma ZyU {W m n:Vec} (hn:n ⬝ᵥ n=1) (hmn:m ⬝ᵥ n=0) (R d:ℝ):
    |(W + (R * d) • m) ⬝ᵥ n| ≤ 4 * ‖W‖ :=by
  rw [zXn hmn]
  exact zQS W hn
lemma ZQz {W m:Vec} (hm:m ⬝ᵥ m=1) (R d:ℝ):
    |(W + (R * d) • m) ⬝ᵥ m - R * d| ≤ 4 * ‖W‖ :=by
  rw [ZQy hm]
  simpa only [add_sub_cancel_left] using zQS W hm
lemma XGY {r R B M T C d E:ℝ}
    (hr:0 < r) (hR:r≤ R) (hT:0≤ T) (hC:0≤ C)
    (hB:M + (T + C + 1) / r < B) (hd:B - M≤ d) (hE: |E| ≤ C):
    T + 1 < R * d + E:=by
  have hdiv:(T + C + 1) / r < B - M:=by linarith
  have hprod:T + C + 1 < r * (B - M):=by
    have hh:=(div_lt_iff₀ hr).mp hdiv
    nlinarith
  have hBM:0 < B - M:=by nlinarith
  have hdpos:0 < d:=lt_of_lt_of_le hBM hd
  have hscale:r * d≤ R * d:=mul_le_mul_of_nonneg_right hR hdpos.le
  have hbase:r * (B - M)≤ r * d:=mul_le_mul_of_nonneg_left hd hr.le
  have hElow: -C≤ E:=(abs_le.mp hE).1
  linarith
end SR.VF
end
section
open scoped ContDiff Matrix
namespace SR.VF
open NF
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def zpr (Q:E→ Vec) (R:E→ ℝ) (e₁ e₂:E→ Vec)
    (α:E→ ℝ) (x v:E):Vec:=
  fderiv ℝ Q x v + (fderiv ℝ R x v) • direction (e₁ x) (e₂ x) (α x) +
    R x • (Real.cos (α x) • fderiv ℝ e₁ x v + Real.sin (α x) • fderiv ℝ e₂ x v)
lemma zIR {Q:E→ Vec} {R:E→ ℝ}
    {e₁ e₂:E→ Vec} {α:E→ ℝ} {x:E}
    (hQ:DifferentiableAt ℝ Q x) (hR:DifferentiableAt ℝ R x)
    (h₁:DifferentiableAt ℝ e₁ x) (h₂:DifferentiableAt ℝ e₂ x)
    (hα:DifferentiableAt ℝ α x) (v:E):
    fderiv ℝ (fun y=>Q y + R y • direction (e₁ y) (e₂ y) (α y)) x v=
      zpr Q R e₁ e₂ α x v +
        (R x * fderiv ℝ α x v) • zgi (e₁ x) (e₂ x) (α x):=by
  have hd:=hQ.hasFDerivAt.add (hR.hasFDerivAt.smul
    ((hα.hasFDerivAt.cos.smul h₁.hasFDerivAt).add
      (hα.hasFDerivAt.sin.smul h₂.hasFDerivAt)))
  change HasFDerivAt (fun y=>Q y + R y • direction (e₁ y) (e₂ y) (α y)) _ x at hd
  rw [hd.fderiv]
  ext i
  simp only [zpr,direction,zgi,add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply',smul_eq_mul,
    neg_mul]
  ring
lemma ZaL (e₁ e₂:Vec) (α:ℝ):
    ‖direction e₁ e₂ α‖ ≤ ‖e₁‖ + ‖e₂‖ :=by
  calc
    ‖direction e₁ e₂ α‖ ≤ ‖Real.cos α • e₁‖ + ‖Real.sin α • e₂‖ :=norm_add_le _ _
    _≤ ‖e₁‖ + ‖e₂‖ :=add_le_add
      (by rw [norm_smul,Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one α))
      (by rw [norm_smul,Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one α))
lemma Zgt (Q:E→ Vec) (R:E→ ℝ) (e₁ e₂:E→ Vec)
    (α:E→ ℝ) (x v:E):
    ‖zpr Q R e₁ e₂ α x v‖ ≤
      ‖fderiv ℝ Q x v‖ + |fderiv ℝ R x v| * (‖e₁ x‖ + ‖e₂ x‖) +
        |R x| * (‖fderiv ℝ e₁ x v‖ + ‖fderiv ℝ e₂ x v‖):=by
  unfold zpr
  calc
    ‖fderiv ℝ Q x v + (fderiv ℝ R x v) • direction (e₁ x) (e₂ x) (α x) +
        R x • (Real.cos (α x) • fderiv ℝ e₁ x v + Real.sin (α x) • fderiv ℝ e₂ x v)‖
      ≤ ‖fderiv ℝ Q x v‖ + ‖(fderiv ℝ R x v) • direction (e₁ x) (e₂ x) (α x)‖ +
        ‖R x • (Real.cos (α x) • fderiv ℝ e₁ x v + Real.sin (α x) • fderiv ℝ e₂ x v)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
    _≤ ‖fderiv ℝ Q x v‖ + |fderiv ℝ R x v| * (‖e₁ x‖ + ‖e₂ x‖) +
        |R x| * (‖fderiv ℝ e₁ x v‖ + ‖fderiv ℝ e₂ x v‖):=by
      simp only [norm_smul,Real.norm_eq_abs]
      exact add_le_add (add_le_add (le_refl _)
        (mul_le_mul_of_nonneg_left (ZaL _ _ _) (abs_nonneg _)))
        (mul_le_mul_of_nonneg_left (ZaL _ _ _) (abs_nonneg _))
end SR.VF
end
section
open Set
open scoped ContDiff Matrix
namespace SR.VF
open NF
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def zLn (Q:E→ Vec) (R:E→ ℝ) (e₁ e₂:E→ Vec) (d:E)
    (z:E × ℝ):Vec:=
  fderiv ℝ Q z.1 d + (fderiv ℝ R z.1 d) • direction (e₁ z.1) (e₂ z.1) z.2 +
    R z.1 • (Real.cos z.2 • fderiv ℝ e₁ z.1 d + Real.sin z.2 • fderiv ℝ e₂ z.1 d)
public def zwD (X Y C:E→ Vec) (R:E→ ℝ) (e₁ e₂:E→ Vec)
    (z:E × ℝ):Vec:=
  normalize (zln (X z.1) (Y z.1) (C z.1)
    (R z.1 • direction (e₁ z.1) (e₂ z.1) z.2))
public def zi4 (X Y C:E→ Vec) (R:E→ ℝ) (e₁ e₂:E→ Vec)
    (z:E × ℝ):ℝ:=
  zw5 (X z.1) (Y z.1) (C z.1) (R z.1 • direction (e₁ z.1) (e₂ z.1) z.2)
public def zkG (Q X Y C:E→ Vec) (R:E→ ℝ) (e₁ e₂:E→ Vec) (d:E)
    (z:E × ℝ):ℝ:=zLn Q R e₁ e₂ d z ⬝ᵥ zwD X Y C R e₁ e₂ z
lemma ZzC {Q e₁ e₂:E→ Vec} {R:E→ ℝ} {U:Set E}
    (hU:IsOpen U) (hQ:ContDiffOn ℝ ∞ Q U) (hR:ContDiffOn ℝ ∞ R U)
    (h₁:ContDiffOn ℝ ∞ e₁ U) (h₂:ContDiffOn ℝ ∞ e₂ U) (d:E):
    ContDiffOn ℝ ∞ (zLn Q R e₁ e₂ d) (U ×ˢ univ):=by
  have hDQ:ContDiffOn ℝ ∞ (fun z:E × ℝ=>fderiv ℝ Q z.1 d) (U ×ˢ univ):=
    ((hQ.fderiv_of_isOpen hU (m:= ∞) (by simp)).clm_apply contDiffOn_const).comp
    contDiffOn_fst (fun z hz=>hz.1)
  have hDR:ContDiffOn ℝ ∞ (fun z:E × ℝ=>fderiv ℝ R z.1 d) (U ×ˢ univ):=
    ((hR.fderiv_of_isOpen hU (m:= ∞) (by simp)).clm_apply contDiffOn_const).comp
    contDiffOn_fst (fun z hz=>hz.1)
  have hD₁:ContDiffOn ℝ ∞ (fun z:E × ℝ=>fderiv ℝ e₁ z.1 d) (U ×ˢ univ):=
    ((h₁.fderiv_of_isOpen hU (m:= ∞) (by simp)).clm_apply contDiffOn_const).comp
    contDiffOn_fst (fun z hz=>hz.1)
  have hD₂:ContDiffOn ℝ ∞ (fun z:E × ℝ=>fderiv ℝ e₂ z.1 d) (U ×ˢ univ):=
    ((h₂.fderiv_of_isOpen hU (m:= ∞) (by simp)).clm_apply contDiffOn_const).comp
    contDiffOn_fst (fun z hz=>hz.1)
  exact (hDQ.add (hDR.smul
    ((contDiffOn_snd.cos.smul (h₁.comp contDiffOn_fst (fun z hz=>hz.1))).add
      (contDiffOn_snd.sin.smul (h₂.comp contDiffOn_fst (fun z hz=>hz.1)))))).add
    ((hR.comp contDiffOn_fst (fun z hz=>hz.1)).smul
      ((contDiffOn_snd.cos.smul hD₁).add (contDiffOn_snd.sin.smul hD₂)))
lemma ZzE {X Y C e₁ e₂:E→ Vec} {R:E→ ℝ} {U:Set E}
    (hU:IsOpen U) (hX:ContDiffOn ℝ ∞ X U) (hY:ContDiffOn ℝ ∞ Y U)
    (hC:ContDiffOn ℝ ∞ C U) (hR:ContDiffOn ℝ ∞ R U)
    (h₁:ContDiffOn ℝ ∞ e₁ U) (h₂:ContDiffOn ℝ ∞ e₂ U)
    (hD: ∀ x∈ U,gramDet (Y x) (C x)≠ 0)
    (hframe: ∀ x∈ U,e₁ x ⬝ᵥ e₁ x=1∧e₂ x ⬝ᵥ e₂ x=1∧e₁ x ⬝ᵥ e₂ x=0∧
      Y x ⬝ᵥ e₁ x=0∧C x ⬝ᵥ e₁ x=0∧Y x ⬝ᵥ e₂ x=0∧C x ⬝ᵥ e₂ x=0)
    (hR0: ∀ x∈ U,R x≠ 0):
    ContDiffOn ℝ ∞ (zwD X Y C R e₁ e₂) (U ×ˢ univ)∧
      ContDiffOn ℝ ∞ (zi4 X Y C R e₁ e₂) (U ×ˢ univ):=by
  let V:E × ℝ→ Vec:=fun z=>R z.1 • direction (e₁ z.1) (e₂ z.1) z.2
  have hV:ContDiffOn ℝ ∞ V (U ×ˢ univ):=
    (hR.comp contDiffOn_fst (fun z hz=>hz.1)).smul
      ((contDiffOn_snd.cos.smul (h₁.comp contDiffOn_fst (fun z hz=>hz.1))).add
        (contDiffOn_snd.sin.smul (h₂.comp contDiffOn_fst (fun z hz=>hz.1))))
  have hVY (z:E × ℝ) (hz:z∈ U ×ˢ (univ:Set ℝ)):Y z.1 ⬝ᵥ V z=0:=by
    have hf:=hframe z.1 hz.1
    simp [V,direction,dotProduct_add,dotProduct_smul,hf.2.2.2.1,hf.2.2.2.2.2.1]
  have hVC (z:E × ℝ) (hz:z∈ U ×ˢ (univ:Set ℝ)):C z.1 ⬝ᵥ V z=0:=by
    have hf:=hframe z.1 hz.1
    simp [V,direction,dotProduct_add,dotProduct_smul,hf.2.2.2.2.1,hf.2.2.2.2.2.2]
  have hV0 (z:E × ℝ) (hz:z∈ U ×ˢ (univ:Set ℝ)):V z≠ 0:=by
    apply smul_ne_zero (hR0 z.1 hz.1)
    have hf:=hframe z.1 hz.1
    intro he
    have hu:=zKt hf.1 hf.2.1 hf.2.2.1 z.2
    rw [he] at hu
    norm_num at hu
  have hN:=zZp (hU.prod isOpen_univ)
    (hX.comp contDiffOn_fst (fun z hz=>hz.1))
    (hY.comp contDiffOn_fst (fun z hz=>hz.1))
    (hC.comp contDiffOn_fst (fun z hz=>hz.1)) hV
    (fun z hz=>hD z.1 hz.1) hVY hVC hV0
  have hN0 (z:E × ℝ) (hz:z∈ U ×ˢ (univ:Set ℝ)):
      zln (X z.1) (Y z.1) (C z.1) (V z)≠ 0:=
    (zwQ (hD z.1 hz.1) (hVY z hz) (hVC z hz) (hV0 z hz)).2
  constructor
  · intro z hz
    exact (zoa (hN.contDiffAt ((hU.prod isOpen_univ).mem_nhds hz))
      (hN0 z hz)).contDiffWithinAt
  · exact (zjS hN hN).sqrt (fun z hz=>(zhu (hN0 z hz)).ne')
lemma zXM {Q X Y C e₁ e₂:E→ Vec} {R:E→ ℝ} {U:Set E}
    (hU:IsOpen U) (hQ:ContDiffOn ℝ ∞ Q U) (hX:ContDiffOn ℝ ∞ X U)
    (hY:ContDiffOn ℝ ∞ Y U) (hC:ContDiffOn ℝ ∞ C U) (hR:ContDiffOn ℝ ∞ R U)
    (h₁:ContDiffOn ℝ ∞ e₁ U) (h₂:ContDiffOn ℝ ∞ e₂ U)
    (hD: ∀ x∈ U,gramDet (Y x) (C x)≠ 0)
    (hframe: ∀ x∈ U,e₁ x ⬝ᵥ e₁ x=1∧e₂ x ⬝ᵥ e₂ x=1∧e₁ x ⬝ᵥ e₂ x=0∧
      Y x ⬝ᵥ e₁ x=0∧C x ⬝ᵥ e₁ x=0∧Y x ⬝ᵥ e₂ x=0∧C x ⬝ᵥ e₂ x=0)
    (hR0: ∀ x∈ U,R x≠ 0) (d:E):
    ContDiffOn ℝ ∞ (zkG Q X Y C R e₁ e₂ d) (U ×ˢ univ)∧
      ContDiffOn ℝ ∞ (zi4 X Y C R e₁ e₂) (U ×ˢ univ):=by
  obtain ⟨hN,hS⟩:=ZzE hU hX hY hC hR h₁ h₂ hD hframe hR0
  exact ⟨zjS (ZzC hU hQ hR h₁ h₂ d) hN,hS⟩
lemma zHW {Q X Y C e₁ e₂:E→ Vec} {R α:E→ ℝ} {x d:E}
    (hQ:DifferentiableAt ℝ Q x) (hR:DifferentiableAt ℝ R x)
    (h₁:DifferentiableAt ℝ e₁ x) (h₂:DifferentiableAt ℝ e₂ x)
    (hα:DifferentiableAt ℝ α x)
    (hframe:e₁ x ⬝ᵥ e₁ x=1∧e₂ x ⬝ᵥ e₂ x=1∧e₁ x ⬝ᵥ e₂ x=0∧
      Y x ⬝ᵥ e₁ x=0∧C x ⬝ᵥ e₁ x=0∧Y x ⬝ᵥ e₂ x=0∧C x ⬝ᵥ e₂ x=0):
    fderiv ℝ (fun y=>Q y + R y • direction (e₁ y) (e₂ y) (α y)) x d ⬝ᵥ
        zwD X Y C R e₁ e₂ (x,α x)=
      zkG Q X Y C R e₁ e₂ d (x,α x):=by
  rw [zIR hQ hR h₁ h₂ hα]
  exact zXn
    (zRf (R x) (α x) hframe.1 hframe.2.1 hframe.2.2.1
      hframe.2.2.2.1 hframe.2.2.2.2.2.1 hframe.2.2.2.2.1 hframe.2.2.2.2.2.2) _ _
end SR.VF
end
section
open Set
open scoped ContDiff Matrix
namespace SR.VF
open NF
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma Xel {Q:E→ Vec} {R:E→ ℝ} {e₁ e₂:E→ Vec}
    (hQ:ContDiff ℝ ∞ Q) (hR:ContDiff ℝ ∞ R)
    (h₁:ContDiff ℝ ∞ e₁) (h₂:ContDiff ℝ ∞ e₂)
    {K:Set E} (hK:IsCompact K) (v:E):
    ∃ C:ℝ,0≤ C∧ ∀ (α:E→ ℝ) x,x∈ K→
      ‖zpr Q R e₁ e₂ α x v‖ ≤ C:=by
  have hDQ:Continuous (fun x=>fderiv ℝ Q x v):=
    ((hQ.fderiv_right (m:= ∞) (by simp)).clm_apply contDiff_const).continuous
  have hDR:Continuous (fun x=>fderiv ℝ R x v):=
    ((hR.fderiv_right (m:= ∞) (by simp)).clm_apply contDiff_const).continuous
  have hD₁:Continuous (fun x=>fderiv ℝ e₁ x v):=
    ((h₁.fderiv_right (m:= ∞) (by simp)).clm_apply contDiff_const).continuous
  have hD₂:Continuous (fun x=>fderiv ℝ e₂ x v):=
    ((h₂.fderiv_right (m:= ∞) (by simp)).clm_apply contDiff_const).continuous
  let L:E→ ℝ:=fun x=>‖fderiv ℝ Q x v‖ +
    |fderiv ℝ R x v| * (‖e₁ x‖ + ‖e₂ x‖) +
      |R x| * (‖fderiv ℝ e₁ x v‖ + ‖fderiv ℝ e₂ x v‖)
  have hL:Continuous L:=
    (hDQ.norm.add (hDR.abs.mul (h₁.continuous.norm.add h₂.continuous.norm))).add
      (hR.continuous.abs.mul (hD₁.norm.add hD₂.norm))
  obtain ⟨C,hC⟩:=hK.exists_bound_of_continuousOn hL.continuousOn
  refine ⟨max 0 C,le_max_left _ _,fun α x hx=> ?_⟩
  exact (Zgt Q R e₁ e₂ α x v).trans
    ((le_abs_self (L x)).trans ((hC x hx).trans (le_max_right _ _)))
lemma ZpP {Q:E→ Vec} {R:E→ ℝ} {e₁ e₂:E→ Vec}
    {U K:Set E} (hU:IsOpen U) (hK:IsCompact K) (hKU:K ⊆ U)
    (hQ:ContDiffOn ℝ ∞ Q U) (hR:ContDiffOn ℝ ∞ R U)
    (h₁:ContDiffOn ℝ ∞ e₁ U) (h₂:ContDiffOn ℝ ∞ e₂ U) (v:E):
    ∃ C:ℝ,0≤ C∧ ∀ (α:E→ ℝ) x,x∈ K→
      ‖zpr Q R e₁ e₂ α x v‖ ≤ C:=by
  have hDQ:ContinuousOn (fun x=>fderiv ℝ Q x v) U:=
    ((hQ.fderiv_of_isOpen hU (m:= ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
  have hDR:ContinuousOn (fun x=>fderiv ℝ R x v) U:=
    ((hR.fderiv_of_isOpen hU (m:= ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
  have hD₁:ContinuousOn (fun x=>fderiv ℝ e₁ x v) U:=
    ((h₁.fderiv_of_isOpen hU (m:= ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
  have hD₂:ContinuousOn (fun x=>fderiv ℝ e₂ x v) U:=
    ((h₂.fderiv_of_isOpen hU (m:= ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
  let L:E→ ℝ:=fun x=>‖fderiv ℝ Q x v‖ +
    |fderiv ℝ R x v| * (‖e₁ x‖ + ‖e₂ x‖) +
      |R x| * (‖fderiv ℝ e₁ x v‖ + ‖fderiv ℝ e₂ x v‖)
  have hL:ContinuousOn L U:=
    (hDQ.norm.add (hDR.abs.mul (h₁.continuousOn.norm.add h₂.continuousOn.norm))).add
      (hR.continuousOn.abs.mul (hD₁.norm.add hD₂.norm))
  obtain ⟨C,hC⟩:=hK.exists_bound_of_continuousOn (hL.mono hKU)
  refine ⟨max 0 C,le_max_left _ _,fun α x hx=> ?_⟩
  exact (Zgt Q R e₁ e₂ α x v).trans
    ((le_abs_self (L x)).trans ((hC x hx).trans (le_max_right _ _)))
lemma Xde {Q:E→ Vec} {R:E→ ℝ}
    {e₁ e₂:E→ Vec} {α:E→ ℝ} {x v:E} {n:Vec}
    (hQ:DifferentiableAt ℝ Q x) (hR:DifferentiableAt ℝ R x)
    (h₁:DifferentiableAt ℝ e₁ x) (h₂:DifferentiableAt ℝ e₂ x)
    (hα:DifferentiableAt ℝ α x) (hn:n ⬝ᵥ n=1)
    (horth:zgi (e₁ x) (e₂ x) (α x) ⬝ᵥ n=0):
    |fderiv ℝ (fun y=>Q y + R y • direction (e₁ y) (e₂ y) (α y)) x v ⬝ᵥ n| ≤
      4 * ‖zpr Q R e₁ e₂ α x v‖ :=by
  rw [zIR hQ hR h₁ h₂ hα]
  exact ZyU hn horth _ _
lemma ZnH {Q:E→ Vec} {R:E→ ℝ}
    {e₁ e₂:E→ Vec} {α:E→ ℝ} {x v:E}
    (hQ:DifferentiableAt ℝ Q x) (hR:DifferentiableAt ℝ R x)
    (h₁:DifferentiableAt ℝ e₁ x) (h₂:DifferentiableAt ℝ e₂ x)
    (hα:DifferentiableAt ℝ α x)
    (hunit:zgi (e₁ x) (e₂ x) (α x) ⬝ᵥ
      zgi (e₁ x) (e₂ x) (α x)=1):
    |fderiv ℝ (fun y=>Q y + R y • direction (e₁ y) (e₂ y) (α y)) x v ⬝ᵥ
      zgi (e₁ x) (e₂ x) (α x) - R x * fderiv ℝ α x v| ≤
      4 * ‖zpr Q R e₁ e₂ α x v‖ :=by
  rw [zIR hQ hR h₁ h₂ hα]
  exact ZQz hunit _ _
end SR.VF
end
section
open scoped ContDiff Matrix
namespace SR.VF
open NF
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma ZnI {Q:E→ Vec} {R:E→ ℝ}
    {e₁ e₂:E→ Vec} {α:E→ ℝ} {x v:E} {r C T:ℝ}
    (hQ:DifferentiableAt ℝ Q x) (hR:DifferentiableAt ℝ R x)
    (h₁:DifferentiableAt ℝ e₁ x) (h₂:DifferentiableAt ℝ e₂ x)
    (hα:DifferentiableAt ℝ α x)
    (hunit:zgi (e₁ x) (e₂ x) (α x) ⬝ᵥ
      zgi (e₁ x) (e₂ x) (α x)=1)
    (hr:0 < r) (hRx:r≤ R x) (hC:0≤ C) (hT:0≤ T)
    (hbound:‖zpr Q R e₁ e₂ α x v‖ ≤ C)
    (hlarge:(T + 4 * C + 1) / r < fderiv ℝ α x v):
    T + 1 < fderiv ℝ (fun y=>Q y + R y • direction (e₁ y) (e₂ y) (α y)) x v ⬝ᵥ
      zgi (e₁ x) (e₂ x) (α x):=by
  have herr:=ZnH (v:=v) hQ hR h₁ h₂ hα hunit
  have hE:=abs_le.mp (herr.trans (mul_le_mul_of_nonneg_left hbound (by norm_num:(0:ℝ)≤ 4)))
  have hprod:T + 4 * C + 1 < r * fderiv ℝ α x v:=by
    have hd:=(div_lt_iff₀ hr).mp hlarge
    nlinarith
  have hdpos:0 < fderiv ℝ α x v:=by
    have hpos:0 < (T + 4 * C + 1) / r:=div_pos (by linarith) hr
    exact hpos.trans hlarge
  have hscale:=mul_le_mul_of_nonneg_right hRx hdpos.le
  linarith [hE.1]
end SR.VF
end
section
open scoped ContDiff Matrix
namespace SR.za2
open NF RM VF
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def znF (Q X Y C:E→ Vec) (R:E→ ℝ)
    (e₁ e₂:E→ Vec) (α:E→ ℝ) (β:ℝ) (x d:E):zbI:=
  zrt (X x) (Y x) (C x)
    (fderiv ℝ (fun y=>Q y+R y • direction (e₁ y) (e₂ y) (α y)) x d)
    (e₁ x) (e₂ x) (R x) (α x) β
lemma Xdd (Q X Y C:E→ Vec) (R:E→ ℝ)
    (e₁ e₂:E→ Vec) (α:E→ ℝ) (β:ℝ) (x d:E):
    zbE (znF Q X Y C R e₁ e₂ α β x d) 0=
      zi4 X Y C R e₁ e₂ (x,α x):=rfl
lemma zSt {Q X Y C e₁ e₂:E→ Vec} {R α:E→ ℝ}
    {x d:E} (β:ℝ) (hQ:DifferentiableAt ℝ Q x) (hR:DifferentiableAt ℝ R x)
    (h₁:DifferentiableAt ℝ e₁ x) (h₂:DifferentiableAt ℝ e₂ x)
    (hα:DifferentiableAt ℝ α x)
    (hframe:e₁ x ⬝ᵥ e₁ x=1∧e₂ x ⬝ᵥ e₂ x=1∧e₁ x ⬝ᵥ e₂ x=0∧
      Y x ⬝ᵥ e₁ x=0∧C x ⬝ᵥ e₁ x=0∧Y x ⬝ᵥ e₂ x=0∧C x ⬝ᵥ e₂ x=0):
    zbE (znF Q X Y C R e₁ e₂ α β x d) 1=
      zkG Q X Y C R e₁ e₂ d (x,α x):=
  zHW hQ hR h₁ h₂ hα hframe
lemma Znw {Q X Y C e₁ e₂:E→ Vec}
    {R α:E→ ℝ} {x d:E} (β:ℝ) {r B T:ℝ}
    (hQ:DifferentiableAt ℝ Q x) (hR:DifferentiableAt ℝ R x)
    (h₁:DifferentiableAt ℝ e₁ x) (h₂:DifferentiableAt ℝ e₂ x)
    (hα:DifferentiableAt ℝ α x)
    (hD:gramDet (Y x) (C x)≠ 0)
    (hframe:e₁ x ⬝ᵥ e₁ x=1∧e₂ x ⬝ᵥ e₂ x=1∧e₁ x ⬝ᵥ e₂ x=0∧
      Y x ⬝ᵥ e₁ x=0∧C x ⬝ᵥ e₁ x=0∧Y x ⬝ᵥ e₂ x=0∧C x ⬝ᵥ e₂ x=0)
    (hr:0 < r) (hRx:r≤ R x) (hB:0≤ B) (hT:0≤ T)
    (hbound:‖zpr Q R e₁ e₂ α x d‖ ≤ B)
    (hlarge:(T+4*B+1)/r < fderiv ℝ α x d):
    T+1 < |zbE (znF Q X Y C R e₁ e₂ α β x d) 2| :=by
  have hunit:=zRg hframe.1 hframe.2.1 hframe.2.2.1 (α x)
  have hdom:=ZnI hQ hR h₁ h₂ hα hunit hr hRx hB hT hbound hlarge
  have he:=(zSc (X:=X x)
    (W:=fderiv ℝ (fun y=>Q y+R y • direction (e₁ y) (e₂ y) (α y)) x d)
    (α:=α x) (β:=β) hD (hr.trans_le hRx).ne'
    hframe.1 hframe.2.1 hframe.2.2.1 hframe.2.2.2.1 hframe.2.2.2.2.2.1
    hframe.2.2.2.2.1 hframe.2.2.2.2.2.2).1
  change T+1 < |zbE
    (zrt (X x) (Y x) (C x) _ (e₁ x) (e₂ x) (R x) (α x) β) 2|
  rw [he]
  exact hdom.trans_le (le_abs_self _)
end SR.za2
end
section
open Set
open scoped ContDiff Matrix
namespace SR.VF
open NF
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma ZzD {X Y C e₁ e₂:E→ Vec} {R:E→ ℝ} {x:E}
    (hD:gramDet (Y x) (C x)≠ 0) (hR:R x≠ 0)
    (hframe:e₁ x ⬝ᵥ e₁ x=1∧e₂ x ⬝ᵥ e₂ x=1∧e₁ x ⬝ᵥ e₂ x=0∧
      Y x ⬝ᵥ e₁ x=0∧C x ⬝ᵥ e₁ x=0∧Y x ⬝ᵥ e₂ x=0∧C x ⬝ᵥ e₂ x=0)
    (α:ℝ):0 < zi4 X Y C R e₁ e₂ (x,α):=by
  apply ZaW hD
  · simp [direction,dotProduct_smul,dotProduct_add,hframe.2.2.2.1,hframe.2.2.2.2.2.1]
  · simp [direction,dotProduct_smul,dotProduct_add,hframe.2.2.2.2.1,hframe.2.2.2.2.2.2]
  · apply smul_ne_zero hR
    intro he
    have hh:=zKt hframe.1 hframe.2.1 hframe.2.2.1 α
    rw [he] at hh
    norm_num at hh
lemma ZoU {Q X Y C e₁ e₂:E→ Vec} {R:E→ ℝ}
    {U K:Set E} (hU:IsOpen U) (hK:IsCompact K) (hKU:K ⊆ U)
    (hQ:ContDiffOn ℝ ∞ Q U) (hX:ContDiffOn ℝ ∞ X U)
    (hY:ContDiffOn ℝ ∞ Y U) (hC:ContDiffOn ℝ ∞ C U)
    (hR:ContDiffOn ℝ ∞ R U) (h₁:ContDiffOn ℝ ∞ e₁ U) (h₂:ContDiffOn ℝ ∞ e₂ U)
    (hD: ∀ x∈ U,gramDet (Y x) (C x)≠ 0)
    (hframe: ∀ x∈ U,e₁ x ⬝ᵥ e₁ x=1∧e₂ x ⬝ᵥ e₂ x=1∧e₁ x ⬝ᵥ e₂ x=0∧
      Y x ⬝ᵥ e₁ x=0∧C x ⬝ᵥ e₁ x=0∧Y x ⬝ᵥ e₂ x=0∧C x ⬝ᵥ e₂ x=0)
    (hR0: ∀ x∈ U,R x≠ 0) (d:E):
    ∃ sLo sHi B:ℝ,0 < sLo∧0 < sHi∧0≤ B∧ ∀ x∈ K,∀ α:ℝ,
      sLo≤ zi4 X Y C R e₁ e₂ (x,α)∧
      zi4 X Y C R e₁ e₂ (x,α)≤ sHi∧
      |zkG Q X Y C R e₁ e₂ d (x,α)| ≤ B:=by
  obtain ⟨hfirst,hsize⟩:=zXM hU hQ hX hY hC hR h₁ h₂ hD hframe hR0 d
  let Z:Set (E × ℝ):=K ×ˢ Icc (-Real.pi) Real.pi
  have hZ:IsCompact Z:=hK.prod isCompact_Icc
  have hZU:Z ⊆ U ×ˢ univ:=fun z hz=>⟨hKU hz.1,mem_univ _⟩
  have hs:ContinuousOn (zi4 X Y C R e₁ e₂) Z:=hsize.continuousOn.mono hZU
  have hf:ContinuousOn (zkG Q X Y C R e₁ e₂ d) Z:=hfirst.continuousOn.mono hZU
  rcases K.eq_empty_or_nonempty with hempty | hne
  · refine ⟨1,1,0,zero_lt_one,zero_lt_one,le_rfl,?_⟩
    simp [hempty]
  have hZne:Z.Nonempty:=by
    obtain ⟨x,hx⟩:=hne
    exact ⟨(x,0),hx,by constructor <;> linarith [Real.pi_pos]⟩
  obtain ⟨z,hz,hmin⟩:=hZ.exists_isMinOn hZne hs
  obtain ⟨S,hS⟩:=hZ.exists_bound_of_continuousOn hs
  obtain ⟨B,hB⟩:=hZ.exists_bound_of_continuousOn hf
  refine ⟨zi4 X Y C R e₁ e₂ z,max 1 S,max 0 B,
    ZzD (hD z.1 (hKU hz.1)) (hR0 z.1 (hKU hz.1)) (hframe z.1 (hKU hz.1)) z.2,
    lt_of_lt_of_le zero_lt_one (le_max_left _ _),le_max_left _ _,?_⟩
  intro x hx α
  let θ:=(α:Real.Angle).toReal
  have hθ:θ∈ Icc (-Real.pi) Real.pi:=
    ⟨(Real.Angle.toReal_mem_Ioc (α:Real.Angle)).1.le,(Real.Angle.toReal_mem_Ioc (α:Real.Angle)).2⟩
  have hcos:Real.cos θ=Real.cos α:=(Real.Angle.cos_toReal _).trans (Real.Angle.cos_coe _)
  have hsin:Real.sin θ=Real.sin α:=(Real.Angle.sin_toReal _).trans (Real.Angle.sin_coe _)
  have hsizeEq:zi4 X Y C R e₁ e₂ (x,θ)=zi4 X Y C R e₁ e₂ (x,α):=by
    simp only [zi4,direction,hcos,hsin]
  have hfirstEq:zkG Q X Y C R e₁ e₂ d (x,θ)=
      zkG Q X Y C R e₁ e₂ d (x,α):=by
    simp only [zkG,zLn,zwD,direction,hcos,hsin]
  have hxθ:(x,θ)∈ Z:=⟨hx,hθ⟩
  rw [← hsizeEq,← hfirstEq]
  exact ⟨hmin hxθ,(le_abs_self _).trans ((hS _ hxθ).trans (le_max_right _ _)),
    (hB _ hxθ).trans (le_max_right _ _)⟩
end SR.VF
end
section
open Set
open scoped ContDiff Matrix
namespace SR.za2
open NF VF
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma zSI {Q X Y C e₁ e₂:E→ Vec} {R:E→ ℝ}
    {U K:Set E} (hU:IsOpen U) (hK:IsCompact K) (hKU:K ⊆ U)
    (hQ:ContDiffOn ℝ ∞ Q U) (hX:ContDiffOn ℝ ∞ X U)
    (hY:ContDiffOn ℝ ∞ Y U) (hC:ContDiffOn ℝ ∞ C U)
    (hR:ContDiffOn ℝ ∞ R U) (h₁:ContDiffOn ℝ ∞ e₁ U) (h₂:ContDiffOn ℝ ∞ e₂ U)
    (hD: ∀ x∈ U,gramDet (Y x) (C x)≠ 0)
    (hframe: ∀ x∈ U,e₁ x ⬝ᵥ e₁ x=1∧e₂ x ⬝ᵥ e₂ x=1∧e₁ x ⬝ᵥ e₂ x=0∧
      Y x ⬝ᵥ e₁ x=0∧C x ⬝ᵥ e₁ x=0∧Y x ⬝ᵥ e₂ x=0∧C x ⬝ᵥ e₂ x=0)
    (hRpos: ∀ x∈ U,0 < R x) (d:E):
    ∃ sLo sHi D:ℝ,0 < sLo∧0 < sHi∧0≤ D∧
      ∀ H:ℝ,0≤ H→ ∃ Λ:ℝ,0 < Λ∧
      ∀ (α:E→ ℝ) x,x∈ K→ DifferentiableAt ℝ α x→ ∀ β:ℝ,
        znF Q X Y C R e₁ e₂ α β x d∈ zcG∧
        sLo≤ zbE (znF Q X Y C R e₁ e₂ α β x d) 0∧
        zbE (znF Q X Y C R e₁ e₂ α β x d) 0≤ sHi∧
        |zbE (znF Q X Y C R e₁ e₂ α β x d) 1| ≤ D∧
        (Λ < fderiv ℝ α x d→
          H+2 < |zbE (znF Q X Y C R e₁ e₂ α β x d) 2|):=by
  obtain ⟨sLo,sHi,D,hsLo,hsHi,hD0,hcoef⟩:=ZoU
    hU hK hKU hQ hX hY hC hR h₁ h₂ hD hframe (fun x hx=>(hRpos x hx).ne') d
  obtain ⟨B,hB,herror⟩:=ZpP hU hK hKU hQ hR h₁ h₂ d
  have hrcont:ContinuousOn R K:=hR.continuousOn.mono hKU
  rcases K.eq_empty_or_nonempty with hE | hne
  · refine ⟨sLo,sHi,D,hsLo,hsHi,hD0,fun H _=>⟨1,zero_lt_one,?_⟩⟩
    simp [hE]
  obtain ⟨p,hp,hmin⟩:=hK.exists_isMinOn hne hrcont
  have hr:0 < R p:=hRpos p (hKU hp)
  refine ⟨sLo,sHi,D,hsLo,hsHi,hD0,fun H hH=>
    ⟨(H+1+4*B+1)/(R p),div_pos (by positivity) hr,?_⟩⟩
  intro α x hx hα β
  have hxU:=hKU hx
  have hf:=hframe x hxU
  have hQx:=(hQ.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)
  have hRx:=(hR.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)
  have h1x:=(h₁.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)
  have h2x:=(h₂.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)
  have hreg:znF Q X Y C R e₁ e₂ α β x d∈ zcG:=
    zSd (hD x hxU) (hRpos x hxU).ne'
      hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.2.1 hf.2.2.2.2.1 hf.2.2.2.2.2.2
  refine ⟨hreg,?_,?_,?_,?_⟩
  · exact (hcoef x hx (α x)).1
  · exact (hcoef x hx (α x)).2.1
  · rw [zSt β hQx hRx h1x h2x hα hf]
    exact (hcoef x hx (α x)).2.2
  · intro hlarge
    have hh:=Znw (X:=X) (Y:=Y) (C:=C) β hQx hRx h1x h2x hα
      (hD x hxU) hf hr (hmin hx) hB (by linarith:0≤ H+1) (herror α x hx) hlarge
    linarith
end SR.za2
end
section
open Set
open scoped ContDiff Matrix
namespace SR.za2
open NF VF RM
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def zld (Q X Y C:E→ Vec) (R:E→ ℝ)
    (e₁ e₂:E→ Vec) (α:E × ℝ→ ℝ) (d:E) (z:E × ℝ):zbI:=
  zrt (X z.1) (Y z.1) (C z.1)
    (fderiv ℝ (fun w:E × ℝ=>Q w.1 + R w.1 • direction (e₁ w.1) (e₂ w.1) (α w)) z (d,0))
    (e₁ z.1) (e₂ z.1) (R z.1) (α z) (fderiv ℝ α z (0,1))
lemma zEe {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f:E × ℝ→ F} {x:E} {t:ℝ} (hf:DifferentiableAt ℝ f (x,t)) (d:E):
    fderiv ℝ (fun y=>f (y,t)) x d=fderiv ℝ f (x,t) (d,0):=by
  have hslice:HasFDerivAt (fun y:E=>(y,t))
      ((ContinuousLinearMap.id ℝ E).prod (0:E→L[ℝ] ℝ)) x:=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  exact congrArg (fun L:E→L[ℝ] F=>L d) (hf.hasFDerivAt.comp x hslice).fderiv
lemma zIN {Q X Y C e₁ e₂:E→ Vec} {R:E→ ℝ}
    {α:E × ℝ→ ℝ} {x:E} {t:ℝ}
    (hQ:DifferentiableAt ℝ Q x) (hR:DifferentiableAt ℝ R x)
    (h₁:DifferentiableAt ℝ e₁ x) (h₂:DifferentiableAt ℝ e₂ x)
    (hα:DifferentiableAt ℝ α (x,t)) (d:E):
    zld Q X Y C R e₁ e₂ α d (x,t)=
      znF Q X Y C R e₁ e₂ (fun y=>α (y,t))
        (fderiv ℝ α (x,t) (0,1)) x d:=by
  have hf:=hasFDerivAt_fst (𝕜:=ℝ) (p:=(x,t))
  have hd:=(hQ.hasFDerivAt.comp (x,t) hf).add ((hR.hasFDerivAt.comp (x,t) hf).smul
    ((hα.hasFDerivAt.cos.smul (h₁.hasFDerivAt.comp (x,t) hf)).add
      (hα.hasFDerivAt.sin.smul (h₂.hasFDerivAt.comp (x,t) hf))))
  change HasFDerivAt (fun w:E × ℝ=>
    Q w.1 + R w.1 • direction (e₁ w.1) (e₂ w.1) (α w)) _ (x,t) at hd
  unfold zld znF
  rw [zEe hd.differentiableAt]
lemma Znh {Q X Y C e₁ e₂:E→ Vec} {R:E→ ℝ}
    {U:Set E} {α:E × ℝ→ ℝ} (hU:IsOpen U)
    (hQ:ContDiffOn ℝ ∞ Q U) (hX:ContDiffOn ℝ ∞ X U)
    (hY:ContDiffOn ℝ ∞ Y U) (hC:ContDiffOn ℝ ∞ C U)
    (hR:ContDiffOn ℝ ∞ R U) (h₁:ContDiffOn ℝ ∞ e₁ U) (h₂:ContDiffOn ℝ ∞ e₂ U)
    (hα:ContDiffOn ℝ ∞ α (U ×ˢ univ))
    (hD: ∀ x∈ U,gramDet (Y x) (C x)≠ 0) (d:E):
    ContDiffOn ℝ ∞ (zld Q X Y C R e₁ e₂ α d) (U ×ˢ univ):=by
  have hX':ContDiffOn ℝ ∞ (fun z:E × ℝ=>X z.1) (U ×ˢ univ):=hX.comp contDiffOn_fst (fun z hz=>hz.1)
  have hY':ContDiffOn ℝ ∞ (fun z:E × ℝ=>Y z.1) (U ×ˢ univ):=hY.comp contDiffOn_fst (fun z hz=>hz.1)
  have hC':ContDiffOn ℝ ∞ (fun z:E × ℝ=>C z.1) (U ×ˢ univ):=hC.comp contDiffOn_fst (fun z hz=>hz.1)
  have hR':ContDiffOn ℝ ∞ (fun z:E × ℝ=>R z.1) (U ×ˢ univ):=hR.comp contDiffOn_fst (fun z hz=>hz.1)
  have h1':ContDiffOn ℝ ∞ (fun z:E × ℝ=>e₁ z.1) (U ×ˢ univ):=h₁.comp contDiffOn_fst (fun z hz=>hz.1)
  have h2':ContDiffOn ℝ ∞ (fun z:E × ℝ=>e₂ z.1) (U ×ˢ univ):=h₂.comp contDiffOn_fst (fun z hz=>hz.1)
  have hV:ContDiffOn ℝ ∞ (fun z:E × ℝ=>
      R z.1 • direction (e₁ z.1) (e₂ z.1) (α z)) (U ×ˢ univ):=
    hR'.smul ((hα.cos.smul h1').add (hα.sin.smul h2'))
  have hW:=((hQ.comp contDiffOn_fst (fun z hz=>hz.1)).add hV).fderiv_of_isOpen
    (hU.prod isOpen_univ) (m:= ∞) (by simp)
  have hβ:=hα.fderiv_of_isOpen (hU.prod isOpen_univ) (m:= ∞) (by simp)
  have hn:ContDiffOn ℝ ∞ (fun z:E × ℝ=>zaQ (Y z.1) (C z.1) (X z.1))
      (U ×ˢ univ):=by
    intro z hz
    exact (zgI
      (hY'.contDiffAt ((hU.prod isOpen_univ).mem_nhds hz))
      (hC'.contDiffAt ((hU.prod isOpen_univ).mem_nhds hz))
      (hX'.contDiffAt ((hU.prod isOpen_univ).mem_nhds hz)) (hD z.1 hz.1)).contDiffWithinAt
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · exact (hX'.sub hn).add hV
  · exact hY'
  · exact hC'
  · exact hW.clm_apply contDiffOn_const
  · exact (hR'.mul (hβ.clm_apply contDiffOn_const)).smul
      (((hα.sin.neg).smul h1').add (hα.cos.smul h2'))
end SR.za2
end
section
open Set
open scoped ContDiff Matrix
namespace SR.za2
open NF VF RM
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma XdZ {Q X Y C e₁ e₂:E→ Vec} {R:E→ ℝ}
    {U K:Set E} (hU:IsOpen U) (hK:IsCompact K) (hKU:K ⊆ U)
    (hQ:ContDiffOn ℝ ∞ Q U) (hX:ContDiffOn ℝ ∞ X U)
    (hY:ContDiffOn ℝ ∞ Y U) (hC:ContDiffOn ℝ ∞ C U)
    (hR:ContDiffOn ℝ ∞ R U) (h₁:ContDiffOn ℝ ∞ e₁ U) (h₂:ContDiffOn ℝ ∞ e₂ U)
    (hD: ∀ x∈ U,gramDet (Y x) (C x)≠ 0)
    (hframe: ∀ x∈ U,e₁ x ⬝ᵥ e₁ x=1∧e₂ x ⬝ᵥ e₂ x=1∧e₁ x ⬝ᵥ e₂ x=0∧
      Y x ⬝ᵥ e₁ x=0∧C x ⬝ᵥ e₁ x=0∧Y x ⬝ᵥ e₂ x=0∧C x ⬝ᵥ e₂ x=0)
    (hRpos: ∀ x∈ U,0 < R x) (d:E):
    ∃ sLo sHi D:ℝ,0 < sLo∧0 < sHi∧0≤ D∧
      ∀ H:ℝ,0≤ H→ ∃ Λ:ℝ,0 < Λ∧
      ∀ α:E × ℝ→ ℝ,ContDiffOn ℝ ∞ α (U ×ˢ univ)→
      ∀ x∈ K,∀ t:ℝ,
      let J:=zld Q X Y C R e₁ e₂ α d (x,t)
      J∈ zcG∧
      sLo≤ zbE J 0∧zbE J 0≤ sHi∧
      |zbE J 1| ≤ D∧
      (Λ < fderiv ℝ α (x,t) (d,0)→ H+2 < |zbE J 2|):=by
  obtain ⟨sLo,sHi,D,hsLo,hsHi,hD0,hbounds⟩:=zSI
    hU hK hKU hQ hX hY hC hR h₁ h₂ hD hframe hRpos d
  refine ⟨sLo,sHi,D,hsLo,hsHi,hD0,?_⟩
  intro H hH
  obtain ⟨Λ,hΛ,hprofile⟩:=hbounds H hH
  refine ⟨Λ,hΛ,?_⟩
  intro α hα x hx t
  have hxU:=hKU hx
  have hαat:DifferentiableAt ℝ α (x,t):=
    (hα.contDiffAt ((hU.prod isOpen_univ).mem_nhds
      (show (x,t)∈ U ×ˢ univ from ⟨hxU,mem_univ t⟩))).differentiableAt (by simp)
  have hαslice:DifferentiableAt ℝ (fun y=>α (y,t)) x:=
    hαat.comp x (differentiableAt_id.prodMk (differentiableAt_const t))
  have heq:=zIN (X:=X) (Y:=Y) (C:=C)
    ((hQ.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp))
    ((hR.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp))
    ((h₁.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp))
    ((h₂.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)) hαat d
  dsimp only
  rw [heq]
  obtain ⟨hreg,hlo,hhi,hd,hlarge⟩:=hprofile (fun y=>α (y,t)) x hx hαslice
    (fderiv ℝ α (x,t) (0,1))
  refine ⟨hreg,hlo,hhi,hd,?_⟩
  intro hderiv
  apply hlarge
  rw [zEe hαat]
  exact hderiv
lemma Zni (Q X Y C e₁ e₂:E→ Vec) (R:E→ ℝ)
    (α:E × ℝ→ ℝ) (d x:E) (t:ℝ)
    (hD:gramDet (Y x) (C x)≠ 0) (hR:R x≠ 0)
    (hf:e₁ x ⬝ᵥ e₁ x=1∧e₂ x ⬝ᵥ e₂ x=1∧e₁ x ⬝ᵥ e₂ x=0∧
      Y x ⬝ᵥ e₁ x=0∧C x ⬝ᵥ e₁ x=0∧Y x ⬝ᵥ e₂ x=0∧C x ⬝ᵥ e₂ x=0):
    zbE (zld Q X Y C R e₁ e₂ α d (x,t)) 3=0↔
      fderiv ℝ α (x,t) (0,1)=0:=by
  exact Zm9 hD hR hf.1 hf.2.1 hf.2.2.1
    hf.2.2.2.1 hf.2.2.2.2.2.1 hf.2.2.2.2.1 hf.2.2.2.2.2.2
end SR.za2
end
section
open Set
open scoped ContDiff Matrix
namespace SR.za2
open NF VF RM
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma Zng {Q X Y C e₁ e₂:E→ Vec} {R:E→ ℝ}
    {α:E × ℝ→ ℝ} {x:E} {t:ℝ}
    (hQ:DifferentiableAt ℝ Q x) (hR:DifferentiableAt ℝ R x)
    (h₁:DifferentiableAt ℝ e₁ x) (h₂:DifferentiableAt ℝ e₂ x)
    (hα:DifferentiableAt ℝ α (x,t))
    (hframe:e₁ x ⬝ᵥ e₁ x=1∧e₂ x ⬝ᵥ e₂ x=1∧e₁ x ⬝ᵥ e₂ x=0∧
      Y x ⬝ᵥ e₁ x=0∧C x ⬝ᵥ e₁ x=0∧Y x ⬝ᵥ e₂ x=0∧C x ⬝ᵥ e₂ x=0)
    (d:E):
    zbE (zld Q X Y C R e₁ e₂ α d (x,t)) 0=
      zi4 X Y C R e₁ e₂ (x,α (x,t))∧
    zbE (zld Q X Y C R e₁ e₂ α d (x,t)) 1=
      zkG Q X Y C R e₁ e₂ d (x,α (x,t)):=by
  rw [zIN hQ hR h₁ h₂ hα d]
  refine ⟨rfl,?_⟩
  exact zSt _ hQ hR h₁ h₂
    (hα.comp x (differentiableAt_id.prodMk (differentiableAt_const t))) hframe
end SR.za2
end
section
open scoped ContDiff Matrix
namespace SR.RM
open SM NF zai
public def zcB (F:RField 4) (p:Base):zae.Tensor:=
  ![zaq F dx dx p,zaq F dx dy p,zaq F dy dy p]
lemma ZBh {F:RField 4} (hF:ContDiff ℝ ∞ F):
    ContDiff ℝ ∞ (zcB F):=by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact zBl (zbK hF dx) (zbK hF dx)
  · exact zBl (zbK hF dx) (zbK hF dy)
  · exact zBl (zbK hF dy) (zbK hF dy)
lemma zYz {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (p v:Base) (i:Fin 3):
    fderiv ℝ (zcB F) p v i=
      zaa v (fun q=>zcB F q i) p:=by
  have he:=congrArg (fun L:Base→L[ℝ] ℝ=>L v)
    (fderiv_apply ((ZBh hF).differentiable (by simp) p) i)
  exact he.symm
lemma zYB {F:RField 4} (hF:ContDiff ℝ ∞ F) (p:Base):
    zgq (zcB F p,fderiv ℝ (zcB F) p) 2=
      (((zaa dy F p ⬝ᵥ zaa dy F p) *
          (zaa dx F p ⬝ᵥ zaa dy (zaa dy F) p) -
        (zaa dx F p ⬝ᵥ zaa dy F p) *
          (zaa dy F p ⬝ᵥ zaa dy (zaa dy F) p)) /
          gramDet (zaa dx F p) (zaa dy F p),
       ((zaa dx F p ⬝ᵥ zaa dx F p) *
          (zaa dy F p ⬝ᵥ zaa dy (zaa dy F) p) -
        (zaa dx F p ⬝ᵥ zaa dy F p) *
          (zaa dx F p ⬝ᵥ zaa dy (zaa dy F) p)) /
          gramDet (zaa dx F p) (zaa dy F p)):=by
  have ha:zaa dy (zaq F dx dy) p - zaa dx (zaq F dy dy) p/2=
      zaa dx F p ⬝ᵥ zaa dy (zaa dy F) p:=by
    simp only [zBe hF,zqK hF p dy dx]
    rw [dotProduct_comm (zaa dy F p) (zaa dx (zaa dy F) p)]
    ring
  have hb:zaa dy (zaq F dy dy) p/2=
      zaa dy F p ⬝ᵥ zaa dy (zaa dy F) p:=by
    rw [zBe hF,dotProduct_comm (zaa dy (zaa dy F) p)]
    ring
  simp only [zgq,Matrix.cons_val_two,zYz hF]
  change ((zaq F dy dy p *
      (zaa dy (zaq F dx dy) p - zaa dx (zaq F dy dy) p/2) -
      zaq F dx dy p * (zaa dy (zaq F dy dy) p/2)) / _,
    (zaq F dx dx p * (zaa dy (zaq F dy dy) p/2) -
      zaq F dx dy p *
      (zaa dy (zaq F dx dy) p - zaa dx (zaq F dy dy) p/2)) / _)=_
  rw [ha,hb]
  rfl
lemma ZjB {F:RField 4} (hF:ContDiff ℝ ∞ F) (p:Base):
    let Gamma:=zgq (zcB F p,fderiv ℝ (zcB F) p) 2
    zaa dy (zaa dy F) p=Gamma.1 • zaa dx F p +
      Gamma.2 • zaa dy F p + zaf F dy dy p:=by
  dsimp only
  rw [zYB hF p]
  unfold zaf zaQ
  abel
lemma ZFy {F:RField 4}
    (hF:ContDiff ℝ ∞ F) (p:Base)
    (hpos:0 < zcp (zcB F) (Prod.fst:Base→ ℝ) p dy dy):
    ∃ μ ν:ℝ,μ < 0∧zaa dy (zaa dy F) p=
      μ • zaa dx F p + ν • zaa dy F p + zaf F dy dy p:=by
  let Gamma:=zgq (zcB F p,fderiv ℝ (zcB F) p) 2
  refine ⟨Gamma.1,Gamma.2,?_,ZjB hF p⟩
  rw [zJR] at hpos
  exact neg_pos.mp hpos
end SR.RM
end
section
open scoped Matrix
namespace SR.VF
open NF RM
lemma ZFA {B n:Vec} (hB:B≠ 0)
    (hn:n ⬝ᵥ n=1) (hanti:normalize B≠ -n):
    ∀ r:ℝ,0 < r→ n≠ -r • B:=by
  intro r hr he
  have hp:=zhu hB
  have hs:Real.sqrt (B ⬝ᵥ B)≠ 0:=(Real.sqrt_pos.mpr hp).ne'
  have hsq:r ^ 2 * (B ⬝ᵥ B)=1:=by
    rw [he] at hn
    simpa only [smul_dotProduct,dotProduct_smul,smul_eq_mul,neg_mul_neg,
      ← mul_assoc,← pow_two,neg_sq] using hn
  have hroot:(r * Real.sqrt (B ⬝ᵥ B)) ^ 2=1:=by
    rw [mul_pow,Real.sq_sqrt hp.le,hsq]
  have hpos:0 < r * Real.sqrt (B ⬝ᵥ B):=mul_pos hr (Real.sqrt_pos.mpr hp)
  have heq:r * Real.sqrt (B ⬝ᵥ B)=1:=by nlinarith
  have hr':r=(Real.sqrt (B ⬝ᵥ B))⁻¹:=by
    apply mul_right_cancel₀ hs
    rw [heq,inv_mul_cancel₀ hs]
  apply hanti
  rw [he,neg_smul,neg_neg,hr']
  rfl
lemma zNP {X Y B C:Vec} {a b:ℝ}
    (hD:gramDet Y C≠ 0) (hC:C=a • X + b • Y + B):
    zaQ Y C B= -a • zaQ Y C X:=by
  have hlin:=zmh Y C
  have he:=congrArg (zaQ Y C) hC
  rw [zBi _ _ hD] at he
  simp only [hlin.map_add,hlin.map_smul,zBh _ _ hD,
    smul_zero,add_zero] at he
  simpa only [neg_smul] using (eq_neg_of_add_eq_zero_right he.symm)
lemma ZMd {X Y B C n:Vec} {a b:ℝ}
    (hD:gramDet X Y≠ 0) (ha:a≠ 0)
    (hXB:X ⬝ᵥ B=0) (hYB:Y ⬝ᵥ B=0)
    (hC:C=a • X + b • Y + B)
    (hXn:X ⬝ᵥ n=0) (hYn:Y ⬝ᵥ n=0)
    (hanti: ∀ r:ℝ,0 < r→ n≠ -r • B):
    ∀ r:ℝ,0 < r→ zaQ Y C B≠ -r • zaQ Y C n:=by
  intro r hr hrel
  have hlin:=zmh Y C
  have himage:zaQ Y C (B + r • n)=0:=by
    rw [hlin.map_add,hlin.map_smul,hrel]
    simp [neg_smul]
  have hz:B + r • n=0:=Zds hD ha hXB hYB hC
    (by simp [dotProduct_add,dotProduct_smul,hXB,hXn])
    (by simp [dotProduct_add,dotProduct_smul,hYB,hYn]) himage
  apply hanti (1 / r) (one_div_pos.mpr hr)
  ext i
  have hi:B i + r * n i=0:=congrFun hz i
  change n i= -(1 / r) * B i
  field_simp [hr.ne']
  linear_combination hi
lemma ZMb {X Y B C n:Vec} {a b:ℝ}
    (hD:gramDet X Y≠ 0) (ha:a < 0)
    (hXB:X ⬝ᵥ B=0) (hYB:Y ⬝ᵥ B=0)
    (hC:C=a • X + b • Y + B)
    (hXn:X ⬝ᵥ n=0) (hYn:Y ⬝ᵥ n=0)
    (hanti: ∀ r:ℝ,0 < r→ n≠ -r • B):
    ∀ r:ℝ,0 < r→ zaQ Y C X≠ -r • zaQ Y C n:=by
  have hD':=(zHG hD ha.ne hXB hYB hC).ne'
  have hsecond:=zNP hD' hC
  intro r hr hx
  have he:zaQ Y C B= -((-a) * r) • zaQ Y C n:=by
    rw [hsecond,hx,smul_smul]
    congr 1
    ring
  exact ZMd hD ha.ne hXB hYB hC hXn hYn hanti
    ((-a) * r) (mul_pos (neg_pos.mpr ha) hr) he
end SR.VF
end
section
open Set
open scoped Matrix ContDiff
namespace SR.VF
open NF RM
public def zmb (X Y C n:Vec) (t:ℝ):Vec:=
  first (zaQ Y C X) (zaQ Y C n) t
public def zuT (X Y C n:Vec) (t:ℝ):Vec:=
  zkh Y C (zmb X Y C n t)
lemma ZL7 {X Y B C n:Vec} {a b t:ℝ}
    (hD:gramDet X Y≠ 0) (ha:a < 0)
    (hXB:X ⬝ᵥ B=0) (hYB:Y ⬝ᵥ B=0)
    (hC:C=a • X + b • Y + B)
    (hXn:X ⬝ᵥ n=0) (hYn:Y ⬝ᵥ n=0) (hn:n ⬝ᵥ n=1)
    (ht:t∈ Icc (0:ℝ) 1) (hB:t < 1→ B≠ 0)
    (hanti:t < 1→ normalize B≠ -n):
    blend (zaQ Y C X) (zaQ Y C n) t≠ 0:=by
  have hn0:n≠ 0:=by
    intro hz
    rw [hz] at hn
    norm_num at hn
  have hpn:=zNO hD ha.ne hXB hYB hC hXn hYn hn0
  have hD':=(zHG hD ha.ne hXB hYB hC).ne'
  apply ZlH hpn ht
  · intro ht0 hpX
    have ht1:t < 1:=by rw [ht0]; norm_num
    have hpb:=zNO hD ha.ne hXB hYB hC hXB hYB (hB ht1)
    apply hpb
    rw [zNP hD' hC,hpX,smul_zero]
  · intro ht1
    exact ZMb hD ha hXB hYB hC hXn hYn
      (ZFA (hB ht1) hn (hanti ht1))
lemma ZL9 {X Y C n:Vec} {t:ℝ}
    (hD:gramDet Y C≠ 0)
    (hn:blend (zaQ Y C X) (zaQ Y C n) t≠ 0):
    zmb X Y C n t ⬝ᵥ zmb X Y C n t=1∧
      zuT X Y C n t ⬝ᵥ zuT X Y C n t=1∧
      zmb X Y C n t ⬝ᵥ zuT X Y C n t=0∧
      Y ⬝ᵥ zmb X Y C n t=0∧C ⬝ᵥ zmb X Y C n t=0∧
      Y ⬝ᵥ zuT X Y C n t=0∧C ⬝ᵥ zuT X Y C n t=0:=by
  have hx:=zgb Y C X hD
  have hn':=zgb Y C n hD
  exact Zzo hD hn hx.1 hn'.1 hx.2 hn'.2
lemma ZL2 (X Y C n:Vec):
    zmb X Y C n 0=normalize (zaQ Y C X):=by
  simp [zmb,first,blend]
lemma XA0 (X Y C n:Vec):
    zmb X Y C n 1=normalize (zaQ Y C n):=by
  simp [zmb,first,blend]
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma ZMa {X Y C n:E→ Vec} {t:E→ ℝ} {U:Set E}
    (hU:IsOpen U) (hX:ContDiffOn ℝ ∞ X U) (hY:ContDiffOn ℝ ∞ Y U)
    (hC:ContDiffOn ℝ ∞ C U) (hn:ContDiffOn ℝ ∞ n U) (ht:ContDiffOn ℝ ∞ t U)
    (hD: ∀ x∈ U,gramDet (Y x) (C x)≠ 0)
    (hblend: ∀ x∈ U,blend (zaQ (Y x) (C x) (X x))
      (zaQ (Y x) (C x) (n x)) (t x)≠ 0):
    ContDiffOn ℝ ∞ (fun x=>zmb (X x) (Y x) (C x) (n x) (t x)) U∧
      ContDiffOn ℝ ∞ (fun x=>zuT (X x) (Y x) (C x) (n x) (t x)) U:=by
  have hfirst (x:E) (hx:x∈ U):
      ContDiffAt ℝ ∞ (fun z=>zmb (X z) (Y z) (C z) (n z) (t z)) x:=by
    have hy:=hY.contDiffAt (hU.mem_nhds hx)
    have hc:=hC.contDiffAt (hU.mem_nhds hx)
    exact zXp
      (zgI hy hc (hX.contDiffAt (hU.mem_nhds hx)) (hD x hx))
      (zgI hy hc (hn.contDiffAt (hU.mem_nhds hx)) (hD x hx))
      (ht.contDiffAt (hU.mem_nhds hx)) (hblend x hx)
  refine ⟨fun x hx=>(hfirst x hx).contDiffWithinAt,?_⟩
  intro x hx
  have hy:=hY.contDiffAt (hU.mem_nhds hx)
  have hc:=hC.contDiffAt (hU.mem_nhds hx)
  have hpx:=zgb (Y x) (C x) (X x) (hD x hx)
  have hpn:=zgb (Y x) (C x) (n x) (hD x hx)
  exact (zy0 hy hc (hfirst x hx) (hD x hx)
    (zAr (hblend x hx))
    (zoU hpx.1 hpn.1 _) (zoU hpx.2 hpn.2 _)).contDiffWithinAt
end SR.VF
end
section
open Set Filter
open scoped ContDiff Matrix Topology
namespace SR.VF
open NF
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
lemma ZaF {Ω:Set E} (hΩ:IsOpen Ω) {B n:E→ Vec}
    (hB:ContDiffOn ℝ ∞ B Ω) (hn:ContDiffOn ℝ ∞ n Ω):
    IsOpen {x | x∈ Ω∧B x≠ 0∧normalize (B x)≠ -n x}:=by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hb:=hB.contDiffAt (hΩ.mem_nhds hx.1)
  have hn':=hn.contDiffAt (hΩ.mem_nhds hx.1)
  have hanti:=((zoa hb hx.2.1).continuousAt.ne_iff_eventually_ne
    hn'.continuousAt.neg).mp hx.2.2
  filter_upwards [hΩ.mem_nhds hx.1,hb.continuousAt.eventually_ne hx.2.1,hanti] with y hy hb' ha'
  exact ⟨hy,hb',ha'⟩
lemma ZwL {K Ω:Set E}
    (hK:IsCompact K) (hΩ:IsOpen Ω) (hKΩ:K ⊆ Ω)
    {X Y C B n:E→ Vec} {μ ν:E→ ℝ}
    (hX:ContDiffOn ℝ ∞ X Ω) (hY:ContDiffOn ℝ ∞ Y Ω)
    (hC:ContDiffOn ℝ ∞ C Ω) (hB:ContDiffOn ℝ ∞ B Ω)
    (hn:ContDiffOn ℝ ∞ n Ω)
    (hgeom: ∀ x∈ Ω,gramDet (X x) (Y x)≠ 0∧μ x < 0∧
      X x ⬝ᵥ B x=0∧Y x ⬝ᵥ B x=0∧
      C x=μ x • X x + ν x • Y x + B x∧
      X x ⬝ᵥ n x=0∧Y x ⬝ᵥ n x=0∧n x ⬝ᵥ n x=1)
    (hboundary: ∀ x∈ K,B x≠ 0∧normalize (B x)≠ -n x):
    ∃ W:Set E,IsOpen W∧K ⊆ W∧W ⊆ Ω∧
      ∃ e₁ e₂:E→ Vec,ContDiffOn ℝ ∞ e₁ Ω∧ContDiffOn ℝ ∞ e₂ Ω∧
        (∀ x∈ Ω,e₁ x ⬝ᵥ e₁ x=1∧e₂ x ⬝ᵥ e₂ x=1∧e₁ x ⬝ᵥ e₂ x=0∧
          Y x ⬝ᵥ e₁ x=0∧C x ⬝ᵥ e₁ x=0∧
          Y x ⬝ᵥ e₂ x=0∧C x ⬝ᵥ e₂ x=0)∧
        (∀ x∈ W,e₁ x=normalize (RM.zaQ (Y x) (C x) (X x))):=by
  let U:Set E:={x | x∈ Ω∧B x≠ 0∧normalize (B x)≠ -n x}
  have hU:IsOpen U:=ZaF hΩ hB hn
  have hKU:K ⊆ U:=fun x hx=>⟨hKΩ hx,hboundary x hx⟩
  obtain ⟨W,hW,hKW,hWU,χ,ψ,hχ,_,_,_,hχr,_,_,hχs,hχone,_⟩:=
    zax.zE3 hK hU hKU
  let t:E→ ℝ:=fun x=>1 - χ x
  have ht:ContDiff ℝ ∞ t:=contDiff_const.sub hχ
  have hDt (x:E) (hx:x∈ Ω):gramDet (Y x) (C x)≠ 0:=by
    obtain ⟨hd,hm,hxb,hyb,hc,_,_,_⟩:=hgeom x hx
    exact (zHG hd hm.ne hxb hyb hc).ne'
  have hblend (x:E) (hx:x∈ Ω):
      blend (RM.zaQ (Y x) (C x) (X x))
        (RM.zaQ (Y x) (C x) (n x)) (t x)≠ 0:=by
    obtain ⟨hd,hm,hxb,hyb,hc,hxn,hyn,hn1⟩:=hgeom x hx
    have htr:t x∈ Icc (0:ℝ) 1:=by
      obtain ⟨hl,hu⟩:=hχr x
      exact ⟨by dsimp [t]; linarith,by dsimp [t]; linarith⟩
    have htu:t x < 1→ x∈ U:=by
      intro hlt
      apply hχs
      apply subset_tsupport χ
      apply Function.mem_support.mpr
      intro hz
      dsimp [t] at hlt
      linarith
    exact ZL7 hd hm hxb hyb hc hxn hyn hn1 htr
      (fun h=>(htu h).2.1) (fun h=>(htu h).2.2)
  obtain ⟨he₁,he₂⟩:=ZMa hΩ hX hY hC hn ht.contDiffOn hDt hblend
  refine ⟨W,hW,hKW,hWU.trans (fun _ hx=>hx.1),
    (fun x=>zmb (X x) (Y x) (C x) (n x) (t x)),
    (fun x=>zuT (X x) (Y x) (C x) (n x) (t x)),
    he₁,he₂,?_,?_⟩
  · exact fun x hx=>ZL9 (hDt x hx) (hblend x hx)
  · intro x hx
    have ht0:t x=0:=by simp [t,hχone x hx]
    simpa only [ht0] using ZL2 (X x) (Y x) (C x) (n x)
end SR.VF
end
section
open Filter Set
open scoped ContDiff Topology
namespace SR.zcm
variable {B:Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {ρ:B × ℝ→ ℝ} {U:Set B}
public def clock (ρ:B × ℝ→ ℝ) (b:B) (t:ℝ):ℝ:= ∫ s in 0..t,ρ (b,s)
lemma ZnM [FiniteDimensional ℝ B] (hU:IsOpen U) (hρ:ContDiffOn ℝ ∞ ρ (U ×ˢ univ)):
    ContDiffOn ℝ ∞ (fun z:B × ℝ=>clock ρ z.1 z.2) (U ×ˢ univ):=by
  apply (hU.prod isOpen_univ).contDiffOn_iff.mpr
  intro z hz
  obtain ⟨G,hG,he⟩:=zfg.zEa hU hρ hz.1
  apply (zbT.zT0 hG).contDiffAt.congr_of_eventuallyEq
  have he':=(continuous_fst.continuousAt:Tendsto Prod.fst (𝓝 z) (𝓝 z.1)).eventually he
  filter_upwards [he'] with w hw
  change (∫ s in 0..w.2,ρ (w.1,s))= ∫ s in 0..w.2,G (w.1,s)
  congr 1
  funext s
  exact (hw s).symm
lemma zn2 (hU:IsOpen U) (hρ:ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    {b:B} (hb:b∈ U) (t:ℝ):HasDerivAt (clock ρ b) (ρ (b,t)) t:=
  ((zeT.zjb hU hρ hb).continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
lemma zpQ (hU:IsOpen U) (hρ:ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hpos: ∀ b∈ U,∀ t,0 < ρ (b,t)) {b:B} (hb:b∈ U):
    StrictMono (clock ρ b):=by
  apply strictMono_of_deriv_pos
  intro t
  rw [(zn2 hU hρ hb t).deriv]
  exact hpos b hb t
lemma zIT (hU:IsOpen U) (hρ:ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    {b:B} (hb:b∈ U):Continuous (clock ρ b):=
  (show Differentiable ℝ (clock ρ b) from
    fun t=>(zn2 hU hρ hb t).differentiableAt).continuous
lemma zCY (hU:IsOpen U) (hρ:ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hper: ∀ b∈ U,Function.Periodic (fun t=>ρ (b,t)) 1)
    (hmass: ∀ b∈ U,(∫ t in 0..1,ρ (b,t))=1)
    {b:B} (hb:b∈ U) (t:ℝ):clock ρ b (t + 1)=clock ρ b t + 1:=by
  rw [clock,(hper b hb).intervalIntegral_add_eq_add 0 t
    (fun x y=>(zeT.zjb hU hρ hb).continuous.intervalIntegrable x y)]
  simp only [zero_add,hmass b hb,clock]
omit [NormedAddCommGroup B] [NormedSpace ℝ B] in
@[simp] lemma zrv (ρ:B × ℝ→ ℝ) (b:B):clock ρ b 0=0:=by simp [clock]
lemma zIU (hU:IsOpen U) (hρ:ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hper: ∀ b∈ U,Function.Periodic (fun t=>ρ (b,t)) 1)
    (hmass: ∀ b∈ U,(∫ t in 0..1,ρ (b,t))=1)
    {b:B} (hb:b∈ U):Function.Surjective (clock ρ b):=by
  exact (zIT hU hρ hb).surjective
    ((hper b hb).tendsto_atTop_intervalIntegral_of_pos (by rw [hmass b hb]; norm_num) zero_lt_one)
    ((hper b hb).tendsto_atBot_intervalIntegral_of_pos (by rw [hmass b hb]; norm_num) zero_lt_one)
end SR.zcm
end
section
open Filter Set
open scoped ContDiff Topology
namespace SR.zcm
variable {B:Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {ρ:B × ℝ→ ℝ} {U:Set B}
public def zb3 (ρ:B × ℝ→ ℝ) (b:B) (θ:ℝ):ℝ:=
  Function.invFun (clock ρ b) θ
omit [FiniteDimensional ℝ B] in
lemma zkx (hU:IsOpen U) (hρ:ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hper: ∀ b∈ U,Function.Periodic (fun t=>ρ (b,t)) 1)
    (hmass: ∀ b∈ U,(∫ t in 0..1,ρ (b,t))=1) {b:B} (hb:b∈ U) (θ:ℝ):
    clock ρ b (zb3 ρ b θ)=θ:=
  Function.rightInverse_invFun (zIU hU hρ hper hmass hb) θ
omit [FiniteDimensional ℝ B] in
lemma zsc (hU:IsOpen U) (hρ:ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hpos: ∀ b∈ U,∀ t,0 < ρ (b,t)) {b:B} (hb:b∈ U) (t:ℝ):
    zb3 ρ b (clock ρ b t)=t:=
  Function.leftInverse_invFun (zpQ hU hρ hpos hb).injective t
omit [FiniteDimensional ℝ B] in
lemma zEE (hU:IsOpen U) (hρ:ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hpos: ∀ b∈ U,∀ t,0 < ρ (b,t))
    (hper: ∀ b∈ U,Function.Periodic (fun t=>ρ (b,t)) 1)
    (hmass: ∀ b∈ U,(∫ t in 0..1,ρ (b,t))=1) {b:B} (hb:b∈ U) (θ:ℝ):
    zb3 ρ b (θ + 1)=zb3 ρ b θ + 1:=by
  apply (zpQ hU hρ hpos hb).injective
  rw [zkx hU hρ hper hmass hb,zCY hU hρ hper hmass hb,
    zkx hU hρ hper hmass hb]
private def zD0 (ρ:B × ℝ→ ℝ) (z:(B × ℝ) × ℝ):ℝ:=
  clock ρ z.1.1 z.2 - z.1.2
private lemma zV9 (hU:IsOpen U) (hρ:ContDiffOn ℝ ∞ ρ (U ×ˢ univ)):
    ContDiffOn ℝ ∞ (zD0 ρ) ((U ×ˢ univ) ×ˢ univ):=by
  exact ((ZnM hU hρ).comp
    (contDiffOn_fst.fst.prodMk contDiffOn_snd) (fun z hz=>⟨hz.1.1,mem_univ _⟩)).sub
    contDiffOn_fst.snd
private lemma Zu6 (hU:IsOpen U) (hρ:ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    {b:B} (hb:b∈ U) (θ t:ℝ):
    fderiv ℝ (zD0 ρ) ((b,θ),t) ∘L ContinuousLinearMap.inr ℝ (B × ℝ) ℝ=
      ContinuousLinearMap.toSpanSingleton ℝ (ρ (b,t)):=by
  have hc:ContDiffAt ℝ ∞ (zD0 ρ) ((b,θ),t):=
    (zV9 hU hρ).contDiffAt
      (((hU.prod isOpen_univ).prod isOpen_univ).mem_nhds ⟨⟨hb,mem_univ θ⟩,mem_univ t⟩)
  have hi:HasFDerivAt (fun s:ℝ=>((b,θ),s))
      (ContinuousLinearMap.inr ℝ (B × ℝ) ℝ) t:=hasFDerivAt_prodMk_right (b,θ) t
  have hcomp:=(hc.differentiableAt (by simp)).hasFDerivAt.comp t hi
  exact hcomp.unique ((zn2 hU hρ hb t).sub_const θ).hasFDerivAt
private lemma Zu8 (hU:IsOpen U)
    (hρ:ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hpos: ∀ b∈ U,∀ t,0 < ρ (b,t)) {b:B} (hb:b∈ U) (θ t:ℝ):
    (fderiv ℝ (zD0 ρ) ((b,θ),t) ∘L ContinuousLinearMap.inr ℝ (B × ℝ) ℝ).IsInvertible:=by
  rw [Zu6 hU hρ hb]
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g:=ContinuousLinearMap.toSpanSingleton ℝ (ρ (b,t))⁻¹)
  · ext
    simp [ContinuousLinearMap.toSpanSingleton_apply,(hpos b hb t).ne']
  · ext
    simp [ContinuousLinearMap.toSpanSingleton_apply,(hpos b hb t).ne']
lemma zLN (hU:IsOpen U) (hρ:ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hpos: ∀ b∈ U,∀ t,0 < ρ (b,t))
    (hper: ∀ b∈ U,Function.Periodic (fun t=>ρ (b,t)) 1)
    (hmass: ∀ b∈ U,(∫ t in 0..1,ρ (b,t))=1):
    ContDiffOn ℝ ∞ (fun z:B × ℝ=>zb3 ρ z.1 z.2) (U ×ˢ univ):=by
  apply (hU.prod isOpen_univ).contDiffOn_iff.mpr
  intro z hz
  let u:(B × ℝ) × ℝ:=(z,zb3 ρ z.1 z.2)
  have hu:u∈ (U ×ˢ univ) ×ˢ univ:=⟨hz,mem_univ _⟩
  have hc:=(zV9 hU hρ).contDiffAt
    (((hU.prod isOpen_univ).prod isOpen_univ).mem_nhds hu)
  have hn:(∞ :ℕ∞ω)≠ 0:=by simp
  have hi:=Zu8 hU hρ hpos hz.1 z.2 (zb3 ρ z.1 z.2)
  have hs:=hc.contDiffAt_implicitFunction hn hi
  have he:=hc.eventually_apply_implicitFunction hn hi
  have hnear: ∀ᶠ w:B × ℝ in 𝓝 z,w.1∈ U:=
    continuous_fst.continuousAt.eventually (hU.mem_nhds hz.1)
  have heq:(fun w:B × ℝ=>zb3 ρ w.1 w.2)=ᶠ[𝓝 z]
      hc.implicitFunction hn hi:=by
    filter_upwards [he,hnear] with w hw hwu
    apply (zpQ hU hρ hpos hwu).injective
    rw [zkx hU hρ hper hmass hwu]
    change clock ρ w.1 (hc.implicitFunction hn hi w) - w.2=
      clock ρ z.1 (zb3 ρ z.1 z.2) - z.2 at hw
    rw [zkx hU hρ hper hmass hz.1,sub_self] at hw
    exact (sub_eq_zero.mp hw).symm
  exact hs.congr_of_eventuallyEq heq
end SR.zcm
end
section
open Set
open scoped ContDiff
namespace SR.zcm
variable {B:Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {ρ:B × ℝ→ ℝ} {F:B × ℝ→ E} {U:Set B}
public def zel (ρ:B × ℝ→ ℝ) (F:B × ℝ→ E) (z:B × ℝ):E:=
  F (z.1,zb3 ρ z.1 z.2)
omit [CompleteSpace E] in
lemma zGq (hU:IsOpen U) (hρ:ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hpos: ∀ b∈ U,∀ t,0 < ρ (b,t))
    (hper: ∀ b∈ U,Function.Periodic (fun t=>ρ (b,t)) 1)
    (hmass: ∀ b∈ U,(∫ t in 0..1,ρ (b,t))=1)
    (hF:ContDiffOn ℝ ∞ F (U ×ˢ univ)):
    ContDiffOn ℝ ∞ (zel ρ F) (U ×ˢ univ):=
  hF.comp (contDiffOn_fst.prodMk (zLN hU hρ hpos hper hmass))
    (fun _ hz=>⟨hz.1,mem_univ _⟩)
omit [FiniteDimensional ℝ B] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] in
lemma zOl (hU:IsOpen U) (hρ:ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hpos: ∀ b∈ U,∀ t,0 < ρ (b,t))
    (hper: ∀ b∈ U,Function.Periodic (fun t=>ρ (b,t)) 1)
    (hmass: ∀ b∈ U,(∫ t in 0..1,ρ (b,t))=1)
    (hFper: ∀ b∈ U,Function.Periodic (fun t=>F (b,t)) 1)
    {b:B} (hb:b∈ U):Function.Periodic (fun t=>zel ρ F (b,t)) 1:=by
  intro t
  simp only [zel,zEE hU hρ hpos hper hmass hb]
  exact hFper b hb _
omit [CompleteSpace E] in
lemma zOk (hU:IsOpen U) (hρ:ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hpos: ∀ b∈ U,∀ t,0 < ρ (b,t))
    (hper: ∀ b∈ U,Function.Periodic (fun t=>ρ (b,t)) 1)
    (hmass: ∀ b∈ U,(∫ t in 0..1,ρ (b,t))=1)
    (hF:ContDiffOn ℝ ∞ F (U ×ˢ univ)) {b:B} (hb:b∈ U):
    (∫ θ in 0..1,zel ρ F (b,θ))= ∫ t in 0..1,ρ (b,t) • F (b,t):=by
  have hri:=zGq hU hρ hpos hper hmass hF
  have hsub:=intervalIntegral.integral_deriv_smul_comp
    (a:=0) (b:=1) (f:=clock ρ b) (f':=fun t=>ρ (b,t))
    (g:=fun θ=>zel ρ F (b,θ))
    (fun t _=>zn2 hU hρ hb t)
    (zeT.zjb hU hρ hb).continuous.continuousOn
    (zeT.zjb hU hri hb).continuous
  have h1:clock ρ b 1=1:=hmass b hb
  simpa only [Function.comp_apply,zel,zsc hU hρ hpos hb,
    zrv,h1] using hsub.symm
end SR.zcm
end
section
open Set
open scoped ContDiff
namespace SR.zcm
variable {B E F:Type}
public def zxp (ρ:B × ℝ→ ℝ) (σ:E→ B):E × ℝ→ ℝ:=
  fun z=>ρ (σ z.1,z.2)
lemma zSA (ρ:B × ℝ→ ℝ) (σ:E→ B) (x:E) (t:ℝ):
    clock (zxp ρ σ) x t=clock ρ (σ x) t:=rfl
lemma XpT (ρ:B × ℝ→ ℝ) (σ:E→ B) (x:E) (t:ℝ):
    zb3 (zxp ρ σ) x t=zb3 ρ (σ x) t:=rfl
lemma XCA (ρ:B × ℝ→ ℝ) (σ:E→ B) (f:B × ℝ→ F)
    (z:E × ℝ):
    zel (zxp ρ σ) (fun w=>f (σ w.1,w.2)) z=
      zel ρ f (σ z.1,z.2):=rfl
variable [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma ZMe {ρ:B × ℝ→ ℝ} {σ:E→ B} {U:Set E} {W:Set B}
    (hρ:ContDiffOn ℝ ∞ ρ (W ×ˢ univ)) (hσ:ContDiffOn ℝ ∞ σ U)
    (hσW:MapsTo σ U W):
    ContDiffOn ℝ ∞ (zxp ρ σ) (U ×ˢ univ):=by
  exact hρ.comp ((hσ.comp contDiffOn_fst (fun z hz=>hz.1)).prodMk contDiffOn_snd)
    (fun z hz=>⟨hσW hz.1,mem_univ _⟩)
end SR.zcm
end
section
open MeasureTheory
open scoped ContDiff
namespace SR.zeH
open zaR zCj
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
public def gramDet (Y C:E):ℝ:=
  inner ℝ Y Y * inner ℝ C C - (inner ℝ Y C) ^ 2
public def zeq (Y C:E):(ℝ × ℝ)→L[ℝ] E:=
  LinearMap.toContinuousLinearMap {
    toFun:=fun a=>
      ((inner ℝ C C * a.1 - inner ℝ Y C * a.2) / gramDet Y C) • Y +
      ((inner ℝ Y Y * a.2 - inner ℝ Y C * a.1) / gramDet Y C) • C
    map_add':=by intros; dsimp; module
    map_smul':=by intros; dsimp; module }
omit [CompleteSpace E] in
lemma zxT (Y C:E) (hD:gramDet Y C≠ 0) (a:ℝ × ℝ):
    inner ℝ Y (zeq Y C a)=a.1∧
      inner ℝ C (zeq Y C a)=a.2:=by
  change inner ℝ Y (_ • Y + _ • C)=a.1∧
    inner ℝ C (_ • Y + _ • C)=a.2
  have hc:inner ℝ C Y=inner ℝ Y C:=(real_inner_comm C Y).symm
  simp only [inner_add_right,real_inner_smul_right,hc]
  constructor
  · calc
      _=a.1 * gramDet Y C / gramDet Y C:=by unfold gramDet; ring
      _=a.1:=mul_div_cancel_right₀ _ hD
  · calc
      _=a.2 * gramDet Y C / gramDet Y C:=by unfold gramDet; ring
      _=a.2:=mul_div_cancel_right₀ _ hD
lemma zRy (Y C:E) {H K:Period→ ℝ}
    (hH:Continuous H) (hK:Continuous K)
    (hmH:average H=0) (hmK:average K=0):
    average (fun t=>zeq Y C (H t,K t))=0:=by
  have hi:=zn3 (hH.prodMk hK)
  have he:=(zeq Y C).integral_comp_comm hi
  have hm:(∫ t,(H t,K t) ∂AddCircle.haarAddCircle)=(0,0):=by
    apply Prod.ext
    · have hx:=(ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm hi
      change (∫ t,H t ∂AddCircle.haarAddCircle)=
        (∫ t,(H t,K t) ∂AddCircle.haarAddCircle).1 at hx
      exact hx.symm.trans hmH
    · have hx:=(ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm hi
      change (∫ t,K t ∂AddCircle.haarAddCircle)=
        (∫ t,(H t,K t) ∂AddCircle.haarAddCircle).2 at hx
      exact hx.symm.trans hmK
  change (∫ t,zeq Y C (H t,K t) ∂AddCircle.haarAddCircle)=0
  rw [he,hm]
  exact (zeq Y C).map_zero
lemma zCB {r:Period→ ℝ} (hr:Continuous r):
    average (fluctuation r)=0:=by
  change zaR.average (fun t=>r t - zaR.average r)=0
  rw [znA hr continuous_const,zaR.average_const,sub_self]
lemma XiA [FiniteDimensional ℝ E]
    {V:Period→ E} (hV:Continuous V) {v:E} (hv:average V=v)
    {r:Period→ ℝ} (hr:Continuous r) (hr0:average r=0)
    (hVs:ContDiff ℝ ∞ (fun t:ℝ=>V (t:Period)))
    (hrs:ContDiff ℝ ∞ (fun t:ℝ=>r (t:Period)))
    {q:ℝ} (hq:0 < q) (hcircle: ∀ t,inner ℝ (V t) (V t)=q):
    ∃ Z W:Period→ E,Continuous Z∧Continuous W∧
      ContDiff ℝ ∞ (fun t:ℝ=>Z (t:Period))∧
      ContDiff ℝ ∞ (fun t:ℝ=>W (t:Period))∧
      average Z=0∧average W=0∧
      (∀ t:ℝ,HasDerivAt (fun s:ℝ=>Z (s:Period)) (W (t:Period)) t)∧
      fluctuation (fun t=>inner ℝ (V t) (W t))=r:=by
  obtain ⟨W,hW,hWs,hW0,hsolve⟩:=
    Zw1 hV hv hr hr0 hVs hrs hq hcircle
  obtain ⟨Z,hZ,hZs,hZ0,hZd⟩:=Zv1 hWs hW0
  exact ⟨Z,W,hZ,hW,hZs,hWs,hZ0,hW0,hZd,hsolve⟩
omit [CompleteSpace E] in
lemma XEr {Y U:ℝ→ E} {H:ℝ→ ℝ}
    {y:ℝ} {C U':E} {H' j:ℝ}
    (hY:HasDerivAt Y C y) (hU:HasDerivAt U U' y)
    (hH:HasDerivAt H H' y)
    (he: ∀ t,inner ℝ (Y t) (U t)=H t)
    (hC:inner ℝ C (U y)=H' - j):
    inner ℝ (Y y) U'=j:=by
  have hd:=hY.inner ℝ hU
  have heq:(fun t=>inner ℝ (Y t) (U t))=H:=funext he
  rw [heq] at hd
  have hu:=hd.unique hH
  linarith
end SR.zeH
end
section
open scoped ContDiff
namespace SR.zeH
variable {A E:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma Zq6 {Y C:A→ E} (hY:ContDiff ℝ ∞ Y) (hC:ContDiff ℝ ∞ C):
    ContDiff ℝ ∞ (fun p=>gramDet (Y p) (C p)):=
  ((hY.inner ℝ hY).mul (hC.inner ℝ hC)).sub ((hY.inner ℝ hC).pow 2)
lemma zT2 {Y C:A→ E} {a:A→ ℝ × ℝ}
    (hY:ContDiff ℝ ∞ Y) (hC:ContDiff ℝ ∞ C) (ha:ContDiff ℝ ∞ a)
    (hD: ∀ p,gramDet (Y p) (C p)≠ 0):
    ContDiff ℝ ∞ (fun p=>zeq (Y p) (C p) (a p)):=by
  have hd:=Zq6 hY hC
  change ContDiff ℝ ∞ (fun p=>
    ((inner ℝ (C p) (C p) * (a p).1 - inner ℝ (Y p) (C p) * (a p).2) /
      gramDet (Y p) (C p)) • Y p +
    ((inner ℝ (Y p) (Y p) * (a p).2 - inner ℝ (Y p) (C p) * (a p).1) /
      gramDet (Y p) (C p)) • C p)
  exact ((((hC.inner ℝ hC).mul ha.fst).sub ((hY.inner ℝ hC).mul ha.snd)).div hd hD).smul hY |>.add
    (((((hY.inner ℝ hY).mul ha.snd).sub ((hY.inner ℝ hC).mul ha.fst)).div hd hD).smul hC)
end SR.zeH
end
section
open MeasureTheory
open scoped ContDiff
namespace SR.zaR
section PeriodicMaps
variable {E F G:Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
public def zuF (B:E→L[ℝ] F→L[ℝ] G):
    C(Period,E)→L[ℝ] C(Period,F)→L[ℝ] C(Period,G):=by
  let b:C(Period,E)→ C(Period,F)→ C(Period,G):=fun f g=>
    ⟨fun t=>B (f t) (g t),(B.continuous.comp f.continuous).clm_apply g.continuous⟩
  let L:C(Period,E)→ₗ[ℝ] C(Period,F)→ₗ[ℝ] C(Period,G):=
    LinearMap.mk₂ ℝ b
      (by intros; ext; simp [b,map_add])
      (by intros; ext; simp [b,map_smul])
      (by intros; ext; simp [b,map_add])
      (by intros; ext; simp [b,map_smul])
  exact L.mkContinuous₂ ‖B‖ (by
    intro f g
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    exact (B.le_opNorm₂ (f t) (g t)).trans (by
      gcongr
      · exact f.norm_coe_le_norm t
      · exact g.norm_coe_le_norm t))
@[simp] theorem Xu2 (B:E→L[ℝ] F→L[ℝ] G)
    (f:C(Period,E)) (g:C(Period,F)) (t:Period):
    zuF B f g t=B (f t) (g t):=rfl
variable [CompleteSpace E]
public def zrl:C(Period,E)→L[ℝ] E:=
  ({ toFun:=fun f=> ∫ t,f t ∂AddCircle.haarAddCircle
     map_add':=fun f g=>integral_add
       (zn3 f.continuous) (zn3 g.continuous)
     map_smul':=fun c f=>integral_smul c f }:C(Period,E)→ₗ[ℝ] E).mkContinuous
    1 (by
      intro f
      have h:=norm_integral_le_of_norm_le_const
        (μ:=AddCircle.haarAddCircle) (f:=fun t=>f t)
        (Filter.Eventually.of_forall f.norm_coe_le_norm)
      simpa using h)
omit [CompleteSpace E] in
@[simp] theorem Zlp (f:C(Period,E)):
    zrl f= ∫ t,f t ∂AddCircle.haarAddCircle:=rfl
public def ztv (V:C(Period,E)):C(Period,E):=
  V - ContinuousMap.const Period (zrl V)
omit [CompleteSpace E] in
lemma zTX:ContDiff ℝ ∞ (ztv:C(Period,E)→ _):=by
  let L:E→L[ℝ] C(Period,E):=ContinuousLinearMap.const ℝ Period
  exact contDiff_id.sub (L.contDiff.comp (zrl (E:=E)).contDiff)
end PeriodicMaps
variable {E P:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
public def zwl (V:C(Period,E)):E→L[ℝ] E:=
  zrl (zuF (InnerProductSpace.rankOne ℝ)
    (ztv V) (ztv V))
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma zDA (V:C(Period,E)) (m:E):
    zwl V m=covariance V (average V) m:=by
  unfold zwl
  rw [Zlp]
  change (∫ t,zuF (InnerProductSpace.rankOne ℝ)
    (ztv V) (ztv V) t ∂AddCircle.haarAddCircle) m=_
  rw [ContinuousLinearMap.integral_apply (zn3
    (zuF (InnerProductSpace.rankOne ℝ)
      (ztv V) (ztv V)).continuous)]
  rfl
omit [CompleteSpace E] in
lemma Zq2:ContDiff ℝ ∞ (zwl:C(Period,E)→ _):=by
  rw [contDiff_clm_apply_iff]
  intro m
  let L:C(Period,E)→L[ℝ] C(Period,ℝ):=
    (innerSL ℝ m).compLeftContinuous ℝ Period
  let B:C(Period,ℝ)→L[ℝ] C(Period,E)→L[ℝ] C(Period,E):=
    zuF (ContinuousLinearMap.lsmul ℝ ℝ)
  have hB:=B.isBoundedBilinearMap.contDiff.comp
    ((L.contDiff.comp zTX).prodMk zTX)
  have hh:=zrl.contDiff.comp hB
  convert hh using 1
  ext V
  rw [zDA]
  change (∫ t,inner ℝ (V t - average V) m • (V t - average V)
    ∂AddCircle.haarAddCircle)=
    ∫ t,inner ℝ m (V t - average V) • (V t - average V) ∂AddCircle.haarAddCircle
  congr 1
  funext t
  rw [real_inner_comm]
public def meanCLM (V:C(Period,E)) (q:ℝ):E→L[ℝ] E:=
  ContinuousLinearMap.id ℝ E - q⁻¹ • zwl V
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma zZ3 (V:C(Period,E)) (q:ℝ) (m:E):
    meanCLM V q m=m - q⁻¹ • covariance V (average V) m:=by
  simp only [meanCLM,sub_apply,ContinuousLinearMap.id_apply,
    smul_apply,zDA]
lemma zAg {V:C(Period,E)} {q:ℝ} (hq:0 < q)
    (hcircle: ∀ t,inner ℝ (V t) (V t)=q):(meanCLM V q).IsInvertible:=by
  have hinj:Function.Injective (meanCLM V q):=by
    intro m n he
    apply sub_eq_zero.mp
    apply zZ5 V.continuous rfl hq hcircle
    change (m - n) - q⁻¹ • covariance V (average V) (m - n)=0
    rw [← zZ3,map_sub,he,sub_self]
  have hsurj:Function.Surjective (meanCLM V q):=
    LinearMap.surjective_of_injective (f:=(meanCLM V q).toLinearMap) hinj
  refine ⟨(LinearEquiv.ofBijective (meanCLM V q).toLinearMap ⟨hinj,hsurj⟩).toContinuousLinearEquiv,?_⟩
  rfl
public def zvs (V:C(Period,E)) (r:C(Period,ℝ)):E:=
  zrl (zuF (ContinuousLinearMap.lsmul ℝ ℝ) r V)
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
@[simp] theorem ZXg (V:C(Period,E)) (r:C(Period,ℝ)):
    zvs V r=average (fun t=>r t • V t):=rfl
public def ziJ (V:C(Period,E)) (r:C(Period,ℝ)) (q:ℝ):E:=
  (meanCLM V q).inverse (zvs V r)
lemma zJ6 {V:C(Period,E)} (r:C(Period,ℝ))
    {q:ℝ} (hq:0 < q) (hcircle: ∀ t,inner ℝ (V t) (V t)=q):
    ziJ V r q - q⁻¹ • covariance V (average V) (ziJ V r q)=
      average (fun t=>r t • V t):=by
  rw [← zZ3]
  exact (zAg hq hcircle).self_apply_inverse _
lemma Zq4 {V:P→ C(Period,E)} {r:P→ C(Period,ℝ)}
    {q:P→ ℝ} (hV:ContDiff ℝ ∞ V) (hr:ContDiff ℝ ∞ r)
    (hq:ContDiff ℝ ∞ q) (hqpos: ∀ x,0 < q x)
    (hcircle: ∀ x t,inner ℝ (V x t) (V x t)=q x):
    ContDiff ℝ ∞ (fun x=>ziJ (V x) (r x) (q x)):=by
  have hM:ContDiff ℝ ∞ (fun x=>meanCLM (V x) (q x)):=
    contDiff_const.sub ((hq.inv (fun x=>(hqpos x).ne')).smul
      (Zq2.comp hV))
  have hMinv:ContDiff ℝ ∞ (fun x=>(meanCLM (V x) (q x)).inverse):=by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact (zAg (hqpos x) (hcircle x)).contDiffAt_map_inverse.comp x hM.contDiffAt
  have hsource:ContDiff ℝ ∞ (fun x=>zvs (V x) (r x)):=
    by
      let B:C(Period,ℝ)→L[ℝ] C(Period,E)→L[ℝ] C(Period,E):=
        zuF (ContinuousLinearMap.lsmul ℝ ℝ)
      exact zrl.contDiff.comp (B.isBoundedBilinearMap.contDiff.comp (hr.prodMk hV))
  exact hMinv.clm_apply hsource
public def zhS (V:P→ C(Period,E)) (r:P→ C(Period,ℝ))
    (q:P→ ℝ) (x:P):Period→ E:=
  znN (V x) (average (V x)) (q x) (r x)
    (ziJ (V x) (r x) (q x))
omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
lemma ZbA {V:P→ C(Period,E)} {r:P→ C(Period,ℝ)}
    {q:P→ ℝ} (hqpos: ∀ x,0 < q x)
    (hcircle: ∀ x t,inner ℝ (V x t) (V x t)=q x) (x:P):
    average (zhS V r q x)=0:=
  zCA (V x).continuous rfl (r x).continuous (q x)
    (ziJ (V x) (r x) (q x))
    (zJ6 (r x) (hqpos x) (hcircle x))
omit [CompleteSpace E] [FiniteDimensional ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P] in
lemma ZHO {V:P→ C(Period,E)} {r:P→ C(Period,ℝ)}
    {q:P→ ℝ} (hr0: ∀ x,average (r x)=0) (hqpos: ∀ x,0 < q x)
    (hcircle: ∀ x t,inner ℝ (V x t) (V x t)=q x) (x:P):
    fluctuation (fun t=>inner ℝ (V x t) (zhS V r q x t))=r x:=
  zDx (V x) (average (V x)) (r x).continuous (hr0 x)
    (hqpos x).ne' (hcircle x) _
lemma XeM {V:P→ C(Period,E)} {r:P→ C(Period,ℝ)}
    {q:P→ ℝ} (hV:ContDiff ℝ ∞ V) (hr:ContDiff ℝ ∞ r)
    (hq:ContDiff ℝ ∞ q) (hqpos: ∀ x,0 < q x)
    (hcircle: ∀ x t,inner ℝ (V x t) (V x t)=q x)
    (hVlift:ContDiff ℝ ∞ (fun p:P × ℝ=>V p.1 (p.2:Period)))
    (hrlift:ContDiff ℝ ∞ (fun p:P × ℝ=>r p.1 (p.2:Period))):
    ContDiff ℝ ∞ (fun p:P × ℝ=>zhS V r q p.1 (p.2:Period)):=by
  have hm:ContDiff ℝ ∞ (fun p:P × ℝ=>
      ziJ (V p.1) (r p.1) (q p.1)):=
    (Zq4 hV hr hq hqpos hcircle).comp contDiff_fst
  have hv:ContDiff ℝ ∞ (fun p:P × ℝ=>average (V p.1)):=
    (zrl.contDiff.comp hV).comp contDiff_fst
  have hi:ContDiff ℝ ∞ (fun p:P × ℝ=>(q p.1)⁻¹):=
    (hq.comp contDiff_fst).inv (fun p=>(hqpos p.1).ne')
  have hs:ContDiff ℝ ∞ (fun p:P × ℝ=>
      zii (V p.1) (average (V p.1)) (q p.1) (r p.1)
        (ziJ (V p.1) (r p.1) (q p.1)) (p.2:Period)):=by
    simpa only [zii,div_eq_mul_inv] using
      hrlift.add (((hVlift.sub hv).inner ℝ hm).mul hi)
  exact hi.smul ((hs.smul hVlift).sub hm)
end SR.zaR
end
section
open scoped ContDiff
universe u
namespace SR.zaR
variable {P E:Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
lemma zDj {V:P→ C(Period,E)}
    (hV:ContDiff ℝ ∞ (fun p:P × ℝ=>V p.1 (p.2:Period))):
    ContDiff ℝ ∞ (fun p=>average (V p)):=by
  have hi:=zfg.zoL hV 0 1
  simpa only [zbT.zfJ,average] using hi
lemma Zq3 {V:P→ C(Period,E)}
    (hV:ContDiff ℝ ∞ (fun p:P × ℝ=>V p.1 (p.2:Period))):
    ContDiff ℝ ∞ (fun p=>zwl (V p)):=by
  have hc:=hV.sub ((zDj hV).comp contDiff_fst)
  rw [contDiff_clm_apply_iff]
  intro m
  simp_rw [zDA]
  have hi:=zfg.zoL
    ((hc.inner ℝ (contDiff_const (c:=m))).smul hc) 0 1
  convert hi using 1
  funext p
  exact (zbT.zfJ
    (fun t=>inner ℝ (V p t - average (V p)) m • (V p t - average (V p)))).symm
omit [FiniteDimensional ℝ E] in
lemma Zq9 {V:P→ C(Period,E)} {r:P→ C(Period,ℝ)}
    (hV:ContDiff ℝ ∞ (fun p:P × ℝ=>V p.1 (p.2:Period)))
    (hr:ContDiff ℝ ∞ (fun p:P × ℝ=>r p.1 (p.2:Period))):
    ContDiff ℝ ∞ (fun p=>zvs (V p) (r p)):=by
  have hi:=zfg.zoL (hr.smul hV) 0 1
  convert hi using 1
  funext p
  exact (zbT.zfJ (fun t=>r p t • V p t)).symm
lemma Zq5 {V:P→ C(Period,E)}
    {r:P→ C(Period,ℝ)} {q:P→ ℝ}
    (hV:ContDiff ℝ ∞ (fun p:P × ℝ=>V p.1 (p.2:Period)))
    (hr:ContDiff ℝ ∞ (fun p:P × ℝ=>r p.1 (p.2:Period)))
    (hq:ContDiff ℝ ∞ q) (hqpos: ∀ p,0 < q p)
    (hcircle: ∀ p t,inner ℝ (V p t) (V p t)=q p):
    ContDiff ℝ ∞ (fun p=>ziJ (V p) (r p) (q p)):=by
  have hM:ContDiff ℝ ∞ (fun p=>meanCLM (V p) (q p)):=
    contDiff_const.sub ((hq.inv (fun p=>(hqpos p).ne')).smul
      (Zq3 hV))
  have hi:ContDiff ℝ ∞ (fun p=>(meanCLM (V p) (q p)).inverse):=by
    rw [contDiff_iff_contDiffAt]
    intro p
    exact (zAg (hqpos p) (hcircle p)).contDiffAt_map_inverse.comp p hM.contDiffAt
  exact hi.clm_apply (Zq9 hV hr)
lemma zDk {V:P→ C(Period,E)}
    {r:P→ C(Period,ℝ)} {q:P→ ℝ}
    (hV:ContDiff ℝ ∞ (fun p:P × ℝ=>V p.1 (p.2:Period)))
    (hr:ContDiff ℝ ∞ (fun p:P × ℝ=>r p.1 (p.2:Period)))
    (hq:ContDiff ℝ ∞ q) (hqpos: ∀ p,0 < q p)
    (hcircle: ∀ p t,inner ℝ (V p t) (V p t)=q p):
    ContDiff ℝ ∞ (fun p:P × ℝ=>zhS V r q p.1 (p.2:Period)):=by
  have hm:ContDiff ℝ ∞ (fun p:P × ℝ=>
      ziJ (V p.1) (r p.1) (q p.1)):=
    (Zq5 hV hr hq hqpos hcircle).comp contDiff_fst
  have hv:ContDiff ℝ ∞ (fun p:P × ℝ=>average (V p.1)):=
    (zDj hV).comp contDiff_fst
  have hi:ContDiff ℝ ∞ (fun p:P × ℝ=>(q p.1)⁻¹):=
    (hq.comp contDiff_fst).inv (fun p=>(hqpos p.1).ne')
  have hs:ContDiff ℝ ∞ (fun p:P × ℝ=>
      zii (V p.1) (average (V p.1)) (q p.1) (r p.1)
        (ziJ (V p.1) (r p.1) (q p.1)) (p.2:Period)):=by
    simpa only [zii,div_eq_mul_inv] using
      hr.add (((hV.sub hv).inner ℝ hm).mul hi)
  exact hi.smul ((hs.smul hV).sub hm)
end SR.zaR
end
section
open MeasureTheory
namespace SR.zaR
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
lemma zCD (P:Submodule ℝ E) {f:Period→ E}
    (hf:Continuous f) (hm: ∀ t,f t∈ P):average f∈ P:=
  P.convex.integral_mem P.closed_of_finiteDimensional
    (Filter.Eventually.of_forall hm) (zn3 hf)
lemma ZsF (P:Submodule ℝ E) {V:Period→ E}
    (hV:Continuous V) (hmem: ∀ t,V t∈ P) {v:E} (hv:v∈ P) (m:E):
    covariance V v m∈ P:=by
  apply zCD P
  · exact ((hV.sub continuous_const).inner continuous_const).smul (hV.sub continuous_const)
  · intro t
    exact P.smul_mem _ (P.sub_mem (hmem t) hv)
lemma zUR (P:Submodule ℝ E)
    (V:C(Period,E)) (r:C(Period,ℝ)) (hmem: ∀ t,V t∈ P)
    {q:ℝ} (hq:0 < q) (hcircle: ∀ t,inner ℝ (V t) (V t)=q):
    ziJ V r q∈ P:=by
  have hv:=zCD P V.continuous hmem
  have hc:=ZsF P V.continuous hmem hv (ziJ V r q)
  have hr:average (fun t=>r t • V t)∈ P:=
    zCD P (r.continuous.smul V.continuous)
      (fun t=>P.smul_mem _ (hmem t))
  have he:=zJ6 r hq hcircle
  rw [sub_eq_iff_eq_add] at he
  rw [he]
  exact P.add_mem hr (P.smul_mem _ hc)
lemma ZbB {A:Type*} (P:A→ Submodule ℝ E)
    (V:A→ C(Period,E)) (r:A→ C(Period,ℝ)) (q:A→ ℝ)
    (hmem: ∀ p t,V p t∈ P p) (hq: ∀ p,0 < q p)
    (hcircle: ∀ p t,inner ℝ (V p t) (V p t)=q p) (p:A) (t:Period):
    zhS V r q p t∈ P p:=by
  apply (P p).smul_mem
  apply (P p).sub_mem
  · exact (P p).smul_mem _ (hmem p t)
  · exact zUR (P p) (V p) (r p) (hmem p) (hq p) (hcircle p)
end SR.zaR
namespace SR.zbT
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
lemma zLJ (P:Submodule ℝ E) {f:ℝ→ E}
    (hf:Continuous f) (hm: ∀ t,f t∈ P) (a b:ℝ):
    (∫ t in a..b,f t)∈ P:=by
  let g:ℝ→ P:=fun t=>⟨f t,hm t⟩
  have hg:Continuous g:=hf.subtype_mk _
  change (∫ t in a..b,P.subtypeL (g t))∈ P
  rw [P.subtypeL.intervalIntegral_comp_comm (hg.intervalIntegrable a b)]
  exact (∫ t in a..b,g t).property
lemma zFW (P:Submodule ℝ E) {f:ℝ→ E}
    (hf:Continuous f) (hm: ∀ t,f t∈ P) (x:ℝ):primitive f x∈ P:=by
  apply P.sub_mem (zLJ P hf hm 0 x)
  exact zLJ P (zxs hf)
    (fun t=>zLJ P hf hm 0 t) 0 1
end SR.zbT
end
section
open MeasureTheory
open scoped ContDiff
universe u
namespace SR.zaR
open zbT
variable {P E:Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
public def zsb (V:P→ C(Period,E)) (r:P→ C(Period,ℝ))
    (q:P→ ℝ) (p:P) (t:ℝ):E:=
  primitive (fun s:ℝ=>zhS V r q p (s:Period)) t
lemma XeK {V:P→ C(Period,E)}
    {r:P→ C(Period,ℝ)} {q:P→ ℝ}
    (hV:ContDiff ℝ ∞ (fun p:P × ℝ=>V p.1 (p.2:Period)))
    (hr:ContDiff ℝ ∞ (fun p:P × ℝ=>r p.1 (p.2:Period)))
    (hq:ContDiff ℝ ∞ q) (hqpos: ∀ p,0 < q p)
    (hcircle: ∀ p t,inner ℝ (V p t) (V p t)=q p):
    ContDiff ℝ ∞ (fun p:P × ℝ=>zsb V r q p.1 p.2):=
  zDl (zDk hV hr hq hqpos hcircle)
lemma XpO {V:P→ C(Period,E)}
    {r:P→ C(Period,ℝ)} {q:P→ ℝ}
    (hV:ContDiff ℝ ∞ (fun p:P × ℝ=>V p.1 (p.2:Period)))
    (hr:ContDiff ℝ ∞ (fun p:P × ℝ=>r p.1 (p.2:Period)))
    (hq:ContDiff ℝ ∞ q) (hqpos: ∀ p,0 < q p)
    (hcircle: ∀ p t,inner ℝ (V p t) (V p t)=q p) (p:P):
    Function.Periodic (zsb V r q p) 1∧
      (∫ t in 0..1,zsb V r q p t)=0∧
      ∀ t:ℝ,HasDerivAt (zsb V r q p)
        (zhS V r q p (t:Period)) t:=by
  have hs:=(zDk hV hr hq hqpos hcircle).comp
    (contDiff_const.prodMk contDiff_id:ContDiff ℝ ∞ (fun t:ℝ=>(p,t)))
  have hp:Function.Periodic (fun t:ℝ=>zhS V r q p (t:Period)) 1:=by
    intro t
    change zhS V r q p ((t + 1:ℝ):Period)=_
    rw [AddCircle.coe_add_period]
  have hm:(∫ t in 0..1,zhS V r q p (t:Period))=0:=by
    rw [zfJ]
    exact ZbA hqpos hcircle p
  exact ⟨zFX hs.continuous hp hm,zuS hs.continuous,
    zFV hs.continuous⟩
omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [FiniteDimensional ℝ E] in
lemma zM0 {V:P→ C(Period,E)}
    {r:P→ C(Period,ℝ)} {q:P→ ℝ} {p:P}
    (hr: ∀ t,r p t=0) (t:Period):zhS V r q p t=0:=by
  have hz:r p=0:=by ext s; exact hr s
  have hm:ziJ (V p) (r p) (q p)=0:=by
    rw [ziJ]
    have hw:zvs (V p) (r p)=0:=by
      rw [ZXg]
      simp only [hr,zero_smul]
      exact average_const 0
    rw [hw,map_zero]
  simp only [zhS,znN,zii,hm,hr,
    inner_zero_right,zero_div,add_zero,zero_smul,sub_zero,smul_zero]
omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [FiniteDimensional ℝ E] in
lemma XpP {V:P→ C(Period,E)}
    {r:P→ C(Period,ℝ)} {q:P→ ℝ} {p:P}
    (hr: ∀ t,r p t=0) (t:ℝ):zsb V r q p t=0:=by
  unfold zsb
  simp only [zM0 hr]
  exact zF0 t
lemma XpN {V:P→ C(Period,E)}
    {r:P→ C(Period,ℝ)} {q:P→ ℝ} (S:P→ Submodule ℝ E)
    (hV:ContDiff ℝ ∞ (fun p:P × ℝ=>V p.1 (p.2:Period)))
    (hr:ContDiff ℝ ∞ (fun p:P × ℝ=>r p.1 (p.2:Period)))
    (hq:ContDiff ℝ ∞ q) (hqpos: ∀ p,0 < q p)
    (hcircle: ∀ p t,inner ℝ (V p t) (V p t)=q p)
    (hmem: ∀ p t,V p t∈ S p) (p:P) (t:ℝ):
    zsb V r q p t∈ S p:=by
  have hs:=(zDk hV hr hq hqpos hcircle).comp
    (contDiff_const.prodMk contDiff_id:ContDiff ℝ ∞ (fun t:ℝ=>(p,t)))
  exact zFW (S p) hs.continuous
    (fun s=>ZbB S V r q hmem hqpos hcircle p (s:Period)) t
end SR.zaR
end
section
open scoped ContDiff Topology
namespace SR.zha
open zaR
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma Zus (F:A→ C(Period,E))
    (hF:ContDiff ℝ ∞ (fun z:A × ℝ=>F z.1 (z.2:Period)))
    {p:A} (hp:F p=0):zrS F hF p=0:=by
  ext t
  refine Quotient.inductionOn' t ?_
  intro x
  have hd:=zzq F hF p x
  have he:(fun s:ℝ=>F p (s:Period))=fun _=>(0:E):=by
    funext s
    rw [hp]
    rfl
  rw [he] at hd
  exact hd.unique (hasDerivAt_const x 0)
lemma ZRl (F:A→ C(Period,E))
    (hF:ContDiff ℝ ∞ (fun z:A × ℝ=>F z.1 (z.2:Period)))
    {O:Set A} (hO:IsOpen O) (hz: ∀ p∈ O,F p=0) (v:A)
    {p:A} (hp:p∈ O):zBC F hF v p=0:=by
  ext t
  refine Quotient.inductionOn' t ?_
  intro x
  change ziT (fun z:A × ℝ=>F z.1 (z.2:Period)) v (p,x)=0
  rw [← ziL hF]
  change fderiv ℝ (fun q=>F q (x:Period)) p v=0
  have he:(fun q=>F q (x:Period))=ᶠ[𝓝 p] fun _=>(0:E):=by
    filter_upwards [hO.mem_nhds hp] with q hq
    rw [hz q hq]
    rfl
  rw [he.fderiv_eq,fderiv_const_apply,zero_apply]
variable [FiniteDimensional ℝ A] [CompleteSpace E]
lemma zNG (F:A→ C(Period,E))
    (hF:ContDiff ℝ ∞ (fun z:A × ℝ=>F z.1 (z.2:Period)))
    (hm: ∀ p,(∫ t,F p t ∂AddCircle.haarAddCircle)=0)
    {p:A} (hp:F p=0):zpe F hF hm p=0:=by
  ext t
  refine Quotient.inductionOn' t ?_
  intro x
  rw [ZLt]
  have he:(fun s:ℝ=>F p (s:Period))=fun _=>(0:E):=by
    funext s
    rw [hp]
    rfl
  rw [he]
  exact zbT.zF0 x
end SR.zha
end
section
open scoped ContDiff
universe u
namespace SR.zeH
open zaR zha
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
public def zUP (V:A→ C(Period,E)) (r:A→ C(Period,ℝ)) (q:A→ ℝ):
    A→ C(Period,E):=fun p=>
  ⟨zhS V r q p,by
    unfold zhS znN zii
    exact continuous_const.smul ((((r p).continuous.add
      ((((V p).continuous.sub continuous_const).inner continuous_const).div_const _)).smul
        (V p).continuous).sub continuous_const)⟩
lemma ZSd (S:A→ Submodule ℝ E) (Y C X₀:A→ E)
    (hY:ContDiff ℝ ∞ Y) (hC:ContDiff ℝ ∞ C) (hX₀:ContDiff ℝ ∞ X₀)
    (hdet: ∀ p,gramDet (Y p) (C p)≠ 0)
    (hPY: ∀ p w,w∈ S p→ inner ℝ (Y p) w=0)
    (hPC: ∀ p w,w∈ S p→ inner ℝ (C p) w=0)
    (hPX: ∀ p w,w∈ S p→ inner ℝ (X₀ p) w=0)
    (V:A→ C(Period,E)) (hVmem: ∀ p t,V p t∈ S p)
    (hV:ContDiff ℝ ∞ (fun z:A × ℝ=>V z.1 (z.2:Period)))
    (q:A→ ℝ) (hq:ContDiff ℝ ∞ q) (hqpos: ∀ p,0 < q p)
    (hcircle: ∀ p t,inner ℝ (V p t) (V p t)=q p)
    (h K e:A→ C(Period,ℝ))
    (hhs:ContDiff ℝ ∞ (fun z:A × ℝ=>h z.1 (z.2:Period)))
    (hKs:ContDiff ℝ ∞ (fun z:A × ℝ=>K z.1 (z.2:Period)))
    (hes:ContDiff ℝ ∞ (fun z:A × ℝ=>e z.1 (z.2:Period)))
    (hmh: ∀ p,average (h p)=0) (hmK: ∀ p,average (K p)=0)
    (hme: ∀ p,average (e p)=0):
    ∃ U D:A→ C(Period,E),
      ContDiff ℝ ∞ (fun z:A × ℝ=>U z.1 (z.2:Period))∧
      ContDiff ℝ ∞ (fun z:A × ℝ=>D z.1 (z.2:Period))∧
      (∀ p,average (U p)=0)∧
      (∀ (p:A) (t:ℝ),HasDerivAt (fun s:ℝ=>U p (s:Period)) (D p (t:Period)) t)∧
      (∀ p t,inner ℝ (C p) (U p t)=K p t∧inner ℝ (Y p) (D p t)=h p t)∧
      (∀ p,fluctuation (fun t=>inner ℝ (X₀ p + V p t) (D p t))=e p)∧
      (∀ p (t:ℝ),inner ℝ (Y p) (U p (t:Period))=
        zbT.primitive (fun s:ℝ=>h p (s:Period)) t)∧
      (∀ p,h p=0→ K p=0→ e p=0→ U p=0):=by
  let H:A→ C(Period,ℝ):=zpe h hhs hmh
  let K':A→ C(Period,ℝ):=zrS K hKs
  have hHs:ContDiff ℝ ∞ (fun z:A × ℝ=>H z.1 (z.2:Period)):=
    zxo h hhs hmh
  have hK's:ContDiff ℝ ∞ (fun z:A × ℝ=>K' z.1 (z.2:Period)):=
    zVF K hKs
  let T:A→ C(Period,E):=fun p=>
    ⟨fun t=>zeq (Y p) (C p) (H p t,K p t),
      (zeq (Y p) (C p)).continuous.comp ((H p).continuous.prodMk (K p).continuous)⟩
  let T':A→ C(Period,E):=fun p=>
    ⟨fun t=>zeq (Y p) (C p) (h p t,K' p t),
      (zeq (Y p) (C p)).continuous.comp ((h p).continuous.prodMk (K' p).continuous)⟩
  have hTs:ContDiff ℝ ∞ (fun z:A × ℝ=>T z.1 (z.2:Period)):=
    zT2 (hY.comp contDiff_fst) (hC.comp contDiff_fst)
      (hHs.prodMk hKs) (fun z=>hdet z.1)
  have hT's:ContDiff ℝ ∞ (fun z:A × ℝ=>T' z.1 (z.2:Period)):=
    zT2 (hY.comp contDiff_fst) (hC.comp contDiff_fst)
      (hhs.prodMk hK's) (fun z=>hdet z.1)
  have hTd (p:A) (t:ℝ):HasDerivAt (fun s:ℝ=>T p (s:Period)) (T' p (t:Period)) t:=
    (zeq (Y p) (C p)).hasFDerivAt.comp_hasDerivAt t
      ((zNF h hhs hmh p t).prodMk (zzq K hKs p t))
  let X:A→ C(Period,E):=fun p=>ContinuousMap.const Period (X₀ p) + V p
  have hXs:ContDiff ℝ ∞ (fun z:A × ℝ=>X z.1 (z.2:Period)):=
    (hX₀.comp contDiff_fst).add hV
  let a:A→ C(Period,ℝ):=fun p=>
    ⟨fun t=>inner ℝ (X p t) (T' p t),(X p).continuous.inner (T' p).continuous⟩
  have has:ContDiff ℝ ∞ (fun z:A × ℝ=>a z.1 (z.2:Period)):=hXs.inner ℝ hT's
  let r:A→ C(Period,ℝ):=fun p=>e p - (a p - ContinuousMap.const Period (average (a p)))
  have hrs:ContDiff ℝ ∞ (fun z:A × ℝ=>r z.1 (z.2:Period)):=
    hes.sub (has.sub ((zDj has).comp contDiff_fst))
  have hr0 (p:A):average (r p)=0:=by
    change average (fun t=>e p t - fluctuation (a p) t)=0
    rw [znA (f:=e p) (g:=fluctuation (a p)) (e p).continuous
      ((a p).continuous.sub continuous_const),hme p,zCB (a p).continuous,sub_self]
  let W:A→ C(Period,E):=zUP V r q
  have hWs:ContDiff ℝ ∞ (fun z:A × ℝ=>W z.1 (z.2:Period)):=
    zDk hV hrs hq hqpos hcircle
  have hW0 (p:A):average (W p)=0:=ZbA hqpos hcircle p
  let Z:A→ C(Period,E):=zpe W hWs hW0
  have hZs:ContDiff ℝ ∞ (fun z:A × ℝ=>Z z.1 (z.2:Period)):=
    zxo W hWs hW0
  have hWmem (p:A) (t:Period):W p t∈ S p:=
    ZbB S V r q hVmem hqpos hcircle p t
  have hZmem (p:A) (t:Period):Z p t∈ S p:=by
    refine Quotient.inductionOn' t ?_
    intro x
    exact zbT.zFW (S p)
      ((W p).continuous.comp (AddCircle.continuous_mk' 1)) (fun s=>hWmem p (s:Period)) x
  let U:A→ C(Period,E):=fun p=>T p + Z p
  let D:A→ C(Period,E):=fun p=>T' p + W p
  have hU0 (p:A):average (U p)=0:=by
    change average (fun t=>T p t + Z p t)=0
    rw [zlM (f:=T p) (g:=Z p) (T p).continuous (Z p).continuous]
    have ht0:=zRy (Y p) (C p) (H p).continuous (K p).continuous
      (zFQ h hhs hmh p) (hmK p)
    change average (T p)=0 at ht0
    rw [ht0,zero_add]
    exact zFQ W hWs hW0 p
  refine ⟨U,D,hTs.add hZs,hT's.add hWs,hU0,?_,?_,?_,?_,?_⟩
  · intro p t
    exact (hTd p t).add (zNF W hWs hW0 p t)
  · intro p t
    have hy:=hPY p (W p t) (hWmem p t)
    have hc:=hPC p (Z p t) (hZmem p t)
    change inner ℝ (C p) (T p t + Z p t)=_∧inner ℝ (Y p) (T' p t + W p t)=_
    rw [inner_add_right,hc,add_zero,inner_add_right,hy,add_zero]
    exact ⟨(zxT (Y p) (C p) (hdet p) _).2,
      (zxT (Y p) (C p) (hdet p) _).1⟩
  · intro p
    have hs:=ZHO hr0 hqpos hcircle p
    have heq:(fun t=>inner ℝ (X₀ p + V p t) (D p t))=
        (fun t=>a p t + inner ℝ (V p t) (W p t)):=by
      funext t
      change inner ℝ (X₀ p + V p t) (T' p t + W p t)=
        inner ℝ (X₀ p + V p t) (T' p t) + inner ℝ (V p t) (W p t)
      simp only [inner_add_right,inner_add_left,hPX p _ (hWmem p t),zero_add]
    rw [heq]
    change (fun t=>a p t + inner ℝ (V p t) (W p t) -
      average (fun s=>a p s + inner ℝ (V p s) (W p s)))=e p
    rw [zlM (a p).continuous ((V p).continuous.inner (W p).continuous)]
    funext t
    have ht:=congrFun hs t
    change inner ℝ (V p t) (W p t) - average (fun s=>inner ℝ (V p s) (W p s))=
      e p t - (a p t - average (a p)) at ht
    linarith
  · intro p t
    change inner ℝ (Y p) (T p (t:Period) + Z p (t:Period))=_
    rw [inner_add_right,hPY p _ (hZmem p (t:Period)),add_zero]
    exact (zxT (Y p) (C p) (hdet p) _).1
  · intro p hh hK he
    have hHp:H p=0:=zNG h hhs hmh hh
    have hK'p:K' p=0:=Zus K hKs hK
    have hTp:T p=0:=by
      ext t
      change zeq (Y p) (C p) (H p t,K p t)=0
      rw [hHp,hK]
      exact (zeq (Y p) (C p)).map_zero
    have hT'p:T' p=0:=by
      ext t
      change zeq (Y p) (C p) (h p t,K' p t)=0
      rw [hh,hK'p]
      exact (zeq (Y p) (C p)).map_zero
    have hap:a p=0:=by
      ext t
      change inner ℝ (X p t) (T' p t)=0
      rw [hT'p]
      exact inner_zero_right _
    have hrp:r p=0:=by
      ext t
      change e p t - (a p t - average (a p))=0
      rw [he,hap]
      change (0:ℝ) - (0 - average (fun _=>(0:ℝ)))=0
      rw [average_const,sub_self,sub_self]
    have hWp:W p=0:=by
      ext t
      exact zM0 (fun s=>congrArg (fun f:C(Period,ℝ)=>f s) hrp) t
    have hZp:Z p=0:=zNG W hWs hW0 hWp
    change T p + Z p=0
    rw [hTp,hZp,add_zero]
end SR.zeH
end
section
open scoped ContDiff
namespace SR.zeH
open zaR zha
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
lemma XEY (v:A) (S:A→ Submodule ℝ E) (Y C X₀:A→ E)
    (hY:ContDiff ℝ ∞ Y) (hC:ContDiff ℝ ∞ C) (hX₀:ContDiff ℝ ∞ X₀)
    (hYC: ∀ p,fderiv ℝ Y p v=C p)
    (hdet: ∀ p,gramDet (Y p) (C p)≠ 0)
    (hPY: ∀ p w,w∈ S p→ inner ℝ (Y p) w=0)
    (hPC: ∀ p w,w∈ S p→ inner ℝ (C p) w=0)
    (hPX: ∀ p w,w∈ S p→ inner ℝ (X₀ p) w=0)
    (V:A→ C(Period,E)) (hVmem: ∀ p t,V p t∈ S p)
    (hV:ContDiff ℝ ∞ (fun z:A × ℝ=>V z.1 (z.2:Period)))
    (q:A→ ℝ) (hq:ContDiff ℝ ∞ q) (hqpos: ∀ p,0 < q p)
    (hcircle: ∀ p t,inner ℝ (V p t) (V p t)=q p)
    (h j e:A→ C(Period,ℝ))
    (hhs:ContDiff ℝ ∞ (fun z:A × ℝ=>h z.1 (z.2:Period)))
    (hjs:ContDiff ℝ ∞ (fun z:A × ℝ=>j z.1 (z.2:Period)))
    (hes:ContDiff ℝ ∞ (fun z:A × ℝ=>e z.1 (z.2:Period)))
    (hmh: ∀ p,average (h p)=0) (hmj: ∀ p,average (j p)=0)
    (hme: ∀ p,average (e p)=0):
    ∃ U D:A→ C(Period,E),
      ContDiff ℝ ∞ (fun z:A × ℝ=>U z.1 (z.2:Period))∧
      ContDiff ℝ ∞ (fun z:A × ℝ=>D z.1 (z.2:Period))∧
      (∀ p,average (U p)=0)∧
      (∀ (p:A) (t:ℝ),HasDerivAt (fun s:ℝ=>U p (s:Period))
        (D p (t:Period)) t)∧
      (∀ p t,inner ℝ (Y p) (D p t)=h p t)∧
      (∀ p (t:ℝ),inner ℝ (Y p)
        (ziT (fun z:A × ℝ=>U z.1 (z.2:Period)) v (p,t))=j p (t:Period))∧
      (∀ p,fluctuation (fun t=>inner ℝ (X₀ p + V p t) (D p t))=e p)∧
      (∀ O:Set A,IsOpen O→ (∀ p∈ O,h p=0)→
        (∀ p∈ O,j p=0)→ (∀ p∈ O,e p=0)→ ∀ p∈ O,U p=0):=by
  let H:=zpe h hhs hmh
  have hHs:ContDiff ℝ ∞ (fun z:A × ℝ=>H z.1 (z.2:Period)):=
    zxo h hhs hmh
  have hH0: ∀ p,average (H p)=0:=zFQ h hhs hmh
  let Hᵥ:=zBC H hHs v
  have hHᵥs:ContDiff ℝ ∞ (fun z:A × ℝ=>Hᵥ z.1 (z.2:Period)):=
    ZfS H hHs v
  let K:A→ C(Period,ℝ):=fun p=>Hᵥ p - j p
  have hKs:ContDiff ℝ ∞ (fun z:A × ℝ=>K z.1 (z.2:Period)):=hHᵥs.sub hjs
  have hK0 (p:A):average (K p)=0:=by
    have hv0:average (Hᵥ p)=0:=ZfR H hHs hH0 v p
    change average (fun t=>Hᵥ p t - j p t)=0
    rw [znA (f:=Hᵥ p) (g:=j p) (Hᵥ p).continuous (j p).continuous,
      hv0,hmj p,sub_self]
  obtain ⟨U,D,hUs,hDs,hU0,hUd,hpair,hfluc,hUH,hzero⟩:=
    ZSd S Y C X₀ hY hC hX₀ hdet hPY hPC hPX V hVmem hV
      q hq hqpos hcircle h K e hhs hKs hes hmh hK0 hme
  refine ⟨U,D,hUs,hDs,hU0,hUd,fun p t=>(hpair p t).2,?_,hfluc,?_⟩
  · intro p t
    have hUt:ContDiff ℝ ∞ (fun p=>U p (t:Period)):=
      hUs.comp (contDiff_id.prodMk contDiff_const)
    have hHt:ContDiff ℝ ∞ (fun p=>H p (t:Period)):=
      hHs.comp (contDiff_id.prodMk contDiff_const)
    have he (p:A):inner ℝ (Y p) (U p (t:Period))=H p (t:Period):=hUH p t
    have hK:inner ℝ (C p) (U p (t:Period))=
        fderiv ℝ (fun p=>H p (t:Period)) p v - j p (t:Period):=by
      rw [ziL hHs]
      exact (hpair p (t:Period)).1
    have hd:=ZuD
      (hY.differentiable (by simp) p) (hUt.differentiable (by simp) p)
      (hHt.differentiable (by simp) p) he (hYC p) hK
    rwa [ziL hUs] at hd
  · intro O hO hhO hjO heO p hp
    have hHO: ∀ q∈ O,H q=0:=fun q hq=>zNG h hhs hmh (hhO q hq)
    have hHvp:Hᵥ p=0:=ZRl H hHs hO hHO v hp
    have hKp:K p=0:=by
      change Hᵥ p - j p=0
      rw [hHvp,hjO p hp,sub_self]
    exact hzero p (hhO p hp) hKp (heO p hp)
end SR.zeH
end
section
open scoped ContDiff
universe u
namespace SR.zaR
variable {P E:Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
lemma zy1 {V:P→ C(Period,E)} {S:Set P} (hS:IsOpen S)
    (hV:ContDiffOn ℝ ∞ (fun z:P × ℝ=>V z.1 (z.2:Period)) (S ×ˢ Set.univ)):
    ContDiffOn ℝ ∞ (fun p=>average (V p)) S:=by
  have hi:=zfg.zy2 hS hV 0 1
  simpa only [zbT.zfJ,average] using hi
lemma zTP {V:P→ C(Period,E)} {S:Set P} (hS:IsOpen S)
    (hV:ContDiffOn ℝ ∞ (fun z:P × ℝ=>V z.1 (z.2:Period)) (S ×ˢ Set.univ)):
    ContDiffOn ℝ ∞ (fun p=>zwl (V p)) S:=by
  have hc:=hV.sub ((zy1 hS hV).comp contDiffOn_fst (fun _ hz=>hz.1))
  rw [contDiffOn_clm_apply]
  intro m
  simp_rw [zDA]
  have hi:=zfg.zy2 hS
    ((hc.inner ℝ (contDiffOn_const (c:=m))).smul hc) 0 1
  convert hi using 1
  funext p
  exact (zbT.zfJ
    (fun t=>inner ℝ (V p t - average (V p)) m • (V p t - average (V p)))).symm
omit [FiniteDimensional ℝ E] in
lemma Zq1 {V:P→ C(Period,E)} {r:P→ C(Period,ℝ)}
    {S:Set P} (hS:IsOpen S)
    (hV:ContDiffOn ℝ ∞ (fun z:P × ℝ=>V z.1 (z.2:Period)) (S ×ˢ Set.univ))
    (hr:ContDiffOn ℝ ∞ (fun z:P × ℝ=>r z.1 (z.2:Period)) (S ×ˢ Set.univ)):
    ContDiffOn ℝ ∞ (fun p=>zvs (V p) (r p)) S:=by
  have hi:=zfg.zy2 hS (hr.smul hV) 0 1
  convert hi using 1
  funext p
  exact (zbT.zfJ (fun t=>r p t • V p t)).symm
lemma ZqT {V:P→ C(Period,E)}
    {r:P→ C(Period,ℝ)} {q:P→ ℝ} {S:Set P} (hS:IsOpen S)
    (hV:ContDiffOn ℝ ∞ (fun z:P × ℝ=>V z.1 (z.2:Period)) (S ×ˢ Set.univ))
    (hr:ContDiffOn ℝ ∞ (fun z:P × ℝ=>r z.1 (z.2:Period)) (S ×ˢ Set.univ))
    (hq:ContDiffOn ℝ ∞ q S) (hqpos: ∀ p∈ S,0 < q p)
    (hcircle: ∀ p∈ S,∀ t,inner ℝ (V p t) (V p t)=q p):
    ContDiffOn ℝ ∞ (fun p=>ziJ (V p) (r p) (q p)) S:=by
  have hM:ContDiffOn ℝ ∞ (fun p=>meanCLM (V p) (q p)) S:=
    contDiffOn_const.sub ((hq.inv (fun p hp=>(hqpos p hp).ne')).smul
      (zTP hS hV))
  have hi:ContDiffOn ℝ ∞ (fun p=>(meanCLM (V p) (q p)).inverse) S:=by
    apply hS.contDiffOn_iff.mpr
    intro p hp
    exact (zAg (hqpos p hp) (hcircle p hp)).contDiffAt_map_inverse.comp p
      (hM.contDiffAt (hS.mem_nhds hp))
  exact hi.clm_apply (Zq1 hS hV hr)
lemma zTS {V:P→ C(Period,E)}
    {r:P→ C(Period,ℝ)} {q:P→ ℝ} {S:Set P} (hS:IsOpen S)
    (hV:ContDiffOn ℝ ∞ (fun z:P × ℝ=>V z.1 (z.2:Period)) (S ×ˢ Set.univ))
    (hr:ContDiffOn ℝ ∞ (fun z:P × ℝ=>r z.1 (z.2:Period)) (S ×ˢ Set.univ))
    (hq:ContDiffOn ℝ ∞ q S) (hqpos: ∀ p∈ S,0 < q p)
    (hcircle: ∀ p∈ S,∀ t,inner ℝ (V p t) (V p t)=q p):
    ContDiffOn ℝ ∞ (fun z:P × ℝ=>zhS V r q z.1 (z.2:Period))
      (S ×ˢ Set.univ):=by
  have hm:ContDiffOn ℝ ∞ (fun z:P × ℝ=>
      ziJ (V z.1) (r z.1) (q z.1)) (S ×ˢ Set.univ):=
    (ZqT hS hV hr hq hqpos hcircle).comp
    contDiffOn_fst (fun _ hz=>hz.1)
  have hv:ContDiffOn ℝ ∞ (fun z:P × ℝ=>average (V z.1)) (S ×ˢ Set.univ):=
    (zy1 hS hV).comp contDiffOn_fst (fun _ hz=>hz.1)
  have hi:ContDiffOn ℝ ∞ (fun z:P × ℝ=>(q z.1)⁻¹) (S ×ˢ Set.univ):=
    (hq.comp contDiffOn_fst (fun _ hz=>hz.1)).inv (fun z hz=>(hqpos z.1 hz.1).ne')
  have hs:ContDiffOn ℝ ∞ (fun z:P × ℝ=>
      zii (V z.1) (average (V z.1)) (q z.1) (r z.1)
        (ziJ (V z.1) (r z.1) (q z.1)) (z.2:Period)) (S ×ˢ Set.univ):=by
    simpa only [zii,div_eq_mul_inv] using
      hr.add (((hV.sub hv).inner ℝ hm).mul hi)
  exact hi.smul ((hs.smul hV).sub hm)
end SR.zaR
end
section
open MeasureTheory
open scoped ContDiff
namespace SR.zaR
variable {E P:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
public def zGg (V:C(Period,E)) (r:ℝ→ ℝ):E:=
  ∫ t in 0..1,r t • V (t:Period)
public def zmf (V:C(Period,E)) (q:ℝ) (r:ℝ→ ℝ):E:=
  (meanCLM V q).inverse (zGg V r)
public def zls (V:C(Period,E)) (q:ℝ) (r:ℝ→ ℝ) (t:ℝ):E:=
  let m:=zmf V q r
  q⁻¹ • ((r t + inner ℝ (V (t:Period) - average V) m / q) • V (t:Period) - m)
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma ZNv (V:C(Period,E)) (q:ℝ) {f g:ℝ→ ℝ}
    (hf:Continuous f) (hg:Continuous g):
    zmf V q (fun t=>f t + g t)=
      zmf V q f + zmf V q g:=by
  unfold zmf zGg
  simp only [add_smul]
  have hfi:IntervalIntegrable (fun t:ℝ=>f t • V (t:Period)) volume 0 1:=
    (hf.smul (V.continuous.comp (AddCircle.continuous_mk' 1))).intervalIntegrable 0 1
  have hgi:IntervalIntegrable (fun t:ℝ=>g t • V (t:Period)) volume 0 1:=
    (hg.smul (V.continuous.comp (AddCircle.continuous_mk' 1))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hfi hgi,map_add]
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma ZNw (V:C(Period,E)) (q a:ℝ) (f:ℝ→ ℝ):
    zmf V q (fun t=>a * f t)=a • zmf V q f:=by
  unfold zmf zGg
  simp only [mul_smul,intervalIntegral.integral_smul,map_smul]
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma ZNm (V:C(Period,E)) (q:ℝ) {f g:ℝ→ ℝ}
    (hf:Continuous f) (hg:Continuous g) (t:ℝ):
    zls V q (fun s=>f s + g s) t=zls V q f t + zls V q g t:=by
  simp only [zls,ZNv V q hf hg,inner_add_right,add_div]
  module
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma ZNo (V:C(Period,E)) (q a:ℝ) (f:ℝ→ ℝ) (t:ℝ):
    zls V q (fun s=>a * f s) t=a • zls V q f t:=by
  simp only [zls,ZNw,inner_smul_right]
  have ha:a * f t + a * inner ℝ (V (t:Period) - average V) (zmf V q f) / q=
      a * (f t + inner ℝ (V (t:Period) - average V) (zmf V q f) / q):=by ring
  rw [ha]
  module
omit [CompleteSpace E] [FiniteDimensional ℝ E] [NormedAddCommGroup P]
  [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
lemma ZdY (V:P→ C(Period,E)) (q:P→ ℝ)
    (r:P→ C(Period,ℝ)) (p:P) (t:ℝ):
    zls (V p) (q p) (fun s=>r p (s:Period)) t=
      zhS V r q p (t:Period):=by
  have hm:zGg (V p) (fun s=>r p (s:Period))=zvs (V p) (r p):=by
    exact zbT.zfJ (fun s=>r p s • V p s)
  simp only [zls,zmf,hm,zhS,
    znN,zii,ziJ]
lemma ZqZ {O:Set P} (hO:IsOpen O)
    {V:P→ C(Period,E)} {q:P→ ℝ} {c:P × ℝ→ ℝ}
    (hV:ContDiffOn ℝ ∞ (fun z:P × ℝ=>V z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hq:ContDiffOn ℝ ∞ q O) (hqpos: ∀ p∈ O,0 < q p)
    (hcircle: ∀ p∈ O,∀ t,inner ℝ (V p t) (V p t)=q p)
    (hc:ContDiffOn ℝ ∞ c (O ×ˢ Set.univ)):
    ContDiffOn ℝ ∞ (fun p=>zmf (V p) (q p) (fun t=>c (p,t))) O:=by
  have hM:ContDiffOn ℝ ∞ (fun p=>meanCLM (V p) (q p)) O:=
    contDiffOn_const.sub ((hq.inv (fun p hp=>(hqpos p hp).ne')).smul
      (zTP hO hV))
  have hi:ContDiffOn ℝ ∞ (fun p=>(meanCLM (V p) (q p)).inverse) O:=by
    apply hO.contDiffOn_iff.mpr
    intro p hp
    exact (zAg (hqpos p hp) (hcircle p hp)).contDiffAt_map_inverse.comp p
      (hM.contDiffAt (hO.mem_nhds hp))
  exact hi.clm_apply (zfg.zy2 hO (hc.smul hV) 0 1)
lemma ZqY {O:Set P} (hO:IsOpen O)
    {V:P→ C(Period,E)} {q:P→ ℝ} {c:P × ℝ→ ℝ}
    (hV:ContDiffOn ℝ ∞ (fun z:P × ℝ=>V z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hq:ContDiffOn ℝ ∞ q O) (hqpos: ∀ p∈ O,0 < q p)
    (hcircle: ∀ p∈ O,∀ t,inner ℝ (V p t) (V p t)=q p)
    (hc:ContDiffOn ℝ ∞ c (O ×ˢ Set.univ)):
    ContDiffOn ℝ ∞ (fun z:P × ℝ=>zls (V z.1) (q z.1)
      (fun t=>c (z.1,t)) z.2) (O ×ˢ Set.univ):=by
  have hm:ContDiffOn ℝ ∞ (fun z:P × ℝ=>
      zmf (V z.1) (q z.1) (fun t=>c (z.1,t))) (O ×ˢ Set.univ):=
    (ZqZ hO hV hq hqpos hcircle hc).comp
    contDiffOn_fst (fun _ hz=>hz.1)
  have hv:ContDiffOn ℝ ∞ (fun z:P × ℝ=>average (V z.1)) (O ×ˢ Set.univ):=
    (zy1 hO hV).comp contDiffOn_fst (fun _ hz=>hz.1)
  have hq':ContDiffOn ℝ ∞ (fun z:P × ℝ=>q z.1) (O ×ˢ Set.univ):=
    hq.comp contDiffOn_fst (fun _ hz=>hz.1)
  have hi:=hq'.inv (fun z hz=>(hqpos z.1 hz.1).ne')
  exact hi.smul (((hc.add (((hV.sub hv).inner ℝ hm).div hq'
    (fun z hz=>(hqpos z.1 hz.1).ne'))).smul hV).sub hm)
end SR.zaR
end
section
open MeasureTheory
namespace SR.JP
open zeH zaR
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def zyx (Y C X₀:E) (V:C(Period,E))
    (h K e:ℝ→ ℝ) (t:ℝ):ℝ:=
  let a:=fun s:ℝ=>inner ℝ (X₀ + V (s:Period)) (zeq Y C (h s,deriv K s))
  e t - (a t - ∫ s in 0..1,a s)
public def zyw (Y C X₀:E) (V:C(Period,E)) (q:ℝ)
    (h K e:ℝ→ ℝ) (t:ℝ):E:=
  zeq Y C (zbT.primitive h t,K t) +
    zbT.primitive (zls V q (zyx Y C X₀ V h K e)) t
end SR.JP
end
section
open scoped ContDiff
universe u
namespace SR.zaR
variable {P E:Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
lemma XeH {V:P→ C(Period,E)}
    {r:P→ C(Period,ℝ)} {q:P→ ℝ} {S:Set P} (hS:IsOpen S)
    (hV:ContDiffOn ℝ ∞ (fun z:P × ℝ=>V z.1 (z.2:Period)) (S ×ˢ Set.univ))
    (hr:ContDiffOn ℝ ∞ (fun z:P × ℝ=>r z.1 (z.2:Period)) (S ×ˢ Set.univ))
    (hq:ContDiffOn ℝ ∞ q S) (hqpos: ∀ p∈ S,0 < q p)
    (hcircle: ∀ p∈ S,∀ t,inner ℝ (V p t) (V p t)=q p):
    ContDiffOn ℝ ∞ (fun z:P × ℝ=>zsb V r q z.1 z.2)
      (S ×ˢ Set.univ):=
  zbT.zJC hS
    (zTS hS hV hr hq hqpos hcircle)
omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma ZHP {V:P→ C(Period,E)}
    {r:P→ C(Period,ℝ)} {q:P→ ℝ} (p:P)
    (hr:average (r p)=0) (hq:0 < q p)
    (hcircle: ∀ t,inner ℝ (V p t) (V p t)=q p):
    fluctuation (fun t=>inner ℝ (V p t) (zhS V r q p t))=r p:=
  zDx (V p) (average (V p)) (r p).continuous hr hq.ne' hcircle _
omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
lemma ZHM {V:P→ C(Period,E)}
    {r:P→ C(Period,ℝ)} {q:P→ ℝ} (p:P) (hq:0 < q p)
    (hcircle: ∀ t,inner ℝ (V p t) (V p t)=q p):
    average (zhS V r q p)=0:=
  zCA (V p).continuous rfl (r p).continuous (q p)
    (ziJ (V p) (r p) (q p))
    (zJ6 (r p) hq hcircle)
omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [CompleteSpace E] in
lemma ZHN (N:Submodule ℝ E)
    (V:P→ C(Period,E)) (r:P→ C(Period,ℝ)) (q:P→ ℝ) (p:P)
    (hmem: ∀ t,V p t∈ N) (hq:0 < q p)
    (hcircle: ∀ t,inner ℝ (V p t) (V p t)=q p) (t:Period):
    zhS V r q p t∈ N:=by
  apply N.smul_mem
  apply N.sub_mem
  · exact N.smul_mem _ (hmem t)
  · exact zUR N (V p) (r p) hmem hq hcircle
end SR.zaR
end
section
open scoped ContDiff
namespace SR.zeH
open zaR zeT
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma zy5 {O:Set A} {Y C:A→ E} {a:A→ ℝ × ℝ}
    (hY:ContDiffOn ℝ ∞ Y O) (hC:ContDiffOn ℝ ∞ C O)
    (ha:ContDiffOn ℝ ∞ a O) (hD: ∀ p∈ O,gramDet (Y p) (C p)≠ 0):
    ContDiffOn ℝ ∞ (fun p=>zeq (Y p) (C p) (a p)) O:=by
  have hd:ContDiffOn ℝ ∞ (fun p=>gramDet (Y p) (C p)) O:=
    ((hY.inner ℝ hY).mul (hC.inner ℝ hC)).sub ((hY.inner ℝ hC).pow 2)
  change ContDiffOn ℝ ∞ (fun p=>
    ((inner ℝ (C p) (C p) * (a p).1 - inner ℝ (Y p) (C p) * (a p).2) /
      gramDet (Y p) (C p)) • Y p +
    ((inner ℝ (Y p) (Y p) * (a p).2 - inner ℝ (Y p) (C p) * (a p).1) /
      gramDet (Y p) (C p)) • C p) O
  exact ((((hC.inner ℝ hC).mul ha.fst).sub ((hY.inner ℝ hC).mul ha.snd)).div hd hD).smul hY |>.add
    (((((hY.inner ℝ hY).mul ha.snd).sub ((hY.inner ℝ hC).mul ha.fst)).div hd hD).smul hC)
lemma Zgq (O:Set A) (hO:IsOpen O) (S:A→ Submodule ℝ E) (Y C X₀:A→ E)
    (hY:ContDiffOn ℝ ∞ Y O) (hC:ContDiffOn ℝ ∞ C O) (hX₀:ContDiffOn ℝ ∞ X₀ O)
    (hdet: ∀ p∈ O,gramDet (Y p) (C p)≠ 0)
    (hPY: ∀ p∈ O,∀ w,w∈ S p→ inner ℝ (Y p) w=0)
    (hPC: ∀ p∈ O,∀ w,w∈ S p→ inner ℝ (C p) w=0)
    (hPX: ∀ p∈ O,∀ w,w∈ S p→ inner ℝ (X₀ p) w=0)
    (V:A→ C(Period,E)) (hVmem: ∀ p∈ O,∀ t,V p t∈ S p)
    (hV:ContDiffOn ℝ ∞ (fun z:A × ℝ=>V z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (q:A→ ℝ) (hq:ContDiffOn ℝ ∞ q O) (hqpos: ∀ p∈ O,0 < q p)
    (hcircle: ∀ p∈ O,∀ t,inner ℝ (V p t) (V p t)=q p)
    (h K e:A→ C(Period,ℝ))
    (hhs:ContDiffOn ℝ ∞ (fun z:A × ℝ=>h z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hKs:ContDiffOn ℝ ∞ (fun z:A × ℝ=>K z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hes:ContDiffOn ℝ ∞ (fun z:A × ℝ=>e z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hmh: ∀ p∈ O,average (h p)=0) (hmK: ∀ p∈ O,average (K p)=0)
    (hme: ∀ p∈ O,average (e p)=0):
    ∃ U D:A→ C(Period,E),
      ContDiffOn ℝ ∞ (fun z:A × ℝ=>U z.1 (z.2:Period)) (O ×ˢ Set.univ)∧
      ContDiffOn ℝ ∞ (fun z:A × ℝ=>D z.1 (z.2:Period)) (O ×ˢ Set.univ)∧
      (∀ p∈ O,average (U p)=0)∧
      (∀ p∈ O,∀ (t:ℝ),HasDerivAt (fun s:ℝ=>U p (s:Period)) (D p (t:Period)) t)∧
      (∀ p∈ O,∀ t,inner ℝ (C p) (U p t)=K p t∧inner ℝ (Y p) (D p t)=h p t)∧
      (∀ p∈ O,fluctuation (fun t=>inner ℝ (X₀ p + V p t) (D p t))=e p)∧
      (∀ p∈ O,∀ (t:ℝ),inner ℝ (Y p) (U p (t:Period))=
        zbT.primitive (fun s:ℝ=>h p (s:Period)) t)∧
      (∀ p∈ O,h p=0→ K p=0→ e p=0→ U p=0)∧
      (∀ p∈ O,∀ t:ℝ,U p (t:Period)=
        JP.zyw (Y p) (C p) (X₀ p) (V p) (q p)
          (fun s=>h p (s:Period)) (fun s=>K p (s:Period))
          (fun s=>e p (s:Period)) t):=by
  let H:A→ C(Period,ℝ):=zm9 h O hO hhs hmh
  let K':A→ C(Period,ℝ):=angleOn K O hO hKs
  have hHs:ContDiffOn ℝ ∞ (fun z:A × ℝ=>H z.1 (z.2:Period)) (O ×ˢ Set.univ):=
    zFS h O hO hhs hmh
  have hK's:ContDiffOn ℝ ∞ (fun z:A × ℝ=>K' z.1 (z.2:Period)) (O ×ˢ Set.univ):=
    zRe K O hO hKs
  let T:A→ C(Period,E):=fun p=>
    ⟨fun t=>zeq (Y p) (C p) (H p t,K p t),
      (zeq (Y p) (C p)).continuous.comp ((H p).continuous.prodMk (K p).continuous)⟩
  let T':A→ C(Period,E):=fun p=>
    ⟨fun t=>zeq (Y p) (C p) (h p t,K' p t),
      (zeq (Y p) (C p)).continuous.comp ((h p).continuous.prodMk (K' p).continuous)⟩
  have hTs:ContDiffOn ℝ ∞ (fun z:A × ℝ=>T z.1 (z.2:Period)) (O ×ˢ Set.univ):=
    zy5 (hY.comp contDiffOn_fst (fun _ hz=>hz.1))
      (hC.comp contDiffOn_fst (fun _ hz=>hz.1))
      (hHs.prodMk hKs) (fun z hz=>hdet z.1 hz.1)
  have hT's:ContDiffOn ℝ ∞ (fun z:A × ℝ=>T' z.1 (z.2:Period)) (O ×ˢ Set.univ):=
    zy5 (hY.comp contDiffOn_fst (fun _ hz=>hz.1))
      (hC.comp contDiffOn_fst (fun _ hz=>hz.1))
      (hhs.prodMk hK's) (fun z hz=>hdet z.1 hz.1)
  have hTd (p:A) (hp:p∈ O) (t:ℝ):HasDerivAt (fun s:ℝ=>T p (s:Period)) (T' p (t:Period)) t:=
    (zeq (Y p) (C p)).hasFDerivAt.comp_hasDerivAt t
      ((zNJ h O hO hhs hmh hp t).prodMk (zCv K O hO hKs hp t))
  let X:A→ C(Period,E):=fun p=>ContinuousMap.const Period (X₀ p) + V p
  have hXs:ContDiffOn ℝ ∞ (fun z:A × ℝ=>X z.1 (z.2:Period)) (O ×ˢ Set.univ):=
    (hX₀.comp contDiffOn_fst (fun _ hz=>hz.1)).add hV
  let a:A→ C(Period,ℝ):=fun p=>
    ⟨fun t=>inner ℝ (X p t) (T' p t),(X p).continuous.inner (T' p).continuous⟩
  have has:ContDiffOn ℝ ∞ (fun z:A × ℝ=>a z.1 (z.2:Period)) (O ×ˢ Set.univ):=hXs.inner ℝ hT's
  let r:A→ C(Period,ℝ):=fun p=>e p - (a p - ContinuousMap.const Period (average (a p)))
  have hrs:ContDiffOn ℝ ∞ (fun z:A × ℝ=>r z.1 (z.2:Period)) (O ×ˢ Set.univ):=
    hes.sub (has.sub ((zy1 hO has).comp contDiffOn_fst (fun _ hz=>hz.1)))
  have hr0 (p:A) (hp:p∈ O):average (r p)=0:=by
    change average (fun t=>e p t - fluctuation (a p) t)=0
    rw [znA (f:=e p) (g:=fluctuation (a p)) (e p).continuous
      ((a p).continuous.sub continuous_const),hme p hp,zCB (a p).continuous,sub_self]
  let W:A→ C(Period,E):=zUP V r q
  have hWs:ContDiffOn ℝ ∞ (fun z:A × ℝ=>W z.1 (z.2:Period)) (O ×ˢ Set.univ):=
    zTS hO hV hrs hq hqpos hcircle
  have hW0 (p:A) (hp:p∈ O):average (W p)=0:=ZHM p (hqpos p hp) (hcircle p hp)
  let Z:A→ C(Period,E):=zm9 W O hO hWs hW0
  have hZs:ContDiffOn ℝ ∞ (fun z:A × ℝ=>Z z.1 (z.2:Period)) (O ×ˢ Set.univ):=
    zFS W O hO hWs hW0
  have hWmem (p:A) (hp:p∈ O) (t:Period):W p t∈ S p:=
    ZHN (S p) V r q p (hVmem p hp) (hqpos p hp) (hcircle p hp) t
  have hZmem (p:A) (hp:p∈ O) (t:Period):Z p t∈ S p:=by
    refine Quotient.inductionOn' t ?_
    intro x
    rw [zog W O hO hWs hW0 hp]
    exact zbT.zFW (S p)
      ((W p).continuous.comp (AddCircle.continuous_mk' 1)) (fun s=>hWmem p hp (s:Period)) x
  let U:A→ C(Period,E):=fun p=>T p + Z p
  let D:A→ C(Period,E):=fun p=>T' p + W p
  have hU0 (p:A) (hp:p∈ O):average (U p)=0:=by
    change average (fun t=>T p t + Z p t)=0
    rw [zlM (f:=T p) (g:=Z p) (T p).continuous (Z p).continuous]
    have ht0:=zRy (Y p) (C p) (H p).continuous (K p).continuous
      (zFR h O hO hhs hmh hp) (hmK p hp)
    change average (T p)=0 at ht0
    rw [ht0,zero_add]
    exact zFR W O hO hWs hW0 hp
  refine ⟨U,D,hTs.add hZs,hT's.add hWs,hU0,?_,?_,?_,?_,?_,?_⟩
  · intro p hp t
    exact (hTd p hp t).add (zNJ W O hO hWs hW0 hp t)
  · intro p hp t
    have hy:=hPY p hp (W p t) (hWmem p hp t)
    have hc:=hPC p hp (Z p t) (hZmem p hp t)
    change inner ℝ (C p) (T p t + Z p t)=_∧inner ℝ (Y p) (T' p t + W p t)=_
    rw [inner_add_right,hc,add_zero,inner_add_right,hy,add_zero]
    exact ⟨(zxT (Y p) (C p) (hdet p hp) _).2,
      (zxT (Y p) (C p) (hdet p hp) _).1⟩
  · intro p hp
    have hs:=ZHP p (hr0 p hp) (hqpos p hp) (hcircle p hp)
    have heq:(fun t=>inner ℝ (X₀ p + V p t) (D p t))=
        (fun t=>a p t + inner ℝ (V p t) (W p t)):=by
      funext t
      change inner ℝ (X₀ p + V p t) (T' p t + W p t)=
        inner ℝ (X₀ p + V p t) (T' p t) + inner ℝ (V p t) (W p t)
      simp only [inner_add_right,inner_add_left,hPX p hp _ (hWmem p hp t),zero_add]
    rw [heq]
    change (fun t=>a p t + inner ℝ (V p t) (W p t) -
      average (fun s=>a p s + inner ℝ (V p s) (W p s)))=e p
    rw [zlM (a p).continuous ((V p).continuous.inner (W p).continuous)]
    funext t
    have ht:=congrFun hs t
    change inner ℝ (V p t) (W p t) - average (fun s=>inner ℝ (V p s) (W p s))=
      e p t - (a p t - average (a p)) at ht
    linarith
  · intro p hp t
    change inner ℝ (Y p) (T p (t:Period) + Z p (t:Period))=_
    rw [inner_add_right,hPY p hp _ (hZmem p hp (t:Period)),add_zero]
    exact (zxT (Y p) (C p) (hdet p hp) (H p (t:Period),K p (t:Period))).1.trans
      (zog h O hO hhs hmh hp t)
  · intro p hp hh hK he
    have hHp:H p=0:=zFT h O hO hhs hmh hp hh
    have hK'p:K' p=0:=Zkt K O hO hKs hp hK
    have hTp:T p=0:=by
      ext t
      change zeq (Y p) (C p) (H p t,K p t)=0
      rw [hHp,hK]
      exact (zeq (Y p) (C p)).map_zero
    have hT'p:T' p=0:=by
      ext t
      change zeq (Y p) (C p) (h p t,K' p t)=0
      rw [hh,hK'p]
      exact (zeq (Y p) (C p)).map_zero
    have hap:a p=0:=by
      ext t
      change inner ℝ (X p t) (T' p t)=0
      rw [hT'p]
      exact inner_zero_right _
    have hrp:r p=0:=by
      ext t
      change e p t - (a p t - average (a p))=0
      rw [he,hap]
      change (0:ℝ) - (0 - average (fun _=>(0:ℝ)))=0
      rw [average_const,sub_self,sub_self]
    have hWp:W p=0:=by
      ext t
      exact zM0 (fun s=>congrArg (fun f:C(Period,ℝ)=>f s) hrp) t
    have hZp:Z p=0:=zFT W O hO hWs hW0 hp hWp
    change T p + Z p=0
    rw [hTp,hZp,add_zero]
  · intro p hp t
    have hk (s:ℝ):K' p (s:Period)=deriv (fun u:ℝ=>K p (u:Period)) s:=
      (zCv K O hO hKs hp s).deriv.symm
    have hr (s:ℝ):r p (s:Period)=
        JP.zyx (Y p) (C p) (X₀ p) (V p)
          (fun u=>h p (u:Period)) (fun u=>K p (u:Period))
          (fun u=>e p (u:Period)) s:=by
      have havg:average (a p)= ∫ u in 0..1,a p (u:Period):=
        (zbT.zfJ (a p)).symm
      change e p (s:Period) - (a p (s:Period) - average (a p))=_
      rw [havg]
      change e p (s:Period) -
        (inner ℝ (X₀ p + V p (s:Period))
          (zeq (Y p) (C p) (h p (s:Period),K' p (s:Period))) -
          ∫ u in 0..1,inner ℝ (X₀ p + V p (u:Period))
            (zeq (Y p) (C p) (h p (u:Period),K' p (u:Period))))=_
      simp only [JP.zyx,hk]
    change T p (t:Period) + Z p (t:Period)=_
    rw [zog W O hO hWs hW0 hp]
    change zeq (Y p) (C p) (H p (t:Period),K p (t:Period)) + _=_
    rw [zog h O hO hhs hmh hp]
    unfold JP.zyw
    congr 1
    congr 1
    funext s
    change zhS V r q p (s:Period)=_
    rw [← ZdY V q r p s]
    congr 1
    exact funext hr
lemma XEZ (O:Set A) (hO:IsOpen O) (S:A→ Submodule ℝ E) (Y C X₀:A→ E)
    (hY:ContDiffOn ℝ ∞ Y O) (hC:ContDiffOn ℝ ∞ C O) (hX₀:ContDiffOn ℝ ∞ X₀ O)
    (hdet: ∀ p∈ O,gramDet (Y p) (C p)≠ 0)
    (hPY: ∀ p∈ O,∀ w,w∈ S p→ inner ℝ (Y p) w=0)
    (hPC: ∀ p∈ O,∀ w,w∈ S p→ inner ℝ (C p) w=0)
    (hPX: ∀ p∈ O,∀ w,w∈ S p→ inner ℝ (X₀ p) w=0)
    (V:A→ C(Period,E)) (hVmem: ∀ p∈ O,∀ t,V p t∈ S p)
    (hV:ContDiffOn ℝ ∞ (fun z:A × ℝ=>V z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (q:A→ ℝ) (hq:ContDiffOn ℝ ∞ q O) (hqpos: ∀ p∈ O,0 < q p)
    (hcircle: ∀ p∈ O,∀ t,inner ℝ (V p t) (V p t)=q p)
    (h K e:A→ C(Period,ℝ))
    (hhs:ContDiffOn ℝ ∞ (fun z:A × ℝ=>h z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hKs:ContDiffOn ℝ ∞ (fun z:A × ℝ=>K z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hes:ContDiffOn ℝ ∞ (fun z:A × ℝ=>e z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hmh: ∀ p∈ O,average (h p)=0) (hmK: ∀ p∈ O,average (K p)=0)
    (hme: ∀ p∈ O,average (e p)=0):
    ∃ U D:A→ C(Period,E),
      ContDiffOn ℝ ∞ (fun z:A × ℝ=>U z.1 (z.2:Period)) (O ×ˢ Set.univ)∧
      ContDiffOn ℝ ∞ (fun z:A × ℝ=>D z.1 (z.2:Period)) (O ×ˢ Set.univ)∧
      (∀ p∈ O,average (U p)=0)∧
      (∀ p∈ O,∀ (t:ℝ),HasDerivAt (fun s:ℝ=>U p (s:Period)) (D p (t:Period)) t)∧
      (∀ p∈ O,∀ t,inner ℝ (C p) (U p t)=K p t∧inner ℝ (Y p) (D p t)=h p t)∧
      (∀ p∈ O,fluctuation (fun t=>inner ℝ (X₀ p + V p t) (D p t))=e p)∧
      (∀ p∈ O,∀ (t:ℝ),inner ℝ (Y p) (U p (t:Period))=
        zbT.primitive (fun s:ℝ=>h p (s:Period)) t)∧
      (∀ p∈ O,h p=0→ K p=0→ e p=0→ U p=0):=by
  obtain ⟨U,D,hUs,hDs,hU0,hUd,hp,hf,hH,hz,_⟩:=
    Zgq O hO S Y C X₀ hY hC hX₀ hdet hPY hPC hPX V hVmem hV q hq hqpos hcircle h K e hhs hKs hes hmh hmK hme
  exact ⟨U,D,hUs,hDs,hU0,hUd,hp,hf,hH,hz⟩
end SR.zeH
end
section
open scoped ContDiff Topology
namespace SR.zeH
open zaR zeT
open zha (ziT)
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma zVQ {O:Set A} (hO:IsOpen O) {Y U:A→ E}
    {H:A→ ℝ} {p v:A} (hp:p∈ O) {C:E} {j:ℝ}
    (hY:DifferentiableAt ℝ Y p) (hU:DifferentiableAt ℝ U p)
    (hH:DifferentiableAt ℝ H p) (he: ∀ q∈ O,inner ℝ (Y q) (U q)=H q)
    (hC:fderiv ℝ Y p v=C)
    (hK:inner ℝ C (U p)=fderiv ℝ H p v - j):
    inner ℝ (Y p) (fderiv ℝ U p v)=j:=by
  have hd:=hY.hasFDerivAt.inner ℝ hU.hasFDerivAt
  have hid:(fun q=>inner ℝ (Y q) (U q))=ᶠ[𝓝 p] H:=by
    filter_upwards [hO.mem_nhds hp] with q hq
    exact he q hq
  have hv:=congrArg (fun L:A→L[ℝ] ℝ=>L v)
    ((hd.congr_of_eventuallyEq hid.symm).unique hH.hasFDerivAt)
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply] at hv
  rw [hC] at hv
  linarith
public def zzM (v:A) (Y C X₀:A→ E) (V:A→ C(Period,E))
    (q:A→ ℝ) (h j e:A→ C(Period,ℝ)) (z:A × ℝ):E:=
  JP.zyw (Y z.1) (C z.1) (X₀ z.1) (V z.1) (q z.1)
    (fun t=>h z.1 (t:Period))
    (fun t=>fderiv ℝ (fun p=>zbT.primitive
      (fun s:ℝ=>h p (s:Period)) t) z.1 v - j z.1 (t:Period))
    (fun t=>e z.1 (t:Period)) z.2
lemma Zgp (O:Set A) (hO:IsOpen O) (v:A) (S:A→ Submodule ℝ E) (Y C X₀:A→ E)
    (hY:ContDiffOn ℝ ∞ Y O) (hC:ContDiffOn ℝ ∞ C O) (hX₀:ContDiffOn ℝ ∞ X₀ O)
    (hYC: ∀ p∈ O,fderiv ℝ Y p v=C p)
    (hdet: ∀ p∈ O,gramDet (Y p) (C p)≠ 0)
    (hPY: ∀ p∈ O,∀ w,w∈ S p→ inner ℝ (Y p) w=0)
    (hPC: ∀ p∈ O,∀ w,w∈ S p→ inner ℝ (C p) w=0)
    (hPX: ∀ p∈ O,∀ w,w∈ S p→ inner ℝ (X₀ p) w=0)
    (V:A→ C(Period,E)) (hVmem: ∀ p∈ O,∀ t,V p t∈ S p)
    (hV:ContDiffOn ℝ ∞ (fun z:A × ℝ=>V z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (q:A→ ℝ) (hq:ContDiffOn ℝ ∞ q O) (hqpos: ∀ p∈ O,0 < q p)
    (hcircle: ∀ p∈ O,∀ t,inner ℝ (V p t) (V p t)=q p)
    (h j e:A→ C(Period,ℝ))
    (hhs:ContDiffOn ℝ ∞ (fun z:A × ℝ=>h z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hjs:ContDiffOn ℝ ∞ (fun z:A × ℝ=>j z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hes:ContDiffOn ℝ ∞ (fun z:A × ℝ=>e z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hmh: ∀ p∈ O,average (h p)=0) (hmj: ∀ p∈ O,average (j p)=0)
    (hme: ∀ p∈ O,average (e p)=0):
    ∃ U D:A→ C(Period,E),
      ContDiffOn ℝ ∞ (fun z:A × ℝ=>U z.1 (z.2:Period)) (O ×ˢ Set.univ)∧
      ContDiffOn ℝ ∞ (fun z:A × ℝ=>D z.1 (z.2:Period)) (O ×ˢ Set.univ)∧
      (∀ p∈ O,average (U p)=0)∧
      (∀ p∈ O,∀ (t:ℝ),HasDerivAt (fun s:ℝ=>U p (s:Period))
        (D p (t:Period)) t)∧
      (∀ p∈ O,∀ t,inner ℝ (Y p) (D p t)=h p t)∧
      (∀ p∈ O,∀ (t:ℝ),inner ℝ (Y p)
        (ziT (fun z:A × ℝ=>U z.1 (z.2:Period)) v (p,t))=j p (t:Period))∧
      (∀ p∈ O,fluctuation (fun t=>inner ℝ (X₀ p + V p t) (D p t))=e p)∧
      (∀ Z:Set A,IsOpen Z→ Z ⊆ O→ (∀ p∈ Z,h p=0)→
        (∀ p∈ Z,j p=0)→ (∀ p∈ Z,e p=0)→ ∀ p∈ Z,U p=0)∧
      (∀ p∈ O,∀ t:ℝ,U p (t:Period)=zzM v Y C X₀ V q h j e (p,t)):=by
  let H:=zm9 h O hO hhs hmh
  have hHs:ContDiffOn ℝ ∞ (fun z:A × ℝ=>H z.1 (z.2:Period)) (O ×ˢ Set.univ):=
    zFS h O hO hhs hmh
  have hH0: ∀ p∈ O,average (H p)=0:=fun p hp=>zFR h O hO hhs hmh hp
  let Hᵥ:=slowOn H O hO hHs v
  have hHᵥs:ContDiffOn ℝ ∞ (fun z:A × ℝ=>Hᵥ z.1 (z.2:Period)) (O ×ˢ Set.univ):=
    ZfU H O hO hHs v
  let K:A→ C(Period,ℝ):=fun p=>Hᵥ p - j p
  have hKs:ContDiffOn ℝ ∞ (fun z:A × ℝ=>K z.1 (z.2:Period)) (O ×ˢ Set.univ):=hHᵥs.sub hjs
  have hK0 (p:A) (hp:p∈ O):average (K p)=0:=by
    have hv0:average (Hᵥ p)=0:=ZfT H O hO hHs hH0 v hp
    change average (fun t=>Hᵥ p t - j p t)=0
    rw [znA (f:=Hᵥ p) (g:=j p) (Hᵥ p).continuous (j p).continuous,
      hv0,hmj p hp,sub_self]
  obtain ⟨U,D,hUs,hDs,hU0,hUd,hpair,hfluc,hUH,hzero,hformula⟩:=
    Zgq O hO S Y C X₀ hY hC hX₀ hdet hPY hPC hPX V hVmem hV
      q hq hqpos hcircle h K e hhs hKs hes hmh hK0 hme
  refine ⟨U,D,hUs,hDs,hU0,hUd,fun p hp t=>(hpair p hp t).2,?_,hfluc,?_,?_⟩
  · intro p hp t
    have hUt:ContDiffAt ℝ ∞ (fun q=>U q (t:Period)) p:=
      (hUs.contDiffAt ((hO.prod isOpen_univ).mem_nhds ⟨hp,Set.mem_univ t⟩)).comp p
        (contDiff_id.prodMk contDiff_const).contDiffAt
    have hHt:ContDiffAt ℝ ∞ (fun q=>H q (t:Period)) p:=
      (hHs.contDiffAt ((hO.prod isOpen_univ).mem_nhds ⟨hp,Set.mem_univ t⟩)).comp p
        (contDiff_id.prodMk contDiff_const).contDiffAt
    have he: ∀ q∈ O,inner ℝ (Y q) (U q (t:Period))=H q (t:Period):=by
      intro q hq
      exact (hUH q hq t).trans (zog h O hO hhs hmh hq t).symm
    have hK:inner ℝ (C p) (U p (t:Period))=
        fderiv ℝ (fun q=>H q (t:Period)) p v - j p (t:Period):=by
      rw [zeT.ziL hO hHs hp]
      have hk:=(hpair p hp (t:Period)).1
      change inner ℝ (C p) (U p (t:Period))=Hᵥ p (t:Period) - j p (t:Period) at hk
      rw [zBD H O hO hHs v hp] at hk
      exact hk
    have hd:=zVQ hO hp
      ((hY.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp))
      (hUt.differentiableAt (by simp)) (hHt.differentiableAt (by simp)) he (hYC p hp) hK
    rwa [zeT.ziL hO hUs hp] at hd
  · intro Z hZ hZO hhZ hjZ heZ p hp
    have hHZ: ∀ q∈ Z,H q=0:=
      fun q hq=>zFT h O hO hhs hmh (hZO hq) (hhZ q hq)
    have hHvp:Hᵥ p=0:=ZfV H O hO hHs hZ hHZ v (hZO hp) hp
    have hKp:K p=0:=by
      change Hᵥ p - j p=0
      rw [hHvp,hjZ p hp,sub_self]
    exact hzero p (hZO hp) (hhZ p hp) hKp (heZ p hp)
  · intro p hp t
    have hK:(fun s:ℝ=>K p (s:Period))=fun s:ℝ=>
        fderiv ℝ (fun q=>zbT.primitive (fun u:ℝ=>h q (u:Period)) s)
          p v - j p (s:Period):=by
      funext s
      change Hᵥ p (s:Period) - j p (s:Period)=_
      rw [zBD H O hO hHs v hp,← ziL hO hHs hp]
      have heq:(fun q=>H q (s:Period))=ᶠ[𝓝 p]
          (fun q=>zbT.primitive (fun u:ℝ=>h q (u:Period)) s):=by
        filter_upwards [hO.mem_nhds hp] with q hq
        exact zog h O hO hhs hmh hq s
      rw [heq.fderiv_eq]
    rw [hformula p hp t,hK]
    rfl
lemma ZSc (O:Set A) (hO:IsOpen O) (v:A) (S:A→ Submodule ℝ E) (Y C X₀:A→ E)
    (hY:ContDiffOn ℝ ∞ Y O) (hC:ContDiffOn ℝ ∞ C O) (hX₀:ContDiffOn ℝ ∞ X₀ O)
    (hYC: ∀ p∈ O,fderiv ℝ Y p v=C p)
    (hdet: ∀ p∈ O,gramDet (Y p) (C p)≠ 0)
    (hPY: ∀ p∈ O,∀ w,w∈ S p→ inner ℝ (Y p) w=0)
    (hPC: ∀ p∈ O,∀ w,w∈ S p→ inner ℝ (C p) w=0)
    (hPX: ∀ p∈ O,∀ w,w∈ S p→ inner ℝ (X₀ p) w=0)
    (V:A→ C(Period,E)) (hVmem: ∀ p∈ O,∀ t,V p t∈ S p)
    (hV:ContDiffOn ℝ ∞ (fun z:A × ℝ=>V z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (q:A→ ℝ) (hq:ContDiffOn ℝ ∞ q O) (hqpos: ∀ p∈ O,0 < q p)
    (hcircle: ∀ p∈ O,∀ t,inner ℝ (V p t) (V p t)=q p)
    (h j e:A→ C(Period,ℝ))
    (hhs:ContDiffOn ℝ ∞ (fun z:A × ℝ=>h z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hjs:ContDiffOn ℝ ∞ (fun z:A × ℝ=>j z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hes:ContDiffOn ℝ ∞ (fun z:A × ℝ=>e z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hmh: ∀ p∈ O,average (h p)=0) (hmj: ∀ p∈ O,average (j p)=0)
    (hme: ∀ p∈ O,average (e p)=0):
    ∃ U D:A→ C(Period,E),
      ContDiffOn ℝ ∞ (fun z:A × ℝ=>U z.1 (z.2:Period)) (O ×ˢ Set.univ)∧
      ContDiffOn ℝ ∞ (fun z:A × ℝ=>D z.1 (z.2:Period)) (O ×ˢ Set.univ)∧
      (∀ p∈ O,average (U p)=0)∧
      (∀ p∈ O,∀ (t:ℝ),HasDerivAt (fun s:ℝ=>U p (s:Period))
        (D p (t:Period)) t)∧
      (∀ p∈ O,∀ t,inner ℝ (Y p) (D p t)=h p t)∧
      (∀ p∈ O,∀ (t:ℝ),inner ℝ (Y p)
        (ziT (fun z:A × ℝ=>U z.1 (z.2:Period)) v (p,t))=j p (t:Period))∧
      (∀ p∈ O,fluctuation (fun t=>inner ℝ (X₀ p + V p t) (D p t))=e p)∧
      (∀ Z:Set A,IsOpen Z→ Z ⊆ O→ (∀ p∈ Z,h p=0)→
        (∀ p∈ Z,j p=0)→ (∀ p∈ Z,e p=0)→ ∀ p∈ Z,U p=0):=by
  obtain ⟨U,D,hUs,hDs,hU0,hUd,hYd,hYs,hX,hz,_⟩:=
    Zgp O hO v S Y C X₀ hY hC hX₀ hYC hdet hPY hPC hPX V hVmem hV q hq hqpos hcircle h j e hhs hjs hes hmh hmj hme
  exact ⟨U,D,hUs,hDs,hU0,hUd,hYd,hYs,hX,hz⟩
end SR.zeH
end
section
open scoped ContDiff
namespace SR.zbm
open zaR zeT
variable {A:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable (O:TopologicalSpace.Opens A) (E:Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def zu9:Submodule ℝ (A→ C(Period,E)) where
  carrier:={F | ContDiffOn ℝ ∞ (fun z:A × ℝ=>F z.1 (z.2:Period))
    ((O:Set A) ×ˢ Set.univ)∧ ∀ p,p ∉ O→ F p=0}
  zero_mem':=⟨contDiffOn_const,fun _ _=>rfl⟩
  add_mem':=by
    rintro F G ⟨hF,hF0⟩ ⟨hG,hG0⟩
    exact ⟨hF.add hG,fun p hp=>by change F p + G p=0; rw [hF0 p hp,hG0 p hp,add_zero]⟩
  smul_mem':=by
    rintro c F ⟨hF,hF0⟩
    exact ⟨contDiffOn_const.smul hF,fun p hp=>by change c • F p=0; rw [hF0 p hp,smul_zero]⟩
public def Family:= ↥(zu9 O E)
public instance:AddCommGroup (Family O E):=inferInstanceAs (AddCommGroup ↥(zu9 O E))
public instance:Module ℝ (Family O E):=inferInstanceAs (Module ℝ ↥(zu9 O E))
variable {O E}
namespace Family
public def val (F:Family O E):A→ C(Period,E):=F.1
lemma smooth (F:Family O E):
    ContDiffOn ℝ ∞ (fun z:A × ℝ=>F.val z.1 (z.2:Period))
      ((O:Set A) ×ˢ Set.univ):=F.2.1
lemma outside (F:Family O E) {p:A} (hp:p ∉ O):F.val p=0:=F.2.2 p hp
lemma ext {F G:Family O E} (h: ∀ p∈ O,∀ t,F.val p t=G.val p t):F=G:=by
  apply Subtype.ext
  funext p
  by_cases hp:p∈ O
  · exact ContinuousMap.ext (h p hp)
  · exact (F.outside hp).trans (G.outside hp).symm
@[simp] lemma zero_apply (p:A) (t:Period):(0:Family O E).val p t=0:=rfl
@[simp] lemma add_apply (F G:Family O E) (p:A) (t:Period):
    (F + G).val p t=F.val p t + G.val p t:=rfl
@[simp] lemma sub_apply (F G:Family O E) (p:A) (t:Period):
    (F - G).val p t=F.val p t - G.val p t:=rfl
@[simp] lemma neg_apply (F:Family O E) (p:A) (t:Period):
    (-F).val p t= -F.val p t:=rfl
@[simp] lemma smul_apply (c:ℝ) (F:Family O E) (p:A) (t:Period):
    (c • F).val p t=c • F.val p t:=rfl
@[simp] lemma sum_apply {ι:Type*} (s:Finset ι) (F:ι→ Family O E)
    (p:A) (t:Period):(∑ i∈ s,F i).val p t= ∑ i∈ s,(F i).val p t:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s hi ih=>simp [hi,ih]
public def ofLocal (F:A→ C(Period,E))
    (hF:ContDiffOn ℝ ∞ (fun z:A × ℝ=>F z.1 (z.2:Period)) ((O:Set A) ×ˢ Set.univ)):
    Family O E:=
  ⟨zpJ (fun z:A × ℝ=>F z.1 (z.2:Period)) O O.isOpen hF
      (fun p _=>zha.zsC F p),
    zyE _ _ _ _ _,fun p hp=>by simp [zpJ,hp]⟩
@[simp] lemma zj2 (F:A→ C(Period,E))
    (hF:ContDiffOn ℝ ∞ (fun z:A × ℝ=>F z.1 (z.2:Period)) ((O:Set A) ×ˢ Set.univ))
    {p:A} (hp:p∈ O) (t:Period):(ofLocal F hF).val p t=F p t:=by
  refine Quotient.inductionOn' t ?_
  intro x
  exact ztu _ _ _ _ _ hp x
public def angle (F:Family O E):Family O E:=
  ofLocal (angleOn F.val O O.isOpen F.smooth) (zRe _ _ _ _)
public def slow (F:Family O E) (v:A):Family O E:=
  ofLocal (slowOn F.val O O.isOpen F.smooth v) (ZfU _ _ _ _ _)
lemma zji (F:Family O E) {p:A} (hp:p∈ O) (t:ℝ):
    HasDerivAt (fun s:ℝ=>F.val p (s:Period)) (F.angle.val p (t:Period)) t:=by
  rw [angle,zj2 _ _ hp]
  exact zCv F.val O O.isOpen F.smooth hp t
@[simp] lemma zmj (F:Family O E) (v:A) {p:A} (hp:p∈ O) (t:ℝ):
    (F.slow v).val p (t:Period)=
      zha.ziT (fun z:A × ℝ=>F.val z.1 (z.2:Period)) v (p,t):=by
  rw [slow,zj2 _ _ hp,zBD _ _ _ _ _ hp]
public def inner (F G:Family O E):Family O ℝ:=
  ⟨fun p=>⟨fun t=>Inner.inner ℝ (F.val p t) (G.val p t),
      (F.val p).continuous.inner (G.val p).continuous⟩,
    F.smooth.inner ℝ G.smooth,fun p hp=>by ext t; simp [F.outside hp,G.outside hp]⟩
@[simp] lemma inner_apply (F G:Family O E) (p:A) (t:Period):
    (F.inner G).val p t=Inner.inner ℝ (F.val p t) (G.val p t):=rfl
public def constant (f:A→ E) (hf:ContDiffOn ℝ ∞ f O):Family O E:=
  ofLocal (fun p=>ContinuousMap.const Period (f p))
    (hf.comp contDiffOn_fst (fun _ hz=>hz.1))
@[simp] lemma zjp (f:A→ E) (hf:ContDiffOn ℝ ∞ f O)
    {p:A} (hp:p∈ O) (t:Period):(constant f hf).val p t=f p:=
  zj2 _ _ hp t
variable [FiniteDimensional ℝ A] [CompleteSpace E]
public def primitive (F:Family O E) (hm: ∀ p∈ O,average (F.val p)=0):Family O E:=
  ofLocal (zm9 F.val O O.isOpen F.smooth hm) (zFS _ _ _ _ _)
lemma Zdl (F:Family O E) (hm: ∀ p∈ O,average (F.val p)=0):
    (F.primitive hm).angle=F:=by
  apply ext; intro p hp t
  refine Quotient.inductionOn' t ?_
  intro x
  have hd:=(F.primitive hm).zji hp x
  have he:(fun s:ℝ=>(F.primitive hm).val p (s:Period))=
      fun s:ℝ=>zm9 F.val O O.isOpen F.smooth hm p (s:Period):=by
    funext s
    exact zj2 _ _ hp _
  rw [he] at hd
  exact hd.unique (zNJ _ _ _ _ _ hp x)
lemma zuS (F:Family O E) (hm: ∀ p∈ O,average (F.val p)=0)
    {p:A} (hp:p∈ O):average ((F.primitive hm).val p)=0:=by
  have he:(F.primitive hm).val p=zm9 F.val O O.isOpen F.smooth hm p:=by
    ext t
    exact zj2 _ _ hp t
  rw [he]
  exact zFR _ _ _ _ _ hp
omit [CompleteSpace E] in
lemma ZRm (F:Family O E) (hm: ∀ p∈ O,average (F.val p)=0)
    (v:A) {p:A} (hp:p∈ O):average ((F.slow v).val p)=0:=by
  have he:(F.slow v).val p=slowOn F.val O O.isOpen F.smooth v p:=by
    ext t
    exact zj2 _ _ hp t
  rw [he]
  exact ZfT _ _ _ _ hm v hp
end Family
end SR.zbm
end
section
open scoped ContDiff
namespace SR.zbm.Family
open zaR zha
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {O:TopologicalSpace.Opens A}
lemma ztp (F:Family O E) {p:A} (hp:p∈ O) (t:ℝ):
    F.angle.val p (t:Period)=
      zhZ (fun z:A × ℝ=>F.val z.1 (z.2:Period)) (p,t):=by
  rw [angle,zj2 _ _ hp]
  exact zeT.ztu _ _ _ _ _ hp t
public def zbc (U:Family O E) (ℓ:A→L[ℝ] ℝ) (z:ℝ) (p:A):E:=
  U.val p ((ℓ p / z:ℝ):Period)
lemma zlX (U:Family O E) (ℓ:A→L[ℝ] ℝ) (z:ℝ):
    ContDiffOn ℝ ∞ (U.zbc ℓ z) O:=
  U.smooth.comp (contDiffOn_id.prodMk (ℓ.contDiff.div_const z).contDiffOn)
    (fun _ hp=>⟨hp,Set.mem_univ _⟩)
lemma zEb (U:Family O E) (ℓ:A→L[ℝ] ℝ) (z:ℝ)
    {p:A} (hp:p∈ O) (v:A):
    fderiv ℝ (U.zbc ℓ z) p v=
      (U.slow v).val p ((ℓ p / z:ℝ):Period) +
        (ℓ v / z) • U.angle.val p ((ℓ p / z:ℝ):Period):=by
  let T:A→L[ℝ] A × ℝ:=(ContinuousLinearMap.id ℝ A).prod (z⁻¹ • ℓ)
  have hT (p:A):T p=(p,ℓ p / z):=by simp [T,div_eq_mul_inv,mul_comm]
  have hEq:U.zbc ℓ z=
      (fun w:A × ℝ=>U.val w.1 (w.2:Period)) ∘ T:=by
    funext p
    simp only [Function.comp_apply,hT,zbc]
  have hd:DifferentiableAt ℝ (fun w:A × ℝ=>U.val w.1 (w.2:Period)) (T p):=by
    rw [hT]
    exact (U.smooth.contDiffAt ((O.isOpen.prod isOpen_univ).mem_nhds
      ⟨hp,Set.mem_univ _⟩)).differentiableAt (by simp)
  rw [hEq,fderiv_comp p hd T.differentiableAt]
  simp only [ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply,hT]
  change fderiv ℝ (fun w:A × ℝ=>U.val w.1 (w.2:Period)) (p,ℓ p / z) (v,ℓ v / z)=_
  have hv:(v,ℓ v / z)=(v,0) + (ℓ v / z) • ((0:A),(1:ℝ)):=by simp
  rw [hv,map_add,map_smul,zmj _ _ hp,ztp _ hp]
  rfl
end SR.zbm.Family
end
section
open scoped ContDiff BigOperators
namespace SR.zbm
open zaR
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {O:TopologicalSpace.Opens A}
public def zbp (F:A→ E) (U:ℕ→ Family O E) (ℓ:A→L[ℝ] ℝ)
    (L:ℕ) (z:ℝ) (p:A):E:=
  F p + ∑ i∈ Finset.range L,z ^ (i + 1) • (U i).zbc ℓ z p
lemma zK5 {F:A→ E} (hF:ContDiffOn ℝ ∞ F O)
    (U:ℕ→ Family O E) (ℓ:A→L[ℝ] ℝ) (L:ℕ) (z:ℝ):
    ContDiffOn ℝ ∞ (zbp F U ℓ L z) O:=
  hF.add (ContDiffOn.sum fun i _=>contDiffOn_const.smul ((U i).zlX ℓ z))
lemma zK4 {F:A→ E} (hF:ContDiffOn ℝ ∞ F O)
    (U:ℕ→ Family O E) (ℓ:A→L[ℝ] ℝ) (L:ℕ) (z:ℝ) {p:A} (hp:p∈ O) (v:A):
    fderiv ℝ (zbp F U ℓ L z) p v=fderiv ℝ F p v +
      ∑ i∈ Finset.range L,z ^ (i + 1) •
        (((U i).slow v).val p ((ℓ p / z:ℝ):Period) +
          (ℓ v / z) • (U i).angle.val p ((ℓ p / z:ℝ):Period)):=by
  have hd (i:ℕ):DifferentiableAt ℝ ((U i).zbc ℓ z) p:=
    (((U i).zlX ℓ z).contDiffAt (O.isOpen.mem_nhds hp)).differentiableAt (by simp)
  have hterm (i:ℕ):DifferentiableAt ℝ
      (fun q=>z ^ (i + 1) • (U i).zbc ℓ z q) p:=(hd i).const_smul _
  have hsum:DifferentiableAt ℝ
      (fun q=> ∑ i∈ Finset.range L,z ^ (i + 1) • (U i).zbc ℓ z q) p:=
    DifferentiableAt.fun_sum (fun i _=>hterm i)
  unfold zbp
  rw [fderiv_fun_add ((hF.contDiffAt (O.isOpen.mem_nhds hp)).differentiableAt (by simp)) hsum]
  rw [fderiv_fun_sum (fun i _=>hterm i)]
  simp only [add_apply,sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [fderiv_fun_const_smul (hd i),smul_apply,
    Family.zEb _ _ _ hp]
end SR.zbm
end
section
namespace SR.zbm.Family
open zaR zeT
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {O:TopologicalSpace.Opens A} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma inner_add_left (F G H:Family O E):(F + G).inner H=F.inner H + G.inner H:=by
  apply ext; intro p hp t
  simp only [inner_apply,add_apply,_root_.inner_add_left]
lemma inner_add_right (F G H:Family O E):F.inner (G + H)=F.inner G + F.inner H:=by
  apply ext; intro p hp t
  simp only [inner_apply,add_apply,_root_.inner_add_right]
lemma Zkw (F:Family O E) {p:A} (hp:p∈ O) (hz:F.val p=0):
    F.angle.val p=0:=by
  ext t
  refine Quotient.inductionOn' t ?_
  intro x
  have hd:=F.zji hp x
  rw [hz] at hd
  exact hd.unique (hasDerivAt_const x 0)
lemma zxO (F:Family O E) {Z:Set A} (hZ:IsOpen Z)
    (hz: ∀ p∈ Z,F.val p=0) (v:A) {p:A} (hp:p∈ O) (hpZ:p∈ Z):
    (F.slow v).val p=0:=by
  have he:(F.slow v).val p=slowOn F.val O O.isOpen F.smooth v p:=by
    ext t
    exact zj2 _ _ hp _
  rw [he]
  exact ZfV _ _ _ _ hZ hz v hp hpZ
variable [FiniteDimensional ℝ A] [CompleteSpace E]
public def zte (F:Family O E):Family O E:=
  constant (fun p=>average (F.val p)) (zy1 O.isOpen F.smooth)
@[simp] lemma zvp (F:Family O E) (p:A) (t:Period):
    F.zte.val p t=average (F.val p):=by
  by_cases hp:p∈ O
  · exact zjp _ _ hp t
  · rw [F.zte.outside hp,F.outside hp]
    change (0:E)=average (fun _=>(0:E))
    rw [average_const]
lemma zRT (F:Family O E) (p:A):
    average ((F - F.zte).val p)=0:=by
  change average (fun t=>F.val p t - F.zte.val p t)=0
  simp only [zvp]
  rw [znA (F.val p).continuous continuous_const,average_const,sub_self]
lemma ZLS (F:Family O E) (hm: ∀ p∈ O,average (F.val p)=0)
    {p:A} (hp:p∈ O) (hz:F.val p=0):(F.primitive hm).val p=0:=by
  have he:(F.primitive hm).val p=zm9 F.val O O.isOpen F.smooth hm p:=by
    ext t
    exact zj2 _ _ hp _
  rw [he]
  exact zFT _ _ _ _ _ hp hz
lemma ZLN (F:Family O E) (hm: ∀ p∈ O,average (F.val p)=0)
    [FiniteDimensional ℝ E] (S:A→ Submodule ℝ E)
    (hS: ∀ p∈ O,∀ t,F.val p t∈ S p) {p:A} (hp:p∈ O) (t:Period):
    (F.primitive hm).val p t∈ S p:=by
  rw [primitive,zj2 _ _ hp]
  refine Quotient.inductionOn' t ?_
  intro x
  rw [zog _ _ _ _ _ hp]
  exact zbT.zFW (S p)
    ((F.val p).continuous.comp (AddCircle.continuous_mk' 1)) (fun s=>hS p hp (s:Period)) x
end SR.zbm.Family
namespace SR.zbm.Family
open zaR
variable {A:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] {O:TopologicalSpace.Opens A}
public def mean (F:Family O ℝ):Family O ℝ:=F.zte
public def fluct (F:Family O ℝ):Family O ℝ:=F - F.mean
@[simp] lemma zus (F:Family O ℝ) (p:A) (t:Period):
    F.mean.val p t=average (F.val p):=zvp F p t
@[simp] lemma zoV (F:Family O ℝ) (p:A) (t:Period):
    F.fluct.val p t=fluctuation (F.val p) t:=by
  simp only [fluct,sub_apply,zus,fluctuation]
lemma zzH (F:Family O ℝ) (p:A):average (F.fluct.val p)=0:=by
  change average (fun t=>F.fluct.val p t)=0
  simp only [zoV]
  exact zeH.zCB (F.val p).continuous
lemma zMg (F G:Family O ℝ):(F + G).mean=F.mean + G.mean:=by
  apply ext; intro p hp t
  simp only [zus,add_apply]
  exact zlM (F.val p).continuous (G.val p).continuous
lemma zMj (c:ℝ) (F:Family O ℝ):(c • F).mean=c • F.mean:=by
  apply ext; intro p hp t
  simp only [zus,smul_apply]
  exact zpH c (F.val p)
lemma ZEK (F:Family O ℝ):F.mean.mean=F.mean:=by
  apply ext; intro p hp t
  simp only [zus]
  change average (fun s=>F.mean.val p s)=average (F.val p)
  simp only [zus]
  exact average_const (average (F.val p))
lemma zt4 (F G:Family O ℝ):(F + G).fluct=F.fluct + G.fluct:=by
  simp only [fluct,zMg]
  abel
lemma zqc (c:ℝ) (F:Family O ℝ):(c • F).fluct=c • F.fluct:=by
  simp only [fluct,zMj,smul_sub]
lemma zzG (F:Family O ℝ):F.fluct.fluct=F.fluct:=by
  have hm:F.fluct.mean=0:=by
    apply ext; intro p hp t
    simpa only [zus,zero_apply] using F.zzH p
  rw [fluct,hm,sub_zero]
lemma zXw (F:Family O ℝ) {p:A} (hz:F.val p=0):F.fluct.val p=0:=by
  ext t
  simp only [zoV,fluctuation,hz]
  change (0:ℝ) - average (fun _=>(0:ℝ))=0
  rw [average_const,sub_self]
end SR.zbm.Family
end
section
open scoped ContDiff Topology
namespace SR.zbm
open zaR zeT
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {O:TopologicalSpace.Opens A}
public structure Geometry (O:TopologicalSpace.Opens A) (v:A) where
  plane:A→ Submodule ℝ E
  Y:A→ E
  C:A→ E
  X₀:A→ E
  smoothY:ContDiffOn ℝ ∞ Y O
  smoothC:ContDiffOn ℝ ∞ C O
  smoothX₀:ContDiffOn ℝ ∞ X₀ O
  derivativeY: ∀ p∈ O,fderiv ℝ Y p v=C p
  gram_ne: ∀ p∈ O,zeH.gramDet (Y p) (C p)≠ 0
  perpY: ∀ p∈ O,∀ w,w∈ plane p→ inner ℝ (Y p) w=0
  perpC: ∀ p∈ O,∀ w,w∈ plane p→ inner ℝ (C p) w=0
  perpX₀: ∀ p∈ O,∀ w,w∈ plane p→ inner ℝ (X₀ p) w=0
  V:Family O E
  V_mem: ∀ p∈ O,∀ t,V.val p t∈ plane p
  q:A→ ℝ
  smoothq:ContDiffOn ℝ ∞ q O
  q_pos: ∀ p∈ O,0 < q p
  circle: ∀ p∈ O,∀ t,inner ℝ (V.val p t) (V.val p t)=q p
namespace Geometry
variable {v:A} (g:Geometry (E:=E) O v)
public def longitudinal:Family O E:=Family.constant g.X₀ g.smoothX₀ + g.V
public def transverse:Family O E:=Family.constant g.Y g.smoothY
lemma Zw9 (h j e:Family O ℝ)
    (hh: ∀ p∈ O,average (h.val p)=0) (hj: ∀ p∈ O,average (j.val p)=0)
    (he: ∀ p∈ O,average (e.val p)=0):
    ∃ U:Family O E,(∀ p∈ O,average (U.val p)=0)∧
      g.transverse.inner U.angle=h∧
      g.transverse.inner (U.slow v)=j∧
      (g.longitudinal.inner U.angle).fluct=e∧
      (∀ Z:Set A,IsOpen Z→ Z ⊆ O→ (∀ p∈ Z,h.val p=0)→
        (∀ p∈ Z,j.val p=0)→ (∀ p∈ Z,e.val p=0)→ ∀ p∈ Z,U.val p=0):=by
  obtain ⟨U,D,hUs,_,hU0,hUd,hYd,hYs,hX,hzero⟩:=
    zeH.ZSc O O.isOpen v g.plane g.Y g.C g.X₀
      g.smoothY g.smoothC g.smoothX₀ g.derivativeY g.gram_ne
      g.perpY g.perpC g.perpX₀ g.V.val g.V_mem g.V.smooth
      g.q g.smoothq g.q_pos g.circle h.val j.val e.val h.smooth j.smooth e.smooth hh hj he
  let U':Family O E:=Family.ofLocal U hUs
  have hval (p:A) (hp:p∈ O):U'.val p=U p:=by
    ext t
    exact Family.zj2 U hUs hp t
  have hangle (p:A) (hp:p∈ O) (t:Period):U'.angle.val p t=D p t:=by
    refine Quotient.inductionOn' t ?_
    intro x
    have hd:=U'.zji hp x
    simp only [hval p hp] at hd
    exact hd.unique (hUd p hp x)
  refine ⟨U',?_,?_,?_,?_,?_⟩
  · intro p hp
    rw [hval p hp]
    exact hU0 p hp
  · apply Family.ext; intro p hp t
    simp only [Family.inner_apply,transverse,Family.zjp _ _ hp,hangle p hp]
    exact hYd p hp t
  · apply Family.ext; intro p hp t
    refine Quotient.inductionOn' t ?_
    intro x
    simp only [Family.inner_apply,transverse,Family.zjp _ _ hp,Family.zmj _ _ hp]
    rw [← ziL O.isOpen U'.smooth hp]
    have hv:(fun q=>U'.val q (x:Period))=ᶠ[𝓝 p] fun q=>U q (x:Period):=by
      filter_upwards [O.isOpen.mem_nhds hp] with q hq
      rw [hval q hq]
    rw [hv.fderiv_eq,ziL O.isOpen hUs hp]
    exact hYs p hp x
  · apply Family.ext; intro p hp t
    have hinner:(g.longitudinal.inner U'.angle).val p=
        ⟨fun t=>inner ℝ (g.X₀ p + g.V.val p t) (D p t),
          (continuous_const.add (g.V.val p).continuous).inner (D p).continuous⟩:=by
      ext s
      simp only [Family.inner_apply,longitudinal,Family.add_apply,Family.zjp _ _ hp,hangle p hp]
      rfl
    simp only [Family.zoV,fluctuation,hinner]
    exact congrFun (hX p hp) t
  · intro Z hZ hZO hhZ hjZ heZ p hp
    rw [hval p (hZO hp)]
    exact hzero Z hZ hZO hhZ hjZ heZ p hp
lemma Zv0 (b c d:Family O ℝ):
    ∃ U:Family O E,(∀ p∈ O,average (U.val p)=0)∧
      (g.transverse.inner U.angle + b).fluct=0∧
      (g.longitudinal.inner U.angle + c).fluct=0∧
      ((2:ℝ) • g.transverse.inner (U.slow v) + d).fluct=0∧
      (∀ Z:Set A,IsOpen Z→ Z ⊆ O→ (∀ p∈ Z,b.val p=0)→
        (∀ p∈ Z,c.val p=0)→ (∀ p∈ Z,d.val p=0)→ ∀ p∈ Z,U.val p=0):=by
  have hs (a:ℝ) (f:Family O ℝ) (p:A) (_:p∈ O):
      average ((a • f.fluct).val p)=0:=by
    change average (fun t=>a • f.fluct.val p t)=0
    rw [zpH,f.zzH,smul_zero]
  obtain ⟨U,hU0,hY,hS,hX,hzero⟩:=g.Zw9
    ((-1:ℝ) • b.fluct) ((-1 / 2:ℝ) • d.fluct) ((-1:ℝ) • c.fluct)
    (hs _ _) (hs _ _) (hs _ _)
  refine ⟨U,hU0,?_,?_,?_,?_⟩
  · rw [Family.zt4,hY,Family.zqc,Family.zzG]
    module
  · rw [Family.zt4,hX]
    module
  · rw [Family.zt4,Family.zqc,hS,Family.zqc,Family.zzG]
    module
  · intro Z hZ hZO hb hc hd
    have hz (a:ℝ) (f:Family O ℝ) (hf: ∀ p∈ Z,f.val p=0):
        ∀ p∈ Z,(a • f.fluct).val p=0:=by
      intro p hp
      change a • f.fluct.val p=0
      rw [f.zXw (hf p hp),smul_zero]
    exact hzero Z hZ hZO (hz _ _ hb) (hz _ _ hd) (hz _ _ hc)
end Geometry
end SR.zbm
end
section
open scoped BigOperators
namespace SR.zbm
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {O:TopologicalSpace.Opens A}
public def zgd (dx:A) (U:ℕ→ Family O E) (i:ℕ):Family O E:=
  (U (i - 1)).slow dx + (U i).angle
public def zeG (dy:A) (U:ℕ→ Family O E) (i:ℕ):Family O E:=
  (U (i - 1)).slow dy
public def zjI (dx:A) (U:ℕ→ Family O E) (r:ℕ):Family O ℝ:=
  ∑ i∈ Finset.Ico 1 r,(zgd dx U i).inner (zgd dx U (r - i))
public def zkl (dx dy:A) (U:ℕ→ Family O E) (r:ℕ):Family O ℝ:=
  ∑ i∈ Finset.Ico 1 r,(zgd dx U i).inner (zeG dy U (r - i))
public def zhW (dy:A) (U:ℕ→ Family O E) (r:ℕ):Family O ℝ:=
  ∑ i∈ Finset.Ico 1 r,(zeG dy U i).inner (zeG dy U (r - i))
namespace Geometry
variable {dy:A} (g:Geometry (E:=E) O dy)
public def zfB (dx:A) (U:ℕ→ Family O E) (r:ℕ):Family O ℝ:=
  (2:ℝ) • g.longitudinal.inner (zgd dx U r) + zjI dx U r
public def zfs (dx:A) (U:ℕ→ Family O E) (r:ℕ):Family O ℝ:=
  g.longitudinal.inner (zeG dy U r) +
  g.transverse.inner (zgd dx U r) + zkl dx dy U r
public def zdT (U:ℕ→ Family O E) (r:ℕ):Family O ℝ:=
  (2:ℝ) • g.transverse.inner (zeG dy U r) + zhW dy U r
end Geometry
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma zCe {dx:A} {U W:ℕ→ Family O E} {i:ℕ}
    (h₁:U (i - 1)=W (i - 1)) (h₂:U i=W i):
    zgd dx U i=zgd dx W i:=by
  simp only [zgd,h₁,h₂]
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma zvz {dy:A} {U W:ℕ→ Family O E} {i:ℕ}
    (h:U (i - 1)=W (i - 1)):zeG dy U i=zeG dy W i:=by
  simp only [zeG,h]
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma zQC {dx:A} {U W:ℕ→ Family O E} {r:ℕ}
    (h: ∀ i < r,U i=W i):zjI dx U r=zjI dx W r:=by
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hi,hir⟩:=Finset.mem_Ico.mp hi
  rw [zCe (h _ (by omega)) (h _ hir),
    zCe (h _ (by omega)) (h _ (by omega))]
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma zQD {dx dy:A} {U W:ℕ→ Family O E} {r:ℕ}
    (h: ∀ i < r,U i=W i):zkl dx dy U r=zkl dx dy W r:=by
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hi,hir⟩:=Finset.mem_Ico.mp hi
  rw [zCe (h _ (by omega)) (h _ hir),
    zvz (h _ (by omega))]
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma zQH {dy:A} {U W:ℕ→ Family O E} {r:ℕ}
    (h: ∀ i < r - 1,U i=W i):zhW dy U r=zhW dy W r:=by
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hi,hir⟩:=Finset.mem_Ico.mp hi
  rw [zvz (h _ (by omega)),zvz (h _ (by omega))]
end SR.zbm
end
section
open scoped BigOperators
namespace SR.zbm
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {O:TopologicalSpace.Opens A}
variable {Z:Set A} (hO:IsOpen Z) (hZO:Z ⊆ O) (U:ℕ→ Family O E)
  (hU: ∀ i p,p∈ Z→ (U i).val p=0)
include hO hU hZO
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma Zjm (dx:A) (i:ℕ) {p:A} (hp:p∈ Z):
    (zgd dx U i).val p=0:=by
  have hs:=(U (i - 1)).zxO hO (hU (i - 1)) dx (hZO hp) hp
  have ha:=(U i).Zkw (hZO hp) (hU i p hp)
  ext t
  change ((U (i - 1)).slow dx).val p t + (U i).angle.val p t=0
  rw [hs,ha]
  simp only [ContinuousMap.zero_apply,add_zero]
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma zQE (dy:A) (i:ℕ) {p:A} (hp:p∈ Z):
    (zeG dy U i).val p=0:=
  (U (i - 1)).zxO hO (hU (i - 1)) dy (hZO hp) hp
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma Zjo (dx:A) (r:ℕ) {p:A} (hp:p∈ Z):
    (zjI dx U r).val p=0:=by
  ext t
  simp only [zjI,Family.sum_apply,Family.inner_apply]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Zjm hO hZO U hU dx i hp]
  exact inner_zero_left _
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma Zjq (dx dy:A) (r:ℕ) {p:A} (hp:p∈ Z):
    (zkl dx dy U r).val p=0:=by
  ext t
  simp only [zkl,Family.sum_apply,Family.inner_apply]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Zjm hO hZO U hU dx i hp]
  exact inner_zero_left _
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma Zjr (dy:A) (r:ℕ) {p:A} (hp:p∈ Z):
    (zhW dy U r).val p=0:=by
  ext t
  simp only [zhW,Family.sum_apply,Family.inner_apply]
  apply Finset.sum_eq_zero
  intro i hi
  rw [zQE hO hZO U hU dy i hp]
  exact inner_zero_left _
end SR.zbm
end
section
open scoped ContDiff
namespace SR.zbm
open zaR zeT
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {O:TopologicalSpace.Opens A}
namespace Geometry
variable {v:A} (g:Geometry (E:=E) O v)
public def initial:Family O E:=
  (g.V - g.V.zte).primitive (fun p _=>g.V.zRT p)
omit [FiniteDimensional ℝ E] in
lemma zYL {p:A} (hp:p∈ O):average (g.initial.val p)=0:=
  Family.zuS _ _ hp
omit [FiniteDimensional ℝ E] in
lemma zYF:g.initial.angle=g.V - g.V.zte:=
  Family.Zdl _ _
lemma zYM {p:A} (hp:p∈ O) (t:Period):g.initial.val p t∈ g.plane p:=by
  apply Family.ZLN _ _ _ _ hp
  intro q hq s
  simp only [Family.sub_apply,Family.zvp]
  exact (g.plane q).sub_mem (g.V_mem q hq s)
    (zCD (g.plane q) (g.V.val q).continuous (g.V_mem q hq))
lemma zYN {p:A} (hp:p∈ O) (t:Period):
    inner ℝ (g.Y p) (g.initial.val p t)=0∧
      inner ℝ (g.C p) (g.initial.val p t)=0:=
  ⟨g.perpY p hp _ (g.zYM hp t),g.perpC p hp _ (g.zYM hp t)⟩
lemma zYQ:g.transverse.inner (g.initial.slow v)=0:=by
  apply Family.ext; intro p hp t
  refine Quotient.inductionOn' t ?_
  intro x
  simp only [Family.inner_apply,transverse,Family.zjp _ _ hp,
    Family.zmj _ _ hp,Family.zero_apply]
  have hUt:ContDiffAt ℝ ∞ (fun q=>g.initial.val q (x:Period)) p:=
    (g.initial.smooth.contDiffAt ((O.isOpen.prod isOpen_univ).mem_nhds
      ⟨hp,Set.mem_univ x⟩)).comp p (contDiff_id.prodMk contDiff_const).contDiffAt
  have hd:=zeH.zVQ O.isOpen hp
    ((g.smoothY.contDiffAt (O.isOpen.mem_nhds hp)).differentiableAt (by simp))
    (hUt.differentiableAt (by simp)) (differentiableAt_const (c:=(0:ℝ)))
    (fun q hq=>(g.zYN hq (x:Period)).1) (g.derivativeY p hp)
    (show inner ℝ (g.C p) (g.initial.val p (x:Period))=
        fderiv ℝ (fun _:A=>(0:ℝ)) p v - 0 by
      simpa using (g.zYN hp (x:Period)).2)
  rwa [ziL O.isOpen g.initial.smooth hp] at hd
end Geometry
end SR.zbm
end
section
open scoped BigOperators
namespace SR.zbm
open zaR
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {O:TopologicalSpace.Opens A}
namespace Geometry
variable {dy:A} (g:Geometry (E:=E) O dy)
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma Zjn {dx:A} {U W:ℕ→ Family O E} {r:ℕ}
    (h: ∀ i≤ r,U i=W i):g.zfB dx U r=g.zfB dx W r:=by
  unfold zfB
  rw [zCe (h _ (by omega)) (h _ le_rfl),
    zQC (fun i hi=>h i (by omega))]
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma Zjp {dx:A} {U W:ℕ→ Family O E} {r:ℕ}
    (h: ∀ i≤ r,U i=W i):g.zfs dx U r=g.zfs dx W r:=by
  unfold zfs
  rw [zCe (h _ (by omega)) (h _ le_rfl),
    zvz (h _ (by omega)),zQD (fun i hi=>h i (by omega))]
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma zHT {U W:ℕ→ Family O E} {r:ℕ}
    (hr:0 < r) (h: ∀ i < r,U i=W i):g.zdT U r=g.zdT W r:=by
  unfold zdT
  rw [zvz (h _ (by omega)),zQH (fun i hi=>h i (by omega))]
lemma advance (dx:A) (U:ℕ→ Family O E) (r:ℕ) (hr:0 < r)
    (hU: ∀ i p,p∈ O→ average ((U i).val p)=0):
    ∃ W:ℕ→ Family O E,
      (∀ i < r,W i=U i)∧(∀ i p,p∈ O→ average ((W i).val p)=0)∧
      (g.zfB dx W r).fluct=0∧
      (g.zfs dx W r).fluct=0∧
      (g.zdT W (r + 1)).fluct=0∧
      (∀ Z:Set A,IsOpen Z→ Z ⊆ O→ (∀ i p,p∈ Z→ (U i).val p=0)→
        ∀ i p,p∈ Z→ (W i).val p=0):=by
  let b:=g.longitudinal.inner (zeG dy U r) +
    g.transverse.inner ((U (r - 1)).slow dx) + zkl dx dy U r
  let c:=g.longitudinal.inner ((U (r - 1)).slow dx) +
    (1 / 2:ℝ) • zjI dx U r
  let d:=zhW dy U (r + 1)
  obtain ⟨u,hu0,hb,hc,hd,hzero⟩:=g.Zv0 b c d
  let W:=Function.update U r u
  have hlow (i:ℕ) (hi:i < r):W i=U i:=by
    exact Function.update_of_ne (a:=i) (a':=r) (by omega) u U
  have hprev:W (r - 1)=U (r - 1):=hlow _ (by omega)
  have hcur:W r=u:=Function.update_self r u U
  have hA:zgd dx W r=(U (r - 1)).slow dx + u.angle:=by
    simp only [zgd,hprev,hcur]
  have hB:zeG dy W r=zeG dy U r:=zvz hprev
  have hB':zeG dy W (r + 1)=u.slow dy:=by
    simp only [zeG,Nat.add_sub_cancel,hcur]
  have hxx:=zQC (dx:=dx) hlow
  have hxy:=zQD (dx:=dx) (dy:=dy) hlow
  have hyy:zhW dy W (r + 1)=d:=
    zQH (fun i hi=>hlow i (by omega))
  refine ⟨W,hlow,?_,?_,?_,?_,?_⟩
  · intro i p hp
    by_cases hi:i=r
    · subst i
      rw [hcur]
      exact hu0 p hp
    · rw [show W i=U i from Function.update_of_ne hi u U]
      exact hU i p hp
  · have he:g.zfB dx W r=
        (2:ℝ) • (g.longitudinal.inner u.angle + c):=by
      unfold zfB c
      rw [hA,hxx,Family.inner_add_right]
      module
    rw [he,Family.zqc,hc,smul_zero]
  · have he:g.zfs dx W r=g.transverse.inner u.angle + b:=by
      unfold zfs b
      rw [hA,hB,hxy,Family.inner_add_right]
      abel
    rw [he,hb]
  · change ((2:ℝ) • g.transverse.inner (zeG dy W (r + 1)) +
      zhW dy W (r + 1)).fluct=0
    rw [hB',hyy]
    exact hd
  · intro Z hO hZO hUO i p hp
    have huO: ∀ q∈ Z,u.val q=0:=by
      apply hzero Z hO hZO
      · intro q hq
        ext t
        have hs:=(U (r - 1)).zxO hO (hUO (r - 1)) dx (hZO hq) hq
        simp only [b,Family.add_apply,Family.inner_apply,
          zQE hO hZO U hUO dy r hq,hs,
          Zjq hO hZO U hUO dx dy r hq,
          ContinuousMap.zero_apply,inner_zero_right,add_zero]
      · intro q hq
        ext t
        have hs:=(U (r - 1)).zxO hO (hUO (r - 1)) dx (hZO hq) hq
        simp only [c,Family.add_apply,Family.smul_apply,Family.inner_apply,
          hs,Zjo hO hZO U hUO dx r hq,
          ContinuousMap.zero_apply,inner_zero_right,smul_zero,add_zero]
      · intro q hq
        exact Zjr hO hZO U hUO dy (r + 1) hq
    by_cases hi:i=r
    · subst i
      rw [hcur]
      exact huO p hp
    · rw [show W i=U i from Function.update_of_ne hi u U]
      exact hUO i p hp
lemma zWq (dx:A) (n:ℕ):
    ∃ U:ℕ→ Family O E,
      U 0=g.initial∧(∀ i p,p∈ O→ average ((U i).val p)=0)∧
      (g.zdT U 1).fluct=0∧
      (∀ Z:Set A,IsOpen Z→ Z ⊆ O→ (∀ p∈ Z,g.initial.val p=0)→
        ∀ i p,p∈ Z→ (U i).val p=0)∧
      ∀ r,1≤ r→ r≤ n→
        (g.zfB dx U r).fluct=0∧
        (g.zfs dx U r).fluct=0∧
        (g.zdT U (r + 1)).fluct=0:=by
  induction n with
  | zero=>
    refine ⟨fun _=>g.initial,rfl,fun _ _ hp=>g.zYL hp,?_,?_,?_⟩
    · have hz:g.zdT (fun _=>g.initial) 1=0:=by
        simp only [zdT,zeG,zhW,
          Finset.Ico_self,Finset.sum_empty,g.zYQ,smul_zero,add_zero]
      rw [hz]
      apply Family.ext; intro p hp t
      simp only [Family.zoV,zaR.fluctuation,Family.zero_apply]
      change (0:ℝ) - average (fun _=>(0:ℝ))=0
      rw [average_const,sub_self]
    · intro Z hO hZO hz i p hp
      exact hz p hp
    · intro r hr hn
      omega
  | succ n ih=>
    obtain ⟨U,hinit,hU,hy₁,hsupport,hcoeff⟩:=ih
    obtain ⟨W,hlow,hW,hxx,hxy,hyy,hzero⟩:=g.advance dx U (n + 1) (by omega) hU
    refine ⟨W,(hlow 0 (by omega)).trans hinit,hW,?_,?_,?_⟩
    · rw [g.zHT (U:=W) (W:=U) (by omega:0 < 1)
        (fun i hi=>hlow i (by omega))]
      exact hy₁
    · intro Z hO hZO hz
      exact hzero Z hO hZO (hsupport Z hO hZO hz)
    · intro r hr hn
      by_cases he:r=n + 1
      · subst r
        exact ⟨hxx,hxy,hyy⟩
      · have hrn:r≤ n:=by omega
        obtain ⟨hx,hxy',hy⟩:=hcoeff r hr hrn
        rw [g.Zjn (fun i hi=>hlow i (by omega)),
          g.Zjp (fun i hi=>hlow i (by omega)),
          g.zHT (by omega) (fun i hi=>hlow i (by omega))]
        exact ⟨hx,hxy',hy⟩
end Geometry
end SR.zbm
end
section
open scoped ContDiff
namespace SR.zbz
open zaR zha
variable (A E:Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def zu9:Submodule ℝ (A→ C(Period,E)) where
  carrier:={F | ContDiff ℝ ∞ (fun z:A × ℝ=>F z.1 (z.2:Period))}
  zero_mem':=by change ContDiff ℝ ∞ (fun _:A × ℝ=>(0:E)); exact contDiff_const
  add_mem':=by
    intro F G hF hG
    change ContDiff ℝ ∞ (fun z:A × ℝ=>F z.1 (z.2:Period)) at hF
    change ContDiff ℝ ∞ (fun z:A × ℝ=>G z.1 (z.2:Period)) at hG
    change ContDiff ℝ ∞ (fun z:A × ℝ=>F z.1 (z.2:Period) + G z.1 (z.2:Period))
    exact hF.add hG
  smul_mem':=by
    intro c F hF
    change ContDiff ℝ ∞ (fun z:A × ℝ=>c • F z.1 (z.2:Period))
    exact contDiff_const.smul hF
public def Family:= ↥(zu9 A E)
public instance:AddCommGroup (Family A E):=
  inferInstanceAs (AddCommGroup ↥(zu9 A E))
public instance:Module ℝ (Family A E):=
  inferInstanceAs (Module ℝ ↥(zu9 A E))
variable {A E}
namespace Family
public def val (F:Family A E):A→ C(Period,E):=F.1
lemma smooth (F:Family A E):
    ContDiff ℝ ∞ (fun z:A × ℝ=>F.val z.1 (z.2:Period)):=F.2
lemma ext {F G:Family A E} (h: ∀ p t,F.val p t=G.val p t):F=G:=by
  apply Subtype.ext
  funext p
  exact ContinuousMap.ext (h p)
@[simp] lemma zero_apply (p:A) (t:Period):(0:Family A E).val p t=0:=rfl
@[simp] lemma add_apply (F G:Family A E) (p:A) (t:Period):
    (F + G).val p t=F.val p t + G.val p t:=rfl
@[simp] lemma neg_apply (F:Family A E) (p:A) (t:Period):
    (-F).val p t= -F.val p t:=rfl
@[simp] lemma sub_apply (F G:Family A E) (p:A) (t:Period):
    (F - G).val p t=F.val p t - G.val p t:=rfl
@[simp] lemma smul_apply (c:ℝ) (F:Family A E) (p:A) (t:Period):
    (c • F).val p t=c • F.val p t:=rfl
@[simp] lemma sum_apply {ι:Type*} (s:Finset ι) (F:ι→ Family A E)
    (p:A) (t:Period):(∑ i∈ s,F i).val p t= ∑ i∈ s,(F i).val p t:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s hi ih=>simp [hi,ih]
public def slow (F:Family A E) (v:A):Family A E:=
  ⟨zBC F.val F.smooth v,ZfS F.val F.smooth v⟩
public def angle (F:Family A E):Family A E:=
  ⟨zrS F.val F.smooth,zVF F.val F.smooth⟩
@[simp] lemma zmj (F:Family A E) (v p:A) (t:ℝ):
    (F.slow v).val p (t:Period)=
      ziT (fun z:A × ℝ=>F.val z.1 (z.2:Period)) v (p,t):=rfl
@[simp] lemma ztp (F:Family A E) (p:A) (t:ℝ):
    F.angle.val p (t:Period)=
      zhZ (fun z:A × ℝ=>F.val z.1 (z.2:Period)) (p,t):=rfl
variable [FiniteDimensional ℝ A] [CompleteSpace E]
public def primitive (F:Family A E) (hm: ∀ p,average (F.val p)=0):Family A E:=
  ⟨zpe F.val F.smooth hm,zxo F.val F.smooth hm⟩
lemma Zdl (F:Family A E) (hm: ∀ p,average (F.val p)=0):
    (F.primitive hm).angle=F:=by
  apply Subtype.ext
  exact Zur F.val F.smooth hm
lemma zuS (F:Family A E) (hm: ∀ p,average (F.val p)=0) (p:A):
    average ((F.primitive hm).val p)=0:=zFQ F.val F.smooth hm p
omit [CompleteSpace E] in
lemma ZRm (F:Family A E) (hm: ∀ p,average (F.val p)=0) (v p:A):
    average ((F.slow v).val p)=0:=ZfR F.val F.smooth hm v p
public def inner (F G:Family A E):Family A ℝ:=
  ⟨fun p=>⟨fun t=>Inner.inner ℝ (F.val p t) (G.val p t),
    (F.val p).continuous.inner (G.val p).continuous⟩,F.smooth.inner ℝ G.smooth⟩
omit [FiniteDimensional ℝ A] [CompleteSpace E] in
@[simp] lemma inner_apply (F G:Family A E) (p:A) (t:Period):
    (F.inner G).val p t=Inner.inner ℝ (F.val p t) (G.val p t):=rfl
end Family
namespace Family
public def constant (f:A→ E) (hf:ContDiff ℝ ∞ f):Family A E:=
  ⟨fun p=>ContinuousMap.const Period (f p),hf.comp contDiff_fst⟩
@[simp] lemma zjp (f:A→ E) (hf:ContDiff ℝ ∞ f) (p:A) (t:Period):
    (constant f hf).val p t=f p:=rfl
variable [FiniteDimensional ℝ A]
public def mean (F:Family A ℝ):Family A ℝ:=
  constant (fun p=>average (F.val p)) (zDj F.smooth)
public def fluct (F:Family A ℝ):Family A ℝ:=F - F.mean
@[simp] lemma zus (F:Family A ℝ) (p:A) (t:Period):
    F.mean.val p t=average (F.val p):=rfl
@[simp] lemma zoV (F:Family A ℝ) (p:A) (t:Period):
    F.fluct.val p t=fluctuation (F.val p) t:=rfl
lemma zzH (F:Family A ℝ) (p:A):average (F.fluct.val p)=0:=
  zeH.zCB (F.val p).continuous
lemma Xkj (F:Family A ℝ):F.fluct=0↔F=F.mean:=by
  exact sub_eq_zero
lemma zMg (F G:Family A ℝ):(F + G).mean=F.mean + G.mean:=by
  apply ext; intro p t
  exact zlM (F.val p).continuous (G.val p).continuous
lemma zMj (c:ℝ) (F:Family A ℝ):(c • F).mean=c • F.mean:=by
  apply ext; intro p t
  exact zpH c (F.val p)
lemma ZEK (F:Family A ℝ):F.mean.mean=F.mean:=by
  apply ext; intro p t
  exact average_const _
lemma zt4 (F G:Family A ℝ):(F + G).fluct=F.fluct + G.fluct:=by
  simp only [fluct,zMg]
  abel
lemma zqc (c:ℝ) (F:Family A ℝ):(c • F).fluct=c • F.fluct:=by
  simp only [fluct,zMj,smul_sub]
lemma zzG (F:Family A ℝ):F.fluct.fluct=F.fluct:=by
  have hm:F.fluct.mean=0:=by
    apply ext; intro p t
    exact F.zzH p
  rw [fluct,hm,sub_zero]
end Family
end SR.zbz
end
section
open scoped ContDiff Topology
namespace SR.zbm
open zaR
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma zTZ {F:A × ℝ→ E} {O K:Set A}
    (hO:IsOpen O) (hF:ContDiffOn ℝ ∞ F (O ×ˢ Set.univ))
    (hK:IsClosed K) (hKO:K ⊆ O) (hz: ∀ p ∉ K,∀ t,F (p,t)=0):
    ContDiff ℝ ∞ F:=by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hp:z.1∈ O
  · exact hF.contDiffAt ((hO.prod isOpen_univ).mem_nhds ⟨hp,Set.mem_univ z.2⟩)
  · have hpK:z.1 ∉ K:=fun hk=>hp (hKO hk)
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [(continuous_fst.continuousAt:
      Filter.Tendsto Prod.fst (𝓝 z) (𝓝 z.1)).eventually (hK.isOpen_compl.mem_nhds hpK)] with w hw
    exact hz w.1 hw w.2
namespace Family
variable {O:TopologicalSpace.Opens A}
lemma zGL (F:Family O E) {K:Set A} (hK:IsClosed K) (hKO:K ⊆ O)
    (hz: ∀ p∈ O,p ∉ K→ F.val p=0):
    ContDiff ℝ ∞ (fun z:A × ℝ=>F.val z.1 (z.2:Period)):=by
  apply zTZ O.isOpen F.smooth hK hKO
  intro p hp t
  by_cases hpO:p∈ O
  · rw [hz p hpO hp]
    rfl
  · rw [F.outside hpO]
    rfl
public def global (F:Family O E) {K:Set A} (hK:IsClosed K) (hKO:K ⊆ O)
    (hz: ∀ p∈ O,p ∉ K→ F.val p=0):zbz.Family A E:=
  ⟨F.val,F.zGL hK hKO hz⟩
@[simp] lemma Xls (F:Family O E) {K:Set A} (hK:IsClosed K) (hKO:K ⊆ O)
    (hz: ∀ p∈ O,p ∉ K→ F.val p=0) (p:A) (t:Period):
    (F.global hK hKO hz).val p t=F.val p t:=rfl
end Family
variable [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E]
  {O:TopologicalSpace.Opens A}
lemma Geometry.XiL {v:A} (g:Geometry (E:=E) O v)
    (dx:A) (n:ℕ) {K:Set A} (hK:IsClosed K) (hKO:K ⊆ O)
    (hz: ∀ p∈ O,p ∉ K→ g.initial.val p=0):
    ∃ U:ℕ→ Family O E,
      U 0=g.initial∧(∀ i p,p∈ O→ average ((U i).val p)=0)∧
      (∀ i,ContDiff ℝ ∞ (fun z:A × ℝ=>(U i).val z.1 (z.2:Period)))∧
      (∀ i p,p ∉ K→ (U i).val p=0)∧
      (g.zdT U 1).fluct=0∧
      ∀ r,1≤ r→ r≤ n→
        (g.zfB dx U r).fluct=0∧
        (g.zfs dx U r).fluct=0∧
        (g.zdT U (r + 1)).fluct=0:=by
  obtain ⟨U,hinit,hmean,hy,hs,hc⟩:=g.zWq dx n
  have hzero: ∀ i p,p∈ O→ p ∉ K→ (U i).val p=0:=by
    intro i p hp hk
    exact hs ((O:Set A) ∩ Kᶜ) (O.isOpen.inter hK.isOpen_compl)
      Set.inter_subset_left (fun q hq=>hz q hq.1 hq.2) i p ⟨hp,hk⟩
  refine ⟨U,hinit,hmean,?_,?_,hy,hc⟩
  · intro i
    exact (U i).zGL hK hKO (hzero i)
  · intro i p hp
    by_cases hpO:p∈ O
    · exact hzero i p hpO hp
    · exact (U i).outside hpO
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma zoT {F:A→ E} (hF:ContDiff ℝ ∞ F)
    (U:ℕ→ Family O E) {K:Set A} (hK:IsClosed K) (hKO:K ⊆ O)
    (hz: ∀ i p,p∈ O→ p ∉ K→ (U i).val p=0)
    (ℓ:A→L[ℝ] ℝ) (L:ℕ) (z:ℝ):
    ContDiff ℝ ∞ (zbp F U ℓ L z):=by
  apply hF.add
  apply ContDiff.sum
  intro i _
  exact contDiff_const.smul (((U i).zGL hK hKO (hz i)).comp
    (contDiff_id.prodMk (ℓ.contDiff.div_const z)))
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma Zxy (F:A→ E) (U:ℕ→ Family O E)
    {K:Set A} (hz: ∀ i p,p ∉ K→ (U i).val p=0)
    (ℓ:A→L[ℝ] ℝ) (L:ℕ) (z:ℝ) {p:A} (hp:p ∉ K):
    zbp F U ℓ L z p=F p:=by
  simp only [zbp,Family.zbc,hz _ p hp,ContinuousMap.zero_apply,
    smul_zero,Finset.sum_const_zero,add_zero]
end SR.zbm
end
section
open Filter Set
open scoped ContDiff Topology BigOperators
namespace SR.zb2
lemma zId:ContDiff ℝ ∞ augment:=by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun _:Plane=>(1:ℝ))
    exact contDiff_const
  · change ContDiff ℝ ∞ (fun x:Plane=>x 0)
    exact contDiff_apply ℝ ℝ 0
  · change ContDiff ℝ ∞ (fun x:Plane=>x 1)
    exact contDiff_apply ℝ ℝ 1
variable {B:Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {p:B→ ℝ→ Plane} {c:B→ Plane} {ψ:Fin 3→ ℝ→ ℝ}
lemma ZlD (hp:ContDiff ℝ ∞ (fun z:B × ℝ=>p z.1 z.2)):
    ContDiff ℝ ∞ (fun b=>background (p b)):=
  zfg.zoL (zId.comp hp) 0 1
lemma Zn1 (hp:ContDiff ℝ ∞ (fun z:B × ℝ=>p z.1 z.2))
    (hψ: ∀ i,ContDiff ℝ ∞ (ψ i)) (i:Fin 3):
    ContDiff ℝ ∞ (fun b=>column (p b) (ψ i)):=
  zfg.zoL
    (((hψ i).comp contDiff_snd).smul (zId.comp hp)) 0 1
lemma Zaw (hp:ContDiff ℝ ∞ (fun z:B × ℝ=>p z.1 z.2))
    (hψ: ∀ i,ContDiff ℝ ∞ (ψ i)):
    ContDiff ℝ ∞ (fun b=>zm0 (p b) ψ):=by
  apply ContDiff.sum
  intro i _
  exact contDiff_const.smulRight (Zn1 hp hψ i)
lemma Zjk (hp:ContDiff ℝ ∞ (fun z:B × ℝ=>p z.1 z.2))
    (hc:ContDiff ℝ ∞ c) (hψ: ∀ i,ContDiff ℝ ∞ (ψ i))
    {b:B} (hM:(zm0 (p b) ψ).IsInvertible) (ε:ℝ):
    ContDiffAt ℝ ∞ (fun x=>weights (p x) ψ ε (c x)) b:=by
  exact (hM.contDiffAt_map_inverse.comp b (Zaw hp hψ).contDiffAt).clm_apply
    (((zId.comp hc).sub ((ZlD hp).const_smul ε)).contDiffAt)
lemma ZX9 (hp:ContDiff ℝ ∞ (fun z:B × ℝ=>p z.1 z.2))
    (hc:ContDiff ℝ ∞ c) (hψ: ∀ i,ContDiff ℝ ∞ (ψ i))
    {U:Set B} (hM: ∀ b∈ U,(zm0 (p b) ψ).IsInvertible) (ε:ℝ):
    ContDiffOn ℝ ∞ (fun x=>weights (p x) ψ ε (c x)) U:=
  fun b hb=>(Zjk hp hc hψ (hM b hb) ε).contDiffWithinAt
lemma zWx
    (hp:ContDiff ℝ ∞ (fun z:B × ℝ=>p z.1 z.2)) (hc:ContDiff ℝ ∞ c)
    (hψ: ∀ i,ContDiff ℝ ∞ (ψ i)) (hψnonneg: ∀ i t,0≤ ψ i t)
    (hψper: ∀ i,Function.Periodic (ψ i) 1)
    {b₀:B} {ε:ℝ} (hε:0 < ε) (hM:(zm0 (p b₀) ψ).IsInvertible)
    (hw: ∀ i,0 < weights (p b₀) ψ ε (c b₀) i):
    ∃ U:Set B,IsOpen U∧b₀∈ U∧ ∃ ρ:B × ℝ→ ℝ,
      ContDiffOn ℝ ∞ ρ (U ×ˢ Set.univ)∧
      (∀ b∈ U,∀ t,0 < ρ (b,t))∧
      (∀ b,Function.Periodic (fun t=>ρ (b,t)) 1)∧
      ∀ b∈ U,(∫ t in 0..1,ρ (b,t) • augment (p b t))=augment (c b):=by
  have hmNear: ∀ᶠ b in 𝓝 b₀,(zm0 (p b) ψ).IsInvertible:=
    (Zaw hp hψ).continuous.continuousAt.eventually (zsw hM)
  have hwAt:=(Zjk hp hc hψ hM ε).continuousAt
  have hwNear: ∀ᶠ b in 𝓝 b₀,∀ i,0 < weights (p b) ψ ε (c b) i:=by
    rw [Filter.eventually_all]
    intro i
    exact ((continuous_apply i).continuousAt.comp hwAt).eventually_const_lt (hw i)
  obtain ⟨U,hUsub,hU,hb₀⟩:=mem_nhds_iff.mp (hmNear.and hwNear)
  let ρ:B × ℝ→ ℝ:=fun z=>density ε ψ (weights (p z.1) ψ ε (c z.1)) z.2
  have hweights:=ZX9 hp hc hψ (fun b hb=>(hUsub hb).1) ε
  refine ⟨U,hU,hb₀,ρ,?_,?_,?_,?_⟩
  · apply contDiffOn_const.add
    apply ContDiffOn.sum
    intro i _
    have hwi:ContDiffOn ℝ ∞
        (fun z:B × ℝ=>weights (p z.1) ψ ε (c z.1) i) (U ×ˢ Set.univ):=
      ((contDiff_apply ℝ ℝ i).comp_contDiffOn hweights).comp contDiffOn_fst
        (fun _ hz=>hz.1)
    exact hwi.mul ((hψ i).comp contDiff_snd).contDiffOn
  · intro b hb t
    exact zp4 hε hψnonneg (fun i=>((hUsub hb).2 i).le) t
  · intro b
    exact zKn ε ψ (weights (p b) ψ ε (c b)) hψper
  · intro b hb
    exact ZSf
      (hp.continuous.comp (continuous_const.prodMk continuous_id))
      (fun i=>(hψ i).continuous) (hUsub hb).1 ε (c b)
end SR.zb2
end
section
open Set
open scoped ContDiff BigOperators
namespace SR.zb2
variable {B:Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {ι:Type*} [Fintype ι]
lemma ZHT
    {p:B→ ℝ→ Plane} {c:B→ Plane}
    (hp:ContDiff ℝ ∞ (fun z:B × ℝ=>p z.1 z.2))
    (U:ι→ Set B) (hU: ∀ i,IsOpen (U i))
    (ρ:ι→ B × ℝ→ ℝ)
    (hρ: ∀ i,ContDiffOn ℝ ∞ (ρ i) (U i ×ˢ univ))
    (hpos: ∀ i b,b∈ U i→ ∀ t,0 < ρ i (b,t))
    (hper: ∀ i b,Function.Periodic (fun t=>ρ i (b,t)) 1)
    (hmom: ∀ i b,b∈ U i→
      (∫ t in 0..1,ρ i (b,t) • augment (p b t))=augment (c b))
    (ψ:ι→ B→ ℝ) (hψ: ∀ i,ContDiff ℝ ∞ (ψ i))
    (hn: ∀ i b,0≤ ψ i b) (hsupp: ∀ i,tsupport (ψ i) ⊆ U i):
    ∃ σ:B × ℝ→ ℝ,
      ContDiffOn ℝ ∞ σ ({b | 0 < ∑ i,ψ i b} ×ˢ univ)∧
      (∀ b,0 < ∑ i,ψ i b→ ∀ t,0 < σ (b,t))∧
      (∀ b,Function.Periodic (fun t=>σ (b,t)) 1)∧
      (∀ b,0 < ∑ i,ψ i b→
        (∫ t in 0..1,σ (b,t) • augment (p b t))=augment (c b))∧
      σ=(fun z=>(∑ i,ψ i z.1 * ρ i z) / (∑ i,ψ i z.1)):=by
  let w:ι→ B × ℝ→ ℝ:=fun i z=>ψ i z.1 * ρ i z
  have hw (i:ι):ContDiff ℝ ∞ (w i):=by
    apply zbm.zTZ (hU i)
      (((hψ i).comp contDiff_fst).contDiffOn.mul (hρ i)) (isClosed_tsupport _) (hsupp i)
    intro b hb t
    have hz:ψ i b=0:=image_eq_zero_of_notMem_tsupport hb
    change ψ i b * ρ i (b,t)=0
    rw [hz,zero_mul]
  let S:B→ ℝ:=fun b=> ∑ i,ψ i b
  let W:B × ℝ→ ℝ:=fun z=> ∑ i,w i z
  let σ:B × ℝ→ ℝ:=fun z=>W z / S z.1
  have hS:ContDiff ℝ ∞ S:=ContDiff.sum (fun i _=>hψ i)
  have hW:ContDiff ℝ ∞ W:=ContDiff.sum (fun i _=>hw i)
  have hUof (i:ι) (b:B) (hne:ψ i b≠ 0):b∈ U i:=
    hsupp i (subset_tsupport _ (Function.mem_support.mpr hne))
  have hterm (i:ι) (b:B) (t:ℝ):0≤ w i (b,t):=by
    by_cases hz:ψ i b=0
    · simp [w,hz]
    · exact mul_nonneg (hn i b) (hpos i b (hUof i b hz) t).le
  refine ⟨σ,?_,?_,?_,?_,rfl⟩
  · exact hW.contDiffOn.div (hS.comp contDiff_fst).contDiffOn (fun z hz=>hz.1.ne')
  · intro b hb t
    obtain ⟨i,_,hi⟩:=(Finset.sum_pos_iff_of_nonneg (fun j _=>hn j b)).mp hb
    have hwi:0 < w i (b,t):=mul_pos hi (hpos i b (hUof i b hi.ne') t)
    exact div_pos (lt_of_lt_of_le hwi (Finset.single_le_sum (fun j _=>hterm j b t)
      (Finset.mem_univ i))) hb
  · intro b t
    change (∑ i,ψ i b * ρ i (b,t + 1)) / S b=(∑ i,ψ i b * ρ i (b,t)) / S b
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun x:ℝ=>ψ i b * x) (hper i b t)
  · intro b hb
    have hpc:Continuous (fun t=>augment (p b t)):=
      zvG.comp (hp.continuous.comp (continuous_const.prodMk continuous_id))
    have hint (i:ι):IntervalIntegrable (fun t=>w i (b,t) • augment (p b t))
        MeasureTheory.volume 0 1:=
      (((hw i).continuous.comp (continuous_const.prodMk continuous_id)).smul hpc).intervalIntegrable _ _
    have hmean:(∫ t in 0..1,W (b,t) • augment (p b t))=S b • augment (c b):=by
      change (∫ t in 0..1,(∑ i,w i (b,t)) • augment (p b t))=_
      simp_rw [Finset.sum_smul]
      rw [intervalIntegral.integral_finsetSum (fun i _=>hint i)]
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hz:ψ i b=0
      · simp [w,hz]
      · change (∫ t in 0..1,(ψ i b * ρ i (b,t)) • augment (p b t))=_
        simp_rw [mul_smul]
        rw [intervalIntegral.integral_smul,hmom i b (hUof i b hz)]
    change (∫ t in 0..1,(W (b,t) / S b) • augment (p b t))=_
    simp_rw [div_eq_inv_mul,mul_smul]
    rw [intervalIntegral.integral_smul,hmean,smul_smul,inv_mul_cancel₀ hb.ne',one_smul]
end SR.zb2
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR.zb2
variable {B:Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
lemma zSY {ι:Type*} {p:B→ ℝ→ Plane} {c:B→ Plane}
    (hp:ContDiff ℝ ∞ (fun z:B × ℝ=>p z.1 z.2))
    (U:ι→ Set B) (hU: ∀ i,IsOpen (U i))
    (ρ:ι→ B × ℝ→ ℝ)
    (hρ: ∀ i,ContDiffOn ℝ ∞ (ρ i) (U i ×ˢ univ))
    (hpos: ∀ i b,b∈ U i→ ∀ t,0 < ρ i (b,t))
    (hper: ∀ i b,Function.Periodic (fun t=>ρ i (b,t)) 1)
    (hmom: ∀ i b,b∈ U i→
      (∫ t in 0..1,ρ i (b,t) • augment (p b t))=augment (c b))
    {K:Set B} (hK:IsCompact K) (hcover:K ⊆ ⋃ i,U i):
    ∃ V:Set B,IsOpen V∧K ⊆ V∧ ∃ σ:B × ℝ→ ℝ,
      ContDiffOn ℝ ∞ σ (V ×ˢ univ)∧
      (∀ b∈ V,∀ t,0 < σ (b,t))∧
      (∀ b,Function.Periodic (fun t=>σ (b,t)) 1)∧
      (∀ b∈ V,(∫ t in 0..1,σ (b,t) • augment (p b t))=augment (c b))∧
      ∀ b∈ V,∀ t r,(∀ i,b∈ U i→ ρ i (b,t)=r)→ σ (b,t)=r:=by
  classical
  obtain ⟨J,hJ⟩:=hK.elim_finite_subcover U hU hcover
  have hcJ:K ⊆ ⋃ i:J,U i.val:=by
    intro b hbk
    obtain ⟨i,hi,hbi⟩:=mem_iUnion₂.mp (hJ hbk)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hbi⟩
  obtain ⟨ψ,hψsub⟩:=SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ,B))
    hK.isClosed (fun i:J=>U i.val) (fun i=>hU i.val) hcJ
  have hψ (i:J):ContDiff ℝ ∞ (ψ i):=(ψ i).contMDiff.contDiff
  let S:B→ ℝ:=fun b=> ∑ i:J,ψ i b
  have hS:ContDiff ℝ ∞ S:=ContDiff.sum (fun i _=>hψ i)
  let V:Set B:={b | 0 < S b}
  have hV:IsOpen V:=isOpen_lt continuous_const hS.continuous
  have hKV:K ⊆ V:=by
    intro b hbk
    have hone:S b=1:=by
      simpa only [S,finsum_eq_sum_of_fintype] using ψ.sum_eq_one hbk
    change 0 < S b
    rw [hone]
    exact zero_lt_one
  obtain ⟨σ,hσ,hpσ,hperσ,hmσ,hformula⟩:=ZHT hp
    (fun i:J=>U i.val) (fun i:J=>hU i.val) (fun i:J=>ρ i.val)
    (fun i:J=>hρ i.val) (fun i:J=>hpos i.val) (fun i:J=>hper i.val)
    (fun i:J=>hmom i.val) (fun (i:J) b=>ψ i b) hψ
    (fun (i:J) b=>ψ.nonneg i b) hψsub
  refine ⟨V,hV,hKV,σ,hσ,hpσ,hperσ,hmσ,?_⟩
  intro b hb t r hr
  rw [hformula]
  change (∑ i:J,ψ i b * ρ i.val (b,t)) / S b=r
  have hsum:(∑ i:J,ψ i b * ρ i.val (b,t))=S b * r:=by
    dsimp only [S]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hz:ψ i b=0
    · rw [hz,zero_mul,zero_mul]
    · rw [hr i.val (hψsub i (subset_tsupport _ (Function.mem_support.mpr hz)))]
  rw [hsum]
  exact mul_div_cancel_left₀ r hb.ne'
end SR.zb2
end
section
open Set
open scoped ContDiff
namespace SR.zb2
variable {B:Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
lemma Zc4
    {p:B→ ℝ→ Plane} {c:B→ Plane}
    (hp:ContDiff ℝ ∞ (fun z:B × ℝ=>p z.1 z.2))
    {U C K:Set B} (hU:IsOpen U) (hC:IsClosed C) (hCU:C ⊆ U)
    (hK:IsCompact K) (ρ₀:B × ℝ→ ℝ)
    (hρ₀:ContDiffOn ℝ ∞ ρ₀ (U ×ˢ univ))
    (hpos₀: ∀ b∈ U,∀ t,0 < ρ₀ (b,t))
    (hper₀: ∀ b,Function.Periodic (fun t=>ρ₀ (b,t)) 1)
    (hmom₀: ∀ b∈ U,(∫ t in 0..1,ρ₀ (b,t) • augment (p b t))=augment (c b))
    (hlocal: ∀ b∈ K \ U,∃ W:Set B,IsOpen W∧b∈ W∧ ∃ ρ:B × ℝ→ ℝ,
      ContDiffOn ℝ ∞ ρ (W ×ˢ univ)∧
      (∀ x∈ W,∀ t,0 < ρ (x,t))∧
      (∀ x,Function.Periodic (fun t=>ρ (x,t)) 1)∧
      ∀ x∈ W,(∫ t in 0..1,ρ (x,t) • augment (p x t))=augment (c x)):
    ∃ V:Set B,IsOpen V∧K ⊆ V∧ ∃ σ:B × ℝ→ ℝ,
      ContDiffOn ℝ ∞ σ (V ×ˢ univ)∧
      (∀ b∈ V,∀ t,0 < σ (b,t))∧
      (∀ b,Function.Periodic (fun t=>σ (b,t)) 1)∧
      (∀ b∈ V,(∫ t in 0..1,σ (b,t) • augment (p b t))=augment (c b))∧
      ∀ b∈ V ∩ C,∀ t,σ (b,t)=ρ₀ (b,t):=by
  classical
  let I:={b:B // b∈ K \ U}
  choose W hW hbW ρ hρ hpos hper hmom using fun b:I=>hlocal b b.property
  let O:Option I→ Set B:=fun i=>
    match i with
    | none=>U
    | some b=>W b \ C
  let r:Option I→ B × ℝ→ ℝ:=fun i=>
    match i with
    | none=>ρ₀
    | some b=>ρ b
  have hO (i:Option I):IsOpen (O i):=by
    cases i with
    | none=>exact hU
    | some b=>exact (hW b).sdiff hC
  have hr (i:Option I):ContDiffOn ℝ ∞ (r i) (O i ×ˢ univ):=by
    cases i with
    | none=>exact hρ₀
    | some b=>exact (hρ b).mono (fun _ hx=>⟨hx.1.1,hx.2⟩)
  have hrpos (i:Option I) (x:B) (hx:x∈ O i) (t:ℝ):0 < r i (x,t):=by
    cases i with
    | none=>exact hpos₀ x hx t
    | some b=>exact hpos b x hx.1 t
  have hrper (i:Option I) (x:B):Function.Periodic (fun t=>r i (x,t)) 1:=by
    cases i with
    | none=>exact hper₀ x
    | some b=>exact hper b x
  have hrmom (i:Option I) (x:B) (hx:x∈ O i):
      (∫ t in 0..1,r i (x,t) • augment (p x t))=augment (c x):=by
    cases i with
    | none=>exact hmom₀ x hx
    | some b=>exact hmom b x hx.1
  have hcover:K ⊆ ⋃ i,O i:=by
    intro b hbK
    by_cases hbU:b∈ U
    · exact mem_iUnion.mpr ⟨none,hbU⟩
    · have hbC:b ∉ C:=fun h=>hbU (hCU h)
      exact mem_iUnion.mpr ⟨some ⟨b,hbK,hbU⟩,hbW ⟨b,hbK,hbU⟩,hbC⟩
  obtain ⟨V,hV,hKV,σ,hσ,hσpos,hσper,hσmom,heq⟩:=
    zSY hp O hO r hr hrpos hrper hrmom hK hcover
  refine ⟨V,hV,hKV,σ,hσ,hσpos,hσper,hσmom,?_⟩
  intro b hb t
  apply heq b hb.1 t (ρ₀ (b,t))
  intro i hi
  cases i with
  | none=>rfl
  | some x=>exact False.elim (hi.2 hb.2)
end SR.zb2
end
section
open scoped ContDiff
namespace SR.zax
public def arcX (a t:ℝ):ℝ:=(1 - (a * Real.cos t) ^ 2) / (1 + (a * Real.cos t) ^ 2)
public def arcY (a t:ℝ):ℝ:=(2 * (a * Real.cos t)) / (1 + (a * Real.cos t) ^ 2)
public def density (a t:ℝ):ℝ:=(1 + (a * Real.cos t) ^ 2) / (1 + a ^ 2 / 2)
lemma znz (a t:ℝ):0 < 1 + (a * Real.cos t) ^ 2:=by positivity
lemma ztT (a:ℝ):0 < 1 + a ^ 2 / 2:=by positivity
lemma ZkG (a t:ℝ):arcX a t ^ 2 + arcY a t ^ 2=1:=by
  unfold arcX arcY
  field_simp [(znz a t).ne']
  ring
lemma zp4 (a t:ℝ):0 < density a t:=
  div_pos (znz a t) (ztT a)
lemma Zuj (a t:ℝ):
    density a t * arcX a t=(1 - (a * Real.cos t) ^ 2) / (1 + a ^ 2 / 2):=by
  unfold density arcX
  field_simp [(znz a t).ne',(ztT a).ne']
lemma Zuk (a t:ℝ):
    density a t * arcY a t=2 * a * Real.cos t / (1 + a ^ 2 / 2):=by
  unfold density arcY
  field_simp [(znz a t).ne',(ztT a).ne']
@[simp] lemma ZkC (t:ℝ):arcX 0 t=1:=by simp [arcX]
@[simp] lemma ZkE (t:ℝ):arcY 0 t=0:=by simp [arcY]
@[simp] lemma Zul (t:ℝ):density 0 t=1:=by simp [density]
lemma zH5:ContDiff ℝ ∞ (fun z:ℝ × ℝ=>arcX z.1 z.2):=by
  exact (contDiff_const.sub ((contDiff_fst.mul contDiff_snd.cos).pow 2)).div
    (contDiff_const.add ((contDiff_fst.mul contDiff_snd.cos).pow 2))
    (fun z=>(znz z.1 z.2).ne')
lemma zRi:ContDiff ℝ ∞ (fun z:ℝ × ℝ=>arcY z.1 z.2):=by
  exact (contDiff_const.mul (contDiff_fst.mul contDiff_snd.cos)).div
    (contDiff_const.add ((contDiff_fst.mul contDiff_snd.cos).pow 2))
    (fun z=>(znz z.1 z.2).ne')
lemma zVB:ContDiff ℝ ∞ (fun z:ℝ × ℝ=>density z.1 z.2):=by
  exact (contDiff_const.add ((contDiff_fst.mul contDiff_snd.cos).pow 2)).div
    (contDiff_const.add (contDiff_fst.pow 2 |>.div_const 2))
    (fun z=>(ztT z.1).ne')
lemma ZkB (a:ℝ):Function.Periodic (arcX a) (2 * Real.pi):=by
  intro t
  simp only [arcX,Real.cos_add_two_pi]
lemma ZkD (a:ℝ):Function.Periodic (arcY a) (2 * Real.pi):=by
  intro t
  simp only [arcY,Real.cos_add_two_pi]
lemma zKn (a:ℝ):Function.Periodic (density a) (2 * Real.pi):=by
  intro t
  simp only [density,Real.cos_add_two_pi]
end SR.zax
end
section
open MeasureTheory
namespace SR.zax
public def zhH (f:ℝ→ ℝ):ℝ:=(2 * Real.pi)⁻¹ * ∫ t in 0..2 * Real.pi,f t
lemma ZBO:(∫ t in (0:ℝ)..2 * Real.pi,Real.cos t)=0:=by
  rw [integral_cos]
  simp
lemma zYX:(∫ t in (0:ℝ)..2 * Real.pi,Real.cos t ^ 2)=Real.pi:=by
  rw [integral_cos_sq]
  simp
lemma ZBL (a:ℝ):
    (∫ t in (0:ℝ)..2 * Real.pi,1 + (a * Real.cos t) ^ 2)=
      2 * Real.pi * (1 + a ^ 2 / 2):=by
  simp only [mul_pow]
  rw [intervalIntegral.integral_add (f:=fun _:ℝ=>(1:ℝ))
    (g:=fun t:ℝ=>a ^ 2 * Real.cos t ^ 2) intervalIntegrable_const
    ((continuous_const.mul (Real.continuous_cos.pow 2)).intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
    zYX]
  simp only [sub_zero,smul_eq_mul,mul_one]
  ring
lemma ZBM (a:ℝ):
    (∫ t in (0:ℝ)..2 * Real.pi,1 - (a * Real.cos t) ^ 2)=
      2 * Real.pi * (1 - a ^ 2 / 2):=by
  simp only [mul_pow]
  rw [intervalIntegral.integral_sub (f:=fun _:ℝ=>(1:ℝ))
    (g:=fun t:ℝ=>a ^ 2 * Real.cos t ^ 2) intervalIntegrable_const
    ((continuous_const.mul (Real.continuous_cos.pow 2)).intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
    zYX]
  simp only [sub_zero,smul_eq_mul,mul_one]
  ring
lemma ZEI (a:ℝ):zhH (density a)=1:=by
  unfold zhH density
  rw [intervalIntegral.integral_div,ZBL]
  field_simp [(ztT a).ne',Real.pi_ne_zero]
lemma zAh (a:ℝ):
    zhH (fun t=>density a t * arcX a t)=(1 - a ^ 2 / 2) / (1 + a ^ 2 / 2):=by
  unfold zhH
  simp_rw [Zuj]
  rw [intervalIntegral.integral_div,ZBM]
  field_simp [(ztT a).ne',Real.pi_ne_zero]
lemma zMh (a:ℝ):zhH (fun t=>density a t * arcY a t)=0:=by
  unfold zhH
  simp_rw [Zuk]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_const_mul,ZBO]
  simp
end SR.zax
end
section
namespace SR.zax
public def amplitude (R v a:ℝ):ℝ:=Real.sqrt 2 * a / (R + v)
lemma Zkj (R v a:ℝ):amplitude R v a ^ 2=2 * a ^ 2 / (R + v) ^ 2:=by
  unfold amplitude
  rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num:(0:ℝ)≤ 2)]
lemma zCO {R v a:ℝ} (hR:0 < R) (hv:0 < v)
    (hquad:R ^ 2=v ^ 2 + a ^ 2):
    zhH (fun t=>density (amplitude R v a) t * arcX (amplitude R v a) t)=v / R:=by
  rw [zAh,Zkj]
  have hp:R + v≠ 0:=ne_of_gt (add_pos hR hv)
  have hd:(R + v) ^ 2 + a ^ 2≠ 0:=by positivity
  have heq:(1 - 2 * a ^ 2 / (R + v) ^ 2 / 2) /
      (1 + 2 * a ^ 2 / (R + v) ^ 2 / 2)=
      ((R + v) ^ 2 - a ^ 2) / ((R + v) ^ 2 + a ^ 2):=by
    field_simp
  rw [heq]
  have hn:(R + v) ^ 2 - a ^ 2=2 * v * (R + v):=by nlinarith
  have hd':(R + v) ^ 2 + a ^ 2=2 * R * (R + v):=by nlinarith
  rw [hn,hd']
  field_simp
lemma zCT (c:ℝ) (f:ℝ→ ℝ):
    zhH (fun t=>c * f t)=c * zhH f:=by
  unfold zhH
  rw [intervalIntegral.integral_const_mul]
  ring
lemma Xcq {R v a:ℝ} (hR:0 < R) (hv:0 < v)
    (hquad:R ^ 2=v ^ 2 + a ^ 2):
    zhH (fun t=>density (amplitude R v a) t * (R * arcX (amplitude R v a) t))=v∧
    zhH (fun t=>density (amplitude R v a) t * (R * arcY (amplitude R v a) t))=0:=by
  constructor
  · simp_rw [mul_left_comm _ R]
    rw [zCT,zCO hR hv hquad]
    field_simp
  · simp_rw [mul_left_comm _ R]
    rw [zCT,zMh,mul_zero]
end SR.zax
end
section
open Filter
open scoped Topology ContDiff
namespace SR.zax
public def clock (a t:ℝ):ℝ:=t + a ^ 2 / (2 * (2 + a ^ 2)) * Real.sin (2 * t)
lemma Zuh (a t:ℝ):
    density a t=1 + a ^ 2 / (2 + a ^ 2) * Real.cos (2 * t):=by
  rw [Real.cos_two_mul]
  unfold density
  have h:2 + a ^ 2≠ 0:=by positivity
  field_simp [(ztT a).ne',h]
  ring
lemma zn2 (a t:ℝ):HasDerivAt (clock a) (density a t) t:=by
  have hs:=(Real.hasDerivAt_sin (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)
  have h:=(hasDerivAt_id t).add (hs.const_mul (a ^ 2 / (2 * (2 + a ^ 2))))
  change HasDerivAt (fun t=>t + a ^ 2 / (2 * (2 + a ^ 2)) * Real.sin (2 * t)) _ t
  have h':HasDerivAt (fun t=>t + a ^ 2 / (2 * (2 + a ^ 2)) * Real.sin (2 * t))
      (1 + a ^ 2 / (2 * (2 + a ^ 2)) * (Real.cos (2 * t) * (2 * 1))) t:=h
  refine h'.congr_deriv ?_
  rw [Zuh]
  have hd:2 + a ^ 2≠ 0:=by positivity
  field_simp [hd]
lemma zpQ (a:ℝ):StrictMono (clock a):=by
  apply strictMono_of_deriv_pos
  intro t
  rw [(zn2 a t).deriv]
  exact zp4 a t
lemma zIT (a:ℝ):Continuous (clock a):=
  (show Differentiable ℝ (clock a) from fun t=>(zn2 a t).differentiableAt).continuous
lemma zCY (a t:ℝ):clock a (t + 2 * Real.pi)=clock a t + 2 * Real.pi:=by
  unfold clock
  rw [show 2 * (t + 2 * Real.pi)=(2 * t + 2 * Real.pi) + 2 * Real.pi by ring]
  rw [Real.sin_add_two_pi,Real.sin_add_two_pi]
  ring
lemma zSy (a t:ℝ):
    |clock a t - t| ≤ |a ^ 2 / (2 * (2 + a ^ 2))| :=by
  unfold clock
  rw [add_sub_cancel_left,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
lemma zIU (a:ℝ):Function.Surjective (clock a):=by
  let C:= |a ^ 2 / (2 * (2 + a ^ 2))|
  have hlo (t:ℝ):t - C≤ clock a t:=by
    have h:=(abs_le.mp (zSy a t)).1
    dsimp [C]
    linarith
  have hhi (t:ℝ):clock a t≤ t + C:=by
    have h:=(abs_le.mp (zSy a t)).2
    dsimp [C]
    linarith
  apply (zIT a).surjective
  · apply tendsto_atTop_mono hlo
    simpa only [sub_eq_add_neg,id_eq] using tendsto_atTop_add_const_right atTop (-C) tendsto_id
  · exact tendsto_atBot_mono hhi (tendsto_atBot_add_const_right atBot C tendsto_id)
end SR.zax
end
section
open Filter
open scoped Topology ContDiff
namespace SR.zax
lemma ZnL:ContDiff ℝ ∞ (fun z:ℝ × ℝ=>clock z.1 z.2):=by
  apply contDiff_snd.add
  apply ContDiff.mul
  · exact (contDiff_fst.pow 2).div
      (contDiff_const.mul (contDiff_const.add (contDiff_fst.pow 2)))
      (fun z=>by positivity)
  · exact (contDiff_const.mul contDiff_snd).sin
public def zb3 (a θ:ℝ):ℝ:=Function.invFun (clock a) θ
@[simp] lemma zkx (a θ:ℝ):clock a (zb3 a θ)=θ:=
  Function.rightInverse_invFun (zIU a) θ
@[simp] lemma zsc (a t:ℝ):zb3 a (clock a t)=t:=
  Function.leftInverse_invFun (zpQ a).injective t
@[simp] lemma zrv (a:ℝ):clock a 0=0:=by simp [clock]
@[simp] lemma XpU (a:ℝ):zb3 a 0=0:=by
  simpa only [zrv] using zsc a 0
lemma zEE (a θ:ℝ):
    zb3 a (θ + 2 * Real.pi)=zb3 a θ + 2 * Real.pi:=by
  apply (zpQ a).injective
  rw [zkx,zCY,zkx]
private def zKE (z:(ℝ × ℝ) × ℝ):ℝ:=clock z.1.1 z.2 - z.1.2
private lemma zV8:ContDiff ℝ ∞ zKE:=by
  exact (ZnL.comp (contDiff_fst.fst.prodMk contDiff_snd)).sub contDiff_fst.snd
private lemma Zu5 (a θ t:ℝ):
    fderiv ℝ zKE ((a,θ),t) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ=
      ContinuousLinearMap.toSpanSingleton ℝ (density a t):=by
  have he:=zV8.differentiable (by norm_num)
  have hi:HasFDerivAt (fun s:ℝ=>((a,θ),s))
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ) t:=by
    exact hasFDerivAt_prodMk_right (a,θ) t
  have hcomp:=he.differentiableAt.hasFDerivAt.comp t hi
  have hderiv:=((zn2 a t).sub_const θ).hasFDerivAt
  exact hcomp.unique hderiv
private lemma Zu7 (a θ t:ℝ):
    (fderiv ℝ zKE ((a,θ),t) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible:=by
  rw [Zu5]
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g:=ContinuousLinearMap.toSpanSingleton ℝ (density a t)⁻¹)
  · ext
    simp [ContinuousLinearMap.toSpanSingleton_apply,(zp4 a t).ne']
  · ext
    simp [ContinuousLinearMap.toSpanSingleton_apply,(zp4 a t).ne']
lemma zzX:ContDiff ℝ ∞ (fun z:ℝ × ℝ=>zb3 z.1 z.2):=by
  rw [contDiff_iff_contDiffAt]
  intro z
  let u:(ℝ × ℝ) × ℝ:=(z,zb3 z.1 z.2)
  have hc:=zV8.contDiffAt (x:=u)
  have hn:(∞ :ℕ∞ω)≠ 0:=by simp
  have hi:=Zu7 z.1 z.2 (zb3 z.1 z.2)
  have hs:=hc.contDiffAt_implicitFunction hn hi
  have he:=hc.eventually_apply_implicitFunction hn hi
  have heq:(fun w:ℝ × ℝ=>zb3 w.1 w.2)=ᶠ[𝓝 z]
      hc.implicitFunction hn hi:=by
    filter_upwards [he] with w hw
    apply (zpQ w.1).injective
    rw [zkx]
    change clock w.1 (hc.implicitFunction hn hi w) - w.2=
      clock z.1 (zb3 z.1 z.2) - z.2 at hw
    rw [zkx,sub_self] at hw
    exact (sub_eq_zero.mp hw).symm
  exact hs.congr_of_eventuallyEq heq
end SR.zax
end
section
open scoped ContDiff
namespace SR.zax
public def zoj (a θ:ℝ):ℝ:=arcX a (zb3 a θ)
public def zpl (a θ:ℝ):ℝ:=arcY a (zb3 a θ)
lemma ZOD:ContDiff ℝ ∞ (fun z:ℝ × ℝ=>zoj z.1 z.2):=
  zH5.comp (contDiff_fst.prodMk zzX)
lemma ZOG:ContDiff ℝ ∞ (fun z:ℝ × ℝ=>zpl z.1 z.2):=
  zRi.comp (contDiff_fst.prodMk zzX)
lemma ZOI (a θ:ℝ):zoj a θ ^ 2 + zpl a θ ^ 2=1:=
  ZkG a (zb3 a θ)
lemma ZOC (a:ℝ):Function.Periodic (zoj a) (2 * Real.pi):=by
  intro θ
  simp only [zoj,zEE]
  exact ZkB a _
lemma ZOF (a:ℝ):Function.Periodic (zpl a) (2 * Real.pi):=by
  intro θ
  simp only [zpl,zEE]
  exact ZkD a _
@[simp] lemma ZOE (θ:ℝ):zoj 0 θ=1:=ZkC _
@[simp] lemma ZOH (θ:ℝ):zpl 0 θ=0:=ZkE _
lemma zMi (a:ℝ) {f:ℝ→ ℝ} (hf:Continuous f):
    zhH (fun θ=>f (zb3 a θ))=
      zhH (fun t=>density a t * f t):=by
  have hi:Continuous (zb3 a):=
    (zzX.comp (contDiff_const.prodMk contDiff_id)).continuous
  have hd:Continuous (density a):=
    (zVB.comp (contDiff_const.prodMk contDiff_id)).continuous
  have hsub:=intervalIntegral.integral_comp_mul_deriv
    (a:=0) (b:=2 * Real.pi) (f:=clock a) (f':=density a)
    (g:=fun θ=>f (zb3 a θ))
    (fun t _=>zn2 a t) hd.continuousOn (hf.comp hi)
  have hend:clock a (2 * Real.pi)=2 * Real.pi:=by
    simpa using zCY a 0
  simp only [Function.comp_apply,zsc,zrv,hend] at hsub
  unfold zhH
  rw [← hsub]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  exact mul_comm _ _
lemma ZEM (a:ℝ):
    zhH (zoj a)=(1 - a ^ 2 / 2) / (1 + a ^ 2 / 2):=by
  exact (zMi a
    (zH5.comp (contDiff_const.prodMk contDiff_id)).continuous).trans (zAh a)
lemma zZ9 (a:ℝ):zhH (zpl a)=0:=by
  exact (zMi a
    (zRi.comp (contDiff_const.prodMk contDiff_id)).continuous).trans (zMh a)
lemma XCB {R v a:ℝ} (hR:0 < R) (hv:0 < v)
    (hquad:R ^ 2=v ^ 2 + a ^ 2):
    zhH (fun θ=>R * zoj (amplitude R v a) θ)=v∧
    zhH (fun θ=>R * zpl (amplitude R v a) θ)=0:=by
  constructor
  · rw [zCT]
    have h:=zMi (amplitude R v a) (f:=arcX (amplitude R v a))
      (zH5.comp (contDiff_const.prodMk contDiff_id)).continuous
    change zhH (zoj (amplitude R v a))=_ at h
    rw [h,zCO hR hv hquad]
    field_simp
  · rw [zCT,zZ9,mul_zero]
end SR.zax
end
section
open scoped ContDiff
namespace SR.zax
public def zfE (a t:ℝ):ℝ:=2 * Real.arctan (a * Real.cos t)
public def angle (a θ:ℝ):ℝ:=zfE a (zb3 a θ)
lemma zIh:ContDiff ℝ ∞ (fun z:ℝ × ℝ=>zfE z.1 z.2):=
  contDiff_const.mul ((contDiff_fst.mul contDiff_snd.cos).arctan)
lemma zH3:ContDiff ℝ ∞ (fun z:ℝ × ℝ=>angle z.1 z.2):=
  zIh.comp (contDiff_fst.prodMk zzX)
lemma zJ5 (a t:ℝ):Real.cos (zfE a t)=arcX a t:=by
  rw [zfE,Real.cos_two_mul,Real.cos_sq_arctan]
  unfold arcX
  field_simp [(znz a t).ne']
  ring
lemma ZfJ (a t:ℝ):Real.sin (zfE a t)=arcY a t:=by
  rw [zfE,Real.sin_two_mul,Real.sin_arctan,Real.cos_arctan]
  unfold arcY
  have hs:Real.sqrt (1 + (a * Real.cos t) ^ 2)≠ 0:=
    (Real.sqrt_pos.2 (znz a t)).ne'
  field_simp [hs]
  rw [Real.sq_sqrt (by positivity)]
lemma cos_angle (a θ:ℝ):Real.cos (angle a θ)=zoj a θ:=
  zJ5 a (zb3 a θ)
lemma sin_angle (a θ:ℝ):Real.sin (angle a θ)=zpl a θ:=
  ZfJ a (zb3 a θ)
lemma zYk (a t:ℝ):
    HasDerivAt (zfE a) (-2 * a * Real.sin t / (1 + (a * Real.cos t) ^ 2)) t:=by
  have h':HasDerivAt (zfE a)
      (2 * (1 / (1 + (a * Real.cos t) ^ 2) * (a * -Real.sin t))) t:=
    ((Real.hasDerivAt_cos t).const_mul a).arctan.const_mul 2
  refine h'.congr_deriv ?_
  field_simp [(znz a t).ne']
lemma zLC (a θ:ℝ):
    HasDerivAt (zb3 a) (density a (zb3 a θ))⁻¹ θ:=by
  have hi:Differentiable ℝ (zb3 a):=
    (zzX.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hc:=(zn2 a (zb3 a θ)).comp θ (hi θ).hasDerivAt
  have hid:(fun x=>clock a (zb3 a x))=id:=by funext x; simp
  change HasDerivAt (fun x=>clock a (zb3 a x)) _ θ at hc
  rw [hid] at hc
  have heq:density a (zb3 a θ) * deriv (zb3 a) θ=1:=
    hc.unique (hasDerivAt_id θ)
  refine (hi θ).hasDerivAt.congr_deriv ?_
  apply mul_left_cancel₀ (zp4 a (zb3 a θ)).ne'
  rw [mul_inv_cancel₀ (zp4 a (zb3 a θ)).ne',heq]
lemma Zum (a θ:ℝ):
    deriv (angle a) θ=
      (-2 * a * Real.sin (zb3 a θ) /
        (1 + (a * Real.cos (zb3 a θ)) ^ 2)) *
          (density a (zb3 a θ))⁻¹:=
  ((zYk a (zb3 a θ)).comp θ
    (zLC a θ)).deriv
lemma Zun {a θ:ℝ} (ha:a≠ 0):
    deriv (angle a) θ=0↔Real.sin (zb3 a θ)=0:=by
  rw [Zum]
  simp [(zp4 a (zb3 a θ)).ne',(znz a (zb3 a θ)).ne',ha]
end SR.zax
end
section
namespace SR.zax
lemma zSz (a:ℝ) {t:ℝ} (ht:Real.sin t=0):clock a t=t:=by
  simp [clock,Real.sin_two_mul,ht]
lemma zYZ (a:ℝ) {t:ℝ} (ht:Real.sin t=0):
    zb3 a t=t:=by
  apply (zpQ a).injective
  rw [zkx,zSz a ht]
lemma ZQ9 (a θ:ℝ):
    Real.sin (zb3 a θ)=0↔Real.sin θ=0:=by
  constructor
  · intro h
    have ht:=zSz a h
    rw [zkx] at ht
    rwa [ht]
  · intro h
    rwa [zYZ a h]
lemma zVC {a θ:ℝ} (ha:a≠ 0):
    deriv (angle a) θ=0↔Real.sin θ=0:=
  (Zun ha).trans (ZQ9 a θ)
lemma Zkv {a θ:ℝ} (ha:a≠ 0) (hθ:θ∈ Set.Ico 0 (2 * Real.pi)):
    deriv (angle a) θ=0↔θ=0 ∨ θ=Real.pi:=by
  rw [zVC ha]
  constructor
  · intro h
    by_cases hp:θ < Real.pi
    · left
      exact (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_pos,hθ.1]) hp).mp h
    · right
      have hs:Real.sin (θ - Real.pi)=0:=by
        simp [Real.sin_sub,h]
      have hz:=(Real.sin_eq_zero_iff_of_lt_of_lt
        (x:=θ - Real.pi) (by linarith [Real.pi_pos]) (by linarith [hθ.2])).mp hs
      linarith
  · rintro (rfl | rfl) <;> simp
@[simp] lemma Xav (a:ℝ):angle a 0=2 * Real.arctan a:=by
  simp [angle,zfE]
lemma Xau (a:ℝ):angle a Real.pi= -2 * Real.arctan a:=by
  rw [angle,zYZ a Real.sin_pi]
  simp [zfE,Real.arctan_neg]
end SR.zax
end
section
open scoped ContDiff
namespace SR.zax
public def zfF (a A s h t:ℝ):ℝ:=
  h + (1 - s) * zfE a t + s * (A * Real.cos t)
lemma zLB (a A s h t:ℝ):
    HasDerivAt (zfF a A s h)
      (-Real.sin t * ((1 - s) * (2 * a / (1 + (a * Real.cos t) ^ 2)) + s * A)) t:=by
  have hd:=(((zYk a t).const_mul (1 - s)).add
    (((Real.hasDerivAt_cos t).const_mul A).const_mul s)).const_add h
  have heq:(fun x=>h + ((fun y=>(1 - s) * zfE a y) + fun y=>s * (A * Real.cos y)) x)=
      zfF a A s h:=by
    funext u; simp only [zfF,Pi.add_apply]; ring
  rw [heq] at hd
  exact hd.congr_deriv (by ring)
lemma zRH {a A s:ℝ} (ha:0 < a) (hA:0 < A)
    (hs:0≤ s) (hs1:s≤ 1) (t:ℝ):
    0 < (1 - s) * (2 * a / (1 + (a * Real.cos t) ^ 2)) + s * A:=by
  have hd:0 < 2 * a / (1 + (a * Real.cos t) ^ 2):=
    div_pos (by positivity) (znz a t)
  by_cases hz:s=0
  · simpa only [hz,sub_zero,one_mul,zero_mul,add_zero] using hd
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr hs1) hd.le) (mul_pos (lt_of_le_of_ne hs (Ne.symm hz)) hA)
lemma XbZ {a A s:ℝ} (ha:0 < a) (hA:0 < A)
    (hs:0≤ s) (hs1:s≤ 1) (h t:ℝ):
    deriv (zfF a A s h) t=0↔Real.sin t=0:=by
  rw [(zLB a A s h t).deriv]
  simp [(zRH ha hA hs hs1 t).ne']
lemma zIk (a A s h:ℝ):
    zfF a A s h 0=h + ((1 - s) * (2 * Real.arctan a) + s * A):=by
  simp [zfF,zfE]
  ring
lemma zIj (a A s h:ℝ):
    zfF a A s h Real.pi=h - ((1 - s) * (2 * Real.arctan a) + s * A):=by
  simp [zfF,zfE,Real.arctan_neg]
  ring
lemma XpR {A β:ℝ} (hA:Real.pi≤ A)
    (hβ:β∈ Set.Icc (-Real.pi) Real.pi):
    ∃ t∈ Set.Icc (0:ℝ) Real.pi,A * Real.cos t=β:=by
  have hAp:0 < A:=lt_of_lt_of_le Real.pi_pos hA
  have hl: -1≤ β / A:=(le_div_iff₀ hAp).2 (by linarith [hβ.1])
  have hu:β / A≤ 1:=(div_le_iff₀ hAp).2 (by linarith [hβ.2])
  refine ⟨Real.arccos (β / A),⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩,?_⟩
  rw [Real.cos_arccos hl hu]
  field_simp
end SR.zax
end
section
open Set Metric MeasureTheory
open scoped ContDiff
namespace SR.zb2
public def zvR (φ:ContDiffBump (0:ℝ)) (c t:ℝ):ℝ:=
  φ (Real.sin (Real.pi * (t - c)))
lemma Zm2 (φ:ContDiffBump (0:ℝ)) (c:ℝ):
    ContDiff ℝ ∞ (zvR φ c):=
  φ.contDiff.comp ((contDiff_const.mul (contDiff_id.sub contDiff_const)).sin)
lemma Zm1 (φ:ContDiffBump (0:ℝ)) (c:ℝ):
    Function.Periodic (zvR φ c) 1:=by
  intro t
  unfold zvR
  rw [show Real.pi * (t + 1 - c)=Real.pi * (t - c) + Real.pi by ring]
  rw [Real.sin_add_pi,φ.neg]
lemma Zm0 (φ:ContDiffBump (0:ℝ)) (c:ℝ):zvR φ c c=1:=by
  simp only [zvR,sub_self,mul_zero,Real.sin_zero]
  exact φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le)
private lemma ZRa {c t:ℝ} (hc:c∈ Ioo (0:ℝ) 1)
    (ht:t∈ Icc (0:ℝ) 1) (hne:t≠ c):Real.sin (Real.pi * (t - c))≠ 0:=by
  rw [ne_eq,Real.sin_eq_zero_iff_of_lt_of_lt]
  · exact mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hne)
  · have h: -1 < t - c:=by linarith [hc.2,ht.1]
    simpa using mul_lt_mul_of_pos_left h Real.pi_pos
  · have h:t - c < 1:=by linarith [hc.1,ht.2]
    simpa using mul_lt_mul_of_pos_left h Real.pi_pos
lemma Zwy {c:ℝ} (hc:c∈ Ioo (0:ℝ) 1)
    {V:Set ℝ} (hV:IsOpen V) (hcV:c∈ V):
    ∃ ψ:ℝ→ ℝ,ContDiff ℝ ∞ ψ∧Function.Periodic ψ 1∧
      (∀ t,0≤ ψ t)∧(∫ t in 0..1,ψ t)=1∧
      ∀ t∈ Icc (0:ℝ) 1,t ∉ V→ ψ t=0:=by
  let K:=Icc (0:ℝ) 1 \ V
  have hK:IsCompact K:=isCompact_Icc.diff hV
  have hf:Continuous (fun t:ℝ=> |Real.sin (Real.pi * (t - c))|):=by fun_prop
  have hr: ∃ r:ℝ,0 < r∧ ∀ t∈ K,r≤ |Real.sin (Real.pi * (t - c))| :=by
    by_cases hne:K.Nonempty
    · obtain ⟨t,ht,hmin⟩:=hK.exists_isMinOn hne hf.continuousOn
      refine ⟨|Real.sin (Real.pi * (t - c))|,abs_pos.mpr ?_,hmin⟩
      apply ZRa hc ht.1
      intro heq
      exact ht.2 (heq ▸ hcV)
    · exact ⟨1,zero_lt_one,fun t ht=>(hne ⟨t,ht⟩).elim⟩
  obtain ⟨r,hr,hbound⟩:=hr
  let φ:ContDiffBump (0:ℝ):=⟨r / 4,r / 2,by positivity,by linarith⟩
  let f:=zvR φ c
  have hfs:ContDiff ℝ ∞ f:=Zm2 φ c
  have hfn (t:ℝ):0≤ f t:=φ.nonneg
  have hfc:f c=1:=Zm0 φ c
  have hfi:0 < ∫ t in 0..1,f t:=
    intervalIntegral.integral_pos zero_lt_one hfs.continuous.continuousOn
      (fun t _=>hfn t) ⟨c,⟨hc.1.le,hc.2.le⟩,by rw [hfc]; norm_num⟩
  let ψ:ℝ→ ℝ:=fun t=>f t / ∫ s in 0..1,f s
  refine ⟨ψ,hfs.div_const _,?_,?_,?_,?_⟩
  · intro t
    change f (t + 1) / _=f t / _
    exact congrArg (fun x:ℝ=>x / ∫ s in 0..1,f s) (Zm1 φ c t)
  · intro t
    exact div_nonneg (hfn t) hfi.le
  · change (∫ t in 0..1,f t / _)=1
    rw [intervalIntegral.integral_div,div_self hfi.ne']
  · intro t ht htV
    have hz:f t=0:=by
      apply φ.zero_of_le_dist
      change r / 2≤ dist (Real.sin (Real.pi * (t - c))) 0
      rw [Real.dist_eq,sub_zero]
      exact (by linarith:r / 2≤ r).trans (hbound t ⟨ht,htV⟩)
    change f t / _=0
    rw [hz,zero_div]
end SR.zb2
end
section
open Set Metric MeasureTheory
open scoped ContDiff
namespace SR.zb2
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
lemma ZvZ {f:ℝ→ E} (hf:Continuous f)
    {c ε:ℝ} (hc:c∈ Ioo (0:ℝ) 1) (hε:0 < ε):
    ∃ ψ:ℝ→ ℝ,ContDiff ℝ ∞ ψ∧Function.Periodic ψ 1∧
      (∀ t,0≤ ψ t)∧(∫ t in 0..1,ψ t)=1∧
      ‖(∫ t in 0..1,ψ t • f t) - f c‖ < ε:=by
  let V:=f ⁻¹' ball (f c) (ε / 2)
  have hV:IsOpen V:=isOpen_ball.preimage hf
  have hcV:c∈ V:=mem_ball_self (by positivity)
  obtain ⟨ψ,hψ,hper,hnonneg,hmass,hsupp⟩:=Zwy hc hV hcV
  refine ⟨ψ,hψ,hper,hnonneg,hmass,?_⟩
  have hconst:Continuous (fun t=>ψ t • f c):=hψ.continuous.smul continuous_const
  have hprod:Continuous (fun t=>ψ t • f t):=hψ.continuous.smul hf
  have heq:(∫ t in 0..1,ψ t • f t) - f c=
      ∫ t in 0..1,ψ t • (f t - f c):=by
    simp_rw [smul_sub]
    rw [intervalIntegral.integral_sub (hprod.intervalIntegrable _ _)
      (hconst.intervalIntegrable _ _),intervalIntegral.integral_smul_const,hmass,one_smul]
  have hb (t:ℝ) (ht:t∈ Icc (0:ℝ) 1):
      ‖ψ t • (f t - f c)‖ ≤ ψ t * (ε / 2):=by
    by_cases hz:ψ t=0
    · simp [hz]
    · have htV:t∈ V:=by
        by_contra h
        exact hz (hsupp t ht h)
      have hd:‖f t - f c‖ < ε / 2:=by
        simpa only [V,mem_preimage,mem_ball,dist_eq_norm] using htV
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hnonneg t)]
      exact mul_le_mul_of_nonneg_left hd.le (hnonneg t)
  rw [heq]
  calc
    _≤ ∫ t in 0..1,ψ t * (ε / 2):=by
      exact intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (Filter.Eventually.of_forall (fun t ht=>hb t ⟨ht.1.le,ht.2⟩))
        ((hψ.continuous.mul_const (ε / 2)).intervalIntegrable _ _)
    _=ε / 2:=by rw [intervalIntegral.integral_mul_const,hmass,one_mul]
    _ < ε:=by linarith
end SR.zb2
end
section
open Set Filter Metric
open scoped ContDiff Topology BigOperators
namespace SR.zb2
public abbrev Columns:=Fin 3→ Moments
public def zgH (C:Columns):Moments→L[ℝ] Moments:=
  ∑ i:Fin 3,(ContinuousLinearMap.proj i).smulRight (C i)
lemma zSF:ContDiff ℝ ∞ zgH:=by
  apply ContDiff.sum
  intro i _
  exact contDiff_const.smulRight (contDiff_apply ℝ Moments i)
lemma Xtm (p:ℝ→ Plane) (ψ:Fin 3→ ℝ→ ℝ):
    zm0 p ψ=zgH (fun i=>column p (ψ i)):=rfl
lemma Zfy {p:ℝ→ Plane} (hp:Continuous p)
    {t:Fin 3→ ℝ} (ht: ∀ i,t i∈ Ioo (0:ℝ) 1)
    {c:Plane} {w:Moments}
    (hM:(zgH (fun i=>augment (p (t i)))).IsInvertible)
    (hw: ∀ i,0 < w i)
    (hbary:zgH (fun i=>augment (p (t i))) w=augment c):
    ∃ ψ:Fin 3→ ℝ→ ℝ,(∀ i,ContDiff ℝ ∞ (ψ i))∧
      (∀ i,Function.Periodic (ψ i) 1)∧(∀ i x,0≤ ψ i x)∧
      (∀ i,(∫ x in 0..1,ψ i x)=1)∧
      ∃ ε:ℝ,0 < ε∧(zm0 p ψ).IsInvertible∧
        ∀ i,0 < weights p ψ ε c i:=by
  let C₀:Columns:=fun i=>augment (p (t i))
  let W:Columns × ℝ→ Moments:=fun z=>
    (zgH z.1).inverse (augment c - z.2 • background p)
  have hsource:ContDiff ℝ ∞ (fun z:Columns × ℝ=>augment c - z.2 • background p):=
    contDiff_const.sub (contDiff_snd.smul contDiff_const)
  have hi:ContDiffAt ℝ ∞ (fun z:Columns × ℝ=>(zgH z.1).inverse) (C₀,0):=
    hM.contDiffAt_map_inverse.comp (C₀,0)
      (zSF.comp contDiff_fst).contDiffAt
  have hW:ContDiffAt ℝ ∞ W (C₀,0):=hi.clm_apply hsource.contDiffAt
  have hW₀:W (C₀,0)=w:=by
    change (zgH C₀).inverse (augment c - (0:ℝ) • background p)=w
    rw [zero_smul,sub_zero,← hbary,hM.inverse_apply_self]
  have hnearM: ∀ᶠ z:Columns × ℝ in 𝓝 (C₀,0),(zgH z.1).IsInvertible:=
    (zSF.comp contDiff_fst).continuous.continuousAt.eventually (zsw hM)
  have hnearW: ∀ᶠ z:Columns × ℝ in 𝓝 (C₀,0),∀ i,0 < W z i:=by
    rw [Filter.eventually_all]
    intro i
    exact ((continuous_apply i).continuousAt.comp hW.continuousAt).eventually_const_lt
      (by change 0 < W (C₀,0) i; rw [hW₀]; exact hw i)
  obtain ⟨δ,hδ,hball⟩:=Metric.mem_nhds_iff.mp (hnearM.and hnearW)
  have hchoose (i:Fin 3):=ZvZ (zvG.comp hp) (ht i) hδ
  choose ψ hψ hper hn hm hclose using hchoose
  let C:Columns:=fun i=>column p (ψ i)
  have hC:‖C - C₀‖ < δ:=by
    apply (pi_norm_lt_iff hδ).mpr
    intro i
    exact hclose i
  have hz:(C,δ / 2)∈ ball (C₀,0) δ:=by
    rw [mem_ball,Prod.dist_eq]
    apply max_lt
    · simpa only [dist_eq_norm] using hC
    · rw [Real.dist_eq,sub_zero,abs_of_pos (by positivity:0 < δ / 2)]
      linarith
  have hgood:=hball hz
  exact ⟨ψ,hψ,hper,hn,hm,δ / 2,by positivity,hgood.1,hgood.2⟩
end SR.zb2
end
section
open scoped Matrix BigOperators
namespace SR.zb2
public def triangle (e:Plane):Fin 3→ Plane:=
  ![e,![-e 0 / 2 - Real.sqrt 3 / 2 * e 1,-e 1 / 2 + Real.sqrt 3 / 2 * e 0],
    ![-e 0 / 2 + Real.sqrt 3 / 2 * e 1,-e 1 / 2 - Real.sqrt 3 / 2 * e 0]]
public def zBV (r:ℝ):Moments:= ![(1 + 2 * r) / 3,(1 - r) / 3,(1 - r) / 3]
lemma ZVm {r:ℝ} (hr:0≤ r) (hr1:r < 1) (i:Fin 3):
    0 < zBV r i:=by
  fin_cases i <;> simp [zBV] <;> linarith
lemma ZVn (e:Plane) (r:ℝ):
    zgH (fun i=>augment (triangle e i)) (zBV r)=augment (r • e):=by
  ext i
  fin_cases i <;>
    simp [zgH,triangle,zBV,augment,Fin.sum_univ_three] <;> ring
lemma ZVo {e:Plane} (he:e 0 ^ 2 + e 1 ^ 2=1):
    Matrix.det (Matrix.of (fun i j:Fin 3=>augment (triangle e j) i))=3 * Real.sqrt 3 / 2:=by
  calc
    _=(3 * Real.sqrt 3 / 2) * (e 0 ^ 2 + e 1 ^ 2):=by
      rw [Matrix.det_fin_three (Matrix.of (fun i j:Fin 3=>augment (triangle e j) i))]
      simp [triangle,augment,Matrix.cons_val_two,Fin.isValue]
      ring
    _=_:=by rw [he,mul_one]
lemma ZVp {e:Plane} (he:e 0 ^ 2 + e 1 ^ 2=1):
    (zgH (fun i=>augment (triangle e i))).IsInvertible:=by
  let M:Matrix (Fin 3) (Fin 3) ℝ:=Matrix.of (fun i j=>augment (triangle e j) i)
  have hd:IsUnit M.det:=by
    rw [ZVo he]
    exact isUnit_iff_ne_zero.mpr (by positivity)
  have hm:IsUnit M:=(Matrix.isUnit_iff_isUnit_det M).mpr hd
  have heval (x:Moments):M.mulVec x=zgH (fun i=>augment (triangle e i)) x:=by
    ext i
    simp [M,Matrix.mulVec,dotProduct,zgH,mul_comm]
  have hi:Function.Injective (zgH (fun i=>augment (triangle e i))):=by
    intro x y h
    apply (Matrix.mulVec_injective_iff_isUnit.mpr hm)
    simpa only [heval] using h
  have hs:=LinearMap.surjective_of_injective
    (f:=(zgH (fun i=>augment (triangle e i))).toLinearMap) hi
  exact ⟨(LinearEquiv.ofBijective _ ⟨hi,hs⟩).toContinuousLinearEquiv,rfl⟩
lemma ZVq {e:Plane} (he:e 0 ^ 2 + e 1 ^ 2=1) (i:Fin 3):
    (triangle e i) 0 ^ 2 + (triangle e i) 1 ^ 2=1:=by
  have hs:Real.sqrt 3 ^ 2=3:=Real.sq_sqrt (by norm_num)
  fin_cases i
  · exact he
  · change (-e 0 / 2 - Real.sqrt 3 / 2 * e 1) ^ 2 +
      (-e 1 / 2 + Real.sqrt 3 / 2 * e 0) ^ 2=1
    ring_nf
    rw [hs]
    nlinarith [he]
  · change (-e 0 / 2 + Real.sqrt 3 / 2 * e 1) ^ 2 +
      (-e 1 / 2 - Real.sqrt 3 / 2 * e 0) ^ 2=1
    ring_nf
    rw [hs]
    nlinarith [he]
end SR.zb2
end
section
open Set
namespace SR.zb2
lemma ZM8 {c:Plane} (hc:c 0 ^ 2 + c 1 ^ 2 < 1):
    ∃ (r:ℝ) (e:Plane),0≤ r∧r < 1∧e 0 ^ 2 + e 1 ^ 2=1∧c=r • e:=by
  let r:=Real.sqrt (c 0 ^ 2 + c 1 ^ 2)
  have hr:0≤ r:=Real.sqrt_nonneg _
  have hr2:r ^ 2=c 0 ^ 2 + c 1 ^ 2:=Real.sq_sqrt (by positivity)
  have hr1:r < 1:=by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (by positivity) hc
  by_cases hz:r=0
  · have hc0:c 0=0:=by nlinarith
    have hc1:c 1=0:=by nlinarith
    refine ⟨0,![1,0],le_rfl,zero_lt_one,by norm_num,?_⟩
    ext i
    fin_cases i <;> simp [hc0,hc1]
  · let e:Plane:=fun i=>c i / r
    refine ⟨r,e,hr,hr1,?_,?_⟩
    · change (c 0 / r) ^ 2 + (c 1 / r) ^ 2=1
      field_simp
      nlinarith [hr2]
    · ext i
      change c i=r * (c i / r)
      field_simp
lemma ZWC {e:Plane} (he:e 0 ^ 2 + e 1 ^ 2=1):
    ∃ β∈ Icc (-Real.pi) Real.pi,Real.cos β=e 0∧Real.sin β=e 1:=by
  let z:ℂ:=⟨e 0,e 1⟩
  have hn:‖z‖ =1:=by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    change Real.sqrt (e 0 ^ 2 + e 1 ^ 2)=1
    rw [he,Real.sqrt_one]
  have hz:z≠ 0:=by
    intro h
    rw [h,norm_zero] at hn
    norm_num at hn
  refine ⟨Complex.arg z,⟨(Complex.neg_pi_lt_arg z).le,Complex.arg_le_pi z⟩,?_,?_⟩
  · rw [Complex.cos_arg hz,hn,div_one]
  · rw [Complex.sin_arg,hn,div_one]
end SR.zb2
end
section
open Set
open scoped ContDiff
namespace SR.zb2
public def zwM (A h t:ℝ):Plane:=
  ![Real.cos (h + A * Real.cos (2 * Real.pi * t)),
    Real.sin (h + A * Real.cos (2 * Real.pi * t))]
lemma XpQ (A h:ℝ):Continuous (zwM A h):=by
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun t=>Real.cos (h + A * Real.cos (2 * Real.pi * t)))
    fun_prop
  · change Continuous (fun t=>Real.sin (h + A * Real.cos (2 * Real.pi * t)))
    fun_prop
lemma zYY {A h:ℝ} (hA:Real.pi + |h| < A)
    {e:Plane} (he:e 0 ^ 2 + e 1 ^ 2=1):
    ∃ t∈ Ioo (0:ℝ) 1,zwM A h t=e:=by
  obtain ⟨β,hβ,hcos,hsin⟩:=ZWC he
  have hAp:0 < A:=lt_of_lt_of_le Real.pi_pos (by linarith [abs_nonneg h])
  have hlo: -1 < (β - h) / A:=(lt_div_iff₀ hAp).mpr (by linarith [le_abs_self h,hβ.1])
  have hhi:(β - h) / A < 1:=(div_lt_iff₀ hAp).mpr (by linarith [neg_abs_le h,hβ.2])
  let x:=Real.arccos ((β - h) / A)
  have hx0:0 < x:=Real.arccos_pos.mpr hhi
  have hxπ:x < Real.pi:=Real.arccos_lt_pi.mpr hlo
  have hp:0 < 2 * Real.pi:=by positivity
  refine ⟨x / (2 * Real.pi),⟨div_pos hx0 hp,(div_lt_one hp).mpr (by linarith [Real.pi_pos])⟩,?_⟩
  have hcancel:2 * Real.pi * (x / (2 * Real.pi))=x:=by field_simp
  have hcx:Real.cos x=(β - h) / A:=Real.cos_arccos hlo.le hhi.le
  have harg:h + A * ((β - h) / A)=β:=by field_simp; ring
  ext i
  fin_cases i <;> simp [zwM,hcancel,hcx,harg,hcos,hsin]
end SR.zb2
end
section
open Set
open scoped ContDiff
namespace SR.zb2
variable {B:Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
lemma Zc5
    {p:B→ ℝ→ Plane} {c:B→ Plane}
    (hp:ContDiff ℝ ∞ (fun z:B × ℝ=>p z.1 z.2)) (hc:ContDiff ℝ ∞ c)
    {b₀:B} (hc₀:c b₀ 0 ^ 2 + c b₀ 1 ^ 2 < 1)
    (hcover: ∀ e:Plane,e 0 ^ 2 + e 1 ^ 2=1→ ∃ t∈ Ioo (0:ℝ) 1,p b₀ t=e):
    ∃ U:Set B,IsOpen U∧b₀∈ U∧ ∃ ρ:B × ℝ→ ℝ,
      ContDiffOn ℝ ∞ ρ (U ×ˢ univ)∧
      (∀ b∈ U,∀ t,0 < ρ (b,t))∧
      (∀ b,Function.Periodic (fun t=>ρ (b,t)) 1)∧
      ∀ b∈ U,(∫ t in 0..1,ρ (b,t) • augment (p b t))=augment (c b):=by
  obtain ⟨r,e,hr,hr1,he,hce⟩:=ZM8 hc₀
  choose t ht hpt using fun i:Fin 3=>hcover (triangle e i) (ZVq he i)
  have hcols:(fun i=>augment (p b₀ (t i)))=fun i=>augment (triangle e i):=by
    funext i
    rw [hpt i]
  have hM:(zgH (fun i=>augment (p b₀ (t i)))).IsInvertible:=by
    rw [hcols]
    exact ZVp he
  have hbary:zgH (fun i=>augment (p b₀ (t i))) (zBV r)=augment (c b₀):=by
    rw [hcols,ZVn,← hce]
  have hp₀:Continuous (p b₀):=hp.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨ψ,hψ,hper,hn,_hm,ε,hε,hMψ,hw⟩:=
    Zfy hp₀ ht hM (ZVm hr hr1) hbary
  exact zWx hp hc hψ hn hper hε hMψ hw
omit [FiniteDimensional ℝ B] in
lemma ZBQ {A h:B→ ℝ} (hA:ContDiff ℝ ∞ A) (hh:ContDiff ℝ ∞ h):
    ContDiff ℝ ∞ (fun z:B × ℝ=>zwM (A z.1) (h z.1) z.2):=by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun z:B × ℝ=>
      Real.cos (h z.1 + A z.1 * Real.cos (2 * Real.pi * z.2)))
    exact ((hh.comp contDiff_fst).add ((hA.comp contDiff_fst).mul
      (contDiff_const.mul contDiff_snd).cos)).cos
  · change ContDiff ℝ ∞ (fun z:B × ℝ=>
      Real.sin (h z.1 + A z.1 * Real.cos (2 * Real.pi * z.2)))
    exact ((hh.comp contDiff_fst).add ((hA.comp contDiff_fst).mul
      (contDiff_const.mul contDiff_snd).cos)).sin
lemma XpS {A h:B→ ℝ} {c:B→ Plane}
    (hA:ContDiff ℝ ∞ A) (hh:ContDiff ℝ ∞ h) (hc:ContDiff ℝ ∞ c)
    {b₀:B} (hmargin:Real.pi + |h b₀| < A b₀)
    (hc₀:c b₀ 0 ^ 2 + c b₀ 1 ^ 2 < 1):
    ∃ U:Set B,IsOpen U∧b₀∈ U∧ ∃ ρ:B × ℝ→ ℝ,
      ContDiffOn ℝ ∞ ρ (U ×ˢ univ)∧
      (∀ b∈ U,∀ t,0 < ρ (b,t))∧
      (∀ b,Function.Periodic (fun t=>ρ (b,t)) 1)∧
      ∀ b∈ U,(∫ t in 0..1,ρ (b,t) • augment (zwM (A b) (h b) t))=augment (c b):=by
  exact Zc5 (ZBQ hA hh) hc hc₀
    (fun e he=>zYY hmargin he)
end SR.zb2
end
section
open scoped Matrix BigOperators
namespace SR.zb2
public def zmw (q s:ℝ):Fin 3→ Plane:= ![![1,0],![q,s],![q,-s]]
public def zCx (q m:ℝ):Moments:=
  ![(m - q) / (1 - q),(1 - m) / (2 * (1 - q)),(1 - m) / (2 * (1 - q))]
lemma ZkA {q m:ℝ} (hqm:q < m) (hm:m < 1) (i:Fin 3):
    0 < zCx q m i:=by
  have hq:0 < 1 - q:=by linarith
  have hnum:0 < m - q:=sub_pos.mpr hqm
  have hm':0 < 1 - m:=sub_pos.mpr hm
  fin_cases i
  · exact div_pos hnum hq
  · exact div_pos hm' (mul_pos (by norm_num) hq)
  · exact div_pos hm' (mul_pos (by norm_num) hq)
lemma Zky {q m:ℝ} (hq:q≠ 1) (s:ℝ):
    zgH (fun i=>augment (zmw q s i)) (zCx q m)=augment ![m,0]:=by
  have hd:1 - q≠ 0:=sub_ne_zero.mpr (Ne.symm hq)
  ext i
  fin_cases i <;> simp [zgH,zmw,zCx,augment,Fin.sum_univ_three] <;>
    field_simp [hd] <;> ring
lemma Zkz {q s:ℝ} (hq:q≠ 1) (hs:s≠ 0):
    (zgH (fun i=>augment (zmw q s i))).IsInvertible:=by
  let M:Matrix (Fin 3) (Fin 3) ℝ:=
    Matrix.of (fun i j=>augment (zmw q s j) i)
  have hdet:M.det=2 * s * (1 - q):=by
    rw [Matrix.det_fin_three M]
    simp [M,zmw,augment,Matrix.cons_val_two,Fin.isValue]
    ring
  have hd:M.det≠ 0:=by
    rw [hdet]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hs) (sub_ne_zero.mpr (Ne.symm hq))
  have hunit:IsUnit M:=(Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hd)
  have heval (x:Moments):M.mulVec x=zgH (fun i=>augment (zmw q s i)) x:=by
    ext i
    simp [M,Matrix.mulVec,dotProduct,zgH,mul_comm]
  have hi:Function.Injective (zgH (fun i=>augment (zmw q s i))):=by
    intro x y h
    apply (Matrix.mulVec_injective_iff_isUnit.mpr hunit)
    simpa only [heval] using h
  have hsurj:=LinearMap.surjective_of_injective
    (f:=(zgH (fun i=>augment (zmw q s i))).toLinearMap) hi
  exact ⟨(LinearEquiv.ofBijective _ ⟨hi,hsurj⟩).toContinuousLinearEquiv,rfl⟩
end SR.zb2
end
section
open Set
open scoped ContDiff
namespace SR.zb2
variable {B:Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
lemma ZKP
    {p:B→ ℝ→ Plane} {c:B→ Plane}
    (hp:ContDiff ℝ ∞ (fun z:B × ℝ=>p z.1 z.2)) (hc:ContDiff ℝ ∞ c)
    {b₀:B} {m A:ℝ} (hc₀:c b₀= ![m,0]) (hm: -1 < m) (hm1:m < 1)
    (hA:Real.arccos m < A)
    (hcover: ∀ β∈ Ioo (-A) A,
      ∃ t∈ Ioo (0:ℝ) 1,p b₀ t= ![Real.cos β,Real.sin β]):
    ∃ U:Set B,IsOpen U∧b₀∈ U∧ ∃ ρ:B × ℝ→ ℝ,
      ContDiffOn ℝ ∞ ρ (U ×ˢ univ)∧
      (∀ b∈ U,∀ t,0 < ρ (b,t))∧
      (∀ b,Function.Periodic (fun t=>ρ (b,t)) 1)∧
      ∀ b∈ U,(∫ t in 0..1,ρ (b,t) • augment (p b t))=augment (c b):=by
  let β:=(Real.arccos m + min A Real.pi) / 2
  have hmin:Real.arccos m < min A Real.pi:=
    lt_min hA (Real.arccos_lt_pi.mpr hm)
  have hβlo:Real.arccos m < β:=by dsimp [β]; linarith
  have hβhi:β < min A Real.pi:=by dsimp [β]; linarith
  have hβpos:0 < β:=lt_of_le_of_lt (Real.arccos_nonneg m) hβlo
  have hβA:β < A:=lt_of_lt_of_le hβhi (min_le_left _ _)
  have hβπ:β < Real.pi:=lt_of_lt_of_le hβhi (min_le_right _ _)
  have hcos:Real.cos β < m:=by
    have hh:=Real.cos_lt_cos_of_nonneg_of_le_pi (Real.arccos_nonneg m) hβπ.le hβlo
    rwa [Real.cos_arccos hm.le hm1.le] at hh
  have hAp:0 < A:=lt_trans hβpos hβA
  obtain ⟨t₀,ht₀,hp₀⟩:=hcover 0 (by constructor <;> linarith)
  obtain ⟨t₁,ht₁,hp₁⟩:=hcover β ⟨by linarith,hβA⟩
  obtain ⟨t₂,ht₂,hp₂⟩:=hcover (-β) ⟨by linarith,by linarith⟩
  let t:Fin 3→ ℝ:= ![t₀,t₁,t₂]
  have ht (i:Fin 3):t i∈ Ioo (0:ℝ) 1:=by
    fin_cases i
    · exact ht₀
    · exact ht₁
    · exact ht₂
  have hpt (i:Fin 3):p b₀ (t i)=zmw (Real.cos β) (Real.sin β) i:=by
    fin_cases i
    · simpa [t,zmw] using hp₀
    · exact hp₁
    · simpa [t,zmw,Real.cos_neg,Real.sin_neg] using hp₂
  have hcols:(fun i=>augment (p b₀ (t i)))=
      fun i=>augment (zmw (Real.cos β) (Real.sin β) i):=by
    funext i
    rw [hpt]
  have hq:Real.cos β≠ 1:=ne_of_lt (lt_trans hcos hm1)
  have hM:(zgH (fun i=>augment (p b₀ (t i)))).IsInvertible:=by
    rw [hcols]
    exact Zkz hq (Real.sin_pos_of_pos_of_lt_pi hβpos hβπ).ne'
  have hbary:zgH (fun i=>augment (p b₀ (t i)))
      (zCx (Real.cos β) m)=augment (c b₀):=by
    rw [hcols,Zky hq,hc₀]
  have hpcont:Continuous (p b₀):=hp.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨ψ,hψ,hper,hn,_hmass,ε,hε,hMψ,hw⟩:=
    Zfy hpcont ht hM (ZkA hcos hm1) hbary
  exact zWx hp hc hψ hn hper hε hMψ hw
end SR.zb2
end
section
open Set
open scoped ContDiff
namespace SR.zax
public def zgF (a A s h t:ℝ):zb2.Plane:=
  ![Real.cos (zfF a A s h (2 * Real.pi * t)),
    Real.sin (zfF a A s h (2 * Real.pi * t))]
lemma XbX (a A s h:ℝ):Function.Periodic (zgF a A s h) 1:=by
  intro t
  simp [zgF,zfF,zfE,mul_add,Real.cos_add_two_pi]
variable {B:Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
lemma znC {a A s h:B→ ℝ}
    (ha:ContDiff ℝ ∞ a) (hA:ContDiff ℝ ∞ A)
    (hs:ContDiff ℝ ∞ s) (hh:ContDiff ℝ ∞ h):
    ContDiff ℝ ∞ (fun z:B × ℝ=>zgF (a z.1) (A z.1) (s z.1) (h z.1) z.2):=by
  have hangle:ContDiff ℝ ∞ (fun z:B × ℝ=>
      zfF (a z.1) (A z.1) (s z.1) (h z.1) (2 * Real.pi * z.2)):=by
    have hb:ContDiff ℝ ∞ (fun z:B × ℝ=>zfE (a z.1) (2 * Real.pi * z.2)):=
      zIh.comp ((ha.comp contDiff_fst).prodMk (contDiff_const.mul contDiff_snd))
    exact ((hh.comp contDiff_fst).add
      ((contDiff_const.sub (hs.comp contDiff_fst)).mul hb)).add
        ((hs.comp contDiff_fst).mul ((hA.comp contDiff_fst).mul
          (contDiff_const.mul contDiff_snd).cos))
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact hangle.cos
  · exact hangle.sin
lemma ZlI {a A s β:ℝ}
    (hβ:β∈ Ioo (-((1 - s) * (2 * Real.arctan a) + s * A))
      ((1 - s) * (2 * Real.arctan a) + s * A)):
    ∃ t∈ Ioo (0:ℝ) 1,zgF a A s 0 t= ![Real.cos β,Real.sin β]:=by
  have hf:Continuous (zfF a A s 0):=by
    unfold zfF zfE
    fun_prop
  have hmem:β∈ Icc (zfF a A s 0 Real.pi) (zfF a A s 0 0):=by
    rw [zIj,zIk]
    simpa only [zero_add,zero_sub] using ⟨hβ.1.le,hβ.2.le⟩
  obtain ⟨u,hu,heq⟩:=intermediate_value_Icc' Real.pi_pos.le hf.continuousOn hmem
  have hu0:0 < u:=by
    by_contra hn
    have hz:u=0:=le_antisymm (le_of_not_gt hn) hu.1
    rw [hz,zIk,zero_add] at heq
    linarith [hβ.2]
  have huπ:u < Real.pi:=by
    by_contra hn
    have hz:u=Real.pi:=le_antisymm hu.2 (le_of_not_gt hn)
    rw [hz,zIj,zero_sub] at heq
    linarith [hβ.1]
  refine ⟨u / (2 * Real.pi),⟨div_pos hu0 (by positivity),?_⟩,?_⟩
  · apply (div_lt_one (by positivity:0 < 2 * Real.pi)).mpr
    linarith [Real.pi_pos]
  · have hsimp:2 * Real.pi * (u / (2 * Real.pi))=u:=by field_simp
    simp only [zgF,hsimp,heq]
lemma Zn0 {a:ℝ} (ha:0 < a):
    Real.arccos ((1 - a ^ 2 / 2) / (1 + a ^ 2 / 2)) < 2 * Real.arctan a:=by
  have hd:0 < 1 + a ^ 2:=by positivity
  have hd':0 < 1 + a ^ 2 / 2:=by positivity
  have hsq:0 < a ^ 2:=sq_pos_of_pos ha
  have hcos:Real.cos (2 * Real.arctan a)=(1 - a ^ 2) / (1 + a ^ 2):=by
    simpa [zfE,arcX] using zJ5 a 0
  have hlt:(1 - a ^ 2) / (1 + a ^ 2) < (1 - a ^ 2 / 2) / (1 + a ^ 2 / 2):=by
    apply (div_lt_div_iff₀ hd hd').mpr
    nlinarith
  have hangle0:0≤ 2 * Real.arctan a:=by
    have:=Real.arctan_pos.mpr ha
    positivity
  have hangleπ:2 * Real.arctan a≤ Real.pi:=by
    have:=Real.arctan_lt_pi_div_two a
    linarith
  have hm1:(1 - a ^ 2 / 2) / (1 + a ^ 2 / 2)≤ 1:=by
    apply (div_le_one hd').mpr
    linarith
  have hleft: -1≤ Real.cos (2 * Real.arctan a):=Real.neg_one_le_cos _
  have hh:=Real.arccos_lt_arccos hleft (hcos ▸ hlt) hm1
  rwa [Real.arccos_cos hangle0 hangleπ] at hh
lemma zRG [FiniteDimensional ℝ B]
    {a A s h:B→ ℝ} {c:B→ zb2.Plane}
    (ha:ContDiff ℝ ∞ a) (hA:ContDiff ℝ ∞ A)
    (hs:ContDiff ℝ ∞ s) (hh:ContDiff ℝ ∞ h) (hc:ContDiff ℝ ∞ c)
    {b₀:B} (ha₀:0 < a b₀) (hA₀:2 * Real.arctan (a b₀)≤ A b₀)
    (hs₀:s b₀∈ Icc (0:ℝ) 1) (hh₀:h b₀=0)
    (hc₀:c b₀= ![(1 - a b₀ ^ 2 / 2) / (1 + a b₀ ^ 2 / 2),0]):
    ∃ U:Set B,IsOpen U∧b₀∈ U∧ ∃ ρ:B × ℝ→ ℝ,
      ContDiffOn ℝ ∞ ρ (U ×ˢ univ)∧
      (∀ b∈ U,∀ t,0 < ρ (b,t))∧
      (∀ b,Function.Periodic (fun t=>ρ (b,t)) 1)∧
      ∀ b∈ U,(∫ t in 0..1,ρ (b,t) •
        zb2.augment (zgF (a b) (A b) (s b) (h b) t))=zb2.augment (c b):=by
  have hd:0 < 1 + a b₀ ^ 2 / 2:=by positivity
  have hsq:0 < a b₀ ^ 2:=sq_pos_of_pos ha₀
  have hml: -1 < (1 - a b₀ ^ 2 / 2) / (1 + a b₀ ^ 2 / 2):=by
    apply (lt_div_iff₀ hd).mpr
    linarith
  have hmu:(1 - a b₀ ^ 2 / 2) / (1 + a b₀ ^ 2 / 2) < 1:=by
    apply (div_lt_one hd).mpr
    linarith
  have hamplitude:2 * Real.arctan (a b₀)≤
      (1 - s b₀) * (2 * Real.arctan (a b₀)) + s b₀ * A b₀:=by
    nlinarith [mul_nonneg hs₀.1 (sub_nonneg.mpr hA₀)]
  apply zb2.ZKP (znC ha hA hs hh)
    hc hc₀ hml hmu (lt_of_lt_of_le (Zn0 ha₀) hamplitude)
  intro β hβ
  rw [hh₀]
  exact ZlI hβ
end SR.zax
end
section
open scoped ContDiff
namespace SR.zax
open zaR zha
public def unitX (a t:ℝ):ℝ:=zoj a (2 * Real.pi * t)
public def unitY (a t:ℝ):ℝ:=zpl a (2 * Real.pi * t)
lemma ZWy:ContDiff ℝ ∞ (fun z:ℝ × ℝ=>unitX z.1 z.2):=
  ZOD.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
lemma ZWA:ContDiff ℝ ∞ (fun z:ℝ × ℝ=>unitY z.1 z.2):=
  ZOG.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
lemma ZWx (a:ℝ):Function.Periodic (unitX a) 1:=by
  intro t
  unfold unitX
  rw [mul_add,mul_one]
  exact ZOC a _
lemma ZWz (a:ℝ):Function.Periodic (unitY a) 1:=by
  intro t
  unfold unitY
  rw [mul_add,mul_one]
  exact ZOF a _
public def loopX (a:ℝ):C(Period,ℝ):=
  bundle (unitX a) (ZWx a)
    ((ZWy.comp (contDiff_const.prodMk contDiff_id)).continuous)
public def loopY (a:ℝ):C(Period,ℝ):=
  bundle (unitY a) (ZWz a)
    ((ZWA.comp (contDiff_const.prodMk contDiff_id)).continuous)
@[simp] lemma XqV (a t:ℝ):loopX a (t:Period)=unitX a t:=rfl
@[simp] lemma XqX (a t:ℝ):loopY a (t:Period)=unitY a t:=rfl
lemma zzW (f:ℝ→ ℝ):
    (∫ t in 0..1,f (2 * Real.pi * t))=zhH f:=by
  rw [intervalIntegral.integral_comp_mul_left f (by positivity)]
  simp only [mul_zero,mul_one,smul_eq_mul,zhH]
lemma Zls (a:ℝ):
    average (loopX a)=(1 - a ^ 2 / 2) / (1 + a ^ 2 / 2):=by
  rw [average,← zbT.zfJ]
  change (∫ t in 0..1,zoj a (2 * Real.pi * t))=_
  rw [zzW,ZEM]
lemma XbW (a:ℝ):average (loopY a)=0:=by
  rw [average,← zbT.zfJ]
  change (∫ t in 0..1,zpl a (2 * Real.pi * t))=_
  rw [zzW,zZ9]
lemma XbU {R v a:ℝ} (hR:0 < R) (hv:0 < v)
    (hquad:R ^ 2=v ^ 2 + a ^ 2):
    average (loopX (amplitude R v a))=v / R:=by
  rw [Zls,← zAh]
  exact zCO hR hv hquad
lemma XqZ (a:ℝ) (t:Period):loopX a t ^ 2 + loopY a t ^ 2=1:=by
  induction t using QuotientAddGroup.induction_on
  exact ZOI a _
@[simp] lemma XqW (t:Period):loopX 0 t=1:=by
  induction t using QuotientAddGroup.induction_on
  exact ZOE _
@[simp] lemma XqY (t:Period):loopY 0 t=0:=by
  induction t using QuotientAddGroup.induction_on
  exact ZOH _
end SR.zax
end
section
open scoped ContDiff
namespace SR.zax
public def ziB (a t:ℝ):ℝ:=density a (2 * Real.pi * t)
lemma zQh:ContDiff ℝ ∞ (fun z:ℝ × ℝ=>ziB z.1 z.2):=
  zVB.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
lemma Zio (a t:ℝ):0 < ziB a t:=zp4 a _
lemma Zin (a:ℝ):Function.Periodic (ziB a) 1:=by
  intro t
  unfold ziB
  rw [mul_add,mul_one]
  exact zKn a _
@[simp] lemma XIo (t:ℝ):ziB 0 t=1:=Zul _
lemma zRE (a A t:ℝ):
    zgF a A 0 0 t= ![arcX a (2 * Real.pi * t),arcY a (2 * Real.pi * t)]:=by
  simp [zgF,zfF,zJ5,ZfJ]
lemma zSE (a A:ℝ):
    (∫ t in 0..1,ziB a t • zb2.augment (zgF a A 0 0 t))=
      zb2.augment ![(1 - a ^ 2 / 2) / (1 + a ^ 2 / 2),0]:=by
  let f:ℝ→ zb2.Moments:=fun t=>
    ziB a t • zb2.augment (zgF a A 0 0 t)
  have hp:Continuous (zgF a A 0 0):=by
    have hang:Continuous (zfF a A 0 0):=by
      unfold zfF zfE
      fun_prop
    have hscaled:Continuous (fun t:ℝ=>zfF a A 0 0 (2 * Real.pi * t)):=
      hang.comp (continuous_const.mul continuous_id)
    apply continuous_pi
    intro i
    fin_cases i
    · exact Real.continuous_cos.comp hscaled
    · exact Real.continuous_sin.comp hscaled
  have hρ:Continuous (ziB a):=
    zQh.continuous.comp (continuous_const.prodMk continuous_id)
  have hf:Continuous f:=
    hρ.smul (zb2.zvG.comp hp)
  have heval (i:Fin 3):(∫ t in 0..1,f t) i= ∫ t in 0..1,f t i:=
    ((ContinuousLinearMap.proj i:zb2.Moments→L[ℝ] ℝ).intervalIntegral_comp_comm
      (hf.intervalIntegrable 0 1)).symm
  change (∫ t in 0..1,f t)=_
  ext i
  rw [heval]
  fin_cases i
  · change (∫ t in 0..1,ziB a t * 1)=1
    simp only [mul_one,ziB]
    rw [zzW,ZEI]
  · change (∫ t in 0..1,ziB a t * (zgF a A 0 0 t) 0)=_
    simp only [zRE,Matrix.cons_val_zero,ziB]
    exact (zzW (fun u=>density a u * arcX a u)).trans (zAh a)
  · change (∫ t in 0..1,ziB a t * (zgF a A 0 0 t) 1)=0
    simp only [zRE,Matrix.cons_val_one,Matrix.cons_val_zero,ziB]
    exact (zzW (fun u=>density a u * arcY a u)).trans (zMh a)
end SR.zax
end
section
open Set
open scoped ContDiff
namespace SR.zax
variable {B:Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
lemma zRF
    {a A s h:B→ ℝ} {c:B→ zb2.Plane}
    (ha:ContDiff ℝ ∞ a) (hA:ContDiff ℝ ∞ A)
    (hs:ContDiff ℝ ∞ s) (hh:ContDiff ℝ ∞ h) (hc:ContDiff ℝ ∞ c)
    {b₀:B} (hs₀:s b₀=1) (hA₀:Real.pi + |h b₀| < A b₀)
    (hc₀:c b₀ 0 ^ 2 + c b₀ 1 ^ 2 < 1):
    ∃ U:Set B,IsOpen U∧b₀∈ U∧ ∃ ρ:B × ℝ→ ℝ,
      ContDiffOn ℝ ∞ ρ (U ×ˢ univ)∧
      (∀ b∈ U,∀ t,0 < ρ (b,t))∧
      (∀ b,Function.Periodic (fun t=>ρ (b,t)) 1)∧
      ∀ b∈ U,(∫ t in 0..1,ρ (b,t) •
        zb2.augment (zgF (a b) (A b) (s b) (h b) t))=zb2.augment (c b):=by
  apply zb2.Zc5
    (znC ha hA hs hh) hc hc₀
  intro e he
  obtain ⟨t,ht,hpt⟩:=zb2.zYY hA₀ he
  exact ⟨t,ht,by simpa [zgF,zfF,hs₀,zb2.zwM] using hpt⟩
lemma XbY
    {a A s h:B→ ℝ} {c:B→ zb2.Plane}
    (ha:ContDiff ℝ ∞ a) (hA:ContDiff ℝ ∞ A)
    (hs:ContDiff ℝ ∞ s) (hh:ContDiff ℝ ∞ h) (hc:ContDiff ℝ ∞ c)
    {U C K:Set B} (hU:IsOpen U) (hC:IsClosed C) (hCU:C ⊆ U) (hK:IsCompact K)
    (hcollar: ∀ b∈ U,s b=0∧h b=0∧
      c b= ![(1 - a b ^ 2 / 2) / (1 + a b ^ 2 / 2),0])
    (hrest: ∀ b∈ K \ U,
      (0 < a b∧2 * Real.arctan (a b)≤ A b∧s b∈ Icc (0:ℝ) 1∧h b=0∧
        c b= ![(1 - a b ^ 2 / 2) / (1 + a b ^ 2 / 2),0]) ∨
      (s b=1∧Real.pi + |h b| < A b∧c b 0 ^ 2 + c b 1 ^ 2 < 1)):
    ∃ V:Set B,IsOpen V∧K ⊆ V∧ ∃ ρ:B × ℝ→ ℝ,
      ContDiffOn ℝ ∞ ρ (V ×ˢ univ)∧
      (∀ b∈ V,∀ t,0 < ρ (b,t))∧
      (∀ b,Function.Periodic (fun t=>ρ (b,t)) 1)∧
      (∀ b∈ V,(∫ t in 0..1,ρ (b,t) •
        zb2.augment (zgF (a b) (A b) (s b) (h b) t))=zb2.augment (c b))∧
      ∀ b∈ V ∩ C,∀ t,ρ (b,t)=ziB (a b) t:=by
  apply zb2.Zc4 (znC ha hA hs hh)
    hU hC hCU hK (fun z=>ziB (a z.1) z.2)
  · exact (zQh.comp ((ha.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn
  · intro b _ t
    exact Zio _ _
  · intro b
    exact Zin (a b)
  · intro b hb
    obtain ⟨hsb,hhb,hcb⟩:=hcollar b hb
    simp only [hsb,hhb,hcb]
    exact zSE _ _
  · intro b hb
    rcases hrest b hb with ht | hi
    · exact zRG ha hA hs hh hc ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2
    · exact zRF ha hA hs hh hc hi.1 hi.2.1 hi.2.2
end SR.zax
end
section
open Set
open scoped ContDiff
namespace SR.zax
variable {B:Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
lemma ZQT {a A s:B→ ℝ} {c:B→ zb2.Plane}
    (ha:ContDiff ℝ ∞ a) (hA:ContDiff ℝ ∞ A)
    (hs:ContDiff ℝ ∞ s) (hc:ContDiff ℝ ∞ c)
    {K:Set B} (hK:IsCompact K)
    (hshape: ∀ b∈ K,
      (0 < a b∧2 * Real.arctan (a b)≤ A b∧s b∈ Icc (0:ℝ) 1∧
        c b= ![(1 - a b ^ 2 / 2) / (1 + a b ^ 2 / 2),0]) ∨
      (s b=1∧Real.pi < A b∧c b 0 ^ 2 + c b 1 ^ 2 < 1)):
    ∃ W:Set B,IsOpen W∧K ⊆ W∧ ∃ ε:ℝ,0 < ε∧
      ∃ ρ:(B × ℝ) × ℝ→ ℝ,
        ContDiffOn ℝ ∞ ρ ((W ×ˢ Metric.ball (0:ℝ) ε) ×ˢ univ)∧
        (∀ b∈ W,∀ h,|h| < ε→ ∀ t,0 < ρ ((b,h),t))∧
        (∀ b h,Function.Periodic (fun t=>ρ ((b,h),t)) 1)∧
        ∀ b∈ W,∀ h,|h| < ε→
          (∫ t in 0..1,ρ ((b,h),t) •
            zb2.augment (zgF (a b) (A b) (s b) h t))=
              zb2.augment (c b):=by
  classical
  let a':B × ℝ→ ℝ:=fun p=>a p.1
  let A':B × ℝ→ ℝ:=fun p=>A p.1
  let s':B × ℝ→ ℝ:=fun p=>s p.1
  let c':B × ℝ→ zb2.Plane:=fun p=>c p.1
  have ha':ContDiff ℝ ∞ a':=ha.comp contDiff_fst
  have hA':ContDiff ℝ ∞ A':=hA.comp contDiff_fst
  have hs':ContDiff ℝ ∞ s':=hs.comp contDiff_fst
  have hc':ContDiff ℝ ∞ c':=hc.comp contDiff_fst
  let J:={p:B × ℝ // p∈ K ×ˢ ({0}:Set ℝ)}
  have hlocal (p:J): ∃ V:Set (B × ℝ),IsOpen V∧p.val∈ V∧
      ∃ ρ:(B × ℝ) × ℝ→ ℝ,ContDiffOn ℝ ∞ ρ (V ×ˢ univ)∧
        (∀ b∈ V,∀ t,0 < ρ (b,t))∧
        (∀ b,Function.Periodic (fun t=>ρ (b,t)) 1)∧
        ∀ b∈ V,(∫ t in 0..1,ρ (b,t) • zb2.augment
          (zgF (a' b) (A' b) (s' b) b.2 t))=zb2.augment (c' b):=by
    have hp0:p.val.2=0:=p.property.2
    rcases hshape p.val.1 p.property.1 with ht | hi
    · exact zRG ha' hA' hs' contDiff_snd hc'
        ht.1 ht.2.1 ht.2.2.1 hp0 ht.2.2.2
    · apply zRF ha' hA' hs' contDiff_snd hc' hi.1 _ hi.2.2
      simpa only [hp0,abs_zero,add_zero] using hi.2.1
  choose V hV hpV ρ hρ hpos hper hmom using hlocal
  have hcover:K ×ˢ ({0}:Set ℝ) ⊆ ⋃ p:J,V p:=by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p,hp⟩,hpV ⟨p,hp⟩⟩
  obtain ⟨U,hU,hKU,σ,hσ,hσpos,hσper,hσmom,_⟩:=
    zb2.zSY
      (znC ha' hA' hs' contDiff_snd) V hV ρ hρ hpos hper hmom
      (hK.prod isCompact_singleton) hcover
  obtain ⟨W,Z,hW,hZ,hKW,h0Z,hWZ⟩:=
    generalized_tube_lemma hK isCompact_singleton hU hKU
  obtain ⟨ε,hε,hεZ⟩:=Metric.isOpen_iff.mp hZ 0 (h0Z (mem_singleton 0))
  have htube:W ×ˢ Metric.ball (0:ℝ) ε ⊆ U:=
    (prod_mono Subset.rfl hεZ).trans hWZ
  refine ⟨W,hW,hKW,ε,hε,σ,hσ.mono (prod_mono htube Subset.rfl),?_,?_,?_⟩
  · intro b hb h hh t
    exact hσpos (b,h) (htube ⟨hb,by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using hh⟩) t
  · intro b h
    exact hσper (b,h)
  · intro b hb h hh
    exact hσmom (b,h) (htube ⟨hb,by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using hh⟩)
end SR.zax
end
section
open Set
open scoped ContDiff
namespace SR.zax
variable {B:Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
lemma Zf0 {a A s:B→ ℝ} {c:B→ zb2.Plane}
    (ha:ContDiff ℝ ∞ a) (hA:ContDiff ℝ ∞ A)
    (hs:ContDiff ℝ ∞ s) (hc:ContDiff ℝ ∞ c)
    {K:Set B} (hK:IsCompact K)
    (hshape: ∀ b∈ K,
      (0 < a b∧2 * Real.arctan (a b)≤ A b∧s b∈ Icc (0:ℝ) 1∧
        c b= ![(1 - a b ^ 2 / 2) / (1 + a b ^ 2 / 2),0]) ∨
      (s b=1∧Real.pi < A b∧c b 0 ^ 2 + c b 1 ^ 2 < 1)):
    ∃ W:Set B,IsOpen W∧K ⊆ W∧ ∃ ε:ℝ,0 < ε∧
      ∀ h:B→ ℝ,ContDiff ℝ ∞ h→ (∀ b,|h b| < ε)→
        ∃ σ:B × ℝ→ ℝ,ContDiffOn ℝ ∞ σ (W ×ˢ univ)∧
          (∀ b∈ W,∀ t,0 < σ (b,t))∧
          (∀ b,Function.Periodic (fun t=>σ (b,t)) 1)∧
          (∀ b∈ W,(∫ t in 0..1,σ (b,t))=1)∧
          ∀ b∈ W,(∫ t in 0..1,σ (b,t) •
            zgF (a b) (A b) (s b) (h b) t)=c b:=by
  obtain ⟨W,hW,hKW,ε,hε,ρ,hρ,hpos,hper,hmom⟩:=
    ZQT ha hA hs hc hK hshape
  refine ⟨W,hW,hKW,ε,hε,?_⟩
  intro h hh hsmall
  let σ:B × ℝ→ ℝ:=fun z=>ρ ((z.1,h z.1),z.2)
  have hσ:ContDiffOn ℝ ∞ σ (W ×ˢ univ):=by
    apply hρ.comp
      (((contDiff_fst.prodMk (hh.comp contDiff_fst)).prodMk contDiff_snd).contDiffOn)
    intro z hz
    exact ⟨⟨hz.1,by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,Function.comp_apply] using hsmall z.1⟩,hz.2⟩
  have hσpos (b:B) (hb:b∈ W) (t:ℝ):0 < σ (b,t):=
    hpos b hb (h b) (hsmall b) t
  have hσmom (b:B) (hb:b∈ W):
      (∫ t in 0..1,σ (b,t) •
        zb2.augment (zgF (a b) (A b) (s b) (h b) t))=
          zb2.augment (c b):=hmom b hb (h b) (hsmall b)
  have hσboth (b:B) (hb:b∈ W):=zb2.zMc
    (zeT.zjb hW hσ hb).continuous
    ((znC ha hA hs hh).continuous.comp
      (continuous_const.prodMk continuous_id)) (hσmom b hb)
  exact ⟨σ,hσ,hσpos,(fun b=>hper b (h b)),
    (fun b hb=>(hσboth b hb).1),(fun b hb=>(hσboth b hb).2)⟩
end SR.zax
end
section
open Filter Set
open scoped ContDiff Topology
namespace SR.zf4
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma ZTd {χ d:E→ ℝ}
    (hχ:ContDiff ℝ ∞ χ) (hd:ContDiff ℝ ∞ d)
    (hne: ∀ x∈ tsupport χ,d x≠ 0):
    ContDiff ℝ ∞ (fun x=>χ x / d x):=by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx:x∈ tsupport χ
  · exact hχ.contDiffAt.div hd.contDiffAt (hne x hx)
  · have hz:χ=ᶠ[𝓝 x] (fun _=>0):=notMem_tsupport_iff_eventuallyEq.mp hx
    have he:(fun y=>χ y / d y)=ᶠ[𝓝 x] (fun _=>0):=by
      filter_upwards [hz] with y hy
      rw [hy,zero_div]
    exact contDiffAt_const.congr_of_eventuallyEq he
omit [NormedSpace ℝ E] in
lemma ZgY (χ d:E→ ℝ):
    tsupport (fun x=>χ x / d x) ⊆ tsupport χ:=by
  simpa only [div_eq_mul_inv] using
    (tsupport_mul_subset_left (f:=χ) (g:=fun x=>(d x)⁻¹))
omit [NormedSpace ℝ E] in
lemma ZTc {χ d:E→ ℝ} (hχ:HasCompactSupport χ):
    HasCompactSupport (fun x=>χ x / d x):=by
  exact hχ.of_isClosed_subset (isClosed_tsupport _) (ZgY χ d)
omit [NormedSpace ℝ E] in
lemma ZTb {χ d:E→ ℝ}
    (hne: ∀ x∈ tsupport χ,d x≠ 0) (x:E):(χ x / d x) * d x=χ x:=by
  by_cases hd:d x=0
  · have hx:x ∉ tsupport χ:=fun h=>hne x h hd
    rw [image_eq_zero_of_notMem_tsupport hx,zero_div,zero_mul]
  · exact div_mul_cancel₀ _ hd
end SR.zf4
end
section
open Set Metric
open scoped ContDiff
namespace SR.zf4
public def cutoff:ContDiffBump (0:ℝ):=⟨1 / 2,1,by norm_num,by norm_num⟩
lemma Zt0:cutoff 0=1:=
  cutoff.one_of_mem_closedBall (mem_closedBall_self cutoff.rIn_pos.le)
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def correction (f g:E→ ℝ) (δ:ℝ) (x:E):ℝ:=
  f x * g x * cutoff (f x / δ)
lemma ZsB {f g:E→ ℝ} (hf:ContDiff ℝ ∞ f) (hg:ContDiff ℝ ∞ g) (δ:ℝ):
    ContDiff ℝ ∞ (correction f g δ):=
  (hf.mul hg).mul (cutoff.contDiff.comp (hf.div_const δ))
lemma zUO {f g:E→ ℝ} {x:E}
    (hf:DifferentiableAt ℝ f x) (hg:DifferentiableAt ℝ g x) (hf0:f x=0) (δ:ℝ):
    HasFDerivAt (correction f g δ) (g x • fderiv ℝ f x) x:=by
  have hcd:Differentiable ℝ (cutoff:ℝ→ ℝ):=
    (cutoff.contDiff:ContDiff ℝ ∞ (cutoff:ℝ→ ℝ)).differentiable (by simp)
  have hdiv:DifferentiableAt ℝ (fun y=>f y / δ) x:=by
    simpa only [div_eq_mul_inv] using hf.mul_const δ⁻¹
  have hc:DifferentiableAt ℝ (fun y=>cutoff (f y / δ)) x:=
    DifferentiableAt.comp x (g:=(cutoff:ℝ→ ℝ)) (f:=fun y=>f y / δ)
      (hcd (f x / δ)) hdiv
  have hd:=(hf.hasFDerivAt.mul hg.hasFDerivAt).mul hc.hasFDerivAt
  convert! hd using 1
  simp only [Pi.mul_apply,hf0,zero_div,Zt0,zero_mul,zero_smul,zero_add,one_smul]
lemma XfN {f g:E→ ℝ} {x:E}
    (hf:DifferentiableAt ℝ f x) (hg:DifferentiableAt ℝ g x) (hf0:f x=0)
    (δ:ℝ) (v:E):
    fderiv ℝ (correction f g δ) x v=g x * fderiv ℝ f x v:=by
  rw [(zUO hf hg hf0 δ).fderiv]
  rfl
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma Zsx {f g:E→ ℝ} {δ G:ℝ} (hδ:0 < δ) (hG:0≤ G)
    (hg: ∀ x,|g x| ≤ G) (x:E): |correction f g δ x| ≤ δ * G:=by
  by_cases hz:cutoff (f x / δ)=0
  · simp only [correction,hz,mul_zero,abs_zero]
    exact mul_nonneg hδ.le hG
  have hmem:f x / δ∈ ball (0:ℝ) cutoff.rOut:=by
    rw [← cutoff.support_eq]
    exact hz
  have hr: |f x / δ| < 1:=by
    change dist (f x / δ) 0 < 1 at hmem
    simpa only [Real.dist_eq,sub_zero] using hmem
  have hf: |f x| ≤ δ:=by
    rw [abs_div,abs_of_pos hδ] at hr
    exact ((div_lt_one hδ).mp hr).le
  have hc: |cutoff (f x / δ)| ≤ 1:=by
    rw [abs_of_nonneg cutoff.nonneg]
    exact cutoff.le_one
  calc
    |correction f g δ x| = |f x| * |g x| * |cutoff (f x / δ)| :=by
      simp only [correction,abs_mul]
    _≤ δ * G * 1:=mul_le_mul (mul_le_mul hf (hg x) (abs_nonneg _) hδ.le)
      hc (abs_nonneg _) (mul_nonneg hδ.le hG)
    _=δ * G:=mul_one _
omit [NormedSpace ℝ E] in
lemma ZsC (f g:E→ ℝ) (δ:ℝ):
    tsupport (correction f g δ) ⊆ tsupport g:=by
  change tsupport ((f * g) * (fun x=>cutoff (f x / δ))) ⊆ tsupport g
  exact tsupport_mul_subset_left.trans tsupport_mul_subset_right
omit [NormedSpace ℝ E] in
lemma XfM (f:E→ ℝ) {g:E→ ℝ} (hg:HasCompactSupport g) (δ:ℝ):
    HasCompactSupport (correction f g δ):=by
  change HasCompactSupport ((f * g) * (fun x=>cutoff (f x / δ)))
  exact hg.mul_left.mul_right
lemma ZwY {f g:E→ ℝ} (hf:ContDiff ℝ ∞ f) (hg:ContDiff ℝ ∞ g)
    {G ε:ℝ} (hG:0≤ G) (hgb: ∀ x,|g x| ≤ G) (hε:0 < ε):
    ∃ H:E→ ℝ,ContDiff ℝ ∞ H∧tsupport H ⊆ tsupport g∧
      (∀ x,|H x| < ε)∧
      ∀ x,f x=0→ fderiv ℝ H x=g x • fderiv ℝ f x:=by
  let δ:=ε / (G + 1)
  have hden:0 < G + 1:=by linarith
  have hδ:0 < δ:=div_pos hε hden
  have hδG:δ * G < ε:=by
    change ε / (G + 1) * G < ε
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ hden).mpr
    nlinarith
  refine ⟨correction f g δ,ZsB hf hg δ,ZsC f g δ,
    (fun x=>lt_of_le_of_lt (Zsx hδ hG hgb x) hδG),?_⟩
  intro x hx
  exact (zUO (hf.differentiable (by simp) x)
    (hg.differentiable (by simp) x) hx δ).fderiv
end SR.zf4
end
section
open Set
open scoped ContDiff BigOperators
namespace SR.zf4
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι:Type*} [Fintype ι]
lemma ZyA {f g:ι→ E→ ℝ}
    (hf: ∀ i,ContDiff ℝ ∞ (f i)) (hg: ∀ i,ContDiff ℝ ∞ (g i))
    (hgc: ∀ i,HasCompactSupport (g i)) {K:Set E}
    (hz: ∀ i x,x∈ K→ x∈ tsupport (g i)→ f i x=0)
    {ε:ℝ} (hε:0 < ε):
    ∃ H:E→ ℝ,ContDiff ℝ ∞ H∧HasCompactSupport H∧
      tsupport H ⊆ ⋃ i,tsupport (g i)∧(∀ x,|H x| < ε)∧
      ∀ x∈ K,fderiv ℝ H x= ∑ i,g i x • fderiv ℝ (f i) x:=by
  classical
  let e:=ε / ((Fintype.card ι:ℝ) + 1)
  have hden:0 < (Fintype.card ι:ℝ) + 1:=by positivity
  have he:0 < e:=div_pos hε hden
  have hbound (i:ι): ∃ G:ℝ,0≤ G∧ ∀ x,|g i x| ≤ G:=by
    obtain ⟨A,hA⟩:=(hg i).continuous.bounded_above_of_compact_support (hgc i)
    refine ⟨max 0 A,le_max_left _ _,?_⟩
    intro x
    have hx: |g i x| ≤ A:=by simpa only [Real.norm_eq_abs] using hA x
    exact hx.trans (le_max_right _ _)
  choose G hG hb using hbound
  choose H hH hHs hHe hHd using fun i=>ZwY (hf i) (hg i) (hG i) (hb i) he
  let F:E→ ℝ:=fun x=> ∑ i,H i x
  have hFs:tsupport F ⊆ ⋃ i,tsupport (g i):=by
    apply closure_minimal
    · intro x hx
      by_contra hnot
      have hn (i:ι):x ∉ tsupport (H i):=by
        intro hh
        exact hnot (mem_iUnion.mpr ⟨i,hHs i hh⟩)
      have hFx:F x=0:=by
        apply Finset.sum_eq_zero
        intro i _
        exact image_eq_zero_of_notMem_tsupport (hn i)
      exact hx hFx
    · exact isClosed_iUnion_of_finite (fun i=>isClosed_tsupport (g i))
  have hFc:HasCompactSupport F:=
    (isCompact_iUnion fun i=>hgc i).of_isClosed_subset (isClosed_tsupport F) hFs
  refine ⟨F,ContDiff.sum (fun i _=>hH i),hFc,hFs,?_,?_⟩
  · intro x
    have hsum: |F x| ≤ (Fintype.card ι:ℝ) * e:=by
      calc
        |F x| ≤ ∑ i,|H i x| :=Finset.abs_sum_le_sum_abs _ _
        _≤ ∑ _i:ι,e:=Finset.sum_le_sum (fun i _=>(hHe i x).le)
        _=(Fintype.card ι:ℝ) * e:=by simp
    apply lt_of_le_of_lt hsum
    change (Fintype.card ι:ℝ) * (ε / ((Fintype.card ι:ℝ) + 1)) < ε
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hden).mpr
    nlinarith
  · intro x hx
    change fderiv ℝ (fun y=> ∑ i,H i y) x=_
    rw [fderiv_fun_sum (fun i _=>(hH i).differentiable (by simp) x)]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hgi:x∈ tsupport (g i)
    · exact hHd i x (hz i x hx hgi)
    · have hHi:x ∉ tsupport (H i):=fun hh=>hgi (hHs i hh)
      rw [fderiv_of_notMem_tsupport ℝ hHi,image_eq_zero_of_notMem_tsupport hgi,zero_smul]
end SR.zf4
end
section
open Set
open scoped ContDiff BigOperators
namespace SR.zf4
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι:Type*} [Fintype ι]
lemma ZwK
    {f χ:ι→ E→ ℝ} {T:E→ ℝ} {K:Set E} (v:E)
    (hf: ∀ i,ContDiff ℝ ∞ (f i)) (hχ: ∀ i,ContDiff ℝ ∞ (χ i))
    (hχc: ∀ i,HasCompactSupport (χ i)) (hT:ContDiff ℝ ∞ T)
    (hden: ∀ i x,x∈ tsupport (χ i)→ fderiv ℝ (f i) x v≠ 0)
    (hzero: ∀ i x,x∈ K→ x∈ tsupport (χ i)→ f i x=0)
    (hpartition: ∀ x∈ K,T x≠ 0→ (∑ i,χ i x)=1)
    {ε:ℝ} (hε:0 < ε):
    ∃ H:E→ ℝ,ContDiff ℝ ∞ H∧HasCompactSupport H∧
      tsupport H ⊆ ⋃ i,tsupport (χ i)∧(∀ x,|H x| < ε)∧
      ∀ x∈ K,fderiv ℝ H x v=T x:=by
  let d:ι→ E→ ℝ:=fun i x=>fderiv ℝ (f i) x v
  let g:ι→ E→ ℝ:=fun i x=>(χ i x * T x) / d i x
  have hd (i:ι):ContDiff ℝ ∞ (d i):=
    ((hf i).fderiv_right (by simp)).clm_apply contDiff_const
  have hsupp (i:ι):tsupport (g i) ⊆ tsupport (χ i):=by
    exact (ZgY (fun x=>χ i x * T x) (d i)).trans
      tsupport_mul_subset_left
  have hg (i:ι):ContDiff ℝ ∞ (g i):=by
    apply ZTd ((hχ i).mul hT) (hd i)
    intro x hx
    exact hden i x (tsupport_mul_subset_left hx)
  have hgc (i:ι):HasCompactSupport (g i):=
    ZTc (hχc i |>.mul_right)
  have hcoef (i:ι) (x:E):g i x * d i x=χ i x * T x:=by
    exact ZTb (χ:=fun y=>χ i y * T y) (d:=d i)
      (fun y hy=>hden i y (tsupport_mul_subset_left hy)) x
  obtain ⟨H,hH,hHc,hHs,hHsmall,hHd⟩:=ZyA hf hg hgc
    (fun i x hx hs=>hzero i x hx (hsupp i hs)) hε
  refine ⟨H,hH,hHc,hHs.trans (iUnion_mono hsupp),hHsmall,?_⟩
  intro x hx
  rw [hHd x hx]
  simp only [sum_apply,smul_apply,smul_eq_mul]
  change (∑ i,g i x * d i x)=T x
  simp_rw [hcoef]
  rw [← Finset.sum_mul]
  by_cases hTx:T x=0
  · simp [hTx]
  · rw [hpartition x hx hTx,one_mul]
end SR.zf4
end
section
open Set Manifold
open scoped ContDiff Topology BigOperators
namespace SR.zf4
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
lemma Zp1 {K O:Set E} {T:E→ ℝ} (v:E)
    (hK:IsCompact K) (hO:IsOpen O) (hKO:K ⊆ O) (hT:ContDiff ℝ ∞ T)
    (hlocal: ∀ p∈ K ∩ tsupport T,∃ U:Set E,IsOpen U∧p∈ U∧
      ∃ f:E→ ℝ,ContDiff ℝ ∞ f∧(∀ x∈ K ∩ U,f x=0)∧
        ∀ x∈ U,fderiv ℝ f x v≠ 0)
    {ε:ℝ} (hε:0 < ε):
    ∃ H:E→ ℝ,ContDiff ℝ ∞ H∧HasCompactSupport H∧tsupport H ⊆ O∧
      (∀ x,|H x| < ε)∧ ∀ x∈ K,fderiv ℝ H x v=T x:=by
  classical
  let I:={p:E // p∈ K ∩ tsupport T}
  have hl (p:I):=hlocal p.val p.property
  choose U hU hpU f hf hzero hden using hl
  let W:I→ Set E:=fun p=>(U p ∩ O) ∩ Metric.ball p.val 1
  have hW (p:I):IsOpen (W p):=((hU p).inter hO).inter Metric.isOpen_ball
  have hpW (p:I):p.val∈ W p:=
    ⟨⟨hpU p,hKO p.property.1⟩,Metric.mem_ball_self zero_lt_one⟩
  have hcover:K ∩ tsupport T ⊆ ⋃ p:I,W p:=by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hpW ⟨x,hx⟩⟩
  have hC:IsCompact (K ∩ tsupport T):=hK.inter_right (isClosed_tsupport T)
  obtain ⟨J,hJ⟩:=hC.elim_finite_subcover W hW hcover
  have hcJ:K ∩ tsupport T ⊆ ⋃ p:J,W p.val:=by
    intro x hx
    obtain ⟨p,hp,hxp⟩:=mem_iUnion₂.mp (hJ hx)
    exact mem_iUnion.mpr ⟨⟨p,hp⟩,hxp⟩
  obtain ⟨χ,hχs⟩:=SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ,E))
    hC.isClosed (fun p:J=>W p.val) (fun p=>hW p.val) hcJ
  have hχ (p:J):ContDiff ℝ ∞ (χ p):=(χ p).contMDiff.contDiff
  have hχc (p:J):HasCompactSupport (χ p):=by
    apply (isCompact_closedBall p.val.val 1).of_isClosed_subset (isClosed_tsupport _)
    intro x hx
    exact Metric.mem_closedBall.mpr (Metric.mem_ball.mp (hχs p hx).2).le
  obtain ⟨H,hH,hHc,hHs,hHb,hHd⟩:=ZwK
    (f:=fun p:J=>f p.val) (χ:=fun p:J=>χ p) (K:=K) v
    (fun p=>hf p.val) hχ hχc hT
    (fun p x hx=>hden p.val x (hχs p hx).1.1)
    (fun p x hx hs=>hzero p.val x ⟨hx,(hχs p hs).1.1⟩)
    (fun x hx hTx=>by
      simpa only [finsum_eq_sum_of_fintype] using
        χ.sum_eq_one ⟨hx,subset_tsupport T (Function.mem_support.mpr hTx)⟩) hε
  refine ⟨H,hH,hHc,?_,hHb,hHd⟩
  intro x hx
  obtain ⟨p,hp⟩:=mem_iUnion.mp (hHs hx)
  exact (hχs p hp).1.2
end SR.zf4
end
section
open Filter Set Metric
open scoped ContDiff Topology
namespace SR.zf4
public abbrev Base:=ℝ × ℝ
public def zoe (p:Base) (φ:ContDiffBump p) (B:ℝ) (x:Base):ℝ:=
  B * (x.2 - p.2) * φ x
lemma ZJL (p:Base) (φ:ContDiffBump p) (B:ℝ):
    ContDiff ℝ ∞ (zoe p φ B):=
  (contDiff_const.mul (contDiff_snd.sub contDiff_const)).mul φ.contDiff
lemma ZcI (p:Base) (φ:ContDiffBump p) (B:ℝ):
    tsupport (zoe p φ B) ⊆ closedBall p φ.rOut:=by
  rw [← φ.tsupport_eq]
  exact tsupport_mul_subset_right
lemma ZJJ (p:Base) (φ:ContDiffBump p) (B:ℝ):
    HasCompactSupport (zoe p φ B):=by
  exact φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
    (by rw [φ.tsupport_eq]; exact ZcI p φ B)
lemma ZJK {p x:Base} (φ:ContDiffBump p) (B:ℝ)
    (hx:x∈ ball p φ.rIn):
    fderiv ℝ (zoe p φ B) x (0,1)=B:=by
  have he:zoe p φ B=ᶠ[𝓝 x] (fun y:Base=>B * (y.2 - p.2)):=by
    filter_upwards [φ.eventuallyEq_one_of_mem_ball hx] with y hy
    simp only [zoe,hy,Pi.one_apply,mul_one]
  rw [he.fderiv_eq]
  have hd:HasFDerivAt (fun y:Base=>B * (y.2 - p.2))
      (B • (ContinuousLinearMap.snd ℝ ℝ ℝ)) x:=
    (hasFDerivAt_snd.sub_const p.2).const_mul B
  rw [hd.fderiv]
  simp
lemma ZJI (p:Base) (φ:ContDiffBump p) (B:ℝ) (x:Base):
    |zoe p φ B x| ≤ |B| * φ.rOut:=by
  by_cases hz:φ x=0
  · simp only [zoe,hz,mul_zero,abs_zero]
    exact mul_nonneg (abs_nonneg _) φ.rOut_pos.le
  have hmem:x∈ ball p φ.rOut:=by
    rw [← φ.support_eq]
    exact hz
  have hdist:dist x p < φ.rOut:=hmem
  have hcoord: |x.2 - p.2| ≤ dist x p:=by
    simpa only [dist_eq_norm,Prod.snd_sub,Real.norm_eq_abs] using norm_snd_le (x - p)
  have hφ: |φ x| ≤ 1:=by rw [abs_of_nonneg φ.nonneg]; exact φ.le_one
  calc
    |zoe p φ B x| = |B| * |x.2 - p.2| * |φ x| :=by simp only [zoe,abs_mul]
    _≤ |B| * φ.rOut * 1:=mul_le_mul (mul_le_mul_of_nonneg_left
      (hcoord.trans hdist.le) (abs_nonneg B)) hφ (abs_nonneg _)
        (mul_nonneg (abs_nonneg B) φ.rOut_pos.le)
    _= |B| * φ.rOut:=mul_one _
lemma Zw7 {p:Base} {U:Set Base}
    (hU:IsOpen U) (hpU:p∈ U) (B:ℝ) {ε:ℝ} (hε:0 < ε):
    ∃ H:Base→ ℝ,ContDiff ℝ ∞ H∧HasCompactSupport H∧tsupport H ⊆ U∧
      (∀ x,|H x| < ε)∧ ∃ V:Set Base,IsOpen V∧p∈ V∧V ⊆ U∧
        ∀ x∈ V,fderiv ℝ H x (0,1)=B:=by
  obtain ⟨r,hr,hrU⟩:=Metric.isOpen_iff.mp hU p hpU
  let δ:=min (r / 2) (ε / (|B| + 1))
  have hden:0 < |B| + 1:=by positivity
  have hδ:0 < δ:=lt_min (by positivity) (div_pos hε hden)
  have hδr:δ < r:=lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let φ:ContDiffBump p:=⟨δ / 2,δ,by positivity,by linarith⟩
  have hball:closedBall p δ ⊆ U:=by
    intro x hx
    exact hrU ((mem_ball).mpr (lt_of_le_of_lt hx hδr))
  have hsmall: |B| * δ < ε:=by
    have hb: |B| * (ε / (|B| + 1)) < ε:=by
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ hden).mpr
      nlinarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg B)) hb
  refine ⟨zoe p φ B,ZJL p φ B,
    ZJJ p φ B,(ZcI p φ B).trans hball,
    (fun x=>lt_of_le_of_lt (ZJI p φ B x) hsmall),
    ball p φ.rIn,isOpen_ball,mem_ball_self φ.rIn_pos,?_,?_⟩
  · exact (ball_subset_closedBall.trans (closedBall_subset_closedBall φ.rIn_lt_rOut.le)).trans hball
  · exact fun x hx=>ZJK φ B hx
end SR.zf4
end
section
open Set
open scoped ContDiff BigOperators
namespace SR.zf4
lemma Zwg {ι:Type*} [Fintype ι]
    (p:ι→ Base) (hp:Function.Injective p) {U:Set Base}
    (hU:IsOpen U) (hpU: ∀ i,p i∈ U) (B:ℝ) {ε:ℝ} (hε:0 < ε):
    ∃ H:Base→ ℝ,ContDiff ℝ ∞ H∧HasCompactSupport H∧tsupport H ⊆ U∧
      (∀ x,|H x| < ε)∧ ∃ V:Set Base,IsOpen V∧(∀ i,p i∈ V)∧V ⊆ U∧
        ∀ x∈ V,fderiv ℝ H x (0,1)=B:=by
  classical
  obtain ⟨W,hW,hdisj⟩:=(Set.finite_range p).t2_separation
  let e:=ε / ((Fintype.card ι:ℝ) + 1)
  have hden:0 < (Fintype.card ι:ℝ) + 1:=by positivity
  have he:0 < e:=div_pos hε hden
  have hlocal (i:ι):=Zw7
    ((hW (p i)).2.inter hU) ⟨(hW (p i)).1,hpU i⟩ B he
  choose H hH hHc hHs hHb V hVo hpV hVU hVD using hlocal
  let F:Base→ ℝ:=fun x=> ∑ i,H i x
  have hFs:tsupport F ⊆ ⋃ i,tsupport (H i):=by
    apply closure_minimal
    · intro x hx
      by_contra hnot
      have hz:F x=0:=by
        apply Finset.sum_eq_zero
        intro i _
        exact image_eq_zero_of_notMem_tsupport (fun hi=>hnot (mem_iUnion.mpr ⟨i,hi⟩))
      exact hx hz
    · exact isClosed_iUnion_of_finite (fun i=>isClosed_tsupport (H i))
  have hFc:HasCompactSupport F:=
    (isCompact_iUnion (fun i=>hHc i)).of_isClosed_subset (isClosed_tsupport F) hFs
  have hFU:tsupport F ⊆ U:=by
    intro x hx
    obtain ⟨i,hi⟩:=mem_iUnion.mp (hFs hx)
    exact (hHs i hi).2
  refine ⟨F,ContDiff.sum (fun i _=>hH i),hFc,hFU,?_,⋃ i,V i,
    isOpen_iUnion hVo,(fun i=>mem_iUnion.mpr ⟨i,hpV i⟩),?_,?_⟩
  · intro x
    have hsum: |F x| ≤ (Fintype.card ι:ℝ) * e:=by
      calc
        |F x| ≤ ∑ i,|H i x| :=Finset.abs_sum_le_sum_abs _ _
        _≤ ∑ _i:ι,e:=Finset.sum_le_sum (fun i _=>(hHb i x).le)
        _=(Fintype.card ι:ℝ) * e:=by simp
    apply lt_of_le_of_lt hsum
    change (Fintype.card ι:ℝ) * (ε / ((Fintype.card ι:ℝ) + 1)) < ε
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hden).mpr
    nlinarith
  · intro x hx
    obtain ⟨i,hi⟩:=mem_iUnion.mp hx
    exact (hVU i hi).2
  · intro x hx
    obtain ⟨i,hi⟩:=mem_iUnion.mp hx
    change fderiv ℝ (fun y=> ∑ j,H j y) x (0,1)=B
    rw [fderiv_fun_sum (fun j _=>(hH j).differentiable (by simp) x),sum_apply]
    rw [Finset.sum_eq_single i]
    · exact hVD i x hi
    · intro j _ hji
      have hxWi:x∈ W (p i):=(hVU i hi).1
      have hd:Disjoint (W (p i)) (W (p j)):=
        hdisj (mem_range_self i) (mem_range_self j) (fun hij=>hji (hp hij).symm)
      have hnot:x ∉ tsupport (H j):=fun hh=>
        (Set.disjoint_left.mp hd) hxWi (hHs j hh).1
      rw [fderiv_of_notMem_tsupport ℝ hnot]
      rfl
    · simp
end SR.zf4
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR.zf4
lemma Zyh {K O P:Set Base}
    (hK:IsCompact K) (hO:IsOpen O) (hKO:K ⊆ O)
    (hP:P.Finite) (hPK:P ⊆ K)
    (hlocal: ∀ p∈ K \ P,∃ U:Set Base,IsOpen U∧p∈ U∧
      ∃ f:Base→ ℝ,ContDiff ℝ ∞ f∧(∀ x∈ K ∩ U,f x=0)∧
        ∀ x∈ U,fderiv ℝ f x (0,1)≠ 0)
    (B:ℝ) {ε:ℝ} (hε:0 < ε):
    ∃ H:Base→ ℝ,ContDiff ℝ ∞ H∧HasCompactSupport H∧tsupport H ⊆ O∧
      (∀ x,|H x| < ε)∧ ∀ x∈ K,fderiv ℝ H x (0,1)=B:=by
  classical
  let:Fintype P:=hP.fintype
  obtain ⟨H₀,hH₀,hH₀c,hH₀s,hH₀b,V,hV,hPV,_,hH₀d⟩:=
    Zwg (fun p:P=>p.val) Subtype.val_injective hO
      (fun p=>hKO (hPK p.property)) B (half_pos hε)
  let T:Base→ ℝ:=fun x=>B - fderiv ℝ H₀ x (0,1)
  have hT:ContDiff ℝ ∞ T:=
    contDiff_const.sub (((hH₀.fderiv_right (by simp)).clm_apply contDiff_const))
  have hTV (p:Base) (hp:p∈ V):p ∉ tsupport T:=by
    rw [notMem_tsupport_iff_eventuallyEq]
    filter_upwards [hV.mem_nhds hp] with x hx
    change B - fderiv ℝ H₀ x (0,1)=0
    rw [hH₀d x hx,sub_self]
  have hl (p:Base) (hp:p∈ K ∩ tsupport T):=
    hlocal p ⟨hp.1,fun hpp=>hTV p (hPV ⟨p,hpp⟩) hp.2⟩
  obtain ⟨H₁,hH₁,hH₁c,hH₁s,hH₁b,hH₁d⟩:=
    Zp1 (0,1) hK hO hKO hT hl (half_pos hε)
  refine ⟨fun x=>H₀ x + H₁ x,hH₀.add hH₁,?_,?_,?_,?_⟩
  · exact (hH₀c.union hH₁c).of_isClosed_subset (isClosed_tsupport _) (tsupport_add H₀ H₁)
  · exact (tsupport_add H₀ H₁).trans (union_subset hH₀s hH₁s)
  · intro x
    calc
      |H₀ x + H₁ x| ≤ |H₀ x| + |H₁ x| :=abs_add_le _ _
      _ < ε / 2 + ε / 2:=add_lt_add (hH₀b x) (hH₁b x)
      _=ε:=add_halves ε
  · intro x hx
    rw [fderiv_fun_add (hH₀.differentiable (by simp) x)
      (hH₁.differentiable (by simp) x),add_apply,hH₁d x hx]
    change fderiv ℝ H₀ x (0,1) + (B - fderiv ℝ H₀ x (0,1))=B
    ring
end SR.zf4
end
section
open Set Metric Filter
open scoped ContDiff Topology
namespace SR.zf4
lemma ZDH {K U:Set Base} {p:Base} {f:Base→ ℝ}
    (hU:IsOpen U) (hp:p∈ U) (hf:ContDiffOn ℝ ∞ f U)
    (hz: ∀ x∈ K ∩ U,f x=0) (hd:fderiv ℝ f p (0,1)≠ 0):
    ∃ W:Set Base,IsOpen W∧p∈ W∧
      ∃ F:Base→ ℝ,ContDiff ℝ ∞ F∧(∀ x∈ K ∩ W,F x=0)∧
        ∀ x∈ W,fderiv ℝ F x (0,1)≠ 0:=by
  obtain ⟨r,hr,hrU⟩:=Metric.isOpen_iff.mp hU p hp
  let φ:ContDiffBump p:=⟨r / 4,r / 2,by positivity,by linarith⟩
  have hs:tsupport φ ⊆ U:=by
    rw [φ.tsupport_eq]
    exact fun x hx=>hrU (lt_of_le_of_lt hx (by change r / 2 < r; linarith))
  let F:Base→ ℝ:=fun x=>φ x * f x
  have hF:ContDiff ℝ ∞ F:=by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx:x∈ tsupport φ
    · exact φ.contDiff.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds (hs hx)))
    · apply contDiffAt_const.congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      change φ y * f y=0
      rw [show φ y=0 from hy,zero_mul]
  have he:F=ᶠ[𝓝 p] f:=by
    filter_upwards [φ.eventuallyEq_one_of_mem_ball (mem_ball_self φ.rIn_pos)] with x hx
    change φ x * f x=f x
    rw [show φ x=1 from hx,one_mul]
  have hFp:fderiv ℝ F p (0,1)≠ 0:=by rw [he.fderiv_eq]; exact hd
  let N:Set Base:={x | fderiv ℝ F x (0,1)≠ 0}
  have hdF:ContDiff ℝ ∞ (fun x=>fderiv ℝ F x (0,1)):=
    (hF.fderiv_right (by simp)).clm_apply contDiff_const
  have hN:IsOpen N:=isOpen_ne.preimage hdF.continuous
  refine ⟨ball p φ.rIn ∩ N,isOpen_ball.inter hN,⟨mem_ball_self φ.rIn_pos,hFp⟩,
    F,hF,?_,fun x hx=>hx.2⟩
  intro x hx
  have hxU:x∈ U:=hrU (lt_trans hx.2.1 (by change r / 4 < r; linarith))
  change φ x * f x=0
  rw [hz x ⟨hx.1,hxU⟩,mul_zero]
lemma ZRs {K O P:Set Base}
    (hK:IsCompact K) (hO:IsOpen O) (hKO:K ⊆ O)
    (hP:P.Finite) (hPK:P ⊆ K)
    (hlocal: ∀ p∈ K \ P,∃ U:Set Base,IsOpen U∧p∈ U∧
      ∃ f:Base→ ℝ,ContDiffOn ℝ ∞ f U∧(∀ x∈ K ∩ U,f x=0)∧
        fderiv ℝ f p (0,1)≠ 0)
    (B:ℝ) {ε:ℝ} (hε:0 < ε):
    ∃ H:Base→ ℝ,ContDiff ℝ ∞ H∧HasCompactSupport H∧tsupport H ⊆ O∧
      (∀ x,|H x| < ε)∧ ∀ x∈ K,fderiv ℝ H x (0,1)=B:=by
  apply Zyh hK hO hKO hP hPK _ B hε
  intro p hp
  obtain ⟨U,hU,hpU,f,hf,hz,hd⟩:=hlocal p hp
  exact ZDH hU hpU hf hz hd
end SR.zf4
end
section
open Set
open scoped ContDiff Topology
namespace SR.zcm
variable {B:Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {ρ:B × ℝ→ ℝ} {U:Set B}
lemma zLC (hU:IsOpen U) (hρ:ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hpos: ∀ b∈ U,∀ t,0 < ρ (b,t))
    (hper: ∀ b∈ U,Function.Periodic (fun t=>ρ (b,t)) 1)
    (hmass: ∀ b∈ U,(∫ t in 0..1,ρ (b,t))=1) {b:B} (hb:b∈ U) (θ:ℝ):
    HasDerivAt (zb3 ρ b) (ρ (b,zb3 ρ b θ))⁻¹ θ:=by
  have hi:Differentiable ℝ (zb3 ρ b):=
    (zeT.zjb hU
      (zLN hU hρ hpos hper hmass) hb).differentiable (by simp)
  have hc:=(zn2 hU hρ hb (zb3 ρ b θ)).comp θ (hi θ).hasDerivAt
  have hid:(fun x=>clock ρ b (zb3 ρ b x))=id:=
    funext (zkx hU hρ hper hmass hb)
  change HasDerivAt (fun x=>clock ρ b (zb3 ρ b x)) _ θ at hc
  rw [hid] at hc
  have heq:ρ (b,zb3 ρ b θ) * deriv (zb3 ρ b) θ=1:=
    hc.unique (hasDerivAt_id θ)
  refine (hi θ).hasDerivAt.congr_deriv ?_
  apply mul_left_cancel₀ (hpos b hb (zb3 ρ b θ)).ne'
  rw [mul_inv_cancel₀ (hpos b hb (zb3 ρ b θ)).ne',heq]
lemma Zuo
    (hU:IsOpen U) (hρ:ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hpos: ∀ b∈ U,∀ t,0 < ρ (b,t))
    (hper: ∀ b∈ U,Function.Periodic (fun t=>ρ (b,t)) 1)
    (hmass: ∀ b∈ U,(∫ t in 0..1,ρ (b,t))=1)
    {F:B × ℝ→ ℝ} (hF:ContDiffOn ℝ ∞ F (U ×ˢ univ))
    {b:B} (hb:b∈ U) (θ:ℝ):
    deriv (fun t=>zel ρ F (b,t)) θ=0↔
      deriv (fun t=>F (b,t)) (zb3 ρ b θ)=0:=by
  have hf:=(zeT.zjb hU hF hb).differentiable (by simp)
  have hd:=(hf (zb3 ρ b θ)).hasDerivAt.comp θ
    (zLC hU hρ hpos hper hmass hb θ)
  change deriv ((fun t=>F (b,t)) ∘ zb3 ρ b) θ=0↔_
  rw [hd.deriv]
  simp [(hpos b hb (zb3 ρ b θ)).ne']
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma Zgu
    (hU:IsOpen U) (hρ:ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hpos: ∀ b∈ U,∀ t,0 < ρ (b,t))
    (hper: ∀ b∈ U,Function.Periodic (fun t=>ρ (b,t)) 1)
    (hmass: ∀ b∈ U,(∫ t in 0..1,ρ (b,t))=1)
    {F:B × ℝ→ E} (hF:ContDiffOn ℝ ∞ F (U ×ˢ univ))
    {b:B} (hb:b∈ U) (θ:ℝ)
    (hzero:fderiv ℝ F (b,zb3 ρ b θ) (0,1)=0) (v:B):
    fderiv ℝ (fun x=>zel ρ F (x,θ)) b v=
      fderiv ℝ (fun x=>F (x,zb3 ρ b θ)) b v:=by
  have hInv:ContDiffAt ℝ ∞ (fun z:B × ℝ=>zb3 ρ z.1 z.2) (b,θ):=
    (zLN hU hρ hpos hper hmass).contDiffAt
    ((hU.prod isOpen_univ).mem_nhds ⟨hb,mem_univ θ⟩)
  have hi:DifferentiableAt ℝ (fun x=>zb3 ρ x θ) b:=
    (hInv.comp b (contDiff_id.prodMk contDiff_const).contDiffAt).differentiableAt (by simp)
  have hF':DifferentiableAt ℝ F (b,zb3 ρ b θ):=
    (hF.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hb,mem_univ _⟩)).differentiableAt (by simp)
  have hd:=hF'.hasFDerivAt.comp b ((hasFDerivAt_id b).prodMk hi.hasFDerivAt)
  have hf:=hF'.hasFDerivAt.comp b (hasFDerivAt_prodMk_left (𝕜:=ℝ) b (zb3 ρ b θ))
  simp only [id_eq] at hd
  change fderiv ℝ (F ∘ fun x=>(x,zb3 ρ x θ)) b v=
    fderiv ℝ (F ∘ fun x=>(x,zb3 ρ b θ)) b v
  rw [hd.fderiv,hf.fderiv]
  change fderiv ℝ F (b,zb3 ρ b θ)
    (v,fderiv ℝ (fun x=>zb3 ρ x θ) b v)=
      fderiv ℝ F (b,zb3 ρ b θ) (v,0)
  rw [show (v,fderiv ℝ (fun x=>zb3 ρ x θ) b v)=
    (v,0) + (fderiv ℝ (fun x=>zb3 ρ x θ) b v) • (0,1) by simp]
  rw [map_add,map_smul,hzero,smul_zero,add_zero]
end SR.zcm
end
section
open Set
open scoped ContDiff
namespace SR.zax
public def zhp (a A s h t:ℝ):ℝ:=zfF a A s h (2 * Real.pi * t)
variable {B:Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
lemma zya {a A s h:B→ ℝ}
    (ha:ContDiff ℝ ∞ a) (hA:ContDiff ℝ ∞ A)
    (hs:ContDiff ℝ ∞ s) (hh:ContDiff ℝ ∞ h):
    ContDiff ℝ ∞ (fun z:B × ℝ=>zhp (a z.1) (A z.1) (s z.1) (h z.1) z.2):=by
  have hb:ContDiff ℝ ∞ (fun z:B × ℝ=>zfE (a z.1) (2 * Real.pi * z.2)):=
    zIh.comp ((ha.comp contDiff_fst).prodMk (contDiff_const.mul contDiff_snd))
  exact ((hh.comp contDiff_fst).add
    ((contDiff_const.sub (hs.comp contDiff_fst)).mul hb)).add
      ((hs.comp contDiff_fst).mul ((hA.comp contDiff_fst).mul
        (contDiff_const.mul contDiff_snd).cos))
lemma ZWr {a A s:ℝ} (ha:0 < a) (hA:0 < A)
    (hs:s∈ Icc (0:ℝ) 1) (h t:ℝ):
    deriv (zhp a A s h) t=0↔Real.sin (2 * Real.pi * t)=0:=by
  have hd:=(zLB a A s h (2 * Real.pi * t)).comp t
    ((hasDerivAt_id t).const_mul (2 * Real.pi))
  change deriv ((zfF a A s h) ∘ fun u=>2 * Real.pi * u) t=0↔_
  rw [hd.deriv]
  have hspeed:=(zRH ha hA hs.1 hs.2 (2 * Real.pi * t)).ne'
  simp [hspeed,Real.pi_ne_zero]
lemma ZWD {t:ℝ} (ht:t∈ Ico (0:ℝ) 1):
    Real.sin (2 * Real.pi * t)=0↔t=0 ∨ t=1 / 2:=by
  have hp:0 < 2 * Real.pi:=by positivity
  have hperiod:2 * Real.pi * t∈ Ico (0:ℝ) (2 * Real.pi):=
    ⟨mul_nonneg hp.le ht.1,by nlinarith [ht.2]⟩
  have hzero:=(zVC (a:=1) (θ:=2 * Real.pi * t) one_ne_zero).symm.trans
    (Zkv (a:=1) one_ne_zero hperiod)
  rw [hzero]
  constructor
  · rintro (hz | hz)
    · left; nlinarith
    · right; nlinarith [Real.pi_pos]
  · rintro (rfl | rfl)
    · simp
    · right; ring
variable [FiniteDimensional ℝ B] {ρ:B × ℝ→ ℝ} {U:Set B}
omit [FiniteDimensional ℝ B] in
lemma ZBU (hU:IsOpen U) (hρ:ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hpos: ∀ b∈ U,∀ t,0 < ρ (b,t))
    (hper: ∀ b∈ U,Function.Periodic (fun t=>ρ (b,t)) 1)
    (hmass: ∀ b∈ U,(∫ t in 0..1,ρ (b,t))=1)
    {b:B} (hb:b∈ U) {θ:ℝ} (hθ:θ∈ Ico (0:ℝ) 1):
    zcm.zb3 ρ b θ∈ Ico (0:ℝ) 1:=by
  have hm:=zcm.zpQ hU hρ hpos hb
  have hi:=zcm.zkx hU hρ hper hmass hb θ
  have hc1:zcm.clock ρ b 1=1:=hmass b hb
  constructor
  · apply hm.le_iff_le.mp
    simpa only [zcm.zrv,hi] using hθ.1
  · apply hm.lt_iff_lt.mp
    rw [hi,hc1]
    exact hθ.2
lemma zOm
    {a A s h:B→ ℝ}
    (ha:ContDiff ℝ ∞ a) (hA:ContDiff ℝ ∞ A)
    (hs:ContDiff ℝ ∞ s) (hh:ContDiff ℝ ∞ h)
    (hU:IsOpen U) (hρ:ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hpos: ∀ b∈ U,∀ t,0 < ρ (b,t))
    (hper: ∀ b∈ U,Function.Periodic (fun t=>ρ (b,t)) 1)
    (hmass: ∀ b∈ U,(∫ t in 0..1,ρ (b,t))=1)
    {b:B} (hb:b∈ U) (hab:0 < a b) (hAb:0 < A b)
    (hsb:s b∈ Icc (0:ℝ) 1) {θ:ℝ} (hθ:θ∈ Ico (0:ℝ) 1):
    deriv (fun t=>zcm.zel ρ
      (fun z=>zhp (a z.1) (A z.1) (s z.1) (h z.1) z.2) (b,t)) θ=0↔
      θ=0 ∨ θ=zcm.clock ρ b (1 / 2):=by
  rw [zcm.Zuo hU hρ hpos hper hmass
    (zya ha hA hs hh).contDiffOn hb θ]
  change deriv (zhp (a b) (A b) (s b) (h b)) (zcm.zb3 ρ b θ)=0↔_
  rw [ZWr hab hAb hsb,
    ZWD (ZBU hU hρ hpos hper hmass hb hθ)]
  constructor
  · rintro (hz | hz)
    · left
      have hi:=zcm.zkx hU hρ hper hmass hb θ
      simpa only [hz,zcm.zrv] using hi.symm
    · right
      have hi:=zcm.zkx hU hρ hper hmass hb θ
      simpa only [hz] using hi.symm
  · rintro (rfl | rfl)
    · left
      have hi:=zcm.zsc hU hρ hpos hb 0
      simpa only [zcm.zrv] using hi
    · exact Or.inr (zcm.zsc hU hρ hpos hb (1 / 2))
end SR.zax
end
section
open Set
open scoped ContDiff
namespace SR.zax
public def zmx (a A s:ℝ):ℝ:=(1 - s) * (2 * Real.arctan a) + s * A
lemma ZWt (a A s h:ℝ):
    zhp a A s h 0=h + zmx a A s:=by
  simpa only [zhp,mul_zero,zmx] using zIk a A s h
lemma ZWs (a A s h:ℝ):
    zhp a A s h (1 / 2)=h - zmx a A s:=by
  have he:2 * Real.pi * (1 / 2:ℝ)=Real.pi:=by ring
  simpa only [zhp,he,zmx] using zIj a A s h
variable {B:Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
lemma zCI {a A s:B→ ℝ}
    (ha:ContDiff ℝ ∞ a) (hA:ContDiff ℝ ∞ A) (hs:ContDiff ℝ ∞ s):
    ContDiff ℝ ∞ (fun x=>zmx (a x) (A x) (s x)):=
  ((contDiff_const.sub hs).mul (contDiff_const.mul ha.arctan)).add (hs.mul hA)
lemma Zim {a A s h:B→ ℝ}
    (ha:ContDiff ℝ ∞ a) (hA:ContDiff ℝ ∞ A)
    (hs:ContDiff ℝ ∞ s) (hh:ContDiff ℝ ∞ h) (b:B) {t:ℝ}
    (ht:Real.sin (2 * Real.pi * t)=0):
    fderiv ℝ (fun z:B × ℝ=>zhp (a z.1) (A z.1) (s z.1) (h z.1) z.2)
      (b,t) (0,1)=0:=by
  have hd:=(zLB (a b) (A b) (s b) (h b) (2 * Real.pi * t)).comp t
    ((hasDerivAt_id t).const_mul (2 * Real.pi))
  have hf:=zha.zji (zya ha hA hs hh) b t
  have he:=hf.unique hd
  simpa only [ht,neg_zero,zero_mul,zha.zhZ] using he
variable [FiniteDimensional ℝ B] {ρ:B × ℝ→ ℝ} {U:Set B}
lemma ZOK {a A s h:B→ ℝ}
    (ha:ContDiff ℝ ∞ a) (hA:ContDiff ℝ ∞ A)
    (hs:ContDiff ℝ ∞ s) (hh:ContDiff ℝ ∞ h)
    (hU:IsOpen U) (hρ:ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hpos: ∀ b∈ U,∀ t,0 < ρ (b,t))
    (hper: ∀ b∈ U,Function.Periodic (fun t=>ρ (b,t)) 1)
    (hmass: ∀ b∈ U,(∫ t in 0..1,ρ (b,t))=1)
    {b:B} (hb:b∈ U) (v:B):
    let F:=fun z:B × ℝ=>zhp (a z.1) (A z.1) (s z.1) (h z.1) z.2
    let amp:=fun x=>zmx (a x) (A x) (s x)
    fderiv ℝ (fun x=>zcm.zel ρ F (x,0)) b v=
      fderiv ℝ h b v + fderiv ℝ amp b v∧
    fderiv ℝ (fun x=>zcm.zel ρ F
      (x,zcm.clock ρ b (1 / 2))) b v=
      fderiv ℝ h b v - fderiv ℝ amp b v:=by
  dsimp only
  let F:=fun z:B × ℝ=>zhp (a z.1) (A z.1) (s z.1) (h z.1) z.2
  let amp:=fun x=>zmx (a x) (A x) (s x)
  have hF:ContDiff ℝ ∞ F:=zya ha hA hs hh
  have hamp:ContDiff ℝ ∞ amp:=zCI ha hA hs
  have hi₀:zcm.zb3 ρ b 0=0:=by
    simpa only [zcm.zrv] using
      zcm.zsc hU hρ hpos hb 0
  have hi₁:=zcm.zsc hU hρ hpos hb (1 / 2)
  have hz₀:fderiv ℝ F (b,zcm.zb3 ρ b 0) (0,1)=0:=by
    rw [hi₀]
    exact Zim ha hA hs hh b (by simp)
  have hz₁:fderiv ℝ F
      (b,zcm.zb3 ρ b (zcm.clock ρ b (1 / 2))) (0,1)=0:=by
    rw [hi₁]
    apply Zim ha hA hs hh b
    have he:2 * Real.pi * (1 / 2:ℝ)=Real.pi:=by ring
    rw [he,Real.sin_pi]
  have hd₀:=zcm.Zgu hU hρ hpos hper hmass
    hF.contDiffOn hb 0 hz₀ v
  have hd₁:=zcm.Zgu hU hρ hpos hper hmass
    hF.contDiffOn hb (zcm.clock ρ b (1 / 2)) hz₁ v
  rw [hi₀] at hd₀
  rw [hi₁] at hd₁
  have he₀:(fun x=>F (x,0))=(fun x=>h x + amp x):=
    funext (fun x=>ZWt (a x) (A x) (s x) (h x))
  have he₁:(fun x=>F (x,1 / 2))=(fun x=>h x - amp x):=
    funext (fun x=>ZWs (a x) (A x) (s x) (h x))
  rw [he₀,fderiv_fun_add (hh.differentiable (by simp) b)
    (hamp.differentiable (by simp) b),add_apply] at hd₀
  rw [he₁,fderiv_fun_sub (hh.differentiable (by simp) b)
    (hamp.differentiable (by simp) b),sub_apply] at hd₁
  exact ⟨hd₀,hd₁⟩
end SR.zax
end
section
open Set
open scoped ContDiff
namespace SR.zax
open zf4
lemma zKX {K O P:Set Base}
    (hK:IsCompact K) (hO:IsOpen O) (hKO:K ⊆ O)
    (hP:P.Finite) (hPK:P ⊆ K)
    (hlocal: ∀ p∈ K \ P,∃ U:Set Base,IsOpen U∧p∈ U∧
      ∃ f:Base→ ℝ,ContDiffOn ℝ ∞ f U∧(∀ x∈ K ∩ U,f x=0)∧
        fderiv ℝ f p (0,1)≠ 0)
    {a A s:Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    (hA:ContDiff ℝ ∞ A) (hs:ContDiff ℝ ∞ s) (T:ℝ)
    {ε:ℝ} (hε:0 < ε):
    ∃ h:Base→ ℝ,ContDiff ℝ ∞ h∧HasCompactSupport h∧tsupport h ⊆ O∧
      (∀ x,|h x| < ε)∧ ∀ x∈ K,
        T < fderiv ℝ (fun y=>h y + zmx (a y) (A y) (s y)) x (0,1)∧
        T < fderiv ℝ (fun y=>h y - zmx (a y) (A y) (s y)) x (0,1):=by
  let amp:=fun y=>zmx (a y) (A y) (s y)
  have hamp:ContDiff ℝ ∞ amp:=zCI ha hA hs
  have hD:Continuous (fun x=>fderiv ℝ amp x (0,1)):=
    ((hamp.fderiv_right (m:= ∞) (by simp)).clm_apply contDiff_const).continuous
  obtain ⟨M,hM⟩:=hK.exists_bound_of_continuousOn hD.continuousOn
  obtain ⟨h,hh,hhc,hhs,hhb,hhd⟩:=ZRs
    hK hO hKO hP hPK hlocal (M + T + 1) hε
  refine ⟨h,hh,hhc,hhs,hhb,?_⟩
  intro x hx
  have hb: |fderiv ℝ amp x (0,1)| ≤ M:=hM x hx
  have hlow:=(abs_le.mp hb).1
  have hupp:=(abs_le.mp hb).2
  have hp:=hhd x hx
  have hd₁:=fderiv_fun_add (hh.differentiable (by simp) x)
    (hamp.differentiable (by simp) x)
  have hd₂:=fderiv_fun_sub (hh.differentiable (by simp) x)
    (hamp.differentiable (by simp) x)
  constructor
  · change T < fderiv ℝ (fun y=>h y + amp y) x (0,1)
    rw [hd₁,add_apply,hp]
    linarith
  · change T < fderiv ℝ (fun y=>h y - amp y) x (0,1)
    rw [hd₂,sub_apply,hp]
    linarith
lemma zLW
    {a A s h:Base→ ℝ} {K U:Set Base} {T:ℝ}
    (ha:ContDiff ℝ ∞ a) (hA:ContDiff ℝ ∞ A)
    (hs:ContDiff ℝ ∞ s) (hh:ContDiff ℝ ∞ h)
    (hU:IsOpen U) (hKU:K ⊆ U) {ρ:Base × ℝ→ ℝ}
    (hρ:ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hpos: ∀ b∈ U,∀ t,0 < ρ (b,t))
    (hper: ∀ b∈ U,Function.Periodic (fun t=>ρ (b,t)) 1)
    (hmass: ∀ b∈ U,(∫ t in 0..1,ρ (b,t))=1)
    (hlarge: ∀ x∈ K,
      T < fderiv ℝ (fun y=>h y + zmx (a y) (A y) (s y)) x (0,1)∧
      T < fderiv ℝ (fun y=>h y - zmx (a y) (A y) (s y)) x (0,1)):
    let F:=fun z:Base × ℝ=>zhp (a z.1) (A z.1) (s z.1) (h z.1) z.2
    ∀ x∈ K,
      T < fderiv ℝ (fun y=>zcm.zel ρ F (y,0)) x (0,1)∧
      T < fderiv ℝ (fun y=>zcm.zel ρ F
        (y,zcm.clock ρ x (1 / 2))) x (0,1):=by
  intro F x hx
  obtain ⟨hd₁,hd₂⟩:=ZOK ha hA hs hh hU hρ hpos hper hmass
    (hKU hx) (0,1)
  obtain ⟨h₁,h₂⟩:=hlarge x hx
  rw [fderiv_fun_add (hh.differentiable (by simp) x)
    ((zCI ha hA hs).differentiable (by simp) x),add_apply] at h₁
  rw [fderiv_fun_sub (hh.differentiable (by simp) x)
    ((zCI ha hA hs).differentiable (by simp) x),sub_apply] at h₂
  exact ⟨hd₁.symm ▸ h₁,hd₂.symm ▸ h₂⟩
end SR.zax
end
section
open Set
open scoped ContDiff
namespace SR.zax
open zf4
public def ziR (ρ:Base × ℝ→ ℝ) (a A s h:Base→ ℝ):Base × ℝ→ ℝ:=
  zcm.zel ρ
    (fun z=>zhp (a z.1) (A z.1) (s z.1) (h z.1) z.2)
lemma zQg (a A s h:ℝ):Function.Periodic (zhp a A s h) 1:=by
  intro t
  simp [zhp,zfF,zfE,mul_add,Real.cos_add_two_pi]
lemma XeO {K L O P:Set Base}
    (hK:IsCompact K) (hL:IsCompact L) (hKL:K ⊆ L)
    (hO:IsOpen O) (hKO:K ⊆ O)
    (hP:P.Finite) (hPK:P ⊆ K)
    (hlocal: ∀ p∈ K \ P,∃ U:Set Base,IsOpen U∧p∈ U∧
      ∃ f:Base→ ℝ,ContDiffOn ℝ ∞ f U∧(∀ x∈ K ∩ U,f x=0)∧
        fderiv ℝ f p (0,1)≠ 0)
    {a A s:Base→ ℝ} {c:Base→ zb2.Plane}
    (ha:ContDiff ℝ ∞ a) (hA:ContDiff ℝ ∞ A)
    (hs:ContDiff ℝ ∞ s) (hc:ContDiff ℝ ∞ c)
    (hapos: ∀ b∈ K,0 < a b)
    (hshape: ∀ b∈ L,
      (0 < a b∧2 * Real.arctan (a b)≤ A b∧s b∈ Icc (0:ℝ) 1∧
        c b= ![(1 - a b ^ 2 / 2) / (1 + a b ^ 2 / 2),0]) ∨
      (s b=1∧Real.pi < A b∧c b 0 ^ 2 + c b 1 ^ 2 < 1))
    (T:ℝ) {ε:ℝ} (hε:0 < ε):
    ∃ h:Base→ ℝ,ContDiff ℝ ∞ h∧HasCompactSupport h∧tsupport h ⊆ O∧
      (∀ x,|h x| < ε)∧ ∃ W:Set Base,IsOpen W∧L ⊆ W∧
      ∃ ρ:Base × ℝ→ ℝ,ContDiffOn ℝ ∞ ρ (W ×ˢ univ)∧
        (∀ b∈ W,∀ t,0 < ρ (b,t))∧
        (∀ b,Function.Periodic (fun t=>ρ (b,t)) 1)∧
        (∀ b∈ W,(∫ t in 0..1,ρ (b,t))=1)∧
        ContDiffOn ℝ ∞ (ziR ρ a A s h) (W ×ˢ univ)∧
        (∀ b∈ W,Function.Periodic (fun t=>ziR ρ a A s h (b,t)) 1)∧
        (∀ b∈ W,(∫ t in 0..1,
          ![Real.cos (ziR ρ a A s h (b,t)),
            Real.sin (ziR ρ a A s h (b,t))])=c b)∧
        (∀ b∈ K,∀ θ∈ Ico (0:ℝ) 1,
          deriv (fun t=>ziR ρ a A s h (b,t)) θ=0↔
            θ=0 ∨ θ=zcm.clock ρ b (1 / 2))∧
        ∀ b∈ K,
          T < fderiv ℝ (fun x=>ziR ρ a A s h (x,0)) b (0,1)∧
          T < fderiv ℝ (fun x=>ziR ρ a A s h
            (x,zcm.clock ρ b (1 / 2))) b (0,1):=by
  obtain ⟨W,hW,hKW,δ,hδ,hdensity⟩:=Zf0 ha hA hs hc hL hshape
  obtain ⟨h,hh,hhc,hhs,hhb,hhlarge⟩:=zKX
    hK hO hKO hP hPK hlocal ha hA hs T (lt_min hε hδ)
  have hhδ: ∀ b,|h b| < δ:=fun b=>lt_of_lt_of_le (hhb b) (min_le_right _ _)
  obtain ⟨ρ,hρ,hpos,hper,hmass,hmean⟩:=hdensity h hh hhδ
  have hα:=zcm.zGq hW hρ hpos
    (fun b _=>hper b) hmass (zya ha hA hs hh).contDiffOn
  have hp:=znC ha hA hs hh
  have hqmean (b:Base) (hb:b∈ W):
      (∫ t in 0..1,zcm.zel ρ
        (fun z=>zgF (a z.1) (A z.1) (s z.1) (h z.1) z.2) (b,t))=c b:=
    (zcm.zOk hW hρ hpos (fun b _=>hper b)
      hmass hp.contDiffOn hb).trans (hmean b hb)
  refine ⟨h,hh,hhc,hhs,(fun x=>lt_of_lt_of_le (hhb x) (min_le_left _ _)),
    W,hW,hKW,ρ,hρ,hpos,hper,hmass,hα,?_,?_,?_,?_⟩
  · intro b hb
    exact zcm.zOl hW hρ hpos (fun b _=>hper b)
      hmass (fun b _=>zQg (a b) (A b) (s b) (h b)) hb
  · intro b hb
    exact hqmean b hb
  · intro b hb θ hθ
    have hAb:0 < A b:=by
      rcases hshape b (hKL hb) with hbase | hinterior
      · exact lt_of_lt_of_le (mul_pos (by norm_num) (Real.arctan_pos.mpr hbase.1)) hbase.2.1
      · exact Real.pi_pos.trans hinterior.2.1
    have hsb:s b∈ Icc (0:ℝ) 1:=by
      rcases hshape b (hKL hb) with hbase | hinterior
      · exact hbase.2.2.1
      · rw [hinterior.1]; exact ⟨zero_le_one,le_rfl⟩
    exact zOm ha hA hs hh hW hρ hpos
      (fun b _=>hper b) hmass (hKW (hKL hb)) (hapos b hb) hAb hsb hθ
  · exact zLW ha hA hs hh hW (hKL.trans hKW) hρ hpos
      (fun b _=>hper b) hmass hhlarge
end SR.zax
end
section
namespace SR.zb2
lemma Zlo {ρ:ℝ→ ℝ} {p:ℝ→ Plane} {c:Plane}
    (hρ:Continuous ρ) (hp:Continuous p)
    (hmass:(∫ t in 0..1,ρ t)=1)
    (hmean:(∫ t in 0..1,ρ t • p t)=c):
    (∫ t in 0..1,ρ t • augment (p t))=augment c:=by
  have hi:IntervalIntegrable (fun t=>ρ t • augment (p t)) MeasureTheory.volume 0 1:=
    (hρ.smul (zvG.comp hp)).intervalIntegrable 0 1
  have hpi:IntervalIntegrable (fun t=>ρ t • p t) MeasureTheory.volume 0 1:=
    (hρ.smul hp).intervalIntegrable 0 1
  have hc (i:Fin 2):(∫ t in 0..1,(ρ t • p t) i)=c i:=by
    have he:=congrArg (fun x:Plane=>x i) hmean
    have hev:(∫ t in 0..1,ρ t • p t) i= ∫ t in 0..1,(ρ t • p t) i:=
      ((ContinuousLinearMap.proj i:Plane→L[ℝ] ℝ).intervalIntegral_comp_comm hpi).symm
    rwa [hev] at he
  ext i
  have hev:(∫ t in 0..1,ρ t • augment (p t)) i=
      ∫ t in 0..1,(ρ t • augment (p t)) i:=
    ((ContinuousLinearMap.proj i:Moments→L[ℝ] ℝ).intervalIntegral_comp_comm hi).symm
  rw [hev]
  fin_cases i
  · simpa [augment] using hmass
  · simpa [augment] using hc 0
  · simpa [augment] using hc 1
end SR.zb2
end
section
open Set
open scoped ContDiff
namespace SR.zax
private lemma ZHU (a A s h:ℝ):Continuous (zgF a A s h):=by
  have hb:Continuous (fun t:ℝ=>zfE a (2 * Real.pi * t)):=by
    unfold zfE
    fun_prop
  have hg:Continuous (fun t:ℝ=>zfF a A s h (2 * Real.pi * t)):=by
    unfold zfF
    fun_prop
  apply continuous_pi
  intro i
  fin_cases i
  · exact Real.continuous_cos.comp hg
  · exact Real.continuous_sin.comp hg
variable {B:Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
lemma ZfZ {a A s:B→ ℝ} {c:B→ zb2.Plane}
    (ha:ContDiff ℝ ∞ a) (hA:ContDiff ℝ ∞ A)
    (hs:ContDiff ℝ ∞ s) (hc:ContDiff ℝ ∞ c)
    {U C K:Set B} (hU:IsOpen U) (hC:IsClosed C) (hCU:C ⊆ U) (hK:IsCompact K)
    (hcollar: ∀ b∈ U,s b=0∧c b= ![(1 - a b ^ 2 / 2) / (1 + a b ^ 2 / 2),0])
    (hrest: ∀ b∈ K \ U,
      (0 < a b∧2 * Real.arctan (a b)≤ A b∧s b∈ Icc (0:ℝ) 1∧
        c b= ![(1 - a b ^ 2 / 2) / (1 + a b ^ 2 / 2),0]) ∨
      (s b=1∧Real.pi < A b∧c b 0 ^ 2 + c b 1 ^ 2 < 1)):
    ∃ ε:ℝ,0 < ε∧ ∀ h:B→ ℝ,ContDiff ℝ ∞ h→
      (∀ b,|h b| < ε)→ (∀ b∈ U,h b=0)→
      ∃ V:Set B,IsOpen V∧K ⊆ V∧ ∃ ρ:B × ℝ→ ℝ,
        ContDiffOn ℝ ∞ ρ (V ×ˢ univ)∧
        (∀ b∈ V,∀ t,0 < ρ (b,t))∧
        (∀ b,Function.Periodic (fun t=>ρ (b,t)) 1)∧
        (∀ b∈ V,(∫ t in 0..1,ρ (b,t) •
          zb2.augment (zgF (a b) (A b) (s b) (h b) t))=
            zb2.augment (c b))∧
        ∀ b∈ V ∩ C,∀ t,ρ (b,t)=ziB (a b) t:=by
  obtain ⟨W,hW,hKW,ε,hε,hsol⟩:=Zf0 ha hA hs hc (hK.diff hU) hrest
  refine ⟨ε,hε,?_⟩
  intro h hh hsmall hzero
  obtain ⟨σ,hσ,hσpos,hσper,hσmass,hσmean⟩:=hsol h hh hsmall
  apply zb2.Zc4
    (znC ha hA hs hh) hU hC hCU hK (fun z=>ziB (a z.1) z.2)
  · exact (zQh.comp ((ha.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn
  · intro b _ t
    exact Zio _ _
  · intro b
    exact Zin (a b)
  · intro b hb
    obtain ⟨hsb,hcb⟩:=hcollar b hb
    simp only [hsb,hzero b hb,hcb]
    exact zSE _ _
  · intro b hb
    refine ⟨W,hW,hKW hb,σ,hσ,hσpos,hσper,?_⟩
    intro x hx
    exact zb2.Zlo (ρ:=fun t=>σ (x,t))
      (p:=fun t=>zgF (a x) (A x) (s x) (h x) t) (c:=c x)
      (zeT.zjb hW hσ hx).continuous (ZHU (a x) (A x) (s x) (h x))
      (hσmass x hx) (hσmean x hx)
end SR.zax
end
section
open Set
open scoped ContDiff
namespace SR.zax
open zf4
lemma Zrf {K L O P U C:Set Base}
    (hK:IsCompact K) (hL:IsCompact L) (hKL:K ⊆ L)
    (hO:IsOpen O) (hKO:K ⊆ O) (hOU:Disjoint O U)
    (hU:IsOpen U) (hC:IsClosed C) (hCU:C ⊆ U)
    (hP:P.Finite) (hPK:P ⊆ K)
    (hlocal: ∀ p∈ K \ P,∃ U:Set Base,IsOpen U∧p∈ U∧
      ∃ f:Base→ ℝ,ContDiffOn ℝ ∞ f U∧(∀ x∈ K ∩ U,f x=0)∧
        fderiv ℝ f p (0,1)≠ 0)
    {a A s:Base→ ℝ} {c:Base→ zb2.Plane}
    (ha:ContDiff ℝ ∞ a) (hA:ContDiff ℝ ∞ A)
    (hs:ContDiff ℝ ∞ s) (hc:ContDiff ℝ ∞ c)
    (hapos: ∀ b∈ K,0 < a b)
    (hcollar: ∀ b∈ U,s b=0∧c b= ![(1 - a b ^ 2 / 2) / (1 + a b ^ 2 / 2),0])
    (hshape: ∀ b∈ L \ U,
      (0 < a b∧2 * Real.arctan (a b)≤ A b∧s b∈ Icc (0:ℝ) 1∧
        c b= ![(1 - a b ^ 2 / 2) / (1 + a b ^ 2 / 2),0]) ∨
      (s b=1∧Real.pi < A b∧c b 0 ^ 2 + c b 1 ^ 2 < 1))
    (T:ℝ) {ε:ℝ} (hε:0 < ε):
    ∃ h:Base→ ℝ,ContDiff ℝ ∞ h∧HasCompactSupport h∧tsupport h ⊆ O∧
      (∀ x,|h x| < ε)∧ ∃ W:Set Base,IsOpen W∧L ⊆ W∧
      ∃ ρ:Base × ℝ→ ℝ,ContDiffOn ℝ ∞ ρ (W ×ˢ univ)∧
        (∀ b∈ W,∀ t,0 < ρ (b,t))∧
        (∀ b,Function.Periodic (fun t=>ρ (b,t)) 1)∧
        (∀ b∈ W,(∫ t in 0..1,ρ (b,t))=1)∧
        (∀ b∈ W ∩ C,∀ t,ρ (b,t)=ziB (a b) t)∧
        ContDiffOn ℝ ∞ (ziR ρ a A s h) (W ×ˢ univ)∧
        (∀ b∈ W,Function.Periodic (fun t=>ziR ρ a A s h (b,t)) 1)∧
        (∀ b∈ W,(∫ t in 0..1,
          ![Real.cos (ziR ρ a A s h (b,t)),
            Real.sin (ziR ρ a A s h (b,t))])=c b)∧
        (∀ b∈ K,∀ θ∈ Ico (0:ℝ) 1,
          deriv (fun t=>ziR ρ a A s h (b,t)) θ=0↔
            θ=0 ∨ θ=zcm.clock ρ b (1 / 2))∧
        ∀ b∈ K,
          T < fderiv ℝ (fun x=>ziR ρ a A s h (x,0)) b (0,1)∧
          T < fderiv ℝ (fun x=>ziR ρ a A s h
            (x,zcm.clock ρ b (1 / 2))) b (0,1):=by
  obtain ⟨δ,hδ,hdensity⟩:=ZfZ ha hA hs hc hU hC hCU hL hcollar hshape
  obtain ⟨h,hh,hhc,hhs,hhb,hhlarge⟩:=zKX
    hK hO hKO hP hPK hlocal ha hA hs T (lt_min hε hδ)
  have hhδ: ∀ b,|h b| < δ:=fun b=>lt_of_lt_of_le (hhb b) (min_le_right _ _)
  have hzero: ∀ b∈ U,h b=0:=by
    intro b hb
    by_contra hn
    exact Set.disjoint_left.mp hOU
      (hhs (subset_tsupport h (Function.mem_support.mpr hn))) hb
  obtain ⟨W,hW,hKW,ρ,hρ,hpos,hper,hmom,hfixed⟩:=hdensity h hh hhδ hzero
  have hboth (b:Base) (hb:b∈ W):=zb2.zMc
    (zeT.zjb hW hρ hb).continuous
    ((znC ha hA hs hh).continuous.comp
      (continuous_const.prodMk continuous_id)) (hmom b hb)
  have hmass: ∀ b∈ W,(∫ t in 0..1,ρ (b,t))=1:=fun b hb=>(hboth b hb).1
  have hmean: ∀ b∈ W,(∫ t in 0..1,ρ (b,t) •
      zgF (a b) (A b) (s b) (h b) t)=c b:=fun b hb=>(hboth b hb).2
  have hnotU (b:Base) (hb:b∈ K):b ∉ U:=
    fun hu=>Set.disjoint_left.mp hOU (hKO hb) hu
  have hα:=zcm.zGq hW hρ hpos
    (fun b _=>hper b) hmass (zya ha hA hs hh).contDiffOn
  have hp:=znC ha hA hs hh
  have hqmean (b:Base) (hb:b∈ W):
      (∫ t in 0..1,zcm.zel ρ
        (fun z=>zgF (a z.1) (A z.1) (s z.1) (h z.1) z.2) (b,t))=c b:=
    (zcm.zOk hW hρ hpos (fun b _=>hper b)
      hmass hp.contDiffOn hb).trans (hmean b hb)
  refine ⟨h,hh,hhc,hhs,(fun x=>lt_of_lt_of_le (hhb x) (min_le_left _ _)),
    W,hW,hKW,ρ,hρ,hpos,hper,hmass,hfixed,hα,?_,?_,?_,?_⟩
  · intro b hb
    exact zcm.zOl hW hρ hpos (fun b _=>hper b)
      hmass (fun b _=>zQg (a b) (A b) (s b) (h b)) hb
  · intro b hb
    exact hqmean b hb
  · intro b hb θ hθ
    have hAb:0 < A b:=by
      rcases hshape b ⟨hKL hb,hnotU b hb⟩ with hbase | hinterior
      · exact lt_of_lt_of_le (mul_pos (by norm_num) (Real.arctan_pos.mpr hbase.1)) hbase.2.1
      · exact Real.pi_pos.trans hinterior.2.1
    have hsb:s b∈ Icc (0:ℝ) 1:=by
      rcases hshape b ⟨hKL hb,hnotU b hb⟩ with hbase | hinterior
      · exact hbase.2.2.1
      · rw [hinterior.1]; exact ⟨zero_le_one,le_rfl⟩
    exact zOm ha hA hs hh hW hρ hpos
      (fun b _=>hper b) hmass (hKW (hKL hb)) (hapos b hb) hAb hsb hθ
  · exact zLW ha hA hs hh hW (hKL.trans hKW) hρ hpos
      (fun b _=>hper b) hmass hhlarge
end SR.zax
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
namespace OMA.R_mo_78026_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold I₂ ∞ M] [CompactSpace M] (g : SmoothMetric M) (A : SmoothingAtlas M),
    ∀ F:M → Space, ContMDiff I₂ I₄ ∞ F →
     (∀ p v, zcy F p v v ≤ (1/2:ℝ)*g.inner p v v) →
     ∃ h:SmoothMetric M, ∀ p v w, h.inner p v w = g.inner p v w - zcy F p v w

def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold I₂ ∞ M] [CompactSpace M] (g : SmoothMetric M) (A : SmoothingAtlas M),
    (∀ (p:M) (w:M → ℝ), ContMDiff I₂ 𝓘(ℝ) ∞ w → ∀ a b : ℝ,
     zbU p a ⊆ (ccV p).target → b^2 < a^2 →
     ContMDiff I₂ 𝓘(ℝ) ∞ (zd5 p w a b)) →
    (∀ F:M → Space, ContMDiff I₂ I₄ ∞ F →
     (∀ p v, zcy F p v v ≤ (1/2:ℝ)*g.inner p v v) →
     ∃ h:SmoothMetric M, ∀ p v w, h.inner p v w = g.inner p v w - zcy F p v w) →
    ∃ F : M → Space, IsSmoothIsometricImmersion M g F

theorem main : H1 → H2 → OMA.R_mo_78026_R2_H2_R1_H2_R1.H2 :=
  fun hp h M _ _ _ _ _ _ g A p2 => h M g A p2 (hp M g A)

end OMA.R_mo_78026_R2_H2_R1_H2_R1_H2_R1
end
