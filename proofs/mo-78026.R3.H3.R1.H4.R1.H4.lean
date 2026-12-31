import OMAReductions.R_mo_78026_R3_H3_R1_H4_R1
/- Apache-2.0. Adapted from mo-78026.R1 (laurilehtinen), mo-78026.R2, openai/math and sphere-eversion.
See mo-78026.R3 for the full attribution and shallow-tree reorganization. -/

noncomputable section
section R3WithFacts
variable [_hfact0 : Fact OAI.SR.FS.SmoothingAtlas.R3Prop_SuppPhasePrim]
variable [_hfact1 : Fact OAI.SR.SV.Loop.R3Prop_AllOrdNorm]
variable [_hfact2 : Fact OAI.SR.SV.Loop.R3Prop_FiveProf]
variable [_hfact3 : Fact OAI.SR.SV.R3Prop_CurveLoop]
variable [_hfact4 : Fact OAI.SR.FS.SmoothingAtlas.R3Prop_GeomNorm]
variable [_hfact5 : Fact OAI.SR.FS.zcb.R3Prop_SuppPatch]
variable [_hfact6 : Fact OAI.SR.FS.SmoothingAtlas.R3Prop_FinExtCross]
variable [_hfact7 : Fact OAI.SR.FS.zaI.R3Prop_PolyMean]
variable [_hfact8 : Fact OAI.SR.FS.SmoothingAtlas.R3Prop_ExactMetric]

section
namespace OAI.SR.FS.SmoothingAtlas
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
open JP JP.Perturbation zbm zaR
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
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0) :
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
              (zcP e χ (fun q=> ![a q^2,0,0]) y)))) := by
  have _hcut : OAI.SR.FS.SmoothingAtlas.R3Prop_SuppPhasePrim := @Fact.out OAI.SR.FS.SmoothingAtlas.R3Prop_SuppPhasePrim _
  exact _hcut A i e he hi hχ hχc hχs l ha hamp S hTS hQ hQO n ℓ hℓx hℓy
end OAI.SR.FS.SmoothingAtlas
end

section
namespace OAI.SR.SV.Loop
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
open RM JP zaE zbm zaR
open WE NF
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
lemma zH0 {S:TopologicalSpace.Opens JP.Base}
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hx:ℓ (cvV 0)=1) (hy:ℓ (cvV 1)=0) :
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
        gramDet (H 0) (H 1)≠ 0∧c < ‖zaQ (H 0) (H 1) (H 2)‖ := by
  have _hcut : OAI.SR.SV.Loop.R3Prop_AllOrdNorm := @Fact.out OAI.SR.SV.Loop.R3Prop_AllOrdNorm _
  exact _hcut l hQ hQO ℓ hx hy
end OAI.SR.SV.Loop
end

section
namespace OAI.SR.SV.Loop
open Set
open scoped ContDiff Matrix Topology
open JP zaE zbm zaR WE
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
lemma zQe {S:TopologicalSpace.Opens JP.Base}
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (n:ℕ) (ℓ:JP.Base→L[ℝ] ℝ)
    (hx:ℓ (cvV 0)=1) (hy:ℓ (cvV 1)=0) :
    ∃ loss:ℕ,∀ B:ℝ,1≤ B→ ∃ D:ℝ,0≤ D∧
      ∀ (G:JP.Base→ JP.Space) (hG:ContDiff ℝ ∞ G)
        (hGQ:MapsTo (lowJet G) S Q),
      ∀ (s z:ℝ),0 < z→ z≤ s→ s≤ 1→
      WB S s ((2*n+2)+2) B (lowJet G)→
      ∀ U:ℕ→ Family S Euclidean,
        (∀ i,ContDiff ℝ ∞ (fun y:JP.Base × ℝ=>(U i).val y.1 (y.2:Period)))→
        (∀ i,zaD.Represents G (l.zf5 n i) (U i))→
        U 0=(l.geometry G hG (fun _ hp=>hQO (hGQ hp))).initial→
      ∀ p∈ S,
        let g:=l.geometry G hG (fun _ hp=>hQO (hGQ hp))
        let t:Period:=((ℓ p/z:ℝ):Period)
        ‖zdO (zbp (fun q=>zaE.toEuclidean (G q))
            U ℓ (n+1) z) z p-
          ![g.longitudinal.val p t,g.Y p,g.C p,
            (g.longitudinal.slow (cvV 1)).val p t,g.V.angle.val p t]‖ ≤ D*z/s^loss := by
  have _hcut : OAI.SR.SV.Loop.R3Prop_FiveProf := @Fact.out OAI.SR.SV.Loop.R3Prop_FiveProf _
  exact _hcut l hQ hQO n ℓ hx hy
end OAI.SR.SV.Loop
end

section
namespace OAI.SR.SV
open Set Filter
open scoped ContDiff Topology Matrix
open SM RM VF NF za2 zax zai zbh
variable {ι:Type} [Finite ι]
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
        Real.sqrt (zaf F dy dy x ⬝ᵥ zaf F dy dy x)*c i x)^2 + k i x*(b i x)^2) :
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
             0 < zaf G (1,s) (1,s) p ⬝ᵥ w)) := by
  have _hcut : OAI.SR.SV.R3Prop_CurveLoop := @Fact.out OAI.SR.SV.R3Prop_CurveLoop _
  exact _hcut hF ha hT hU hTU hn hI hN hHess haT hboundary hK hKT hP hlocal hE hET haE slopeBound hSlope hb hc hk hbc B hB hkb hold
end OAI.SR.SV
end

section
namespace OAI.SR.FS.SmoothingAtlas
open Set Filter Manifold
open scoped ContDiff Topology
open JP zbh RM SM NF VF za2
variable {M κ:Type} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M] [CompactSpace M] [T2Space M] [Fintype κ] (A B:SmoothingAtlas M)
lemma zXQ {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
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
        (zcu (zaq H dx dx) (zaq H dx dy) (zaq H dy dy) q)) :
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
          (p ∉ D→ N.vector p=A.zef W n.vector p) := by
  have _hcut : OAI.SR.FS.SmoothingAtlas.R3Prop_GeomNorm := @Fact.out OAI.SR.FS.SmoothingAtlas.R3Prop_GeomNorm _
  exact _hcut A B hF n houter curves hold i e he hi hD hDr hDs hDe hDw E hE hEf v hv hvector hboundary hpositive hcross
end OAI.SR.FS.SmoothingAtlas
end

section
namespace OAI.SR.FS.zcb
open Set Filter Manifold
open scoped ContDiff Topology
open zbh SM RM zai VF
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M] [CompactSpace M] [T2Space M] {B:SmoothingAtlas M} (c:zcb B)
lemma ZS2 {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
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
      phi=ᶠ[𝓝 p] (fun q=>(c.phase (chart (c.index:M) q)) 0)) :
    ∃ (A:SmoothingAtlas M) (i:A.centers)
      (e:OpenPartialHomeomorph JP.Base JP.Base),
      (i:M)=(c.index:M)∧(∀ x,e x=c.phase x)∧(∀ x,e.symm x=c.phase.symm x)∧
      Nonempty (zjg A i e F amp phi (zcf (c.index:M) r)) := by
  have _hcut : OAI.SR.FS.zcb.R3Prop_SuppPatch := @Fact.out OAI.SR.FS.zcb.R3Prop_SuppPatch _
  exact _hcut c hF n hr hrr₀ hrR hpos hreg hfront hcover hlocalPhase hphase hconvex hboundary hamp hamp0 hamppos hphi
end OAI.SR.FS.zcb
end

section
namespace OAI.SR.FS.SmoothingAtlas
open Set Filter Manifold
open scoped ContDiff Topology
open JP zbh RM SM VF
variable {M ι:Type} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M] [CompactSpace M] [Fintype ι] (A B:SmoothingAtlas M)
lemma Zyj {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    (n:zct F)
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    (curves:ι→ zcb B)
    {D:Set M} (hDr:interior (closure D)=D)
    {E:Set M} (hE:E.Finite)
    (hold: ∀ j k,j≠ k→ ∀ p∈ E,p∈ (curves j).carrier→ p∈ (curves k).carrier→
      (0 < (curves j).second F p ⬝ᵥ sC (n.vector p)∧
       0 < (curves k).second F p ⬝ᵥ sC (n.vector p))∧
      0 < (curves j).crossing (curves k) F p∧0 < (curves k).crossing (curves j) F p) :
    ∃ ρ:ℝ,0 < ρ∧ ∀ G V W:M→ Space,
      ContMDiff pM sM ∞ G→ ContMDiff pM sM ∞ V→
      ∀ h:SmoothMetric M,IsSmoothIsometricImmersion M h W→
      ∀ b a:ℝ,0≤ b→ 0≤ a→ b+a < ρ→
      A.WB 1 2 b (G-F)→ A.WB 1 2 a (W-V)→
      (∀ p ∉ closure D,V=ᶠ[𝓝 p] G)→ ∀ N:zct W,
      (∀ p∈ E,p ∉ D→ N.vector p=A.zef W n.vector p)→
      ∀ j k,j≠ k→ ∀ p∈ E,p ∉ D→ p∈ (curves j).carrier→ p∈ (curves k).carrier→
      (0 < (curves j).second W p ⬝ᵥ sC (N.vector p)∧
       0 < (curves k).second W p ⬝ᵥ sC (N.vector p))∧
      0 < (curves j).crossing (curves k) W p∧0 < (curves k).crossing (curves j) W p := by
  have _hcut : OAI.SR.FS.SmoothingAtlas.R3Prop_FinExtCross := @Fact.out OAI.SR.FS.SmoothingAtlas.R3Prop_FinExtCross _
  exact _hcut A B hF n houter curves hDr hE hold
end OAI.SR.FS.SmoothingAtlas
end

section
namespace OAI.SR.FS.zaI
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
open JP JP.Perturbation WE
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
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M] [CompactSpace M] {g:SmoothMetric M} {F:M→ Space}
lemma ZKi (data:zaI g F)
    (B:SmoothingAtlas M) {n:B.centers→ ℕ}
    (Pol: ∀ i:B.centers,Fin 3→ Fin (n i)→ Expression)
    (hPol: ∀ i k l,(Pol i k l).zam univ)
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (R N:ℕ) (σmax:ℝ) (hσmax:0 < σmax) :
    ∃ (b u η L C:ℝ) (P:ℕ→ ℝ),0≤ b∧b < 1/16∧b < σmax∧0 < u∧
      0 < η∧η≤ 1∧0≤ L∧0≤ C∧(∀ m,0≤ P m)∧
    ∀ z:ℝ,0 < z→ z < η→ ∃ G:M→ Space,
      ContMDiff pM sM ∞ G∧
      B.WB 1 3 (L*z^u) (G-F)∧
      (∀ m,B.za1 2 m (z^b) (P m) G)∧
      B.TW 1 R (C*z^N) (B.zcK Pol z G-g.inner) := by
  have _hcut : OAI.SR.FS.zaI.R3Prop_PolyMean := @Fact.out OAI.SR.FS.zaI.R3Prop_PolyMean _
  exact _hcut data B Pol hPol hF hmetric R N σmax hσmax
end OAI.SR.FS.zaI
end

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
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M] [CompactSpace M] (A:SmoothingAtlas M)
lemma ZvP [T2Space M] (B₀:SmoothingAtlas M) (g:SmoothMetric M)
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    (R c b V₀:ℝ) (hc:0 < c) (hb:0 < b) (hV₀:0≤ V₀)
    (property:ℝ→ (M→ Space)→ Prop)
    (hfamily:A.ztn g R c b V₀ property)
    (ζ:ℝ) (hζ:0 < ζ) :
    ∃ z:ℝ,0 < z∧z < ζ∧z≤ 1∧ ∃ F G:M→ Space,
      ContMDiff pM sM ∞ F∧property z F∧
      IsSmoothIsometricImmersion M g G∧Nonempty (zaI g G)∧
      B₀.WB 1 2 (z^8) (G-F) := by
  have _hcut : OAI.SR.FS.SmoothingAtlas.R3Prop_ExactMetric := @Fact.out OAI.SR.FS.SmoothingAtlas.R3Prop_ExactMetric _
  exact _hcut A B₀ g houter R c b V₀ hc hb hV₀ property hfamily ζ hζ
end OAI.SR.FS.SmoothingAtlas
end


namespace OAI
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM Set Bundle Manifold
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
public def zbd (p:M):Base:=za9 (extChartAt pM p p)
lemma zpX [IsManifold pM ∞ M] {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (p:M):
    ContDiffOn ℝ ∞ (zaG F p) (zeA p):=by
  apply ContMDiffOn.contDiffOn
  have hChart:=contMDiffOn_extChartAt_symm (I:=pM) (n:=(∞ :ℕ∞ω)) p
  have h1:=hF.comp_contMDiffOn hChart
  have h2:=sC.contDiff.contMDiff.comp_contMDiffOn h1
  exact h2.comp za9.symm.contDiff.contMDiff.contMDiffOn
    (fun x hx=>hx)
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zai
open SR.SM SR.RM
open Set Polynomial
lemma zu4 {n:ℕ} (B:Fin 3→ RVec n) (v:Base) (w:ℝ):
    zaF B (w • v)=w ^ 2 • zaF B v:=by
  ext i
  simp only [zaF,Prod.smul_fst,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring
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
namespace SR
namespace zai
open SR.SM SR.RM SR.zae Set
lemma ztH {n:ℕ}:
    Continuous (fun z:(Fin 3→ RVec n) × Base=>zaF z.1 z.2):=by
  unfold zaF
  fun_prop
lemma zz0 {X:Type} [TopologicalSpace X] {n:ℕ}
    {B:X→ Fin 3→ RVec n} {ξ:X→ Base} (hB:Continuous B) (hξ:Continuous ξ):
    IsOpen {p:X | Good (B p) (ξ p)}:=by
  change IsOpen ({p:X | ξ p≠ 0} ∩
    {p:X | zaF (B p) (-(ξ p).2,(ξ p).1)≠ 0})
  apply (isOpen_ne_fun hξ continuous_const).inter
  apply isOpen_ne_fun _ continuous_const
  exact ztH.comp (hB.prodMk ((hξ.snd.neg).prodMk hξ.fst))
end zai
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
open SR.SM SR.zai Set
lemma ZQt {n:ℕ} {F:RField n} (hF:ContDiff ℝ ∞ F)
    (v p:Base):zaa v (zaa v F) p=
      (v.1^2) • zaa dx (zaa dx F) p +
      (2*v.1*v.2) • zaa dx (zaa dy F) p +
      (v.2^2) • zaa dy (zaa dy F) p:=by
  have hd:DifferentiableAt ℝ (fderiv ℝ F) p:=
    ((hF.fderiv_right (m:= ∞) (by simp)).differentiable (by simp)).differentiableAt
  have hsym:=zqK hF p dy dx
  simp only [zu0 hd] at hsym ⊢
  conv_lhs=>arg 2; rw [zpI v]
  conv_lhs=>arg 1; arg 2; rw [zpI v]
  simp only [map_add,map_smul,add_apply,smul_apply,
    hsym]
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring
lemma zsP {F:RField 4} (hF:ContDiff ℝ ∞ F) (v p:Base):
    zaf F v v p=zaF (zak F p) v:=by
  unfold zaf
  rw [ZQt hF]
  have hlin:=zmh (zaa dx F p) (zaa dy F p)
  rw [hlin.map_add,hlin.map_add,hlin.map_smul,hlin.map_smul,hlin.map_smul]
  simp [zaF,zak,zaf]
end RM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
open SR.SM
lemma zmP (A:Base→L[ℝ] RVec 4)
    (hD:NF.gramDet (A dx) (A dy)≠ 0):Function.Injective A:=by
  have hz: ∀ v:Base,A v=0→ v=0:=by
    intro v hv
    have hb:A v=v.1 • A dx + v.2 • A dy:=by
      calc A v=A (v.1 • dx + v.2 • dy):=congrArg A (zpI v)
           _=_:=by simp
    have hx:=congrArg (fun W=>A dx ⬝ᵥ W) hv
    have hy:=congrArg (fun W=>A dy ⬝ᵥ W) hv
    rw [hb] at hx hy
    simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,dotProduct_zero,
      dotProduct_comm (A dy) (A dx)] at hx hy
    have hvx:v.1=0:=by
      apply (mul_eq_zero.mp (show NF.gramDet (A dx) (A dy) * v.1=0 by
        unfold NF.gramDet
        linear_combination (A dy ⬝ᵥ A dy) * hx - (A dx ⬝ᵥ A dy) * hy)).resolve_left hD
    have hvy:v.2=0:=by
      apply (mul_eq_zero.mp (show NF.gramDet (A dx) (A dy) * v.2=0 by
        unfold NF.gramDet
        linear_combination (A dx ⬝ᵥ A dx) * hy - (A dx ⬝ᵥ A dy) * hx)).resolve_left hD
    exact Prod.ext hvx hvy
  intro p q hpq
  exact sub_eq_zero.mp (hz (p-q) (by simpa using sub_eq_zero.mpr hpq))
end RM
end SR
namespace SR
namespace RM
open SR.SM SR.zai Set Filter
lemma zua {X:Type} [TopologicalSpace X] {n:ℕ}
    {B:X→ Fin 3→ RVec n} {ξ:X→ Base} {p:X}
    (hB:ContinuousAt B p) (hξ:ContinuousAt ξ p) (hg:Good (B p) (ξ p)):
    ∀ᶠ q in 𝓝 p,Good (B q) (ξ q):=by
  have ho:IsOpen {z:(Fin 3→ RVec n) × Base | Good z.1 z.2}:=
    zz0 continuous_fst continuous_snd
  exact (hB.prodMk hξ).preimage_mem_nhds (ho.mem_nhds hg)
end RM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
open SR.SM SR.zai Set Filter
lemma zg8 {F G:RField 4} {p:Base}
    (h:F=ᶠ[𝓝 p] G):zak F=ᶠ[𝓝 p] zak G:=by
  filter_upwards [zjC h dx dx,zjC h dx dy,
    zjC h dy dy] with q hxx hxy hyy
  ext i
  fin_cases i <;> simp [zak,hxx,hxy,hyy]
end RM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open Set zai SM RM
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [CompactSpace M]
public def ziE (p:M):M→ Base:=za9 ∘ chartAt Plane p
omit [IsManifold pM ∞ M] [T2Space M] [CompactSpace M] in
lemma zIF (p:M):ziE p p=zbd p:=by
  simp [ziE,zbd,pM]
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
open SM zai
public def zc6 (A:Base→L[ℝ] Base) (ξ:Base):Base:=
  (ξ.1*(A dx).1+ξ.2*(A dx).2,ξ.1*(A dy).1+ξ.2*(A dy).2)
lemma ZPC (A:Base→L[ℝ] Base) (ξ:Base):
    A (-(zc6 A ξ).2,(zc6 A ξ).1)=zbJ A • (-ξ.2,ξ.1):=by
  rw [zEP]
  ext <;> simp [zc6,zbJ,Prod.smul_mk] <;> ring
lemma zNn {F:RField 4} {φ:Base→ Base}
    (hF:ContDiff ℝ ∞ F) (hφ:ContDiff ℝ ∞ φ) (ξ p:Base)
    (hD:NF.gramDet (zaa dx F (φ p)) (zaa dy F (φ p))≠ 0)
    (hdet:zbJ (fderiv ℝ φ p)≠ 0):
    zaF (zak (F ∘ φ) p)
      (-(zc6 (fderiv ℝ φ p) ξ).2,(zc6 (fderiv ℝ φ p) ξ).1)=
      (zbJ (fderiv ℝ φ p))^2 •
        zaF (zak F (φ p)) (-ξ.2,ξ.1):=by
  rw [← zsP (hF.comp hφ),zsO hF hφ _ _ _ hD hdet,
    ZPC,zsP hF,zu4]
lemma ZFK {F:RField 4} {φ:Base→ Base}
    (hF:ContDiff ℝ ∞ F) (hφ:ContDiff ℝ ∞ φ) (ξ p:Base)
    (hD:NF.gramDet (zaa dx F (φ p)) (zaa dy F (φ p))≠ 0)
    (hdet:zbJ (fderiv ℝ φ p)≠ 0):
    ‖zaF (zak (F ∘ φ) p)
      (-(zc6 (fderiv ℝ φ p) ξ).2,(zc6 (fderiv ℝ φ p) ξ).1)‖ =
      (zbJ (fderiv ℝ φ p))^2 *
        ‖zaF (zak F (φ p)) (-ξ.2,ξ.1)‖ :=by
  rw [zNn hF hφ ξ p hD hdet,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)]
lemma ZFQ {F:RField 4} (hF:ContDiff ℝ ∞ F) (v w p:Base):
    ‖zaf F v w p‖ ≤ 4*‖zak F p‖*‖v‖*‖w‖ :=by
  have h11: |v.1*w.1| ≤ ‖v‖*‖w‖ :=by
    rw [abs_mul]
    exact mul_le_mul (by simpa using norm_fst_le v) (by simpa using norm_fst_le w)
      (abs_nonneg _) (norm_nonneg _)
  have h22: |v.2*w.2| ≤ ‖v‖*‖w‖ :=by
    rw [abs_mul]
    exact mul_le_mul (by simpa using norm_snd_le v) (by simpa using norm_snd_le w)
      (abs_nonneg _) (norm_nonneg _)
  have h12: |v.1*w.2+v.2*w.1| ≤ 2*‖v‖*‖w‖ :=by
    have ha: |v.1*w.2| ≤ ‖v‖*‖w‖ :=by
      rw [abs_mul]
      exact mul_le_mul (by simpa using norm_fst_le v) (by simpa using norm_snd_le w)
        (abs_nonneg _) (norm_nonneg _)
    have hb: |v.2*w.1| ≤ ‖v‖*‖w‖ :=by
      rw [abs_mul]
      exact mul_le_mul (by simpa using norm_snd_le v) (by simpa using norm_fst_le w)
        (abs_nonneg _) (norm_nonneg _)
    linarith [abs_add_le (v.1*w.2) (v.2*w.1)]
  rw [zoi hF]
  calc
    _≤ (‖(v.1*w.1) • zak F p 0‖+
        ‖(v.1*w.2+v.2*w.1) • zak F p 1‖)+
        ‖(v.2*w.2) • zak F p 2‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _≤ (‖v‖*‖w‖*‖zak F p‖+
        (2*‖v‖*‖w‖)*‖zak F p‖)+‖v‖*‖w‖*‖zak F p‖ :=by
      simp only [norm_smul,Real.norm_eq_abs]
      gcongr
      · exact norm_le_pi_norm _ 0
      · exact norm_le_pi_norm _ 1
      · exact norm_le_pi_norm _ 2
    _=_:=by ring
lemma zMz {F:RField 4} {φ:Base→ Base}
    (hF:ContDiff ℝ ∞ F) (hφ:ContDiff ℝ ∞ φ) (p:Base)
    (hD:NF.gramDet (zaa dx F (φ p)) (zaa dy F (φ p))≠ 0)
    (hdet:zbJ (fderiv ℝ φ p)≠ 0):
    ‖zak (F ∘ φ) p‖ ≤
      4*‖zak F (φ p)‖*‖fderiv ℝ φ p‖^2:=by
  have hbound (v:Base) (hv:‖v‖ =1):‖fderiv ℝ φ p v‖ ≤ ‖fderiv ℝ φ p‖ :=by
    simpa only [hv,mul_one] using (fderiv ℝ φ p).le_opNorm v
  have hx:‖dx‖ =1:=by simp [dx,Prod.norm_def]
  have hy:‖dy‖ =1:=by simp [dy,Prod.norm_def]
  have hb (v w:Base) (hv:‖v‖ =1) (hw:‖w‖ =1):
      ‖zaf (F ∘ φ) v w p‖ ≤ 4*‖zak F (φ p)‖*‖fderiv ℝ φ p‖^2:=by
    rw [zsO hF hφ _ _ _ hD hdet]
    calc
      _≤ 4*‖zak F (φ p)‖*‖fderiv ℝ φ p v‖*‖fderiv ℝ φ p w‖ :=
        ZFQ hF _ _ _
      _≤ 4*‖zak F (φ p)‖*‖fderiv ℝ φ p‖*‖fderiv ℝ φ p‖ :=by
        gcongr
        · exact hbound v hv
        · exact hbound w hw
      _=_:=by ring
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  fin_cases i
  · exact hb dx dx hx hx
  · exact hb dx dy hx hy
  · exact hb dy dy hy hy
end RM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
open SM zai Set Filter
lemma Zrc:Continuous zbJ:=by
  unfold zbJ
  fun_prop
lemma Zot {φ ψ:Base→ Base} {U V K:Set Base}
    (hU:IsOpen U) (hV:IsOpen V) (hφ:ContDiffOn ℝ ∞ φ U)
    (hψ:ContDiffOn ℝ ∞ ψ V) (hmap:MapsTo φ U V)
    (hinv:EqOn (ψ ∘ φ) id U) (hK:IsCompact K) (hKU:K ⊆ U):
    ∃ d C:ℝ,0 < d∧0 < C∧
      ∀ p∈ K,d≤ |zbJ (fderiv ℝ φ p)| ∧‖fderiv ℝ φ p‖ ≤ C:=by
  have hD:ContinuousOn (fderiv ℝ φ) K:=
    (hφ.continuousOn_fderiv_of_isOpen hU (by simp)).mono hKU
  have hd:ContinuousOn (fun p=> |zbJ (fderiv ℝ φ p)|) K:=
    (Zrc.comp_continuousOn hD).abs
  obtain ⟨C,hC⟩:=hK.exists_bound_of_continuousOn hD
  by_cases hn:K.Nonempty
  · obtain ⟨p,hp,hm⟩:=hK.exists_isMinOn hn hd
    refine ⟨|zbJ (fderiv ℝ φ p)|,|C|+1,abs_pos.mpr ?_,by positivity,?_⟩
    · exact zkz hU hV hφ hψ hmap hinv (hKU hp)
    · intro q hq
      exact ⟨hm hq,(hC q hq).trans (by linarith [le_abs_self C])⟩
  · exact ⟨1,1,zero_lt_one,zero_lt_one,fun p hp=>False.elim (hn ⟨p,hp⟩)⟩
end RM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM zai Set Filter
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
lemma zzd (p q:M):ccV p q=ziE p q:=rfl
variable [IsManifold pM ∞ M]
public def zbL (q p:M):OpenPartialHomeomorph SM.Base SM.Base:=
  (ccV p).symm.trans (ccV q)
lemma zi0 (q p:M):
    ContDiffOn ℝ ∞ (zbL q p) (zbL q p).source:=by
  apply ContMDiffOn.contDiffOn
  exact (zoO q).comp
    ((zJJ p).mono (fun x hx=>hx.1)) (fun x hx=>hx.2)
omit [IsManifold pM ∞ M] in
lemma Zr5 (q p:M):
    (zbL q p).symm=zbL p q:=by
  simp [zbL,OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm]
lemma zJZ (q p:M):
    ContDiffOn ℝ ∞ (zbL q p).symm (zbL q p).target:=by
  have h:=zi0 p q
  rw [← Zr5 q p] at h
  exact h
lemma zDv (q p:M) {K:Set SM.Base}
    (hK:IsCompact K) (hKs:K ⊆ (zbL q p).source):
    ∃ d C:ℝ,0 < d∧0 < C∧
      ∀ x∈ K,d≤ |zbJ (fderiv ℝ (zbL q p) x)| ∧
        ‖fderiv ℝ (zbL q p) x‖ ≤ C:=by
  let e:=zbL q p
  exact Zot e.open_source e.open_target
    (zi0 q p) (zJZ q p)
    e.mapsTo (fun x hx=>e.left_inv hx) hK hKs
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
open SR.SM SR.zae SR.WE
open Set Filter
lemma zNW {ι:Type} {φ:ι→ Base→ ℝ}
    (hφ: ∀ i,ContDiff ℝ ∞ (φ i)):
    ∀ l:zb4 ι,ContDiff ℝ ∞ (zgv φ l):=by
  intro l
  rcases l with i | ⟨i,j,b⟩
  · exact contDiff_const.mul (hφ i)
  · cases b
    · exact (hφ i).add (hφ j)
    · exact (hφ i).sub (hφ j)
end RM
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace WE
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma zyi (U:Set A) (s:ℝ) (m:ℕ) (c:E):
    WB U s m ‖c‖ (fun _=>c):=by
  intro j _ x _
  by_cases hj:j=0
  · subst j
    simp only [pow_zero,one_mul,norm_iteratedFDerivWithin_zero]
    exact le_rfl
  · rw [iteratedFDerivWithin_const_of_ne hj]
    simp [norm_nonneg c]
end WE
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zai
open SM RM
lemma zr7 {n:ℕ} (B:Fin 3→ RVec n) (ξ:Base)
    (h:0 < ‖zaF B (-ξ.2,ξ.1)‖):Good B ξ:=by
  refine ⟨?_,norm_pos_iff.mp h⟩
  intro hξ
  simp [hξ,zaF] at h
end zai
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
open SM zai
lemma ZFL (A:Base→L[ℝ] Base) (ξ:Base):
    ‖zc6 A ξ‖ ≤ 2*‖A‖*‖ξ‖ :=by
  have hd:‖dx‖ =1:=by simp [dx,Prod.norm_def]
  have he:‖dy‖ =1:=by simp [dy,Prod.norm_def]
  have bound (v:Base) (hv:‖v‖ =1): |ξ.1*(A v).1+ξ.2*(A v).2| ≤ 2*‖A‖*‖ξ‖ :=by
    have hA:‖A v‖ ≤ ‖A‖ :=by simpa only [hv,mul_one] using A.le_opNorm v
    have h1: |ξ.1*(A v).1| ≤ ‖ξ‖*‖A‖ :=by
      rw [abs_mul]
      exact mul_le_mul (by simpa using norm_fst_le ξ)
        ((show |(A v).1| ≤ ‖A v‖ by simpa using norm_fst_le (A v)).trans hA) (abs_nonneg _) (norm_nonneg _)
    have h2: |ξ.2*(A v).2| ≤ ‖ξ‖*‖A‖ :=by
      rw [abs_mul]
      exact mul_le_mul (by simpa using norm_snd_le ξ)
        ((show |(A v).2| ≤ ‖A v‖ by simpa using norm_snd_le (A v)).trans hA) (abs_nonneg _) (norm_nonneg _)
    linarith [abs_add_le (ξ.1*(A v).1) (ξ.2*(A v).2)]
  change max ‖ξ.1*(A dx).1+ξ.2*(A dx).2‖ ‖ξ.1*(A dy).1+ξ.2*(A dy).2‖ ≤ _
  simpa only [Real.norm_eq_abs,max_le_iff] using And.intro (bound dx hd) (bound dy he)
lemma ZMZ {F:RField 4} {φ:Base→ Base}
    (hF:ContDiff ℝ ∞ F) (hφ:ContDiff ℝ ∞ φ) (ξ p:Base)
    {d C ε:ℝ} (hd:0 < d) (hC:0 < C) (hε:0 < ε)
    (hD:NF.gramDet (zaa dx F (φ p)) (zaa dy F (φ p))≠ 0)
    (hdet:d≤ |zbJ (fderiv ℝ φ p)|) (hA:‖fderiv ℝ φ p‖ ≤ C)
    (hB:zak F (φ p)≠ 0)
    (hmargin:ε*‖zak F (φ p)‖ ≤
      ‖zaF (zak F (φ p)) (-ξ.2,ξ.1)‖):
    ‖zc6 (fderiv ℝ φ p) ξ‖ ≤ 2*C*‖ξ‖ ∧
    d^2*ε/(4*C ^ 2)*‖zak (F ∘ φ) p‖ ≤
      ‖zaF (zak (F ∘ φ) p)
        (-(zc6 (fderiv ℝ φ p) ξ).2,(zc6 (fderiv ℝ φ p) ξ).1)‖ ∧
    Good (zak (F ∘ φ) p) (zc6 (fderiv ℝ φ p) ξ)∧
    zak (F ∘ φ) p≠ 0:=by
  have hdet0:zbJ (fderiv ℝ φ p)≠ 0:=abs_pos.mp (hd.trans_le hdet)
  have hsq:d^2≤ (zbJ (fderiv ℝ φ p))^2:=by
    simpa only [sq_abs] using pow_le_pow_left₀ hd.le hdet 2
  have hbc:‖zak (F ∘ φ) p‖ ≤ 4*‖zak F (φ p)‖*C ^ 2:=by
    apply (zMz hF hφ p hD hdet0).trans
    gcongr
  have hlength:=ZFK hF hφ ξ p hD hdet0
  have hbound:d^2*ε/(4*C ^ 2)*‖zak (F ∘ φ) p‖ ≤
      ‖zaF (zak (F ∘ φ) p)
        (-(zc6 (fderiv ℝ φ p) ξ).2,(zc6 (fderiv ℝ φ p) ξ).1)‖ :=by
    rw [hlength]
    calc
      _≤ d^2*ε/(4*C ^ 2)*(4*‖zak F (φ p)‖*C ^ 2):=by gcongr
      _=d^2*(ε*‖zak F (φ p)‖):=by field_simp
      _≤ d^2*‖zaF (zak F (φ p)) (-ξ.2,ξ.1)‖ :=by gcongr
      _≤ _:=mul_le_mul_of_nonneg_right hsq (norm_nonneg _)
  have hpos:0 < ‖zaF (zak (F ∘ φ) p)
        (-(zc6 (fderiv ℝ φ p) ξ).2,(zc6 (fderiv ℝ φ p) ξ).1)‖ :=by
    rw [hlength]
    exact mul_pos (sq_pos_of_ne_zero hdet0) ((mul_pos hε (norm_pos_iff.mpr hB)).trans_le hmargin)
  refine ⟨(ZFL _ _).trans ?_,hbound,zr7 _ _ hpos,?_⟩
  · gcongr
  · intro hz
    simp only [hz,zaF,Pi.zero_apply,smul_zero,add_zero,norm_zero] at hpos
    exact lt_irrefl 0 hpos
end RM
end SR
namespace SR
namespace RM
open SM zai Set Filter
lemma ZM0 {F:RField 4} {φ:Base→ Base}
    {U V:Set Base} (hU:IsOpen U) (hV:IsOpen V)
    (hF:ContDiffOn ℝ ∞ F V) (hφ:ContDiffOn ℝ ∞ φ U)
    {p:Base} (hp:p∈ U) (hφp:φ p∈ V) (ξ:Base)
    {d C ε:ℝ} (hd:0 < d) (hC:0 < C) (hε:0 < ε)
    (hD:NF.gramDet (zaa dx F (φ p)) (zaa dy F (φ p))≠ 0)
    (hdet:d≤ |zbJ (fderiv ℝ φ p)|) (hA:‖fderiv ℝ φ p‖ ≤ C)
    (hB:zak F (φ p)≠ 0)
    (hmargin:ε*‖zak F (φ p)‖ ≤
      ‖zaF (zak F (φ p)) (-ξ.2,ξ.1)‖):
    ‖zc6 (fderiv ℝ φ p) ξ‖ ≤ 2*C*‖ξ‖ ∧
    d^2*ε/(4*C ^ 2)*‖zak (F ∘ φ) p‖ ≤
      ‖zaF (zak (F ∘ φ) p)
        (-(zc6 (fderiv ℝ φ p) ξ).2,(zc6 (fderiv ℝ φ p) ξ).1)‖ ∧
    Good (zak (F ∘ φ) p) (zc6 (fderiv ℝ φ p) ξ)∧
    zak (F ∘ φ) p≠ 0:=by
  obtain ⟨G,hG,_,_,heG⟩:=znl hV hF.contMDiffOn hφp
  obtain ⟨Φ,hΦ,_,_,heΦ⟩:=znl hU hφ.contMDiffOn hp
  have ep:=heΦ.eq_of_nhds
  have eD:=heΦ.fderiv_eq (𝕜:=ℝ)
  have hc:ContinuousAt φ p:=(hφ p hp).contDiffAt (hU.mem_nhds hp) |>.continuousAt
  have hecomp:G ∘ Φ=ᶠ[𝓝 p] F ∘ φ:=by
    filter_upwards [heΦ,heG.comp_tendsto hc] with q hqΦ hqG
    simpa only [Function.comp_apply,hqΦ] using hqG
  have hDG:NF.gramDet (zaa dx G (Φ p)) (zaa dy G (Φ p))≠ 0:=by
    rw [ep,(zfI heG dx).eq_of_nhds,
      (zfI heG dy).eq_of_nhds]
    exact hD
  have hTG:=(zg8 heG).eq_of_nhds
  have hTF:=(zg8 hecomp).eq_of_nhds
  have h:=ZMZ hG.contDiff hΦ.contDiff ξ p hd hC hε hDG
    (by simpa only [eD] using hdet) (by simpa only [eD] using hA)
    (by simpa only [ep,hTG] using hB) (by simpa only [ep,hTG] using hmargin)
  simpa only [eD,hTF] using h
end RM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM zai Set Filter
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
omit [IsManifold pM ∞ M] in
lemma ZrI (F:M→ Space) (q p:M)
    {x:SM.Base} (hx:x∈ (zbL q p).source):
    zaG F q (zbL q p x)=zaG F p x:=by
  change sC (F (zdn q (zbL q p x)))=
    sC (F (zdn p x))
  rw [← zoP,← zoP]
  change sC (F ((ccV q).symm
    (ccV q ((ccV p).symm x))))=_
  have hqx:(ccV p).symm x∈ (ccV q).source:=hx.2
  rw [(ccV q).left_inv hqx]
omit [IsManifold pM ∞ M] in
lemma zJQ (F:M→ Space) (q p:M)
    {x:SM.Base} (hx:x∈ (zbL q p).source):
    zaG F q ∘ zbL q p=ᶠ[𝓝 x] zaG F p:=by
  filter_upwards [(zbL q p).open_source.mem_nhds hx] with y hy
  exact ZrI F q p hy
lemma zHV {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (q p:M)
    {x:SM.Base} (hx:x∈ (zbL q p).source) (ξ:SM.Base)
    {d L ε:ℝ} (hd:0 < d) (hL:0 < L) (hε:0 < ε)
    (hD:NF.gramDet (zaa dx (zaG F q) (zbL q p x))
      (zaa dy (zaG F q) (zbL q p x))≠ 0)
    (hdet:d≤ |zbJ (fderiv ℝ (zbL q p) x)|)
    (hA:‖fderiv ℝ (zbL q p) x‖ ≤ L)
    (hB:zak (zaG F q) (zbL q p x)≠ 0)
    (hmargin:ε*‖zak (zaG F q) (zbL q p x)‖ ≤
      ‖zaF (zak (zaG F q) (zbL q p x)) (-ξ.2,ξ.1)‖):
    ‖zc6 (fderiv ℝ (zbL q p) x) ξ‖ ≤ 2*L*‖ξ‖ ∧
    d^2*ε/(4*L^2)*‖zak (zaG F p) x‖ ≤
      ‖zaF (zak (zaG F p) x)
        (-(zc6 (fderiv ℝ (zbL q p) x) ξ).2,
          (zc6 (fderiv ℝ (zbL q p) x) ξ).1)‖ ∧
    Good (zak (zaG F p) x)
      (zc6 (fderiv ℝ (zbL q p) x) ξ)∧
    zak (zaG F p) x≠ 0:=by
  have hy:zbL q p x∈ zeA q:=by
    rw [← zjr]
    exact (ccV q).map_source hx.2
  have ht:=ZM0
    (zbL q p).open_source (zhJ q)
    (zpX hF q) (zi0 q p)
    hx hy ξ hd hL hε hD hdet hA hB hmargin
  have he:=(zg8
    (zJQ F q p hx)).eq_of_nhds
  simpa only [he] using ht
end SR
namespace SR
open SM RM zai Set Filter
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
omit [IsManifold pM ∞ M] in
lemma zJI {K:Set M} (hK:IsCompact K) (p:M)
    (hKs:K ⊆ (ccV p).source):
    IsCompact (ccV p '' K):=hK.image_of_continuousOn ((ccV p).continuousOn.mono hKs)
omit [IsManifold pM ∞ M] in
lemma zDo {K:Set M} (q p:M)
    (hKp:K ⊆ (ccV p).source) (hKq:K ⊆ (ccV q).source):
    ccV p '' K ⊆ (zbL q p).source:=by
  rintro x ⟨a,ha,rfl⟩
  constructor
  · exact (ccV p).map_source (hKp ha)
  · change (ccV p).symm (ccV p a)∈ (ccV q).source
    rw [(ccV p).left_inv (hKp ha)]
    exact hKq ha
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM zai Set Filter
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
omit [IsManifold pM ∞ M] in
lemma zwh (q p:M) {a:M}
    (ha:a∈ (ccV p).source):
    zbL q p (ccV p a)=ccV q a:=by
  change ccV q ((ccV p).symm (ccV p a))=_
  rw [(ccV p).left_inv ha]
omit [IsManifold pM ∞ M] in
lemma znM (q p:M) {a:M}
    (hap:a∈ (ccV p).source) (haq:a∈ (ccV q).source):
    ccV p a∈ (zbL q p).source:=by
  constructor
  · exact (ccV p).map_source hap
  · change (ccV p).symm (ccV p a)∈ (ccV q).source
    rwa [(ccV p).left_inv hap]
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
lemma zIP (c p v:Base):
    zaa v (zcn c) p=
      2*((p.1-c.1)*v.1 + (p.2-c.2)*v.2):=by
  have h₁:=(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x:=p) |>.sub_const c.1
  have h₂:=(ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x:=p) |>.sub_const c.2
  have hd:=(h₁.pow 2).add (h₂.pow 2)
  have he:zcn c=
      ((fun x:Base=>((ContinuousLinearMap.fst ℝ ℝ ℝ) x-c.1)^2) +
        fun x:Base=>((ContinuousLinearMap.snd ℝ ℝ ℝ) x-c.2)^2):=rfl
  change (fderiv ℝ (zcn c) p) v=_
  rw [he,hd.fderiv]
  simp only [add_apply,smul_apply,ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd',two_smul,smul_eq_mul]
  ring
end zai
end SR
end
section
open Set Manifold Filter
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open zai
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
variable [IsManifold pM ∞ M]
variable [T2Space M]
omit [IsManifold pM ∞ M] [T2Space M] in
lemma zyO (p:M) (r:ℝ)
    (hregion:zbU p r ⊆ (ccV p).target):
    zdW p r ⊆ (ccV p).source:=by
  rintro x ⟨y,hy,rfl⟩
  exact (ccV p).map_target (hregion hy)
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
variable [CompactSpace M]
lemma zjW (p:M) {ψ:M→ ℝ} (hψ:tsupport ψ ⊆ (chart p).source)
    (f:M→ V):HasCompactSupport (localize p ψ f):=
  ((isClosed_tsupport ψ).isCompact.image_of_continuousOn
    ((chart p).continuousOn.mono hψ)).of_isClosed_subset (isClosed_tsupport _) (zAb p hψ f)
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
lemma za1.zgn {q m:ℕ} {s C:ℝ} {f:Base→ V}
    (h:za1 q m s C f) (hs:0 < s) {j:ℕ} (hj:j≤ q + m) (x:Base):
    ‖iteratedFDeriv ℝ j f x‖ ≤ C / s ^ (j - q):=by
  apply (le_div_iff₀ (pow_pos hs _)).mpr
  simpa only [mul_comm] using h j hj x
lemma za1.pfx {q m:ℕ} {s C:ℝ} {f:Base→ V}
    (h:za1 q m s C f) (hs:0 < s) (hs1:s≤ 1) (hC:0≤ C)
    {j:ℕ} (hj:j≤ q + m):
    WB Set.univ 1 j (C / s ^ (j - q)) f:=by
  intro i hi x _
  simp only [one_pow,one_mul,iteratedFDerivWithin_univ]
  apply (h.zgn hs (hi.trans hj) x).trans
  exact div_le_div_of_nonneg_left hC (pow_pos hs _)
    (pow_le_pow_of_le_one hs.le hs1 (Nat.sub_le_sub_right hi q))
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
lemma zoH {f:Base→ F} (hf:ContDiff ℝ ∞ f)
    (hc:HasCompactSupport f) (m:ℕ):
    ∃ C:ℝ,0≤ C∧WB univ 1 m C f:=by
  classical
  have hb (j:ℕ): ∃ C:ℝ,∀ x,‖iteratedFDeriv ℝ j f x‖ ≤ C:=
    (hc.iteratedFDeriv j).exists_bound_of_continuous (hf.continuous_iteratedFDeriv (by first | simp | exact WithTop.coe_le_coe.mpr le_top))
  choose C hC using hb
  refine ⟨∑ j∈ Finset.range (m + 1),|C j|,Finset.sum_nonneg (fun _ _=>abs_nonneg _),?_⟩
  intro j hj x _
  simp only [one_pow,one_mul,iteratedFDerivWithin_univ]
  exact ((hC j x).trans (le_abs_self _)).trans
    (Finset.single_le_sum (s:=Finset.range (m + 1)) (a:=j)
      (fun k _=>abs_nonneg (C k)) (Finset.mem_range.mpr (by omega)))
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zp7 (q m:ℕ) {f:M→ F}
    (hf:ContMDiff pM 𝓘(ℝ,F) ∞ f):
    ∃ C:ℝ,0≤ C∧A.za1 q m 1 C f:=by
  classical
  choose C hC hb using fun i:A.centers=>zoH
    (zdf (i:M) (A.weight_smooth i) (A.weight_support i) hf)
    (zjW (i:M) (A.weight_support i) f) (q + m)
  refine ⟨∑ i:A.centers,C i,Finset.sum_nonneg (fun i _=>hC i),?_⟩
  intro i j hj x
  have h:=hb i j hj x (mem_univ x)
  simp only [one_pow,one_mul,iteratedFDerivWithin_univ] at h ⊢
  exact h.trans (Finset.single_le_sum (fun i _=>hC i) (Finset.mem_univ i))
end SmoothingAtlas
end FS
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
open WE
lemma zVO {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f g:A→ E}
    (hf:ContDiff ℝ ∞ f) (hg:ContDiff ℝ ∞ g) (w:List A):
    zcw w (fun x=>f x + g x)=
      fun x=>zcw w f x + zcw w g x:=by
  induction w with
  | nil=>rfl
  | cons v w ih=>
    simp only [zcw,ih]
    funext x
    have hfs:=contDiffOn_univ.mp (znH isOpen_univ hf.contDiffOn w)
    have hgs:=contDiffOn_univ.mp (znH isOpen_univ hg.contDiffOn w)
    rw [fderiv_fun_add (hfs.differentiable (by simp) x) (hgs.differentiable (by simp) x),
      add_apply]
lemma ZuE {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f:A→ E}
    (hf:ContDiff ℝ ∞ f) (c:ℝ) (w:List A):
    zcw w (fun x=>c • f x)=fun x=>c • zcw w f x:=by
  induction w with
  | nil=>rfl
  | cons v w ih=>
    simp only [zcw,ih]
    funext x
    have hfs:=contDiffOn_univ.mp (znH isOpen_univ hf.contDiffOn w)
    exact congrArg (fun L:A→L[ℝ] E=>L v)
      (((hfs.differentiable (by simp) x).hasFDerivAt.const_smul c).fderiv)
lemma jet_add {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    (w:List (Fin 2)) (a:Fin 4) (p:Base):
    jet (fun q=>G q + H q) w a p=jet G w a p + jet H w a p:=
  congrFun (zVO (contDiff_pi.mp hG a) (contDiff_pi.mp hH a)
    (w.map cvV)) p
lemma zui {H:Base→ Space} (hH:ContDiff ℝ ∞ H)
    (c:ℝ) (w:List (Fin 2)) (a:Fin 4) (p:Base):
    jet (fun q=>c • H q) w a p=c * jet H w a p:=
  congrFun (ZuE (contDiff_pi.mp hH a) c (w.map cvV)) p
lemma ztb {H:Base→ Space} (hH:ContDiff ℝ ∞ H):
    ContDiff ℝ ∞ (zeE H):=by
  apply contDiff_pi.mpr
  intro i
  cases i with
  | inl i=>exact contDiff_const
  | inr i=>exact zim hH (lowWord i.1) i.2
lemma zwX {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    (t:ℝ) (p:Base):
    lowJet (fun q=>G q + t • H q) p=lowJet G p + t • zeE H p:=by
  funext i
  cases i with
  | inl i=>simp [lowJet,zeE]
  | inr i=>
    change jet (fun q=>G q + t • H q) (lowWord i.1) i.2 p=_
    rw [jet_add (H:=fun q=>t • H q) hG (ContDiff.const_smul t hH),zui hH]
    rfl
lemma zCd {U:Set Base} (hU:IsOpen U)
    {H:Base→ Space} (hH:ContDiff ℝ ∞ H) {s C:ℝ}
    (hs:0 < s) (hs1:s≤ 1) (hC:0≤ C) (m:ℕ)
    (hb:WB U s (m + 2) C H):
    WB U s m (C / s ^ 2) (zeE H):=by
  apply WB.pi hU.uniqueDiffOn hs (div_nonneg hC (sq_nonneg s))
    (fun i=>(contDiff_pi.mp (ztb hH) i).contDiffOn)
  intro i
  cases i with
  | inl i=>
    change WB U s m (C / s ^ 2) (fun _=>(0:ℝ))
    exact (zyi U s m (0:ℝ)).mono_const
      (by simpa only [norm_zero] using div_nonneg hC (sq_nonneg s))
  | inr i=>
    obtain ⟨w,a⟩:=i
    have hlen:(lowWord w).length≤ 2:=by fin_cases w <;> simp [lowWord]
    have hc:=hb.component hU.uniqueDiffOn hs.le hC hH.contDiffOn a
    have hbc:WB U s (m + ((lowWord w).map cvV).length) C
        (fun p=>H p a):=by
      simpa only [List.length_map] using hc.zaH (Nat.add_le_add_left hlen m)
    have hd:=hbc.zcw hU hs hC
      (contDiff_pi.mp hH a).contDiffOn ((lowWord w).map cvV)
      (fun v hv=>by
        obtain ⟨j,_,rfl⟩:=List.mem_map.mp hv
        exact zsq j) m
    apply hd.mono_const
    apply div_le_div_of_nonneg_left hC (pow_pos hs 2)
    exact pow_le_pow_of_le_one hs.le hs1 (by simpa only [List.length_map] using hlen)
end JP
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold Bundle zae WE RM
open JP (Base pI zeF)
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
variable [CompactSpace M]
lemma zkg (i:A.centers) {u: ∀ x:M,CT x}
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (u p))):
    ContDiff ℝ ∞ (A.zaw i u):=
  (A.zq3 i hu).comp pI.symm.contDiff
end SmoothingAtlas
end FS
end SR
end
section
open Set
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Manifold
open JP JP.Perturbation
variable {M V:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zOx (i:A.centers) (f:SM.Base→ V)
    (hf:tsupport f ⊆ (zad (A.zan i):Set SM.Base))
    {x:JP.Base} (hx:x∈ (chart (i:M)).target):
    restore (i:M) (A.outer i) (f ∘ pI) ((chart (i:M)).symm x)=
      f (pI x):=by
  rw [A.zOy i f hf ((chart (i:M)).map_target hx),(chart (i:M)).right_inv hx]
end SmoothingAtlas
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
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP JP.Perturbation zae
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
omit [CompactSpace M] in
lemma ZiE {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (i:A.centers) (F G:M→ V):
    A.zab i (F+G)=A.zab i F + A.zab i G:=by
  funext x
  by_cases hx:pI.symm x∈ (chart (i:M)).target <;>
    simp [zab,zay,localize,hx,smul_add]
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
omit [CompactSpace M] in
lemma zei (i:A.centers) (F:M→ Space):
    A.zaj i F ∘ pI.symm=sC ∘ A.zab i F:=rfl
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace zai
open SM RM
lemma zv7 {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ):
    Continuous (zaz φ):=by
  exact ((hφ.fderiv_right (m:= ∞) (by simp)).clm_apply contDiff_const).continuous.prodMk
    ((hφ.fderiv_right (m:= ∞) (by simp)).clm_apply contDiff_const).continuous
end zai
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace RM
open SM zai
public def zqS (J:zeL):Fin 3→ RVec 4:=
  ![zaQ (J 0) (J 1) (J 2),zaQ (J 0) (J 1) (J 3),
    zaQ (J 0) (J 1) (J 4)]
@[simp] lemma XDJ (F:RField 4) (p:Base):
    zqS (zbY F p)=zak F p:=rfl
lemma zJw {J:zeL}
    (hJ:NF.gramDet (J 0) (J 1)≠ 0):
    ContDiffAt ℝ ∞ zqS J:=by
  have hslot (i:Fin 5):ContDiffAt ℝ ∞ (fun K:zeL=>K i) J:=
    (ContinuousLinearMap.proj i:zeL→L[ℝ] RVec 4).contDiff.contDiffAt
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact zgI (hslot 0) (hslot 1) (hslot 2) hJ
  · exact zgI (hslot 0) (hslot 1) (hslot 3) hJ
  · exact zgI (hslot 0) (hslot 1) (hslot 4) hJ
public def zLv:Set (zeL × Base):=
  {z | NF.gramDet (z.1 0) (z.1 1)≠ 0∧Good (zqS z.1) z.2}
lemma ZCa:IsOpen zLv:=by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hd:Continuous (fun w:zeL × Base=>
      NF.gramDet (w.1 0) (w.1 1)):=by
    unfold NF.gramDet dotProduct
    fun_prop
  have hb:ContinuousAt (fun w:zeL × Base=>zqS w.1) z:=
    (zJw hz.1).continuousAt.comp continuous_fst.continuousAt
  exact (hd.continuousAt.eventually_ne hz.1).and
    (zua hb continuous_snd.continuousAt hz.2)
lemma ZoZ {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (K:TopologicalSpace.Compacts Base)
    (hImm: ∀ p∈ (K:Set Base),Function.Injective (fderiv ℝ F p))
    (hgood: ∀ p∈ (K:Set Base),Good (zak F p) (zaz φ p)):
    ∃ ε:ℝ,0 < ε∧ ∀ G:RField 4,
      (∀ p∈ (K:Set Base),‖zbY G p - zbY F p‖ < ε)→
      ∀ p∈ (K:Set Base),Function.Injective (fderiv ℝ G p)∧
        Good (zak G p) (zaz φ p):=by
  let J:Base→ zeL × Base:=fun p=>(zbY F p,zaz φ p)
  have hJ:Continuous J:=(zrG hF).continuous.prodMk (zv7 hφ)
  have hc:IsCompact (J '' (K:Set Base)):=K.isCompact.image hJ
  have hj:J '' (K:Set Base) ⊆ zLv:=by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨zfX _ (hImm p hp),hgood p hp⟩
  obtain ⟨ε,hε,he⟩:=hc.exists_thickening_subset_open ZCa hj
  refine ⟨ε,hε,?_⟩
  intro G hGF p hp
  have hdist:dist (zbY G p,zaz φ p) (J p) < ε:=by
    dsimp only [J]
    rw [Prod.dist_eq,dist_self,max_eq_left (dist_nonneg)]
    simpa only [dist_eq_norm] using hGF p hp
  have hmem:(zbY G p,zaz φ p)∈ zLv:=
    he (Metric.mem_thickening_iff.mpr ⟨J p,mem_image_of_mem J hp,hdist⟩)
  exact ⟨zmP _ hmem.1,hmem.2⟩
end RM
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
lemma ZoX {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (K:TopologicalSpace.Compacts Base)
    (hImm: ∀ p∈ (K:Set Base),Function.Injective (fderiv ℝ F p))
    (hgood: ∀ p∈ (K:Set Base),Good (zak F p) (zaz φ p)):
    ∃ ε:ℝ,0 < ε∧ ∀ (G:RField 4),ContDiff ℝ ∞ G→
      ∀ C:ℝ,0≤ C→ C < ε→ SR.WE.WB univ 1 2 C (G-F)→
      ∀ p∈ (K:Set Base),Function.Injective (fderiv ℝ G p)∧
        Good (zak G p) (zaz φ p):=by
  obtain ⟨ε,hε,he⟩:=ZoZ hF hφ K hImm hgood
  refine ⟨ε,hε,?_⟩
  intro G hG C hC hCε hb
  apply he G
  intro p _
  have hp:=zMA (hG.sub hF) hC hb p
  change ‖zbY (G-F) p‖ ≤ C at hp
  rw [zGm hG hF] at hp
  exact hp.trans_lt hCε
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
lemma zpx (i:A.centers) (q m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (F:M→ V) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContMDiff pM 𝓘(ℝ,V) ∞ F→
      A.za1 q m s C F→ ∀ j≤ q+m,
      WE.WB univ 1 j (D*C/s^(j-q)) (A.zab i F):=by
  classical
  choose D hD hd using fun j=>A.ziW (V:=V) i j
  let T:= ∑ j∈ Finset.range (q+m+1),D j
  have hT:0≤ T:=Finset.sum_nonneg (fun j _=>hD j)
  refine ⟨T,hT,?_⟩
  intro F s C hs hs1 hC hF hb j hj
  have hp:A.WB 1 j (C/s^(j-q)) F:=fun k=>(hb k).pfx hs hs1 hC hj
  have hh:=hd j F 1 (C/s^(j-q)) zero_lt_one le_rfl (by positivity) hF hp
  apply hh.mono_const
  calc
    D j*(C/s^(j-q))=D j*C/s^(j-q):=by ring
    _≤ T*C/s^(j-q):=div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun k _=>hD k) (Finset.mem_range.mpr (by omega))) hC)
      (pow_nonneg hs.le _)
end SmoothingAtlas
end FS
end SR
end
section
open Set TopologicalSpace
open scoped ContDiff
namespace SR
namespace WE
variable {E V:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma zDU {U:Set E} (hU:IsOpen U)
    {f:E→ V} (hf:ContDiff ℝ ∞ f) {s C:ℝ} {m:ℕ}
    (hs:0 < s) (hC:0≤ C)
    (hb: ∀ j≤ m+1,WB U 1 j (C/s^(j-1)) f)
    (v:E) (hv:‖v‖ ≤ 1):
    WB U s m C (fun x=>fderiv ℝ f x v):=by
  intro j hj x hx
  have hh:=((hb (j+1) (by omega)).directional hU zero_lt_one hf.contDiffOn v)
    j le_rfl x hx
  simp only [one_pow,one_mul,div_one,Nat.add_sub_cancel] at hh
  calc
    _≤ s^j*(‖v‖*(C/s^j)):=mul_le_mul_of_nonneg_left hh (pow_nonneg hs.le _)
    _=‖v‖*C:=by field_simp
    _≤ C:=mul_le_of_le_one_left hC hv
end WE
end SR
namespace SR
namespace JP
open WE
lemma ZCG {U:Set Base} (hU:IsOpen U)
    {G:Base→ Space} (hG:ContDiff ℝ ∞ G) {s C:ℝ} {m:ℕ}
    (hs:0 < s) (hs1:s≤ 1) (hC:0≤ C)
    (hb: ∀ j≤ m+2,WB U 1 j (C/s^(j-2)) G)
    (w:Fin 7) (a:Fin 4):
    WB U s m C (fun p=>jet G (lowWord w) a p):=by
  let f:Base→ ℝ:=fun p=>G p a
  have hf:ContDiff ℝ ∞ f:=contDiff_pi.mp hG a
  have hp (j:ℕ) (hj:j≤ m+2):WB U 1 j (C/s^(j-2)) f:=
    (hb j hj).component hU.uniqueDiffOn zero_le_one
      (div_nonneg hC (pow_nonneg hs.le _)) hG.contDiffOn a
  have hzero:WB U s m C f:=by
    intro j hj x hx
    have hh:=hp j (by omega) j le_rfl x hx
    simp only [one_pow,one_mul] at hh
    calc
      _≤ s^j*(C/s^(j-2)):=mul_le_mul_of_nonneg_left hh (pow_nonneg hs.le _)
      _≤ s^j*(C/s^j):=mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hC (pow_pos hs _)
          (pow_le_pow_of_le_one hs.le hs1 (Nat.sub_le _ _))) (pow_nonneg hs.le _)
      _=C:=by field_simp
  have hunit (v:Fin 2):‖cvV v‖ =1:=by
    simp only [cvV,Pi.norm_single,norm_one]
  have hfirst (v:Fin 2) (j:ℕ) (hj:j≤ m+1):
      WB U 1 j (C/s^(j-1)) (fun x=>fderiv ℝ f x (cvV v)):=by
    have hh:=(hp (j+1) (by omega)).directional hU zero_lt_one hf.contDiffOn (cvV v)
    have he:j+1-2=j-1:=by omega
    simpa only [hunit,one_mul,div_one,he] using hh
  have hone (v:Fin 2):
      WB U s m C (fun x=>fderiv ℝ f x (cvV v)):=by
    apply zDU hU hf hs hC _ (cvV v) (hunit v).le
    intro j hj
    apply (hp j (by omega)).mono_const
    exact div_le_div_of_nonneg_left hC (pow_pos hs _)
      (pow_le_pow_of_le_one hs.le hs1 (by omega))
  have htwo (v v':Fin 2):WB U s m C
      (fun x=>fderiv ℝ (fun y=>fderiv ℝ f y (cvV v')) x (cvV v)):=
    zDU hU
      ((hf.fderiv_right (m:= ∞) (by simp)).clm_apply contDiff_const)
      hs hC (hfirst v') (cvV v) (hunit v).le
  fin_cases w
  · exact hzero
  · exact hone 0
  · exact hone 1
  · exact htwo 0 0
  · exact htwo 0 1
  · exact htwo 1 0
  · exact htwo 1 1
lemma zts {U:Set Base} (hU:IsOpen U)
    (K:Compacts Base) (hUK:U ⊆ K) (m:ℕ):
    ∃ D:ℝ,1≤ D∧ ∀ (G:Base→ Space),ContDiff ℝ ∞ G→ ∀ s C:ℝ,
      0 < s→ s≤ 1→ 0≤ C→
      (∀ j≤ m+2,WB U 1 j (C/s^(j-2)) G)→
      WB U s m (D+C) (lowJet G):=by
  obtain ⟨D,hD,hd⟩:=zeX hU isOpen_univ K.isCompact hUK
    (subset_univ _) (contDiff_id:ContDiff ℝ ∞ (id:Base→ Base)).contDiffOn m
  refine ⟨D,hD,?_⟩
  intro G hG s C hs hs1 hC hb
  apply WB.pi hU.uniqueDiffOn hs (by linarith)
  · intro i
    exact (contDiff_pi.mp (zep hG) i).contDiffOn
  · intro i
    cases i with
    | inl i=>
      exact ((hd s hs.le hs1).component hU.uniqueDiffOn hs.le
        (zero_le_one.trans hD) contDiff_id.contDiffOn i).mono_const (by linarith)
    | inr i=>
      exact (ZCG hU hG hs hs1 hC hb i.1 i.2).mono_const (by linarith)
end JP
end SR
end
section
open Set TopologicalSpace
open scoped ContDiff
namespace SR
namespace JP
open WE
lemma zyD {U:Set Base} (hU:IsOpen U)
    (K:Compacts Base) (hUK:U ⊆ K) {C:ℝ} (hC:0≤ C):
    ∃ Q:Set LowJet,IsCompact Q∧ ∀ (G:Base→ Space),ContDiff ℝ ∞ G→
      WB U 1 2 C G→ MapsTo (lowJet G) U Q:=by
  obtain ⟨D,_,hd⟩:=zts hU K hUK 0
  refine ⟨Metric.closedBall 0 (D+C),isCompact_closedBall _ _,?_⟩
  intro G hG hb p hp
  have hj:=hd G hG 1 C zero_lt_one le_rfl hC (fun j hj=>by
    simpa only [one_pow,div_one] using hb.zaH (by omega:j≤ 2))
  simpa only [Metric.mem_closedBall,dist_zero_right] using hj.norm_le hp
end JP
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP WE
variable {M V W:Type} [TopologicalSpace M] [ChartedSpace Plane M]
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
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open JP JP.Perturbation zae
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
variable {ι:Type} [Fintype ι] [DecidableEq ι]
omit [Fintype ι] [DecidableEq ι] in
lemma zLr (φ:ι→ M→ ℝ)
    (hφ: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (φ a))
    (k:A.centers) (l:RM.zb4 ι):
    ContDiff ℝ ∞ (A.zc8 φ k l):=
  (RM.zNW (fun a=>A.zbl k (hφ a)) l).comp
    pI.contDiff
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
variable {ι:Type} [Fintype ι] [DecidableEq ι]
omit [Fintype ι] [DecidableEq ι] in
lemma zph (S:ι→ Set M) (hS: ∀ a,IsClosed (S a))
    (k:A.centers) (l:RM.zb4 ι):
    (A.zcT S hS k l:Set JP.Base) ⊆ A.zan k:=by
  rintro x ⟨p,hp,rfl⟩
  exact ⟨p,hp.1,rfl⟩
end SmoothingAtlas
end FS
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
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open zae zai
local instance Xui:NormedAddCommGroup TF:=inferInstance
local instance Xuj:NormedSpace ℝ TF:=inferInstance
local instance:CompleteSpace TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=fun _=>inferInstance
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
local instance (p:M):AddCommGroup (CT p):=
  (ZG4 p).toAddCommGroup
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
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
end SmoothingAtlas
end FS
end SR
end
section
open Set Metric Manifold Bundle Bornology
open scoped ContDiff Topology Manifold
namespace SR
namespace FS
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
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XA5:NormedAddCommGroup TF:=inferInstance
local instance XA6:NormedSpace ℝ TF:=inferInstance
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XA4: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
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
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Topology Manifold
namespace SR
namespace FS
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
local instance XuV: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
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
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Topology Manifold BigOperators
namespace SR
namespace FS
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XiY:NormedAddCommGroup TF:=inferInstance
local instance XiZ:NormedSpace ℝ TF:=inferInstance
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XiX: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xi0 (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zfh
variable {ι:Type} [Fintype ι] {u: ∀ p:M,CT p}
  (d:zfh ι u)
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
end FS
end SR
end
section
open Filter
open scoped Topology ContDiff Matrix
namespace SR
namespace RM
open SM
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
end RM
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
variable (A B:SmoothingAtlas M)
public def zJ9 (i:A.centers) (j:B.centers):Set Base:=
  (chart (i:M)) '' (tsupport (A.weight i) ∩ tsupport (B.outer j))
variable [CompactSpace M]
lemma zKa (i:A.centers) (j:B.centers):
    IsCompact (A.zJ9 B i j):=
  ((isClosed_tsupport (A.weight i)).inter (isClosed_tsupport (B.outer j))).isCompact.image_of_continuousOn
    ((chart (i:M)).continuousOn.mono (fun _ hx=>A.weight_support i hx.1))
omit [CompactSpace M] in
lemma zUT (i:A.centers) (j:B.centers):
    A.zJ9 B i j ⊆ (transition (i:M) (j:M)).source:=by
  rintro x ⟨p,⟨hp,hq⟩,rfl⟩
  have hp':=A.weight_support i hp
  refine ⟨(chart (i:M)).map_source hp',?_⟩
  change (chart (i:M)).symm (chart (i:M) p)∈ (chart (j:M)).source
  rw [(chart (i:M)).left_inv hp']
  exact B.outer_support j hq
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP (Base Expression)
open JP.Perturbation
local instance Xgk:NormedAddCommGroup TF:=inferInstance
local instance Xgl:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xgi: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xgj: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A B:SmoothingAtlas M)
lemma ZsZ (i:B.centers) (j:A.centers) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (h:Base→ TF) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContDiff ℝ ∞ h→
      WE.WB univ s m C h→
      WE.WB univ s m (D*C)
        (B.zcd B.zap i (A.zaL A.zap j h)):=by
  let L:Base→ TF→L[ℝ] TF:=fun x=>
    (A.zap j).coordChangeL ℝ (B.zap i) ((chart (i:M)).symm x)
  have hL:ContDiffOn ℝ ∞ L (transition (i:M) (j:M)).source:=by
    apply ContMDiffOn.contDiffOn
    apply (contMDiffOn_coordChangeL (A.zap j) (B.zap i)).comp
      ((zd1 (i:M)).mono (fun _ hx=>hx.1))
    intro x hx
    have hj:(chart (i:M)).symm x∈ (chart (j:M)).source:=hx.2
    exact ⟨A.zb1 j hj,B.zb1 i ((chart (i:M)).map_target hx.1)⟩
  have heq (h:Base→ TF):
      B.zcd B.zap i (A.zaL A.zap j h)=
        fun x=>localize (i:M) (B.weight i) (A.outer j) x •
          L x (h (transition (i:M) (j:M) x)):=by
    funext x
    by_cases hi:x∈ (chart (i:M)).target
    · by_cases hj:(chart (i:M)).symm x∈ (chart (j:M)).source
      · have hbi:=B.zb1 i ((chart (i:M)).map_target hi)
        have hbj:=A.zb1 j hj
        simp only [zcd,zdm,localize,indicator_of_mem hi,
          zaL,map_smul]
        rw [(B.zap i).continuousLinearMapAt_apply_of_mem ℝ hbi,
          (A.zap j).symmL_apply (R:=ℝ) hbj,
          ← (A.zap j).coordChangeL_apply (R:=ℝ) (B.zap i) ⟨hbj,hbi⟩,smul_smul]
        rfl
      · have hz:A.outer j ((chart (i:M)).symm x)=0:=
          image_eq_zero_of_notMem_tsupport (fun hh=>hj (A.outer_support j hh))
        simp only [zcd,zdm,localize,indicator_of_mem hi,
          zaL,hz,zero_smul,map_zero,smul_zero]
    · simp only [zcd,localize,indicator_of_notMem hi,zero_smul]
  obtain ⟨D,hD,hd⟩:=zJb
    (transition (i:M) (j:M)).open_source (B.zKa A i j)
    (B.zUT A i j)
    (zdf (i:M) (B.weight_smooth i) (B.weight_support i) (A.outer_smooth j))
    (zsi (i:M) (B.weight_support i) (A.outer j))
    hL (zjd (i:M) (j:M)) m
  refine ⟨D,hD,?_⟩
  intro h s C hs hs1 hC hh hb
  rw [heq]
  exact hd h s C hs hs1 hC hh hb
lemma zx2 (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (u: ∀ p:M,CT p) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun p=>TotalSpace.mk' TF p (u p))→
      A.TW s m C u→ B.TW s m (D*C) u:=by
  classical
  choose D hD hd using fun (i:B.centers) (j:A.centers)=>
    A.ZsZ B i j m
  refine ⟨∑ i:B.centers,∑ j:A.centers,D i j,
    Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>hD i j)),?_⟩
  intro u s C hs hs1 hC hu hb i
  have hsum:=WE.WB.finset_sum uniqueDiffOn_univ hs.le
    (Finset.univ:Finset A.centers) (fun j=>D i j*C)
    (fun j=>B.zcd B.zap i
      (A.zaL A.zap j (A.zcd A.zap j u)))
    (fun j _=>(B.zgW B.zap B.zb1 i
      (A.zmy A.zap A.zb1 j
        (A.zgW A.zap A.zb1 j hu))).contDiffOn)
    (fun j _=>hd i j _ s C hs hs1 hC
      (A.zgW A.zap A.zb1 j hu) (hb j))
  have he:B.zcd B.zap i u=fun x=> ∑ j:A.centers,
      B.zcd B.zap i
        (A.zaL A.zap j (A.zcd A.zap j u)) x:=by
    have hu':u=(fun p=> ∑ j:A.centers,
        A.zaL A.zap j (A.zcd A.zap j u) p):=
      (funext (A.zyF A.zap A.zb1 u)).symm
    conv_lhs=>rw [hu']
    exact B.zIv B.zap Finset.univ i _
  change WE.WB univ s m _ (B.zcd B.zap i u)
  rw [he]
  apply hsum.mono_const
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ hC
  exact Finset.single_le_sum (fun k _=>Finset.sum_nonneg (fun j _=>hD k j)) (Finset.mem_univ i)
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Filter
open scoped ContDiff Manifold Topology
namespace SR
namespace RM
open SM zai
lemma ZFR {F:RField 4} {φ:Base→ Base}
    {U V:Set Base} (hU:IsOpen U) (hV:IsOpen V)
    (hF:ContDiffOn ℝ ∞ F V) (hφ:ContDiffOn ℝ ∞ φ U)
    {p:Base} (hp:p∈ U) (hφp:φ p∈ V)
    (hD:NF.gramDet (zaa dx F (φ p)) (zaa dy F (φ p))≠ 0)
    (hdet:zbJ (fderiv ℝ φ p)≠ 0):
    ‖zak (F ∘ φ) p‖ ≤ 4*‖zak F (φ p)‖*‖fderiv ℝ φ p‖^2:=by
  obtain ⟨G,hG,_,_,heG⟩:=znl hV hF.contMDiffOn hφp
  obtain ⟨Φ,hΦ,_,_,heΦ⟩:=znl hU hφ.contMDiffOn hp
  have ep:=heΦ.eq_of_nhds
  have eD:=heΦ.fderiv_eq (𝕜:=ℝ)
  have hc:ContinuousAt φ p:=(hφ p hp).contDiffAt (hU.mem_nhds hp) |>.continuousAt
  have hecomp:G ∘ Φ=ᶠ[𝓝 p] F ∘ φ:=by
    filter_upwards [heΦ,heG.comp_tendsto hc] with q hqΦ hqG
    simpa only [Function.comp_apply,hqΦ] using hqG
  have hDG:NF.gramDet (zaa dx G (Φ p)) (zaa dy G (Φ p))≠ 0:=by
    rw [ep,(zfI heG dx).eq_of_nhds,
      (zfI heG dy).eq_of_nhds]
    exact hD
  have hh:=zMz hG.contDiff hΦ.contDiff p hDG
    (by simpa only [eD] using hdet)
  rw [(zg8 hecomp).eq_of_nhds,eD,ep,
    (zg8 heG).eq_of_nhds] at hh
  exact hh
end RM
end SR
namespace SR
open SM RM
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma zSX {K:Set M} (hK:IsCompact K) (q p:M)
    (hKp:K ⊆ (ccV p).source) (hKq:K ⊆ (ccV q).source):
    ∃ C:ℝ,0 < C∧ ∀ (F:M→ Space),ContMDiff pM sM ∞ F→
      ∀ a∈ K,Function.Injective (fderiv ℝ (zaG F q) (ccV q a))→
      ‖zak (zaG F p) (ccV p a)‖ ≤
        C*‖zak (zaG F q) (ccV q a)‖ :=by
  obtain ⟨d,C,hd,hC,hbound⟩:=zDv q p
    (zJI hK p hKp) (zDo q p hKp hKq)
  refine ⟨4 * C ^ 2,by positivity,?_⟩
  intro F hF a ha hI
  have hx:=znM q p (hKp ha) (hKq ha)
  have hy:=zwh q p (hKp ha)
  have hb:=hbound (ccV p a) (mem_image_of_mem _ ha)
  have hdet:zbJ (fderiv ℝ (zbL q p) (ccV p a))≠ 0:=
    abs_pos.mp (hd.trans_le hb.1)
  have htarget:zbL q p (ccV p a)∈ zeA q:=by
    rw [hy,← zjr]
    exact (ccV q).map_source (hKq ha)
  have hh:=ZFR (zbL q p).open_source
    (zhJ q) (zpX hF q) (zi0 q p)
    hx htarget (by simpa only [hy,zaa] using zfX _ hI) hdet
  rw [(zg8 (zJQ F q p hx)).eq_of_nhds,
    hy] at hh
  calc
    _≤ 4*‖zak (zaG F q) (ccV q a)‖*
        ‖fderiv ℝ (zbL q p) (ccV p a)‖^2:=hh
    _≤ 4*‖zak (zaG F q) (ccV q a)‖ * C ^ 2:=by gcongr; exact hb.2
    _=_:=by ring
end SR
end
section
open scoped ContDiff Matrix
namespace SR
namespace VF
open NF RM SM
lemma ZHk {F:RField 4} (hF:ContDiff ℝ ∞ F) (p:Base)
    (hD:gramDet (zaa dx F p) (zaa dy F p)≠ 0)
    (hB:zaf F dy dy p≠ 0) (b c κ:ℝ):
    zbs F dy (b,c) p κ=
      (b * (zaa dy (zaa dx F) p ⬝ᵥ normalize (zaf F dy dy p)) +
        c * Real.sqrt (zaf F dy dy p ⬝ᵥ zaf F dy dy p)) ^ 2 +
      (κ * gramDet (zaa dx F p) (zaa dy F p)) * b ^ 2:=by
  let B:=zaf F dy dy p
  let n:=normalize B
  have hp:=zgb (zaa dx F p) (zaa dy F p)
    (zaa dy (zaa dy F) p) hD
  have hXn:n ⬝ᵥ zaa dx F p=0:=
    (dotProduct_comm _ _).trans (zjR hp.1)
  have hYn:n ⬝ᵥ zaa dy F p=0:=
    (dotProduct_comm _ _).trans (zjR hp.2)
  have hm:zaf F dx dy p ⬝ᵥ n=zaa dy (zaa dx F) p ⬝ᵥ n:=by
    rw [zaf,dotProduct_comm,zzs hXn hYn,dotProduct_comm,
      zqK hF p dx dy]
  have hs:B ⬝ᵥ n=Real.sqrt (B ⬝ᵥ B):=zKA hB
  have hBvw:zaf F dy (b,c) p=b • zaf F dx dy p + c • B:=by
    rw [zoi hF]
    simp [dy,zak,B]
  have hW:zaa (b,c) F p=b • zaa dx F p + c • zaa dy F p:=
    zh1 F (b,c) p
  have hg:gramDet (zaa dy F p) (zaa (b,c) F p)=
      b ^ 2 * gramDet (zaa dx F p) (zaa dy F p):=by
    rw [hW]
    convert zuc (zaa dx F p) (zaa dy F p) 0 1 b c using 1 <;>
      simp
  change (zaf F dy (b,c) p ⬝ᵥ n) ^ 2 + _=_
  rw [hBvw,add_dotProduct,smul_dotProduct,smul_dotProduct,hm,hs,hg]
  change (b * _ + c * _) ^ 2 + _=_
  ring
end VF
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace SV
namespace Loop
open RM JP zaE zbh
lemma ZLC {G:JP.Base→ JP.Space}
    (hG:ContDiff ℝ ∞ G) (p:JP.Base):
    zeC (fun q=>zaE.toEuclidean (G q)) p=
      ![slot 1 (lowJet G p),slot 2 (lowJet G p),slot 6 (lowJet G p)]:=by
  have hy:(fun q=>fderiv ℝ (fun r=>zaE.toEuclidean (G r)) q
      (cvV 1))=fun q=>zaE.toEuclidean (slot 2 (lowJet G q)):=
    funext (zrY hG 1)
  ext k a
  fin_cases k
  · change sC (fderiv ℝ (fun q=>zaE.toEuclidean (G q)) p
      (cvV 0)) a=_
    rw [zrY hG]
    rfl
  · change sC (fderiv ℝ (fun q=>zaE.toEuclidean (G q)) p
      (cvV 1)) a=_
    rw [zrY hG]
    rfl
  · change sC (fderiv ℝ
      (fun q=>fderiv ℝ (fun r=>zaE.toEuclidean (G r)) q
        (cvV 1)) p (cvV 1)) a=_
    rw [hy,zKK hG]
    rfl
lemma zNI {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (p:JP.Base):
    zeC (fun q=>zaE.toEuclidean (F (zac q))) p=
      ![zbY F (zac p) 0,zbY F (zac p) 1,
        zbY F (zac p) 4]:=by
  have he:=ZLC (hF.comp zac.contDiff) p
  simp only [Function.comp_apply] at he
  rw [he]
  have hh:=zkB hF p
  ext k a
  fin_cases k
  · exact congrArg (fun J:zax.JetBase=>J.2 0 a) hh
  · exact congrArg (fun J:zax.JetBase=>J.2 1 a) hh
  · exact congrArg (fun J:zax.JetBase=>J.2 4 a) hh
lemma zLw {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (p:JP.Base)
    (hD:
      let H:=zeC
        (fun q=>zaE.toEuclidean (F (zac q))) p
      NF.gramDet (H 0) (H 1)≠ 0)
    (hB:
      let H:=zeC
        (fun q=>zaE.toEuclidean (F (zac q))) p
      zaQ (H 0) (H 1) (H 2)≠ 0):
    Function.Injective (fderiv ℝ F (zac p))∧
      zai.Good (zak F (zac p)) SM.dx:=by
  dsimp only at hD hB
  rw [zNI hF] at hD hB
  change zaf F SM.dy SM.dy (zac p)≠ 0 at hB
  refine ⟨zmP _ hD,?_,?_⟩
  · intro hz
    exact one_ne_zero (congrArg Prod.fst hz)
  · simpa [zai.zaF,zak,SM.dx,SM.dy] using hB
end Loop
end SV
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace SV
namespace Loop
open JP zaE za2
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
public abbrev zmt:=(LowJet × ℝ) × LowJet
public def zn6 (z:LowJet × ℝ):RM.RVec 4:=tangent z.1+l.velocity z
public def zqp (z:zmt):zrf:=
  ![zaE.toEuclidean (l.zn6 z.1),
    zaE.toEuclidean (slot 2 z.1.1),
    zaE.toEuclidean (slot 6 z.1.1),
    zaE.toEuclidean (fderiv ℝ l.zn6 z.1 (z.2,0)),
    zaE.toEuclidean (fderiv ℝ l.velocity z.1 (0,1))]
lemma zLY:ContDiffOn ℝ ∞ l.zn6 (O ×ˢ univ):=
  (l.zGK.comp contDiffOn_fst (fun _ hz=>hz.1)).add l.smoothVelocity
lemma zZq:
    ContDiffOn ℝ ∞ l.zqp ((O ×ˢ univ) ×ˢ univ):=by
  have hJ:ContDiffOn ℝ ∞ (fun z:zmt=>z.1.1) ((O ×ˢ univ) ×ˢ univ):=
    contDiffOn_fst.fst
  have hV:ContDiffOn ℝ ∞ (fun z:zmt=>l.zn6 z.1)
      ((O ×ˢ univ) ×ˢ univ):=
    l.zLY.comp contDiffOn_fst (fun _ hz=>hz.1)
  have hdV:ContDiffOn ℝ ∞ (fun z:zmt=>fderiv ℝ l.zn6 z.1)
      ((O ×ˢ univ) ×ˢ univ):=(l.zLY.fderiv_of_isOpen
    (O.isOpen.prod isOpen_univ) (m:= ∞) (by simp)).comp contDiffOn_fst (fun _ hz=>hz.1)
  have hdW:ContDiffOn ℝ ∞ (fun z:zmt=>fderiv ℝ l.velocity z.1)
      ((O ×ˢ univ) ×ˢ univ):=(l.smoothVelocity.fderiv_of_isOpen
    (O.isOpen.prod isOpen_univ) (m:= ∞) (by simp)).comp contDiffOn_fst (fun _ hz=>hz.1)
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · exact zaE.toEuclidean.contDiff.comp_contDiffOn hV
  · exact zaE.toEuclidean.contDiff.comp_contDiffOn ((zjG 2).contDiffOn.comp hJ (fun _ _=>mem_univ _))
  · exact zaE.toEuclidean.contDiff.comp_contDiffOn ((zjG 6).contDiffOn.comp hJ (fun _ _=>mem_univ _))
  · exact zaE.toEuclidean.contDiff.comp_contDiffOn
      (hdV.clm_apply (contDiffOn_snd.prodMk contDiffOn_const))
  · exact zaE.toEuclidean.contDiff.comp_contDiffOn
      (hdW.clm_apply contDiffOn_const)
lemma ZCZ {z:zmt} (hz:z.1.1∈ O):
    ContinuousAt l.zqp z:=
  (l.zZq.contDiffAt
    (((O.isOpen.prod isOpen_univ).prod isOpen_univ).mem_nhds
      ⟨⟨hz,mem_univ _⟩,mem_univ _⟩)).continuousAt
end Loop
end SV
end SR
end
section
open Set Filter
open scoped ContDiff Matrix Topology
namespace SR
namespace za2
open NF VF RM
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma Zny {R:E→ ℝ} {e₁ e₂:E→ Vec}
    {α:E × ℝ→ ℝ} {x:E} {t:ℝ}
    (hR:DifferentiableAt ℝ R x) (h₁:DifferentiableAt ℝ e₁ x)
    (h₂:DifferentiableAt ℝ e₂ x) (hα:DifferentiableAt ℝ α (x,t)):
    fderiv ℝ (fun z:E × ℝ=>R z.1 • direction (e₁ z.1) (e₂ z.1) (α z))
      (x,t) (0,1)=(R x*fderiv ℝ α (x,t) (0,1)) •
        zgi (e₁ x) (e₂ x) (α (x,t)):=by
  have hf:=hasFDerivAt_fst (𝕜:=ℝ) (p:=(x,t))
  have hd:=(hR.hasFDerivAt.comp (x,t) hf).smul
    ((hα.hasFDerivAt.cos.smul (h₁.hasFDerivAt.comp (x,t) hf)).add
      (hα.hasFDerivAt.sin.smul (h₂.hasFDerivAt.comp (x,t) hf)))
  change HasFDerivAt (fun z:E × ℝ=>
    R z.1 • direction (e₁ z.1) (e₂ z.1) (α z)) _ (x,t) at hd
  rw [hd.fderiv]
  ext i
  simp [zgi,ContinuousLinearMap.comp_apply,ContinuousLinearMap.fst,
    Function.comp_def]
  ring
end za2
namespace SV
namespace Loop
open NF VF RM JP zaE za2
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
lemma ZnE {R:LowJet→ ℝ} {e₁ e₂:LowJet→ Vec}
    {α:LowJet × ℝ→ ℝ} (hR:ContDiffOn ℝ ∞ R O)
    (h₁:ContDiffOn ℝ ∞ e₁ O) (h₂:ContDiffOn ℝ ∞ e₂ O)
    (hα:ContDiffOn ℝ ∞ α (O ×ˢ univ))
    (hvel: ∀ J∈ O,∀ t,l.velocity (J,t)=
      R J • direction (e₁ J) (e₂ J) (α (J,t)))
    {J:LowJet} (hJ:J∈ O) (t:ℝ) (D:LowJet):
    zc0 (l.zqp ((J,t),D))=
      zld tangent (slot 1) (slot 2) (slot 6) R e₁ e₂ α D (J,t):=by
  have hnb:(O:Set LowJet) ×ˢ (univ:Set ℝ)∈ 𝓝 (J,t):=
    (O.isOpen.prod isOpen_univ).mem_nhds ⟨hJ,mem_univ t⟩
  have hvgerm:l.velocity=ᶠ[𝓝 (J,t)]
      (fun z:LowJet × ℝ=>R z.1 • direction (e₁ z.1) (e₂ z.1) (α z)):=by
    filter_upwards [hnb] with z hz
    exact hvel z.1 hz.1 z.2
  have hlgerm:l.zn6=ᶠ[𝓝 (J,t)]
      (fun z:LowJet × ℝ=>tangent z.1+
        R z.1 • direction (e₁ z.1) (e₂ z.1) (α z)):=by
    filter_upwards [hvgerm] with z hz
    exact congrArg (fun v=>tangent z.1+v) hz
  have hangle:=Zny
    ((hR.contDiffAt (O.isOpen.mem_nhds hJ)).differentiableAt (by simp))
    ((h₁.contDiffAt (O.isOpen.mem_nhds hJ)).differentiableAt (by simp))
    ((h₂.contDiffAt (O.isOpen.mem_nhds hJ)).differentiableAt (by simp))
    ((hα.contDiffAt hnb).differentiableAt (by simp))
  funext i
  fin_cases i
  · change sC (zaE.toEuclidean (l.zn6 (J,t)))=_
    rw [zaE.toEuclidean,ContinuousLinearEquiv.apply_symm_apply]
    exact hlgerm.eq_of_nhds
  · change sC (zaE.toEuclidean (slot 2 J))=_
    exact sC.apply_symm_apply _
  · change sC (zaE.toEuclidean (slot 6 J))=_
    exact sC.apply_symm_apply _
  · change sC (zaE.toEuclidean
      (fderiv ℝ l.zn6 (J,t) (D,0)))=_
    rw [zaE.toEuclidean,ContinuousLinearEquiv.apply_symm_apply]
    exact congrArg (fun L:(LowJet × ℝ)→L[ℝ] Vec=>L (D,0)) hlgerm.fderiv_eq
  · change sC (zaE.toEuclidean
      (fderiv ℝ l.velocity (J,t) (0,1)))=_
    rw [zaE.toEuclidean,ContinuousLinearEquiv.apply_symm_apply,hvgerm.fderiv_eq]
    exact hangle
end Loop
end SV
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace za2
open NF VF RM
variable {E F:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma zSj {φ:E→ F} {Q X Y C e₁ e₂:F→ Vec}
    {R:F→ ℝ} {α:F × ℝ→ ℝ} {x:E} {t:ℝ}
    (hφ:DifferentiableAt ℝ φ x) (hQ:DifferentiableAt ℝ Q (φ x))
    (hR:DifferentiableAt ℝ R (φ x)) (h₁:DifferentiableAt ℝ e₁ (φ x))
    (h₂:DifferentiableAt ℝ e₂ (φ x)) (hα:DifferentiableAt ℝ α (φ x,t)) (d:E):
    zld (Q ∘ φ) (X ∘ φ) (Y ∘ φ) (C ∘ φ) (R ∘ φ)
      (e₁ ∘ φ) (e₂ ∘ φ) (fun z=>α (φ z.1,z.2)) d (x,t)=
    zld Q X Y C R e₁ e₂ α (fderiv ℝ φ x d) (φ x,t):=by
  have hσ:=(hφ.hasFDerivAt.comp (x,t)
    (hasFDerivAt_fst (𝕜:=ℝ) (p:=(x,t)))).prodMk
    (hasFDerivAt_snd (𝕜:=ℝ) (p:=(x,t)))
  have hβ:fderiv ℝ (fun z:E × ℝ=>α (φ z.1,z.2)) (x,t) (0,1)=
      fderiv ℝ α (φ x,t) (0,1):=by
    simpa [Function.comp_def,ContinuousLinearMap.comp_apply,ContinuousLinearMap.fst,
      ContinuousLinearMap.snd] using
      congrArg (fun L:(E × ℝ)→L[ℝ] ℝ=>L (0,1)) (hα.hasFDerivAt.comp (x,t) hσ).fderiv
  have hf:=hasFDerivAt_fst (𝕜:=ℝ) (p:=(φ x,t))
  have hV:=(hQ.hasFDerivAt.comp (φ x,t) hf).add ((hR.hasFDerivAt.comp (φ x,t) hf).smul
    ((hα.hasFDerivAt.cos.smul (h₁.hasFDerivAt.comp (φ x,t) hf)).add
      (hα.hasFDerivAt.sin.smul (h₂.hasFDerivAt.comp (φ x,t) hf))))
  change HasFDerivAt (fun z:F × ℝ=>Q z.1+
    R z.1 • direction (e₁ z.1) (e₂ z.1) (α z)) _ (φ x,t) at hV
  have hW:
      fderiv ℝ (fun z:E × ℝ=>Q (φ z.1)+
        R (φ z.1) • direction (e₁ (φ z.1)) (e₂ (φ z.1)) (α (φ z.1,z.2))) (x,t) (d,0)=
      fderiv ℝ (fun z:F × ℝ=>Q z.1+
        R z.1 • direction (e₁ z.1) (e₂ z.1) (α z)) (φ x,t) (fderiv ℝ φ x d,0):=by
    simpa [Function.comp_def,ContinuousLinearMap.comp_apply,ContinuousLinearMap.fst,
      ContinuousLinearMap.snd] using
      congrArg (fun L:(E × ℝ)→L[ℝ] Vec=>L (d,0)) (hV.differentiableAt.hasFDerivAt.comp (x,t) hσ).fderiv
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · exact hW
  · change ((R ∘ φ) x * fderiv ℝ (fun z=>α (φ z.1,z.2)) (x,t) (0,1)) • _=_
    rw [hβ]
    rfl
end za2
end SR
end
section
open Set Filter
open scoped ContDiff Matrix Topology
namespace SR
namespace SV
namespace Loop
open JP zaE za2 zaR
open zbm
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
private lemma zZi {G:JP.Base→ JP.Space}
    (hG:ContDiff ℝ ∞ G) (c:LowJet × ℝ→ RM.RVec 4)
    (p:JP.Base) (t:ℝ) (hc:DifferentiableAt ℝ c (lowJet G p,t))
    (v:JP.Base) (a:ℝ):
    fderiv ℝ (fun q:JP.Base × ℝ=>
      zaE.toEuclidean (c (lowJet G q.1,q.2))) (p,t) (v,a)=
      zaE.toEuclidean (fderiv ℝ c (lowJet G p,t)
        (fderiv ℝ (lowJet G) p v,a)):=by
  have hlow:HasFDerivAt (lowJet G) (fderiv ℝ (lowJet G) p) p:=
    ((zep hG).differentiable (by simp) p).hasFDerivAt
  have hfirst:HasFDerivAt (fun q:JP.Base × ℝ=>lowJet G q.1)
      ((fderiv ℝ (lowJet G) p).comp (ContinuousLinearMap.fst ℝ JP.Base ℝ)) (p,t):=
    by
      simpa only [Function.comp_def] using
        (hlow.comp (p,t) (hasFDerivAt_fst (𝕜:=ℝ) (p:=(p,t))))
  have hP:HasFDerivAt (fun q:JP.Base × ℝ=>(lowJet G q.1,q.2))
      (((fderiv ℝ (lowJet G) p).comp (ContinuousLinearMap.fst ℝ JP.Base ℝ)).prod
        (ContinuousLinearMap.snd ℝ JP.Base ℝ)) (p,t):=
    hfirst.prodMk (ContinuousLinearMap.snd ℝ JP.Base ℝ).hasFDerivAt
  have hd:=((zaE.toEuclidean.hasFDerivAt.comp (lowJet G p,t)
    hc.hasFDerivAt).comp (p,t) hP).fderiv
  change (fderiv ℝ ((zaE.toEuclidean ∘ c) ∘
    (fun q:JP.Base × ℝ=>(lowJet G q.1,q.2))) (p,t)) (v,a)=_
  rw [hd]
  rfl
lemma zXU {S:TopologicalSpace.Opens JP.Base}
    {G:JP.Base→ JP.Space} (hG:ContDiff ℝ ∞ G)
    (hGO:MapsTo (lowJet G) S O) {p:JP.Base} (hp:p∈ S) (t:ℝ):
    (l.geometry G hG hGO).longitudinal.val p (t:Period)=
      zaE.toEuclidean (l.zn6 (lowJet G p,t)):=by
  rw [Geometry.longitudinal,Family.add_apply,Family.zjp _ _ hp,
    l.zr4 hG hGO hp,l.zrX (hGO hp)]
  exact (map_add zaE.toEuclidean _ _).symm
lemma zEM {S:TopologicalSpace.Opens JP.Base}
    {G:JP.Base→ JP.Space} (hG:ContDiff ℝ ∞ G)
    (hGO:MapsTo (lowJet G) S O) {p:JP.Base} (hp:p∈ S) (t:ℝ):
    l.zqp ((lowJet G p,t),zgM G 1 p)=
      ![(l.geometry G hG hGO).longitudinal.val p (t:Period),
        (l.geometry G hG hGO).Y p,(l.geometry G hG hGO).C p,
        ((l.geometry G hG hGO).longitudinal.slow (cvV 1)).val p (t:Period),
        (l.geometry G hG hGO).V.angle.val p (t:Period)]:=by
  have hlong:(fun q:JP.Base × ℝ=>
      (l.geometry G hG hGO).longitudinal.val q.1 (q.2:Period))=ᶠ[𝓝 (p,t)]
      (fun q=>zaE.toEuclidean (l.zn6 (lowJet G q.1,q.2))):=by
    filter_upwards [(S.isOpen.prod isOpen_univ).mem_nhds ⟨hp,mem_univ t⟩] with q hq
    exact l.zXU hG hGO hq.1 q.2
  have hvel:(fun q:JP.Base × ℝ=>
      (l.geometry G hG hGO).V.val q.1 (q.2:Period))=ᶠ[𝓝 (p,t)]
      (fun q=>zaE.toEuclidean (l.velocity (lowJet G q.1,q.2))):=by
    filter_upwards [(S.isOpen.prod isOpen_univ).mem_nhds ⟨hp,mem_univ t⟩] with q hq
    rw [l.zr4 hG hGO hq.1,l.zrX (hGO hq.1)]
  have hmem:(lowJet G p,t)∈ (O:Set LowJet) ×ˢ univ:=⟨hGO hp,mem_univ t⟩
  have hW:=(l.zLY.contDiffAt
    ((O.isOpen.prod isOpen_univ).mem_nhds hmem)).differentiableAt (by simp)
  have hV:=(l.smoothVelocity.contDiffAt
    ((O.isOpen.prod isOpen_univ).mem_nhds hmem)).differentiableAt (by simp)
  funext i
  fin_cases i
  · exact (l.zXU hG hGO hp t).symm
  · rfl
  · rfl
  · change zaE.toEuclidean
        (fderiv ℝ l.zn6 (lowJet G p,t) (zgM G 1 p,0))=
      ((l.geometry G hG hGO).longitudinal.slow (cvV 1)).val p (t:Period)
    rw [Family.zmj _ _ hp]
    change _=fderiv ℝ _ (p,t) (cvV 1,0)
    rw [hlong.fderiv_eq,zZi hG _ p t hW,
      zuo hG]
  · change zaE.toEuclidean (fderiv ℝ l.velocity (lowJet G p,t) (0,1))=
      (l.geometry G hG hGO).V.angle.val p (t:Period)
    rw [Family.ztp _ hp]
    change _=fderiv ℝ _ (p,t) (0,1)
    rw [hvel.fderiv_eq,zZi hG _ p t hV,map_zero]
end Loop
end SV
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace JP
open WE SV.Loop
lemma zZ1 {F G:Base→ Space}
    (hF:ContDiff ℝ ∞ F) (hG:ContDiff ℝ ∞ G):
    (fun p=>lowJet G p-lowJet F p)=zeE (fun x=>G x-F x):=by
  funext p
  have he:=zwX hF (hG.sub hF) 1 p
  have hf:(fun q=>F q+(1:ℝ) • (G q-F q))=G:=by
    funext q
    simp only [one_smul]
    abel
  rw [hf,one_smul] at he
  rw [he]
  abel
lemma ZEe {F G:Base→ Space}
    (hF:ContDiff ℝ ∞ F) (hG:ContDiff ℝ ∞ G) (i:Fin 2) (p:Base):
    zgM G i p-zgM F i p=
      fderiv ℝ (zeE (fun x=>G x-F x)) p (cvV i):=by
  rw [← zuo hG,← zuo hF]
  have he:=congrArg (fun L:Base→L[ℝ] LowJet=>L (cvV i))
    (fderiv_fun_sub ((zep hG).differentiable (by simp) p)
      ((zep hF).differentiable (by simp) p))
  have hh:(fderiv ℝ (fun q=>lowJet G q-lowJet F q) p) (cvV i)=
      (fderiv ℝ (lowJet G) p) (cvV i)-
        (fderiv ℝ (lowJet F) p) (cvV i):=he
  rw [zZ1 hF hG] at hh
  exact hh.symm
lemma ZCY {F G:Base→ Space} {U:Set Base}
    (hU:IsOpen U) (hF:ContDiff ℝ ∞ F) (hG:ContDiff ℝ ∞ G)
    {C:ℝ} (hC:0≤ C) (hb:WB U 1 3 C (fun x=>G x-F x))
    {p:Base} (hp:p∈ U) (t:ℝ):
    ‖(((lowJet G p,t),zgM G 1 p):zmt)-
      ((lowJet F p,t),zgM F 1 p)‖ ≤ C:=by
  have hv:WB U 1 1 C (zeE (fun x=>G x-F x)):=by
    simpa using zCd hU (hG.sub hF) zero_lt_one le_rfl hC 1 hb
  have hlow:‖lowJet G p-lowJet F p‖ ≤ C:=by
    rw [show lowJet G p-lowJet F p=zeE (fun x=>G x-F x) p from
      congrFun (zZ1 hF hG) p]
    exact hv.norm_le hp
  have hd:=hv.directional hU zero_lt_one (ztb (hG.sub hF)).contDiffOn
    (cvV 1)
  have hder:‖zgM G 1 p-zgM F 1 p‖ ≤ C:=by
    rw [ZEe hF hG]
    apply (hd.norm_le hp).trans
    simpa only [div_one] using mul_le_of_le_one_left hC (zsq 1)
  simpa only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero] using
    (max_le (max_le hlow hC) hder)
end JP
end SR
end
section
open Set
open scoped ContDiff Topology Matrix
namespace SR
namespace SV
namespace Loop
open JP zaE za2 zaR
open zbm WE
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
lemma ZC0 {K:Set zmt} (hK:IsCompact K)
    (hKO: ∀ J∈ K,J.1.1∈ O) (ε:ℝ) (hε:0 < ε):
    ∃ δ:ℝ,0 < δ∧ ∀ J∈ K,∀ H:zmt,
      ‖H-J‖ < δ→ ‖l.zqp H-l.zqp J‖ < ε:=by
  have hh:=hK.uniformContinuousAt_of_continuousAt l.zqp
    (fun J hJ=>l.ZCZ (hKO J hJ)) (Metric.dist_mem_uniformity hε)
  obtain ⟨δ,hδ,hclose⟩:=Metric.mem_uniformity_dist.mp hh
  refine ⟨δ,hδ,?_⟩
  intro J hJ H hHJ
  have hd:dist J H < δ:=by simpa only [dist_eq_norm,norm_sub_rev] using hHJ
  simpa only [Set.mem_ofPred_eq,Prod.fst,Prod.snd,dist_eq_norm,norm_sub_rev] using hclose hd hJ
public def zfv {S:TopologicalSpace.Opens JP.Base}
    (G:JP.Base→ JP.Space) (hG:ContDiff ℝ ∞ G)
    (hGO:MapsTo (lowJet G) S O) (p:JP.Base) (t:Period):
    zrf:=
  ![(l.geometry G hG hGO).longitudinal.val p t,(l.geometry G hG hGO).Y p,
    (l.geometry G hG hGO).C p,
    ((l.geometry G hG hGO).longitudinal.slow (cvV 1)).val p t,
    (l.geometry G hG hGO).V.angle.val p t]
lemma zLq {S:TopologicalSpace.Opens JP.Base}
    {F:JP.Base→ JP.Space} (hF:ContDiff ℝ ∞ F)
    (hFO:MapsTo (lowJet F) S O) {K:Set JP.Base}
    (hK:IsCompact K) (hKS:K ⊆ S) (ε:ℝ) (hε:0 < ε):
    ∃ δ:ℝ,0 < δ∧ ∀ G:JP.Base→ JP.Space,
      ∀ hG:ContDiff ℝ ∞ G,∀ hGO:MapsTo (lowJet G) S O,
      WB S 1 3 δ (fun p=>G p-F p)→ ∀ p∈ K,∀ t:Period,
        ‖l.zfv G hG hGO p t-l.zfv F hF hFO p t‖ < ε:=by
  let B:JP.Base × ℝ→ zmt:=fun z=>
    ((lowJet F z.1,z.2),zgM F 1 z.1)
  have hD:Continuous (zgM F 1):=by
    have hh:ContDiff ℝ ∞ (fun p=>fderiv ℝ (lowJet F) p (cvV 1)):=
      ((zep hF).fderiv_right (m:= ∞) (by simp)).clm_apply contDiff_const
    have he:(fun p=>fderiv ℝ (lowJet F) p (cvV 1))=zgM F 1:=
      funext (zuo hF 1)
    rw [he] at hh
    exact hh.continuous
  have hB:Continuous B:=
    (((zep hF).continuous.comp continuous_fst).prodMk continuous_snd).prodMk
      (hD.comp continuous_fst)
  have hBK:IsCompact (B '' (K ×ˢ Icc (0:ℝ) 1)):=
    (hK.prod isCompact_Icc).image hB
  obtain ⟨r,hr,hclose⟩:=l.ZC0 hBK
    (by rintro _ ⟨z,hz,rfl⟩; exact hFO (hKS hz.1)) ε hε
  refine ⟨r/2,half_pos hr,?_⟩
  intro G hG hGO hb p hp t
  have ht:t∈ ((↑):ℝ→ Period) '' Icc (0:ℝ) (0+1):=by
    rw [AddCircle.coe_image_Icc_eq]
    trivial
  obtain ⟨s,hs,hst⟩:=ht
  have hinput:=ZCY S.isOpen hF hG (half_pos hr).le hb (hKS hp) s
  have hinput':‖(((lowJet G p,s),zgM G 1 p):zmt)-B (p,s)‖ < r:=
    hinput.trans_lt (half_lt_self hr)
  have he:=hclose (B (p,s)) (mem_image_of_mem B ⟨hp,by simpa only [zero_add] using hs⟩)
    ((lowJet G p,s),zgM G 1 p) hinput'
  rw [l.zEM hG hGO (hKS hp) s] at he
  change ‖_ - l.zqp ((lowJet F p,s),zgM F 1 p)‖ < ε at he
  rw [l.zEM hF hFO (hKS hp) s] at he
  simpa only [zfv,hst] using he
end Loop
end SV
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace SV
namespace Loop
open NF VF RM JP zaE za2
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
lemma ZnD {R:LowJet→ ℝ} {e₁ e₂:LowJet→ Vec}
    {α:LowJet × ℝ→ ℝ} (hR:ContDiffOn ℝ ∞ R O)
    (h₁:ContDiffOn ℝ ∞ e₁ O) (h₂:ContDiffOn ℝ ∞ e₂ O)
    (hα:ContDiffOn ℝ ∞ α (O ×ˢ univ))
    (hvel: ∀ J∈ O,∀ t,l.velocity (J,t)=
      R J • direction (e₁ J) (e₂ J) (α (J,t)))
    {S:TopologicalSpace.Opens JP.Base}
    {G:JP.Base→ JP.Space} (hG:ContDiff ℝ ∞ G)
    (hGO:MapsTo (lowJet G) S O) {p:JP.Base} (hp:p∈ S) (t:ℝ):
    zc0 (l.zfv G hG hGO p (t:zaR.Period))=
      zld (tangent ∘ lowJet G) ((slot 1) ∘ lowJet G)
        ((slot 2) ∘ lowJet G) ((slot 6) ∘ lowJet G) (R ∘ lowJet G)
        (e₁ ∘ lowJet G) (e₂ ∘ lowJet G) (fun z=>α (lowJet G z.1,z.2))
        (cvV 1) (p,t):=by
  have hj:=hGO hp
  have he:l.zfv G hG hGO p (t:zaR.Period)=
      l.zqp ((lowJet G p,t),zgM G 1 p):=
    (l.zEM hG hGO hp t).symm
  rw [he,l.ZnE hR h₁ h₂ hα hvel hj]
  have hQ:DifferentiableAt ℝ tangent (lowJet G p):=
    (l.zGK.contDiffAt (O.isOpen.mem_nhds hj)).differentiableAt (by simp)
  have hh:=zSj (t:=t) (X:=slot 1) (Y:=slot 2) (C:=slot 6)
    ((zep hG).differentiable (by simp) p) hQ
    ((hR.contDiffAt (O.isOpen.mem_nhds hj)).differentiableAt (by simp))
    ((h₁.contDiffAt (O.isOpen.mem_nhds hj)).differentiableAt (by simp))
    ((h₂.contDiffAt (O.isOpen.mem_nhds hj)).differentiableAt (by simp))
    ((hα.contDiffAt ((O.isOpen.prod isOpen_univ).mem_nhds ⟨hj,mem_univ t⟩)).differentiableAt (by simp))
    (cvV 1)
  rw [zuo hG] at hh
  exact hh.symm
end Loop
end SV
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold
namespace SR
namespace FS
open JP WE
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zLT (i:A.centers) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (F:M→ Space),ContMDiff pM sM ∞ F→
      ∀ τ C:ℝ,0 < τ→ τ≤ 1→ 0≤ C→ A.WB τ m C F→
      WE.WB univ τ m (D*C)
        (A.zaj i F ∘ pI.symm):=by
  obtain ⟨D,hD,hd⟩:=A.ziW (V:=Space) i m
  refine ⟨‖sC.toContinuousLinearMap‖*D,mul_nonneg (norm_nonneg _) hD,?_⟩
  intro F hF τ C hτ hτ1 hC hb
  rw [A.zei]
  have hh:=(hd F τ C hτ hτ1 hC hF hb).linear uniqueDiffOn_univ hτ.le
    (A.zbl i hF).contDiffOn sC.toContinuousLinearMap
  simpa only [mul_assoc,ContinuousLinearEquiv.coe_coe] using hh
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP JP.Perturbation zae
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
variable {n:A.centers→ ℕ}
omit [CompactSpace M] in
lemma zql (i:A.centers) (G X:M→ Space):
    A.zaj i (G+X)=A.zaj i G+A.zaj i X:=by
  have h:=A.ZiE i G X
  funext x
  have hh:=congrFun h (pI x)
  change sC (A.zay i (G+X) x)=
    sC (A.zay i G x)+sC (A.zay i X x)
  simpa only [zab,Function.comp_apply,pI.symm_apply_apply,
    Pi.add_apply,map_add] using congrArg sC hh
end SmoothingAtlas
end FS
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
open WE
lemma ZEo {U:Set Base} (hU:IsOpen U)
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    {s C:ℝ} (hs:0 < s) (hs1:s≤ 1) (hC:0≤ C)
    (hHb:WB U s 2 C H) {t:ℝ} (ht:t∈ Set.Icc 0 1)
    {p:Base} (hp:p∈ U):
    dist (lowJet (fun q=>G q + t • H q) p) (lowJet G p)≤ C / s ^ 2:=by
  have hv:=zCd hU hH hs hs1 hC 0 hHb
  rw [zwX hG hH t p,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
  have ht1: |t| ≤ 1:=by rw [abs_of_nonneg ht.1]; exact ht.2
  exact (mul_le_of_le_one_left (norm_nonneg _) ht1).trans (hv.norm_le hp)
lemma zKT {Q O:Set LowJet}
    (hQ:IsCompact Q) (hO:IsOpen O) (hQO:Q ⊆ O):
    ∃ (ρ:ℝ) (Q':Set LowJet),0 < ρ∧IsCompact Q'∧Q ⊆ Q'∧Q' ⊆ O∧
      ∀ {U:Set Base},IsOpen U→ ∀ {G H:Base→ Space},
      ContDiff ℝ ∞ G→ ContDiff ℝ ∞ H→ Set.MapsTo (lowJet G) U Q→
      ∀ {s C:ℝ},0 < s→ s≤ 1→ 0≤ C→ C / s ^ 2≤ ρ→
      WB U s 2 C H→ ∀ t∈ Set.Icc (0:ℝ) 1,
      Set.MapsTo (lowJet (fun p=>G p + t • H p)) U Q':=by
  obtain ⟨ρ,hρ,hsub⟩:=hQ.exists_cthickening_subset_open hO hQO
  refine ⟨ρ,Metric.cthickening ρ Q,hρ,hQ.cthickening,Metric.self_subset_cthickening Q,hsub,?_⟩
  intro U hU G H hG hH hGQ s C hs hs1 hC hsmall hHb t ht p hp
  exact Metric.mem_cthickening_of_dist_le _ (lowJet G p) ρ Q (hGQ hp)
    ((ZEo hU hG hH hs hs1 hC hHb ht hp).trans hsmall)
end JP
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP zaE WE
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zZa (i:A.centers) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (F:M→ Space),ContMDiff pM sM ∞ F→
      ∀ C:ℝ,0≤ C→ A.WB 1 m C F→
      WE.WB univ 1 m (D*C) (A.zaj i F):=by
  obtain ⟨D,hD,hd⟩:=A.zrb (V:=Space) i m
  refine ⟨‖sC.toContinuousLinearMap‖*D,mul_nonneg (norm_nonneg _) hD,?_⟩
  intro F hF C hC hb
  have hh:=(hd F 1 C zero_lt_one le_rfl hC hF hb).linear uniqueDiffOn_univ zero_le_one
    (A.zcx i hF).contDiffOn sC.toContinuousLinearMap
  simpa only [zaj,Function.comp_def,mul_assoc,ContinuousLinearEquiv.coe_coe] using hh
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP zaE WE
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zcu (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    {T:JP.Base→ JP.Base} (hT:ContDiff ℝ ∞ T)
    {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
    {S:TopologicalSpace.Opens JP.Base}
    (hSc:IsCompact (closure (S:Set JP.Base)))
    (hFO:MapsTo (lowJet (A.zaj i F ∘ T)) S O) {K:Set JP.Base}
    (hK:IsCompact K) (hKS:K ⊆ S) (ε:ℝ) (hε:0 < ε):
    ∃ ρ:ℝ,0 < ρ∧ ∀ G:M→ Space,∀ hG:ContMDiff pM sM ∞ G,
      ∀ hGO:MapsTo (lowJet (A.zaj i G ∘ T)) S O,
      A.WB 1 3 ρ (G-F)→ ∀ p∈ K,∀ t:zaR.Period,
      ‖l.zfv (A.zaj i G ∘ T) ((A.za3 i hG).comp hT) hGO p t-
        l.zfv (A.zaj i F ∘ T) ((A.za3 i hF).comp hT) hFO p t‖ < ε:=by
  obtain ⟨δ,hδ,hclose⟩:=l.zLq
    ((A.za3 i hF).comp hT) hFO hK hKS ε hε
  obtain ⟨D₀,hD₀,hd⟩:=A.zZa i 3
  obtain ⟨D₁,hD₁,hcomp⟩:=zSJ (E:=JP.Space) hT S.isOpen hSc 3
  let ρ:=δ/(D₁*D₀+1)
  have hD:0≤ D₁*D₀:=mul_nonneg (by linarith) hD₀
  have hρ:0 < ρ:=div_pos hδ (by positivity)
  refine ⟨ρ,hρ,?_⟩
  intro G hG hGO hb p hp t
  have hbound:=hd (G-F) (hG.sub hF) ρ hρ.le hb
  have hc:=hcomp (A.zaj i (G-F)) (D₀*ρ)
    (mul_nonneg hD₀ hρ.le) (A.za3 i (hG.sub hF)) hbound
  rw [A.zLS] at hc
  apply hclose _ ((A.za3 i hG).comp hT) hGO _ p hp t
  apply hc.mono_const
  have he:ρ*(D₁*D₀+1)=δ:=div_mul_cancel₀ δ (by positivity)
  nlinarith
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff
namespace SR
namespace FS
open RM zbh za2
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zcd (i:A.centers)
    {T:JP.Base→ JP.Base} (hT:ContDiff ℝ ∞ T) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (z:ℝ) (p:JP.Base)
    (J:zrf) {ε:ℝ} (hε:0 < ε)
    (hclose:‖SV.Loop.zdO (A.zay i F ∘ T) z p - J‖ <
      ε / (‖zc0‖ + 1)):
    ‖zaO (A.zao i T F) z (zac p) - zc0 J‖ < ε:=by
  rw [← A.zNi i hT hF z p,← map_sub]
  calc
    ‖zc0 _‖ ≤ ‖zc0‖ *
        ‖SV.Loop.zdO (A.zay i F ∘ T) z p - J‖ :=
      zc0.le_opNorm _
    _ < (‖zc0‖ + 1) * (ε / (‖zc0‖ + 1)):=by
      have hn:=norm_nonneg zc0
      have hd:0 < ‖zc0‖ + 1:=by positivity
      have he:0 < ε / (‖zc0‖ + 1):=div_pos hε hd
      nlinarith [mul_le_mul_of_nonneg_left hclose.le hn]
    _=ε:=mul_div_cancel₀ ε (by positivity)
end SmoothingAtlas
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
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR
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
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open SM RM zai WE
open JP JP.Perturbation
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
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
end FS
end SR
end
section
open Set Manifold Filter
open scoped ContDiff Manifold Topology
namespace SR
open SM RM zai
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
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
end FS
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace VF
open NF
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
lemma zVa {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n p m:E→ Vec} {t:E→ ℝ} {x:E}
    (hn:ContDiffAt ℝ ∞ n x) (hp:ContDiffAt ℝ ∞ p x) (ht:ContDiffAt ℝ ∞ t x)
    (hnn:n x ⬝ᵥ n x=1) (hnm:n x ⬝ᵥ m x=0)
    (hpm:0 < p x ⬝ᵥ m x) (ht01:t x∈ Icc (0:ℝ) 1):
    ContDiffAt ℝ ∞ (fun y=>first (n y) (normalize (p y)) (t y)) x:=
  zXp hn (zoa hp (zux hpm)) ht
    (zU8 hnn hnm hpm ht01)
end VF
end SR
end
section
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP (Base Expression)
open JP.Perturbation
local instance Xwh:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xwf: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma zPD {ι:Type} [Fintype ι] (i:A.centers)
    (u:ι→ ∀ p:M,CT p):
    A.zbw i (∑ k,u k)= ∑ k,A.zbw i (u k):=by
  classical
  funext x
  by_cases hx:x∈ (chart (i:M)).target
  · simp only [zbw,Function.comp_apply,zhr,localize,
      indicator_of_mem hx,zdm,Finset.sum_apply,map_sum,Finset.smul_sum]
  · simp only [zbw,Function.comp_apply,zhr,localize,
      indicator_of_notMem hx,map_zero,Finset.sum_apply,Finset.sum_const_zero]
end SmoothingAtlas
end FS
end SR
end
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
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma zym {F:M→ V} {s C:ℝ} {q m:ℕ}
    (hs:0 < s) (hs1:s≤ 1) (hC:0≤ C)
    (hb:A.WB s (q+m) C F):A.za1 q m s (C/s^q) F:=
  fun i=>ZQP hs hs1 hC (hb i)
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP JP.Perturbation zae
local instance ZEU:NormedAddCommGroup TF:=inferInstance
local instance:AddCommGroup TF:=
  ZEU.toAddCommGroup
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XrS: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance ZEV (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):AddCommGroup (CT p):=
  (ZEV p).toAddCommGroup
local instance (p:M):NormedSpace ℝ (CT p):=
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
end SmoothingAtlas
end FS
end SR
end
section
open Set
open scoped Topology BigOperators Matrix
namespace SR
namespace RM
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
end RM
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open SM RM zai JP JP.Perturbation
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XrG: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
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
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace SR
namespace FS
open RM zbh JP
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zNh (i:A.centers) {T:JP.Base→ JP.Base}
    (hT:ContDiff ℝ ∞ T) (g:SmoothMetric M):ContDiff ℝ ∞ (A.zbC i T g):=
  ((zBL hT).clm_apply
    ((A.zq3 i g.contMDiff).comp hT)).comp zac.symm.contDiff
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
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace zai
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
end zai
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace za2
open SM RM NF VF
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
end za2
end SR
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open RM SM VF
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
variable {B:SmoothingAtlas M} {ι:Type}
namespace zgf
lemma restrict {curves:ι→ zcb B} {E:Set M}
    {F:M→ Space} {n:zct F} (h:zgf curves E F n)
    {κ:Type} (f:κ→ ι) (hf:Function.Injective f) {E':Set M} (hE:E' ⊆ E):
    zgf (curves ∘ f) E' F n where
  nonzero j p hp:=h.nonzero (f j) p hp
  avoids j p hp:=h.avoids (f j) p hp
  positive j k hjk p hp hj hk:=h.positive (f j) (f k) (fun he=>hjk (hf he)) p (hE hp) hj hk
  crossing j k hjk p hp hj hk:=h.crossing (f j) (f k) (fun he=>hjk (hf he)) p (hE hp) hj hk
end zgf
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
variable {B:SmoothingAtlas M} {ι:Type} [Fintype ι]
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
lemma zyB (curves:ι→ zcb B) {s:Set ι}
    {i j:ι} (hi:i∈ s) (hj:j∈ s) (hij:i≠ j) {p:M}
    (hpi:p∈ (curves i).carrier) (hpj:p∈ (curves j).carrier):
    p∈ zdB curves s:=⟨i,hi,j,hj,hij,hpi,hpj⟩
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open SM RM VF
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
variable {B:SmoothingAtlas M} {ι:Type} [Fintype ι]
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
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open SM RM VF
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
variable {B:SmoothingAtlas M} {ι:Type}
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
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR
open zbh
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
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
namespace SR
namespace zai
open SM
lemma zku (ell:Base) (L:ℝ) (c:Base):
    ContDiff ℝ ∞ (zce ell L c):=
  (zUb ell L).comp (contDiff_id.sub contDiff_const)
end zai
end SR
end
section
namespace SR
namespace zex
open Filter MeasureTheory Set
open scoped ContDiff Manifold Topology
public abbrev Plane:=EuclideanSpace ℝ (Fin 2)
end zex
end SR
end
section
open Set
namespace SR
namespace zai
open SM RM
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
end zai
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold
namespace SR
namespace zai
open SM RM
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma zzk (q p:M) {x:zaS}
    (hx:x∈ (zbL q p).source):
    zbJ (fderiv ℝ (zbL q p) x)≠ 0:=by
  let e:=zbL q p
  exact zkz e.open_source e.open_target
    (zi0 q p) (zJZ q p)
    e.mapsTo (fun y hy=>e.left_inv hy) hx
end zai
end SR
end
section
open Set Filter Metric Manifold
open scoped ContDiff Topology
namespace SR
namespace zai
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
lemma ZBR (c:Base) {r:ℝ} (hr:0 < r):
    interior {x | zcn c x≤ r^2}={x | zcn c x < r^2}:=by
  rw [zSw c hr]
  change interior (Complex.equivRealProdCLM.symm.toHomeomorph ⁻¹' closedBall
    (Complex.equivRealProdCLM.symm c) r)=_
  rw [← Complex.equivRealProdCLM.symm.toHomeomorph.preimage_interior,interior_closedBall _ hr.ne']
  exact (zSv c hr).symm
end zai
end SR
namespace SR
namespace FS
open zai
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M]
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
lemma Znb (q:M) {r:ℝ} (hr:0 < r)
    (hreg:zbU q r ⊆ (ccV q).target):
    interior (closure (zcf q r))=zcf q r:=by
  rw [zyN q hr hreg,Znf q hr hreg]
end FS
end SR
end
section
open Set
open scoped ContDiff Topology
namespace SR
namespace JP
lemma Zd8 (e:OpenPartialHomeomorph Base Base) (x:SM.Base):
    zg7 e x=pI (e (pI.symm x)):=rfl
end JP
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP JP.Perturbation zae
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
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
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
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP JP.Perturbation zbm zaR
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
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
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace SR
namespace FS
open JP JP.Perturbation zbm zaR
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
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
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP JP.Perturbation zbm zaR
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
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
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Matrix Topology
namespace SR
namespace RM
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
end RM
end SR
end
section
open Set Manifold
open scoped ContDiff Topology Manifold
namespace SR
namespace FS
open RM zbh
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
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
end FS
end SR
end
section
open Set
namespace SR
variable {X ι κ:Type} [TopologicalSpace X] [T2Space X] [Fintype ι] [Fintype κ]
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
namespace SR
namespace VF
variable {E F ι:Type}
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
end VF
end SR
end
section
open Set Filter
open scoped ContDiff Matrix Topology
namespace SR
namespace VF
open NF
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
end VF
end SR
end
section
open Set Filter
open scoped ContDiff Matrix Topology
namespace SR
namespace VF
open NF
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
end VF
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace VF
open NF
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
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
end VF
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace VF
open NF
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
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
end VF
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace VF
open NF
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι κ:Type} [Fintype ι] [DecidableEq ι]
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
end VF
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace za2
open SM RM NF VF
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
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
end za2
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace za2
open SM RM NF VF
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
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
end za2
end SR
end
section
open scoped ContDiff Matrix
namespace SR
namespace za2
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
end za2
end SR
end
section
open scoped ContDiff Matrix
namespace SR
namespace za2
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
end za2
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace za2
open SM RM NF VF
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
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
end za2
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace SV
namespace Loop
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
end Loop
end SV
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace SV
namespace Loop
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
end Loop
end SV
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace zai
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
end zai
end SR
end
section
open Set
open scoped ContDiff Topology
namespace SR
namespace FS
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
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP RM SV.Loop
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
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
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace SR
namespace SV
namespace Loop
open JP zaE
lemma ZLB {f g:Base→ Euclidean} {p:Base}
    (h:f=ᶠ[𝓝 p] g):zeC f p=zeC g p:=by
  have hd:(fun q=>fderiv ℝ f q (cvV 1))=ᶠ[𝓝 p]
      (fun q=>fderiv ℝ g q (cvV 1)):=
    h.fderiv.mono (fun _ hh=>congrArg (fun L:Base→L[ℝ] Euclidean=>L (cvV 1)) hh)
  ext k a
  fin_cases k <;> simp only [zeC,h.fderiv_eq,hd.fderiv_eq]
end Loop
end SV
end SR
namespace SR
namespace FS
open JP zbm zaR SV.Loop
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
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
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP JP.Perturbation WE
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
omit [CompactSpace M] in
lemma zBR {H: ∀ x:M,CT x}
    {s C:ℝ} {m:ℕ} (hs:0 < s) (hs1:s≤ 1) (hC:0≤ C)
    (hH:A.TW s m C H):A.TW 1 m (C/s^m) H:=by
  intro i j hj x hx
  simp only [one_pow,one_mul]
  exact ((hH i).zgn hs hj hx).trans (div_le_div_of_nonneg_left hC (pow_pos hs _)
    (pow_le_pow_of_le_one hs.le hs1 hj))
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace RM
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
end RM
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open SM RM zai WE JP.Perturbation
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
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
end FS
end SR
end
section
namespace SR
namespace zgC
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
end zgC
end SR
end
section
namespace SR
namespace zgC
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
end zgC
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold
namespace SR
namespace FS
open JP
variable {M V:Type} [TopologicalSpace M] [ChartedSpace Plane M]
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
end FS
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace JP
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
end JP
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold
namespace SR
namespace FS
open JP WE
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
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
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold NNReal
namespace SR
namespace FS
open JP WE
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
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
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace SR
namespace SV
namespace Loop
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
end Loop
end SV
end SR
namespace SR
namespace FS
open JP zbm zaR SV.Loop
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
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
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP JP.Perturbation RM zgC zaR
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
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Topology Manifold
namespace SR
namespace FS
open RM zbh za2 SV VF
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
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
end FS
end SR
end
section
open Set
open scoped ContDiff Topology
namespace SR
namespace SV
namespace Loop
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
lemma ZpE {X:Type} [TopologicalSpace X]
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
end Loop
end SV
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
end FS
end SR
end
section
open Set Manifold Filter
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open SM RM zai JP JP.Perturbation
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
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
local instance Xge:NormedAddCommGroup TF:=inferInstance
local instance Xgf:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xgc: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xgd: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xgg (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xgh (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open SM RM zai JP JP.Perturbation
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace zaI
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZBa (data:zaI g F) (B:SmoothingAtlas M)
    (houter: ∀ i x,x∈ tsupport (B.weight i)→ B.outer i=ᶠ[𝓝 x] (fun _=>1))
    (hF:ContMDiff pM sM ∞ F) (i:B.centers) {c:ℝ} (hc:0 < c):
    ∃ ρ c₀:ℝ,0 < ρ∧0 < c₀∧
      ∀ (G V:M→ Space),ContMDiff pM sM ∞ G→
        ContMDiff pM sM ∞ V→
      (∀ p,Function.Injective (mfderiv pM sM V p))→
      ∀ b:ℝ,0≤ b→ b < ρ→ B.WB 1 2 b (G-F)→
      (∀ p∈ tsupport (B.weight i),
        c < ‖zak (sC ∘ B.zab i V)
          (pI (chart (i:M) p))‖)→
      (∀ p ∉ tsupport (B.weight i),V=ᶠ[𝓝 p] G)→
      ∀ j x,x∈ (zad (data.A.zan j):Set SM.Base)→
        c₀ < ‖zak (sC ∘ data.A.zab j V) x‖ :=by
  classical
  obtain ⟨ρ,ce,hρ,hce,hextbound⟩:=data.Zig hF
  let K (j:data.A.centers):=tsupport (data.A.weight j) ∩ tsupport (B.weight i)
  have hK (j:data.A.centers):IsCompact (K j):=
    ((isClosed_tsupport _).inter (isClosed_tsupport _)).isCompact
  have hKs (j:data.A.centers):K j ⊆ (ccV (i:M)).source:=by
    intro p hp
    simpa only [zcD,chart_source] using B.weight_support i hp.2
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
  obtain ⟨D,hD,hchange⟩:=B.zti (V:=Space) data.A 2
  have hDp:0 < D+1:=by positivity
  refine ⟨ρ/(D+1),min ce (c/C₀),div_pos hρ hDp,lt_min hce (div_pos hc hC₀),?_⟩
  intro G V hG hV hI b hb hbρ hclose hlocal hexterior j x hx
  have hDb:D*b < ρ:=by
    have hh:=(lt_div_iff₀ hDp).mp hbρ
    nlinarith
  have hcloseA:=hchange (G-F) 1 b zero_lt_one le_rfl hb (hG.sub hF) hclose
  obtain ⟨y,⟨p,hp,rfl⟩,rfl⟩:=hx
  have hpoint (k:M):
      ccV (k:M) p=pI (chart (k:M) p):=by
    rw [zuL]
    rfl
  by_cases hpi:p∈ tsupport (B.weight i)
  · have hxi:ccV (j:M) p∈ zeA (j:M):=by
      rw [← zjr]
      exact (ccV (j:M)).map_source (by
        simpa only [zcD,chart_source] using data.A.weight_support j hp)
    have hcmp:=hcompare j V hV p ⟨hp,hpi⟩
      (ztL hV hI (j:M) hxi)
    have hei:=(zg8
      (B.zki V i (houter i) hpi)).eq_of_nhds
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
    exact (min_le_left _ _).trans_lt (hextbound G hG (D*b) (mul_nonneg hD hb) hDb hcloseA j _
      ⟨chart (j:M) p,⟨p,hp,rfl⟩,rfl⟩)
end zaI
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP JP.Perturbation zbm zaR WE
local instance Xno:NormedAddCommGroup TF:=inferInstance
local instance Xnp:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xnm: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
open zgC
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZBc (data:zaI g F) (A₀:SmoothingAtlas M)
    (houter: ∀ i x,x∈ tsupport (A₀.weight i)→ A₀.outer i=ᶠ[𝓝 x] (fun _=>1))
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (i:A₀.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    (hcover:(A₀.zan i:Set JP.Base) ⊆ e.source)
    {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
    {a:JP.Base→ ℝ} (ha:ContDiff ℝ ∞ a) (hamp:l.zdG a)
    (S:TopologicalSpace.Opens JP.Base)
    (hSc:IsCompact (closure (S:Set JP.Base))) (hTS:MapsTo e e.source S)
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (hFQ:MapsTo (lowJet (A₀.zaj i F ∘ e.symm)) S Q)
    (K:Set JP.Base) (hK:IsCompact K) (hKS:K ⊆ S)
    (hKA:e.symm '' K ⊆ (A₀.zan i:Set JP.Base))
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
        A₀.WB 1 3 (L*z^u) (G-F)∧
        (∀ m,A₀.za1 2 m (z^b) (P m) G)∧
        A₀.WB z R Cv V∧
        A₀.WB 1 0 V₀ V∧
        A₀.za1 2 R z (Cv/z^2) V∧
        A₀.TW 1 R (C*z^N)
          (zaA V-(g.inner+A₀.zaL A₀.zap i
            (fun y=>zaU (zcP e χ (fun q=> ![a q^2,0,0]) y))))∧
        (∀ p,Function.Injective (mfderiv pM sM V p))∧
        (∀ p,∃ v w:SM.Base,
          RM.zaf (zaG V p) v w (zbd p)≠ 0)∧
        (∀ j x,x∈ (zad (data.A.zan j):Set SM.Base)→
          cB < ‖RM.zak (sC ∘ data.A.zab j V) x‖)∧
        (∀ p∈ (S:Set JP.Base) ∩ e.target,
          let H:=SV.Loop.zeC (A₀.zay i V ∘ e.symm) p
          NF.gramDet (H 0) (H 1)≠ 0∧
            c < ‖RM.zaQ (H 0) (H 1) (H 2)‖)∧
        (∀ p ∉ tsupport (A₀.weight i),V=ᶠ[𝓝 p] G)∧
        (∀ p ∉ A₀.zev i e K,V=ᶠ[𝓝 p] G)∧
        ∃ hGs:ContMDiff pM sM ∞ G,
        ∃ hGO:MapsTo (lowJet (A₀.zaj i G ∘ e.symm)) S O,
          ∀ p∈ (S:Set JP.Base) ∩ e.target,
            let geom:=l.geometry (A₀.zaj i G ∘ e.symm)
              ((A₀.za3 i hGs).comp hi) hGO
            let t:Period:=((ℓ p/z:ℝ):Period)
            ‖SV.Loop.zdO
                (A₀.zay i V ∘ e.symm) z p-
              ![geom.longitudinal.val p t,geom.Y p,geom.C p,
                (geom.longitudinal.slow (cvV 1)).val p t,geom.V.angle.val p t]‖ ≤
              Dp*z/(z^b)^lp:=by
  obtain ⟨ρ,Q',hρ,hQ',hQ'O,hnear⟩:=A₀.ZaE i hF hi
    S.isOpen hSc hQ O.isOpen hQO hFQ
  obtain ⟨ε,c,hε,hc,hnallOrders⟩:=l.zH0 (S:=S)
    hQ' hQ'O ℓ hℓx hℓy
  obtain ⟨Dt,hDt,htransport⟩:=A₀.Zcx i e he hi hcover
  have hcLocal:0 < c/Dt:=div_pos hc hDt
  obtain ⟨ρg,hρg,hgeometry⟩:=data.ZBf A₀ houter hF i
  obtain ⟨ρB,cB,hρB,hcB,hmargin⟩:=data.ZBa A₀ houter hF i hcLocal
  obtain ⟨V₀,hV₀,hF₀⟩:=A₀.zp7 2 0 hF
  refine ⟨c,cB,V₀+1,hc,hcB,by positivity,?_⟩
  intro R N
  obtain ⟨Pol,hPol,lm,hconstruct⟩:=A₀.ZgT i e he hi hχ hχc hχs
    l ha hamp S hTS hQ' hQ'O (N+(R+2)) ℓ hℓx hℓy
  obtain ⟨ln,hnb⟩:=hnallOrders (N+(R+2))
  obtain ⟨lp,hpb⟩:=l.zQe (S:=S) hQ' hQ'O
    (N+(R+2)) ℓ hℓx hℓy
  let loss:=max (max lm ln) lp
  have hcap:0 < 1/(1+(loss:ℝ)):=by positivity
  have hPol':=zKk hχ (zHk hPol he hi)
  obtain ⟨b,u,η,L,C,P,hb,hb16,hbl,hu,hη,hη1,hL,hC,hP,hmean⟩:=
    data.ZKi A₀ (A₀.zhy i
      (zlS χ (zk4 Pol e e.symm)))
      (A₀.zuQ i hPol') hF hmetric (R+2) (N+(R+2))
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
  obtain ⟨_,B,_,hB,hprofiles⟩:=A₀.ZaD i hi S.isOpen hSc P hP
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
  have hGQ:MapsTo (lowJet (A₀.zaj i G ∘ e.symm)) S Q':=
    hnear G hG (fun j=>((hclose j).zaH (by omega)).mono_const
      (hsmall z hz (hzη.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).le)
  have hGv: ∀ p∈ S,p ∉ K→ ∀ t,
      l.velocity (lowJet (A₀.zaj i G ∘ e.symm) p,t)=
        SV.normal (lowJet (A₀.zaj i G ∘ e.symm) p):=by
    intro p hp hpK t
    exact hv _ (hQ'O (hGQ hp)) (by simpa only [zqq] using hpK) t
  obtain ⟨U,hzero,hUs,hrep,hinit,hVs,herror⟩:=hprimitive G hG hGQ K hK hKS hKA hone hGv
  let V:=A₀.zir i G e χ U ℓ (N+(R+2)+1) z
  have hjet:=(hprofiles G hG ⟨z^b,hs.le⟩ hs hs1 hmap).2 ((R+2)+(2*(N+(R+2)+1)+1))
  have hsolved:A₀.TW z (R+2) (C*z^(N+(R+2)))
      (A₀.zcK (A₀.zhy i
        (zlS χ (zk4 Pol e e.symm))) z G-g.inner):=
    fun j=>(hmean j).zdg hz.le hz1
  have herr:=(herror (z^b) z hz hzs hs1 hjet).2 g.inner g.contMDiff (C*z^(N+(R+2))) hsolved
  have htot:0≤ C*z^(N+(R+2))+D*z^(N+(R+2)+1)/(z^b)^lm:=by positivity
  have hfinal:=A₀.zBR hz hz1 htot herr
  have hincrement:=(herror (z^b) z hz hzs hs1 hjet).1
  have hsmallinc:Dmap*z/(z^b)^lm≤ Dmap:=by
    apply (div_le_iff₀ (pow_pos hs _)).mpr
    exact mul_le_mul_of_nonneg_left (zGG hz hz1 hb hblm) hDmap
  have hGweighted:=A₀.zHN hz.le hzs hs1 (hmap R)
  have hincweighted:A₀.WB z R Dmap (V-G):=
    fun j=>((hincrement j).zaH (by omega)).mono_const hsmallinc
  have hVweighted:=A₀.zhE hG ((hVs z).sub hG) hz.le hGweighted hincweighted
  have hvadd:G+(V-G)=V:=by abel
  change A₀.WB z R (P R+Dmap) (G+(V-G)) at hVweighted
  rw [hvadd] at hVweighted
  have hVweighted':A₀.WB z R (P 0+P R+Dmap) V:=
    fun j=>(hVweighted j).mono_const (by linarith [hP 0])
  have hshift:=A₀.zym (q:=2) (m:=R) hz hz1
    (show 0≤ Dmap*z/(z^b)^lm by positivity)
    (show A₀.WB z (2+R) (Dmap*z/(z^b)^lm) (V-G) from by
      simpa only [V,Nat.add_comm R 2] using hincrement)
  have hshift':A₀.za1 2 R z (Dmap/z^2) (V-G):=by
    intro j k hk x
    exact (hshift j k hk x).trans (div_le_div_of_nonneg_right hsmallinc (sq_nonneg z))
  have hvmap:=A₀.zxK hG ((hVs z).sub hG)
    (hmap 0) (hmap R) hshift' hs hz.le hzs (hP 0) (hP R)
  change A₀.za1 2 R z (P 0+(z/(z^b))*P R+Dmap/z^2) (G+(V-G)) at hvmap
  rw [hvadd] at hvmap
  have hvmap':A₀.za1 2 R z ((P 0+P R+Dmap)/z^2) V:=by
    intro j k hk x
    exact (hvmap j k hk x).trans (zFY hz hz1 hzs (hP 0) (hP R) hDmap)
  have hnall: ∀ p∈ (S:Set JP.Base) ∩ e.target,
      let H:=SV.Loop.zeC (A₀.zay i V ∘ e.symm) p
      NF.gramDet (H 0) (H 1)≠ 0∧c < ‖RM.zaQ (H 0) (H 1) (H 2)‖ :=by
    intro p hp
    have heq:=A₀.ZbZ i G e hi hχs U hK hKA hzero hone ℓ
      (N+(R+2)+1) z hp.2
    change NF.gramDet _ _≠ 0∧c < ‖_‖
    rw [show SV.Loop.zeC (A₀.zay i V ∘ e.symm) p=
      SV.Loop.zeC
        (zbp (A₀.zay i G ∘ e.symm) U ℓ (N+(R+2)+1) z) p from heq]
    have hh:=hnormal (A₀.zaj i G ∘ e.symm) ((A₀.za3 i hG).comp hi)
      hGQ (z^b) z hz hzs hs1
      ((hprofiles G hG ⟨z^b,hs.le⟩ hs hs1 hmap).2 ((2*(N+(R+2))+2)+2))
      (hnsmall z hz (hzη.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
      U hUs hrep hinit p hp.1
    have heuc:(fun q=>zaE.toEuclidean ((A₀.zaj i G ∘ e.symm) q))=
      A₀.zay i G ∘ e.symm:=by
      funext q
      exact sC.symm_apply_apply _
    rw [heuc] at hh
    exact hh
  have hext: ∀ p ∉ tsupport (A₀.weight i),V=ᶠ[𝓝 p] G:=by
    intro p hp
    exact A₀.ZbV i G e hi hχs U hK hKA hzero ℓ (N+(R+2)+1) z hp
  have hextK: ∀ p ∉ A₀.zev i e K,V=ᶠ[𝓝 p] G:=by
    intro p hp
    exact A₀.ZbW i G e hi hχs U hK hzero ℓ
      (N+(R+2)+1) z hp
  have hlocal: ∀ p∈ tsupport (A₀.weight i),
      Function.Injective (fderiv ℝ (sC ∘ A₀.zab i V)
        (pI (chart (i:M) p)))∧
      c/Dt < ‖RM.zak (sC ∘ A₀.zab i V)
        (pI (chart (i:M) p))‖ :=by
    intro p hp
    have hx:chart (i:M) p∈ (A₀.zan i:Set JP.Base):=⟨p,hp,rfl⟩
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
  have hFzero:A₀.WB 1 0 V₀ F:=by
    intro j k hk x hx
    have hk0:k=0:=by omega
    subst k
    simpa only [one_pow,one_mul,iteratedFDerivWithin_univ] using hF₀ j 0 (by omega) x
  have hslow0:A₀.WB 1 0 (1/2) (G-F):=fun j=>
    ((hclose j).zaH (Nat.zero_le _)).mono_const (hslowzero z hz hzs0).le
  have hinc0:A₀.WB 1 0 (1/2) (V-G):=by
    intro j k hk x hx
    have hk0:k=0:=by omega
    subst k
    have hh:=hincrement j 0 (by omega) x hx
    simp only [pow_zero,one_mul] at hh ⊢
    exact hh.trans (hinczero z hz hzv0).le
  have hsum0:=A₀.zhE hF (hG.sub hF) zero_le_one hFzero hslow0
  have hsum1:=A₀.zhE (hF.add (hG.sub hF)) ((hVs z).sub hG)
    zero_le_one hsum0 hinc0
  have hVzero:A₀.WB 1 0 (V₀+1) V:=by
    change A₀.WB 1 0 (V₀+1/2+1/2) (F+(G-F)+(V-G)) at hsum1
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
      (A₀.zay i V ∘ e.symm) z p - _‖ ≤ _
    rw [show SV.Loop.zdO
        (A₀.zay i V ∘ e.symm) z p=
        SV.Loop.zdO
          (zbp (A₀.zay i G ∘ e.symm) U ℓ (N+(R+2)+1) z) z p from
      A₀.ZbY i G e hi hχs U hK hKA hzero hone ℓ
        (N+(R+2)+1) z hp.2]
    have hh:=hprofile (A₀.zaj i G ∘ e.symm)
      ((A₀.za3 i hG).comp hi) hGQ (z^b) z hz hzs hs1
      ((hprofiles G hG ⟨z^b,hs.le⟩ hs hs1 hmap).2 ((2*(N+(R+2))+2)+2))
      U hUs hrep hinit p hp.1
    have heuc:(fun q=>zaE.toEuclidean ((A₀.zaj i G ∘ e.symm) q))=
        A₀.zay i G ∘ e.symm:=by
      funext q
      exact sC.symm_apply_apply _
    rw [heuc] at hh
    exact hh
end zaI
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP JP.Perturbation RM zgC zaR
local instance Xni:NormedAddCommGroup TF:=inferInstance
local instance Xnj:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xng: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZBb (data:zaI g F) (A₀:SmoothingAtlas M)
    (houter: ∀ i x,x∈ tsupport (A₀.weight i)→ A₀.outer i=ᶠ[𝓝 x] (fun _=>1))
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (i:A₀.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    (hcover:(A₀.zan i:Set JP.Base) ⊆ e.source)
    {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
    {a:JP.Base→ ℝ} (ha:ContDiff ℝ ∞ a) (hamp:l.zdG a)
    (S:TopologicalSpace.Opens JP.Base)
    (hSc:IsCompact (closure (S:Set JP.Base))) (hTS:MapsTo e e.source S)
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (hFQ:MapsTo (lowJet (A₀.zaj i F ∘ e.symm)) S Q)
    (K:Set JP.Base) (hK:IsCompact K) (hKS:K ⊆ S)
    (hKA:e.symm '' K ⊆ (A₀.zan i:Set JP.Base))
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (hv: ∀ J∈ O,zdJ J ∉ K→ ∀ t,l.velocity (J,t)=SV.normal J)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0)
    (h:SmoothMetric M)
    (htarget:h.inner=g.inner + A₀.zaL A₀.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![a q^2,0,0]) y))):
    ∃ V₀ R₁ c₁ c₂:ℝ,0≤ V₀∧0 < R₁∧0 < c₁∧0 < c₂∧ ∀ ε:ℝ,0 < ε→
      data.A.ztn h R₁ c₁ c₂ V₀
        (A₀.zvD F i e hi l S ℓ K ε):=by
  obtain ⟨ρ,R₁,c₁,hρ,hR₁,hc₁,hjet⟩:=data.A.Zaj h
  obtain ⟨c,c₂,V₀,hc,hc₂,hV₀,hfamilies⟩:=data.ZBc
    A₀ houter hF hmetric i e he hi hχ hχc hχs hcover l ha hamp S hSc hTS
    hQ hQO hFQ K hK hKS hKA hone hv ℓ hℓx hℓy
  obtain ⟨D₀,hD₀,hd₀⟩:=A₀.zti (V:=Space) data.A 0
  obtain ⟨Dw,hDw,hdw⟩:=A₀.zti (V:=Space) data.A 442
  obtain ⟨Ds,hDs,hds⟩:=A₀.ZfB (V:=Space) data.A 2 440
  obtain ⟨Dt,hDt,hdt⟩:=A₀.zx2 data.A 440
  refine ⟨D₀*V₀,R₁,c₁,c₂,mul_nonneg hD₀ hV₀,hR₁,hc₁,hc₂,?_⟩
  intro ε hε N
  obtain ⟨lp,b,u,η,L,C,Cv,Dp,P,hb,_,hu,hη,hη1,hL,hC,hCv,_,hblp,hP,hfamily⟩:=
    hfamilies 442 (N+1)
  obtain ⟨η₀,hη₀,_,hsmall⟩:=zbr.zdK (Dt*C) (N+1) ρ
    (by positivity) hρ
  obtain ⟨ηs,hηs,_,hslow⟩:=zbr.zdK L u ε hu hε
  obtain ⟨ηp,hηp,_,hprofile⟩:=zqG hb hblp hε Dp
  refine ⟨min η (min η₀ (min ηs ηp)),Dt*C,(Dw+Ds)*Cv,
    lt_min hη (lt_min hη₀ (lt_min hηs hηp)),mul_nonneg hDt hC,mul_nonneg (add_nonneg hDw hDs) hCv,?_⟩
  intro z hz hzη
  have hzbase:=hzη.trans_le (min_le_left _ _)
  have hzother:=hzη.trans_le (min_le_right _ _)
  have hzmetric:=hzother.trans_le (min_le_left _ _)
  have hzprofiles:=hzother.trans_le (min_le_right _ _)
  have hzslow:=hzprofiles.trans_le (min_le_left _ _)
  have hzprofile:=hzprofiles.trans_le (min_le_right _ _)
  obtain ⟨G,V,hG,hV,hclose,hmap,hweighted,hzeroV,hshift,herror,hI,hB,hBmargin,hN,hext,hextK,hGs,hGO,hprof⟩:=
    hfamily z hz hzbase
  have herr₀:A₀.TW 1 440 (C*z^(N+1)) (zaA V-h.inner):=by
    rw [htarget]
    exact fun j=>(herror j).zaH (by omega)
  have hz1:=hzbase.le.trans hη1
  have herr:data.A.TW 1 440 ((Dt*C)*z^(N+1)) (zaA V-h.inner):=by
    have hh:=hdt _ 1 (C*z^(N+1)) zero_lt_one le_rfl (by positivity)
      ((A₀.zgL hV).sub_section h.contMDiff) herr₀
    simpa only [mul_assoc] using hh
  have hexp:(N:ℝ)+1=((N+1:ℕ):ℝ):=by norm_num
  have hjet':=hjet V hV ((Dt*C)*z^(N+1)) (by positivity)
    (by simpa only [hexp,Real.rpow_natCast] using hsmall z hz hzmetric)
    (fun j=>(herr j).zaH (by omega))
  have hzeroA:=hd₀ V 1 V₀ zero_lt_one le_rfl hV₀ hV hzeroV
  have hwA:data.A.WB z 442 ((Dw+Ds)*Cv) V:=by
    have hh:=hdw V z Cv hz hz1 hCv hV hweighted
    exact fun j=>(hh j).mono_const (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hDs) hCv)
  have hsA:data.A.za1 2 440 z (((Dw+Ds)*Cv)/z^2) V:=by
    have hh:=hds V z (Cv/z^2) hz hz1 (by positivity) hV
      (fun j k hk x=>hshift j k (by omega) x)
    intro j k hk x
    apply (hh j k hk x).trans
    have heq:Ds*(Cv/z^2)=(Ds*Cv)/z^2:=by ring
    rw [heq]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hDw) hCv) (sq_nonneg z)
  refine ⟨V,hV,?_,hzeroA,hwA,hsA,herr,?_⟩
  · refine ⟨G,hGs,hGO,?_,?_,hext,hextK⟩
    · exact fun j=>(hclose j).mono_const (hslow z hz hzslow).le
    · intro p hp
      exact (hprof p hp).trans (hprofile z hz hzprofile).le
  · intro j x hx
    exact ⟨(hjet' j x hx).1,(hjet' j x hx).2,(hBmargin j x hx).le⟩
end zaI
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP JP.Perturbation RM
local instance Xm6:NormedAddCommGroup TF:=inferInstance
local instance Xm7:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xm4: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZA4 [T2Space M] (data:zaI g F) (A₀:SmoothingAtlas M)
    (houter: ∀ i x,x∈ tsupport (A₀.weight i)→ A₀.outer i=ᶠ[𝓝 x] (fun _=>1))
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (i:A₀.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    (hcover:(A₀.zan i:Set JP.Base) ⊆ e.source)
    {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
    {a:JP.Base→ ℝ} (ha:ContDiff ℝ ∞ a) (hamp:l.zdG a)
    (S:TopologicalSpace.Opens JP.Base)
    (hSc:IsCompact (closure (S:Set JP.Base))) (hTS:MapsTo e e.source S)
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (hFQ:MapsTo (lowJet (A₀.zaj i F ∘ e.symm)) S Q)
    (K:Set JP.Base) (hK:IsCompact K) (hKS:K ⊆ S)
    (hKA:e.symm '' K ⊆ (A₀.zan i:Set JP.Base))
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (hv: ∀ J∈ O,zdJ J ∉ K→ ∀ t,l.velocity (J,t)=SV.normal J)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0)
    (h:SmoothMetric M)
    (htarget:h.inner=g.inner + A₀.zaL A₀.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![a q^2,0,0]) y))):
    ∀ ε:ℝ,0 < ε→ ∀ ζ:ℝ,0 < ζ→
    ∃ z:ℝ,0 < z∧z < ζ∧z≤ 1∧ ∃ V G:M→ Space,
      ContMDiff pM sM ∞ V∧
      A₀.zvD F i e hi l S ℓ K ε z V∧
      IsSmoothIsometricImmersion M h G∧Nonempty (zaI h G)∧
      A₀.WB 1 2 (z^8) (G-V):=by
  obtain ⟨V₀,R,c,b,hV₀,hR,hc,hb,hfamily⟩:=data.ZBb
    A₀ houter hF hmetric i e he hi hχ hχc hχs hcover l ha hamp S hSc hTS
    hQ hQO hFQ K hK hKS hKA hone hv ℓ hℓx hℓy h htarget
  intro ε hε ζ hζ
  exact data.A.ZvP A₀ h data.outer_locally_one R c b V₀ hc hb hV₀
    (A₀.zvD F i e hi l S ℓ K ε) (hfamily ε hε) ζ hζ
end zaI
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP JP.Perturbation RM zaR
local instance XmU:NormedAddCommGroup TF:=inferInstance
local instance XmV:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XmS: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZA2 [T2Space M] (data:zaI g F) (A₀:SmoothingAtlas M)
    (houter: ∀ i x,x∈ tsupport (A₀.weight i)→ A₀.outer i=ᶠ[𝓝 x] (fun _=>1))
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (i:A₀.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    (hcover:(A₀.zan i:Set JP.Base) ⊆ e.source)
    {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
    {a:JP.Base→ ℝ} (ha:ContDiff ℝ ∞ a) (hamp:l.zdG a)
    (S:TopologicalSpace.Opens JP.Base)
    (hSc:IsCompact (closure (S:Set JP.Base))) (hTS:MapsTo e e.source S)
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (hFQ:MapsTo (lowJet (A₀.zaj i F ∘ e.symm)) S Q)
    (K:Set JP.Base) (hK:IsCompact K) (hKS:K ⊆ S)
    (hKA:e.symm '' K ⊆ (A₀.zan i:Set JP.Base))
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (hv: ∀ J∈ O,zdJ J ∉ K→ ∀ t,l.velocity (J,t)=SV.normal J)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0)
    (h:SmoothMetric M)
    (htarget:h.inner=g.inner + A₀.zaL A₀.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![a q^2,0,0]) y))):
    ∀ ε:ℝ,0 < ε→ ∀ ζ:ℝ,0 < ζ→
    ∃ z:ℝ,0 < z∧z < ζ∧z≤ 1∧ ∃ W:M→ Space,
      IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W)∧
      ∃ G:M→ Space,∃ hG:ContMDiff pM sM ∞ G,
      ∃ hGO:MapsTo (lowJet (A₀.zaj i G ∘ e.symm)) S O,
      A₀.WB 1 3 ε (G-F)∧
      (∀ p∈ (S:Set JP.Base) ∩ e.target,
        let geom:=l.geometry (A₀.zaj i G ∘ e.symm) ((A₀.za3 i hG).comp hi) hGO
        let t:Period:=((ℓ p/z:ℝ):Period)
        ‖SV.Loop.zdO (A₀.zay i W ∘ e.symm) z p-
          ![geom.longitudinal.val p t,geom.Y p,geom.C p,
            (geom.longitudinal.slow (cvV 1)).val p t,geom.V.angle.val p t]‖ ≤ ε)∧
      ∃ V:M→ Space,ContMDiff pM sM ∞ V∧
        A₀.WB 1 2 (z^8) (W-V)∧
        (∀ p ∉ tsupport (A₀.weight i),V=ᶠ[𝓝 p] G)∧
        ∀ p ∉ A₀.zev i e K,V=ᶠ[𝓝 p] G:=by
  have hall:=data.ZA4 A₀ houter hF hmetric i e he hi hχ hχc hχs hcover
    l ha hamp S hSc hTS hQ hQO hFQ K hK hKS hKA hone hv ℓ hℓx hℓy h htarget
  obtain ⟨D,hD,hprofile⟩:=A₀.zNp i hi S.isOpen hSc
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
      (SV.Loop.zdO (A₀.zay i W ∘ e.symm) z p)
      (SV.Loop.zdO (A₀.zay i V ∘ e.symm) z p)
      (![((l.geometry (A₀.zaj i G ∘ e.symm) ((A₀.za3 i hG).comp hi) hGO).longitudinal.val p
          ((ℓ p/z:ℝ):Period)),
        (l.geometry (A₀.zaj i G ∘ e.symm) ((A₀.za3 i hG).comp hi) hGO).Y p,
        (l.geometry (A₀.zaj i G ∘ e.symm) ((A₀.za3 i hG).comp hi) hGO).C p,
        ((l.geometry (A₀.zaj i G ∘ e.symm) ((A₀.za3 i hG).comp hi) hGO).longitudinal.slow
          (cvV 1)).val p ((ℓ p/z:ℝ):Period),
        (l.geometry (A₀.zaj i G ∘ e.symm) ((A₀.za3 i hG).comp hi) hGO).V.angle.val p
          ((ℓ p/z:ℝ):Period)])
    simp only [dist_eq_norm] at htriangle
    exact htriangle.trans ((add_le_add (hcorrection p hp.1) (hprof p hp)).trans (by linarith))
end zaI
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP JP.Perturbation RM zaR
local instance Xm0:NormedAddCommGroup TF:=inferInstance
local instance Xm1:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XmY: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZA3 [T2Space M] (data:zaI g F) (A₀:SmoothingAtlas M)
    (houter: ∀ i x,x∈ tsupport (A₀.weight i)→ A₀.outer i=ᶠ[𝓝 x] (fun _=>1))
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (i:A₀.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    (hcover:(A₀.zan i:Set JP.Base) ⊆ e.source)
    {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
    {a:JP.Base→ ℝ} (ha:ContDiff ℝ ∞ a) (hamp:l.zdG a)
    (S:TopologicalSpace.Opens JP.Base)
    (hSc:IsCompact (closure (S:Set JP.Base))) (hTS:MapsTo e e.source S)
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (hFQ:MapsTo (lowJet (A₀.zaj i F ∘ e.symm)) S Q)
    (K:Set JP.Base) (hK:IsCompact K) (hKS:K ⊆ S)
    (hKA:e.symm '' K ⊆ (A₀.zan i:Set JP.Base))
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (hv: ∀ J∈ O,zdJ J ∉ K→ ∀ t,l.velocity (J,t)=SV.normal J)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0)
    (h:SmoothMetric M)
    (htarget:h.inner=g.inner + A₀.zaL A₀.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![a q^2,0,0]) y)))
    {C:Set JP.Base} (hC:IsCompact C)
    (hCS:C ⊆ (S:Set JP.Base) ∩ e.target):
    ∀ ε:ℝ,0 < ε→ ∀ ζ:ℝ,0 < ζ→
    ∃ z:ℝ,0 < z∧z < ζ∧z≤ 1∧ ∃ W:M→ Space,
      IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W)∧
      (∀ p∈ C,
        ‖SV.Loop.zdO (A₀.zay i W ∘ e.symm) z p-
          l.zfv (A₀.zaj i F ∘ e.symm) ((A₀.za3 i hF).comp hi)
            (fun _ hp=>hQO (hFQ hp)) p ((ℓ p/z:ℝ):Period)‖ < ε)∧
      ∃ G:M→ Space,∃ _hG:ContMDiff pM sM ∞ G,
        A₀.WB 1 3 ε (G-F)∧
        ∃ V:M→ Space,ContMDiff pM sM ∞ V∧
          A₀.WB 1 2 (z^8) (W-V)∧
          (∀ p ∉ tsupport (A₀.weight i),V=ᶠ[𝓝 p] G)∧
        ∀ p ∉ A₀.zev i e K,V=ᶠ[𝓝 p] G:=by
  have hall:=data.ZA2 A₀ houter hF hmetric i e he hi hχ hχc hχs hcover
    l ha hamp S hSc hTS hQ hQO hFQ K hK hKS hKA hone hv ℓ hℓx hℓy h htarget
  intro ε hε ζ hζ
  obtain ⟨ρ,hρ,hstable⟩:=A₀.Zcu i hF hi l hSc
    (fun _ hp=>hQO (hFQ hp)) hC (fun _ hp=>(hCS hp).1) (ε/2) (half_pos hε)
  obtain ⟨z,hz,hzζ,hz1,W,hW,hgeometry,G,hG,hGO,hslow,hprofile,V,hV,hcorrection,hexterior⟩:=
    hall (min (ε/2) ρ) (lt_min (half_pos hε) hρ) ζ hζ
  have hslowρ:A₀.WB 1 3 ρ (G-F):=
    fun j=>(hslow j).mono_const (min_le_right _ _)
  refine ⟨z,hz,hzζ,hz1,W,hW,hgeometry,?_,G,hG,?_,V,hV,hcorrection,hexterior⟩
  · intro p hp
    have hfirst:
        ‖SV.Loop.zdO (A₀.zay i W ∘ e.symm) z p-
          l.zfv (A₀.zaj i G ∘ e.symm) ((A₀.za3 i hG).comp hi)
            hGO p ((ℓ p/z:ℝ):Period)‖ ≤ ε/2:=
      (hprofile p (hCS hp)).trans (min_le_left _ _)
    have hsecond:=hstable G hG hGO hslowρ p hp ((ℓ p/z:ℝ):Period)
    have htriangle:=dist_triangle
      (SV.Loop.zdO (A₀.zay i W ∘ e.symm) z p)
      (l.zfv (A₀.zaj i G ∘ e.symm) ((A₀.za3 i hG).comp hi)
        hGO p ((ℓ p/z:ℝ):Period))
      (l.zfv (A₀.zaj i F ∘ e.symm) ((A₀.za3 i hF).comp hi)
        (fun _ hp=>hQO (hFQ hp)) p ((ℓ p/z:ℝ):Period))
    simp only [dist_eq_norm] at htriangle
    linarith
  · exact fun j=>(hslow j).mono_const ((min_le_left _ _).trans (by linarith))
end zaI
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP JP.Perturbation RM zaR za2
local instance XnZ:NormedAddCommGroup TF:=inferInstance
local instance Xn0:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XnX: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZA1 [T2Space M] (data:zaI g F) (A₀:SmoothingAtlas M)
    (houter: ∀ i x,x∈ tsupport (A₀.weight i)→ A₀.outer i=ᶠ[𝓝 x] (fun _=>1))
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (i:A₀.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    (hcover:(A₀.zan i:Set JP.Base) ⊆ e.source)
    {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
    {a:JP.Base→ ℝ} (ha:ContDiff ℝ ∞ a) (hamp:l.zdG a)
    (S:TopologicalSpace.Opens JP.Base)
    (hSc:IsCompact (closure (S:Set JP.Base))) (hTS:MapsTo e e.source S)
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (hFQ:MapsTo (lowJet (A₀.zaj i F ∘ e.symm)) S Q)
    (K:Set JP.Base) (hK:IsCompact K) (hKS:K ⊆ S)
    (hKA:e.symm '' K ⊆ (A₀.zan i:Set JP.Base))
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (hv: ∀ J∈ O,zdJ J ∉ K→ ∀ t,l.velocity (J,t)=SV.normal J)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0)
    (h:SmoothMetric M)
    (htarget:h.inner=g.inner + A₀.zaL A₀.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![a q^2,0,0]) y)))
    {C:Set JP.Base} (hC:IsCompact C)
    (hCS:C ⊆ (S:Set JP.Base) ∩ e.target):
    ∀ ε:ℝ,0 < ε→ ∀ ζ:ℝ,0 < ζ→
    ∃ z:ℝ,0 < z∧z < ζ∧z≤ 1∧ ∃ W:M→ Space,
      IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W)∧
      (∀ p∈ C,
        ‖zaO (A₀.zao i e.symm W) z (zbh.zac p)-
          zc0 (l.zfv (A₀.zaj i F ∘ e.symm)
            ((A₀.za3 i hF).comp hi)
            (fun _ hp=>hQO (hFQ hp)) p ((ℓ p/z:ℝ):Period))‖ < ε)∧
      ∃ G:M→ Space,∃ _hG:ContMDiff pM sM ∞ G,
        A₀.WB 1 3 ε (G-F)∧
        ∃ V:M→ Space,ContMDiff pM sM ∞ V∧
          A₀.WB 1 2 (z^8) (W-V)∧
          (∀ p ∉ tsupport (A₀.weight i),V=ᶠ[𝓝 p] G)∧
        ∀ p ∉ A₀.zev i e K,V=ᶠ[𝓝 p] G:=by
  have hall:=data.ZA3 A₀ houter hF hmetric i e he hi hχ hχc hχs hcover
    l ha hamp S hSc hTS hQ hQO hFQ K hK hKS hKA hone hv ℓ hℓx hℓy h htarget hC hCS
  intro ε hε ζ hζ
  let δ:=ε/(‖zc0‖+1)
  have hδ:0 < δ:=div_pos hε (by positivity)
  obtain ⟨z,hz,hzζ,hz1,W,hW,hgeometry,hprofiles,G,hG,hslow,V,hV,hcorrection,hext⟩:=
    hall δ hδ ζ hζ
  refine ⟨z,hz,hzζ,hz1,W,hW,hgeometry,?_,G,hG,?_,V,hV,hcorrection,hext⟩
  · intro p hp
    exact A₀.Zcd i hi hW.1 z p _ hε (hprofiles p hp)
  · exact fun j=>(hslow j).mono_const (div_le_self hε.le (by linarith [norm_nonneg zc0]))
end zaI
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP JP.Perturbation RM zaR za2
local instance XnT:NormedAddCommGroup TF:=inferInstance
local instance XnU:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XnR: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
open zbh SV VF
variable {g:SmoothMetric M} {F:M→ Space}
lemma zYx [T2Space M] (data:zaI g F) (A₀:SmoothingAtlas M)
    (houter: ∀ i x,x∈ tsupport (A₀.weight i)→ A₀.outer i=ᶠ[𝓝 x] (fun _=>1))
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (i:A₀.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    (hcover:(A₀.zan i:Set JP.Base) ⊆ e.source)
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
    (hFQ:MapsTo (lowJet (A₀.zaj i F ∘ e.symm)) S Q)
    (K:Set JP.Base) (hK:IsCompact K) (hKS:K ⊆ S)
    (hKA:e.symm '' K ⊆ (A₀.zan i:Set JP.Base))
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (hv: ∀ J∈ O,zdJ J ∉ K→ ∀ t,l.velocity (J,t)=SV.normal J)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0)
    (h:SmoothMetric M)
    (htarget:h.inner=g.inner + A₀.zaL A₀.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![(a (zac q))^2,0,0]) y)))
    {C:Set JP.Base} (hC:IsCompact C)
    (hCS:C ⊆ (S:Set JP.Base) ∩ e.target):
    ∀ ε:ℝ,0 < ε→ ∀ ζ:ℝ,0 < ζ→
    ∃ z:ℝ,0 < z∧z < ζ∧z≤ 1∧ ∃ W:M→ Space,
      IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W)∧
      (∀ p∈ C,∃ t:ℝ,t∈ Icc (0:ℝ) 1∧
        ‖zaO (A₀.zao i e.symm W) z (zac p)-
          zfr (A₀.zao i e.symm F) a e₁ e₂ α (zac p,t)‖ < ε)∧
      ∃ G:M→ Space,∃ _hG:ContMDiff pM sM ∞ G,
        A₀.WB 1 3 ε (G-F)∧
        ∃ V:M→ Space,ContMDiff pM sM ∞ V∧
          A₀.WB 1 2 (z^8) (W-V)∧
          (∀ p ∉ tsupport (A₀.weight i),V=ᶠ[𝓝 p] G)∧
        ∀ p ∉ A₀.zev i e K,V=ᶠ[𝓝 p] G:=by
  intro ε hε ζ hζ
  obtain ⟨z,hz,hzζ,hz1,W,hW,hgeometry,hprofiles,G,hG,hslow,V,hV,hcorrection,hext⟩:=
    data.ZA1 A₀ houter hF hmetric i e he hi hχ hχc hχs hcover
      l (ha.comp zac.contDiff) hamp S hSc hTS hQ hQO hFQ K hK hKS hKA hone hv ℓ hℓx hℓy
      h htarget hC hCS ε hε ζ hζ
  refine ⟨z,hz,hzζ,hz1,W,hW,hgeometry,?_,G,hG,hslow,V,hV,hcorrection,hext⟩
  intro p hp
  obtain ⟨t,ht,heq⟩:=A₀.Zco i hF hi ha hOZ l hamp h₁ h₂ hα hvel
    (fun _ hp=>hQO (hFQ hp)) (hCS hp).1 ((ℓ p/z:ℝ):Period)
  refine ⟨t,ht,?_⟩
  rw [← heq]
  exact hprofiles p hp
end zaI
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP JP.Perturbation RM zaR za2
local instance XnH:NormedAddCommGroup TF:=inferInstance
local instance XnI:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XnF: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
open zbh SV VF
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZA0 [T2Space M] (data:zaI g F) (A₀:SmoothingAtlas M)
    (houter: ∀ i x,x∈ tsupport (A₀.weight i)→ A₀.outer i=ᶠ[𝓝 x] (fun _=>1))
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (i:A₀.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    (hcover:(A₀.zan i:Set JP.Base) ⊆ e.source)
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
    (hFQ:MapsTo (lowJet (A₀.zaj i F ∘ e.symm)) S Q)
    (K:Set JP.Base) (hK:IsCompact K) (hKS:K ⊆ S)
    (hKA:e.symm '' K ⊆ (A₀.zan i:Set JP.Base))
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (hv: ∀ J∈ O,zdJ J ∉ K→ ∀ t,l.velocity (J,t)=SV.normal J)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0)
    (h:SmoothMetric M)
    (htarget:h.inner=g.inner + A₀.zaL A₀.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![(a (zac q))^2,0,0]) y)))
    {C:Set JP.Base} (hC:IsCompact C)
    (hCS:C ⊆ (S:Set JP.Base) ∩ e.target)
    {ι:Type} {Curves:ι→ Set SM.Base} {b c k:ι→ SM.Base→ ℝ}
    (hCurveC: ∀ j x,x∈ Curves j→ zac.symm x∈ C)
    (hactive: ∀ j x,x∈ Curves j→ A₀.zbk i (e.symm (zac.symm x))≠ 0)
    (hcurv: ∀ j x,x∈ Curves j→ k j x≤
      RM.zco (fun y=>A₀.zbC i e.symm h y 0)
        (fun y=>A₀.zbC i e.symm h y 1)
        (fun y=>A₀.zbC i e.symm h y 2) x)
    (η:ℝ) (hη:0 < η)
    (havoid: ∀ z:ℝ,0 < z→ z < η→ ∀ j x,x∈ Curves j→
      ∀ t∈ Icc (0:ℝ) 1,∀ G:RField 4,ContDiff ℝ ∞ G→ ∀ p:SM.Base,
      ‖zaO G z p-zfr (A₀.zao i e.symm F)
        a e₁ e₂ α (x,t)‖ < η→
      k j x≤ RM.zco (RM.zaq G SM.dx SM.dx)
        (RM.zaq G SM.dx SM.dy) (RM.zaq G SM.dy SM.dy) p→
      RM.zaf G (b j x,c j x) (b j x,c j x) p≠ 0∧
      VF.normalize (RM.zaf G (b j x,c j x) (b j x,c j x) p)≠
        -zbt (zaO G z p))
    {E:Set SM.Base}
    (hEC: ∀ x∈ E,zac.symm x∈ C)
    (hactiveE: ∀ x∈ E,A₀.zbk i (e.symm (zac.symm x))≠ 0)
    (hdetE: ∀ x∈ E,A₀.zbC i e.symm h x 0 * A₀.zbC i e.symm h x 2 -
      (A₀.zbC i e.symm h x 1)^2≠ 0)
    (B slopeBound:ℝ)
    (hcurvE: ∀ x∈ E,-B≤ RM.zco
      (fun y=>A₀.zbC i e.symm h y 0)
      (fun y=>A₀.zbC i e.symm h y 1)
      (fun y=>A₀.zbC i e.symm h y 2) x)
    (hcross: ∀ z:ℝ,0 < z→ z < η→ ∀ x∈ E,∀ t∈ Icc (0:ℝ) 1,
      ∀ G:RField 4,ContDiff ℝ ∞ G→ ∀ p:SM.Base,
      ‖zaO G z p-zfr (A₀.zao i e.symm F)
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
      zfr (A₀.zao i e.symm F) a e₁ e₂ α (zac p,t)∈
        zcG):
    ∀ ε:ℝ,0 < ε→ ∀ ζ:ℝ,0 < ζ→
    ∃ z:ℝ,0 < z∧z < ζ∧z≤ 1∧ ∃ W:M→ Space,
      IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W)∧
      (∀ p∈ C,zaO (A₀.zao i e.symm W) z (zac p)∈
        zcG)∧
      (∀ j x,x∈ Curves j→
        RM.zaf (A₀.zao i e.symm W) (b j x,c j x) (b j x,c j x) x≠ 0∧
        VF.normalize (RM.zaf (A₀.zao i e.symm W)
          (b j x,c j x) (b j x,c j x) x)≠
          -zbt (zaO (A₀.zao i e.symm W) z x))∧
      (∀ x∈ E,∀ r s:ℝ,|r| ≤ slopeBound→ |s| ≤ slopeBound→
        let H:=A₀.zao i e.symm W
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
        A₀.WB 1 3 ε (G-F)∧
        ∃ V:M→ Space,ContMDiff pM sM ∞ V∧
          A₀.WB 1 2 (z^8) (W-V)∧
          (∀ p ∉ tsupport (A₀.weight i),V=ᶠ[𝓝 p] G)∧
        ∀ p ∉ A₀.zev i e K,V=ᶠ[𝓝 p] G:=by
  intro ε hε ζ hζ
  let hGO:MapsTo (lowJet (A₀.zaj i F ∘ e.symm)) S O:=fun _ hp=>hQO (hFQ hp)
  have hreg: ∀ p∈ C,∀ t∈ Icc (0:ℝ) 1,
      zc0 (l.zfv (A₀.zaj i F ∘ e.symm)
        ((A₀.za3 i hF).comp hi) hGO p (t:Period))∈ zcG:=by
    intro p hp t ht
    rw [A₀.zFz i hF hi ha hOZ l hamp h₁ h₂ hα hvel hGO (hCS hp).1 t]
    exact hregular p hp t ht
  obtain ⟨δreg,hδreg,hnearreg⟩:=l.zSQ
    ((A₀.za3 i hF).comp hi) hGO hC (fun p hp=>(hCS hp).1) hreg
  let δ:=min ε (min η δreg)
  have hδ:0 < δ:=lt_min hε (lt_min hη hδreg)
  have hδη:δ≤ η:=(min_le_right _ _).trans (min_le_left _ _)
  have hδr:δ≤ δreg:=(min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨z,hz,hzζ,hz1,W,hW,hgeometry,hprofiles,G,hG,hslow,V,hV,hcorrection,hext⟩:=
    data.zYx A₀ houter hF hmetric i e he hi hχ hχc hχs hcover
      l ha hamp hOZ h₁ h₂ hα hvel S hSc hTS hQ hQO hFQ K hK hKS hKA hone hv ℓ hℓx hℓy
      h htarget hC hCS δ hδ (min ζ η) (lt_min hζ hη)
  refine ⟨z,hz,hzζ.trans_le (min_le_left _ _),hz1,W,hW,hgeometry,?_,?_,?_,G,hG,?_,V,hV,hcorrection,hext⟩
  · intro p hp
    obtain ⟨t,ht,herror⟩:=hprofiles p hp
    have heq:=A₀.zFz i hF hi ha hOZ l hamp h₁ h₂ hα hvel hGO (hCS hp).1 t
    rw [← heq] at herror
    exact hnearreg p hp t ht _ (herror.trans_le hδr)
  · intro j x hx
    obtain ⟨t,ht,herror⟩:=hprofiles (zac.symm x) (hCurveC j x hx)
    rw [zac.apply_symm_apply] at herror
    apply havoid z hz (hzζ.trans_le (min_le_right _ _)) j x hx t ht
      (A₀.zao i e.symm W) (A₀.zfM i hi hW.1) x
      (herror.trans_le hδη)
    rw [A₀.zsF i hi hW (hactive j x hx)]
    exact hcurv j x hx
  · intro x hx r s hr hs
    obtain ⟨t,ht,herror⟩:=hprofiles (zac.symm x) (hEC x hx)
    rw [zac.apply_symm_apply] at herror
    let H:=A₀.zao i e.symm W
    have hDH:NF.gramDet (SM.zaa SM.dx H x)
        (SM.zaa SM.dy H x)≠ 0:=by
      rw [A₀.zNg i hi hW (hactiveE x hx)]
      exact hdetE x hx
    apply hcross z hz (hzζ.trans_le (min_le_right _ _)) x hx t ht H
      (A₀.zfM i hi hW.1) x (herror.trans_le hδη)
      _ (RM.zzh H x hDH) _ r s hr hs
    rw [A₀.zsF i hi hW (hactiveE x hx)]
    exact hcurvE x hx
  · exact fun j=>(hslow j).mono_const (min_le_left _ _)
end zaI
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP JP.Perturbation RM zaR za2
local instance XnA:NormedAddCommGroup TF:=inferInstance
local instance XnB:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xny: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
open zbh SV VF
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZAZ [T2Space M] (data:zaI g F) (A₀:SmoothingAtlas M)
    (houter: ∀ i x,x∈ tsupport (A₀.weight i)→ A₀.outer i=ᶠ[𝓝 x] (fun _=>1))
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (i:A₀.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    (hcover:(A₀.zan i:Set JP.Base) ⊆ e.source)
    {a:SM.Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    {n:SM.Base→ NF.Vec} {T U:Set SM.Base}
    (hT:IsCompact T) (hU:IsOpen U) (hTU:T ⊆ U)
    (hn:ContDiffOn ℝ ∞ n U)
    (hI: ∀ p∈ U,Function.Injective (fderiv ℝ (A₀.zao i e.symm F) p))
    (hN: ∀ p∈ U,SM.zaa SM.dx (A₀.zao i e.symm F) p ⬝ᵥ n p=0∧
      SM.zaa SM.dy (A₀.zao i e.symm F) p ⬝ᵥ n p=0∧n p ⬝ᵥ n p=1)
    (hHess: ∀ p∈ U,0 < zai.zcp
      (RM.zcB (A₀.zao i e.symm F)) Prod.fst p SM.dy SM.dy)
    (haT: ∀ p∈ T,0≤ a p)
    (hboundary: ∀ p∈ T,a p=0→
      zaf (A₀.zao i e.symm F) SM.dy SM.dy p≠ 0∧
      normalize (zaf (A₀.zao i e.symm F) SM.dy SM.dy p)≠ -n p)
    {ι:Type} [Finite ι] {Curves:ι→ Set SM.Base}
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
        (A₀.zao i e.symm F)) x ⬝ᵥ
        normalize (zaf (A₀.zao i e.symm F) SM.dy SM.dy x))*b j x +
        Real.sqrt (zaf (A₀.zao i e.symm F) SM.dy SM.dy x ⬝ᵥ
          zaf (A₀.zao i e.symm F) SM.dy SM.dy x)*c j x)^2 + k j x*(b j x)^2)
    (S:TopologicalSpace.Opens JP.Base)
    (hSc:IsCompact (closure (S:Set JP.Base))) (hTS:MapsTo e e.source S)
    (hST:zac '' closure (S:Set JP.Base) ⊆ T)
    (K:Set JP.Base) (hK:IsCompact K) (hKS:K ⊆ S)
    (hKA:e.symm '' K ⊆ (A₀.zan i:Set JP.Base))
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (haoff: ∀ p ∉ K,a (zac p)=0)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0)
    (h:SmoothMetric M)
    (htarget:h.inner=g.inner + A₀.zaL A₀.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![(a (zac q))^2,0,0]) y)))
    {C:Set JP.Base} (hC:IsCompact C)
    (hCS:C ⊆ (S:Set JP.Base) ∩ e.target)
    (hCurveC: ∀ j x,x∈ Curves j→ zac.symm x∈ C)
    (hactive: ∀ j x,x∈ Curves j→ A₀.zbk i (e.symm (zac.symm x))≠ 0)
    (hcurv: ∀ j x,x∈ Curves j→ k j x≤
      RM.zco (fun y=>A₀.zbC i e.symm h y 0)
        (fun y=>A₀.zbC i e.symm h y 1)
        (fun y=>A₀.zbC i e.symm h y 2) x)
    (hEC: ∀ x∈ E,zac.symm x∈ C)
    (hactiveE: ∀ x∈ E,A₀.zbk i (e.symm (zac.symm x))≠ 0)
    (hcurvE: ∀ x∈ E,-B≤ RM.zco
      (fun y=>A₀.zbC i e.symm h y 0)
      (fun y=>A₀.zbC i e.symm h y 1)
      (fun y=>A₀.zbC i e.symm h y 2) x):
    ∀ ε:ℝ,0 < ε→ ∀ ζ:ℝ,0 < ζ→
    ∃ z:ℝ,0 < z∧z < ζ∧z≤ 1∧ ∃ W:M→ Space,
      IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W)∧
      (∀ p∈ C,zaO (A₀.zao i e.symm W) z (zac p)∈
        zcG)∧
      (∀ j x,x∈ Curves j→
        RM.zaf (A₀.zao i e.symm W) (b j x,c j x) (b j x,c j x) x≠ 0∧
        VF.normalize (RM.zaf (A₀.zao i e.symm W)
          (b j x,c j x) (b j x,c j x) x)≠
          -zbt (zaO (A₀.zao i e.symm W) z x))∧
      (∀ x∈ E,∀ r s:ℝ,|r| ≤ slopeBound→ |s| ≤ slopeBound→
        let H:=A₀.zao i e.symm W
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
        A₀.WB 1 3 ε (G-F)∧
        ∃ V:M→ Space,ContMDiff pM sM ∞ V∧
          A₀.WB 1 2 (z^8) (W-V)∧
          (∀ p ∉ tsupport (A₀.weight i),V=ᶠ[𝓝 p] G)∧
        ∀ p ∉ A₀.zev i e K,V=ᶠ[𝓝 p] G:=by
  have hFr:=A₀.zfM i hi hF
  obtain ⟨Z,hTZ,hZU,O,hOZ,l,hQc,hQO,hamp,hzero,e₁,e₂,α,h₁,h₂,hα,hper,hvel,hreg,η,hη,havoid,hcross⟩:=
    zQU hFr ha hT hU hTU hn hI hN hHess haT hboundary
      hCurves hCurvesT hP hlocal hE hET haE slopeBound hSlope hb hc hk hbc B hB hkb hold
  let Q:=lowJet (A₀.zaj i F ∘ e.symm) '' closure (S:Set JP.Base)
  have heq:A₀.zao i e.symm F ∘ zac=A₀.zaj i F ∘ e.symm:=
    A₀.zFv i e.symm F
  have hQT:Q ⊆ lowJet (A₀.zao i e.symm F ∘ zac) '' (zac ⁻¹' T):=by
    rintro _ ⟨p,hp,rfl⟩
    rw [heq]
    exact mem_image_of_mem _ (hST (mem_image_of_mem _ hp))
  have hQ:IsCompact Q:=hSc.image (zep ((A₀.za3 i hF).comp hi)).continuous
  have hFQ:MapsTo (lowJet (A₀.zaj i F ∘ e.symm)) S Q:=
    fun p hp=>mem_image_of_mem _ (subset_closure hp)
  have hv: ∀ J∈ O,zdJ J ∉ K→ ∀ t,l.velocity (J,t)=normal J:=by
    intro J hJ hp
    exact hzero J hJ (haoff _ hp)
  have hdetE (x:SM.Base) (hx:x∈ E):
      A₀.zbC i e.symm h x 0 * A₀.zbC i e.symm h x 2 -
        (A₀.zbC i e.symm h x 1)^2≠ 0:=by
    have hh:=(A₀.zAL i h e he hi (hCS (hEC x hx)).2 (hactiveE x hx)).2
    rw [zac.apply_symm_apply] at hh
    exact ne_of_gt hh
  exact data.ZA0 A₀ houter hF hmetric i e he hi hχ hχc hχs hcover
    l ha hamp hOZ h₁ h₂ hα (fun J hJ t=>hvel J t) S hSc hTS hQ
    (hQT.trans hQO) hFQ K hK hKS hKA hone hv ℓ hℓx hℓy h htarget hC hCS
    hCurveC hactive hcurv η hη havoid hEC hactiveE hdetE B slopeBound hcurvE hcross
    (fun p hp t _=>hreg _ (hST (mem_image_of_mem _ (subset_closure (hCS hp).1))) t)
end zaI
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP JP.Perturbation RM zaR za2
local instance Xoi:NormedAddCommGroup TF:=inferInstance
local instance Xoj:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xog: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
open zbh SV VF
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZA8 [T2Space M] (data:zaI g F) (A₀:SmoothingAtlas M)
    (houter: ∀ i x,x∈ tsupport (A₀.weight i)→ A₀.outer i=ᶠ[𝓝 x] (fun _=>1))
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (i:A₀.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    (hcover:(A₀.zan i:Set JP.Base) ⊆ e.source)
    {a:SM.Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    {n:SM.Base→ NF.Vec} {T U:Set SM.Base}
    (hT:IsCompact T) (hU:IsOpen U) (hTU:T ⊆ U)
    (hn:ContDiffOn ℝ ∞ n U)
    (hI: ∀ p∈ U,Function.Injective (fderiv ℝ (A₀.zao i e.symm F) p))
    (hN: ∀ p∈ U,SM.zaa SM.dx (A₀.zao i e.symm F) p ⬝ᵥ n p=0∧
      SM.zaa SM.dy (A₀.zao i e.symm F) p ⬝ᵥ n p=0∧n p ⬝ᵥ n p=1)
    (hHess: ∀ p∈ U,0 < zai.zcp
      (RM.zcB (A₀.zao i e.symm F)) Prod.fst p SM.dy SM.dy)
    (haT: ∀ p∈ T,0≤ a p)
    (hboundary: ∀ p∈ T,a p=0→
      zaf (A₀.zao i e.symm F) SM.dy SM.dy p≠ 0∧
      normalize (zaf (A₀.zao i e.symm F) SM.dy SM.dy p)≠ -n p)
    {ι:Type} [Finite ι] {Curves:ι→ Set SM.Base}
    (hCurves: ∀ j,IsCompact (Curves j)) (hCurvesT: ∀ j,Curves j ⊆ T)
    {P:Set SM.Base} (hP:P.Finite)
    (hlocal: ∀ p∈ (⋃ j,Curves j) \ P,∃ N:Set SM.Base,IsOpen N∧p∈ N∧
      ∃ f:SM.Base→ ℝ,ContDiffOn ℝ ∞ f N∧
        (∀ x∈ (⋃ j,Curves j) ∩ N,f x=0)∧fderiv ℝ f p (0,1)≠ 0)
    {E:Set SM.Base} (hE:E.Finite) (hET:E ⊆ T) (haE: ∀ x∈ E,0 < a x)
    (slopeBound:ℝ) (hSlope:0≤ slopeBound)
    {b c:ι→ SM.Base→ ℝ}
    (hb: ∀ j,ContDiff ℝ ∞ (b j)) (hc: ∀ j,ContDiff ℝ ∞ (c j))
    (hbc: ∀ j,∀ x∈ Curves j,b j x≠ 0 ∨ c j x≠ 0)
    (S:TopologicalSpace.Opens JP.Base)
    (hSc:IsCompact (closure (S:Set JP.Base))) (hTS:MapsTo e e.source S)
    (hST:zac '' closure (S:Set JP.Base) ⊆ T)
    (K:Set JP.Base) (hK:IsCompact K) (hKS:K ⊆ S)
    (hKA:e.symm '' K ⊆ (A₀.zan i:Set JP.Base))
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (haoff: ∀ p ∉ K,a (zac p)=0)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0)
    (h:SmoothMetric M)
    (htarget:h.inner=g.inner + A₀.zaL A₀.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![(a (zac q))^2,0,0]) y)))
    {C:Set JP.Base} (hC:IsCompact C)
    (hCS:C ⊆ (S:Set JP.Base) ∩ e.target)
    (hCurveC: ∀ j x,x∈ Curves j→ zac.symm x∈ C)
    (hactiveC: ∀ p∈ C,A₀.zbk i (e.symm p)≠ 0)
    (hEC: ∀ x∈ E,zac.symm x∈ C)
    (hold: ∀ j,∀ x∈ Curves j,a x=0→
      0 < ((SM.zaa SM.dy (SM.zaa SM.dx
        (A₀.zao i e.symm F)) x ⬝ᵥ
        normalize (zaf (A₀.zao i e.symm F) SM.dy SM.dy x))*b j x +
        Real.sqrt (zaf (A₀.zao i e.symm F) SM.dy SM.dy x ⬝ᵥ
          zaf (A₀.zao i e.symm F) SM.dy SM.dy x)*c j x)^2 + (zco (fun y=>A₀.zbC i e.symm h y 0)
        (fun y=>A₀.zbC i e.symm h y 1)
        (fun y=>A₀.zbC i e.symm h y 2) x)*(b j x)^2)
 :
    ∀ ε:ℝ,0 < ε→ ∀ ζ:ℝ,0 < ζ→
    ∃ z:ℝ,0 < z∧z < ζ∧z≤ 1∧ ∃ W:M→ Space,
      IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W)∧
      (∀ p∈ C,zaO (A₀.zao i e.symm W) z (zac p)∈
        zcG)∧
      (∀ j x,x∈ Curves j→
        RM.zaf (A₀.zao i e.symm W) (b j x,c j x) (b j x,c j x) x≠ 0∧
        VF.normalize (RM.zaf (A₀.zao i e.symm W)
          (b j x,c j x) (b j x,c j x) x)≠
          -zbt (zaO (A₀.zao i e.symm W) z x))∧
      (∀ x∈ E,∀ r s:ℝ,|r| ≤ slopeBound→ |s| ≤ slopeBound→
        let H:=A₀.zao i e.symm W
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
        A₀.WB 1 3 ε (G-F)∧
        ∃ V:M→ Space,ContMDiff pM sM ∞ V∧
          A₀.WB 1 2 (z^8) (W-V)∧
          (∀ p ∉ tsupport (A₀.weight i),V=ᶠ[𝓝 p] G)∧
        ∀ p ∉ A₀.zev i e K,V=ᶠ[𝓝 p] G:=by
  have hactiveR (x:SM.Base) (hx:x∈ zac '' C):
      A₀.zbk i (e.symm (zac.symm x))≠ 0:=by
    rcases hx with ⟨p,hp,rfl⟩
    simpa only [zac.symm_apply_apply] using hactiveC p hp
  have hdetR (x:SM.Base) (hx:x∈ zac '' C):
      A₀.zbC i e.symm h x 0 * A₀.zbC i e.symm h x 2 -
        (A₀.zbC i e.symm h x 1)^2≠ 0:=by
    rcases hx with ⟨p,hp,rfl⟩
    exact ne_of_gt (A₀.zAL i h e he hi (hCS hp).2 (hactiveC p hp)).2
  obtain ⟨V,hV,hCV,γ,hγ,hγeq,B,hB,hbound,_⟩:=A₀.Zct i hi h
    (hC.image zac.continuous) hactiveR hdetR
  have hmem (j:ι) (x:SM.Base) (hx:x∈ Curves j):x∈ zac '' C:=by
    exact ⟨zac.symm x,hCurveC j x hx,zac.apply_symm_apply x⟩
  have hmemE (x:SM.Base) (hx:x∈ E):x∈ zac '' C:=
    ⟨zac.symm x,hEC x hx,zac.apply_symm_apply x⟩
  have hγbound (x:SM.Base) (hx:x∈ zac '' C): -B≤ γ x:=
    (abs_le.mp (hbound x hx)).1
  apply data.ZAZ A₀ houter hF hmetric i e he hi hχ hχc hχs hcover
    ha hT hU hTU hn hI hN hHess haT hboundary hCurves hCurvesT hP hlocal hE hET haE
    slopeBound hSlope hb hc (fun _=>hγ) hbc B (le_trans (by norm_num) hB)
    (fun j x hx=>hγbound x (hmem j x hx))
    (fun j x hx hz=> ?_) S hSc hTS hST K hK hKS hKA hone haoff ℓ hℓx hℓy
    h htarget hC hCS hCurveC
    (fun j x hx=>hactiveR x (hmem j x hx))
    (fun j x hx=>le_of_eq (hγeq x (hCV (hmem j x hx))))
    hEC (fun x hx=>hactiveR x (hmemE x hx))
    (fun x hx=> ?_)
  · rw [hγeq x (hCV (hmem j x hx))]
    exact hold j x hx hz
  · rw [← hγeq x (hCV (hmemE x hx))]
    exact hγbound x (hmemE x hx)
end zaI
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP JP.Perturbation RM zaR za2
local instance Xoo:NormedAddCommGroup TF:=inferInstance
local instance Xop:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xom: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
open zbh SV VF
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZA9 [T2Space M] (data:zaI g F) (A₀:SmoothingAtlas M)
    (houter: ∀ i x,x∈ tsupport (A₀.weight i)→ A₀.outer i=ᶠ[𝓝 x] (fun _=>1))
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (i:A₀.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    (hcover:(A₀.zan i:Set JP.Base) ⊆ e.source)
    {a:SM.Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    {n:SM.Base→ NF.Vec} {T U:Set SM.Base}
    (hT:IsCompact T) (hU:IsOpen U) (hTU:T ⊆ U)
    (hn:ContDiffOn ℝ ∞ n U)
    (hI: ∀ p∈ U,Function.Injective (fderiv ℝ (A₀.zao i e.symm F) p))
    (hN: ∀ p∈ U,SM.zaa SM.dx (A₀.zao i e.symm F) p ⬝ᵥ n p=0∧
      SM.zaa SM.dy (A₀.zao i e.symm F) p ⬝ᵥ n p=0∧n p ⬝ᵥ n p=1)
    (hHess: ∀ p∈ U,0 < zai.zcp
      (RM.zcB (A₀.zao i e.symm F)) Prod.fst p SM.dy SM.dy)
    (haT: ∀ p∈ T,0≤ a p)
    (hboundary: ∀ p∈ T,a p=0→
      zaf (A₀.zao i e.symm F) SM.dy SM.dy p≠ 0∧
      normalize (zaf (A₀.zao i e.symm F) SM.dy SM.dy p)≠ -n p)
    {ι:Type} [Finite ι] {Curves:ι→ Set SM.Base}
    (hCurves: ∀ j,IsCompact (Curves j)) (hCurvesT: ∀ j,Curves j ⊆ T)
    {P:Set SM.Base} (hP:P.Finite)
    (hlocal: ∀ p∈ (⋃ j,Curves j) \ P,∃ N:Set SM.Base,IsOpen N∧p∈ N∧
      ∃ f:SM.Base→ ℝ,ContDiffOn ℝ ∞ f N∧
        (∀ x∈ (⋃ j,Curves j) ∩ N,f x=0)∧fderiv ℝ f p (0,1)≠ 0)
    {E:Set SM.Base} (hE:E.Finite) (hET:E ⊆ T) (haE: ∀ x∈ E,0 < a x)
    (slopeBound:ℝ) (hSlope:0≤ slopeBound)
    {b c:ι→ SM.Base→ ℝ}
    (hb: ∀ j,ContDiff ℝ ∞ (b j)) (hc: ∀ j,ContDiff ℝ ∞ (c j))
    (hbc: ∀ j,∀ x∈ Curves j,b j x≠ 0 ∨ c j x≠ 0)
    (S:TopologicalSpace.Opens JP.Base)
    (hSc:IsCompact (closure (S:Set JP.Base))) (hTS:MapsTo e e.source S)
    (hST:zac '' closure (S:Set JP.Base) ⊆ T)
    (K:Set JP.Base) (hK:IsCompact K) (hKS:K ⊆ S)
    (hKA:e.symm '' K ⊆ (A₀.zan i:Set JP.Base))
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (haoff: ∀ p ∉ K,a (zac p)=0)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0)
    (h:SmoothMetric M)
    (htarget:h.inner=g.inner + A₀.zaL A₀.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![(a (zac q))^2,0,0]) y)))
    {C:Set JP.Base} (hC:IsCompact C)
    (hCS:C ⊆ (S:Set JP.Base) ∩ e.target)
    (hCurveC: ∀ j x,x∈ Curves j→ zac.symm x∈ C)
    (hactiveC: ∀ p∈ C,A₀.zbk i (e.symm p)≠ 0)
    (hEC: ∀ x∈ E,zac.symm x∈ C)
    (hold: ∀ j,∀ x∈ Curves j,a x=0→
      0 < ((SM.zaa SM.dy (SM.zaa SM.dx
        (A₀.zao i e.symm F)) x ⬝ᵥ
        normalize (zaf (A₀.zao i e.symm F) SM.dy SM.dy x))*b j x +
        Real.sqrt (zaf (A₀.zao i e.symm F) SM.dy SM.dy x ⬝ᵥ
          zaf (A₀.zao i e.symm F) SM.dy SM.dy x)*c j x)^2 + (zco (fun y=>A₀.zbC i e.symm h y 0)
        (fun y=>A₀.zbC i e.symm h y 1)
        (fun y=>A₀.zbC i e.symm h y 2) x)*(b j x)^2)
    {σ:Type} [Fintype σ] [DecidableEq σ]
    (left right:σ→ ι) (x:σ→ SM.Base) (hxinj:Function.Injective x)
    (hxE: ∀ j,x j∈ E)
    {V:Set SM.Base} (hV:IsOpen V) (hxV: ∀ j,x j∈ V)
    (honly: ∀ j k,x j∈ Curves k→ k=left j ∨ k=right j)
    (hfirst: ∀ j,b (left j) (x j)≠ 0∧b (right j) (x j)≠ 0)
    (hslopes: ∀ j,|c (left j) (x j)/b (left j) (x j)| ≤ slopeBound∧
      |c (right j) (x j)/b (right j) (x j)| ≤ slopeBound)
 :
    ∀ ε:ℝ,0 < ε→ ∀ ζ:ℝ,0 < ζ→
    ∃ z:ℝ,0 < z∧z < ζ∧z≤ 1∧ ∃ W:M→ Space,
      IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W)∧
      (∀ p∈ C,zaO (A₀.zao i e.symm W) z (zac p)∈
        zcG)∧
      (∀ j x,x∈ Curves j→
        RM.zaf (A₀.zao i e.symm W) (b j x,c j x) (b j x,c j x) x≠ 0∧
        VF.normalize (RM.zaf (A₀.zao i e.symm W)
          (b j x,c j x) (b j x,c j x) x)≠
          -zbt (zaO (A₀.zao i e.symm W) z x))∧
      (∀ x∈ E,∀ r s:ℝ,|r| ≤ slopeBound→ |s| ≤ slopeBound→
        let H:=A₀.zao i e.symm W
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
      (∃ U₀:Set SM.Base,IsOpen U₀∧zac '' C ⊆ U₀∧
        ∃ ν:SM.Base→ NF.Vec,ContDiffOn ℝ ∞ ν U₀∧
          (∀ p∈ U₀,ν p ⬝ᵥ ν p=1)∧
          (∀ p∈ U₀,∀ v:SM.Base,
            SM.zaa v (A₀.zao i e.symm W) p ⬝ᵥ ν p=0)∧
          (∀ p∈ U₀,p ∉ V→ ν p=
            zbt (zaO (A₀.zao i e.symm W) z p))∧
          (∀ j p,p∈ Curves j→ ν p≠ -normalize
            (zaf (A₀.zao i e.symm W) (b j p,c j p) (b j p,c j p) p))∧
          ∀ j,
            let H:=A₀.zao i e.symm W
            let κ:=zcu (zaq H SM.dx SM.dx)
              (zaq H SM.dx SM.dy) (zaq H SM.dy SM.dy) (x j)
            0 < zbs H (b (left j) (x j),c (left j) (x j))
              (b (right j) (x j),c (right j) (x j)) (x j) κ∧
            0 < zbs H (b (right j) (x j),c (right j) (x j))
              (b (left j) (x j),c (left j) (x j)) (x j) κ∧
            0 < zaf H (b (left j) (x j),c (left j) (x j))
              (b (left j) (x j),c (left j) (x j)) (x j) ⬝ᵥ ν (x j)∧
            0 < zaf H (b (right j) (x j),c (right j) (x j))
              (b (right j) (x j),c (right j) (x j)) (x j) ⬝ᵥ ν (x j))∧
      ∃ G:M→ Space,∃ _hG:ContMDiff pM sM ∞ G,
        A₀.WB 1 3 ε (G-F)∧
        ∃ V:M→ Space,ContMDiff pM sM ∞ V∧
          A₀.WB 1 2 (z^8) (W-V)∧
          (∀ p ∉ tsupport (A₀.weight i),V=ᶠ[𝓝 p] G)∧
        ∀ p ∉ A₀.zev i e K,V=ᶠ[𝓝 p] G:=by
  classical
  let _:Fintype ι:=Fintype.ofFinite ι
  intro ε hε ζ hζ
  obtain ⟨z,hz,hzζ,hz1,W,hW,hdata,hreg,havoid,hcross,hrest⟩:=
    data.ZA8 A₀ houter hF hmetric i e he hi hχ hχc hχs hcover
      ha hT hU hTU hn hI hN hHess haT hboundary hCurves hCurvesT hP hlocal hE hET haE
      slopeBound hSlope hb hc hbc S hSc hTS hST K hK hKS hKA hone haoff ℓ hℓx hℓy
      h htarget hC hCS hCurveC hactiveC hEC hold ε hε ζ hζ
  let H:=A₀.zao i e.symm W
  let Y:ι→ SM.Base→ SM.Base:=fun j p=>(b j p,c j p)
  have hmem (j:ι) (p:SM.Base) (hp:p∈ Curves j):p∈ zac '' C:=
    ⟨zac.symm p,hCurveC j p hp,zac.apply_symm_apply p⟩
  obtain ⟨U₀,hU₀,hCU₀,ν,hν,hνunit,hνnormal,hνout,hνavoid,hνcross⟩:=
    zTd (T:=zac '' C) (A₀.zfM i hi hW.1) z hV
      (by rintro _ ⟨p,hp,rfl⟩; exact hreg p hp) Y (fun j=>(hb j).prodMk (hc j))
      left right x hxinj
      (fun j=>⟨zac.symm (x j),hEC _ (hxE j),zac.apply_symm_apply _⟩)
      hxV Curves (fun j=>(hCurves j).isClosed) honly
      (fun j p _ hp=>(havoid j p hp).2) hfirst slopeBound hslopes
      (zcu (zaq H SM.dx SM.dx)
        (zaq H SM.dx SM.dy) (zaq H SM.dy SM.dy))
      (fun j=>hcross (x j) (hxE j))
  refine ⟨z,hz,hzζ,hz1,W,hW,hdata,hreg,havoid,hcross,?_,hrest⟩
  exact ⟨U₀,hU₀,hCU₀,ν,hν,hνunit,hνnormal,hνout,
    (fun j p hp=>hνavoid j p (hmem j p hp) hp),hνcross⟩
end zaI
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace RM
open SM
private lemma zne {f:Base→ ℝ} (hf:ContDiff ℝ ∞ f) (v:Base):
    ContDiff ℝ ∞ (zaa v f):=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const
private lemma zxF {f g:Base→ ℝ} (hf:ContDiff ℝ ∞ f)
    (hg:ContDiff ℝ ∞ g) (v p:Base):
    zaa v (fun x=>f x*g x) p=zaa v f p*g p+f p*zaa v g p:=by
  unfold zaa
  rw [fderiv_fun_mul (hf.differentiable (by simp) p) (hg.differentiable (by simp) p)]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring
private lemma zxE {f g:Base→ ℝ} (hf:ContDiff ℝ ∞ f)
    (hg:ContDiff ℝ ∞ g) (v p:Base):
    zaa v (fun x=>f x+g x) p=zaa v f p+zaa v g p:=by
  unfold zaa
  rw [fderiv_fun_add (hf.differentiable (by simp) p) (hg.differentiable (by simp) p)]
  rfl
lemma ZgF {a:Base→ ℝ} (ha:ContDiff ℝ ∞ a) {p:Base}
    (hzero:a p=0) (hnonneg: ∀ᶠ q in 𝓝 p,0≤ a q):
    (fun q=>(a q)^2) p=0∧
      (∀ v,zaa v (fun q=>(a q)^2) p=0)∧
      ∀ v w,zaa v (zaa w (fun q=>(a q)^2)) p=0:=by
  have hmin:IsLocalMin a p:=by simpa only [IsLocalMin,IsMinFilter,hzero] using hnonneg
  have hda:fderiv ℝ a p=0:=hmin.fderiv_eq_zero
  have hd (v:Base):zaa v a p=0:=by simp [zaa,hda]
  have heq (w:Base):zaa w (fun q=>(a q)^2)=
      fun q=>zaa w a q*a q+a q*zaa w a q:=by
    funext q
    simpa only [pow_two] using zxF ha ha w q
  refine ⟨by simp [hzero],?_,?_⟩
  · intro v
    rw [heq]
    simp [hzero]
  · intro v w
    rw [heq,zxE ((zne ha w).mul ha)
      (ha.mul (zne ha w)),
      zxF (zne ha w) ha,
      zxF ha (zne ha w)]
    simp [hzero,hd]
lemma Zxo {a f:Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    (hf:ContDiff ℝ ∞ f) {p:Base} (hzero:a p=0)
    (hnonneg: ∀ᶠ q in 𝓝 p,0≤ a q):
    (fun q=>f q*(a q)^2) p=0∧
      (∀ v,zaa v (fun q=>f q*(a q)^2) p=0)∧
      ∀ v w,zaa v (zaa w (fun q=>f q*(a q)^2)) p=0:=by
  obtain ⟨hz,hd,hdd⟩:=ZgF ha hzero hnonneg
  have hsq:ContDiff ℝ ∞ (fun q=>(a q)^2):=ha.pow 2
  have heq (w:Base):zaa w (fun q=>f q*(a q)^2)=
      fun q=>zaa w f q*(a q)^2+f q*zaa w (fun q=>(a q)^2) q:=by
    funext q
    exact zxF hf hsq w q
  refine ⟨by simp [hzero],?_,?_⟩
  · intro v
    rw [heq]
    simp only [hz,hd,mul_zero,add_zero]
  · intro v w
    rw [heq,zxE ((zne hf w).mul hsq)
      (hf.mul (zne hsq w)),
      zxF (zne hf w) hsq,
      zxF hf (zne hsq w)]
    simp only [hz,hd,hdd,mul_zero,add_zero]
lemma Zry {E F G a f:Base→ ℝ}
    (hE:ContDiff ℝ ∞ E) (ha:ContDiff ℝ ∞ a) (hf:ContDiff ℝ ∞ f) {p:Base}
    (hzero:a p=0) (hnonneg: ∀ᶠ q in 𝓝 p,0≤ a q):
    zco (fun q=>E q+f q*(a q)^2) F G p=zco E F G p:=by
  obtain ⟨hz,hd,hdd⟩:=Zxo ha hf hzero hnonneg
  have hsq:ContDiff ℝ ∞ (fun q=>f q*(a q)^2):=hf.mul (ha.pow 2)
  have hfirst (v:Base):zaa v (fun q=>E q+f q*(a q)^2)=
      fun q=>zaa v E q+zaa v (fun q=>f q*(a q)^2) q:=by
    funext q
    exact zxE hE hsq v q
  have hsecond (v w:Base):zaa v (zaa w (fun q=>E q+f q*(a q)^2)) p=
      zaa v (zaa w E) p:=by
    rw [hfirst,zxE (zne hE w)
      (zne hsq w),hdd,add_zero]
  unfold zco
  rw [hsecond]
  simp only [hfirst,hd,hz,add_zero]
end RM
end SR
end
section
open Set Filter
open scoped ContDiff Topology Matrix
namespace SR
namespace JP
lemma ZUa
    (e:OpenPartialHomeomorph Base Base) (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {p:Base} (hp:p∈ e.target) (H:zae.Tensor):
    zhD e.symm p (zhD e (e.symm p) H)=H:=by
  have hinv:e ∘ e.symm=ᶠ[𝓝 p] id:=by
    filter_upwards [e.open_target.mem_nhds hp] with q hq
    exact e.right_inv hq
  have hchain:(fderiv ℝ e (e.symm p)).comp (fderiv ℝ e.symm p)=
      ContinuousLinearMap.id ℝ Base:=by
    rw [← fderiv_comp p (he.differentiable (by simp) _) (hi.differentiable (by simp) _),
      hinv.fderiv_eq,fderiv_id]
  have hcancel (v:SM.Base):
      zpv e (e.symm p) (zpv e.symm p v)=v:=by
    change pI
      ((fderiv ℝ e (e.symm p)) (pI.symm
        (pI ((fderiv ℝ e.symm p) (pI.symm v)))))=v
    rw [LinearIsometryEquiv.symm_apply_apply]
    change pI (((fderiv ℝ e (e.symm p)).comp
      (fderiv ℝ e.symm p)) (pI.symm v))=v
    rw [hchain,ContinuousLinearMap.id_apply,LinearIsometryEquiv.apply_symm_apply]
  funext j
  change zae.evaluate (zae.pullback (zpv e (e.symm p)) H)
    (zpv e.symm p (zae.zbV j))
    (zpv e.symm p (zae.zbW j))=H j
  rw [zae.zWj,hcancel,hcancel]
  fin_cases j <;> simp [zae.evaluate,zae.zbV,zae.zbW,SM.dx,SM.dy]
end JP
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Topology Manifold
namespace SR
namespace FS
open JP
local instance XDP:NormedAddCommGroup TF:=inferInstance
local instance XDQ:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance XDN: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZT5 (i:A.centers) (f:Base→ zae.Tensor)
    {x:Base} (hx:x∈ (chart (i:M)).target)
    (ho:A.outer i ((chart (i:M)).symm x)=1):
    A.zbw i (A.zaL A.zap i (fun y=>zaU (f y))) x=f x:=by
  have hb:=A.zb1 i ((chart (i:M)).map_target hx)
  change zdx (localize (i:M) (A.outer i)
    (A.zdm A.zap i (A.zaL A.zap i (fun y=>zaU (f y)))) x)=_
  rw [localize,indicator_of_mem hx]
  simp only [ho,one_pow,one_smul,zdm,zaL,
    (chart (i:M)).right_inv hx]
  rw [(A.zap i).continuousLinearMapAt_symmL hb,zzB]
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Topology Manifold
namespace SR
namespace FS
open JP zbh
local instance Xz9:NormedAddCommGroup TF:=inferInstance
local instance XAa:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance Xz7: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZIH (i:A.centers)
    (e:OpenPartialHomeomorph Base Base) (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    (g h:SmoothMetric M) (χ:Base→ ℝ) (a:SM.Base→ ℝ)
    (htarget:h.inner=g.inner + A.zaL A.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![(a (zac q))^2,0,0]) y)))
    {p:Base} (hp:p∈ e.target) (hactive:A.zbk i (e.symm p)≠ 0):
    A.zbC i e.symm h (zac p)=
      A.zbC i e.symm g (zac p) +
        χ (e.symm p) • ![(a (zac p))^2,0,0]:=by
  have hx:e.symm p∈ (chart (i:M)).target:=by
    by_contra hn
    simp [zbk,hn] at hactive
  have hw:A.weight i ((chart (i:M)).symm (e.symm p))≠ 0:=by
    simpa only [zbk,indicator_of_mem hx] using hactive
  have ho:=A.outer_one i _ (subset_tsupport (A.weight i) hw)
  simp only [zbC,zac.symm_apply_apply]
  rw [htarget,A.zPA,Pi.add_apply,map_add,
    A.ZT5 i _ hx ho,zcP,map_smul,e.right_inv hp,
    ZUa e he hi hp]
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Topology Manifold
namespace SR
namespace FS
open JP zbh
local instance Xb2:NormedAddCommGroup TF:=inferInstance
local instance Xb3:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xb0: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZII (i:A.centers)
    (e:OpenPartialHomeomorph Base Base) (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    (g h:SmoothMetric M) (χ:Base→ ℝ) (a:SM.Base→ ℝ)
    (htarget:h.inner=g.inner + A.zaL A.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![(a (zac q))^2,0,0]) y)))
    {x:SM.Base} (hx:zac.symm x∈ e.target)
    (hactive:A.zbk i (e.symm (zac.symm x))≠ 0):
    A.zbC i e.symm h=ᶠ[𝓝 x] fun y=>A.zbC i e.symm g y +
      χ (e.symm (zac.symm y)) • ![(a y)^2,0,0]:=by
  have ht:=(e.open_target.preimage zac.symm.continuous).mem_nhds hx
  have hn:=(isOpen_ne.preimage ((A.zjk i).continuous.comp
    (hi.continuous.comp zac.symm.continuous))).mem_nhds hactive
  filter_upwards [ht,hn] with y hy hya
  have hh:=A.ZIH i e he hi g h χ a htarget hy hya
  simpa only [zac.apply_symm_apply] using hh
lemma ZJi (i:A.centers)
    (e:OpenPartialHomeomorph Base Base) (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    (g h:SmoothMetric M) {χ:Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    {a:SM.Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    (htarget:h.inner=g.inner + A.zaL A.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![(a (zac q))^2,0,0]) y)))
    {x:SM.Base} (hx:zac.symm x∈ e.target)
    (hactive:A.zbk i (e.symm (zac.symm x))≠ 0)
    (hz:a x=0) (hnonneg: ∀ᶠ y in 𝓝 x,0≤ a y):
    RM.zco (fun y=>A.zbC i e.symm h y 0)
      (fun y=>A.zbC i e.symm h y 1) (fun y=>A.zbC i e.symm h y 2) x=
    RM.zco (fun y=>A.zbC i e.symm g y 0)
      (fun y=>A.zbC i e.symm g y 1) (fun y=>A.zbC i e.symm g y 2) x:=by
  have heq:=A.ZII i e he hi g h χ a htarget hx hactive
  have h0:=heq.mono (fun y hy=>congrFun hy 0)
  have h1:(fun y=>A.zbC i e.symm h y 1)=ᶠ[𝓝 x]
      (fun y=>A.zbC i e.symm g y 1):=
    heq.mono (fun y hy=>by simpa using congrFun hy 1)
  have h2:(fun y=>A.zbC i e.symm h y 2)=ᶠ[𝓝 x]
      (fun y=>A.zbC i e.symm g y 2):=
    heq.mono (fun y hy=>by simpa using congrFun hy 2)
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.cons_val_zero] at h0
  rw [RM.zJN h0 h1 h2]
  exact RM.Zry
    (contDiff_pi.mp (A.zNh i hi g) 0) ha
    (hχ.comp (hi.comp zac.symm.contDiff)) hz hnonneg
lemma Zcy (i:A.centers)
    (e:OpenPartialHomeomorph Base Base) (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    (h:SmoothMetric M) {χ:Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    {a:SM.Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    (htarget:h.inner=g.inner + A.zaL A.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![(a (zac q))^2,0,0]) y)))
    {x:SM.Base} (hx:zac.symm x∈ e.target)
    (hactive:A.zbk i (e.symm (zac.symm x))≠ 0)
    (hz:a x=0) (hnonneg: ∀ᶠ y in 𝓝 x,0≤ a y)
    (hD:NF.gramDet
      (SM.zaa SM.dx (A.zao i e.symm F) x)
      (SM.zaa SM.dy (A.zao i e.symm F) x)≠ 0)
    (hB:RM.zaf (A.zao i e.symm F)
      SM.dy SM.dy x≠ 0) (b c:ℝ):
    let H:=A.zao i e.symm F
    let κ:=RM.zcu
      (RM.zaq H SM.dx SM.dx)
      (RM.zaq H SM.dx SM.dy)
      (RM.zaq H SM.dy SM.dy) x
    VF.zbs H SM.dy (b,c) x κ=
      ((SM.zaa SM.dy (SM.zaa SM.dx H) x ⬝ᵥ
        VF.normalize (RM.zaf H SM.dy SM.dy x))*b +
        Real.sqrt (RM.zaf H SM.dy SM.dy x ⬝ᵥ
          RM.zaf H SM.dy SM.dy x)*c)^2 +
        (RM.zco (fun y=>A.zbC i e.symm h y 0)
          (fun y=>A.zbC i e.symm h y 1)
          (fun y=>A.zbC i e.symm h y 2) x)*b^2:=by
  dsimp only
  rw [VF.ZHk (A.zfM i hi hF.1) x hD hB,
    ← RM.zzh _ _ hD,
    A.zsF i hi hF hactive,
    ← A.ZJi i e he hi g h hχ ha htarget hx hactive hz hnonneg]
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
open JP JP.Perturbation RM zaR za2
local instance Xn6:NormedAddCommGroup TF:=inferInstance
local instance Xn7:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xn4: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
open zbh SV VF
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZA5 [T2Space M] (data:zaI g F) (A₀:SmoothingAtlas M)
    (houter: ∀ i x,x∈ tsupport (A₀.weight i)→ A₀.outer i=ᶠ[𝓝 x] (fun _=>1))
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (i:A₀.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    (hcover:(A₀.zan i:Set JP.Base) ⊆ e.source)
    {a:SM.Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    {n:SM.Base→ NF.Vec} {T U:Set SM.Base}
    (hT:IsCompact T) (hU:IsOpen U) (hTU:T ⊆ U)
    (hn:ContDiffOn ℝ ∞ n U)
    (hI: ∀ p∈ U,Function.Injective (fderiv ℝ (A₀.zao i e.symm F) p))
    (hN: ∀ p∈ U,SM.zaa SM.dx (A₀.zao i e.symm F) p ⬝ᵥ n p=0∧
      SM.zaa SM.dy (A₀.zao i e.symm F) p ⬝ᵥ n p=0∧n p ⬝ᵥ n p=1)
    (hHess: ∀ p∈ U,0 < zai.zcp
      (RM.zcB (A₀.zao i e.symm F)) Prod.fst p SM.dy SM.dy)
    (ha0: ∀ p,0≤ a p)
    (hboundary: ∀ p∈ T,a p=0→
      zaf (A₀.zao i e.symm F) SM.dy SM.dy p≠ 0∧
      normalize (zaf (A₀.zao i e.symm F) SM.dy SM.dy p)≠ -n p)
    {ι:Type} [Finite ι] {Curves:ι→ Set SM.Base}
    (hCurves: ∀ j,IsCompact (Curves j)) (hCurvesT: ∀ j,Curves j ⊆ T)
    {P:Set SM.Base} (hP:P.Finite)
    (hlocal: ∀ p∈ (⋃ j,Curves j) \ P,∃ N:Set SM.Base,IsOpen N∧p∈ N∧
      ∃ f:SM.Base→ ℝ,ContDiffOn ℝ ∞ f N∧
        (∀ x∈ (⋃ j,Curves j) ∩ N,f x=0)∧fderiv ℝ f p (0,1)≠ 0)
    {E:Set SM.Base} (hE:E.Finite) (hET:E ⊆ T) (haE: ∀ x∈ E,0 < a x)
    (slopeBound:ℝ) (hSlope:0≤ slopeBound)
    {b c:ι→ SM.Base→ ℝ}
    (hb: ∀ j,ContDiff ℝ ∞ (b j)) (hc: ∀ j,ContDiff ℝ ∞ (c j))
    (hbc: ∀ j,∀ x∈ Curves j,b j x≠ 0 ∨ c j x≠ 0)
    (S:TopologicalSpace.Opens JP.Base)
    (hSc:IsCompact (closure (S:Set JP.Base))) (hTS:MapsTo e e.source S)
    (hST:zac '' closure (S:Set JP.Base) ⊆ T)
    (K:Set JP.Base) (hK:IsCompact K) (hKS:K ⊆ S)
    (hKA:e.symm '' K ⊆ (A₀.zan i:Set JP.Base))
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (haoff: ∀ p ∉ K,a (zac p)=0)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0)
    (h:SmoothMetric M)
    (htarget:h.inner=g.inner + A₀.zaL A₀.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![(a (zac q))^2,0,0]) y)))
    {C:Set JP.Base} (hC:IsCompact C)
    (hCS:C ⊆ (S:Set JP.Base) ∩ e.target)
    (hCurveC: ∀ j x,x∈ Curves j→ zac.symm x∈ C)
    (hactiveC: ∀ p∈ C,A₀.zbk i (e.symm p)≠ 0)
    (hEC: ∀ x∈ E,zac.symm x∈ C)
    (hold: ∀ j,∀ x∈ Curves j,a x=0→
      let H:=A₀.zao i e.symm F
      let κ:=zcu (zaq H SM.dx SM.dx)
        (zaq H SM.dx SM.dy) (zaq H SM.dy SM.dy) x
      0 < zbs H SM.dy (b j x,c j x) x κ)
    {σ:Type} [Fintype σ] [DecidableEq σ]
    (left right:σ→ ι) (x:σ→ SM.Base) (hxinj:Function.Injective x)
    (hxE: ∀ j,x j∈ E)
    {V:Set SM.Base} (hV:IsOpen V) (hxV: ∀ j,x j∈ V)
    (honly: ∀ j k,x j∈ Curves k→ k=left j ∨ k=right j)
    (hfirst: ∀ j,b (left j) (x j)≠ 0∧b (right j) (x j)≠ 0)
    (hslopes: ∀ j,|c (left j) (x j)/b (left j) (x j)| ≤ slopeBound∧
      |c (right j) (x j)/b (right j) (x j)| ≤ slopeBound)
 :
    ∀ ε:ℝ,0 < ε→ ∀ ζ:ℝ,0 < ζ→
    ∃ z:ℝ,0 < z∧z < ζ∧z≤ 1∧ ∃ W:M→ Space,
      IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W)∧
      (∀ p∈ C,zaO (A₀.zao i e.symm W) z (zac p)∈
        zcG)∧
      (∀ j x,x∈ Curves j→
        RM.zaf (A₀.zao i e.symm W) (b j x,c j x) (b j x,c j x) x≠ 0∧
        VF.normalize (RM.zaf (A₀.zao i e.symm W)
          (b j x,c j x) (b j x,c j x) x)≠
          -zbt (zaO (A₀.zao i e.symm W) z x))∧
      (∀ x∈ E,∀ r s:ℝ,|r| ≤ slopeBound→ |s| ≤ slopeBound→
        let H:=A₀.zao i e.symm W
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
      (∃ U₀:Set SM.Base,IsOpen U₀∧zac '' C ⊆ U₀∧
        ∃ ν:SM.Base→ NF.Vec,ContDiffOn ℝ ∞ ν U₀∧
          (∀ p∈ U₀,ν p ⬝ᵥ ν p=1)∧
          (∀ p∈ U₀,∀ v:SM.Base,
            SM.zaa v (A₀.zao i e.symm W) p ⬝ᵥ ν p=0)∧
          (∀ p∈ U₀,p ∉ V→ ν p=
            zbt (zaO (A₀.zao i e.symm W) z p))∧
          (∀ j p,p∈ Curves j→ ν p≠ -normalize
            (zaf (A₀.zao i e.symm W) (b j p,c j p) (b j p,c j p) p))∧
          ∀ j,
            let H:=A₀.zao i e.symm W
            let κ:=zcu (zaq H SM.dx SM.dx)
              (zaq H SM.dx SM.dy) (zaq H SM.dy SM.dy) (x j)
            0 < zbs H (b (left j) (x j),c (left j) (x j))
              (b (right j) (x j),c (right j) (x j)) (x j) κ∧
            0 < zbs H (b (right j) (x j),c (right j) (x j))
              (b (left j) (x j),c (left j) (x j)) (x j) κ∧
            0 < zaf H (b (left j) (x j),c (left j) (x j))
              (b (left j) (x j),c (left j) (x j)) (x j) ⬝ᵥ ν (x j)∧
            0 < zaf H (b (right j) (x j),c (right j) (x j))
              (b (right j) (x j),c (right j) (x j)) (x j) ⬝ᵥ ν (x j))∧
      ∃ G:M→ Space,∃ _hG:ContMDiff pM sM ∞ G,
        A₀.WB 1 3 ε (G-F)∧
        ∃ V:M→ Space,ContMDiff pM sM ∞ V∧
          A₀.WB 1 2 (z^8) (W-V)∧
          (∀ p ∉ tsupport (A₀.weight i),V=ᶠ[𝓝 p] G)∧
        ∀ p ∉ A₀.zev i e K,V=ᶠ[𝓝 p] G:=by
  have hFiso:IsSmoothIsometricImmersion M g F:=⟨hF,fun p v w=>by rw [hmetric]; rfl⟩
  have hs: ∀ j,∀ x∈ Curves j,a x=0→
      0 < ((SM.zaa SM.dy (SM.zaa SM.dx
        (A₀.zao i e.symm F)) x ⬝ᵥ
        normalize (zaf (A₀.zao i e.symm F) SM.dy SM.dy x))*b j x +
        Real.sqrt (zaf (A₀.zao i e.symm F) SM.dy SM.dy x ⬝ᵥ
          zaf (A₀.zao i e.symm F) SM.dy SM.dy x)*c j x)^2 + (zco (fun y=>A₀.zbC i e.symm h y 0)
        (fun y=>A₀.zbC i e.symm h y 1)
        (fun y=>A₀.zbC i e.symm h y 2) x)*(b j x)^2:=by
    intro j x hx hz
    have hcx:=hCurveC j x hx
    have hd:=RM.zfX _ (hI x (hTU (hCurvesT j hx)))
    rw [← A₀.Zcy i e he hi hFiso h hχ ha htarget
      (hCS hcx).2 (hactiveC _ hcx) hz (Filter.Eventually.of_forall ha0) hd
      (hboundary x (hCurvesT j hx) hz).1 (b j x) (c j x)]
    exact hold j x hx hz
  exact data.ZA9 A₀ houter hF hmetric i e he hi hχ hχc hχs hcover
    ha hT hU hTU hn hI hN hHess (fun p _=>ha0 p) hboundary hCurves hCurvesT hP hlocal
    hE hET haE slopeBound hSlope hb hc hbc S hSc hTS hST K hK hKS hKA hone haoff
    ℓ hℓx hℓy h htarget hC hCS hCurveC hactiveC hEC hs left right x hxinj hxE
    hV hxV honly hfirst hslopes
end zaI
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP JP.Perturbation RM zaR za2
local instance Xoc:NormedAddCommGroup TF:=inferInstance
local instance Xod:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xoa: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
open zbh SV VF
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZA6 [T2Space M] (data:zaI g F) (A₀:SmoothingAtlas M)
    (houter: ∀ i x,x∈ tsupport (A₀.weight i)→ A₀.outer i=ᶠ[𝓝 x] (fun _=>1))
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (i:A₀.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    (hcover:(A₀.zan i:Set JP.Base) ⊆ e.source)
    {a:SM.Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    {n:SM.Base→ NF.Vec} {T U:Set SM.Base}
    (hT:IsCompact T) (hU:IsOpen U) (hTU:T ⊆ U)
    (hn:ContDiffOn ℝ ∞ n U)
    (hI: ∀ p∈ U,Function.Injective (fderiv ℝ (A₀.zao i e.symm F) p))
    (hN: ∀ p∈ U,SM.zaa SM.dx (A₀.zao i e.symm F) p ⬝ᵥ n p=0∧
      SM.zaa SM.dy (A₀.zao i e.symm F) p ⬝ᵥ n p=0∧n p ⬝ᵥ n p=1)
    (hHess: ∀ p∈ U,0 < zai.zcp
      (RM.zcB (A₀.zao i e.symm F)) Prod.fst p SM.dy SM.dy)
    (ha0: ∀ p,0≤ a p)
    (hboundary: ∀ p∈ T,a p=0→
      zaf (A₀.zao i e.symm F) SM.dy SM.dy p≠ 0∧
      normalize (zaf (A₀.zao i e.symm F) SM.dy SM.dy p)≠ -n p)
    {ι:Type} [Finite ι] {Curves:ι→ Set SM.Base}
    (hCurves: ∀ j,IsCompact (Curves j)) (hCurvesT: ∀ j,Curves j ⊆ T)
    {P:Set SM.Base} (hP:P.Finite)
    (hlocal: ∀ p∈ (⋃ j,Curves j) \ P,∃ N:Set SM.Base,IsOpen N∧p∈ N∧
      ∃ f:SM.Base→ ℝ,ContDiffOn ℝ ∞ f N∧
        (∀ x∈ (⋃ j,Curves j) ∩ N,f x=0)∧fderiv ℝ f p (0,1)≠ 0)
    {E:Set SM.Base} (hE:E.Finite) (hET:E ⊆ T) (haE: ∀ x∈ E,0 < a x)
    (slopeBound:ℝ) (hSlope:0≤ slopeBound)
    {b c:ι→ SM.Base→ ℝ}
    (hb: ∀ j,ContDiff ℝ ∞ (b j)) (hc: ∀ j,ContDiff ℝ ∞ (c j))
    (hbc: ∀ j,∀ x∈ Curves j,b j x≠ 0 ∨ c j x≠ 0)
    (S:TopologicalSpace.Opens JP.Base)
    (hSc:IsCompact (closure (S:Set JP.Base))) (hTS:MapsTo e e.source S)
    (hST:zac '' closure (S:Set JP.Base) ⊆ T)
    (K:Set JP.Base) (hK:IsCompact K) (hKS:K ⊆ S)
    (hKA:e.symm '' K ⊆ (A₀.zan i:Set JP.Base))
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (haoff: ∀ p ∉ K,a (zac p)=0)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0)
    (h:SmoothMetric M)
    (htarget:h.inner=g.inner + A₀.zaL A₀.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![(a (zac q))^2,0,0]) y)))
    {C:Set JP.Base} (hC:IsCompact C)
    (hCS:C ⊆ (S:Set JP.Base) ∩ e.target)
    (hCurveC: ∀ j x,x∈ Curves j→ zac.symm x∈ C)
    (hactiveC: ∀ p∈ C,A₀.zbk i (e.symm p)≠ 0)
    (hEC: ∀ x∈ E,zac.symm x∈ C)
    (hold: ∀ j,∀ x∈ Curves j,a x=0→
      let H:=A₀.zao i e.symm F
      let κ:=zcu (zaq H SM.dx SM.dx)
        (zaq H SM.dx SM.dy) (zaq H SM.dy SM.dy) x
      0 < zbs H SM.dy (b j x,c j x) x κ)
    {σ:Type} [Fintype σ] [DecidableEq σ]
    (left right:σ→ ι) (x:σ→ SM.Base) (hxinj:Function.Injective x)
    (hxE: ∀ j,x j∈ E)
    {V:Set SM.Base} (hV:IsOpen V) (hxV: ∀ j,x j∈ V)
    (honly: ∀ j k,x j∈ Curves k→ k=left j ∨ k=right j)
    (hfirst: ∀ j,b (left j) (x j)≠ 0∧b (right j) (x j)≠ 0)
    (hslopes: ∀ j,|c (left j) (x j)/b (left j) (x j)| ≤ slopeBound∧
      |c (right j) (x j)/b (right j) (x j)| ≤ slopeBound)    (B:SmoothingAtlas M) (curves:ι→ zcb B)
    (n₀:zct F)
    (hglobal: ∀ j p,p∈ (curves j).carrier→ (curves j).second F p≠ 0∧
      sC (n₀.vector p)≠ -normalize ((curves j).second F p))
    {D:Set M} (hD:IsOpen D) (hDr:interior (closure D)=D)
    (hDs:closure D ⊆ (chart (i:M)).source)
    (hDe:MapsTo (chart (i:M)) (closure D) e.source)
    (hDw: ∀ p∈ closure D,A₀.weight i p≠ 0)
    (E₀:Set M) (hE₀:E₀.Finite) (hE₀f:Disjoint E₀ (frontier D))
    (hsupport:A₀.zev i e K=closure D)
    (hDC: ∀ p∈ closure D,e (chart (i:M) p)∈ C)
    (hcurveChart: ∀ j p,p∈ (curves j).carrier→ p∈ closure D→
      zac (e (chart (i:M) p))∈ Curves j)
    (hvector: ∀ j p,p∈ (curves j).carrier→ p∈ closure D→
      (b j (zac (e (chart (i:M) p))),c j (zac (e (chart (i:M) p))))=
        fderiv ℝ (zbS ((curves j).index:M) (curves j).phase (i:M) e)
          ((curves j).coordinate p) SM.dy)
    (hworldBoundary: ∀ p∈ frontier D,
      zaf (A₀.zao i e.symm F) SM.dy SM.dy
        (zac (e (chart (i:M) p)))≠ 0∧
      sC (n₀.vector p)≠ -normalize (zaf (A₀.zao i e.symm F)
        SM.dy SM.dy (zac (e (chart (i:M) p)))))
    (haFrontier: ∀ p∈ frontier D,a (zac (e (chart (i:M) p)))=0)
    (hpositive: ∀ j p,p∈ (curves j).carrier→ p∈ frontier D→
      0 < (curves j).second F p ⬝ᵥ sC (n₀.vector p))
    (hVfrontier: ∀ p∈ frontier D,zac (e (chart (i:M) p)) ∉ V)
    (hσD: ∀ j,(zas (i:M) e).symm (x j)∈ E₀ ∩ D):
    ∀ ε:ℝ,0 < ε→ ∀ ζ:ℝ,0 < ζ→
    ∃ z:ℝ,0 < z∧z < ζ∧z≤ 1∧ ∃ W:M→ Space,
      IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W)∧
      ∃ N:zct W,
        (∀ j p,p∈ (curves j).carrier→ (curves j).second W p≠ 0∧
          sC (N.vector p)≠ -normalize ((curves j).second W p))∧
        (∀ p∈ E₀,p ∉ D→ N.vector p=A₀.zef W n₀.vector p)∧
        (∀ j,
          let H:=A₀.zao i e.symm W
          let κ:=zcu (zaq H SM.dx SM.dx)
            (zaq H SM.dx SM.dy) (zaq H SM.dy SM.dy) (x j)
          let p:=(zas (i:M) e).symm (x j)
          0 < zbs H (b (left j) (x j),c (left j) (x j))
            (b (right j) (x j),c (right j) (x j)) (x j) κ∧
          0 < zbs H (b (right j) (x j),c (right j) (x j))
            (b (left j) (x j),c (left j) (x j)) (x j) κ∧
          0 < zaf H (b (left j) (x j),c (left j) (x j))
            (b (left j) (x j),c (left j) (x j)) (x j) ⬝ᵥ sC (N.vector p)∧
          0 < zaf H (b (right j) (x j),c (right j) (x j))
            (b (right j) (x j),c (right j) (x j)) (x j) ⬝ᵥ sC (N.vector p))∧
      ∃ G:M→ Space,∃ _hG:ContMDiff pM sM ∞ G,
        A₀.WB 1 3 ε (G-F)∧
        ∃ V:M→ Space,ContMDiff pM sM ∞ V∧
          A₀.WB 1 2 (z^8) (W-V)∧
          (∀ p ∉ tsupport (A₀.weight i),V=ᶠ[𝓝 p] G)∧
          ∀ p ∉ A₀.zev i e K,V=ᶠ[𝓝 p] G:=by
  classical
  have:Fintype ι:=Fintype.ofFinite ι
  have hFiso:IsSmoothIsometricImmersion M g F:=⟨hF,fun p v w=>by rw [hmetric]; rfl⟩
  obtain ⟨ρ,hρ,hextend⟩:=A₀.zXQ B hFiso n₀ houter
    curves hglobal i e he hi hD hDr hDs hDe hDw E₀ hE₀ hE₀f
    (fun j p=>(b j p,c j p)) (fun j=>(hb j).continuous.prodMk (hc j).continuous)
    hvector hworldBoundary hpositive (fun j p hp hpf=>
      hold j _ (hcurveChart j p hp (frontier_subset_closure hpf)) (haFrontier p hpf))
  intro ε hε ζ hζ
  let ε₀:=min ε (ρ/4)
  let ζ₀:=min ζ (ρ/4)
  have hε₀:0 < ε₀:=lt_min hε (by positivity)
  have hζ₀:0 < ζ₀:=lt_min hζ (by positivity)
  obtain ⟨z,hz,hzζ,hz1,W,hW,hdata,hreg,havoid,hcross,hlocal,hrest⟩:=
    data.ZA5 A₀ houter hF hmetric i e he hi hχ hχc hχs hcover
      ha hT hU hTU hn hI hN hHess ha0 hboundary hCurves hCurvesT hP hlocal
      hE hET haE slopeBound hSlope hb hc hbc S hSc hTS hST K hK hKS hKA hone haoff
      ℓ hℓx hℓy h htarget hC hCS hCurveC hactiveC hEC hold left right x hxinj hxE
      hV hxV honly hfirst hslopes ε₀ hε₀ ζ₀ hζ₀
  obtain ⟨U₀,hU₀,hCU₀,ν,hν,hunit,hnormal,hcanonical,hνavoid,hνcross⟩:=hlocal
  obtain ⟨G,hG,hGF,V₀,hV₀,hWV,hVouter,hVsupport⟩:=hrest
  have hsmall:ε₀+z^8 < ρ:=by
    have hz8:z^8≤ z:=calc
      z^8=z*z^7:=by ring
      _≤ z*1:=mul_le_mul_of_nonneg_left (pow_le_one₀ hz.le hz1) hz.le
      _=z:=mul_one _
    have heps:ε₀≤ ρ/4:=min_le_right _ _
    have hzz:z < ρ/4:=hzζ.trans_le (min_le_right _ _)
    linarith
  have hGF₂:A₀.WB 1 2 ε₀ (G-F):=fun j=>(hGF j).zaH (by decide)
  obtain ⟨N,hNav,hNmatch⟩:=hextend G V₀ W hG hV₀ h hW ε₀ (z^8) hε₀.le
    (pow_nonneg hz.le _) hsmall hGF₂ hWV
    (fun p hp=>hVsupport p (by rwa [hsupport])) z U₀ hU₀ ν hν hunit hnormal
    (fun p hp=>hCU₀ ⟨e (chart (i:M) p),hDC p hp,rfl⟩)
    (fun p hp=>hcanonical _ (hCU₀ ⟨e (chart (i:M) p),hDC p (frontier_subset_closure hp),rfl⟩)
      (hVfrontier p hp))
    (fun j p hp hpD=>⟨(havoid j _ (hcurveChart j p hp (subset_closure hpD))).1,
      hνavoid j _ (hcurveChart j p hp (subset_closure hpD))⟩)
  refine ⟨z,hz,hzζ.trans_le (min_le_left _ _),hz1,W,hW,hdata,N,hNav,
    (fun p hp hpD=>(hNmatch p hp).2 hpD),?_,G,hG,?_,V₀,hV₀,hWV,hVouter,hVsupport⟩
  · intro j
    have hxT:x j∈ (zas (i:M) e).target:=by
      constructor
      · change zac.symm (x j)∈ e.target
        exact (hCS (hEC _ (hxE j))).2
      · change e.symm (zac.symm (x j))∈ (chart (i:M)).target
        have ha:=hactiveC _ (hEC _ (hxE j))
        by_contra hh
        simp only [SmoothingAtlas.zbk,indicator_of_notMem hh] at ha
        exact ha rfl
    have heq:sC (N.vector ((zas (i:M) e).symm (x j)))=ν (x j):=by
      rw [(hNmatch _ (hσD j).1).1 (hσD j).2,A₀.zAM]
      exact congrArg ν ((zas (i:M) e).right_inv hxT)
    dsimp only
    rw [heq]
    exact hνcross j
  · exact fun j=>(hGF j).mono_const (min_le_left _ _)
end zaI
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP JP.Perturbation RM zaR za2
local instance Xnu:NormedAddCommGroup TF:=inferInstance
local instance Xnv:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xns: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zaI
open zbh SV VF
variable {g:SmoothMetric M} {F:M→ Space}
lemma ZAX [T2Space M] (data:zaI g F) (A₀:SmoothingAtlas M)
    (houter: ∀ i x,x∈ tsupport (A₀.weight i)→ A₀.outer i=ᶠ[𝓝 x] (fun _=>1))
    (hF:ContMDiff pM sM ∞ F) (hmetric:g.inner=zaA F)
    (i:A₀.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    (hcover:(A₀.zan i:Set JP.Base) ⊆ e.source)
    {a:SM.Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    {n:SM.Base→ NF.Vec} {T U:Set SM.Base}
    (hT:IsCompact T) (hU:IsOpen U) (hTU:T ⊆ U)
    (hn:ContDiffOn ℝ ∞ n U)
    (hI: ∀ p∈ U,Function.Injective (fderiv ℝ (A₀.zao i e.symm F) p))
    (hN: ∀ p∈ U,SM.zaa SM.dx (A₀.zao i e.symm F) p ⬝ᵥ n p=0∧
      SM.zaa SM.dy (A₀.zao i e.symm F) p ⬝ᵥ n p=0∧n p ⬝ᵥ n p=1)
    (hHess: ∀ p∈ U,0 < zai.zcp
      (RM.zcB (A₀.zao i e.symm F)) Prod.fst p SM.dy SM.dy)
    (ha0: ∀ p,0≤ a p)
    (hboundary: ∀ p∈ T,a p=0→
      zaf (A₀.zao i e.symm F) SM.dy SM.dy p≠ 0∧
      normalize (zaf (A₀.zao i e.symm F) SM.dy SM.dy p)≠ -n p)
    {ι:Type} [Finite ι] {Curves:ι→ Set SM.Base}
    (hCurves: ∀ j,IsCompact (Curves j)) (hCurvesT: ∀ j,Curves j ⊆ T)
    {P:Set SM.Base} (hP:P.Finite)
    (hlocal: ∀ p∈ (⋃ j,Curves j) \ P,∃ N:Set SM.Base,IsOpen N∧p∈ N∧
      ∃ f:SM.Base→ ℝ,ContDiffOn ℝ ∞ f N∧
        (∀ x∈ (⋃ j,Curves j) ∩ N,f x=0)∧fderiv ℝ f p (0,1)≠ 0)
    {E:Set SM.Base} (hE:E.Finite) (hET:E ⊆ T) (haE: ∀ x∈ E,0 < a x)
    (slopeBound:ℝ) (hSlope:0≤ slopeBound)
    {b c:ι→ SM.Base→ ℝ}
    (hb: ∀ j,ContDiff ℝ ∞ (b j)) (hc: ∀ j,ContDiff ℝ ∞ (c j))
    (hbc: ∀ j,∀ x∈ Curves j,b j x≠ 0 ∨ c j x≠ 0)
    (S:TopologicalSpace.Opens JP.Base)
    (hSc:IsCompact (closure (S:Set JP.Base))) (hTS:MapsTo e e.source S)
    (hST:zac '' closure (S:Set JP.Base) ⊆ T)
    (K:Set JP.Base) (hK:IsCompact K) (hKS:K ⊆ S)
    (hKA:e.symm '' K ⊆ (A₀.zan i:Set JP.Base))
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (haoff: ∀ p ∉ K,a (zac p)=0)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0)
    (h:SmoothMetric M)
    (htarget:h.inner=g.inner + A₀.zaL A₀.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![(a (zac q))^2,0,0]) y)))
    {C:Set JP.Base} (hC:IsCompact C)
    (hCS:C ⊆ (S:Set JP.Base) ∩ e.target)
    (hCurveC: ∀ j x,x∈ Curves j→ zac.symm x∈ C)
    (hactiveC: ∀ p∈ C,A₀.zbk i (e.symm p)≠ 0)
    (hEC: ∀ x∈ E,zac.symm x∈ C)
    (hold: ∀ j,∀ x∈ Curves j,a x=0→
      let H:=A₀.zao i e.symm F
      let κ:=zcu (zaq H SM.dx SM.dx)
        (zaq H SM.dx SM.dy) (zaq H SM.dy SM.dy) x
      0 < zbs H SM.dy (b j x,c j x) x κ)
    {σ:Type} [Fintype σ] [DecidableEq σ]
    (left right:σ→ ι) (x:σ→ SM.Base) (hxinj:Function.Injective x)
    (hxE: ∀ j,x j∈ E)
    {V:Set SM.Base} (hV:IsOpen V) (hxV: ∀ j,x j∈ V)
    (honly: ∀ j k,x j∈ Curves k→ k=left j ∨ k=right j)
    (hfirst: ∀ j,b (left j) (x j)≠ 0∧b (right j) (x j)≠ 0)
    (hslopes: ∀ j,|c (left j) (x j)/b (left j) (x j)| ≤ slopeBound∧
      |c (right j) (x j)/b (right j) (x j)| ≤ slopeBound)    (B:SmoothingAtlas M) (curves:ι→ zcb B)
    (n₀:zct F)
    (hglobal: ∀ j p,p∈ (curves j).carrier→ (curves j).second F p≠ 0∧
      sC (n₀.vector p)≠ -normalize ((curves j).second F p))
    {D:Set M} (hD:IsOpen D) (hDr:interior (closure D)=D)
    (hDs:closure D ⊆ (chart (i:M)).source)
    (hDe:MapsTo (chart (i:M)) (closure D) e.source)
    (hDw: ∀ p∈ closure D,A₀.weight i p≠ 0)
    (E₀:Set M) (hE₀:E₀.Finite) (hE₀f:Disjoint E₀ (frontier D))
    (hsupport:A₀.zev i e K=closure D)
    (hDC: ∀ p∈ closure D,e (chart (i:M) p)∈ C)
    (hcurveChart: ∀ j p,p∈ (curves j).carrier→ p∈ closure D→
      zac (e (chart (i:M) p))∈ Curves j)
    (hvector: ∀ j p,p∈ (curves j).carrier→ p∈ closure D→
      (b j (zac (e (chart (i:M) p))),c j (zac (e (chart (i:M) p))))=
        fderiv ℝ (zbS ((curves j).index:M) (curves j).phase (i:M) e)
          ((curves j).coordinate p) SM.dy)
    (hworldBoundary: ∀ p∈ frontier D,
      zaf (A₀.zao i e.symm F) SM.dy SM.dy
        (zac (e (chart (i:M) p)))≠ 0∧
      sC (n₀.vector p)≠ -normalize (zaf (A₀.zao i e.symm F)
        SM.dy SM.dy (zac (e (chart (i:M) p)))))
    (haFrontier: ∀ p∈ frontier D,a (zac (e (chart (i:M) p)))=0)
    (hpositive: ∀ j p,p∈ (curves j).carrier→ p∈ frontier D→
      0 < (curves j).second F p ⬝ᵥ sC (n₀.vector p))
    (hVfrontier: ∀ p∈ frontier D,zac (e (chart (i:M) p)) ∉ V)
    (hσD: ∀ j,(zas (i:M) e).symm (x j)∈ E₀ ∩ D)    (hinsideCover: ∀ p∈ E₀,p∈ D→ ∃ s,(zas (i:M) e).symm (x s)=p)
    (hglobalCross: ∀ j k,j≠ k→ ∀ p∈ E₀,
      p∈ (curves j).carrier→ p∈ (curves k).carrier→
      (0 < (curves j).second F p ⬝ᵥ sC (n₀.vector p)∧
       0 < (curves k).second F p ⬝ᵥ sC (n₀.vector p))∧
      0 < (curves j).crossing (curves k) F p∧0 < (curves k).crossing (curves j) F p):
    ∃ W:M→ Space,IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W)∧
      ∃ N:zct W,
        (∀ j p,p∈ (curves j).carrier→ (curves j).second W p≠ 0∧
          sC (N.vector p)≠ -normalize ((curves j).second W p))∧
        ∀ j k,j≠ k→ ∀ p∈ E₀,p∈ (curves j).carrier→ p∈ (curves k).carrier→
          (0 < (curves j).second W p ⬝ᵥ sC (N.vector p)∧
           0 < (curves k).second W p ⬝ᵥ sC (N.vector p))∧
          0 < (curves j).crossing (curves k) W p∧0 < (curves k).crossing (curves j) W p:=by
  classical
  have:Fintype ι:=Fintype.ofFinite ι
  have hFiso:IsSmoothIsometricImmersion M g F:=⟨hF,fun p v w=>by rw [hmetric]; rfl⟩
  obtain ⟨ρ,hρ,houtside⟩:=A₀.Zyj B hFiso n₀
    houter curves hDr hE₀ hglobalCross
  have hsmall:0 < ρ/4:=by positivity
  obtain ⟨z,hz,hzρ,hz1,W,hW,hdata,N,hNav,hNout,hNcross,G,hG,hGF,V₀,hV₀,hWV,hVouter,hVsupport⟩:=
    data.ZA6 A₀ houter hF hmetric i e he hi hχ hχc hχs hcover
      ha hT hU hTU hn hI hN hHess ha0 hboundary hCurves hCurvesT hP hlocal
      hE hET haE slopeBound hSlope hb hc hbc S hSc hTS hST K hK hKS hKA hone haoff
      ℓ hℓx hℓy h htarget hC hCS hCurveC hactiveC hEC hold left right x hxinj hxE
      hV hxV honly hfirst hslopes B curves n₀ hglobal hD hDr hDs hDe hDw E₀ hE₀ hE₀f
      hsupport hDC hcurveChart hvector hworldBoundary haFrontier hpositive hVfrontier hσD
      (ρ/4) hsmall (ρ/4) hsmall
  have hz8:z^8≤ z:=calc
    z^8=z*z^7:=by ring
    _≤ z*1:=mul_le_mul_of_nonneg_left (pow_le_one₀ hz.le hz1) hz.le
    _=z:=mul_one _
  have hsum:ρ/4+z^8 < ρ:=by linarith
  have hout:=houtside G V₀ W hG hV₀ h hW (ρ/4) (z^8) hsmall.le (pow_nonneg hz.le _)
    hsum (fun j=>(hGF j).zaH (by decide)) hWV
    (fun p hp=>hVsupport p (by rwa [hsupport])) N hNout
  have hsource (p:M) (hp:p∈ D):p∈ (zas (i:M) e).source:=
    ⟨hDs (subset_closure hp),hDe (subset_closure hp)⟩
  have hsecond (j:ι) (p:M) (hp:p∈ (curves j).carrier) (hpD:p∈ D):
      (curves j).second W p=zaf (A₀.zao i e.symm W)
        (b j (zac (e (chart (i:M) p))),c j (zac (e (chart (i:M) p))))
        (b j (zac (e (chart (i:M) p))),c j (zac (e (chart (i:M) p))))
        (zac (e (chart (i:M) p))):=by
    rw [(curves j).zGE A₀ i e he hi hW hp (hsource p hpD)
      (hDw p (subset_closure hpD)),← hvector j p hp (subset_closure hpD)]
  have hcrossing (j k:ι) (p:M) (hpj:p∈ (curves j).carrier)
      (hpk:p∈ (curves k).carrier) (hpD:p∈ D):=
    (curves j).zKe (curves k) A₀ i e he hi hW hpj hpk (hsource p hpD)
      (hDw p (subset_closure hpD))
  refine ⟨W,hW,hdata,N,hNav,?_⟩
  intro j k hjk p hpE hpj hpk
  by_cases hpD:p∈ D
  · obtain ⟨s,hsp⟩:=hinsideCover p hpE hpD
    have hxT:x s∈ (zas (i:M) e).target:=by
      constructor
      · change zac.symm (x s)∈ e.target
        exact (hCS (hEC _ (hxE s))).2
      · change e.symm (zac.symm (x s))∈ (chart (i:M)).target
        have hh:=hactiveC _ (hEC _ (hxE s))
        by_contra hn
        simp only [SmoothingAtlas.zbk,indicator_of_notMem hn] at hh
        exact hh rfl
    have hxp:zac (e (chart (i:M) p))=x s:=by
      rw [← hsp]
      exact (zas (i:M) e).right_inv hxT
    have hj:j=left s ∨ j=right s:=by
      apply honly s j
      rw [← hxp]
      exact hcurveChart j p hpj (subset_closure hpD)
    have hk:k=left s ∨ k=right s:=by
      apply honly s k
      rw [← hxp]
      exact hcurveChart k p hpk (subset_closure hpD)
    have hjk':=hcrossing j k p hpj hpk hpD
    have hkj':=hcrossing k j p hpk hpj hpD
    dsimp only at hjk' hkj'
    rw [← hvector j p hpj (subset_closure hpD),← hvector k p hpk (subset_closure hpD)] at hjk'
    rw [← hvector k p hpk (subset_closure hpD),← hvector j p hpj (subset_closure hpD)] at hkj'
    rw [hsecond j p hpj hpD,hsecond k p hpk hpD,hjk',hkj',hxp]
    have hs:=hNcross s
    dsimp only at hs
    rw [hsp] at hs
    rcases hj with hj | hj <;> rcases hk with hk | hk
    · exact (hjk (hj.trans hk.symm)).elim
    · subst j; subst k
      exact ⟨⟨hs.2.2.1,hs.2.2.2⟩,hs.1,hs.2.1⟩
    · subst j; subst k
      exact ⟨⟨hs.2.2.2,hs.2.2.1⟩,hs.2.1,hs.1⟩
    · exact (hjk (hj.trans hk.symm)).elim
  · exact hout j k hjk p hpE hpD hpj hpk
end zaI
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
open zbh RM SM
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
lemma Zg5 (q p:M):
    zas q (OpenPartialHomeomorph.refl JP.Base) p=ccV q p:=rfl
lemma Zg6 (q:M) (x:SM.Base):
    (zas q (OpenPartialHomeomorph.refl JP.Base)).symm x=
      (ccV q).symm x:=by
  simp [Zg7,FS.chart,zoP,
    zdn,pM,zac,za9]
lemma zPl (q:M):
    (zas q (OpenPartialHomeomorph.refl JP.Base)).source=
      (ccV q).source:=by
  simp [zas,FS.chart,ccV]
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
open zbh RM SM
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma zPn (p q:M)
    (e f:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    (hf:ContDiff ℝ ∞ f) (hfi:ContDiff ℝ ∞ f.symm)
    {a:M} (hp:a∈ (zas p e).source)
    (hq:a∈ (zas q f).source):
    Function.Injective (fderiv ℝ (zbS p e q f) (zas p e a)):=by
  have hh:=zG1 p q p e f e hi hf hfi he hp hq hp
  rw [zG2 p e ((zas p e).map_source hp)] at hh
  intro v w hvw
  have hv:=congrArg (fun L:Base→L[ℝ] Base=>L v) hh
  have hw:=congrArg (fun L:Base→L[ℝ] Base=>L w) hh
  simp only [ContinuousLinearMap.id_apply,ContinuousLinearMap.comp_apply] at hv hw
  exact hv.trans ((congrArg (fderiv ℝ (zbS q f p e)
    (zas q f a)) hvw).trans hw.symm)
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
open SM RM zbh zai
namespace zai
public def zwx (L:Base→L[ℝ] Base):Base:=((L dx).1,(L dy).1)
lemma zXl (L:Base→L[ℝ] Base) (v:Base):
    za5 (zwx L) v=(L v).1:=by
  have hv:v=v.1 • dx + v.2 • dy:=by ext <;> simp [dx,dy]
  conv_rhs=>rw [hv]
  simp only [map_add,map_smul,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
  change (L dx).1*v.1 + (L dy).1*v.2=_
  ring
lemma ZIx {T:Base→ Base} {x:Base} (hT:DifferentiableAt ℝ T x):
    zaz (Prod.fst ∘ T) x=zwx (fderiv ℝ T x):=by
  have hd:=((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp x hT.hasFDerivAt).fderiv
  change fderiv ℝ (Prod.fst ∘ T) x=_ at hd
  rw [zaz,hd]
  rfl
end zai
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma ZI6 (q₀ q₁ q₂:M)
    (e₀ e₁ e₂:OpenPartialHomeomorph JP.Base JP.Base)
    (he₀:ContDiff ℝ ∞ e₀) (hi₀:ContDiff ℝ ∞ e₀.symm)
    (he₁:ContDiff ℝ ∞ e₁) (hi₁:ContDiff ℝ ∞ e₁.symm)
    (he₂:ContDiff ℝ ∞ e₂)
    {p:M} (h₀:p∈ (zas q₀ e₀).source)
    (h₁:p∈ (zas q₁ e₁).source)
    (h₂:p∈ (zas q₂ e₂).source)
    (hcross:zde
      (zwx (fderiv ℝ (zbS q₀ e₀ q₁ e₁) (zas q₀ e₀ p)))
      (zwx (fderiv ℝ (zbS q₀ e₀ q₂ e₂) (zas q₀ e₀ p)))≠ 0):
    (fderiv ℝ (zbS q₁ e₁ q₂ e₂) (zas q₁ e₁ p) dy).1≠ 0:=by
  let L₀₁:=fderiv ℝ (zbS q₀ e₀ q₁ e₁) (zas q₀ e₀ p)
  let L₀₂:=fderiv ℝ (zbS q₀ e₀ q₂ e₂) (zas q₀ e₀ p)
  let L₁₀:=fderiv ℝ (zbS q₁ e₁ q₀ e₀) (zas q₁ e₁ p)
  let v:=L₁₀ dy
  have hv:v≠ 0:=by
    have hI:=zPn q₁ q₀ e₁ e₀ he₁ hi₁ he₀ hi₀ h₁ h₀
    intro hz
    have hh:(dy:Base)=0:=hI (hz.trans (map_zero _).symm)
    exact (show (dy:Base)≠ 0 by simp [dy]) hh
  have hid:=zG1 q₁ q₀ q₁ e₁ e₀ e₁ hi₁ he₀ hi₀ he₁ h₁ h₀ h₁
  rw [zG2 q₁ e₁ ((zas q₁ e₁).map_source h₁)] at hid
  have hv₁:za5 (zwx L₀₁) v=0:=by
    rw [zXl]
    have hh:=congrArg (fun L:Base→L[ℝ] Base=>(L dy).1) hid
    exact hh.symm
  have hn:=ZIE hcross hv hv₁
  rw [zXl] at hn
  have hc:=zG1 q₁ q₀ q₂ e₁ e₀ e₂ hi₁ he₀ hi₀ he₂ h₁ h₀ h₂
  rw [hc]
  exact hn
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
open zbh RM SM zai
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
omit [IsManifold pM ∞ M] in
lemma ZIS (q r:M)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (phi:M→ ℝ) (hphi: ∀ p,(zas r e p).1=phi p):
    Prod.fst ∘ zbS q (OpenPartialHomeomorph.refl JP.Base) r e=
      phi ∘ (ccV q).symm:=by
  funext x
  change (zas r e
    ((zas q (OpenPartialHomeomorph.refl JP.Base)).symm x)).1=_
  rw [Zg6,hphi]
  rfl
lemma Zcg (q r:M)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (phi:M→ ℝ)
    (hphi: ∀ p,(zas r e p).1=phi p)
    {p:M} (hq:p∈ (ccV q).source)
    (hr:p∈ (zas r e).source):
    zwx
      (fderiv ℝ (zbS q (OpenPartialHomeomorph.refl JP.Base) r e)
        (ccV q p))=
      zaz (phi ∘ (ccV q).symm) (ccV q p):=by
  have hq':p∈ (zas q (OpenPartialHomeomorph.refl JP.Base)).source:=by
    rwa [zPl]
  have hs:=zs2 q r (OpenPartialHomeomorph.refl JP.Base) e hq' hr
  have ht:=((zq0 q (OpenPartialHomeomorph.refl JP.Base)
    contDiff_id r e he) _ hs).contDiffAt
      ((zbS q (OpenPartialHomeomorph.refl JP.Base) r e).open_source.mem_nhds hs)
  have hh:=ZIx (ht.differentiableAt (by simp))
  rw [ZIS q r e phi hphi] at hh
  exact hh.symm
omit [IsManifold pM ∞ M] in
lemma zRM (q:M) (ell:Base) (L:ℝ)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he: ∀ x,(zac (e x)).1=
      zce ell L (ccV q q) (zac x)) (p:M):
    (zas q e p).1=zfG q ell L p:=by
  rw [zG0,he]
  rfl
 theorem generic_phase_crossing_first_nonzero (q q₁ q₂:M)
    (e₁ e₂:OpenPartialHomeomorph JP.Base JP.Base)
    (he₁:ContDiff ℝ ∞ e₁) (hi₁:ContDiff ℝ ∞ e₁.symm)
    (he₂:ContDiff ℝ ∞ e₂)
    (phi₁ phi₂:M→ ℝ)
    (hphi₁: ∀ p,(zas q₁ e₁ p).1=phi₁ p)
    (hphi₂: ∀ p,(zas q₂ e₂ p).1=phi₂ p)
    {p:M} (hq:p∈ (ccV q).source)
    (h₁:p∈ (zas q₁ e₁).source)
    (h₂:p∈ (zas q₂ e₂).source)
    (hcross:zde
      (zaz (phi₁ ∘ (ccV q).symm) (ccV q p))
      (zaz (phi₂ ∘ (ccV q).symm) (ccV q p))≠ 0):
    (fderiv ℝ (zbS q₁ e₁ q₂ e₂) (zas q₁ e₁ p) dy).1≠ 0:=by
  apply ZI6 q q₁ q₂
    (OpenPartialHomeomorph.refl JP.Base) e₁ e₂
    contDiff_id contDiff_id he₁ hi₁ he₂
    (by rwa [zPl]) h₁ h₂
  rw [Zg5,
    Zcg q q₁ e₁ he₁ phi₁ hphi₁ hq h₁,
    Zcg q q₂ e₂ he₂ phi₂ hphi₂ hq h₂]
  exact hcross
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology BigOperators
namespace SR
namespace FS
open zbh SM RM zai
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
variable {B:SmoothingAtlas M}
namespace zcb
lemma Zuz (c d:zcb B)
    (q:M) (phi psi:M→ ℝ)
    (hc: ∀ p,(zas (c.index:M) c.phase p).1=phi p)
    (hd: ∀ p,(zas (d.index:M) d.phase p).1=psi p)
    {p:M} (hq:p∈ (ccV q).source)
    (hp:p∈ c.carrier) (hps:p∈ (zas (d.index:M) d.phase).source)
    (hind:zde
      (zaz (phi ∘ (ccV q).symm) (ccV q p))
      (zaz (psi ∘ (ccV q).symm) (ccV q p))≠ 0):
    (c.zmH d p).1≠ 0:=
  generic_phase_crossing_first_nonzero q (c.index:M) (d.index:M)
    c.phase d.phase c.smooth c.inverse_smooth d.smooth
    phi psi hc hd hq (c.source hp) hps hind
end zcb
lemma Zyb {σ:Type} [Fintype σ]
    (v w:σ→ Base):
    ∃ L:ℝ,0≤ L∧ ∀ j,|(v j).2/(v j).1| ≤ L∧ |(w j).2/(w j).1| ≤ L:=by
  classical
  let L:= ∑ j,(|(v j).2/(v j).1| + |(w j).2/(w j).1|)
  have hnon (j:σ):0≤ |(v j).2/(v j).1| + |(w j).2/(w j).1| :=
    add_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨L,Finset.sum_nonneg (fun j _=>hnon j),?_⟩
  intro j
  have hj: |(v j).2/(v j).1| + |(w j).2/(w j).1| ≤ L:=
    Finset.single_le_sum (fun k _=>hnon k) (Finset.mem_univ j)
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans hj,
    (le_add_of_nonneg_left (abs_nonneg _)).trans hj⟩
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
open zbh SM
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
lemma Ze6 (q r:M) (hqr:q=r)
    (e f:OpenPartialHomeomorph JP.Base JP.Base)
    (hfe: ∀ x,f x=e x) {p:M} (hp:p∈ (zas q e).source):
    fderiv ℝ (zbS q e r f) (zas q e p)=
      ContinuousLinearMap.id ℝ Base:=by
  have hfun:(zbS q e r f:Base→ Base)=zbS q e q e:=by
    funext x
    change zas r f ((zas q e).symm x)=
      zas q e ((zas q e).symm x)
    simp only [zG0,hfe,← hqr]
  rw [hfun]
  exact zG2 q e ((zas q e).map_source hp)
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open zbh SM zai
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
namespace zcb
variable {B:SmoothingAtlas M} (c:zcb B)
public def inPhase (q:M) (e:OpenPartialHomeomorph JP.Base JP.Base)
    (K:Set M):Set Base:=(zas q e) '' (c.carrier ∩ K)
omit [CompactSpace M] in
lemma zYs (q:M)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    {K:Set M} (hK:IsCompact K) (hKs:K ⊆ (zas q e).source):
    IsCompact (c.inPhase q e K):=
  (c.compact.inter hK).image_of_continuousOn
    ((zas q e).continuousOn.mono (fun _ hp=>hKs hp.2))
omit [CompactSpace M] [T2Space M] in
lemma ZAT (q:M)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    {K:Set M} (hKs:K ⊆ (zas q e).source):
    c.inPhase q e K ⊆ (zbS (c.index:M) c.phase q e).target:=by
  rintro _ ⟨p,hp,rfl⟩
  change zas q e p∈
    ((zas (c.index:M) c.phase).symm.trans (zas q e)).target
  refine ⟨(zas q e).map_source (hKs hp.2),?_⟩
  change (zas q e).symm (zas q e p)∈
    (zas (c.index:M) c.phase).source
  rw [(zas q e).left_inv (hKs hp.2)]
  exact c.source hp.1
omit [CompactSpace M] [T2Space M] in
lemma Zsg (q:M)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    {p:M} (hp:p∈ c.carrier):
    zbS (c.index:M) c.phase q e (c.coordinate p)=zas q e p:=by
  change zas q e ((zas (c.index:M) c.phase).symm
    ((zas (c.index:M) c.phase) p))=_
  rw [(zas (c.index:M) c.phase).left_inv (c.source hp)]
omit [CompactSpace M] in
lemma ZAS (q:M)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {K:Set M} (hK:IsCompact K) (hKs:K ⊆ (zas q e).source):
    ∃ b d:Base→ ℝ,ContDiff ℝ ∞ b∧ContDiff ℝ ∞ d∧
      (∀ x∈ c.inPhase q e K,b x≠ 0 ∨ d x≠ 0)∧
      ∀ p∈ c.carrier ∩ K,
        (b (zas q e p),d (zas q e p))=
          fderiv ℝ (zbS (c.index:M) c.phase q e) (c.coordinate p) dy:=by
  let T:=zbS (c.index:M) c.phase q e
  obtain ⟨v,hv,hspec⟩:=Zp2 T
    (zq0 (c.index:M) c.phase c.inverse_smooth q e he)
    (zq0 q e hi (c.index:M) c.phase c.smooth)
    (c.zYs q e hK hKs) (c.ZAT q e hKs)
  refine ⟨fun x=>(v x).1,fun x=>(v x).2,hv.fst,hv.snd,?_,?_⟩
  · intro x hx
    by_contra hh
    push Not at hh
    exact (hspec x hx).2 (Prod.ext hh.1 hh.2)
  · intro p hp
    change v (zas q e p)=_
    have hx:zas q e p∈ c.inPhase q e K:=mem_image_of_mem _ hp
    rw [(hspec _ hx).1]
    have hxt:c.coordinate p∈ T.source:=by
      refine ⟨(zas (c.index:M) c.phase).map_source (c.source hp.1),?_⟩
      change (zas (c.index:M) c.phase).symm
        ((zas (c.index:M) c.phase) p)∈ (zas q e).source
      rw [(zas (c.index:M) c.phase).left_inv (c.source hp.1)]
      exact hKs hp.2
    rw [← c.Zsg q e hp.1,T.left_inv hxt]
end zcb
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open zbh SM RM
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
variable {A B:SmoothingAtlas M} {i:A.centers}
  {e:OpenPartialHomeomorph JP.Base JP.Base}
  {F:M→ Space} {amp phi:M→ ℝ} {D:Set M}
namespace zjg
variable (d:zjg A i e F amp phi D)
omit [T2Space M] in
lemma zJ0 {p:M} (hp:p∈ closure D):
    zac.symm (zas (i:M) e p)∈ d.compactSet:=by
  change zac.symm (zac (e (chart (i:M) p)))∈ _
  rw [zac.symm_apply_apply]
  exact d.closed_coordinates p hp
omit [T2Space M] in
lemma zUE {p:M} (hp:p∈ closure D):
    zas (i:M) e p∈ d.region:=by
  apply d.window_region
  refine ⟨zac.symm (zas (i:M) e p),?_,zac.apply_symm_apply _⟩
  exact subset_closure (d.support_window (d.zJ0 hp))
public def curve (_d:zjg A i e F amp phi D) (c:zcb B):Set Base:=c.inPhase (i:M) e (closure D)
lemma ZtF (c:zcb B):IsCompact (d.curve c):=
  c.zYs (i:M) e isClosed_closure.isCompact d.source_closed
omit [T2Space M] in
lemma ZtL (c:zcb B):d.curve c ⊆ d.region:=by
  rintro x ⟨p,hp,rfl⟩
  exact d.zUE hp.2
omit [T2Space M] in
lemma ZtG (c:zcb B):
    ∀ x∈ d.curve c,zac.symm x∈ d.compactSet:=by
  rintro x ⟨p,hp,rfl⟩
  exact d.zJ0 hp.2
lemma ZtE (c:zcb B):
    ∃ b k:Base→ ℝ,ContDiff ℝ ∞ b∧ContDiff ℝ ∞ k∧
      (∀ x∈ d.curve c,b x≠ 0 ∨ k x≠ 0)∧
      ∀ p∈ c.carrier ∩ closure D,
        (b (zas (i:M) e p),k (zas (i:M) e p))=
          fderiv ℝ (zbS (c.index:M) c.phase (i:M) e) (c.coordinate p) dy:=
  c.ZAS (i:M) e d.zgP d.inverse_smooth
    isClosed_closure.isCompact d.source_closed
public def zzV (_d:zjg A i e F amp phi D) (E:Set M):Set Base:=(zas (i:M) e) '' (E ∩ D)
omit [T2Space M] in
lemma ZBB {E:Set M} (hE:E.Finite):(d.zzV E).Finite:=
  (hE.inter_of_left D).image _
omit [T2Space M] in
lemma ZBC (E:Set M): ∀ x∈ d.zzV E,0 < d.amplitude x:=by
  rintro x ⟨p,hp,rfl⟩
  exact (d.amplitude_positive _).mpr ⟨p,hp.2,rfl⟩
omit [T2Space M] in
lemma ZBD (E:Set M):d.zzV E ⊆ d.region:=by
  rintro x ⟨p,hp,rfl⟩
  exact d.zUE (subset_closure hp.2)
omit [T2Space M] in
lemma ZBA (E:Set M):
    ∀ x∈ d.zzV E,zac.symm x∈ d.compactSet:=by
  rintro x ⟨p,hp,rfl⟩
  exact d.zJ0 (subset_closure hp.2)
end zjg
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open zbh SM RM VF
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
variable {A B:SmoothingAtlas M} {i:A.centers}
  {e:OpenPartialHomeomorph JP.Base JP.Base}
  {F:M→ Space} {amp phi:M→ ℝ} {D:Set M}
namespace zjg
variable (d:zjg A i e F amp phi D)
omit [T2Space M] in
include d in
lemma Ztt (c₀:zcb B)
    (hi:(i:M)=(c₀.index:M)) (he: ∀ x,e x=c₀.phase x)
    {g:SmoothMetric M} (hF:IsSmoothIsometricImmersion M g F)
    {p:M} (hp:p∈ c₀.carrier) (hpD:p∈ closure D):
    c₀.second F p=zaf (A.zao i e.symm F) dy dy
      (zas (i:M) e p):=by
  have hs:=c₀.zGE A i e d.zgP d.inverse_smooth hF hp
    (d.source_closed hpD) (d.active_closed p hpD)
  have ht:=Ze6 (c₀.index:M) (i:M) hi.symm c₀.phase e he (c₀.source hp)
  change fderiv ℝ (zbS (c₀.index:M) c₀.phase (i:M) e)
    (c₀.coordinate p)=ContinuousLinearMap.id ℝ Base at ht
  dsimp only at hs
  rw [ht,ContinuousLinearMap.id_apply] at hs
  exact hs
omit [T2Space M] in
lemma ZYi (c:zcb B) (hD:IsOpen D)
    {p:M} (hp:p∈ c.carrier ∩ closure D)
    (ha:d.amplitude (zas (i:M) e p)=0):p∈ frontier D:=by
  refine ⟨hp.2,?_⟩
  rw [hD.interior_eq]
  intro hpin
  have hpos:=(d.amplitude_positive _).mpr ⟨p,hpin,rfl⟩
  rw [ha] at hpos
  exact lt_irrefl _ hpos
omit [T2Space M] in
lemma ZGU (c₀ c:zcb B)
    (hi:(i:M)=(c₀.index:M)) (he: ∀ x,e x=c₀.phase x)
    (hD:IsOpen D) (hfront:c₀.carrier=frontier D)
    {g:SmoothMetric M} (hF:IsSmoothIsometricImmersion M g F)
    (b k:Base→ ℝ)
    (hv: ∀ p∈ c.carrier ∩ closure D,
      (b (zas (i:M) e p),k (zas (i:M) e p))=
        fderiv ℝ (zbS (c.index:M) c.phase (i:M) e) (c.coordinate p) dy)
    (hpositive: ∀ p∈ c.carrier ∩ frontier D,0 < c₀.crossing c F p):
    ∀ x∈ d.curve c,d.amplitude x=0→
      0 < zbs (A.zao i e.symm F) dy (b x,k x) x
        (zcu (zaq (A.zao i e.symm F) dx dx)
          (zaq (A.zao i e.symm F) dx dy)
          (zaq (A.zao i e.symm F) dy dy) x):=by
  rintro x ⟨p,hp,rfl⟩ ha
  have hpf:=d.ZYi c hD hp ha
  have hp₀:p∈ c₀.carrier:=hfront.symm ▸ hpf
  have hcross:=c₀.zKe c A i e d.zgP d.inverse_smooth hF hp₀ hp.1
    (d.source_closed hp.2) (d.active_closed p hp.2)
  have ht:=Ze6 (c₀.index:M) (i:M) hi.symm c₀.phase e he (c₀.source hp₀)
  change fderiv ℝ (zbS (c₀.index:M) c₀.phase (i:M) e)
    (c₀.coordinate p)=ContinuousLinearMap.id ℝ Base at ht
  dsimp only at hcross
  rw [ht,ContinuousLinearMap.id_apply,← hv p hp] at hcross
  have hc:=hpositive p ⟨hp.1,hpf⟩
  rw [hcross] at hc
  exact hc
end zjg
end FS
end SR
end
section
open Set Filter Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP zbh SM RM zai VF
local instance XuL:NormedAddCommGroup TF:=inferInstance
local instance XuM:NormedSpace ℝ TF:=inferInstance
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
local instance XuJ: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zjg
variable {A:SmoothingAtlas M} {i:A.centers}
    {e:OpenPartialHomeomorph JP.Base JP.Base}
    {F:M→ Space} {amp phi:M→ ℝ} {D:Set M}
lemma ZlN {B:SmoothingAtlas M} {ι:Type} [Fintype ι]
    (d:zjg A i e F amp phi D)
    (c₀:zcb B) (hi:(i:M)=(c₀.index:M))
    (he: ∀ x,e x=c₀.phase x)
    (curves:ι→ zcb B)
    (hpair: ∀ j k,j≠ k→ ((curves j).carrier ∩ (curves k).carrier).Finite)
    (htriple: ∀ j k l,j≠ k→ j≠ l→ k≠ l→
      (curves j).carrier ∩ (curves k).carrier ∩ (curves l).carrier= ∅)
    (hD:IsOpen D) (hDr:interior (closure D)=D) (hfront:c₀.carrier=frontier D)
    (hEf:Disjoint (zdB curves univ) (frontier D))
    {g:SmoothMetric M} (data:zaI g F)
    (hF:IsSmoothIsometricImmersion M g F) (n:zct F)
    (hgeom:zgf curves (zdB curves univ) F n)
    (hcurrent: ∀ p∈ c₀.carrier,c₀.second F p≠ 0∧
      sC (n.vector p)≠ -normalize (c₀.second F p))
    (hfrontGeom: ∀ j p,p∈ (curves j).carrier ∩ frontier D→
      0 < (curves j).second F p ⬝ᵥ sC (n.vector p)∧
      0 < c₀.crossing (curves j) F p)
    (hfirst: ∀ j p,p∈ zdB curves univ ∩ D→ p∈ (curves j).carrier→
      (fderiv ℝ (zbS ((curves j).index:M) (curves j).phase
        (i:M) e) ((curves j).coordinate p) dy).1≠ 0)
    {P:Set SM.Base} (hP:P.Finite)
    (hlocal: ∀ p∈ (⋃ j,d.curve (curves j)) \ P,
      ∃ N:Set SM.Base,IsOpen N∧p∈ N∧ ∃ f:SM.Base→ ℝ,ContDiffOn ℝ ∞ f N∧
        (∀ x∈ (⋃ j,d.curve (curves j)) ∩ N,f x=0)∧fderiv ℝ f p dy≠ 0)
    (h:SmoothMetric M)
    (htarget:h.inner=g.inner + (fun p=>(amp p)^2 • SmoothingAtlas.zgt phi p)):
    ∃ W:M→ Space,IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W)∧
      ∃ N:zct W,zgf curves (zdB curves univ) W N:=by
  classical
  let E₀:=zdB curves (univ:Set ι)
  have hE₀:E₀.Finite:=zCK curves univ hpair
  let σ:=E₀ ∩ D
  let:Fintype σ:=(hE₀.inter_of_left D).fintype
  obtain ⟨l,r,hlr,honly⟩:=ZlL curves univ htriple
  let left:σ→ ι:=fun p=>l ⟨p,p.2.1⟩
  let right:σ→ ι:=fun p=>r ⟨p,p.2.1⟩
  let x:σ→ SM.Base:=fun p=>zas (i:M) e p
  choose b k hb hk hbk hv using fun j=>d.ZtE (curves j)
  have hsource (p:σ):(p:M)∈ (zas (i:M) e).source:=
    d.source_closed (subset_closure p.2.2)
  have hxback (p:σ):(zas (i:M) e).symm (x p)=p:=
    (zas (i:M) e).left_inv (hsource p)
  have hxinj:Function.Injective x:=by
    intro p q hpq
    apply Subtype.ext
    have hh:=congrArg (zas (i:M) e).symm hpq
    simpa only [hxback] using hh
  have hxE (p:σ):x p∈ d.zzV E₀:=⟨p,p.2,rfl⟩
  have hxl (p:σ):(p:M)∈ (curves (left p)).carrier:=(hlr ⟨p,p.2.1⟩).2.2.2.1
  have hxr (p:σ):(p:M)∈ (curves (right p)).carrier:=(hlr ⟨p,p.2.1⟩).2.2.2.2
  have hfirst' (p:σ):b (left p) (x p)≠ 0∧b (right p) (x p)≠ 0:=by
    have hf (j:ι) (hp:(p:M)∈ (curves j).carrier):b j (x p)≠ 0:=by
      have hh:=congrArg Prod.fst (hv j p ⟨hp,subset_closure p.2.2⟩)
      change b j (x p)=_ at hh
      rw [hh]
      exact hfirst j p p.2 hp
    exact ⟨hf _ (hxl p),hf _ (hxr p)⟩
  obtain ⟨L,hL,hslopes⟩:=Zyb
    (fun p:σ=>(b (left p) (x p),k (left p) (x p)))
    (fun p:σ=>(b (right p) (x p),k (right p) (x p)))
  have hmetric:g.inner=zaA F:=by
    funext p
    ext v w
    exact (hF.2 p v w).symm
  have htarget':h.inner=g.inner + A.zaL A.zap i
      (fun y=>zaU (zcP e d.cutoff
        (fun q=> ![(d.amplitude (zac q))^2,0,0]) y)):=by
    rw [d.tensor]
    exact htarget
  have hCS:d.compactSet ⊆ (d.window:Set JP.Base) ∩ e.target:=
    fun _ hx=>⟨d.support_window hx,d.target hx⟩
  let ell:JP.Base→L[ℝ] ℝ:=ContinuousLinearMap.proj 0
  have hell₀:ell (cvV 0)=1:=by simp [ell,cvV]
  have hell₁:ell (cvV 1)=0:=by simp [ell,cvV]
  have hworld: ∀ p∈ frontier D,
      zaf (A.zao i e.symm F) dy dy (zas (i:M) e p)≠ 0∧
      sC (n.vector p)≠ -normalize
        (zaf (A.zao i e.symm F) dy dy (zas (i:M) e p)):=by
    intro p hp
    have hpc:p∈ c₀.carrier:=hfront.symm ▸ hp
    rw [← d.Ztt c₀ hi he hF hpc hp.1]
    exact hcurrent p hpc
  have honly': ∀ p j,x p∈ d.curve (curves j)→ j=left p ∨ j=right p:=by
    intro p j hp
    obtain ⟨q,hq,hqp⟩:=hp
    have heq:q=(p:M):=(zas (i:M) e).injOn
      (d.source_closed hq.2) (hsource p) hqp
    subst q
    exact honly ⟨p,p.2.1⟩ j hq.1
  have hafront: ∀ p∈ frontier D,d.amplitude (zas (i:M) e p)=0:=by
    intro p hp
    have hz: ¬ 0 < d.amplitude (zas (i:M) e p):=by
      rw [d.amplitude_positive]
      rintro ⟨q,hq,heq⟩
      have hqp:=(zas (i:M) e).injOn
        (d.source_closed (subset_closure hq)) (d.source_closed hp.1) heq
      subst q
      exact hp.2 (hD.interior_eq.symm ▸ hq)
    exact le_antisymm (le_of_not_gt hz) (d.amplitude_nonneg _)
  have hvfront: ∀ p∈ frontier D,zas (i:M) e p ∉ (zas (i:M) e) '' D:=by
    intro p hp hpin
    obtain ⟨q,hq,heq⟩:=hpin
    have hqp:=(zas (i:M) e).injOn
      (d.source_closed (subset_closure hq)) (d.source_closed hp.1) heq
    subst q
    exact hp.2 (hD.interior_eq.symm ▸ hq)
  obtain ⟨W,hW,hgood,N,havoid,hcross⟩:=
    data.ZAX A d.outer hF.1 hmetric i e
      d.zgP d.inverse_smooth d.zoR d.cutoff_compact d.cutoff_source d.cover
      d.zgh d.region_compact d.open_region d.zsQ d.normal_smooth
      d.immersion d.normal_properties d.convexity d.amplitude_nonneg d.boundary
      (fun j=>d.ZtF (curves j)) (fun j=>d.ZtL (curves j)) hP hlocal
      (d.ZBB hE₀) (d.ZBD E₀) (d.ZBC E₀)
      L hL hb hk hbk d.window d.window_compact d.phase_window d.window_region
      d.compactSet d.compact d.support_window d.inverse_support d.cutoff_one d.amplitude_off
      ell hell₀ hell₁ h htarget' d.compact hCS
      (fun j=>d.ZtG (curves j)) d.compact_active
      (d.ZBA E₀)
      (fun j=>d.ZGU c₀ (curves j) hi he hD hfront hF (b j) (k j)
        (hv j) (fun p hp=>(hfrontGeom j p hp).2))
      left right x hxinj hxE (V:=(zas (i:M) e) '' D)
      ((zas (i:M) e).isOpen_image_of_subset_source hD
        (fun p hp=>d.source_closed (subset_closure hp)))
      (fun p=>⟨p,p.2.2,rfl⟩) honly' hfirst' hslopes B curves n
      (fun j p hp=>⟨hgeom.nonzero j p hp,hgeom.avoids j p hp⟩)
      hD hDr (fun p hp=>(d.source_closed hp).1) (fun p hp=>(d.source_closed hp).2)
      d.active_closed E₀ hE₀ hEf d.support d.closed_coordinates
      (fun j p hp hpD=>⟨p,⟨hp,hpD⟩,rfl⟩)
      (fun j p hp hpD=>hv j p ⟨hp,hpD⟩) hworld
      hafront (fun j p hp hpD=>(hfrontGeom j p ⟨hp,hpD⟩).1) hvfront
      (fun p=>by rw [hxback]; exact p.2)
      (fun p hp hpD=>⟨⟨p,hp,hpD⟩,hxback ⟨p,hp,hpD⟩⟩)
      (fun j k hjk p hp hj hk=>
        ⟨⟨hgeom.positive j k hjk p hp hj hk,hgeom.positive k j hjk.symm p hp hk hj⟩,
          hgeom.crossing j k hjk p hp hj hk,hgeom.crossing k j hjk.symm p hp hk hj⟩)
  exact ⟨W,hW,hgood,N,{
      nonzero:=fun j p hp=>(havoid j p hp).1
      avoids:=fun j p hp=>(havoid j p hp).2
      positive:=fun j k hjk p hp hj hk=>(hcross j k hjk p hp hj hk).1.1
      crossing:=fun j k hjk p hp hj hk=>(hcross j k hjk p hp hj hk).2.1 }⟩
end zjg
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR
open zbh
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
lemma ZTk (q p:M)
    (e:OpenPartialHomeomorph JP.Base JP.Base):
    zas q e p=((ccV q).trans (JP.zg7 e)) p:=by
  change zac (e (FS.chart q p))=
    zac
      (e (zac.symm (ccV q p)))
  have hq:ccV q p=zac (FS.chart q p):=rfl
  rw [hq,zac.symm_apply_apply]
lemma ZTl (q:M)
    (e:OpenPartialHomeomorph JP.Base JP.Base):
    (zas q e).source=
      ((ccV q).trans (JP.zg7 e)).source:=by
  ext p
  change (p∈ (FS.chart q).source∧
    FS.chart q p∈ e.source)↔
    (p∈ (ccV q).source∧
      zac.symm (ccV q p)∈ e.source)
  have hq:ccV q p=zac (FS.chart q p):=rfl
  rw [hq,zac.symm_apply_apply,FS.chart_source,zcD]
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace zai
open SM
lemma zW4 {ι X:Type} [Fintype ι] [TopologicalSpace X]
    (C:ι→ Set X) (hC: ∀ i,IsClosed (C i)) (f:Base→ X)
    {K P:Set Base} (hf: ∀ p∈ K,ContinuousAt f p)
    (hcover: ∀ p∈ K,∃ i,f p∈ C i)
    (hcross: ∀ i j,i≠ j→ ∀ p∈ K,f p∈ C i→ f p∈ C j→ p∈ P)
    (hlocal: ∀ i p,p∈ K \ P→ f p∈ C i→
      ∃ N:Set Base,IsOpen N∧p∈ N∧ ∃ g:Base→ ℝ,
        ContDiffOn ℝ ∞ g N∧(∀ x∈ N,f x∈ C i→ g x=0)∧
          fderiv ℝ g p dy≠ 0):
    ∀ p∈ K \ P,∃ N:Set Base,IsOpen N∧p∈ N∧
      ∃ g:Base→ ℝ,ContDiffOn ℝ ∞ g N∧(∀ x∈ K ∩ N,g x=0)∧
        fderiv ℝ g p dy≠ 0:=by
  classical
  intro p hp
  obtain ⟨i,hi⟩:=hcover p hp.1
  obtain ⟨N,hN,hpN,g,hg,hzero,hderiv⟩:=hlocal i p hp hi
  have hav: ∀ᶠ x in 𝓝 p,∀ j,j≠ i→ f x ∉ C j:=by
    apply Filter.eventually_all.mpr
    intro j
    by_cases hji:j=i
    · exact Filter.Eventually.of_forall (fun _ h=>(h hji).elim)
    · have hj:f p ∉ C j:=fun hj=>hp.2 (hcross i j (Ne.symm hji) p hp.1 hi hj)
      filter_upwards [(hf p hp.1).eventually ((hC j).isOpen_compl.mem_nhds hj)] with x hx _
      exact hx
  obtain ⟨W,hWsub,hW,hpW⟩:=mem_nhds_iff.mp hav
  refine ⟨N ∩ W,hN.inter hW,⟨hpN,hpW⟩,g,hg.mono inter_subset_left,?_,hderiv⟩
  intro x hx
  obtain ⟨j,hj⟩:=hcover x hx.1
  have hji:j=i:=by
    by_contra h
    exact hWsub hx.2.2 j h hj
  exact hzero x hx.2.1 (by simpa only [hji] using hj)
end zai
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace zai
open SM RM
lemma Zcn {φ ρ:Base→ ℝ} {f:Base→ Base}
    {p:Base} (hφ:DifferentiableAt ℝ φ (f p)) (hρ:DifferentiableAt ℝ ρ (f p))
    (hf:DifferentiableAt ℝ f p) (hphase:φ ∘ f=ᶠ[𝓝 p] Prod.fst)
    (hD:zbJ (fderiv ℝ f p)≠ 0)
    (hcross:zde (zaz φ (f p)) (zaz ρ (f p))≠ 0):
    fderiv ℝ (ρ ∘ f) p dy≠ 0:=by
  have hcomp (ψ:Base→ ℝ) (hψ:DifferentiableAt ℝ ψ (f p)):
      zaz (ψ ∘ f) p=zc6 (fderiv ℝ f p) (zaz ψ (f p)):=by
    unfold zaz
    rw [fderiv_comp p hψ hf]
    change ((fderiv ℝ ψ (f p)) ((fderiv ℝ f p) dx),
      (fderiv ℝ ψ (f p)) ((fderiv ℝ f p) dy))=_
    conv_lhs=>rw [← zuJ ψ (f p)]
    rfl
  have hfirst:zc6 (fderiv ℝ f p) (zaz φ (f p))=dx:=by
    rw [← hcomp φ hφ]
    unfold zaz
    rw [hphase.fderiv_eq,fderiv_fst]
    rfl
  have hdet:=zUS (fderiv ℝ f p)
    (zaz φ (f p)) (zaz ρ (f p))
  rw [hfirst,← hcomp ρ hρ] at hdet
  have hne:=mul_ne_zero hD hcross
  rw [← hdet] at hne
  simpa only [zde,dx,zaz,one_mul,zero_mul,sub_zero] using hne
lemma zIQ (φ:Base→ ℝ) (c p:Base):
    zde (zaz φ p) (zaz (zcn c) p)=
      -2 * za5 (zaz φ p)
        (FS.zrs c p):=by
  have hx:=zIP c p dx
  have hy:=zIP c p dy
  unfold zde zaz
  change zaa dx φ p * zaa dy (zcn c) p -
    zaa dy φ p * zaa dx (zcn c) p=_
  rw [hx,hy]
  simp only [zg6,FS.zrs,dx,dy]
  dsimp [zaa]
  ring
end zai
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace SR
namespace FS
open SM RM zai
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma ZnA (q b:M) (ell:Base) (L r:ℝ)
    (e:OpenPartialHomeomorph Base Base) (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    (hphase: ∀ x,(e x).1=zce ell L (ccV q q) x)
    {p:Base} (hp:p∈ e.target) (hdom:e.symm p∈ (ccV q).target)
    (hboundary:(ccV q).symm (e.symm p)∈ zcL b r)
    (htrans:zty q b ell L ((ccV q).symm (e.symm p))≠ 0):
    ∃ N:Set Base,IsOpen N∧p∈ N∧ ∃ g:Base→ ℝ,
      ContDiffOn ℝ ∞ g N∧
      (∀ x∈ N,(ccV q).symm (e.symm x)∈ zcL b r→ g x=0)∧
      fderiv ℝ g p dy≠ 0:=by
  let m:Base→ M:=fun x=>(ccV q).symm (e.symm x)
  let f:Base→ Base:=zbL b q ∘ e.symm
  let φ:Base→ ℝ:=zfG q ell L ∘ (ccV b).symm
  let ρ:Base→ ℝ:=zcn (ccV b b)
  let N:Set Base:=e.target ∩ e.symm ⁻¹' (zbL b q).source
  have hN:IsOpen N:=e.open_target.inter
    ((zbL b q).open_source.preimage hi.continuous)
  have hxp:e.symm p∈ (zbL b q).source:=
    ⟨hdom,hboundary.1⟩
  have hpN:p∈ N:=⟨hp,hxp⟩
  have hf:ContDiffOn ℝ ∞ f N:=
    (zi0 b q).comp hi.contDiffOn (fun _ hx=>hx.2)
  have hfp:DifferentiableAt ℝ f p:=(hf.contDiffAt (hN.mem_nhds hpN)).differentiableAt (by simp)
  have hqm:m p∈ (ccV q).source:=(ccV q).map_target hxp.1
  have hfpeq:f p=ccV b (m p):=rfl
  have hback:f p∈ (zbL q b).source:=by
    rw [hfpeq]
    exact znM q b hboundary.1 hqm
  have hφ:DifferentiableAt ℝ φ (f p):=
    ((zku ell L (ccV q q)).differentiable (by simp) _).comp _
      (((zi0 q b).contDiffAt
        ((zbL q b).open_source.mem_nhds hback)).differentiableAt (by simp))
  have hcomp:φ ∘ f=ᶠ[𝓝 p] Prod.fst:=by
    filter_upwards [hN.mem_nhds hpN] with x hx
    have hbx:m x∈ (ccV b).source:=hx.2.2
    change zce ell L (ccV q q)
      (ccV q ((ccV b).symm (ccV b (m x))))=x.1
    rw [(ccV b).left_inv hbx]
    change zce ell L (ccV q q)
      (ccV q ((ccV q).symm (e.symm x)))=x.1
    rw [(ccV q).right_inv hx.2.1,← hphase,e.right_inv hx.1]
  have hdet:zbJ (fderiv ℝ f p)≠ 0:=by
    rw [show f=zbL b q ∘ e.symm from rfl,
      fderiv_comp p (((zi0 b q).contDiffAt
        ((zbL b q).open_source.mem_nhds hxp)).differentiableAt (by simp))
        (hi.differentiable (by simp) p),zza]
    exact mul_ne_zero (zzk b q hxp)
      (zkz e.open_target e.open_source hi.contDiffOn
        he.contDiffOn (fun _ hx=>e.map_target hx) (fun x hx=>e.right_inv hx) hp)
  have hangle:za5 (zaz φ (f p))
      (zrs (ccV b b) (f p))≠ 0:=htrans
  have hcross:zde (zaz φ (f p)) (zaz ρ (f p))≠ 0:=by
    rw [show ρ=zcn (ccV b b) from rfl,
      zIQ]
    exact mul_ne_zero (by norm_num) hangle
  have hd:=Zcn hφ
    ((zlP (ccV b b)).differentiable (by simp) _) hfp
    hcomp hdet hcross
  refine ⟨N,hN,hpN,fun x=>ρ (f x)-r^2,
    ((zlP (ccV b b)).comp_contDiffOn hf).sub contDiffOn_const,
    ?_,?_⟩
  · intro x hx hb
    exact sub_eq_zero.mpr hb.2
  · change fderiv ℝ ((zcn (ccV b b) ∘ f) - (fun _=>r^2)) p dy≠ 0
    rw [fderiv_sub (((zlP (ccV b b)).comp_contDiffOn hf).contDiffAt
      (hN.mem_nhds hpN) |>.differentiableAt (by simp)) (differentiableAt_const _)]
    simpa using hd
variable [T2Space M] {ι:Type} [Fintype ι]
lemma ZnF (q:M) (ell:Base) (L R:ℝ)
    (e:OpenPartialHomeomorph Base Base) (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    (hphase: ∀ x,(e x).1=zce ell L (ccV q q) x)
    (hQ:zbU q R ⊆ (ccV q).target)
    (hcover:zdW q R ⊆ ((ccV q).trans e).source)
    (center:ι→ M) (r:ι→ ℝ) (hr: ∀ j,0 < r j)
    (hreg: ∀ j,zbU (center j) (r j) ⊆ (ccV (center j)).target)
    (E₀:Set M) (hE₀:E₀.Finite)
    (hcross: ∀ j k,j≠ k→ zcL (center j) (r j) ∩ zcL (center k) (r k) ⊆ E₀)
    (htan: ∀ j,(zlO q (center j) ell L (r j) R).Finite):
    let E:=(ccV q).trans e
    let Curves:=fun j=>E '' (zcL (center j) (r j) ∩ zdW q R)
    (∀ j,IsCompact (Curves j))∧ ∃ P:Set Base,P.Finite∧
      ∀ p∈ (⋃ j,Curves j) \ P,∃ N:Set Base,IsOpen N∧p∈ N∧
        ∃ f:Base→ ℝ,ContDiffOn ℝ ∞ f N∧
          (∀ x∈ (⋃ j,Curves j) ∩ N,f x=0)∧fderiv ℝ f p dy≠ 0:=by
  classical
  let E:=(ccV q).trans e
  let C:=fun j=>zcL (center j) (r j)
  let S:=zdW q R
  let Curves:=fun j=>E '' (C j ∩ S)
  let Z:=E₀ ∪ ⋃ j,zlO q (center j) ell L (r j) R
  let P:=E '' Z
  have hZ:Z.Finite:=hE₀.union (Set.finite_iUnion htan)
  have hP:P.Finite:=hZ.image E
  have hS:IsCompact S:=zru q R hQ
  have hC (j:ι):IsCompact (C j):=zIL (center j) (hr j) (hreg j)
  have hcompact (j:ι):IsCompact (Curves j):=
    ((hC j).inter hS).image_of_continuousOn (E.continuousOn.mono (fun _ hp=>hcover hp.2))
  have hback {x:Base} (hx:x∈ ⋃ j,Curves j):x∈ E.target∧E.symm x∈ S:=by
    obtain ⟨j,y,hy,rfl⟩:=mem_iUnion.mp hx
    exact ⟨E.map_source (hcover hy.2),by rw [E.left_inv (hcover hy.2)]; exact hy.2⟩
  have hpoint {j:ι} {x:Base} (hx:x∈ Curves j):E.symm x∈ C j:=by
    obtain ⟨y,hy,rfl⟩:=hx
    rw [E.left_inv (hcover hy.2)]
    exact hy.1
  refine ⟨hcompact,P,hP,?_⟩
  apply zW4 C (fun j=>(hC j).isClosed) E.symm
  · intro p hp
    exact E.continuousAt_symm (hback hp).1
  · intro p hp
    obtain ⟨j,hj⟩:=mem_iUnion.mp hp
    exact ⟨j,hpoint hj⟩
  · intro j k hjk p hp hpj hpk
    have hz:E.symm p∈ Z:=Or.inl (hcross j k hjk ⟨hpj,hpk⟩)
    exact ⟨E.symm p,hz,E.right_inv (hback hp).1⟩
  · intro j p hp hpj
    have hpE:p∈ E.target:=(hback hp.1).1
    have hpT:p∈ e.target:=hpE.1
    have hnt:zty q (center j) ell L (E.symm p)≠ 0:=by
      intro hz
      apply hp.2
      refine ⟨E.symm p,Or.inr (mem_iUnion.mpr ⟨j,?_⟩),E.right_inv hpE⟩
      exact ⟨⟨hpj,(hback hp.1).2⟩,hz⟩
    exact ZnA q (center j) ell L (r j) e he hi hphase
      hpT hpE.2 hpj hnt
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open zbh SM zai
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
variable {A B:SmoothingAtlas M} {i:A.centers}
  {e:OpenPartialHomeomorph JP.Base JP.Base}
  {F:M→ Space} {amp phi:M→ ℝ} {D:Set M}
namespace zjg
lemma ZnC (d:zjg A i e F amp phi D)
    (ell:Base) (L R:ℝ) (hR:0 < R)
    (hD:D=zcf (i:M) R)
    (hphase: ∀ x,(JP.zg7 e x).1=
      zce ell L (ccV (i:M) i) x)
    (hreg:zbU (i:M) R ⊆ (ccV (i:M)).target)
    {ι:Type} [Fintype ι] (curves:ι→ zcb B)
    (r:ι→ ℝ) (hr: ∀ j,0 < r j)
    (hcarrier: ∀ j,(curves j).carrier=zcL ((curves j).index:M) (r j))
    (hregions: ∀ j,zbU ((curves j).index:M) (r j) ⊆
      (ccV ((curves j).index:M)).target)
    (E₀:Set M) (hE₀:E₀.Finite)
    (hcross: ∀ j k,j≠ k→ (curves j).carrier ∩ (curves k).carrier ⊆ E₀)
    (htan: ∀ j,(zlO (i:M) ((curves j).index:M)
      ell L (r j) R).Finite):
    ∃ P:Set Base,P.Finite∧ ∀ p∈ (⋃ j,d.curve (curves j)) \ P,
      ∃ N:Set Base,IsOpen N∧p∈ N∧ ∃ f:Base→ ℝ,
        ContDiffOn ℝ ∞ f N∧(∀ x∈ (⋃ j,d.curve (curves j)) ∩ N,f x=0)∧
        fderiv ℝ f p dy≠ 0:=by
  have hcl:closure D=zdW (i:M) R:=by
    rw [hD,zyN (i:M) hR hreg]
  have hc:zdW (i:M) R ⊆
      ((ccV (i:M)).trans (JP.zg7 e)).source:=by
    rw [← ZTl,← hcl]
    exact d.source_closed
  have hC (j:ι):d.curve (curves j)=
      ((ccV (i:M)).trans (JP.zg7 e)) ''
        (zcL ((curves j).index:M) (r j) ∩ zdW (i:M) R):=by
    change (zas (i:M) e) '' ((curves j).carrier ∩ closure D)=_
    rw [hcarrier,hcl]
    congr 1
    funext p
    exact ZTk (i:M) p e
  obtain ⟨_,P,hP,hlocal⟩:=ZnF (i:M) ell L R
    (JP.zg7 e) (JP.zBj e d.zgP)
    (JP.zxw e d.inverse_smooth) hphase hreg hc
    (fun j=>((curves j).index:M)) r hr hregions E₀ hE₀
    (fun j k hjk=>by simpa only [← hcarrier] using hcross j k hjk) htan
  refine ⟨P,hP,?_⟩
  simpa only [hC] using hlocal
end zjg
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open zbh SM RM zai VF
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
namespace zcb
variable {B:SmoothingAtlas M} (c:zcb B)
lemma ZNX
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    (n:zct F) {r r₀ R:ℝ} (hr:0 < r)
    (hrr₀:r^2 < r₀^2) (hrR:r < R)
    (hpos: ∀ p,0 < B.weight c.index p↔p∈ zcf (c.index:M) r₀)
    (hreg:zbU (c.index:M) r ⊆ (ccV (c.index:M)).target)
    (hfront:c.carrier=zcL (c.index:M) r)
    (hcover: ∀ x∈ zbU (c.index:M) r,zac.symm x∈ c.phase.source)
    (ell:Base) (L:ℝ)
    (hphase: ∀ x,(JP.zg7 c.phase x).1=
      zce ell L (ccV (c.index:M) c.index) x)
    (hconvex: ∀ p∈ tsupport (B.weight c.index),
      ‖ccV (c.index:M) p-ccV (c.index:M) (c.index:M)‖ ≤ R→
      ∀ v:Base,v≠ 0→ 0 < zcp (zbP g (c.index:M))
        (zce ell L (ccV (c.index:M) c.index))
        (ccV (c.index:M) p) v v)
    (hboundary: ∀ p∈ c.carrier,c.second F p≠ 0∧
      sC (n.vector p)≠ -normalize (c.second F p))
    {amp phi:M→ ℝ} (hamp:ContMDiff pM 𝓘(ℝ) ∞ amp)
    (hamp0: ∀ p,0≤ amp p)
    (hamppos: ∀ p,0 < amp p↔p∈ zcf (c.index:M) r)
    (hphi: ∀ p∈ zcf (c.index:M) r,
      phi=ᶠ[𝓝 p] (fun q=>(c.phase (chart (c.index:M) q)) 0))
    {ι:Type} [Fintype ι] (curves:ι→ zcb B) (radii:ι→ ℝ)
    (hradii: ∀ j,0 < radii j)
    (hcarriers: ∀ j,(curves j).carrier=zcL ((curves j).index:M) (radii j))
    (hregions: ∀ j,zbU ((curves j).index:M) (radii j) ⊆
      (ccV ((curves j).index:M)).target)
    (hpair: ∀ j k,j≠ k→ ((curves j).carrier ∩ (curves k).carrier).Finite)
    (htriple: ∀ j k l,j≠ k→ j≠ l→ k≠ l→
      (curves j).carrier ∩ (curves k).carrier ∩ (curves l).carrier= ∅)
    (hEf:Disjoint (zdB curves univ) c.carrier)
    (hgeom:zgf curves (zdB curves univ) F n)
    (hfrontGeom: ∀ j p,p∈ (curves j).carrier ∩ c.carrier→
      0 < (curves j).second F p ⬝ᵥ sC (n.vector p)∧
      0 < c.crossing (curves j) F p)
    (hfirst: ∀ j p,p∈ zdB curves univ ∩ zcf (c.index:M) r→
      p∈ (curves j).carrier→ ((curves j).zmH c p).1≠ 0)
    (htan: ∀ j,(zlO (c.index:M) ((curves j).index:M)
      ell L (radii j) r).Finite)
    (data:zaI g F) (h:SmoothMetric M)
    (htarget:h.inner=g.inner + (fun p=>(amp p)^2 • SmoothingAtlas.zgt phi p)):
    ∃ W:M→ Space,IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W)∧
      ∃ N:zct W,zgf curves (zdB curves univ) W N:=by
  obtain ⟨A,i,e,hi,he,_hinverse,⟨d⟩⟩:=c.ZS2 hF n hr hrr₀ hrR
    hpos hreg hfront hcover (zku ell L _) hphase hconvex
    hboundary hamp hamp0 hamppos hphi
  have hdisk:zcf (c.index:M) r=zcf (i:M) r:=by rw [hi]
  have hphase': ∀ x,(JP.zg7 e x).1=
      zce ell L (ccV (i:M) i) x:=by
    intro x
    rw [hi]
    change (zac (e (zac.symm x))).1=_
    rw [he]
    exact hphase x
  obtain ⟨P,hP,hlocal⟩:=d.ZnC ell L r hr hdisk hphase'
    (by simpa only [hi] using hreg) curves radii hradii hcarriers hregions
    (zdB curves univ) (zCK curves univ hpair)
    (fun j k hjk p hp=>zyB curves (mem_univ _) (mem_univ _) hjk hp.1 hp.2)
    (by simpa only [hi] using htan)
  have hcf:c.carrier=frontier (zcf (c.index:M) r):=
    hfront.trans (zSg (c.index:M) hr hreg).symm
  apply d.ZlN c hi he curves hpair htriple
    (zvU _ _) (Znb _ hr hreg) hcf
    (by rwa [← hcf]) data hF n hgeom hboundary
    (by simpa only [← hcf] using hfrontGeom) ?_ hP hlocal h htarget
  intro j p hp hpj
  rw [ZTs ((curves j).index:M) (i:M) (c.index:M)
    hi (curves j).phase e c.phase he]
  exact hfirst j p hp hpj
end zcb
end FS
end SR
end
section
open Set
namespace SR
namespace zex
variable {ι:Type} [DecidableEq ι]
public def zjB (i j:ι):(ι→ ℝ)→L[ℝ] Plane:=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin 2=>ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun a:Fin 2=>ContinuousLinearMap.proj (if a=0 then i else j)))
end zex
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zex
variable {ι α:Type} [Fintype ι] [DecidableEq ι] [Countable α]
public abbrev zCi (ι:Type):={p:ι × ι // p.1≠ p.2}
end zex
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open zai zex
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
variable {ι:Type} [Fintype ι] [DecidableEq ι]
public def znE (center:ι→ M) (r:ι→ ℝ):Set M:=
  ⋃ a:zCi ι,zcL (center a.1.1) (r a.1.1) ∩
    zcL (center a.1.2) (r a.1.2)
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open zbh SM RM zai
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
variable {B:SmoothingAtlas M} {ι:Type} [Fintype ι] [DecidableEq ι]
omit [CompactSpace M] [T2Space M] [Fintype ι] [DecidableEq ι] in
lemma zRI (curves:ι→ zcb B) (r:ι→ ℝ)
    (hc: ∀ j,(curves j).carrier=zcL ((curves j).index:M) (r j)):
    zdB curves univ=znE (fun j=>((curves j).index:M)) r:=by
  ext p
  constructor
  · rintro ⟨j,_,k,_,hjk,hj,hk⟩
    exact mem_iUnion.mpr ⟨⟨(j,k),hjk⟩,by rw [← hc j,← hc k]; exact ⟨hj,hk⟩⟩
  · intro hp
    obtain ⟨⟨⟨j,k⟩,hjk⟩,hp⟩:=mem_iUnion.mp hp
    exact ⟨j,mem_univ _,k,mem_univ _,hjk,by simpa only [hc] using hp.1,
      by simpa only [hc] using hp.2⟩
omit [CompactSpace M] [Fintype ι] [DecidableEq ι] in
lemma ZLc (curves:ι→ zcb B)
    (r:ι→ ℝ) (hr: ∀ j,0 < r j)
    (hc: ∀ j,(curves j).carrier=zcL ((curves j).index:M) (r j))
    (hreg: ∀ j,zbU ((curves j).index:M) (r j) ⊆
      (ccV ((curves j).index:M)).target)
    (hcover: ∀ j x,x∈ zbU ((curves j).index:M) (r j)→
      zac.symm x∈ (curves j).phase.source)
    (ell:ι→ Base) (L:ι→ ℝ)
    (hphase: ∀ j x,(zac ((curves j).phase x)).1=
      zce (ell j) (L j) (ccV ((curves j).index:M) (curves j).index)
        (zac x))
    (hind: ∀ j k,j≠ k→ ∀ p∈ znE (fun j=>((curves j).index:M)) r,
      p∈ (ccV ((curves j).index:M)).source→
      p∈ (ccV ((curves k).index:M)).source→
      zde
        (zaz (zfG ((curves j).index:M) (ell j) (L j) ∘
          (ccV ((curves j).index:M)).symm) (ccV ((curves j).index:M) p))
        (zaz (zfG ((curves k).index:M) (ell k) (L k) ∘
          (ccV ((curves j).index:M)).symm) (ccV ((curves j).index:M) p))≠ 0)
    (a j:ι) (hja:j≠ a) {p:M}
    (hp:p∈ zdB curves univ ∩ zcf ((curves a).index:M) (r a))
    (hpj:p∈ (curves j).carrier):((curves j).zmH (curves a) p).1≠ 0:=by
  have hps:=B.zSu (curves a).index (hr a) (hreg a)
    (curves a).phase (hcover a) (subset_closure hp.2)
  have hqj:p∈ (ccV ((curves j).index:M)).source:=by
    rw [zcD,← chart_source]
    exact ((curves j).source hpj).1
  have hqa:p∈ (ccV ((curves a).index:M)).source:=by
    rw [zcD,← chart_source]
    exact hps.1
  apply (curves j).Zuz (curves a) ((curves j).index:M)
    (zfG ((curves j).index:M) (ell j) (L j))
    (zfG ((curves a).index:M) (ell a) (L a))
    (zRM _ _ _ _ (hphase j)) (zRM _ _ _ _ (hphase a))
    hqj hpj hps
  apply hind j a hja p _ hqj hqa
  rw [← zRI curves r hc]
  exact hp.1
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open zbh SM RM zai VF
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
variable {B:SmoothingAtlas M} {ι:Type} [Fintype ι] [DecidableEq ι]
 theorem circular_boundary_removal_step (curves:ι→ zcb B) (a:ι)
    (r r₀ R:ι→ ℝ) (hr: ∀ j,0 < r j)
    (hrr₀:(r a)^2 < (r₀ a)^2) (hrR:r a < R a)
    (hpos: ∀ p,0 < B.weight (curves a).index p↔
      p∈ zcf ((curves a).index:M) (r₀ a))
    (hreg: ∀ j,zbU ((curves j).index:M) (r j) ⊆
      (ccV ((curves j).index:M)).target)
    (hcarrier: ∀ j,(curves j).carrier=zcL ((curves j).index:M) (r j))
    (hcover: ∀ j x,x∈ zbU ((curves j).index:M) (r j)→
      zac.symm x∈ (curves j).phase.source)
    (ell:ι→ Base) (L:ι→ ℝ)
    (hphase: ∀ j x,(zac ((curves j).phase x)).1=
      zce (ell j) (L j) (ccV ((curves j).index:M) (curves j).index)
        (zac x))
    (hpair: ∀ j k,j≠ k→ ((curves j).carrier ∩ (curves k).carrier).Finite)
    (htriple: ∀ j k l,j≠ k→ j≠ l→ k≠ l→
      (curves j).carrier ∩ (curves k).carrier ∩ (curves l).carrier= ∅)
    (htan: ∀ j,(zlO ((curves a).index:M) ((curves j).index:M)
      (ell a) (L a) (r j) (r a)).Finite)
    (hind: ∀ j k,j≠ k→ ∀ p∈ znE (fun j=>((curves j).index:M)) r,
      p∈ (ccV ((curves j).index:M)).source→
      p∈ (ccV ((curves k).index:M)).source→
      zde
        (zaz (zfG ((curves j).index:M) (ell j) (L j) ∘
          (ccV ((curves j).index:M)).symm) (ccV ((curves j).index:M) p))
        (zaz (zfG ((curves k).index:M) (ell k) (L k) ∘
          (ccV ((curves j).index:M)).symm) (ccV ((curves j).index:M) p))≠ 0)
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    (n:zct F) (hgeom:zgf curves (zdB curves univ) F n)
    (hconvex: ∀ p∈ tsupport (B.weight (curves a).index),
      ‖ccV ((curves a).index:M) p-ccV ((curves a).index:M) (curves a).index‖ ≤ R a→
      ∀ v:Base,v≠ 0→ 0 < zcp (zbP g ((curves a).index:M))
        (zce (ell a) (L a) (ccV ((curves a).index:M) (curves a).index))
        (ccV ((curves a).index:M) p) v v)
    {amp phi:M→ ℝ} (hamp:ContMDiff pM 𝓘(ℝ) ∞ amp)
    (hamp0: ∀ p,0≤ amp p)
    (hamppos: ∀ p,0 < amp p↔p∈ zcf ((curves a).index:M) (r a))
    (hphi: ∀ p∈ zcf ((curves a).index:M) (r a),
      phi=ᶠ[𝓝 p] (fun q=>((curves a).phase (chart ((curves a).index:M) q)) 0))
    (data:zaI g F) (h:SmoothMetric M)
    (htarget:h.inner=g.inner + (fun p=>(amp p)^2 • SmoothingAtlas.zgt phi p)):
    ∃ W:M→ Space,IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W)∧
      ∃ N:zct W,
        zgf (fun j:{j:ι // j≠ a}=>curves j)
          (zdB (fun j:{j:ι // j≠ a}=>curves j) univ) W N:=by
  classical
  apply (curves a).ZNX hF n (hr a) hrr₀ hrR hpos (hreg a)
    (hcarrier a) (hcover a) (ell a) (L a)
    (fun x=>by exact hphase a (zac.symm x)) hconvex
    (fun p hp=>⟨hgeom.nonzero a p hp,hgeom.avoids a p hp⟩)
    hamp hamp0 hamppos hphi (fun j:{j:ι // j≠ a}=>curves j)
    (fun j=>r j) (fun j=>hr j) (fun j=>hcarrier j) (fun j=>hreg j)
    (fun j k hjk=>hpair j k (fun h=>hjk (Subtype.ext h)))
    (fun j k l hjk hjl hkl=>htriple j k l
      (fun h=>hjk (Subtype.ext h)) (fun h=>hjl (Subtype.ext h)) (fun h=>hkl (Subtype.ext h)))
    (ZOB curves a htriple) (hgeom.remove a)
    (hgeom.ZOA a) ?_ (fun j=>htan j) data h htarget
  intro j p hp hpj
  exact ZLc curves r hr hcarrier hreg hcover ell L hphase hind a j j.2
    ⟨Zex curves a hp.1,hp.2⟩ hpj
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open zbh SM RM zai
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
namespace zfD
variable {B:SmoothingAtlas M} {ι:Type} [Fintype ι]
 public def restrict (d:zfD B ι) {κ:Type} [Fintype κ]
    (f:κ→ ι) (hf:Function.Injective f):zfD B κ where
  curves:=d.curves ∘ f
  radius:=d.radius ∘ f
  outerRadius:=d.outerRadius ∘ f
  chartRadius:=d.chartRadius ∘ f
  linearPart:=d.linearPart ∘ f
  convexPart:=d.convexPart ∘ f
  radius_pos a:=d.radius_pos (f a)
  radius_outer a:=d.radius_outer (f a)
  radius_chart a:=d.radius_chart (f a)
  weight_positive a:=d.weight_positive (f a)
  region a:=d.region (f a)
  carrier a:=d.carrier (f a)
  cover a:=d.cover (f a)
  first_coordinate a:=d.first_coordinate (f a)
  pair_finite a b hab:=d.pair_finite (f a) (f b) (fun h=>hab (hf h))
  triple_empty a b c hab hac hbc:=d.triple_empty (f a) (f b) (f c)
    (fun h=>hab (hf h)) (fun h=>hac (hf h)) (fun h=>hbc (hf h))
  tangencies_finite a b:=d.tangencies_finite (f a) (f b)
  independent a b hab p hp hpa hpb:=by
    apply d.independent (f a) (f b) (fun h=>hab (hf h)) p _ hpa hpb
    obtain ⟨j,_,k,_,hjk,hj,hk⟩:=hp
    exact ⟨f j,mem_univ _,f k,mem_univ _,fun h=>hjk (hf h),hj,hk⟩
  amplitude:=d.amplitude ∘ f
  phase:=d.phase ∘ f
  zgP a:=d.zgP (f a)
  zgh a:=d.zgh (f a)
  amplitude_nonneg a:=d.amplitude_nonneg (f a)
  amplitude_positive a:=d.amplitude_positive (f a)
  phase_germ a:=d.phase_germ (f a)
 theorem one_step [DecidableEq ι] (d:zfD B ι) (a:ι)
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    (n:zct F) (hgeom:zgf d.curves (zdB d.curves univ) F n)
    (hconvex: ∀ p∈ tsupport (B.weight (d.curves a).index),
      ‖ccV ((d.curves a).index:M) p-ccV ((d.curves a).index:M) (d.curves a).index‖ ≤ d.chartRadius a→
      ∀ v:Base,v≠ 0→ 0 < zcp (zbP g ((d.curves a).index:M))
        (zce (d.linearPart a) (d.convexPart a)
          (ccV ((d.curves a).index:M) (d.curves a).index))
        (ccV ((d.curves a).index:M) p) v v)
    (data:zaI g F) (h:SmoothMetric M)
    (htarget:h.inner=g.inner + (fun p=>(d.amplitude a p)^2 • SmoothingAtlas.zgt (d.phase a) p)):
    ∃ W:M→ Space,IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W)∧
      ∃ N:zct W,
        zgf (fun j:{j:ι // j≠ a}=>d.curves j)
          (zdB (fun j:{j:ι // j≠ a}=>d.curves j) univ) W N:=by
  apply circular_boundary_removal_step d.curves a d.radius d.outerRadius d.chartRadius
    d.radius_pos (d.radius_outer a) (d.radius_chart a) (d.weight_positive a) d.region d.carrier d.cover
    d.linearPart d.convexPart d.first_coordinate d.pair_finite d.triple_empty
    (d.tangencies_finite a) ?_ hF n hgeom hconvex (d.zgh a)
    (d.amplitude_nonneg a) (d.amplitude_positive a) (d.phase_germ a) data h htarget
  intro j k hjk p hp hj hk
  apply d.independent j k hjk p _ hj hk
  rwa [zRI d.curves d.radius d.carrier]
end zfD
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open zbh SM zai
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
namespace zfD
variable {B:SmoothingAtlas M} {ι:Type} [Fintype ι]
public def zvB (d:zfD B ι) (g:SmoothMetric M) (a:ι):Prop:=
  ∀ p∈ tsupport (B.weight (d.curves a).index),
    ‖ccV ((d.curves a).index:M) p-ccV ((d.curves a).index:M) (d.curves a).index‖ ≤ d.chartRadius a→
    ∀ v:Base,v≠ 0→ 0 < zcp (zbP g ((d.curves a).index:M))
      (zce (d.linearPart a) (d.convexPart a)
        (ccV ((d.curves a).index:M) (d.curves a).index))
      (ccV ((d.curves a).index:M) p) v v
 theorem realize_sequence (N:ℕ):
    ∀ (d:zfD B (Fin N)) (g:Fin (N+1)→ SmoothMetric M),
    (∀ a:Fin N,(g a.succ).inner=(g a.castSucc).inner +
      (fun p=>(d.amplitude a p)^2 • SmoothingAtlas.zgt (d.phase a) p))→
    (∀ a:Fin N,d.zvB (g a.castSucc) a)→
    ∀ (F:M→ Space) (n:zct F),
    IsSmoothIsometricImmersion M (g 0) F→ zaI (g 0) F→
    zgf d.curves (zdB d.curves univ) F n→
    ∃ W:M→ Space,IsSmoothIsometricImmersion M (g (Fin.last N)) W∧
      Nonempty (zaI (g (Fin.last N)) W)∧Nonempty (zct W):=by
  classical
  induction N with
  | zero=>
    intro d g _ _ F n hF data _
    exact ⟨F,hF,⟨data⟩,⟨n⟩⟩
  | succ N ih=>
    intro d g hstep hconvex F n hF data hgeom
    obtain ⟨W,hW,⟨good⟩,normal,hnew⟩:=d.one_step 0 hF n hgeom (hconvex 0) data
      (g (Fin.succ 0)) (hstep 0)
    let d':=d.restrict (Fin.succ:Fin N→ Fin (N+1)) (Fin.succ_injective N)
    let g':Fin (N+1)→ SmoothMetric M:=fun a=>g a.succ
    have hstep' (a:Fin N):(g' a.succ).inner=(g' a.castSucc).inner +
        (fun p=>(d'.amplitude a p)^2 • SmoothingAtlas.zgt (d'.phase a) p):=by
      simpa only [g',d',restrict,Function.comp_apply,zvB,Fin.succ_castSucc] using hstep a.succ
    have hconvex' (a:Fin N):d'.zvB (g' a.castSucc) a:=by
      simpa only [g',d',restrict,Function.comp_apply,zvB,Fin.succ_castSucc] using hconvex a.succ
    let f:Fin N→ {j:Fin (N+1) // j≠ 0}:=fun a=>⟨a.succ,Fin.succ_ne_zero a⟩
    have hf:Function.Injective f:=by
      intro a b hab
      exact Fin.succ_injective N (congrArg Subtype.val hab)
    have hsub:zdB d'.curves univ ⊆
        zdB (fun j:{j:Fin (N+1) // j≠ 0}=>d.curves j) univ:=by
      rintro p ⟨a,_,b,_,hab,ha,hb⟩
      exact ⟨f a,mem_univ _,f b,mem_univ _,fun h=>hab (hf h),ha,hb⟩
    have hgeom':zgf d'.curves (zdB d'.curves univ) W normal:=
      hnew.restrict f hf hsub
    obtain ⟨V,hV,hgood,hN⟩:=ih d' g' hstep' hconvex' W normal hW good hgeom'
    exact ⟨V,hV,hgood,hN⟩
end zfD
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Topology Manifold BigOperators
namespace SR
namespace FS
namespace zfh
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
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
variable {ι:Type} [Fintype ι] {u: ∀ p:M,CT p}
  (d:zfh ι u)
omit [IsManifold pM ∞ M] [CompactSpace M] in
lemma zVw (N:ℕ) (a:ι) (p:M):
    (d.znP N a p)^2=(N:ℝ)⁻¹*(d.amplitude a p)^2:=by
  rw [znP,div_pow,Real.sq_sqrt (Nat.cast_nonneg N)]
  exact div_eq_inv_mul _ _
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
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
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
omit [CompactSpace M] [T2Space M] in
lemma zE1 {g h:SmoothMetric M} (he:g.inner=h.inner):g=h:=by
  cases g
  cases h
  cases he
  rfl
namespace zfD
variable {B:SmoothingAtlas M} {N:ℕ} (d:zfD B (Fin N))
public def zx6 (p:M):CT p:=
  ∑ a,(d.amplitude a p)^2 • SmoothingAtlas.zgt (d.phase a) p
public def zOZ:zfh (Fin N) d.zx6 where
  amplitude:=d.amplitude
  phase:=d.phase
  smoothAmplitude:=d.zgh
  smoothPhase:=d.zgP
  sum_eq _:=rfl
public def zhn (k:Fin (N+1)):Finset (Fin N):=
  Finset.univ.filter (fun a=>a.val < k.val)
lemma ZK4:zhn (0:Fin (N+1))= ∅ :=by
  ext a
  simp [zhn]
lemma ZK2:zhn (Fin.last N)=Finset.univ:=by
  ext a
  simp [zhn]
lemma ZK3 (a:Fin N):zhn a.succ=insert a (zhn a.castSucc):=by
  ext b
  simp only [zhn,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
    Fin.val_succ,Fin.val_castSucc]
  constructor
  · intro h
    by_cases he:b=a
    · exact Or.inl he
    · exact Or.inr (by have hn:b.val≠ a.val:=fun h=>he (Fin.ext h); omega)
  · intro h
    rcases h with rfl | h <;> omega
lemma ZGP (a:Fin N):a ∉ zhn a.castSucc:=by
  simp [zhn]
public def zkU (g:SmoothMetric M) (k:Fin (N+1)):SmoothMetric M:=
  d.zOZ.zlT B g 1 0 (zhn k)
omit [T2Space M] in
lemma zAZ (g:SmoothMetric M) (k:Fin (N+1)):
    (d.zkU g k).inner=g.inner +
      (fun p=> ∑ a∈ zhn k,(d.amplitude a p)^2 • SmoothingAtlas.zgt (d.phase a) p):=by
  funext p
  change g.inner p + (d.zOZ.zht 1 0 (zhn k) p)=_
  simp [zfh.zht,zfh.term,zOZ]
omit [T2Space M] in
lemma ZK8 (g:SmoothMetric M):d.zkU g 0=g:=by
  apply zE1
  rw [d.zAZ,ZK4]
  funext p
  simp
omit [T2Space M] in
lemma ZK7 (g:SmoothMetric M) (a:Fin N):
    (d.zkU g a.succ).inner=(d.zkU g a.castSucc).inner +
      (fun p=>(d.amplitude a p)^2 • SmoothingAtlas.zgt (d.phase a) p):=by
  rw [d.zAZ,d.zAZ,ZK3]
  funext p
  simp only [Pi.add_apply,Finset.sum_insert (ZGP a)]
  abel
omit [T2Space M] in
lemma ZK6 (g:SmoothMetric M):
    (d.zkU g (Fin.last N)).inner=g.inner+d.zx6:=by
  rw [d.zAZ,ZK2]
  rfl
 theorem realize_total (g h:SmoothMetric M)
    (htarget:h.inner=g.inner+d.zx6)
    (hconvex: ∀ a:Fin N,d.zvB (d.zkU g a.castSucc) a)
    {F:M→ Space} (n:zct F) (hF:IsSmoothIsometricImmersion M g F)
    (data:zaI g F)
    (hgeom:zgf d.curves (zdB d.curves univ) F n):
    ∃ W:M→ Space,IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W):=by
  have hstart:d.zkU g 0=g:=d.ZK8 g
  have hend:d.zkU g (Fin.last N)=h:=
    zE1 ((d.ZK6 g).trans htarget.symm)
  have hF':IsSmoothIsometricImmersion M (d.zkU g 0) F:=by rwa [hstart]
  have hdata:zaI (d.zkU g 0) F:=by rwa [hstart]
  obtain ⟨W,hW,hgood,_⟩:=realize_sequence N d (d.zkU g)
    (d.ZK7 g) hconvex F n hF' hdata hgeom
  rw [hend] at hW hgood
  exact ⟨W,hW,hgood⟩
end zfD
end FS
end SR
end
section
open scoped BigOperators
namespace SR
namespace FS
lemma Zye {m j j' k k':ℕ} (hj:j < m) (hj':j' < m):
    j'+m*k' < j+m*k↔k' < k ∨ k'=k∧j' < j:=by
  by_cases hk:k' < k
  · have hb:=Nat.mul_le_mul_left m hk
    simp only [Nat.mul_succ] at hb
    constructor
    · exact fun _=>Or.inl hk
    · intro _
      nlinarith
  by_cases he:k'=k
  · subst k'
    simp only [lt_self_iff_false,false_or,true_and]
    omega
  · have hk':k < k':=by omega
    have hb:=Nat.mul_le_mul_left m hk'
    simp only [Nat.mul_succ] at hb
    constructor
    · intro h
      exfalso
      nlinarith
    · rintro (h | ⟨h,_⟩) <;> contradiction
 theorem finite_cycle_prefix_sum {V:Type} [AddCommMonoid V] {N m:ℕ}
    (T:Fin N→ Fin m→ V) (u:V) (hsum: ∀ k,∑ j,T k j=u)
    (k:Fin N) (j:Fin m):
    (∑ a∈ zfD.zhn
        ((finProdFinEquiv (k,j)).castSucc),
      T a.divNat a.modNat)=
      k.val • u + ∑ b∈ zfD.zhn j.castSucc,T k b:=by
  classical
  have horder (k':Fin N) (j':Fin m):
      (finProdFinEquiv (k',j')).val < (finProdFinEquiv (k,j)).val↔
        k'.val < k.val ∨ k'=k∧j'.val < j.val:=by
    change j'.val+m*k'.val < j.val+m*k.val↔_
    rw [Fin.ext_iff]
    exact Zye j.isLt j'.isLt
  have hprefix:(∑ a∈ zfD.zhn
        ((finProdFinEquiv (k,j)).castSucc),T a.divNat a.modNat)=
      ∑ k':Fin N,∑ j':Fin m,
        if k'.val < k.val ∨ k'=k∧j'.val < j.val then T k' j' else 0:=by
    rw [zfD.zhn,Finset.sum_filter]
    rw [← Equiv.sum_comp finProdFinEquiv]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro k' _
    apply Finset.sum_congr rfl
    intro j' _
    have hinv:(finProdFinEquiv (k',j')).divNat=k'∧
        (finProdFinEquiv (k',j')).modNat=j':=by
      exact Prod.mk.inj (finProdFinEquiv.symm_apply_apply (k',j'))
    simp only [Fin.val_castSucc,horder,hinv.1,hinv.2]
  rw [hprefix]
  have hinner (k':Fin N):
      (∑ j':Fin m,if k'.val < k.val ∨ k'=k∧j'.val < j.val then T k' j' else 0)=
      (if k'.val < k.val then u else 0) +
        (if k'=k then ∑ b∈ zfD.zhn j.castSucc,T k b else 0):=by
    by_cases hk:k'.val < k.val
    · have hne:k'≠ k:=by intro h; subst k'; omega
      simp [hk,hne,hsum]
    · by_cases he:k'=k
      · subst k'
        simp [zfD.zhn,Finset.sum_filter]
      · simp [hk,he]
  simp_rw [hinner]
  rw [Finset.sum_add_distrib]
  have hcount:(∑ k':Fin N,if k'.val < k.val then u else 0)=k.val • u:=by
    rw [← Finset.sum_filter,Finset.sum_const]
    congr 1
    have hf:Finset.univ.filter (fun k':Fin N=>k'.val < k.val)=Finset.Iio k:=by
      ext a
      simp
    rw [hf,Fin.card_Iio]
  rw [hcount]
  simp
lemma Zyf {V:Type} [AddCommMonoid V] {N m:ℕ}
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
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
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
omit [T2Space M] in
lemma ZK5 (g:SmoothMetric M) (k:Fin N) (j:Fin m):
    d.zkU g (finProdFinEquiv (k,j)).castSucc=
      (f k).zlT B g N k.val (zhn j.castSucc):=by
  apply zE1
  rw [d.zAZ]
  funext p
  change g.inner p + _=g.inner p + (f k).zht N k.val (zhn j.castSucc) p
  congr 1
  simp_rw [d.zXt f ha hp]
  rw [← Finset.smul_sum]
  rw [finite_cycle_prefix_sum (fun a b=>(f a).term b p) (u p)
    (fun a=>(f a).sum_eq p) k j]
  rw [smul_add,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  change ((N:ℝ)⁻¹ * (k.val:ℝ)) • u p + _=_
  rw [mul_comm]
  rfl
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
open Set Manifold Bundle
open scoped ContDiff Topology Manifold BigOperators
namespace SR
namespace FS
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XgY:NormedAddCommGroup TF:=inferInstance
local instance XgZ:NormedSpace ℝ TF:=inferInstance
local instance XgW: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XgX: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace zfh
variable {ι:Type} [Fintype ι] {u: ∀ p:M,CT p}
  (d:zfh ι u) (A:SmoothingAtlas M)
lemma ZHS {D:ℝ} (hD:0≤ D) (m:ℕ)
    (hb: ∀ a,A.TW 1 m D (d.term a)) (s:Finset ι):
    A.TW 1 m ((Fintype.card ι:ℝ)*D) (fun p=> ∑ a∈ s,d.term a p):=by
  classical
  intro i
  change WE.WB univ 1 m _
    (A.zcd A.zap i (fun p=> ∑ a∈ s,d.term a p))
  rw [A.zIv]
  have hh:=WE.WB.finset_sum uniqueDiffOn_univ zero_le_one s
    (fun _:ι=>D) (fun a=>A.zcd A.zap i (d.term a))
    (fun a _=>(A.zgW A.zap A.zb1 i (d.zBS A a)).contDiffOn)
    (fun a _=>hb a i)
  apply hh.mono_const
  simp only [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ s) hD
lemma ZQi {D:ℝ} (hD:0≤ D) (m:ℕ)
    (hb: ∀ a,A.TW 1 m D (d.term a)) (N:ℕ) (s:Finset ι):
    A.TW 1 m ((Fintype.card ι:ℝ)*D/(N:ℝ))
      ((N:ℝ)⁻¹ • (fun p=> ∑ a∈ s,d.term a p)):=by
  have hh:=A.ziV
    (ContMDiff.sum_section (fun a _=>d.zBS A a))
    (d.ZHS A hD m hb s) (N:ℝ)⁻¹
  convert hh using 1
  rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
  ring
lemma Zt3 {D C:ℝ} (hD:0≤ D) (m:ℕ)
    (hb: ∀ a,A.TW 1 m D (d.term a))
    (g:SmoothMetric M) (N c:ℕ) (s:Finset ι)
    (hpath:A.TW 1 m C (g.inner+((c:ℝ)/(N:ℝ)) • u)):
    A.TW 1 m (C+(Fintype.card ι:ℝ)*D/(N:ℝ))
      (d.zlT A g N c s).inner:=by
  have hsmooth:=g.contMDiff.add_section
    ((d.ZhI A).const_smul_section (a:=(c:ℝ)/(N:ℝ)))
  have hss:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p ((N:ℝ)⁻¹ • ∑ a∈ s,d.term a p)):=
    (ContMDiff.sum_section (fun a _=>d.zBS A a)).const_smul_section
  have hh:=A.zia hsmooth hss zero_le_one hpath
    (d.ZQi A hD m hb N s)
  have he:(d.zlT A g N c s).inner=
      (g.inner+((c:ℝ)/(N:ℝ)) • u)+(N:ℝ)⁻¹ • (fun p=> ∑ a∈ s,d.term a p):=by
    funext p
    change g.inner p+(((c:ℝ)/(N:ℝ)) • u p+(N:ℝ)⁻¹ • ∑ a∈ s,d.term a p)=_
    exact (add_assoc _ _ _).symm
  rw [he]
  exact hh
omit [IsManifold pM ∞ M] [CompactSpace M] in
lemma Zwc (D:ℝ):
    ∃ N:ℕ,0 < N∧(Fintype.card ι:ℝ)*D/(N:ℝ)≤ 1:=by
  obtain ⟨N,hN⟩:=exists_nat_gt (max 0 ((Fintype.card ι:ℝ)*D))
  have hN0:(0:ℝ) < N:=(le_max_left _ _).trans_lt hN
  refine ⟨N,by exact_mod_cast hN0,?_⟩
  exact (div_le_one hN0).mpr ((le_max_right _ _).trans hN.le)
end zfh
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZA7 (m:ℕ) (D:ℝ) (hD:0≤ D):
    ∃ N:ℕ,0 < N∧ ∀ (B:SmoothingAtlas M) (g g₀:SmoothMetric M)
      (c C:ℝ),(∀ p v,c*g.inner p v v≤ g₀.inner p v v)→
      ∀ (u: ∀ p:M,CT p)
        (f:Fin N→ zfh (Fin m) u),
      (∀ k a,A.TW 1 1 D ((f k).term a))→
      (∀ k:Fin N,A.TW 1 1 C (g₀.inner+((k.val:ℝ)/(N:ℝ)) • u))→
      ∀ d:zfD B (Fin (N*m)),
      (∀ a p,d.amplitude a p=(f a.divNat).znP N a.modNat p)→
      (∀ a,d.phase a=(f a.divNat).phase a.modNat)→
      ∀ a:Fin (N*m),A.TW 1 1 (C+1) (d.zkU g₀ a.castSucc).inner∧
        ∀ p v,c*g.inner p v v≤ (d.zkU g₀ a.castSucc).inner p v v:=by
  obtain ⟨N,hN,hcount⟩:=zfh.Zwc (ι:=Fin m) D
  refine ⟨N,hN,?_⟩
  intro B g g₀ c C hlower u f hb hpath d ha hp a
  obtain ⟨⟨k,j⟩,rfl⟩:=finProdFinEquiv.surjective a
  rw [d.ZK5 f ha hp g₀ k j]
  have he:(f k).zlT B g₀ N k.val (zfD.zhn j.castSucc)=
      (f k).zlT A g₀ N k.val (zfD.zhn j.castSucc):=
    zE1 rfl
  rw [he]
  refine ⟨?_,?_⟩
  · have hh:=(f k).Zt3 A hD 1 (hb k) g₀ N k.val
      (zfD.zhn j.castSucc) (hpath k)
    intro i
    apply (hh i).mono_const
    simpa only [Fintype.card_fin] using add_le_add_right hcount C
  · intro p v
    exact (hlower p v).trans ((f k).Zt4 A g₀ N k.val
      (zfD.zhn j.castSucc) p v)
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open SM zai
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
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
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZAY (g:SmoothMetric M) (c C:ℝ)
    (B:SmoothingAtlas M) (r L K:B.centers→ ℝ)
    (hL: ∀ i,0 < L i)
    (hreg: ∀ i:B.centers,zbU (i:M) (r i) ⊆ (ccV (i:M)).target)
    (hnon: ∀ i p,0≤ B.weight i p)
    (hpos: ∀ i p,0 < B.weight i p↔p∈ zcf (i:M) (r i))
    (hphase: ∀ h:SmoothMetric M,A.TW 1 1 (C+1) h.inner→
      (∀ q v,c*g.inner q v v≤ h.inner q v v)→
      ∀ (i:B.centers) (q:M),q∈ zdW (i:M) (r i)→
        ∀ ell:Base,‖ell‖ ≤ K i→ ∀ v:Base,
          (L i/2)*(v.1^2+v.2^2)≤ zcp (zbP h (i:M))
            (zce ell (L i) (ccV (i:M) i))
            (ccV (i:M) q) v v)
    (m:ℕ) (D:ℝ) (hD:0≤ D):
    ∃ N:ℕ,0 < N∧ ∀ g₀:SmoothMetric M,
      (∀ p v,c*g.inner p v v≤ g₀.inner p v v)→
      ∀ (u: ∀ p:M,CT p)
        (f:Fin N→ zfh (Fin m) u),
      (∀ k a,A.TW 1 1 D ((f k).term a))→
      (∀ k:Fin N,A.TW 1 1 C (g₀.inner+((k.val:ℝ)/(N:ℝ)) • u))→
      ∀ d:zfD B (Fin (N*m)),
      (∀ a p,d.amplitude a p=(f a.divNat).znP N a.modNat p)→
      (∀ a,d.phase a=(f a.divNat).phase a.modNat)→
      (∀ a,d.convexPart a=L (d.curves a).index)→
      (∀ a,‖d.linearPart a‖ ≤ K (d.curves a).index)→
      ∀ h:SmoothMetric M,h.inner=g₀.inner+u→
      ∀ (F:M→ Space) (n:zct F),IsSmoothIsometricImmersion M g₀ F→
        zaI g₀ F→
        zgf d.curves (zdB d.curves univ) F n→
      ∃ W:M→ Space,IsSmoothIsometricImmersion M h W∧Nonempty (zaI h W):=by
  obtain ⟨N,hN,hbounds⟩:=A.ZA7 m D hD
  refine ⟨N,hN,?_⟩
  intro g₀ hlower u f hb hpath d ha hp hpart hell h htarget F n hF data hgeom
  have hcv (a:Fin (N*m)):d.zvB (d.zkU g₀ a.castSucc) a:=by
    intro q hq _hqrad v hv
    obtain ⟨hbound,hlow⟩:=hbounds B g g₀ c C hlower u f hb hpath d ha hp a
    have hqc:=zSx r hreg hnon hpos (d.curves a).index hq
    have he:=hphase _ hbound hlow (d.curves a).index q hqc (d.linearPart a) (hell a) v
    rw [hpart]
    have hs:0 < v.1^2+v.2^2:=by
      by_contra hn
      have h1:v.1=0:=sq_eq_zero_iff.mp (by nlinarith [sq_nonneg v.2])
      have h2:v.2=0:=sq_eq_zero_iff.mp (by nlinarith [sq_nonneg v.1])
      exact hv (Prod.ext h1 h2)
    exact (mul_pos (half_pos (hL _)) hs).trans_le he
  apply d.realize_total g₀ h _ hcv n hF data hgeom
  rw [d.ZhT f ha hp hN]
  exact htarget
end SmoothingAtlas
end FS
end SR
end
end OAI

section
namespace OAI.SR.FS.SmoothingAtlas
open Set Filter Manifold
open scoped ContDiff Topology
open SM zai
include _hfact0 _hfact1 _hfact2 _hfact3 _hfact4 _hfact5 _hfact6 _hfact7 _hfact8 in
lemma prove_R3Prop_IndepCircReal : R3Prop_IndepCircReal := by
  intro M _ _ _ _ _ A g c C B r L K hL hreg hnon hpos hphase m D hD
  exact ZAY A g c C B r L K hL hreg hnon hpos hphase m D hD
end OAI.SR.FS.SmoothingAtlas
end

end R3WithFacts
end

theorem OMA.solution : OMA.R_mo_78026_R3_H3_R1_H4_R1.H4 :=
  fun h1 h2 h3 hp he =>
    @OAI.SR.FS.SmoothingAtlas.prove_R3Prop_IndepCircReal ⟨h1.1⟩ ⟨h1.2.1⟩ ⟨h1.2.2⟩ ⟨h2⟩ ⟨h3.1⟩ ⟨h3.2.1⟩ ⟨h3.2.2⟩ ⟨hp⟩ ⟨he⟩
