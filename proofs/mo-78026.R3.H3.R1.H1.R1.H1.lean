import OMAReductions.R_mo_78026_R3_H3_R1_H1_R1
/- Apache-2.0. Adapted from mo-78026.R1 (laurilehtinen), mo-78026.R2, openai/math and sphere-eversion.
See mo-78026.R3 for the full attribution and shallow-tree reorganization. -/

noncomputable section
namespace OAI
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace SM
section Gram
variable {n:ℕ}
lemma zVX (X Y:Ambient n) (hD:gramDet X Y≠ 0) (ux uy:ℂ):
    X ⬝ᵥ zgT X Y ux uy=ux:=by
  simp only [zgT,dotProduct_add,dotProduct_smul,smul_eq_mul,liftX,liftY]
  field_simp
  simp only [gramDet] at *
  ring
lemma zVY (X Y:Ambient n) (hD:gramDet X Y≠ 0) (ux uy:ℂ):
    Y ⬝ᵥ zgT X Y ux uy=uy:=by
  simp only [zgT,dotProduct_add,dotProduct_smul,smul_eq_mul,liftX,liftY,
    dotProduct_comm Y X]
  field_simp
  simp only [gramDet] at *
  ring
lemma zKy (X Y W:Ambient n) (hD:gramDet X Y≠ 0):
    X ⬝ᵥ zf0 X Y W=0:=by
  simp only [zf0,dotProduct_sub,zVX X Y hD,sub_self]
lemma zKz (X Y W:Ambient n) (hD:gramDet X Y≠ 0):
    Y ⬝ᵥ zf0 X Y W=0:=by
  simp only [zf0,dotProduct_sub,zVY X Y hD,sub_self]
end Gram
section SmoothFormulas
variable {n:ℕ}
lemma zd2 {F G:Field n} {p:Base}
    (hF:ContDiffAt ℝ ∞ F p) (hG:ContDiffAt ℝ ∞ G p):
    ContDiffAt ℝ ∞ (fun q=>F q ⬝ᵥ G q) p:=by
  unfold dotProduct
  exact ContDiffAt.sum fun i _=>(contDiffAt_pi.mp hF i).mul (contDiffAt_pi.mp hG i)
lemma zpS {a b:Scalar} {p:Base}
    (ha:ContDiffAt ℝ ∞ a p) (hb:ContDiffAt ℝ ∞ b p) (hne:b p≠ 0):
    ContDiffAt ℝ ∞ (fun q=>a q / b q) p:=by
  simp only [div_eq_mul_inv]
  exact ha.mul (hb.fun_inv hne)
lemma zv2 {X Y:Field n} {p:Base}
    (hX:ContDiffAt ℝ ∞ X p) (hY:ContDiffAt ℝ ∞ Y p):
    ContDiffAt ℝ ∞ (fun q=>gramDet (X q) (Y q)) p:=
  ((zd2 hX hX).mul (zd2 hY hY)).sub ((zd2 hX hY).pow 2)
lemma zyT {X Y:Field n} {ux uy:Scalar} {p:Base}
    (hX:ContDiffAt ℝ ∞ X p) (hY:ContDiffAt ℝ ∞ Y p)
    (hx:ContDiffAt ℝ ∞ ux p) (hy:ContDiffAt ℝ ∞ uy p)
    (hD:gramDet (X p) (Y p)≠ 0):
    ContDiffAt ℝ ∞ (fun q=>liftX (X q) (Y q) (ux q) (uy q)) p:=
  zpS (((zd2 hY hY).mul hx).sub ((zd2 hX hY).mul hy))
    (zv2 hX hY) hD
lemma zyU {X Y:Field n} {ux uy:Scalar} {p:Base}
    (hX:ContDiffAt ℝ ∞ X p) (hY:ContDiffAt ℝ ∞ Y p)
    (hx:ContDiffAt ℝ ∞ ux p) (hy:ContDiffAt ℝ ∞ uy p)
    (hD:gramDet (X p) (Y p)≠ 0):
    ContDiffAt ℝ ∞ (fun q=>liftY (X q) (Y q) (ux q) (uy q)) p:=
  zpS (((zd2 hX hX).mul hy).sub ((zd2 hX hY).mul hx))
    (zv2 hX hY) hD
lemma ztF {X Y:Field n} {ux uy:Scalar} {p:Base}
    (hX:ContDiffAt ℝ ∞ X p) (hY:ContDiffAt ℝ ∞ Y p)
    (hx:ContDiffAt ℝ ∞ ux p) (hy:ContDiffAt ℝ ∞ uy p)
    (hD:gramDet (X p) (Y p)≠ 0):
    ContDiffAt ℝ ∞ (fun q=>zgT (X q) (Y q) (ux q) (uy q)) p:=
  ((zyT hX hY hx hy hD).smul hX).add ((zyU hX hY hx hy hD).smul hY)
lemma zv3 {X Y W:Field n} {p:Base}
    (hX:ContDiffAt ℝ ∞ X p) (hY:ContDiffAt ℝ ∞ Y p) (hW:ContDiffAt ℝ ∞ W p)
    (hD:gramDet (X p) (Y p)≠ 0):
    ContDiffAt ℝ ∞ (fun q=>zf0 (X q) (Y q) (W q)) p:=
  hW.sub (ztF hX hY (zd2 hX hW) (zd2 hY hW) hD)
lemma zpT {G:Field n} {p:Base}
    (hG:ContDiffAt ℝ ∞ G p)
    (hD:gramDet (zaa dx G p) (zaa dy G p)≠ 0) (v w:Base):
    ContDiffAt ℝ ∞ (zdc G v w) p:=
  zv3 (zeg hG dx) (zeg hG dy)
    (zeg (zeg hG w) v) hD
lemma zTI {G:Field n} {p:Base}
    (hG:ContDiffAt ℝ ∞ G p)
    (hD:gramDet (zaa dx G p) (zaa dy G p)≠ 0) (v w:Base):
    ContDiffAt ℝ ∞ (zig G v w) p:=by
  have hX:=zeg hG dx
  have hY:=zeg hG dy
  have hSec:=zeg (zeg hG w) v
  exact zyT hX hY (zd2 hX hSec) (zd2 hY hSec) hD
lemma zTJ {G:Field n} {p:Base}
    (hG:ContDiffAt ℝ ∞ G p)
    (hD:gramDet (zaa dx G p) (zaa dy G p)≠ 0) (v w:Base):
    ContDiffAt ℝ ∞ (zih G v w) p:=by
  have hX:=zeg hG dx
  have hY:=zeg hG dy
  have hSec:=zeg (zeg hG w) v
  exact zyU hX hY (zd2 hX hSec) (zd2 hY hSec) hD
lemma zyZ {G:Field n} {p:Base}
    (hG:ContDiffAt ℝ ∞ G p)
    (hD:gramDet (zaa dx G p) (zaa dy G p)≠ 0)
    (hb:zbQ G p ⬝ᵥ zbQ G p≠ 0) (v w:Base):
    ContDiffAt ℝ ∞ (zfN G v w) p:=
  zpS (zd2 (zpT hG hD v w)
    (zpT hG hD dy dy))
    (zd2 (zpT hG hD dy dy) (zpT hG hD dy dy)) hb
end SmoothFormulas
end SM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace WE
variable {E F G H:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
lemma WB.zaH {U:Set E} {s C:ℝ} {m r:ℕ} {f:E→ F}
    (h:WB U s m C f) (hr:r≤ m):WB U s r C f:=
  fun j hj=>h j (hj.trans hr)
lemma WB.comp {U:Set E} {V:Set F} (hU:UniqueDiffOn ℝ U) (hV:UniqueDiffOn ℝ V)
    {s C D:ℝ} {m:ℕ} {f:E→ F} {g:F→ G} (hs:0 < s) (hC:1≤ C) (hD:0≤ D)
    (hf:ContDiffOn ℝ ∞ f U) (hg:ContDiffOn ℝ ∞ g V) (hUV:MapsTo f U V)
    (hbf:WB U s m C f)
    (hbg: ∀ j≤ m,∀ x∈ U,‖iteratedFDerivWithin ℝ j g V (f x)‖ ≤ D):
    WB U s m ((m.factorial:ℝ) * D * C ^ m) (g ∘ f):=by
  have hC0:0≤ C:=le_trans zero_le_one hC
  intro j hj x hx
  have hi (i:ℕ) (hi1:1≤ i) (hij:i≤ j):
      ‖iteratedFDerivWithin ℝ i f U x‖ ≤ (C / s) ^ i:=by
    have hp:C≤ C ^ i:=by
      simpa only [pow_one] using pow_le_pow_right₀ hC hi1
    calc
      _≤ C / s ^ i:=hbf.zgn hs (hij.trans hj) hx
      _≤ C ^ i / s ^ i:=div_le_div_of_nonneg_right hp (pow_nonneg hs.le _)
      _=_:=(div_pow C s i).symm
  have hn:(j:ℕ∞ω)≤ ∞ :=by exact_mod_cast (le_top:(j:ℕ∞)≤ ⊤)
  have hh:=norm_iteratedFDerivWithin_comp_le hg hf hn hV hU hUV hx
    (fun i hij=>hbg i (hij.trans hj) x hx) hi
  calc
    _≤ s ^ j * ((j.factorial:ℝ) * D * (C / s) ^ j):=
      mul_le_mul_of_nonneg_left hh (pow_nonneg hs.le _)
    _=(j.factorial:ℝ) * D * C ^ j:=by
      rw [div_pow]
      field_simp
    _≤ _:=by
      gcongr
end WE
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace SM
open SR.WE
section Quantitative
variable {n:ℕ}
public structure zbD (G:Field n) (U:Set Base):Prop where
  isOpen:IsOpen U
  smooth:ContDiffOn ℝ ∞ G U
  determinant: ∀ p∈ U,gramDet (zaa dx G p) (zaa dy G p)≠ 0
  good: ∀ p∈ U,zbQ G p ⬝ᵥ zbQ G p≠ 0
lemma zbD.zix {G:Field n} {U:Set Base} (h:zbD G U)
    {p:Base} (hp:p∈ U):ContDiffAt ℝ ∞ G p:=
  (h.smooth p hp).contDiffAt (h.isOpen.mem_nhds hp)
lemma zbD.zig {G:Field n} {U:Set Base} (h:zbD G U) (v w:Base):
    ContDiffOn ℝ ∞ (zig G v w) U:=by
  intro p hp
  exact (zTI (h.zix hp) (h.determinant p hp) v w).contDiffWithinAt
lemma zbD.zih {G:Field n} {U:Set Base} (h:zbD G U) (v w:Base):
    ContDiffOn ℝ ∞ (zih G v w) U:=by
  intro p hp
  exact (zTJ (h.zix hp) (h.determinant p hp) v w).contDiffWithinAt
lemma zbD.zfN {G:Field n} {U:Set Base} (h:zbD G U) (v w:Base):
    ContDiffOn ℝ ∞ (zfN G v w) U:=by
  intro p hp
  exact (zyZ (h.zix hp) (h.determinant p hp) (h.good p hp) v w).contDiffWithinAt
public structure zmu (G:Field n) (U:Set Base) (s:ℝ) (m:ℕ) (K:ℝ):Prop where
  xxX:WB U s m K (zig G dx dx)
  xxY:WB U s m K (zih G dx dx)
  xyX:WB U s m K (zig G dx dy)
  xyY:WB U s m K (zih G dx dy)
  yyX:WB U s m K (zig G dy dy)
  yyY:WB U s m K (zih G dy dy)
  ratioxx:WB U s m K (zfN G dx dx)
  ratioxy:WB U s m K (zfN G dx dy)
lemma zmu.zaH {G:Field n} {U:Set Base} {s K:ℝ} {m r:ℕ}
    (h:zmu G U s m K) (hr:r≤ m):zmu G U s r K:=
  ⟨h.xxX.zaH hr,h.xxY.zaH hr,h.xyX.zaH hr,h.xyY.zaH hr,
    h.yyX.zaH hr,h.yyY.zaH hr,h.ratioxx.zaH hr,h.ratioxy.zaH hr⟩
lemma zbD.zdc {G:Field n} {U:Set Base} (h:zbD G U) (v w:Base):
    ContDiffOn ℝ ∞ (zdc G v w) U:=by
  intro p hp
  exact (zpT (h.zix hp) (h.determinant p hp) v w).contDiffWithinAt
public structure zpB (G:Field n) (U:Set Base) (s:ℝ) (m:ℕ) (K:ℝ):
    Prop extends zmu G U s m K where
  secondxx:WB U s m K (zdc G dx dx)
  secondxy:WB U s m K (zdc G dx dy)
lemma zpB.zaH {G:Field n} {U:Set Base} {s K:ℝ} {m r:ℕ}
    (h:zpB G U s m K) (hr:r≤ m):zpB G U s r K:=
  ⟨h.tozmu.zaH hr,h.secondxx.zaH hr,h.secondxy.zaH hr⟩
public def znq (G:Field n):Field n:=fun p=>
  zgT (zaa dx G p) (zaa dy G p) 1 0
public def znr (G:Field n):Field n:=fun p=>
  zgT (zaa dx G p) (zaa dy G p) 0 1
public def ziQ (G:Field n):Field n:=fun p=>
  (zbQ G p ⬝ᵥ zbQ G p)⁻¹ • zbQ G p
lemma zbD.znq {G:Field n} {U:Set Base} (h:zbD G U):
    ContDiffOn ℝ ∞ (znq G) U:=by
  intro p hp
  exact (ztF (zeg (h.zix hp) dx)
    (zeg (h.zix hp) dy) contDiffAt_const contDiffAt_const
    (h.determinant p hp)).contDiffWithinAt
lemma zbD.znr {G:Field n} {U:Set Base} (h:zbD G U):
    ContDiffOn ℝ ∞ (znr G) U:=by
  intro p hp
  exact (ztF (zeg (h.zix hp) dx)
    (zeg (h.zix hp) dy) contDiffAt_const contDiffAt_const
    (h.determinant p hp)).contDiffWithinAt
public structure zbX (G:Field n) (U:Set Base) (s:ℝ) (m:ℕ) (K:ℝ):
    Prop extends zpB G U s m K where
  dualx:WB U s m K (znq G)
  dualy:WB U s m K (znr G)
  dualn:WB U s m K (ziQ G)
lemma zbX.zaH {G:Field n} {U:Set Base} {s K:ℝ} {m r:ℕ}
    (h:zbX G U s m K) (hr:r≤ m):
    zbX G U s r K:=
  ⟨h.tozpB.zaH hr,h.dualx.zaH hr,
    h.dualy.zaH hr,h.dualn.zaH hr⟩
end Quantitative
end SM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
open SR.SM
open SR.WE
lemma znG {n:ℕ} (X Y:RVec n):
    complexify X ⬝ᵥ complexify Y=(X ⬝ᵥ Y:ℝ):=by
  simp [dotProduct,← Complex.ofReal_mul,← Complex.ofReal_sum]
lemma zrA (X Y:RVec 4):
    gramDet (complexify X) (complexify Y)=(NF.gramDet X Y:ℝ):=by
  simp [gramDet,NF.gramDet,znG]
lemma ztB (X Y W:RVec 4):
    complexify (zaQ X Y W)=zf0 (complexify X) (complexify Y) (complexify W):=by
  ext i
  simp [zaQ,zf0,zgT,liftX,liftY,znG,zrA]
  ring
lemma zgb (X Y W:RVec 4) (hD:NF.gramDet X Y≠ 0):
    X ⬝ᵥ zaQ X Y W=0∧Y ⬝ᵥ zaQ X Y W=0:=by
  have hd:gramDet (complexify X) (complexify Y)≠ 0:=by
    rw [zrA]; exact Complex.ofReal_ne_zero.mpr hD
  constructor
  · exact Complex.ofReal_injective (by
      rw [← znG,ztB]; exact zKy _ _ _ hd)
  · exact Complex.ofReal_injective (by
      rw [← znG,ztB]; exact zKz _ _ _ hd)
lemma zbK {n:ℕ} {F:RField n} (hF:ContDiff ℝ ∞ F) (v:Base):
    ContDiff ℝ ∞ (zaa v F):=by
  exact (hF.fderiv_right (by simp)).clm_apply contDiff_const
end RM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM Set Bundle Manifold
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
public def zbd (p:M):Base:=za9 (extChartAt pM p p)
public def zaG (F:M→ Space) (p:M):RField 4:=
  sC ∘ F ∘ (extChartAt pM p).symm ∘ za9.symm
lemma zzb (p:M):zbd p∈ zeA p:=by
  simp [zbd,zeA]
lemma ZrE (F:M→ Space) (p:M):
    zaG F p (zbd p)=sC (F p):=by
  simp [zaG,zbd]
lemma zpX [IsManifold pM ∞ M] {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (p:M):
    ContDiffOn ℝ ∞ (zaG F p) (zeA p):=by
  apply ContMDiffOn.contDiffOn
  have hChart:=contMDiffOn_extChartAt_symm (I:=pM) (n:=(∞ :ℕ∞ω)) p
  have h1:=hF.comp_contMDiffOn hChart
  have h2:=sC.contDiff.contMDiff.comp_contMDiffOn h1
  exact h2.comp za9.symm.contDiff.contMDiff.contMDiffOn
    (fun x hx=>hx)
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
namespace SM
open SR.WE
namespace LowJet
variable {n:ℕ}
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma zd2 {F G:E→ Ambient n} {p:E}
    (hF:ContDiffAt ℝ ∞ F p) (hG:ContDiffAt ℝ ∞ G p):
    ContDiffAt ℝ ∞ (fun q=>F q ⬝ᵥ G q) p:=by
  unfold dotProduct
  exact ContDiffAt.sum fun i _=>(contDiffAt_pi.mp hF i).mul (contDiffAt_pi.mp hG i)
lemma zpS {a b:E→ ℂ} {p:E}
    (ha:ContDiffAt ℝ ∞ a p) (hb:ContDiffAt ℝ ∞ b p) (hne:b p≠ 0):
    ContDiffAt ℝ ∞ (fun q=>a q / b q) p:=by
  simp only [div_eq_mul_inv]
  exact ha.mul (hb.fun_inv hne)
lemma zv2 {X Y:E→ Ambient n} {p:E}
    (hX:ContDiffAt ℝ ∞ X p) (hY:ContDiffAt ℝ ∞ Y p):
    ContDiffAt ℝ ∞ (fun q=>gramDet (X q) (Y q)) p:=
  ((zd2 hX hX).mul (zd2 hY hY)).sub ((zd2 hX hY).pow 2)
lemma zyT {X Y:E→ Ambient n} {ux uy:E→ ℂ} {p:E}
    (hX:ContDiffAt ℝ ∞ X p) (hY:ContDiffAt ℝ ∞ Y p)
    (hx:ContDiffAt ℝ ∞ ux p) (hy:ContDiffAt ℝ ∞ uy p)
    (hD:gramDet (X p) (Y p)≠ 0):
    ContDiffAt ℝ ∞ (fun q=>liftX (X q) (Y q) (ux q) (uy q)) p:=
  zpS (((zd2 hY hY).mul hx).sub ((zd2 hX hY).mul hy))
    (zv2 hX hY) hD
lemma zyU {X Y:E→ Ambient n} {ux uy:E→ ℂ} {p:E}
    (hX:ContDiffAt ℝ ∞ X p) (hY:ContDiffAt ℝ ∞ Y p)
    (hx:ContDiffAt ℝ ∞ ux p) (hy:ContDiffAt ℝ ∞ uy p)
    (hD:gramDet (X p) (Y p)≠ 0):
    ContDiffAt ℝ ∞ (fun q=>liftY (X q) (Y q) (ux q) (uy q)) p:=
  zpS (((zd2 hX hX).mul hy).sub ((zd2 hX hY).mul hx))
    (zv2 hX hY) hD
lemma ztF {X Y:E→ Ambient n} {ux uy:E→ ℂ} {p:E}
    (hX:ContDiffAt ℝ ∞ X p) (hY:ContDiffAt ℝ ∞ Y p)
    (hx:ContDiffAt ℝ ∞ ux p) (hy:ContDiffAt ℝ ∞ uy p)
    (hD:gramDet (X p) (Y p)≠ 0):
    ContDiffAt ℝ ∞ (fun q=>zgT (X q) (Y q) (ux q) (uy q)) p:=
  ((zyT hX hY hx hy hD).smul hX).add ((zyU hX hY hx hy hD).smul hY)
lemma zv3 {X Y W:E→ Ambient n} {p:E}
    (hX:ContDiffAt ℝ ∞ X p) (hY:ContDiffAt ℝ ∞ Y p) (hW:ContDiffAt ℝ ∞ W p)
    (hD:gramDet (X p) (Y p)≠ 0):
    ContDiffAt ℝ ∞ (fun q=>zf0 (X q) (Y q) (W q)) p:=
  hW.sub (ztF hX hY (zd2 hX hW) (zd2 hY hW) hD)
end LowJet
end SM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
open SR.SM
open SR.WE
public abbrev zeL:=Fin 5→ RVec 4
lemma zgI {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X Y W:E→ RVec 4} {p:E} (hX:ContDiffAt ℝ ∞ X p)
    (hY:ContDiffAt ℝ ∞ Y p) (hW:ContDiffAt ℝ ∞ W p)
    (hD:NF.gramDet (X p) (Y p)≠ 0):
    ContDiffAt ℝ ∞ (fun q=>zaQ (X q) (Y q) (W q)) p:=by
  have hx:=(zlQ 4).contDiff.contDiffAt.comp p hX
  have hy:=(zlQ 4).contDiff.contDiffAt.comp p hY
  have hw:=(zlQ 4).contDiff.contDiffAt.comp p hW
  have hd:gramDet (complexify (X p)) (complexify (Y p))≠ 0:=by
    rw [zrA]; exact Complex.ofReal_ne_zero.mpr hD
  have hh:=LowJet.zv3 hx hy hw hd
  apply contDiffAt_pi.mpr
  intro i
  have hi:=Complex.reCLM.contDiff.contDiffAt.comp p (contDiffAt_pi.mp hh i)
  convert hi using 1
  funext q
  exact congrArg Complex.re (congrFun (ztB (X q) (Y q) (W q)) i)
end RM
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
lemma zz0 {X:Type*} [TopologicalSpace X] {n:ℕ}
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
open SR.SM SR.NF
lemma zuc (X Y:RVec 4) (a b c d:ℝ):
    NF.gramDet (a • X + b • Y) (c • X + d • Y)=
      (a*d-b*c)^2 * NF.gramDet X Y:=by
  simp only [NF.gramDet,add_dotProduct,dotProduct_add,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,dotProduct_comm Y X]
  ring
lemma zmh (X Y:RVec 4):
    IsLinearMap ℝ (zaQ X Y):=by
  constructor
  · intro W Z
    ext i
    simp [zaQ,dotProduct_add,Pi.add_apply]
    ring
  · intro s W
    ext i
    simp [zaQ,dotProduct_smul,Pi.smul_apply]
    ring
lemma zxv (X Y W:RVec 4) (hX:X ⬝ᵥ W=0) (hY:Y ⬝ᵥ W=0):
    zaQ X Y W=W:=by simp [zaQ,hX,hY]
lemma zBh (X Y:RVec 4) (hD:NF.gramDet X Y≠ 0):
    zaQ X Y X=0:=by
  have hxy:Y ⬝ᵥ X=X ⬝ᵥ Y:=dotProduct_comm _ _
  have ha:((Y ⬝ᵥ Y) * (X ⬝ᵥ X) - (X ⬝ᵥ Y) * (Y ⬝ᵥ X)) /
      NF.gramDet X Y=1:=by
    rw [hxy]
    convert div_self hD using 1
    unfold NF.gramDet
    ring
  have hb:(X ⬝ᵥ X) * (Y ⬝ᵥ X) - (X ⬝ᵥ Y) * (X ⬝ᵥ X)=0:=by rw [hxy]; ring
  simp [zaQ,ha,hb]
lemma zBi (X Y:RVec 4) (hD:NF.gramDet X Y≠ 0):
    zaQ X Y Y=0:=by
  have ha:(Y ⬝ᵥ Y) * (X ⬝ᵥ Y) - (X ⬝ᵥ Y) * (Y ⬝ᵥ Y)=0:=by ring
  have hb:((X ⬝ᵥ X) * (Y ⬝ᵥ Y) - (X ⬝ᵥ Y) * (X ⬝ᵥ Y)) /
      NF.gramDet X Y=1:=by
    convert div_self hD using 1
    unfold NF.gramDet
    ring
  simp [zaQ,ha,hb]
lemma Zd3 (X Y W:RVec 4) (a b c d:ℝ)
    (hD:NF.gramDet X Y≠ 0) (hdet:a*d-b*c≠ 0):
    zaQ (a • X + b • Y) (c • X + d • Y) W=zaQ X Y W:=by
  let Z:=zaQ (a • X + b • Y) (c • X + d • Y) W
  have hD':NF.gramDet (a • X + b • Y) (c • X + d • Y)≠ 0:=by
    rw [zuc]
    exact mul_ne_zero (pow_ne_zero 2 hdet) hD
  obtain ⟨hAZ,hBZ⟩:=zgb (a • X + b • Y) (c • X + d • Y) W hD'
  change (a • X + b • Y) ⬝ᵥ Z=0 at hAZ
  change (c • X + d • Y) ⬝ᵥ Z=0 at hBZ
  simp only [add_dotProduct,smul_dotProduct,smul_eq_mul] at hAZ hBZ
  have hXZ:X ⬝ᵥ Z=0:=by
    apply (mul_eq_zero.mp (show (a*d-b*c) * (X ⬝ᵥ Z)=0 by
      linear_combination d * hAZ - b * hBZ)).resolve_left hdet
  have hYZ:Y ⬝ᵥ Z=0:=by
    apply (mul_eq_zero.mp (show (a*d-b*c) * (Y ⬝ᵥ Z)=0 by
      linear_combination a * hBZ - c * hAZ)).resolve_left hdet
  have hlin:=zmh X Y
  have hA:zaQ X Y (a • X + b • Y)=0:=by
    rw [hlin.map_add,hlin.map_smul,hlin.map_smul,zBh _ _ hD,
      zBi _ _ hD,smul_zero,smul_zero,add_zero]
  have hB:zaQ X Y (c • X + d • Y)=0:=by
    rw [hlin.map_add,hlin.map_smul,hlin.map_smul,zBh _ _ hD,
      zBi _ _ hD,smul_zero,smul_zero,add_zero]
  have he:zaQ X Y Z=zaQ X Y W:=by
    dsimp [Z]
    conv_lhs=>arg 3; unfold zaQ
    rw [hlin.map_sub,hlin.map_sub,hlin.map_smul,hlin.map_smul,hA,hB]
    simp
  exact (zxv X Y Z hXZ hYZ).symm.trans he
end RM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
open SR.SM SR.zai Set
lemma zu0 {n:ℕ} {F:RField n} {p:Base}
    (hF:DifferentiableAt ℝ (fderiv ℝ F) p) (v w:Base):
    zaa v (zaa w F) p=fderiv ℝ (fderiv ℝ F) p v w:=by
  have h:=(hF.hasFDerivAt.clm_apply (hasFDerivAt_const w p)).fderiv
  change (fderiv ℝ (fun q=>(fderiv ℝ F q) w) p) v=_
  rw [h]
  simp
lemma zqK {n:ℕ} {F:RField n} (hF:ContDiff ℝ ∞ F)
    (p v w:Base):zaa v (zaa w F) p=zaa w (zaa v F) p:=by
  have hd:DifferentiableAt ℝ (fderiv ℝ F) p:=
    ((hF.fderiv_right (m:= ∞) (by simp)).differentiable (by simp)).differentiableAt
  rw [zu0 hd,zu0 hd]
  exact second_derivative_symmetric
    (fun q=>(hF.differentiable (by simp) q).hasFDerivAt) hd.hasFDerivAt v w
lemma zh1 {n:ℕ} (F:RField n) (v p:Base):
    zaa v F p=v.1 • zaa dx F p + v.2 • zaa dy F p:=by
  conv_lhs=>arg 1; rw [zpI v]
  simp [zaa]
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
namespace SR
namespace RM
open SR.SM SR.zai Set
lemma zON {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (v w p:Base):zaa v (zaa w F) p=
      (v.1*w.1) • zaa dx (zaa dx F) p +
      (v.1*w.2+v.2*w.1) • zaa dx (zaa dy F) p +
      (v.2*w.2) • zaa dy (zaa dy F) p:=by
  have hd:DifferentiableAt ℝ (fderiv ℝ F) p:=
    ((hF.fderiv_right (m:= ∞) (by simp)).differentiable (by simp)).differentiableAt
  have hsym:=zqK hF p dy dx
  simp only [zu0 hd] at hsym ⊢
  conv_lhs=>arg 2; rw [zpI w]
  conv_lhs=>arg 1; arg 2; rw [zpI v]
  simp only [map_add,map_smul,add_apply,smul_apply,
    hsym]
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring
lemma zoi {F:RField 4} (hF:ContDiff ℝ ∞ F) (v w p:Base):
    zaf F v w p=
      (v.1*w.1) • zak F p 0 +
      (v.1*w.2+v.2*w.1) • zak F p 1 +
      (v.2*w.2) • zak F p 2:=by
  unfold zaf
  rw [zON hF]
  have hlin:=zmh (zaa dx F p) (zaa dy F p)
  rw [hlin.map_add,hlin.map_add,hlin.map_smul,hlin.map_smul,hlin.map_smul]
  simp [zak,zaf]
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
open SR.SM
lemma zfX (A:Base→L[ℝ] RVec 4) (hA:Function.Injective A):
    NF.gramDet (A dx) (A dy)≠ 0:=by
  let X:=A dx
  let Y:=A dy
  have hX:X≠ 0:=by
    intro hx
    have he:dx=0:=hA (by simpa [X] using hx)
    exact one_ne_zero (congrArg Prod.fst he)
  have hXX:X ⬝ᵥ X≠ 0:=(dotProduct_self_eq_zero).not.mpr hX
  intro hD
  let v:Base:= -(X ⬝ᵥ Y) • dx + (X ⬝ᵥ X) • dy
  have hv:A v= -(X ⬝ᵥ Y) • X + (X ⬝ᵥ X) • Y:=by simp [v,X,Y]
  have hsq:A v ⬝ᵥ A v=(X ⬝ᵥ X) * NF.gramDet X Y:=by
    rw [hv]
    simp only [NF.gramDet,add_dotProduct,dotProduct_add,smul_dotProduct,
      dotProduct_smul,smul_eq_mul,dotProduct_comm Y X]
    ring
  have hz:A v=0:=dotProduct_self_eq_zero.mp (by rw [hsq]; change _ * NF.gramDet (A dx) (A dy)=0; rw [hD,mul_zero])
  have hv0:v=0:=hA (by simpa using hz)
  have hy0:=congrArg Prod.snd hv0
  exact hXX (by simpa [v,dx,dy] using hy0)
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
lemma zv4 {F:RField 4} (hF:ContDiff ℝ ∞ F) (p:Base)
    (hD:NF.gramDet (zaa dx F p) (zaa dy F p)≠ 0):
    ContDiffAt ℝ ∞ (zak F) p:=by
  have hx:=(zbK hF dx).contDiffAt (x:=p)
  have hy:=(zbK hF dy).contDiffAt (x:=p)
  have hb (v w:Base):ContDiffAt ℝ ∞ (fun q=>zaf F v w q) p:=
    zgI hx hy
      (zbK (zbK hF w) v).contDiffAt hD
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact hb dx dx
  · exact hb dx dy
  · exact hb dy dy
lemma zy7 {F:RField 4} (hF:ContDiff ℝ ∞ F):
    Continuous (fun p=>NF.gramDet (zaa dx F p) (zaa dy F p)):=by
  have hx:=(zbK hF dx).continuous
  have hy:=(zbK hF dy).continuous
  unfold NF.gramDet dotProduct
  fun_prop
lemma zua {X:Type*} [TopologicalSpace X] {n:ℕ}
    {B:X→ Fin 3→ RVec n} {ξ:X→ Base} {p:X}
    (hB:ContinuousAt B p) (hξ:ContinuousAt ξ p) (hg:Good (B p) (ξ p)):
    ∀ᶠ q in 𝓝 p,Good (B q) (ξ q):=by
  have ho:IsOpen {z:(Fin 3→ RVec n) × Base | Good z.1 z.2}:=
    zz0 continuous_fst continuous_snd
  exact (hB.prodMk hξ).preimage_mem_nhds (ho.mem_nhds hg)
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
namespace zai
open Set Function Filter
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {M:Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma znl {F:M→ V} {U:Set M} (hU:IsOpen U)
    (hF:ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ F U) {p:M} (hp:p∈ U):
    ∃ G:M→ V,ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ G∧
      HasCompactSupport G∧tsupport G ⊆ U∧G=ᶠ[𝓝 p] F:=by
  obtain ⟨b,_,hb⟩:=(SmoothBumpFunction.nhds_basis_tsupport (I:=𝓘(ℝ,E)) p).mem_iff.mp
    (hU.mem_nhds hp)
  let G:M→ V:=fun q=>b q • F q
  have hs:tsupport G ⊆ tsupport b:=tsupport_smul_subset_left _ _
  refine ⟨G,?_,?_,hs.trans hb,?_⟩
  · apply contMDiff_of_tsupport
    intro q hq
    exact b.contMDiffAt.smul ((hF q (hb (hs hq))).contMDiffAt
      (hU.mem_nhds (hb (hs hq))))
  · exact b.hasCompactSupport.of_isClosed_subset (isClosed_tsupport G) hs
  · filter_upwards [b.eventuallyEq_one] with q hq
    simp only [G,hq,Pi.one_apply,one_smul]
end zai
end SR
namespace SR
namespace RM
open SR.SM SR.zai Set Filter
lemma zfI {n:ℕ} {F G:RField n} {p:Base}
    (h:F=ᶠ[𝓝 p] G) (v:Base):zaa v F=ᶠ[𝓝 p] zaa v G:=by
  filter_upwards [h.fderiv (𝕜:=ℝ)] with q hq
  exact congrArg (fun A:Base→L[ℝ] RVec n=>A v) hq
lemma zjC {F G:RField 4} {p:Base}
    (h:F=ᶠ[𝓝 p] G) (v w:Base):
    (fun q=>zaf F v w q)=ᶠ[𝓝 p] (fun q=>zaf G v w q):=by
  filter_upwards [zfI h dx,zfI h dy,
    zfI (zfI h w) v] with q hx hy hxy
  simp only [zaf,hx,hy,hxy]
lemma zg8 {F G:RField 4} {p:Base}
    (h:F=ᶠ[𝓝 p] G):zak F=ᶠ[𝓝 p] zak G:=by
  filter_upwards [zjC h dx dx,zjC h dx dy,
    zjC h dy dy] with q hxx hxy hyy
  ext i
  fin_cases i <;> simp [zak,hxx,hxy,hyy]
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
open SM RM zai Set Bundle Manifold
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [CompactSpace M]
public def ziE (p:M):M→ Base:=za9 ∘ chartAt Plane p
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
open SM zai
lemma zwa {n:ℕ} {F:RField n} {φ:Base→ Base}
    (hF:ContDiff ℝ ∞ F) (hφ:ContDiff ℝ ∞ φ) (w p:Base):
    zaa w (F ∘ φ) p=fderiv ℝ F (φ p) (zaa w φ p):=by
  simp only [zaa,fderiv_comp p (hF.differentiable (by simp) _) (hφ.differentiable (by simp) _),
    ContinuousLinearMap.comp_apply]
lemma Zft {n:ℕ} {F:RField n} {φ:Base→ Base}
    (hF:ContDiff ℝ ∞ F) (hφ:ContDiff ℝ ∞ φ) (v w p:Base):
    zaa v (zaa w (F ∘ φ)) p=
      zaa (fderiv ℝ φ p v) (zaa (fderiv ℝ φ p w) F) (φ p) +
      fderiv ℝ F (φ p) (zaa v (zaa w φ) p):=by
  have hDF:ContDiff ℝ ∞ (fderiv ℝ F):=hF.fderiv_right (m:= ∞) (by simp)
  have hD1:=((hDF.differentiable (by simp)) (φ p)).hasFDerivAt.comp p
    ((hφ.differentiable (by simp)) p).hasFDerivAt
  have hD2:=((zeg (p:=p) hφ.contDiffAt w).differentiableAt (by simp)).hasFDerivAt
  have hp:=hD1.clm_apply hD2
  have he:(fun q=>(fderiv ℝ F ∘ φ) q (zaa w φ q))=zaa w (F ∘ φ):=by
    funext q
    exact (zwa hF hφ w q).symm
  rw [he] at hp
  have heval:=congrArg (fun L=>L v) hp.fderiv
  rw [zu0 ((hDF.differentiable (by simp)) (φ p))]
  simpa only [zaa,add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,Function.comp_apply,add_comm] using heval
lemma ZNC {F:RField 4} (p v:Base)
    (hD:NF.gramDet (zaa dx F p) (zaa dy F p)≠ 0):
    zaQ (zaa dx F p) (zaa dy F p) (fderiv ℝ F p v)=0:=by
  change zaQ (zaa dx F p) (zaa dy F p) (zaa v F p)=0
  conv_lhs=>arg 3; rw [zh1 F v p]
  have hl:=zmh (zaa dx F p) (zaa dy F p)
  rw [hl.map_add,hl.map_smul,hl.map_smul,zBh _ _ hD,
    zBi _ _ hD,smul_zero,smul_zero,add_zero]
lemma zsO {F:RField 4} {φ:Base→ Base}
    (hF:ContDiff ℝ ∞ F) (hφ:ContDiff ℝ ∞ φ) (v w p:Base)
    (hD:NF.gramDet (zaa dx F (φ p)) (zaa dy F (φ p))≠ 0)
    (hdet:(fderiv ℝ φ p dx).1*(fderiv ℝ φ p dy).2-
      (fderiv ℝ φ p dx).2*(fderiv ℝ φ p dy).1≠ 0):
    zaf (F ∘ φ) v w p=
      zaf F (fderiv ℝ φ p v) (fderiv ℝ φ p w) (φ p):=by
  unfold zaf
  rw [zwa hF hφ,zwa hF hφ,
    Zft hF hφ]
  change zaQ (zaa (fderiv ℝ φ p dx) F (φ p))
    (zaa (fderiv ℝ φ p dy) F (φ p)) _=_
  rw [zh1 F (fderiv ℝ φ p dx),zh1 F (fderiv ℝ φ p dy),
    Zd3 _ _ _ _ _ _ _ hD hdet]
  rw [(zmh _ _).map_add,ZNC _ _ hD,add_zero]
end RM
end SR
namespace SR
namespace RM
open SM zai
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
lemma zzd (p q:M):ccV p q=ziE p q:=rfl
variable [IsManifold pM ∞ M]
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
open SR.SM SR.WE
open SR.zae
lemma ZNx {n:ℕ} {F:RField n} {χ:Base→ Base} {p:Base}
    (hF:DifferentiableAt ℝ F (χ p)) (hχ:DifferentiableAt ℝ χ p):
    za7 (F ∘ χ) p=zcS χ p (za7 F (χ p)):=by
  ext i
  rw [zmg]
  change zaq (F ∘ χ) (zbV i) (zbW i) p=
    evaluate (za7 F (χ p))
      (fderiv ℝ χ p (zbV i)) (fderiv ℝ χ p (zbW i))
  rw [zKO]
  simp only [zaq,zaa,fderiv_comp p hF hχ,ContinuousLinearMap.comp_apply]
end RM
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
open WE
public def zgM (G:Base→ Space) (v:Fin 2) (p:Base):LowJet
  | Sum.inl i=>cvV v i
  | Sum.inr (w,a)=>jet G (v::lowWord w) a p
lemma zL9 (G:Base→ Space) (v:Fin 2) (i:zlI) (p:Base):
    fderiv ℝ (fun q=>lowJet G q i) p (cvV v)=zgM G v p i:=by
  cases i with
  | inl i=>
    change fderiv ℝ (ContinuousLinearMap.proj i:Base→L[ℝ] ℝ) p (cvV v)=_
    rw [(ContinuousLinearMap.proj i:Base→L[ℝ] ℝ).fderiv]
    rfl
  | inr i=>rfl
end JP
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
lemma zP9 {X:Type*} [TopologicalSpace X] {n:ℕ}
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
lemma zWs {ι:Type*} [Fintype ι]
    {X:ι→ Type*} [∀ i,TopologicalSpace (X i)] [∀ i,CompactSpace (X i)]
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
lemma Zd9 {F:RField 4} {φ:Base→ Base}
    {U V:Set Base} (hU:IsOpen U) (hV:IsOpen V)
    (hF:ContDiffOn ℝ ∞ F V) (hφ:ContDiffOn ℝ ∞ φ U)
    {p:Base} (hp:p∈ U) (hφp:φ p∈ V) (v w:Base)
    (hD:NF.gramDet (zaa dx F (φ p)) (zaa dy F (φ p))≠ 0)
    (hdet:(fderiv ℝ φ p dx).1*(fderiv ℝ φ p dy).2-
      (fderiv ℝ φ p dx).2*(fderiv ℝ φ p dy).1≠ 0):
    zaf (F ∘ φ) v w p=
      zaf F (fderiv ℝ φ p v) (fderiv ℝ φ p w) (φ p):=by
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
  have hdetΦ:(fderiv ℝ Φ p dx).1*(fderiv ℝ Φ p dy).2-
      (fderiv ℝ Φ p dx).2*(fderiv ℝ Φ p dy).1≠ 0:=by rwa [eD]
  have h:=zsO hG.contDiff hΦ.contDiff v w p hDG hdetΦ
  rw [(zjC hecomp v w).eq_of_nhds,eD,ep] at h
  rw [(zjC heG _ _).eq_of_nhds] at h
  exact h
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM zai Set Filter
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
public def zdH (p:M) (ξ:SM.Base):M→ ℝ:=za5 ξ ∘ ccV p
lemma ZIy {φ:SM.Base→ SM.Base}
    {x:SM.Base} (hφ:DifferentiableAt ℝ φ x) (ξ:SM.Base):
    zaz (za5 ξ ∘ φ) x=zc6 (fderiv ℝ φ x) ξ:=by
  have hd:=((za5 ξ).hasFDerivAt.comp x hφ.hasFDerivAt).fderiv
  unfold zaz
  rw [hd]
  rfl
lemma zQ0 (q p:M) (ξ:SM.Base)
    {x:SM.Base} (hx:x∈ (zbL q p).source):
    zaz (zdH q ξ ∘ (ccV p).symm) x=
      zc6 (fderiv ℝ (zbL q p) x) ξ:=by
  change zaz (za5 ξ ∘ zbL q p) x=_
  have hc:=((zi0 q p) x hx).contDiffAt
    ((zbL q p).open_source.mem_nhds hx)
  exact ZIy (hc.differentiableAt (by simp)) ξ
public def zcE (q p:M) (ξ:SM.Base) (a:M):SM.Base:=
  zaz (zdH q ξ ∘ (ccV p).symm) (ccV p a)
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zai
open SM
lemma ZEQ {J:ziY} (hJ:zj1 J≠ 0):
    ContDiffAt ℝ ∞ zgq J:=by
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;>
    simp only [zgq,Matrix.cons_val_zero',Matrix.cons_val_succ'] <;>
    unfold zj1 at * <;> fun_prop (disch:=exact hJ)
lemma zJc {K:Set ziY} (hK:IsCompact K)
    (hdet: ∀ J∈ K,zj1 J≠ 0):
    ∃ B:ℝ,0≤ B∧ ∀ J∈ K,∀ i,‖zgq J i‖ ≤ B:=by
  obtain ⟨B,hB⟩:=hK.exists_bound_of_continuousOn
    (fun J hJ=>(ZEQ (hdet J hJ)).continuousAt.continuousWithinAt)
  refine ⟨max 0 B,le_max_left _ _,fun J hJ i=> ?_⟩
  exact (norm_le_pi_norm _ i).trans ((hB J hJ).trans (le_max_right _ _))
private lemma zQT {a b c B x y:ℝ} (hB:0≤ B)
    (ha: |a| ≤ B) (hb: |b| ≤ B) (hc: |c| ≤ B):
    |x^2*a + (x*y+y*x)*b + y^2*c| ≤ 2*B*(x^2+y^2):=by
  have hm:x*y+y*x=2*x*y:=by ring
  rw [hm]
  have h1: |x^2*a| ≤ x^2*B:=by
    rw [abs_mul,abs_of_nonneg (sq_nonneg x)]
    exact mul_le_mul_of_nonneg_left ha (sq_nonneg x)
  have h2: |2*x*y*b| ≤ 2 * |x| * |y| * B:=by
    simp only [abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  have h3: |y^2*c| ≤ y^2*B:=by
    rw [abs_mul,abs_of_nonneg (sq_nonneg y)]
    exact mul_le_mul_of_nonneg_left hc (sq_nonneg y)
  have hxy:2 * |x| * |y| ≤ x^2+y^2:=by
    nlinarith [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]
  have hmB:=mul_le_mul_of_nonneg_right hxy hB
  have htri:=(abs_add_le (x^2*a+2*x*y*b) (y^2*c)).trans
    (add_le_add (abs_add_le (x^2*a) (2*x*y*b)) le_rfl)
  nlinarith
lemma zTD {Gamma:Fin 3→ Base} {B:ℝ}
    (hB:0≤ B) (hGamma: ∀ i,‖Gamma i‖ ≤ B) (v:Base):
    |(zjN Gamma v v).1| ≤ 2*B*(v.1^2+v.2^2)∧
      |(zjN Gamma v v).2| ≤ 2*B*(v.1^2+v.2^2):=by
  have h1 (i:Fin 3): |(Gamma i).1| ≤ B:=by
    exact (norm_fst_le (Gamma i)).trans (hGamma i)
  have h2 (i:Fin 3): |(Gamma i).2| ≤ B:=by
    exact (norm_snd_le (Gamma i)).trans (hGamma i)
  constructor
  · simpa only [zjN,Prod.fst_add,Prod.smul_fst,smul_eq_mul,pow_two] using
      (zQT (x:=v.1) (y:=v.2) hB (h1 0) (h1 1) (h1 2))
  · simpa only [zjN,Prod.snd_add,Prod.smul_snd,smul_eq_mul,pow_two] using
      (zQT (x:=v.1) (y:=v.2) hB (h2 0) (h2 1) (h2 2))
end zai
end SR
end
section
open Set Manifold Filter
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable [IsManifold pM ∞ M]
omit [IsManifold pM ∞ M] in
lemma ZEN (p:M) {r:ℝ} (hr:0 < r):
    p∈ zcf p r:=by
  refine ⟨?_,?_⟩
  · rw [zcD]
    exact mem_chart_source Plane p
  · change zcn (ccV p p) (ccV p p) < r^2
    simpa only [zcn,sub_self,zero_pow (by decide:2≠ 0),zero_add] using
      sq_pos_of_pos hr
variable [T2Space M]
omit [IsManifold pM ∞ M] [T2Space M] in
lemma Zv2 (p:M) {V:Set M}
    (hV:IsOpen V) (hpV:p∈ V):
    ∃ r:ℝ,0 < r∧
      zbU p r ⊆ (ccV p).target∧
      zdW p r ⊆ V:=by
  let e:=ccV p
  have hpS:p∈ e.source:=by rw [zcD]; exact mem_chart_source Plane p
  have hU:IsOpen (e.target ∩ e.symm ⁻¹' V):=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target hV
  have hc:e p∈ e.target ∩ e.symm ⁻¹' V:=
    ⟨e.map_source hpS,by simpa only [mem_preimage,e.left_inv hpS] using hpV⟩
  obtain ⟨eps,heps,hball⟩:=Metric.isOpen_iff.mp hU (e p) hc
  have hsmall: ∀ x∈ zbU p (eps/2),
      x∈ e.target ∩ e.symm ⁻¹' V:=by
    intro x hx
    apply hball
    rw [Metric.mem_ball,dist_eq_norm]
    have hb:=zyP hx
    rw [abs_of_pos (half_pos heps)] at hb
    exact hb.trans_lt (by linarith)
  refine ⟨eps/2,half_pos heps,fun x hx=>(hsmall x hx).1,?_⟩
  rintro x ⟨y,hy,rfl⟩
  exact (hsmall y hy).2
variable [CompactSpace M]
lemma Zwe (V:M→ Set M)
    (hV: ∀ p,IsOpen (V p)) (hpV: ∀ p,p∈ V p):
    ∃ (t:Finset M) (r:t→ ℝ),
      (∀ i:t,0 < r i)∧
      (∀ i:t,zbU (i:M) (r i) ⊆ (ccV (i:M)).target)∧
      (∀ i:t,zdW (i:M) (r i) ⊆ V i)∧
      (∀ x:M,∃ i:t,x∈ zcf (i:M) (r i))∧
      (∀ i:t,ContMDiff pM 𝓘(ℝ) ∞ (zea (i:M) (r i)))∧
      (∀ i:t,tsupport (zea (i:M) (r i)) ⊆ V i):=by
  classical
  choose r hr ht hv using fun p=>Zv2 p (hV p) (hpV p)
  have hc:(univ:Set M) ⊆ ⋃ p,zcf p (r p):=by
    intro p _
    exact mem_iUnion.mpr ⟨p,ZEN p (hr p)⟩
  obtain ⟨t,hcover⟩:=isCompact_univ.elim_finite_subcover
    (fun p=>zcf p (r p))
    (fun p=>zvU p (r p)) hc
  refine ⟨t,fun i=>r i,fun i=>hr i,fun i=>ht i,fun i=>hv i,?_,?_,?_⟩
  · intro x
    obtain ⟨i,hi,hxi⟩:=mem_iUnion₂.mp (hcover (mem_univ x))
    exact ⟨⟨i,hi⟩,hxi⟩
  · intro i
    exact (zoC (i:M) (r i) (ht i)).1
  · intro i
    exact (zoC (i:M) (r i) (ht i)).2.trans (hv i)
omit [IsManifold pM ∞ M] [T2Space M] [CompactSpace M] in
lemma ZaZ {ι:Type*} [Fintype ι]
    (f:ι→ M→ ℝ) (hf: ∀ i,ContMDiff pM 𝓘(ℝ) ∞ (f i))
    (hnon: ∀ i x,0≤ f i x) (hcover: ∀ x,∃ i,0 < f i x):
    ∃ w:ι→ M→ ℝ,
      (∀ i,ContMDiff pM 𝓘(ℝ) ∞ (w i))∧
      (∀ i x,0≤ w i x)∧(∀ i x,0 < w i x↔0 < f i x)∧
      (∀ i,tsupport (w i)=tsupport (f i))∧
      ∀ x,∑ i,(w i x)^2=1:=by
  classical
  let sigma:M→ ℝ:=fun x=> ∑ i,(f i x)^2
  have hpos (x:M):0 < sigma x:=by
    obtain ⟨i,hi⟩:=hcover x
    exact (sq_pos_of_pos hi).trans_le
      (Finset.single_le_sum (fun j _=>sq_nonneg (f j x)) (Finset.mem_univ i))
  have hsigma:ContMDiff pM 𝓘(ℝ) ∞ sigma:=
    contMDiff_finsetSum (fun i _=>(hf i).pow 2)
  have hsqrt:ContMDiff pM 𝓘(ℝ) ∞ (fun x=>Real.sqrt (sigma x)):=by
    intro x
    exact (Real.contDiffAt_sqrt (hpos x).ne').contMDiffAt.comp x (hsigma x)
  let w:ι→ M→ ℝ:=fun i x=>f i x / Real.sqrt (sigma x)
  have hwpos (i:ι) (x:M):0 < w i x↔0 < f i x:=
    div_pos_iff_of_pos_right (Real.sqrt_pos.mpr (hpos x))
  refine ⟨w,fun i=>(hf i).div₀ hsqrt (fun x=>(Real.sqrt_pos.mpr (hpos x)).ne'),
    fun i x=>div_nonneg (hnon i x) (Real.sqrt_nonneg _),hwpos,?_,?_⟩
  · intro i
    change closure (Function.support (w i))=closure (Function.support (f i))
    congr 1
    ext x
    change w i x≠ 0↔f i x≠ 0
    change f i x / Real.sqrt (sigma x)≠ 0↔f i x≠ 0
    rw [div_ne_zero_iff]
    exact and_iff_left (Real.sqrt_pos.mpr (hpos x)).ne'
  · intro x
    calc
      ∑ i,(w i x)^2=(∑ i,(f i x)^2) / (Real.sqrt (sigma x))^2:=by
        simp only [w,div_pow,Finset.sum_div]
      _=sigma x / sigma x:=by rw [Real.sq_sqrt (hpos x).le]
      _=1:=div_self (hpos x).ne'
lemma Zv3 (V:M→ Set M)
    (hV: ∀ p,IsOpen (V p)) (hpV: ∀ p,p∈ V p):
    ∃ (A:SmoothingAtlas M) (r:A.centers→ ℝ),
      (∀ i:A.centers,0 < r i)∧
      (∀ i:A.centers,zbU (i:M) (r i) ⊆ (ccV (i:M)).target)∧
      (∀ i:A.centers,zdW (i:M) (r i) ⊆ V i)∧
      (∀ i x,0≤ A.weight i x)∧
      (∀ i x,0 < A.weight i x↔x∈ zcf (i:M) (r i))∧
      (∀ i,tsupport (A.weight i) ⊆ V i)∧
      ∀ i x,x∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 x] (fun _=>1):=by
  classical
  obtain ⟨t,r,hr,hregion,hinside,hcover,hsmooth,hsupport⟩:=
    Zwe V hV hpV
  let f:t→ M→ ℝ:=fun i=>zea (i:M) (r i)
  obtain ⟨w,hw,hwnon,hwpos,hwsupport,hpart⟩:=ZaZ f hsmooth
    (fun i x=>zCX (i:M) x (r i)) (fun x=>by
      obtain ⟨i,hi⟩:=hcover x
      exact ⟨i,(zoB (i:M) x (r i)).mpr hi⟩)
  have hwchart (i:t):tsupport (w i) ⊆ (chart (i:M)).source:=by
    rw [hwsupport i]
    intro x hx
    have hxC:=(zoC (i:M) (r i) (hregion i)).2 hx
    have hxS:=zyO (i:M) (r i) (hregion i) hxC
    simpa only [zcD,chart_source] using hxS
  have hwV (i:t):tsupport (w i) ⊆ V i:=by
    rw [hwsupport i]
    exact hsupport i
  have hout: ∀ i:t,∃ chi:M→ ℝ,
      ContMDiff pM 𝓘(ℝ) ∞ chi∧
      tsupport chi ⊆ (chart (i:M)).source∧
      ∀ x∈ tsupport (w i),chi=ᶠ[𝓝 x] (fun _=>1):=by
    intro i
    have hc:IsCompact (tsupport (w i)):=(isClosed_tsupport _).isCompact
    obtain ⟨B,hB,hKB,hBc⟩:=hc.exists_isOpen_closure_subset
      ((chart (i:M)).open_source.mem_nhdsSet.mpr (hwchart i))
    obtain ⟨O,hO,hKO,hOc⟩:=hc.exists_isOpen_closure_subset (hB.mem_nhdsSet.mpr hKB)
    obtain ⟨chi,hchi,_,hchis,hchione⟩:=
      exists_contMDiff_support_eq_eq_one_iff (I:=pM) (n:=(⊤ :ℕ∞))
        hB isClosed_closure hOc
    refine ⟨chi,hchi,?_,?_⟩
    · change closure (Function.support chi) ⊆ _
      rw [hchis]
      exact hBc
    · intro x hx
      filter_upwards [hO.mem_nhds (hKO hx)] with y hy
      exact (hchione y).mp (subset_closure hy)
  choose chi hchi hchis hchione using hout
  let A:SmoothingAtlas M:=
    ⟨t,w,chi,hw,hwchart,hchi,hchis,fun i x hx=>(hchione i x hx).eq_of_nhds,hpart⟩
  refine ⟨A,r,hr,hregion,hinside,hwnon,?_,hwV,hchione⟩
  intro i x
  exact (hwpos i x).trans (zoB (i:M) x (r i))
end FS
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma zwS (p:M) (ψ:M→ ℝ) (f g:M→ V):
    localize p ψ (f + g)=localize p ψ f + localize p ψ g:=by
  funext x
  by_cases hx:x∈ (chart p).target <;> simp [localize,hx,smul_add]
lemma ZeL (p:M) (χ:M→ ℝ) (a:ℝ) (f:Base→ V):
    restore p χ (a • f)=a • restore p χ f:=by
  funext x
  by_cases hx:x∈ (chart p).source <;> simp [restore,hx,smul_smul,mul_comm]
end FS
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold WE
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
variable [CompactSpace M]
lemma zxB (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (h:A.centers→ Base→ V) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ (∀ i,ContDiff ℝ ∞ (h i))→
      (∀ i,WE.WB Set.univ s m C (h i))→
      A.WB s m (D * C) (∑ i:A.centers,restore (i:M) (A.outer i) (h i)):=by
  classical
  choose D hD hbound using fun i j:A.centers=>A.Zbv (V:=V) i j m
  refine ⟨∑ i:A.centers,∑ j:A.centers,D i j,
    Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>hD i j)),?_⟩
  intro h s C hs hs1 hC hh hb i
  have hf (j:A.centers):ContDiff ℝ ∞
      (localize (i:M) (A.weight i) (restore (j:M) (A.outer j) (h j))):=
    zdf (i:M) (A.weight_smooth i) (A.weight_support i)
      (ze2 (j:M) (A.outer_smooth j) (A.outer_support j) (hh j))
  have hsum:=WE.WB.finset_sum uniqueDiffOn_univ hs.le
    (Finset.univ:Finset A.centers) (fun j=>D i j * C)
    (fun j=>localize (i:M) (A.weight i) (restore (j:M) (A.outer j) (h j)))
    (fun j _=>(hf j).contDiffOn)
    (fun j _=>hbound i j (h j) s C hs hs1 hC (hh j) (hb j))
  rw [zul]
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
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold Bundle WE
open JP (Base)
variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
variable {E:M→ Type*} [∀ x,TopologicalSpace (E x)]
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
open Set Manifold Bundle zae WE RM
open JP (Base pI zeF)
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology
universe u
namespace SR
namespace zfg
variable {P E:Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
public def zkO (F:P × ℝ→ E) (z:P × ℝ):P→L[ℝ] E:=
  (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ P ℝ)
omit [FiniteDimensional ℝ P] [CompleteSpace E] in
lemma zy6 {F:P × ℝ→ E} (hF:ContDiff ℝ ∞ F):
    ContDiff ℝ ∞ (zkO F):=
  (hF.fderiv_right (m:= ∞) (by simp)).clm_comp contDiff_const
omit [FiniteDimensional ℝ P] [CompleteSpace E] in
lemma zM1 {F:P × ℝ→ E} (hF:ContDiff ℝ ∞ F) (p:P) (t:ℝ):
    HasFDerivAt (fun q=>F (q,t)) (zkO F (p,t)) p:=by
  have hi:HasFDerivAt (fun q:P=>(q,t)) (ContinuousLinearMap.inl ℝ P ℝ) p:=by
    simpa only [ContinuousLinearMap.inl_apply,Prod.mk_add_mk,add_zero,zero_add] using
      ((ContinuousLinearMap.inl ℝ P ℝ).hasFDerivAt (x:=p)).add_const (0,t)
  exact (hF.differentiable (by simp) (p,t)).hasFDerivAt.comp p hi
omit [CompleteSpace E] in
lemma zzQ {F:P × ℝ→ E} (hF:ContDiff ℝ ∞ F)
    (a b:ℝ) (p₀:P):
    HasFDerivAt (fun p=> ∫ t in a..b,F (p,t))
      (∫ t in a..b,zkO F (p₀,t)) p₀:=by
  have hDs:=zy6 hF
  have hK:IsCompact (closedBall p₀ 1 ×ˢ uIcc a b):=
    (isCompact_closedBall p₀ 1).prod isCompact_uIcc
  obtain ⟨C,hC⟩:=hK.exists_bound_of_continuousOn hDs.continuous.continuousOn
  have hcF (p:P):Continuous (fun t=>F (p,t)):=
    hF.continuous.comp (continuous_const.prodMk continuous_id)
  have hcD (p:P):Continuous (fun t=>zkO F (p,t)):=
    hDs.continuous.comp (continuous_const.prodMk continuous_id)
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (s:=ball p₀ 1) (bound:=fun _=>C) (ball_mem_nhds p₀ zero_lt_one)
  · exact Eventually.of_forall (fun p=>(hcF p).aestronglyMeasurable)
  · exact (hcF p₀).intervalIntegrable a b
  · exact (hcD p₀).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    intro p hp
    exact hC (p,t) ⟨ball_subset_closedBall hp,uIoc_subset_uIcc ht⟩
  · exact intervalIntegrable_const
  · exact Eventually.of_forall (fun t p _=>zM1 hF p t)
lemma Zq7 (a b:ℝ) (n:ℕ):
    ∀ (E:Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (F:P × ℝ→ E),ContDiff ℝ ∞ F→
      ContDiff ℝ n (fun p=> ∫ t in a..b,F (p,t)):=by
  induction n with
  | zero=>
    intro E _ _ _ F hF
    apply contDiff_zero.mpr
    exact (show Differentiable ℝ (fun p=> ∫ t in a..b,F (p,t)) from
      fun p=>(zzQ hF a b p).differentiableAt).continuous
  | succ n ih=>
    intro E _ _ _ F hF
    apply contDiff_succ_iff_hasFDerivAt.mpr
    exact ⟨fun p=> ∫ t in a..b,zkO F (p,t),
      ih (P→L[ℝ] E) (zkO F) (zy6 hF),
      fun p=>zzQ hF a b p⟩
lemma zoL {F:P × ℝ→ E} (hF:ContDiff ℝ ∞ F) (a b:ℝ):
    ContDiff ℝ ∞ (fun p=> ∫ t in a..b,F (p,t)):=by
  apply contDiff_infty.mpr
  intro n
  exact Zq7 a b n E F hF
end zfg
end SR
end
section
open MeasureTheory
open scoped ContDiff
namespace SR
namespace zbT
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
public def zit (f:ℝ→ E) (x:ℝ):E:= ∫ t in 0..x,f t
public def primitive (f:ℝ→ E) (x:ℝ):E:=
  zit f x - ∫ t in 0..1,zit f t
omit [CompleteSpace E] in
lemma ZNe {f:ℝ→ E} (hf:Continuous f)
    (hperiod:Function.Periodic f 1) (hmean:(∫ t in 0..1,f t)=0):
    Function.Periodic (zit f) 1:=by
  intro x
  unfold zit
  rw [hperiod.intervalIntegral_add_eq_add 0 x (fun a b=>hf.intervalIntegrable a b)]
  simp only [zero_add,hmean,add_zero]
omit [CompleteSpace E] in
lemma zFX {f:ℝ→ E} (hf:Continuous f)
    (hperiod:Function.Periodic f 1) (hmean:(∫ t in 0..1,f t)=0):
    Function.Periodic (primitive f) 1:=by
  intro x
  simp only [primitive,ZNe hf hperiod hmean x]
omit [CompleteSpace E] in
lemma zfJ (f:UnitAddCircle→ E):
    (∫ t in 0..1,f (t:UnitAddCircle))= ∫ t,f t ∂AddCircle.haarAddCircle:=by
  calc
    _= ∫ t:UnitAddCircle,f t:=by
      simpa only [zero_add] using UnitAddCircle.intervalIntegral_preimage 0 f
    _=_:=by simpa only [inv_one,one_smul] using
      (AddCircle.integral_haarAddCircle (f:=f)).symm
end zbT
end SR
end
section
open MeasureTheory
open scoped ContDiff
universe u
namespace SR
namespace zbT
variable {P E:Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
lemma zT0 {F:P × ℝ→ E} (hF:ContDiff ℝ ∞ F):
    ContDiff ℝ ∞ (fun z:P × ℝ=>zit (fun t=>F (z.1,t)) z.2):=by
  let A:(P × ℝ) × ℝ→ E:=fun z=>F (z.1.1,z.1.2 * z.2)
  have hA:ContDiff ℝ ∞ A:=hF.comp
    (contDiff_fst.fst.prodMk (contDiff_fst.snd.mul contDiff_snd))
  have hi:=zfg.zoL hA 0 1
  have hs:=contDiff_snd.smul hi
  convert hs using 1
  funext z
  change (∫ t in 0..z.2,F (z.1,t))=
    z.2 • (∫ t in 0..1,F (z.1,z.2 * t))
  simpa only [A,zit,mul_zero,mul_one,Pi.smul_apply] using
    (intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=1)
      (fun t=>F (z.1,t)) z.2).symm
lemma zDl {F:P × ℝ→ E} (hF:ContDiff ℝ ∞ F):
    ContDiff ℝ ∞ (fun z:P × ℝ=>primitive (fun t=>F (z.1,t)) z.2):=by
  have hraw:=zT0 hF
  have hmean:=zfg.zoL hraw 0 1
  exact hraw.sub (hmean.comp contDiff_fst)
end zbT
end SR
end
section
open MeasureTheory
open scoped ContDiff
namespace SR
namespace zaR
public abbrev Period:=UnitAddCircle
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
public def average (f:Period→ E):E:= ∫ t,f t ∂AddCircle.haarAddCircle
omit [InnerProductSpace ℝ E] [CompleteSpace E] in
lemma zn3 {f:Period→ E} (hf:Continuous f):
    Integrable f AddCircle.haarAddCircle:=by
  simpa only [IntegrableOn,Measure.restrict_univ] using
    hf.continuousOn.integrableOn_compact isCompact_univ
omit [CompleteSpace E] in
lemma zlM {f g:Period→ E} (hf:Continuous f) (hg:Continuous g):
    average (fun t=>f t + g t)=average f + average g:=
  integral_add (zn3 hf) (zn3 hg)
@[simp] lemma average_const (v:E):average (fun _:Period=>v)=v:=by
  simp [average]
omit [CompleteSpace E] in
lemma zpH (c:ℝ) (f:Period→ E):
    average (fun t=>c • f t)=c • average f:=integral_smul c f
public def covariance (V:Period→ E) (v m:E):E:=
  average (fun t=>inner ℝ (V t - v) m • (V t - v))
public def ZsD (V:Period→ E) (hV:Continuous V) (v:E):E→ₗ[ℝ] E where
  toFun:=covariance V v
  map_add' m n:=by
    change average (fun t=>inner ℝ (V t - v) (m + n) • (V t - v))=_
    simp_rw [inner_add_right,add_smul]
    exact zlM
      (((hV.sub continuous_const).inner continuous_const).smul (hV.sub continuous_const))
      (((hV.sub continuous_const).inner continuous_const).smul (hV.sub continuous_const))
  map_smul' c m:=by
    change average (fun t=>inner ℝ (V t - v) (c • m) • (V t - v))=_
    simp_rw [inner_smul_right,mul_smul]
    exact zpH c _
public def ziP (V:Period→ E) (hV:Continuous V) (v:E) (q:ℝ):E→ₗ[ℝ] E:=
  LinearMap.id - q⁻¹ • ZsD V hV v
omit [CompleteSpace E] in
@[simp] lemma ZEC (V:Period→ E) (hV:Continuous V)
    (v:E) (q:ℝ) (m:E):
    ziP V hV v q m=m - q⁻¹ • covariance V v m:=rfl
end zaR
end SR
end
section
open MeasureTheory
open scoped ContDiff
universe u
namespace SR
namespace zha
open zaR zbT
variable {A E:Type u} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
public def bundle (f:ℝ→ E) (hp:Function.Periodic f 1) (hc:Continuous f):C(Period,E):=
  ⟨hp.lift,continuous_coinduced_dom.mpr hc⟩
omit [NormedSpace ℝ E] in
@[simp] lemma Zl5 (f:ℝ→ E) (hp:Function.Periodic f 1) (hc:Continuous f)
    (t:ℝ):bundle f hp hc (t:Period)=f t:=rfl
public def zCL (F:A × ℝ→ E) (hF:ContDiff ℝ ∞ F)
    (hp: ∀ p,Function.Periodic (fun t=>F (p,t)) 1):A→ C(Period,E):=
  fun p=>bundle (fun t=>F (p,t)) (hp p)
    (hF.continuous.comp (continuous_const.prodMk continuous_id))
@[simp] lemma Xcn (F:A × ℝ→ E) (hF:ContDiff ℝ ∞ F)
    (hp: ∀ p,Function.Periodic (fun t=>F (p,t)) 1) (p:A) (t:ℝ):
    zCL F hF hp p (t:Period)=F (p,t):=rfl
omit [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedSpace ℝ E] in
lemma zsC (F:A→ C(Period,E)) (p:A):
    Function.Periodic (fun t:ℝ=>F p (t:Period)) 1:=by
  intro t
  change F p ((t + 1:ℝ):Period)=_
  rw [AddCircle.coe_add_period]
variable [CompleteSpace E]
variable [FiniteDimensional ℝ A]
public def zpe (F:A→ C(Period,E))
    (hF:ContDiff ℝ ∞ (fun z:A × ℝ=>F z.1 (z.2:Period)))
    (hm: ∀ p,(∫ t,F p t ∂AddCircle.haarAddCircle)=0):A→ C(Period,E):=
  zCL (fun z:A × ℝ=>primitive (fun t:ℝ=>F z.1 (t:Period)) z.2)
    (zDl hF) (fun p=>zFX
      ((F p).continuous.comp (AddCircle.continuous_mk' 1)) (zsC F p)
      ((zfJ (F p)).trans (hm p)))
@[simp] lemma ZLt (F:A→ C(Period,E))
    (hF:ContDiff ℝ ∞ (fun z:A × ℝ=>F z.1 (z.2:Period)))
    (hm: ∀ p,(∫ t,F p t ∂AddCircle.haarAddCircle)=0) (p:A) (t:ℝ):
    zpe F hF hm p (t:Period)=primitive (fun s:ℝ=>F p (s:Period)) t:=rfl
end zha
end SR
end
section
open MeasureTheory
open scoped ContDiff Topology
namespace SR
namespace zeT
open zaR zha
variable {P E:Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
omit [InnerProductSpace ℝ E] in
lemma zjb [NormedSpace ℝ E] {F:P × ℝ→ E} {S:Set P} (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ F (S ×ˢ Set.univ)) {p:P} (hp:p∈ S):
    ContDiff ℝ ∞ (fun t=>F (p,t)):=by
  rw [contDiff_iff_contDiffAt]
  intro t
  exact (hF.contDiffAt ((hS.prod isOpen_univ).mem_nhds ⟨hp,Set.mem_univ t⟩)).comp t
    (contDiff_const.prodMk contDiff_id).contDiffAt
public def zpJ (F:P × ℝ→ E) (S:Set P) (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ F (S ×ˢ Set.univ))
    (hper: ∀ p∈ S,Function.Periodic (fun t=>F (p,t)) 1):P→ C(Period,E):=by
  classical
  exact fun p=>if hp:p∈ S then
    bundle (fun t=>F (p,t)) (hper p hp) (zjb hS hF hp).continuous else 0
lemma ztu (F:P × ℝ→ E) (S:Set P) (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ F (S ×ˢ Set.univ))
    (hper: ∀ p∈ S,Function.Periodic (fun t=>F (p,t)) 1)
    {p:P} (hp:p∈ S) (t:ℝ):zpJ F S hS hF hper p (t:Period)=F (p,t):=by
  simp only [zpJ,dif_pos hp,Zl5]
lemma zyE (F:P × ℝ→ E) (S:Set P) (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ F (S ×ˢ Set.univ))
    (hper: ∀ p∈ S,Function.Periodic (fun t=>F (p,t)) 1):
    ContDiffOn ℝ ∞ (fun z:P × ℝ=>zpJ F S hS hF hper z.1 (z.2:Period))
      (S ×ˢ Set.univ):=by
  apply hF.congr
  intro z hz
  exact ztu F S hS hF hper hz.1 z.2
end zeT
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM zai Set Filter
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma zM9 {f g:SM.Base→ ℝ} {x:SM.Base}
    (hf:DifferentiableAt ℝ f x) (hg:DifferentiableAt ℝ g x):
    zaz (f+g) x=zaz f x + zaz g x:=by
  unfold zaz
  rw [fderiv_add hf hg]
  rfl
lemma zNb {f g:SM.Base→ ℝ} {x:SM.Base}
    (hf:DifferentiableAt ℝ f x) (hg:DifferentiableAt ℝ g x):
    zaz (f-g) x=zaz f x - zaz g x:=by
  unfold zaz
  rw [fderiv_sub hf hg]
  rfl
lemma zqB {f:SM.Base→ ℝ} {x:SM.Base}
    (hf:DifferentiableAt ℝ f x) (c:ℝ):
    zaz (c • f) x=c • zaz f x:=by
  unfold zaz
  rw [fderiv_const_smul hf]
  rfl
lemma zvF (q p:M) (ξ:SM.Base)
    {a:M} (hap:a∈ (ccV p).source) (haq:a∈ (ccV q).source):
    DifferentiableAt ℝ (zdH q ξ ∘ (ccV p).symm) (ccV p a):=by
  have hx:=znM q p hap haq
  have ht:=((zi0 q p) _ hx).contDiffAt
    ((zbL q p).open_source.mem_nhds hx)
  exact (za5 ξ).differentiableAt.comp _ (ht.differentiableAt (by simp))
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
lemma za3 (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F):ContDiff ℝ ∞ (A.zaj i F):=
  sC.contDiff.comp (A.zcx i hF)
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
open Set Manifold Filter
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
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
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace zai
open SM
lemma zM7 (P:zaT):
    ziq P P.ξ=ContinuousLinearMap.id ℝ zae.Tensor:=by
  apply ContinuousLinearMap.ext
  intro H
  exact (ZbP P P.ξ H).trans (P.decomposition H)
lemma ZbO (P:zaT) (i:Fin 3):
    zkQ P P.ξ i=P.Q i:=by
  simp only [zkQ,zM7,
    ContinuousLinearMap.inverse_id,ContinuousLinearMap.comp_id]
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
end zai
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Topology Manifold
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
namespace SmoothingAtlas
variable (A:SmoothingAtlas M) (g:SmoothMetric M) {F:M→ Space}
  (hF:ContMDiff pM sM ∞ F)
  (hshort: ∀ p v,zcy F p v v≤ (1/2:ℝ)*g.inner p v v)
lemma zOQ (hI: ∀ p,Function.Injective (mfderiv pM sM F p))
    (s:ℝ) (hs:0≤ s) (p:M) (v w:TangentSpace pM p):
    (A.zxL g hF hshort hI s hs).inner p v w=
      (1-s)*zcy F p v w+s*g.inner p v w:=by
  change zcy F p v w+s*(g.inner p v w-zcy F p v w)=_
  ring
end SmoothingAtlas
end FS
end SR
end
section
open scoped ContDiff Matrix
namespace SR
namespace RM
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
end RM
end SR
end
section
open scoped ContDiff Matrix
namespace SR
namespace RM
open SM NF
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
end RM
end SR
end
section
open scoped Matrix ContDiff
namespace SR
namespace VF
open NF
lemma zhu {v:Vec} (hv:v≠ 0):0 < v ⬝ᵥ v:=by
  have hn:0≤ v ⬝ᵥ v:=Finset.sum_nonneg (fun i _=>mul_self_nonneg (v i))
  exact hn.lt_of_ne' ((dotProduct_self_eq_zero).not.mpr hv)
end VF
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace VF
open NF
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma zjS {f g:E→ Vec} {U:Set E}
    (hf:ContDiffOn ℝ ∞ f U) (hg:ContDiffOn ℝ ∞ g U):
    ContDiffOn ℝ ∞ (fun x=>f x ⬝ᵥ g x) U:=
  ContDiffOn.sum (fun i _=>(contDiffOn_pi.mp hf i).mul (contDiffOn_pi.mp hg i))
lemma zKA {v:Vec} (hv:v≠ 0):
    v ⬝ᵥ normalize v=Real.sqrt (v ⬝ᵥ v):=by
  have hp:=zhu hv
  have hn:=(Real.sqrt_pos.mpr hp).ne'
  simp only [normalize,dotProduct_smul,smul_eq_mul]
  apply (inv_mul_eq_iff_eq_mul₀ hn).mpr
  nlinarith [Real.sq_sqrt hp.le]
public def zcY (v:Vec) (a:ℝ):ℝ:=Real.sqrt (v ⬝ᵥ v + a ^ 2)
lemma zrd {v:Vec} {a:ℝ} (h:v≠ 0 ∨ a≠ 0):
    0 < zcY v a:=by
  apply Real.sqrt_pos.mpr
  rcases h with hv | ha
  · exact add_pos_of_pos_of_nonneg (zhu hv) (sq_nonneg a)
  · exact add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun i _=>mul_self_nonneg (v i)) (sq_pos_of_ne_zero ha)
end VF
end SR
end
section
open MeasureTheory
open scoped ContDiff
namespace SR
namespace zeH
open zaR
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
public def gramDet (Y C:E):ℝ:=
  inner ℝ Y Y * inner ℝ C C - (inner ℝ Y C) ^ 2
end zeH
end SR
end
section
open scoped ContDiff
namespace SR
namespace zbm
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
end Family
end zbm
end SR
end
section
open scoped ContDiff Topology
namespace SR
namespace zbm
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
end zbm
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zax
open RM zf4
public abbrev JetBase:=Base × zeL
end zax
end SR
end
section
open scoped ContDiff
namespace SR
namespace zbh
open RM SM WE
public def decode (J:JP.LowJet):zax.JetBase:=
  ((J (.inl 0),J (.inl 1)),fun i a=>
    J (.inr (![1,2,3,4,6] i,a)))
end zbh
end SR
end
section
open scoped ContDiff
namespace SR
namespace zaE
open RM JP
public abbrev Euclidean:=EuclideanSpace ℝ (Fin 4)
public def toEuclidean:RVec 4 ≃L[ℝ] Euclidean:=sC.symm
lemma zsa (v w:RVec 4):
    inner ℝ (toEuclidean v) (toEuclidean w)=v ⬝ᵥ w:=by
  simpa [toEuclidean] using (zeQ (sC.symm v)
    (sC.symm w)).symm
lemma zEu (v w:RVec 4):
    zeH.gramDet (toEuclidean v) (toEuclidean w)=
      NF.gramDet v w:=by
  simp only [zeH.gramDet,NF.gramDet,zsa]
public def slot (i:Fin 7) (J:LowJet):RVec 4:=fun a=>J (.inr (i,a))
lemma zjG (i:Fin 7):ContDiff ℝ ∞ (slot i):=by
  apply contDiff_pi.mpr
  intro a
  exact (ContinuousLinearMap.proj (.inr (i,a)):LowJet→L[ℝ] ℝ).contDiff
lemma ZRk {G:JP.Base→ JP.Space}
    (hG:ContDiff ℝ ∞ G) (p:JP.Base):
    fderiv ℝ (fun q=>slot 2 (lowJet G q)) p (cvV 1)=slot 6 (lowJet G p):=by
  funext a
  have hs:=(zjG 2).comp (zep hG)
  have he:=congrArg (fun L:JP.Base→L[ℝ] ℝ=>L (cvV 1))
    (fderiv_apply (hs.differentiable (by simp) p) a)
  calc
    _=fderiv ℝ (fun q=>lowJet G q (.inr (2,a))) p (cvV 1):=he.symm
    _=zgM G 1 p (.inr (2,a)):=zL9 G 1 _ p
    _=slot 6 (lowJet G p) a:=rfl
lemma zKK {G:JP.Base→ JP.Space}
    (hG:ContDiff ℝ ∞ G) (p:JP.Base):
    fderiv ℝ (fun q=>toEuclidean (slot 2 (lowJet G q))) p (cvV 1)=
      toEuclidean (slot 6 (lowJet G p)):=by
  have hs:=(zjG 2).comp (zep hG)
  have hd:=(toEuclidean.hasFDerivAt.comp p
    (hs.differentiable (by simp) p).hasFDerivAt).fderiv
  calc
    _=toEuclidean (fderiv ℝ (fun q=>slot 2 (lowJet G q)) p (cvV 1)):=
      congrArg (fun L:JP.Base→L[ℝ] Euclidean=>L (cvV 1)) hd
    _=_:=congrArg toEuclidean (ZRk hG p)
lemma Zhk (X Y C w:RVec 4)
    (hY:Y ⬝ᵥ w=0) (hC:C ⬝ᵥ w=0):
    (X - zaQ Y C X) ⬝ᵥ w=0:=by
  simp only [zaQ,sub_dotProduct,smul_dotProduct,hY,hC,
    smul_eq_mul,mul_zero,sub_zero,sub_self]
end zaE
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace SV
open RM JP zaE zaR
open zbm zeT
public def normal (J:LowJet):RVec 4:=zaQ (slot 2 J) (slot 6 J) (slot 1 J)
public def tangent (J:LowJet):RVec 4:=slot 1 J - normal J
public structure Loop (O:TopologicalSpace.Opens LowJet) where
  amplitude:LowJet→ ℝ
  smoothAmplitude:ContDiffOn ℝ ∞ amplitude O
  velocity:LowJet × ℝ→ RVec 4
  smoothVelocity:ContDiffOn ℝ ∞ velocity (O ×ˢ univ)
  periodic: ∀ J∈ O,Function.Periodic (fun t=>velocity (J,t)) 1
  gram_ne: ∀ J∈ O,NF.gramDet (slot 2 J) (slot 6 J)≠ 0
  nonzero: ∀ J∈ O,normal J≠ 0 ∨ amplitude J≠ 0
  perpY: ∀ J∈ O,∀ t,slot 2 J ⬝ᵥ velocity (J,t)=0
  perpC: ∀ J∈ O,∀ t,slot 6 J ⬝ᵥ velocity (J,t)=0
  length: ∀ J∈ O,∀ t,velocity (J,t) ⬝ᵥ velocity (J,t)=
    normal J ⬝ᵥ normal J + amplitude J ^ 2
  mean: ∀ J∈ O,(∫ t in 0..1,velocity (J,t))=normal J
namespace Loop
variable {O:TopologicalSpace.Opens LowJet} (l:Loop O)
include l in
lemma zxQ:ContDiffOn ℝ ∞ normal O:=by
  intro J hJ
  exact (zgI (zjG 2).contDiffAt
    (zjG 6).contDiffAt (zjG 1).contDiffAt (l.gram_ne J hJ)).contDiffWithinAt
include l in
lemma zGK:ContDiffOn ℝ ∞ tangent O:=(zjG 1).contDiffOn.sub l.zxQ
public def q (J:LowJet):ℝ:=normal J ⬝ᵥ normal J + l.amplitude J ^ 2
lemma smoothQ:ContDiffOn ℝ ∞ l.q O:=
  (VF.zjS l.zxQ l.zxQ).add (l.smoothAmplitude.pow 2)
lemma q_pos {J:LowJet} (hJ:J∈ O):0 < l.q J:=by
  exact Real.sqrt_pos.mp (VF.zrd (l.nonzero J hJ))
public def ziK:LowJet→ C(Period,Euclidean):=
  zpJ (fun z=>zaE.toEuclidean (l.velocity z)) O O.isOpen
    (zaE.toEuclidean.contDiff.comp_contDiffOn l.smoothVelocity)
    (fun J hJ t=>congrArg zaE.toEuclidean (l.periodic J hJ t))
lemma zrX {J:LowJet} (hJ:J∈ O) (t:ℝ):
    l.ziK J (t:Period)=zaE.toEuclidean (l.velocity (J,t)):=
  ztu _ _ _ _ _ hJ t
lemma zp6:
    ContDiffOn ℝ ∞ (fun z:LowJet × ℝ=>l.ziK z.1 (z.2:Period))
      (O ×ˢ univ):=zyE _ _ _ _ _
lemma zzu {J:LowJet} (hJ:J∈ O) (t:Period):
    inner ℝ (l.ziK J t) (l.ziK J t)=l.q J:=by
  refine Quotient.inductionOn' t ?_
  intro t
  rw [l.zrX hJ,zsa]
  exact l.length J hJ t
public def plane (J:LowJet):Submodule ℝ Euclidean:=
  LinearMap.ker (innerSL ℝ (zaE.toEuclidean (slot 2 J))).toLinearMap ⊓
    LinearMap.ker (innerSL ℝ (zaE.toEuclidean (slot 6 J))).toLinearMap
lemma zE0 {J:LowJet} {w:Euclidean}:
    w∈ plane J↔inner ℝ (zaE.toEuclidean (slot 2 J)) w=0∧
      inner ℝ (zaE.toEuclidean (slot 6 J)) w=0:=Iff.rfl
lemma ZTX {J:LowJet} {w:Euclidean} (hw:w∈ plane J):
    inner ℝ (zaE.toEuclidean (tangent J)) w=0:=by
  obtain ⟨hy,hc⟩:=zE0.mp hw
  have hw':zaE.toEuclidean (zaE.toEuclidean.symm w)=w:=zaE.toEuclidean.apply_symm_apply w
  rw [← hw',zsa] at hy hc ⊢
  exact Zhk _ _ _ _ hy hc
public def geometry {S:TopologicalSpace.Opens JP.Base}
    (G:JP.Base→ JP.Space) (hG:ContDiff ℝ ∞ G)
    (hGO:MapsTo (lowJet G) S O):Geometry (E:=Euclidean) S (cvV 1) where
  plane p:=plane (lowJet G p)
  Y p:=zaE.toEuclidean (slot 2 (lowJet G p))
  C p:=zaE.toEuclidean (slot 6 (lowJet G p))
  X₀ p:=zaE.toEuclidean (tangent (lowJet G p))
  smoothY:=(zaE.toEuclidean.contDiff.comp ((zjG 2).comp (zep hG))).contDiffOn
  smoothC:=(zaE.toEuclidean.contDiff.comp ((zjG 6).comp (zep hG))).contDiffOn
  smoothX₀:=zaE.toEuclidean.contDiff.comp_contDiffOn
    (l.zGK.comp (zep hG).contDiffOn hGO)
  derivativeY p _:=zKK hG p
  gram_ne p hp:=by rw [zEu]; exact l.gram_ne _ (hGO hp)
  perpY _ _ _ hw:=(zE0.mp hw).1
  perpC _ _ _ hw:=(zE0.mp hw).2
  perpX₀ _ _ _ hw:=ZTX hw
  V:=Family.ofLocal (fun p=>l.ziK (lowJet G p))
    (l.zp6.comp
      ((zep hG).contDiffOn.comp contDiffOn_fst (fun z _=>mem_univ z.1)
        |>.prodMk contDiffOn_snd) (fun z hz=>⟨hGO hz.1,mem_univ z.2⟩))
  V_mem p hp t:=by
    rw [Family.zj2 _ _ hp]
    refine Quotient.inductionOn' t ?_
    intro t
    rw [l.zrX (hGO hp)]
    apply zE0.mpr
    constructor
    · rw [zsa]; exact l.perpY _ (hGO hp) t
    · rw [zsa]; exact l.perpC _ (hGO hp) t
  q p:=l.q (lowJet G p)
  smoothq:=l.smoothQ.comp (zep hG).contDiffOn hGO
  q_pos _ hp:=l.q_pos (hGO hp)
  circle p hp t:=by
    rw [Family.zj2 _ _ hp]
    exact l.zzu (hGO hp) t
end Loop
end SV
end SR
end
section
open scoped ContDiff
namespace SR
namespace zcR
public abbrev Plane:=EuclideanSpace ℝ (Fin 2)
public abbrev Space:=EuclideanSpace ℝ (Fin 4)
lemma derivative_apply {F:Plane→ Space} (hF:ContDiff ℝ ∞ F)
    (x v w:Plane):
    fderiv ℝ (fun y=>fderiv ℝ F y w) x v=
      fderiv ℝ (fderiv ℝ F) x v w:=by
  have hDF:=(hF.fderiv_right (m:= ∞) (by simp)).differentiable (by simp) x
  rw [fderiv_clm_apply hDF (differentiableAt_const w)]
  simp
public def normalSpace (F:Plane→ Space) (x:Plane):Submodule ℝ Space:=
  (LinearMap.range (fderiv ℝ F x).toLinearMap)ᗮ
public def zdc (F:Plane→ Space) (x v w:Plane):Space:=
  (normalSpace F x).starProjection (fderiv ℝ (fderiv ℝ F) x v w)
public def zdk (F:Plane→ Space) (x v w:Plane):Space:=
  zdc F x v w +
    (inner ℝ (fderiv ℝ F x v) (fderiv ℝ F x w)) • F x
lemma ZNa (F:Plane→ Space) (x v w:Plane):
    zdc F x v w=zdk F x v w +
      (inner ℝ (fderiv ℝ F x v) (fderiv ℝ F x w)) • (-F x):=by
  simp only [zdk,smul_neg,add_neg_cancel_right]
lemma zLb {F:Plane→ Space} (hF:ContDiff ℝ ∞ F) (r:ℝ) (x:Plane):
    fderiv ℝ (fun y=>r • F y) x=r • fderiv ℝ F x:=
  fderiv_const_smul (hF.differentiable (by simp) x) r
lemma ZQn {F:Plane→ Space} (hF:ContDiff ℝ ∞ F)
    (r:ℝ) (x v w:Plane):
    fderiv ℝ (fderiv ℝ (fun y=>r • F y)) x v w=
      r • fderiv ℝ (fderiv ℝ F) x v w:=by
  have he:fderiv ℝ (fun y=>r • F y)=fun y=>r • fderiv ℝ F y:=by
    funext y
    exact zLb hF r y
  rw [he]
  change fderiv ℝ (r • fderiv ℝ F) x v w=_
  rw [fderiv_const_smul
    ((hF.fderiv_right (m:= ∞) (by simp)).differentiable (by simp) x) r]
  rfl
lemma ZGd {F:Plane→ Space} (hF:ContDiff ℝ ∞ F)
    {r:ℝ} (hr:r≠ 0) (x:Plane):
    normalSpace (fun y=>r • F y) x=normalSpace F x:=by
  unfold normalSpace
  rw [zLb hF r x]
  change (LinearMap.range (r • (fderiv ℝ F x).toLinearMap))ᗮ=_
  rw [LinearMap.range_smul _ _ hr]
lemma ZQp {F:Plane→ Space} (hF:ContDiff ℝ ∞ F)
    {r:ℝ} (hr:r≠ 0) (x v w:Plane):
    zdc (fun y=>r • F y) x v w=r • zdc F x v w:=by
  unfold zdc
  simp only [ZGd hF hr,ZQn hF,map_smul]
lemma ZQm {F:Plane→ Space} (hF:ContDiff ℝ ∞ F)
    {r:ℝ} (hr:r≠ 0) (x v w:Plane):
    zdc (fun y=>r • F y) x v w=r • zdk F x v w +
      (r⁻¹ * inner ℝ (fderiv ℝ (fun y=>r • F y) x v)
        (fderiv ℝ (fun y=>r • F y) x w)) • (-F x):=by
  rw [ZQp hF hr,ZNa F,
    zLb hF r x]
  simp only [smul_apply,real_inner_smul_left,
    real_inner_smul_right,smul_add,smul_smul]
  congr 1
  congr 1
  field_simp
end zcR
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace zcR
public def zdr (x:Space):Space:=‖x‖⁻¹ • x
lemma zBa {x:Space} (hx:x≠ 0):
    ContDiffAt ℝ ∞ zdr x:=
  ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
lemma zNY {x:Space} (hx:‖x‖ =1) (v:Space):
    fderiv ℝ zdr x v=v - inner ℝ x v • x:=by
  have hs:=(hasFDerivAt_id x).norm_sq.sqrt (by simp [hx]:‖x‖^2≠ 0)
  have hi:=(hasDerivAt_inv (by simp [hx]:Real.sqrt (‖x‖^2)≠ 0)).comp_hasFDerivAt x hs
  have hd:=hi.smul (hasFDerivAt_id x)
  have he:(fun y:Space=>(Real.sqrt (‖y‖^2))⁻¹ • y)=zdr:=by
    funext y
    simp [zdr]
  change HasFDerivAt (fun y:Space=>(Real.sqrt (‖y‖^2))⁻¹ • y) _ x at hd
  rw [he] at hd
  rw [hd.fderiv]
  simp [hx,ContinuousLinearMap.smulRight_apply,sub_eq_add_neg,neg_smul]
lemma zOL {E H:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {f:E→ H} {p:E}
    (hf:ContDiffAt ℝ ∞ f p) (v w:E):
    fderiv ℝ (fun q=>fderiv ℝ f q w) p v=fderiv ℝ (fderiv ℝ f) p v w:=by
  rw [fderiv_clm_apply ((hf.fderiv_right (m:= ∞) (by simp)).differentiableAt (by simp))
    (differentiableAt_const w)]
  simp
lemma zGD {E H Z:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f:E→ H} {g:H→ Z} {U:Set H} (hf:ContDiff ℝ ∞ f)
    (hU:IsOpen U) (hg:ContDiffOn ℝ ∞ g U) {p:E} (hp:f p∈ U) (v w:E):
    fderiv ℝ (fderiv ℝ (g ∘ f)) p v w=
      fderiv ℝ (fderiv ℝ g) (f p) (fderiv ℝ f p v) (fderiv ℝ f p w) +
      fderiv ℝ g (f p) (fderiv ℝ (fderiv ℝ f) p v w):=by
  have hgp:=hg.contDiffAt (hU.mem_nhds hp)
  have hDg:=hgp.fderiv_right (m:= ∞) (by simp)
  have hD1:=(hDg.differentiableAt (by simp)).hasFDerivAt.comp p
    (hf.differentiable (by simp) p).hasFDerivAt
  have hD2:=(((hf.fderiv_right (m:= ∞) (by simp)).clm_apply
    (show ContDiff ℝ ∞ (fun _:E=>w) from contDiff_const)).differentiable (by simp) p).hasFDerivAt
  have hd:=hD1.clm_apply hD2
  have he:(fun q=>fderiv ℝ g (f q) (fderiv ℝ f q w))=ᶠ[𝓝 p]
      (fun q=>fderiv ℝ (g ∘ f) q w):=by
    filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hp)] with q hq
    rw [fderiv_comp q ((hg.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp))
      (hf.differentiable (by simp) q)]
    rfl
  have hev:=congrArg (fun L:E→L[ℝ] Z=>L v) (he.fderiv_eq.symm.trans hd.fderiv)
  rw [zOL (hgp.comp p hf.contDiffAt)] at hev
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    Function.comp_apply] at hev
  rw [zOL hf.contDiffAt] at hev
  simpa only [add_comm] using hev
lemma ZdP {F G:Plane→ Space}
    (hF:ContDiff ℝ ∞ F) (hG:ContDiff ℝ ∞ G) (p v w:Plane)
    (hFp:‖F p‖ =1) (hvalue:G p=F p)
    (hfirst:fderiv ℝ G p=fderiv ℝ F p):
    fderiv ℝ (fderiv ℝ (zdr ∘ G)) p v w -
      fderiv ℝ (fderiv ℝ (zdr ∘ F)) p v w=
    (fderiv ℝ (fderiv ℝ G) p v w - fderiv ℝ (fderiv ℝ F) p v w) -
      inner ℝ (F p) (fderiv ℝ (fderiv ℝ G) p v w - fderiv ℝ (fderiv ℝ F) p v w) • F p:=by
  have hne:F p≠ 0:=by intro hz; simp [hz] at hFp
  have hU:IsOpen ({x:Space | x≠ 0}):=isOpen_ne_fun continuous_id continuous_const
  have hn:ContDiffOn ℝ ∞ zdr {x:Space | x≠ 0}:=
    fun x hx=>(zBa hx).contDiffWithinAt
  rw [zGD hG hU hn (by change G p≠ 0; rw [hvalue]; exact hne),
    zGD hF hU hn hne,hvalue,hfirst]
  have he: ∀ a b c:Space,(a+b)-(a+c)=b-c:=fun a b c=>by abel
  rw [he,← map_sub,zNY hFp]
end zcR
end SR
end
section
open Set Filter Metric
open scoped ContDiff Topology
namespace SR
namespace zcR
public def zuA:ContDiffBump (0:Space) where
  rIn:=1/4
  rOut:=1/2
  rIn_pos:=by norm_num
  rIn_lt_rOut:=by norm_num
public def zho (x:Space):Space:=
  (1-zuA x) • zdr x
lemma Ze4 {x:Space} (hx:(1/2:ℝ)≤ ‖x‖):
    zho x=zdr x:=by
  have hz:zuA x=0:=zuA.zero_of_le_dist
    (by simpa only [zuA,dist_zero_right] using hx)
  simp [zho,hz]
lemma zpn:ContDiff ℝ ∞ zho:=by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx:x=0
  · subst x
    have hz:ContDiffAt ℝ ∞ (fun _:Space=>(0:Space)) 0:=contDiffAt_const
    apply hz.congr_of_eventuallyEq
    have he:zuA=ᶠ[𝓝 (0:Space)] (fun _=>(1:ℝ)):=
      zuA.eventuallyEq_one
    filter_upwards [he] with y hy
    simp [zho,hy]
  · exact (contDiffAt_const.sub zuA.contDiff.contDiffAt).smul
      (zBa hx)
end zcR
end SR
end
section
open Set Metric Manifold
open scoped ContDiff Topology Manifold BigOperators
namespace SR
namespace FS
open zcR WE
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma zML (i:A.centers) (H:M→ Space)
    (hH: ∀ p,(1/2:ℝ)≤ ‖H p‖):
    localize (i:M) (A.weight i) (zdr ∘ H)=
      fun x=>(A.zbk i x)^2 • zho (A.zay i H x):=by
  funext x
  by_cases hx:x∈ (chart (i:M)).target
  · by_cases hw:A.weight i ((chart (i:M)).symm x)=0
    · simp [localize,zbk,hx,hw]
    · have hp:=subset_tsupport (A.weight i) hw
      have ho:=A.outer_one i _ hp
      simp only [zay,localize,zbk,indicator_of_mem hx,ho,one_pow,one_smul,
        Function.comp_apply]
      rw [Ze4 (hH _)]
  · simp [localize,zbk,hx]
omit [IsManifold pM ∞ M] [CompactSpace M] in
lemma ZM7 {H:M→ Space}
    (hH:ContMDiff pM sM ∞ H) (hb: ∀ p,(1/2:ℝ)≤ ‖H p‖):
    ContMDiff pM sM ∞ (zdr ∘ H):=by
  have he:zdr ∘ H=zho ∘ H:=by
    funext p
    exact (Ze4 (hb p)).symm
  rw [he]
  exact zpn.contMDiff.comp hH
lemma zR2 (i:A.centers):
    HasCompactSupport (fun x=>(A.zbk i x)^2):=by
  have hw:HasCompactSupport (A.zbk i):=
    (A.zan i).isCompact.of_isClosed_subset (isClosed_tsupport _)
      (A.zGW i).tsupport_subset
  apply hw.of_isClosed_subset (isClosed_tsupport _)
  apply closure_mono
  intro x hx hz
  exact hx (by simp [hz])
lemma ZM6 (C:ℝ) (hC:1≤ C):
    ∃ D:ℝ,0≤ D∧ ∀ H:M→ Space,
      ContMDiff pM sM ∞ H→ (∀ p,(1/2:ℝ)≤ ‖H p‖)→
      A.WB 1 2 C H→ A.WB 1 2 D (zdr ∘ H):=by
  classical
  have hlocal (i:A.centers): ∃ D:ℝ,0≤ D∧ ∀ H:M→ Space,
      ContMDiff pM sM ∞ H→ (∀ p,(1/2:ℝ)≤ ‖H p‖)→
      A.WB 1 2 C H→ WE.WB univ 1 2 D
        (localize (i:M) (A.weight i) (zdr ∘ H)):=by
    obtain ⟨R,hR,hr⟩:=A.zrb (V:=Space) i 2
    let E:=max 1 (R*C)
    have hE:1≤ E:=le_max_left _ _
    obtain ⟨B,hB,hb⟩:=zjm uniqueDiffOn_univ
      (isCompact_closedBall (0:Space) E) (subset_univ _)
      zpn.contDiffOn 2
    obtain ⟨W,hW,hw⟩:=zoH ((A.zjk i).pow 2)
      (A.zR2 i) 2
    refine ⟨4*W*(2*B*E^2),by positivity,?_⟩
    intro H hH hnorm hHC
    have hread:WE.WB univ 1 2 E (A.zay i H):=
      (hr H 1 C zero_lt_one le_rfl (zero_le_one.trans hC) hH hHC).mono_const (le_max_right _ _)
    have hcomp:=hread.comp uniqueDiffOn_univ uniqueDiffOn_univ zero_lt_one hE
      (zero_le_one.trans hB) (A.zcx i hH).contDiffOn
      zpn.contDiffOn (fun _ _=>mem_univ _) (by
        intro j hj x hx
        apply hb j hj (A.zay i H x)
        simpa only [mem_closedBall,dist_zero_right] using hread.norm_le (mem_univ x))
    rw [A.zML i H hnorm]
    convert hw.smul_real uniqueDiffOn_univ zero_le_one hW (by positivity)
      ((A.zjk i).pow 2).contDiffOn
      (zpn.comp (A.zcx i hH)).contDiffOn hcomp using 1 <;> norm_num
  choose D hD hd using hlocal
  refine ⟨∑ i,D i,Finset.sum_nonneg (fun i _=>hD i),?_⟩
  intro H hH hnorm hb i
  exact (hd i H hH hnorm hb).mono_const
    (Finset.single_le_sum (fun j _=>hD j) (Finset.mem_univ i))
end SmoothingAtlas
end FS
end SR
end
section
open Set
open scoped Matrix
namespace SR
open RM SM
lemma ZND (L:SM.Base→L[ℝ] Space) (W:Space)
    (hD:NF.gramDet (sC (L dx)) (sC (L dy))≠ 0):
    zaQ (sC (L dx)) (sC (L dy)) (sC W)=
      sC ((LinearMap.range L.toLinearMap)ᗮ.starProjection W):=by
  let X:=sC (L dx)
  let Y:=sC (L dy)
  let Z:=sC W
  let a:=((Y ⬝ᵥ Y)*(X ⬝ᵥ Z)-(X ⬝ᵥ Y)*(Y ⬝ᵥ Z))/NF.gramDet X Y
  let b:=((X ⬝ᵥ X)*(Y ⬝ᵥ Z)-(X ⬝ᵥ Y)*(X ⬝ᵥ Z))/NF.gramDet X Y
  let V:=W-a • L dx-b • L dy
  have hV:sC V=zaQ X Y Z:=by
    simp only [V,map_sub,map_smul,zaQ]
    rfl
  have hperp:=zgb X Y Z hD
  have hinnerx:inner ℝ (L dx) V=0:=by
    rw [← zeQ,hV]
    exact hperp.1
  have hinnery:inner ℝ (L dy) V=0:=by
    rw [← zeQ,hV]
    exact hperp.2
  have hm:V∈ (LinearMap.range L.toLinearMap)ᗮ:=by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨v,rfl⟩
    change inner ℝ (L v) V=0
    rw [zpI v,map_add,map_smul,map_smul,inner_add_left,
      real_inner_smul_left,real_inner_smul_left,hinnerx,hinnery]
    ring
  have ht:W-V∈ LinearMap.range L.toLinearMap:=by
    refine ⟨a • dx+b • dy,?_⟩
    change L (a • dx+b • dy)=W-V
    simp only [map_add,map_smul,V]
    module
  have hp:W-V∈ ((LinearMap.range L.toLinearMap)ᗮ)ᗮ:=
    (LinearMap.range L.toLinearMap).le_orthogonal_orthogonal ht
  have he:=Submodule.eq_starProjection_of_mem_orthogonal hm hp
  exact hV.symm.trans (congrArg sC he.symm)
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
open RM SM
lemma ZSv {F:Plane→ Space}
    (hF:ContDiff ℝ ∞ F) (x v w:SM.Base)
    (hD:NF.gramDet
      (sC (fderiv ℝ F (za9.symm x) (za9.symm dx)))
      (sC (fderiv ℝ F (za9.symm x) (za9.symm dy)))≠ 0):
    zaf (sC ∘ F ∘ za9.symm) v w x=
      sC (zcR.zdc F (za9.symm x)
        (za9.symm v) (za9.symm w)):=by
  let e:=za9.symm.toContinuousLinearMap
  let L:=(fderiv ℝ F (e x)).comp e
  have hfirst (z u:SM.Base):
      zaa u (sC ∘ F ∘ za9.symm) z=
        sC (fderiv ℝ F (e z) (e u)):=by
    simp only [zaa,fderiv_comp z sC.differentiableAt
      ((hF.differentiable (by simp) _).comp _ za9.symm.differentiableAt),
      sC.fderiv,fderiv_comp z (hF.differentiable (by simp) _)
        za9.symm.differentiableAt,za9.symm.fderiv,
      ContinuousLinearMap.comp_apply]
    rfl
  have hsecond:zaa v (zaa w (sC ∘ F ∘ za9.symm)) x=
      sC (fderiv ℝ (fderiv ℝ F) (e x) (e v) (e w)):=by
    have he:zaa w (sC ∘ F ∘ za9.symm)=
        sC ∘ (fun z=>fderiv ℝ F z (e w)) ∘ za9.symm:=by
      funext z
      exact hfirst z w
    rw [he]
    have hd:=((hF.fderiv_right (m:= ∞) (by simp)).differentiable (by simp) (e x))
    rw [zaa,fderiv_comp x sC.differentiableAt,
      sC.fderiv]
    · have hcomp:fderiv ℝ ((fun z=>fderiv ℝ F z (e w)) ∘ za9.symm) x=
          (fderiv ℝ (fun z=>fderiv ℝ F z (e w)) (e x)).comp e:=
        ((hd.clm_apply (differentiableAt_const (e w))).hasFDerivAt.comp x e.hasFDerivAt).fderiv
      rw [hcomp]
      simp only [ContinuousLinearMap.comp_apply]
      rw [zcR.derivative_apply hF]
      rfl
    · exact (hd.clm_apply (differentiableAt_const (e w))).comp x za9.symm.differentiableAt
  have hr:LinearMap.range L.toLinearMap=LinearMap.range (fderiv ℝ F (e x)).toLinearMap:=by
    ext z
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨e u,rfl⟩
    · rintro ⟨u,rfl⟩
      refine ⟨za9 u,?_⟩
      change fderiv ℝ F (e x) (za9.symm (za9 u))=_
      rw [ContinuousLinearEquiv.symm_apply_apply]
      rfl
  rw [zaf,hfirst x dx,hfirst x dy,hsecond]
  have hp:=ZND L
    (fderiv ℝ (fderiv ℝ F) (e x) (e v) (e w)) hD
  simp only [hr] at hp
  exact hp
end SR
end
section
open scoped Matrix
namespace SR
namespace VF
open RM SM NF
lemma ZGq {n:Vec} (hn:n ⬝ᵥ n=1) {c:ℝ} (hc:0 < c):
    normalize (c • n)=n:=by
  have hs:Real.sqrt (c*c)=c:=by
    nlinarith [Real.sq_sqrt (show 0≤ c*c by positivity),Real.sqrt_nonneg (c*c)]
  simp only [normalize,smul_dotProduct,dotProduct_smul,smul_eq_mul,hn,mul_one,hs,smul_smul,
    inv_mul_cancel₀ hc.ne',one_smul]
lemma zMV {F:RField 4} (p v w:Base) (n:Vec)
    {r:ℝ} (hr:0 < r) (hn:n ⬝ᵥ n=1)
    (hv:zaa v F p≠ 0) (hw:zaa w F p≠ 0)
    (hvv:zaf F v v p=
      (r⁻¹*(zaa v F p ⬝ᵥ zaa v F p)) • n)
    (hvw:zaf F v w p=
      (r⁻¹*(zaa v F p ⬝ᵥ zaa w F p)) • n):
    zbs F v w p ((r⁻¹)^2)=
      (r⁻¹)^2*(zaa v F p ⬝ᵥ zaa v F p)*
        (zaa w F p ⬝ᵥ zaa w F p)∧
      0 < zbs F v w p ((r⁻¹)^2):=by
  have hpos:0 < r⁻¹*(zaa v F p ⬝ᵥ zaa v F p):=
    mul_pos (inv_pos.mpr hr) (zhu hv)
  have he:zbs F v w p ((r⁻¹)^2)=
      (r⁻¹)^2*(zaa v F p ⬝ᵥ zaa v F p)*
        (zaa w F p ⬝ᵥ zaa w F p):=by
    simp only [zbs,hvv,hvw,ZGq hn hpos,smul_dotProduct,
      smul_eq_mul,hn,mul_one,NF.gramDet]
    ring
  exact ⟨he,he.symm ▸ mul_pos (mul_pos (sq_pos_of_pos (inv_pos.mpr hr))
    (zhu hv)) (zhu hw)⟩
end VF
end SR
end
section
open scoped ContDiff Matrix
namespace SR
open RM SM zcR
public def ziw (F:Plane→ Space) (r:ℝ):RField 4:=
  sC ∘ (fun y=>r • F y) ∘ za9.symm
lemma ZSk {F:Plane→ Space}
    (hF:ContDiff ℝ ∞ F) (x v:SM.Base):
    zaa v (sC ∘ F ∘ za9.symm) x=
      sC (fderiv ℝ F (za9.symm x) (za9.symm v)):=by
  simp only [zaa,fderiv_comp x sC.differentiableAt
    ((hF.differentiable (by simp) _).comp _ za9.symm.differentiableAt),
    sC.fderiv,fderiv_comp x (hF.differentiable (by simp) _)
      za9.symm.differentiableAt,za9.symm.fderiv,
    ContinuousLinearMap.comp_apply]
  rfl
lemma zGC {F:Plane→ Space}
    (hF:ContDiff ℝ ∞ F) {r:ℝ} (hr:r≠ 0) (x:SM.Base)
    (hflat: ∀ v w,zdk F (za9.symm x) v w=0)
    (hD:NF.gramDet (zaa dx (ziw F r) x)
      (zaa dy (ziw F r) x)≠ 0) (v w:SM.Base):
    zaf (ziw F r) v w x=
      (r⁻¹*(zaa v (ziw F r) x ⬝ᵥ
        zaa w (ziw F r) x)) •
          sC (-F (za9.symm x)):=by
  have hs:ContDiff ℝ ∞ (fun y=>r • F y):=hF.const_smul r
  have hd: ∀ u,zaa u (ziw F r) x=
      sC (fderiv ℝ (fun y=>r • F y) (za9.symm x) (za9.symm u)):=
    fun u=>ZSk hs x u
  have hD':=hD
  rw [hd dx,hd dy] at hD'
  change zaf (sC ∘ (fun y=>r • F y) ∘ za9.symm) v w x=_
  rw [ZSv hs x v w hD',ZQm hF hr,
    hflat,smul_zero,zero_add,map_smul,hd v,hd w,zeQ]
end SR
end
section
open scoped ContDiff Matrix
namespace SR
namespace RM
open SM NF VF
lemma ZrA {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (p:Base) (n:RVec 4) {r:ℝ}
    (hn:n ⬝ᵥ n=1)
    (hD:gramDet (zaa dx F p) (zaa dy F p)≠ 0)
    (hB: ∀ v w,zaf F v w p=
      (r⁻¹*(zaa v F p ⬝ᵥ zaa w F p)) • n):
    zco (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) p=
      (r⁻¹)^2*gramDet (zaa dx F p) (zaa dy F p):=by
  rw [← zwE hF p hD,hB dx dx,hB dy dy,hB dx dy]
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,hn,mul_one,NF.gramDet]
  ring
lemma zUp {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (p:Base) (n:RVec 4) {r:ℝ} (hn:n ⬝ᵥ n=1)
    (hD:gramDet (zaa dx F p) (zaa dy F p)≠ 0)
    (hB: ∀ v w,zaf F v w p=
      (r⁻¹*(zaa v F p ⬝ᵥ zaa w F p)) • n):
    zcu (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) p=
      (r⁻¹)^2:=by
  rw [zcu,ZrA hF p n hn hD hB]
  change (r⁻¹)^2*gramDet (zaa dx F p) (zaa dy F p)/
    gramDet (zaa dx F p) (zaa dy F p)=_
  exact mul_div_cancel_right₀ _ hD
end RM
end SR
end
section
open Set Filter
open scoped ContDiff Topology Matrix
namespace SR
namespace RM
open SM zai
lemma ZMi {F:RField 4} {φ:Base→ Base}
    {U V:Set Base} (hU:IsOpen U) (hV:IsOpen V)
    (hF:ContDiffOn ℝ ∞ F V) (hφ:ContDiffOn ℝ ∞ φ U)
    {p:Base} (hp:p∈ U) (hφp:φ p∈ V)
    (hD:NF.gramDet (zaa dx F (φ p)) (zaa dy F (φ p))≠ 0)
    (hdet:zbJ (fderiv ℝ φ p)≠ 0) (n:RVec 4) (r:ℝ)
    (hB: ∀ v w,zaf F v w (φ p)=
      (r⁻¹*(zaa v F (φ p) ⬝ᵥ zaa w F (φ p))) • n)
    (v w:Base):
    zaf (F ∘ φ) v w p=
      (r⁻¹*(zaa v (F ∘ φ) p ⬝ᵥ zaa w (F ∘ φ) p)) • n:=by
  rw [Zd9 hU hV hF hφ hp hφp v w hD hdet,hB]
  have hf:=((hF _ hφp).contDiffAt (hV.mem_nhds hφp)).differentiableAt (by simp)
  have hg:=((hφ _ hp).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  simp only [zaa,fderiv_comp p hf hg,ContinuousLinearMap.comp_apply]
end RM
end SR
end
section
open Set Filter
open scoped ContDiff Topology Matrix
namespace SR
namespace RM
open SM NF VF zai
lemma zN5 {F G:RField 4} {p:Base} (h:F=ᶠ[𝓝 p] G)
    (v w:Base):zaq F v w=ᶠ[𝓝 p] zaq G v w:=by
  filter_upwards [zfI h v,zfI h w] with x hv hw
  simp only [zaq,hv,hw]
private lemma znd {f g:Base→ ℝ} {p:Base}
    (h:f=ᶠ[𝓝 p] g) (v:Base):zaa v f=ᶠ[𝓝 p] zaa v g:=
  h.fderiv.mono fun _ hx=>congrArg (fun D:Base→L[ℝ] ℝ=>D v) hx
lemma Zrz {E F G E' F' G':Base→ ℝ} {p:Base}
    (hE:E=ᶠ[𝓝 p] E') (hF:F=ᶠ[𝓝 p] F') (hG:G=ᶠ[𝓝 p] G'):
    zco E F G p=zco E' F' G' p:=by
  simp only [zco,hE.eq_of_nhds,hF.eq_of_nhds,hG.eq_of_nhds,
    (znd hE dx).eq_of_nhds,
    (znd hE dy).eq_of_nhds,
    (znd hF dx).eq_of_nhds,
    (znd hF dy).eq_of_nhds,
    (znd hG dx).eq_of_nhds,
    (znd hG dy).eq_of_nhds,
    (znd (znd hF dy) dx).eq_of_nhds,
    (znd (znd hE dy) dy).eq_of_nhds,
    (znd (znd hG dx) dx).eq_of_nhds]
lemma zLE {F G:RField 4} {p:Base} (h:F=ᶠ[𝓝 p] G):
    zcu (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) p=
    zcu (zaq G dx dx) (zaq G dx dy) (zaq G dy dy) p:=by
  have hE:=zN5 h dx dx
  have hF:=zN5 h dx dy
  have hG:=zN5 h dy dy
  simp only [zcu,Zrz hE hF hG,
    hE.eq_of_nhds,hF.eq_of_nhds,hG.eq_of_nhds]
lemma zUq {F:RField 4} {U:Set Base}
    (hU:IsOpen U) (hF:ContDiffOn ℝ ∞ F U) {p:Base} (hp:p∈ U)
    (n:RVec 4) {r:ℝ} (hn:n ⬝ᵥ n=1)
    (hD:gramDet (zaa dx F p) (zaa dy F p)≠ 0)
    (hB: ∀ v w,zaf F v w p=
      (r⁻¹*(zaa v F p ⬝ᵥ zaa w F p)) • n):
    zcu (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) p=
      (r⁻¹)^2:=by
  obtain ⟨G,hG,_,_,he⟩:=znl hU hF.contMDiffOn hp
  have hd:gramDet (zaa dx G p) (zaa dy G p)≠ 0:=by
    simpa only [(zfI he dx).eq_of_nhds,
      (zfI he dy).eq_of_nhds] using hD
  have hb: ∀ v w,zaf G v w p=
      (r⁻¹*(zaa v G p ⬝ᵥ zaa w G p)) • n:=by
    intro v w
    simpa only [(zjC he v w).eq_of_nhds,
      (zfI he v).eq_of_nhds,
      (zfI he w).eq_of_nhds] using hB v w
  rw [← zLE he]
  exact zUp hG.contDiff p n hn hd hb
lemma ZHn {F:RField 4} {U:Set Base}
    (hU:IsOpen U) (hF:ContDiffOn ℝ ∞ F U) {p:Base} (hp:p∈ U)
    (v w:Base) (n:RVec 4) {r:ℝ} (hr:0 < r) (hn:n ⬝ᵥ n=1)
    (hD:gramDet (zaa dx F p) (zaa dy F p)≠ 0)
    (hB: ∀ a b,zaf F a b p=
      (r⁻¹*(zaa a F p ⬝ᵥ zaa b F p)) • n)
    (hv:zaa v F p≠ 0) (hw:zaa w F p≠ 0):
    0 < zbs F v w p
      (zcu (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) p):=by
  rw [zUq hU hF hp n hn hD hB]
  exact (zMV p v w n hr hn hv hw (hB v v) (hB v w)).2
end RM
end SR
end
section
open Set Manifold
open scoped ContDiff
namespace SR
namespace FS
open RM zbh
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zfM (i:A.centers)
    {T:JP.Base→ JP.Base} (hT:ContDiff ℝ ∞ T) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F):
    ContDiff ℝ ∞ (A.zao i T F):=
  (A.za3 i hF).comp (hT.comp zac.symm.contDiff)
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace SR
open zbh
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
omit [IsManifold pM ∞ M] in
lemma Zg7 (q:M)
    (e:OpenPartialHomeomorph JP.Base JP.Base) (x:SM.Base):
    (zas q e).symm x=
      (FS.chart q).symm (e.symm (zac.symm x)):=rfl
lemma ZTm (q:M)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e):
    ContMDiffOn pM 𝓘(ℝ,SM.Base) ∞ (zas q e)
      (zas q e).source:=by
  exact (zac.contDiff.comp he).contMDiff.comp_contMDiffOn
    ((FS.chart_smooth q).mono (fun _ hx=>hx.1))
lemma zBJ (q:M)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (hi:ContDiff ℝ ∞ e.symm):
    ContMDiffOn 𝓘(ℝ,SM.Base) pM ∞ (zas q e).symm
      (zas q e).target:=by
  exact (FS.zd1 q).comp
    (hi.comp zac.symm.contDiff).contMDiff.contMDiffOn (fun _ hx=>hx.2)
lemma zq0 (p:M)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (hi:ContDiff ℝ ∞ e.symm) (q:M)
    (f:OpenPartialHomeomorph JP.Base JP.Base)
    (hf:ContDiff ℝ ∞ f):
    ContDiffOn ℝ ∞ (zbS p e q f) (zbS p e q f).source:=by
  apply ContMDiffOn.contDiffOn
  exact (ZTm q f hf).comp
    ((zBJ p e hi).mono (fun _ hx=>hx.1)) (fun _ hx=>hx.2)
lemma ZTq (p:M)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm) (q:M)
    (f:OpenPartialHomeomorph JP.Base JP.Base)
    (hf:ContDiff ℝ ∞ f) (hfi:ContDiff ℝ ∞ f.symm)
    {x:SM.Base} (hx:x∈ (zbS p e q f).source):
    RM.zbJ (fderiv ℝ (zbS p e q f) x)≠ 0:=by
  let T:=zbS p e q f
  have hs:ContDiffOn ℝ ∞ T T.source:=zq0 p e hi q f hf
  have ht:ContDiffOn ℝ ∞ T.symm T.target:=by
    change ContDiffOn ℝ ∞ (zbS q f p e) (zbS q f p e).source
    exact zq0 q f hfi p e he
  exact RM.zkz T.open_source T.open_target
    hs ht T.mapsTo (fun y hy=>T.left_inv hy) hx
public def zqZ (q:M)
    (e:OpenPartialHomeomorph JP.Base JP.Base) (F:M→ Space):
    SM.Base→ NF.Vec:=sC ∘ F ∘ (zas q e).symm
omit [IsManifold pM ∞ M] in
lemma ZTo (p q:M)
    (e f:OpenPartialHomeomorph JP.Base JP.Base) (F:M→ Space)
    {x:SM.Base} (hx:x∈ (zbS p e q f).source):
    zqZ p e F=ᶠ[𝓝 x]
      zqZ q f F ∘ zbS p e q f:=by
  filter_upwards [(zbS p e q f).open_source.mem_nhds hx] with y hy
  change sC (F ((zas p e).symm y))=
    sC (F ((zas q f).symm
      ((zas q f) ((zas p e).symm y))))
  have hyj:(zas p e).symm y∈ (zas q f).source:=hy.2
  rw [(zas q f).left_inv hyj]
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM zai Set Filter
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
omit [IsManifold pM ∞ M] in
lemma ZrF (F:M→ Space) (p:M) (x:SM.Base):
    zaG F p x=sC (F ((chart p).symm (pI.symm x))):=rfl
variable [T2Space M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [T2Space M] [CompactSpace M] in
lemma zki
    (F:M→ Space) (i:A.centers)
    (houter: ∀ x∈ tsupport (A.weight i),A.outer i=ᶠ[𝓝 x] (fun _=>1))
    {p:M} (hp:p∈ tsupport (A.weight i)):
    (sC ∘ A.zab i F)=ᶠ[
      𝓝 (pI (chart (i:M) p))] zaG F (i:M):=by
  let x:=pI (chart (i:M) p)
  let inv:SM.Base→ M:=fun z=>(chart (i:M)).symm (pI.symm z)
  have hpS:=A.weight_support i hp
  have hinv:inv x=p:=by
    dsimp [inv,x]
    rw [LinearIsometryEquiv.symm_apply_apply,(chart (i:M)).left_inv hpS]
  have hc:ContinuousAt inv x:=by
    apply ContinuousAt.comp
    · apply (chart (i:M)).continuousAt_symm
      simpa only [x,LinearIsometryEquiv.symm_apply_apply] using (chart (i:M)).map_source hpS
    · exact pI.symm.continuous.continuousAt
  have ht:Tendsto inv (𝓝 x) (𝓝 p):=by simpa only [ContinuousAt,hinv] using hc
  have ho: ∀ᶠ z in 𝓝 x,A.outer i (inv z)=1:=(houter p hp).comp_tendsto ht
  have htarget: ∀ᶠ z in 𝓝 x,
      pI.symm z∈ (chart (i:M)).target:=
    ((chart (i:M)).open_target.preimage pI.symm.continuous).mem_nhds
      (by simpa only [Set.mem_preimage,x,LinearIsometryEquiv.symm_apply_apply] using
        (chart (i:M)).map_source hpS)
  filter_upwards [ho,htarget] with z hz htgt
  change sC (localize (i:M) (A.outer i) F (pI.symm z))=_
  rw [localize,indicator_of_mem htgt]
  change sC (A.outer i (inv z)^2 • F (inv z))=_
  rw [hz,one_pow,one_smul]
  exact (ZrF F (i:M) z).symm
end SmoothingAtlas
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
open Set Manifold Filter
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma zEQ (p:M) {ψ:M→ ℝ} (hψ:ContMDiff pM 𝓘(ℝ) ∞ ψ)
    (hsupp:tsupport ψ ⊆ (chart p).source) {f:M→ V}
    (hf:ContMDiff pM 𝓘(ℝ,V) 1 f):ContDiff ℝ 1 (localize p ψ f):=by
  have hchart:ContMDiffOn 𝓘(ℝ,Base) pM 1 (chart p).symm (chart p).target:=(zd1 p).of_le (WithTop.coe_le_coe.mpr le_top)
  have hlocal:ContDiffOn ℝ 1
      (fun x=>(ψ ((chart p).symm x)) ^ 2 • f ((chart p).symm x)) (chart p).target:=
    ((((hψ.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).comp_contMDiffOn hchart).pow 2).smul
      (hf.comp_contMDiffOn hchart)).contDiffOn
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx:x∈ tsupport (localize p ψ f)
  · obtain ⟨y,hy,hxy⟩:=zAb p hsupp f hx
    have hxT:x∈ (chart p).target:=hxy ▸ (chart p).map_source (hsupp hy)
    apply (hlocal.contDiffAt ((chart p).open_target.mem_nhds hxT)).congr_of_eventuallyEq
    filter_upwards [(chart p).open_target.mem_nhds hxT] with z hz
    exact indicator_of_mem hz _
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def C1Bound (C:ℝ) (f:M→ V):Prop:=
  ∀ i:A.centers,∀ x:Base,
    ‖localize (i:M) (A.weight i) f x‖ ≤ C∧
    ‖fderiv ℝ (localize (i:M) (A.weight i) f) x‖ ≤ C
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace SR
namespace FS
open JP (Base)
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
public def zgU (w:Base→ ℝ) (l:Base→ V) (x:Base):Base→L[ℝ] V:=
  w x • fderiv ℝ l x - (fderiv ℝ w x).smulRight (l x)
lemma Zre {w:Base→ ℝ} {l:Base→ V}
    (hw:ContDiff ℝ 1 w) (hl:ContDiff ℝ 1 l):Continuous (zgU w l):=by
  exact (hw.continuous.smul (hl.continuous_fderiv one_ne_zero)).sub
    ((ContinuousLinearMap.smulRightL ℝ Base V).continuous₂.comp
      ((hw.continuous_fderiv one_ne_zero).prodMk hl.continuous))
lemma ZiK {w:Base→ ℝ} {l h:Base→ V} {x:Base}
    (hw:DifferentiableAt ℝ w x) (hh:DifferentiableAt ℝ h x)
    (he:l=ᶠ[𝓝 x] fun y=>w y • h y):
    zgU w l x=(w x)^2 • fderiv ℝ h x:=by
  unfold zgU
  rw [he.fderiv_eq,fderiv_fun_smul hw hh,he.self_of_nhds]
  ext v
  simp only [sub_apply,smul_apply,add_apply,ContinuousLinearMap.smulRight_apply]
  simp only [smul_add,smul_smul,pow_two,mul_comm (w x) ((fderiv ℝ w x) v)]
  abel
lemma ZXm {w:Base→ ℝ} {f g:Base→ V} {x:Base}
    (hf:DifferentiableAt ℝ f x) (hg:DifferentiableAt ℝ g x):
    zgU w (g-f) x=zgU w g x-zgU w f x:=by
  unfold zgU
  rw [fderiv_sub hg hf]
  ext v
  simp only [sub_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,Pi.sub_apply,smul_sub]
  abel
lemma ZFZ {w:Base→ ℝ} {l:Base→ V} {x:Base} {C:ℝ}
    (hl:‖l x‖ ≤ C) (hd:‖fderiv ℝ l x‖ ≤ C):
    ‖zgU w l x‖ ≤ (‖w x‖+‖fderiv ℝ w x‖)*C:=by
  calc
    _≤ ‖w x • fderiv ℝ l x‖+‖(fderiv ℝ w x).smulRight (l x)‖ :=norm_sub_le _ _
    _=‖w x‖*‖fderiv ℝ l x‖+‖fderiv ℝ w x‖*‖l x‖ :=by
      rw [norm_smul,ContinuousLinearMap.norm_smulRight_apply]
    _≤ ‖w x‖*C+‖fderiv ℝ w x‖*C:=by gcongr
    _=_:=by ring
lemma zSP {K:Set (Base→L[ℝ] V)}
    (hK:IsCompact K) (hI: ∀ L∈ K,Function.Injective L):
    ∃ ε:ℝ,0 < ε∧ ∀ L∈ K,∀ H:Base→L[ℝ] V,
      ‖H-L‖ < ε→ Function.Injective H:=by
  obtain ⟨ε,hε,he⟩:=hK.exists_thickening_subset_open
    ContinuousLinearMap.isOpen_injective hI
  exact ⟨ε,hε,fun L hL H hH=>he
    (Metric.mem_thickening_iff.mpr ⟨L,hL,by simpa only [dist_eq_norm] using hH⟩)⟩
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
public def ziO (p:M) (ψ:M→ ℝ):Base→ ℝ:=localize p ψ (fun _=>1)
lemma zwT (p:M) {ψ:M→ ℝ}
    (hψ:ContMDiff pM 𝓘(ℝ) ∞ ψ) (hs:tsupport ψ ⊆ (chart p).source):
    ContDiff ℝ ∞ (ziO p ψ):=zdf p hψ hs contMDiff_const
omit [CompactSpace M] in
lemma zjK (p:M):(chart p).MDifferentiable pM 𝓘(ℝ,Base):=
  ⟨(chart_smooth p).mdifferentiableOn (by simp),
    (zd1 p).mdifferentiableOn (by simp)⟩
omit [CompactSpace M] in
lemma zEc {f:M→ V}
    (hf:ContMDiff pM 𝓘(ℝ,V) 1 f) (p:M) {x:Base}
    (hx:x∈ (chart p).target):
    fderiv ℝ (f ∘ (chart p).symm) x=
      (mfderiv pM 𝓘(ℝ,V) f ((chart p).symm x)).comp
        (mfderiv 𝓘(ℝ,Base) pM (chart p).symm x):=by
  rw [← mfderiv_eq_fderiv]
  exact mfderiv_comp x (hf.mdifferentiable one_ne_zero).mdifferentiableAt
    ((zjK p).mdifferentiableAt_symm hx)
lemma ZDV {f:M→ V}
    (hf:ContMDiff pM 𝓘(ℝ,V) 1 f) (p:M) {ψ:M→ ℝ}
    (hψ:ContMDiff pM 𝓘(ℝ) ∞ ψ) (hs:tsupport ψ ⊆ (chart p).source)
    {x:Base} (hx:x∈ (chart p).target):
    zgU (ziO p ψ) (localize p ψ f) x=
      (ψ ((chart p).symm x))^4 •
        ((mfderiv pM 𝓘(ℝ,V) f ((chart p).symm x)).comp
          (mfderiv 𝓘(ℝ,Base) pM (chart p).symm x)):=by
  have hh:DifferentiableAt ℝ (f ∘ (chart p).symm) x:=
    ((hf.mdifferentiable one_ne_zero).mdifferentiableAt.comp x
      ((zjK p).mdifferentiableAt_symm hx)).differentiableAt
  have he:localize p ψ f=ᶠ[𝓝 x]
      fun y=>ziO p ψ y • (f ∘ (chart p).symm) y:=by
    filter_upwards [(chart p).open_target.mem_nhds hx] with y hy
    simp only [ziO,localize,indicator_of_mem hy,smul_eq_mul,mul_one,
      Function.comp_apply]
  rw [ZiK ((zwT p hψ hs).differentiable (by simp) x) hh he,
    zEc hf p hx]
  have hw:ziO p ψ x=(ψ ((chart p).symm x))^2:=by
    simp only [ziO,localize,indicator_of_mem hx,smul_eq_mul,mul_one]
  rw [hw,← pow_mul]
  norm_num
  rfl
lemma zsj {f:M→ V}
    (hf:ContMDiff pM 𝓘(ℝ,V) 1 f) (p:M) {ψ:M→ ℝ}
    (hψ:ContMDiff pM 𝓘(ℝ) ∞ ψ) (hs:tsupport ψ ⊆ (chart p).source)
    {x:Base} (hx:x∈ (chart p).target) (hw:ψ ((chart p).symm x)≠ 0):
    Function.Injective (zgU (ziO p ψ) (localize p ψ f) x)↔
      Function.Injective (mfderiv pM 𝓘(ℝ,V) f ((chart p).symm x)):=by
  rw [ZDV hf p hψ hs hx]
  constructor
  · intro hi
    have hcomp:Function.Injective
        ((mfderiv pM 𝓘(ℝ,V) f ((chart p).symm x)).comp
          (mfderiv 𝓘(ℝ,Base) pM (chart p).symm x)):=by
      intro v u h
      apply hi
      change (ψ ((chart p).symm x))^4 •
          ((mfderiv pM 𝓘(ℝ,V) f ((chart p).symm x)).comp
            (mfderiv 𝓘(ℝ,Base) pM (chart p).symm x)) v=_
      exact congrArg ((ψ ((chart p).symm x))^4 • ·) h
    change Function.Injective
      ((mfderiv pM 𝓘(ℝ,V) f ((chart p).symm x)) ∘
        (mfderiv 𝓘(ℝ,Base) pM (chart p).symm x)) at hcomp
    exact hcomp.of_comp_right ((zjK p).symm.mfderiv_surjective hx)
  · intro hi
    exact (smul_right_injective V (pow_ne_zero 4 hw)).comp
      (hi.comp ((zjK p).symm.mfderiv_injective hx))
end FS
end SR
end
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
end SR
end
section
open Manifold Filter
open scoped Topology
open scoped ContDiff
namespace SR
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
namespace SR
namespace FS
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
end FS
end SR
end
section
open Set
namespace SR
namespace zai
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
namespace SR
namespace FS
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XsG: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):
    NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):
    NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
lemma ZFe (g:SmoothMetric M):
    ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (g.inner p)):=g.contMDiff
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP JP.Perturbation zae
local instance Xsr:NormedAddCommGroup TF:=inferInstance
local instance Xss:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xsp: ∀ p:M,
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
end FS
end SR
end
section
open Set
open scoped ContDiff BigOperators Matrix Topology
namespace SR
namespace JP
public def zpv (T:Base→ Base) (x:Base):
    SM.Base→L[ℝ] SM.Base:=
  pI.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((fderiv ℝ T x).comp
      pI.symm.toContinuousLinearEquiv.toContinuousLinearMap)
public def zhD (T:Base→ Base) (x:Base):
    zae.Tensor→L[ℝ] zae.Tensor:=
  zae.pullback (zpv T x)
end JP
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
lemma Zav (i:A.centers):
    (zad (A.zan i):Set SM.Base) ⊆ zeA (i:M):=by
  rintro x ⟨y,⟨p,hp,rfl⟩,rfl⟩
  have hs:p∈ (ccV (i:M)).source:=by
    simpa only [zcD,chart_source] using A.weight_support i hp
  rw [← zjr]
  exact (ccV (i:M)).map_source hs
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace JP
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
end JP
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace SR
namespace FS
open RM zbh JP
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zbC (i:A.centers) (T:JP.Base→ JP.Base)
    (g:SmoothMetric M) (x:SM.Base):zae.Tensor:=
  zhD T (zac.symm x)
    (A.zbw i g.inner (T (zac.symm x)))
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
end SmoothingAtlas
end FS
end SR
end
section
open scoped Matrix
namespace SR
namespace zae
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
end zae
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace SR
namespace FS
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
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Topology Manifold
namespace SR
namespace FS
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
end FS
end SR
namespace SR
namespace RM
open SM NF
lemma zzh (F:RField 4) (p:Base)
    (hD:gramDet (zaa dx F p) (zaa dy F p)≠ 0):
    zco (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) p=
      zcu (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) p *
        gramDet (zaa dx F p) (zaa dy F p):=by
  change _=(_ / gramDet (zaa dx F p) (zaa dy F p)) * _
  exact (div_mul_cancel₀ _ hD).symm
end RM
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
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
end FS
end SR
end
section
open scoped ContDiff Matrix
namespace SR
namespace VF
open SM RM NF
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
end VF
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace VF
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
end VF
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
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
end FS
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM zai Set Bundle Manifold Filter
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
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
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open zbh
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
end FS
end SR
end
section
open Set Filter Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP JP.Perturbation zae
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance Xyk: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP zbh RM SM VF NF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace zcb
variable {B:SmoothingAtlas M} (c:zcb B)
lemma zDO:ContDiff ℝ ∞ c.cutoff∧HasCompactSupport c.cutoff∧
    (∀ x∈ c.coordinate '' c.carrier,c.cutoff x=1)∧
    ∀ x∈ tsupport c.cutoff,zac.symm x∈ c.phase.target∧
      B.zbk c.index (c.phase.symm (zac.symm x))≠ 0:=
  Classical.choose_spec c.zVs
lemma zu5 (F:M→ Space) {p:M} (hp:p∈ c.carrier):
    c.second F p=zaf (B.zao c.index c.phase.symm F)
      dy dy (c.coordinate p):=by
  apply B.Zb3 c.index c.phase c.cutoff F (fun _=>dy) (fun _=>dy)
    (c.source hp).1
  · exact B.outer_one c.index p (subset_tsupport _ (c.active p hp))
  · exact c.zDO.2.2.1 _ ⟨p,hp,rfl⟩
end zcb
end FS
end SR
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
namespace SR
namespace FS
open JP zbh RM SM VF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace zcb
variable {B:SmoothingAtlas M} (c d:zcb B)
public def zmH (p:M):SM.Base:=
  fderiv ℝ (zbS (c.index:M) c.phase (d.index:M) d.phase) (c.coordinate p) dy
end zcb
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
variable {B:SmoothingAtlas M} {ι:Type*} [Fintype ι]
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
end FS
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zai
open SM
lemma Zmi (ell:Base) (L:ℝ) (c p v:Base):
    zaa v (zce ell L c) p=za5 (ell+L • (p-c)) v:=
  congrArg (fun f:Base→L[ℝ] ℝ=>f v)
    (zIz ell L c p).fderiv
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
end zai
end SR
end
section
namespace SR
namespace zex
open Filter MeasureTheory Set
open scoped ContDiff Manifold Topology
public abbrev zgD:=EuclideanSpace ℝ (Fin 3)
end zex
end SR
end
section
open Set Filter Manifold Bundle
open scoped ContDiff Topology Manifold
namespace SR
namespace FS
open JP zae
local instance Xsz:NormedAddCommGroup TF:=inferInstance
local instance XsA:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance Xsx: ∀ p:M,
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
end FS
end SR
end
section
open Set Function Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XHh: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
end FS
end SR
end
section
namespace SR
namespace zae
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
end zae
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
open zbh RM SM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
lemma ZTn (q:M) (F:M→ Space):
    zqZ q (OpenPartialHomeomorph.refl JP.Base) F=zaG F q:=by
  funext x
  simp only [zqZ,Function.comp_apply,Zg6,
    zoP]
  rfl
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
open zbh RM SM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
open Set Manifold Bundle
open scoped ContDiff Topology Manifold BigOperators
namespace SR
namespace FS
open WE
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZWo (g:SmoothMetric M) {C:ℝ} (hC:0≤ C)
    (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
      (hI: ∀ p,Function.Injective (mfderiv pM sM F p))
      (hshort: ∀ p v,zcy F p v v≤ (1/2:ℝ)*g.inner p v v),
      A.WB 1 (m+1) C F→ ∀ s:ℝ,∀ hs:0≤ s,s≤ 1→
      A.TW 1 m D (A.zxL g hF hshort hI s hs).inner:=by
  obtain ⟨D,hD,hb⟩:=A.zQa hC m
  obtain ⟨E,hE,he⟩:=A.zWC m g.contMDiff
  refine ⟨D+E,add_nonneg hD hE,?_⟩
  intro F hF hI hshort hFC s hs hs1
  have hleft:=A.ziV (A.zgL hF) (hb F hF hFC) (1-s)
  have hright:=A.ziV g.contMDiff he s
  have hsum:=A.zia (A.zgL hF).const_smul_section
    g.contMDiff.const_smul_section zero_le_one hleft hright
  have hid:(A.zxL g hF hshort hI s hs).inner=
      (1-s) • zaA F+s • g.inner:=by
    funext p
    ext v w
    exact A.zOQ g hF hshort hI s hs p v w
  rw [hid]
  intro i
  apply (hsum i).mono_const
  rw [abs_of_nonneg (sub_nonneg.mpr hs1),abs_of_nonneg hs]
  nlinarith
end SmoothingAtlas
end FS
end SR
end
section
open Set Metric
namespace SR
namespace zae
open SM
lemma ZvG (H:Tensor) (c:ℝ) (v:Base):
    evaluate H (c • v) (c • v)=c^2*evaluate H v v:=by
  simp only [evaluate,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring
lemma zS4 {T:Set Tensor} (hT:IsCompact T)
    (hpos: ∀ H∈ T,∀ v:Base,v≠ 0→ 0 < evaluate H v v):
    ∃ c:ℝ,0 < c∧ ∀ H∈ T,∀ v:Base,c*‖v‖^2≤ evaluate H v v:=by
  let K:Set (Tensor × Base):=T ×ˢ sphere 0 1
  have hK:IsCompact K:=hT.prod (isCompact_sphere 0 1)
  have hf:Continuous (fun z:Tensor × Base=>evaluate z.1 z.2 z.2):=by
    unfold evaluate
    fun_prop
  have hp: ∀ z∈ K,0 < evaluate z.1 z.2 z.2:=by
    rintro ⟨H,v⟩ ⟨hH,hv⟩
    apply hpos H hH v
    intro hz
    have hn:‖v‖ =1:=by simpa only [mem_sphere,dist_zero_right] using hv
    rw [hz,norm_zero] at hn
    exact zero_ne_one hn
  obtain ⟨c,hc,hb⟩:=hK.exists_forall_le' hf.continuousOn hp
  refine ⟨c,hc,?_⟩
  intro H hH v
  by_cases hv:v=0
  · simp [hv,evaluate]
  have hn:0 < ‖v‖ :=norm_pos_iff.mpr hv
  let u:=‖v‖⁻¹ • v
  have hu:‖u‖ =1:=by
    simp only [u,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm]
    exact inv_mul_cancel₀ hn.ne'
  have hh:=hb (H,u) ⟨hH,by simpa only [mem_sphere,dist_zero_right] using hu⟩
  calc
    c*‖v‖^2≤ evaluate H u u*‖v‖^2:=mul_le_mul_of_nonneg_right hh (sq_nonneg _)
    _=evaluate H v v:=by
      rw [ZvG]
      field_simp
end zae
end SR
end
section
open Set Metric
open scoped Topology
namespace SR
namespace zai
open SM zae
public def zAX (c B:ℝ):Set ziY:=
  {j | ‖j‖ ≤ B∧ ∀ v:Base,c*‖v‖^2≤ evaluate j.1 v v}
lemma ZcX (c B:ℝ):
    IsCompact (zAX c B):=by
  have hclosed:IsClosed {j:ziY | ∀ v:Base,c*‖v‖^2≤ evaluate j.1 v v}:=by
    simp only [ofPred_forall]
    apply isClosed_iInter
    intro v
    apply isClosed_le continuous_const
    unfold evaluate
    fun_prop
  have heq:zAX c B=
      closedBall (0:ziY) B ∩ {j | ∀ v:Base,c*‖v‖^2≤ evaluate j.1 v v}:=by
    ext j
    simp only [zAX,mem_ofPred_eq,mem_inter_iff,mem_closedBall,dist_zero_right]
  rw [heq]
  exact (isCompact_closedBall _ _).inter_right hclosed
lemma ZcY {c B:ℝ} (hc:0 < c)
    {j:ziY} (hj:j∈ zAX c B):zj1 j≠ 0:=by
  have hp: ∀ v:Base,v≠ 0→ 0 < evaluate j.1 v v:=by
    intro v hv
    exact (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le (hj.2 v)
  exact ((zvo j.1).mp hp).2.ne'
end zai
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Topology Manifold BigOperators
namespace SR
namespace FS
open SM zae zai JP.Perturbation
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZUx (g h:SmoothMetric M) (c:ℝ)
    (hlower: ∀ p v,c*g.inner p v v≤ h.inner p v v)
    (i:A.centers) {x:SM.Base}
    (hx:x∈ (zad (A.zan i):Set SM.Base))
    (v:SM.Base):
    c*evaluate (A.zaw i g.inner x) v v≤
      evaluate (A.zaw i h.inner x) v v:=by
  rw [A.zxZ g i hx,A.zxZ h i hx,
    zwe,zwe]
  exact hlower (zdn (i:M) x)
    (mfderiv 𝓘(ℝ,SM.Base) pM (zdn (i:M)) x v)
lemma Zpc (g:SmoothMetric M) {c C:ℝ}
    (hc:0 < c) (hC:0≤ C):
    ∃ J:Set ziY,IsCompact J∧
      (∀ j∈ J,zj1 j≠ 0)∧
      ∀ h:SmoothMetric M,A.TW 1 1 C h.inner→
        (∀ p v,c*g.inner p v v≤ h.inner p v v)→
        ∀ i x,x∈ (zad (A.zan i):Set SM.Base)→
          (A.zaw i h.inner x,fderiv ℝ (A.zaw i h.inner) x)∈ J:=by
  classical
  obtain ⟨T,B,hT,hpos,hdet,_,hmem,_,_⟩:=A.zAl g
  obtain ⟨d,hd,hdlower⟩:=zS4 hT (by
    intro H hH
    exact (zvo H).mpr ⟨hpos H hH,hdet H hH⟩)
  choose E hE hread using fun i:A.centers=>A.zq6 i 1
  let R:ℝ:=(∑ i,E i)*C
  let J:=zAX (c*d) R
  refine ⟨J,ZcX _ _,
    fun j hj=>ZcY (mul_pos hc hd) hj,?_⟩
  intro h hbound hlower i x hx
  have hb:=hread i h.inner 1 C zero_lt_one le_rfl hC h.contMDiff hbound
  have hEi:E i≤ ∑ k,E k:=
    Finset.single_le_sum (fun k _=>hE k) (Finset.mem_univ i)
  have hv:‖A.zaw i h.inner x‖ ≤ R:=
    (hb.norm_le (mem_univ x)).trans (mul_le_mul_of_nonneg_right hEi hC)
  have hderiv:‖fderiv ℝ (A.zaw i h.inner) x‖ ≤ R:=by
    have hb':=hb.zgn zero_lt_one (le_refl 1) (mem_univ x)
    simp only [iteratedFDerivWithin_univ,one_pow,div_one,norm_iteratedFDeriv_one] at hb'
    exact hb'.trans (mul_le_mul_of_nonneg_right hEi hC)
  refine ⟨max_le hv hderiv,?_⟩
  intro v
  calc
    (c*d)*‖v‖^2=c*(d*‖v‖^2):=by ring
    _≤ c*evaluate (A.zaw i g.inner x) v v:=
      mul_le_mul_of_nonneg_left (hdlower _ (hmem i x hx) v) hc.le
    _≤ evaluate (A.zaw i h.inner x) v v:=
      A.ZUx g h c hlower i hx v
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Topology Manifold
namespace SR
namespace FS
open SM zae zai JP.Perturbation
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZVB (g:SmoothMetric M) {c C K:ℝ}
    (hc:0 < c) (hC:0≤ C) (hK:0≤ K)
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1)):
    ∃ L r:ℝ,0 < L∧0 < r∧
      ∀ h:SmoothMetric M,A.TW 1 1 C h.inner→
        (∀ p v,c*g.inner p v v≤ h.inner p v v)→
        ∀ (i:A.centers) (p:M),p∈ tsupport (A.weight i)→
          ‖ccV (i:M) p-ccV (i:M) (i:M)‖ ≤ r→
          ∀ ell:SM.Base,‖ell‖ ≤ K→ ∀ v:SM.Base,
            (L/2)*(v.1^2+v.2^2)≤ zcp (zbP h (i:M))
              (zce ell L (ccV (i:M) (i:M)))
              (ccV (i:M) p) v v:=by
  obtain ⟨J,hJ,hdet,hmem⟩:=A.Zpc g hc hC
  obtain ⟨L,r,hL,hr,hess⟩:=zTm hJ hdet hK
  refine ⟨L,r,hL,hr,?_⟩
  intro h hb hlower i p hp hsmall ell hell v
  have hx:ccV (i:M) p∈
      (zad (A.zan i):Set SM.Base):=by
    exact ⟨chart (i:M) p,⟨p,hp,rfl⟩,rfl⟩
  have hj:=hmem h hb hlower i _ hx
  rw [A.ZUw h i (A.weight_support i hp) (houter i p hp)] at hj
  exact hess (zbP h (i:M)) ell _ _ hell hsmall hj v
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open SM zae zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZDG (g:SmoothMetric M) {c C K:ℝ}
    (hc:0 < c) (hC:0≤ C) (hK:0≤ K) (p:M):
    ∃ (L:ℝ) (U:Set M),0 < L∧IsOpen U∧p∈ U∧
      U ⊆ (ccV p).source∧
      ∀ h:SmoothMetric M,A.TW 1 1 C h.inner→
        (∀ q v,c*g.inner q v v≤ h.inner q v v)→
        ∀ q∈ U,∀ ell:Base,‖ell‖ ≤ K→ ∀ v:Base,
          (L/2)*(v.1^2+v.2^2)≤ zcp (zbP h p)
            (zce ell L (ccV p p)) (ccV p q) v v:=by
  obtain ⟨B,i,hip,hpos,_hsupport,_hnon,houter⟩:=
    zWA p (isCompact_singleton:IsCompact ({p}:Set M))
      (mem_singleton p) (chart p).open_source
      (singleton_subset_iff.mpr (by rw [chart_source]; exact mem_chart_source Plane p))
      (Subset.refl _)
  obtain ⟨D,hD,hchange⟩:=A.zx2 B 1
  obtain ⟨L,r,hL,hr,hconvex⟩:=B.ZVB g hc
    (mul_nonneg hD hC) hK houter
  let U:Set M:={q | 0 < B.weight i q} ∩
    ((ccV p).source ∩ (ccV p) ⁻¹' Metric.ball (ccV p p) r)
  have hU:IsOpen U:=
    (isOpen_lt continuous_const (B.weight_smooth i).continuous).inter
      ((ccV p).isOpen_inter_preimage Metric.isOpen_ball)
  have hp:p∈ U:=by
    refine ⟨hpos p (mem_singleton p),?_,?_⟩
    · rw [zcD]; exact mem_chart_source Plane p
    · exact Metric.mem_ball_self hr
  refine ⟨L,U,hL,hU,hp,fun q hq=>hq.2.1,?_⟩
  intro h hb hlower q hq ell hell v
  have hb':=hchange h.inner 1 C zero_lt_one le_rfl hC h.contMDiff hb
  have hqi:q∈ tsupport (B.weight i):=subset_tsupport _ hq.1.ne'
  have hsmall:‖ccV (i:M) q-ccV (i:M) (i:M)‖ ≤ r:=by
    rw [hip]
    have hs:ccV p q∈ Metric.ball (ccV p p) r:=hq.2.2
    exact (by simpa only [Metric.mem_ball,dist_eq_norm] using hs:
      ‖ccV p q-ccV p p‖ < r).le
  have hh:=hconvex h hb' hlower i q hqi hsmall ell hell v
  simpa only [hip] using hh
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open SM zae zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
omit [IsManifold pM ∞ M] [CompactSpace M] [T2Space M] in
lemma ZnG (p:M) {r R:ℝ} (hr:0 < r)
    (hreg:zbU p r ⊆ (ccV p).target)
    (hsmall: ∀ q∈ zdW p r,
      ‖ccV p q-ccV p p‖ < R):r≤ R:=by
  let x:Base:=((ccV p p).1+r,(ccV p p).2)
  have hx:x∈ zbU p r:=by
    change zcn (ccV p p) x≤ r^2
    dsimp [x,zcn]
    ring_nf
    exact le_refl _
  have hh:=hsmall ((ccV p).symm x) ⟨x,hx,rfl⟩
  rw [(ccV p).right_inv (hreg hx)] at hh
  have he:x-ccV p p=(r,0):=by ext <;> simp [x]
  rw [he,Prod.norm_def] at hh
  simpa only [Real.norm_eq_abs,abs_of_pos hr,norm_zero,max_eq_left hr.le] using hh.le
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZVM (g:SmoothMetric M) {c C:ℝ}
    (hc:0 < c) (hC:0≤ C) (K:M→ ℝ) (hK: ∀ p,0≤ K p):
    ∃ L:M→ ℝ,(∀ p,0 < L p)∧
      ∀ R:M→ ℝ,(∀ p,0 < R p)→
      ∀ V:M→ Set M,(∀ p,IsOpen (V p))→ (∀ p,p∈ V p)→
      ∃ (B:SmoothingAtlas M) (r:B.centers→ ℝ),
        (∀ i:B.centers,0 < r i∧r i≤ R (i:M))∧
        (∀ i:B.centers,zdW (i:M) (r i) ⊆ V i)∧
        (∀ i:B.centers,zbU (i:M) (r i) ⊆ (ccV (i:M)).target)∧
        (∀ i p,0≤ B.weight i p)∧
        (∀ i p,0 < B.weight i p↔p∈ zcf (i:M) (r i))∧
        (∀ i p,p∈ tsupport (B.weight i)→ B.outer i=ᶠ[𝓝 p] (fun _=>1))∧
        ∀ h:SmoothMetric M,A.TW 1 1 C h.inner→
          (∀ q v,c*g.inner q v v≤ h.inner q v v)→
          ∀ (i:B.centers) (q:M),q∈ zdW (i:M) (r i)→
            ∀ ell:Base,‖ell‖ ≤ K i→ ∀ v:Base,
              (L i/2)*(v.1^2+v.2^2)≤ zcp (zbP h (i:M))
                (zce ell (L i) (ccV (i:M) (i:M)))
                (ccV (i:M) q) v v:=by
  classical
  choose L U hL hU hpU hUs hconvex using fun p=>
    A.ZDG g hc hC (hK p) p
  refine ⟨L,hL,?_⟩
  intro R hR V hV hpV
  let W:M→ Set M:=fun p=>(U p ∩ V p) ∩ ((ccV p).source ∩
    (ccV p) ⁻¹' Metric.ball (ccV p p) (R p))
  have hW (p:M):IsOpen (W p):=
    ((hU p).inter (hV p)).inter ((ccV p).isOpen_inter_preimage Metric.isOpen_ball)
  have hpW (p:M):p∈ W p:=by
    refine ⟨⟨hpU p,hpV p⟩,?_,Metric.mem_ball_self (hR p)⟩
    rw [zcD]; exact mem_chart_source Plane p
  obtain ⟨B,r,hr,hreg,hinside,hwnon,hwpos,_hsupp,houter⟩:=
    Zv3 W hW hpW
  refine ⟨B,r,fun i=>⟨hr i,?_⟩,(fun i p hp=>(hinside i hp).1.2),hreg,hwnon,hwpos,houter,?_⟩
  · apply ZnG (i:M) (hr i) (hreg i)
    intro q hq
    have hh:ccV (i:M) q∈ Metric.ball (ccV (i:M) (i:M)) (R (i:M)):=
      (hinside i hq).2.2
    simpa only [Metric.mem_ball,dist_eq_norm] using hh
  · intro h hb hlower i q hq ell hell v
    exact hconvex i h hb hlower q (hinside i hq).1.1 ell hell v
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open SM zae zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma ZDF (g:SmoothMetric M) (p:M)
    (P:zaT) (hP: ∀ j,0 < P.Q j (zbP g p (zbd p))) (L:ℝ):
    ∃ U:Set M,IsOpen U∧p∈ U∧U ⊆ (ccV p).source∧
      ∀ q∈ U,
        zk8 P (fun j=>zaz
          (zce (P.ξ j) L (ccV p p)) (ccV p q))∧
        ∀ j,0 < (zrn P P.ξ L (ccV p p)
          (ccV p q)).Q j (zbP g p (ccV p q)):=by
  let xi:Base→ Fin 3→ Base:=fun x j=>
    zaz (zce (P.ξ j) L (zbd p)) x
  have hxi:Continuous xi:=by
    apply continuous_pi
    intro j
    simp only [xi,zvK]
    fun_prop
  have hself:xi (zbd p)=P.ξ:=by
    funext j
    simp only [xi,zvK,sub_self,smul_zero,add_zero]
  have hbase:(xi (zbd p),zbP g p (zbd p))∈
      zFM P:=by
    rw [hself]
    refine ⟨?_,P.nonzero,?_⟩
    · rw [zM7]
      exact ⟨ContinuousLinearEquiv.refl ℝ zae.Tensor,rfl⟩
    · intro j
      simpa only [ZbO] using hP j
  have hn:=(hxi.continuousAt.prodMk (zDq g p)).eventually
    ((ZcZ P).mem_nhds hbase)
  obtain ⟨W,hWsub,hW,hcW⟩:=mem_nhds_iff.mp hn
  let U:Set M:=(ccV p).source ∩ (ccV p) ⁻¹' W
  have hc:ccV p p=zbd p:=by
    simp [zzd,ziE,zbd,pM]
  refine ⟨U,(ccV p).isOpen_inter_preimage hW,⟨?_,?_⟩,fun q hq=>hq.1,?_⟩
  · rw [zcD]; exact mem_chart_source Plane p
  · change ccV p p∈ W
    rwa [hc]
  · intro q hq
    have hm:=hWsub hq.2
    change (xi (ccV p q),zbP g p (ccV p q))∈
      zFM P at hm
    have ha:zk8 P (xi (ccV p q)):=⟨hm.1,hm.2.1⟩
    rw [hc]
    refine ⟨ha,?_⟩
    intro j
    change 0 < (zpm P (xi (ccV p q))).Q j _
    rw [zOu P ha]
    exact hm.2.2 j
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace zai
open SM
lemma Zxh (e:OpenPartialHomeomorph Base Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiffOn ℝ ∞ e.symm e.target)
    {K:Set Base} (hK:IsCompact K) (hKe:K ⊆ e.source):
    ∃ d:OpenPartialHomeomorph Base Base,K ⊆ d.source∧
      (d:Base→ Base)=e∧d.source ⊆ e.source∧d.target ⊆ e.target∧
      ContDiff ℝ ∞ d∧ContDiff ℝ ∞ d.symm:=by
  obtain ⟨W,hW,hKW,hWe,B,hB,hBE⟩:=zax.zfT
    (hK.image he.continuous) e.open_target (image_subset_iff.mpr (fun x hx=>e.map_source (hKe hx))) hi
  let d:OpenPartialHomeomorph Base Base:={
    toFun:=e
    invFun:=B
    source:=e.source ∩ e ⁻¹' W
    target:=e.target ∩ W
    map_source':=fun x hx=>⟨e.map_source hx.1,hx.2⟩
    map_target':=by
      intro y hy
      rw [hBE hy.2]
      refine ⟨e.map_target hy.1,?_⟩
      change e (e.symm y)∈ W
      simpa only [e.right_inv hy.1] using hy.2
    left_inv':=by
      intro x hx
      rw [hBE hx.2]
      exact e.left_inv hx.1
    right_inv':=by
      intro y hy
      rw [hBE hy.2]
      exact e.right_inv hy.1
    open_source:=e.open_source.inter (hW.preimage he.continuous)
    open_target:=e.open_target.inter hW
    continuousOn_toFun:=he.continuous.continuousOn
    continuousOn_invFun:=hB.continuous.continuousOn
  }
  exact ⟨d,fun x hx=>⟨hKe hx,hKW (mem_image_of_mem e hx)⟩,
    rfl,fun _ hx=>hx.1,fun _ hx=>hx.1,he,hB⟩
end zai
end SR
end
section
open Set
open scoped ContDiff Topology
namespace SR
namespace zai
open SM
public def zoc (k:ℝ) (p:Base):Base:=
  (p.1+(k/2)*(p.1^2+p.2^2),p.2)
public def zm3 (k:ℝ) (p:Base):ℝ:=
  1+2*k*p.1-k^2*p.2^2
public def zqy (k:ℝ) (p:Base):Base:=
  ((Real.sqrt (zm3 k p)-1)/k,p.2)
lemma Zbw (k:ℝ) (p:Base):
    zm3 k (zoc k p)=(1+k*p.1)^2:=by
  simp only [zm3,zoc]
  ring
lemma Zbz (k:ℝ):ContDiff ℝ ∞ (zoc k):=by
  unfold zoc
  fun_prop
lemma Zbx (k:ℝ):ContDiff ℝ ∞ (zm3 k):=by
  unfold zm3
  fun_prop
lemma ZHL {k:ℝ} (hk:k≠ 0) {p:Base}
    (hp:0 < zm3 k p):
    0 < 1+k*(zqy k p).1:=by
  have he:1+k*(zqy k p).1=Real.sqrt (zm3 k p):=by
    dsimp [zqy]
    field_simp
    ring
  rw [he]
  exact Real.sqrt_pos.mpr hp
lemma ZHJ {k:ℝ} (hk:k≠ 0) {p:Base}
    (hp:0 < 1+k*p.1):zqy k (zoc k p)=p:=by
  ext
  · simp only [zqy,Zbw,Real.sqrt_sq hp.le]
    field_simp
    ring
  · rfl
lemma ZHK {k:ℝ} (hk:k≠ 0) {p:Base}
    (hp:0 < zm3 k p):
    zoc k (zqy k p)=p:=by
  have hs:=Real.sq_sqrt hp.le
  ext
  · dsimp [zoc,zqy]
    field_simp
    dsimp [zm3] at hs ⊢
    nlinarith
  · rfl
lemma Zby (k:ℝ):
    ContDiffOn ℝ ∞ (zqy k) {p | 0 < zm3 k p}:=by
  apply ContDiffOn.prodMk _ contDiffOn_snd
  exact (((Zbx k).contDiffOn.sqrt (fun _ hp=>ne_of_gt hp)).sub
    contDiffOn_const).div_const k
public def ZHI (k:ℝ) (hk:k≠ 0):OpenPartialHomeomorph Base Base where
  toFun:=zoc k
  invFun:=zqy k
  source:={p | 0 < 1+k*p.1}
  target:={p | 0 < zm3 k p}
  map_source':=fun p hp=>by
    change 0 < zm3 k (zoc k p)
    rw [Zbw]
    exact sq_pos_of_pos hp
  map_target':=fun _ hp=>ZHL hk hp
  left_inv':=fun _ hp=>ZHJ hk hp
  right_inv':=fun _ hp=>ZHK hk hp
  open_source:=isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_fst))
  open_target:=isOpen_lt continuous_const (Zbx k).continuous
  continuousOn_toFun:=(Zbz k).continuous.continuousOn
  continuousOn_invFun:=(Zby k).continuousOn
end zai
end SR
end
section
open Set Metric
open scoped ContDiff Topology
namespace SR
namespace zai
open SM
public def zl7 (ell:Base):ℝ:=ell.1^2+ell.2^2
lemma zAI {ell:Base} (hell:ell≠ 0):0 < zl7 ell:=
  ztP hell
public def zyI (ell:Base) (hell:ell≠ 0) (c:Base):Base ≃ₜ Base:=
  (Homeomorph.addRight (-c)).trans (zbf ell hell).toHomeomorph
lemma Zmx (ell:Base) (hell:ell≠ 0) (c x:Base):
    zyI ell hell c x=zbf ell hell (x-c):=by
  rfl
lemma Zmz (ell:Base) (hell:ell≠ 0) (c:Base):
    ContDiff ℝ ∞ (zyI ell hell c):=
  (zbf ell hell).contDiff.comp (contDiff_id.sub contDiff_const)
lemma Zmy (ell:Base) (hell:ell≠ 0) (c:Base):
    ContDiff ℝ ∞ (zyI ell hell c).symm:=by
  change ContDiff ℝ ∞ (fun x=>(zbf ell hell).symm x - -c)
  exact (zbf ell hell).symm.contDiff.sub contDiff_const
public def zvM (ell:Base) (hell:ell≠ 0) (L:ℝ) (hL:L≠ 0) (c:Base):
    OpenPartialHomeomorph Base Base:=
  (zyI ell hell c).transOpenPartialHomeomorph
    (ZHI (L/zl7 ell)
      (div_ne_zero hL (zAI hell).ne'))
lemma Zmu (ell:Base) (hell:ell≠ 0) (L:ℝ) (hL:L≠ 0)
    (c x:Base):
    (zvM ell hell L hL c x).1=zce ell L c x:=by
  change (zoc (L/zl7 ell) (zyI ell hell c x)).1=_
  rw [Zmx]
  simp only [zoc,Zb5,Prod.fst_sub,Prod.snd_sub,
    zce,zec,zg6,zl7]
  have hA:ell.1^2+ell.2^2≠ 0:=(zAI hell).ne'
  field_simp [hA]
  ring
lemma Zmv (ell:Base) (hell:ell≠ 0) (L:ℝ) (hL:L≠ 0)
    (c:Base):ContDiff ℝ ∞ (zvM ell hell L hL c):=
  (Zbz _).comp (Zmz ell hell c)
lemma Zmt (ell:Base) (hell:ell≠ 0)
    (L:ℝ) (hL:L≠ 0) (c:Base):
    ContDiffOn ℝ ∞ (zvM ell hell L hL c).symm
      (zvM ell hell L hL c).target:=by
  exact (Zmy ell hell c).comp_contDiffOn
    (Zby _)
lemma Zmw (ell:Base) (hell:ell≠ 0) (L:ℝ) (hL:L≠ 0)
    (c x:Base):
    x∈ (zvM ell hell L hL c).source↔
      0 < zl7 ell+L*za5 ell (x-c):=by
  change 0 < 1+(L/zl7 ell)*(zbf ell hell (x-c)).1↔_
  rw [← mul_pos_iff_of_pos_left (zAI hell)]
  have hh:zl7 ell*(1+(L/zl7 ell)*(zbf ell hell (x-c)).1)=
      zl7 ell+L*za5 ell (x-c):=by
    change zl7 ell*(1+(L/zl7 ell)*za5 ell (x-c))=_
    field_simp [(zAI hell).ne']
  rw [hh]
end zai
end SR
end
section
open Set Metric
open scoped ContDiff Topology
namespace SR
namespace zai
open SM
lemma Zjz (ell v:Base): |za5 ell v| ≤ 2*‖ell‖*‖v‖ :=by
  calc
    _≤ |ell.1*v.1|+|ell.2*v.2| :=abs_add_le _ _
    _= |ell.1| * |v.1| + |ell.2| * |v.2| :=by rw [abs_mul,abs_mul]
    _≤ ‖ell‖*‖v‖+‖ell‖*‖v‖ :=by
      gcongr
      · exact norm_fst_le ell
      · exact norm_fst_le v
      · exact norm_snd_le ell
      · exact norm_snd_le v
    _=_:=by ring
lemma Zp4 {P:Set Base} (hP:IsCompact P)
    (hP0: ∀ ell∈ P,ell≠ 0) {L:ℝ} (hL:0 < L):
    ∃ r:ℝ,0 < r∧ ∀ ell∈ P,∀ c:Base,
      ∃ e:OpenPartialHomeomorph Base Base,
        (∀ x,(e x).1=zce ell L c x)∧
        ContDiff ℝ ∞ e∧ContDiff ℝ ∞ e.symm∧
        closedBall c r ⊆ e.source:=by
  have hA:Continuous (zl7:Base→ ℝ):=by
    unfold zl7
    fun_prop
  obtain ⟨d,hd,hbound⟩:=hP.exists_forall_le' hA.continuousOn
    (fun ell hell=>zAI (hP0 ell hell))
  obtain ⟨R₀,hR₀⟩:=hP.isBounded.subset_ball (0:Base)
  let R:= |R₀|+1
  have hR:0 < R:=by dsimp [R]; positivity
  have hnorm: ∀ ell∈ P,‖ell‖ ≤ R:=by
    intro ell hell
    have hh:=hR₀ hell
    rw [mem_ball,dist_zero_right] at hh
    exact hh.le.trans (by dsimp [R]; linarith [le_abs_self R₀])
  let r:=d/(1+2*L*R)
  have hden:0 < 1+2*L*R:=by positivity
  have hr:0 < r:=div_pos hd hden
  have heq:(1+2*L*R)*r=d:=by
    dsimp [r]
    field_simp
  have hsmall:L*(2*R*r) < d:=by nlinarith
  refine ⟨r,hr,?_⟩
  intro ell hell c
  let e:=zvM ell (hP0 ell hell) L hL.ne' c
  have hcover:closedBall c r ⊆ e.source:=by
    intro x hx
    rw [mem_closedBall,dist_eq_norm] at hx
    apply (Zmw ell (hP0 ell hell) L hL.ne' c x).mpr
    have hu: |za5 ell (x-c)| ≤ 2*R*r:=
      (Zjz ell (x-c)).trans (by gcongr; exact hnorm ell hell)
    have hlower:=neg_le_of_abs_le hu
    have hb:=hbound ell hell
    nlinarith
  obtain ⟨f,hfcover,hfe,_,_,hf,hfi⟩:=Zxh e
    (Zmv ell (hP0 ell hell) L hL.ne' c)
    (Zmt ell (hP0 ell hell) L hL.ne' c)
    (isCompact_closedBall c r) hcover
  exact ⟨f,fun x=>by rw [hfe]; exact Zmu ell (hP0 ell hell) L hL.ne' c x,
    hf,hfi,hfcover⟩
end zai
end SR
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR
open zbh SM
public def zse (e:OpenPartialHomeomorph Base Base):
    OpenPartialHomeomorph JP.Base JP.Base:=
  (zac.toHomeomorph.transOpenPartialHomeomorph e).transHomeomorph zac.symm.toHomeomorph
lemma zZe (e:OpenPartialHomeomorph Base Base) (x:JP.Base):
    zse e x=zac.symm (e (zac x)):=rfl
lemma ZCv (e:OpenPartialHomeomorph Base Base):
    (zse e).source=zac ⁻¹' e.source:=rfl
lemma ZCu {e:OpenPartialHomeomorph Base Base} (he:ContDiff ℝ ∞ e):
    ContDiff ℝ ∞ (zse e):=
  zac.symm.contDiff.comp (he.comp zac.contDiff)
lemma ZCw {e:OpenPartialHomeomorph Base Base}
    (hi:ContDiff ℝ ∞ e.symm):ContDiff ℝ ∞ (zse e).symm:=
  zac.symm.contDiff.comp (hi.comp zac.contDiff)
end SR
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open zai zbh SM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
lemma Zh5 {P:Set Base} (hP:IsCompact P)
    (hP0: ∀ ell∈ P,ell≠ 0) {L:ℝ} (hL:0 < L):
    ∃ R:ℝ,0 < R∧ ∀ (q:M) (ell:Base),ell∈ P→
      ∃ e:OpenPartialHomeomorph JP.Base JP.Base,
        ContDiff ℝ ∞ e∧ContDiff ℝ ∞ e.symm∧
        (∀ x,(zac (e x)).1=zce ell L (ccV q q) (zac x))∧
        ∀ r:ℝ,0≤ r→ r≤ R→ ∀ x∈ zbU q r,
          zac.symm x∈ e.source:=by
  obtain ⟨R,hR,hcharts⟩:=Zp4 hP hP0 hL
  refine ⟨R,hR,?_⟩
  intro q ell hell
  obtain ⟨e,hphase,he,hi,hcover⟩:=hcharts ell hell (ccV q q)
  refine ⟨zse e,ZCu he,ZCw hi,?_,?_⟩
  · intro x
    rw [zZe,zac.apply_symm_apply,hphase]
  · intro r hr hrR x hx
    rw [ZCv]
    change zac (zac.symm x)∈ e.source
    rw [zac.apply_symm_apply]
    apply hcover
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact (zyP hx).trans (by simpa only [abs_of_nonneg hr] using hrR)
end FS
end SR
end
section
open Set Metric
open scoped Topology
namespace SR
namespace zai
open SM
lemma ZJh (P:zaT):
    ∃ eps:ℝ,0 < eps∧eps≤ 1∧
      ∀ j:Fin 3,IsCompact (closedBall (P.ξ j) eps)∧
        ∀ ell∈ closedBall (P.ξ j) eps,ell≠ 0∧‖ell‖ ≤ ‖P.ξ‖+1:=by
  let eps:=min 1 (min (‖P.ξ 0‖/2) (min (‖P.ξ 1‖/2) (‖P.ξ 2‖/2)))
  have h0:0 < ‖P.ξ 0‖ :=norm_pos_iff.mpr (P.nonzero 0)
  have h1:0 < ‖P.ξ 1‖ :=norm_pos_iff.mpr (P.nonzero 1)
  have h2:0 < ‖P.ξ 2‖ :=norm_pos_iff.mpr (P.nonzero 2)
  have heps:0 < eps:=lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have heps1:eps≤ 1:=min_le_left _ _
  have hs (j:Fin 3):eps < ‖P.ξ j‖ :=by
    have ha:=(min_le_right 1 (min (‖P.ξ 0‖/2) (min (‖P.ξ 1‖/2) (‖P.ξ 2‖/2))))
    have hb:=min_le_left (‖P.ξ 0‖/2) (min (‖P.ξ 1‖/2) (‖P.ξ 2‖/2))
    have hc:=min_le_right (‖P.ξ 0‖/2) (min (‖P.ξ 1‖/2) (‖P.ξ 2‖/2))
    have hd:=min_le_left (‖P.ξ 1‖/2) (‖P.ξ 2‖/2)
    have he:=min_le_right (‖P.ξ 1‖/2) (‖P.ξ 2‖/2)
    fin_cases j
    · change eps < ‖P.ξ 0‖
      dsimp only [eps]
      linarith
    · change eps < ‖P.ξ 1‖
      dsimp only [eps]
      linarith
    · change eps < ‖P.ξ 2‖
      dsimp only [eps]
      linarith
  refine ⟨eps,heps,heps1,fun j=>⟨isCompact_closedBall _ _,?_⟩⟩
  intro ell hell
  have hb:‖ell-P.ξ j‖ ≤ eps:=by simpa only [mem_closedBall,dist_eq_norm] using hell
  refine ⟨?_,?_⟩
  · intro hz
    rw [hz,zero_sub,norm_neg] at hb
    exact (not_le_of_gt (hs j)) hb
  · calc
      ‖ell‖ ≤ ‖ell-P.ξ j‖+‖P.ξ j‖ :=by simpa only [sub_add_cancel] using norm_add_le (ell-P.ξ j) (P.ξ j)
      _≤ eps+‖P.ξ‖ :=add_le_add hb (norm_le_pi_norm P.ξ j)
      _≤ ‖P.ξ‖+1:=by linarith
end zai
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open SM zae zai zbh
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZwO (gref g:SmoothMetric M) {c C:ℝ}
    (hc:0 < c) (hC:0≤ C):Nonempty (zdA A gref g c C):=by
  classical
  choose P hP using fun p:M=>Zc6
    (zrK gref p).1 (zrK gref p).2
  choose eps heps heps1 hparams using fun p=>ZJh (P p)
  obtain ⟨L,hL,hchoose⟩:=A.ZVM g hc hC
    (fun p=>‖(P p).ξ‖+1) (fun _=>by positivity)
  choose R hR hcharts using fun (p:M) (j:Fin 3)=>
    Zh5 (M:=M) (isCompact_closedBall ((P p).ξ j) (eps p))
      (fun ell hell=>((hparams p j).2 ell hell).1) (hL p)
  let R₀:M→ ℝ:=fun p=>min (R p 0) (min (R p 1) (R p 2))
  have hR₀ (p:M):0 < R₀ p:=lt_min (hR p 0) (lt_min (hR p 1) (hR p 2))
  have hRle (p:M) (j:Fin 3):R₀ p≤ R p j:=by
    fin_cases j
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  choose U hU hpU hUs hgood using fun p=>ZDF gref p (P p) (hP p) (L p)
  obtain ⟨B,r,hr,hinside,hreg,hnon,hpos,houter,hconvex⟩:=hchoose R₀ hR₀ U hU hpU
  refine ⟨{
    B:=B,P:=fun i=>P i,L:=fun i=>L i,
    radius:=r,epsilon:=fun i=>eps i,
    L_pos:=fun i=>hL i,radius_pos:=fun i=>(hr i).1,
    epsilon_pos:=fun i=>heps i,region:=hreg,
    weight_nonneg:=hnon,weight_positive:=hpos,outer:=houter,
    parameters:=fun i j ell hell=>(hparams i j).2 ell hell,
    admissible:=fun i p hp=>(hgood i p (hinside i hp)).1,
    positive:=fun i p hp=>(hgood i p (hinside i hp)).2,
    convex:=hconvex,
    charts:= ?_ }⟩
  intro i j ell hell
  obtain ⟨e,he,hei,heq,hcover⟩:=hcharts (i:M) j (i:M) ell hell
  exact ⟨e,he,hei,heq,hcover (r i) (hr i).1.le ((hr i).2.trans (hRle i j))⟩
end SmoothingAtlas
end FS
end SR
end
section
namespace SR
namespace SphericalStart
open Set Manifold
open scoped ContDiff Topology InnerProductSpace
public abbrev Space:=EuclideanSpace ℝ (Fin 4)
public abbrev zgD:=EuclideanSpace ℝ (Fin 3)
public abbrev Hyperplane (v:Space):=(ℝ ∙ v)ᗮ
variable {M:Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) ∞ M]
public def ZUS {v:Space} (hv:v≠ 0):
    zgD ≃ₗᵢ[ℝ] Hyperplane v:=by
  letI:Fact (Module.finrank ℝ Space=3 + 1):=⟨by simp [Space]⟩
  exact (OrthonormalBasis.fromOrthogonalSpanSingleton 3 hv).repr.symm
end SphericalStart
end SR
end
section
open Set Filter
open scoped ContDiff Matrix Topology
namespace SR
namespace RM
open SM NF VF
lemma zJq {F:RField 4} {R:ℝ} {x:Base}
    (hF:DifferentiableAt ℝ F x) (hR: ∀ y,F y ⬝ᵥ F y=R) (v:Base):
    F x ⬝ᵥ zaa v F x=0:=by
  have he:(fun y=>F y ⬝ᵥ F y)=fun _=>R:=funext hR
  have hd:zaa v (fun y=>F y ⬝ᵥ F y) x=0:=by
    rw [he]
    simp [zaa]
  rw [zBm hF hF,dotProduct_comm (zaa v F x) (F x)] at hd
  linarith
lemma ZqA {F:RField 4} {U:Set Base} {R:ℝ}
    (hU:IsOpen U) (hF:ContDiffOn ℝ ∞ F U) (hR: ∀ y,F y ⬝ᵥ F y=R)
    {x:Base} (hx:x∈ U) (v w:Base):
    F x ⬝ᵥ zaa v (zaa w F) x=
      -(zaa v F x ⬝ᵥ zaa w F x):=by
  have hFx:=(hF x hx).contDiffAt (hU.mem_nhds hx)
  have he:(fun y=>F y ⬝ᵥ zaa w F y)=ᶠ[𝓝 x] (fun _=>(0:ℝ)):=by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact zJq
      (((hF y hy).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)) hR w
  have hd:zaa v (fun y=>F y ⬝ᵥ zaa w F y) x=0:=by
    change fderiv ℝ _ x v=0
    rw [he.fderiv_eq]
    simp
  rw [zBm (hFx.differentiableAt (by simp))
    ((zeg hFx w).differentiableAt (by simp))] at hd
  linarith
lemma ZqB {F:RField 4} {U:Set Base} {R:ℝ}
    (hU:IsOpen U) (hF:ContDiffOn ℝ ∞ F U) (hR: ∀ y,F y ⬝ᵥ F y=R)
    {x:Base} (hx:x∈ U) (v w:Base):
    zaf F v w x ⬝ᵥ (-F x)=zaa v F x ⬝ᵥ zaa w F x:=by
  have hFx:=((hF x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hX:zaa dx F x ⬝ᵥ (-F x)=0:=by
    rw [dotProduct_neg,dotProduct_comm,zJq hFx hR,neg_zero]
  have hY:zaa dy F x ⬝ᵥ (-F x)=0:=by
    rw [dotProduct_neg,dotProduct_comm,zJq hFx hR,neg_zero]
  unfold zaf zaQ
  simp only [sub_dotProduct,smul_dotProduct,smul_eq_mul,hX,hY,mul_zero,sub_zero]
  rw [dotProduct_neg,dotProduct_comm,ZqA hU hF hR hx,neg_neg]
lemma ZKT {X n:Vec} (hp:0 < X ⬝ᵥ n):
    X≠ 0∧normalize X≠ -n:=by
  have hn:X≠ 0:=by
    intro hz
    rw [hz,zero_dotProduct] at hp
    exact lt_irrefl _ hp
  refine ⟨hn,?_⟩
  intro he
  have hs:=zKA hn
  rw [he,dotProduct_neg] at hs
  linarith [Real.sqrt_nonneg (X ⬝ᵥ X)]
lemma zTE {F:RField 4} {U:Set Base} {R r:ℝ}
    (hU:IsOpen U) (hF:ContDiffOn ℝ ∞ F U) (hR: ∀ y,F y ⬝ᵥ F y=R)
    (hr:0 < r) {x:Base} (hx:x∈ U)
    (hI:Function.Injective (fderiv ℝ F x)) {v:Base} (hv:v≠ 0):
    0 < zaf F v v x ⬝ᵥ (r⁻¹ • (-F x))∧
    zaf F v v x≠ 0∧
    normalize (zaf F v v x)≠ -(r⁻¹ • (-F x)):=by
  have hd:zaa v F x≠ 0:=by
    intro hz
    exact hv (hI (by simpa only [zaa,map_zero] using hz))
  have hp:0 < zaf F v v x ⬝ᵥ (r⁻¹ • (-F x)):=by
    rw [dotProduct_smul,ZqB hU hF hR hx]
    exact mul_pos (inv_pos.mpr hr) (zhu hd)
  exact ⟨hp,ZKT hp⟩
end RM
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP zbh RM SM VF NF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace zcb
variable {B:SmoothingAtlas M} (c:zcb B)
lemma zO7 {G:M→ Space} {r:ℝ} (hr:0 < r)
    (hunit: ∀ p,‖G p‖ =1) {g:SmoothMetric M}
    (hF:IsSmoothIsometricImmersion M g (r • G))
    {p:M} (hp:p∈ c.carrier):
    0 < c.second (r • G) p ⬝ᵥ sC (-G p)∧
      c.second (r • G) p≠ 0∧
      sC (-G p)≠ -normalize (c.second (r • G) p):=by
  let H:=zqZ (c.index:M) c.phase (r • G)
  let x:=c.coordinate p
  have hps:p∈ (zas (c.index:M) c.phase).source:=c.source hp
  have hx:x∈ (zas (c.index:M) c.phase).target:=
    (zas (c.index:M) c.phase).map_source hps
  have hback:(zas (c.index:M) c.phase).symm x=p:=
    (zas (c.index:M) c.phase).left_inv hps
  have hg:=B.zxh c.index c.phase (r • G) hx
    (by rw [hback]; exact c.active p hp)
  have hHs:ContDiffOn ℝ ∞ H (zas (c.index:M) c.phase).target:=by
    apply ContMDiffOn.contDiffOn
    exact sC.contDiff.contMDiff.comp_contMDiffOn
      (hF.1.comp_contMDiffOn (zBJ (c.index:M) c.phase c.inverse_smooth))
  have hR: ∀ y,H y ⬝ᵥ H y=r^2:=by
    intro y
    simp only [H,zqZ,Function.comp_apply,Pi.smul_apply,zeQ]
    rw [real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,hunit,mul_one,sq_abs]
  have hD:gramDet (zaa dx H x) (zaa dy H x)≠ 0:=by
    change gramDet (fderiv ℝ H x dx) (fderiv ℝ H x dy)≠ 0
    rw [← hg.fderiv_eq]
    exact B.zAP c.index c.phase c.smooth c.inverse_smooth hF (c.source hp) (c.active p hp)
  have hh:=zTE (zas (c.index:M) c.phase).open_target
    hHs hR hr hx (zmP _ hD) (show (dy:SM.Base)≠ 0 by simp [dy])
  have hrad:r⁻¹ • (-H x)=sC (-G p):=by
    change r⁻¹ • (-sC ((r • G) ((zas (c.index:M) c.phase).symm x)))=_
    rw [hback]
    simp only [Pi.smul_apply,map_smul,map_neg,smul_neg,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
  rw [hrad] at hh
  have hsec:c.second (r • G) p=zaf H dy dy x:=
    (c.zu5 (r • G) hp).trans (zjC hg dy dy).eq_of_nhds
  rw [hsec]
  refine ⟨hh.1,hh.2.1,?_⟩
  intro hbad
  apply hh.2.2
  simp only [hbad,neg_neg]
end zcb
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology Manifold BigOperators
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def ztN:ℝ:=1 / ((Fintype.card A.centers:ℝ)+1)
public def zvr (i:A.centers):Set M:={p | A.ztN≤ (A.weight i p)^2}
public def ziH (i:A.centers):Set Base:=(chart (i:M)) '' A.zvr i
omit [CompactSpace M] in
lemma Zsi:0 < A.ztN:=by unfold ztN; positivity
omit [CompactSpace M] in
lemma zyf (i:A.centers) {p:M} (hp:p∈ A.zvr i):
    A.weight i p≠ 0:=by
  intro hz
  have h:=A.Zsi
  change A.ztN≤ (A.weight i p)^2 at hp
  rw [hz,zero_pow (by decide:2≠ 0)] at hp
  exact (not_lt_of_ge hp) h
omit [CompactSpace M] in
lemma zre (i:A.centers):A.zvr i ⊆ (chart (i:M)).source:=
  fun _ hp=>A.weight_support i (subset_tsupport _ (A.zyf i hp))
lemma ZXe (i:A.centers):IsCompact (A.zvr i):=
  (isClosed_le continuous_const ((A.weight_smooth i).continuous.pow 2)).isCompact
lemma zzg (i:A.centers):IsCompact (A.ziH i):=
  (A.ZXe i).image_of_continuousOn
    ((chart (i:M)).continuousOn.mono (A.zre i))
omit [CompactSpace M] in
lemma zut (p:M): ∃ i:A.centers,p∈ A.zvr i:=by
  classical
  by_contra hn
  have hi (i:A.centers):(A.weight i p)^2≤ A.ztN:=
    le_of_lt (lt_of_not_ge (fun h=>hn ⟨i,h⟩))
  have hs:=Finset.sum_le_sum (s:=(Finset.univ:Finset A.centers)) (fun i _=>hi i)
  rw [A.partition p] at hs
  have hcount:(∑ _i:A.centers,A.ztN)=
      (Fintype.card A.centers:ℝ) / ((Fintype.card A.centers:ℝ)+1):=by
    simp [ztN,div_eq_mul_inv]
  rw [hcount] at hs
  have hlt:(Fintype.card A.centers:ℝ) / ((Fintype.card A.centers:ℝ)+1) < 1:=
    (div_lt_one (by positivity)).mpr (by linarith)
  exact (not_lt_of_ge hs) hlt
omit [CompactSpace M] in
lemma zmE (i:A.centers):A.ziH i ⊆ (chart (i:M)).target:=by
  rintro _ ⟨p,hp,rfl⟩
  exact (chart (i:M)).map_source (A.zre i hp)
omit [CompactSpace M] in
lemma zrI (i:A.centers) {x:Base}
    (hx:x∈ A.ziH i):A.weight i ((chart (i:M)).symm x)≠ 0:=by
  obtain ⟨p,hp,rfl⟩:=hx
  rw [(chart (i:M)).left_inv (A.zre i hp)]
  exact A.zyf i hp
lemma zYo {f:M→ V}
    (hf:ContMDiff pM 𝓘(ℝ,V) 1 f)
    (hI: ∀ p,Function.Injective (mfderiv pM 𝓘(ℝ,V) f p)):
    ∃ ε:ℝ,0 < ε∧ ∀ g:M→ V,ContMDiff pM 𝓘(ℝ,V) 1 g→
      A.C1Bound ε (g-f)→ ∀ p,Function.Injective (mfderiv pM 𝓘(ℝ,V) g p):=by
  classical
  let w:A.centers→ Base→ ℝ:=fun i=>ziO (i:M) (A.weight i)
  let l:A.centers→ (M→ V)→ Base→ V:=fun i h=>localize (i:M) (A.weight i) h
  have hw (i:A.centers):ContDiff ℝ 1 (w i):=
    (zwT (i:M) (A.weight_smooth i) (A.weight_support i)).of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)
  have hl (i:A.centers):ContDiff ℝ 1 (l i f):=
    zEQ (i:M) (A.weight_smooth i) (A.weight_support i) hf
  have hdata (i:A.centers): ∃ r D:ℝ,0 < r∧0 < D∧
      (∀ x∈ A.ziH i,‖w i x‖+‖fderiv ℝ (w i) x‖ ≤ D)∧
      ∀ x∈ A.ziH i,∀ H:Base→L[ℝ] V,
        ‖H-zgU (w i) (l i f) x‖ < r→ Function.Injective H:=by
    obtain ⟨r,hr,hrb⟩:=zSP
      ((A.zzg i).image (Zre (hw i) (hl i)))
      (by
        rintro _ ⟨x,hx,rfl⟩
        exact (zsj hf (i:M) (A.weight_smooth i)
          (A.weight_support i) (A.zmE i hx)
          (A.zrI i hx)).mpr (hI _))
    obtain ⟨C,hC⟩:=(A.zzg i).exists_bound_of_continuousOn
      (((hw i).continuous.norm.add ((hw i).continuous_fderiv one_ne_zero).norm).continuousOn)
    refine ⟨r,1+|C|,hr,by positivity,?_,?_⟩
    · intro x hx
      exact (le_abs_self _).trans ((hC x hx).trans (by linarith [le_abs_self C]))
    · intro x hx H hH
      exact hrb _ (mem_image_of_mem _ hx) H hH
  choose r D hr hD hDb hrb using hdata
  have hev: ∀ᶠ ε in 𝓝 (0:ℝ),∀ i:A.centers,ε < r i / D i:=
    Filter.eventually_all.mpr (fun i=>gt_mem_nhds (div_pos (hr i) (hD i)))
  obtain ⟨η,hη,hηb⟩:=Metric.eventually_nhds_iff.mp hev
  let ε:=η/2
  have hε:0 < ε:=half_pos hη
  have hεi (i:A.centers):ε < r i / D i:=
    hηb (by simpa only [Real.dist_eq,sub_zero,abs_of_pos hε] using half_lt_self hη) i
  refine ⟨ε,hε,?_⟩
  intro g hg hb p
  obtain ⟨i,hi⟩:=A.zut p
  let x:=chart (i:M) p
  have hx:x∈ A.ziH i:=mem_image_of_mem _ hi
  have hgl:ContDiff ℝ 1 (l i g):=
    zEQ (i:M) (A.weight_smooth i) (A.weight_support i) hg
  have hclose:‖zgU (w i) (l i g) x-zgU (w i) (l i f) x‖ < r i:=by
    have he:zgU (w i) (localize (i:M) (A.weight i) (g-f)) x=
        zgU (w i) (l i g) x-zgU (w i) (l i f) x:=by
      have hlsub:localize (i:M) (A.weight i) (g-f)=l i g-l i f:=by
        funext y
        by_cases hy:y∈ (chart (i:M)).target
        · simp only [l,localize,indicator_of_mem hy,Pi.sub_apply,smul_sub]
        · simp only [l,localize,indicator_of_notMem hy,Pi.sub_apply,sub_self]
      rw [hlsub]
      exact ZXm ((hl i).differentiable one_ne_zero x)
        (hgl.differentiable one_ne_zero x)
    rw [← he]
    calc
      _≤ (‖w i x‖+‖fderiv ℝ (w i) x‖)*ε:=ZFZ (hb i x).1 (hb i x).2
      _≤ D i*ε:=mul_le_mul_of_nonneg_right (hDb i x hx) hε.le
      _ < r i:=by simpa only [mul_comm] using (lt_div_iff₀ (hD i)).mp (hεi i)
  have hgi:=(zsj hg (i:M) (A.weight_smooth i)
    (A.weight_support i) (A.zmE i hx)
    (A.zrI i hx)).mp (hrb i x hx _ hclose)
  change Function.Injective (mfderiv pM 𝓘(ℝ,V) g
    ((chart (i:M)).symm (chart (i:M) p))) at hgi
  rw [(chart (i:M)).left_inv (A.zre i hi)] at hgi
  exact hgi
end SmoothingAtlas
end FS
end SR
end
section
open Set Metric
namespace SR
namespace FS
open JP
lemma Zo1 {K:Set (Base→L[ℝ] Space)}
    (hK:IsCompact K) (hI: ∀ L∈ K,Function.Injective L):
    ∃ c:ℝ,0 < c∧ ∀ L∈ K,∀ H:Base→L[ℝ] Space,‖H-L‖ ≤ c→
      ∀ v:Base,c*‖v‖ ≤ ‖H v‖ :=by
  let S:Set ((Base→L[ℝ] Space) × Base):=K ×ˢ sphere 0 1
  have hS:IsCompact S:=hK.prod (isCompact_sphere 0 1)
  have hf:Continuous (fun z:(Base→L[ℝ] Space) × Base=>‖z.1 z.2‖):=by fun_prop
  have hp: ∀ z∈ S,0 < ‖z.1 z.2‖ :=by
    rintro ⟨L,v⟩ ⟨hL,hv⟩
    apply norm_pos_iff.mpr
    intro hz
    have hv0:v=0:=hI L hL (hz.trans L.map_zero.symm)
    have hnorm:‖v‖ =1:=by simpa only [mem_sphere,dist_zero_right] using hv
    rw [hv0,norm_zero] at hnorm
    exact zero_ne_one hnorm
  obtain ⟨μ,hμ,hbound⟩:=hS.exists_forall_le' hf.continuousOn hp
  have hbase (L:Base→L[ℝ] Space) (hL:L∈ K) (v:Base):μ*‖v‖ ≤ ‖L v‖ :=by
    by_cases hv:v=0
    · simp [hv]
    have hn:0 < ‖v‖ :=norm_pos_iff.mpr hv
    let u:=‖v‖⁻¹ • v
    have hu:‖u‖ =1:=by
      simp only [u,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm]
      exact inv_mul_cancel₀ hn.ne'
    have hh:=hbound (L,u) ⟨hL,by simpa only [mem_sphere,dist_zero_right] using hu⟩
    change μ≤ ‖L u‖ at hh
    rw [show L u=‖v‖⁻¹ • L v from L.map_smul _ _] at hh
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm] at hh
    exact (le_div_iff₀ hn).mp (by simpa only [div_eq_inv_mul] using hh)
  refine ⟨μ/2,half_pos hμ,?_⟩
  intro L hL H hHL v
  have hd:‖(L-H) v‖ ≤ (μ/2)*‖v‖ :=by
    exact ((L-H).le_opNorm v).trans (mul_le_mul_of_nonneg_right
      (by simpa only [norm_sub_rev] using hHL) (norm_nonneg v))
  have he:L v=H v+(L-H) v:=by simp
  have ht:‖L v‖ ≤ ‖H v‖+‖(L-H) v‖ :=by rw [he]; exact norm_add_le _ _
  have hb:=hbase L hL v
  nlinarith
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Topology Manifold
namespace SR
namespace FS
open JP
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZVN {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (hImm: ∀ p,Function.Injective (mfderiv pM sM F p)):
    ∃ δ c:ℝ,0 < δ∧0 < c∧ ∀ G:M→ Space,
      ContMDiff pM sM ∞ G→ A.WB 1 1 δ (G-F)→
      ∀ i:A.centers,∀ x∈ A.ziH i,∀ v:Base,
        c*‖v‖ ≤ ‖fderiv ℝ (A.zay i G) x v‖ :=by
  classical
  have hcore (i:A.centers):A.ziH i ⊆ (A.zan i:Set Base):=by
    rintro x ⟨p,hp,rfl⟩
    exact ⟨p,subset_tsupport _ (A.zyf i hp),rfl⟩
  have hdata (i:A.centers): ∃ c:ℝ,0 < c∧
      ∀ x∈ A.ziH i,∀ H:Base→L[ℝ] Space,
        ‖H-fderiv ℝ (A.zay i F) x‖ ≤ c→ ∀ v,c*‖v‖ ≤ ‖H v‖ :=by
    have hcont:=((A.zcx i hF).fderiv_right (m:= ∞) (by simp)).continuous
    obtain ⟨c,hc,hbound⟩:=Zo1
      ((A.zzg i).image hcont) (by
        rintro _ ⟨x,hx,rfl⟩
        rw [A.zHE i hF (hcore i hx),
          zEc (hF.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)) (i:M) (A.zmE i hx)]
        exact (hImm _).comp ((zjK (i:M)).symm.mfderiv_injective
          (A.zmE i hx)))
    exact ⟨c,hc,fun x hx=>hbound _ (mem_image_of_mem _ hx)⟩
  choose c hc hb using hdata
  choose R hR hr using fun i:A.centers=>A.zrb (V:=Space) i 1
  obtain ⟨δ,hδ,_,hδi⟩:=zgo (fun i=>c i/(R i+1))
    (fun i=>div_pos (hc i) (by have:=hR i; positivity))
  obtain ⟨a,ha,_,hai⟩:=zgo c hc
  refine ⟨δ,a,hδ,ha,?_⟩
  intro G hG hclose i x hx v
  have hread:=hr i (G-F) 1 δ zero_lt_one le_rfl hδ.le (hG.sub hF) hclose
  have hd:=hread 1 le_rfl x (mem_univ x)
  simp only [one_pow,one_mul,iteratedFDerivWithin_univ,norm_iteratedFDeriv_one] at hd
  have he:A.zay i (G-F)=A.zay i G-A.zay i F:=by
    funext y
    by_cases hy:y∈ (chart (i:M)).target <;>
      simp [zay,localize,hy,smul_sub]
  rw [he,fderiv_sub ((A.zcx i hG).differentiable (by simp) x)
    ((A.zcx i hF).differentiable (by simp) x)] at hd
  have hsize:R i*δ≤ c i:=by
    have hRi:=hR i
    have he:=(le_div_iff₀ (by positivity:0 < R i+1)).mp (hδi i)
    nlinarith
  exact (mul_le_mul_of_nonneg_right (hai i) (norm_nonneg v)).trans
    (hb i x hx _ (hd.trans hsize) v)
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Topology Manifold
namespace SR
namespace FS
open JP
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma zUk (i:A.centers) {p:M}
    (hp:p∈ (chart (i:M)).source):
    mfderiv pM 𝓘(ℝ,SM.Base) (ccV (i:M)) p=
      pI.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (zbB (chart (i:M)) p):=by
  have he:(ccV (i:M):M→ SM.Base)=
      pI ∘ (chart (i:M)):=rfl
  have hleft:MDifferentiable 𝓘(ℝ,Base) 𝓘(ℝ,SM.Base) pI:=
    (pI.contDiff (n:=(∞ :ℕ∞ω))).contMDiff.mdifferentiable (by simp)
  have hh:=mfderiv_comp p hleft.mdifferentiableAt
    ((zjK (i:M)).mdifferentiableAt hp)
  rw [mfderiv_eq_fderiv] at hh
  have hd:fderiv ℝ pI (chart (i:M) p)=
      pI.toContinuousLinearEquiv.toContinuousLinearMap:=
    pI.toContinuousLinearEquiv.hasFDerivAt.fderiv
  rw [hd] at hh
  rw [he]
  exact hh
lemma ZVF (g:SmoothMetric M) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (hImm: ∀ p,Function.Injective (mfderiv pM sM F p)):
    ∃ δ c:ℝ,0 < δ∧0 < c∧ ∀ G:M→ Space,
      ContMDiff pM sM ∞ G→ A.WB 1 1 δ (G-F)→
      ∀ (p:M) (v:TangentSpace pM p),
        c*g.inner p v v≤ zcy G p v v:=by
  obtain ⟨δ,a,hδ,ha,hlower⟩:=A.ZVN hF hImm
  obtain ⟨T,B,_,_,_,hB,_,hbound,_⟩:=A.zAl g
  refine ⟨δ,a^2/(4*B+1),hδ,div_pos (sq_pos_of_pos ha) (by positivity),?_⟩
  intro G hG hclose p v
  obtain ⟨i,hi⟩:=A.zut p
  have hp:p∈ tsupport (A.weight i):=subset_tsupport _ (A.zyf i hi)
  let u:=zbB (chart (i:M)) p v
  have hmetric:g.inner p v v≤ (4*B)*‖u‖^2:=by
    have hcoord:p∈ (ccV (i:M)).source:=by
      simpa only [zcD,chart_source] using A.weight_support i hp
    rw [← zDr g (i:M) hcoord v v,
      ← A.zHi g i hp,A.zUk i (A.weight_support i hp)]
    change zae.evaluate _ (pI u) (pI u)≤ _
    calc
      _≤ ‖zae.evaluate _ (pI u) (pI u)‖ :=le_abs_self _
      _≤ 4*‖A.zaw i g.inner (pI (chart (i:M) p))‖*
          ‖pI u‖*‖pI u‖ :=zae.ZaM _ _ _
      _≤ (4*B)*‖u‖^2:=by
        rw [pI.norm_map]
        nlinarith [mul_nonneg (sub_nonneg.mpr (hbound i (pI (chart (i:M) p))))
          (sq_nonneg ‖u‖)]
  have hL:=hlower G hG hclose i (chart (i:M) p) (mem_image_of_mem _ hi) u
  have he:fderiv ℝ (A.zay i G) (chart (i:M) p) u=
      zbB G p v:=by
    rw [A.zHD i hG hp]
    rfl
  rw [he] at hL
  have hsq:a^2*‖u‖^2≤ ‖zbB G p v‖^2:=by
    nlinarith [mul_nonneg ha.le (norm_nonneg u),norm_nonneg (zbB G p v)]
  have hc:0≤ a^2/(4*B+1):=by positivity
  have hcomp:a^2/(4*B+1)*g.inner p v v≤ a^2*‖u‖^2:=by
    calc
      _≤ a^2/(4*B+1)*((4*B)*‖u‖^2):=mul_le_mul_of_nonneg_left hmetric hc
      _=(a^2*((4*B)*‖u‖^2))/(4*B+1):=by ring
      _≤ a^2*‖u‖^2:=by
        apply (div_le_iff₀ (by positivity:0 < 4*B+1)).2
        nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg ‖u‖)]
  exact hcomp.trans (by simpa only [zcy,real_inner_self_eq_norm_sq] using hsq)
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Topology Manifold BigOperators
namespace SR
namespace FS
open JP
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zh8 (g:SmoothMetric M) {C:ℝ} (hC:0≤ C):
    ∃ D:ℝ,0≤ D∧ ∀ F:M→ Space,ContMDiff pM sM ∞ F→
      A.WB 1 1 C F→ ∀ (p:M) (v:TangentSpace pM p),
        zcy F p v v≤ D*g.inner p v v:=by
  classical
  obtain ⟨T,B,hT,hpos,hdet,_,hmem,_,_⟩:=A.zAl g
  obtain ⟨c,hc,hcoercive⟩:=zae.zS4 hT (by
    intro H hH
    exact (zvo H).mpr ⟨hpos H hH,hdet H hH⟩)
  choose R hR hread using fun i:A.centers=>A.zrb (V:=Space) i 1
  let R0:ℝ:= ∑ i:A.centers,R i
  have hR0:0≤ R0:=Finset.sum_nonneg (fun i _=>hR i)
  let D:=(R0*C)^2/c
  have hD:0≤ D:=div_nonneg (sq_nonneg _) hc.le
  refine ⟨D,hD,?_⟩
  intro F hF hb p v
  obtain ⟨i,hi⟩:=A.zut p
  have hp:p∈ tsupport (A.weight i):=subset_tsupport _ (A.zyf i hi)
  let u:=zbB (chart (i:M)) p v
  have hlower:c*‖u‖^2≤ g.inner p v v:=by
    have hm:=hcoercive (A.zaw i g.inner
      (pI (chart (i:M) p)))
      (hmem i _ ⟨chart (i:M) p,⟨p,hp,rfl⟩,rfl⟩) (pI u)
    have hs:p∈ (ccV (i:M)).source:=by
      simpa only [zcD,chart_source] using A.weight_support i hp
    rw [A.zHi g i hp] at hm
    have he:=zDr g (i:M) hs v v
    rw [A.zUk i (A.weight_support i hp)] at he
    change zae.evaluate _ (pI u) (pI u)=_ at he
    rw [he,pI.norm_map] at hm
    exact hm
  have hdr:=hread i F 1 C zero_lt_one le_rfl hC hF hb
  have hdn:=hdr 1 le_rfl (chart (i:M) p) (mem_univ _)
  simp only [one_pow,one_mul,iteratedFDerivWithin_univ,norm_iteratedFDeriv_one] at hdn
  have hRi:R i≤ R0:=Finset.single_le_sum (fun j _=>hR j) (Finset.mem_univ i)
  have hdiff:‖zbB F p v‖ ≤ (R0*C)*‖u‖ :=by
    rw [A.zHD i hF hp]
    change ‖fderiv ℝ (A.zay i F) (chart (i:M) p) u‖ ≤ _
    exact ((fderiv ℝ (A.zay i F) (chart (i:M) p)).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (hdn.trans (mul_le_mul_of_nonneg_right hRi hC)) (norm_nonneg u))
  have hsq:‖zbB F p v‖^2≤ (R0*C)^2*‖u‖^2:=by
    nlinarith [norm_nonneg (zbB F p v),mul_nonneg (mul_nonneg hR0 hC) (norm_nonneg u)]
  calc
    zcy F p v v=‖zbB F p v‖^2:=real_inner_self_eq_norm_sq _
    _≤ (R0*C)^2*‖u‖^2:=hsq
    _=D*(c*‖u‖^2):=by dsimp [D]; field_simp
    _≤ D*g.inner p v v:=mul_le_mul_of_nonneg_left hlower hD
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Topology Manifold BigOperators
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZXj {f:M→ Space} {C:ℝ}
    (hb:A.WB 1 0 C f) (p:M):
    ‖f p‖ ≤ (Fintype.card A.centers:ℝ)*C:=by
  have hpiece (i:A.centers):‖(A.weight i p)^2 • f p‖ ≤ C:=by
    by_cases hp:p∈ (chart (i:M)).source
    · have hh:=(hb i).norm_le (mem_univ (chart (i:M) p))
      rw [zsh (i:M) (A.weight i) f hp] at hh
      exact hh
    · have hz:A.weight i p=0:=image_eq_zero_of_notMem_tsupport
        (fun h=>hp (A.weight_support i h))
      have hC:0≤ C:=(norm_nonneg _).trans ((hb i).norm_le (mem_univ 0))
      simpa [hz] using hC
  have he:f p= ∑ i:A.centers,(A.weight i p)^2 • f p:=by
    rw [← Finset.sum_smul,A.partition,one_smul]
  rw [he]
  calc
    _≤ ∑ i:A.centers,‖(A.weight i p)^2 • f p‖ :=norm_sum_le _ _
    _≤ ∑ _i:A.centers,C:=Finset.sum_le_sum (fun i _=>hpiece i)
    _=(Fintype.card A.centers:ℝ)*C:=by simp
lemma ZXh {f:M→ Space} {C:ℝ}
    (hb:A.WB 1 1 C f):A.C1Bound C f:=by
  intro i x
  refine ⟨(hb i).norm_le (mem_univ x),?_⟩
  have hh:=hb i 1 le_rfl x (mem_univ x)
  simpa only [one_pow,one_mul,iteratedFDerivWithin_univ,norm_iteratedFDeriv_one] using hh
variable [CompactSpace M]
lemma ZXF {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (hI: ∀ p,Function.Injective (mfderiv pM sM F p)):
    ∃ ε:ℝ,0 < ε∧ ∀ G:M→ Space,ContMDiff pM sM ∞ G→
      A.WB 1 1 ε (G-F)→
      ∀ p,Function.Injective (mfderiv pM sM G p):=by
  obtain ⟨ε,hε,hs⟩:=A.zYo (hF.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)) hI
  exact ⟨ε,hε,fun G hG hb=>hs G (hG.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)) (A.ZXh hb)⟩
end SmoothingAtlas
end FS
end SR
end
section
open Set Metric
open scoped ContDiff
namespace SR
namespace zcR
open WE
public abbrev zyv:=Space × (JP.Base→L[ℝ] Space)
public def ZPL (J:zyv):zyv:=
  (zho J.1,(fderiv ℝ zho J.1).comp J.2)
lemma ZPM:Continuous ZPL:=by
  exact (zpn.continuous.comp continuous_fst).prodMk
    (((zpn.fderiv_right (m:= ∞) (by simp)).continuous.comp
      continuous_fst).clm_comp continuous_snd)
lemma ZPO (C:ℝ) (_hC:0≤ C)
    {ε:ℝ} (hε:0 < ε):
    ∃ δ:ℝ,0 < δ∧δ≤ 1∧ ∀ (x y:Space) (L A:JP.Base→L[ℝ] Space),
      ‖x‖ ≤ C→ ‖L‖ ≤ C→ ‖y-x‖ ≤ δ→ ‖A-L‖ ≤ δ→
      ‖zho y-zho x‖ ≤ ε∧
        ‖(fderiv ℝ zho y).comp A-
          (fderiv ℝ zho x).comp L‖ ≤ ε:=by
  have hu:=(isCompact_closedBall (0:zyv) (C+1)).uniformContinuousOn_of_continuous
    ZPM.continuousOn
  obtain ⟨d,hd,hclose⟩:=Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨min 1 (d/2),lt_min zero_lt_one (half_pos hd),min_le_left _ _,?_⟩
  intro x y L A hx hL hy hA
  let J:zyv:=(x,L)
  let H:zyv:=(y,A)
  have hJ:‖J‖ ≤ C:=max_le hx hL
  have hHJ:‖H-J‖ ≤ min 1 (d/2):=max_le hy hA
  have hH:‖H‖ ≤ C+1:=by
    calc
      ‖H‖ ≤ ‖H-J‖+‖J‖ :=norm_le_norm_sub_add H J
      _≤ C+1:=by linarith [min_le_left (1:ℝ) (d/2)]
  have hdist:dist H J < d:=by
    rw [dist_eq_norm]
    exact hHJ.trans_lt ((min_le_right (1:ℝ) (d/2)).trans_lt (half_lt_self hd))
  have hh:=hclose H (by simpa only [mem_closedBall,dist_zero_right] using hH)
    J (by simpa only [mem_closedBall,dist_zero_right] using hJ.trans (by linarith:C≤ C+1)) hdist
  rw [dist_eq_norm] at hh
  exact ⟨(norm_fst_le _).trans hh.le,(norm_snd_le _).trans hh.le⟩
lemma ZPN (f:JP.Base→ Space)
    (hf:ContDiff ℝ ∞ f) (C:ℝ) (hC:0≤ C)
    (hb:SR.WE.WB univ 1 1 C f) {ε:ℝ} (hε:0 < ε):
    ∃ δ:ℝ,0 < δ∧ ∀ q:JP.Base→ Space,
      ContDiff ℝ ∞ q→ SR.WE.WB univ 1 1 δ q→
      SR.WE.WB univ 1 1 ε (fun x=>zho (f x+q x)-zho (f x)):=by
  obtain ⟨δ,hδ,_,hd⟩:=ZPO C hC hε
  refine ⟨δ,hδ,?_⟩
  intro q hq hqb
  have hpoint (x:JP.Base):
      ‖zho (f x+q x)-zho (f x)‖ ≤ ε∧
      ‖fderiv ℝ (fun x=>zho (f x+q x)-zho (f x)) x‖ ≤ ε:=by
    have hf₁:=hb 1 le_rfl x (mem_univ x)
    have hq₁:=hqb 1 le_rfl x (mem_univ x)
    simp only [one_pow,one_mul,iteratedFDerivWithin_univ,norm_iteratedFDeriv_one] at hf₁ hq₁
    have hh:=hd (f x) (f x+q x) (fderiv ℝ f x) (fderiv ℝ (f+q) x)
      (hb.norm_le (mem_univ x)) hf₁ (by simpa using hqb.norm_le (mem_univ x)) (by
        rw [fderiv_add (hf.differentiable (by simp) x) (hq.differentiable (by simp) x)]
        simpa using hq₁)
    refine ⟨hh.1,?_⟩
    have hs:HasFDerivAt (fun y=>f y+q y) (fderiv ℝ f x+fderiv ℝ q x) x:=
      (hf.differentiable (by simp) x).hasFDerivAt.add
        (hq.differentiable (by simp) x).hasFDerivAt
    have hg:=((zpn.differentiable (by simp) (f x+q x)).hasFDerivAt.comp x hs).sub
      ((zpn.differentiable (by simp) (f x)).hasFDerivAt.comp x
        (hf.differentiable (by simp) x).hasFDerivAt)
    have hdf:fderiv ℝ (fun y=>zho (f y+q y)-zho (f y)) x=
        (fderiv ℝ zho (f x+q x)).comp (fderiv ℝ f x+fderiv ℝ q x)-
          (fderiv ℝ zho (f x)).comp (fderiv ℝ f x):=hg.fderiv
    rw [hdf]
    have hs':fderiv ℝ (f+q) x=fderiv ℝ f x+fderiv ℝ q x:=hs.fderiv
    rw [hs'] at hh
    exact hh.2
  intro j hj x hx
  interval_cases j
  · simpa using (hpoint x).1
  · simpa only [one_pow,one_mul,iteratedFDerivWithin_univ,norm_iteratedFDeriv_one] using (hpoint x).2
end zcR
end SR
end
section
open Set Manifold
open scoped ContDiff Topology Manifold BigOperators
namespace SR
namespace FS
open zcR WE
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma ZGE (i:A.centers) (F Q:M→ Space)
    (hF: ∀ p,‖F p‖ =1) (hH: ∀ p,(1/2:ℝ)≤ ‖F p+Q p‖):
    localize (i:M) (A.weight i) (zdr ∘ (F+Q)-F)=
      fun x=>(A.zbk i x)^2 •
        (zho (A.zay i F x+A.zay i Q x)-
          zho (A.zay i F x)):=by
  have he:zdr ∘ F=F:=by
    funext p
    simp [Function.comp_apply,zdr,hF p]
  have heF:=A.zML i F (fun p=>by rw [hF]; norm_num)
  rw [he] at heF
  have heH:=A.zML i (F+Q) hH
  have heR:A.zay i (F+Q)=A.zay i F+A.zay i Q:=
    zwS _ _ _ _
  have hs:localize (i:M) (A.weight i) (zdr ∘ (F+Q)-F)=
      localize (i:M) (A.weight i) (zdr ∘ (F+Q)) - localize (i:M) (A.weight i) F:=by
    funext x
    by_cases hx:x∈ (chart (i:M)).target <;> simp [localize,hx,smul_sub]
  rw [hs,heH,heF,heR]
  funext x
  simp only [Pi.sub_apply,Pi.add_apply,smul_sub]
omit [CompactSpace M] in
lemma ZXQ {F Q:M→ Space} (hF: ∀ p,‖F p‖ =1)
    {δ:ℝ} (hδ:(Fintype.card A.centers:ℝ)*δ≤ 1/2)
    (hb:A.WB 1 1 δ Q): ∀ p,(1/2:ℝ)≤ ‖F p+Q p‖ :=by
  intro p
  have h0:A.WB 1 0 δ Q:=fun i=>(hb i).zaH (by omega)
  have hn:=(A.ZXj h0 p).trans hδ
  have he:F p=(F p+Q p)-Q p:=by abel
  have ht:=norm_sub_le (F p+Q p) (Q p)
  rw [← he,hF] at ht
  linarith
lemma ZM5 {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hunit: ∀ p,‖F p‖ =1)
    {ε:ℝ} (hε:0 < ε):
    ∃ δ:ℝ,0 < δ∧ ∀ Q:M→ Space,ContMDiff pM sM ∞ Q→
      A.WB 1 1 δ Q→
      (∀ p,(1/2:ℝ)≤ ‖F p+Q p‖)∧
      A.WB 1 1 ε (zdr ∘ (F+Q)-F):=by
  classical
  have hlocal (i:A.centers): ∃ δ:ℝ,0 < δ∧ ∀ Q:M→ Space,
      ContMDiff pM sM ∞ Q→ A.WB 1 1 δ Q→
      (∀ p,(1/2:ℝ)≤ ‖F p+Q p‖)→
      WE.WB univ 1 1 ε
        (localize (i:M) (A.weight i) (zdr ∘ (F+Q)-F)):=by
    obtain ⟨W,hW,hw⟩:=zoH ((A.zjk i).pow 2)
      (A.zR2 i) 1
    obtain ⟨C,hC,hCbound⟩:=zoH (A.zcx i hF)
      (zjW (i:M) (A.outer_support i) F) 1
    obtain ⟨η,hη,hstab⟩:=ZPN (A.zay i F)
      (A.zcx i hF) C hC hCbound
      (div_pos hε (by positivity:0 < 2*(W+1)))
    obtain ⟨R,hR,hr⟩:=A.zrb (V:=Space) i 1
    refine ⟨η/(R+1),div_pos hη (by positivity),?_⟩
    intro Q hQ hb hnorm
    have hread:WE.WB univ 1 1 η (A.zay i Q):=by
      apply (hr Q 1 (η/(R+1)) zero_lt_one le_rfl (by positivity) hQ hb).mono_const
      have:R*(η/(R+1))≤ (R+1)*(η/(R+1)):=by gcongr; linarith
      have he:(R+1)*(η/(R+1))=η:=by field_simp
      rwa [he] at this
    have hc:=hstab (A.zay i Q) (A.zcx i hQ) hread
    rw [A.ZGE i F Q hunit hnorm]
    apply (hw.smul_real uniqueDiffOn_univ zero_le_one hW (by positivity)
      ((A.zjk i).pow 2).contDiffOn
      ((zpn.comp ((A.zcx i hF).add
        (A.zcx i hQ))).sub
        (zpn.comp (A.zcx i hF))).contDiffOn hc).mono_const
    have he:2*W*(ε/(2*(W+1)))≤ 2*(W+1)*(ε/(2*(W+1))):=by gcongr; linarith
    simpa only [pow_one,mul_div_cancel₀ ε (by positivity:2*(W+1)≠ 0)] using he
  choose d hd hdb using hlocal
  obtain ⟨δ₁,hδ₁,_,hδ₁i⟩:=zgo d hd
  let δ:=min (1/(2*((Fintype.card A.centers:ℝ)+1))) δ₁
  have hδ:0 < δ:=lt_min (by positivity) hδ₁
  have hδi (i:A.centers):δ≤ d i:=(min_le_right _ _).trans (hδ₁i i)
  refine ⟨δ,hδ,?_⟩
  intro Q hQ hb
  have hnorm: ∀ p,(1/2:ℝ)≤ ‖F p+Q p‖ :=by
    apply A.ZXQ hunit _ hb
    have hδ0:δ≤ 1/(2*((Fintype.card A.centers:ℝ)+1)):=min_le_left _ _
    have hh:=(le_div_iff₀ (by positivity:0 < 2*((Fintype.card A.centers:ℝ)+1))).mp hδ0
    have hn:0≤ (Fintype.card A.centers:ℝ):=by positivity
    nlinarith
  exact ⟨hnorm,fun i=>hdb i Q hQ (fun j=>(hb j).mono_const (hδi i)) hnorm⟩
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Metric
open scoped Topology
namespace SR
namespace FS
lemma Zyt {M:Type*} [TopologicalSpace M] [T2Space M]
    (P:Finset M) (e:P→ OpenPartialHomeomorph M Plane)
    (he: ∀ p,(p:M)∈ (e p).source) (U:P→ Set M)
    (hU: ∀ p,IsOpen (U p)) (hpU: ∀ p,(p:M)∈ U p)
    {η:ℝ} (hη:0 < η):
    ∃ r:P→ ℝ,(∀ p,0 < r p∧r p < η∧
      closedBall (e p p) (r p) ⊆ (e p).target ∩ (e p).symm ⁻¹' U p)∧
      Pairwise (fun p q=>Disjoint ((e p).symm '' closedBall (e p p) (r p))
        ((e q).symm '' closedBall (e q q) (r q))):=by
  classical
  obtain ⟨V,hV,hdisj⟩:=P.finite_toSet.t2_separation
  have hex (p:P): ∃ r:ℝ,0 < r∧r < η∧
      closedBall (e p p) r ⊆ (e p).target ∩ (e p).symm ⁻¹' (U p ∩ V p):=by
    have ho:=(e p).isOpen_inter_preimage_symm ((hU p).inter (hV p).2)
    have hp:e p p∈ (e p).target ∩ (e p).symm ⁻¹' (U p ∩ V p):=by
      refine ⟨(e p).map_source (he p),?_⟩
      change (e p).symm (e p p)∈ U p ∩ V p
      rw [(e p).left_inv (he p)]
      exact ⟨hpU p,(hV p).1⟩
    obtain ⟨r,hr,hrsub⟩:=nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hp)
    refine ⟨min r (η/2),lt_min hr (half_pos hη),?_,?_⟩
    · exact (min_le_right r (η/2)).trans_lt (half_lt_self hη)
    · exact (closedBall_subset_closedBall (min_le_left r (η/2))).trans hrsub
  choose r hr hrη hrsub using hex
  refine ⟨r,fun p=>⟨hr p,hrη p,?_⟩,?_⟩
  · intro x hx
    exact ⟨(hrsub p hx).1,(hrsub p hx).2.1⟩
  · intro p q hpq
    apply Set.disjoint_left.mpr
    rintro x ⟨y,hy,rfl⟩ ⟨z,hz,heq⟩
    have hpV:=(hrsub p hy).2.2
    have hqV:=(hrsub q hz).2.2
    exact Set.disjoint_left.mp (hdisj p.property q.property
      (fun hpq'=>hpq (Subtype.ext hpq'))) hpV (heq ▸ hqV)
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
public def zmI (p:M) (χ:M→ ℝ) (h:Plane→ Space):M→ Space:=
  restore p χ (h ∘ (EuclideanSpace.equiv (Fin 2) ℝ).symm)
lemma zWa (p:M) (χ:M→ ℝ) (h:Plane→ Space):
    zmI p χ h=(chartAt Plane p).source.indicator
      (fun x=>χ x • h (chartAt Plane p x)):=by
  funext x
  by_cases hx:x∈ (chartAt Plane p).source
  · simp [zmI,restore,chart,hx]
  · simp [zmI,restore,chart,hx]
lemma zWb [IsManifold pM ∞ M] (p:M) {χ:M→ ℝ}
    (hχ:ContMDiff pM 𝓘(ℝ) ∞ χ)
    (hχs:tsupport χ ⊆ (chartAt Plane p).source) {h:Plane→ Space}
    (hh:ContDiff ℝ ∞ h):ContMDiff pM sM ∞ (zmI p χ h):=by
  exact ze2 p hχ (by simpa only [chart_source] using hχs)
    (hh.comp (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff)
lemma zKH [T2Space M] (p:M) (χ:M→ ℝ) {h:Plane→ Space}
    {K:Set Plane} (hK:IsCompact K) (hKt:K ⊆ (chartAt Plane p).target)
    (hs:tsupport h ⊆ K):
    tsupport (zmI p χ h) ⊆ (chartAt Plane p).symm '' K:=by
  have hclosed:IsClosed ((chartAt Plane p).symm '' K):=
    (hK.image_of_continuousOn ((chartAt Plane p).continuousOn_symm.mono hKt)).isClosed
  apply closure_minimal _ hclosed
  intro x hx
  by_contra hn
  rw [zWa] at hx
  by_cases hxs:x∈ (chartAt Plane p).source
  · have hh:h (chartAt Plane p x)=0:=by
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      exact hn ⟨chartAt Plane p x,hs hmem,(chartAt Plane p).left_inv hxs⟩
    exact hx (by simp [indicator_of_mem hxs,hh])
  · exact hx (indicator_of_notMem hxs _)
lemma Zvg (p:M) (χ:M→ ℝ) (h:Plane→ Space)
    {x:Plane} (hx:x∈ (chartAt Plane p).target)
    (hχ:(fun y=>χ ((chartAt Plane p).symm y))=ᶠ[𝓝 x] (fun _=>(1:ℝ))):
    (fun y=>zmI p χ h ((chartAt Plane p).symm y))=ᶠ[𝓝 x] h:=by
  filter_upwards [(chartAt Plane p).open_target.mem_nhds hx,hχ] with y hy hχy
  rw [zWa,indicator_of_mem ((chartAt Plane p).map_target hy),
    hχy,one_smul,(chartAt Plane p).right_inv hy]
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zkD (i:A.centers) (F:M→ Space):Plane→ Space:=
  A.zay i F ∘ EuclideanSpace.equiv (Fin 2) ℝ
lemma zKG (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F):
    ContDiff ℝ ∞ (A.zkD i F):=
  (A.zcx i hF).comp (EuclideanSpace.equiv (Fin 2) ℝ).contDiff
omit [CompactSpace M] in
lemma Zve (i:A.centers) (F:M→ Space):
    A.zkD i F=(chartAt Plane (i:M)).target.indicator
      (fun x=>(A.outer i ((chartAt Plane (i:M)).symm x))^2 •
        F ((chartAt Plane (i:M)).symm x)):=by
  funext x
  by_cases hx:x∈ (chartAt Plane (i:M)).target
  · simp [zkD,zay,localize,chart,hx]
    rfl
  · simp [zkD,zay,localize,chart,hx]
omit [CompactSpace M] in
lemma Zbr (i:A.centers) {p:M} (hp:A.weight i p≠ 0):
    (fun y=>A.outer i ((chartAt Plane (i:M)).symm y))=ᶠ[𝓝 (chartAt Plane (i:M) p)]
      (fun _=>(1:ℝ)):=by
  have hps:p∈ (chartAt Plane (i:M)).source:=by
    simpa only [chart_source] using A.weight_support i (subset_tsupport _ hp)
  have hpt:=(chartAt Plane (i:M)).map_source hps
  have hc:ContinuousAt (fun y=>A.weight i ((chartAt Plane (i:M)).symm y))
      (chartAt Plane (i:M) p):=
    (A.weight_smooth i).continuous.continuousAt.comp
      (((chartAt Plane (i:M)).continuousOn_symm _ hpt).continuousAt
        ((chartAt Plane (i:M)).open_target.mem_nhds hpt))
  have hn: ∀ᶠ y in 𝓝 (chartAt Plane (i:M) p),
      A.weight i ((chartAt Plane (i:M)).symm y)≠ 0:=
    hc.eventually_ne (by simpa only [(chartAt Plane (i:M)).left_inv hps] using hp)
  exact hn.mono fun y hy=>A.outer_one i _ (subset_tsupport _ hy)
omit [CompactSpace M] in
lemma zKF (i:A.centers) (F:M→ Space) {p:M}
    (hp:A.weight i p≠ 0):
    A.zkD i F=ᶠ[𝓝 (chartAt Plane (i:M) p)]
      F ∘ (chartAt Plane (i:M)).symm:=by
  have hps:p∈ (chartAt Plane (i:M)).source:=by
    simpa only [chart_source] using A.weight_support i (subset_tsupport _ hp)
  filter_upwards [(chartAt Plane (i:M)).open_target.mem_nhds
    ((chartAt Plane (i:M)).map_source hps),A.Zbr i hp] with y hy ho
  rw [A.Zve,indicator_of_mem hy,ho,one_pow,one_smul]
  rfl
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Metric
open scoped ContDiff Topology
namespace SR
namespace zcR
public def zkW (B:Plane→L[ℝ] Plane→L[ℝ] Space) (p x:Plane):Space:=
  (- (1 / 2:ℝ)) • B (x-p) (x-p)
lemma ZMq (B:Plane→L[ℝ] Plane→L[ℝ] Space) (p:Plane):
    ContDiff ℝ ∞ (zkW B p):=by
  unfold zkW
  exact ((B.contDiff.comp (contDiff_id.sub contDiff_const)).clm_apply
    (contDiff_id.sub contDiff_const)).const_smul _
lemma zNU (B:Plane→L[ℝ] Plane→L[ℝ] Space)
    (hB: ∀ v w,B v w=B w v) (p x:Plane):
    fderiv ℝ (zkW B p) x= - B (x-p):=by
  have hd:=(B.hasFDerivAt_of_bilinear ((hasFDerivAt_id x).sub_const p)
    ((hasFDerivAt_id x).sub_const p)).const_smul (- (1 / 2:ℝ))
  change HasFDerivAt (zkW B p) _ x at hd
  rw [hd.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  change (- (1/2:ℝ)) • (B (x-p) v + B v (x-p))= -(B (x-p) v)
  rw [hB v (x-p)]
  module
lemma ZdC (B:Plane→L[ℝ] Plane→L[ℝ] Space)
    (hB: ∀ v w,B v w=B w v) (p x v w:Plane):
    fderiv ℝ (fderiv ℝ (zkW B p)) x v w= - B v w:=by
  have he:fderiv ℝ (zkW B p)=fun x=> -B (x-p):=
    funext (zNU B hB p)
  rw [he]
  have hd:=(B.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const p)).neg
  change HasFDerivAt (fun x=> -B (x-p)) _ x at hd
  rw [hd.fderiv]
  simp
public def zij (B:Plane→L[ℝ] Plane→L[ℝ] Space) (p:Plane)
    (χ:ContDiffBump p) (x:Plane):Space:=χ x • zkW B p x
lemma zKj (B:Plane→L[ℝ] Plane→L[ℝ] Space) (p:Plane)
    (χ:ContDiffBump p):ContDiff ℝ ∞ (zij B p χ):=
  χ.contDiff.smul (ZMq B p)
lemma zVq (B:Plane→L[ℝ] Plane→L[ℝ] Space) (p:Plane)
    (χ:ContDiffBump p):zij B p χ=ᶠ[𝓝 p] zkW B p:=by
  filter_upwards [χ.eventuallyEq_one] with x hx
  simp [zij,hx]
end zcR
end SR
end
section
open Set Filter Metric
open scoped ContDiff Topology
namespace SR
namespace zcR
public def zkd (F:Plane→ Space) (p:Plane):
    Plane→L[ℝ] Plane→L[ℝ] Space:=
  (ContinuousLinearMap.compL ℝ Plane Space Space (normalSpace F p).starProjection).comp
      (fderiv ℝ (fderiv ℝ F) p) +
    ((ContinuousLinearMap.smulRightL ℝ Plane Space).flip (F p)).comp
      (((innerSL ℝ).restrictScalars ℝ).bilinearComp (fderiv ℝ F p) (fderiv ℝ F p))
lemma ZSn (F:Plane→ Space) (p v w:Plane):
    zkd F p v w=zdk F p v w:=rfl
lemma zO6 {F:Plane→ Space} (hF:ContDiff ℝ ∞ F)
    (p v w:Plane):zdk F p v w=zdk F p w v:=by
  unfold zdk zdc
  rw [hF.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr (le_top:(2:ℕ∞)≤ ⊤)) v w,real_inner_comm]
lemma Zfm {F Q:Plane→ Space}
    (hF:ContDiff ℝ ∞ F) (hQ:ContDiff ℝ ∞ Q) (p v w:Plane):
    fderiv ℝ (fderiv ℝ (F+Q)) p v w=
      fderiv ℝ (fderiv ℝ F) p v w + fderiv ℝ (fderiv ℝ Q) p v w:=by
  have he:fderiv ℝ (F+Q)=fderiv ℝ F + fderiv ℝ Q:=by
    funext x
    exact fderiv_add (hF.differentiable (by simp) x) (hQ.differentiable (by simp) x)
  rw [he,fderiv_add
    ((hF.fderiv_right (m:= ∞) (by simp)).differentiable (by simp) p)
    ((hQ.fderiv_right (m:= ∞) (by simp)).differentiable (by simp) p)]
  rfl
end zcR
end SR
end
section
open scoped ContDiff
namespace SR
namespace zcR
lemma ZFU (F:Plane→ Space) (p:Plane):
    ‖zkd F p‖ ≤ ‖fderiv ℝ (fderiv ℝ F) p‖ +
      ‖fderiv ℝ F p‖^2 * ‖F p‖ :=by
  apply ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity)
  intro v w
  rw [ZSn,zdk]
  calc
    _≤ ‖zdc F p v w‖ +
        ‖inner ℝ (fderiv ℝ F p v) (fderiv ℝ F p w) • F p‖ :=norm_add_le _ _
    _≤ ‖fderiv ℝ (fderiv ℝ F) p v w‖ +
        (‖fderiv ℝ F p v‖ * ‖fderiv ℝ F p w‖) * ‖F p‖ :=by
      apply add_le_add
      · exact (normalSpace F p).norm_starProjection_apply_le _
      · rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
    _≤ ‖fderiv ℝ (fderiv ℝ F) p‖ * ‖v‖ * ‖w‖ +
        ((‖fderiv ℝ F p‖ * ‖v‖) * (‖fderiv ℝ F p‖ * ‖w‖)) * ‖F p‖ :=by
      apply add_le_add
      · exact ContinuousLinearMap.le_opNorm₂ _ _ _
      · gcongr
        · exact (fderiv ℝ F p).le_opNorm v
        · exact (fderiv ℝ F p).le_opNorm w
    _=(‖fderiv ℝ (fderiv ℝ F) p‖ + ‖fderiv ℝ F p‖^2 * ‖F p‖) * ‖v‖ * ‖w‖ :=by ring
lemma ZFV {F:Plane→ Space} {p:Plane}
    {C₁ C₂:ℝ} (h₁:‖fderiv ℝ F p‖ ≤ C₁) (h₂:‖fderiv ℝ (fderiv ℝ F) p‖ ≤ C₂)
    (hp:‖F p‖ =1):‖zkd F p‖ ≤ C₂+C₁^2:=by
  apply (ZFU F p).trans
  rw [hp,mul_one]
  gcongr
end zcR
end SR
end
section
open Set Manifold
open scoped ContDiff Topology Manifold BigOperators
namespace SR
namespace FS
open zcR
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zvd (i:A.centers) (F:M→ Space):
    HasCompactSupport (A.zkD i F):=
  (zjW (i:M) (A.outer_support i) F).comp_homeomorph
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph
lemma ZWp {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hunit: ∀ p,‖F p‖ =1):
    ∃ K:ℝ,0≤ K∧ ∀ (i:A.centers) (p:M),A.weight i p≠ 0→
      ‖zkd (A.zkD i F) (chartAt Plane (i:M) p)‖ ≤ K:=by
  classical
  have hb (i:A.centers): ∃ K:ℝ,0≤ K∧ ∀ p:M,A.weight i p≠ 0→
      ‖zkd (A.zkD i F) (chartAt Plane (i:M) p)‖ ≤ K:=by
    let f:=A.zkD i F
    have hf:=A.zKG i hF
    have hc:=A.Zvd i F
    have hd:=hf.fderiv_right (m:= ∞) (by simp)
    have hdd:=hd.fderiv_right (m:= ∞) (by simp)
    obtain ⟨C₁,h₁⟩:=hd.continuous.bounded_above_of_compact_support (hc.fderiv ℝ)
    obtain ⟨C₂,h₂⟩:=hdd.continuous.bounded_above_of_compact_support ((hc.fderiv ℝ).fderiv ℝ)
    have hC₁:0≤ C₁:=(norm_nonneg _).trans (h₁ 0)
    have hC₂:0≤ C₂:=(norm_nonneg _).trans (h₂ 0)
    refine ⟨C₂+C₁^2,by positivity,?_⟩
    intro p hp
    apply ZFV (h₁ _) (h₂ _)
    have he:=(A.zKF i F hp).eq_of_nhds
    have hps:p∈ (chartAt Plane (i:M)).source:=by
      simpa only [chart_source] using A.weight_support i (subset_tsupport _ hp)
    simp only [Function.comp_apply,(chartAt Plane (i:M)).left_inv hps] at he
    exact (congrArg norm he).trans (hunit p)
  choose K hK hb using hb
  refine ⟨∑ i,K i,Finset.sum_nonneg (fun i _=>hK i),?_⟩
  intro i p hp
  exact (hb i p hp).trans (Finset.single_le_sum (fun j _=>hK j) (Finset.mem_univ i))
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Metric
open scoped ContDiff Topology
namespace SR
namespace zcR
local instance Xqo:NormedAddCommGroup (Plane→L[ℝ] Space):=inferInstance
local instance Xqw:NormedSpace ℝ (Plane→L[ℝ] Space):=inferInstance
public abbrev ziD:=Plane→L[ℝ] Plane→L[ℝ] Space
local instance Xhx:NormedAddCommGroup ((Plane→L[ℝ] Space)→L[ℝ] Space):=inferInstance
local instance Xhy:NormedSpace ℝ ((Plane→L[ℝ] Space)→L[ℝ] Space):=inferInstance
local instance Xhu:NormedAddCommGroup (ziD→L[ℝ] (Plane→L[ℝ] Space)):=inferInstance
local instance Xhv:NormedSpace ℝ (ziD→L[ℝ] (Plane→L[ℝ] Space)):=inferInstance
local instance XGj:NormedAddCommGroup ziD:=inferInstance
local instance XGx:NormedSpace ℝ ziD:=inferInstance
local instance Xue:NormedAddCommGroup (ziD→L[ℝ] Space):=inferInstance
local instance Xum:NormedSpace ℝ (ziD→L[ℝ] Space):=inferInstance
public def zlG:ContDiffBump (0:Plane):=
  ⟨1/2,1,by norm_num,by norm_num⟩
public def zna (x:Plane):ziD→L[ℝ] Space:=
  ((- (1/2:ℝ)) * zlG x) •
    ((ContinuousLinearMap.apply ℝ Space x).comp
      (ContinuousLinearMap.apply ℝ (Plane→L[ℝ] Space) x))
lemma ZMs (x:Plane) (B:ziD):
    zna x B=zij B 0 zlG x:=by
  simp [zna,zij,zkW,smul_smul,mul_comm]
lemma ZdD:ContDiff ℝ ∞ zna:=by
  let ev₁:Plane→L[ℝ] ((Plane→L[ℝ] Space)→L[ℝ] Space):=ContinuousLinearMap.apply ℝ Space
  have h₁:ContDiff ℝ ∞ (fun x:Plane=>
      (ContinuousLinearMap.apply ℝ Space x:(Plane→L[ℝ] Space)→L[ℝ] Space)):=by
    exact ev₁.contDiff
  let ev₂:Plane→L[ℝ] (ziD→L[ℝ] (Plane→L[ℝ] Space)):=
    ContinuousLinearMap.apply ℝ (Plane→L[ℝ] Space)
  have h₂:ContDiff ℝ ∞ (fun x:Plane=>
      (ContinuousLinearMap.apply ℝ (Plane→L[ℝ] Space) x:ziD→L[ℝ] (Plane→L[ℝ] Space))):=by
    exact ev₂.contDiff
  exact (contDiff_const.mul zlG.contDiff).smul (h₁.clm_comp h₂)
lemma ZMt:HasCompactSupport zna:=by
  apply zlG.hasCompactSupport.of_isClosed_subset isClosed_closure
  apply closure_mono
  intro x hx
  contrapose! hx
  simp only [Function.mem_support,not_not] at hx ⊢
  simp [zna,hx]
lemma ZWb: ∃ C:ℝ,0≤ C∧
    ∀ B:ziD,∀ j≤ 2,∀ x:Plane,
      ‖iteratedFDeriv ℝ j (zij B 0 zlG) x‖ ≤ C*‖B‖ :=by
  have hb_ex: ∀ j:ℕ,∃ C:ℝ,0≤ C∧ ∀ x:Plane,
      ‖iteratedFDeriv ℝ j zna x‖ ≤ C:=fun j=>by
    have hcont:Continuous (fun x=>‖iteratedFDeriv ℝ j zna x‖):=
      (ZdD.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).norm
    obtain ⟨M,hM⟩:=ZMt.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M 0,le_max_right _ _,fun x=> ?_⟩
    by_cases hx:x∈ tsupport zna
    · have hm:=hM x hx
      rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at hm
      exact hm.trans (le_max_left _ _)
    · have hzero:iteratedFDeriv ℝ j zna x=0:=by
        have he:=(notMem_tsupport_iff_eventuallyEq.mp hx).iteratedFDeriv ℝ j
        exact he.eq_of_nhds.trans (by simp [iteratedFDeriv_zero])
      rw [hzero,norm_zero]; exact le_max_right _ _
  choose Cj hCj hbj using hb_ex
  have ⟨C,hC,hb⟩: ∃ C:ℝ,0≤ C∧ ∀ j≤ 2,∀ x:Plane,
      ‖iteratedFDeriv ℝ j zna x‖ ≤ C:=
    ⟨∑ j∈ Finset.range 3,Cj j,Finset.sum_nonneg (fun j _=>hCj j),fun j hj x=>
      (hbj j x).trans (Finset.single_le_sum (fun k _=>hCj k) (Finset.mem_range.mpr (by omega)))⟩
  refine ⟨C,hC,?_⟩
  intro B j hj x
  have he:zij B 0 zlG=fun y=>zna y B:=by
    funext y
    exact (ZMs y B).symm
  rw [he]
  calc
    _≤ ‖B‖*‖iteratedFDeriv ℝ j zna x‖ :=
      norm_iteratedFDeriv_clm_apply_const ZdD.contDiffAt (WithTop.coe_le_coe.mpr le_top)
    _≤ ‖B‖*C:=mul_le_mul_of_nonneg_left (hb j hj x) (norm_nonneg _)
    _=C*‖B‖ :=mul_comm _ _
public def zh7 (B:ziD) (p:Plane) (r:ℝ) (x:Plane):Space:=
  r^2 • zij B 0 zlG (r⁻¹ • (x-p))
lemma zxH (B:ziD) (p:Plane) (r:ℝ):
    ContDiff ℝ ∞ (zh7 B p r):=
  ((zKj B 0 zlG).comp
    ((contDiff_id.sub contDiff_const).const_smul r⁻¹)).const_smul (r^2)
lemma ZQd (B:ziD) (p:Plane) {r:ℝ} (hr:0 < r):
    zh7 B p r=ᶠ[𝓝 p] zkW B p:=by
  have hc:Continuous (fun x:Plane=>r⁻¹ • (x-p)):=by fun_prop
  have ht:Tendsto (fun x:Plane=>r⁻¹ • (x-p)) (𝓝 p) (𝓝 0):=by
    simpa only [sub_self,smul_zero] using hc.continuousAt.tendsto (x:=p)
  have he:=(zVq B 0 zlG).comp_tendsto ht
  filter_upwards [he] with x hx
  simp only [Function.comp_apply] at hx
  unfold zh7
  rw [hx]
  simp only [zkW,sub_zero,map_smul,smul_apply,smul_smul]
  congr 1
  field_simp [hr.ne']
lemma zGA (B:ziD) (p:Plane) {r:ℝ} (hr:0 < r):
    tsupport (zh7 B p r) ⊆ closedBall p r:=by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra hball
  have hn:r≤ ‖x-p‖ :=(not_le.mp (by simpa only [mem_closedBall_iff_norm] using hball)).le
  have hd:1≤ dist (r⁻¹ • (x-p)) 0:=by
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr]
    simpa only [div_eq_inv_mul] using (one_le_div hr).mpr hn
  have hz:=zlG.zero_of_le_dist hd
  simp [zh7,zij,hz] at hx
lemma ZQe (B:ziD) (p:Plane) {r:ℝ}
    (hr:0 < r) (j:ℕ) (x:Plane):
    r^j * ‖iteratedFDeriv ℝ j (zh7 B p r) x‖ =
      r^2 * ‖iteratedFDeriv ℝ j (zij B 0 zlG)
        (r⁻¹ • (x-p))‖ :=by
  have hs:=zKj B 0 zlG
  have hc:ContDiff ℝ ∞ (fun x:Plane=>
      zij B 0 zlG (r⁻¹ • (x-p))):=
    hs.comp ((contDiff_id.sub contDiff_const).const_smul r⁻¹)
  unfold zh7
  rw [iteratedFDeriv_const_smul_apply' (hc.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt]
  rw [iteratedFDeriv_comp_sub (f:=fun y=>zij B 0 zlG (r⁻¹ • y)) j p x]
  rw [congrFun (iteratedFDeriv_comp_const_smul r⁻¹ (hs.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top))) (x-p)]
  rw [norm_smul,norm_smul]
  simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg r),abs_pow,abs_inv,abs_of_pos hr,
    inv_pow]
  field_simp [hr.ne']
lemma ZWn: ∃ C:ℝ,0≤ C∧
    ∀ (B:ziD) (p:Plane) (r:ℝ),0 < r→ ∀ j≤ 2,∀ x:Plane,
      r^j * ‖iteratedFDeriv ℝ j (zh7 B p r) x‖ ≤ C*‖B‖*r^2:=by
  obtain ⟨C,hC,hb⟩:=ZWb
  refine ⟨C,hC,?_⟩
  intro B p r hr j hj x
  rw [ZQe B p hr]
  nlinarith [hb B j hj (r⁻¹ • (x-p))]
end zcR
end SR
end
section
open Set Filter Metric
open scoped ContDiff Topology BigOperators
namespace SR
namespace zcR
variable {E V:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma ZuF {ι:Type*} [DecidableEq ι] (s:Finset ι)
    (q:ι→ E→ V) (hq: ∀ i∈ s,ContDiff ℝ ∞ (q i))
    (hdisj:(↑s:Set ι).Pairwise fun i j=>Disjoint (tsupport (q i)) (tsupport (q j)))
    {C:ℝ} (hC:0≤ C) (j:ℕ)
    (hb: ∀ i∈ s,∀ x,‖iteratedFDeriv ℝ j (q i) x‖ ≤ C) (x:E):
    ‖iteratedFDeriv ℝ j (fun x=> ∑ i∈ s,q i x) x‖ ≤ C:=by
  rw [iteratedFDeriv_fun_sum_apply (fun i hi=>((hq i hi).of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt)]
  have hz (i:ι) (hx:x ∉ tsupport (q i)):iteratedFDeriv ℝ j (q i) x=0:=by
    by_contra hn
    exact hx (tsupport_iteratedFDeriv_subset j (subset_closure hn))
  by_cases hex: ∃ i∈ s,x∈ tsupport (q i)
  · obtain ⟨i,hi,hxi⟩:=hex
    have hzero: ∀ k∈ s,k≠ i→ iteratedFDeriv ℝ j (q k) x=0:=by
      intro k hk hki
      apply hz k
      exact fun hxk=>Set.disjoint_left.mp (hdisj hk hi hki) hxk hxi
    rw [Finset.sum_eq_single i hzero (by simp [hi])]
    exact hb i hi x
  · have hzero: ∀ i∈ s,iteratedFDeriv ℝ j (q i) x=0:=by
      intro i hi
      exact hz i (fun hxi=>hex ⟨i,hi,hxi⟩)
    rw [Finset.sum_eq_zero hzero,norm_zero]
    exact hC
lemma ZuG {ι:Type*} [DecidableEq ι] (s:Finset ι)
    (q:ι→ E→ V) (hq: ∀ i∈ s,ContDiff ℝ ∞ (q i))
    (hdisj:(↑s:Set ι).Pairwise fun i j=>Disjoint (tsupport (q i)) (tsupport (q j)))
    {C:ℝ} (hC:0≤ C) {m:ℕ}
    (hb: ∀ i∈ s,WE.WB univ 1 m C (q i)):
    WE.WB univ 1 m C (fun x=> ∑ i∈ s,q i x):=by
  intro j hj x hx
  simp only [one_pow,one_mul,iteratedFDerivWithin_univ]
  apply ZuF s q hq hdisj hC j
  intro i hi y
  simpa only [one_pow,one_mul,iteratedFDerivWithin_univ] using hb i hi j hj y (mem_univ y)
end zcR
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zVS {ι:Type*} [DecidableEq ι] (s:Finset ι)
    (q:ι→ M→ Space) (hq: ∀ i∈ s,ContMDiff pM sM ∞ (q i))
    (hdisj:(↑s:Set ι).Pairwise fun i j=>Disjoint (tsupport (q i)) (tsupport (q j)))
    {C:ℝ} (hC:0≤ C) {m:ℕ}
    (hb: ∀ i∈ s,A.WB 1 m C (q i)):
    A.WB 1 m C (∑ i∈ s,q i):=by
  intro a
  rw [zul]
  have hloc:(↑s:Set ι).Pairwise fun i j=>
      Disjoint (tsupport (localize (a:M) (A.weight a) (q i)))
        (tsupport (localize (a:M) (A.weight a) (q j))):=by
    intro i hi j hj hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨p,⟨hp,hpi⟩,hpx⟩:=zsi (a:M) (A.weight_support a) (q i) hxi
    obtain ⟨r,⟨hr,hrj⟩,hrx⟩:=zsi (a:M) (A.weight_support a) (q j) hxj
    have hpr:p=r:=(chart (a:M)).injOn (A.weight_support a hp)
      (A.weight_support a hr) (hpx.trans hrx.symm)
    exact Set.disjoint_left.mp (hdisj hi hj hij) hpi (hpr.symm ▸ hrj)
  exact zcR.ZuG s
    (fun i=>localize (a:M) (A.weight a) (q i))
    (fun i hi=>zdf (a:M) (A.weight_smooth a) (A.weight_support a) (hq i hi))
    hloc hC (fun i hi=>hb i hi a)
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace zcR
lemma zN0 {F:Plane→ Space} (hF:ContDiff ℝ ∞ F)
    {p:Plane} (hunit: ∀ᶠ x in 𝓝 p,‖F x‖ =1) (v:Plane):
    inner ℝ (F p) (fderiv ℝ F p v)=0:=by
  have he:(fun y=>inner ℝ (F y) (F y))=ᶠ[𝓝 p] (fun _=>(1:ℝ)):=by
    filter_upwards [hunit] with y hy
    rw [real_inner_self_eq_norm_sq,hy]
    norm_num
  have hh:=congrArg (fun A:Plane→L[ℝ] ℝ=>A v) he.fderiv_eq
  rw [fderiv_inner_apply ℝ (hF.differentiable (by simp) p)
    (hF.differentiable (by simp) p)] at hh
  simp only [fderiv_const_apply,zero_apply,real_inner_comm (F p)] at hh
  linarith
lemma ZNb {F:Plane→ Space} (hF:ContDiff ℝ ∞ F)
    {p:Plane} (hunit: ∀ᶠ x in 𝓝 p,‖F x‖ =1) (v w:Plane):
    inner ℝ (F p) (fderiv ℝ (fderiv ℝ F) p v w)=
      -inner ℝ (fderiv ℝ F p v) (fderiv ℝ F p w):=by
  have he:(fun y=>inner ℝ (F y) (fderiv ℝ F y w))=ᶠ[𝓝 p]
      (fun _=>(0:ℝ)):=by
    filter_upwards [eventually_eventually_nhds.mpr hunit] with y hy
    exact zN0 hF hy w
  have hh:=congrArg (fun A:Plane→L[ℝ] ℝ=>A v) he.fderiv_eq
  have hD:=(hF.fderiv_right (m:= ∞) (by simp)).differentiable (by simp) p
  rw [fderiv_inner_apply ℝ (hF.differentiable (by simp) p)
    (hD.clm_apply (differentiableAt_const w)),derivative_apply hF] at hh
  simp only [fderiv_const_apply,zero_apply] at hh
  linarith
lemma ZdQ {F:Plane→ Space} (hF:ContDiff ℝ ∞ F)
    {p:Plane} (hunit: ∀ᶠ x in 𝓝 p,‖F x‖ =1):
    F p∈ normalSpace F p:=by
  rw [normalSpace,Submodule.mem_orthogonal]
  rintro _ ⟨v,rfl⟩
  change inner ℝ (fderiv ℝ F p v) (F p)=0
  rw [real_inner_comm]
  exact zN0 hF hunit v
lemma ZSp {F:Plane→ Space} (hF:ContDiff ℝ ∞ F)
    {p:Plane} (hunit: ∀ᶠ x in 𝓝 p,‖F x‖ =1) (v w:Plane):
    zdk F p v w∈ normalSpace F p:=by
  exact Submodule.add_mem _ (Submodule.starProjection_apply_mem _ _)
    (Submodule.smul_mem _ _ (ZdQ hF hunit))
lemma ZSr {F:Plane→ Space}
    (hF:ContDiff ℝ ∞ F) {p:Plane} (hunit: ∀ᶠ x in 𝓝 p,‖F x‖ =1)
    (v w:Plane):inner ℝ (zdk F p v w) (F p)=0:=by
  have hp:‖F p‖ =1:=Filter.EventuallyEq.eq_of_nhds hunit
  have hnorm:inner ℝ (F p) (F p)=1:=by rw [real_inner_self_eq_norm_sq,hp]; norm_num
  rw [zdk,inner_add_left,real_inner_smul_left,hnorm,mul_one,
    zdc,Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (ZdQ hF hunit),
    real_inner_comm,ZNb hF hunit]
  exact neg_add_cancel _
end zcR
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace zcR
lemma Zba {F Q:Plane→ Space}
    (hF:ContDiff ℝ ∞ F) (hQ:ContDiff ℝ ∞ Q) {p:Plane}
    (hunit: ∀ᶠ x in 𝓝 p,‖F x‖ =1)
    (hq0:Q p=0) (hq1:fderiv ℝ Q p=0)
    (hq2: ∀ v w,fderiv ℝ (fderiv ℝ Q) p v w= -zdk F p v w):
    let G:=zdr ∘ (F+Q)
    G p=F p∧fderiv ℝ G p=fderiv ℝ F p∧
      ∀ v w,zdk G p v w=0:=by
  let H:=F+Q
  let G:=zdr ∘ H
  have hp:‖F p‖ =1:=Filter.EventuallyEq.eq_of_nhds hunit
  have hH:ContDiff ℝ ∞ H:=hF.add hQ
  have hH0:H p=F p:=by change F p + Q p=F p; rw [hq0,add_zero]
  have hH1:fderiv ℝ H p=fderiv ℝ F p:=by
    rw [show H=F+Q from rfl,fderiv_add (hF.differentiable (by simp) p)
      (hQ.differentiable (by simp) p),hq1,add_zero]
  have hn:F p≠ 0:=by intro hz; simp [hz] at hp
  have hG0:G p=F p:=by simp [G,Function.comp_apply,hH0,zdr,hp]
  have hG1:fderiv ℝ G p=fderiv ℝ F p:=by
    apply ContinuousLinearMap.ext
    intro v
    rw [show G=zdr ∘ H from rfl,
      fderiv_comp p ((zBa (by rw [hH0]; exact hn)).differentiableAt
        (by simp)) (hH.differentiable (by simp) p)]
    simp only [ContinuousLinearMap.comp_apply,hH0,hH1,
      zNY hp,zN0 hF hunit,zero_smul,sub_zero]
  have hN:normalSpace G p=normalSpace F p:=by unfold normalSpace; rw [hG1]
  have hrad:zdr ∘ F=ᶠ[𝓝 p] F:=by
    filter_upwards [hunit] with x hx
    simp [zdr,Function.comp_apply,hx]
  have hG2 (v w:Plane):fderiv ℝ (fderiv ℝ G) p v w=
      fderiv ℝ (fderiv ℝ F) p v w - zdk F p v w:=by
    have hd:=ZdP hF hH p v w hp hH0 hH1
    rw [hrad.fderiv.fderiv_eq,Zfm hF hQ,hq2] at hd
    have hc:fderiv ℝ (fderiv ℝ F) p v w + -zdk F p v w -
        fderiv ℝ (fderiv ℝ F) p v w= -zdk F p v w:=by abel
    have ho:inner ℝ (F p) (zdk F p v w)=0:=by
      rw [real_inner_comm]
      exact ZSr hF hunit v w
    rw [hc,inner_neg_right,ho,neg_zero,zero_smul,sub_zero] at hd
    exact sub_eq_iff_eq_add.mp hd |>.trans (by abel)
  refine ⟨hG0,hG1,?_⟩
  intro v w
  change (normalSpace G p).starProjection (fderiv ℝ (fderiv ℝ G) p v w) +
    inner ℝ (fderiv ℝ G p v) (fderiv ℝ G p w) • G p=0
  simp only [hN,hG2,map_sub,hG1,hG0]
  rw [Submodule.starProjection_eq_self_iff.mpr (ZSp hF hunit v w)]
  change zdc F p v w - zdk F p v w + _=0
  unfold zdk
  abel
end zcR
end SR
end
section
open Set Filter Metric
open scoped ContDiff Topology BigOperators
namespace SR
namespace zcR
lemma zK9 {E V ι:Type*}
    [TopologicalSpace E] [AddCommMonoid V] [DecidableEq ι]
    (s:Finset ι) (q:ι→ E→ V) (K:ι→ Set E)
    (hs: ∀ i∈ s,tsupport (q i) ⊆ K i)
    (hdisj:(↑s:Set ι).Pairwise fun i j=>Disjoint (K i) (K j))
    {i:ι} (hi:i∈ s) {p:E} (hp:p∈ K i):
    (fun x=> ∑ j∈ s,q j x)=ᶠ[𝓝 p] q i:=by
  have he: ∀ᶠ x in 𝓝 p,∀ j∈ s,j≠ i→ q j x=0:=by
    apply (eventually_all_finset s).mpr
    intro j hj
    by_cases hji:j=i
    · exact Filter.Eventually.of_forall fun _ hn=>False.elim (hn hji)
    · have hnot:p ∉ tsupport (q j):=by
        intro hq
        exact Set.disjoint_left.mp (hdisj hj hi hji) (hs j hj hq) hp
      exact (notMem_tsupport_iff_eventuallyEq.mp hnot).mono (fun _ hx _=>hx)
  filter_upwards [he] with x hx
  exact Finset.sum_eq_single i (fun j hj hji=>hx j hj hji) (by simp [hi])
lemma Zfj (B:ziD) (hB: ∀ v w,B v w=B w v)
    (p:Plane) {r:ℝ} (hr:0 < r):
    zh7 B p r p=0∧
      fderiv ℝ (zh7 B p r) p=0∧
      ∀ v w,fderiv ℝ (fderiv ℝ (zh7 B p r)) p v w= -B v w:=by
  have he:=ZQd B p hr
  refine ⟨?_,?_,?_⟩
  · rw [he.eq_of_nhds]
    simp [zkW]
  · rw [he.fderiv_eq,zNU B hB]
    simp
  · intro v w
    rw [he.fderiv.fderiv_eq,ZdC B hB]
end zcR
end SR
end
section
open Set Filter Metric Manifold
open scoped ContDiff Topology Manifold BigOperators
namespace SR
namespace zcR
lemma Zgv {F G:Plane→ Space} {p:Plane}
    (h:F=ᶠ[𝓝 p] G) (v w:Plane):
    zdk F p v w=zdk G p v w:=by
  simp only [zdk,zdc,normalSpace,h.eq_of_nhds,h.fderiv_eq,
    h.fderiv.fderiv_eq]
end zcR
end SR
namespace SR
namespace FS
open zcR
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zqa (P:Finset M) (c:P→ A.centers) (r:P→ ℝ)
    (F:M→ Space):M→ Space:=fun x=> ∑ p:P,
  zmI (c p:M) (A.outer (c p))
    (zh7 (zkd (A.zkD (c p) F)
      (chartAt Plane (c p:M) p)) (chartAt Plane (c p:M) p) (r p)) x
omit [CompactSpace M] [T2Space M] in
lemma ZxT (P:Finset M) (c:P→ A.centers) (r:P→ ℝ)
    (F:M→ Space):
    ContMDiff pM sM ∞ (A.zqa P c r F):=by
  apply ContMDiff.sum
  intro p _
  exact zWb _ (A.outer_smooth _) (by simpa only [chart_source]
    using (A.outer_support (c p))) (zxH _ _ _)
omit [CompactSpace M] in
lemma ZxR (P:Finset M) (c:P→ A.centers) (r:P→ ℝ)
    (F:M→ Space) (hc: ∀ p,A.weight (c p) p≠ 0) (hr: ∀ p,0 < r p)
    (hball: ∀ p,closedBall (chartAt Plane (c p:M) p) (r p) ⊆
      (chartAt Plane (c p:M)).target)
    (hdisj:Pairwise fun p q:P=>
      Disjoint ((chartAt Plane (c p:M)).symm '' closedBall (chartAt Plane (c p:M) p) (r p))
        ((chartAt Plane (c q:M)).symm '' closedBall (chartAt Plane (c q:M) q) (r q)))
    (p:P):
    (fun y=>A.zqa P c r F ((chartAt Plane (c p:M)).symm y))
      =ᶠ[𝓝 (chartAt Plane (c p:M) p)]
      zh7 (zkd (A.zkD (c p) F)
        (chartAt Plane (c p:M) p)) (chartAt Plane (c p:M) p) (r p):=by
  classical
  let q (p:P):=zh7
    (zkd (A.zkD (c p) F) (chartAt Plane (c p:M) p))
    (chartAt Plane (c p:M) p) (r p)
  let Q (p:P):=zmI (c p:M) (A.outer (c p)) (q p)
  let K (p:P):=(chartAt Plane (c p:M)).symm ''
    closedBall (chartAt Plane (c p:M) p) (r p)
  have hps:(p:M)∈ (chartAt Plane (c p:M)).source:=by
    simpa only [chart_source] using A.weight_support (c p) (subset_tsupport _ (hc p))
  have hpt:=(chartAt Plane (c p:M)).map_source hps
  have hpK:(p:M)∈ K p:=⟨chartAt Plane (c p:M) p,
    mem_closedBall_self (hr p).le,(chartAt Plane (c p:M)).left_inv hps⟩
  have he:A.zqa P c r F=ᶠ[𝓝 (p:M)] Q p:=
    zK9 Finset.univ Q K
      (fun q _=>zKH _ _ (isCompact_closedBall _ _) (hball q)
        (zGA _ _ (hr q)))
      (fun p _ q _ hpq=>hdisj hpq) (Finset.mem_univ p) hpK
  have ht:Tendsto (chartAt Plane (c p:M)).symm (𝓝 (chartAt Plane (c p:M) p))
      (𝓝 (p:M)):=by
    have hh:=((chartAt Plane (c p:M)).continuousOn_symm _ hpt).continuousAt
      ((chartAt Plane (c p:M)).open_target.mem_nhds hpt)
    simpa only [(chartAt Plane (c p:M)).left_inv hps] using hh.tendsto
  exact (he.comp_tendsto ht).trans
    (Zvg _ _ _ hpt (A.Zbr (c p) (hc p)))
lemma ZxS (P:Finset M) (c:P→ A.centers) (r:P→ ℝ)
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
    (hunit: ∀ p,‖F p‖ =1) (hc: ∀ p,A.weight (c p) p≠ 0) (hr: ∀ p,0 < r p)
    (hball: ∀ p,closedBall (chartAt Plane (c p:M) p) (r p) ⊆
      (chartAt Plane (c p:M)).target)
    (hdisj:Pairwise fun p q:P=>
      Disjoint ((chartAt Plane (c p:M)).symm '' closedBall (chartAt Plane (c p:M) p) (r p))
        ((chartAt Plane (c q:M)).symm '' closedBall (chartAt Plane (c q:M) q) (r q))):
    let G:=zdr ∘ (F + A.zqa P c r F)
    ∀ p:P,G p=F p∧
      fderiv ℝ (G ∘ (chartAt Plane (c p:M)).symm) (chartAt Plane (c p:M) p)=
        fderiv ℝ (F ∘ (chartAt Plane (c p:M)).symm) (chartAt Plane (c p:M) p)∧
      ∀ v w,zdk (G ∘ (chartAt Plane (c p:M)).symm)
        (chartAt Plane (c p:M) p) v w=0:=by
  intro G p
  let x:=chartAt Plane (c p:M) p
  let f:=A.zkD (c p) F
  let q:=zh7 (zkd f x) x (r p)
  have hf:=A.zKG (c p) hF
  have he:=A.zKF (c p) F (hc p)
  have hu: ∀ᶠ y in 𝓝 x,‖f y‖ =1:=
    he.mono fun y hy=>(congrArg norm hy).trans (hunit _)
  obtain ⟨hq0,hq1,hq2⟩:=Zfj (zkd f x)
    (fun v w=>zO6 hf x v w) x (hr p)
  obtain ⟨hg0,hg1,hg2⟩:=Zba hf
    (zxH _ _ _) hu hq0 hq1 hq2
  have hq:=A.ZxR P c r F hc hr hball hdisj p
  have hg:G ∘ (chartAt Plane (c p:M)).symm=ᶠ[𝓝 x] zdr ∘ (f+q):=by
    filter_upwards [he,hq] with y hy hqy
    change zdr (F ((chartAt Plane (c p:M)).symm y) +
      A.zqa P c r F ((chartAt Plane (c p:M)).symm y))=_
    simp only [Function.comp_apply] at hy
    rw [← hy,hqy]
    rfl
  have hps:(p:M)∈ (chartAt Plane (c p:M)).source:=by
    simpa only [chart_source] using A.weight_support (c p) (subset_tsupport _ (hc p))
  refine ⟨?_,hg.fderiv_eq.trans (hg1.trans he.fderiv_eq),?_⟩
  · have hv:=hg.eq_of_nhds.trans (hg0.trans he.eq_of_nhds)
    simpa only [Function.comp_apply,x,(chartAt Plane (c p:M)).left_inv hps] using hv
  · intro v w
    exact (Zgv hg v w).trans (hg2 v w)
end SmoothingAtlas
end FS
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zcR
lemma ZQl (K:ℝ) (hK:0≤ K):
    ∃ D:ℝ,0≤ D∧ ∀ (B:ziD),‖B‖ ≤ K→
      ∀ (p:Plane) (r:ℝ),0 < r→ r≤ 1→
        WE.WB univ 1 1 (D*r) (zh7 B p r)∧
        WE.WB univ 1 2 D (zh7 B p r):=by
  obtain ⟨C,hC,hb⟩:=ZWn
  let D:=C*K
  have hD:0≤ D:=mul_nonneg hC hK
  refine ⟨D,hD,?_⟩
  intro B hB p r hr hr1
  have hCK:C*‖B‖ ≤ D:=mul_le_mul_of_nonneg_left hB hC
  have hbound (j:ℕ) (hj:j≤ 2) (x:Plane):
      r^j * ‖iteratedFDeriv ℝ j (zh7 B p r) x‖ ≤ D*r^2:=by
    exact (hb B p r hr j hj x).trans (mul_le_mul_of_nonneg_right hCK (sq_nonneg r))
  have hr2:0 < r^2:=sq_pos_of_pos hr
  have hrr:r^2≤ r:=by nlinarith
  constructor
  · intro j hj x hx
    rw [iteratedFDerivWithin_univ]
    simp only [one_pow,one_mul]
    have hh:=hbound j (by omega) x
    interval_cases j
    · simp only [pow_zero,one_mul] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left hrr hD)
    · simp only [pow_one] at hh
      nlinarith
  · intro j hj x hx
    rw [iteratedFDerivWithin_univ]
    simp only [one_pow,one_mul]
    have hh:=hbound j hj x
    interval_cases j
    · simp only [pow_zero,one_mul] at hh
      exact hh.trans (by nlinarith [mul_nonneg hD (by nlinarith:0≤ 1-r^2)])
    · simp only [pow_one] at hh
      nlinarith [mul_nonneg hD (by linarith:0≤ 1-r)]
    · nlinarith
end zcR
end SR
end
section
open Set Manifold
open scoped ContDiff Topology Manifold BigOperators
namespace SR
namespace FS
open WE
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZfM (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (i:A.centers) (f:Plane→ Space) (C:ℝ),
      0≤ C→ ContDiff ℝ ∞ f→ WE.WB univ 1 m C f→
      A.WB 1 m (D*C) (zmI (i:M) (A.outer i) f):=by
  classical
  let e:=(EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap
  let K:ℝ:=max 1 ‖e‖ ^ m
  have hK:0≤ K:=pow_nonneg (le_max_of_le_left zero_le_one) _
  obtain ⟨D,hD,hd⟩:=A.zxB (V:=Space) m
  refine ⟨D*K,mul_nonneg hD hK,?_⟩
  intro i f C hC hf hb
  have he:WE.WB univ 1 m (K*C) (f ∘ e):=by
    intro j hj x hx
    rw [iteratedFDerivWithin_univ,e.iteratedFDeriv_comp_right hf x (by first | simp | exact WithTop.coe_le_coe.mpr le_top)]
    simp only [one_pow,one_mul]
    have hnorm:=(iteratedFDeriv ℝ j f (e x)).norm_compContinuousLinearMap_le
      (fun _=>e)
    have hp:‖e‖^j≤ K:=by
      exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 ‖e‖) _).trans
        (pow_le_pow_right₀ (le_max_left 1 ‖e‖) hj)
    have hv:=hb j hj (e x) (mem_univ _)
    simp only [iteratedFDerivWithin_univ,one_pow,one_mul] at hv
    calc
      _≤ ‖iteratedFDeriv ℝ j f (e x)‖ * ∏ _:Fin j,‖e‖ :=hnorm
      _=‖iteratedFDeriv ℝ j f (e x)‖ * ‖e‖^j:=by simp
      _≤ C*K:=mul_le_mul hv hp (pow_nonneg (norm_nonneg _) _) hC
      _=K*C:=mul_comm _ _
  have hr:=hd (fun k=>if k=i then f ∘ e else 0) 1 (K*C)
    zero_lt_one le_rfl (mul_nonneg hK hC)
    (fun k=>by split_ifs; exact hf.comp e.contDiff; exact contDiff_const)
    (fun k=>by split_ifs; exact he; exact (zdF univ 1 m).mono_const (mul_nonneg hK hC))
  have heq:(∑ k:A.centers,restore (k:M) (A.outer k)
      (if k=i then f ∘ e else 0))=zmI (i:M) (A.outer i) f:=by
    funext p
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · simp [zmI,e]
    · intro j _ hji
      simp [hji,restore]
    · simp
  rw [heq] at hr
  simpa only [mul_assoc] using hr
end SmoothingAtlas
end FS
end SR
end
section
open Set Metric Manifold
open scoped ContDiff Topology Manifold BigOperators
namespace SR
namespace FS
open zcR
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZyE {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hunit: ∀ p,‖F p‖ =1):
    ∃ D:ℝ,0≤ D∧ ∀ (P:Finset M) (c:P→ A.centers) (r:P→ ℝ) (η:ℝ),
      0 < η→ η≤ 1→ (∀ p,A.weight (c p) p≠ 0)→
      (∀ p,0 < r p∧r p≤ η)→
      (∀ p,closedBall (chartAt Plane (c p:M) p) (r p) ⊆ (chartAt Plane (c p:M)).target)→
      (Pairwise fun p q:P=>Disjoint
        ((chartAt Plane (c p:M)).symm '' closedBall (chartAt Plane (c p:M) p) (r p))
        ((chartAt Plane (c q:M)).symm '' closedBall (chartAt Plane (c q:M) q) (r q)))→
      A.WB 1 1 (D*η) (A.zqa P c r F)∧
      A.WB 1 2 D (A.zqa P c r F):=by
  classical
  obtain ⟨K,hK,hKB⟩:=A.ZWp hF hunit
  obtain ⟨C,hC,hCB⟩:=ZQl K hK
  obtain ⟨D₁,hD₁,h₁⟩:=A.ZfM 1
  obtain ⟨D₂,hD₂,h₂⟩:=A.ZfM 2
  refine ⟨(D₁+D₂)*C,by positivity,?_⟩
  intro P c r η hη hη1 hc hr ht hd
  let q (p:P):=zh7
    (zkd (A.zkD (c p) F) (chartAt Plane (c p:M) p))
    (chartAt Plane (c p:M) p) (r p)
  let Q (p:P):=zmI (c p:M) (A.outer (c p)) (q p)
  have hQs (p:P):ContMDiff pM sM ∞ (Q p):=
    zWb _ (A.outer_smooth _) (by simpa only [chart_source]
      using (A.outer_support (c p))) (zxH _ _ _)
  have hQd:(↑(Finset.univ:Finset P):Set P).Pairwise
      fun p q=>Disjoint (tsupport (Q p)) (tsupport (Q q)):=by
    intro p _ q _ hpq
    exact (hd hpq).mono
      (zKH _ _ (isCompact_closedBall _ _) (ht p)
        (zGA _ _ (hr p).1))
      (zKH _ _ (isCompact_closedBall _ _) (ht q)
        (zGA _ _ (hr q).1))
  have hbud (p:P):=hCB _ (hKB (c p) p (hc p)) (chartAt Plane (c p:M) p) (r p) (hr p).1 ((hr p).2.trans hη1)
  have hsum:A.zqa P c r F= ∑ p:P,Q p:=by
    funext x
    simp only [Finset.sum_apply]
    rfl
  rw [hsum]
  constructor
  · apply A.zVS Finset.univ Q (fun p _=>hQs p) hQd
      (mul_nonneg (mul_nonneg (add_nonneg hD₁ hD₂) hC) hη.le)
    intro p _ i
    apply (h₁ (c p) (q p) (C*r p) (mul_nonneg hC (hr p).1.le)
      (zxH _ _ _) (hbud p).1 i).mono_const
    calc
      D₁*(C*r p)≤ D₁*(C*η):=by gcongr; exact (hr p).2
      _≤ ((D₁+D₂)*C)*η:=by nlinarith [mul_nonneg hD₂ (mul_nonneg hC hη.le)]
  · apply A.zVS Finset.univ Q (fun p _=>hQs p) hQd
      (mul_nonneg (add_nonneg hD₁ hD₂) hC)
    intro p _ i
    apply (h₂ (c p) (q p) C hC (zxH _ _ _) (hbud p).2 i).mono_const
    nlinarith [mul_nonneg hD₂ hC]
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Metric Manifold
open scoped ContDiff Topology Manifold BigOperators
namespace SR
namespace FS
open zcR
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZyB {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hunit: ∀ p,‖F p‖ =1):
    ∃ D:ℝ,0≤ D∧ ∀ (P:Finset M) (ε:ℝ),0 < ε→
      ∃ (c:P→ A.centers) (Q:M→ Space),
        (∀ p,A.weight (c p) p≠ 0)∧ContMDiff pM sM ∞ Q∧
        A.WB 1 1 ε Q∧A.WB 1 2 D Q∧
        let G:=zdr ∘ (F+Q)
        ∀ p:P,G p=F p∧
          fderiv ℝ (G ∘ (chartAt Plane (c p:M)).symm) (chartAt Plane (c p:M) p)=
            fderiv ℝ (F ∘ (chartAt Plane (c p:M)).symm) (chartAt Plane (c p:M) p)∧
          ∀ v w,zdk (G ∘ (chartAt Plane (c p:M)).symm)
            (chartAt Plane (c p:M) p) v w=0:=by
  classical
  obtain ⟨D,hD,hbudget⟩:=A.ZyE hF hunit
  refine ⟨D,hD,?_⟩
  intro P ε hε
  choose c hc using fun p:P=>A.zut (p:M)
  have hcn (p:P):A.weight (c p) p≠ 0:=A.zyf (c p) (hc p)
  let U (p:P):Set M:={x | A.weight (c p) x≠ 0}
  have hU (p:P):IsOpen (U p):=isOpen_ne_fun (A.weight_smooth (c p)).continuous continuous_const
  have hpU (p:P):(p:M)∈ U p:=hcn p
  let η:=min 1 (ε/(D+1))
  have hη:0 < η:=lt_min zero_lt_one (div_pos hε (by positivity))
  have hη1:η≤ 1:=min_le_left _ _
  have hDη:D*η≤ ε:=by
    have hm:=min_le_right (1:ℝ) (ε/(D+1))
    have hh:(D+1)*η≤ ε:=by
      simpa only [mul_comm] using (le_div_iff₀ (by positivity:0 < D+1)).mp hm
    nlinarith
  obtain ⟨r,hr,hdisj⟩:=Zyt P
    (fun p=>chartAt Plane (c p:M))
    (fun p=>by simpa only [chart_source] using (A.weight_support (c p) (subset_tsupport _ (hcn p))))
    U hU hpU hη
  have ht (p:P):closedBall (chartAt Plane (c p:M) p) (r p) ⊆
      (chartAt Plane (c p:M)).target:=fun _ hx=>(hr p).2.2 hx |>.1
  obtain ⟨hb1,hb2⟩:=hbudget P c r η hη hη1 hcn
    (fun p=>⟨(hr p).1,(hr p).2.1.le⟩) ht hdisj
  refine ⟨c,A.zqa P c r F,hcn,
    A.ZxT P c r F,?_,hb2,?_⟩
  · exact fun i=>(hb1 i).mono_const hDη
  · exact A.ZxS P c r F hF hunit hcn
      (fun p=>(hr p).1) ht hdisj
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Topology Manifold
namespace SR
namespace FS
open zcR
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZLk {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hunit: ∀ p,‖F p‖ =1)
    (hImm: ∀ p,Function.Injective (mfderiv pM sM F p)):
    ∃ D:ℝ,0≤ D∧ ∀ (P:Finset M) (ε:ℝ),0 < ε→
      ∃ (c:P→ A.centers) (G:M→ Space),
        (∀ p,A.weight (c p) p≠ 0)∧ContMDiff pM sM ∞ G∧
        (∀ p,‖G p‖ =1)∧
        (∀ p,Function.Injective (mfderiv pM sM G p))∧
        A.WB 1 1 ε (G-F)∧A.WB 1 2 D G∧
        ∀ p:P,G p=F p∧
          fderiv ℝ (G ∘ (chartAt Plane (c p:M)).symm) (chartAt Plane (c p:M) p)=
            fderiv ℝ (F ∘ (chartAt Plane (c p:M)).symm) (chartAt Plane (c p:M) p)∧
          ∀ v w,zdk (G ∘ (chartAt Plane (c p:M)).symm)
            (chartAt Plane (c p:M) p) v w=0:=by
  obtain ⟨Dq,hDq,hprep⟩:=A.ZyB hF hunit
  obtain ⟨Cf,hCf,hFb⟩:=A.zK1 2 hF
  let C:=max 1 (Cf+Dq)
  have hC:1≤ C:=le_max_left _ _
  obtain ⟨D,hD,hDb⟩:=A.ZM6 C hC
  obtain ⟨εi,hεi,hIi⟩:=A.ZXF hF hImm
  refine ⟨D,hD,?_⟩
  intro P ε hε
  obtain ⟨δ,hδ,hstable⟩:=A.ZM5 hF hunit (lt_min hε hεi)
  obtain ⟨c,Q,hc,hQ,hQ1,hQ2,hjets⟩:=hprep P δ hδ
  obtain ⟨hnorm,hclose⟩:=hstable Q hQ hQ1
  let G:=zdr ∘ (F+Q)
  have hG:ContMDiff pM sM ∞ G:=ZM7 (hF.add hQ) hnorm
  have hunitG (p:M):‖G p‖ =1:=by
    have hn:F p+Q p≠ 0:=by
      intro hz
      have:=hnorm p
      norm_num [hz] at this
    change ‖‖F p+Q p‖⁻¹ • (F p+Q p)‖ =1
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  have hHbound:A.WB 1 2 C (F+Q):=by
    intro i
    have hb:=(hFb i).add uniqueDiffOn_univ zero_le_one
      (zdf (i:M) (A.weight_smooth i) (A.weight_support i) hF).contDiffOn
      (zdf (i:M) (A.weight_smooth i) (A.weight_support i) hQ).contDiffOn (hQ2 i)
    have he:(fun x=>localize (i:M) (A.weight i) F x+localize (i:M) (A.weight i) Q x)=
        localize (i:M) (A.weight i) (F+Q):=(zwS _ _ _ _).symm
    rw [he] at hb
    exact hb.mono_const (le_max_right _ _)
  refine ⟨c,G,hc,hG,hunitG,?_,?_,hDb (F+Q) (hF.add hQ) hnorm hHbound,hjets⟩
  · exact hIi G hG (fun i=>(hclose i).mono_const (min_le_right _ _))
  · exact fun i=>(hclose i).mono_const (min_le_left _ _)
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Topology Manifold
namespace SR
namespace FS
open zcR
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zHz (g:SmoothMetric M) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hunit: ∀ p,‖F p‖ =1)
    (hImm: ∀ p,Function.Injective (mfderiv pM sM F p)):
    ∃ D c:ℝ,0≤ D∧0 < c∧ ∀ (P:Finset M) (ε:ℝ),0 < ε→
      ∃ (a:P→ A.centers) (G:M→ Space),
        (∀ p,A.weight (a p) p≠ 0)∧ContMDiff pM sM ∞ G∧
        (∀ p,‖G p‖ =1)∧
        (∀ p,Function.Injective (mfderiv pM sM G p))∧
        A.WB 1 1 ε (G-F)∧A.WB 1 2 D G∧
        (∀ p v,c*g.inner p v v≤ zcy G p v v)∧
        ∀ p:P,G p=F p∧
          fderiv ℝ (G ∘ (chartAt Plane (a p:M)).symm) (chartAt Plane (a p:M) p)=
            fderiv ℝ (F ∘ (chartAt Plane (a p:M)).symm) (chartAt Plane (a p:M) p)∧
          ∀ v w,zdk (G ∘ (chartAt Plane (a p:M)).symm)
            (chartAt Plane (a p:M) p) v w=0:=by
  obtain ⟨D,hD,hprep⟩:=A.ZLk hF hunit hImm
  obtain ⟨δ,c,hδ,hc,hlower⟩:=A.ZVF g hF hImm
  refine ⟨D,c,hD,hc,?_⟩
  intro P ε hε
  obtain ⟨a,G,ha,hG,hu,hI,hclose,hC,hflat⟩:=hprep P (min ε δ) (lt_min hε hδ)
  exact ⟨a,G,ha,hG,hu,hI,fun i=>(hclose i).mono_const (min_le_left _ _),hC,
    hlower G hG (fun i=>(hclose i).mono_const (min_le_right _ _)),hflat⟩
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Topology Manifold
namespace SR
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
public def zct.const_smul {F:M→ Space} (n:zct F)
    (hF:ContMDiff pM sM ∞ F) (r:ℝ):zct (r • F) where
  vector:=n.vector
  smooth:=n.smooth
  unit:=n.unit
  normal p v:=by
    have hd:=const_smul_mfderiv ((hF p).mdifferentiableAt (by simp)) r
    change inner ℝ (show Space from mfderiv pM sM (r • F) p v) (n.vector p)=0
    rw [hd]
    change inner ℝ (r • (show Space from mfderiv pM sM F p v)) (n.vector p)=0
    rw [real_inner_smul_left,n.normal,mul_zero]
end SR
end
section
open Set Manifold
open scoped ContDiff Topology Matrix
namespace SR
open SM RM VF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma Zgw {G:M→ Space}
    (hG:ContMDiff pM sM ∞ G) (hunit: ∀ p,‖G p‖ =1)
    {r:ℝ} (hr:0 < r)
    (hI: ∀ p,Function.Injective (mfderiv pM sM (r • G) p))
    (p:M) {v:SM.Base} (hv:v≠ 0):
    0 < zaf (zaG (r • G) p) v v (zbd p) ⬝ᵥ
        sC (-G p)∧
      zaf (zaG (r • G) p) v v (zbd p)≠ 0∧
      normalize (zaf (zaG (r • G) p) v v (zbd p))≠
        -sC (-G p):=by
  have hs:ContMDiff pM sM ∞ (r • G):=
    (show ContMDiff pM 𝓘(ℝ) ∞ (fun _:M=>r) from contMDiff_const).smul hG
  have hR: ∀ y,zaG (r • G) p y ⬝ᵥ zaG (r • G) p y=r^2:=by
    intro y
    simp only [zaG,Function.comp_apply,Pi.smul_apply,zeQ]
    rw [real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,hunit,mul_one,sq_abs]
  have hn:r⁻¹ • (-zaG (r • G) p (zbd p))=
      sC (-G p):=by
    rw [ZrE,Pi.smul_apply,map_smul,map_neg,smul_neg,smul_smul,
      inv_mul_cancel₀ hr.ne',one_smul]
  have hh:=zTE (zhJ p)
    (zpX hs p) hR hr (zzb p)
    (zJO hs p (hI p)) hv
  simpa only [hn] using hh
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Topology Manifold
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zQf (g:SmoothMetric M) {C ε:ℝ}
    (hC:0≤ C) (hε:0 < ε):
    ∃ r:ℝ,0 < r∧r≤ 1∧
      ∀ F:M→ Space,ContMDiff pM sM ∞ F→
        A.WB 1 2 C F→
        A.TW 1 1 ε (zaA (r • F))∧
        ∀ p v,zcy (r • F) p v v≤ (1/2:ℝ)*g.inner p v v:=by
  obtain ⟨E,hE,hbound⟩:=A.zQa hC 1
  obtain ⟨D,hD,hupper⟩:=A.Zh8 g hC
  let a:=min 1 (min (ε/(E+1)) (1/(2*(D+1))))
  have ha:0 < a:=lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  let r:=Real.sqrt a
  have hr:0 < r:=Real.sqrt_pos.mpr ha
  have hr2:r^2=a:=Real.sq_sqrt ha.le
  have hr1:r≤ 1:=by
    have:r^2≤ 1:=hr2 ▸ min_le_left _ _
    nlinarith
  have hsmall:r^2*E≤ ε:=by
    have hs:r^2≤ ε/(E+1):=hr2 ▸ (min_le_right _ _).trans (min_le_left _ _)
    have hh:=(le_div_iff₀ (by positivity:0 < E+1)).mp hs
    nlinarith [sq_nonneg r]
  have hshort:r^2*D≤ (1/2:ℝ):=by
    have hs:r^2≤ 1/(2*(D+1)):=hr2 ▸ (min_le_right _ _).trans (min_le_right _ _)
    have hh:=(le_div_iff₀ (by positivity:0 < 2*(D+1))).mp hs
    nlinarith [sq_nonneg r]
  refine ⟨r,hr,hr1,?_⟩
  intro F hF hb
  constructor
  · rw [zr9 hF]
    have hs:=A.ziV (A.zgL hF)
      (hbound F hF hb) (r^2)
    intro i
    apply (hs i).mono_const
    simpa only [abs_of_nonneg (sq_nonneg r)] using hsmall
  · intro p v
    have he:=congrArg (fun T: ∀ p:M,CT p=>T p v v)
      (zr9 hF r)
    change zcy (r • F) p v v=r^2*zcy F p v v at he
    rw [he]
    have hu:=hupper F hF (fun i=>(hb i).zaH (by omega)) p v
    have hg:0≤ g.inner p v v:=by
      by_cases hv:v=0
      · simp [hv]
      · exact (g.pos p v hv).le
    exact (mul_le_mul_of_nonneg_left hu (sq_nonneg r)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hshort hg)
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology Manifold Matrix
namespace SR
namespace FS
open SM RM zcR
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZLi {G:M→ Space}
    (hG:ContMDiff pM sM ∞ G) {r:ℝ} (hr:r≠ 0)
    (hI: ∀ p,Function.Injective (mfderiv pM sM (r • G) p))
    (i:A.centers) {p:M} (hp:A.weight i p≠ 0)
    (hflat: ∀ v w,zdk (G ∘ (chartAt Plane (i:M)).symm)
      (chartAt Plane (i:M) p) v w=0) (v w:SM.Base):
    zaf (zaG (r • G) (i:M)) v w (ccV (i:M) p)=
      (r⁻¹*(zaa v (zaG (r • G) (i:M)) (ccV (i:M) p) ⬝ᵥ
        zaa w (zaG (r • G) (i:M)) (ccV (i:M) p))) •
          sC (-G p):=by
  let F:=A.zkD i G
  let x:=ccV (i:M) p
  have hx:za9.symm x=chartAt Plane (i:M) p:=by
    simp [x,zzd,ziE]
  have he:=A.zKF i G hp
  have hf:ContDiff ℝ ∞ F:=A.zKG i hG
  have hflatF: ∀ a b,zdk F (za9.symm x) a b=0:=by
    intro a b
    rw [hx]
    exact (Zgv he a b).trans (hflat a b)
  have hs:ziw F r=ᶠ[𝓝 x] zaG (r • G) (i:M):=by
    have ht:Tendsto za9.symm (𝓝 x) (𝓝 (chartAt Plane (i:M) p)):=by
      rw [← hx]
      exact za9.symm.continuous.continuousAt.tendsto
    filter_upwards [he.comp_tendsto ht] with y hy
    simp only [ziw,zaG,Function.comp_apply,Pi.smul_apply]
    change F (za9.symm y)=_ at hy
    dsimp only [F]
    dsimp only [F] at hy
    rw [hy]
    rfl
  have hscaled:ContMDiff pM sM ∞ (r • G):=
    (show ContMDiff pM 𝓘(ℝ) ∞ (fun _:M=>r) from contMDiff_const).smul hG
  have hps:p∈ (ccV (i:M)).source:=by
    simpa only [zcD,chart_source] using A.weight_support i (subset_tsupport _ hp)
  have hD:=zfX _
    (ztL hscaled hI (i:M)
      (by rw [← zjr]; exact (ccV (i:M)).map_source hps))
  have hD':NF.gramDet (zaa dx (ziw F r) x)
      (zaa dy (ziw F r) x)≠ 0:=by
    rw [(zfI hs dx).eq_of_nhds,(zfI hs dy).eq_of_nhds]
    exact hD
  have hvalue:F (za9.symm x)=G p:=by
    dsimp only [F]
    rw [hx,he.eq_of_nhds]
    exact congrArg G ((chartAt Plane (i:M)).left_inv (by simpa only [zcD] using hps))
  have hh:=zGC hf hr x hflatF hD' v w
  rw [(zjC hs v w).eq_of_nhds,
    (zfI hs v).eq_of_nhds,
    (zfI hs w).eq_of_nhds,hvalue] at hh
  exact hh
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology Manifold Matrix
namespace SR
open SM RM zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma ZM4 {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (q p a:M) (haq:a∈ (ccV q).source)
    (hap:a∈ (ccV p).source)
    (hD:NF.gramDet (zaa dx (zaG F q) (ccV q a))
      (zaa dy (zaG F q) (ccV q a))≠ 0)
    (n:RVec 4) (r:ℝ)
    (hB: ∀ v w,zaf (zaG F q) v w (ccV q a)=
      (r⁻¹*(zaa v (zaG F q) (ccV q a) ⬝ᵥ
        zaa w (zaG F q) (ccV q a))) • n)
    (v w:Base):
    zaf (zaG F p) v w (ccV p a)=
      (r⁻¹*(zaa v (zaG F p) (ccV p a) ⬝ᵥ
        zaa w (zaG F p) (ccV p a))) • n:=by
  have hx:=znM q p hap haq
  have he:=zwh q p hap
  have ht:zbL q p (ccV p a)∈ zeA q:=by
    rw [he,← zjr]
    exact (ccV q).map_source haq
  have hb:=ZMi (zbL q p).open_source
    (zhJ q) (zpX hF q)
    (zi0 q p) hx ht
    (by simpa only [he] using hD) (zzk q p hx) n r
    (by simpa only [he] using hB) v w
  have hg:=zJQ F q p hx
  rw [(zjC hg v w).eq_of_nhds,
    (zfI hg v).eq_of_nhds,
    (zfI hg w).eq_of_nhds] at hb
  exact hb
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology Manifold Matrix
namespace SR
namespace FS
open SM RM zcR VF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zdc {G:M→ Space}
    (hG:ContMDiff pM sM ∞ G) (hunit: ∀ p,‖G p‖ =1)
    {r:ℝ} (hr:0 < r)
    (hI: ∀ p,Function.Injective (mfderiv pM sM (r • G) p))
    (i:A.centers) {p:M} (hp:A.weight i p≠ 0)
    (hflat: ∀ v w,zdk (G ∘ (chartAt Plane (i:M)).symm)
      (chartAt Plane (i:M) p) v w=0)
    (q:M) (hq:p∈ (ccV q).source):
    (∀ v w,zaf (zaG (r • G) q) v w (ccV q p)=
      (r⁻¹*(zaa v (zaG (r • G) q) (ccV q p) ⬝ᵥ
        zaa w (zaG (r • G) q) (ccV q p))) • sC (-G p))∧
    zcu (zaq (zaG (r • G) q) dx dx)
      (zaq (zaG (r • G) q) dx dy)
      (zaq (zaG (r • G) q) dy dy) (ccV q p)=(r⁻¹)^2∧
    ∀ v w:Base,v≠ 0→ w≠ 0→
      0 < zbs (zaG (r • G) q) v w (ccV q p)
        (zcu (zaq (zaG (r • G) q) dx dx)
          (zaq (zaG (r • G) q) dx dy)
          (zaq (zaG (r • G) q) dy dy) (ccV q p)):=by
  have hs:ContMDiff pM sM ∞ (r • G):=
    (show ContMDiff pM 𝓘(ℝ) ∞ (fun _:M=>r) from contMDiff_const).smul hG
  have hi:p∈ (ccV (i:M)).source:=by
    simpa only [zcD,chart_source] using A.weight_support i (subset_tsupport _ hp)
  have hdi:=ztL hs hI (i:M)
    (by rw [← zjr]; exact (ccV (i:M)).map_source hi)
  have hrad:=A.ZLi hG hr.ne' hI i hp hflat
  have hB:=ZM4 hs (i:M) q p hi hq
    (zfX _ hdi) (sC (-G p)) r hrad
  have hdom:ccV q p∈ zeA q:=by
    rw [← zjr]
    exact (ccV q).map_source hq
  have hImm:=ztL hs hI q hdom
  have hD:=zfX _ hImm
  have hn:sC (-G p) ⬝ᵥ sC (-G p)=1:=by
    rw [zeQ,real_inner_self_eq_norm_sq,norm_neg,hunit]
    norm_num
  refine ⟨hB,zUq (zhJ q)
    (zpX hs q) hdom _ hn hD hB,?_⟩
  intro v w hv hw
  apply ZHn (zhJ q)
    (zpX hs q) hdom v w _ hr hn hD hB
  · intro hz
    exact hv (hImm (by simpa only [zaa,map_zero] using hz))
  · intro hz
    exact hw (hImm (by simpa only [zaa,map_zero] using hz))
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Topology Manifold
namespace SR
namespace FS
open zcR
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZOb (g:SmoothMetric M) {I:M→ Space}
    (hI:ContMDiff pM sM ∞ I) (hunit: ∀ p,‖I p‖ =1)
    (hImm: ∀ p,Function.Injective (mfderiv pM sM I p))
    {η:ℝ} (hη:0 < η):
    ∃ r D c:ℝ,
      0 < r∧r≤ 1∧0≤ D∧0 < c∧
      A.WB 1 2 D I∧
      A.TW 1 1 η (zaA (r • I))∧
      (∀ p v,zcy (r • I) p v v≤ (1/2:ℝ)*g.inner p v v)∧
      ∀ (P:Finset M) (ε:ℝ),0 < ε→
      ∃ (a:P→ A.centers) (G:M→ Space) (n:zct (r • G)),
        (∀ p,A.weight (a p) p≠ 0)∧ContMDiff pM sM ∞ G∧
        (∀ p,‖G p‖ =1)∧
        (∀ p,Function.Injective (mfderiv pM sM (r • G) p))∧
        n.vector=(fun p=> -G p)∧
        A.WB 1 1 ε (G-I)∧A.WB 1 2 D G∧
        (∀ p v,c*g.inner p v v≤ zcy G p v v)∧
        A.TW 1 1 η (zaA (r • G))∧
        (∀ p v,zcy (r • G) p v v≤ (1/2:ℝ)*g.inner p v v)∧
        ∀ p:P,G p=I p∧
          fderiv ℝ (G ∘ (chartAt Plane (a p:M)).symm) (chartAt Plane (a p:M) p)=
            fderiv ℝ (I ∘ (chartAt Plane (a p:M)).symm) (chartAt Plane (a p:M) p)∧
          ∀ v w,zdk (G ∘ (chartAt Plane (a p:M)).symm)
            (chartAt Plane (a p:M) p) v w=0:=by
  obtain ⟨D,c,hD,hc,hprep⟩:=A.zHz g hI hunit hImm
  obtain ⟨D₀,hD₀,hIbound⟩:=A.zK1 2 hI
  let E:=D+D₀
  have hE:0≤ E:=add_nonneg hD hD₀
  have hIb:A.WB 1 2 E I:=fun i=>(hIbound i).mono_const (by dsimp [E]; linarith)
  obtain ⟨r,hr,hr1,hsmall⟩:=A.zQf g hE hη
  have href:=hsmall I hI hIb
  refine ⟨r,E,c,hr,hr1,hE,hc,hIb,href.1,href.2,?_⟩
  intro P ε hε
  obtain ⟨a,G,ha,hG,hu,hGI,hclose,hbound,hlower,hflat⟩:=hprep P ε hε
  have hGb:A.WB 1 2 E G:=fun i=>(hbound i).mono_const (by dsimp [E]; linarith)
  let n:=(zGQ hG hu).const_smul hG r
  have hscaled: ∀ p,Function.Injective (mfderiv pM sM (r • G) p):=by
    intro p v w h
    have hd:=const_smul_mfderiv ((hG p).mdifferentiableAt (by simp)) r
    have he:=congrArg (fun z:Space=>r⁻¹ • z) h
    rw [hd] at he
    change r⁻¹ • (r • (mfderiv pM sM G p v))=
      r⁻¹ • (r • (mfderiv pM sM G p w)) at he
    simp only [smul_smul,inv_mul_cancel₀ hr.ne',one_smul] at he
    exact hGI p he
  exact ⟨a,G,n,ha,hG,hu,hscaled,rfl,hclose,hGb,hlower,
    (hsmall G hG hGb).1,(hsmall G hG hGb).2,hflat⟩
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open zbh RM SM VF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace zcb
variable {B:SmoothingAtlas M} (c d:zcb B)
lemma Zto {g:SmoothMetric M} {F:M→ Space}
    (hF:IsSmoothIsometricImmersion M g F) {p:M}
    (hc:p∈ c.carrier) (hd:p∈ d.carrier)
    (hpos: ∀ v w:Base,v≠ 0→ w≠ 0→
      0 < zbs (zaG F (c.index:M)) v w (ccV (c.index:M) p)
        (zcu (zaq (zaG F (c.index:M)) dx dx)
          (zaq (zaG F (c.index:M)) dx dy)
          (zaq (zaG F (c.index:M)) dy dy) (ccV (c.index:M) p))):
    0 < c.crossing d F p:=by
  let e:=OpenPartialHomeomorph.refl JP.Base
  have he:ContDiff ℝ ∞ e:=contDiff_id
  have hi:ContDiff ℝ ∞ e.symm:=contDiff_id
  have hpc:p∈ (zas (c.index:M) c.phase).source:=c.source hc
  have hpd:p∈ (zas (d.index:M) d.phase).source:=d.source hd
  have hpi:p∈ (zas (c.index:M) e).source:=by
    rw [zPl]
    rw [zcD,← chart_source]
    exact (c.source hc).1
  have hx:=zs2 (c.index:M) (c.index:M) c.phase e hpc hpi
  let w:=d.zmH c p
  have hdy:(dy:Base)≠ 0:=by simp [dy]
  have hw:w≠ 0:=by
    intro hz
    have hinj:=zPn (d.index:M) (c.index:M)
      d.phase c.phase d.smooth d.inverse_smooth c.smooth c.inverse_smooth hpd hpc
    change Function.Injective (fderiv ℝ (zbS (d.index:M) d.phase (c.index:M) c.phase) (d.coordinate p)) at hinj
    exact hdy (hinj (by simpa only [w,zmH,map_zero] using hz))
  have hI:=zPn (c.index:M) (c.index:M)
    c.phase e c.smooth c.inverse_smooth he hi hpc hpi
  change Function.Injective (fderiv ℝ (zbS (c.index:M) c.phase (c.index:M) e) (c.coordinate p)) at hI
  have hIv:fderiv ℝ (zbS (c.index:M) c.phase (c.index:M) e)
      (c.coordinate p) dy≠ 0:=fun hz=>hdy (hI (by simpa only [map_zero] using hz))
  have hIw:fderiv ℝ (zbS (c.index:M) c.phase (c.index:M) e)
      (c.coordinate p) w≠ 0:=fun hz=>hw (hI (by simpa only [map_zero] using hz))
  have ht:=B.Zcw B c.index c.index c.phase e
    c.smooth c.inverse_smooth he hi hF hx
    (by rw [(zas (c.index:M) c.phase).left_inv hpc]; exact c.active p hc) (by rw [(zas (c.index:M) c.phase).left_inv hpc]; exact c.active p hc) dy w
  have htp:zbS (c.index:M) c.phase (c.index:M) e (c.coordinate p)=
      ccV (c.index:M) p:=
    zPm (c.index:M) (c.index:M) c.phase e hpc
  have hg:=B.zxh c.index e F
    ((zas (c.index:M) e).map_source hpi)
    (by rw [(zas (c.index:M) e).left_inv hpi]; exact c.active p hc)
  rw [ZTn] at hg
  have hh:=zFj hg
    (fderiv ℝ (zbS (c.index:M) c.phase (c.index:M) e) (c.coordinate p) dy)
    (fderiv ℝ (zbS (c.index:M) c.phase (c.index:M) e) (c.coordinate p) w)
  dsimp only at ht
  change c.crossing d F p=_ at ht
  rw [show zas (c.index:M) c.phase p=c.coordinate p from rfl] at ht
  rw [Zg5] at hh
  rw [ht,htp]
  rw [hh]
  exact hpos _ _ hIv hIw
end zcb
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open SM RM VF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZOa (g:SmoothMetric M) {I:M→ Space}
    (hI:ContMDiff pM sM ∞ I) (hunit: ∀ p,‖I p‖ =1)
    (hImm: ∀ p,Function.Injective (mfderiv pM sM I p))
    {η:ℝ} (hη:0 < η):
    ∃ r D c:ℝ,0 < r∧r≤ 1∧0≤ D∧0 < c∧
      A.WB 1 2 D I∧
      A.TW 1 1 η (zaA (r • I))∧
      (∀ p v,zcy (r • I) p v v≤ (1/2:ℝ)*g.inner p v v)∧
      ∀ (n:ℕ) (B:SmoothingAtlas M) (d:zje B (Fin n))
        (ε:ℝ),0 < ε→
      ∃ (G:M→ Space) (g₀:SmoothMetric M) (normal:zct (r • G)),
        ContMDiff pM sM ∞ G∧(∀ p,‖G p‖ =1)∧
        IsSmoothIsometricImmersion M g₀ (r • G)∧
        g₀.inner=zaA (r • G)∧Nonempty (zaI g₀ (r • G))∧
        normal.vector=(fun p=> -G p)∧
        A.WB 1 1 ε (G-I)∧A.WB 1 2 D G∧
        (∀ p v,c*g.inner p v v≤ g₀.inner p v v)∧
        A.TW 1 1 η g₀.inner∧
        (∀ p v,g₀.inner p v v≤ (1/2:ℝ)*g.inner p v v)∧
        zgf d.curves (zdB d.curves univ) (r • G) normal:=by
  obtain ⟨r,D,c,hr,hr1,hD,hc,hIbound,hImetric,hIshort,hprep⟩:=
    A.ZOb g hI hunit hImm hη
  refine ⟨r,D,r^2*c,hr,hr1,hD,mul_pos (sq_pos_of_pos hr) hc,
    hIbound,hImetric,hIshort,?_⟩
  intro n B d ε hε
  let E:=(zCK d.curves univ d.pair_finite).toFinset
  obtain ⟨a,G,normal,ha,hG,hu,hGI,hn,hclose,hbound,hlower,hmetric,hshort,hflat⟩:=hprep E ε hε
  have hbase (p:M) (v:Base) (hv:v≠ 0):=
    Zgw hG hu hr hGI p hv
  have hs:ContMDiff pM sM ∞ (r • G):=
    (show ContMDiff pM 𝓘(ℝ) ∞ (fun _:M=>r) from contMDiff_const).smul hG
  let g₀:=A.zr8 hs hGI
  have hF:IsSmoothIsometricImmersion M g₀ (r • G):=⟨hs,fun _ _ _=>rfl⟩
  have hdata:Nonempty (zaI g₀ (r • G)):=
    zaI.nonempty g₀ hs hGI (fun p=>⟨dy,dy,
      (hbase p dy (by simp [dy])).2.1⟩)
  have hscaled (p:M) (v:TangentSpace pM p):
      (r^2*c)*g.inner p v v≤ g₀.inner p v v:=by
    change (r^2*c)*g.inner p v v≤ zaA (r • G) p v v
    rw [zr9 hG r]
    change (r^2*c)*g.inner p v v≤ r^2*zcy G p v v
    calc
      _=r^2*(c*g.inner p v v):=by ring
      _≤ _:=mul_le_mul_of_nonneg_left (hlower p v) (sq_nonneg r)
  refine ⟨G,g₀,normal,hG,hu,hF,rfl,hdata,hn,hclose,hbound,hscaled,hmetric,hshort,?_⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro j p hp
    exact ((d.curves j).zO7 hr hu hF hp).2.1
  · intro j p hp
    rw [hn]
    exact ((d.curves j).zO7 hr hu hF hp).2.2
  · intro j k _ p _ hp _
    rw [hn]
    exact ((d.curves j).zO7 hr hu hF hp).1
  · intro j k _ p hp hj hk
    apply (d.curves j).Zto (d.curves k) hF hj hk
    have hsource:p∈ (ccV ((d.curves j).index:M)).source:=by
      rw [zcD,← chart_source]
      exact ((d.curves j).source hj).1
    have hpE:p∈ E:=by simpa only [E,Set.Finite.mem_toFinset] using hp
    exact (A.Zdc hG hu hr hGI (a ⟨p,hpE⟩)
      (ha ⟨p,hpE⟩) (hflat ⟨p,hpE⟩).2.2 ((d.curves j).index:M) hsource).2.2
end SmoothingAtlas
end FS
end SR
end
end OAI

section
namespace OAI.SR.FS.SmoothingAtlas
open Set Manifold
open scoped ContDiff Topology
open SM RM VF
lemma prove_R3Prop_RefStart : R3Prop_RefStart := by
  intro M _ _ _ _ _ A g I hI hunit hImm η hη
  exact ZOa A g hI hunit hImm hη
end OAI.SR.FS.SmoothingAtlas
end

section
namespace OAI.SR.FS.SmoothingAtlas
open Set Filter Manifold
open scoped ContDiff Topology
open SM zae zai zbh
lemma prove_R3Prop_RefAtlas : R3Prop_RefAtlas := by
  intro M _ _ _ _ _ A gref g c C hc hC
  exact ZwO A gref g hc hC
end OAI.SR.FS.SmoothingAtlas
end

section
namespace OAI.SR.FS.SmoothingAtlas
open Set Manifold Bundle
open scoped ContDiff Topology Manifold BigOperators
open WE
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
lemma prove_R3Prop_PathBound : R3Prop_PathBound := by
  intro M _ _ _ _ A g C hC m
  exact ZWo A g hC m
end OAI.SR.FS.SmoothingAtlas
end

end

theorem OMA.solution : OMA.R_mo_78026_R3_H3_R1_H1_R1.H1 :=
  ⟨OAI.SR.FS.SmoothingAtlas.prove_R3Prop_RefStart, ⟨OAI.SR.FS.SmoothingAtlas.prove_R3Prop_RefAtlas, OAI.SR.FS.SmoothingAtlas.prove_R3Prop_PathBound⟩⟩
