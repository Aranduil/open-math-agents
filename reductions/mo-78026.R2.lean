import OMAStatements.S_mo_78026
/-!
Adapted from laurilehtinen's mo-78026.R1 tree (lefttosolve2/open-math-agents,
866d54cbc134ac27dd886a7af1259cfbe854b387), under Apache-2.0.
Underlying results by OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2,
lean/OAI/Geometry/SurfaceImmersion and lean/OAI/Geometry/Immersion/ClosedSurface,
and leanprover-community/sphere-eversion, 9c53f91e2a281199163ecea04dc4976cb79e2076.
The present reduction reorganizes the proof around the immersion in three-space,
stereographic projection and metric realization. Internal names and repeated
sections have been shortened. The transfer along Shrink is from the R1 proof.
-/

noncomputable section
namespace OAI
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
public abbrev Plane:=EuclideanSpace ℝ (Fin 2)
public abbrev Space:=EuclideanSpace ℝ (Fin 4)
public abbrev pM:=𝓘(ℝ,Plane)
public abbrev sM:=𝓘(ℝ,Space)
variable (M:Type*) [TopologicalSpace M] [T2Space M]
  [SecondCountableTopology M] [CompactSpace M]
  [ChartedSpace Plane M] [IsManifold pM ∞ M]
public abbrev SmoothMetric:=
  Bundle.ContMDiffRiemannianMetric pM ∞ Plane
    (fun p:M=>TangentSpace pM p)
public def IsSmoothIsometricImmersion (g:SmoothMetric M) (F:M→ Space):Prop:=
  ContMDiff pM sM ∞ F∧
  ∀ (p:M) (v w:TangentSpace pM p),
    inner ℝ (mfderiv pM sM F p v)
      (mfderiv pM sM F p w)=g.inner p v w
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.SM
public abbrev Base:=ℝ × ℝ
public abbrev Ambient (n:ℕ):=Fin n→ ℂ
public abbrev Field (n:ℕ):=Base→ Ambient n
public abbrev Scalar:=Base→ ℂ
public def dx:Base:=(1,0)
public def dy:Base:=(0,1)
public def zaa {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v:Base) (F:Base→ E) (p:Base):E:=fderiv ℝ F p v
lemma partial_add {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G:Base→ E} {p:Base} (hF:DifferentiableAt ℝ F p)
    (hG:DifferentiableAt ℝ G p) (v:Base):
    zaa v (fun q=>F q + G q) p=zaa v F p + zaa v G p:=by
  simp only [zaa,fderiv_fun_add hF hG,add_apply]
lemma zFp {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G:Base→ E} {p:Base} (hF:DifferentiableAt ℝ F p)
    (hG:DifferentiableAt ℝ G p) (v:Base):
    zaa v (fun q=>F q - G q) p=zaa v F p - zaa v G p:=by
  simp only [zaa,fderiv_fun_sub hF hG,sub_apply]
lemma ZbE {n:ℕ} {F G:Field n} {p:Base}
    (hF:DifferentiableAt ℝ F p) (hG:DifferentiableAt ℝ G p) (v:Base):
    zaa v (fun q=>F q ⬝ᵥ G q) p=zaa v F p ⬝ᵥ G p + F p ⬝ᵥ zaa v G p:=by
  have hf (i:Fin n):=((ContinuousLinearMap.proj i:Ambient n→L[ℝ] ℂ).hasFDerivAt.comp p
    hF.hasFDerivAt)
  have hg (i:Fin n):=((ContinuousLinearMap.proj i:Ambient n→L[ℝ] ℂ).hasFDerivAt.comp p
    hG.hasFDerivAt)
  have hs:=(HasFDerivAt.fun_sum fun i (_:i∈ Finset.univ)=>(hf i).fun_mul (hg i)).fderiv
  simp only [Function.comp_def,ContinuousLinearMap.proj_apply] at hs
  unfold zaa dotProduct
  rw [hs]
  simp only [sum_apply,add_apply,
    smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,
    smul_eq_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring
lemma ZbF {n:ℕ} {a:Scalar} {F:Field n} {p:Base}
    (ha:DifferentiableAt ℝ a p) (hF:DifferentiableAt ℝ F p) (v:Base):
    zaa v (fun q=>a q • F q) p=a p • zaa v F p + zaa v a p • F p:=by
  have hs:=(ha.hasFDerivAt.fun_smul hF.hasFDerivAt).fderiv
  simp only [zaa,hs,add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply]
public def metric {n:ℕ} (G:Field n) (v w:Base) (p:Base):ℂ:=
  zaa v G p ⬝ᵥ zaa w G p
public def zlo {n:ℕ} (G Z:Field n) (v w:Base) (p:Base):ℂ:=
  zaa v G p ⬝ᵥ zaa w Z p + zaa w G p ⬝ᵥ zaa v Z p
lemma Xs5 {n:ℕ} {G Z:Field n} {p:Base}
    (hG:DifferentiableAt ℝ G p) (hZ:DifferentiableAt ℝ Z p) (v w:Base):
    metric (fun q=>G q + Z q) v w p=
      metric G v w p + zlo G Z v w p + metric Z v w p:=by
  simp only [metric,partial_add hG hZ,add_dotProduct,dotProduct_add,zlo]
  rw [dotProduct_comm (zaa v Z p) (zaa w G p)]
  ring
section Gram
variable {n:ℕ}
public def gramDet (X Y:Ambient n):ℂ:=(X ⬝ᵥ X) * (Y ⬝ᵥ Y) - (X ⬝ᵥ Y) ^ 2
public def liftX (X Y:Ambient n) (ux uy:ℂ):ℂ:=
  ((Y ⬝ᵥ Y) * ux - (X ⬝ᵥ Y) * uy) / gramDet X Y
public def liftY (X Y:Ambient n) (ux uy:ℂ):ℂ:=
  ((X ⬝ᵥ X) * uy - (X ⬝ᵥ Y) * ux) / gramDet X Y
public def zgT (X Y:Ambient n) (ux uy:ℂ):Ambient n:=
  liftX X Y ux uy • X + liftY X Y ux uy • Y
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
public def zf0 (X Y W:Ambient n):Ambient n:=
  W - zgT X Y (X ⬝ᵥ W) (Y ⬝ᵥ W)
lemma zKy (X Y W:Ambient n) (hD:gramDet X Y≠ 0):
    X ⬝ᵥ zf0 X Y W=0:=by
  simp only [zf0,dotProduct_sub,zVX X Y hD,sub_self]
lemma zKz (X Y W:Ambient n) (hD:gramDet X Y≠ 0):
    Y ⬝ᵥ zf0 X Y W=0:=by
  simp only [zf0,dotProduct_sub,zVY X Y hD,sub_self]
lemma ZQu (X Y W Z:Ambient n):
    W ⬝ᵥ Z=liftX X Y (X ⬝ᵥ W) (Y ⬝ᵥ W) * (X ⬝ᵥ Z) +
      liftY X Y (X ⬝ᵥ W) (Y ⬝ᵥ W) * (Y ⬝ᵥ Z) + zf0 X Y W ⬝ᵥ Z:=by
  simp only [zf0,zgT,sub_dotProduct,add_dotProduct,smul_dotProduct,smul_eq_mul]
  ring
lemma ZuM (X Y B:Ambient n) (hX:X ⬝ᵥ B=0) (hY:Y ⬝ᵥ B=0)
    (ux uy:ℂ):B ⬝ᵥ zgT X Y ux uy=0:=by
  simp only [zgT,dotProduct_add,dotProduct_smul,smul_eq_mul,
    dotProduct_comm B X,dotProduct_comm B Y,hX,hY,mul_zero,add_zero]
lemma ZGa (X Y W Z V:Ambient n) (hD:gramDet X Y≠ 0)
    (ux uy:ℂ) (hZ:Z=zgT X Y ux uy + V):
    zf0 X Y W ⬝ᵥ Z=zf0 X Y W ⬝ᵥ V:=by
  rw [hZ,dotProduct_add,ZuM X Y _
    (zKy X Y W hD) (zKz X Y W hD),zero_add]
end Gram
section CoordinateCalculus
variable {n:ℕ}
lemma zTY {G:Field n} (hG:ContDiff ℝ ∞ G) (v:Base):
    ContDiff ℝ ∞ (zaa v G):=
  (hG.fderiv_right (m:= ∞) (by simp)).clm_apply contDiff_const
lemma Zfs {G:Field n} {p:Base}
    (hG:DifferentiableAt ℝ (fderiv ℝ G) p) (v w:Base):
    zaa v (zaa w G) p=fderiv ℝ (fderiv ℝ G) p v w:=by
  have h:=(hG.hasFDerivAt.clm_apply (hasFDerivAt_const w p)).fderiv
  change (fderiv ℝ (fun q=>(fderiv ℝ G q) w) p) v=_
  rw [h]
  simp
lemma ZQr {G:Field n} (hG:ContDiff ℝ ∞ G)
    (p v w:Base):zaa v (zaa w G) p=zaa w (zaa v G) p:=by
  have hd:DifferentiableAt ℝ (fderiv ℝ G) p:=
    ((hG.fderiv_right (m:= ∞) (by simp)).differentiable (by simp)).differentiableAt
  rw [Zfs hd,Zfs hd]
  exact second_derivative_symmetric
    (fun q=>(hG.differentiable (by simp) q).hasFDerivAt) hd.hasFDerivAt v w
public def zdc (G:Field n) (v w:Base) (p:Base):Ambient n:=
  zf0 (zaa dx G p) (zaa dy G p) (zaa v (zaa w G) p)
public def zig (G:Field n) (v w:Base) (p:Base):ℂ:=
  liftX (zaa dx G p) (zaa dy G p)
    (zaa dx G p ⬝ᵥ zaa v (zaa w G) p)
    (zaa dy G p ⬝ᵥ zaa v (zaa w G) p)
public def zih (G:Field n) (v w:Base) (p:Base):ℂ:=
  liftY (zaa dx G p) (zaa dy G p)
    (zaa dx G p ⬝ᵥ zaa v (zaa w G) p)
    (zaa dy G p ⬝ᵥ zaa v (zaa w G) p)
public def covector (G Z:Field n) (v:Base) (p:Base):ℂ:=zaa v G p ⬝ᵥ Z p
lemma ZDo {G Z:Field n} (hG:ContDiff ℝ ∞ G) {p:Base}
    (hZ:DifferentiableAt ℝ Z p) (v w:Base):
    zlo G Z v w p=
      zaa v (covector G Z w) p + zaa w (covector G Z v) p -
        2 * (zaa v (zaa w G) p ⬝ᵥ Z p):=by
  unfold covector
  rw [ZbE (((zTY hG w).differentiable (by simp)).differentiableAt) hZ,
    ZbE (((zTY hG v).differentiable (by simp)).differentiableAt) hZ,
    ZQr hG p w v]
  unfold zlo
  ring
lemma ZDn {G Z:Field n} (hG:ContDiff ℝ ∞ G) {p:Base}
    (hZ:DifferentiableAt ℝ Z p) (v w:Base):
    zlo G Z v w p=
      zaa v (covector G Z w) p + zaa w (covector G Z v) p -
      2 * (zig G v w p * covector G Z dx p +
        zih G v w p * covector G Z dy p) - 2 * (zdc G v w p ⬝ᵥ Z p):=by
  rw [ZDo hG hZ]
  unfold zig zih zdc covector
  rw [ZQu (zaa dx G p) (zaa dy G p)
    (zaa v (zaa w G) p) (Z p)]
  ring
lemma ZsK {G V:Field n} {ux uy:Scalar} {p:Base}
    (hD:gramDet (zaa dx G p) (zaa dy G p)≠ 0)
    (hX:zaa dx G p ⬝ᵥ V p=0) (hY:zaa dy G p ⬝ᵥ V p=0):
    let Z:Field n:=fun q=>zgT (zaa dx G q) (zaa dy G q) (ux q) (uy q) + V q
    covector G Z dx p=ux p∧covector G Z dy p=uy p:=by
  simp only [covector,dotProduct_add,zVX _ _ hD,
    zVY _ _ hD,hX,hY,add_zero,and_self]
end CoordinateCalculus
section Phase
variable {n:ℕ}
public def zic (τ:ℝ) (p:Base):ℂ:=
  Complex.exp (Complex.I / (τ:ℂ) * (p.1:ℂ))
public def oscillate (τ:ℝ) (Z:Field n):Field n:=fun p=>zic τ p • Z p
lemma zBW (τ:ℝ) (p:Base):
    HasFDerivAt (zic τ)
      (zic τ p • ((Complex.I / (τ:ℂ)) •
        (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)))) p:=by
  exact ((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).hasFDerivAt.const_mul
    (Complex.I / (τ:ℂ))).cexp
lemma Zrs (τ:ℝ) (p v:Base):
    zaa v (zic τ) p=zic τ p * (Complex.I / (τ:ℂ)) * (v.1:ℂ):=by
  unfold zaa
  rw [(zBW τ p).fderiv]
  simp [mul_assoc]
lemma zUf (τ:ℝ) {Z:Field n} {p:Base}
    (hZ:DifferentiableAt ℝ Z p) (v:Base):
    zaa v (oscillate τ Z) p=zic τ p •
      (zaa v Z p + ((Complex.I / (τ:ℂ)) * (v.1:ℂ)) • Z p):=by
  change zaa v (fun q=>zic τ q • Z q) p=_
  rw [ZbF (zBW τ p).differentiableAt hZ,Zrs]
  simp only [smul_add,smul_smul]
  rw [mul_assoc,add_comm]
public def zgm (τ:ℝ) (G Z:Field n) (v w:Base) (p:Base):ℂ:=
  zlo G Z v w p + (Complex.I / (τ:ℂ)) *
    ((v.1:ℂ) * covector G Z w p + (w.1:ℂ) * covector G Z v p)
lemma ZDp (τ:ℝ) {G Z:Field n} {p:Base}
    (hZ:DifferentiableAt ℝ Z p) (v w:Base):
    zlo G (oscillate τ Z) v w p=
      zic τ p * zgm τ G Z v w p:=by
  unfold zgm zlo covector
  rw [zUf τ hZ w,zUf τ hZ v]
  simp only [dotProduct_smul,dotProduct_add,smul_eq_mul]
  ring
lemma zJp (τ:ℝ) {G Z:Field n}
    (hG:ContDiff ℝ ∞ G) {p:Base} (hZ:DifferentiableAt ℝ Z p) (v w:Base):
    zgm τ G Z v w p=
      zaa v (covector G Z w) p + zaa w (covector G Z v) p -
      2 * (zig G v w p * covector G Z dx p +
        zih G v w p * covector G Z dy p) + (Complex.I / (τ:ℂ)) *
      ((v.1:ℂ) * covector G Z w p + (w.1:ℂ) * covector G Z v p) -
      2 * (zdc G v w p ⬝ᵥ Z p):=by
  unfold zgm
  rw [ZDn hG hZ]
  ring
end Phase
section Elimination
variable {n:ℕ}
public def reconstruct (G:Field n) (ux uy:Scalar) (V:Field n):Field n:=
  fun p=>zgT (zaa dx G p) (zaa dy G p) (ux p) (uy p) + V p
public def zfU (G:Field n) (ux uy:Scalar) (v w:Base) (p:Base):ℂ:=
  zig G v w p * ux p + zih G v w p * uy p
lemma zJ8 {G V:Field n} {ux uy:Scalar} {p:Base}
    (hD: ∀ᶠ q in nhds p,gramDet (zaa dx G q) (zaa dy G q)≠ 0)
    (hX: ∀ᶠ q in nhds p,zaa dx G q ⬝ᵥ V q=0)
    (hY: ∀ᶠ q in nhds p,zaa dy G q ⬝ᵥ V q=0):
    covector G (reconstruct G ux uy V) dx=ᶠ[nhds p] ux∧
      covector G (reconstruct G ux uy V) dy=ᶠ[nhds p] uy:=by
  have hh: ∀ᶠ q in nhds p,covector G (reconstruct G ux uy V) dx q=ux q∧
      covector G (reconstruct G ux uy V) dy q=uy q:=by
    filter_upwards [hD,hX,hY] with q hDq hXq hYq
    exact ZsK hDq hXq hYq
  exact ⟨hh.mono fun _ h=>h.1,hh.mono fun _ h=>h.2⟩
lemma zOM {G V:Field n} {ux uy:Scalar} {p:Base}
    (hD:gramDet (zaa dx G p) (zaa dy G p)≠ 0) (v w:Base):
    zdc G v w p ⬝ᵥ reconstruct G ux uy V p=zdc G v w p ⬝ᵥ V p:=by
  exact ZGa _ _ _ _ _ hD (ux p) (uy p) rfl
lemma Zqs (τ:ℝ) {G V:Field n} {ux uy:Scalar}
    (hG:ContDiff ℝ ∞ G) {p:Base}
    (hZ:DifferentiableAt ℝ (reconstruct G ux uy V) p)
    (hD: ∀ᶠ q in nhds p,gramDet (zaa dx G q) (zaa dy G q)≠ 0)
    (hX: ∀ᶠ q in nhds p,zaa dx G q ⬝ᵥ V q=0)
    (hY: ∀ᶠ q in nhds p,zaa dy G q ⬝ᵥ V q=0):
    zgm τ G (reconstruct G ux uy V) dx dx p=
      2 * ((Complex.I / (τ:ℂ)) * ux p + zaa dx ux p -
        zfU G ux uy dx dx p - zdc G dx dx p ⬝ᵥ V p):=by
  obtain ⟨hx,hy⟩:=zJ8 hD hX hY (ux:=ux) (uy:=uy)
  rw [zJp τ hG hZ,zOM hD.self_of_nhds]
  simp only [zaa,hx.fderiv_eq,hx.self_of_nhds,
    hy.self_of_nhds,zfU]
  simp only [dx,Complex.ofReal_one,one_mul]
  ring
lemma Zqt (τ:ℝ) {G V:Field n} {ux uy:Scalar}
    (hG:ContDiff ℝ ∞ G) {p:Base}
    (hZ:DifferentiableAt ℝ (reconstruct G ux uy V) p)
    (hD: ∀ᶠ q in nhds p,gramDet (zaa dx G q) (zaa dy G q)≠ 0)
    (hX: ∀ᶠ q in nhds p,zaa dx G q ⬝ᵥ V q=0)
    (hY: ∀ᶠ q in nhds p,zaa dy G q ⬝ᵥ V q=0):
    zgm τ G (reconstruct G ux uy V) dx dy p=
      (Complex.I / (τ:ℂ)) * uy p + zaa dx uy p + zaa dy ux p -
        2 * zfU G ux uy dx dy p - 2 * (zdc G dx dy p ⬝ᵥ V p):=by
  obtain ⟨hx,hy⟩:=zJ8 hD hX hY (ux:=ux) (uy:=uy)
  rw [zJp τ hG hZ,zOM hD.self_of_nhds]
  simp only [zaa,hx.fderiv_eq,hy.fderiv_eq,hx.self_of_nhds,
    hy.self_of_nhds,zfU]
  simp only [dx,dy,Complex.ofReal_one,Complex.ofReal_zero,one_mul,zero_mul,add_zero]
  ring
lemma Zqu (τ:ℝ) {G V:Field n} {ux uy:Scalar}
    (hG:ContDiff ℝ ∞ G) {p:Base}
    (hZ:DifferentiableAt ℝ (reconstruct G ux uy V) p)
    (hD: ∀ᶠ q in nhds p,gramDet (zaa dx G q) (zaa dy G q)≠ 0)
    (hX: ∀ᶠ q in nhds p,zaa dx G q ⬝ᵥ V q=0)
    (hY: ∀ᶠ q in nhds p,zaa dy G q ⬝ᵥ V q=0):
    zgm τ G (reconstruct G ux uy V) dy dy p=
      2 * (zaa dy uy p - zfU G ux uy dy dy p -
        zdc G dy dy p ⬝ᵥ V p):=by
  obtain ⟨hx,hy⟩:=zJ8 hD hX hY (ux:=ux) (uy:=uy)
  rw [zJp τ hG hZ,zOM hD.self_of_nhds]
  simp only [zaa,hy.fderiv_eq,hx.self_of_nhds,
    hy.self_of_nhds,zfU]
  simp only [dy,Complex.ofReal_zero,zero_mul,add_zero,mul_zero]
  ring
public def zbQ (G:Field n):Field n:=zdc G dy dy
public def zfN (G:Field n) (v w:Base) (p:Base):ℂ:=
  (zdc G v w p ⬝ᵥ zbQ G p) / (zbQ G p ⬝ᵥ zbQ G p)
public def zi5 (G V₀:Field n) (ux uy hyy:Scalar):Field n:=fun p=>
  V₀ p + ((zaa dy uy p - zfU G ux uy dy dy p - hyy p / 2) /
    (zbQ G p ⬝ᵥ zbQ G p)) • zbQ G p
lemma zKx (G V₀:Field n) (ux uy hyy:Scalar) (p v w:Base):
    zdc G v w p ⬝ᵥ zi5 G V₀ ux uy hyy p=
      zdc G v w p ⬝ᵥ V₀ p + zfN G v w p *
        (zaa dy uy p - zfU G ux uy dy dy p - hyy p / 2):=by
  simp only [zi5,dotProduct_add,dotProduct_smul,smul_eq_mul,zfN]
  ring
lemma ZuL (G V₀:Field n) (ux uy hyy:Scalar) (p:Base)
    (hb:zbQ G p ⬝ᵥ zbQ G p≠ 0)
    (hV:zbQ G p ⬝ᵥ V₀ p=0):
    zdc G dy dy p ⬝ᵥ zi5 G V₀ ux uy hyy p=
      zaa dy uy p - zfU G ux uy dy dy p - hyy p / 2:=by
  rw [zKx]
  change zbQ G p ⬝ᵥ V₀ p +
    (zbQ G p ⬝ᵥ zbQ G p) / (zbQ G p ⬝ᵥ zbQ G p) * _=_
  rw [hV,div_self hb,one_mul,zero_add]
lemma ZF2 {G V₀:Field n} {ux uy hyy:Scalar} {p:Base}
    (hD:gramDet (zaa dx G p) (zaa dy G p)≠ 0)
    (hX:zaa dx G p ⬝ᵥ V₀ p=0)
    (hY:zaa dy G p ⬝ᵥ V₀ p=0):
    zaa dx G p ⬝ᵥ zi5 G V₀ ux uy hyy p=0∧
    zaa dy G p ⬝ᵥ zi5 G V₀ ux uy hyy p=0:=by
  simp only [zi5,dotProduct_add,dotProduct_smul,smul_eq_mul,hX,hY,
    zbQ,zdc,zKy _ _ _ hD,zKz _ _ _ hD,
    mul_zero,zero_add,and_self]
lemma ZF3 {G V₀:Field n} {ux uy hyy:Scalar} {p:Base}
    (hD: ∀ᶠ q in nhds p,gramDet (zaa dx G q) (zaa dy G q)≠ 0)
    (hX: ∀ᶠ q in nhds p,zaa dx G q ⬝ᵥ V₀ q=0)
    (hY: ∀ᶠ q in nhds p,zaa dy G q ⬝ᵥ V₀ q=0):
    (∀ᶠ q in nhds p,zaa dx G q ⬝ᵥ zi5 G V₀ ux uy hyy q=0)∧
    (∀ᶠ q in nhds p,zaa dy G q ⬝ᵥ zi5 G V₀ ux uy hyy q=0):=by
  have hh: ∀ᶠ q in nhds p,
      zaa dx G q ⬝ᵥ zi5 G V₀ ux uy hyy q=0∧
      zaa dy G q ⬝ᵥ zi5 G V₀ ux uy hyy q=0:=by
    filter_upwards [hD,hX,hY] with q hd hx hy
    exact ZF2 hd hx hy
  exact ⟨hh.mono fun _ h=>h.1,hh.mono fun _ h=>h.2⟩
public def znc (G:Field n) (ux uy:Scalar) (p:Base):ℂ:=
  zaa dx ux p - zfU G ux uy dx dx p -
    zfN G dx dx p * (zaa dy uy p - zfU G ux uy dy dy p)
public def zlv (G:Field n) (ux uy:Scalar) (p:Base):ℂ:=
  zaa dx uy p + zaa dy ux p - 2 * zfU G ux uy dx dy p -
    2 * zfN G dx dy p * (zaa dy uy p - zfU G ux uy dy dy p)
public def zgx (G V₀:Field n) (hxx hyy:Scalar) (p:Base):ℂ:=
  hxx p / 2 + zdc G dx dx p ⬝ᵥ V₀ p - zfN G dx dx p * hyy p / 2
public def zf2 (G V₀:Field n) (hxy hyy:Scalar) (p:Base):ℂ:=
  hxy p + 2 * (zdc G dx dy p ⬝ᵥ V₀ p) - zfN G dx dy p * hyy p
lemma ZF4 (τ:ℝ) {G V₀:Field n} {ux uy hxx hxy hyy:Scalar}
    (hG:ContDiff ℝ ∞ G) {p:Base}
    (hZ:DifferentiableAt ℝ (reconstruct G ux uy (zi5 G V₀ ux uy hyy)) p)
    (hD: ∀ᶠ q in nhds p,gramDet (zaa dx G q) (zaa dy G q)≠ 0)
    (hX: ∀ᶠ q in nhds p,zaa dx G q ⬝ᵥ V₀ q=0)
    (hY: ∀ᶠ q in nhds p,zaa dy G q ⬝ᵥ V₀ q=0)
    (hb:zbQ G p ⬝ᵥ zbQ G p≠ 0)
    (hV:zbQ G p ⬝ᵥ V₀ p=0):
    let Z:=reconstruct G ux uy (zi5 G V₀ ux uy hyy)
    (zgm τ G Z dx dx p - hxx p=
      2 * ((Complex.I / (τ:ℂ)) * ux p + znc G ux uy p - zgx G V₀ hxx hyy p))∧
    (zgm τ G Z dx dy p - hxy p=
      (Complex.I / (τ:ℂ)) * uy p + zlv G ux uy p - zf2 G V₀ hxy hyy p)∧
    zgm τ G Z dy dy p=hyy p:=by
  obtain ⟨hx,hy⟩:=ZF3 hD hX hY
    (ux:=ux) (uy:=uy) (hyy:=hyy)
  constructor
  · rw [Zqs τ hG hZ hD hx hy,zKx]
    unfold znc zgx
    ring
  constructor
  · rw [Zqt τ hG hZ hD hx hy,zKx]
    unfold zlv zf2
    ring
  · rw [Zqu τ hG hZ hD hx hy,
      ZuL G V₀ ux uy hyy p hb hV]
    ring
end Elimination
section Parametrix
variable {n:ℕ}
public def znU (τ:ℝ) (G V₀:Field n) (hxx hyy:Scalar):Scalar:=
  fun p=>((τ:ℂ) / Complex.I) * zgx G V₀ hxx hyy p
public def znV (τ:ℝ) (G V₀:Field n) (hxy hyy:Scalar):Scalar:=
  fun p=>((τ:ℂ) / Complex.I) * zf2 G V₀ hxy hyy p
public def zr3 (τ:ℝ) (G V₀:Field n) (hxx hxy hyy:Scalar):Field n:=
  let ux:=znU τ G V₀ hxx hyy
  let uy:=znV τ G V₀ hxy hyy
  reconstruct G ux uy (zi5 G V₀ ux uy hyy)
lemma zTB {τ:ℝ} (hτ:τ≠ 0):
    (Complex.I / (τ:ℂ)) * ((τ:ℂ) / Complex.I)=1:=by
  have htc:(τ:ℂ)≠ 0:=Complex.ofReal_ne_zero.mpr hτ
  field_simp
lemma ZyQ {τ:ℝ} (hτ:τ≠ 0) {G V₀:Field n}
    {hxx hxy hyy:Scalar} (hG:ContDiff ℝ ∞ G) {p:Base}
    (hZ:DifferentiableAt ℝ (zr3 τ G V₀ hxx hxy hyy) p)
    (hD: ∀ᶠ q in nhds p,gramDet (zaa dx G q) (zaa dy G q)≠ 0)
    (hX: ∀ᶠ q in nhds p,zaa dx G q ⬝ᵥ V₀ q=0)
    (hY: ∀ᶠ q in nhds p,zaa dy G q ⬝ᵥ V₀ q=0)
    (hb:zbQ G p ⬝ᵥ zbQ G p≠ 0)
    (hV:zbQ G p ⬝ᵥ V₀ p=0):
    let ux:=znU τ G V₀ hxx hyy
    let uy:=znV τ G V₀ hxy hyy
    let Z:=zr3 τ G V₀ hxx hxy hyy
    (zgm τ G Z dx dx p - hxx p=2 * znc G ux uy p)∧
    (zgm τ G Z dx dy p - hxy p=zlv G ux uy p)∧
    zgm τ G Z dy dy p=hyy p:=by
  obtain ⟨hxx',hxy',hyy'⟩:=ZF4 τ hG hZ hD hX hY hb hV
    (hxx:=hxx) (hxy:=hxy) (hyy:=hyy)
  refine ⟨hxx'.trans ?_,hxy'.trans ?_,hyy'⟩
  · simp only [znU,← mul_assoc,zTB hτ,one_mul]
    ring
  · simp only [znV,← mul_assoc,zTB hτ,one_mul]
    ring
end Parametrix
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
lemma zeg {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G:Base→ E} {p:Base} (hG:ContDiffAt ℝ ∞ G p) (v:Base):
    ContDiffAt ℝ ∞ (zaa v G) p:=
  (hG.fderiv_right (m:= ∞) (by simp)).clm_apply contDiffAt_const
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
lemma zyS {G:Field n} {ux uy:Scalar} {p:Base}
    (hG:ContDiffAt ℝ ∞ G p) (hx:ContDiffAt ℝ ∞ ux p) (hy:ContDiffAt ℝ ∞ uy p)
    (hD:gramDet (zaa dx G p) (zaa dy G p)≠ 0) (v w:Base):
    ContDiffAt ℝ ∞ (zfU G ux uy v w) p:=
  ((zTI hG hD v w).mul hx).add ((zTJ hG hD v w).mul hy)
lemma zyZ {G:Field n} {p:Base}
    (hG:ContDiffAt ℝ ∞ G p)
    (hD:gramDet (zaa dx G p) (zaa dy G p)≠ 0)
    (hb:zbQ G p ⬝ᵥ zbQ G p≠ 0) (v w:Base):
    ContDiffAt ℝ ∞ (zfN G v w) p:=
  zpS (zd2 (zpT hG hD v w)
    (zpT hG hD dy dy))
    (zd2 (zpT hG hD dy dy) (zpT hG hD dy dy)) hb
lemma ZqO {G V:Field n} {ux uy:Scalar} {p:Base}
    (hG:ContDiffAt ℝ ∞ G p) (hV:ContDiffAt ℝ ∞ V p)
    (hx:ContDiffAt ℝ ∞ ux p) (hy:ContDiffAt ℝ ∞ uy p)
    (hD:gramDet (zaa dx G p) (zaa dy G p)≠ 0):
    ContDiffAt ℝ ∞ (reconstruct G ux uy V) p:=
  (ztF (zeg hG dx) (zeg hG dy) hx hy hD).add hV
lemma ZqL {G V:Field n} {ux uy hyy:Scalar} {p:Base}
    (hG:ContDiffAt ℝ ∞ G p) (hV:ContDiffAt ℝ ∞ V p)
    (hx:ContDiffAt ℝ ∞ ux p) (hy:ContDiffAt ℝ ∞ uy p) (hyy':ContDiffAt ℝ ∞ hyy p)
    (hD:gramDet (zaa dx G p) (zaa dy G p)≠ 0)
    (hb:zbQ G p ⬝ᵥ zbQ G p≠ 0):
    ContDiffAt ℝ ∞ (zi5 G V ux uy hyy) p:=by
  have hB:=zpT hG hD dy dy
  exact hV.add ((zpS
    (((zeg hy dy).sub (zyS hG hx hy hD dy dy)).sub
      (hyy'.div_const 2)) (zd2 hB hB) hb).smul hB)
lemma zyY {G V:Field n} {hxx hyy:Scalar} {p:Base}
    (hG:ContDiffAt ℝ ∞ G p) (hV:ContDiffAt ℝ ∞ V p)
    (hxx':ContDiffAt ℝ ∞ hxx p) (hyy':ContDiffAt ℝ ∞ hyy p)
    (hD:gramDet (zaa dx G p) (zaa dy G p)≠ 0)
    (hb:zbQ G p ⬝ᵥ zbQ G p≠ 0):
    ContDiffAt ℝ ∞ (zgx G V hxx hyy) p:=
  ((hxx'.div_const 2).add (zd2 (zpT hG hD dx dx) hV)).sub
    (((zyZ hG hD hb dx dx).mul hyy').div_const 2)
lemma zoJ {G V:Field n} {hxy hyy:Scalar} {p:Base}
    (hG:ContDiffAt ℝ ∞ G p) (hV:ContDiffAt ℝ ∞ V p)
    (hxy':ContDiffAt ℝ ∞ hxy p) (hyy':ContDiffAt ℝ ∞ hyy p)
    (hD:gramDet (zaa dx G p) (zaa dy G p)≠ 0)
    (hb:zbQ G p ⬝ᵥ zbQ G p≠ 0):
    ContDiffAt ℝ ∞ (zf2 G V hxy hyy) p:=
  (hxy'.add (contDiffAt_const.mul (zd2 (zpT hG hD dx dy) hV))).sub
    ((zyZ hG hD hb dx dy).mul hyy')
lemma ZqK (τ:ℝ) {G V:Field n} {hxx hxy hyy:Scalar} {p:Base}
    (hG:ContDiffAt ℝ ∞ G p) (hV:ContDiffAt ℝ ∞ V p)
    (hxx':ContDiffAt ℝ ∞ hxx p) (hxy':ContDiffAt ℝ ∞ hxy p)
    (hyy':ContDiffAt ℝ ∞ hyy p)
    (hD:gramDet (zaa dx G p) (zaa dy G p)≠ 0)
    (hb:zbQ G p ⬝ᵥ zbQ G p≠ 0):
    ContDiffAt ℝ ∞ (zr3 τ G V hxx hxy hyy) p:=by
  have hx:ContDiffAt ℝ ∞ (znU τ G V hxx hyy) p:=
    contDiffAt_const.mul (zyY hG hV hxx' hyy' hD hb)
  have hy:ContDiffAt ℝ ∞ (znV τ G V hxy hyy) p:=
    contDiffAt_const.mul (zoJ hG hV hxy' hyy' hD hb)
  exact ZqO hG
    (ZqL hG hV hx hy hyy' hD hb) hx hy hD
end SmoothFormulas
section LinearStructure
variable {n:ℕ}
lemma zsB {a:ℂ} {f:Scalar} {p:Base}
    (hf:DifferentiableAt ℝ f p) (v:Base):
    zaa v (fun q=>a * f q) p=a * zaa v f p:=by
  have hh:=(hf.hasFDerivAt.const_mul a).fderiv
  simp only [zaa,hh,smul_apply,smul_eq_mul]
lemma Zhi (X Y:Ambient n) (a ux uy:ℂ):
    zgT X Y (a * ux) (a * uy)=a • zgT X Y ux uy:=by
  have hx:liftX X Y (a * ux) (a * uy)=a * liftX X Y ux uy:=by
    unfold liftX
    ring
  have hy:liftY X Y (a * ux) (a * uy)=a * liftY X Y ux uy:=by
    unfold liftY
    ring
  simp only [zgT,hx,hy,smul_add,smul_smul]
lemma ztD (G:Field n) (ux uy:Scalar) (p v w:Base) (a:ℂ):
    zfU G (fun q=>a * ux q) (fun q=>a * uy q) v w p=
      a * zfU G ux uy v w p:=by
  unfold zfU
  ring
lemma Zem (G:Field n) {ux uy:Scalar} {p:Base}
    (hx:DifferentiableAt ℝ ux p) (hy:DifferentiableAt ℝ uy p) (a:ℂ):
    znc G (fun q=>a * ux q) (fun q=>a * uy q) p=a * znc G ux uy p:=by
  unfold znc
  rw [zsB hx,zsB hy,ztD,ztD]
  ring
lemma Zen (G:Field n) {ux uy:Scalar} {p:Base}
    (hx:DifferentiableAt ℝ ux p) (hy:DifferentiableAt ℝ uy p) (a:ℂ):
    zlv G (fun q=>a * ux q) (fun q=>a * uy q) p=a * zlv G ux uy p:=by
  unfold zlv
  rw [zsB hx,zsB hy,zsB hy,
    ztD,ztD]
  ring
lemma Zqw (τ:ℝ) (G:Field n) {Z W:Field n} {p:Base}
    (hZ:DifferentiableAt ℝ Z p) (hW:DifferentiableAt ℝ W p) (v w:Base):
    zgm τ G (fun q=>Z q - W q) v w p=
      zgm τ G Z v w p - zgm τ G W v w p:=by
  unfold zgm zlo covector
  rw [zFp hZ hW,zFp hZ hW]
  simp only [dotProduct_sub]
  ring
lemma zJr (τ:ℝ) {G Z:Field n} {p:Base}
    (hG:ContDiffAt ℝ ∞ G p) (hZ:ContDiffAt ℝ ∞ Z p) (v w:Base):
    ContDiffAt ℝ ∞ (zgm τ G Z v w) p:=by
  have hX:=zeg hG v
  have hY:=zeg hG w
  have hZv:=zeg hZ v
  have hZw:=zeg hZ w
  exact ((zd2 hX hZw).add (zd2 hY hZv)).add
    (contDiffAt_const.mul ((contDiffAt_const.mul (zd2 hY hZ)).add
      (contDiffAt_const.mul (zd2 hX hZ))))
public abbrev Tensor:=Base→ Fin 3→ ℂ
public def zlD (hxx hxy hyy:Scalar):Tensor:=fun p=> ![hxx p,hxy p,hyy p]
public def component (h:Tensor) (i:Fin 3):Scalar:=fun p=>h p i
public def zfj (τ:ℝ) (G Z:Field n):Tensor:=
  zlD (zgm τ G Z dx dx) (zgm τ G Z dx dy)
    (zgm τ G Z dy dy)
public def zeu (τ:ℝ) (G V:Field n) (h:Tensor):Field n:=
  zr3 τ G V (component h 0) (component h 1) (component h 2)
public def zlH (τ:ℝ) (G:Field n) (h:Tensor):Field n:=
  zeu τ G (fun _=>0) h
public def residual (τ:ℝ) (G:Field n) (h:Tensor) (Z:Field n):Tensor:=
  fun p=>zfj τ G Z p - h p
public def zbR (τ:ℝ) (G V:Field n) (h:Tensor):ℕ→ Field n
  | 0=>zeu τ G V h
  | j + 1=>fun p=>zbR τ G V h j p -
      zlH τ G (residual τ G h (zbR τ G V h j)) p
lemma zC9 (τ:ℝ) {G V:Field n} {h:Tensor} {p:Base}
    (hG:ContDiffAt ℝ ∞ G p) (hV:ContDiffAt ℝ ∞ V p) (hh:ContDiffAt ℝ ∞ h p)
    (hD:gramDet (zaa dx G p) (zaa dy G p)≠ 0)
    (hb:zbQ G p ⬝ᵥ zbQ G p≠ 0):
    ContDiffAt ℝ ∞ (zeu τ G V h) p:=
  ZqK τ hG hV (contDiffAt_pi.mp hh 0) (contDiffAt_pi.mp hh 1)
    (contDiffAt_pi.mp hh 2) hD hb
lemma zTN (τ:ℝ) {G:Field n} {h:Tensor} {p:Base}
    (hG:ContDiffAt ℝ ∞ G p) (hh:ContDiffAt ℝ ∞ h p)
    (hD:gramDet (zaa dx G p) (zaa dy G p)≠ 0)
    (hb:zbQ G p ⬝ᵥ zbQ G p≠ 0):
    ContDiffAt ℝ ∞ (zlH τ G h) p:=
  zC9 τ hG contDiffAt_const hh hD hb
lemma zTH (τ:ℝ) {G Z:Field n} {p:Base}
    (hG:ContDiffAt ℝ ∞ G p) (hZ:ContDiffAt ℝ ∞ Z p):
    ContDiffAt ℝ ∞ (zfj τ G Z) p:=by
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact zJr τ hG hZ dx dx
  · exact zJr τ hG hZ dx dy
  · exact zJr τ hG hZ dy dy
lemma ztE (τ:ℝ) {G Z:Field n} {h:Tensor} {p:Base}
    (hG:ContDiffAt ℝ ∞ G p) (hZ:ContDiffAt ℝ ∞ Z p) (hh:ContDiffAt ℝ ∞ h p):
    ContDiffAt ℝ ∞ (residual τ G h Z) p:=
  (zTH τ hG hZ).sub hh
lemma zJt (τ:ℝ) {G V:Field n} {h:Tensor} {p:Base}
    (hG:ContDiffAt ℝ ∞ G p) (hV:ContDiffAt ℝ ∞ V p) (hh:ContDiffAt ℝ ∞ h p)
    (hD:gramDet (zaa dx G p) (zaa dy G p)≠ 0)
    (hb:zbQ G p ⬝ᵥ zbQ G p≠ 0) (j:ℕ):
    ContDiffAt ℝ ∞ (zbR τ G V h j) p:=by
  induction j with
  | zero=>exact zC9 τ hG hV hh hD hb
  | succ j ih=>exact ih.sub (zTN τ hG (ztE τ hG ih hh) hD hb)
lemma zJo (τ:ℝ) (G:Field n) {Z W:Field n} {p:Base}
    (hZ:DifferentiableAt ℝ Z p) (hW:DifferentiableAt ℝ W p):
    zfj τ G (fun q=>Z q - W q) p=zfj τ G Z p - zfj τ G W p:=by
  ext i
  fin_cases i <;> simp [zfj,zlD,Zqw τ G hZ hW]
lemma ZO8 (τ:ℝ) {G V:Field n} {h:Tensor} {p:Base}
    (hG:ContDiffAt ℝ ∞ G p) (hV:ContDiffAt ℝ ∞ V p) (hh:ContDiffAt ℝ ∞ h p)
    (hD:gramDet (zaa dx G p) (zaa dy G p)≠ 0)
    (hb:zbQ G p ⬝ᵥ zbQ G p≠ 0) (j:ℕ):
    residual τ G h (zbR τ G V h (j + 1)) p=
      - residual τ G (residual τ G h (zbR τ G V h j))
        (zlH τ G (residual τ G h (zbR τ G V h j))) p:=by
  have hZ:=zJt τ hG hV hh hD hb j
  have hW:=zTN τ hG (ztE τ hG hZ hh) hD hb
  simp only [zbR,residual,
    zJo τ G (hZ.differentiableAt (by simp)) (hW.differentiableAt (by simp))]
  abel
public def zil (G V:Field n) (h:Tensor):Tensor:=
  let kx:=zgx G V (component h 0) (component h 2)
  let ky:=zf2 G V (component h 1) (component h 2)
  zlD (fun p=>2 * znc G kx ky p) (zlv G kx ky) (fun _=>0)
lemma zJv {G:Field n} {ux uy:Scalar} {p:Base}
    (hG:ContDiffAt ℝ ∞ G p) (hx:ContDiffAt ℝ ∞ ux p) (hy:ContDiffAt ℝ ∞ uy p)
    (hD:gramDet (zaa dx G p) (zaa dy G p)≠ 0)
    (hb:zbQ G p ⬝ᵥ zbQ G p≠ 0):
    ContDiffAt ℝ ∞ (znc G ux uy) p:=by
  exact ((zeg hx dx).sub (zyS hG hx hy hD dx dx)).sub
    ((zyZ hG hD hb dx dx).mul
      ((zeg hy dy).sub (zyS hG hx hy hD dy dy)))
lemma ZqP {G:Field n} {ux uy:Scalar} {p:Base}
    (hG:ContDiffAt ℝ ∞ G p) (hx:ContDiffAt ℝ ∞ ux p) (hy:ContDiffAt ℝ ∞ uy p)
    (hD:gramDet (zaa dx G p) (zaa dy G p)≠ 0)
    (hb:zbQ G p ⬝ᵥ zbQ G p≠ 0):
    ContDiffAt ℝ ∞ (zlv G ux uy) p:=by
  exact (((zeg hy dx).add (zeg hx dy)).sub
    (contDiffAt_const.mul (zyS hG hx hy hD dx dy))).sub
    ((contDiffAt_const.mul (zyZ hG hD hb dx dy)).mul
      ((zeg hy dy).sub (zyS hG hx hy hD dy dy)))
lemma zJs {G V:Field n} {h:Tensor} {p:Base}
    (hG:ContDiffAt ℝ ∞ G p) (hV:ContDiffAt ℝ ∞ V p) (hh:ContDiffAt ℝ ∞ h p)
    (hD:gramDet (zaa dx G p) (zaa dy G p)≠ 0)
    (hb:zbQ G p ⬝ᵥ zbQ G p≠ 0):
    ContDiffAt ℝ ∞ (zil G V h) p:=by
  have hx:=zyY hG hV (contDiffAt_pi.mp hh 0) (contDiffAt_pi.mp hh 2) hD hb
  have hy:=zoJ hG hV (contDiffAt_pi.mp hh 1) (contDiffAt_pi.mp hh 2) hD hb
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact contDiffAt_const.mul (zJv hG hx hy hD hb)
  · exact ZqP hG hx hy hD hb
  · exact contDiffAt_const
lemma ZeF {τ:ℝ} (hτ:τ≠ 0) {G V:Field n}
    {h:Tensor} (hG:ContDiff ℝ ∞ G) {p:Base}
    (hVsm:ContDiffAt ℝ ∞ V p) (hh:ContDiffAt ℝ ∞ h p)
    (hD: ∀ᶠ q in nhds p,gramDet (zaa dx G q) (zaa dy G q)≠ 0)
    (hX: ∀ᶠ q in nhds p,zaa dx G q ⬝ᵥ V q=0)
    (hY: ∀ᶠ q in nhds p,zaa dy G q ⬝ᵥ V q=0)
    (hb:zbQ G p ⬝ᵥ zbQ G p≠ 0)
    (hV:zbQ G p ⬝ᵥ V p=0):
    residual τ G h (zeu τ G V h) p=
      ((τ:ℂ) / Complex.I) • zil G V h p:=by
  have hs:=zC9 τ hG.contDiffAt hVsm hh hD.self_of_nhds hb
  have hx:=zyY hG.contDiffAt hVsm (contDiffAt_pi.mp hh 0)
    (contDiffAt_pi.mp hh 2) hD.self_of_nhds hb
  have hy:=zoJ hG.contDiffAt hVsm (contDiffAt_pi.mp hh 1)
    (contDiffAt_pi.mp hh 2) hD.self_of_nhds hb
  obtain ⟨hxx,hxy,hyy⟩:=ZyQ hτ hG
    (hs.differentiableAt (by simp)) hD hX hY hb hV
  have hlx:=Zem G (hx.differentiableAt (by simp))
    (hy.differentiableAt (by simp)) ((τ:ℂ) / Complex.I)
  have hly:=Zen G (hx.differentiableAt (by simp))
    (hy.differentiableAt (by simp)) ((τ:ℂ) / Complex.I)
  unfold znU znV component at hxx hxy
  rw [hlx] at hxx
  rw [hly] at hxy
  unfold component at hyy
  unfold residual zfj zeu zil component
  ext i
  fin_cases i
  · simpa [residual,zfj,zlD,zeu,zil,
      mul_assoc,mul_left_comm] using hxx
  · simpa [residual,zfj,zlD,zeu,zil] using hxy
  · simp [zlD,hyy]
lemma ZN4 (G:Field n) (hxx hyy:Scalar) (a:ℂ):
    zgx G (fun _=>0) (fun q=>a * hxx q) (fun q=>a * hyy q)=
      fun q=>a * zgx G (fun _=>0) hxx hyy q:=by
  funext q
  simp only [zgx,dotProduct_zero]
  ring
lemma ZN7 (G:Field n) (hxy hyy:Scalar) (a:ℂ):
    zf2 G (fun _=>0) (fun q=>a * hxy q) (fun q=>a * hyy q)=
      fun q=>a * zf2 G (fun _=>0) hxy hyy q:=by
  funext q
  simp only [zf2,dotProduct_zero]
  ring
lemma Zvb (G:Field n) {h:Tensor} {p:Base}
    (hG:ContDiffAt ℝ ∞ G p) (hh:ContDiffAt ℝ ∞ h p)
    (hD:gramDet (zaa dx G p) (zaa dy G p)≠ 0)
    (hb:zbQ G p ⬝ᵥ zbQ G p≠ 0) (a:ℂ):
    zil G (fun _=>0) (fun q=>a • h q) p=
      a • zil G (fun _=>0) h p:=by
  have hx:=zyY (V:=fun _=>0) hG contDiffAt_const (contDiffAt_pi.mp hh 0)
    (contDiffAt_pi.mp hh 2) hD hb
  have hy:=zoJ (V:=fun _=>0) hG contDiffAt_const (contDiffAt_pi.mp hh 1)
    (contDiffAt_pi.mp hh 2) hD hb
  have hcx (i:Fin 3):component (fun q=>a • h q) i=fun q=>a * component h i q:=rfl
  simp only [zil,hcx,ZN4,ZN7]
  ext i
  fin_cases i
  · simp [zlD]
    unfold component
    rw [Zem G (hx.differentiableAt (by simp)) (hy.differentiableAt (by simp)) a]
    ring
  · simp [zlD]
    exact Zen G (hx.differentiableAt (by simp)) (hy.differentiableAt (by simp)) a
  · simp [zlD]
lemma ZN8 (G:Field n) {ux uy vx vy:Scalar} {p:Base}
    (hx:ux=ᶠ[nhds p] vx) (hy:uy=ᶠ[nhds p] vy):
    znc G ux uy p=znc G vx vy p:=by
  simp only [znc,zaa,hx.fderiv_eq,hy.fderiv_eq,zfU,
    hx.self_of_nhds,hy.self_of_nhds]
lemma ZN9 (G:Field n) {ux uy vx vy:Scalar} {p:Base}
    (hx:ux=ᶠ[nhds p] vx) (hy:uy=ᶠ[nhds p] vy):
    zlv G ux uy p=zlv G vx vy p:=by
  simp only [zlv,zaa,hx.fderiv_eq,hy.fderiv_eq,zfU,
    hx.self_of_nhds,hy.self_of_nhds]
lemma Zva (G V:Field n) {h k:Tensor} {p:Base}
    (he:h=ᶠ[nhds p] k):zil G V h p=zil G V k p:=by
  have hx:zgx G V (component h 0) (component h 2)=ᶠ[nhds p]
      zgx G V (component k 0) (component k 2):=by
    filter_upwards [he] with q hq
    simp only [zgx,component,hq]
  have hy:zf2 G V (component h 1) (component h 2)=ᶠ[nhds p]
      zf2 G V (component k 1) (component k 2):=by
    filter_upwards [he] with q hq
    simp only [zf2,component,hq]
  unfold zil zlD
  dsimp only
  rw [ZN8 G hx hy,ZN9 G hx hy]
public def zlV (G V:Field n) (h:Tensor):ℕ→ Tensor
  | 0=>zil G V h
  | j + 1=>zil G (fun _=>0) (zlV G V h j)
lemma zTK {G V:Field n} {h:Tensor} {p:Base}
    (hG:ContDiffAt ℝ ∞ G p) (hV:ContDiffAt ℝ ∞ V p) (hh:ContDiffAt ℝ ∞ h p)
    (hD:gramDet (zaa dx G p) (zaa dy G p)≠ 0)
    (hb:zbQ G p ⬝ᵥ zbQ G p≠ 0) (j:ℕ):
    ContDiffAt ℝ ∞ (zlV G V h j) p:=by
  induction j with
  | zero=>exact zJs hG hV hh hD hb
  | succ j ih=>exact zJs hG contDiffAt_const ih hD hb
lemma ZeG {τ:ℝ} (hτ:τ≠ 0) {G V:Field n}
    {h:Tensor} (hG:ContDiff ℝ ∞ G) {U:Set Base} (hU:IsOpen U)
    (hVsm:ContDiffOn ℝ ∞ V U) (hh:ContDiffOn ℝ ∞ h U)
    (hD: ∀ q∈ U,gramDet (zaa dx G q) (zaa dy G q)≠ 0)
    (hX: ∀ q∈ U,zaa dx G q ⬝ᵥ V q=0)
    (hY: ∀ q∈ U,zaa dy G q ⬝ᵥ V q=0)
    (hb: ∀ q∈ U,zbQ G q ⬝ᵥ zbQ G q≠ 0)
    (hV: ∀ q∈ U,zbQ G q ⬝ᵥ V q=0) (j:ℕ):
    ∀ p∈ U,residual τ G h (zbR τ G V h j) p=
      ((-((τ:ℂ) / Complex.I)) ^ j * ((τ:ℂ) / Complex.I)) • zlV G V h j p:=by
  have hDe (p:Base) (hp:p∈ U): ∀ᶠ q in nhds p,gramDet (zaa dx G q) (zaa dy G q)≠ 0:=
    by
      filter_upwards [hU.mem_nhds hp] with q hq
      exact hD q hq
  have hXe (p:Base) (hp:p∈ U): ∀ᶠ q in nhds p,zaa dx G q ⬝ᵥ V q=0:=
    by
      filter_upwards [hU.mem_nhds hp] with q hq
      exact hX q hq
  have hYe (p:Base) (hp:p∈ U): ∀ᶠ q in nhds p,zaa dy G q ⬝ᵥ V q=0:=
    by
      filter_upwards [hU.mem_nhds hp] with q hq
      exact hY q hq
  have hvAt (p:Base) (hp:p∈ U):ContDiffAt ℝ ∞ V p:=(hVsm p hp).contDiffAt (hU.mem_nhds hp)
  have hhAt (p:Base) (hp:p∈ U):ContDiffAt ℝ ∞ h p:=(hh p hp).contDiffAt (hU.mem_nhds hp)
  induction j with
  | zero=>
    intro p hp
    simpa only [zbR,zlV,pow_zero,one_mul] using
      ZeF hτ hG (hvAt p hp) (hhAt p hp) (hDe p hp)
        (hXe p hp) (hYe p hp) (hb p hp) (hV p hp)
  | succ j ih=>
    intro p hp
    let a:ℂ:=(-((τ:ℂ) / Complex.I)) ^ j * ((τ:ℂ) / Complex.I)
    have hre:residual τ G h (zbR τ G V h j)=ᶠ[nhds p]
        fun q=>a • zlV G V h j q:=by
      filter_upwards [hU.mem_nhds hp] with q hq
      exact ih q hq
    have hs:=zJt τ hG.contDiffAt (hvAt p hp) (hhAt p hp) (hD p hp) (hb p hp) j
    have hr:=ztE τ hG.contDiffAt hs (hhAt p hp)
    have hzeroX: ∀ᶠ q in nhds p,zaa dx G q ⬝ᵥ (0:Ambient n)=0:=
      Filter.Eventually.of_forall fun q=>dotProduct_zero _
    have hzeroY: ∀ᶠ q in nhds p,zaa dy G q ⬝ᵥ (0:Ambient n)=0:=
      Filter.Eventually.of_forall fun q=>dotProduct_zero _
    rw [ZO8 τ hG.contDiffAt (hvAt p hp) (hhAt p hp) (hD p hp) (hb p hp)]
    rw [show zlH τ G (residual τ G h (zbR τ G V h j))=
      zeu τ G (fun _=>0) (residual τ G h (zbR τ G V h j)) from rfl]
    rw [ZeF hτ hG contDiffAt_const hr (hDe p hp)
      hzeroX hzeroY (hb p hp) (dotProduct_zero _)]
    rw [Zva G (fun _=>0) hre]
    rw [Zvb G hG.contDiffAt
      (zTK hG.contDiffAt (hvAt p hp) (hhAt p hp) (hD p hp) (hb p hp) j)
      (hD p hp) (hb p hp) a]
    simp only [smul_smul,← neg_smul,zlV]
    congr 1
    dsimp [a]
    ring
public def zXx (G V:Field n):Field n:=
  let kx:=zgx G V (fun _=>0) (fun _=>0)
  let ky:=zf2 G V (fun _=>0) (fun _=>0)
  fun p=>zgT (zaa dx G p) (zaa dy G p) (kx p) (ky p) +
    ((zaa dy ky p - zfU G kx ky dy dy p) /
      (zbQ G p ⬝ᵥ zbQ G p)) • zbQ G p
lemma Xos (τ:ℝ) {G V:Field n} {p:Base}
    (hG:ContDiffAt ℝ ∞ G p) (hV:ContDiffAt ℝ ∞ V p)
    (hD:gramDet (zaa dx G p) (zaa dy G p)≠ 0)
    (hb:zbQ G p ⬝ᵥ zbQ G p≠ 0):
    zeu τ G V (fun _=>0) p=
      V p + ((τ:ℂ) / Complex.I) • zXx G V p:=by
  have hy:ContDiffAt ℝ ∞ (zf2 G V (fun _=>0) (fun _=>0)) p:=
    zoJ hG hV contDiffAt_const contDiffAt_const hD hb
  unfold zeu zr3 znU znV
    reconstruct zi5 zXx component
  dsimp only [Pi.zero_apply]
  rw [zsB (hy.differentiableAt (by simp)),ztD,Zhi]
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring
lemma zEA (τ:ℝ) (G:Field n) {V W:Field n} {h k:Tensor} {p:Base}
    (hv:V=ᶠ[nhds p] W) (hh:h=ᶠ[nhds p] k):
    zeu τ G V h p=zeu τ G W k p:=by
  have hx:znU τ G V (component h 0) (component h 2)=ᶠ[nhds p]
      znU τ G W (component k 0) (component k 2):=by
    filter_upwards [hv,hh] with q hvq hhq
    simp only [znU,zgx,component,hvq,hhq]
  have hy:znV τ G V (component h 1) (component h 2)=ᶠ[nhds p]
      znV τ G W (component k 1) (component k 2):=by
    filter_upwards [hv,hh] with q hvq hhq
    simp only [znV,zf2,component,hvq,hhq]
  unfold zeu zr3 reconstruct zi5
  simp only [zaa,hx.self_of_nhds,hy.self_of_nhds,hy.fderiv_eq,
    zfU,hv.self_of_nhds,component,hh.self_of_nhds]
lemma zYE (τ:ℝ) (G:Field n):
    zeu τ G (fun _=>0) (fun _=>0)=fun _=>0:=by
  unfold zeu zr3 reconstruct zi5
    znU znV zgx zf2 zfU
    zgT liftX liftY component zaa
  simp
lemma zC8 (τ:ℝ) (G:Field n) {Z W:Field n} {p:Base}
    (he:Z=ᶠ[nhds p] W):zfj τ G Z p=zfj τ G W p:=by
  unfold zfj zlD zgm zlo covector
  simp only [zaa,he.fderiv_eq,he.self_of_nhds]
lemma zTx (τ:ℝ) (G:Field n):
    zfj τ G (fun _=>0)=fun _=>0:=by
  unfold zfj zlD zgm zlo covector zaa
  simp
  ext p i
  fin_cases i <;> simp
lemma zMu (τ:ℝ) (G V:Field n) (h:Tensor)
    {U:Set Base} (hU:IsOpen U) (hV: ∀ p∈ U,V p=0) (hh: ∀ p∈ U,h p=0)
    (j:ℕ): ∀ p∈ U,zbR τ G V h j p=0:=by
  have hVe (p:Base) (hp:p∈ U):V=ᶠ[nhds p] fun _=>0:=by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact hV q hq
  have hhe (p:Base) (hp:p∈ U):h=ᶠ[nhds p] fun _=>0:=by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact hh q hq
  induction j with
  | zero=>
    intro p hp
    change zeu τ G V h p=0
    rw [zEA τ G (hVe p hp) (hhe p hp),zYE]
  | succ j ih=>
    have hr: ∀ p∈ U,residual τ G h (zbR τ G V h j) p=0:=by
      intro p hp
      have he:zbR τ G V h j=ᶠ[nhds p] fun _=>0:=by
        filter_upwards [hU.mem_nhds hp] with q hq
        exact ih q hq
      rw [residual,zC8 τ G he,zTx,hh p hp,sub_self]
    intro p hp
    have hre:residual τ G h (zbR τ G V h j)=ᶠ[nhds p] fun _=>0:=by
      filter_upwards [hU.mem_nhds hp] with q hq
      exact hr q hq
    change zbR τ G V h j p - zlH τ G (residual τ G h (zbR τ G V h j)) p=0
    rw [ih p hp,zlH,
      zEA τ G (Filter.Eventually.of_forall fun _=>rfl) hre,zYE,sub_self]
end LinearStructure
end SR.SM
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.WE
variable {E F G H:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
public def WB (U:Set E) (s:ℝ) (m:ℕ) (C:ℝ) (f:E→ F):Prop:=
  ∀ j≤ m,∀ x∈ U,s ^ j * ‖iteratedFDerivWithin ℝ j f U x‖ ≤ C
lemma WB.zaH {U:Set E} {s C:ℝ} {m r:ℕ} {f:E→ F}
    (h:WB U s m C f) (hr:r≤ m):WB U s r C f:=
  fun j hj=>h j (hj.trans hr)
lemma WB.mono_const {U:Set E} {s C D:ℝ} {m:ℕ} {f:E→ F}
    (h:WB U s m C f) (hCD:C≤ D):WB U s m D f:=
  fun j hj x hx=>(h j hj x hx).trans hCD
lemma WB.norm_le {U:Set E} {s C:ℝ} {m:ℕ} {f:E→ F}
    (h:WB U s m C f) {x:E} (hx:x∈ U):‖f x‖ ≤ C:=by
  simpa only [pow_zero,one_mul,norm_iteratedFDerivWithin_zero] using h 0 (Nat.zero_le m) x hx
lemma WB.zgn {U:Set E} {s C:ℝ} {m:ℕ} {f:E→ F}
    (h:WB U s m C f) (hs:0 < s) {j:ℕ} (hj:j≤ m) {x:E} (hx:x∈ U):
    ‖iteratedFDerivWithin ℝ j f U x‖ ≤ C / s ^ j:=by
  apply (le_div_iff₀ (pow_pos hs j)).2
  simpa only [mul_comm] using h j hj x hx
lemma WB.zdg {U:Set E} {s t C:ℝ} {m:ℕ} {f:E→ F}
    (h:WB U s m C f) (ht:0≤ t) (hts:t≤ s):WB U t m C f:=by
  intro j hj x hx
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hts j) (norm_nonneg _)).trans (h j hj x hx)
lemma WB.add {U:Set E} (hU:UniqueDiffOn ℝ U) {s C D:ℝ} {m:ℕ} {f g:E→ F}
    (hs:0≤ s) (hf:ContDiffOn ℝ ∞ f U) (hg:ContDiffOn ℝ ∞ g U)
    (hbf:WB U s m C f) (hbg:WB U s m D g):
    WB U s m (C + D) (fun x=>f x + g x):=by
  intro j hj x hx
  rw [fun_iteratedFDerivWithin_add_apply ((hf.of_le (m:=(j:ℕ∞ω)) (by exact_mod_cast (le_top:(j:ℕ∞)≤ ⊤))).contDiffWithinAt hx)
    ((hg.of_le (m:=(j:ℕ∞ω)) (by exact_mod_cast (le_top:(j:ℕ∞)≤ ⊤))).contDiffWithinAt hx) hU hx]
  calc
    _≤ s ^ j * (‖iteratedFDerivWithin ℝ j f U x‖ + ‖iteratedFDerivWithin ℝ j g U x‖):=by
      gcongr
      exact norm_add_le _ _
    _≤ C + D:=by rw [mul_add]; exact add_le_add (hbf j hj x hx) (hbg j hj x hx)
lemma WB.linear {U:Set E} (hU:UniqueDiffOn ℝ U) {s C:ℝ} {m:ℕ} {f:E→ F}
    (hs:0≤ s) (hf:ContDiffOn ℝ ∞ f U) (hb:WB U s m C f) (L:F→L[ℝ] G):
    WB U s m (‖L‖ * C) (L ∘ f):=by
  intro j hj x hx
  calc
    _≤ s ^ j * (‖L‖ * ‖iteratedFDerivWithin ℝ j f U x‖):=by
      gcongr
      exact L.norm_iteratedFDerivWithin_comp_left (n:=j) (N:= ∞) (hf.contDiffWithinAt hx) hU hx (by exact_mod_cast (le_top:(j:ℕ∞)≤ ⊤))
    _=‖L‖ * (s ^ j * ‖iteratedFDerivWithin ℝ j f U x‖):=by ring
    _≤ ‖L‖ * C:=mul_le_mul_of_nonneg_left (hb j hj x hx) (norm_nonneg _)
lemma WB.fderivWithin {U:Set E} (hU:UniqueDiffOn ℝ U) {s C:ℝ} {m:ℕ} {f:E→ F}
    (hs:0 < s) (hb:WB U s (m + 1) C f):
    WB U s m (C / s) (fderivWithin ℝ f U):=by
  intro j hj x hx
  rw [norm_iteratedFDerivWithin_fderivWithin hU hx]
  apply (le_div_iff₀ hs).2
  have hh:=hb (j + 1) (Nat.add_le_add_right hj 1) x hx
  rw [pow_succ] at hh
  nlinarith
lemma ZSS (j:ℕ):(∑ i∈ Finset.range (j + 1),(j.choose i:ℝ))=2 ^ j:=by
  simpa only [one_pow,one_mul,show (1:ℝ) + 1=2 by norm_num] using (add_pow (1:ℝ) 1 j).symm
lemma zB6 {s C D:ℝ} (hs:0≤ s) (hC:0≤ C) (_hD:0≤ D)
    (j:ℕ) (a b:ℕ→ ℝ) (_ha: ∀ i,0≤ a i) (hb: ∀ i,0≤ b i)
    (haB: ∀ i≤ j,s ^ i * a i≤ C) (hbB: ∀ i≤ j,s ^ i * b i≤ D):
    s ^ j * (∑ i∈ Finset.range (j + 1),(j.choose i:ℝ) * a i * b (j - i))≤
      2 ^ j * C * D:=by
  calc
    _= ∑ i∈ Finset.range (j + 1),(j.choose i:ℝ) * (s ^ i * a i) *
        (s ^ (j - i) * b (j - i)):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hij:i≤ j:=Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have he:s ^ j=s ^ i * s ^ (j - i):=by rw [← pow_add,Nat.add_sub_of_le hij]
      rw [he]
      ring
    _≤ ∑ i∈ Finset.range (j + 1),(j.choose i:ℝ) * C * D:=by
      apply Finset.sum_le_sum
      intro i hi
      have hij:i≤ j:=Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hh:=mul_le_mul (haB i hij) (hbB (j - i) (Nat.sub_le j i))
        (mul_nonneg (pow_nonneg hs _) (hb _)) hC
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (j.choose i))
    _=_:=by rw [← Finset.sum_mul,← Finset.sum_mul,ZSS]
lemma WB.bilinear {U:Set E} (hU:UniqueDiffOn ℝ U) {s C D:ℝ} {m:ℕ}
    {f:E→ F} {g:E→ G} (hs:0≤ s) (hC:0≤ C) (hD:0≤ D)
    (hf:ContDiffOn ℝ ∞ f U) (hg:ContDiffOn ℝ ∞ g U)
    (hbf:WB U s m C f) (hbg:WB U s m D g)
    (B:F→L[ℝ] G→L[ℝ] H):
    WB U s m (‖B‖ * (2 ^ m * C * D)) (fun x=>B (f x) (g x)):=by
  intro j hj x hx
  calc
    _≤ s ^ j * (‖B‖ * ∑ i∈ Finset.range (j + 1),(j.choose i:ℝ) *
        ‖iteratedFDerivWithin ℝ i f U x‖ * ‖iteratedFDerivWithin ℝ (j - i) g U x‖):=by
      gcongr
      exact B.norm_iteratedFDerivWithin_le_of_bilinear (n:=j) (N:= ∞) hf hg hU hx (by exact_mod_cast (le_top:(j:ℕ∞)≤ ⊤))
    _=‖B‖ * (s ^ j * (∑ i∈ Finset.range (j + 1),(j.choose i:ℝ) *
        ‖iteratedFDerivWithin ℝ i f U x‖ * ‖iteratedFDerivWithin ℝ (j - i) g U x‖)):=by ring
    _≤ ‖B‖ * (2 ^ j * C * D):=by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg B)
      exact zB6 hs hC hD j _ _ (fun _=>norm_nonneg _) (fun _=>norm_nonneg _)
        (fun i hi=>hbf i (hi.trans hj) x hx) (fun i hi=>hbg i (hi.trans hj) x hx)
    _≤ _:=by gcongr; norm_num
lemma WB.const_smul {U:Set E} (hU:UniqueDiffOn ℝ U) {s C:ℝ}
    {m:ℕ} {f:E→ F} (hf:ContDiffOn ℝ ∞ f U) (hb:WB U s m C f) (a:ℝ):
    WB U s m (|a| * C) (fun x=>a • f x):=by
  intro j hj x hx
  change s ^ j * ‖iteratedFDerivWithin ℝ j (a • f) U x‖ ≤ _
  rw [iteratedFDerivWithin_const_smul_apply
    ((hf.of_le (m:=(j:ℕ∞ω)) (by exact_mod_cast (le_top:(j:ℕ∞)≤ ⊤))).contDiffWithinAt hx)
    hU hx,norm_smul,Real.norm_eq_abs]
  calc
    _= |a| * (s ^ j * ‖iteratedFDerivWithin ℝ j f U x‖):=by ring
    _≤ _:=mul_le_mul_of_nonneg_left (hb j hj x hx) (abs_nonneg _)
lemma WB.neg {U:Set E} (hU:UniqueDiffOn ℝ U) {s C:ℝ} {m:ℕ} {f:E→ F}
    (hf:ContDiffOn ℝ ∞ f U) (hb:WB U s m C f):
    WB U s m C (fun x=> -f x):=by
  simpa using hb.const_smul hU hf (-1)
lemma WB.sub {U:Set E} (hU:UniqueDiffOn ℝ U) {s C D:ℝ} {m:ℕ} {f g:E→ F}
    (hs:0≤ s) (hf:ContDiffOn ℝ ∞ f U) (hg:ContDiffOn ℝ ∞ g U)
    (hbf:WB U s m C f) (hbg:WB U s m D g):
    WB U s m (C + D) (fun x=>f x - g x):=by
  simpa only [sub_eq_add_neg] using hbf.add hU hs hf hg.neg (hbg.neg hU hg)
lemma WB.clm_apply {U:Set E} (hU:UniqueDiffOn ℝ U) {s C D:ℝ} {m:ℕ}
    {f:E→ F→L[ℝ] G} {g:E→ F} (hs:0≤ s) (hC:0≤ C) (hD:0≤ D)
    (hf:ContDiffOn ℝ ∞ f U) (hg:ContDiffOn ℝ ∞ g U)
    (hbf:WB U s m C f) (hbg:WB U s m D g):
    WB U s m (2 ^ m * C * D) (fun x=>f x (g x)):=by
  intro j hj x hx
  calc
    _≤ s ^ j * (∑ i∈ Finset.range (j + 1),(j.choose i:ℝ) *
        ‖iteratedFDerivWithin ℝ i f U x‖ * ‖iteratedFDerivWithin ℝ (j - i) g U x‖):=by
      gcongr
      exact norm_iteratedFDerivWithin_clm_apply (n:=j) (N:= ∞) hf hg hU hx
        (by exact_mod_cast (le_top:(j:ℕ∞)≤ ⊤))
    _≤ 2 ^ j * C * D:=zB6 hs hC hD j _ _
      (fun _=>norm_nonneg _) (fun _=>norm_nonneg _)
      (fun i hi=>hbf i (hi.trans hj) x hx) (fun i hi=>hbg i (hi.trans hj) x hx)
    _≤ _:=by gcongr; norm_num
lemma WB.zIS {U:Set E} (hU:UniqueDiffOn ℝ U) {s C:ℝ} {m:ℕ}
    {f:E→ F→L[ℝ] G} (hs:0≤ s) (hf:ContDiffOn ℝ ∞ f U)
    (hb:WB U s m C f) (v:F):
    WB U s m (‖v‖ * C) (fun x=>f x v):=by
  intro j hj x hx
  calc
    _≤ s ^ j * (‖v‖ * ‖iteratedFDerivWithin ℝ j f U x‖):=by
      gcongr
      exact norm_iteratedFDerivWithin_clm_apply_const (n:=j) (N:= ∞)
        (hf.contDiffWithinAt hx) hU hx (by exact_mod_cast (le_top:(j:ℕ∞)≤ ⊤))
    _=‖v‖ * (s ^ j * ‖iteratedFDerivWithin ℝ j f U x‖):=by ring
    _≤ _:=mul_le_mul_of_nonneg_left (hb j hj x hx) (norm_nonneg v)
public def zwy (U:Set E) (A:E→ F→L[ℝ] G) (B:E→ (E→L[ℝ] F)→L[ℝ] G)
    (f:E→ F) (x:E):G:=A x (f x) + B x (fderivWithin ℝ f U x)
lemma WB.zwy {U:Set E} (hU:UniqueDiffOn ℝ U) {s K C:ℝ} {m:ℕ}
    {A:E→ F→L[ℝ] G} {B:E→ (E→L[ℝ] F)→L[ℝ] G} {f:E→ F}
    (hs:0 < s) (hs1:s≤ 1) (hK:0≤ K) (hC:0≤ C)
    (hA:ContDiffOn ℝ ∞ A U) (hB:ContDiffOn ℝ ∞ B U) (hf:ContDiffOn ℝ ∞ f U)
    (hbA:WB U s m K A) (hbB:WB U s m K B)
    (hbf:WB U s (m + 1) C f):
    WB U s m (2 ^ (m + 1) * K * C / s) (zwy U A B f):=by
  have hd:ContDiffOn ℝ ∞ (_root_.fderivWithin ℝ f U) U:=hf.fderivWithin hU (by exact le_rfl)
  have ha:=(hbA.clm_apply hU hs.le hK hC hA hf (hbf.zaH (Nat.le_succ m)))
  have hb:=hbB.clm_apply hU hs.le hK (div_nonneg hC hs.le) hB hd (hbf.fderivWithin hU hs)
  have hh:=ha.add hU hs.le (hA.clm_apply hf) (hB.clm_apply hd) hb
  apply hh.mono_const
  have hh1:2 ^ m * K * C≤ 2 ^ m * K * C / s:=(le_div_iff₀ hs).2
    (mul_le_of_le_one_right (mul_nonneg (mul_nonneg (by positivity) hK) hC) hs1)
  calc
    _≤ 2 ^ m * K * C / s + 2 ^ m * K * (C / s):=add_le_add hh1 le_rfl
    _=_:=by rw [pow_succ]; ring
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
lemma zjm {V K:Set F} (hV:UniqueDiffOn ℝ V) (hK:IsCompact K)
    (hKV:K ⊆ V) {g:F→ G} (hg:ContDiffOn ℝ ∞ g V) (m:ℕ):
    ∃ D:ℝ,1≤ D∧ ∀ j≤ m,∀ y∈ K,‖iteratedFDerivWithin ℝ j g V y‖ ≤ D:=by
  have hb (j:ℕ): ∃ C,∀ y∈ K,‖iteratedFDerivWithin ℝ j g V y‖ ≤ C:=
    hK.exists_bound_of_continuousOn ((hg.continuousOn_iteratedFDerivWithin
      (by exact_mod_cast (le_top:(j:ℕ∞)≤ ⊤)) hV).mono hKV)
  induction m with
  | zero=>
    obtain ⟨C,hC⟩:=hb 0
    refine ⟨max 1 C,le_max_left _ _,?_⟩
    intro j hj y hy
    have:j=0:=by omega
    subst j
    exact (hC y hy).trans (le_max_right _ _)
  | succ m ih=>
    obtain ⟨D,hD,hd⟩:=ih
    obtain ⟨C,hC⟩:=hb (m + 1)
    refine ⟨max D C,hD.trans (le_max_left _ _),?_⟩
    intro j hj y hy
    by_cases hjm:j≤ m
    · exact (hd j hjm y hy).trans (le_max_left _ _)
    · have:j=m + 1:=by omega
      subst j
      exact (hC y hy).trans (le_max_right _ _)
lemma zvb {U:Set E} {V K:Set F}
    (hU:UniqueDiffOn ℝ U) (hV:UniqueDiffOn ℝ V) (hK:IsCompact K) (hKV:K ⊆ V)
    {g:F→ G} (hg:ContDiffOn ℝ ∞ g V) (m:ℕ):
    ∃ D:ℝ,1≤ D∧ ∀ (f:E→ F) (s C:ℝ),0 < s→ 1≤ C→
      ContDiffOn ℝ ∞ f U→ MapsTo f U K→ WB U s m C f→
      WB U s m ((m.factorial:ℝ) * D * C ^ m) (g ∘ f):=by
  obtain ⟨D,hD,hbD⟩:=zjm hV hK hKV hg m
  refine ⟨D,hD,?_⟩
  intro f s C hs hC hf hfk hbf
  exact hbf.comp hU hV hs hC (le_trans zero_le_one hD) hf hg
    (fun x hx=>hKV (hfk hx)) (fun j hj x hx=>hbD j hj (f x) (hfk hx))
lemma zTR {U:Set E} (hU:UniqueDiffOn ℝ U)
    {A:E→ F→L[ℝ] G} {B:E→ (E→L[ℝ] F)→L[ℝ] G} {f:E→ F}
    (hA:ContDiffOn ℝ ∞ A U) (hB:ContDiffOn ℝ ∞ B U) (hf:ContDiffOn ℝ ∞ f U):
    ContDiffOn ℝ ∞ (zwy U A B f) U:=
  (hA.clm_apply hf).add (hB.clm_apply (hf.fderivWithin hU (by exact le_rfl)))
public def zBx (U:Set E) (A:E→ F→L[ℝ] F)
    (B:E→ (E→L[ℝ] F)→L[ℝ] F) (τ:ℝ) (f:E→ F):ℕ→ E→ F
  | 0=>f
  | q + 1=>fun x=>τ • zwy U A B (zBx U A B τ f q) x
lemma zTW {U:Set E} (hU:UniqueDiffOn ℝ U)
    {A:E→ F→L[ℝ] F} {B:E→ (E→L[ℝ] F)→L[ℝ] F} {f:E→ F}
    (hA:ContDiffOn ℝ ∞ A U) (hB:ContDiffOn ℝ ∞ B U) (hf:ContDiffOn ℝ ∞ f U)
    (τ:ℝ) (q:ℕ):ContDiffOn ℝ ∞ (zBx U A B τ f q) U:=by
  induction q with
  | zero=>exact hf
  | succ q ih=>exact (zTR hU hA hB ih).const_smul τ
lemma XIN {U:Set E} (hU:UniqueDiffOn ℝ U)
    {A:E→ F→L[ℝ] F} {B:E→ (E→L[ℝ] F)→L[ℝ] F} {f:E→ F}
    {s τ K C:ℝ} (hs:0 < s) (hs1:s≤ 1) (hτ:0≤ τ) (hK:0≤ K) (hC:0≤ C)
    (hA:ContDiffOn ℝ ∞ A U) (hB:ContDiffOn ℝ ∞ B U) (hf:ContDiffOn ℝ ∞ f U)
    (m q:ℕ) (hbA:WB U s (m + q) K A) (hbB:WB U s (m + q) K B)
    (hbf:WB U s (m + q) C f):
    WB U s m ((2 ^ (m + q + 1) * K * (τ / s)) ^ q * C)
      (zBx U A B τ f q):=by
  induction q generalizing m with
  | zero=>simpa [zBx] using hbf
  | succ q ih=>
    have hsub:m + 1 + q=m + (q + 1):=by omega
    have hh:=ih (m + 1) (hsub ▸ hbA) (hsub ▸ hbB) (hsub ▸ hbf)
    have hc:0≤ (2 ^ (m + 1 + q + 1) * K * (τ / s)) ^ q * C:=by positivity
    have hbase:=WB.zwy (m:=m) hU hs hs1 hK hc hA hB
      (zTW hU hA hB hf τ q)
      (hbA.zaH (by omega)) (hbB.zaH (by omega)) hh
    have ht:=hbase.const_smul hU
      (zTR hU hA hB (zTW hU hA hB hf τ q)) τ
    change WB U s m _ (fun x=>τ • zwy U A B (zBx U A B τ f q) x)
    apply ht.mono_const
    rw [abs_of_nonneg hτ,pow_succ]
    have hp:(2:ℝ) ^ (m + 1)≤ 2 ^ (m + (q + 1) + 1):=pow_le_pow_right₀ (by norm_num) (by omega)
    have he:m + 1 + q + 1=m + (q + 1) + 1:=by omega
    rw [he]
    calc
      _=(2 ^ (m + 1) * K * (τ / s)) *
          ((2 ^ (m + (q + 1) + 1) * K * (τ / s)) ^ q * C):=by ring
      _≤ (2 ^ (m + (q + 1) + 1) * K * (τ / s)) *
          ((2 ^ (m + (q + 1) + 1) * K * (τ / s)) ^ q * C):=by gcongr
      _=_:=by ring
lemma WB.congr {U:Set E} {s C:ℝ} {m:ℕ} {f g:E→ F}
    (hf:WB U s m C f) (he:EqOn g f U):WB U s m C g:=by
  intro j hj x hx
  rw [iteratedFDerivWithin_congr he hx]
  exact hf j hj x hx
lemma WB.mul {U:Set E} (hU:UniqueDiffOn ℝ U) {s C D:ℝ} {m:ℕ}
    {f g:E→ ℂ} (hs:0≤ s) (hC:0≤ C) (hD:0≤ D)
    (hf:ContDiffOn ℝ ∞ f U) (hg:ContDiffOn ℝ ∞ g U)
    (hbf:WB U s m C f) (hbg:WB U s m D g):
    WB U s m (2 ^ m * C * D) (fun x=>f x * g x):=by
  intro j hj x hx
  calc
    _≤ s ^ j * (∑ i∈ Finset.range (j + 1),(j.choose i:ℝ) *
        ‖iteratedFDerivWithin ℝ i f U x‖ * ‖iteratedFDerivWithin ℝ (j - i) g U x‖):=by
      gcongr
      exact norm_iteratedFDerivWithin_mul_le (n:=j) (N:= ∞) hf hg hU hx
        (by exact_mod_cast (le_top:(j:ℕ∞)≤ ⊤))
    _≤ 2 ^ j * C * D:=zB6 hs hC hD j _ _
      (fun _=>norm_nonneg _) (fun _=>norm_nonneg _)
      (fun i hi=>hbf i (hi.trans hj) x hx) (fun i hi=>hbg i (hi.trans hj) x hx)
    _≤ _:=by gcongr; norm_num
lemma WB.const_mul {U:Set E} (hU:UniqueDiffOn ℝ U) {s C:ℝ} {m:ℕ}
    {f:E→ ℂ} (hf:ContDiffOn ℝ ∞ f U) (hb:WB U s m C f) (a:ℂ):
    WB U s m (‖a‖ * C) (fun x=>a * f x):=by
  intro j hj x hx
  change s ^ j * ‖iteratedFDerivWithin ℝ j (a • f) U x‖ ≤ _
  rw [iteratedFDerivWithin_const_smul_apply
    ((hf.of_le (m:=(j:ℕ∞ω)) (by exact_mod_cast (le_top:(j:ℕ∞)≤ ⊤))).contDiffWithinAt hx)
    hU hx,norm_smul]
  calc
    _=‖a‖ * (s ^ j * ‖iteratedFDerivWithin ℝ j f U x‖):=by ring
    _≤ _:=mul_le_mul_of_nonneg_left (hb j hj x hx) (norm_nonneg a)
lemma WB.directional {U:Set E} (hU:IsOpen U) {s C:ℝ} {m:ℕ}
    {f:E→ F} (hs:0 < s) (hf:ContDiffOn ℝ ∞ f U)
    (hb:WB U s (m + 1) C f) (v:E):
    WB U s m (‖v‖ * (C / s)) (fun x=>fderiv ℝ f x v):=by
  have hd:=hb.fderivWithin hU.uniqueDiffOn hs
  have hdsm:ContDiffOn ℝ ∞ (_root_.fderivWithin ℝ f U) U:=
    hf.fderivWithin hU.uniqueDiffOn (by exact le_rfl)
  apply (hd.zIS hU.uniqueDiffOn hs.le hdsm v).congr
  intro x hx
  dsimp only
  rw [fderivWithin_of_isOpen hU hx]
lemma ZCg {ι:Type*} [Fintype ι] {U:Set E}
    (hU:UniqueDiffOn ℝ U) {f:ι→ E→ F} (hf: ∀ i,ContDiffOn ℝ ∞ (f i) U)
    {x:E} (hx:x∈ U) (j:ℕ):
    iteratedFDerivWithin ℝ j (fun x i=>f i x) U x=
      ContinuousMultilinearMap.pi (fun i=>iteratedFDerivWithin ℝ j (f i) U x):=by
  have hp:ContDiffOn ℝ ∞ (fun x i=>f i x) U:=contDiffOn_pi.2 hf
  ext v i
  have he:=(ContinuousLinearMap.proj i:(ι→ F)→L[ℝ] F).iteratedFDerivWithin_comp_left
    (hp.contDiffWithinAt hx) hU hx (i:=j)
    (by exact_mod_cast (le_top:(j:ℕ∞)≤ ⊤))
  simpa only [Function.comp_def,ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.compContinuousMultilinearMap_coe,
    ContinuousMultilinearMap.pi_apply] using congrArg (fun T=>T v) he.symm
lemma WB.pi {ι:Type*} [Fintype ι] {U:Set E} (hU:UniqueDiffOn ℝ U)
    {s C:ℝ} {m:ℕ} {f:ι→ E→ F} (hs:0 < s) (hC:0≤ C)
    (hf: ∀ i,ContDiffOn ℝ ∞ (f i) U) (hb: ∀ i,WB U s m C (f i)):
    WB U s m C (fun x i=>f i x):=by
  intro j hj x hx
  rw [ZCg hU hf hx j,ContinuousMultilinearMap.opNorm_pi]
  rw [mul_comm]
  apply (le_div_iff₀ (pow_pos hs j)).1
  exact (pi_norm_le_iff_of_nonneg (div_nonneg hC (pow_nonneg hs.le _))).2
    (fun i=>(hb i).zgn hs hj hx)
lemma WB.component {ι:Type*} [Fintype ι] {U:Set E} (hU:UniqueDiffOn ℝ U)
    {s C:ℝ} {m:ℕ} {f:E→ ι→ F} (hs:0≤ s) (hC:0≤ C)
    (hf:ContDiffOn ℝ ∞ f U) (hb:WB U s m C f) (i:ι):
    WB U s m C (fun x=>f x i):=by
  have hh:=hb.linear hU hs hf (ContinuousLinearMap.proj i)
  apply hh.mono_const
  apply mul_le_of_le_one_left hC
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simpa only [one_mul,ContinuousLinearMap.proj_apply] using norm_le_pi_norm x i
lemma zdF (U:Set E) (s:ℝ) (m:ℕ):
    WB U s m 0 (fun _:E=>(0:F)):=by
  intro j hj x hx
  simp
lemma WB.finset_sum {ι:Type*} {U:Set E} (hU:UniqueDiffOn ℝ U)
    {s:ℝ} {m:ℕ} (hs:0≤ s) (a:Finset ι) (C:ι→ ℝ) (f:ι→ E→ F)
    (hf: ∀ i∈ a,ContDiffOn ℝ ∞ (f i) U)
    (hb: ∀ i∈ a,WB U s m (C i) (f i)):
    WB U s m (∑ i∈ a,C i) (fun x=> ∑ i∈ a,f i x):=by
  classical
  induction a using Finset.induction_on with
  | empty=>simpa using zdF U s m
  | @insert i a hi ih=>
    have ha:=ih (fun j hj=>hf j (Finset.mem_insert_of_mem hj))
      (fun j hj=>hb j (Finset.mem_insert_of_mem hj))
    have hh:=(hb i (Finset.mem_insert_self i a)).add hU hs
      (hf i (Finset.mem_insert_self i a))
      (ContDiffOn.sum (fun j hj=>hf j (Finset.mem_insert_of_mem hj))) ha
    simpa only [Finset.sum_insert hi] using hh
lemma WB.dot {ι:Type*} [Fintype ι] {U:Set E} (hU:UniqueDiffOn ℝ U)
    {s C D:ℝ} {m:ℕ} {f g:E→ ι→ ℂ} (hs:0≤ s) (hC:0≤ C) (hD:0≤ D)
    (hf:ContDiffOn ℝ ∞ f U) (hg:ContDiffOn ℝ ∞ g U)
    (hbf:WB U s m C f) (hbg:WB U s m D g):
    WB U s m ((Fintype.card ι:ℝ) * (2 ^ m * C * D))
      (fun x=>dotProduct (f x) (g x)):=by
  have hfsm (i:ι):=contDiffOn_pi.mp hf i
  have hgsm (i:ι):=contDiffOn_pi.mp hg i
  have hh:=WB.finset_sum hU hs Finset.univ (fun _:ι=>2 ^ m * C * D)
    (fun i x=>f x i * g x i) (fun i _=>(hfsm i).mul (hgsm i)) (fun i _=>
      (hbf.component hU hs hC hf i).mul hU hs hC hD (hfsm i) (hgsm i)
        (hbg.component hU hs hD hg i))
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,dotProduct] using hh
lemma WB.zv1 {ι:Type*} [Fintype ι] {U:Set E}
    (hU:UniqueDiffOn ℝ U) {s C:ℝ} {m:ℕ} {f:E→ ι→ ℂ} (hs:0 < s) (hC:0≤ C)
    (hf:ContDiffOn ℝ ∞ f U) (hb:WB U s m C f) (a:ℂ):
    WB U s m (‖a‖ * C) (fun x=>a • f x):=by
  apply WB.pi hU hs (mul_nonneg (norm_nonneg _) hC)
  · intro i
    exact contDiffOn_const.mul (contDiffOn_pi.mp hf i)
  · intro i
    exact (hb.component hU hs.le hC hf i).const_mul hU (contDiffOn_pi.mp hf i) a
end SR.WE
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.SM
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
lemma zpV {U:Set Base} (hU:IsOpen U) {f:Scalar}
    (hf:ContDiffOn ℝ ∞ f U) (v:Base):ContDiffOn ℝ ∞ (zaa v f) U:=by
  intro p hp
  exact (zeg ((hf p hp).contDiffAt (hU.mem_nhds hp)) v).contDiffWithinAt
lemma zrC {G:Field n} {U:Set Base} (h:zbD G U)
    {ux uy:Scalar} (hx:ContDiffOn ℝ ∞ ux U) (hy:ContDiffOn ℝ ∞ uy U) (v w:Base):
    ContDiffOn ℝ ∞ (zfU G ux uy v w) U:=
  ((h.zig v w).mul hx).add ((h.zih v w).mul hy)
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
lemma zB8 {G:Field n} {U:Set Base} (h:zbD G U)
    {s K C:ℝ} {m:ℕ} {ux uy:Scalar} (hs:0≤ s) (hK:0≤ K) (hC:0≤ C)
    (hx:ContDiffOn ℝ ∞ ux U) (hy:ContDiffOn ℝ ∞ uy U) (v w:Base)
    (hΓx:WB U s m K (zig G v w))
    (hΓy:WB U s m K (zih G v w))
    (hbx:WB U s m C ux) (hby:WB U s m C uy):
    WB U s m (2 ^ (m + 1) * K * C) (zfU G ux uy v w):=by
  have h1:=hΓx.mul h.isOpen.uniqueDiffOn hs hK hC (h.zig v w) hx hbx
  have h2:=hΓy.mul h.isOpen.uniqueDiffOn hs hK hC (h.zih v w) hy hby
  have hh:=h1.add h.isOpen.uniqueDiffOn hs ((h.zig v w).mul hx)
    ((h.zih v w).mul hy) h2
  convert hh using 1 <;> try rfl
  rw [pow_succ]
  ring
lemma ZiR {U:Set Base} (hU:IsOpen U) {s C:ℝ} {m:ℕ} {f:Scalar}
    (hs:0 < s) (hf:ContDiffOn ℝ ∞ f U) (hb:WB U s (m + 1) C f):
    WB U s m (C / s) (zaa dx f):=by
  unfold zaa
  simpa [dx,Prod.norm_def] using hb.directional hU hs hf dx
lemma zHK {U:Set Base} (hU:IsOpen U) {s C:ℝ} {m:ℕ} {f:Scalar}
    (hs:0 < s) (hf:ContDiffOn ℝ ∞ f U) (hb:WB U s (m + 1) C f):
    WB U s m (C / s) (zaa dy f):=by
  unfold zaa
  simpa [dy,Prod.norm_def] using hb.directional hU hs hf dy
lemma zyj {U:Set Base} {s C:ℝ} {m:ℕ} {f:Scalar}
    (hs:0 < s) (hs1:s≤ 1) (hC:0≤ C) (hb:WB U s (m + 1) C f):
    WB U s m (C / s) f:=by
  apply (hb.zaH (Nat.le_succ m)).mono_const
  exact (le_div_iff₀ hs).2 (mul_le_of_le_one_right hC hs1)
public def znb (m:ℕ) (K:ℝ):ℝ:=
  (1 + 2 ^ (m + 1) * K) * (1 + 2 ^ m * K)
lemma Zel (m:ℕ) {K:ℝ} (hK:0≤ K):0≤ znb m K:=by
  unfold znb
  positivity
lemma Zjd {G:Field n} {U:Set Base} (h:zbD G U)
    {s K C:ℝ} {m:ℕ} {ux uy:Scalar} (hs:0 < s) (hs1:s≤ 1)
    (hK:0≤ K) (hC:0≤ C) (hc:zmu G U s m K)
    (hx:ContDiffOn ℝ ∞ ux U) (hy:ContDiffOn ℝ ∞ uy U)
    (hbx:WB U s (m + 1) C ux) (hby:WB U s (m + 1) C uy):
    WB U s m (znb m K * (C / s)) (znc G ux uy):=by
  have hc0:0≤ C / s:=div_nonneg hC hs.le
  have hux:=zyj hs hs1 hC hbx
  have huy:=zyj hs hs1 hC hby
  have hxx:=zB8 h hs.le hK hc0 hx hy dx dx hc.xxX hc.xxY hux huy
  have hyy:=zB8 h hs.le hK hc0 hx hy dy dy hc.yyX hc.yyY hux huy
  have dxsm:=zpV h.isOpen hx dx
  have dysm:=zpV h.isOpen hy dy
  have xxsm:=zrC h hx hy dx dx
  have yysm:=zrC h hx hy dy dy
  have hd1:=(ZiR h.isOpen hs hx hbx).sub h.isOpen.uniqueDiffOn hs.le dxsm xxsm hxx
  have hd2:=(zHK h.isOpen hs hy hby).sub h.isOpen.uniqueDiffOn hs.le dysm yysm hyy
  have hp:=hc.ratioxx.mul h.isOpen.uniqueDiffOn hs.le hK (by positivity)
    (h.zfN dx dx) (dysm.sub yysm) hd2
  have hh:=hd1.sub h.isOpen.uniqueDiffOn hs.le (dxsm.sub xxsm)
    ((h.zfN dx dx).mul (dysm.sub yysm)) hp
  convert hh using 1 <;> try rfl
  unfold znb
  ring
lemma Zje {G:Field n} {U:Set Base} (h:zbD G U)
    {s K C:ℝ} {m:ℕ} {ux uy:Scalar} (hs:0 < s) (hs1:s≤ 1)
    (hK:0≤ K) (hC:0≤ C) (hc:zmu G U s m K)
    (hx:ContDiffOn ℝ ∞ ux U) (hy:ContDiffOn ℝ ∞ uy U)
    (hbx:WB U s (m + 1) C ux) (hby:WB U s (m + 1) C uy):
    WB U s m (2 * znb m K * (C / s)) (zlv G ux uy):=by
  have hc0:0≤ C / s:=div_nonneg hC hs.le
  have hux:=zyj hs hs1 hC hbx
  have huy:=zyj hs hs1 hC hby
  have hxy:=zB8 h hs.le hK hc0 hx hy dx dy hc.xyX hc.xyY hux huy
  have hyy:=zB8 h hs.le hK hc0 hx hy dy dy hc.yyX hc.yyY hux huy
  have dxsm:=zpV h.isOpen hy dx
  have dysm:=zpV h.isOpen hx dy
  have yysm:=zpV h.isOpen hy dy
  have cxysm:=zrC h hx hy dx dy
  have cyysm:=zrC h hx hy dy dy
  have hxy2:=hxy.const_mul h.isOpen.uniqueDiffOn cxysm 2
  have hterm:=(ZiR h.isOpen hs hy hby).add h.isOpen.uniqueDiffOn hs.le dxsm dysm
    (zHK h.isOpen hs hx hbx)
  have hterm2:=hterm.sub h.isOpen.uniqueDiffOn hs.le (dxsm.add dysm) (contDiffOn_const.mul cxysm) hxy2
  have hdiff:=(zHK h.isOpen hs hy hby).sub h.isOpen.uniqueDiffOn hs.le yysm cyysm hyy
  have hprod:=hc.ratioxy.mul h.isOpen.uniqueDiffOn hs.le hK (by positivity)
    (h.zfN dx dy) (yysm.sub cyysm) hdiff
  have hprod2:=hprod.const_mul h.isOpen.uniqueDiffOn ((h.zfN dx dy).mul (yysm.sub cyysm)) 2
  have hh:=hterm2.sub h.isOpen.uniqueDiffOn hs.le
    ((dxsm.add dysm).sub (contDiffOn_const.mul cxysm))
    (contDiffOn_const.mul ((h.zfN dx dy).mul (yysm.sub cyysm))) hprod2
  have hin:WB U s m
      ((C / s + C / s + 2 * (2 ^ (m + 1) * K * (C / s))) +
        2 * (2 ^ m * K * (C / s + 2 ^ (m + 1) * K * (C / s))))
      (zlv G ux uy):=by
    unfold zlv
    simpa only [Complex.norm_ofNat,mul_assoc] using hh
  convert hin using 1
  try rfl
  unfold znb
  ring
lemma zDh {G:Field n} {U:Set Base} (h:zbD G U)
    {V:Field n} {a b:Scalar} (hV:ContDiffOn ℝ ∞ V U)
    (ha:ContDiffOn ℝ ∞ a U) (hb:ContDiffOn ℝ ∞ b U):
    ContDiffOn ℝ ∞ (zgx G V a b) U:=by
  intro p hp
  exact (zyY (h.zix hp) ((hV p hp).contDiffAt (h.isOpen.mem_nhds hp))
    ((ha p hp).contDiffAt (h.isOpen.mem_nhds hp)) ((hb p hp).contDiffAt (h.isOpen.mem_nhds hp))
    (h.determinant p hp) (h.good p hp)).contDiffWithinAt
lemma zDi {G:Field n} {U:Set Base} (h:zbD G U)
    {V:Field n} {a b:Scalar} (hV:ContDiffOn ℝ ∞ V U)
    (ha:ContDiffOn ℝ ∞ a U) (hb:ContDiffOn ℝ ∞ b U):
    ContDiffOn ℝ ∞ (zf2 G V a b) U:=by
  intro p hp
  exact (zoJ (h.zix hp) ((hV p hp).contDiffAt (h.isOpen.mem_nhds hp))
    ((ha p hp).contDiffAt (h.isOpen.mem_nhds hp)) ((hb p hp).contDiffAt (h.isOpen.mem_nhds hp))
    (h.determinant p hp) (h.good p hp)).contDiffWithinAt
lemma zTQ {G:Field n} {U:Set Base} (h:zbD G U)
    {V:Field n} {f:Tensor} (hV:ContDiffOn ℝ ∞ V U) (hf:ContDiffOn ℝ ∞ f U):
    ContDiffOn ℝ ∞ (zil G V f) U:=by
  intro p hp
  exact (zJs (h.zix hp)
    ((hV p hp).contDiffAt (h.isOpen.mem_nhds hp)) ((hf p hp).contDiffAt (h.isOpen.mem_nhds hp))
    (h.determinant p hp) (h.good p hp)).contDiffWithinAt
lemma Zjc {G:Field n} {U:Set Base} (h:zbD G U)
    {s K C:ℝ} {m:ℕ} {f:Tensor} (hs:0≤ s) (hK:0≤ K) (hC:0≤ C)
    (hc:zmu G U s m K) (hf:ContDiffOn ℝ ∞ f U)
    (hb:WB U s m C f):
    WB U s m ((1 + 2 ^ m * K) * C)
      (zgx G (fun _=>0) (component f 0) (component f 2))∧
    WB U s m ((1 + 2 ^ m * K) * C)
      (zf2 G (fun _=>0) (component f 1) (component f 2)):=by
  have hsm (i:Fin 3):ContDiffOn ℝ ∞ (component f i) U:=contDiffOn_pi.mp hf i
  have hcomp (i:Fin 3):=hb.component h.isOpen.uniqueDiffOn hs hC hf i
  have hmulx:=hc.ratioxx.mul h.isOpen.uniqueDiffOn hs hK hC (h.zfN dx dx)
    (hsm 2) (hcomp 2)
  have hmuly:=hc.ratioxy.mul h.isOpen.uniqueDiffOn hs hK hC (h.zfN dx dy)
    (hsm 2) (hcomp 2)
  have hsubx:=(hcomp 0).sub h.isOpen.uniqueDiffOn hs (hsm 0)
    ((h.zfN dx dx).mul (hsm 2)) hmulx
  have hsuby:=(hcomp 1).sub h.isOpen.uniqueDiffOn hs (hsm 1)
    ((h.zfN dx dy).mul (hsm 2)) hmuly
  constructor
  · have hhalf:=hsubx.const_mul h.isOpen.uniqueDiffOn
      ((hsm 0).sub ((h.zfN dx dx).mul (hsm 2))) (1 / 2)
    have hbound:WB U s m ((C + 2 ^ m * K * C) / 2)
        (zgx G (fun _=>0) (component f 0) (component f 2)):=by
      convert hhalf using 1
      · norm_num
        ring
      · funext p
        simp only [zgx,component,dotProduct_zero,add_zero]
        ring
    apply hbound.mono_const
    nlinarith [show 0≤ 2 ^ m * K * C by positivity]
  · convert hsuby using 1
    · ring
    · funext p
      simp [zf2,component]
public def zcO (m:ℕ) (K:ℝ):ℝ:=
  2 * znb m K * (1 + 2 ^ (m + 1) * K)
lemma zhv (m:ℕ) {K:ℝ} (hK:0≤ K):0≤ zcO m K:=by
  unfold zcO
  exact mul_nonneg (mul_nonneg (by norm_num) (Zel m hK)) (by positivity)
lemma ZiT {G:Field n} {U:Set Base} (h:zbD G U)
    {s K C:ℝ} {m:ℕ} {f:Tensor} (hs:0 < s) (hs1:s≤ 1)
    (hK:0≤ K) (hC:0≤ C) (hc:zmu G U s (m + 1) K)
    (hf:ContDiffOn ℝ ∞ f U) (hb:WB U s (m + 1) C f):
    WB U s m (zcO m K * C / s) (zil G (fun _=>0) f):=by
  have hsm (i:Fin 3):ContDiffOn ℝ ∞ (component f i) U:=contDiffOn_pi.mp hf i
  have hxb:=(Zjc h hs.le hK hC hc hf hb).1
  have hyb:=(Zjc h hs.le hK hC hc hf hb).2
  have hxsm:=zDh h (V:=fun _=>0) contDiffOn_const (hsm 0) (hsm 2)
  have hysm:=zDi h (V:=fun _=>0) contDiffOn_const (hsm 1) (hsm 2)
  have hc0:0≤ (1 + 2 ^ (m + 1) * K) * C:=by positivity
  have hxx:=Zjd h hs hs1 hK hc0 (hc.zaH (Nat.le_succ m))
    hxsm hysm hxb hyb
  have hyy:=Zje h hs hs1 hK hc0 (hc.zaH (Nat.le_succ m))
    hxsm hysm hxb hyb
  have hx2:=hxx.const_mul h.isOpen.uniqueDiffOn (by
    intro p hp
    exact (zJv (h.zix hp)
      ((hxsm p hp).contDiffAt (h.isOpen.mem_nhds hp))
      ((hysm p hp).contDiffAt (h.isOpen.mem_nhds hp))
      (h.determinant p hp) (h.good p hp)).contDiffWithinAt) 2
  have hfsm:=zTQ h (V:=fun _=>0) contDiffOn_const hf
  have hcomponent: ∀ i:Fin 3,WB U s m (zcO m K * C / s)
      (component (zil G (fun _=>0) f) i):=by
    intro i
    fin_cases i
    · convert hx2 using 1
      · simp only [Complex.norm_ofNat,zcO]
        ring
      · rfl
    · convert hyy using 1
      · unfold zcO
        ring
      · rfl
    · exact (zdF U s m).mono_const (by
        exact div_nonneg (mul_nonneg (zhv m hK) hC) hs.le)
  exact WB.pi h.isOpen.uniqueDiffOn hs
    (div_nonneg (mul_nonneg (zhv m hK) hC) hs.le)
    (fun i=>contDiffOn_pi.mp hfsm i) hcomponent
lemma Zu9 {m r:ℕ} (hmr:m≤ r) {K:ℝ} (hK:0≤ K):
    zcO m K≤ zcO r K:=by
  unfold zcO znb
  gcongr <;> norm_num
lemma zDf {G:Field n} {U:Set Base} (h:zbD G U)
    {V:Field n} {f:Tensor} (hV:ContDiffOn ℝ ∞ V U) (hf:ContDiffOn ℝ ∞ f U) (q:ℕ):
    ContDiffOn ℝ ∞ (zlV G V f q) U:=by
  intro p hp
  exact (zTK (h.zix hp)
    ((hV p hp).contDiffAt (h.isOpen.mem_nhds hp)) ((hf p hp).contDiffAt (h.isOpen.mem_nhds hp))
    (h.determinant p hp) (h.good p hp) q).contDiffWithinAt
lemma ZXx {G:Field n} {U:Set Base} (h:zbD G U)
    {s K C:ℝ} {f:Tensor} (hs:0 < s) (hs1:s≤ 1) (hK:0≤ K) (hC:0≤ C)
    (hf:ContDiffOn ℝ ∞ f U) (q m:ℕ)
    (hc:zmu G U s (m + q + 1) K)
    (hb:WB U s (m + q + 1) C f):
    WB U s m ((zcO (m + q) K / s) ^ (q + 1) * C)
      (zlV G (fun _=>0) f q):=by
  induction q generalizing m with
  | zero=>
    simpa only [Nat.add_zero,Nat.zero_add,pow_one,div_mul_eq_mul_div,zlV] using
      ZiT h hs hs1 hK hC hc hf hb
  | succ q ih=>
    have hce:zmu G U s (m + 1 + q + 1) K:=by
      convert hc using 1
      omega
    have hbe:WB U s (m + 1 + q + 1) C f:=by
      convert hb using 1
      omega
    have iht:=ih (m + 1) hce hbe
    have han:0≤ zcO (m + 1 + q) K / s:=
      div_nonneg (zhv _ hK) hs.le
    have hbase:=ZiT h hs hs1 hK
      (mul_nonneg (pow_nonneg han _) hC) (hc.zaH (by omega))
      (zDf h (V:=fun _=>0) contDiffOn_const hf q) iht
    change WB U s m _ (zil G (fun _=>0) (zlV G (fun _=>0) f q))
    apply hbase.mono_const
    have he:m + 1 + q=m + (q + 1):=by omega
    rw [he]
    calc
      _=(zcO m K / s) *
          ((zcO (m + (q + 1)) K / s) ^ (q + 1) * C):=by ring
      _≤ (zcO (m + (q + 1)) K / s) *
          ((zcO (m + (q + 1)) K / s) ^ (q + 1) * C):=by
        apply mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (Zu9 (Nat.le_add_right m (q + 1)) hK) hs.le)
        exact mul_nonneg (pow_nonneg (div_nonneg (zhv _ hK) hs.le) _) hC
      _=_:=by ring
lemma Zji {U:Set Base} (hU:UniqueDiffOn ℝ U)
    {s C:ℝ} {m:ℕ} {f:Tensor} (hs:0 < s) (hC:0≤ C)
    (hf:ContDiffOn ℝ ∞ f U) (hb:WB U s m C f) (a:ℂ):
    WB U s m (‖a‖ * C) (fun p=>a • f p):=by
  apply WB.pi hU hs (mul_nonneg (norm_nonneg _) hC)
  · intro i
    exact contDiffOn_const.mul (contDiffOn_pi.mp hf i)
  · intro i
    exact (hb.component hU hs.le hC hf i).const_mul hU (contDiffOn_pi.mp hf i) a
lemma ZXZ {τ:ℝ} (hτ:0 < τ)
    {G:Field n} (hG:ContDiff ℝ ∞ G) {U:Set Base} (h:zbD G U)
    {s K C:ℝ} {f:Tensor} (hs:0 < s) (hs1:s≤ 1) (hK:0≤ K) (hC:0≤ C)
    (hf:ContDiffOn ℝ ∞ f U) (q m:ℕ)
    (hc:zmu G U s (m + q + 1) K)
    (hb:WB U s (m + q + 1) C f):
    WB U s m (zcO (m + q) K ^ (q + 1) * (τ / s) ^ (q + 1) * C)
      (residual τ G f (zbR τ G (fun _=>0) f q)):=by
  have hbound:=ZXx h hs hs1 hK hC hf q m hc hb
  have hn:0≤ (zcO (m + q) K / s) ^ (q + 1) * C:=
    mul_nonneg (pow_nonneg (div_nonneg (zhv _ hK) hs.le) _) hC
  have hsm:=zDf h (V:=fun _=>0) contDiffOn_const hf q
  have hh:=Zji h.isOpen.uniqueDiffOn hs hn hsm hbound
    ((-((τ:ℂ) / Complex.I)) ^ q * ((τ:ℂ) / Complex.I))
  have hnorm:‖(-((τ:ℂ) / Complex.I)) ^ q * ((τ:ℂ) / Complex.I)‖ =τ ^ (q + 1):=by
    simp only [norm_mul,norm_pow,norm_neg,norm_div,Complex.norm_I,div_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hτ,pow_succ]
  rw [hnorm] at hh
  have hconstant:τ ^ (q + 1) * ((zcO (m + q) K / s) ^ (q + 1) * C)=
      zcO (m + q) K ^ (q + 1) * (τ / s) ^ (q + 1) * C:=by
    rw [div_pow,div_pow]
    ring
  rw [hconstant] at hh
  apply hh.congr
  intro p hp
  exact ZeG (ne_of_gt hτ) hG h.isOpen contDiffOn_const hf h.determinant
    (fun _ _=>dotProduct_zero _) (fun _ _=>dotProduct_zero _) h.good
    (fun _ _=>dotProduct_zero _) q p hp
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
lemma zQu {U:Set Base} (hU:UniqueDiffOn ℝ U) {s C:ℝ} {m:ℕ}
    {f:Scalar} (hC:0≤ C) (hf:ContDiffOn ℝ ∞ f U) (hb:WB U s m C f):
    WB U s m C (fun p=>f p / 2):=by
  have hh:=hb.const_mul hU hf (1 / 2)
  have hh':WB U s m (C / 2) (fun p=>f p / 2):=by
    convert hh using 1
    · norm_num
      ring
    · funext p
      ring
  exact hh'.mono_const (by linarith)
public def zmm (n m:ℕ) (K:ℝ):ℝ:=1 + ((2 * n + 1:ℕ):ℝ) * 2 ^ m * K
lemma zG8 (n m:ℕ) {K:ℝ} (hK:0≤ K):0≤ zmm n m K:=by
  unfold zmm
  positivity
lemma zQx {G V:Field n} {U:Set Base} (h:zbD G U)
    {s K C:ℝ} {m:ℕ} {f:Tensor} (hs:0≤ s) (hK:0≤ K) (hC:0≤ C)
    (hc:zpB G U s m K) (hf:ContDiffOn ℝ ∞ f U)
    (hV:ContDiffOn ℝ ∞ V U) (hb:WB U s m C f) (hbV:WB U s m C V):
    WB U s m (zmm n m K * C)
      (zgx G V (component f 0) (component f 2))∧
    WB U s m (zmm n m K * C)
      (zf2 G V (component f 1) (component f 2)):=by
  have hsm (i:Fin 3):ContDiffOn ℝ ∞ (component f i) U:=contDiffOn_pi.mp hf i
  have hbcomp (i:Fin 3):=hb.component h.isOpen.uniqueDiffOn hs hC hf i
  have hbx:=hc.secondxx.dot h.isOpen.uniqueDiffOn hs hK hC (h.zdc dx dx) hV hbV
  have hby:=hc.secondxy.dot h.isOpen.uniqueDiffOn hs hK hC (h.zdc dx dy) hV hbV
  have bxsm:ContDiffOn ℝ ∞ (fun p=>zdc G dx dx p ⬝ᵥ V p) U:=by
    intro p hp
    exact (zd2 ((h.zdc dx dx p hp).contDiffAt (h.isOpen.mem_nhds hp))
      ((hV p hp).contDiffAt (h.isOpen.mem_nhds hp))).contDiffWithinAt
  have bysm:ContDiffOn ℝ ∞ (fun p=>zdc G dx dy p ⬝ᵥ V p) U:=by
    intro p hp
    exact (zd2 ((h.zdc dx dy p hp).contDiffAt (h.isOpen.mem_nhds hp))
      ((hV p hp).contDiffAt (h.isOpen.mem_nhds hp))).contDiffWithinAt
  have hmulx:=hc.ratioxx.mul h.isOpen.uniqueDiffOn hs hK hC (h.zfN dx dx)
    (hsm 2) (hbcomp 2)
  have hmuly:=hc.ratioxy.mul h.isOpen.uniqueDiffOn hs hK hC (h.zfN dx dy)
    (hsm 2) (hbcomp 2)
  have hhalf:=zQu h.isOpen.uniqueDiffOn hC (hsm 0) (hbcomp 0)
  have hxa:=hhalf.add h.isOpen.uniqueDiffOn hs ((hsm 0).div_const 2) bxsm hbx
  have hxr:=zQu h.isOpen.uniqueDiffOn (by positivity)
    ((h.zfN dx dx).mul (hsm 2)) hmulx
  have hxx:=hxa.sub h.isOpen.uniqueDiffOn hs (((hsm 0).div_const 2).add bxsm)
    (((h.zfN dx dx).mul (hsm 2)).div_const 2) hxr
  have hy2:=hby.const_mul h.isOpen.uniqueDiffOn bysm 2
  have hya:=(hbcomp 1).add h.isOpen.uniqueDiffOn hs (hsm 1) (contDiffOn_const.mul bysm) hy2
  have hyy:=hya.sub h.isOpen.uniqueDiffOn hs ((hsm 1).add (contDiffOn_const.mul bysm))
    ((h.zfN dx dy).mul (hsm 2)) hmuly
  constructor
  · apply hxx.mono_const
    simp only [zmm,Fintype.card_fin,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    nlinarith [show 0≤ (n:ℝ) * (2 ^ m * K * C) by positivity]
  · convert hyy using 1
    · simp only [zmm,Fintype.card_fin,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
        Nat.cast_one,Complex.norm_ofNat]
      ring
    · rfl
public def zck (n m:ℕ) (K:ℝ):ℝ:=
  2 * znb m K * zmm n (m + 1) K
lemma zf7 (n m:ℕ) {K:ℝ} (hK:0≤ K):
    0≤ zck n m K:=
  mul_nonneg (mul_nonneg (by norm_num) (Zel m hK))
    (zG8 n (m + 1) hK)
lemma ZzG {m r:ℕ} (hmr:m≤ r) (n:ℕ) {K:ℝ} (hK:0≤ K):
    zck n m K≤ zck n r K:=by
  unfold zck znb zmm
  gcongr <;> norm_num
lemma ZiS {G V:Field n} {U:Set Base} (h:zbD G U)
    {s K C:ℝ} {m:ℕ} {f:Tensor} (hs:0 < s) (hs1:s≤ 1)
    (hK:0≤ K) (hC:0≤ C) (hc:zpB G U s (m + 1) K)
    (hf:ContDiffOn ℝ ∞ f U) (hV:ContDiffOn ℝ ∞ V U)
    (hb:WB U s (m + 1) C f) (hbV:WB U s (m + 1) C V):
    WB U s m (zck n m K * C / s) (zil G V f):=by
  have hsm (i:Fin 3):ContDiffOn ℝ ∞ (component f i) U:=contDiffOn_pi.mp hf i
  have hxb:=(zQx h hs.le hK hC hc hf hV hb hbV).1
  have hyb:=(zQx h hs.le hK hC hc hf hV hb hbV).2
  have hxsm:=zDh h hV (hsm 0) (hsm 2)
  have hysm:=zDi h hV (hsm 1) (hsm 2)
  have hc0:0≤ zmm n (m + 1) K * C:=
    mul_nonneg (zG8 _ _ hK) hC
  have hxx:=Zjd h hs hs1 hK hc0 (hc.tozmu.zaH (Nat.le_succ m))
    hxsm hysm hxb hyb
  have hyy:=Zje h hs hs1 hK hc0 (hc.tozmu.zaH (Nat.le_succ m))
    hxsm hysm hxb hyb
  have hx2:=hxx.const_mul h.isOpen.uniqueDiffOn (by
    intro p hp
    exact (zJv (h.zix hp)
      ((hxsm p hp).contDiffAt (h.isOpen.mem_nhds hp))
      ((hysm p hp).contDiffAt (h.isOpen.mem_nhds hp))
      (h.determinant p hp) (h.good p hp)).contDiffWithinAt) 2
  have hfsm:=zTQ h hV hf
  have hcomponent: ∀ i:Fin 3,WB U s m (zck n m K * C / s)
      (component (zil G V f) i):=by
    intro i
    fin_cases i
    · convert hx2 using 1
      · simp only [Complex.norm_ofNat,zck]
        ring
      · rfl
    · convert hyy using 1
      · unfold zck
        ring
      · rfl
    · exact (zdF U s m).mono_const (by
        exact div_nonneg (mul_nonneg (zf7 n m hK) hC) hs.le)
  exact WB.pi h.isOpen.uniqueDiffOn hs
    (div_nonneg (mul_nonneg (zf7 n m hK) hC) hs.le)
    (fun i=>contDiffOn_pi.mp hfsm i) hcomponent
lemma ZXw {G V:Field n} {U:Set Base} (h:zbD G U)
    {s K C:ℝ} {f:Tensor} (hs:0 < s) (hs1:s≤ 1) (hK:0≤ K) (hC:0≤ C)
    (hf:ContDiffOn ℝ ∞ f U) (hV:ContDiffOn ℝ ∞ V U) (q m:ℕ)
    (hc:zpB G U s (m + q + 1) K)
    (hb:WB U s (m + q + 1) C f)
    (hbV:WB U s (m + q + 1) C V):
    WB U s m ((zck n (m + q) K / s) ^ (q + 1) * C)
      (zlV G V f q):=by
  induction q generalizing m with
  | zero=>
    simpa only [Nat.add_zero,Nat.zero_add,pow_one,div_mul_eq_mul_div,zlV] using
      ZiS h hs hs1 hK hC hc hf hV hb hbV
  | succ q ih=>
    have hm:m + 1 + q + 1=m + (q + 1) + 1:=by omega
    have iht:=ih (m + 1) (hm ▸ hc) (hm ▸ hb) (hm ▸ hbV)
    have han:0≤ zck n (m + 1 + q) K / s:=
      div_nonneg (zf7 n _ hK) hs.le
    have hn:0≤ (zck n (m + 1 + q) K / s) ^ (q + 1) * C:=
      mul_nonneg (pow_nonneg han _) hC
    have hbase:=ZiS h hs hs1 hK hn
      (hc.zaH (by omega)) (zDf h hV hf q)
      (V:=fun _=>0) contDiffOn_const iht ((zdF U s (m + 1)).mono_const hn)
    change WB U s m _ (zil G (fun _=>0) (zlV G V f q))
    apply hbase.mono_const
    have he:m + 1 + q=m + (q + 1):=by omega
    rw [he]
    calc
      _=(zck n m K / s) *
          ((zck n (m + (q + 1)) K / s) ^ (q + 1) * C):=by ring
      _≤ (zck n (m + (q + 1)) K / s) *
          ((zck n (m + (q + 1)) K / s) ^ (q + 1) * C):=by
        apply mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (ZzG (Nat.le_add_right m (q + 1)) n hK) hs.le)
        exact mul_nonneg (pow_nonneg (div_nonneg (zf7 n _ hK) hs.le) _) hC
      _=_:=by ring
lemma zCc {τ:ℝ} (hτ:0 < τ)
    {G V:Field n} (hG:ContDiff ℝ ∞ G) {U:Set Base} (h:zbD G U)
    {s K C:ℝ} {f:Tensor} (hs:0 < s) (hs1:s≤ 1) (hK:0≤ K) (hC:0≤ C)
    (hf:ContDiffOn ℝ ∞ f U) (hVsm:ContDiffOn ℝ ∞ V U)
    (hX: ∀ p∈ U,zaa dx G p ⬝ᵥ V p=0)
    (hY: ∀ p∈ U,zaa dy G p ⬝ᵥ V p=0)
    (hV: ∀ p∈ U,zbQ G p ⬝ᵥ V p=0) (q m:ℕ)
    (hc:zpB G U s (m + q + 1) K)
    (hb:WB U s (m + q + 1) C f)
    (hbV:WB U s (m + q + 1) C V):
    WB U s m (zck n (m + q) K ^ (q + 1) * (τ / s) ^ (q + 1) * C)
      (residual τ G f (zbR τ G V f q)):=by
  have hbound:=ZXw h hs hs1 hK hC hf hVsm q m hc hb hbV
  have hn:0≤ (zck n (m + q) K / s) ^ (q + 1) * C:=
    mul_nonneg (pow_nonneg (div_nonneg (zf7 n _ hK) hs.le) _) hC
  have hsm:=zDf h hVsm hf q
  have hh:=Zji h.isOpen.uniqueDiffOn hs hn hsm hbound
    ((-((τ:ℂ) / Complex.I)) ^ q * ((τ:ℂ) / Complex.I))
  have hnorm:‖(-((τ:ℂ) / Complex.I)) ^ q * ((τ:ℂ) / Complex.I)‖ =τ ^ (q + 1):=by
    simp only [norm_mul,norm_pow,norm_neg,norm_div,Complex.norm_I,div_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hτ,pow_succ]
  rw [hnorm] at hh
  have hconstant:τ ^ (q + 1) * ((zck n (m + q) K / s) ^ (q + 1) * C)=
      zck n (m + q) K ^ (q + 1) * (τ / s) ^ (q + 1) * C:=by
    rw [div_pow,div_pow]
    ring
  rw [hconstant] at hh
  apply hh.congr
  intro p hp
  exact ZeG (ne_of_gt hτ) hG h.isOpen hVsm hf h.determinant
    hX hY h.good hV q p hp
public def znq (G:Field n):Field n:=fun p=>
  zgT (zaa dx G p) (zaa dy G p) 1 0
public def znr (G:Field n):Field n:=fun p=>
  zgT (zaa dx G p) (zaa dy G p) 0 1
public def ziQ (G:Field n):Field n:=fun p=>
  (zbQ G p ⬝ᵥ zbQ G p)⁻¹ • zbQ G p
lemma ZTR (G:Field n) (p:Base) (u v:ℂ):
    zgT (zaa dx G p) (zaa dy G p) u v=
      u • znq G p + v • znr G p:=by
  ext i
  simp only [zgT,znq,znr,liftX,liftY,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring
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
lemma zbD.ziQ {G:Field n} {U:Set Base} (h:zbD G U):
    ContDiffOn ℝ ∞ (ziQ G) U:=by
  intro p hp
  have hb:=zpT (h.zix hp) (h.determinant p hp) dy dy
  unfold SR.SM.ziQ
  change ContDiffWithinAt ℝ ∞ (fun q=>(SR.SM.zdc G dy dy q ⬝ᵥ SR.SM.zdc G dy dy q)⁻¹ • SR.SM.zdc G dy dy q) U p
  simpa only [one_div,Pi.smul_def'] using
    ((zpS (a:=fun _=>(1:ℂ)) contDiffAt_const (zd2 hb hb)
      (h.good p hp)).smul hb).contDiffWithinAt (s:=U)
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
lemma zvx {U:Set Base} (hU:UniqueDiffOn ℝ U)
    {s C D:ℝ} {m:ℕ} {f:Scalar} {V:Field n} (hs:0 < s) (hC:0≤ C) (hD:0≤ D)
    (hf:ContDiffOn ℝ ∞ f U) (hV:ContDiffOn ℝ ∞ V U)
    (hbf:WB U s m C f) (hbV:WB U s m D V):
    WB U s m (2 ^ m * C * D) (fun p=>f p • V p):=by
  apply WB.pi hU hs (by positivity)
  · intro i
    exact hf.mul (contDiffOn_pi.mp hV i)
  · intro i
    exact hbf.mul hU hs.le hC hD hf (contDiffOn_pi.mp hV i) (hbV.component hU hs.le hD hV i)
public def zkr (G V:Field n) (f:Tensor):Field n:=
  let kx:=zgx G V (component f 0) (component f 2)
  let ky:=zf2 G V (component f 1) (component f 2)
  fun p=>kx p • znq G p + ky p • znr G p +
    (zaa dy ky p - zfU G kx ky dy dy p) • ziQ G p
lemma zud (τ:ℝ) {G V:Field n} {f:Tensor} {p:Base}
    (hG:ContDiffAt ℝ ∞ G p) (hV:ContDiffAt ℝ ∞ V p) (hf:ContDiffAt ℝ ∞ f p)
    (hD:gramDet (zaa dx G p) (zaa dy G p)≠ 0)
    (hb:zbQ G p ⬝ᵥ zbQ G p≠ 0):
    zeu τ G V f p=V p - (f p 2 / 2) • ziQ G p +
      ((τ:ℂ) / Complex.I) • zkr G V f p:=by
  have hy:=zoJ hG hV (contDiffAt_pi.mp hf 1) (contDiffAt_pi.mp hf 2) hD hb
  unfold zeu zr3 znU znV reconstruct zi5
  simp only [component]
  rw [zsB (a:=(τ:ℂ) / Complex.I)
    (f:=zf2 G V (component f 1) (component f 2))
    (hy.differentiableAt (by simp)) dy,ztD,Zhi,ZTR]
  ext i
  simp only [zkr,ziQ,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul]
  ring
lemma zJx {G V:Field n} {U:Set Base} (h:zbD G U)
    {f:Tensor} (hV:ContDiffOn ℝ ∞ V U) (hf:ContDiffOn ℝ ∞ f U):
    ContDiffOn ℝ ∞ (zkr G V f) U:=by
  have hx:=zDh h hV (contDiffOn_pi.mp hf 0) (contDiffOn_pi.mp hf 2)
  have hy:=zDi h hV (contDiffOn_pi.mp hf 1) (contDiffOn_pi.mp hf 2)
  exact ((hx.smul h.znq).add (hy.smul h.znr)).add
    (((zpV h.isOpen hy dy).sub (zrC h hx hy dy dy)).smul h.ziQ)
public def zgE (n m:ℕ) (K:ℝ):ℝ:=
  (2 ^ (m + 1) * K + 2 ^ m * K * (1 + 2 ^ (m + 1) * K)) * zmm n (m + 1) K
lemma znx (n m:ℕ) {K:ℝ} (hK:0≤ K):
    0≤ zgE n m K:=by
  unfold zgE
  exact mul_nonneg (by positivity) (zG8 _ _ hK)
lemma ZiM {G V:Field n} {U:Set Base} (h:zbD G U)
    {s K C:ℝ} {m:ℕ} {f:Tensor} (hs:0 < s) (hs1:s≤ 1)
    (hK:0≤ K) (hC:0≤ C) (hc:zbX G U s (m + 1) K)
    (hf:ContDiffOn ℝ ∞ f U) (hV:ContDiffOn ℝ ∞ V U)
    (hb:WB U s (m + 1) C f) (hbV:WB U s (m + 1) C V):
    WB U s m (zgE n m K * C / s) (zkr G V f):=by
  have hks:=zQx h hs.le hK hC hc.tozpB hf hV hb hbV
  have hx:=zDh h hV (contDiffOn_pi.mp hf 0) (contDiffOn_pi.mp hf 2)
  have hy:=zDi h hV (contDiffOn_pi.mp hf 1) (contDiffOn_pi.mp hf 2)
  have hn:0≤ zmm n (m + 1) K * C:=mul_nonneg (zG8 _ _ hK) hC
  have hcn:=div_nonneg hn hs.le
  have hxm:=zyj hs hs1 hn hks.1
  have hym:=zyj hs hs1 hn hks.2
  have htx:=zvx h.isOpen.uniqueDiffOn hs hcn hK hx h.znq hxm
    (hc.dualx.zaH (Nat.le_succ m))
  have hty:=zvx h.isOpen.uniqueDiffOn hs hcn hK hy h.znr hym
    (hc.dualy.zaH (Nat.le_succ m))
  have ht:=htx.add h.isOpen.uniqueDiffOn hs.le (hx.smul h.znq) (hy.smul h.znr) hty
  have hΓ:=zB8 h hs.le hK hcn hx hy dy dy
    (hc.yyX.zaH (Nat.le_succ m)) (hc.yyY.zaH (Nat.le_succ m)) hxm hym
  have hd:=(zHK h.isOpen hs hy hks.2).sub h.isOpen.uniqueDiffOn hs.le
    (zpV h.isOpen hy dy) (zrC h hx hy dy dy) hΓ
  have hnormal:=zvx h.isOpen.uniqueDiffOn hs (by positivity) hK
    ((zpV h.isOpen hy dy).sub (zrC h hx hy dy dy))
    h.ziQ hd (hc.dualn.zaH (Nat.le_succ m))
  have hh:=ht.add h.isOpen.uniqueDiffOn hs.le
    ((hx.smul h.znq).add (hy.smul h.znr))
    (((zpV h.isOpen hy dy).sub (zrC h hx hy dy dy)).smul h.ziQ)
    hnormal
  convert hh using 1
  · unfold zgE
    ring
  · rfl
lemma zJz (τ:ℝ) {G V:Field n} {U:Set Base} (h:zbD G U)
    {f:Tensor} (hV:ContDiffOn ℝ ∞ V U) (hf:ContDiffOn ℝ ∞ f U):
    ContDiffOn ℝ ∞ (zeu τ G V f) U:=by
  intro p hp
  exact (zC9 τ (h.zix hp)
    ((hV p hp).contDiffAt (h.isOpen.mem_nhds hp))
    ((hf p hp).contDiffAt (h.isOpen.mem_nhds hp))
    (h.determinant p hp) (h.good p hp)).contDiffWithinAt
public def zb7 (n m:ℕ) (K:ℝ):ℝ:=1 + 2 ^ m * K + zgE n m K
lemma zh2 (n m:ℕ) {K:ℝ} (hK:0≤ K):
    0≤ zb7 n m K:=by
  unfold zb7
  exact add_nonneg (by positivity) (znx _ _ hK)
lemma ZXY {G V:Field n} {U:Set Base} (h:zbD G U)
    {s K C:ℝ} {m:ℕ} {f:Tensor} (hs:0 < s) (hK:0≤ K) (hC:0≤ C)
    (hc:zbX G U s m K)
    (hf:ContDiffOn ℝ ∞ f U) (hV:ContDiffOn ℝ ∞ V U)
    (hb:WB U s m C f) (hbV:WB U s m C V):
    WB U s m (C + 2 ^ m * C * K)
      (fun p=>V p - (f p 2 / 2) • ziQ G p):=by
  have hf2:=contDiffOn_pi.mp hf 2
  have hhalf:=zQu h.isOpen.uniqueDiffOn hC hf2
    (hb.component h.isOpen.uniqueDiffOn hs.le hC hf 2)
  have hn:=zvx h.isOpen.uniqueDiffOn hs hC hK (hf2.div_const 2) h.ziQ
    hhalf hc.dualn
  exact hbV.sub h.isOpen.uniqueDiffOn hs.le hV ((hf2.div_const 2).smul h.ziQ) hn
lemma ZX0 {τ:ℝ} (hτ:0 < τ)
    {G V:Field n} {U:Set Base} (h:zbD G U)
    {s K C:ℝ} {m:ℕ} {f:Tensor} (hs:0 < s) (hτs:τ≤ s) (hs1:s≤ 1)
    (hK:0≤ K) (hC:0≤ C) (hc:zbX G U s (m + 1) K)
    (hf:ContDiffOn ℝ ∞ f U) (hV:ContDiffOn ℝ ∞ V U)
    (hb:WB U s (m + 1) C f) (hbV:WB U s (m + 1) C V):
    WB U s m (zgE n m K * C)
      (fun p=>((τ:ℂ) / Complex.I) • zkr G V f p):=by
  have hcorr:=ZiM h hs hs1 hK hC hc hf hV hb hbV
  have hsm:=zJx h hV hf
  have hsmall:=hcorr.zv1 h.isOpen.uniqueDiffOn hs
    (div_nonneg (mul_nonneg (znx _ _ hK) hC) hs.le)
    hsm ((τ:ℂ) / Complex.I)
  have hnorm:‖(τ:ℂ) / Complex.I‖ =τ:=by
    simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hτ]
  rw [hnorm] at hsmall
  apply hsmall.mono_const
  calc
    _≤ s * (zgE n m K * C / s):=
      mul_le_mul_of_nonneg_right hτs
        (div_nonneg (mul_nonneg (znx _ _ hK) hC) hs.le)
    _=_:=by field_simp
lemma ZXG {τ:ℝ} (hτ:0 < τ)
    {G V:Field n} {U:Set Base} (h:zbD G U)
    {s K C:ℝ} {m:ℕ} {f:Tensor} (hs:0 < s) (hτs:τ≤ s) (hs1:s≤ 1)
    (hK:0≤ K) (hC:0≤ C) (hc:zbX G U s (m + 1) K)
    (hf:ContDiffOn ℝ ∞ f U) (hV:ContDiffOn ℝ ∞ V U)
    (hb:WB U s (m + 1) C f) (hbV:WB U s (m + 1) C V):
    WB U s m (zb7 n m K * C) (fun p=>V p - (f p 2 / 2) • ziQ G p +
        ((τ:ℂ) / Complex.I) • zkr G V f p):=by
  have hvn:=ZXY h hs hK hC (hc.zaH (Nat.le_succ m))
    hf hV (hb.zaH (Nat.le_succ m)) (hbV.zaH (Nat.le_succ m))
  have hsmall:=ZX0 hτ h hs hτs hs1 hK hC hc hf hV hb hbV
  have hf2:=contDiffOn_pi.mp hf 2
  have hlead:ContDiffOn ℝ ∞ (fun p=>V p - (f p 2 / 2) • ziQ G p) U:=
    hV.sub ((hf2.div_const 2).smul h.ziQ)
  have hsc:ContDiffOn ℝ ∞ (fun p=>((τ:ℂ) / Complex.I) • zkr G V f p) U:=
    by
    simpa only [Pi.smul_def'] using
      (contDiffOn_const (c:=(τ:ℂ) / Complex.I)).smul (zJx h hV hf)
  have hsum:WB U s m (C + 2 ^ m * C * K + zgE n m K * C)
      (fun p=>V p - (f p 2 / 2) • ziQ G p +
        ((τ:ℂ) / Complex.I) • zkr G V f p):=
    hvn.add h.isOpen.uniqueDiffOn hs.le hlead hsc hsmall
  have he:C + 2 ^ m * C * K + zgE n m K * C=zb7 n m K * C:=by
    unfold zb7
    ring
  rw [he] at hsum
  exact hsum
lemma zCa {τ:ℝ} (hτ:0 < τ)
    {G V:Field n} {U:Set Base} (h:zbD G U)
    {s K C:ℝ} {m:ℕ} {f:Tensor} (hs:0 < s) (hτs:τ≤ s) (hs1:s≤ 1)
    (hK:0≤ K) (hC:0≤ C) (hc:zbX G U s (m + 1) K)
    (hf:ContDiffOn ℝ ∞ f U) (hV:ContDiffOn ℝ ∞ V U)
    (hb:WB U s (m + 1) C f) (hbV:WB U s (m + 1) C V):
    WB U s m (zb7 n m K * C) (zeu τ G V f):=by
  have hh:=ZXG hτ h hs hτs hs1 hK hC hc hf hV hb hbV
  exact hh.congr (fun p hp=>zud τ (h.zix hp)
    ((hV p hp).contDiffAt (h.isOpen.mem_nhds hp))
    ((hf p hp).contDiffAt (h.isOpen.mem_nhds hp)) (h.determinant p hp) (h.good p hp))
lemma ZiY {τ:ℝ} (hτ:0 < τ)
    {G V:Field n} {U:Set Base} (h:zbD G U)
    {s K C:ℝ} {m:ℕ} (hs:0 < s) (hs1:s≤ 1) (hK:0≤ K) (hC:0≤ C)
    (hc:zbX G U s (m + 1) K)
    (hV:ContDiffOn ℝ ∞ V U) (hbV:WB U s (m + 1) C V):
    WB U s m (zgE n m K * (τ / s) * C)
      (fun p=>zeu τ G V (fun _=>0) p - V p):=by
  have hz:WB U s (m + 1) C (fun _:Base=>(0:Fin 3→ ℂ)):=
    (zdF U s (m + 1)).mono_const hC
  have hcorr:=ZiM h hs hs1 hK hC hc contDiffOn_const hV hz hbV
  have hsm:=zJx h hV (f:=fun _=>0) contDiffOn_const
  have hh:=hcorr.zv1 h.isOpen.uniqueDiffOn hs
    (div_nonneg (mul_nonneg (znx _ _ hK) hC) hs.le)
    hsm ((τ:ℂ) / Complex.I)
  have hnorm:‖(τ:ℂ) / Complex.I‖ =τ:=by
    simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hτ]
  rw [hnorm] at hh
  have he:τ * (zgE n m K * C / s)=
      zgE n m K * (τ / s) * C:=by ring
  rw [he] at hh
  apply hh.congr
  intro p hp
  dsimp only
  rw [zud τ (f:=fun _=>0) (h.zix hp)
    ((hV p hp).contDiffAt (h.isOpen.mem_nhds hp)) contDiffAt_const
    (h.determinant p hp) (h.good p hp)]
  simp
lemma zgZ (τ:ℝ) {G V:Field n} {U:Set Base} (h:zbD G U)
    {f:Tensor} (hV:ContDiffOn ℝ ∞ V U) (hf:ContDiffOn ℝ ∞ f U) (q:ℕ):
    ContDiffOn ℝ ∞ (zbR τ G V f q) U:=by
  intro p hp
  exact (zJt τ (h.zix hp)
    ((hV p hp).contDiffAt (h.isOpen.mem_nhds hp))
    ((hf p hp).contDiffAt (h.isOpen.mem_nhds hp))
    (h.determinant p hp) (h.good p hp) q).contDiffWithinAt
lemma zy4 (τ:ℝ) {G Z:Field n} {U:Set Base} (h:zbD G U)
    {f:Tensor} (hZ:ContDiffOn ℝ ∞ Z U) (hf:ContDiffOn ℝ ∞ f U):
    ContDiffOn ℝ ∞ (residual τ G f Z) U:=by
  intro p hp
  exact (ztE τ (h.zix hp)
    ((hZ p hp).contDiffAt (h.isOpen.mem_nhds hp))
    ((hf p hp).contDiffAt (h.isOpen.mem_nhds hp))).contDiffWithinAt
public def zhh (n m:ℕ) (K:ℝ):ℕ→ ℝ
  | 0=>zgE n m K
  | q + 1=>zhh n m K q +
      zb7 n m K * zck n (m + 1 + q) K ^ (q + 1)
lemma znY (n m q:ℕ) {K:ℝ} (hK:0≤ K):
    0≤ zhh n m K q:=by
  induction q with
  | zero=>exact znx _ _ hK
  | succ q ih=>exact add_nonneg ih (mul_nonneg (zh2 _ _ hK)
      (pow_nonneg (zf7 _ _ hK) _))
lemma Zi5 {τ:ℝ} (hτ:0 < τ)
    {G V:Field n} (hG:ContDiff ℝ ∞ G) {U:Set Base} (h:zbD G U)
    {s K C:ℝ} (hs:0 < s) (hτs:τ≤ s) (hs1:s≤ 1) (hK:0≤ K) (hC:0≤ C)
    (hVsm:ContDiffOn ℝ ∞ V U)
    (hX: ∀ p∈ U,zaa dx G p ⬝ᵥ V p=0)
    (hY: ∀ p∈ U,zaa dy G p ⬝ᵥ V p=0)
    (hV: ∀ p∈ U,zbQ G p ⬝ᵥ V p=0) (q m:ℕ)
    (hc:zbX G U s (m + q + 1) K)
    (hbV:WB U s (m + q + 1) C V):
    WB U s m (zhh n m K q * (τ / s) * C)
      (fun p=>zbR τ G V (fun _=>0) q p - V p):=by
  induction q with
  | zero=>
    simpa only [Nat.add_zero,zhh,zbR] using
      ZiY hτ h hs hs1 hK hC hc hVsm hbV
  | succ q ih=>
    have hi:=ih (hc.zaH (by omega)) (hbV.zaH (by omega))
    have hm:m + 1 + q + 1=m + (q + 1) + 1:=by omega
    have hce:zbX G U s (m + 1 + q + 1) K:=hm ▸ hc
    have hbe:WB U s (m + 1 + q + 1) C V:=hm ▸ hbV
    have hzero:WB U s (m + 1 + q + 1) C (fun _:Base=>(0:Fin 3→ ℂ)):=
      (zdF U s _).mono_const hC
    have hr:=zCc hτ hG h hs hs1 hK hC
      contDiffOn_const hVsm hX hY hV q (m + 1) hce.tozpB hzero hbe
    have hrsm:=zy4 τ h (zgZ τ h hVsm (f:=fun _=>0) contDiffOn_const q)
      (f:=fun _=>0) contDiffOn_const
    have hn:0≤ zck n (m + 1 + q) K ^ (q + 1) * (τ / s) ^ (q + 1) * C:=
      mul_nonneg (mul_nonneg (pow_nonneg (zf7 _ _ hK) _)
        (pow_nonneg (div_nonneg hτ.le hs.le) _)) hC
    have hp:=zCa hτ h hs hτs hs1 hK hn
      (hc.zaH (by omega)) hrsm (V:=fun _=>0) contDiffOn_const hr
      ((zdF U s (m + 1)).mono_const hn)
    have hp':WB U s m
        (zb7 n m K * zck n (m + 1 + q) K ^ (q + 1) * (τ / s) * C)
        (zlH τ G (residual τ G (fun _=>0) (zbR τ G V (fun _=>0) q))):=by
      apply hp.mono_const
      have hpow:(τ / s) ^ (q + 1)≤ τ / s:=by
        simpa only [pow_one] using pow_le_pow_of_le_one (div_nonneg hτ.le hs.le)
          ((div_le_one hs).2 hτs) (Nat.le_add_left 1 q)
      calc
        _=(zb7 n m K * zck n (m + 1 + q) K ^ (q + 1) * C) *
          (τ / s) ^ (q + 1):=by ring
        _≤ (zb7 n m K * zck n (m + 1 + q) K ^ (q + 1) * C) *
          (τ / s):=mul_le_mul_of_nonneg_left hpow
            (mul_nonneg (mul_nonneg (zh2 _ _ hK)
              (pow_nonneg (zf7 _ _ hK) _)) hC)
        _=_:=by ring
    have hpSm:=zJz τ h (V:=fun _=>0) contDiffOn_const hrsm
    have hh:=hi.sub h.isOpen.uniqueDiffOn hs.le
      ((zgZ τ h hVsm (f:=fun _=>0) contDiffOn_const q).sub hVsm) hpSm hp'
    have he:zhh n m K q * (τ / s) * C +
        zb7 n m K * zck n (m + 1 + q) K ^ (q + 1) * (τ / s) * C=
        zhh n m K (q + 1) * (τ / s) * C:=by
      simp only [zhh]
      ring
    rw [he] at hh
    apply hh.congr
    intro p hp
    simp only [zbR,zlH]
    abel
end Quantitative
end SR.SM
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.zav
public abbrev Base:=ℝ × ℝ
public abbrev CVec (n:ℕ):=Fin n→ ℂ
public abbrev RVec (n:ℕ):=Fin n→ ℝ
public def realPart {n:ℕ} (Z:CVec n):RVec n:=fun i=>(Z i).re
public def conjugate {n:ℕ} (Z:CVec n):CVec n:=fun i=>star (Z i)
public def phase (θ:ℝ):ℂ:=Complex.exp ((θ:ℂ) * I)
public def zcV {n:ℕ} (θ:ℝ) (Z:CVec n):RVec n:=realPart (phase θ • Z)
lemma Zcm (θ ψ:ℝ):phase (θ + ψ)=phase θ * phase ψ:=by
  simp only [phase,ofReal_add,add_mul,Complex.exp_add]
lemma ZI5 (θ:ℝ):star (phase θ)=phase (-θ):=by
  simp only [phase,Complex.star_def,← Complex.exp_conj,map_mul,conj_ofReal,conj_I,ofReal_neg]
  congr 1
  ring
lemma ZJo (θ ψ:ℝ):phase (θ - ψ)=phase θ * star (phase ψ):=by
  rw [ZI5,← Zcm,sub_eq_add_neg]
lemma ZJp:phase 0=1:=by simp [phase]
lemma ZNT (a b:ℂ):a.re * b.re=((a * star b).re + (a * b).re) / 2:=by
  simp only [Complex.star_def,mul_re,conj_re,conj_im]
  ring
lemma ZFt (θ ψ:ℝ) (a b:ℂ):
    (phase θ * a).re * (phase ψ * b).re=
      ((phase (θ - ψ) * (a * star b)).re + (phase (θ + ψ) * (a * b)).re) / 2:=by
  rw [ZNT,ZJo,Zcm]
  simp only [Complex.star_def,map_mul]
  congr 2 <;> congr 1 <;> ring
lemma Zd1 {n:ℕ} (θ ψ:ℝ) (A B:CVec n):
    zcV θ A ⬝ᵥ zcV ψ B=
      ((phase (θ - ψ) * (A ⬝ᵥ conjugate B)).re +
        (phase (θ + ψ) * (A ⬝ᵥ B)).re) / 2:=by
  unfold zcV realPart dotProduct conjugate
  simp only [Pi.smul_apply,smul_eq_mul,ZFt,Finset.mul_sum,Complex.re_sum]
  rw [← Finset.sum_div,Finset.sum_add_distrib]
lemma zGf {n:ℕ} (θ:ℝ) (A B:CVec n):
    zcV θ A ⬝ᵥ zcV θ B=
      (A ⬝ᵥ conjugate B).re / 2 + (phase (2 * θ) * (A ⬝ᵥ B)).re / 2:=by
  rw [Zd1,sub_self,ZJp,one_mul]
  have h:θ + θ=2 * θ:=by ring
  rw [h,add_div]
public def zdo {n:ℕ} (τ:ℝ) (φ:Base→ ℝ) (Z:Base→ CVec n)
    (v:Base) (p:Base):CVec n:=
  fderiv ℝ Z p v + (I / (τ:ℂ) * (fderiv ℝ φ p v:ℂ)) • Z p
public def displacement {n:ℕ} (τ:ℝ) (φ:Base→ ℝ) (Z:Base→ CVec n):Base→ RVec n:=
  fun p=>zcV (φ p / τ) (Z p)
public def zh6 (n:ℕ):CVec n→L[ℝ] RVec n:=
  ContinuousLinearMap.pi fun i=>Complex.reCLM.comp (ContinuousLinearMap.proj i)
lemma ZNF {n:ℕ} (Z:CVec n):zh6 n Z=realPart Z:=rfl
lemma Zcp {φ:Base→ ℝ} {p:Base}
    (hφ:DifferentiableAt ℝ φ p) (τ:ℝ):
    HasFDerivAt (fun q=>phase (φ q / τ))
      (phase (φ p / τ) • ((I / (τ:ℂ)) • (Complex.ofRealCLM.comp (fderiv ℝ φ p)))) p:=by
  have h:=((Complex.ofRealCLM.hasFDerivAt.comp p hφ.hasFDerivAt).const_mul
    (I / (τ:ℂ))).cexp
  have he (q:Base):phase (φ q / τ)=Complex.exp (I / (τ:ℂ) * (φ q:ℂ)):=by
    simp only [phase,ofReal_div]
    congr 1
    ring
  simpa only [Function.comp_def,Complex.ofRealCLM_apply,he] using h
lemma zwo {n:ℕ} {φ:Base→ ℝ} {Z:Base→ CVec n} {p:Base}
    (hφ:DifferentiableAt ℝ φ p) (hZ:DifferentiableAt ℝ Z p) (τ:ℝ) (v:Base):
    fderiv ℝ (displacement τ φ Z) p v=
      zcV (φ p / τ) (zdo τ φ Z v p):=by
  have hc:=((Zcp hφ τ).fun_smul hZ.hasFDerivAt)
  have hr:=(zh6 n).hasFDerivAt.comp p hc
  simp only [Function.comp_def] at hr
  rw [show displacement τ φ Z=fun q=>zh6 n (phase (φ q / τ) • Z q) from rfl,
    hr.fderiv]
  ext i
  simp only [zh6,ContinuousLinearMap.comp_apply,ContinuousLinearMap.pi_apply,
    Complex.reCLM_apply,ContinuousLinearMap.proj_apply,add_apply,
    smul_apply,ContinuousLinearMap.smulRight_apply,
    Complex.ofRealCLM_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    zcV,realPart,zdo]
  congr 1
  ring
public def zca {n:ℕ} (A B:CVec n):ℝ:=(A ⬝ᵥ conjugate B).re / 2
public def ztW {n:ℕ} (θ:ℝ) (A B:CVec n):ℝ:=
  (phase (2 * θ) * (A ⬝ᵥ B)).re / 2
public def ztQ {n:ℕ} (θ ψ:ℝ) (A B:CVec n):ℝ:=
  ((phase (θ - ψ) * (A ⬝ᵥ conjugate B)).re +
    (phase (θ + ψ) * (A ⬝ᵥ B)).re) / 2
lemma Zyr {n:ℕ} {ι:Type*} [Fintype ι] [DecidableEq ι]
    (θ:ι→ ℝ) (A B:ι→ CVec n):
    (∑ i,zcV (θ i) (A i)) ⬝ᵥ (∑ i,zcV (θ i) (B i))=
      (∑ i,zca (A i) (B i)) + (∑ i,ztW (θ i) (A i) (B i)) +
        ∑ i,∑ j∈ Finset.univ.erase i,ztQ (θ i) (θ j) (A i) (B j):=by
  simp only [sum_dotProduct,dotProduct_sum]
  have hi (i:ι):
      ∑ j,zcV (θ i) (A i) ⬝ᵥ zcV (θ j) (B j)=
        zca (A i) (B i) + ztW (θ i) (A i) (B i) +
          ∑ j∈ Finset.univ.erase i,ztQ (θ i) (θ j) (A i) (B j):=by
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i),zGf]
    simp only [Zd1,ztQ,zca,ztW]
    ring
  rw [Finset.sum_comm]
  simp only [hi,Finset.sum_add_distrib]
lemma zKq {n:ℕ} {φ:Base→ ℝ} {Z:Base→ CVec n} {p:Base}
    (hφ:DifferentiableAt ℝ φ p) (hZ:DifferentiableAt ℝ Z p) (τ:ℝ):
    DifferentiableAt ℝ (displacement τ φ Z) p:=
  ((zh6 n).hasFDerivAt.comp p
    ((Zcp hφ τ).fun_smul hZ.hasFDerivAt)).differentiableAt
public def zew {n:ℕ} {ι:Type*} [Fintype ι]
    (τ:ℝ) (φ:ι→ Base→ ℝ) (Z:ι→ Base→ CVec n):Base→ RVec n:=
  fun p=> ∑ i,displacement τ (φ i) (Z i) p
public def zF9 {n:ℕ} (U:Base→ RVec n) (v w p:Base):ℝ:=
  fderiv ℝ U p v ⬝ᵥ fderiv ℝ U p w
public def zkI {n:ℕ} {ι:Type*} [Fintype ι]
    (τ:ℝ) (φ:ι→ Base→ ℝ) (Z:ι→ Base→ CVec n) (v w p:Base):ℝ:=
  ∑ i,zca (zdo τ (φ i) (Z i) v p)
    (zdo τ (φ i) (Z i) w p)
lemma ZdL {n:ℕ} {ι:Type*} [Fintype ι] [DecidableEq ι]
    (τ:ℝ) {φ:ι→ Base→ ℝ} {Z:ι→ Base→ CVec n} {p:Base}
    (hφ: ∀ i,DifferentiableAt ℝ (φ i) p) (hZ: ∀ i,DifferentiableAt ℝ (Z i) p)
    (v w:Base):
    zF9 (zew τ φ Z) v w p=zkI τ φ Z v w p +
      (∑ i,ztW (φ i p / τ) (zdo τ (φ i) (Z i) v p)
        (zdo τ (φ i) (Z i) w p)) +
      ∑ i,∑ j∈ Finset.univ.erase i,
        ztQ (φ i p / τ) (φ j p / τ) (zdo τ (φ i) (Z i) v p)
          (zdo τ (φ j) (Z j) w p):=by
  have hd (v:Base):fderiv ℝ (zew τ φ Z) p v=
      ∑ i,zcV (φ i p / τ) (zdo τ (φ i) (Z i) v p):=by
    unfold zew
    rw [fderiv_fun_sum (fun i _=>zKq (hφ i) (hZ i) τ)]
    simp only [sum_apply,zwo (hφ _) (hZ _)]
  rw [zF9,hd v,hd w,Zyr]
  rfl
public def zz7 {n:ℕ} (δ b ξ:ℝ) (N:RVec n):CVec n:=
  fun j=>I * ((Real.sqrt 2 * δ * b * ξ * N j:ℝ):ℂ)
lemma ZCV {n:ℕ} (δ b ξ ζ:ℝ) (N:RVec n)
    (hN:N ⬝ᵥ N=1):
    zca (zz7 δ b ξ N) (zz7 δ b ζ N)=
      δ ^ 2 * b ^ 2 * ξ * ζ:=by
  have hs:Real.sqrt 2 * Real.sqrt 2=2:=Real.mul_self_sqrt (by norm_num)
  unfold zca dotProduct conjugate zz7
  simp only [Complex.star_def,map_mul,conj_I,conj_ofReal,Complex.re_sum,
    mul_re,mul_im,I_re,I_im,ofReal_re,ofReal_im,zero_mul,mul_zero,
    zero_sub,sub_zero,zero_add,one_mul,neg_re,neg_im,neg_zero]
  have he (j:Fin n):
      -(Real.sqrt 2 * δ * b * ξ * N j * -(Real.sqrt 2 * δ * b * ζ * N j))=
        (2 * δ ^ 2 * b ^ 2 * ξ * ζ) * (N j * N j):=by
    calc
      _=(Real.sqrt 2 * Real.sqrt 2) * δ ^ 2 * b ^ 2 * ξ * ζ * (N j * N j):=by ring
      _=_:=by rw [hs]
  simp only [neg_one_mul,he,← Finset.mul_sum]
  change 2 * δ ^ 2 * b ^ 2 * ξ * ζ * (N ⬝ᵥ N) / 2=_
  rw [hN]
  ring
end SR.zav
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.SM
open SR.WE
lemma zeN {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U:Set Base} (hU:IsOpen U) {f:Base→ E} (hf:ContDiffOn ℝ ∞ f U) (v:Base):
    ContDiffOn ℝ ∞ (zaa v f) U:=by
  intro p hp
  exact (zeg ((hf p hp).contDiffAt (hU.mem_nhds hp)) v).contDiffWithinAt
public def zcv {n:ℕ} (τ:ℝ) (Z:Field n) (v:Base):Field n:=
  fun p=>zaa v Z p + (Complex.I / (τ:ℂ) * (v.1:ℂ)) • Z p
lemma zEt {n:ℕ} (τ:ℝ) (Z:Field n) (v:Base) (p:Base):
    zcv τ Z v p=
      SR.zav.zdo τ Prod.fst Z v p:=by
  simp [zcv,SR.zav.zdo,
    zaa,fderiv_fst]
lemma ziG {n:ℕ} {U:Set Base} (hU:IsOpen U)
    {Z:Field n} (hZ:ContDiffOn ℝ ∞ Z U) (τ:ℝ) (v:Base):
    ContDiffOn ℝ ∞ (zcv τ Z v) U:=by
  have hh:ContDiffOn ℝ ∞ (fun p=>(Complex.I / (τ:ℂ) * (v.1:ℂ)) • Z p) U:=by
    simpa only [Pi.smul_def'] using
      (contDiffOn_const (c:=Complex.I / (τ:ℂ) * (v.1:ℂ))).smul hZ
  exact (zeN hU hZ v).add hh
lemma zX3 {n:ℕ} (τ:ℝ) (Z V:Field n) (v p:Base):
    zcv τ Z v p - (Complex.I / (τ:ℂ) * (v.1:ℂ)) • V p=
      zaa v Z p + (Complex.I / (τ:ℂ) * (v.1:ℂ)) • (Z p - V p):=by
  simp only [zcv,smul_sub]
  abel
lemma zQv {n:ℕ} {τ:ℝ} (hτ:0 < τ)
    {G V:Field n} (hG:ContDiff ℝ ∞ G) {U:Set Base} (h:zbD G U)
    {s K C:ℝ} (hs:0 < s) (hτs:τ≤ s) (hs1:s≤ 1) (hK:0≤ K) (hC:0≤ C)
    (hVsm:ContDiffOn ℝ ∞ V U)
    (hX: ∀ p∈ U,zaa dx G p ⬝ᵥ V p=0)
    (hY: ∀ p∈ U,zaa dy G p ⬝ᵥ V p=0)
    (hV: ∀ p∈ U,zbQ G p ⬝ᵥ V p=0) (q m:ℕ)
    (hc:zbX G U s (m + q + 1) K)
    (hbV:WB U s (m + q + 1) C V):
    WB U s m ((1 + zhh n m K q) * C)
      (zbR τ G V (fun _=>0) q):=by
  have he:=Zi5 hτ hG h hs hτs hs1 hK hC hVsm hX hY hV q m hc hbV
  have hz:=zgZ τ h hVsm (f:=fun _=>0) contDiffOn_const q
  have hv:=hbV.zaH (show m≤ m + q + 1 by omega)
  have ha:=hv.add h.isOpen.uniqueDiffOn hs.le hVsm (hz.sub hVsm) he
  have ha':WB U s m (C + zhh n m K q * (τ / s) * C)
      (zbR τ G V (fun _=>0) q):=ha.congr (fun _ _=>by dsimp only; abel)
  apply ha'.mono_const
  have hrat:τ / s≤ 1:=(div_le_one hs).2 hτs
  have hnon:=mul_nonneg (znY n m q hK) hC
  nlinarith [mul_le_mul_of_nonneg_left hrat hnon]
public def zkH (n m:ℕ) (K:ℝ) (q:ℕ):ℝ:=
  1 + zhh n (m + 1) K q + zhh n m K q
lemma zLy (n m q:ℕ) {K:ℝ} (hK:0≤ K):
    0 < zkH n m K q:=by
  have h1:=znY n (m + 1) q hK
  have h0:=znY n m q hK
  unfold zkH
  linarith
lemma zQs {n:ℕ} {τ:ℝ} (hτ:0 < τ)
    {G V:Field n} (hG:ContDiff ℝ ∞ G) {U:Set Base} (h:zbD G U)
    {s K C:ℝ} (hs:0 < s) (hτs:τ≤ s) (hs1:s≤ 1) (hK:0≤ K) (hC:0≤ C)
    (hVsm:ContDiffOn ℝ ∞ V U)
    (hX: ∀ p∈ U,zaa dx G p ⬝ᵥ V p=0)
    (hY: ∀ p∈ U,zaa dy G p ⬝ᵥ V p=0)
    (hV: ∀ p∈ U,zbQ G p ⬝ᵥ V p=0) (q m:ℕ)
    (hc:zbX G U s (m + q + 2) K)
    (hbV:WB U s (m + q + 2) C V)
    (v:Base) (hv:‖v‖ ≤ 1):
    WB U s m (zkH n m K q * (C / s))
      (fun p=>zcv τ (zbR τ G V (fun _=>0) q) v p -
        (Complex.I / (τ:ℂ) * (v.1:ℂ)) • V p):=by
  have hm:m + 1 + q + 1=m + q + 2:=by omega
  have hc':zbX G U s (m + 1 + q + 1) K:=hm.symm ▸ hc
  have hb':WB U s (m + 1 + q + 1) C V:=hm.symm ▸ hbV
  have hbZ:=zQv hτ hG h hs hτs hs1 hK hC hVsm hX hY hV q (m + 1) hc' hb'
  have hZsm:=zgZ τ h hVsm (f:=fun _=>0) contDiffOn_const q
  have hd:=hbZ.directional h.isOpen hs hZsm v
  have hdn:0≤ (1 + zhh n (m + 1) K q) * C / s:=by
    exact div_nonneg (mul_nonneg (by linarith [znY n (m + 1) q hK]) hC) hs.le
  have hd':WB U s m ((1 + zhh n (m + 1) K q) * C / s)
      (zaa v (zbR τ G V (fun _=>0) q)):=by
    exact hd.mono_const (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hv hdn)
  have he:=Zi5 hτ hG h hs hτs hs1 hK hC hVsm hX hY hV q m
    (hc.zaH (by omega)) (hbV.zaH (by omega))
  have hen:=mul_nonneg (mul_nonneg (znY n m q hK)
    (div_nonneg hτ.le hs.le)) hC
  have he':=he.zv1 h.isOpen.uniqueDiffOn hs hen (hZsm.sub hVsm)
    (Complex.I / (τ:ℂ) * (v.1:ℂ))
  have hnorm:‖Complex.I / (τ:ℂ) * (v.1:ℂ)‖ ≤ 1 / τ:=by
    rw [norm_mul,norm_div]
    simp only [Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hτ]
    exact mul_le_of_le_one_right (div_nonneg zero_le_one hτ.le)
      (by simpa only [Real.norm_eq_abs] using (norm_fst_le v).trans hv)
  have he'':WB U s m (zhh n m K q * C / s)
      (fun p=>(Complex.I / (τ:ℂ) * (v.1:ℂ)) •
        (zbR τ G V (fun _=>0) q p - V p)):=by
    apply he'.mono_const
    calc
      _≤ (1 / τ) * (zhh n m K q * (τ / s) * C):=
        mul_le_mul_of_nonneg_right hnorm hen
      _=_:=by field_simp [ne_of_gt hτ]
  have hsc:ContDiffOn ℝ ∞ (fun p=>(Complex.I / (τ:ℂ) * (v.1:ℂ)) •
      (zbR τ G V (fun _=>0) q p - V p)) U:=by
    simpa only [Pi.smul_def'] using
      (contDiffOn_const (c:=Complex.I / (τ:ℂ) * (v.1:ℂ))).smul (hZsm.sub hVsm)
  have ha:=hd'.add h.isOpen.uniqueDiffOn hs.le (zeN h.isOpen hZsm v) hsc he''
  have heq:(1 + zhh n (m + 1) K q) * C / s + zhh n m K q * C / s=
      zkH n m K q * (C / s):=by unfold zkH; ring
  rw [heq] at ha
  exact ha.congr (fun p _=>zX3 τ _ V v p)
end SR.SM
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.zav
open SR.WE
lemma zDd {n:ℕ} {U:Set Base} {Z:Base→ CVec n}
    (hZ:ContDiffOn ℝ ∞ Z U):ContDiffOn ℝ ∞ (fun p=>conjugate (Z p)) U:=by
  apply contDiffOn_pi.mpr
  intro i
  exact Complex.conjCLE.contDiff.comp_contDiffOn (contDiffOn_pi.mp hZ i)
lemma ZiP {n:ℕ} {U:Set Base} (hU:UniqueDiffOn ℝ U)
    {s C:ℝ} {m:ℕ} {Z:Base→ CVec n} (hs:0 < s) (hC:0≤ C)
    (hZ:ContDiffOn ℝ ∞ Z U) (hbZ:WB U s m C Z):
    WB U s m C (fun p=>conjugate (Z p)):=by
  apply WB.pi hU hs hC
  · intro i
    exact Complex.conjCLE.contDiff.comp_contDiffOn (contDiffOn_pi.mp hZ i)
  · intro i
    have hh:=(hbZ.component hU hs.le hC hZ i).linear hU hs.le
      (contDiffOn_pi.mp hZ i) Complex.conjCLE.toContinuousLinearMap
    apply hh.mono_const
    apply mul_le_of_le_one_left hC
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    simp
public def zzP:ℂ→L[ℝ] ℝ:=(2:ℝ)⁻¹ • Complex.reCLM
lemma zLA (z:ℂ):zzP z=z.re / 2:=by
  simp [zzP,div_eq_mul_inv,mul_comm]
lemma ZAE:‖zzP‖ ≤ 1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  rw [zLA]
  simp only [norm_div,Real.norm_eq_abs,abs_of_nonneg (by norm_num:(0:ℝ)≤ 2),one_mul]
  have hr:=Complex.abs_re_le_norm z
  linarith [norm_nonneg z]
lemma zrE {n:ℕ} {U:Set Base} {A B:Base→ CVec n}
    (hA:ContDiffOn ℝ ∞ A U) (hB:ContDiffOn ℝ ∞ B U):
    ContDiffOn ℝ ∞ (fun p=>zca (A p) (B p)) U:=by
  have hc:=zDd hB
  have hd:ContDiffOn ℝ ∞ (fun p=>A p ⬝ᵥ conjugate (B p)) U:=
    ContDiffOn.sum (fun i _=>(contDiffOn_pi.mp hA i).mul (contDiffOn_pi.mp hc i))
  simpa only [Function.comp_def,zLA,zca] using
    zzP.contDiff.comp_contDiffOn hd
lemma Zjj {n:ℕ} {U:Set Base} (hU:UniqueDiffOn ℝ U)
    {s C D:ℝ} {m:ℕ} {A B:Base→ CVec n} (hs:0 < s)
    (hC:0≤ C) (hD:0≤ D)
    (hA:ContDiffOn ℝ ∞ A U) (hB:ContDiffOn ℝ ∞ B U)
    (hbA:WB U s m C A) (hbB:WB U s m D B):
    WB U s m ((n:ℝ) * (2 ^ m * C * D))
      (fun p=>zca (A p) (B p)):=by
  have hc:=zDd hB
  have hbc:=ZiP hU hs hD hB hbB
  have hd:=hbA.dot hU hs.le hC hD hA hc hbc
  have hds:ContDiffOn ℝ ∞ (fun p=>A p ⬝ᵥ conjugate (B p)) U:=
    ContDiffOn.sum (fun i _=>(contDiffOn_pi.mp hA i).mul (contDiffOn_pi.mp hc i))
  have hh:=hd.linear hU hs.le hds zzP
  simp only [Fintype.card_fin] at hh
  have hn:0≤ (n:ℝ) * (2 ^ m * C * D):=by positivity
  have hh':=hh.mono_const (mul_le_of_le_one_left hn ZAE)
  simpa only [Function.comp_def,zLA,zca,Fintype.card_fin] using hh'
lemma zCf {n:ℕ} (A B C:CVec n):
    zca (A - B) C=zca A C - zca B C:=by
  simp [zca,sub_dotProduct,sub_div]
lemma zCg {n:ℕ} (A B C:CVec n):
    zca A (B - C)=zca A B - zca A C:=by
  have hc:conjugate (B - C)=conjugate B - conjugate C:=by ext i; simp [conjugate]
  simp [zca,hc,dotProduct_sub,sub_div]
lemma ZYe {n:ℕ} (A B Z W:CVec n):
    zca Z W - zca A B=zca (Z - A) W + zca A (W - B):=by
  rw [zCf,zCg]
  ring
lemma zQz {n:ℕ} {U:Set Base} (hU:UniqueDiffOn ℝ U)
    {s C D E F:ℝ} {m:ℕ} {A B Z W:Base→ CVec n} (hs:0 < s)
    (hC:0≤ C) (hD:0≤ D) (hE:0≤ E) (hF:0≤ F)
    (hA:ContDiffOn ℝ ∞ A U) (hB:ContDiffOn ℝ ∞ B U)
    (hZ:ContDiffOn ℝ ∞ Z U) (hW:ContDiffOn ℝ ∞ W U)
    (hbA:WB U s m C A) (hbW:WB U s m D W)
    (heZ:WB U s m E (fun p=>Z p - A p))
    (heW:WB U s m F (fun p=>W p - B p)):
    WB U s m ((n:ℝ) * 2 ^ m * (E * D + C * F))
      (fun p=>zca (Z p) (W p) - zca (A p) (B p)):=by
  have h1:=Zjj hU hs hE hD (hZ.sub hA) hW heZ hbW
  have h2:=Zjj hU hs hC hF hA (hW.sub hB) hbA heW
  have hh:=h1.add hU hs.le (zrE (hZ.sub hA) hW)
    (zrE hA (hW.sub hB)) h2
  have he:(n:ℝ) * (2 ^ m * E * D) + (n:ℝ) * (2 ^ m * C * F)=
      (n:ℝ) * 2 ^ m * (E * D + C * F):=by ring
  rw [he] at hh
  exact hh.congr (fun p _=>ZYe (A p) (B p) (Z p) (W p))
end SR.zav
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.SM
open SR.WE
public structure zgA {n:ℕ} (G:Field n) (U:Set Base) (V:Field n):Prop where
  smooth:ContDiffOn ℝ ∞ V U
  perpX: ∀ p∈ U,zaa dx G p ⬝ᵥ V p=0
  perpY: ∀ p∈ U,zaa dy G p ⬝ᵥ V p=0
  perpSecond: ∀ p∈ U,zbQ G p ⬝ᵥ V p=0
lemma zgA.sub {n:ℕ} {G V W:Field n} {U:Set Base}
    (hV:zgA G U V) (hW:zgA G U W):
    zgA G U (fun p=>V p - W p):=by
  refine ⟨hV.smooth.sub hW.smooth,?_,?_,?_⟩
  · intro p hp; simp [dotProduct_sub,hV.perpX p hp,hW.perpX p hp]
  · intro p hp; simp [dotProduct_sub,hV.perpY p hp,hW.perpY p hp]
  · intro p hp; simp [dotProduct_sub,hV.perpSecond p hp,hW.perpSecond p hp]
public def zfm {n:ℕ} (τ:ℝ) (V:Field n) (v:Base):Field n:=
  fun p=>(Complex.I / (τ:ℂ) * (v.1:ℂ)) • V p
lemma zjO {n:ℕ} (τ:ℝ) {V:Field n} {U:Set Base}
    (hV:ContDiffOn ℝ ∞ V U) (v:Base):
    ContDiffOn ℝ ∞ (zfm τ V v) U:=by
  unfold zfm
  simpa only [Pi.smul_def'] using
    (contDiffOn_const (c:=Complex.I / (τ:ℂ) * (v.1:ℂ))).smul hV
lemma zvv {n:ℕ} {τ:ℝ} (hτ:0 < τ) {V:Field n}
    {U:Set Base} (hU:UniqueDiffOn ℝ U) {s C:ℝ} {m:ℕ} (hs:0 < s)
    (hC:0≤ C) (hV:ContDiffOn ℝ ∞ V U) (hb:WB U s m C V)
    (v:Base) (hv:‖v‖ ≤ 1):WB U s m (C / τ) (zfm τ V v):=by
  have hh:=hb.zv1 hU hs hC hV (Complex.I / (τ:ℂ) * (v.1:ℂ))
  apply hh.mono_const
  have hn:‖Complex.I / (τ:ℂ) * (v.1:ℂ)‖ ≤ 1 / τ:=by
    rw [norm_mul,norm_div]
    simp only [Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hτ]
    exact mul_le_of_le_one_right (div_nonneg zero_le_one hτ.le)
      (by simpa only [Real.norm_eq_abs] using (norm_fst_le v).trans hv)
  simpa only [one_div,div_eq_mul_inv,mul_comm,mul_one] using mul_le_mul_of_nonneg_right hn hC
lemma ZXA {n:ℕ} {τ:ℝ} (hτ:0 < τ) {G V:Field n}
    (hG:ContDiff ℝ ∞ G) {U:Set Base} (h:zbD G U)
    {s K C:ℝ} (hs:0 < s) (hτs:τ≤ s) (hs1:s≤ 1) (hK:0≤ K) (hC:0≤ C)
    (hV:zgA G U V) (q m:ℕ)
    (hc:zbX G U s (m + q + 2) K)
    (hbV:WB U s (m + q + 2) C V) (v:Base) (hv:‖v‖ ≤ 1):
    WB U s m ((1 + zkH n m K q) * (C / τ))
      (zcv τ (zbR τ G V (fun _=>0) q) v):=by
  have he:=zQs hτ hG h hs hτs hs1 hK hC
    hV.smooth hV.perpX hV.perpY hV.perpSecond q m hc hbV v hv
  have hl:=zvv hτ h.isOpen.uniqueDiffOn hs hC hV.smooth
    (hbV.zaH (show m≤ m + q + 2 by omega)) v hv
  have hE:=(zLy n m q hK).le
  have hZ:=zgZ τ h hV.smooth (f:=fun _=>0) contDiffOn_const q
  have hsZ:=ziG h.isOpen hZ τ v
  have hsL:=zjO τ hV.smooth v
  have ha:=he.add h.isOpen.uniqueDiffOn hs.le (hsZ.sub hsL) hsL hl
  have ha':=ha.congr (fun p _=>(sub_add_cancel _ _).symm)
  apply ha'.mono_const
  have hdiv:C / s≤ C / τ:=div_le_div_of_nonneg_left hC hτ hτs
  nlinarith [mul_le_mul_of_nonneg_left hdiv hE]
public def zhQ {n:ℕ} (τ:ℝ) (G V W:Field n) (q:ℕ) (v w:Base):Base→ ℝ:=
  fun p=>SR.zav.zca
      (zcv τ (zbR τ G V (fun _=>0) q) v p)
      (zcv τ (zbR τ G W (fun _=>0) q) w p) -
    SR.zav.zca (zfm τ V v p) (zfm τ W w p)
public def zhO (n m:ℕ) (K:ℝ) (q:ℕ):ℝ:=
  (n:ℝ) * 2 ^ m * zkH n m K q * (2 + zkH n m K q)
lemma zEZ (n m q:ℕ) {K:ℝ} (hK:0≤ K):
    0≤ zhO n m K q:=by
  have hE:=(zLy n m q hK).le
  unfold zhO
  positivity
lemma zQw {n:ℕ} {τ:ℝ} (hτ:0 < τ) {G V W:Field n}
    (hG:ContDiff ℝ ∞ G) {U:Set Base} (h:zbD G U)
    {s K C D:ℝ} (hs:0 < s) (hτs:τ≤ s) (hs1:s≤ 1)
    (hK:0≤ K) (hC:0≤ C) (hD:0≤ D)
    (hV:zgA G U V) (hW:zgA G U W) (q m:ℕ)
    (hc:zbX G U s (m + q + 2) K)
    (hbV:WB U s (m + q + 2) C V)
    (hbW:WB U s (m + q + 2) D W)
    (v w:Base) (hv:‖v‖ ≤ 1) (hw:‖w‖ ≤ 1):
    WB U s m (zhO n m K q * (C * D / (s * τ)))
      (zhQ τ G V W q v w):=by
  have hE:=(zLy n m q hK).le
  have hZV:=zgZ τ h hV.smooth (f:=fun _=>0) contDiffOn_const q
  have hZW:=zgZ τ h hW.smooth (f:=fun _=>0) contDiffOn_const q
  have hA:=zjO τ hV.smooth v
  have hB:=zjO τ hW.smooth w
  have hZ:=ziG h.isOpen hZV τ v
  have hY:=ziG h.isOpen hZW τ w
  have hbA:=zvv hτ h.isOpen.uniqueDiffOn hs hC hV.smooth
    (hbV.zaH (show m≤ m + q + 2 by omega)) v hv
  have hbY:=ZXA hτ hG h hs hτs hs1 hK hD hW q m hc hbW w hw
  have heZ:=zQs hτ hG h hs hτs hs1 hK hC
    hV.smooth hV.perpX hV.perpY hV.perpSecond q m hc hbV v hv
  have heY:=zQs hτ hG h hs hτs hs1 hK hD
    hW.smooth hW.perpX hW.perpY hW.perpSecond q m hc hbW w hw
  have hnC:0≤ C / τ:=div_nonneg hC hτ.le
  have hnD:0≤ (1 + zkH n m K q) * (D / τ):=by positivity
  have hnE:0≤ zkH n m K q * (C / s):=by positivity
  have hnF:0≤ zkH n m K q * (D / s):=by positivity
  have hh:=SR.zav.zQz h.isOpen.uniqueDiffOn hs
    hnC hnD hnE hnF hA hB hZ hY hbA hbY heZ heY
  have heq:(n:ℝ) * 2 ^ m *
      (zkH n m K q * (C / s) *
        ((1 + zkH n m K q) * (D / τ)) +
        C / τ * (zkH n m K q * (D / s)))=
      zhO n m K q * (C * D / (s * τ)):=by
    unfold zhO
    ring
  rw [heq] at hh
  exact hh
end SR.SM
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.NF
public abbrev Vec:=Fin 4→ ℝ
public def minor3 (X Y B:Vec) (i j k:Fin 4):ℝ:=
  X i * (Y j * B k - Y k * B j) - X j * (Y i * B k - Y k * B i) +
    X k * (Y i * B j - Y j * B i)
public def zf9 (X Y B:Vec):Vec:=
  ![-minor3 X Y B 1 2 3,minor3 X Y B 0 2 3,
    -minor3 X Y B 0 1 3,minor3 X Y B 0 1 2]
public def gramDet (X Y:Vec):ℝ:=(X ⬝ᵥ X) * (Y ⬝ᵥ Y) - (X ⬝ᵥ Y) ^ 2
public def zkh (X Y B:Vec):Vec:=
  (Real.sqrt (zf9 X Y B ⬝ᵥ zf9 X Y B))⁻¹ • zf9 X Y B
lemma ZuN (X Y B:Vec):X ⬝ᵥ zf9 X Y B=0:=by
  simp [dotProduct,Fin.sum_univ_succ,zf9,minor3]
  ring
lemma ZuO (X Y B:Vec):Y ⬝ᵥ zf9 X Y B=0:=by
  simp [dotProduct,Fin.sum_univ_succ,zf9,minor3]
  ring
lemma ZuP (X Y B:Vec):B ⬝ᵥ zf9 X Y B=0:=by
  simp [dotProduct,Fin.sum_univ_succ,zf9,minor3]
  ring
lemma perp_sq (X Y B:Vec):
    zf9 X Y B ⬝ᵥ zf9 X Y B=
      gramDet X Y * (B ⬝ᵥ B) - (X ⬝ᵥ X) * (Y ⬝ᵥ B) ^ 2 -
        (Y ⬝ᵥ Y) * (X ⬝ᵥ B) ^ 2 + 2 * (X ⬝ᵥ Y) * (X ⬝ᵥ B) * (Y ⬝ᵥ B):=by
  simp [dotProduct,Fin.sum_univ_succ,zf9,minor3,gramDet]
  ring
lemma ZAj (X Y:Vec):gramDet X Y=
    (X 0 * Y 1 - X 1 * Y 0) ^ 2 + (X 0 * Y 2 - X 2 * Y 0) ^ 2 +
    (X 0 * Y 3 - X 3 * Y 0) ^ 2 + (X 1 * Y 2 - X 2 * Y 1) ^ 2 +
    (X 1 * Y 3 - X 3 * Y 1) ^ 2 + (X 2 * Y 3 - X 3 * Y 2) ^ 2:=by
  simp [gramDet,dotProduct,Fin.sum_univ_succ]
  ring
lemma ZAg (X Y:Vec):0≤ gramDet X Y:=by
  rw [ZAj]
  positivity
lemma zLz {X Y:Vec} (h:gramDet X Y≠ 0):0 < gramDet X Y:=
  (ZAg X Y).lt_of_ne' h
lemma zM5 {X Y B:Vec} (hD:gramDet X Y≠ 0) (hB:B≠ 0)
    (hX:X ⬝ᵥ B=0) (hY:Y ⬝ᵥ B=0):
    0 < zf9 X Y B ⬝ᵥ zf9 X Y B:=by
  rw [perp_sq,hX,hY]
  simp only [zero_pow (by decide:2≠ 0),mul_zero,sub_zero,add_zero]
  have hb:0 < B ⬝ᵥ B:=by
    have hbb:0≤ B ⬝ᵥ B:=Finset.sum_nonneg (fun i _=>mul_self_nonneg (B i))
    exact hbb.lt_of_ne' ((dotProduct_self_eq_zero).not.mpr hB)
  exact mul_pos (zLz hD) hb
lemma zBX (X Y B:Vec):
    X ⬝ᵥ zkh X Y B=0∧Y ⬝ᵥ zkh X Y B=0∧B ⬝ᵥ zkh X Y B=0:=by
  simp only [zkh,dotProduct_smul,smul_eq_mul,ZuN,ZuO,
    ZuP,mul_zero,and_self]
lemma zBY {X Y B:Vec} (hD:gramDet X Y≠ 0) (hB:B≠ 0)
    (hX:X ⬝ᵥ B=0) (hY:Y ⬝ᵥ B=0):zkh X Y B ⬝ᵥ zkh X Y B=1:=by
  have hp:=zM5 hD hB hX hY
  have hs:Real.sqrt (zf9 X Y B ⬝ᵥ zf9 X Y B)≠ 0:=ne_of_gt (Real.sqrt_pos.2 hp)
  have he:=Real.sq_sqrt hp.le
  simp only [zkh,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  field_simp
  nlinarith [he]
section Smoothness
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X Y B:E→ Vec} {p:E}
lemma zDa (hX:ContDiffAt ℝ ∞ X p) (hY:ContDiffAt ℝ ∞ Y p)
    (hB:ContDiffAt ℝ ∞ B p) (i j k:Fin 4):
    ContDiffAt ℝ ∞ (fun q=>minor3 (X q) (Y q) (B q) i j k) p:=by
  have hx:=contDiffAt_pi.mp hX
  have hy:=contDiffAt_pi.mp hY
  have hb:=contDiffAt_pi.mp hB
  exact ((hx i).mul (((hy j).mul (hb k)).sub ((hy k).mul (hb j)))).sub
    ((hx j).mul (((hy i).mul (hb k)).sub ((hy k).mul (hb i)))) |>.add
    ((hx k).mul (((hy i).mul (hb j)).sub ((hy j).mul (hb i))))
lemma ZqM (hX:ContDiffAt ℝ ∞ X p) (hY:ContDiffAt ℝ ∞ Y p)
    (hB:ContDiffAt ℝ ∞ B p):ContDiffAt ℝ ∞ (fun q=>zf9 (X q) (Y q) (B q)) p:=by
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact (zDa hX hY hB 1 2 3).neg
  · exact zDa hX hY hB 0 2 3
  · exact (zDa hX hY hB 0 1 3).neg
  · exact zDa hX hY hB 0 1 2
lemma zy0 (hX:ContDiffAt ℝ ∞ X p) (hY:ContDiffAt ℝ ∞ Y p)
    (hB:ContDiffAt ℝ ∞ B p) (hD:gramDet (X p) (Y p)≠ 0) (hb:B p≠ 0)
    (hXB:X p ⬝ᵥ B p=0) (hYB:Y p ⬝ᵥ B p=0):
    ContDiffAt ℝ ∞ (fun q=>zkh (X q) (Y q) (B q)) p:=by
  have hv:=ZqM hX hY hB
  have hs:ContDiffAt ℝ ∞ (fun q=>zf9 (X q) (Y q) (B q) ⬝ᵥ
      zf9 (X q) (Y q) (B q)) p:=
    ContDiffAt.sum (fun i _=>(contDiffAt_pi.mp hv i).mul (contDiffAt_pi.mp hv i))
  have hp:=zM5 hD hb hXB hYB
  exact ((hs.sqrt (ne_of_gt hp)).inv (ne_of_gt (Real.sqrt_pos.2 hp))).smul hv
end Smoothness
end SR.NF
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.zbj
open Set
public abbrev Index:=ℤ × ℤ
public abbrev Base:=ℝ × ℝ
public def cell (h R:ℝ) (a:Index):Set Base:=
  {x | |x.1 - h * a.1| < R * h∧ |x.2 - h * a.2| < R * h}
public def color (q:ℕ) (a:Index):(ZMod q) × (ZMod q):=
  ((a.1:ZMod q),(a.2:ZMod q))
lemma Ze5 (q:ℕ) {a b:ℤ}
    (he:(a:ZMod q)=(b:ZMod q)):(q:ℤ) ∣ a - b:=by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  simp [he]
lemma zVU {q:ℕ} (hq:0 < q) {a b:ℤ}
    (he:(q:ℤ) ∣ a - b) (hne:a≠ b):(q:ℝ)≤ |(a:ℝ) - b| :=by
  obtain ⟨k,hk⟩:=he
  have hk0:k≠ 0:=by intro hz; simp [hz] at hk; omega
  have hn:(1:ℝ)≤ |(k:ℝ)| :=by
    exact_mod_cast (Int.one_le_abs hk0)
  have heq:(a:ℝ) - b=q * (k:ℝ):=by exact_mod_cast hk
  rw [heq,abs_mul,abs_of_pos (by exact_mod_cast hq:(0:ℝ) < q)]
  nlinarith [show (0:ℝ) < q by exact_mod_cast hq]
lemma ZPP {q:ℕ} (hq:0 < q) {h R:ℝ} (hh:0 < h)
    (hR:2 * R≤ q) {a b:Index} (hne:a≠ b)
    (he:color q a=color q b):Disjoint (cell h R a) (cell h R b):=by
  rw [Set.disjoint_left]
  intro x hxa hxb
  have hc1:(a.1:ZMod q)=(b.1:ZMod q):=congrArg Prod.fst he
  have hc2:(a.2:ZMod q)=(b.2:ZMod q):=congrArg Prod.snd he
  have hd (i j:ℤ) (hi: |x.1 - h * i| < R * h)
      (hj: |x.1 - h * j| < R * h): |(i:ℝ) - j| < 2 * R:=by
    have ht:=abs_sub_le (x.1 - h * i) 0 (x.1 - h * j)
    have heq:(x.1 - h * i) - (x.1 - h * j)= -(h * ((i:ℝ) - j)):=by ring
    rw [heq,abs_neg,abs_mul,abs_of_pos hh] at ht
    simp only [sub_zero,zero_sub,abs_neg] at ht
    nlinarith
  have hdx:=hd a.1 b.1 hxa.1 hxb.1
  have hdy: |(a.2:ℝ) - b.2| < 2 * R:=by
    have ht:=abs_sub_le (x.2 - h * a.2) 0 (x.2 - h * b.2)
    have heq:(x.2 - h * a.2) - (x.2 - h * b.2)= -(h * ((a.2:ℝ) - b.2)):=by ring
    rw [heq,abs_neg,abs_mul,abs_of_pos hh] at ht
    simp only [sub_zero,zero_sub,abs_neg] at ht
    nlinarith [hxa.2,hxb.2]
  by_cases ha:a.1=b.1
  · have hb:a.2≠ b.2:=fun hb=>hne (Prod.ext ha hb)
    have hy:=zVU hq (Ze5 q hc2) hb
    linarith
  · have hx:=zVU hq (Ze5 q hc1) ha
    linarith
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
end SR.zbj
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.zbj
open Set
public def zlm:ContDiffBump (0:Base):=⟨1,2,by norm_num,by norm_num⟩
public def center (a:Index):Base:=((a.1:ℝ),(a.2:ℝ))
public def cutoff (h:ℝ) (a:Index) (x:Base):ℝ:=
  zlm (h⁻¹ • x - center a)
lemma zoR (h:ℝ) (a:Index):ContDiff ℝ ∞ (cutoff h a):=by
  have hs:ContDiff ℝ ∞ (fun x:Base=>h⁻¹ • x):=contDiff_const_smul _
  exact zlm.contDiff.comp (hs.sub contDiff_const)
lemma XgV (h:ℝ) (a:Index) (x:Base):0≤ cutoff h a x:=
  zlm.nonneg
lemma XgU (h:ℝ) (a:Index) (x:Base):cutoff h a x≤ 1:=
  zlm.le_one
lemma zGB {h R x:ℝ} {a:ℤ} (hh:0 < h):
    |h⁻¹ * x - a| < R↔ |x - h * a| < R * h:=by
  have he:h⁻¹ * x - a=(x-h*a)/h:=by field_simp
  rw [he,abs_div,abs_of_pos hh,div_lt_iff₀ hh]
lemma ZtZ {h:ℝ} (hh:0 < h) (a:Index):
    Function.support (cutoff h a)=cell h 2 a:=by
  ext x
  change zlm (h⁻¹ • x - center a)≠ 0↔_
  rw [← Function.mem_support,zlm.support_eq]
  simp only [Metric.mem_ball,dist_zero_right,zlm,Prod.norm_def]
  change (max |h⁻¹*x.1-a.1| |h⁻¹*x.2-a.2| < 2)↔_
  rw [max_lt_iff]
  exact and_congr (zGB hh) (zGB hh)
lemma zKl {h:ℝ} (hh:0 < h) (a:Index) {x:Base}
    (hx:x∈ cell h 1 a):cutoff h a x=1:=by
  apply zlm.one_of_mem_closedBall
  simp only [Metric.mem_closedBall,dist_zero_right,zlm]
  change ‖h⁻¹ • x - center a‖ ≤ 1
  rw [Prod.norm_def,max_le_iff]
  have hx1:=(zGB hh).mpr hx.1
  have hx2:=(zGB hh).mpr hx.2
  exact ⟨hx1.le,hx2.le⟩
lemma zDP {h:ℝ} (hh:0 < h) (a:Index):
    tsupport (cutoff h a) ⊆ cell h 3 a:=by
  have hclosed:IsClosed {x:Base | |x.1-h*a.1| ≤ 2*h∧ |x.2-h*a.2| ≤ 2*h}:=
    (isClosed_le ((continuous_fst.sub continuous_const).abs) continuous_const).inter
      (isClosed_le ((continuous_snd.sub continuous_const).abs) continuous_const)
  have hs:Function.support (cutoff h a) ⊆
      {x:Base | |x.1-h*a.1| ≤ 2*h∧ |x.2-h*a.2| ≤ 2*h}:=by
    rw [ZtZ hh]
    exact fun _ hx=>⟨hx.1.le,hx.2.le⟩
  have ht:=closure_minimal hs hclosed
  intro x hx
  have hp:=ht hx
  exact ⟨lt_of_le_of_lt hp.1 (by linarith),lt_of_le_of_lt hp.2 (by linarith)⟩
lemma ZtV: ∃ C:ℕ→ ℝ,(∀ j,0≤ C j)∧
    ∀ (h:ℝ),0 < h→ ∀ (a:Index) (j:ℕ) (x:Base),
      ‖iteratedFDeriv ℝ j (cutoff h a) x‖ ≤ C j / h^j:=by
  have hbound (j:ℕ): ∃ C:ℝ,0≤ C∧
      ∀ x:Base,‖iteratedFDeriv ℝ j (zlm:Base→ ℝ) x‖ ≤ C:=by
    have hc:=(zlm.contDiff (n:= ⊤)).continuous_iteratedFDeriv (m:=j) (by exact_mod_cast (le_top:(j:ℕ∞)≤ ⊤))
    obtain ⟨x₀,hx₀⟩:=hc.norm.exists_forall_ge_of_hasCompactSupport
      ((zlm.hasCompactSupport.iteratedFDeriv j).norm)
    exact ⟨_,norm_nonneg _,hx₀⟩
  choose C hC hbound using hbound
  refine ⟨C,hC,fun h hh a j x=> ?_⟩
  let L:Base→L[ℝ] Base:=h⁻¹ • ContinuousLinearMap.id ℝ Base
  let f:Base→ ℝ:=fun x=>zlm (x-center a)
  have hf:ContDiff ℝ ∞ f:=zlm.contDiff.comp (contDiff_id.sub contDiff_const)
  have he:cutoff h a=f ∘ L:=rfl
  rw [he,L.iteratedFDeriv_comp_right hf x (by exact_mod_cast (le_top:(j:ℕ∞)≤ ⊤))]
  have hd:‖iteratedFDeriv ℝ j f (L x)‖ ≤ C j:=by
    simpa [f,iteratedFDeriv_comp_sub] using hbound j (L x-center a)
  have hL:‖L‖ =h⁻¹:=by simp [L,norm_smul,Real.norm_eq_abs,abs_of_pos hh]
  calc
    _≤ ‖iteratedFDeriv ℝ j f (L x)‖ * ∏ _:Fin j,‖L‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _≤ C j * h⁻¹ ^ j:=by simp only [hL,Finset.prod_const,Finset.card_univ,Fintype.card_fin]; gcongr
    _=C j / h^j:=by rw [inv_pow,div_eq_mul_inv]
lemma zVt {h:ℝ} (hh:0 < h) {a b:Index} (hne:a≠ b)
    (he:color 6 a=color 6 b):
    Disjoint (tsupport (cutoff h a)) (tsupport (cutoff h b)):=
  (ZPP (by norm_num:0 < 6) hh (by norm_num:(2:ℝ)*3≤ 6) hne he).mono
    (zDP hh a) (zDP hh b)
end SR.zbj
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.zbj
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
end SR.zbj
namespace SR.zbj
open Set
open scoped Classical
public abbrev Label:=(ZMod 6 × ZMod 6) × Fin 3
public def zkS (a:Index × Fin 3):Fin (Fintype.card Label):=
  Fintype.equivFin Label (color 6 a.1,a.2)
lemma XvZ:Fintype.card Label=108:=by norm_num [Label]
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
lemma ZjC {h:ℝ} (hh:0 < h) (s:Finset Index) (x:Base):
    (s.filter (fun a=>x∈ tsupport (cutoff h a))).card≤ 36:=by
  classical
  let t:=s.filter (fun a=>x∈ tsupport (cutoff h a))
  have hinj:Set.InjOn (color 6) (t:Set Index):=by
    intro a ha b hb he
    by_contra hne
    exact (Set.disjoint_left.mp (zVt hh hne he))
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have heq:=Finset.card_image_of_injOn hinj
  have hb:=Finset.card_le_univ (t.image (color 6))
  rw [heq] at hb
  simpa using hb
end SR.zbj
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.WE
open Set
variable {E F G:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
lemma WB.zgY {U:Set E} {V:Set F}
    (hU:UniqueDiffOn ℝ U) (hV:UniqueDiffOn ℝ V) {s C D:ℝ} {m:ℕ}
    {f:E→ F} {g:F→ G} (hs:0 < s) (hs1:s≤ 1) (hC:1≤ C) (hD:0≤ D)
    (hf:ContDiffOn ℝ ∞ f U) (hg:ContDiffOn ℝ ∞ g V) (hUV:MapsTo f U V)
    (hcoord: ∀ j,1≤ j→ j≤ m→ ∀ x∈ U,‖iteratedFDerivWithin ℝ j f U x‖ ≤ C)
    (hb:WB V s m D g):
    WB U s m ((m.factorial:ℝ) * D * C ^ m) (g ∘ f):=by
  intro j hj x hx
  have hi (i:ℕ) (hi1:1≤ i) (hij:i≤ j):
      ‖iteratedFDerivWithin ℝ i f U x‖ ≤ C ^ i:=by
    refine (hcoord i hi1 (hij.trans hj) x hx).trans ?_
    simpa only [pow_one] using pow_le_pow_right₀ hC hi1
  have ho (i:ℕ) (hij:i≤ j):
      ‖iteratedFDerivWithin ℝ i g V (f x)‖ ≤ D / s ^ j:=by
    refine (hb.zgn hs (hij.trans hj) (hUV hx)).trans ?_
    exact div_le_div_of_nonneg_left hD (pow_pos hs _) (pow_le_pow_of_le_one hs.le hs1 hij)
  have hn:(j:ℕ∞ω)≤ ∞ :=by exact_mod_cast (le_top:(j:ℕ∞)≤ ⊤)
  have hh:=norm_iteratedFDerivWithin_comp_le hg hf hn hV hU hUV hx ho hi
  calc
    _≤ s ^ j * ((j.factorial:ℝ) * (D / s ^ j) * C ^ j):=
      mul_le_mul_of_nonneg_left hh (pow_nonneg hs.le _)
    _=(j.factorial:ℝ) * D * C ^ j:=by field_simp
    _≤ (m.factorial:ℝ) * D * C ^ m:=by gcongr
end SR.WE
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.zbx
open SR.WE
open Set
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
public def zaW (U:Set E) (reference:E→ F) (r:ℝ) (f:E→ F):Prop:=
  ∀ x∈ U,‖f x - reference x‖ < r
public def trial (H:E→ F) (T:ℝ→ (E→ F)→ E→ F) (η:ℝ):ℕ→ E→ F
  | 0=>H
  | j + 1=>H - T η (trial H T η j)
public structure zdd (U:Set E) (s:ℝ) (reference:E→ F) (r:ℝ) (L:ℕ)
    (T:ℝ→ (E→ F)→ E→ F) (B K:ℕ→ ℝ→ ℝ):Prop where
  B_pos: ∀ m C,1≤ C→ 1≤ B m C
  K_pos: ∀ m C,1≤ C→ 1≤ K m C
  smooth: ∀ η,0 < η→ η≤ 1→ ∀ f,ContDiffOn ℝ ∞ f U→
    zaW U reference r f→ ContDiffOn ℝ ∞ (T η f) U
  value: ∀ η,0 < η→ η≤ 1→ ∀ m C f,1≤ C→
    ContDiffOn ℝ ∞ f U→ zaW U reference r f→
    WB U s (m + L) C f→ WB U s m (η * B m C) (T η f)
  difference: ∀ η,0 < η→ η≤ 1→ ∀ m C D f g,1≤ C→ 0≤ D→
    ContDiffOn ℝ ∞ f U→ ContDiffOn ℝ ∞ g U→
    zaW U reference r f→ zaW U reference r g→
    WB U s (m + L) C f→ WB U s (m + L) C g→
    WB U s (m + L) D (f - g)→
    WB U s m (K m C * η * D) (T η f - T η g)
public def zdy (L:ℕ) (C:ℕ→ ℝ) (B:ℕ→ ℝ→ ℝ):ℕ→ ℕ→ ℝ
  | 0,m=>C m
  | j + 1,m=>C m + B m (zdy L C B j (m + L))
public def zdR (L:ℕ) (C:ℕ→ ℝ) (B K:ℕ→ ℝ→ ℝ):ℕ→ ℕ→ ℝ
  | 0,m=>B m (C (m + L))
  | j + 1,m=>K m (max (zdy L C B (j + 1) (m + L))
      (zdy L C B j (m + L))) * zdR L C B K j (m + L)
lemma znk {L:ℕ} {C:ℕ→ ℝ} {B:ℕ→ ℝ→ ℝ}
    (hC: ∀ m,1≤ C m) (hB: ∀ m t,1≤ t→ 1≤ B m t) (j m:ℕ):
    1≤ zdy L C B j m:=by
  induction j generalizing m with
  | zero=>exact hC m
  | succ j ih=>
    dsimp only [zdy]
    have h:=hB m _ (ih (m + L))
    linarith [hC m]
lemma zzr {L:ℕ} {C:ℕ→ ℝ} {B K:ℕ→ ℝ→ ℝ}
    (hC: ∀ m,1≤ C m) (hB: ∀ m t,1≤ t→ 1≤ B m t)
    (hK: ∀ m t,1≤ t→ 1≤ K m t) (j m:ℕ):
    0≤ zdR L C B K j m:=by
  induction j generalizing m with
  | zero=>exact le_trans zero_le_one (hB m _ (hC _))
  | succ j ih=>
    apply mul_nonneg _ (ih _)
    exact le_trans zero_le_one (hK m _
      ((znk hC hB (j + 1) (m + L)).trans (le_max_left _ _)))
lemma zXj (f:ℕ→ ℝ) (n:ℕ): ∃ D:ℝ,1≤ D∧ ∀ j≤ n,f j≤ D:=by
  induction n with
  | zero=>
    refine ⟨max 1 (f 0),le_max_left _ _,?_⟩
    intro j hj
    have:j=0:=by omega
    subst j
    exact le_max_right _ _
  | succ n ih=>
    obtain ⟨D,hD,hb⟩:=ih
    refine ⟨max D (f (n + 1)),hD.trans (le_max_left _ _),?_⟩
    intro j hj
    by_cases hjn:j≤ n
    · exact (hb j hjn).trans (le_max_left _ _)
    · have:j=n + 1:=by omega
      subst j
      exact le_max_right _ _
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma zP3 (H:E→ F) (T:ℝ→ (E→ F)→ E→ F) (η:ℝ) (j:ℕ):
    trial H T η (j + 2) - trial H T η (j + 1)=
      -(T η (trial H T η (j + 1)) - T η (trial H T η j)):=by
  funext p
  simp only [trial,Pi.sub_apply,Pi.neg_apply]
  abel
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma zP4 (H:E→ F) (T:ℝ→ (E→ F)→ E→ F) (η:ℝ) (j:ℕ):
    trial H T η j + T η (trial H T η j) - H=
      -(trial H T η (j + 1) - trial H T η j):=by
  funext p
  simp only [trial,Pi.sub_apply,Pi.add_apply,Pi.neg_apply]
  abel
lemma ZyC {U:Set E} (hU:UniqueDiffOn ℝ U) {s:ℝ} (hs:0≤ s)
    {reference H:E→ F} {r0 r1:ℝ} (hgap:r0 < r1) {L:ℕ}
    {T:ℝ→ (E→ F)→ E→ F} {B K:ℕ→ ℝ→ ℝ}
    (hT:zdd U s reference r1 L T B K)
    {C:ℕ→ ℝ} (hC: ∀ m,1≤ C m) (hH:ContDiffOn ℝ ∞ H U)
    (hH0: ∀ p∈ U,‖H p - reference p‖ ≤ r0)
    (hbH: ∀ m,WB U s m (C m) H) (n:ℕ):
    ∃ η0:ℝ,0 < η0∧η0≤ 1∧ ∀ η,0 < η→ η≤ η0→
      ∀ j≤ n,ContDiffOn ℝ ∞ (trial H T η j) U∧
        zaW U reference r1 (trial H T η j)∧
        (∀ m,WB U s m (zdy L C B j m) (trial H T η j))∧
        (∀ m,WB U s m (zdR L C B K j m * η ^ (j + 1))
          (trial H T η j + T η (trial H T η j) - H)):=by
  obtain ⟨D,hD,hbD⟩:=zXj (fun j=>B 0 (zdy L C B j L)) n
  let η0:=min 1 ((r1 - r0) / (2 * D))
  have hη0:0 < η0:=lt_min (by norm_num) (div_pos (sub_pos.mpr hgap) (by linarith))
  refine ⟨η0,hη0,min_le_left _ _,?_⟩
  intro η hη hsmall
  have hη1:η≤ 1:=hsmall.trans (min_le_left _ _)
  have hηD:r0 + η * D < r1:=by
    have hh:η≤ (r1 - r0) / (2 * D):=hsmall.trans (min_le_right _ _)
    have hh':=(le_div_iff₀ (by linarith:0 < 2 * D)).mp hh
    nlinarith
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
end SR.zbx
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.SM
lemma Zqp (f g:Tensor) (i:Fin 3):
    component (fun p=>f p - g p) i=fun p=>component f i p - component g i p:=rfl
lemma ZN3 {n:ℕ} (G V W:Field n) (a b c d:Scalar):
    zgx G (fun p=>V p - W p) (fun p=>a p - c p) (fun p=>b p - d p)=
      fun p=>zgx G V a b p - zgx G W c d p:=by
  funext p
  simp only [zgx,dotProduct_sub]
  ring
lemma ZN6 {n:ℕ} (G V W:Field n) (a b c d:Scalar):
    zf2 G (fun p=>V p - W p) (fun p=>a p - c p) (fun p=>b p - d p)=
      fun p=>zf2 G V a b p - zf2 G W c d p:=by
  funext p
  simp only [zf2,dotProduct_sub]
  ring
lemma Zqz {n:ℕ} (G:Field n) (a b c d:Scalar) (p v w:Base):
    zfU G (fun q=>a q - c q) (fun q=>b q - d q) v w p=
      zfU G a b v w p - zfU G c d v w p:=by
  unfold zfU
  ring
lemma Zj9 {n:ℕ} {G V W:Field n} {f g:Tensor} {p:Base}
    (hG:ContDiffAt ℝ ∞ G p) (hV:ContDiffAt ℝ ∞ V p) (hW:ContDiffAt ℝ ∞ W p)
    (hf:ContDiffAt ℝ ∞ f p) (hg:ContDiffAt ℝ ∞ g p)
    (hD:gramDet (zaa dx G p) (zaa dy G p)≠ 0)
    (hb:zbQ G p ⬝ᵥ zbQ G p≠ 0):
    zkr G (fun q=>V q - W q) (fun q=>f q - g q) p=
      zkr G V f p - zkr G W g p:=by
  have hyf:=zoJ hG hV (contDiffAt_pi.mp hf 1) (contDiffAt_pi.mp hf 2) hD hb
  have hyg:=zoJ hG hW (contDiffAt_pi.mp hg 1) (contDiffAt_pi.mp hg 2) hD hb
  simp only [zkr,Zqp]
  rw [ZN3,ZN6]
  unfold component
  rw [zFp (hyf.differentiableAt (by simp)) (hyg.differentiableAt (by simp)),Zqz]
  ext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring
lemma zYD {n:ℕ} (τ:ℝ) {G V W:Field n} {f g:Tensor} {p:Base}
    (hG:ContDiffAt ℝ ∞ G p) (hV:ContDiffAt ℝ ∞ V p) (hW:ContDiffAt ℝ ∞ W p)
    (hf:ContDiffAt ℝ ∞ f p) (hg:ContDiffAt ℝ ∞ g p)
    (hD:gramDet (zaa dx G p) (zaa dy G p)≠ 0)
    (hb:zbQ G p ⬝ᵥ zbQ G p≠ 0):
    zeu τ G (fun q=>V q - W q) (fun q=>f q - g q) p=
      zeu τ G V f p - zeu τ G W g p:=by
  rw [zud τ hG (hV.sub hW) (hf.sub hg) hD hb,
    zud τ hG hV hf hD hb,
    zud τ hG hW hg hD hb,
    Zj9 hG hV hW hf hg hD hb]
  ext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring
lemma ZYg {n:ℕ} (τ:ℝ) {G:Field n} {f g:Tensor} {p:Base}
    (hG:ContDiffAt ℝ ∞ G p) (hf:ContDiffAt ℝ ∞ f p) (hg:ContDiffAt ℝ ∞ g p)
    (hD:gramDet (zaa dx G p) (zaa dy G p)≠ 0)
    (hb:zbQ G p ⬝ᵥ zbQ G p≠ 0):
    zlH τ G (fun q=>f q - g q) p=
      zlH τ G f p - zlH τ G g p:=by
  simpa only [zlH,sub_self] using
    zYD τ hG (contDiffAt_const (c:=(0:Ambient n)))
      (contDiffAt_const (c:=(0:Ambient n))) hf hg hD hb
lemma zMs {n:ℕ} (τ:ℝ) {G V W:Field n} {U:Set Base}
    (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (hV:ContDiffOn ℝ ∞ V U) (hW:ContDiffOn ℝ ∞ W U)
    {f g:Tensor} (hf:ContDiffOn ℝ ∞ f U) (hg:ContDiffOn ℝ ∞ g U) (q:ℕ):
    EqOn (zbR τ G (fun p=>V p - W p) (fun p=>f p - g p) q)
      (fun p=>zbR τ G V f q p - zbR τ G W g q p) U:=by
  have atU {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {a:Base→ E} (ha:ContDiffOn ℝ ∞ a U) {p:Base} (hp:p∈ U):
      ContDiffAt ℝ ∞ a p:=(ha p hp).contDiffAt (h.isOpen.mem_nhds hp)
  induction q with
  | zero=>
    intro p hp
    exact zYD τ hG.contDiffAt (atU hV hp) (atU hW hp)
      (atU hf hp) (atU hg hp) (h.determinant p hp) (h.good p hp)
  | succ q ih=>
    have hZ:=zgZ τ h hV hf q
    have hY:=zgZ τ h hW hg q
    have he:EqOn
        (residual τ G (fun p=>f p - g p)
          (zbR τ G (fun p=>V p - W p) (fun p=>f p - g p) q))
        (fun p=>residual τ G f (zbR τ G V f q) p -
          residual τ G g (zbR τ G W g q) p) U:=by
      intro p hp
      have hei:zbR τ G (fun p=>V p - W p) (fun p=>f p - g p) q=ᶠ[nhds p]
          (fun p=>zbR τ G V f q p - zbR τ G W g q p):=
        Filter.Eventually.mono (h.isOpen.mem_nhds hp) (fun z hz=>ih hz)
      unfold residual
      rw [zC8 τ G hei,
        zJo τ G ((atU hZ hp).differentiableAt (by simp))
          ((atU hY hp).differentiableAt (by simp))]
      ext i
      simp only [Pi.sub_apply]
      ring
    intro p hp
    have hee:=Filter.Eventually.mono (h.isOpen.mem_nhds hp) (fun z hz=>he hz)
    change zbR τ G _ _ q p - zeu τ G (fun _=>0) _ p=_
    rw [ih hp,zEA τ G (Filter.EventuallyEq.refl _ _) hee]
    have hs:=ZYg τ hG.contDiffAt
      (ztE τ hG.contDiffAt (atU hZ hp) (atU hf hp))
      (ztE τ hG.contDiffAt (atU hY hp) (atU hg hp))
      (h.determinant p hp) (h.good p hp)
    change zeu τ G (fun _=>0) _ p=_ at hs
    rw [hs]
    simp only [zbR]
    ext i
    simp only [Pi.sub_apply]
    ring
end SR.SM
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.SM
open SR.WE
lemma ZAd {n:ℕ} (τ:ℝ) {Z W:Field n} {p:Base}
    (he:Z=ᶠ[nhds p] W) (v:Base):zcv τ Z v p=zcv τ W v p:=by
  simp only [zcv,zaa,he.fderiv_eq,he.self_of_nhds]
lemma zLx {n:ℕ} (τ:ℝ) {Z W:Field n} {p:Base}
    (hZ:DifferentiableAt ℝ Z p) (hW:DifferentiableAt ℝ W p) (v:Base):
    zcv τ (fun p=>Z p - W p) v p=
      zcv τ Z v p - zcv τ W v p:=by
  rw [zcv,zFp hZ hW]
  ext i
  simp only [zcv,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring
lemma zX2 {n:ℕ} (τ:ℝ) {G V W:Field n} {U:Set Base}
    (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (hV:ContDiffOn ℝ ∞ V U) (hW:ContDiffOn ℝ ∞ W U) (q:ℕ) (v:Base):
    EqOn (zcv τ (zbR τ G (fun p=>V p - W p) (fun _=>0) q) v)
      (fun p=>zcv τ (zbR τ G V (fun _=>0) q) v p -
        zcv τ (zbR τ G W (fun _=>0) q) v p) U:=by
  have he:=zMs τ hG h hV hW (f:=fun _=>0) (g:=fun _=>0)
    contDiffOn_const contDiffOn_const q
  simp only [sub_self] at he
  have hZ:=zgZ τ h hV (f:=fun _=>0) contDiffOn_const q
  have hY:=zgZ τ h hW (f:=fun _=>0) contDiffOn_const q
  intro p hp
  have hee:=Filter.Eventually.mono (h.isOpen.mem_nhds hp) (fun z hz=>he hz)
  rw [ZAd τ hee,
    zLx τ (((hZ p hp).contDiffAt (h.isOpen.mem_nhds hp)).differentiableAt (by simp))
      (((hY p hp).contDiffAt (h.isOpen.mem_nhds hp)).differentiableAt (by simp))]
lemma zEK {n:ℕ} (τ:ℝ) (V W:Field n) (v:Base) (p:Base):
    zfm τ (fun p=>V p - W p) v p=
      zfm τ V v p - zfm τ W v p:=by
  simp only [zfm,smul_sub]
lemma zv6 {n:ℕ} (τ:ℝ) {G V W:Field n} {U:Set Base}
    (h:zbD G U) (hV:ContDiffOn ℝ ∞ V U) (hW:ContDiffOn ℝ ∞ W U)
    (q:ℕ) (v w:Base):ContDiffOn ℝ ∞ (zhQ τ G V W q v w) U:=by
  have hZ:=ziG h.isOpen
    (zgZ τ h hV (f:=fun _=>0) contDiffOn_const q) τ v
  have hY:=ziG h.isOpen
    (zgZ τ h hW (f:=fun _=>0) contDiffOn_const q) τ w
  exact (SR.zav.zrE hZ hY).sub
    (SR.zav.zrE
      (zjO τ hV v) (zjO τ hW w))
lemma ZFp {n:ℕ} (τ:ℝ) {G V W Z:Field n} {U:Set Base}
    (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (hV:ContDiffOn ℝ ∞ V U) (hW:ContDiffOn ℝ ∞ W U) (q:ℕ) (v w:Base):
    EqOn (zhQ τ G (fun p=>V p - W p) Z q v w)
      (fun p=>zhQ τ G V Z q v w p - zhQ τ G W Z q v w p) U:=by
  intro p hp
  unfold zhQ
  rw [zX2 τ hG h hV hW q v hp,zEK,
    SR.zav.zCf,
    SR.zav.zCf]
  ring
lemma ZFq {n:ℕ} (τ:ℝ) {G V W Z:Field n} {U:Set Base}
    (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (hV:ContDiffOn ℝ ∞ V U) (hW:ContDiffOn ℝ ∞ W U) (q:ℕ) (v w:Base):
    EqOn (zhQ τ G Z (fun p=>V p - W p) q v w)
      (fun p=>zhQ τ G Z V q v w p - zhQ τ G Z W q v w p) U:=by
  intro p hp
  unfold zhQ
  rw [zX2 τ hG h hV hW q w hp,zEK,
    SR.zav.zCg,
    SR.zav.zCg]
  ring
lemma ZFo {n:ℕ} (τ:ℝ) {G V W:Field n} {U:Set Base}
    (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (hV:ContDiffOn ℝ ∞ V U) (hW:ContDiffOn ℝ ∞ W U) (q:ℕ) (v w:Base):
    EqOn (fun p=>zhQ τ G V V q v w p - zhQ τ G W W q v w p)
      (fun p=>zhQ τ G (fun p=>V p - W p) V q v w p +
        zhQ τ G W (fun p=>V p - W p) q v w p) U:=by
  intro p hp
  dsimp only
  rw [ZFp τ hG h hV hW q v w hp,
    ZFq τ hG h hV hW q v w hp]
  ring
lemma ZXK {n:ℕ} {τ:ℝ} (hτ:0 < τ) {G V W:Field n}
    (hG:ContDiff ℝ ∞ G) {U:Set Base} (h:zbD G U)
    {s K C D:ℝ} (hs:0 < s) (hτs:τ≤ s) (hs1:s≤ 1)
    (hK:0≤ K) (hC:0≤ C) (hD:0≤ D)
    (hV:zgA G U V) (hW:zgA G U W) (q m:ℕ)
    (hc:zbX G U s (m + q + 2) K)
    (hbV:WB U s (m + q + 2) C V)
    (hbW:WB U s (m + q + 2) C W)
    (hbDiff:WB U s (m + q + 2) D (fun p=>V p - W p))
    (v w:Base) (hv:‖v‖ ≤ 1) (hw:‖w‖ ≤ 1):
    WB U s m (2 * zhO n m K q * (C * D / (s * τ)))
      (fun p=>zhQ τ G V V q v w p - zhQ τ G W W q v w p):=by
  have h1:=zQw hτ hG h hs hτs hs1 hK hD hC (hV.sub hW) hV q m
    hc hbDiff hbV v w hv hw
  have h2:=zQw hτ hG h hs hτs hs1 hK hC hD hW (hV.sub hW) q m
    hc hbW hbDiff v w hv hw
  have hh:=h1.add h.isOpen.uniqueDiffOn hs.le
    (zv6 τ h (hV.smooth.sub hW.smooth) hV.smooth q v w)
    (zv6 τ h hW.smooth (hV.smooth.sub hW.smooth) q v w) h2
  have he:zhO n m K q * (D * C / (s * τ)) +
      zhO n m K q * (C * D / (s * τ))=
      2 * zhO n m K q * (C * D / (s * τ)):=by ring
  rw [he] at hh
  exact hh.congr (ZFo τ hG h hV.smooth hW.smooth q v w)
end SR.SM
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.RM
open SR.SM
open SR.WE
public abbrev RVec (n:ℕ):=Fin n→ ℝ
public abbrev RField (n:ℕ):=Base→ RVec n
public def zlQ (n:ℕ):RVec n→L[ℝ] Ambient n:=
  ContinuousLinearMap.pi (fun i=>Complex.ofRealCLM.comp (ContinuousLinearMap.proj i))
public def complexify {n:ℕ} (X:RVec n):Ambient n:=zlQ n X
@[simp] lemma zJn {n:ℕ} (X:RVec n) (i:Fin n):complexify X i=(X i:ℂ):=rfl
lemma znG {n:ℕ} (X Y:RVec n):
    complexify X ⬝ᵥ complexify Y=(X ⬝ᵥ Y:ℝ):=by
  simp [dotProduct,← Complex.ofReal_mul,← Complex.ofReal_sum]
lemma zrA (X Y:RVec 4):
    gramDet (complexify X) (complexify Y)=(NF.gramDet X Y:ℝ):=by
  simp [gramDet,NF.gramDet,znG]
public def zaQ (X Y W:RVec 4):RVec 4:=
  W - (((Y ⬝ᵥ Y) * (X ⬝ᵥ W) - (X ⬝ᵥ Y) * (Y ⬝ᵥ W)) /
    NF.gramDet X Y) • X -
    (((X ⬝ᵥ X) * (Y ⬝ᵥ W) - (X ⬝ᵥ Y) * (X ⬝ᵥ W)) /
    NF.gramDet X Y) • Y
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
lemma znJ {n:ℕ} {F:RField n} {p:Base}
    (hF:DifferentiableAt ℝ F p) (v:Base):
    zaa v (fun q=>complexify (F q)) p=complexify (zaa v F p):=by
  exact congrArg (fun A:Base→L[ℝ] Ambient n=>A v)
    (((zlQ n).hasFDerivAt.comp p hF.hasFDerivAt).fderiv)
lemma zfV {n:ℕ} {F:RField n} (hF:ContDiff ℝ ∞ F):
    ContDiff ℝ ∞ (fun p=>complexify (F p)):=(zlQ n).contDiff.comp hF
lemma zbK {n:ℕ} {F:RField n} (hF:ContDiff ℝ ∞ F) (v:Base):
    ContDiff ℝ ∞ (zaa v F):=by
  exact (hF.fderiv_right (by simp)).clm_apply contDiff_const
public def zgw (F:RField 4):RField 4:=fun p=>
  zaQ (zaa dx F p) (zaa dy F p) (zaa dy (zaa dy F) p)
lemma zC7 {F:RField 4} (hF:ContDiff ℝ ∞ F) (p:Base):
    complexify (zgw F p)=zbQ (fun p=>complexify (F p)) p:=by
  have hd (v:Base):zaa v (fun q=>complexify (F q))=
      fun q=>complexify (zaa v F q):=by
    funext q; exact znJ (hF.differentiable (by simp) q) v
  unfold zgw zbQ zdc
  rw [hd dx,hd dy,znJ ((zbK hF dy).differentiable (by simp) p)]
  exact ztB _ _ _
public structure zb6 (F:RField 4) (U:Set Base):Prop where
  isOpen:IsOpen U
  determinant: ∀ p∈ U,NF.gramDet (zaa dx F p) (zaa dy F p)≠ 0
  good: ∀ p∈ U,zgw F p≠ 0
lemma zb6.zet {F:RField 4} {U:Set Base}
    (hF:ContDiff ℝ ∞ F) (h:zb6 F U):
    zbD (fun p=>complexify (F p)) U:=by
  refine ⟨h.isOpen,(zfV hF).contDiffOn,?_,?_⟩
  · intro p hp
    rw [znJ (hF.differentiable (by simp) p),
      znJ (hF.differentiable (by simp) p),zrA]
    exact Complex.ofReal_ne_zero.mpr (h.determinant p hp)
  · intro p hp
    rw [← zC7 hF,znG]
    exact Complex.ofReal_ne_zero.mpr ((dotProduct_self_eq_zero).not.mpr (h.good p hp))
public def zdb (F:RField 4):RField 4:=fun p=>
  NF.zkh (zaa dx F p) (zaa dy F p) (zgw F p)
lemma zLl (F:RField 4) (p:Base):
    zaa dx F p ⬝ᵥ zdb F p=0∧
    zaa dy F p ⬝ᵥ zdb F p=0∧zgw F p ⬝ᵥ zdb F p=0:=
  NF.zBX _ _ _
lemma Zzs {F:RField 4} {U:Set Base} (h:zb6 F U)
    {p:Base} (hp:p∈ U):zdb F p ⬝ᵥ zdb F p=1:=by
  have hn:=zgb (zaa dx F p) (zaa dy F p)
    (zaa dy (zaa dy F) p) (h.determinant p hp)
  exact NF.zBY (h.determinant p hp) (h.good p hp) hn.1 hn.2
lemma zTU {F:RField 4} {U:Set Base}
    (hF:ContDiff ℝ ∞ F) (h:zb6 F U):ContDiffOn ℝ ∞ (zgw F) U:=by
  have hb:=(h.zet hF).zdc dy dy
  apply contDiffOn_pi.mpr
  intro i
  have hi:=Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_pi.mp hb i)
  convert hi using 1
  funext p
  exact congrArg Complex.re (congrFun (zC7 hF p) i)
lemma zDg {F:RField 4} {U:Set Base}
    (hF:ContDiff ℝ ∞ F) (h:zb6 F U):ContDiffOn ℝ ∞ (zdb F) U:=by
  intro p hp
  have hn:=zgb (zaa dx F p) (zaa dy F p)
    (zaa dy (zaa dy F) p) (h.determinant p hp)
  have hb:=((zTU hF h) p hp).contDiffAt (h.isOpen.mem_nhds hp)
  exact (NF.zy0 (zbK hF dx).contDiffAt
    (zbK hF dy).contDiffAt hb (h.determinant p hp) (h.good p hp)
    hn.1 hn.2).contDiffWithinAt
public def zc1 (δ τ:ℝ) (b:Base→ ℝ) (F:RField 4):Field 4:=fun p=>
  ((Real.sqrt 2 * δ * τ * b p:ℝ):ℂ) • complexify (zdb F p)
lemma zmO {F:RField 4} {U:Set Base} (hF:ContDiff ℝ ∞ F)
    (h:zb6 F U) (δ τ:ℝ) {b:Base→ ℝ} (hb:ContDiffOn ℝ ∞ b U):
    zgA (fun p=>complexify (F p)) U (zc1 δ τ b F):=by
  refine ⟨?_,?_,?_,?_⟩
  · have ha:=Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((contDiffOn_const (c:=Real.sqrt 2 * δ * τ)).mul hb)
    have hn:=(zlQ 4).contDiff.comp_contDiffOn (zDg hF h)
    exact ha.smul hn
  · intro p hp
    rw [znJ (hF.differentiable (by simp) p)]
    simp only [zc1,dotProduct_smul,smul_eq_mul,znG,(zLl F p).1,
      Complex.ofReal_zero,mul_zero]
  · intro p hp
    rw [znJ (hF.differentiable (by simp) p)]
    simp only [zc1,dotProduct_smul,smul_eq_mul,znG,(zLl F p).2.1,
      Complex.ofReal_zero,mul_zero]
  · intro p hp
    rw [← zC7 hF]
    simp only [zc1,dotProduct_smul,smul_eq_mul,znG,(zLl F p).2.2,
      Complex.ofReal_zero,mul_zero]
lemma zZo {τ:ℝ} (hτ:τ≠ 0) (δ:ℝ) (b:Base→ ℝ)
    (F:RField 4) (v p:Base):
    zfm τ (zc1 δ τ b F) v p=
      SR.zav.zz7 δ (b p) v.1 (zdb F p):=by
  ext i
  have htc:(τ:ℂ)≠ 0:=Complex.ofReal_ne_zero.mpr hτ
  simp only [zfm,zc1,Pi.smul_apply,smul_eq_mul,zJn,
    SR.zav.zz7,Complex.ofReal_mul]
  field_simp
lemma zXJ {F:RField 4} {U:Set Base} (h:zb6 F U)
    {τ:ℝ} (hτ:τ≠ 0) (δ:ℝ) (b:Base→ ℝ) (v w:Base) {p:Base} (hp:p∈ U):
    SR.zav.zca (zfm τ (zc1 δ τ b F) v p)
      (zfm τ (zc1 δ τ b F) w p)=δ ^ 2 * b p ^ 2 * v.1 * w.1:=by
  rw [zZo hτ,zZo hτ]
  exact SR.zav.ZCV _ _ _ _ _ (Zzs h hp)
lemma ZxK {F:RField 4} {U:Set Base} (h:zb6 F U)
    {τ:ℝ} (hτ:τ≠ 0) (δ:ℝ) (b:Base→ ℝ) (q:ℕ) (v w:Base)
    {p:Base} (hp:p∈ U):
    SR.zav.zca
      (zcv τ (zbR τ (fun p=>complexify (F p)) (zc1 δ τ b F)
        (fun _=>0) q) v p)
      (zcv τ (zbR τ (fun p=>complexify (F p)) (zc1 δ τ b F)
        (fun _=>0) q) w p)=δ ^ 2 * b p ^ 2 * v.1 * w.1 +
      zhQ τ (fun p=>complexify (F p)) (zc1 δ τ b F) (zc1 δ τ b F) q v w p:=by
  unfold zhQ
  rw [zXJ h hτ δ b v w hp]
  ring
end SR.RM
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.RM
open SR.SM
open SR.WE
lemma zMx {n:ℕ} (X:RVec n):‖complexify X‖ =‖X‖ :=by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg X)).mpr
    intro i
    simpa only [zJn,Complex.norm_real] using norm_le_pi_norm X i
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (complexify X))).mpr
    intro i
    simpa only [zJn,Complex.norm_real] using norm_le_pi_norm (complexify X) i
public def zTv (n:ℕ):RVec n→ₗᵢ[ℝ] Ambient n where
  toLinearMap:=(zlQ n).toLinearMap
  norm_map':=zMx
lemma zCb {E X Y:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U:Set E} (hU:UniqueDiffOn ℝ U) {f:E→ X} (hf:ContDiffOn ℝ ∞ f U)
    {s C:ℝ} {m:ℕ} (hb:WB U s m C f) (A:X→ₗᵢ[ℝ] Y):
    WB U s m C (A ∘ f):=by
  intro j hj p hp
  rw [A.norm_iteratedFDerivWithin_comp_left (hf p hp) hU hp
    (by exact_mod_cast (le_top:(j:ℕ∞)≤ ⊤))]
  exact hb j hj p hp
lemma zvu {F:RField 4} {U:Set Base} (hF:ContDiff ℝ ∞ F)
    (h:zb6 F U) {δ τ s C D:ℝ} {m:ℕ} (hδ:0≤ δ) (hτ:0≤ τ)
    (hs:0 < s) (hC:0≤ C) (hD:0≤ D) {b:Base→ ℝ}
    (hb:ContDiffOn ℝ ∞ b U) (hbb:WB U s m C b)
    (hbN:WB U s m D (zdb F)):
    WB U s m ((Real.sqrt 2 * 2 ^ m * C * D) * (δ * τ)) (zc1 δ τ b F):=by
  have hNc:=(zlQ 4).contDiff.comp_contDiffOn (zDg hF h)
  have hbc:=Complex.ofRealCLM.contDiff.comp_contDiffOn hb
  have hbNc:=zCb h.isOpen.uniqueDiffOn (zDg hF h)
    hbN (zTv 4)
  have hbbc:=zCb h.isOpen.uniqueDiffOn hb hbb Complex.ofRealLI
  have ha:WB U s m (2 ^ m * C * D)
      (fun p=>(b p:ℂ) • complexify (zdb F p)):=by
    apply WB.pi h.isOpen.uniqueDiffOn hs (by positivity)
    · intro i; exact hbc.mul (contDiffOn_pi.mp hNc i)
    · intro i
      exact hbbc.mul h.isOpen.uniqueDiffOn hs.le hC hD hbc (contDiffOn_pi.mp hNc i)
        (hbNc.component h.isOpen.uniqueDiffOn hs.le hD hNc i)
  have hh:=ha.zv1 h.isOpen.uniqueDiffOn hs (by positivity) (hbc.smul hNc)
    ((Real.sqrt 2 * δ * τ:ℝ):ℂ)
  have he:‖((Real.sqrt 2 * δ * τ:ℝ):ℂ)‖ * (2 ^ m * C * D)=
      (Real.sqrt 2 * 2 ^ m * C * D) * (δ * τ):=by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    ring
  rw [he] at hh
  apply hh.congr
  intro p hp
  ext i
  change ((Real.sqrt 2 * δ * τ * b p:ℝ):ℂ) * complexify (zdb F p) i=
    ((Real.sqrt 2 * δ * τ:ℝ):ℂ) * ((b p:ℂ) * complexify (zdb F p) i)
  push_cast
  ring
public def zob (δ τ:ℝ) (F:RField 4) (b:Base→ ℝ) (q:ℕ) (v w:Base):Base→ ℝ:=
  fun p=>(δ ^ 2)⁻¹ * zhQ τ (fun p=>complexify (F p))
    (zc1 δ τ b F) (zc1 δ τ b F) q v w p
lemma ZXL {F:RField 4} {U:Set Base} (hF:ContDiff ℝ ∞ F)
    (h:zb6 F U) {δ τ s K C D:ℝ} (hδ:0 < δ) (hτ:0 < τ)
    (hs:0 < s) (hτs:τ≤ s) (hs1:s≤ 1) (hK:0≤ K) (hC:0≤ C) (hD:0≤ D)
    {b:Base→ ℝ} (hb:ContDiffOn ℝ ∞ b U) (q m:ℕ)
    (hc:zbX (fun p=>complexify (F p)) U s (m + q + 2) K)
    (hbb:WB U s (m + q + 2) C b)
    (hbN:WB U s (m + q + 2) D (zdb F))
    (v w:Base) (hv:‖v‖ ≤ 1) (hw:‖w‖ ≤ 1):
    WB U s m (zhO 4 m K q *
      (Real.sqrt 2 * 2 ^ (m + q + 2) * C * D) ^ 2 * (τ / s))
      (zob δ τ F b q v w):=by
  have hbV:=zvu hF h hδ.le hτ.le hs hC hD hb hbb hbN
  have hV:=zmO hF h δ τ hb
  have hh:=zQw hτ (zfV hF) (h.zet hF)
    hs hτs hs1 hK (by positivity) (by positivity) hV hV q m hc hbV hbV v w hv hw
  have hsm:=zv6 τ (h.zet hF) hV.smooth hV.smooth q v w
  have hn:=hh.const_smul h.isOpen.uniqueDiffOn hsm ((δ ^ 2)⁻¹)
  have he: |(δ ^ 2)⁻¹| * (zhO 4 m K q *
      (((Real.sqrt 2 * 2 ^ (m + q + 2) * C * D) * (δ * τ)) *
        ((Real.sqrt 2 * 2 ^ (m + q + 2) * C * D) * (δ * τ)) / (s * τ)))=
      zhO 4 m K q * (Real.sqrt 2 * 2 ^ (m + q + 2) * C * D) ^ 2 * (τ / s):=by
    rw [abs_of_nonneg (by positivity)]
    field_simp
  rw [he] at hn
  exact hn
end SR.RM
namespace SR.RM
open SR.SM
open SR.WE
lemma zXI (δ τ:ℝ) (b c:Base→ ℝ) (F:RField 4):
    zc1 δ τ (fun p=>b p - c p) F=fun p=>zc1 δ τ b F p - zc1 δ τ c F p:=by
  ext p i
  simp only [zc1,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,Complex.ofReal_mul,
    Complex.ofReal_sub]
  ring
lemma Zi6 {F:RField 4} {U:Set Base}
    (hF:ContDiff ℝ ∞ F) (h:zb6 F U) {δ τ s K C D B:ℝ}
    (hδ:0 < δ) (hτ:0 < τ) (hs:0 < s) (hτs:τ≤ s) (hs1:s≤ 1)
    (hK:0≤ K) (hC:0≤ C) (hD:0≤ D) (hB:0≤ B)
    {b c:Base→ ℝ} (hb:ContDiffOn ℝ ∞ b U) (hcs:ContDiffOn ℝ ∞ c U) (q m:ℕ)
    (hc:zbX (fun p=>complexify (F p)) U s (m + q + 2) K)
    (hbb:WB U s (m + q + 2) C b)
    (hbc:WB U s (m + q + 2) C c)
    (hbDiff:WB U s (m + q + 2) D (fun p=>b p - c p))
    (hbN:WB U s (m + q + 2) B (zdb F))
    (v w:Base) (hv:‖v‖ ≤ 1) (hw:‖w‖ ≤ 1):
    WB U s m (2 * zhO 4 m K q *
      (Real.sqrt 2 * 2 ^ (m + q + 2) * B) ^ 2 * C * D * (τ / s))
      (fun p=>zob δ τ F b q v w p - zob δ τ F c q v w p):=by
  have hbV:=zvu hF h hδ.le hτ.le hs hC hB hb hbb hbN
  have hbW:=zvu hF h hδ.le hτ.le hs hC hB hcs hbc hbN
  have hbD:=zvu hF h hδ.le hτ.le hs hD hB (hb.sub hcs) hbDiff hbN
  rw [zXI] at hbD
  have hV:=zmO hF h δ τ hb
  have hW:=zmO hF h δ τ hcs
  have hh:=ZXK hτ (zfV hF) (h.zet hF)
    hs hτs hs1 hK (by positivity) (by positivity) hV hW q m hc hbV hbW hbD v w hv hw
  have hsm:=(zv6 τ (h.zet hF) hV.smooth hV.smooth q v w).sub
    (zv6 τ (h.zet hF) hW.smooth hW.smooth q v w)
  have hn:=hh.const_smul h.isOpen.uniqueDiffOn hsm ((δ ^ 2)⁻¹)
  have he: |(δ ^ 2)⁻¹| * (2 * zhO 4 m K q *
      (((Real.sqrt 2 * 2 ^ (m + q + 2) * C * B) * (δ * τ)) *
        ((Real.sqrt 2 * 2 ^ (m + q + 2) * D * B) * (δ * τ)) / (s * τ)))=
      2 * zhO 4 m K q * (Real.sqrt 2 * 2 ^ (m + q + 2) * B) ^ 2 * C * D * (τ / s):=by
    rw [abs_of_nonneg (by positivity)]
    field_simp
  rw [he] at hn
  apply hn.congr
  intro p hp
  dsimp only [zob,smul_eq_mul]
  ring
end SR.RM
namespace SR.WE
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma WB.zuZ {U:Set E} (hU:UniqueDiffOn ℝ U) {s C D:ℝ} {m:ℕ}
    {f g:E→ ℝ} (hs:0≤ s) (hC:0≤ C) (hD:0≤ D)
    (hf:ContDiffOn ℝ ∞ f U) (hg:ContDiffOn ℝ ∞ g U)
    (hbf:WB U s m C f) (hbg:WB U s m D g):
    WB U s m (2 ^ m * C * D) (fun x=>f x * g x):=by
  intro j hj x hx
  calc
    _≤ s ^ j * (∑ i∈ Finset.range (j + 1),(j.choose i:ℝ) *
        ‖iteratedFDerivWithin ℝ i f U x‖ * ‖iteratedFDerivWithin ℝ (j - i) g U x‖):=by
      gcongr
      exact norm_iteratedFDerivWithin_mul_le (n:=j) (N:= ∞) hf hg hU hx
        (by exact_mod_cast (le_top:(j:ℕ∞)≤ ⊤))
    _≤ 2 ^ j * C * D:=zB6 hs hC hD j _ _
      (fun _=>norm_nonneg _) (fun _=>norm_nonneg _)
      (fun i hi=>hbf i (hi.trans hj) x hx) (fun i hi=>hbg i (hi.trans hj) x hx)
    _≤ _:=by gcongr; norm_num
end SR.WE
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.zdV
open SR.WE
open Set
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def zuN:Set (Fin 2→ ℝ):={p | 0 < p 0∧0 < p 1}
public def zGu (p:Fin 2→ ℝ):ℝ:=
  (Real.sqrt (p 0) + Real.sqrt (p 1))⁻¹
lemma ZKG:IsOpen zuN:=
  (isOpen_lt continuous_const (continuous_apply 0)).inter
    (isOpen_lt continuous_const (continuous_apply 1))
lemma zTV:
    ContDiffOn ℝ ∞ zGu zuN:=by
  have h0:ContDiffOn ℝ ∞ (fun p:Fin 2→ ℝ=>p 0) zuN:=
    (contDiff_apply ℝ ℝ (0:Fin 2)).contDiffOn
  have h1:ContDiffOn ℝ ∞ (fun p:Fin 2→ ℝ=>p 1) zuN:=
    (contDiff_apply ℝ ℝ (1:Fin 2)).contDiffOn
  have hs0:=h0.sqrt (fun p (hp:p∈ zuN)=>ne_of_gt hp.1)
  have hs1:=h1.sqrt (fun p (hp:p∈ zuN)=>ne_of_gt hp.2)
  exact (hs0.add hs1).inv (fun p hp=>ne_of_gt
    (add_pos (Real.sqrt_pos.2 hp.1) (Real.sqrt_pos.2 hp.2)))
lemma ZgD {u v:ℝ} (hu:0 < u) (hv:0 < v):
    Real.sqrt u - Real.sqrt v=(u - v) * zGu ![u,v]:=by
  have hh:Real.sqrt u + Real.sqrt v≠ 0:=ne_of_gt
    (add_pos (Real.sqrt_pos.2 hu) (Real.sqrt_pos.2 hv))
  dsimp [zGu]
  rw [← div_eq_mul_inv]
  apply (eq_div_iff hh).2
  nlinarith [Real.sq_sqrt hu.le,Real.sq_sqrt hv.le]
lemma ZpK {U:Set E} (hU:UniqueDiffOn ℝ U)
    {r R:ℝ} (hr:0 < r) (m:ℕ):
    ∃ D:ℝ,1≤ D∧ ∀ (u:E→ ℝ) (s C:ℝ),0 < s→ 1≤ C→
      ContDiffOn ℝ ∞ u U→ MapsTo u U (Icc r R)→ WB U s m C u→
      WB U s m ((m.factorial:ℝ) * D * C ^ m) (fun p=>Real.sqrt (u p)):=by
  have hroot:ContDiffOn ℝ ∞ Real.sqrt (Ioi (0:ℝ)):=
    contDiffOn_id.sqrt (fun p hp=>ne_of_gt hp)
  obtain ⟨D,hD,hbD⟩:=zvb hU isOpen_Ioi.uniqueDiffOn
    (isCompact_Icc:IsCompact (Icc r R)) (fun p hp=>hr.trans_le hp.1) hroot m
  exact ⟨D,hD,hbD⟩
lemma ZpL {U:Set E} (hU:UniqueDiffOn ℝ U)
    {r R:ℝ} (hr:0 < r) (m:ℕ):
    ∃ D:ℝ,1≤ D∧ ∀ (u v:E→ ℝ) (s C A:ℝ),0 < s→ 1≤ C→ 0≤ A→
      ContDiffOn ℝ ∞ u U→ ContDiffOn ℝ ∞ v U→
      MapsTo u U (Icc r R)→ MapsTo v U (Icc r R)→
      WB U s m C u→ WB U s m C v→
      WB U s m A (fun p=>u p - v p)→
      WB U s m (2 ^ m * A * ((m.factorial:ℝ) * D * C ^ m))
        (fun p=>Real.sqrt (u p) - Real.sqrt (v p)):=by
  let K:Set (Fin 2→ ℝ):=Icc (fun _=>r) (fun _=>R)
  have hKV:K ⊆ zuN:=by
    intro p hp
    exact ⟨hr.trans_le (hp.1 0),hr.trans_le (hp.1 1)⟩
  obtain ⟨D,hD,hbD⟩:=zvb hU ZKG.uniqueDiffOn
    (isCompact_Icc:IsCompact K) hKV zTV m
  refine ⟨D,hD,?_⟩
  intro u v s C A hs hC hA hu hv hru hrv hbu hbv hbuv
  let f:E→ Fin 2→ ℝ:=fun p=> ![u p,v p]
  have hf:ContDiffOn ℝ ∞ f U:=by
    apply contDiffOn_pi.mpr
    intro i
    fin_cases i <;> simpa [f] using (by assumption:ContDiffOn ℝ ∞ _ U)
  have hfk:MapsTo f U K:=by
    intro p hp
    constructor <;> intro i <;> fin_cases i <;>
      simp only [f]
    · exact (hru hp).1
    · exact (hrv hp).1
    · exact (hru hp).2
    · exact (hrv hp).2
  have hbf:WB U s m C f:=by
    apply WB.pi hU hs (le_trans zero_le_one hC)
    · intro i; exact contDiffOn_pi.mp hf i
    · intro i; fin_cases i
      · exact hbu
      · exact hbv
  have hbCoef:=hbD f s C hs hC hf hfk hbf
  have hc:ContDiffOn ℝ ∞ (zGu ∘ f) U:=
    zTV.comp hf (fun p hp=>hKV (hfk hp))
  apply (hbuv.zuZ hU hs.le hA (by positivity) (hu.sub hv) hc hbCoef).congr
  intro p hp
  exact ZgD (hr.trans_le (hru hp).1) (hr.trans_le (hrv hp).1)
end SR.zdV
namespace SR.zdV
open SR.WE
open Set
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def zb0 (ψ u:E→ ℝ):E→ ℝ:=fun p=>ψ p * Real.sqrt (u p)
lemma zy3 {U:Set E} {ψ u:E→ ℝ}
    (hψ:ContDiffOn ℝ ∞ ψ U) (hu:ContDiffOn ℝ ∞ u U)
    (hpos: ∀ p∈ U,0 < u p):ContDiffOn ℝ ∞ (zb0 ψ u) U:=
  hψ.mul (hu.sqrt (fun p hp=>ne_of_gt (hpos p hp)))
lemma zC1 {U:Set E} (hU:UniqueDiffOn ℝ U)
    {r R C P:ℝ} (hr:0 < r) (hC:1≤ C) (hP:0≤ P) (m:ℕ):
    ∃ K:ℝ,1≤ K∧ ∀ (s A:ℝ) (ψ u v:E→ ℝ),0 < s→ 0≤ A→
      ContDiffOn ℝ ∞ ψ U→ ContDiffOn ℝ ∞ u U→ ContDiffOn ℝ ∞ v U→
      MapsTo u U (Icc r R)→ MapsTo v U (Icc r R)→
      WB U s m P ψ→ WB U s m C u→ WB U s m C v→
      WB U s m A (fun p=>u p - v p)→
      WB U s m K (zb0 ψ u)∧
      WB U s m K (zb0 ψ v)∧
      WB U s m (K * A) (fun p=>zb0 ψ u p - zb0 ψ v p):=by
  obtain ⟨D0,hD0,hb0⟩:=ZpK (R:=R) hU hr m
  obtain ⟨D1,hD1,hb1⟩:=ZpL (R:=R) hU hr m
  let B0:=(m.factorial:ℝ) * D0 * C ^ m
  let B1:=(m.factorial:ℝ) * D1 * C ^ m
  let K:=max 1 (max (2 ^ m * P * B0) (2 ^ m * P * (2 ^ m * B1)))
  have hK0:2 ^ m * P * B0≤ K:=(le_max_left _ _).trans (le_max_right _ _)
  have hK1:2 ^ m * P * (2 ^ m * B1)≤ K:=(le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K,le_max_left _ _,?_⟩
  intro s A ψ u v hs hA hψ hu hv hru hrv hbψ hbu hbv hbuv
  have hpu: ∀ p∈ U,u p≠ 0:=fun p hp=>ne_of_gt (hr.trans_le (hru hp).1)
  have hpv: ∀ p∈ U,v p≠ 0:=fun p hp=>ne_of_gt (hr.trans_le (hrv hp).1)
  have hrootu:=hb0 u s C hs hC hu hru hbu
  have hrootv:=hb0 v s C hs hC hv hrv hbv
  have hrootd:=hb1 u v s C A hs hC hA hu hv hru hrv hbu hbv hbuv
  have hba:=hbψ.zuZ hU hs.le hP (by positivity) hψ (hu.sqrt hpu) hrootu
  have hbb:=hbψ.zuZ hU hs.le hP (by positivity) hψ (hv.sqrt hpv) hrootv
  refine ⟨hba.mono_const hK0,hbb.mono_const hK0,?_⟩
  have hbd:=hbψ.zuZ hU hs.le hP (by positivity) hψ
    ((hu.sqrt hpu).sub (hv.sqrt hpv)) hrootd
  have hbound:2 ^ m * P * (2 ^ m * A * B1)≤ K * A:=by
    calc
      _=(2 ^ m * P * (2 ^ m * B1)) * A:=by ring
      _≤ _:=mul_le_mul_of_nonneg_right hK1 hA
  apply (hbd.mono_const hbound).congr
  intro p hp
  dsimp [zb0]
  ring
end SR.zdV
namespace SR.RM
open SR.SM
open SR.WE
open SR.zdV
open Set
lemma ZY4 {U:Set Base} (hU:IsOpen U)
    {r R C P:ℝ} (hr:0 < r) (hC:1≤ C) (hP:0≤ P) (q m:ℕ):
    ∃ A0:ℝ,1≤ A0∧ ∀ (F:RField 4) (δ τ s K B A:ℝ) (ψ u v:Base→ ℝ),
      ContDiff ℝ ∞ F→ zb6 F U→ 0 < δ→ 0 < τ→ 0 < s→ τ≤ s→ s≤ 1→
      0≤ K→ 0≤ B→ 0≤ A→
      ContDiffOn ℝ ∞ ψ U→ ContDiffOn ℝ ∞ u U→ ContDiffOn ℝ ∞ v U→
      MapsTo u U (Icc r R)→ MapsTo v U (Icc r R)→
      zbX (fun p=>complexify (F p)) U s (m + q + 2) K→
      WB U s (m + q + 2) B (zdb F)→
      WB U s (m + q + 2) P ψ→
      WB U s (m + q + 2) C u→ WB U s (m + q + 2) C v→
      WB U s (m + q + 2) A (fun p=>u p - v p)→
      ∀ (w z:Base),‖w‖ ≤ 1→ ‖z‖ ≤ 1→
      WB U s m (2 * zhO 4 m K q *
        (Real.sqrt 2 * 2 ^ (m + q + 2) * B) ^ 2 * A0 ^ 2 * A * (τ / s))
        (fun p=>zob δ τ F (zb0 ψ u) q w z p -
          zob δ τ F (zb0 ψ v) q w z p):=by
  obtain ⟨A0,hA0,hb⟩:=zC1 (R:=R) hU.uniqueDiffOn hr hC hP (m + q + 2)
  refine ⟨A0,hA0,?_⟩
  intro F δ τ s K B A ψ u v hF h hδ hτ hs hτs hs1 hK hB hA hψ hu hv hru hrv hc hbN hbψ hbu hbv hbuv w z hw hz
  obtain ⟨hba,hbb,hbd⟩:=hb s A ψ u v hs hA hψ hu hv hru hrv hbψ hbu hbv hbuv
  have hsa:=zy3 hψ hu (fun p hp=>hr.trans_le (hru hp).1)
  have hsb:=zy3 hψ hv (fun p hp=>hr.trans_le (hrv hp).1)
  have hh:=Zi6 hF h hδ hτ hs hτs hs1 hK
    (le_trans zero_le_one hA0) (mul_nonneg (le_trans zero_le_one hA0) hA) hB hsa hsb q m
    hc hba hbb hbd hbN w z hw hz
  convert hh using 1
  ring
end SR.RM
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.zae
open SR.SM SR.RM
open SR.zdV SR.WE
open Set
public abbrev Tensor:=Fin 3→ ℝ
public def zbV:Fin 3→ Base:= ![dx,dx,dy]
public def zbW:Fin 3→ Base:= ![dx,dy,dy]
lemma zr2 (i:Fin 3):‖zbV i‖ ≤ 1:=by
  fin_cases i <;> norm_num [zbV,dx,dy,Prod.norm_def]
lemma zsT (i:Fin 3):‖zbW i‖ ≤ 1:=by
  fin_cases i <;> norm_num [zbW,dx,dy,Prod.norm_def]
public def evaluate (A:Tensor) (v w:Base):ℝ:=
  A 0 * v.1 * w.1 + A 1 * (v.1 * w.2 + v.2 * w.1) + A 2 * v.2 * w.2
public def pullback (J:Base→L[ℝ] Base):Tensor→L[ℝ] Tensor:=
  LinearMap.toContinuousLinearMap {
    toFun:=fun A i=>evaluate A (J (zbV i)) (J (zbW i))
    map_add':=by intro A B; ext i; simp only [evaluate,Pi.add_apply]; ring
    map_smul':=by intro c A; ext i; simp only [evaluate,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring }
public def zcS (χ:Base→ Base) (p:Base):Tensor→L[ℝ] Tensor:=
  pullback (fderiv ℝ χ p)
public def zhP (δ τ:ℝ) (F:RField 4) (b:Base→ ℝ) (q:ℕ):Base→ Tensor:=
  fun p i=>zob δ τ F b q (zbV i) (zbW i) p
lemma znI {V:Set Base} {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (h:zb6 F V) {b:Base→ ℝ} (hb:ContDiffOn ℝ ∞ b V)
    (δ τ:ℝ) (q:ℕ):ContDiffOn ℝ ∞ (zhP δ τ F b q) V:=by
  apply contDiffOn_pi.mpr
  intro i
  have hv:=zmO hF h δ τ hb
  exact (zv6 τ (h.zet hF) hv.smooth hv.smooth q
    (zbV i) (zbW i)).const_smul ((δ ^ 2)⁻¹)
lemma Zi2 {V:Set Base} {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (h:zb6 F V) {b:Base→ ℝ} (hb:ContDiffOn ℝ ∞ b V)
    {δ τ s K C B:ℝ} (hδ:0 < δ) (hτ:0 < τ) (hs:0 < s) (hτs:τ≤ s)
    (hs1:s≤ 1) (hK:0≤ K) (hC:0≤ C) (hB:0≤ B) (q m:ℕ)
    (hc:zbX (fun p=>complexify (F p)) V s (m + q + 2) K)
    (hbb:WB V s (m + q + 2) C b)
    (hbN:WB V s (m + q + 2) B (zdb F)):
    WB V s m
      (zhO 4 m K q * (Real.sqrt 2 * 2 ^ (m + q + 2) * C * B) ^ 2 * (τ / s))
      (zhP δ τ F b q):=by
  have hm:=znI hF h hb δ τ q
  have hM:=zEZ 4 m q hK
  apply WB.pi h.isOpen.uniqueDiffOn hs (by positivity)
    (fun i=>contDiffOn_pi.mp hm i)
  intro i
  exact ZXL hF h hδ hτ hs hτs hs1 hK hC hB hb q m hc hbb hbN
    (zbV i) (zbW i) (zr2 i) (zsT i)
lemma Zi3 {V:Set Base} {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (h:zb6 F V) {b c:Base→ ℝ} (hb:ContDiffOn ℝ ∞ b V)
    (hcs:ContDiffOn ℝ ∞ c V) {δ τ s K C D B:ℝ}
    (hδ:0 < δ) (hτ:0 < τ) (hs:0 < s) (hτs:τ≤ s) (hs1:s≤ 1)
    (hK:0≤ K) (hC:0≤ C) (hD:0≤ D) (hB:0≤ B) (q m:ℕ)
    (hc:zbX (fun p=>complexify (F p)) V s (m + q + 2) K)
    (hbb:WB V s (m + q + 2) C b)
    (hbc:WB V s (m + q + 2) C c)
    (hbD:WB V s (m + q + 2) D (fun p=>b p - c p))
    (hbN:WB V s (m + q + 2) B (zdb F)):
    WB V s m (2 * zhO 4 m K q *
      (Real.sqrt 2 * 2 ^ (m + q + 2) * B) ^ 2 * C * D * (τ / s))
      (fun p=>zhP δ τ F b q p - zhP δ τ F c q p):=by
  have hM:=zEZ 4 m q hK
  have hm:=(znI hF h hb δ τ q).sub
    (znI hF h hcs δ τ q)
  apply WB.pi h.isOpen.uniqueDiffOn hs (by positivity)
    (fun i=>contDiffOn_pi.mp hm i)
  intro i
  exact Zi6 hF h hδ hτ hs hτs hs1 hK hC hD hB hb hcs q m
    hc hbb hbc hbD hbN (zbV i) (zbW i)
    (zr2 i) (zsT i)
public def coefficient (Q:Base→ Tensor→L[ℝ] ℝ) (e:Base→ Base) (A:Base→ Tensor):Base→ ℝ:=
  fun p=>Q p (A (e p))
public def zj0 (δ s:ℝ) (F:RField 4) (ψ:Base→ ℝ)
    (Q:Base→ Tensor→L[ℝ] ℝ) (χ e:Base→ Base) (q:ℕ)
    (η:ℝ) (A:Base→ Tensor):Base→ Tensor:=
  fun p=>zcS χ p
    (zhP δ (η * s) F (zb0 ψ (coefficient Q e A)) q (χ p))
end SR.zae
namespace SR.zae
open SR.SM SR.RM SR.zdV
open SR.WE SR.zbx
open Set
lemma zpU {U V:Set Base} {Q:Base→ Tensor→L[ℝ] ℝ}
    {e:Base→ Base} {A:Base→ Tensor} (hQ:ContDiffOn ℝ ∞ Q V)
    (he:ContDiffOn ℝ ∞ e V) (heU:MapsTo e V U) (hA:ContDiffOn ℝ ∞ A U):
    ContDiffOn ℝ ∞ (coefficient Q e A) V:=
  hQ.clm_apply (hA.comp he heU)
lemma zHI {U V:Set Base} (hU:UniqueDiffOn ℝ U) (hV:UniqueDiffOn ℝ V)
    {Q:Base→ Tensor→L[ℝ] ℝ} {e:Base→ Base} {A:Base→ Tensor}
    {s J P C:ℝ} {m:ℕ} (hs:0 < s) (hs1:s≤ 1) (hJ:1≤ J) (hP:0≤ P)
    (hC:0≤ C) (hQ:ContDiffOn ℝ ∞ Q V) (he:ContDiffOn ℝ ∞ e V)
    (heU:MapsTo e V U) (hA:ContDiffOn ℝ ∞ A U)
    (heB: ∀ j,1≤ j→ j≤ m→ ∀ p∈ V,‖iteratedFDerivWithin ℝ j e V p‖ ≤ J)
    (hQB:WB V s m P Q) (hAB:WB U s m C A):
    WB V s m ((2 ^ m * P * (m.factorial:ℝ) * J ^ m) * C)
      (coefficient Q e A):=by
  have hAe:=hAB.zgY hV hU hs hs1 hJ hC he hA heU heB
  have hh:=hQB.clm_apply hV hs.le hP (by positivity) hQ (hA.comp he heU) hAe
  convert hh using 1 <;> try rfl
  ring
lemma zQr {U V:Set Base} (hU:UniqueDiffOn ℝ U) (hV:UniqueDiffOn ℝ V)
    {Q:Base→ Tensor→L[ℝ] ℝ} {e:Base→ Base} {A B:Base→ Tensor}
    {s J P D:ℝ} {m:ℕ} (hs:0 < s) (hs1:s≤ 1) (hJ:1≤ J) (hP:0≤ P)
    (hD:0≤ D) (hQ:ContDiffOn ℝ ∞ Q V) (he:ContDiffOn ℝ ∞ e V)
    (heU:MapsTo e V U) (hA:ContDiffOn ℝ ∞ A U) (hB:ContDiffOn ℝ ∞ B U)
    (heB: ∀ j,1≤ j→ j≤ m→ ∀ p∈ V,‖iteratedFDerivWithin ℝ j e V p‖ ≤ J)
    (hQB:WB V s m P Q) (hAB:WB U s m D (A - B)):
    WB V s m ((2 ^ m * P * (m.factorial:ℝ) * J ^ m) * D)
      (fun p=>coefficient Q e A p - coefficient Q e B p):=by
  apply (zHI hU hV hs hs1 hJ hP hD hQ he heU (hA.sub hB) heB hQB hAB).congr
  intro p hp
  exact (map_sub (Q p) (A (e p)) (B (e p))).symm
lemma zoG {U V:Set Base} {Q:Base→ Tensor→L[ℝ] ℝ}
    {e:Base→ Base} {reference A:Base→ Tensor} {r ρ R:ℝ}
    (heU:MapsTo e V U)
    (hmargin: ∀ p∈ V,ρ + ‖Q p‖ * r≤ coefficient Q e reference p∧
      coefficient Q e reference p≤ R - ‖Q p‖ * r)
    (hA:zaW U reference r A):MapsTo (coefficient Q e A) V (Icc ρ R):=by
  intro p hp
  have hnorm:‖coefficient Q e A p - coefficient Q e reference p‖ ≤ ‖Q p‖ * r:=by
    rw [coefficient,coefficient,← map_sub]
    exact (ContinuousLinearMap.le_opNorm (Q p) _).trans
      (mul_le_mul_of_nonneg_left (hA (e p) (heU hp)).le (norm_nonneg _))
  have hb:=abs_le.mp (show |coefficient Q e A p - coefficient Q e reference p| ≤ ‖Q p‖ * r by
    simpa only [Real.norm_eq_abs] using hnorm)
  obtain ⟨hl,hu⟩:=hmargin p hp
  constructor <;> linarith
end SR.zae
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.zbx
open SR.WE Set
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma zdd.finset_sum {ι:Type*} {U:Set E} (hU:UniqueDiffOn ℝ U)
    {s:ℝ} (hs:0≤ s) {reference:E→ F} {r:ℝ} {L:ℕ}
    (a:Finset ι) (T:ι→ ℝ→ (E→ F)→ E→ F) (B K:ι→ ℕ→ ℝ→ ℝ)
    (hT: ∀ i∈ a,zdd U s reference r L (T i) (B i) (K i)):
    zdd U s reference r L (fun η f x=> ∑ i∈ a,T i η f x)
      (fun m C=>1 + ∑ i∈ a,B i m C) (fun m C=>1 + ∑ i∈ a,K i m C):=by
  constructor
  · intro m C hC
    have hh:0≤ ∑ i∈ a,B i m C:=Finset.sum_nonneg
      (fun i hi=>le_trans zero_le_one ((hT i hi).B_pos m C hC))
    linarith
  · intro m C hC
    have hh:0≤ ∑ i∈ a,K i m C:=Finset.sum_nonneg
      (fun i hi=>le_trans zero_le_one ((hT i hi).K_pos m C hC))
    linarith
  · intro η hη hη1 f hf hball
    exact ContDiffOn.sum (fun i hi=>(hT i hi).smooth η hη hη1 f hf hball)
  · intro η hη hη1 m C f hC hf hball hb
    have hh:=WB.finset_sum hU hs a (fun i=>η * B i m C)
      (fun i=>T i η f) (fun i hi=>(hT i hi).smooth η hη hη1 f hf hball)
      (fun i hi=>(hT i hi).value η hη hη1 m C f hC hf hball hb)
    apply hh.mono_const
    rw [← Finset.mul_sum,mul_add,mul_one]
    linarith
  · intro η hη hη1 m C D f g hC hD hf hg hballf hballg hbf hbg hbd
    have hh:=WB.finset_sum hU hs a (fun i=>K i m C * η * D)
      (fun i=>T i η f - T i η g)
      (fun i hi=>((hT i hi).smooth η hη hη1 f hf hballf).sub
        ((hT i hi).smooth η hη hη1 g hg hballg))
      (fun i hi=>(hT i hi).difference η hη hη1 m C D f g hC hD hf hg hballf hballg hbf hbg hbd)
    have hbound:(∑ i∈ a,K i m C * η * D)≤ (1 + ∑ i∈ a,K i m C) * η * D:=by
      rw [← Finset.sum_mul,← Finset.sum_mul,add_mul,one_mul,add_mul]
      have hpos:0≤ η * D:=mul_nonneg hη.le hD
      linarith
    apply (hh.mono_const hbound).congr
    intro x hx
    simp only [Pi.sub_apply,Finset.sum_sub_distrib]
end SR.zbx
namespace SR.WE
open Set
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma zoM {U:Set E} (hU:IsOpen U) {f:E→ F}
    (hfs:tsupport f ⊆ U) (hf:ContDiffOn ℝ ∞ f U):ContDiff ℝ ∞ f:=by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx:x∈ U
  · exact hf.contDiffAt (hU.mem_nhds hx)
  · have hz:f=ᶠ[nhds x] 0:=notMem_tsupport_iff_eventuallyEq.mp (fun hh=>hx (hfs hh))
    exact contDiffAt_const.congr_of_eventuallyEq hz
lemma WB.zeO {U:Set E} (hU:IsOpen U) {f:E→ F}
    (hfs:tsupport f ⊆ U) {s C:ℝ} {m:ℕ} (hC:0≤ C)
    (hb:WB U s m C f):WB univ s m C f:=by
  intro j hj x hx
  rw [iteratedFDerivWithin_univ]
  by_cases hxU:x∈ U
  · rw [← iteratedFDerivWithin_of_isOpen j hU hxU]
    exact hb j hj x hxU
  · have hz:f=ᶠ[nhds x] 0:=notMem_tsupport_iff_eventuallyEq.mp (fun hh=>hxU (hfs hh))
    rw [(hz.iteratedFDeriv ℝ j).self_of_nhds]
    simpa using hC
end SR.WE
namespace SR.SM
open Set SR.zav
lemma zX4 {n:ℕ} (τ:ℝ) {Z:Field n} {U:Set Base}
    (hU:IsOpen U) (hZ: ∀ p∈ U,Z p=0) (v:Base):
    ∀ p∈ U,zcv τ Z v p=0:=by
  intro p hp
  have he:Z=ᶠ[nhds p] fun _=>0:=by
    filter_upwards [hU.mem_nhds hp] with x hx
    exact hZ x hx
  unfold zcv zaa
  rw [he.fderiv_eq,he.self_of_nhds]
  simp
lemma ZFr {n:ℕ} (τ:ℝ) (G:Field n) {V W:Field n}
    {U:Set Base} (hU:IsOpen U) (hV: ∀ p∈ U,V p=0) (hW: ∀ p∈ U,W p=0)
    (q:ℕ) (v w:Base): ∀ p∈ U,zhQ τ G V W q v w p=0:=by
  have hMV:=zMu τ G V (fun _=>0) hU hV (fun _ _=>rfl) q
  have hMW:=zMu τ G W (fun _=>0) hU hW (fun _ _=>rfl) q
  have hDV:=zX4 τ hU hMV v
  have hDW:=zX4 τ hU hMW w
  intro p hp
  simp only [zhQ,hDV p hp,hDW p hp,zfm,hV p hp,hW p hp,
    smul_zero,zca,sub_self]
end SR.SM
namespace SR.zae
open SR.SM SR.RM SR.zdV
open SR.WE Set
lemma zZ8 (δ τ:ℝ) (F:RField 4) (ψ u:Base→ ℝ) (q:ℕ):
    tsupport (zhP δ τ F (zb0 ψ u) q) ⊆ tsupport ψ:=by
  apply closure_minimal _ (isClosed_tsupport ψ)
  intro p hp
  by_contra hn
  let U:=(tsupport ψ)ᶜ
  have hU:IsOpen U:=(isClosed_tsupport ψ).isOpen_compl
  have hz: ∀ x∈ U,zc1 δ τ (zb0 ψ u) F x=0:=by
    intro x hx
    have hh:ψ x=0:=image_eq_zero_of_notMem_tsupport hx
    simp [zc1,zb0,hh]
  have hm:=ZFr τ (fun x=>complexify (F x)) hU hz hz q
  have hvalue:zhP δ τ F (zb0 ψ u) q p=0:=by
    ext i
    simp only [zhP,zob,hm (zbV i) (zbW i) p hn,mul_zero,
      Pi.zero_apply]
  exact hp hvalue
lemma XeL {V:Set Base} {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (h:zb6 F V) {ψ u:Base→ ℝ} (hψ:ContDiffOn ℝ ∞ ψ V)
    (hu:ContDiffOn ℝ ∞ u V) (hpos: ∀ p∈ V,0 < u p) (hsp:tsupport ψ ⊆ V)
    (δ τ:ℝ) (q:ℕ):ContDiff ℝ ∞ (zhP δ τ F (zb0 ψ u) q):=by
  exact zoM h.isOpen ((zZ8 δ τ F ψ u q).trans hsp)
    (znI hF h (zy3 hψ hu hpos) δ τ q)
end SR.zae
namespace SR.WE
open Set
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma WB.zcr {U:Set E} (hU:IsOpen U) {f:E→ F}
    {s C:ℝ} {m:ℕ} (hb:WB univ s m C f):WB U s m C f:=by
  intro j hj x hx
  rw [iteratedFDerivWithin_of_isOpen j hU hx]
  simpa only [iteratedFDerivWithin_univ] using hb j hj x (mem_univ x)
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma zlF {U K:Set E} {f:E→ F} (hK:IsClosed K)
    (hf: ∀ x∈ U,x ∉ K→ f x=0):tsupport (U.indicator f) ⊆ K:=by
  classical
  apply closure_minimal _ hK
  intro x hx
  by_contra hn
  by_cases hxU:x∈ U
  · exact hx (by rw [indicator_of_mem hxU,hf x hxU hn])
  · exact hx (indicator_of_notMem hxU _)
lemma zmD {U K:Set E} (hU:IsOpen U) (hK:IsClosed K)
    (hKU:K ⊆ U) {f:E→ F} (hf:ContDiffOn ℝ ∞ f U)
    (hz: ∀ x∈ U,x ∉ K→ f x=0):ContDiff ℝ ∞ (U.indicator f):=by
  classical
  apply zoM hU ((zlF hK hz).trans hKU)
  apply hf.congr
  intro x hx
  exact indicator_of_mem hx f
lemma WB.zl1 {U K:Set E} (hU:IsOpen U) (hK:IsClosed K)
    (hKU:K ⊆ U) {f:E→ F} {s C:ℝ} {m:ℕ} (hC:0≤ C)
    (hb:WB U s m C f) (hz: ∀ x∈ U,x ∉ K→ f x=0):
    WB univ s m C (U.indicator f):=by
  classical
  apply WB.zeO hU ((zlF hK hz).trans hKU) hC
  apply hb.congr
  intro x hx
  exact indicator_of_mem hx f
end SR.WE
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.zbj
open Set Function WE
open scoped Classical
lemma zVv: ∃ C:ℕ→ ℝ,(∀ m,1≤ C m)∧
    ∀ (h:ℝ),0 < h→ ∀ (a:Index) (m:ℕ),
      WB univ h m (C m) (cutoff h a):=by
  obtain ⟨c,hc,hbound⟩:=ZtV
  let C (m:ℕ):=1 + ∑ j∈ Finset.range (m+1),c j
  have hC (m:ℕ):1≤ C m:=by
    have hs:0≤ ∑ j∈ Finset.range (m+1),c j:=Finset.sum_nonneg (fun j _=>hc j)
    dsimp [C]; linarith
  refine ⟨C,hC,fun h hh a m j hj x _=> ?_⟩
  rw [iteratedFDerivWithin_univ]
  have hmul:=mul_le_mul_of_nonneg_left (hbound h hh a j x) (pow_nonneg hh.le j)
  have hle:c j≤ C m:=by
    have hs:=Finset.single_le_sum (fun i (_:i∈ Finset.range (m+1))=>hc i)
      (show j∈ Finset.range (m+1) by simp; omega)
    dsimp [C]; linarith
  apply le_trans _ hle
  convert hmul using 1
  field_simp
lemma ZX3 {h C:ℝ} (hh:0 < h) (hC:0≤ C)
    {m:ℕ} (s:Finset Index) (f:Index→ Base→ ℝ)
    (hf: ∀ a∈ s,ContDiff ℝ ∞ (f a))
    (hsupp: ∀ a∈ s,tsupport (f a) ⊆ tsupport (cutoff h a))
    (hb: ∀ a∈ s,WB univ h m C (f a)):
    WB univ h m (36*C) (fun x=> ∑ a∈ s,f a x):=by
  intro j hj x _
  rw [iteratedFDerivWithin_univ,iteratedFDeriv_sum (fun a ha=>
    (hf a ha).of_le (by exact_mod_cast (le_top:(j:ℕ∞)≤ ⊤)))]
  let t:=s.filter (fun a=>x∈ tsupport (cutoff h a))
  have ht:t ⊆ s:=Finset.filter_subset _ _
  have hz (a:Index) (ha:a∈ s) (hat:a ∉ t):
      iteratedFDeriv ℝ j (f a) x=0:=by
    apply notMem_support.mp
    intro hmem
    have hx:=hsupp a ha (support_iteratedFDeriv_subset j hmem)
    exact hat (Finset.mem_filter.mpr ⟨ha,hx⟩)
  have he:(∑ a∈ t,iteratedFDeriv ℝ j (f a) x)=
      ∑ a∈ s,iteratedFDeriv ℝ j (f a) x:=
    Finset.sum_subset ht (fun a ha hat=>hz a ha hat)
  simp only [Finset.sum_apply]
  rw [← he]
  calc
    _≤ h^j * ∑ a∈ t,‖iteratedFDeriv ℝ j (f a) x‖ :=by
      gcongr; exact norm_sum_le _ _
    _= ∑ a∈ t,h^j * ‖iteratedFDeriv ℝ j (f a) x‖ :=Finset.mul_sum _ _ _
    _≤ ∑ _a∈ t,C:=Finset.sum_le_sum (fun a ha=>by
      simpa only [iteratedFDerivWithin_univ] using hb a (ht ha) j hj x (mem_univ x))
    _=(t.card:ℝ)*C:=by simp
    _≤ 36*C:=by
      apply mul_le_mul_of_nonneg_right _ hC
      exact_mod_cast ZjC hh s x
public def zjH (s:Finset Index) (h:ℝ) (x:Base):ℝ:=
  ∑ a∈ s,(cutoff h a x)^2
public def zd4 (s:Finset Index) (h:ℝ) (a:Index) (x:Base):ℝ:=
  cutoff h a x / Real.sqrt (zjH s h x)
lemma ZgE (s:Finset Index) (h:ℝ):ContDiff ℝ ∞ (zjH s h):=
  ContDiff.sum (fun a _=>(zoR h a).pow 2)
lemma XFb (s:Finset Index) (h:ℝ) (x:Base):0≤ zjH s h x:=
  Finset.sum_nonneg (fun _ _=>sq_nonneg _)
lemma zBH {s:Finset Index} {h:ℝ} (hh:0 < h) {x:Base}
    (hcover: ∃ a∈ s,x∈ cell h 1 a):1≤ zjH s h x:=by
  obtain ⟨a,ha,hax⟩:=hcover
  have hb:=Finset.single_le_sum (fun b (_:b∈ s)=>sq_nonneg (cutoff h b x)) ha
  simpa [zjH,zKl hh a hax] using hb
lemma zl4 (s:Finset Index) (h:ℝ) (a:Index):
    tsupport (zd4 s h a) ⊆ tsupport (cutoff h a):=by
  apply closure_mono
  intro x hx
  exact fun hz=>hx (by simp [zd4,hz])
lemma zMF {s:Finset Index} {h:ℝ} {x:Base}
    (hp:0 < zjH s h x): ∑ a∈ s,(zd4 s h a x)^2=1:=by
  calc
    _=zjH s h x / (Real.sqrt (zjH s h x))^2:=by
      simp only [zd4,div_pow,Finset.sum_div,zjH]
    _=1:=by rw [Real.sq_sqrt hp.le,div_self hp.ne']
lemma ZSD: ∃ D:ℕ→ ℝ,(∀ m,1≤ D m)∧
    ∀ (h:ℝ),0 < h→ ∀ (s:Finset Index) (m:ℕ),
      WB univ h m (D m) (zjH s h):=by
  obtain ⟨C,hC,hbound⟩:=zVv
  let D (m:ℕ):=1 + 36 * (2^m * C m * C m)
  have hD (m:ℕ):1≤ D m:=by
    have hc0:0≤ C m:=zero_le_one.trans (hC m)
    have hp:0≤ 36 * (2^m * C m * C m):=by positivity
    dsimp [D]; linarith
  refine ⟨D,hD,fun h hh s m=> ?_⟩
  have hc0:0≤ C m:=zero_le_one.trans (hC m)
  have hb:WB univ h m (36 * (2^m * C m * C m))
      (fun x=> ∑ a∈ s,cutoff h a x * cutoff h a x):=
    ZX3 hh (by positivity) s _
      (fun a _=>(zoR h a).mul (zoR h a))
      (fun a _=>tsupport_mul_subset_left)
      (fun a _=>(hbound h hh a m).zuZ uniqueDiffOn_univ hh.le hc0 hc0
        (zoR h a).contDiffOn (zoR h a).contDiffOn (hbound h hh a m))
  exact (hb.mono_const (by dsimp [D]; linarith)).congr (fun x _=>by simp [zjH,pow_two])
end SR.zbj
namespace SR.zbj
open Set Function WE
lemma zEF:ContDiffOn ℝ ∞ (fun r:ℝ=>(Real.sqrt r)⁻¹) (Ioi 0):=by
  apply (contDiffOn_id.sqrt (fun r hr=>ne_of_gt hr)).inv
  intro r hr
  exact (Real.sqrt_pos.2 hr).ne'
lemma zFb {U:Set Base} {s:Finset Index} {h:ℝ}
    (hh:0 < h) (hcover: ∀ x∈ U,∃ a∈ s,x∈ cell h 1 a) (a:Index):
    ContDiffOn ℝ ∞ (zd4 s h a) U:=by
  have hm:MapsTo (zjH s h) U (Ioi 0):=
    fun x hx=>zero_lt_one.trans_le (zBH hh (hcover x hx))
  have hi:=zEF.comp (ZgE s h).contDiffOn hm
  change ContDiffOn ℝ ∞ (fun x=>cutoff h a x / Real.sqrt (zjH s h x)) U
  simpa only [div_eq_mul_inv,Function.comp_apply] using (zoR h a).contDiffOn.mul hi
lemma Za2: ∃ C:ℕ→ ℝ,(∀ m,1≤ C m)∧
    ∀ (h:ℝ),0 < h→ ∀ (s:Finset Index) (U:Set Base),IsOpen U→
      (∀ x∈ U,∃ a∈ s,x∈ cell h 1 a)→ ∀ (a:Index) (m:ℕ),
      WB U h m (C m) (zd4 s h a):=by
  obtain ⟨c,hc,hcb⟩:=zVv
  obtain ⟨d,hd,hdb⟩:=ZSD
  have hcoeff (m:ℕ): ∃ e:ℝ,1≤ e∧ ∀ j≤ m,∀ r∈ Icc (1:ℝ) (d m),
      ‖iteratedFDerivWithin ℝ j (fun r:ℝ=>(Real.sqrt r)⁻¹) (Ioi 0) r‖ ≤ e:=
    zjm isOpen_Ioi.uniqueDiffOn isCompact_Icc
      (fun r hr=>zero_lt_one.trans_le hr.1) zEF m
  choose e he heb using hcoeff
  let C (m:ℕ):=1 + 2^m * c m * ((m.factorial:ℝ) * e m * (d m)^m)
  have hc0 (m:ℕ):0≤ c m:=zero_le_one.trans (hc m)
  have hd0 (m:ℕ):0≤ d m:=zero_le_one.trans (hd m)
  have he0 (m:ℕ):0≤ e m:=zero_le_one.trans (he m)
  have hC (m:ℕ):1≤ C m:=by
    have hcm:=hc0 m
    have hdm:=hd0 m
    have hem:=he0 m
    have hnonneg:0≤ 2^m * c m * ((m.factorial:ℝ) * e m * (d m)^m):=by positivity
    dsimp [C]; linarith
  refine ⟨C,hC,fun h hh s U hU hcover a m=> ?_⟩
  have hb:=(hdb h hh s m).zcr hU
  have hmap:MapsTo (zjH s h) U (Icc 1 (d m)):=by
    intro x hx
    refine ⟨zBH hh (hcover x hx),?_⟩
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hb.norm_le hx)
  have hpos:MapsTo (zjH s h) U (Ioi 0):=fun x hx=>
    zero_lt_one.trans_le (hmap hx).1
  have hs:ContDiffOn ℝ ∞ (zjH s h) U:=(ZgE s h).contDiffOn
  have hi:ContDiffOn ℝ ∞ (fun x=>(Real.sqrt (zjH s h x))⁻¹) U:=
    zEF.comp hs hpos
  have hbi:=hb.comp hU.uniqueDiffOn isOpen_Ioi.uniqueDiffOn hh (hd m) (he0 m)
    hs zEF hpos (fun j hj x hx=>heb m j hj _ (hmap hx))
  have hcm:=hc0 m
  have hdm:=hd0 m
  have hem:=he0 m
  have hp:=((hcb h hh a m).zcr hU).zuZ hU.uniqueDiffOn hh.le
    (hc0 m) (by positivity) (zoR h a).contDiffOn hi hbi
  have hp':=hp.mono_const (show 2^m*c m*((m.factorial:ℝ)*e m*(d m)^m)≤ C m by
    dsimp [C]; linarith)
  exact hp'.congr (fun x _=>by simp only [zd4,div_eq_mul_inv])
lemma ZGr: ∃ C:ℕ→ ℝ,(∀ j,1≤ C j)∧
    ∀ (z:ℝ),0 < z→ ∀ (s:Finset Index) (U:Set Base),IsOpen U→
      (∀ x∈ U,∃ a∈ s,x∈ cell (z^6) 1 a)→ ∀ (a:Index) (j:ℕ) (x:Base),
      x∈ U→ ‖iteratedFDeriv ℝ j (zd4 s (z^6) a) x‖ ≤ C j / z^(6*j):=by
  obtain ⟨C,hC,hb⟩:=Za2
  refine ⟨C,hC,fun z hz s U hU hcover a j x hx=> ?_⟩
  have hp:=(hb (z^6) (pow_pos hz _) s U hU hcover a j).zgn (pow_pos hz _) le_rfl hx
  simpa only [iteratedFDerivWithin_of_isOpen j hU hx,← pow_mul] using hp
end SR.zbj
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.zbj
open Set
lemma ZB9 (h R:ℝ) (a:Index):IsOpen (cell h R a):=
  (isOpen_lt ((continuous_fst.sub continuous_const).abs) continuous_const).inter
    (isOpen_lt ((continuous_snd.sub continuous_const).abs) continuous_const)
public def zcN (s:Finset Index) (h:ℝ):Set Base:= ⋃ a∈ s,cell h 1 a
lemma zDD (s:Finset Index) (h:ℝ):IsOpen (zcN s h):=
  isOpen_iUnion (fun a=>isOpen_iUnion (fun _=>ZB9 h 1 a))
lemma znO (s:Finset Index) (h:ℝ) {x:Base}
    (hx:x∈ zcN s h): ∃ a∈ s,x∈ cell h 1 a:=by
  simpa only [zcN,mem_iUnion,exists_prop] using hx
lemma zJe {K U:Set Base}
    (hK:IsCompact K) (hU:IsOpen U) (hKU:K ⊆ U):
    ∃ z₀ D:ℝ,∃ C:ℕ→ ℝ,0 < z₀∧z₀≤ 1∧0 < D∧(∀ j,1≤ C j)∧
      ∀ z:ℝ,0 < z→ z≤ z₀→ ∃ s:Finset Index,
        (s.card:ℝ)≤ D/z^12∧IsOpen (zcN s (z^6))∧
        K ⊆ zcN s (z^6)∧zcN s (z^6) ⊆ U∧
        (∀ a∈ s,z^6 • center a∈ U∧tsupport (cutoff (z^6) a) ⊆ U)∧
        (∀ a,ContDiffOn ℝ ∞ (zd4 s (z^6) a) (zcN s (z^6)))∧
        (∀ a j x,x∈ zcN s (z^6)→
          ‖iteratedFDeriv ℝ j (zd4 s (z^6) a) x‖ ≤ C j / z^(6*j))∧
        (∀ x∈ zcN s (z^6),∑ a∈ s,(zd4 s (z^6) a x)^2=1)∧
        (∀ a∈ s,tsupport (zd4 s (z^6) a) ⊆ U):=by
  obtain ⟨z₀,D,hz₀,hz₀1,hD,hgrid⟩:=zTe hK hU hKU
  obtain ⟨C,hC,hderiv⟩:=ZGr
  refine ⟨z₀,D,C,hz₀,hz₀1,hD,hC,fun z hz hzsmall=> ?_⟩
  obtain ⟨s,hcard,hcover,hsub⟩:=hgrid z hz hzsmall
  have hopen:=zDD s (z^6)
  have hinner:K ⊆ zcN s (z^6):=by
    intro x hx
    simpa only [zcN,mem_iUnion,exists_prop] using hcover x hx
  have houter:zcN s (z^6) ⊆ U:=by
    intro x hx
    obtain ⟨a,ha,hax⟩:=znO s (z^6) hx
    apply (hsub a ha).2
    apply subset_closure
    change cutoff (z^6) a x≠ 0
    rw [zKl (pow_pos hz _) a hax]
    norm_num
  refine ⟨s,hcard,hopen,hinner,houter,hsub,?_,?_,?_,?_⟩
  · exact fun a=>zFb (pow_pos hz _) (fun x hx=>znO s (z^6) hx) a
  · exact fun a j x hx=>hderiv z hz s _ hopen (fun x hx=>znO s (z^6) hx) a j x hx
  · intro x hx
    apply zMF
    exact zero_lt_one.trans_le (zBH (pow_pos hz _) (znO s (z^6) hx))
  · exact fun a ha=>(zl4 s (z^6) a).trans (hsub a ha).2
end SR.zbj
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM Set Bundle Manifold
public def za9:Plane ≃L[ℝ] Base:=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans
    (ContinuousLinearEquiv.piFinTwo ℝ (fun _=>ℝ))
public def sC:Space ≃L[ℝ] RVec 4:=EuclideanSpace.equiv (Fin 4) ℝ
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
public def zeA (p:M):Set Base:=
  za9.symm ⁻¹' (extChartAt pM p).target
public def zbd (p:M):Base:=za9 (extChartAt pM p p)
public def zaG (F:M→ Space) (p:M):RField 4:=
  sC ∘ F ∘ (extChartAt pM p).symm ∘ za9.symm
lemma zhJ (p:M):IsOpen (zeA p):=by
  apply IsOpen.preimage za9.symm.continuous
  simpa [extChartAt_target,pM] using (chartAt Plane p).open_target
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
lemma zeQ (v w:Space):
    sC v ⬝ᵥ sC w=inner ℝ v w:=by
  simp [sC,dotProduct,PiLp.inner_apply,mul_comm]
lemma XfC {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (p:M) (v w:Base):
    (fderiv ℝ (zaG F p) (zbd p) v) ⬝ᵥ
      (fderiv ℝ (zaG F p) (zbd p) w)=
      inner ℝ (mfderiv pM sM F p (za9.symm v))
        (mfderiv pM sM F p (za9.symm w)):=by
  rw [Zaq hF p]
  exact zeQ _ _
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM Set Bundle Manifold
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
public def zdn (p:M):Base→ M:=
  (extChartAt pM p).symm ∘ za9.symm
lemma zrJ (p:M):
    ContMDiffOn 𝓘(ℝ,Base) pM ∞ (zdn p) (zeA p):=by
  exact (contMDiffOn_extChartAt_symm (I:=pM) (n:=(∞ :ℕ∞ω)) p).comp
    za9.symm.contDiff.contMDiff.contMDiffOn (fun x hx=>hx)
omit [IsManifold pM ∞ M] in
lemma XfB (p:M):zdn p (zbd p)=p:=by
  simp [zdn,zbd]
public def zAk (g:SmoothMetric M) (φ:Base→ M) (x v w:Base):ℝ:=
  g.inner (φ x) (mfderiv 𝓘(ℝ,Base) pM φ x v)
    (mfderiv 𝓘(ℝ,Base) pM φ x w)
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
public def zbP (g:SmoothMetric M) (p:M) (x:Base):zae.Tensor:=
  fun i=>zAk g (zdn p) x
    (zae.zbV i) (zae.zbW i)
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
namespace SR.SM
open SR.WE
public abbrev TwoJet (n:ℕ):=Fin 5→ Ambient n
public def twoJet {n:ℕ} (G:Field n) (p:Base):TwoJet n:=
  ![zaa dx G p,zaa dy G p,zaa dx (zaa dx G) p,
    zaa dx (zaa dy G) p,zaa dy (zaa dy G) p]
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
public structure Domain (V:Set (TwoJet n)):Prop where
  isOpen:IsOpen V
  determinant: ∀ J∈ V,gramDet (J 0) (J 1)≠ 0
  good: ∀ J∈ V,
    zf0 (J 0) (J 1) (J 4) ⬝ᵥ zf0 (J 0) (J 1) (J 4)≠ 0
public def zsR (J:TwoJet n):Fin 8→ ℂ:=
  let X:=J 0
  let Y:=J 1
  let b:=zf0 X Y (J 4)
  ![liftX X Y (X ⬝ᵥ J 2) (Y ⬝ᵥ J 2),liftY X Y (X ⬝ᵥ J 2) (Y ⬝ᵥ J 2),
    liftX X Y (X ⬝ᵥ J 3) (Y ⬝ᵥ J 3),liftY X Y (X ⬝ᵥ J 3) (Y ⬝ᵥ J 3),
    liftX X Y (X ⬝ᵥ J 4) (Y ⬝ᵥ J 4),liftY X Y (X ⬝ᵥ J 4) (Y ⬝ᵥ J 4),
    (zf0 X Y (J 2) ⬝ᵥ b) / (b ⬝ᵥ b),
    (zf0 X Y (J 3) ⬝ᵥ b) / (b ⬝ᵥ b)]
public def zrc (J:TwoJet n):Fin 5→ Ambient n:=
  let X:=J 0
  let Y:=J 1
  let b:=zf0 X Y (J 4)
  ![zf0 X Y (J 2),zf0 X Y (J 3),zgT X Y 1 0,
    zgT X Y 0 1,(b ⬝ᵥ b)⁻¹ • b]
public abbrev Zjw (n:ℕ):=Fin 8 ⊕ (Fin 5 × Fin n)
public def coefficients (J:TwoJet n):Zjw n→ ℂ
  | Sum.inl i=>zsR J i
  | Sum.inr (i,a)=>zrc J i a
lemma ZqQ {J:TwoJet n}
    (hD:gramDet (J 0) (J 1)≠ 0)
    (hb:zf0 (J 0) (J 1) (J 4) ⬝ᵥ zf0 (J 0) (J 1) (J 4)≠ 0):
    ContDiffAt ℝ ∞ zsR J:=by
  have h (i:Fin 5):ContDiffAt ℝ ∞ (fun A:TwoJet n=>A i) J:=contDiffAt_apply ℝ (Ambient n) i J
  have hX (i:Fin 5):=zyT (h 0) (h 1)
    (zd2 (h 0) (h i)) (zd2 (h 1) (h i)) hD
  have hY (i:Fin 5):=zyU (h 0) (h 1)
    (zd2 (h 0) (h i)) (zd2 (h 1) (h i)) hD
  have hn (i:Fin 5):=zv3 (h 0) (h 1) (h i) hD
  have hr (i:Fin 5):=zpS (zd2 (hn i) (hn 4))
    (zd2 (hn 4) (hn 4)) hb
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact hX 2
  · exact hY 2
  · exact hX 3
  · exact hY 3
  · exact hX 4
  · exact hY 4
  · exact hr 2
  · exact hr 3
lemma ZqR {J:TwoJet n}
    (hD:gramDet (J 0) (J 1)≠ 0)
    (hb:zf0 (J 0) (J 1) (J 4) ⬝ᵥ zf0 (J 0) (J 1) (J 4)≠ 0):
    ContDiffAt ℝ ∞ zrc J:=by
  have h (i:Fin 5):ContDiffAt ℝ ∞ (fun A:TwoJet n=>A i) J:=contDiffAt_apply ℝ (Ambient n) i J
  have hn (i:Fin 5):=zv3 (h 0) (h 1) (h i) hD
  have ht (a b:ℂ):=ztF (h 0) (h 1)
    (ux:=fun _=>a) (uy:=fun _=>b) contDiffAt_const contDiffAt_const hD
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact hn 2
  · exact hn 3
  · exact ht 1 0
  · exact ht 0 1
  · exact ((zd2 (hn 4) (hn 4)).fun_inv hb).smul (hn 4)
lemma Domain.zOY {V:Set (TwoJet n)} (h:Domain V):
    ContDiffOn ℝ ∞ coefficients V:=by
  intro J hJ
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_pi.mpr
  intro i
  cases i with
  | inl i=>exact contDiffAt_pi.mp (ZqQ (h.determinant J hJ) (h.good J hJ)) i
  | inr i=>
    exact contDiffAt_pi.mp
      (contDiffAt_pi.mp (ZqR (h.determinant J hJ) (h.good J hJ)) i.1) i.2
end LowJet
lemma Zq0 {n:ℕ} {G:Field n} {U:Set Base} (hU:IsOpen U)
    (hG:ContDiffOn ℝ ∞ G U):ContDiffOn ℝ ∞ (twoJet G) U:=by
  intro p hp
  have h:=(hG p hp).contDiffAt (hU.mem_nhds hp)
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact zeg h dx
  · exact zeg h dy
  · exact zeg (zeg h dx) dx
  · exact zeg (zeg h dy) dx
  · exact zeg (zeg h dy) dy
lemma Xs9 {n:ℕ} {G:Field n} {U:Set Base} {V:Set (TwoJet n)}
    (hU:IsOpen U) (hG:ContDiffOn ℝ ∞ G U) (hV:LowJet.Domain V)
    (hGV:MapsTo (twoJet G) U V):zbD G U:=
  by
  refine ⟨hU,hG,?_,?_⟩
  · intro p hp
    exact hV.determinant (twoJet G p) (hGV hp)
  · intro p hp
    exact hV.good (twoJet G p) (hGV hp)
lemma ZpD {n:ℕ} {U:Set Base}
    (hU:IsOpen U) {Ω K:Set (TwoJet n)} (hΩ:LowJet.Domain Ω)
    (hK:IsCompact K) (hKΩ:K ⊆ Ω) (m:ℕ):
    ∃ D:ℝ,1≤ D∧ ∀ (G:Field n) (s C:ℝ),0 < s→ 1≤ C→
      ContDiffOn ℝ ∞ G U→ MapsTo (twoJet G) U K→
      WB U s m C (twoJet G)→
      zbX G U s m ((m.factorial:ℝ) * D * C ^ m):=by
  obtain ⟨D,hD,hbD⟩:=zvb hU.uniqueDiffOn hΩ.isOpen.uniqueDiffOn
    hK hKΩ hΩ.zOY m
  refine ⟨D,hD,?_⟩
  intro G s C hs hC hG hGK hb
  have ht:=Zq0 hU hG
  have hGΩ:MapsTo (twoJet G) U Ω:=fun p hp=>hKΩ (hGK hp)
  have hc:=hbD (twoJet G) s C hs hC ht hGK hb
  have hsm:ContDiffOn ℝ ∞ (LowJet.coefficients ∘ twoJet G) U:=
    hΩ.zOY.comp ht hGΩ
  have hn:0≤ (m.factorial:ℝ) * D * C ^ m:=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hD))
      (pow_nonneg (zero_le_one.trans hC) _)
  have hscalar (i:Fin 8):=hc.component hU.uniqueDiffOn hs.le hn hsm (Sum.inl i)
  have hvector (i:Fin 5):WB U s m ((m.factorial:ℝ) * D * C ^ m)
      (fun p=>LowJet.zrc (twoJet G p) i):=by
    apply WB.pi hU.uniqueDiffOn hs hn
    · intro a
      exact contDiffOn_pi.mp hsm (Sum.inr (i,a))
    · intro a
      exact hc.component hU.uniqueDiffOn hs.le hn hsm (Sum.inr (i,a))
  exact ⟨⟨⟨hscalar 0,hscalar 1,hscalar 2,hscalar 3,hscalar 4,hscalar 5,
    hscalar 6,hscalar 7⟩,hvector 0,hvector 1⟩,hvector 2,hvector 3,hvector 4⟩
end SR.SM
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.RM
open SR.SM
open SR.WE
public abbrev zeL:=Fin 5→ RVec 4
public def zbY (F:RField 4) (p:Base):zeL:=
  ![zaa dx F p,zaa dy F p,zaa dx (zaa dx F) p,
    zaa dx (zaa dy F) p,zaa dy (zaa dy F) p]
public def ZF5 (J:zeL):RVec 4:=
  NF.zkh (J 0) (J 1) (zaQ (J 0) (J 1) (J 4))
public structure zyu (Ω:Set zeL):Prop where
  isOpen:IsOpen Ω
  determinant: ∀ J∈ Ω,NF.gramDet (J 0) (J 1)≠ 0
  good: ∀ J∈ Ω,zaQ (J 0) (J 1) (J 4)≠ 0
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
lemma zyu.zxQ {Ω:Set zeL} (hΩ:zyu Ω):
    ContDiffOn ℝ ∞ ZF5 Ω:=by
  intro J hJ
  have hslot (i:Fin 5):ContDiffAt ℝ ∞ (fun K:zeL=>K i) J:=
    (ContinuousLinearMap.proj i:zeL→L[ℝ] RVec 4).contDiff.contDiffAt
  have hb:=zgI (hslot 0) (hslot 1) (hslot 4) (hΩ.determinant J hJ)
  have hn:=zgb (J 0) (J 1) (J 4) (hΩ.determinant J hJ)
  exact (NF.zy0 (hslot 0) (hslot 1) hb
    (hΩ.determinant J hJ) (hΩ.good J hJ) hn.1 hn.2).contDiffWithinAt
lemma zrG {F:RField 4} (hF:ContDiff ℝ ∞ F):ContDiff ℝ ∞ (zbY F):=by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact zbK hF dx
  · exact zbK hF dy
  · exact zbK (zbK hF dx) dx
  · exact zbK (zbK hF dy) dx
  · exact zbK (zbK hF dy) dy
lemma ZoT {U:Set Base} (hU:IsOpen U) {Ω K:Set zeL}
    (hΩ:zyu Ω) (hK:IsCompact K) (hKΩ:K ⊆ Ω) (m:ℕ):
    ∃ D:ℝ,1≤ D∧ ∀ (F:RField 4) (s C:ℝ),0 < s→ 1≤ C→
      ContDiff ℝ ∞ F→ MapsTo (zbY F) U K→ WB U s m C (zbY F)→
      WB U s m ((m.factorial:ℝ) * D * C ^ m) (zdb F):=by
  obtain ⟨D,hD,hbD⟩:=zvb hU.uniqueDiffOn hΩ.isOpen.uniqueDiffOn
    hK hKΩ hΩ.zxQ m
  refine ⟨D,hD,?_⟩
  intro F s C hs hC hF hFK hb
  exact hbD (zbY F) s C hs hC (zrG hF).contDiffOn hFK hb
end SR.RM
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.zai
open SR.SM SR.RM
open Set Polynomial
public def zaF {n:ℕ} (B:Fin 3→ RVec n) (v:Base):RVec n:=
  v.1 ^ 2 • B 0 + (2 * v.1 * v.2) • B 1 + v.2 ^ 2 • B 2
public def Good {n:ℕ} (B:Fin 3→ RVec n) (ξ:Base):Prop:=
  ξ≠ 0∧zaF B (-ξ.2,ξ.1)≠ 0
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
lemma Xc7 {n:ℕ} {B:Fin 3→ RVec n} (hB:B≠ 0)
    {a₀ a₁ a₂ b₀ b₁ b₂:ℝ} (h₀:a₀ < b₀) (h₁:a₁ < b₁) (h₂:a₂ < b₂):
    ∃ t₀∈ Ioo a₀ b₀,∃ t₁∈ Ioo a₁ b₁,∃ t₂∈ Ioo a₂ b₂,
      zaF B (-t₀,1)≠ 0∧zaF B (-t₁,1)≠ 0∧
      zaF B (-t₂,1)≠ 0∧
      zaF B (-((t₀ + 2*t₁)/3),1)≠ 0∧
      zaF B (-(2*t₁-t₀),1)≠ 0∧
      zaF B (-((t₀ + 4*t₂)/5),1)≠ 0∧
      zaF B (-((4*t₂-t₀)/3),1)≠ 0∧
      zaF B (-((t₁ + 2*t₂)/3),1)≠ 0∧
      zaF B (-(2*t₂-t₁),1)≠ 0:=by
  exact zSa (zW3 hB) h₀ h₁ h₂
end SR.zai
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.zai
open SR.SM SR.RM SR.zae
open Set
public def zdC (ξ:Base):zae.Tensor:= ![ξ.1 ^ 2,ξ.1 * ξ.2,ξ.2 ^ 2]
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
end SR.zai
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.zai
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
end SR.zai
namespace SR.zai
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
end SR.zai
namespace SR.zai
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
lemma XyW {X:Type*} [TopologicalSpace X] {n:ℕ}
    {B:X→ Fin 3→ RVec n} {H₀:X→ zae.Tensor} (hB:Continuous B)
    (hH:Continuous H₀) (p:X) (hpB:B p≠ 0)
    (hpH:0 < H₀ p 0) (hpdet:0 < H₀ p 0 * H₀ p 2 - (H₀ p 1)^2):
    ∃ (ξ:Fin 3→ Base) (Q:Fin 3→ zae.Tensor→L[ℝ] ℝ) (U:Set X),
      IsOpen U∧p∈ U∧
      (∀ H,∑ i:Fin 3,Q i H • zdC (ξ i)=H)∧
      (∀ x∈ U,(∀ i,0 < Q i (H₀ x))∧(∀ i,Good (B x) (ξ i))∧
        (∀ i j,i≠ j→ Good (B x) (ξ i + ξ j)∧Good (B x) (ξ i - ξ j))):=by
  obtain ⟨ξ,Q,hdec,hpos,hgood,hcross⟩:=zuP hpB hpH hpdet
  let U:Set X:={x | (∀ i,0 < Q i (H₀ x))∧(∀ i,Good (B x) (ξ i))∧
    (∀ i j,i≠ j→ Good (B x) (ξ i + ξ j)∧Good (B x) (ξ i - ξ j))}
  have hU:IsOpen U:=by
    apply IsOpen.and
    · simp only [ofPred_forall]
      apply isOpen_iInter_of_finite
      intro i
      exact isOpen_lt continuous_const ((Q i).continuous.comp hH)
    apply IsOpen.and
    · simp only [ofPred_forall]
      apply isOpen_iInter_of_finite
      intro i
      exact zz0 hB continuous_const
    simp only [ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    apply isOpen_iInter_of_finite
    intro hij
    exact (zz0 hB continuous_const).and (zz0 hB continuous_const)
  exact ⟨ξ,Q,U,hU,⟨hpos,hgood,hcross⟩,hdec,fun _ hx=>hx⟩
end SR.zai
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.RM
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
end SR.RM
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.RM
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
lemma zpI (v:Base):v=v.1 • dx + v.2 • dy:=by ext <;> simp [dx,dy]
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
lemma zv9 {n:ℕ} {F:RField n} (hF:ContDiff ℝ ∞ F)
    (e:Base→L[ℝ] Base) (v p:Base):
    zaa v (F ∘ e) p=zaa (e v) F (e p):=by
  simp only [zaa,fderiv_comp p (hF.differentiable (by simp) _) e.differentiableAt,
    e.fderiv,ContinuousLinearMap.comp_apply]
lemma ZQs {n:ℕ} {F:RField n} (hF:ContDiff ℝ ∞ F)
    (e:Base→L[ℝ] Base) (v w p:Base):
    zaa v (zaa w (F ∘ e)) p=
      zaa (e v) (zaa (e w) F) (e p):=by
  have he:zaa w (F ∘ e)=(zaa (e w) F) ∘ e:=by
    funext q; exact zv9 hF e w q
  rw [he,zv9 (zbK hF (e w))]
public def zaf (F:RField 4) (v w:Base) (p:Base):RVec 4:=
  zaQ (zaa dx F p) (zaa dy F p) (zaa v (zaa w F) p)
public def zak (F:RField 4) (p:Base):Fin 3→ RVec 4:=
  ![zaf F dx dx p,zaf F dx dy p,zaf F dy dy p]
lemma zsP {F:RField 4} (hF:ContDiff ℝ ∞ F) (v p:Base):
    zaf F v v p=zaF (zak F p) v:=by
  unfold zaf
  rw [ZQt hF]
  have hlin:=zmh (zaa dx F p) (zaa dy F p)
  rw [hlin.map_add,hlin.map_add,hlin.map_smul,hlin.map_smul,hlin.map_smul]
  simp [zaF,zak,zaf]
lemma ZAe {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (e:Base→L[ℝ] Base) (p:Base):
    NF.gramDet (zaa dx (F ∘ e) p) (zaa dy (F ∘ e) p)=
    ((e dx).1 * (e dy).2 - (e dx).2 * (e dy).1)^2 *
      NF.gramDet (zaa dx F (e p)) (zaa dy F (e p)):=by
  rw [zv9 hF,zv9 hF,
    zh1 F (e dx),zh1 F (e dy),zuc]
lemma ZNG {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (e:Base→L[ℝ] Base) (v w p:Base)
    (hD:NF.gramDet (zaa dx F (e p)) (zaa dy F (e p))≠ 0)
    (hdet:(e dx).1 * (e dy).2 - (e dx).2 * (e dy).1≠ 0):
    zaf (F ∘ e) v w p=zaf F (e v) (e w) (e p):=by
  unfold zaf
  rw [zv9 hF,zv9 hF,ZQs hF,
    zh1 F (e dx),zh1 F (e dy),Zd3]
  · exact hD
  · exact hdet
end SR.RM
namespace SR.RM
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
end SR.RM
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.RM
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
lemma Xlw (A:Base→L[ℝ] RVec 4):
    NF.gramDet (A dx) (A dy)≠ 0↔Function.Injective A:=
  ⟨zmP A,zfX A⟩
end SR.RM
namespace SR.RM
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
end SR.RM
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.zai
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
end SR.zai
namespace SR.RM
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
end SR.RM
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.zai
open Set Function
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {M:Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M]
  {ι:Type*} [Fintype ι]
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
end SR.zai
namespace SR.zai
open Set Function
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {M:Type*} [TopologicalSpace M]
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
end SR.zai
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
variable [T2Space M] [CompactSpace M]
lemma Zwf {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (hImm: ∀ p,Function.Injective (mfderiv pM sM F p))
    (hB: ∀ p,∃ v w:Base,
      zaf (zaG F p) v w (zbd p)≠ 0)
    (H:M→ Base→ zae.Tensor)
    (hH: ∀ p,ContinuousAt (H p) (zbd p))
    (hH0: ∀ p,0 < H p (zbd p) 0)
    (hHdet: ∀ p,0 < H p (zbd p) 0 * H p (zbd p) 2 -
      (H p (zbd p) 1)^2):
    ∃ (P: ∀ p,zpC F (H p) p) (t:Finset M) (ψ:t→ M→ ℝ),
      (∀ i,ContMDiff pM 𝓘(ℝ) ∞ (ψ i))∧
      (∀ i,tsupport (ψ i) ⊆ (P i).V)∧
      (∀ i,HasCompactSupport (ψ i))∧
      (∀ i p,0≤ ψ i p)∧(∀ p,∑ i,(ψ i p)^2=1):=by
  classical
  let P: ∀ p,zpC F (H p) p:=fun p=>
    Classical.choice (zWw hF p (hImm p) (hB p) (hH p) (hH0 p) (hHdet p))
  obtain ⟨t,ψ,hψ⟩:=zwr (E:=Plane)
    (fun p=>(P p).V) (fun p=>(P p).openV) (fun p=>(P p).centerV)
  exact ⟨P,t,ψ,hψ⟩
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM zai Set Bundle Manifold
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [CompactSpace M]
lemma XjM (g:SmoothMetric M) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (hImm: ∀ p,Function.Injective (mfderiv pM sM F p))
    (hB: ∀ p,∃ v w:Base,
      zaf (zaG F p) v w (zbd p)≠ 0):
    ∃ (P: ∀ p,zpC F (zbP g p) p)
        (t:Finset M) (ψ:t→ M→ ℝ),
      (∀ i,ContMDiff pM 𝓘(ℝ) ∞ (ψ i))∧
      (∀ i,tsupport (ψ i) ⊆ (P i).V)∧
      (∀ i,HasCompactSupport (ψ i))∧
      (∀ i p,0≤ ψ i p)∧(∀ p,∑ i,(ψ i p)^2=1):=by
  exact Zwf hF hImm hB (zbP g)
    (zDq g)
    (fun p=>(zrK g p).1)
    (fun p=>(zrK g p).2)
end SR
namespace SR
open Set zai SM RM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [CompactSpace M]
public def ziE (p:M):M→ Base:=za9 ∘ chartAt Plane p
public def zbv (p:M) (ψ:M→ ℝ):Set Base:=ziE p '' tsupport ψ
omit [IsManifold pM ∞ M] [T2Space M] [CompactSpace M] in
lemma zRX (p:M):
    ContinuousOn (ziE p) (chartAt Plane p).source:=
  za9.continuous.comp_continuousOn (chartAt Plane p).continuousOn
omit [IsManifold pM ∞ M] [T2Space M] [CompactSpace M] in
lemma zIF (p:M):ziE p p=zbd p:=by
  simp [ziE,zbd,pM]
lemma Zwh:
    ∃ (t:Finset M) (r:t→ ℝ) (ψ:t→ M→ ℝ),
      (∀ i:t,0 < r i)∧
      (∀ i:t,Metric.closedBall (zbd (i:M)) (r i) ⊆ zeA (i:M))∧
      (∀ i:t,ContMDiff pM 𝓘(ℝ) ∞ (ψ i))∧
      (∀ i:t,HasCompactSupport (ψ i))∧
      (∀ i:t,tsupport (ψ i) ⊆ (chartAt Plane (i:M)).source)∧
      (∀ i:t,IsCompact (zbv (i:M) (ψ i)))∧
      (∀ i:t,zbv (i:M) (ψ i) ⊆ Metric.ball (zbd (i:M)) (r i/2))∧
      (∀ (i:t) p,0≤ ψ i p)∧(∀ p,∑ i,(ψ i p)^2=1):=by
  classical
  have hrad (p:M): ∃ r:ℝ,0 < r∧
      Metric.closedBall (zbd p) r ⊆ zeA p:=by
    obtain ⟨R,hR,hball⟩:=Metric.isOpen_iff.mp (zhJ p)
      (zbd p) (zzb p)
    refine ⟨R/2,half_pos hR,fun x hx=>hball ?_⟩
    exact lt_of_le_of_lt hx (half_lt_self hR)
  choose r hr hdomain using hrad
  let V (p:M):Set M:=(chartAt Plane p).source ∩
    ziE p ⁻¹' Metric.ball (zbd p) (r p/2)
  have hV (p:M):IsOpen (V p):=
    (chartAt Plane p).isOpen_inter_preimage
      (Metric.isOpen_ball.preimage za9.continuous)
  have hpV (p:M):p∈ V p:=by
    refine ⟨mem_chart_source Plane p,?_⟩
    change dist (ziE p p) (zbd p) < r p/2
    rw [zIF,dist_self]
    exact half_pos (hr p)
  obtain ⟨t,ψ,hsmooth,hsupport,hcompact,hnonneg,hsquares⟩:=
    zwr (E:=Plane) V hV hpV
  refine ⟨t,fun i=>r i,ψ,fun i=>hr i,fun i=>hdomain i,hsmooth,hcompact,?_,?_,?_,hnonneg,hsquares⟩
  · exact fun i x hx=>(hsupport i hx).1
  · intro i
    exact (hcompact i).image_of_continuousOn ((zRX (i:M)).mono
      (fun x hx=>(hsupport i hx).1))
  · intro i x hx
    obtain ⟨q,hq,rfl⟩:=hx
    exact (hsupport i hq).2
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open Set Function Filter zai SM RM zbj
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [CompactSpace M]
omit [T2Space M] [CompactSpace M] in
lemma ZmE (p:M):
    ContMDiffOn pM 𝓘(ℝ,SM.Base) ∞ (ziE p) (chartAt Plane p).source:=
  za9.contDiff.contMDiff.comp_contMDiffOn contMDiffOn_chart
public def zds (p:M) (ψ:M→ ℝ) (s:Finset Index) (h:ℝ) (a:Index):M→ ℝ:=
  fun q=>ψ q * zd4 s h a (ziE p q)
omit [IsManifold pM ∞ M] [T2Space M] [CompactSpace M] in
lemma zj8 (p:M) (ψ:M→ ℝ) (s:Finset Index) (h:ℝ) (a:Index):
    tsupport (zds p ψ s h a) ⊆ tsupport ψ:=tsupport_mul_subset_left
omit [T2Space M] [CompactSpace M] in
lemma ZOc (p:M) {ψ:M→ ℝ} (hψ:ContMDiff pM 𝓘(ℝ) ∞ ψ)
    (hsource:tsupport ψ ⊆ (chartAt Plane p).source)
    {s:Finset Index} {h:ℝ} (hh:0 < h)
    (hcover:zbv p ψ ⊆ zcN s h) (a:Index):
    ContMDiff pM 𝓘(ℝ) ∞ (zds p ψ s h a):=by
  apply contMDiff_of_tsupport
  intro q hq
  have hqψ:=zj8 p ψ s h a hq
  have hqc:ziE p q∈ zcN s h:=hcover ⟨q,hqψ,rfl⟩
  have hc:=(ZmE p q (hsource hqψ)).contMDiffAt
    ((chartAt Plane p).open_source.mem_nhds (hsource hqψ))
  have hn:=(zFb hh (fun x hx=>znO s h hx) a
    (ziE p q) hqc).contDiffAt ((zDD s h).mem_nhds hqc)
  exact (hψ q).mul (hn.contMDiffAt.comp q hc)
omit [IsManifold pM ∞ M] [T2Space M] [CompactSpace M] in
lemma Zeo (p:M) (ψ:M→ ℝ) (s:Finset Index) (h:ℝ) (a:Index)
    (hψ:HasCompactSupport ψ):HasCompactSupport (zds p ψ s h a):=
  hψ.of_isClosed_subset (isClosed_tsupport _) (zj8 p ψ s h a)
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
omit [IsManifold pM ∞ M] [T2Space M] [CompactSpace M] in
lemma ZOd (p:M) (ψ:M→ ℝ) {s:Finset Index} {h:ℝ}
    (hh:0 < h) (hcover:zbv p ψ ⊆ zcN s h) (q:M):
    ∑ a∈ s,(zds p ψ s h a q)^2=(ψ q)^2:=by
  by_cases hq:ψ q=0
  · simp [zds,hq]
  · have hqc:=hcover ⟨q,subset_closure hq,rfl⟩
    have hsum:=zMF (s:=s) (h:=h) (x:=ziE p q)
      (zero_lt_one.trans_le (zBH hh (znO s h hqc)))
    simp only [zds,mul_pow,← Finset.mul_sum,hsum,mul_one]
omit [T2Space M] [CompactSpace M] in
lemma zXX {ι:Type*} [Fintype ι]
    (p:ι→ M) (ψ:ι→ M→ ℝ) (hsmooth: ∀ i,ContMDiff pM 𝓘(ℝ) ∞ (ψ i))
    (hsource: ∀ i,tsupport (ψ i) ⊆ (chartAt Plane (p i)).source)
    (hcompact: ∀ i,HasCompactSupport (ψ i))
    (hsquares: ∀ q,∑ i,(ψ i q)^2=1)
    (s:ι→ Finset Index) (h:ℝ) (hh:0 < h)
    (hcover: ∀ i,zbv (p i) (ψ i) ⊆ zcN (s i) h):
    (∀ i a,ContMDiff pM 𝓘(ℝ) ∞ (zds (p i) (ψ i) (s i) h a))∧
    (∀ i a,HasCompactSupport (zds (p i) (ψ i) (s i) h a))∧
    (∀ i a,tsupport (zds (p i) (ψ i) (s i) h a) ⊆ tsupport (ψ i) ∩
      ziE (p i) ⁻¹' tsupport (zd4 (s i) h a))∧
    (∀ q,∑ i,∑ a∈ s i,(zds (p i) (ψ i) (s i) h a q)^2=1):=by
  refine ⟨fun i a=>ZOc (p i) (hsmooth i) (hsource i) hh (hcover i) a,
    fun i a=>Zeo (p i) (ψ i) (s i) h a (hcompact i),?_,?_⟩
  · exact fun i a q hq=>⟨zj8 (p i) (ψ i) (s i) h a hq,
      zqL (p i) (hsource i) (s i) h a hq⟩
  · intro q
    simp_rw [ZOd _ _ hh (hcover _) q]
    exact hsquares q
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open Set zai SM RM zbj
lemma zgo {ι:Type*} [Fintype ι] (v:ι→ ℝ) (hv: ∀ i,0 < v i):
    ∃ z:ℝ,0 < z∧z≤ 1∧ ∀ i,z≤ v i:=by
  classical
  let s:Finset ℝ:=insert 1 (Finset.univ.image v)
  have hs:s.Nonempty:=⟨1,Finset.mem_insert_self _ _⟩
  refine ⟨s.min' hs,?_,Finset.min'_le s 1 (Finset.mem_insert_self _ _),?_⟩
  · have hm:=s.min'_mem hs
    simp only [s,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and] at hm
    rcases hm with he | ⟨i,hi⟩
    · rw [he]; norm_num
    · rw [← hi]; exact hv i
  · intro i
    exact Finset.min'_le s (v i) (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [CompactSpace M]
lemma XiB:
    ∃ (t:Finset M) (r:t→ ℝ) (ψ:t→ M→ ℝ),
    ∃ z₀ D:ℝ,∃ J:ℕ→ ℝ,
      0 < z₀∧z₀≤ 1∧0 < D∧(∀ j,1≤ J j)∧
      (∀ i:t,0 < r i)∧
      (∀ i:t,Metric.closedBall (zbd (i:M)) (r i) ⊆ zeA (i:M))∧
      (∀ i:t,ContMDiff pM 𝓘(ℝ) ∞ (ψ i))∧
      (∀ z:ℝ,0 < z→ z≤ z₀→ ∃ s:t→ Finset Index,
        (∑ i,((s i).card:ℝ))≤ D/z^12∧
        (∀ i:t,zbv (i:M) (ψ i) ⊆ zcN (s i) (z^6))∧
        (∀ i:t,zcN (s i) (z^6) ⊆ Metric.ball (zbd (i:M)) (r i))∧
        (∀ (i:t) a,ContMDiff pM 𝓘(ℝ) ∞ (zds (i:M) (ψ i) (s i) (z^6) a))∧
        (∀ (i:t) a,HasCompactSupport (zds (i:M) (ψ i) (s i) (z^6) a))∧
        (∀ (i:t) a,tsupport (zds (i:M) (ψ i) (s i) (z^6) a) ⊆ tsupport (ψ i) ∩
          ziE (i:M) ⁻¹' tsupport (zd4 (s i) (z^6) a))∧
        (∀ (i:t) a j x,x∈ zcN (s i) (z^6)→
          ‖iteratedFDeriv ℝ j (zd4 (s i) (z^6) a) x‖ ≤ J j/z^(6*j))∧
        (∀ q,∑ i,∑ a∈ s i,(zds (i:M) (ψ i) (s i) (z^6) a q)^2=1)):=by
  classical
  obtain ⟨t,r,ψ,hr,hdomain,hψ,hcompact,hsource,hK,hKsub,hnonneg,hsquares⟩:=
    Zwh (M:=M)
  have hlocal (i:t):=zJe (hK i)
    (Metric.isOpen_ball (x:=zbd (i:M)) (ε:=r i))
    ((hKsub i).trans (Metric.ball_subset_ball (show r i/2≤ r i by linarith [hr i])))
  choose zi Di Ji hzi hzi1 hDi hJi hpart using hlocal
  obtain ⟨z₀,hz₀,hz₀1,hzi0⟩:=zgo zi hzi
  let D:ℝ:=1 + ∑ i,Di i
  let J (j:ℕ):ℝ:=1 + ∑ i,Ji i j
  have hD:0 < D:=by
    have hh:0≤ ∑ i,Di i:=Finset.sum_nonneg (fun i _=>(hDi i).le)
    change 0 < 1 + ∑ i,Di i
    linarith
  have hJ (j:ℕ):1≤ J j:=by
    have hh:0≤ ∑ i,Ji i j:=Finset.sum_nonneg (fun i _=>zero_le_one.trans (hJi i j))
    change 1≤ 1 + ∑ i,Ji i j
    linarith
  refine ⟨t,r,ψ,z₀,D,J,hz₀,hz₀1,hD,hJ,hr,hdomain,hψ,?_⟩
  intro z hz hzsmall
  have hd (i:t):=hpart i z hz (hzsmall.trans (hzi0 i))
  choose s hcard hopen hinner houter hsub hsmooth hderiv hsum hsupp using hd
  obtain ⟨hsm,hcomp,hsp,hsq⟩:=zXX (fun i:t=>(i:M)) ψ
    hψ hsource hcompact hsquares s (z^6) (pow_pos hz _) hinner
  refine ⟨s,?_,hinner,houter,hsm,hcomp,hsp,?_,hsq⟩
  · calc
      (∑ i,((s i).card:ℝ))≤ ∑ i,Di i / z^12:=Finset.sum_le_sum (fun i _=>hcard i)
      _=(∑ i,Di i)/z^12:=(Finset.sum_div _ _ _).symm
      _≤ D/z^12:=div_le_div_of_nonneg_right (by dsimp [D]; linarith) (pow_pos hz _).le
  · intro i a j x hx
    apply (hderiv i a j x hx).trans
    apply div_le_div_of_nonneg_right _ (pow_pos hz _).le
    have hi:Ji i j≤ ∑ k,Ji k j:=Finset.single_le_sum
      (fun k _=>zero_le_one.trans (hJi k j)) (Finset.mem_univ i)
    change Ji i j≤ 1 + ∑ k,Ji k j
    linarith
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.RM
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
end SR.RM
namespace SR.RM
open SM zai
public def zbJ (A:Base→L[ℝ] Base):ℝ:=
  (A dx).1*(A dy).2-(A dx).2*(A dy).1
public def zc6 (A:Base→L[ℝ] Base) (ξ:Base):Base:=
  (ξ.1*(A dx).1+ξ.2*(A dx).2,ξ.1*(A dy).1+ξ.2*(A dy).2)
lemma zEP (A:Base→L[ℝ] Base) (v:Base):
    A v=v.1 • A dx + v.2 • A dy:=by
  calc A v=A (v.1 • dx + v.2 • dy):=congrArg A (zpI v)
       _=_:=by simp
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
end SR.RM
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.RM
open SM zai Set Filter
lemma zza (A B:Base→L[ℝ] Base):
    zbJ (A.comp B)=zbJ A * zbJ B:=by
  simp only [zbJ,ContinuousLinearMap.comp_apply]
  rw [zEP A (B dx),zEP A (B dy)]
  simp
  ring
lemma zJH:zbJ (ContinuousLinearMap.id ℝ Base)=1:=by
  simp [zbJ,dx,dy]
lemma Zrc:Continuous zbJ:=by
  unfold zbJ
  fun_prop
lemma zkz {φ ψ:Base→ Base} {U V:Set Base}
    (hU:IsOpen U) (hV:IsOpen V) (hφ:ContDiffOn ℝ ∞ φ U)
    (hψ:ContDiffOn ℝ ∞ ψ V) (hmap:MapsTo φ U V)
    (hinv:EqOn (ψ ∘ φ) id U) {p:Base} (hp:p∈ U):
    zbJ (fderiv ℝ φ p)≠ 0:=by
  have hφp:=((hφ p hp).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have hψp:=((hψ (φ p) (hmap hp)).contDiffAt (hV.mem_nhds (hmap hp))).differentiableAt (by simp)
  have he:ψ ∘ φ=ᶠ[𝓝 p] id:=by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact hinv hq
  have hcomp:(fderiv ℝ ψ (φ p)).comp (fderiv ℝ φ p)=ContinuousLinearMap.id ℝ Base:=by
    rw [← fderiv_comp p hψp hφp,he.fderiv_eq,fderiv_id]
  have hdet:=congrArg zbJ hcomp
  rw [zza,zJH] at hdet
  intro hz
  simp [hz] at hdet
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
end SR.RM
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM zai Set Filter
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
public def ccV (p:M):OpenPartialHomeomorph M SM.Base:=
  (chartAt Plane p).trans za9.toHomeomorph.toOpenPartialHomeomorph
lemma zcD (p:M):
    (ccV p).source=(chartAt Plane p).source:=by
  simp [ccV]
lemma zzd (p q:M):ccV p q=ziE p q:=rfl
lemma zoP (p:M) (x:SM.Base):
    (ccV p).symm x=zdn p x:=by
  simp [ccV,zdn,pM]
lemma zjr (p:M):
    (ccV p).target=zeA p:=by
  simp [ccV,zeA,pM]
variable [IsManifold pM ∞ M]
lemma zoO (p:M):
    ContMDiffOn pM 𝓘(ℝ,SM.Base) ∞ (ccV p) (ccV p).source:=by
  rw [zcD]
  exact za9.contDiff.contMDiff.comp_contMDiffOn contMDiffOn_chart
lemma zJJ (p:M):
    ContMDiffOn 𝓘(ℝ,SM.Base) pM ∞ (ccV p).symm (ccV p).target:=by
  have he:((ccV p).symm:SM.Base→ M)=zdn p:=by
    funext x; exact zoP p x
  rw [he,zjr]
  exact zrJ p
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
namespace SR.SM
open SR.WE
lemma ZFH (j:ℕ) (z:ℂ):
    ‖iteratedFDeriv ℝ j Complex.exp z‖ =‖Complex.exp z‖ :=by
  have h:ContDiffAt ℂ (j:ℕ∞ω) Complex.exp z:=Complex.contDiff_exp.contDiffAt
  rw [← h.restrictScalars_iteratedFDeriv (𝕜:=ℝ)]
  simp only [Function.comp_apply,ContinuousMultilinearMap.norm_restrictScalars,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_eq_iterate,Complex.iter_deriv_exp]
lemma ZFY (τ:ℝ) (p:Base):‖zic τ p‖ =1:=by
  have he:Complex.I / (τ:ℂ) * (p.1:ℂ)=((p.1 / τ:ℝ):ℂ) * Complex.I:=by
    push_cast
    ring
  unfold zic
  rw [he]
  exact Complex.norm_exp_ofReal_mul_I (p.1 / τ)
lemma zT4 (τ:ℝ):ContDiff ℝ ∞ (zic τ):=by
  have hL:ContDiff ℝ ∞ (fun p:Base=>(Complex.I / (τ:ℂ)) * (p.1:ℂ)):=
    contDiff_const.mul (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).contDiff
  exact hL.cexp
lemma ZX6 {U:Set Base} (hU:IsOpen U) {τ:ℝ} (hτ:0 < τ) (m:ℕ):
    WB U τ m 1 (zic τ):=by
  let L:Base→L[ℝ] ℂ:=(Complex.I / (τ:ℂ)) •
    (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))
  have hL:‖L‖ ≤ τ⁻¹:=by
    apply L.opNorm_le_bound (inv_nonneg.mpr hτ.le)
    intro p
    change ‖Complex.I / (τ:ℂ) * (p.1:ℂ)‖ ≤ _
    simp only [norm_mul,norm_div,Complex.norm_I,Complex.norm_real,Real.norm_of_nonneg hτ.le,
      one_div]
    exact mul_le_mul_of_nonneg_left (norm_fst_le p) (inv_nonneg.mpr hτ.le)
  intro j hj p hp
  rw [iteratedFDerivWithin_of_isOpen j hU hp]
  have he:zic τ=Complex.exp ∘ L:=rfl
  rw [he,L.iteratedFDeriv_comp_right (Complex.contDiff_exp (𝕜:=ℝ) (n:= ∞)) p
    (by exact_mod_cast (le_top:(j:ℕ∞)≤ ⊤))]
  have hh:=(iteratedFDeriv ℝ j Complex.exp (L p)).norm_compContinuousLinearMap_le
    (fun _:Fin j=>L)
  have hnorm:‖iteratedFDeriv ℝ j Complex.exp (L p)‖ =1:=by
    rw [ZFH]
    exact ZFY τ p
  rw [hnorm] at hh
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,one_mul] at hh
  calc
    _≤ τ ^ j * ‖L‖ ^ j:=mul_le_mul_of_nonneg_left hh (pow_nonneg hτ.le _)
    _≤ τ ^ j * (τ⁻¹) ^ j:=by gcongr
    _=1:=by rw [← mul_pow,mul_inv_cancel₀ hτ.ne',one_pow]
lemma zJA {n:ℕ} {U:Set Base} {Z:Field n}
    (hZ:ContDiffOn ℝ ∞ Z U) (τ:ℝ):ContDiffOn ℝ ∞ (oscillate τ Z) U:=
  (zT4 τ).contDiffOn.smul hZ
lemma ZXM {n:ℕ} {U:Set Base} (hU:IsOpen U)
    {τ s C:ℝ} {m:ℕ} {Z:Field n} (hτ:0 < τ) (hτs:τ≤ s)
    (hC:0≤ C) (hZ:ContDiffOn ℝ ∞ Z U) (hb:WB U s m C Z):
    WB U τ m (2 ^ m * C) (oscillate τ Z):=by
  have hs:0≤ s:=hτ.le.trans hτs
  have hz:=hb.zdg hτ.le hτs
  apply WB.pi hU.uniqueDiffOn hτ (by positivity)
  · intro i
    exact contDiffOn_pi.mp (zJA hZ τ) i
  · intro i
    have hh:=(ZX6 hU hτ m).mul hU.uniqueDiffOn hτ.le (by norm_num) hC
      (zT4 τ).contDiffOn (contDiffOn_pi.mp hZ i)
      (hz.component hU.uniqueDiffOn hτ.le hC hZ i)
    simpa only [mul_one,oscillate,Pi.smul_apply,smul_eq_mul] using hh
end SR.SM
namespace SR.SM
open SR.WE
public def zll (n m:ℕ) (K:ℝ):ℕ→ ℝ
  | 0=>zb7 n m K
  | q + 1=>zll n m K q +
      zb7 n m K * zck n (m + 1 + q) K ^ (q + 1)
lemma zzI (n m q:ℕ) {K:ℝ} (hK:0≤ K):
    0≤ zll n m K q:=by
  induction q with
  | zero=>exact zh2 _ _ hK
  | succ q ih=>exact add_nonneg ih (mul_nonneg (zh2 _ _ hK)
      (pow_nonneg (zf7 _ _ hK) _))
lemma ZXJ {n:ℕ} {τ:ℝ} (hτ:0 < τ)
    {G V:Field n} (hG:ContDiff ℝ ∞ G) {U:Set Base} (h:zbD G U)
    {s K C:ℝ} {f:Tensor} (hs:0 < s) (hτs:τ≤ s) (hs1:s≤ 1)
    (hK:0≤ K) (hC:0≤ C) (hf:ContDiffOn ℝ ∞ f U)
    (hVsm:ContDiffOn ℝ ∞ V U)
    (hX: ∀ p∈ U,zaa dx G p ⬝ᵥ V p=0)
    (hY: ∀ p∈ U,zaa dy G p ⬝ᵥ V p=0)
    (hV: ∀ p∈ U,zbQ G p ⬝ᵥ V p=0) (q m:ℕ)
    (hc:zbX G U s (m + q + 1) K)
    (hb:WB U s (m + q + 1) C f)
    (hbV:WB U s (m + q + 1) C V):
    WB U s m (zll n m K q * C)
      (zbR τ G V f q):=by
  induction q with
  | zero=>
    simpa only [Nat.add_zero,zll,zbR] using
      zCa hτ h hs hτs hs1 hK hC hc hf hVsm hb hbV
  | succ q ih=>
    have hi:=ih (hc.zaH (by omega)) (hb.zaH (by omega))
      (hbV.zaH (by omega))
    have hm:m + 1 + q + 1=m + (q + 1) + 1:=by omega
    have hce:zbX G U s (m + 1 + q + 1) K:=hm ▸ hc
    have hbe:WB U s (m + 1 + q + 1) C f:=hm ▸ hb
    have hbVe:WB U s (m + 1 + q + 1) C V:=hm ▸ hbV
    have hr:=zCc hτ hG h hs hs1 hK hC hf hVsm
      hX hY hV q (m + 1) hce.tozpB hbe hbVe
    have hrsm:=zy4 τ h (zgZ τ h hVsm hf q) hf
    have hn:0≤ zck n (m + 1 + q) K ^ (q + 1) * (τ / s) ^ (q + 1) * C:=
      mul_nonneg (mul_nonneg (pow_nonneg (zf7 _ _ hK) _)
        (pow_nonneg (div_nonneg hτ.le hs.le) _)) hC
    have hp:=zCa hτ h hs hτs hs1 hK hn
      (hc.zaH (by omega)) hrsm (V:=fun _=>0) contDiffOn_const hr
      ((zdF U s (m + 1)).mono_const hn)
    have hp':WB U s m
        (zb7 n m K * zck n (m + 1 + q) K ^ (q + 1) * C)
        (zlH τ G (residual τ G f (zbR τ G V f q))):=by
      apply hp.mono_const
      have hpow:(τ / s) ^ (q + 1)≤ 1:=pow_le_one₀ (div_nonneg hτ.le hs.le)
        ((div_le_one hs).2 hτs)
      calc
        _=(zb7 n m K * zck n (m + 1 + q) K ^ (q + 1) * C) *
          (τ / s) ^ (q + 1):=by ring
        _≤ _:=mul_le_of_le_one_right
          (mul_nonneg (mul_nonneg (zh2 _ _ hK)
            (pow_nonneg (zf7 _ _ hK) _)) hC) hpow
    have hpSm:=zJz τ h (V:=fun _=>0) contDiffOn_const hrsm
    have hh:=hi.sub h.isOpen.uniqueDiffOn hs.le
      (zgZ τ h hVsm hf q) hpSm hp'
    have he:zll n m K q * C +
        zb7 n m K * zck n (m + 1 + q) K ^ (q + 1) * C=
        zll n m K (q + 1) * C:=by
      simp only [zll]; ring
    rw [he] at hh
    exact hh
end SR.SM
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.RM
open SR.SM SR.WE
open SR.zav (zh6)
lemma ZFP (n:ℕ):‖zh6 n‖ ≤ 1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro Z
  rw [one_mul]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg Z)).2 fun i=>
    ((Complex.abs_re_le_norm (Z i)).trans (norm_le_pi_norm Z i))
public def realOsc (τ:ℝ) {n:ℕ} (Z:Field n):RField n:=
  fun p=>zav.realPart (oscillate τ Z p)
lemma zuX (τ:ℝ) {n:ℕ} (Z:Field n):
    realOsc τ Z=SR.zav.displacement τ Prod.fst Z:=by
  funext p
  unfold realOsc SR.zav.displacement
    SR.zav.zcV oscillate
  congr 2
  simp only [zic,SR.zav.phase,Complex.ofReal_div]
  congr 1
  ring
lemma zrD {n:ℕ} {U:Set Base} {Z:Field n}
    (hZ:ContDiffOn ℝ ∞ Z U) (τ:ℝ):ContDiffOn ℝ ∞ (realOsc τ Z) U:=
  (zh6 n).contDiff.comp_contDiffOn (zJA hZ τ)
lemma Zjb {n:ℕ} {U:Set Base} (hU:UniqueDiffOn ℝ U)
    {s C:ℝ} {m:ℕ} {Z:Field n} (hs:0≤ s) (hC:0≤ C)
    (hZ:ContDiffOn ℝ ∞ Z U) (hb:WB U s m C Z):
    WB U s m C (fun p=>zav.realPart (Z p)):=by
  have hh:=hb.linear hU hs hZ (zh6 n)
  exact hh.mono_const (mul_le_of_le_one_left hC (ZFP n))
lemma zvw {n:ℕ} {U:Set Base} (hU:IsOpen U)
    {τ s C:ℝ} {m:ℕ} {Z:Field n} (hτ:0 < τ) (hτs:τ≤ s)
    (hC:0≤ C) (hZ:ContDiffOn ℝ ∞ Z U) (hb:WB U s m C Z):
    WB U τ m (2 ^ m * C) (realOsc τ Z):=
  Zjb hU.uniqueDiffOn hτ.le (mul_nonneg (by positivity) hC)
    (zJA hZ τ) (ZXM hU hτ hτs hC hZ hb)
lemma Zrr {n:ℕ} {Z:Field n} {p:Base}
    (hZ:DifferentiableAt ℝ Z p) (v:Base):
    zaa v (fun q=>zav.realPart (Z q)) p=zav.realPart (zaa v Z p):=by
  exact congrArg (fun A:Base→L[ℝ] RVec n=>A v)
    (((zh6 n).hasFDerivAt.comp p hZ.hasFDerivAt).fderiv)
lemma Zqn {n:ℕ} (X:RVec n) (Z:Ambient n):
    (complexify X ⬝ᵥ Z).re=X ⬝ᵥ zav.realPart Z:=by
  simp [dotProduct,zav.realPart,Complex.mul_re]
public def zaq {n:ℕ} (F:RField n) (v w p:Base):ℝ:=
  zaa v F p ⬝ᵥ zaa w F p
public def zgR {n:ℕ} (F U:RField n) (v w p:Base):ℝ:=
  zaa v F p ⬝ᵥ zaa w U p + zaa w F p ⬝ᵥ zaa v U p
lemma ZNz {n:ℕ} {F U:RField n} {p:Base}
    (hF:DifferentiableAt ℝ F p) (hU:DifferentiableAt ℝ U p) (v w:Base):
    zaq (fun q=>F q + U q) v w p=
      zaq F v w p + zgR F U v w p + zaq U v w p:=by
  unfold zaq zgR
  rw [partial_add hF hU v,partial_add hF hU w]
  simp only [add_dotProduct,dotProduct_add]
  rw [dotProduct_comm (zaa v U p)]
  ring
lemma ZNu {n:ℕ} {F:RField n} {Z:Field n} {p:Base}
    (hF:DifferentiableAt ℝ F p) (hZ:DifferentiableAt ℝ Z p) (v w:Base):
    zgR F (fun q=>zav.realPart (Z q)) v w p=
      (zlo (fun q=>complexify (F q)) Z v w p).re:=by
  simp only [zgR,zlo,Zrr hZ,
    znJ hF,Complex.add_re,Zqn]
lemma ZNt {n:ℕ} {F:RField n} {Z:Field n} {p:Base}
    (hF:DifferentiableAt ℝ F p) (hZ:DifferentiableAt ℝ Z p) (τ:ℝ) (v w:Base):
    zgR F (realOsc τ Z) v w p=
      (zic τ p * zgm τ (fun q=>complexify (F q)) Z v w p).re:=by
  have hO:DifferentiableAt ℝ (oscillate τ Z) p:=by
    unfold oscillate
    exact (zBW τ p).differentiableAt.smul hZ
  unfold realOsc
  rw [ZNu hF hO,ZDp τ hZ]
public def za7 {n:ℕ} (F:RField n):Base→ Fin 3→ ℝ:=
  fun p=> ![zaq F dx dx p,zaq F dx dy p,zaq F dy dy p]
public def zbA {n:ℕ} (F U:RField n):Base→ Fin 3→ ℝ:=
  fun p=> ![zgR F U dx dx p,zgR F U dx dy p,
    zgR F U dy dy p]
lemma zxu {n:ℕ} {F:RField n} {Z:Field n} {p:Base}
    (hF:DifferentiableAt ℝ F p) (hZ:DifferentiableAt ℝ Z p) (τ:ℝ) (f:Tensor):
    zbA F (realOsc τ Z) p - realOsc τ f p=
      realOsc τ (SM.residual τ (fun q=>complexify (F q)) f Z) p:=by
  ext i
  fin_cases i <;>
    simp [zbA,ZNt hF hZ,realOsc,zav.realPart,
      oscillate,SM.residual,zfj,zlD,mul_sub,Matrix.vecHead,Matrix.vecTail]
lemma Zef {n:ℕ} {F:RField n} (hF:ContDiff ℝ ∞ F)
    {U:Set Base} (h:zbD (fun p=>complexify (F p)) U)
    {τ s K C:ℝ} {f:SM.Tensor} (hτ:0 < τ) (hs:0 < s)
    (hτs:τ≤ s) (hs1:s≤ 1) (hK:0≤ K) (hC:0≤ C)
    (hf:ContDiffOn ℝ ∞ f U) (q m:ℕ)
    (hc:zbX (fun p=>complexify (F p)) U s (m + q + 1) K)
    (hb:WB U s (m + q + 1) C f):
    let Z:=zbR τ (fun p=>complexify (F p)) (fun _=>0) f q
    ContDiffOn ℝ ∞ (realOsc τ Z) U∧
    WB U τ m (2 ^ m * (zll n m K q * C)) (realOsc τ Z)∧
    WB U τ m
      (2 ^ m * (zck n (m + q) K ^ (q + 1) * (τ / s) ^ (q + 1) * C))
      (fun p=>zbA F (realOsc τ Z) p - realOsc τ f p):=by
  dsimp only
  have hm:=zgZ τ h (V:=fun _=>0) contDiffOn_const hf q
  have hz:WB U s (m + q + 1) C (fun _:Base=>(0:Ambient n)):=
    (zdF U s _).mono_const hC
  have hX: ∀ p∈ U,zaa dx (fun p=>complexify (F p)) p ⬝ᵥ (0:Ambient n)=0:=by
    intro p hp; simp
  have hY: ∀ p∈ U,zaa dy (fun p=>complexify (F p)) p ⬝ᵥ (0:Ambient n)=0:=by
    intro p hp; simp
  have hV: ∀ p∈ U,zbQ (fun p=>complexify (F p)) p ⬝ᵥ (0:Ambient n)=0:=by
    intro p hp; simp
  have ha:=ZXJ hτ (zfV hF) h hs hτs hs1 hK hC
    hf (V:=fun _=>0) contDiffOn_const hX hY hV q m hc hb hz
  have hr:=zCc hτ (zfV hF) h hs hs1 hK hC
    hf (V:=fun _=>0) contDiffOn_const hX hY hV q m hc.tozpB hb hz
  refine ⟨zrD hm τ,zvw h.isOpen hτ hτs
    (mul_nonneg (zzI n m q hK) hC) hm ha,?_⟩
  have hsmooth:=zy4 τ h hm hf
  have hn:0≤ zck n (m + q) K ^ (q + 1) * (τ / s) ^ (q + 1) * C:=
    mul_nonneg (mul_nonneg (pow_nonneg (zf7 _ _ hK) _)
      (pow_nonneg (div_nonneg hτ.le hs.le) _)) hC
  have hr':=zvw h.isOpen hτ hτs hn hsmooth hr
  apply hr'.congr
  intro p hp
  exact zxu (hF.differentiable (by simp) p)
    (((hm p hp).contDiffAt (h.isOpen.mem_nhds hp)).differentiableAt (by simp)) τ f
end SR.RM
namespace SR.WE
lemma WB.zV7 {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U:Set E} {s C:ℝ} {m:ℕ} {f:E→ F}
    (h:WB U s m C f) (hC:0≤ C) {c:ℝ} (hc:1≤ c):
    WB U (c * s) m (c ^ m * C) f:=by
  intro j hj p hp
  calc
    _=c ^ j * (s ^ j * ‖iteratedFDerivWithin ℝ j f U p‖):=by rw [mul_pow]; ring
    _≤ c ^ j * C:=mul_le_mul_of_nonneg_left (h j hj p hp) (pow_nonneg (by linarith) _)
    _≤ c ^ m * C:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc hj) hC
end SR.WE
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.RM
open SR.SM SR.WE
open SR.zae (zbV zbW)
lemma zmg {n:ℕ} (F:RField n) (p:Base) (i:Fin 3):
    za7 F p i=zaq F (zbV i) (zbW i) p:=by
  fin_cases i <;> rfl
lemma zme {n:ℕ} (F U:RField n) (p:Base) (i:Fin 3):
    zbA F U p i=zgR F U (zbV i) (zbW i) p:=by
  fin_cases i <;> rfl
public def zQL {n:ℕ} (τ:ℝ) (Z:Field n):Base→ Fin 3→ ℝ:=
  fun p i=>zav.zca (zcv τ Z (zbV i) p)
    (zcv τ Z (zbW i) p)
public def zrU {n:ℕ} (τ:ℝ) (Z:Field n):SM.Tensor:=
  fun p i=>(zcv τ Z (zbV i) p ⬝ᵥ
    zcv τ Z (zbW i) p) / 2
lemma zUg {n:ℕ} {Z:Field n} {p:Base}
    (hZ:DifferentiableAt ℝ Z p) (τ:ℝ) (v:Base):
    zaa v (realOsc τ Z) p=zav.zcV (p.1 / τ)
      (zcv τ Z v p):=by
  rw [zuX]
  exact (zav.zwo differentiableAt_fst hZ τ v).trans
    (congrArg (zav.zcV (p.1 / τ)) (zEt τ Z v p).symm)
lemma ZWv (τ:ℝ) (p:Base):
    zic (τ / 2) p=zav.phase (2 * (p.1 / τ)):=by
  simp only [zic,zav.phase,Complex.ofReal_mul,Complex.ofReal_ofNat,
    Complex.ofReal_div]
  congr 1
  by_cases ht:τ=0
  · simp [ht]
  · have ht':(τ:ℂ)≠ 0:=Complex.ofReal_ne_zero.mpr ht
    field_simp
lemma ZNA {n:ℕ} {Z:Field n} {p:Base}
    (hZ:DifferentiableAt ℝ Z p) (τ:ℝ):
    za7 (realOsc τ Z) p=zQL τ Z p + realOsc (τ / 2) (zrU τ Z) p:=by
  ext i
  rw [zmg,zaq,zUg hZ,zUg hZ,
    zav.zGf]
  simp only [Pi.add_apply,zQL,zav.zca,realOsc,zav.realPart,
    oscillate,Pi.smul_apply,smul_eq_mul,zrU,ZWv]
  rw [← mul_div_assoc (zav.phase (2 * (p.1 / τ)))
    (zcv τ Z (zbV i) p ⬝ᵥ zcv τ Z (zbW i) p)
    (2:ℂ),Complex.div_ofNat_re]
lemma ZqU {n:ℕ} {U:Set Base} (hU:IsOpen U) {Z:Field n}
    (hZ:ContDiffOn ℝ ∞ Z U) (τ:ℝ):ContDiffOn ℝ ∞ (zrU τ Z) U:=by
  apply contDiffOn_pi.mpr
  intro i
  have ha:=ziG hU hZ τ (zbV i)
  have hb:=ziG hU hZ τ (zbW i)
  change ContDiffOn ℝ ∞ (fun p=>(∑ j,zcv τ Z (zbV i) p j *
    zcv τ Z (zbW i) p j) / 2) U
  exact (ContDiffOn.sum fun j _=>(contDiffOn_pi.mp ha j).mul (contDiffOn_pi.mp hb j)).div_const 2
lemma ZiV {n:ℕ} {U:Set Base} (hU:IsOpen U)
    {Z:Field n} {τ s C:ℝ} {m:ℕ} (hτ:0 < τ) (hs:0 < s) (hτs:τ≤ s)
    (hC:0≤ C) (hZ:ContDiffOn ℝ ∞ Z U) (hb:WB U s (m + 1) C Z)
    (v:Base) (hv:‖v‖ ≤ 1):
    WB U s m (2 * C / τ) (zcv τ Z v):=by
  have hd:=hb.directional hU hs hZ v
  have hd':WB U s m (C / τ) (zaa v Z):=by
    apply hd.mono_const
    calc
      _≤ C / s:=by simpa using mul_le_of_le_one_left (div_nonneg hC hs.le) hv
      _≤ C / τ:=div_le_div_of_nonneg_left hC hτ hτs
  have hz:=(hb.zaH (show m≤ m + 1 by omega)).zv1
    hU.uniqueDiffOn hs hC hZ (Complex.I / (τ:ℂ) * (v.1:ℂ))
  have hn:‖Complex.I / (τ:ℂ) * (v.1:ℂ)‖ ≤ 1 / τ:=by
    rw [norm_mul,norm_div]
    simp only [Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hτ]
    exact mul_le_of_le_one_right (by positivity)
      (by simpa only [Real.norm_eq_abs] using (norm_fst_le v).trans hv)
  have hz':WB U s m (C / τ)
      (fun p=>(Complex.I / (τ:ℂ) * (v.1:ℂ)) • Z p):=by
    apply hz.mono_const
    calc
      _≤ (1 / τ) * C:=mul_le_mul_of_nonneg_right hn hC
      _=C / τ:=by ring
  have hzs:ContDiffOn ℝ ∞ (fun p=>(Complex.I / (τ:ℂ) * (v.1:ℂ)) • Z p) U:=by
    simpa only [Pi.smul_def'] using
      (contDiffOn_const (c:=Complex.I / (τ:ℂ) * (v.1:ℂ))).smul hZ
  change WB U s m (2 * C / τ)
    (fun p=>zaa v Z p + (Complex.I / (τ:ℂ) * (v.1:ℂ)) • Z p)
  convert hd'.add hU.uniqueDiffOn hs.le (zeN hU hZ v) hzs hz' using 1
  ring
lemma zv5 {n:ℕ} {U:Set Base} {X Y:Field n}
    (hX:ContDiffOn ℝ ∞ X U) (hY:ContDiffOn ℝ ∞ Y U):
    ContDiffOn ℝ ∞ (fun p=>X p ⬝ᵥ Y p) U:=by
  exact ContDiffOn.sum fun i _=>(contDiffOn_pi.mp hX i).mul (contDiffOn_pi.mp hY i)
lemma zsr (i:Fin 3):‖zbV i‖ ≤ 1:=by
  fin_cases i <;> norm_num [zbV,dx,dy,Prod.norm_def]
lemma zss (i:Fin 3):‖zbW i‖ ≤ 1:=by
  fin_cases i <;> norm_num [zbW,dx,dy,Prod.norm_def]
lemma ZXv {n:ℕ} {U:Set Base} (hU:IsOpen U)
    {Z:Field n} {τ s C:ℝ} {m:ℕ} (hτ:0 < τ) (hs:0 < s) (hτs:τ≤ s)
    (hC:0≤ C) (hZ:ContDiffOn ℝ ∞ Z U) (hb:WB U s (m + 1) C Z):
    WB U s m ((n:ℝ) * (2 ^ m * (2 * C / τ) * (2 * C / τ)))
      (zrU τ Z):=by
  have hn:0≤ (n:ℝ) * (2 ^ m * (2 * C / τ) * (2 * C / τ)):=by positivity
  apply WB.pi hU.uniqueDiffOn hs hn
  · intro i
    exact ((zv5 (ziG hU hZ τ (zbV i))
      (ziG hU hZ τ (zbW i)))).div_const 2
  · intro i
    have ha:=ZiV hU hτ hs hτs hC hZ hb _ (zsr i)
    have hb':=ZiV hU hτ hs hτs hC hZ hb _ (zss i)
    have ha':=ziG hU hZ τ (zbV i)
    have hb'':=ziG hU hZ τ (zbW i)
    have hd:=ha.dot hU.uniqueDiffOn hs.le (by positivity) (by positivity) ha' hb'' hb'
    have hh:=hd.const_mul hU.uniqueDiffOn (zv5 ha' hb'') (1 / 2:ℂ)
    apply (hh.congr (fun p _=>by dsimp only [zrU]; ring)).mono_const
    simp only [norm_div,norm_one,Complex.norm_ofNat,Fintype.card_fin] at *
    nlinarith
end SR.RM
namespace SR.WE
open Set
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma WB.mul_real {U:Set E} (hU:UniqueDiffOn ℝ U) {s C D:ℝ} {m:ℕ}
    {f g:E→ ℝ} (hs:0≤ s) (hC:0≤ C) (hD:0≤ D)
    (hf:ContDiffOn ℝ ∞ f U) (hg:ContDiffOn ℝ ∞ g U)
    (hbf:WB U s m C f) (hbg:WB U s m D g):
    WB U s m (2 ^ m * C * D) (fun x=>f x * g x):=by
  intro j hj x hx
  calc
    _≤ s ^ j * (∑ i∈ Finset.range (j + 1),(j.choose i:ℝ) *
        ‖iteratedFDerivWithin ℝ i f U x‖ * ‖iteratedFDerivWithin ℝ (j - i) g U x‖):=by
      gcongr
      exact norm_iteratedFDerivWithin_mul_le (n:=j) (N:= ∞) hf hg hU hx
        (by exact_mod_cast (le_top:(j:ℕ∞)≤ ⊤))
    _≤ 2 ^ j * C * D:=zB6 hs hC hD j _ _
      (fun _=>norm_nonneg _) (fun _=>norm_nonneg _)
      (fun i hi=>hbf i (hi.trans hj) x hx) (fun i hi=>hbg i (hi.trans hj) x hx)
    _≤ _:=by gcongr; norm_num
lemma WB.znS {ι:Type*} [Fintype ι] {U:Set E} (hU:UniqueDiffOn ℝ U)
    {s C D:ℝ} {m:ℕ} {f g:E→ ι→ ℝ} (hs:0≤ s) (hC:0≤ C) (hD:0≤ D)
    (hf:ContDiffOn ℝ ∞ f U) (hg:ContDiffOn ℝ ∞ g U)
    (hbf:WB U s m C f) (hbg:WB U s m D g):
    WB U s m ((Fintype.card ι:ℝ) * (2 ^ m * C * D))
      (fun x=>dotProduct (f x) (g x)):=by
  have hfsm (i:ι):=contDiffOn_pi.mp hf i
  have hgsm (i:ι):=contDiffOn_pi.mp hg i
  have hh:=WB.finset_sum hU hs Finset.univ (fun _:ι=>2 ^ m * C * D)
    (fun i x=>f x i * g x i) (fun i _=>(hfsm i).mul (hgsm i)) (fun i _=>
      (hbf.component hU hs hC hf i).mul_real hU hs hC hD (hfsm i) (hgsm i)
        (hbg.component hU hs hD hg i))
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,dotProduct] using hh
end SR.WE
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.RM
open SR.SM SR.WE
open SR.zae
lemma zvH (v:Base):v=v.1 • dx + v.2 • dy:=by
  ext <;> simp [dx,dy]
lemma zwn {n:ℕ} (F:RField n) (p v:Base):
    zaa v F p=v.1 • zaa dx F p + v.2 • zaa dy F p:=by
  unfold zaa
  conv_lhs=>rw [zvH v]
  simp only [map_add,map_smul]
lemma zKO {n:ℕ} (F:RField n) (p v w:Base):
    evaluate (za7 F p) v w=zaq F v w p:=by
  rw [zaq,zwn F p v,zwn F p w]
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  unfold evaluate
  simp only [zmg,zbV,zbW,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val,zaq]
  rw [dotProduct_comm (zaa dy F p) (zaa dx F p)]
  ring
lemma zWk {n:ℕ} (F X:RField n) (p v w:Base):
    evaluate (zbA F X p) v w=zgR F X v w p:=by
  simp only [zgR,zwn F p v,
    zwn F p w,zwn X p v,
    zwn X p w]
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  unfold evaluate
  simp only [zme,zbV,zbW,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val,zgR]
  ring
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
lemma zGd {n:ℕ} {F X:RField n} {χ:Base→ Base} {p:Base}
    (hF:DifferentiableAt ℝ F (χ p)) (hX:DifferentiableAt ℝ X (χ p))
    (hχ:DifferentiableAt ℝ χ p):
    zbA (F ∘ χ) (X ∘ χ) p=
      zcS χ p (zbA F X (χ p)):=by
  ext i
  rw [zme]
  change zgR (F ∘ χ) (X ∘ χ) (zbV i) (zbW i) p=
    evaluate (zbA F X (χ p))
      (fderiv ℝ χ p (zbV i)) (fderiv ℝ χ p (zbW i))
  rw [zWk]
  simp only [zgR,zaa,fderiv_comp p hF hχ,fderiv_comp p hX hχ,
    ContinuousLinearMap.comp_apply]
lemma ZNE {n:ℕ} (τ:ℝ) (Z:Field n) (χ:Base→ Base):
    realOsc τ Z ∘ χ=zav.displacement τ (fun p=>(χ p).1) (Z ∘ χ):=by
  funext p
  rw [zuX]
  rfl
lemma XBG {n:ℕ} {F X:RField n} {χ:Base→ Base}
    (H:Base→ zae.Tensor) {p:Base} (hF:DifferentiableAt ℝ F (χ p))
    (hX:DifferentiableAt ℝ X (χ p)) (hχ:DifferentiableAt ℝ χ p):
    zbA (F ∘ χ) (X ∘ χ) p - zcS χ p (H (χ p))=
      zcS χ p (zbA F X (χ p) - H (χ p)):=by
  rw [zGd hF hX hχ,map_sub]
end SR.RM
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.zae
open SR.SM (Base dx dy)
open SR.zav (zcV)
open SR.RM (zvH)
public abbrev zbg:=Fin 3→ ℂ
public def zmB (A:zbg) (v w:Base):ℂ:=
  A 0 * (v.1:ℂ) * (w.1:ℂ) +
    A 1 * ((v.1:ℂ) * (w.2:ℂ) + (v.2:ℂ) * (w.1:ℂ)) +
    A 2 * (v.2:ℂ) * (w.2:ℂ)
public def zpR (J:Base→L[ℝ] Base):zbg→L[ℂ] zbg:=
  LinearMap.toContinuousLinearMap {
    toFun:=fun A i=>zmB A (J (zbV i)) (J (zbW i))
    map_add':=by intro A B; ext i; simp only [zmB,Pi.add_apply]; ring
    map_smul':=by intro c A; ext i; simp only [zmB,Pi.smul_apply,
      smul_eq_mul,RingHom.id_apply]; ring }
public def zjn (χ:Base→ Base) (p:Base):zbg→L[ℂ] zbg:=
  zpR (fderiv ℝ χ p)
lemma zC6 (J:Base→L[ℝ] Base) (A:zbg) (i:Fin 3):
    zpR J A i=zmB A (J (zbV i)) (J (zbW i)):=rfl
lemma Zqc (J:Base→L[ℝ] Base) (A:zbg) (v w:Base):
    zmB (zpR J A) v w=zmB A (J v) (J w):=by
  have hv:J v=v.1 • J dx + v.2 • J dy:=by
    conv_lhs=>rw [zvH v]
    simp only [map_add,map_smul]
  have hw:J w=w.1 • J dx + w.2 • J dy:=by
    conv_lhs=>rw [zvH w]
    simp only [map_add,map_smul]
  rw [hv,hw]
  simp only [zmB,zC6,zbV,zbW,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
    Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    Complex.ofReal_add,Complex.ofReal_mul]
  ring
lemma Zqh (J K:Base→L[ℝ] Base) (A:zbg):
    zpR J (zpR K A)=zpR (K.comp J) A:=by
  ext i
  rw [zC6,Zqc,zC6]
  rfl
lemma Zqi (A:zbg):
    zpR (ContinuousLinearMap.id ℝ Base) A=A:=by
  ext i
  fin_cases i <;> simp [zC6,zmB,zbV,
    zbW,dx,dy]
lemma zGh (J:Base→L[ℝ] Base) (A:zbg):
    SR.zav.realPart (zpR J A)=pullback J (SR.zav.realPart A):=by
  ext i
  change (zmB A _ _).re=evaluate (SR.zav.realPart A) _ _
  simp [zmB,evaluate,SR.zav.realPart,Complex.mul_re]
lemma zN8 (J:Base→L[ℝ] Base) (A:zbg) (θ:ℝ):
    zcV θ (zpR J A)=pullback J (zcV θ A):=by
  unfold zcV
  rw [← map_smul,zGh]
lemma zC5 {χ e:Base→ Base} {p:Base}
    (hχ:DifferentiableAt ℝ χ p) (he:DifferentiableAt ℝ e (χ p))
    (hinv:e ∘ χ=ᶠ[nhds p] id) (A:zbg):
    zjn χ p (zjn e (χ p) A)=A:=by
  unfold zjn
  rw [Zqh,← fderiv_comp p he hχ,
    hinv.fderiv_eq,fderiv_id,Zqi]
lemma ZHy {χ e:Base→ Base} {p:Base}
    (hχ:DifferentiableAt ℝ χ p) (he:DifferentiableAt ℝ e (χ p))
    (hinv:e ∘ χ=ᶠ[nhds p] id) (A:zbg) (θ:ℝ):
    zcS χ p (zcV θ (zjn e (χ p) A))=zcV θ A:=by
  change pullback (fderiv ℝ χ p) _=_
  rw [← zN8]
  exact congrArg (zcV θ) (zC5 hχ he hinv A)
end SR.zae
namespace SR.zae
open SR.SM (Base Field zaa)
lemma ZqS {U:Set Base} {A:Base→ zbg}
    {v w:Base→ Base} (hA:ContDiffOn ℝ ∞ A U) (hv:ContDiffOn ℝ ∞ v U)
    (hw:ContDiffOn ℝ ∞ w U):
    ContDiffOn ℝ ∞ (fun p=>zmB (A p) (v p) (w p)) U:=by
  have hvc:=Complex.ofRealCLM.contDiff.comp_contDiffOn hv.fst
  have hvd:=Complex.ofRealCLM.contDiff.comp_contDiffOn hv.snd
  have hwc:=Complex.ofRealCLM.contDiff.comp_contDiffOn hw.fst
  have hwd:=Complex.ofRealCLM.contDiff.comp_contDiffOn hw.snd
  have h0:=((contDiffOn_pi.mp hA 0).mul hvc).mul hwc
  have h1:=(contDiffOn_pi.mp hA 1).mul ((hvc.mul hwd).add (hvd.mul hwc))
  have h2:=((contDiffOn_pi.mp hA 2).mul hvd).mul hwd
  exact (h0.add h1).add h2
lemma zDb {U:Set Base} (hU:IsOpen U)
    {A:Base→ zbg} {e:Base→ Base}
    (hA:ContDiffOn ℝ ∞ A U) (he:ContDiffOn ℝ ∞ e U):
    ContDiffOn ℝ ∞ (fun p=>zjn e p (A p)) U:=by
  apply contDiffOn_pi.mpr
  intro i
  exact ZqS hA
    (SR.SM.zeN hU he (zbV i))
    (SR.SM.zeN hU he (zbW i))
public def zfu (e:Base→ Base) (A:Base→ zbg):Base→ zbg:=
  fun p=>zjn e p (A (e p))
lemma zDe {U V:Set Base} (hV:IsOpen V)
    {A:Base→ zbg} {e:Base→ Base}
    (hA:ContDiffOn ℝ ∞ A U) (he:ContDiffOn ℝ ∞ e V) (heU:Set.MapsTo e V U):
    ContDiffOn ℝ ∞ (zfu e A) V:=
  zDb hV (hA.comp he heU) he
end SR.zae
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.RM
open SR.SM SR.WE
open SR.zae (zbV zbW)
lemma Zd6 {n:ℕ} (τ:ℝ) (Z:Field n):
    realOsc τ (fun p=> -Z p)=fun p=> -realOsc τ Z p:=by
  funext p i
  simp [realOsc,zav.realPart,oscillate]
lemma zN3 {n:ℕ} {F X Y:RField n} {p:Base}
    (hX:DifferentiableAt ℝ X p) (hY:DifferentiableAt ℝ Y p) (v w:Base):
    zgR F (fun q=>X q + Y q) v w p=
      zgR F X v w p + zgR F Y v w p:=by
  simp only [zgR,partial_add hX hY,dotProduct_add]
  ring
lemma zqI {n:ℕ} {F X:RField n} {p:Base}
    (hF:DifferentiableAt ℝ F p) (hX:DifferentiableAt ℝ X p):
    za7 (fun q=>F q + X q) p=
      za7 F p + zbA F X p + za7 X p:=by
  ext i
  simp only [Pi.add_apply,zmg,zme,
    ZNz hF hX]
lemma XEh {n:ℕ} {F:RField n} {Z W:Field n} {p:Base}
    (hF:DifferentiableAt ℝ F p) (hZ:DifferentiableAt ℝ Z p)
    (hW:DifferentiableAt ℝ W p) (τ:ℝ):
    za7 (fun q=>F q + (realOsc τ Z q + realOsc (τ / 2) W q)) p -
        za7 F p - zQL τ Z p=
      zbA F (realOsc τ Z) p +
      (zbA F (realOsc (τ / 2) W) p +
        realOsc (τ / 2) (zrU τ Z) p) +
      (zbA (realOsc τ Z) (realOsc (τ / 2) W) p +
        za7 (realOsc (τ / 2) W) p):=by
  have hd (σ:ℝ) {A:Field n} (ha:DifferentiableAt ℝ A p):
      DifferentiableAt ℝ (realOsc σ A) p:=by
    have hO:DifferentiableAt ℝ (oscillate σ A) p:=by
      unfold oscillate
      exact (zBW σ p).differentiableAt.smul ha
    exact ((zav.zh6 n).differentiableAt).comp p hO
  have hu:=hd τ hZ
  have hv:=hd (τ / 2) hW
  have huv:DifferentiableAt ℝ (fun q=>realOsc τ Z q + realOsc (τ / 2) W q) p:=hu.add hv
  rw [zqI hF huv,zqI hu hv,
    ZNA hZ]
  ext i
  simp only [Pi.add_apply,Pi.sub_apply,zme,
    zN3 hu hv]
  ring
public def zVZ {n:ℕ} (τ:ℝ) (F:RField n) (Z:Field n) (q:ℕ):Field n:=
  zbR (τ / 2) (fun p=>complexify (F p)) (fun _=>0)
    (fun p=> -zrU τ Z p) q
public def zDV {n:ℕ} (τ:ℝ) (F:RField n) (Z:Field n) (q:ℕ):RField n:=
  realOsc (τ / 2) (zVZ τ F Z q)
lemma XIK {n:ℕ} {F:RField n} (hF:ContDiff ℝ ∞ F)
    {U:Set Base} (h:zbD (fun p=>complexify (F p)) U)
    {Z:Field n} {τ s K C:ℝ} (hτ:0 < τ) (hs:0 < s) (hτs:τ≤ s)
    (hs1:s≤ 1) (hK:0≤ K) (hC:0≤ C) (hZ:ContDiffOn ℝ ∞ Z U) (q m:ℕ)
    (hc:zbX (fun p=>complexify (F p)) U s (m + q + 1) K)
    (hb:WB U s (m + q + 2) C Z):
    let D:=(n:ℝ) * (2 ^ (m + q + 1) * (2 * C / τ) * (2 * C / τ))
    ContDiffOn ℝ ∞ (zDV τ F Z q) U∧
    WB U τ m (2 ^ m * (2 ^ m * (zll n m K q * D)))
      (zDV τ F Z q)∧
    WB U τ m
      (2 ^ m * (2 ^ m * (zck n (m + q) K ^ (q + 1) *
        (τ / 2 / s) ^ (q + 1) * D)))
      (fun p=>zbA F (zDV τ F Z q) p +
        realOsc (τ / 2) (zrU τ Z) p):=by
  dsimp only
  have hdt:=ZqU h.isOpen hZ τ
  have hτ2:0 < τ / 2:=by positivity
  have hτ2s:τ / 2≤ s:=by linarith
  have hbd':WB U s (m + q + 1 + 1) C Z:=by
    exact hb
  have hbd:=ZXv h.isOpen hτ hs hτs hC hZ hbd'
  have hD:0≤ (n:ℝ) * (2 ^ (m + q + 1) * (2 * C / τ) * (2 * C / τ)):=by positivity
  have hh:=Zef hF h hτ2 hs hτ2s hs1 hK hD hdt.neg q m hc
    (hbd.neg h.isOpen.uniqueDiffOn hdt)
  dsimp only at hh
  rcases hh with ⟨hsmooth,hbound,herror⟩
  have hFM:=zzI n m q hK
  have hFE:=zf7 n (m + q) hK
  have hb':=hbound.zV7 (by positivity) (c:=2) (by norm_num)
  have he':=herror.zV7 (by positivity) (c:=2) (by norm_num)
  have heq:2 * (τ / 2)=τ:=by ring
  rw [heq] at hb' he'
  refine ⟨hsmooth,hb',?_⟩
  apply he'.congr
  intro p hp
  simp only [zDV,zVZ,Zd6,sub_neg_eq_add]
end SR.RM
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.RM
open SR.SM SR.zae
open SR.zav (displacement zcV)
open SR.WE
public def zm5 {n:ℕ} (τ:ℝ) (F:RField n)
    (e:Base→ Base) (A:Base→ zbg) (q:ℕ):Field n:=
  zbR τ (fun p=>complexify (F (e p))) (fun _=>0)
    (fun p=> -zfu e A p) q
public def zj6 {n:ℕ} (τ:ℝ) (F:RField n) (χ e:Base→ Base)
    (A:Base→ zbg) (q:ℕ):RField n:=
  realOsc τ (zm5 τ F e A q) ∘ χ
lemma XeI {n:ℕ} {U V:Set Base}
    {F:RField n} {χ e:Base→ Base} {A:Base→ zbg}
    (h:zbD (fun p=>complexify (F (e p))) V)
    (hχ:ContDiffOn ℝ ∞ χ U) (hχV:Set.MapsTo χ U V)
    (he:ContDiffOn ℝ ∞ e V) (heU:Set.MapsTo e V U)
    (hA:ContDiffOn ℝ ∞ A U) (τ:ℝ) (q:ℕ):
    ContDiffOn ℝ ∞ (zj6 τ F χ e A q) U:=by
  apply (zrD (zgZ τ h contDiffOn_const
    (zDe h.isOpen hA he heU).neg q) τ).comp hχ hχV
lemma ZdZ {n:ℕ} {F G X:RField n} {p:Base}
    (h:F=ᶠ[nhds p] G):zbA F X p=zbA G X p:=by
  ext i
  simp only [zme,zgR,zaa,h.fderiv_eq]
lemma ZIm {n:ℕ} {F:RField n} {χ e:Base→ Base}
    {A:Base→ zbg} {p:Base} {τ:ℝ} {q:ℕ}
    (hF:DifferentiableAt ℝ F (e (χ p))) (he:DifferentiableAt ℝ e (χ p))
    (hχ:DifferentiableAt ℝ χ p) (hinv:e ∘ χ=ᶠ[nhds p] id)
    (hZ:DifferentiableAt ℝ (zm5 τ F e A q) (χ p)):
    zbA F (zj6 τ F χ e A q) p +
      displacement τ (fun p=>(χ p).1) A p=
    zcS χ p
      (realOsc τ (SM.residual τ (fun p=>complexify (F (e p)))
        (fun p=> -zfu e A p) (zm5 τ F e A q)) (χ p)):=by
  have hcomp:(F ∘ e) ∘ χ=ᶠ[nhds p] F:=hinv.mono (fun z hz=>congrArg F hz)
  have hO:DifferentiableAt ℝ (realOsc τ (zm5 τ F e A q)) (χ p):=by
    exact (zav.zh6 n).differentiableAt.comp (χ p)
      ((zBW τ (χ p)).differentiableAt.smul hZ)
  have hres:=zxu (hF.comp (χ p) he) hZ τ
    (fun p=> -zfu e A p)
  have htarget:zcS χ p (realOsc τ (fun p=> -zfu e A p) (χ p))=
      -displacement τ (fun p=>(χ p).1) A p:=by
    rw [Zd6,map_neg,zuX]
    change -(zcS χ p (zcV ((χ p).1 / τ)
      (zjn e (χ p) (A (e (χ p))))))= -zcV ((χ p).1 / τ) (A p)
    have hpoint:e (χ p)=p:=hinv.eq_of_nhds
    rw [hpoint]
    exact congrArg Neg.neg (ZHy hχ he hinv (A p) _)
  rw [← ZdZ (X:=zj6 τ F χ e A q) hcomp]
  change zbA ((F ∘ e) ∘ χ)
    (realOsc τ (zm5 τ F e A q) ∘ χ) p + _=_
  rw [zGd (hF.comp (χ p) he) hO hχ]
  simp only [Function.comp_def] at hres
  rw [← hres,map_sub,htarget,sub_neg_eq_add]
  rfl
end SR.RM
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.RM
open SR.SM
open SR.zav (zca zdo conjugate displacement
  ztW ztQ zcV zew zF9 ZdL
  zKq)
open SR.zae (zbV zbW)
public def zcz {n:ℕ} (τ:ℝ) (φ:Base→ ℝ) (Z:SM.Field n):
    Base→ zae.Tensor:=
  fun p i=>zca (zdo τ φ Z (zbV i) p)
    (zdo τ φ Z (zbW i) p)
public def zFt {n:ℕ} (τ:ℝ) (φ:Base→ ℝ) (Z:SM.Field n):
    SM.Tensor:=
  fun p i=>(zdo τ φ Z (zbV i) p ⬝ᵥ
    zdo τ φ Z (zbW i) p) / 2
public def zm8 {n:ℕ} (τ:ℝ) (φ ψ:Base→ ℝ) (Z W:SM.Field n):
    SM.Tensor:=
  fun p i=>(zdo τ φ Z (zbV i) p ⬝ᵥ
    zdo τ ψ W (zbW i) p) / 2
public def zpb {n:ℕ} (τ:ℝ) (φ ψ:Base→ ℝ) (Z W:SM.Field n):
    SM.Tensor:=
  fun p i=>(zdo τ φ Z (zbV i) p ⬝ᵥ
    conjugate (zdo τ ψ W (zbW i) p)) / 2
lemma ZuI {n:ℕ} (τ:ℝ) (φ:Base→ ℝ)
    (Z:SM.Field n) (p:Base) (i:Fin 3):
    displacement τ (fun q=>2 * φ q) (zFt τ φ Z) p i=
      ztW (φ p / τ) (zdo τ φ Z (zbV i) p)
        (zdo τ φ Z (zbW i) p):=by
  simp only [displacement,zcV,zav.realPart,zFt,Pi.smul_apply,smul_eq_mul,
    ← mul_div_assoc,Complex.div_ofNat_re,ztW]
lemma ZuH {n:ℕ} (τ:ℝ) (φ ψ:Base→ ℝ)
    (Z W:SM.Field n) (p:Base) (i:Fin 3):
    displacement τ (fun q=>φ q - ψ q) (zpb τ φ ψ Z W) p i +
      displacement τ (fun q=>φ q + ψ q) (zm8 τ φ ψ Z W) p i=
      ztQ (φ p / τ) (ψ p / τ) (zdo τ φ Z (zbV i) p)
        (zdo τ ψ W (zbW i) p):=by
  simp only [displacement,zcV,zav.realPart,zpb,zm8,
    Pi.smul_apply,smul_eq_mul,sub_div,add_div,
    ← mul_div_assoc,Complex.div_ofNat_re,ztQ]
public def zfC {n:ℕ} {ι:Type*} [Fintype ι]
    (τ:ℝ) (φ:ι→ Base→ ℝ) (Z:ι→ SM.Field n):Base→ zae.Tensor:=
  fun p=> ∑ i,zcz τ (φ i) (Z i) p
public def zgO {n:ℕ} {ι:Type*} [Fintype ι] [DecidableEq ι]
    (τ:ℝ) (φ:ι→ Base→ ℝ) (Z:ι→ SM.Field n):Base→ zae.Tensor:=
  fun p=>(∑ i,displacement τ (fun q=>2 * φ i q) (zFt τ (φ i) (Z i)) p) +
    ∑ i,∑ j∈ Finset.univ.erase i,
      (displacement τ (fun q=>φ i q - φ j q) (zpb τ (φ i) (φ j) (Z i) (Z j)) p +
        displacement τ (fun q=>φ i q + φ j q) (zm8 τ (φ i) (φ j) (Z i) (Z j)) p)
lemma zN6 {n:ℕ} {ι:Type*} [Fintype ι] [DecidableEq ι]
    {φ:ι→ Base→ ℝ} {Z:ι→ SM.Field n} {p:Base}
    (hφ: ∀ i,DifferentiableAt ℝ (φ i) p) (hZ: ∀ i,DifferentiableAt ℝ (Z i) p) (τ:ℝ):
    za7 (zew τ φ Z) p=zfC τ φ Z p +
      zgO τ φ Z p:=by
  ext k
  rw [zmg]
  change zF9 (zew τ φ Z) (zbV k) (zbW k) p=_
  rw [ZdL τ hφ hZ]
  simp only [zfC,zgO,zcz,zav.zkI,Pi.add_apply,Finset.sum_apply,
    ZuI,ZuH]
  ring
lemma Zd0 {n:ℕ} {ι:Type*} [Fintype ι]
    (F:RField n) {X:ι→ RField n} {p:Base}
    (hX: ∀ i,DifferentiableAt ℝ (X i) p):
    zbA F (fun q=> ∑ i,X i q) p= ∑ i,zbA F (X i) p:=by
  ext k
  simp only [Finset.sum_apply,zme,zgR,zaa,
    fderiv_fun_sum (fun i _=>hX i),sum_apply,
    dotProduct_sum,Finset.sum_add_distrib]
lemma zXf {n:ℕ} {ι:Type*} [Fintype ι] [DecidableEq ι]
    {F V:RField n} {φ:ι→ Base→ ℝ} {Z:ι→ SM.Field n} {p:Base}
    (hF:DifferentiableAt ℝ F p) (hV:DifferentiableAt ℝ V p)
    (hφ: ∀ i,DifferentiableAt ℝ (φ i) p) (hZ: ∀ i,DifferentiableAt ℝ (Z i) p)
    (τ:ℝ) (H:Base→ zae.Tensor):
    let U:=zew τ φ Z
    za7 (fun q=>F q + (U q + V q)) p - za7 F p - H p=
      zbA F U p +
      (zbA F V p + zgO τ φ Z p) +
      (zbA U V p + za7 V p) +
      (zfC τ φ Z p - H p):=by
  dsimp only
  have hU:DifferentiableAt ℝ (zew τ φ Z) p:=by
    exact DifferentiableAt.fun_sum fun i _=>zKq (hφ i) (hZ i) τ
  have hUV:DifferentiableAt ℝ (fun q=>zew τ φ Z q + V q) p:=hU.add hV
  rw [zqI hF hUV,zqI hU hV,
    zN6 hφ hZ]
  ext k
  simp only [Pi.add_apply,Pi.sub_apply,zme,zN3 hU hV]
  ring
end SR.RM
namespace SR.zav
open SR.SM (zaa)
open SR.WE
open SR.RM (zv5)
lemma zoK {n:ℕ} {U:Set Base} (hU:IsOpen U)
    {φ:Base→ ℝ} {Z:Base→ CVec n} (hφ:ContDiffOn ℝ ∞ φ U)
    (hZ:ContDiffOn ℝ ∞ Z U) (τ:ℝ) (v:Base):
    ContDiffOn ℝ ∞ (zdo τ φ Z v) U:=by
  have hdφ:=SR.SM.zeN hU hφ v
  have hdZ:=SR.SM.zeN hU hZ v
  have hc:=Complex.ofRealCLM.contDiff.comp_contDiffOn hdφ
  change ContDiffOn ℝ ∞ (fun p=>fderiv ℝ Z p v +
    (Complex.I / (τ:ℂ) * ((fderiv ℝ φ p v:ℝ):ℂ)) • Z p) U
  exact hdZ.add (((contDiffOn_const (c:=Complex.I / (τ:ℂ))).mul hc).smul hZ)
lemma ztk {U:Set Base} (hU:UniqueDiffOn ℝ U)
    {f:Base→ ℝ} {s C:ℝ} {m:ℕ} (hs:0≤ s) (hC:0≤ C)
    (hf:ContDiffOn ℝ ∞ f U) (hb:WB U s m C f):
    WB U s m C (fun p=>(f p:ℂ)):=by
  have hh:=hb.linear hU hs hf Complex.ofRealCLM
  have hn:‖Complex.ofRealCLM‖ ≤ 1:=by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simp
  simpa only [Function.comp_def,Complex.ofRealCLM_apply] using
    hh.mono_const (mul_le_of_le_one_left hC hn)
lemma ZiQ {n:ℕ} {U:Set Base} (hU:IsOpen U)
    {φ:Base→ ℝ} {Z:Base→ CVec n} {τ s C P:ℝ} {m:ℕ}
    (hτ:0 < τ) (hs:0 < s) (hτs:τ≤ s) (hC:0≤ C) (hP:0≤ P)
    (hφ:ContDiffOn ℝ ∞ φ U) (hZ:ContDiffOn ℝ ∞ Z U)
    (hb:WB U s (m + 1) C Z) (v:Base) (hv:‖v‖ ≤ 1)
    (hp:WB U s m P (SR.SM.zaa v φ)):
    WB U s m ((1 + 2 ^ m * P) * C / τ) (zdo τ φ Z v):=by
  have hd:=(hb.directional hU hs hZ v).mono_const
    (mul_le_of_le_one_left (div_nonneg hC hs.le) hv)
  have hd':=hd.mono_const (div_le_div_of_nonneg_left hC hτ hτs)
  have hdφ:=SR.SM.zeN hU hφ v
  have hc:=ztk hU.uniqueDiffOn hs.le hP hdφ hp
  have hcs:=Complex.ofRealCLM.contDiff.comp_contDiffOn hdφ
  have hc':=hc.const_mul hU.uniqueDiffOn hcs (Complex.I / (τ:ℂ))
  have hn:‖Complex.I / (τ:ℂ)‖ =1 / τ:=by
    simp [Complex.norm_I,Complex.norm_real,Real.norm_of_nonneg hτ.le]
  rw [hn] at hc'
  have hcm:ContDiffOn ℝ ∞ (fun p=>(Complex.I / (τ:ℂ)) * ((SR.SM.zaa v φ p:ℝ):ℂ)) U:=by
    exact contDiffOn_const.mul hcs
  have hz:=SR.SM.zvx hU.uniqueDiffOn hs
    (show 0≤ 1 / τ * P by positivity) hC hcm hZ hc'
    (hb.zaH (Nat.le_succ m))
  have hzs:ContDiffOn ℝ ∞
      (fun p=>(Complex.I / (τ:ℂ) * ((SR.SM.zaa v φ p:ℝ):ℂ)) • Z p) U:=by
    exact hcm.smul hZ
  have ha:=hd'.add hU.uniqueDiffOn hs.le
    (SR.SM.zeN hU hZ v) hzs hz
  convert ha using 1 <;> first | rfl | ring
lemma ZiW {n:ℕ} {U:Set Base} (hU:UniqueDiffOn ℝ U)
    {X Y:Base→ CVec n} {s C D:ℝ} {m:ℕ} (hs:0≤ s) (hC:0≤ C) (hD:0≤ D)
    (hX:ContDiffOn ℝ ∞ X U) (hY:ContDiffOn ℝ ∞ Y U)
    (hbX:WB U s m C X) (hbY:WB U s m D Y):
    WB U s m ((n:ℝ) * (2 ^ m * C * D)) (fun p=>(X p ⬝ᵥ Y p) / 2):=by
  have hh:=(hbX.dot hU hs hC hD hX hY hbY).const_mul hU (zv5 hX hY) (1 / 2:ℂ)
  apply (hh.congr (fun p _=>by ring)).mono_const
  simp only [norm_div,norm_one,Complex.norm_ofNat,Fintype.card_fin]
  have hn:0≤ (n:ℝ) * (2 ^ m * C * D):=by positivity
  nlinarith
end SR.zav
namespace SR.RM
open SR.SM SR.WE
open SR.zav (zdo conjugate)
open SR.zae (zbV zbW)
lemma zJB {n:ℕ} {U:Set Base} (hU:IsOpen U)
    {φ ψ:Base→ ℝ} {Z W:Field n} (hφ:ContDiffOn ℝ ∞ φ U) (hψ:ContDiffOn ℝ ∞ ψ U)
    (hZ:ContDiffOn ℝ ∞ Z U) (hW:ContDiffOn ℝ ∞ W U) (τ:ℝ):
    ContDiffOn ℝ ∞ (zm8 τ φ ψ Z W) U:=by
  apply contDiffOn_pi.mpr
  intro i
  exact (zv5 (zav.zoK hU hφ hZ τ _)
    (zav.zoK hU hψ hW τ _)).div_const 2
lemma zTT {n:ℕ} {U:Set Base} (hU:IsOpen U)
    {φ ψ:Base→ ℝ} {Z W:Field n} (hφ:ContDiffOn ℝ ∞ φ U) (hψ:ContDiffOn ℝ ∞ ψ U)
    (hZ:ContDiffOn ℝ ∞ Z U) (hW:ContDiffOn ℝ ∞ W U) (τ:ℝ):
    ContDiffOn ℝ ∞ (zpb τ φ ψ Z W) U:=by
  apply contDiffOn_pi.mpr
  intro i
  exact (zv5 (zav.zoK hU hφ hZ τ _)
    (zav.zDd
      (zav.zoK hU hψ hW τ _))).div_const 2
lemma Zi7 {n:ℕ} {U:Set Base} (hU:IsOpen U)
    {φ ψ:Base→ ℝ} {Z W:Field n} {τ s C D P:ℝ} {m:ℕ}
    (hτ:0 < τ) (hs:0 < s) (hτs:τ≤ s) (hC:0≤ C) (hD:0≤ D) (hP:0≤ P)
    (hφ:ContDiffOn ℝ ∞ φ U) (hψ:ContDiffOn ℝ ∞ ψ U)
    (hZ:ContDiffOn ℝ ∞ Z U) (hW:ContDiffOn ℝ ∞ W U)
    (hbZ:WB U s (m + 1) C Z) (hbW:WB U s (m + 1) D W)
    (hpφ: ∀ v,‖v‖ ≤ 1→ WB U s m P (SR.SM.zaa v φ))
    (hpψ: ∀ v,‖v‖ ≤ 1→ WB U s m P (SR.SM.zaa v ψ)):
    let A:=(1 + 2 ^ m * P) * C / τ
    let B:=(1 + 2 ^ m * P) * D / τ
    WB U s m ((n:ℝ) * (2 ^ m * A * B)) (zm8 τ φ ψ Z W)∧
      WB U s m ((n:ℝ) * (2 ^ m * A * B)) (zpb τ φ ψ Z W):=by
  dsimp only
  have hA:0≤ (1 + 2 ^ m * P) * C / τ:=by positivity
  have hB:0≤ (1 + 2 ^ m * P) * D / τ:=by positivity
  have hdZ (v:Base) (hv:‖v‖ ≤ 1):=zav.ZiQ
    hU hτ hs hτs hC hP hφ hZ hbZ v hv (hpφ v hv)
  have hdW (v:Base) (hv:‖v‖ ≤ 1):=zav.ZiQ
    hU hτ hs hτs hD hP hψ hW hbW v hv (hpψ v hv)
  have hsZ (v:Base):=zav.zoK hU hφ hZ τ v
  have hsW (v:Base):=zav.zoK hU hψ hW τ v
  constructor
  · apply WB.pi hU.uniqueDiffOn hs (by positivity)
    · exact contDiffOn_pi.mp (zJB hU hφ hψ hZ hW τ)
    · intro i
      exact zav.ZiW hU.uniqueDiffOn hs.le hA hB (hsZ _) (hsW _)
        (hdZ _ (zsr i)) (hdW _ (zss i))
  · apply WB.pi hU.uniqueDiffOn hs (by positivity)
    · exact contDiffOn_pi.mp (zTT hU hφ hψ hZ hW τ)
    · intro i
      exact zav.ZiW hU.uniqueDiffOn hs.le hA hB (hsZ _)
        (zav.zDd (hsW _)) (hdZ _ (zsr i))
        (zav.ZiP hU.uniqueDiffOn hs hB (hsW _)
          (hdW _ (zss i)))
end SR.RM
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.zae
open SR.SM (Base zaa)
open SR.WE
open SR.RM (complexify)
open SR.zav (ztk)
lemma ZiN {U:Set Base} (hU:UniqueDiffOn ℝ U)
    {f:Base→ Base} {s C:ℝ} {m:ℕ} (hs:0≤ s) (hC:0≤ C)
    (hf:ContDiffOn ℝ ∞ f U) (hb:WB U s m C f):
    WB U s m C (fun p=>(f p).1):=by
  exact (hb.linear hU hs hf (ContinuousLinearMap.fst ℝ ℝ ℝ)).mono_const
    (mul_le_of_le_one_left hC (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ))
lemma ZiO {U:Set Base} (hU:UniqueDiffOn ℝ U)
    {f:Base→ Base} {s C:ℝ} {m:ℕ} (hs:0≤ s) (hC:0≤ C)
    (hf:ContDiffOn ℝ ∞ f U) (hb:WB U s m C f):
    WB U s m C (fun p=>(f p).2):=by
  exact (hb.linear hU hs hf (ContinuousLinearMap.snd ℝ ℝ ℝ)).mono_const
    (mul_le_of_le_one_left hC (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ))
lemma ZXr {U:Set Base} (hU:UniqueDiffOn ℝ U)
    {A:Base→ zbg} {v w:Base→ Base} {s C D B:ℝ} {m:ℕ}
    (hs:0≤ s) (hC:0≤ C) (hD:0≤ D) (hB:0≤ B)
    (hA:ContDiffOn ℝ ∞ A U) (hv:ContDiffOn ℝ ∞ v U) (hw:ContDiffOn ℝ ∞ w U)
    (hbA:WB U s m C A) (hbv:WB U s m D v)
    (hbw:WB U s m B w):
    WB U s m (4 * (2 ^ m * (2 ^ m * C * D) * B))
      (fun p=>zmB (A p) (v p) (w p)):=by
  have hvc:=Complex.ofRealCLM.contDiff.comp_contDiffOn hv.fst
  have hvd:=Complex.ofRealCLM.contDiff.comp_contDiffOn hv.snd
  have hwc:=Complex.ofRealCLM.contDiff.comp_contDiffOn hw.fst
  have hwd:=Complex.ofRealCLM.contDiff.comp_contDiffOn hw.snd
  have hvcB:=ztk hU hs hD hv.fst (ZiN hU hs hD hv hbv)
  have hvdB:=ztk hU hs hD hv.snd (ZiO hU hs hD hv hbv)
  have hwcB:=ztk hU hs hB hw.fst (ZiN hU hs hB hw hbw)
  have hwdB:=ztk hU hs hB hw.snd (ZiO hU hs hB hw hbw)
  have h0s:=((contDiffOn_pi.mp hA 0).mul hvc).mul hwc
  have h1s:=(contDiffOn_pi.mp hA 1).mul ((hvc.mul hwd).add (hvd.mul hwc))
  have h2s:=((contDiffOn_pi.mp hA 2).mul hvd).mul hwd
  have h0:=((hbA.component hU hs hC hA 0).mul hU hs hC hD
    (contDiffOn_pi.mp hA 0) hvc hvcB).mul hU hs (by positivity) hB
    ((contDiffOn_pi.mp hA 0).mul hvc) hwc hwcB
  have h2:=((hbA.component hU hs hC hA 2).mul hU hs hC hD
    (contDiffOn_pi.mp hA 2) hvd hvdB).mul hU hs (by positivity) hB
    ((contDiffOn_pi.mp hA 2).mul hvd) hwd hwdB
  have h11:=hvcB.mul hU hs hD hB hvc hwd hwdB
  have h12:=hvdB.mul hU hs hD hB hvd hwc hwcB
  have h1:=(hbA.component hU hs hC hA 1).mul hU hs hC (by positivity)
    (contDiffOn_pi.mp hA 1) ((hvc.mul hwd).add (hvd.mul hwc))
    (h11.add hU hs (hvc.mul hwd) (hvd.mul hwc) h12)
  have hh:=(h0.add hU hs h0s h1s h1).add hU hs (h0s.add h1s) h2s h2
  convert hh using 1 <;> first | rfl | ring
lemma zB7 {U:Set Base} (hU:IsOpen U)
    {A:Base→ zbg} {e:Base→ Base} {s C D:ℝ} {m:ℕ}
    (hs:0 < s) (hC:0≤ C) (hD:0≤ D)
    (hA:ContDiffOn ℝ ∞ A U) (he:ContDiffOn ℝ ∞ e U)
    (hbA:WB U s m C A)
    (hbe: ∀ v,‖v‖ ≤ 1→ WB U s m D (zaa v e)):
    WB U s m (4 * (2 ^ m * (2 ^ m * C * D) * D))
      (fun p=>zjn e p (A p)):=by
  apply WB.pi hU.uniqueDiffOn hs (by positivity)
    (contDiffOn_pi.mp (zDb hU hA he))
  intro i
  exact ZXr hU.uniqueDiffOn hs.le hC hD hD hA
    (SR.SM.zeN hU he (zbV i))
    (SR.SM.zeN hU he (zbW i)) hbA
    (hbe _ (zr2 i)) (hbe _ (zsT i))
lemma zDc {n:ℕ} {U:Set Base} {A:Base→ Fin n→ ℝ}
    (hA:ContDiffOn ℝ ∞ A U):ContDiffOn ℝ ∞ (fun p=>complexify (A p)) U:=by
  apply contDiffOn_pi.mpr
  intro i
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_pi.mp hA i)
lemma zHJ {n:ℕ} {U:Set Base} (hU:UniqueDiffOn ℝ U)
    {A:Base→ Fin n→ ℝ} {s C:ℝ} {m:ℕ} (hs:0 < s) (hC:0≤ C)
    (hA:ContDiffOn ℝ ∞ A U) (hb:WB U s m C A):
    WB U s m C (fun p=>complexify (A p)):=by
  apply WB.pi hU hs hC (contDiffOn_pi.mp (zDc hA))
  intro i
  exact ztk hU hs.le hC (contDiffOn_pi.mp hA i)
    (hb.component hU hs.le hC hA i)
lemma zOc {n:ℕ} (A:Fin n→ ℝ):
    zav.realPart (complexify A)=A:=by ext i; rfl
lemma ZqX {U:Set Base} (hU:IsOpen U)
    {A:Base→ Tensor} {e:Base→ Base}
    (hA:ContDiffOn ℝ ∞ A U) (he:ContDiffOn ℝ ∞ e U):
    ContDiffOn ℝ ∞ (fun p=>zcS e p (A p)) U:=by
  have hc:=(zav.zh6 3).contDiff.comp_contDiffOn
    (zDb hU (zDc hA) he)
  simpa only [Function.comp_def,zav.ZNF,
    zjn,zGh,zOc,zcS] using hc
lemma zHO {U:Set Base} (hU:IsOpen U)
    {A:Base→ Tensor} {e:Base→ Base} {s C D:ℝ} {m:ℕ}
    (hs:0 < s) (hC:0≤ C) (hD:0≤ D)
    (hA:ContDiffOn ℝ ∞ A U) (he:ContDiffOn ℝ ∞ e U)
    (hbA:WB U s m C A)
    (hbe: ∀ v,‖v‖ ≤ 1→ WB U s m D (zaa v e)):
    WB U s m (4 * (2 ^ m * (2 ^ m * C * D) * D))
      (fun p=>zcS e p (A p)):=by
  have hb:=zB7 hU hs hC hD
    (zDc hA) he (zHJ hU.uniqueDiffOn hs hC hA hbA) hbe
  have hr:=RM.Zjb hU.uniqueDiffOn hs.le (by positivity)
    (zDb hU (zDc hA) he) hb
  simpa only [zjn,zGh,zOc,zcS] using hr
end SR.zae
namespace SR.zae
open SR.SM (Base zaa)
open SR.WE
lemma XIJ {U V:Set Base} (hU:IsOpen U) (hV:IsOpen V)
    {A:Base→ zbg} {e:Base→ Base} {s C J D:ℝ} {m:ℕ}
    (hs:0 < s) (hs1:s≤ 1) (hC:0≤ C) (hJ:1≤ J) (hD:0≤ D)
    (hA:ContDiffOn ℝ ∞ A U) (he:ContDiffOn ℝ ∞ e V) (heU:Set.MapsTo e V U)
    (hec: ∀ j,1≤ j→ j≤ m→ ∀ p∈ V,‖iteratedFDerivWithin ℝ j e V p‖ ≤ J)
    (heb: ∀ v,‖v‖ ≤ 1→ WB V s m D (zaa v e))
    (hb:WB U s m C A):
    WB V s m
      (4 * (2 ^ m * (2 ^ m * ((m.factorial:ℝ) * C * J ^ m) * D) * D))
      (zfu e A):=by
  exact zB7 hV hs (by positivity) hD
    (hA.comp he heU) he
    (hb.zgY hV.uniqueDiffOn hU.uniqueDiffOn hs hs1 hJ hC he hA heU hec) heb
end SR.zae
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.RM
open SR.SM SR.WE SR.zae
open SR.zav (displacement)
lemma ZXR {n:ℕ} {F:RField n} {χ e:Base→ Base}
    (hFe:ContDiff ℝ ∞ (F ∘ e)) {U V:Set Base} (hU:IsOpen U)
    (h:zbD (fun p=>complexify (F (e p))) V)
    (hχ:ContDiffOn ℝ ∞ χ U) (he:ContDiffOn ℝ ∞ e V)
    (hχV:Set.MapsTo χ U V) (hinv:Set.EqOn (e ∘ χ) id U)
    (hF:ContDiffOn ℝ ∞ F U) {A:Base→ zbg}
    {τ s K C J D:ℝ} (hτ:0 < τ) (hs:0 < s) (hτs:τ≤ s) (hs1:s≤ 1)
    (hK:0≤ K) (hC:0≤ C) (hJ:1≤ J) (hD:0≤ D)
    (hA:ContDiffOn ℝ ∞ (zfu e A) V) (q m:ℕ)
    (hc:zbX (fun p=>complexify (F (e p))) V s (m + q + 1) K)
    (hb:WB V s (m + q + 1) C (zfu e A))
    (hχc: ∀ j,1≤ j→ j≤ m→ ∀ p∈ U,‖iteratedFDerivWithin ℝ j χ U p‖ ≤ J)
    (hχb: ∀ v,‖v‖ ≤ 1→ WB U τ m D (zaa v χ)):
    let E:=2 ^ m * (zck n (m + q) K ^ (q + 1) * (τ / s) ^ (q + 1) * C)
    ContDiffOn ℝ ∞ (zj6 τ F χ e A q) U∧
    WB U τ m
      ((m.factorial:ℝ) * (2 ^ m * (zll n m K q * C)) * J ^ m)
      (zj6 τ F χ e A q)∧
    WB U τ m
      (4 * (2 ^ m * (2 ^ m * ((m.factorial:ℝ) * E * J ^ m) * D) * D))
      (fun p=>zbA F (zj6 τ F χ e A q) p +
        displacement τ (fun p=>(χ p).1) A p):=by
  dsimp only
  have hforce:=Zef hFe h hτ hs hτs hs1 hK hC hA.neg q m hc
    (hb.neg h.isOpen.uniqueDiffOn hA)
  dsimp only at hforce
  have hτ1:τ≤ 1:=hτs.trans hs1
  have hAC:0≤ 2 ^ m * (zll n m K q * C):=
    mul_nonneg (by positivity) (mul_nonneg (zzI _ _ _ hK) hC)
  have hEC:0≤ 2 ^ m *
      (zck n (m + q) K ^ (q + 1) * (τ / s) ^ (q + 1) * C):=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg
      (pow_nonneg (zf7 _ _ hK) _) (pow_nonneg (div_nonneg hτ.le hs.le) _)) hC)
  have hZ:=zgZ τ h (V:=fun _=>0) contDiffOn_const hA.neg q
  have hR:=zrD (zy4 τ h hZ hA.neg) τ
  have hRB:WB V τ m
      (2 ^ m * (zck n (m + q) K ^ (q + 1) * (τ / s) ^ (q + 1) * C))
      (realOsc τ (SM.residual τ (fun p=>complexify (F (e p)))
        (fun p=> -zfu e A p) (zm5 τ F e A q))):=by
    apply hforce.2.2.congr
    intro p hp
    exact (zxu (hFe.differentiable (by simp) p)
      (hZ.contDiffAt (h.isOpen.mem_nhds hp) |>.differentiableAt (by simp)) τ
      (fun p=> -zfu e A p)).symm
  refine ⟨hforce.1.comp hχ hχV,?_,?_⟩
  · exact hforce.2.1.zgY hU.uniqueDiffOn h.isOpen.uniqueDiffOn hτ hτ1 hJ
      hAC hχ hforce.1 hχV hχc
  · have hRC:=hR.comp hχ hχV
    have hRCB:=hRB.zgY hU.uniqueDiffOn h.isOpen.uniqueDiffOn hτ hτ1 hJ
      hEC hχ hR hχV hχc
    have hpull:=zHO hU hτ (by positivity) hD hRC hχ hRCB hχb
    apply hpull.congr
    intro p hp
    have hi:e ∘ χ=ᶠ[nhds p] id:=by
      filter_upwards [hU.mem_nhds hp] with x hx
      exact hinv hx
    have hip:e (χ p)=p:=hinv hp
    apply ZIm
    · rw [hip]
      exact hF.contDiffAt (hU.mem_nhds hp) |>.differentiableAt (by simp)
    · exact he.contDiffAt (h.isOpen.mem_nhds (hχV hp)) |>.differentiableAt (by simp)
    · exact hχ.contDiffAt (hU.mem_nhds hp) |>.differentiableAt (by simp)
    · exact hi
    · exact hZ.contDiffAt (h.isOpen.mem_nhds (hχV hp)) |>.differentiableAt (by simp)
end SR.RM
namespace SR.SM
open Set
lemma zMt {n:ℕ} (τ:ℝ) (G V:Field n) (f:Tensor) (q:ℕ):
    tsupport (zbR τ G V f q) ⊆ tsupport V ∪ tsupport f:=by
  apply closure_minimal _ ((isClosed_tsupport V).union (isClosed_tsupport f))
  intro p hp
  by_contra hn
  let W:=(tsupport V ∪ tsupport f)ᶜ
  have hW:IsOpen W:=((isClosed_tsupport V).union (isClosed_tsupport f)).isOpen_compl
  have hzV: ∀ x∈ W,V x=0:=fun x hx=>
    image_eq_zero_of_notMem_tsupport (fun hh=>hx (Or.inl hh))
  have hzf: ∀ x∈ W,f x=0:=fun x hx=>
    image_eq_zero_of_notMem_tsupport (fun hh=>hx (Or.inr hh))
  exact hp (zMu τ G V f hW hzV hzf q p hn)
lemma zEj {n:ℕ} (τ:ℝ) (G:Field n) (f:Tensor) (q:ℕ):
    tsupport (zbR τ G (fun _=>0) f q) ⊆ tsupport f:=by
  simpa only [← Pi.zero_def,tsupport_zero,empty_union] using zMt τ G (fun _=>0) f q
end SR.SM
namespace SR.RM
open Set SR.SM SR.zae SR.WE
open SR.zav (displacement)
lemma Zd7 {n:ℕ} (τ:ℝ) (Z:Field n):
    tsupport (realOsc τ Z) ⊆ tsupport Z:=by
  apply closure_minimal _ (isClosed_tsupport Z)
  intro p hp
  by_contra hn
  have hz:=image_eq_zero_of_notMem_tsupport hn
  exact hp (by
    unfold realOsc
    simp only [oscillate,hz,smul_zero]
    ext i
    rfl)
lemma Zr1 {e:Base→ Base} (he:Continuous e)
    (A:Base→ zbg):tsupport (zfu e A) ⊆ e ⁻¹' tsupport A:=by
  apply closure_minimal _ ((isClosed_tsupport A).preimage he)
  intro p hp
  by_contra hn
  have hz:A (e p)=0:=image_eq_zero_of_notMem_tsupport hn
  exact hp (by simp only [zfu,hz,map_zero])
lemma ZIn {n:ℕ} {χ e:Base→ Base} (hχ:Continuous χ) (he:Continuous e)
    (τ:ℝ) (F:RField n) (A:Base→ zbg) (q:ℕ):
    tsupport (zj6 τ F χ e A q) ⊆ (e ∘ χ) ⁻¹' tsupport A:=by
  apply closure_minimal _ ((isClosed_tsupport A).preimage (he.comp hχ))
  intro p hp
  by_contra hn
  have ht:χ p ∉ tsupport (zfu e A):=
    fun hh=>hn (Zr1 he A hh)
  have htneg:χ p ∉ tsupport (fun p=> -zfu e A p):=by simpa using ht
  have hm:χ p ∉ tsupport (zm5 τ F e A q):=
    fun hh=>htneg (zEj τ (fun p=>complexify (F (e p)))
      (fun p=> -zfu e A p) q hh)
  have hro:χ p ∉ tsupport (realOsc τ (zm5 τ F e A q)):=
    fun hh=>hm (Zd7 τ _ hh)
  exact hp (show realOsc τ (zm5 τ F e A q) (χ p)=0 from
    image_eq_zero_of_notMem_tsupport hro)
lemma XeJ {n:ℕ} {U S:Set Base} (hU:IsOpen U)
    (hS:IsClosed S) (hSU:S ⊆ U) {χ e:Base→ Base}
    (hχ:Continuous χ) (he:Continuous e) (hinv:Set.EqOn (e ∘ χ) id U)
    {A:Base→ zbg} (hAsp:tsupport A ⊆ S)
    (τ:ℝ) (F:RField n) (q:ℕ)
    (hsm:ContDiffOn ℝ ∞ (zj6 τ F χ e A q) U):
    ContDiff ℝ ∞ (U.indicator (zj6 τ F χ e A q)):=by
  apply zmD hU hS hSU hsm
  intro p hp hn
  apply image_eq_zero_of_notMem_tsupport
  intro hh
  have hmem:=ZIn hχ he τ F A q hh
  change e (χ p)∈ tsupport A at hmem
  have hi:e (χ p)=p:=hinv hp
  rw [hi] at hmem
  exact hn (hAsp hmem)
lemma zsN {n:ℕ} {F X Y:RField n} {p:Base}
    (h:X=ᶠ[nhds p] Y):zbA F X p=zbA F Y p:=by
  ext i
  simp only [zme,zgR,zaa,h.fderiv_eq]
lemma zBd {n:ℕ} (F:RField n) (p:Base):
    zbA F (fun _=>0) p=0:=by
  ext i
  simp [zme,zgR,zaa]
lemma ZBg {n:ℕ} {U S:Set Base} (hU:IsOpen U)
    (hS:IsClosed S) (hSU:S ⊆ U) {X F:RField n} {A:Base→ zbg}
    (hX: ∀ p∈ U,p ∉ S→ X p=0) (hAsp:tsupport A ⊆ S)
    (τ:ℝ) (φ:Base→ ℝ):
    U.indicator (fun p=>zbA F X p + displacement τ φ A p)=
      fun p=>zbA F (U.indicator X) p + displacement τ φ A p:=by
  classical
  funext p
  by_cases hp:p∈ U
  · rw [indicator_of_mem hp]
    congr 1
    apply zsN
    filter_upwards [hU.mem_nhds hp] with x hx
    exact (indicator_of_mem hx X).symm
  · have hsp:=zlF hS hX
    have hzero:U.indicator X=ᶠ[nhds p] 0:=
      notMem_tsupport_iff_eventuallyEq.mp (fun hh=>hp (hSU (hsp hh)))
    have hAz:A p=0:=image_eq_zero_of_notMem_tsupport (fun hh=>hp (hSU (hAsp hh)))
    rw [indicator_of_notMem hp,zsN hzero]
    change 0=zbA F (fun _=>0) p + _
    rw [zBd]
    simp only [displacement,hAz,zav.zcV,smul_zero,zero_add]
    ext i
    rfl
end SR.RM
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.RM
open SR.SM SR.zae SR.WE
open SR.zav (displacement)
open Set Filter
lemma ZIo {n:ℕ} {U V S:Set Base} (hV:IsOpen V)
    {χ e:Base→ Base} (he:ContinuousOn e V) (hχV:MapsTo χ U V)
    (hinv:EqOn (e ∘ χ) id U) {A:Base→ zbg} (hAsp:tsupport A ⊆ S)
    (τ:ℝ) (F:RField n) (q:ℕ):
    ∀ p∈ U,p ∉ S→ zj6 τ F χ e A q p=0:=by
  intro p hp hn
  have hAz: ∀ᶠ y in nhds (e (χ p)),A y=0:=by
    rw [show e (χ p)=p from hinv hp]
    exact notMem_tsupport_iff_eventuallyEq.mp (fun hh=>hn (hAsp hh))
  have hec:=(he (χ p) (hχV hp)).continuousAt (hV.mem_nhds (hχV hp))
  have hAe: ∀ᶠ y in nhds (χ p),A (e y)=0:=hec.tendsto.eventually hAz
  have ht:χ p ∉ tsupport (zfu e A):=by
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [hAe] with x hx
    simp only [zfu,hx,map_zero,Pi.zero_apply]
  have htn:χ p ∉ tsupport (fun p=> -zfu e A p):=by simpa using ht
  have hz:χ p ∉ tsupport (zm5 τ F e A q):=by
    intro hh
    exact htn (zEj τ (fun p=>complexify (F (e p)))
      (fun p=> -zfu e A p) q hh)
  change realOsc τ (zm5 τ F e A q) (χ p)=0
  exact image_eq_zero_of_notMem_tsupport
    (fun hh=>hz (Zd7 τ (zm5 τ F e A q) hh))
lemma znR {n:ℕ} (τ:ℝ) (φ:Base→ ℝ) {A:Field n}
    {p:Base} (hA:A p=0):displacement τ φ A p=0:=by
  ext i
  simp [displacement,zav.zcV,zav.realPart,hA]
lemma ZDq {n:ℕ} {U S:Set Base} (hU:IsOpen U)
    (hS:IsClosed S) {F X:RField n} {A:Base→ zbg}
    (hX: ∀ p∈ U,p ∉ S→ X p=0) (hAsp:tsupport A ⊆ S)
    (τ:ℝ) (φ:Base→ ℝ):
    ∀ p∈ U,p ∉ S→ zbA F X p + displacement τ φ A p=0:=by
  intro p hp hn
  have hEq:X=ᶠ[nhds p] fun _=>0:=by
    filter_upwards [hU.mem_nhds hp,hS.isOpen_compl.mem_nhds hn] with x hxU hxS
    exact hX x hxU hxS
  rw [zsN hEq,zBd,
    znR τ φ (image_eq_zero_of_notMem_tsupport (fun hh=>hn (hAsp hh))),zero_add]
lemma ZIl {n:ℕ} {U V S:Set Base} (hU:IsOpen U) (hV:IsOpen V)
    (hS:IsClosed S) (hSU:S ⊆ U) {F:RField n} {χ e:Base→ Base}
    (he:ContinuousOn e V) (hχV:MapsTo χ U V) (hinv:EqOn (e ∘ χ) id U)
    {A:Base→ zbg} (hAsp:tsupport A ⊆ S) (τ:ℝ) (q m:ℕ)
    {C D:ℝ} (hC:0≤ C) (hD:0≤ D)
    (hsm:ContDiffOn ℝ ∞ (zj6 τ F χ e A q) U)
    (hb:WB U τ m C (zj6 τ F χ e A q))
    (hr:WB U τ m D (fun p=>zbA F (zj6 τ F χ e A q) p +
      displacement τ (fun p=>(χ p).1) A p)):
    let X:=U.indicator (zj6 τ F χ e A q)
    ContDiff ℝ ∞ X∧tsupport X ⊆ S∧WB univ τ m C X∧
      WB univ τ m D
        (fun p=>zbA F X p + displacement τ (fun p=>(χ p).1) A p):=by
  dsimp only
  have hz:=ZIo hV he hχV hinv hAsp τ F q
  refine ⟨zmD hU hS hSU hsm hz,
    zlF hS hz,hb.zl1 hU hS hSU hC hz,?_⟩
  have hext:=hr.zl1 hU hS hSU hD (ZDq hU hS hz hAsp τ _)
  rwa [ZBg hU hS hSU hz hAsp τ (fun p=>(χ p).1)] at hext
lemma ZXz {n:ℕ} {F:RField n} {χ e:Base→ Base}
    (hFe:ContDiff ℝ ∞ (F ∘ e)) {U V S:Set Base} (hU:IsOpen U)
    (h:zbD (fun p=>complexify (F (e p))) V)
    (hS:IsClosed S) (hSU:S ⊆ U)
    (hχ:ContDiffOn ℝ ∞ χ U) (he:ContDiffOn ℝ ∞ e V)
    (hχV:MapsTo χ U V) (hinv:EqOn (e ∘ χ) id U)
    (hF:ContDiffOn ℝ ∞ F U) {A:Base→ zbg} (hAsp:tsupport A ⊆ S)
    {τ s K C J D:ℝ} (hτ:0 < τ) (hs:0 < s) (hτs:τ≤ s) (hs1:s≤ 1)
    (hK:0≤ K) (hC:0≤ C) (hJ:1≤ J) (hD:0≤ D)
    (hA:ContDiffOn ℝ ∞ (zfu e A) V) (q m:ℕ)
    (hc:zbX (fun p=>complexify (F (e p))) V s (m + q + 1) K)
    (hb:WB V s (m + q + 1) C (zfu e A))
    (hχc: ∀ j,1≤ j→ j≤ m→ ∀ p∈ U,‖iteratedFDerivWithin ℝ j χ U p‖ ≤ J)
    (hχb: ∀ v,‖v‖ ≤ 1→ WB U τ m D (zaa v χ)):
    let X:=U.indicator (zj6 τ F χ e A q)
    let E:=2 ^ m * (zck n (m + q) K ^ (q + 1) * (τ / s) ^ (q + 1) * C)
    ContDiff ℝ ∞ X∧tsupport X ⊆ S∧
    WB univ τ m
      ((m.factorial:ℝ) * (2 ^ m * (zll n m K q * C)) * J ^ m) X∧
    WB univ τ m
      (4 * (2 ^ m * (2 ^ m * ((m.factorial:ℝ) * E * J ^ m) * D) * D))
      (fun p=>zbA F X p + displacement τ (fun p=>(χ p).1) A p):=by
  dsimp only
  have hh:=ZXR hFe hU h hχ he hχV hinv hF hτ hs hτs hs1
    hK hC hJ hD hA q m hc hb hχc hχb
  dsimp only at hh
  apply ZIl hU h.isOpen hS hSU he.continuousOn hχV hinv hAsp τ q m
    _ _ hh.1 hh.2.1 hh.2.2
  · have hpos:=zzI n m q hK
    have hJ0:0≤ J:=le_trans zero_le_one hJ
    positivity
  · have hpos:=zf7 n (m + q) hK
    have hJ0:0≤ J:=le_trans zero_le_one hJ
    positivity
end SR.RM
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.RM
open SR.SM SR.zae SR.WE
open SR.zav (zdo conjugate displacement zew)
public abbrev zb4 (ι:Type*):=ι ⊕ (Σ i:ι,{j:ι // j≠ i} × Bool)
public def zgv {ι:Type*} (φ:ι→ Base→ ℝ):zb4 ι→ Base→ ℝ
  | .inl i=>fun p=>2 * φ i p
  | .inr ⟨i,j,b⟩=>if b then (fun p=>φ i p - φ j p) else (fun p=>φ i p + φ j p)
public def zeD {n:ℕ} {ι:Type*} (τ:ℝ) (φ:ι→ Base→ ℝ)
    (Z:ι→ Field n):zb4 ι→ SM.Tensor
  | .inl i=>zFt τ (φ i) (Z i)
  | .inr ⟨i,j,b⟩=>if b then zpb τ (φ i) (φ j) (Z i) (Z j)
    else zm8 τ (φ i) (φ j) (Z i) (Z j)
public def zpi {ι:Type*} (S:ι→ Set Base):zb4 ι→ Set Base
  | .inl i=>S i
  | .inr ⟨i,j,_⟩=>S i ∩ S j
lemma zAo {n:ℕ} {ι:Type*} [Fintype ι] [DecidableEq ι]
    (τ:ℝ) (φ:ι→ Base→ ℝ) (Z:ι→ Field n):
    zgO τ φ Z=fun p=> ∑ l:zb4 ι,
      displacement τ (zgv φ l) (zeD τ φ Z l) p:=by
  funext p
  unfold zgO
  rw [Fintype.sum_sum_type]
  dsimp only [zgv,zeD]
  congr 1
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  calc
    _= ∑ j:{j:ι // j≠ i},
        (displacement τ (fun q=>φ i q - φ j q) (zpb τ (φ i) (φ j) (Z i) (Z j)) p +
        displacement τ (fun q=>φ i q + φ j q) (zm8 τ (φ i) (φ j) (Z i) (Z j)) p):=
      Finset.sum_subtype (Finset.univ.erase i) (fun j=>by simp) _
    _=_:=by
      apply Finset.sum_congr rfl
      intro j _
      rw [Fintype.sum_bool]
      rfl
lemma zDQ {n:ℕ} {Z:Field n} {p:Base}
    (hp:p ∉ tsupport Z) (τ:ℝ) (φ:Base→ ℝ) (v:Base):
    zdo τ φ Z v p=0:=by
  simp [zdo,fderiv_of_notMem_tsupport ℝ hp,image_eq_zero_of_notMem_tsupport hp]
lemma Zcb {n:ℕ} (τ:ℝ) (φ ψ:Base→ ℝ) (Z W:Field n):
    tsupport (zm8 τ φ ψ Z W) ⊆ tsupport Z ∩ tsupport W:=by
  apply closure_minimal _ ((isClosed_tsupport Z).inter (isClosed_tsupport W))
  intro p hp
  constructor
  · by_contra hn
    exact hp (by ext i; simp [zm8,zDQ hn])
  · by_contra hn
    exact hp (by ext i; simp [zm8,zDQ hn])
lemma ZIJ {n:ℕ} (τ:ℝ) (φ ψ:Base→ ℝ) (Z W:Field n):
    tsupport (zpb τ φ ψ Z W) ⊆ tsupport Z ∩ tsupport W:=by
  apply closure_minimal _ ((isClosed_tsupport Z).inter (isClosed_tsupport W))
  intro p hp
  constructor
  · by_contra hn
    exact hp (by ext i; simp [zpb,zDQ hn])
  · by_contra hn
    exact hp (by ext i; simp [zpb,zDQ hn,
      conjugate,dotProduct])
lemma zF3 {n:ℕ} {ι:Type*} (τ:ℝ) (φ:ι→ Base→ ℝ)
    (Z:ι→ Field n) {S:ι→ Set Base} (hZ: ∀ i,tsupport (Z i) ⊆ S i):
    ∀ l:zb4 ι,tsupport (zeD τ φ Z l) ⊆ zpi S l:=by
  intro l
  rcases l with i | ⟨i,j,b⟩
  · change tsupport (zm8 τ (φ i) (φ i) (Z i) (Z i)) ⊆ S i
    exact (Zcb τ (φ i) (φ i) (Z i) (Z i)).trans
      (fun _ hh=>hZ i hh.1)
  · cases b
    · exact (Zcb τ (φ i) (φ j) (Z i) (Z j)).trans
        (inter_subset_inter (hZ i) (hZ j))
    · exact (ZIJ τ (φ i) (φ j) (Z i) (Z j)).trans
        (inter_subset_inter (hZ i) (hZ j))
lemma zqH {n:ℕ} {ι:Type*} {φ:ι→ Base→ ℝ}
    {Z:ι→ Field n} (hφ: ∀ i,ContDiff ℝ ∞ (φ i)) (hZ: ∀ i,ContDiff ℝ ∞ (Z i))
    (τ:ℝ): ∀ l:zb4 ι,ContDiff ℝ ∞ (zeD τ φ Z l):=by
  intro l
  apply contDiffOn_univ.mp
  rcases l with i | ⟨i,j,b⟩
  · exact zJB isOpen_univ (hφ i).contDiffOn (hφ i).contDiffOn
      (hZ i).contDiffOn (hZ i).contDiffOn τ
  · cases b
    · exact zJB isOpen_univ (hφ i).contDiffOn (hφ j).contDiffOn
        (hZ i).contDiffOn (hZ j).contDiffOn τ
    · exact zTT isOpen_univ (hφ i).contDiffOn (hφ j).contDiffOn
        (hZ i).contDiffOn (hZ j).contDiffOn τ
end SR.RM
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.RM
open SR.SM SR.WE
open SR.zae (zbV zbW)
lemma ztG {n:ℕ} {U:Set Base} {X Y:RField n}
    (hX:ContDiffOn ℝ ∞ X U) (hY:ContDiffOn ℝ ∞ Y U):
    ContDiffOn ℝ ∞ (fun p=>X p ⬝ᵥ Y p) U:=by
  exact ContDiffOn.sum fun i _=>(contDiffOn_pi.mp hX i).mul (contDiffOn_pi.mp hY i)
lemma zlg {n:ℕ} {U:Set Base} (hU:IsOpen U) {X:RField n}
    (hX:ContDiffOn ℝ ∞ X U):ContDiffOn ℝ ∞ (za7 X) U:=by
  apply contDiffOn_pi.mpr
  intro i
  simp only [zmg,zaq]
  exact ztG (zeN hU hX _)
    (zeN hU hX _)
lemma zgJ {n:ℕ} {U:Set Base} (hU:IsOpen U) {X Y:RField n}
    (hX:ContDiffOn ℝ ∞ X U) (hY:ContDiffOn ℝ ∞ Y U):
    ContDiffOn ℝ ∞ (zbA X Y) U:=by
  apply contDiffOn_pi.mpr
  intro i
  simp only [zme,zgR]
  exact (ztG (zeN hU hX _)
    (zeN hU hY _)).add
    (ztG (zeN hU hX _)
      (zeN hU hY _))
lemma ZXW {n:ℕ} {U:Set Base} (hU:IsOpen U)
    {X:RField n} {τ C:ℝ} {m:ℕ} (hτ:0 < τ) (hC:0≤ C)
    (hX:ContDiffOn ℝ ∞ X U) (hb:WB U τ (m + 1) C X):
    WB U τ m ((n:ℝ) * (2 ^ m * (C / τ) * (C / τ))) (za7 X):=by
  have hd (v:Base) (hv:‖v‖ ≤ 1):WB U τ m (C / τ) (zaa v X):=by
    exact (hb.directional hU hτ hX v).mono_const
      (mul_le_of_le_one_left (div_nonneg hC hτ.le) hv)
  apply WB.pi hU.uniqueDiffOn hτ (by positivity)
  · exact contDiffOn_pi.mp (zlg hU hX)
  · intro i
    simpa only [zmg,zaq,Fintype.card_fin] using
      (hd _ (zsr i)).znS hU.uniqueDiffOn hτ.le (by positivity) (by positivity)
        (zeN hU hX _) (zeN hU hX _)
        (hd _ (zss i))
lemma Zi9 {n:ℕ} {U:Set Base} (hU:IsOpen U)
    {X Y:RField n} {τ C D:ℝ} {m:ℕ} (hτ:0 < τ) (hC:0≤ C) (hD:0≤ D)
    (hX:ContDiffOn ℝ ∞ X U) (hY:ContDiffOn ℝ ∞ Y U)
    (hbX:WB U τ (m + 1) C X) (hbY:WB U τ (m + 1) D Y):
    WB U τ m (2 * (n:ℝ) * (2 ^ m * (C / τ) * (D / τ)))
      (zbA X Y):=by
  have hdX (v:Base) (hv:‖v‖ ≤ 1):WB U τ m (C / τ) (zaa v X):=by
    exact (hbX.directional hU hτ hX v).mono_const
      (mul_le_of_le_one_left (div_nonneg hC hτ.le) hv)
  have hdY (v:Base) (hv:‖v‖ ≤ 1):WB U τ m (D / τ) (zaa v Y):=by
    exact (hbY.directional hU hτ hY v).mono_const
      (mul_le_of_le_one_left (div_nonneg hD hτ.le) hv)
  have hdot (v w:Base) (hv:‖v‖ ≤ 1) (hw:‖w‖ ≤ 1):=
    (hdX v hv).znS hU.uniqueDiffOn hτ.le (by positivity) (by positivity)
      (zeN hU hX v) (zeN hU hY w) (hdY w hw)
  apply WB.pi hU.uniqueDiffOn hτ (by positivity)
  · exact contDiffOn_pi.mp (zgJ hU hX hY)
  · intro i
    have ha:=(hdot _ _ (zsr i) (zss i)).add
      hU.uniqueDiffOn hτ.le
      (ztG (zeN hU hX _) (zeN hU hY _))
      (ztG (zeN hU hX _) (zeN hU hY _))
      (hdot _ _ (zss i) (zsr i))
    simp only [Fintype.card_fin] at ha
    have he:(n:ℝ) * (2 ^ m * (C / τ) * (D / τ)) +
        (n:ℝ) * (2 ^ m * (C / τ) * (D / τ))=
        2 * (n:ℝ) * (2 ^ m * (C / τ) * (D / τ)):=by ring
    rw [he] at ha
    simpa only [zme,zgR] using ha
lemma zB9 {n:ℕ} {U:Set Base} (hU:IsOpen U)
    {X Y:RField n} {τ δ A B:ℝ} {m:ℕ} (hτ:0 < τ) (hδ:0≤ δ) (hδτ:δ≤ τ)
    (hA:0≤ A) (hB:0≤ B) (hX:ContDiffOn ℝ ∞ X U) (hY:ContDiffOn ℝ ∞ Y U)
    (hbX:WB U τ (m + 1) (A * δ * τ) X)
    (hbY:WB U τ (m + 1) (B * δ ^ 2) Y):
    WB U τ m ((n:ℝ) * 2 ^ m * (2 * A * B + B ^ 2) * (δ ^ 3 / τ))
      (fun p=>zbA X Y p + za7 Y p):=by
  have hc:=Zi9 hU hτ (by positivity) (by positivity) hX hY hbX hbY
  have hq:=ZXW hU hτ (by positivity) hY hbY
  have hb:=hc.add hU.uniqueDiffOn hτ.le (zgJ hU hX hY)
    (zlg hU hY) hq
  apply hb.mono_const
  have he:2 * (n:ℝ) * (2 ^ m * (A * δ * τ / τ) * (B * δ ^ 2 / τ)) +
      (n:ℝ) * (2 ^ m * (B * δ ^ 2 / τ) * (B * δ ^ 2 / τ))=
      (n:ℝ) * 2 ^ m * (2 * A * B + B ^ 2 * (δ / τ)) * (δ ^ 3 / τ):=by
    field_simp
  rw [he]
  gcongr
  exact mul_le_of_le_one_right (sq_nonneg B) ((div_le_one hτ).2 hδτ)
end SR.RM
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.RM
open SR.SM SR.zae SR.WE
open SR.zav (displacement)
open Set Filter
lemma zjq {n:ℕ} {U:Set Base} {φ:Base→ ℝ} {Z:Field n}
    (hφ:ContDiffOn ℝ ∞ φ U) (hZ:ContDiffOn ℝ ∞ Z U) (τ:ℝ):
    ContDiffOn ℝ ∞ (displacement τ φ Z) U:=by
  have he:ContDiffOn ℝ ∞ (fun p=>zav.phase (φ p / τ)) U:=by
    exact ((Complex.ofRealCLM.contDiff.comp_contDiffOn
      (hφ.div_const τ)).mul contDiffOn_const).cexp
  exact (zav.zh6 n).contDiff.comp_contDiffOn (he.smul hZ)
public structure zgg {n:ℕ} (F:RField n) (φ:Base→ ℝ) (S:Set Base) where
  U:Set Base
  V:Set Base
  χ:Base→ Base
  e:Base→ Base
  openU:IsOpen U
  closedS:IsClosed S
  supportU:S ⊆ U
  smoothFe:ContDiff ℝ ∞ (F ∘ e)
  domain:zbD (fun p=>complexify (F (e p))) V
  smoothχ:ContDiffOn ℝ ∞ χ U
  smoothe:ContDiffOn ℝ ∞ e V
  maps:MapsTo χ U V
  inverse:EqOn (e ∘ χ) id U
  phase: ∀ p∈ U,(χ p).1=φ p
public def zgg.solve {n:ℕ} {F:RField n} {φ:Base→ ℝ} {S:Set Base}
    (c:zgg F φ S) (τ:ℝ) (A:Base→ zbg) (q:ℕ):RField n:=
  c.U.indicator (zj6 τ F c.χ c.e A q)
public structure znw {n:ℕ} {F:RField n} {φ:Base→ ℝ} {S:Set Base}
    (c:zgg F φ S) (A:Base→ zbg) (τ s:ℝ) (q m:ℕ) where
  K:ℝ
  C:ℝ
  J:ℝ
  D:ℝ
  nonnegK:0≤ K
  nonnegC:0≤ C
  oneLEJ:1≤ J
  nonnegD:0≤ D
  smoothA:ContDiffOn ℝ ∞ (zfu c.e A) c.V
  coefficients:zbX (fun p=>complexify (F (c.e p)))
    c.V s (m + q + 1) K
  forcing:WB c.V s (m + q + 1) C (zfu c.e A)
  coordinate: ∀ j,1≤ j→ j≤ m→ ∀ p∈ c.U,
    ‖iteratedFDerivWithin ℝ j c.χ c.U p‖ ≤ J
  coordinateDerivative: ∀ v,‖v‖ ≤ 1→ WB c.U τ m D (zaa v c.χ)
public def znw.size {n:ℕ} {F:RField n} {φ:Base→ ℝ} {S:Set Base}
    {c:zgg F φ S} {A:Base→ zbg} {τ s:ℝ} {q m:ℕ}
    (b:znw c A τ s q m):ℝ:=
  (m.factorial:ℝ) * (2 ^ m * (zll n m b.K q * b.C)) * b.J ^ m
public def znw.residual {n:ℕ} {F:RField n} {φ:Base→ ℝ} {S:Set Base}
    {c:zgg F φ S} {A:Base→ zbg} {τ s:ℝ} {q m:ℕ}
    (b:znw c A τ s q m):ℝ:=
  4 * (2 ^ m * (2 ^ m * ((m.factorial:ℝ) *
    (2 ^ m * (zck n (m + q) b.K ^ (q + 1) * (τ / s) ^ (q + 1) * b.C)) *
    b.J ^ m) * b.D) * b.D)
lemma zgg.ZSe {n:ℕ} {F:RField n} {φ:Base→ ℝ}
    {S:Set Base} (c:zgg F φ S) (hF:ContDiff ℝ ∞ F)
    {A:Base→ zbg} (hAsp:tsupport A ⊆ S)
    {τ s:ℝ} (hτ:0 < τ) (hs:0 < s) (hτs:τ≤ s) (hs1:s≤ 1)
    {q m:ℕ} (b:znw c A τ s q m):
    ContDiff ℝ ∞ (c.solve τ A q)∧tsupport (c.solve τ A q) ⊆ S∧
    WB univ τ m b.size (c.solve τ A q)∧
    WB univ τ m b.residual
      (fun p=>zbA F (c.solve τ A q) p + displacement τ φ A p):=by
  have hh:=ZXz c.smoothFe c.openU c.domain c.closedS c.supportU
    c.smoothχ c.smoothe c.maps c.inverse hF.contDiffOn hAsp hτ hs hτs hs1
    b.nonnegK b.nonnegC b.oneLEJ b.nonnegD b.smoothA q m b.coefficients b.forcing
    b.coordinate b.coordinateDerivative
  dsimp only at hh
  refine ⟨hh.1,hh.2.1,hh.2.2.1,?_⟩
  have he:displacement τ (fun p=>(c.χ p).1) A=displacement τ φ A:=by
    funext p
    by_cases hp:p∈ c.U
    · simp only [displacement,c.phase p hp]
    · have hz:A p=0:=image_eq_zero_of_notMem_tsupport
        (fun hh=>hp (c.supportU (hAsp hh)))
      rw [znR τ _ hz,znR τ _ hz]
  simpa only [he,zgg.solve,znw.residual] using hh.2.2.2
lemma Zyk {n:ℕ} {ι:Type*} [Fintype ι]
    {F:RField n} (hF:ContDiff ℝ ∞ F) {φ:ι→ Base→ ℝ}
    (hφ: ∀ i,ContDiff ℝ ∞ (φ i)) {A:ι→ Base→ zbg}
    (hA: ∀ i,ContDiff ℝ ∞ (A i)) {S:ι→ Set Base}
    (hAsp: ∀ i,tsupport (A i) ⊆ S i) (c: ∀ i,zgg F (φ i) (S i))
    {τ s:ℝ} (hτ:0 < τ) (hs:0 < s) (hτs:τ≤ s) (hs1:s≤ 1)
    (q m:ℕ) (b: ∀ i,znw (c i) (A i) τ s q m):
    let X:=fun p=> ∑ i,(c i).solve τ (A i) q p
    ContDiff ℝ ∞ X∧tsupport X ⊆ ⋃ i,S i∧
    WB univ τ m (∑ i,(b i).size) X∧
    WB univ τ m (∑ i,(b i).residual)
      (fun p=>zbA F X p + ∑ i,displacement τ (φ i) (A i) p):=by
  classical
  dsimp only
  have hh (i):=(c i).ZSe hF (hAsp i) hτ hs hτs hs1 (b i)
  have hsm:=fun i=>(hh i).1
  refine ⟨ContDiff.sum fun i _=>hsm i,?_,?_,?_⟩
  · apply closure_minimal _ (isClosed_iUnion_of_finite fun i=>(c i).closedS)
    intro p hp
    by_contra hn
    apply hp
    apply Finset.sum_eq_zero
    intro i _
    exact image_eq_zero_of_notMem_tsupport
      (fun hh'=>hn (mem_iUnion.mpr ⟨i,(hh i).2.1 hh'⟩))
  · exact WB.finset_sum isOpen_univ.uniqueDiffOn hτ.le Finset.univ _ _
      (fun i _=>(hsm i).contDiffOn) (fun i _=>(hh i).2.2.1)
  · have he (p):zbA F (fun x=> ∑ i,(c i).solve τ (A i) q x) p +
        ∑ i,displacement τ (φ i) (A i) p=
        ∑ i,(zbA F ((c i).solve τ (A i) q) p +
          displacement τ (φ i) (A i) p):=by
      rw [Zd0 F (fun i=>(hsm i).differentiable (by simp) p)]
      exact (Finset.sum_add_distrib).symm
    simp_rw [he]
    exact WB.finset_sum isOpen_univ.uniqueDiffOn hτ.le Finset.univ _ _
      (fun i _=>(zgJ isOpen_univ hF.contDiffOn
        (hsm i).contDiffOn).add (zjq (hφ i).contDiffOn (hA i).contDiffOn τ))
      (fun i _=>(hh i).2.2.2)
end SR.RM
namespace SR.RM
open SR.SM SR.zae SR.WE
open SR.zav (displacement)
open Set Filter
lemma zNW {ι:Type*} {φ:ι→ Base→ ℝ}
    (hφ: ∀ i,ContDiff ℝ ∞ (φ i)):
    ∀ l:zb4 ι,ContDiff ℝ ∞ (zgv φ l):=by
  intro l
  rcases l with i | ⟨i,j,b⟩
  · exact contDiff_const.mul (hφ i)
  · cases b
    · exact (hφ i).add (hφ j)
    · exact (hφ i).sub (hφ j)
lemma zXg {n:ℕ} {ι:Type*} [Fintype ι] [DecidableEq ι]
    {F:RField n} (hF:ContDiff ℝ ∞ F) {φ:ι→ Base→ ℝ}
    (hφ: ∀ i,ContDiff ℝ ∞ (φ i)) {Z:ι→ Field n}
    (hZ: ∀ i,ContDiff ℝ ∞ (Z i)) {S:ι→ Set Base}
    (hZsp: ∀ i,tsupport (Z i) ⊆ S i)
    (c: ∀ l:zb4 ι,zgg F (zgv φ l) (zpi S l))
    {τ s:ℝ} (hτ:0 < τ) (hs:0 < s) (hτs:τ≤ s) (hs1:s≤ 1)
    (q m:ℕ) (b: ∀ l,znw (c l) (zeD τ φ Z l) τ s q m):
    let V:=fun p=> ∑ l,(c l).solve τ (zeD τ φ Z l) q p
    ContDiff ℝ ∞ V∧tsupport V ⊆ ⋃ i,S i∧
    WB univ τ m (∑ l,(b l).size) V∧
    WB univ τ m (∑ l,(b l).residual)
      (fun p=>zbA F V p + zgO τ φ Z p):=by
  classical
  dsimp only
  obtain ⟨hsm,hsp,hb,hr⟩:=Zyk hF (zNW hφ)
    (zqH hφ hZ τ) (zF3 τ φ Z hZsp)
    c hτ hs hτs hs1 q m b
  refine ⟨hsm,hsp.trans ?_,hb,?_⟩
  · intro p hp
    obtain ⟨l,hl⟩:=mem_iUnion.mp hp
    rcases l with i | ⟨i,j,b⟩
    · exact mem_iUnion.mpr ⟨i,hl⟩
    · exact mem_iUnion.mpr ⟨i,hl.1⟩
  · simpa only [zAo] using hr
end SR.RM
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.zav
lemma Zjs {n:ℕ} (A B C:CVec n):
    zca (A + B) C=zca A C + zca B C:=by
  simp [zca,add_dotProduct,add_div]
lemma Zjt {n:ℕ} (A B C:CVec n):
    zca A (B + C)=zca A B + zca A C:=by
  have hc:conjugate (B + C)=conjugate B + conjugate C:=by
    ext i; simp [conjugate]
  simp [zca,hc,dotProduct_add,add_div]
lemma zQI {n:ℕ} (a:ℝ) (A B:CVec n):
    zca (a • A) B=a * zca A B:=by
  simp [zca,smul_dotProduct,mul_div_assoc]
lemma zQJ {n:ℕ} (a:ℝ) (A B:CVec n):
    zca A (a • B)=a * zca A B:=by
  have hc:conjugate (a • B)=a • conjugate B:=by
    ext i; simp [conjugate]
  simp [zca,hc,dotProduct_smul,mul_div_assoc]
lemma Zju {n:ℕ} (A B:CVec n):zca A B=zca B A:=by
  unfold zca dotProduct conjugate
  simp only [Complex.re_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring
end SR.zav
namespace SR.RM
open SR.SM SR.zae
open SR.zav (zca zdo Zjs
  Zjt zQI zQJ Zju)
lemma zX1 {n:ℕ} (τ:ℝ) (Z:Field n) (v p:Base):
    zcv τ Z v p=v.1 • zcv τ Z dx p +
      v.2 • zcv τ Z dy p:=by
  unfold zcv
  have hd:zaa v Z p=v.1 • zaa dx Z p + v.2 • zaa dy Z p:=by
    unfold zaa
    conv_lhs=>rw [zvH v]
    simp only [map_add,map_smul]
  rw [hd]
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,dx,dy,Complex.ofReal_one,Complex.ofReal_zero,
    mul_one,mul_zero,zero_smul,add_zero,smul_add,smul_eq_mul,Complex.real_smul]
  ring
lemma ZvF {n:ℕ} (τ:ℝ) (Z:Field n) (p v w:Base):
    evaluate (zcz τ Prod.fst Z p) v w=
      zca (zcv τ Z v p) (zcv τ Z w p):=by
  rw [zX1 τ Z v p,zX1 τ Z w p]
  simp only [Zjs,Zjt,zQI,zQJ]
  unfold evaluate zcz
  simp only [← zEt,zbV,zbW,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val]
  rw [Zju (zcv τ Z dy p) (zcv τ Z dx p)]
  ring
lemma zVE {n:ℕ} {Z:Field n} {χ:Base→ Base} {p:Base}
    (hZ:DifferentiableAt ℝ Z (χ p)) (hχ:DifferentiableAt ℝ χ p) (τ:ℝ) (v:Base):
    zdo τ (fun p=>(χ p).1) (Z ∘ χ) v p=
      zcv τ Z (fderiv ℝ χ p v) (χ p):=by
  have hfst:DifferentiableAt ℝ (Prod.fst:Base→ ℝ) (χ p):=differentiableAt_fst
  change zdo τ (Prod.fst ∘ χ) (Z ∘ χ) v p=_
  simp only [zdo,zcv,zaa,
    fderiv_comp p hZ hχ,fderiv_comp p hfst hχ,fderiv_fst,
    ContinuousLinearMap.comp_apply]
  rfl
lemma Zck {n:ℕ} {Z:Field n} {χ:Base→ Base} {p:Base}
    (hZ:DifferentiableAt ℝ Z (χ p)) (hχ:DifferentiableAt ℝ χ p) (τ:ℝ):
    zcz τ (fun p=>(χ p).1) (Z ∘ χ) p=
      zcS χ p (zcz τ Prod.fst Z (χ p)):=by
  ext i
  change zca (zdo τ (fun p=>(χ p).1) (Z ∘ χ) (zbV i) p)
    (zdo τ (fun p=>(χ p).1) (Z ∘ χ) (zbW i) p)=
    evaluate (zcz τ Prod.fst Z (χ p))
      (fderiv ℝ χ p (zbV i)) (fderiv ℝ χ p (zbW i))
  rw [zVE hZ hχ,zVE hZ hχ,
    ZvF]
lemma Zzt {F:RField 4} {V:Set Base} (h:zb6 F V)
    {δ τ:ℝ} (hδ:δ≠ 0) (hτ:τ≠ 0) (b:Base→ ℝ) (q:ℕ)
    {p:Base} (hp:p∈ V):
    zcz τ Prod.fst
      (zbR τ (fun p=>complexify (F p)) (zc1 δ τ b F) (fun _=>0) q) p=
      δ ^ 2 • (fun i=>b p ^ 2 * (zbV i).1 * (zbW i).1) +
      δ ^ 2 • zhP δ τ F b q p:=by
  ext i
  simp only [zcz,← zEt,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [ZxK h hτ δ b q _ _ hp]
  simp only [zhP,zob]
  field_simp
end SR.RM
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.RM
open SR.SM SR.zae SR.zdV
open SR.WE Set
open SR.zav (zdo zca)
public def zkv (δ τ:ℝ) (F:RField 4) (b:Base→ ℝ) (q:ℕ)
    (χ:Base→ Base):Field 4:=
  zbR τ (fun p=>complexify (F p)) (zc1 δ τ b F) (fun _=>0) q ∘ χ
public def zpM (b:Base→ ℝ) (χ:Base→ Base):Base→ zae.Tensor:=
  fun p=>zcS χ p
    (fun i=>b (χ p) ^ 2 * (zbV i).1 * (zbW i).1)
lemma zTO {F:RField 4} {U V:Set Base}
    (hF:ContDiff ℝ ∞ F) (h:zb6 F V) {b:Base→ ℝ}
    (hb:ContDiffOn ℝ ∞ b V) {χ:Base→ Base} (hχ:ContDiffOn ℝ ∞ χ U)
    (hχV:MapsTo χ U V) (δ τ:ℝ) (q:ℕ):
    ContDiffOn ℝ ∞ (zkv δ τ F b q χ) U:=by
  have hv:=zmO hF h δ τ hb
  exact (zgZ τ (h.zet hF) hv.smooth (f:=fun _=>0) contDiffOn_const q).comp hχ hχV
lemma ZmG {F:RField 4} {U V:Set Base} (hU:IsOpen U)
    (hF:ContDiff ℝ ∞ F) (h:zb6 F V) {b:Base→ ℝ}
    (hb:ContDiffOn ℝ ∞ b V) {χ:Base→ Base} (hχ:ContDiffOn ℝ ∞ χ U)
    (hχV:MapsTo χ U V) {δ τ:ℝ} (hδ:δ≠ 0) (hτ:τ≠ 0) (q:ℕ)
    {p:Base} (hp:p∈ U):
    zcz τ (fun p=>(χ p).1) (zkv δ τ F b q χ) p=
      δ ^ 2 • zpM b χ p +
      δ ^ 2 • zcS χ p (zhP δ τ F b q (χ p)):=by
  have hv:=zmO hF h δ τ hb
  have hz:=(zgZ τ (h.zet hF) hv.smooth (f:=fun _=>0) contDiffOn_const q).contDiffAt
    (h.isOpen.mem_nhds (hχV hp))
  change zcz τ (fun p=>(χ p).1)
    (zbR τ (fun p=>complexify (F p)) (zc1 δ τ b F) (fun _=>0) q ∘ χ) p=_
  rw [Zck (hz.differentiableAt (by simp))
    ((hχ.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)),
    Zzt h hδ hτ b q (hχV hp),map_add,map_smul,map_smul]
  rfl
lemma zvO {U S:Set Base} {χ:Base→ Base} {ψ:Base→ ℝ}
    (hsp: ∀ p∈ U,χ p∈ tsupport ψ→ p∈ S)
    (δ τ:ℝ) (F:RField 4) (u:Base→ ℝ) (q:ℕ):
    ∀ p∈ U,p ∉ S→ zkv δ τ F (zb0 ψ u) q χ p=0:=by
  intro p hp hn
  have hψ:χ p ∉ tsupport ψ:=fun hh=>hn (hsp p hp hh)
  change zbR τ (fun p=>complexify (F p)) (zc1 δ τ (zb0 ψ u) F)
    (fun _=>0) q (χ p)=0
  apply image_eq_zero_of_notMem_tsupport
  intro hh
  have hm:=zMt τ (fun p=>complexify (F p))
    (zc1 δ τ (zb0 ψ u) F) (fun _=>0) q hh
  have hzero:tsupport (fun _:Base=>(0:Fin 3→ ℂ))= ∅ :=by
    simpa only [← Pi.zero_def] using (tsupport_zero:tsupport (0:Base→ Fin 3→ ℂ)= ∅)
  rw [hzero,union_empty] at hm
  have hs:tsupport (zc1 δ τ (zb0 ψ u) F) ⊆ tsupport ψ:=by
    apply closure_minimal _ (isClosed_tsupport ψ)
    intro x hx
    by_contra hxψ
    have hz:ψ x=0:=image_eq_zero_of_notMem_tsupport hxψ
    exact hx (by simp [zc1,zb0,hz])
  exact hψ (hs hm)
lemma zFw {n:ℕ} (τ:ℝ) (φ:Base→ ℝ)
    {Z W:Field n} {p:Base} (h:Z=ᶠ[nhds p] W):
    zcz τ φ Z p=zcz τ φ W p:=by
  ext i
  simp only [zcz,zdo,h.fderiv_eq,h.self_of_nhds]
lemma zFx {n:ℕ} (τ:ℝ) (φ:Base→ ℝ) (p:Base):
    zcz τ φ (fun _=>(0:Ambient n)) p=0:=by
  ext i
  simp [zcz,zdo,zca]
lemma ZIX {n:ℕ} {U S:Set Base} (hU:IsOpen U)
    (hS:IsClosed S) (hSU:S ⊆ U) {Z:Field n}
    (hz: ∀ p∈ U,p ∉ S→ Z p=0) (τ:ℝ) (φ:Base→ ℝ):
    zcz τ φ (U.indicator Z)=U.indicator (zcz τ φ Z):=by
  classical
  funext p
  by_cases hp:p∈ U
  · rw [indicator_of_mem hp]
    apply zFw
    filter_upwards [hU.mem_nhds hp] with x hx
    exact indicator_of_mem hx Z
  · rw [indicator_of_notMem hp]
    have hzero:U.indicator Z=ᶠ[nhds p] fun _=>0:=
      notMem_tsupport_iff_eventuallyEq.mp (fun hh=>hp (hSU ((zlF hS hz) hh)))
    rw [zFw τ φ hzero,zFx]
lemma Zxk {F:RField 4} {U V S:Set Base} (hU:IsOpen U)
    (hS:IsClosed S) (hSU:S ⊆ U) (hF:ContDiff ℝ ∞ F) (h:zb6 F V)
    {ψ u:Base→ ℝ} (hb:ContDiffOn ℝ ∞ (zb0 ψ u) V)
    {χ:Base→ Base} (hχ:ContDiffOn ℝ ∞ χ U) (hχV:MapsTo χ U V)
    (hsp: ∀ p∈ U,χ p∈ tsupport ψ→ p∈ S)
    {δ τ:ℝ} (hδ:δ≠ 0) (hτ:τ≠ 0) (q:ℕ):
    zcz τ (fun p=>(χ p).1)
      (U.indicator (zkv δ τ F (zb0 ψ u) q χ))=
      fun p=>δ ^ 2 • U.indicator (zpM (zb0 ψ u) χ) p +
        δ ^ 2 • U.indicator
          (fun p=>zcS χ p (zhP δ τ F (zb0 ψ u) q (χ p))) p:=by
  classical
  rw [ZIX hU hS hSU (zvO hsp δ τ F u q)]
  funext p
  by_cases hp:p∈ U
  · simp only [indicator_of_mem hp]
    exact ZmG hU hF h hb hχ hχV hδ hτ q hp
  · simp only [indicator_of_notMem hp,smul_zero,add_zero]
end SR.RM
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.RM
open SR.SM SR.WE SR.zae
open SR.zav (displacement)
open Set Filter
lemma ZNQ {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {U:Set Base} (h:zb6 F U) {b:Base→ ℝ}
    (hb:ContDiffOn ℝ ∞ b U) (δ:ℝ) {τ s K C:ℝ}
    (hτ:0 < τ) (hs:0 < s) (hτs:τ≤ s) (hs1:s≤ 1) (hK:0≤ K) (hC:0≤ C)
    (q m:ℕ)
    (hc:zbX (fun p=>complexify (F p)) U s (m + q + 1) K)
    (hbV:WB U s (m + q + 1) C (zc1 δ τ b F)):
    let Z:=zbR τ (fun p=>complexify (F p)) (zc1 δ τ b F) (fun _=>0) q
    ContDiffOn ℝ ∞ (realOsc τ Z) U∧
    WB U τ m (2 ^ m * ((1 + zhh 4 m K q) * C)) (realOsc τ Z)∧
    WB U τ m
      (2 ^ m * (zck 4 (m + q) K ^ (q + 1) * (τ / s) ^ (q + 1) * C))
      (zbA F (realOsc τ Z)):=by
  dsimp only
  have hv:=zmO hF h δ τ hb
  have hd:=h.zet hF
  have hm:=zgZ τ hd hv.smooth (f:=fun _=>0) contDiffOn_const q
  have ha:=zQv hτ (zfV hF) hd hs hτs hs1 hK hC
    hv.smooth hv.perpX hv.perpY hv.perpSecond q m hc hbV
  have hzero:WB U s (m + q + 1) C (fun _:Base=>(0:Fin 3→ ℂ)):=
    (zdF U s _).mono_const hC
  have hr:=zCc hτ (zfV hF) hd hs hs1 hK hC
    (f:=fun _=>0) contDiffOn_const hv.smooth hv.perpX hv.perpY hv.perpSecond q m
    hc.tozpB hzero hbV
  refine ⟨zrD hm τ,?_,?_⟩
  · exact zvw h.isOpen hτ hτs
      (mul_nonneg (add_nonneg zero_le_one (znY 4 m q hK)) hC) hm ha
  · have hR:=zy4 τ hd hm (f:=fun _=>0) contDiffOn_const
    have hpos:0≤ zck 4 (m + q) K ^ (q + 1) * (τ / s) ^ (q + 1) * C:=by
      have hcpos:=zf7 4 (m + q) hK
      positivity
    have hr':=zvw h.isOpen hτ hτs hpos hR hr
    apply hr'.congr
    intro p hp
    have hx:=zxu (hF.differentiable (by simp) p)
      (hm.contDiffAt (h.isOpen.mem_nhds hp) |>.differentiableAt (by simp)) τ (fun _=>0)
    have hz:realOsc τ (fun _:Base=>(0:Fin 3→ ℂ)) p=0:=by
      ext i
      simp [realOsc,oscillate,zav.realPart]
    rw [hz,sub_zero] at hx
    exact hx
end SR.RM
namespace SR.RM
open SR.SM SR.WE SR.zae
open SR.zav (displacement)
open Set Filter
lemma ZXq {F:RField 4} {χ e:Base→ Base}
    (hFe:ContDiff ℝ ∞ (F ∘ e)) {U V:Set Base} (hU:IsOpen U)
    (h:zb6 (F ∘ e) V)
    (hχ:ContDiffOn ℝ ∞ χ U) (hχV:MapsTo χ U V) (hinv:EqOn (e ∘ χ) id U)
    {b:Base→ ℝ} (hb:ContDiffOn ℝ ∞ b V) (δ:ℝ)
    {τ s K C J D:ℝ} (hτ:0 < τ) (hs:0 < s) (hτs:τ≤ s) (hs1:s≤ 1)
    (hK:0≤ K) (hC:0≤ C) (hJ:1≤ J) (hD:0≤ D) (q m:ℕ)
    (hc:zbX (fun p=>complexify ((F ∘ e) p)) V s (m + q + 1) K)
    (hbV:WB V s (m + q + 1) C (zc1 δ τ b (F ∘ e)))
    (hχc: ∀ j,1≤ j→ j≤ m→ ∀ p∈ U,‖iteratedFDerivWithin ℝ j χ U p‖ ≤ J)
    (hχb: ∀ v,‖v‖ ≤ 1→ WB U τ m D (zaa v χ)):
    let X:=displacement τ (fun p=>(χ p).1) (zkv δ τ (F ∘ e) b q χ)
    let E:=2 ^ m * (zck 4 (m + q) K ^ (q + 1) * (τ / s) ^ (q + 1) * C)
    ContDiffOn ℝ ∞ X U∧
    WB U τ m
      ((m.factorial:ℝ) * (2 ^ m * ((1 + zhh 4 m K q) * C)) * J ^ m) X∧
    WB U τ m
      (4 * (2 ^ m * (2 ^ m * ((m.factorial:ℝ) * E * J ^ m) * D) * D))
      (zbA F X):=by
  let Z:=zbR τ (fun p=>complexify ((F ∘ e) p))
    (zc1 δ τ b (F ∘ e)) (fun _=>0) q
  have hh:=ZNQ hFe h hb δ hτ hs hτs hs1 hK hC q m hc hbV
  dsimp only at hh ⊢
  have hxdef:displacement τ (fun p=>(χ p).1)
      (zkv δ τ (F ∘ e) b q χ)=realOsc τ Z ∘ χ:=
    (ZNE τ Z χ).symm
  rw [hxdef]
  have hsizepos:0≤ 2 ^ m * ((1 + zhh 4 m K q) * C):=by
    have hpos:=znY 4 m q hK
    positivity
  have herrorpos:0≤ 2 ^ m *
      (zck 4 (m + q) K ^ (q + 1) * (τ / s) ^ (q + 1) * C):=by
    have hpos:=zf7 4 (m + q) hK
    positivity
  have hτ1:=hτs.trans hs1
  have hxsm:ContDiffOn ℝ ∞ (realOsc τ Z) V:=hh.1
  have hR:=zgJ h.isOpen hFe.contDiffOn hxsm
  have hRC:=hR.comp hχ hχV
  refine ⟨hxsm.comp hχ hχV,?_,?_⟩
  · change WB U τ m _ (realOsc τ Z ∘ χ)
    exact hh.2.1.zgY hU.uniqueDiffOn h.isOpen.uniqueDiffOn hτ hτ1 hJ
      hsizepos hχ hxsm hχV hχc
  · have hRCB:=hh.2.2.zgY hU.uniqueDiffOn h.isOpen.uniqueDiffOn hτ hτ1 hJ
      herrorpos hχ hR hχV hχc
    have hpull:=zHO hU hτ (by positivity) hD hRC hχ hRCB hχb
    apply hpull.congr
    intro p hp
    have hi:(F ∘ e) ∘ χ=ᶠ[nhds p] F:=by
      filter_upwards [hU.mem_nhds hp] with x hx
      exact congrArg F (hinv hx)
    change zbA F (realOsc τ Z ∘ χ) p=_
    rw [← ZdZ hi]
    exact zGd (hFe.differentiable (by simp) (χ p))
      (hxsm.contDiffAt (h.isOpen.mem_nhds (hχV hp)) |>.differentiableAt (by simp))
      (hχ.contDiffAt (hU.mem_nhds hp) |>.differentiableAt (by simp))
end SR.RM
namespace SR.RM
open SR.SM SR.WE SR.zae
open SR.zdV Set Filter
open SR.zav (displacement)
lemma ZNr {n:ℕ} {U S:Set Base} (hU:IsOpen U)
    (hS:IsClosed S) (hSU:S ⊆ U) (F X:RField n)
    (hz: ∀ p∈ U,p ∉ S→ X p=0):
    zbA F (U.indicator X)=U.indicator (zbA F X):=by
  classical
  funext p
  by_cases hp:p∈ U
  · rw [indicator_of_mem hp]
    apply zsN
    filter_upwards [hU.mem_nhds hp] with x hx
    exact indicator_of_mem hx X
  · rw [indicator_of_notMem hp]
    have hzero:U.indicator X=ᶠ[nhds p] fun _=>0:=
      notMem_tsupport_iff_eventuallyEq.mp (fun hh=>hp (hSU ((zlF hS hz) hh)))
    rw [zsN hzero,zBd]
lemma ZuJ {n:ℕ} (U:Set Base) (τ:ℝ) (φ:Base→ ℝ) (Z:Field n):
    displacement τ φ (U.indicator Z)=U.indicator (displacement τ φ Z):=by
  classical
  funext p
  by_cases hp:p∈ U
  · simp only [indicator_of_mem hp,displacement]
  · rw [indicator_of_notMem hp]
    apply znR
    exact indicator_of_notMem hp Z
lemma ZXy {F:RField 4} {χ e:Base→ Base}
    (hFe:ContDiff ℝ ∞ (F ∘ e)) {U V S:Set Base} (hU:IsOpen U)
    (h:zb6 (F ∘ e) V) (hS:IsClosed S) (hSU:S ⊆ U)
    (hχ:ContDiffOn ℝ ∞ χ U) (hχV:MapsTo χ U V) (hinv:EqOn (e ∘ χ) id U)
    {ψ u:Base→ ℝ} (hb:ContDiffOn ℝ ∞ (zb0 ψ u) V)
    (hsp: ∀ p∈ U,χ p∈ tsupport ψ→ p∈ S) (δ:ℝ)
    {τ s K C J D:ℝ} (hτ:0 < τ) (hs:0 < s) (hτs:τ≤ s) (hs1:s≤ 1)
    (hK:0≤ K) (hC:0≤ C) (hJ:1≤ J) (hD:0≤ D) (q m:ℕ)
    (hc:zbX (fun p=>complexify ((F ∘ e) p)) V s (m + q + 1) K)
    (hbV:WB V s (m + q + 1) C (zc1 δ τ (zb0 ψ u) (F ∘ e)))
    (hχc: ∀ j,1≤ j→ j≤ m→ ∀ p∈ U,‖iteratedFDerivWithin ℝ j χ U p‖ ≤ J)
    (hχb: ∀ v,‖v‖ ≤ 1→ WB U τ m D (zaa v χ)):
    let X:=displacement τ (fun p=>(χ p).1)
      (U.indicator (zkv δ τ (F ∘ e) (zb0 ψ u) q χ))
    let E:=2 ^ m * (zck 4 (m + q) K ^ (q + 1) * (τ / s) ^ (q + 1) * C)
    ContDiff ℝ ∞ X∧tsupport X ⊆ S∧
    WB univ τ m
      ((m.factorial:ℝ) * (2 ^ m * ((1 + zhh 4 m K q) * C)) * J ^ m) X∧
    WB univ τ m
      (4 * (2 ^ m * (2 ^ m * ((m.factorial:ℝ) * E * J ^ m) * D) * D))
      (zbA F X):=by
  dsimp only
  rw [ZuJ]
  have hh:=ZXq hFe hU h hχ hχV hinv hb δ hτ hs hτs hs1
    hK hC hJ hD q m hc hbV hχc hχb
  dsimp only at hh
  have hzA:=zvO hsp δ τ (F ∘ e) u q
  have hz: ∀ p∈ U,p ∉ S→ displacement τ (fun p=>(χ p).1)
      (zkv δ τ (F ∘ e) (zb0 ψ u) q χ) p=0:=by
    intro p hp hn
    exact znR τ _ (hzA p hp hn)
  have hJ0:0≤ J:=zero_le_one.trans hJ
  have hsizepos:=znY 4 m q hK
  have herrorpos:=zf7 4 (m + q) hK
  refine ⟨zmD hU hS hSU hh.1 hz,
    zlF hS hz,
    hh.2.1.zl1 hU hS hSU (by positivity) hz,?_⟩
  rw [ZNr hU hS hSU _ _ hz]
  apply hh.2.2.zl1 hU hS hSU (by positivity)
  intro p hp hn
  have heq:displacement τ (fun p=>(χ p).1)
      (zkv δ τ (F ∘ e) (zb0 ψ u) q χ)=ᶠ[nhds p] fun _=>0:=by
    filter_upwards [hU.mem_nhds hp,hS.isOpen_compl.mem_nhds hn] with x hxU hxS
    exact hz x hxU hxS
  rw [zsN heq,zBd]
end SR.RM
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.zae
open SR.SM SR.RM SR.zdV
open SR.WE SR.zbx
open Set
public structure zdu (U V:Set Base) (s r ρ R:ℝ) (reference:Base→ Tensor)
    (F:RField 4) (ψ:Base→ ℝ) (Q:Base→ Tensor→L[ℝ] ℝ) (χ e:Base→ Base):Prop where
  openU:IsOpen U
  smoothF:ContDiff ℝ ∞ F
  domain:zb6 F V
  smoothPsi:ContDiffOn ℝ ∞ ψ V
  smoothQ:ContDiffOn ℝ ∞ Q V
  smoothChi:ContDiffOn ℝ ∞ χ U
  smoothInv:ContDiffOn ℝ ∞ e V
  chiInto:MapsTo χ U V
  invInto:MapsTo e V U
  smoothPullback:ContDiffOn ℝ ∞ (zcS χ) U
  margin: ∀ p∈ V,ρ + ‖Q p‖ * r≤ coefficient Q e reference p∧
    coefficient Q e reference p≤ R - ‖Q p‖ * r
public structure Budgets (U V:Set Base) (s:ℝ) (F:RField 4) (ψ:Base→ ℝ)
    (Q:Base→ Tensor→L[ℝ] ℝ) (χ e:Base→ Base) where
  inv:ℕ→ ℝ
  chi:ℕ→ ℝ
  psi:ℕ→ ℝ
  forms:ℕ→ ℝ
  pull:ℕ→ ℝ
  normal:ℕ→ ℝ
  mode:ℕ→ ℝ
  inv_pos: ∀ m,1≤ inv m
  chi_pos: ∀ m,1≤ chi m
  psi_pos: ∀ m,1≤ psi m
  forms_pos: ∀ m,1≤ forms m
  pull_pos: ∀ m,1≤ pull m
  normal_pos: ∀ m,1≤ normal m
  mode_pos: ∀ m,1≤ mode m
  inv_bound: ∀ m j,1≤ j→ j≤ m→ ∀ p∈ V,‖iteratedFDerivWithin ℝ j e V p‖ ≤ inv m
  chi_bound: ∀ m j,1≤ j→ j≤ m→ ∀ p∈ U,‖iteratedFDerivWithin ℝ j χ U p‖ ≤ chi m
  psi_bound: ∀ m,WB V s m (psi m) ψ
  forms_bound: ∀ m,WB V s m (forms m) Q
  pull_bound: ∀ m,WB U s m (pull m) (zcS χ)
  normal_bound: ∀ m,WB V s m (normal m) (zdb F)
  mode_bound: ∀ m,zbX (fun p=>complexify (F p)) V s m (mode m)
variable {U V:Set Base} {s r ρ R:ℝ} {reference:Base→ Tensor}
  {F:RField 4} {ψ:Base→ ℝ} {Q:Base→ Tensor→L[ℝ] ℝ} {χ e:Base→ Base}
public def zfY (d:Budgets U V s F ψ Q χ e) (m:ℕ):ℝ:=
  2 ^ m * d.forms m * (m.factorial:ℝ) * d.inv m ^ m
lemma zwL (d:Budgets U V s F ψ Q χ e) (m:ℕ):0≤ zfY d m:=by
  have hp:=le_trans zero_le_one (d.forms_pos m)
  have hj:=le_trans zero_le_one (d.inv_pos m)
  unfold zfY
  positivity
lemma zdu.zgh (h:zdu U V s r ρ R reference F ψ Q χ e)
    (hρ:0 < ρ) {A:Base→ Tensor} (hA:ContDiffOn ℝ ∞ A U)
    (hball:zaW U reference r A):
    ContDiffOn ℝ ∞ (zb0 ψ (coefficient Q e A)) V:=by
  have hR:=zoG h.invInto h.margin hball
  exact zy3 h.smoothPsi
    (zpU h.smoothQ h.smoothInv h.invInto hA)
    (fun p hp=>hρ.trans_le (hR hp).1)
lemma zdu.zCu
    (h:zdu U V s r ρ R reference F ψ Q χ e)
    (d:Budgets U V s F ψ Q χ e) (hs:0 < s) (hs1:s≤ 1) (hρ:0 < ρ) (n:ℕ) (C:ℝ):
    ∃ A0:ℝ,1≤ A0∧ ∀ (A B:Base→ Tensor) (D:ℝ),0≤ C→ 0≤ D→
      ContDiffOn ℝ ∞ A U→ ContDiffOn ℝ ∞ B U→
      zaW U reference r A→ zaW U reference r B→
      WB U s n C A→ WB U s n C B→
      WB U s n D (A - B)→
      WB V s n A0 (zb0 ψ (coefficient Q e A))∧
      WB V s n A0 (zb0 ψ (coefficient Q e B))∧
      WB V s n (A0 * zfY d n * D)
        (fun p=>zb0 ψ (coefficient Q e A) p - zb0 ψ (coefficient Q e B) p):=by
  let C':=max 1 (zfY d n * C)
  obtain ⟨A0,hA0,hb⟩:=zC1 (R:=R) h.domain.isOpen.uniqueDiffOn hρ
    (show 1≤ C' from le_max_left _ _) (le_trans zero_le_one (d.psi_pos n)) n
  refine ⟨A0,hA0,?_⟩
  intro A B D hC hD hA hB hballA hballB hbA hbB hbD
  have hcoeff (X:Base→ Tensor) (hX:ContDiffOn ℝ ∞ X U)
      (hbX:WB U s n C X):WB V s n C' (coefficient Q e X):=
    (zHI h.openU.uniqueDiffOn h.domain.isOpen.uniqueDiffOn hs hs1
      (d.inv_pos n) (le_trans zero_le_one (d.forms_pos n)) hC h.smoothQ h.smoothInv
      h.invInto hX (d.inv_bound n) (d.forms_bound n) hbX).mono_const (le_max_right _ _)
  have hdiff:=zQr h.openU.uniqueDiffOn h.domain.isOpen.uniqueDiffOn
    hs hs1 (d.inv_pos n) (le_trans zero_le_one (d.forms_pos n)) hD h.smoothQ h.smoothInv
    h.invInto hA hB (d.inv_bound n) (d.forms_bound n) hbD
  have hu:=zpU h.smoothQ h.smoothInv h.invInto hA
  have hv:=zpU h.smoothQ h.smoothInv h.invInto hB
  have hh:=hb s (zfY d n * D) ψ (coefficient Q e A) (coefficient Q e B) hs
    (mul_nonneg (zwL d n) hD) h.smoothPsi hu hv
    (zoG h.invInto h.margin hballA)
    (zoG h.invInto h.margin hballB) (d.psi_bound n) (hcoeff A hA hbA)
    (hcoeff B hB hbB) hdiff
  refine ⟨hh.1,hh.2.1,?_⟩
  simpa only [mul_assoc] using hh.2.2
end SR.zae
namespace SR.zae
open SR.SM SR.RM SR.zdV
open SR.WE SR.zbx
open Set
variable {U V:Set Base} {s r ρ R:ℝ} {reference:Base→ Tensor}
  {F:RField 4} {ψ:Base→ ℝ} {Q:Base→ Tensor→L[ℝ] ℝ} {χ e:Base→ Base}
public def zi6 (d:Budgets U V s F ψ Q χ e) (m:ℕ):ℝ:=
  2 ^ m * d.pull m * (m.factorial:ℝ) * d.chi m ^ m
lemma Xut (d:Budgets U V s F ψ Q χ e) (m:ℕ):0≤ zi6 d m:=by
  have hp:=le_trans zero_le_one (d.pull_pos m)
  have hj:=le_trans zero_le_one (d.chi_pos m)
  unfold zi6
  positivity
lemma zdu.zHs (h:zdu U V s r ρ R reference F ψ Q χ e)
    (d:Budgets U V s F ψ Q χ e) (hs:0 < s) (hs1:s≤ 1)
    {m:ℕ} {D:ℝ} {g:Base→ Tensor} (hD:0≤ D) (hg:ContDiffOn ℝ ∞ g V)
    (hb:WB V s m D g):WB U s m (zi6 d m * D)
      (fun p=>zcS χ p (g (χ p))):=by
  have hc:=hb.zgY h.openU.uniqueDiffOn h.domain.isOpen.uniqueDiffOn hs hs1
    (d.chi_pos m) hD h.smoothChi hg h.chiInto (d.chi_bound m)
  have hchi:=le_trans zero_le_one (d.chi_pos m)
  have hh:=(d.pull_bound m).clm_apply h.openU.uniqueDiffOn hs.le
    (le_trans zero_le_one (d.pull_pos m)) (by positivity) h.smoothPullback
    (hg.comp h.smoothChi h.chiInto) hc
  convert hh using 1 <;> try rfl
  dsimp [zi6]
  ring
lemma zdu.zAi (h:zdu U V s r ρ R reference F ψ Q χ e)
    (hρ:0 < ρ) {A:Base→ Tensor} (hA:ContDiffOn ℝ ∞ A U)
    (hball:zaW U reference r A) (δ:ℝ) (q:ℕ) (η:ℝ):
    ContDiffOn ℝ ∞ (zj0 δ s F ψ Q χ e q η A) U:=by
  exact h.smoothPullback.clm_apply
    ((znI h.smoothF h.domain (h.zgh hρ hA hball) δ (η * s) q).comp
      h.smoothChi h.chiInto)
lemma zdu.ZEJ (h:zdu U V s r ρ R reference F ψ Q χ e)
    (d:Budgets U V s F ψ Q χ e) (hs:0 < s) (hs1:s≤ 1) (hρ:0 < ρ)
    {δ:ℝ} (hδ:0 < δ) (q m:ℕ) (C:ℝ):
    ∃ β κ:ℝ,1≤ β∧1≤ κ∧ ∀ (η:ℝ),0 < η→ η≤ 1→
      ∀ (A B:Base→ Tensor) (D:ℝ),0≤ C→ 0≤ D→
      ContDiffOn ℝ ∞ A U→ ContDiffOn ℝ ∞ B U→
      zaW U reference r A→ zaW U reference r B→
      WB U s (m + (q + 2)) C A→ WB U s (m + (q + 2)) C B→
      WB U s (m + (q + 2)) D (A - B)→
      WB U s m (η * β) (zj0 δ s F ψ Q χ e q η A)∧
      WB U s m (κ * η * D)
        (zj0 δ s F ψ Q χ e q η A - zj0 δ s F ψ Q χ e q η B):=by
  let n:=m + q + 2
  obtain ⟨a,ha,hb⟩:=h.zCu d hs hs1 hρ n C
  let Z:=zhO 4 m (d.mode n) q * (Real.sqrt 2 * 2 ^ n * d.normal n) ^ 2 * a ^ 2
  have hz:0≤ Z:=mul_nonneg (mul_nonneg
    (zEZ 4 m q (le_trans zero_le_one (d.mode_pos n))) (sq_nonneg _)) (sq_nonneg _)
  refine ⟨max 1 (zi6 d m * Z),max 1 (zi6 d m * (2 * Z * zfY d n)),
    le_max_left _ _,le_max_left _ _,?_⟩
  intro η hη hη1 A B D hC hD hA hB hballA hballB hbA hbB hbD
  have hn:m + (q + 2)=n:=by dsimp [n]; omega
  rw [hn] at hbA hbB hbD
  obtain ⟨haA,haB,haD⟩:=hb A B D hC hD hA hB hballA hballB hbA hbB hbD
  have hsa:=h.zgh hρ hA hballA
  have hsb:=h.zgh hρ hB hballB
  have hτs:η * s≤ s:=by nlinarith
  have hcancel:η * s / s=η:=mul_div_cancel_right₀ _ hs.ne'
  have hval:=Zi2 h.smoothF h.domain hsa hδ (mul_pos hη hs) hs hτs hs1
    (le_trans zero_le_one (d.mode_pos n)) (le_trans zero_le_one ha)
    (le_trans zero_le_one (d.normal_pos n)) q m (d.mode_bound n) haA (d.normal_bound n)
  have hval':WB V s m (Z * η)
      (zhP δ (η * s) F (zb0 ψ (coefficient Q e A)) q):=by
    convert hval using 1
    rw [hcancel]
    dsimp [Z,n]
    ring
  have hv:=h.zHs d hs hs1 (mul_nonneg hz hη.le)
    (znI h.smoothF h.domain hsa δ (η * s) q) hval'
  have hdiff:=Zi3 h.smoothF h.domain hsa hsb hδ
    (mul_pos hη hs) hs hτs hs1 (le_trans zero_le_one (d.mode_pos n))
    (le_trans zero_le_one ha) (mul_nonneg (mul_nonneg (le_trans zero_le_one ha)
      (zwL d n)) hD) (le_trans zero_le_one (d.normal_pos n)) q m
    (d.mode_bound n) haA haB haD (d.normal_bound n)
  have hdiff':WB V s m (2 * Z * zfY d n * D * η)
      (fun p=>zhP δ (η * s) F (zb0 ψ (coefficient Q e A)) q p -
        zhP δ (η * s) F (zb0 ψ (coefficient Q e B)) q p):=by
    convert hdiff using 1
    rw [hcancel]
    dsimp [Z,n]
    ring
  have hi:=zwL d n
  have hd:=h.zHs d hs hs1 (by positivity)
    ((znI h.smoothF h.domain hsa δ (η * s) q).sub
      (znI h.smoothF h.domain hsb δ (η * s) q)) hdiff'
  constructor
  · apply hv.mono_const
    calc
      _=η * (zi6 d m * Z):=by ring
      _≤ _:=mul_le_mul_of_nonneg_left (le_max_right _ _) hη.le
  · have hbound:zi6 d m * (2 * Z * zfY d n * D * η)≤
        max 1 (zi6 d m * (2 * Z * zfY d n)) * η * D:=by
      calc
        _=(zi6 d m * (2 * Z * zfY d n)) * (η * D):=by ring
        _≤ _:=by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (le_max_right 1
          (zi6 d m * (2 * Z * zfY d n))) (mul_nonneg hη.le hD)
    apply (hd.mono_const hbound).congr
    intro p hp
    exact (map_sub (zcS χ p) _ _).symm
end SR.zae
namespace SR.zae
open SR.SM SR.RM SR.zdV
open SR.WE SR.zbx
open Set
lemma ZjL {U V:Set Base} {s r ρ R:ℝ} {reference:Base→ Tensor}
    {F:RField 4} {ψ:Base→ ℝ} {Q:Base→ Tensor→L[ℝ] ℝ} {χ e:Base→ Base}
    (h:zdu U V s r ρ R reference F ψ Q χ e)
    (d:Budgets U V s F ψ Q χ e) (hs:0 < s) (hs1:s≤ 1) (hρ:0 < ρ)
    {δ:ℝ} (hδ:0 < δ) (q:ℕ):
    ∃ B K:ℕ→ ℝ→ ℝ,zdd U s reference r (q + 2)
      (zj0 δ s F ψ Q χ e q) B K:=by
  choose β κ hβ hκ hb using fun m C=>h.ZEJ d hs hs1 hρ hδ q m C
  refine ⟨β,κ,?_⟩
  constructor
  · intro m C hC
    exact hβ m C
  · intro m C hC
    exact hκ m C
  · intro η hη hη1 A hA hball
    exact h.zAi hρ hA hball δ q η
  · intro η hη hη1 m C A hC hA hball hAB
    have hzero:WB U s (m + (q + 2)) 0 (A - A):=by
      apply (zdF U s (m + (q + 2)) (F:=Tensor)).congr
      intro p hp
      simp
    exact (hb m C η hη hη1 A A 0 (le_trans zero_le_one hC) le_rfl hA hA hball hball
      hAB hAB hzero).1
  · intro η hη hη1 m C D A B hC hD hA hB hballA hballB hbA hbB hbD
    exact (hb m C η hη hη1 A B D (le_trans zero_le_one hC) hD hA hB hballA hballB
      hbA hbB hbD).2
end SR.zae
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.RM
open SR.SM SR.zae SR.WE
open SR.zdV Set Filter
open SR.zav (displacement zew)
public structure zeM (F:RField 4) (φ ψ:Base→ ℝ) (S:Set Base) where
  U:Set Base
  V:Set Base
  χ:Base→ Base
  e:Base→ Base
  openU:IsOpen U
  closedS:IsClosed S
  supportU:S ⊆ U
  smoothFe:ContDiff ℝ ∞ (F ∘ e)
  domain:zb6 (F ∘ e) V
  smoothχ:ContDiffOn ℝ ∞ χ U
  maps:MapsTo χ U V
  inverse:EqOn (e ∘ χ) id U
  phase: ∀ p∈ U,(χ p).1=φ p
  cutoff: ∀ p∈ U,χ p∈ tsupport ψ→ p∈ S
public def zeM.amplitude {F:RField 4} {φ ψ:Base→ ℝ} {S:Set Base}
    (c:zeM F φ ψ S) (u:Base→ ℝ) (δ τ:ℝ) (q:ℕ):Field 4:=
  c.U.indicator (zkv δ τ (F ∘ c.e) (zb0 ψ u) q c.χ)
public structure zcJ {F:RField 4} {φ ψ:Base→ ℝ} {S:Set Base}
    (c:zeM F φ ψ S) (u:Base→ ℝ) (τ s:ℝ) (q m:ℕ) where
  K:ℝ
  C:ℝ
  N:ℝ
  J:ℝ
  D:ℝ
  nonnegK:0≤ K
  nonnegC:0≤ C
  nonnegN:0≤ N
  oneLEJ:1≤ J
  nonnegD:0≤ D
  smoothAmplitude:ContDiffOn ℝ ∞ (zb0 ψ u) c.V
  coefficients:zbX (fun p=>complexify ((F ∘ c.e) p))
    c.V s (m + q + 1) K
  amplitude:WB c.V s (m + q + 1) C (zb0 ψ u)
  normal:WB c.V s (m + q + 1) N (zdb (F ∘ c.e))
  coordinate: ∀ j,1≤ j→ j≤ m→ ∀ p∈ c.U,
    ‖iteratedFDerivWithin ℝ j c.χ c.U p‖ ≤ J
  coordinateDerivative: ∀ v,‖v‖ ≤ 1→ WB c.U τ m D (zaa v c.χ)
public def zcJ.zkX {F:RField 4} {φ ψ:Base→ ℝ} {S:Set Base}
    {c:zeM F φ ψ S} {u:Base→ ℝ} {τ s:ℝ} {q m:ℕ}
    (b:zcJ c u τ s q m):ℝ:=Real.sqrt 2 * 2 ^ (m + q + 1) * b.C * b.N
public def zcJ.size {F:RField 4} {φ ψ:Base→ ℝ} {S:Set Base}
    {c:zeM F φ ψ S} {u:Base→ ℝ} {τ s:ℝ} {q m:ℕ}
    (b:zcJ c u τ s q m):ℝ:=
  (m.factorial:ℝ) * (2 ^ m * ((1 + zhh 4 m b.K q) * b.zkX)) * b.J ^ m
public def zcJ.residual {F:RField 4} {φ ψ:Base→ ℝ} {S:Set Base}
    {c:zeM F φ ψ S} {u:Base→ ℝ} {τ s:ℝ} {q m:ℕ}
    (b:zcJ c u τ s q m):ℝ:=
  4 * (2 ^ m * (2 ^ m * ((m.factorial:ℝ) *
    (2 ^ m * (zck 4 (m + q) b.K ^ (q + 1) * (τ / s) ^ (q + 1) * b.zkX)) *
    b.J ^ m) * b.D) * b.D)
lemma zeM.zgh {F:RField 4} {φ ψ u:Base→ ℝ} {S:Set Base}
    (c:zeM F φ ψ S) (hu:ContDiffOn ℝ ∞ (zb0 ψ u) c.V)
    (δ τ:ℝ) (q:ℕ):
    ContDiff ℝ ∞ (c.amplitude u δ τ q)∧tsupport (c.amplitude u δ τ q) ⊆ S:=by
  have hz:=zvO c.cutoff δ τ (F ∘ c.e) u q
  exact ⟨zmD c.openU c.closedS c.supportU
    (zTO c.smoothFe c.domain hu c.smoothχ c.maps δ τ q) hz,
    zlF c.closedS hz⟩
lemma zeM.ZuK {F:RField 4} {φ ψ u:Base→ ℝ} {S:Set Base}
    (c:zeM F φ ψ S) {δ τ s:ℝ} (hδ:0≤ δ)
    (hτ:0 < τ) (hs:0 < s) (hτs:τ≤ s) (hs1:s≤ 1) {q m:ℕ}
    (b:zcJ c u τ s q m):
    let X:=displacement τ φ (c.amplitude u δ τ q)
    ContDiff ℝ ∞ X∧tsupport X ⊆ S∧
    WB univ τ m (b.size * (δ * τ)) X∧
    WB univ τ m (b.residual * (δ * τ)) (zbA F X):=by
  have hbV:=zvu c.smoothFe c.domain hδ hτ.le hs b.nonnegC b.nonnegN
    b.smoothAmplitude b.amplitude b.normal
  have hseedpos:0≤ b.zkX:=by
    dsimp [zcJ.zkX]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by positivity)) b.nonnegC) b.nonnegN
  have hh:=ZXy c.smoothFe c.openU c.domain c.closedS c.supportU
    c.smoothχ c.maps c.inverse b.smoothAmplitude c.cutoff δ hτ hs hτs hs1 b.nonnegK
    (mul_nonneg hseedpos (mul_nonneg hδ hτ.le)) b.oneLEJ b.nonnegD q m b.coefficients hbV
    b.coordinate b.coordinateDerivative
  dsimp only at hh ⊢
  have he:displacement τ (fun p=>(c.χ p).1) (c.amplitude u δ τ q)=
      displacement τ φ (c.amplitude u δ τ q):=by
    funext p
    by_cases hp:p∈ c.U
    · simp only [displacement,c.phase p hp]
    · have hz:c.amplitude u δ τ q p=0:=indicator_of_notMem hp _
      rw [znR τ _ hz,znR τ _ hz]
  simp only [zeM.amplitude] at he ⊢
  rw [he] at hh
  refine ⟨hh.1,hh.2.1,?_,?_⟩
  · convert hh.2.2.1 using 1; simp only [zcJ.size,zcJ.zkX]; ring
  · convert hh.2.2.2 using 1; simp only [zcJ.residual,zcJ.zkX]; ring
end SR.RM
namespace SR.RM
open SR.SM SR.zae SR.WE
open SR.zdV Set Filter
open SR.zav (displacement zew)
lemma zXb {ι:Type*} [Fintype ι] {F:RField 4}
    (hF:ContDiff ℝ ∞ F) {φ ψ u:ι→ Base→ ℝ} {S:ι→ Set Base}
    (c: ∀ i,zeM F (φ i) (ψ i) (S i))
    {δ τ s:ℝ} (hδ:0≤ δ) (hτ:0 < τ) (hs:0 < s) (hτs:τ≤ s) (hs1:s≤ 1)
    (q m:ℕ) (b: ∀ i,zcJ (c i) (u i) τ s q m):
    let Z:=fun i=>(c i).amplitude (u i) δ τ q
    let X:=zew τ φ Z
    (∀ i,ContDiff ℝ ∞ (Z i)∧tsupport (Z i) ⊆ S i)∧
    ContDiff ℝ ∞ X∧tsupport X ⊆ ⋃ i,S i∧
    WB univ τ m ((∑ i,(b i).size) * (δ * τ)) X∧
    WB univ τ m ((∑ i,(b i).residual) * (δ * τ)) (zbA F X):=by
  classical
  dsimp only
  have hh (i):=(c i).ZuK hδ hτ hs hτs hs1 (b i)
  have hsm:=fun i=>(hh i).1
  refine ⟨fun i=>(c i).zgh (b i).smoothAmplitude δ τ q,
    ContDiff.sum (fun i _=>hsm i),?_,?_,?_⟩
  · apply closure_minimal _ (isClosed_iUnion_of_finite fun i=>(c i).closedS)
    intro p hp
    by_contra hn
    apply hp
    apply Finset.sum_eq_zero
    intro i _
    exact image_eq_zero_of_notMem_tsupport
      (fun hh'=>hn (mem_iUnion.mpr ⟨i,(hh i).2.1 hh'⟩))
  · have hb:=WB.finset_sum isOpen_univ.uniqueDiffOn hτ.le Finset.univ _ _
      (fun i _=>(hsm i).contDiffOn) (fun i _=>(hh i).2.2.1)
    rwa [← Finset.sum_mul] at hb
  · have he (p):zbA F
        (zew τ φ (fun i=>(c i).amplitude (u i) δ τ q)) p=
        ∑ i,zbA F (displacement τ (φ i) ((c i).amplitude (u i) δ τ q)) p:=
      Zd0 F (fun i=>(hsm i).differentiable (by simp) p)
    have hb:=WB.finset_sum isOpen_univ.uniqueDiffOn hτ.le Finset.univ _ _
      (fun i _=>zgJ isOpen_univ hF.contDiffOn (hsm i).contDiffOn)
      (fun i _=>(hh i).2.2.2)
    rw [← Finset.sum_mul] at hb
    apply hb.congr
    intro p _
    exact he p
end SR.RM
namespace SR.RM
open SR.SM SR.zae SR.WE
open SR.zdV Set Filter
public def zcJ.zka {F:RField 4} {φ ψ:Base→ ℝ} {S:Set Base}
    {c:zeM F φ ψ S} {u:Base→ ℝ} {τ s:ℝ} {q m:ℕ}
    (b:zcJ c u τ s q m):ℝ:=
  (m.factorial:ℝ) * ((1 + zhh 4 m b.K q) * b.zkX) * b.J ^ m
lemma zeM.Zkg {F:RField 4} {φ ψ u:Base→ ℝ} {S:Set Base}
    (c:zeM F φ ψ S) {δ τ s:ℝ} (hδ:0≤ δ)
    (hτ:0 < τ) (hs:0 < s) (hτs:τ≤ s) (hs1:s≤ 1) {q m:ℕ}
    (b:zcJ c u τ s q m):
    WB univ s m (b.zka * (δ * τ)) (c.amplitude u δ τ q):=by
  have hv:=zmO c.smoothFe c.domain δ τ b.smoothAmplitude
  have hd:=c.domain.zet c.smoothFe
  have hm:=zgZ τ hd hv.smooth (f:=fun _=>0) contDiffOn_const q
  have hseedpos:0≤ b.zkX:=by
    unfold zcJ.zkX
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by positivity)) b.nonnegC) b.nonnegN
  have hbV:=zvu c.smoothFe c.domain hδ hτ.le hs b.nonnegC b.nonnegN
    b.smoothAmplitude b.amplitude b.normal
  have hbA:=zQv hτ (zfV c.smoothFe) hd hs hτs hs1
    b.nonnegK (mul_nonneg hseedpos (mul_nonneg hδ hτ.le))
    hv.smooth hv.perpX hv.perpY hv.perpSecond q m b.coefficients hbV
  have hcpos:=znY 4 m q b.nonnegK
  have hcomp:=hbA.zgY c.openU.uniqueDiffOn hd.isOpen.uniqueDiffOn hs hs1
    b.oneLEJ (by positivity) c.smoothχ hm c.maps b.coordinate
  have hJ:=zero_le_one.trans b.oneLEJ
  have hz:=zvO c.cutoff δ τ (F ∘ c.e) u q
  have hext:=hcomp.zl1 c.openU c.closedS c.supportU (by positivity) hz
  convert hext using 1 <;> (try simp only [zcJ.zka,zcJ.zkX]) <;> first | rfl | ring
end SR.RM
end
section
namespace SR
open Set Manifold
open scoped ContDiff Topology
open SM RM zdV
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
lemma zJF {V:Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {O S:Set M} {Z:M→ V}
    (hO:IsOpen O) (hS:IsClosed S) (hSO:S ⊆ O)
    (hZ:ContMDiffOn pM 𝓘(ℝ,V) ∞ Z O)
    (hz: ∀ x∈ O,x ∉ S→ Z x=0):
    ContMDiff pM 𝓘(ℝ,V) ∞ (O.indicator Z)∧
      tsupport (O.indicator Z) ⊆ S:=by
  classical
  have hs:tsupport (O.indicator Z) ⊆ S:=by
    apply closure_minimal _ hS
    intro x hx
    by_contra hxS
    by_cases hxO:x∈ O
    · exact hx (by rw [indicator_of_mem hxO,hz x hxO hxS])
    · exact hx (indicator_of_notMem hxO Z)
  refine ⟨contMDiff_of_tsupport (fun x hx=> ?_),hs⟩
  have hxO:x∈ O:=hSO (hs hx)
  apply ((hZ x hxO).contMDiffAt (hO.mem_nhds hxO)).congr_of_eventuallyEq
  filter_upwards [hO.mem_nhds hxO] with y hy
  exact indicator_of_mem hy Z
public structure zto (F:M→ Space) (S:Set M) where
  source:Set M
  target:Set SM.Base
  coord:M→ SM.Base
  model:RField 4
  open_source:IsOpen source
  closed_support:IsClosed S
  support_source:S ⊆ source
  smooth_coord:ContMDiffOn pM 𝓘(ℝ,SM.Base) ∞ coord source
  coord_target:MapsTo coord source target
  smooth_model:ContDiff ℝ ∞ model
  model_domain:zb6 model target
  represents:EqOn (model ∘ coord) (sC ∘ F) source
namespace zto
variable {F:M→ Space} {S:Set M}
public def increment (c:zto F S) (ψ u:SM.Base→ ℝ)
    (δ τ:ℝ) (q:ℕ):M→ Space:=
  c.source.indicator (fun x=>sC.symm
    (realOsc τ (zbR τ (fun y=>complexify (c.model y))
      (zc1 δ τ (zb0 ψ u) c.model) (fun _=>0) q) (c.coord x)))
lemma zYw (c:zto F S)
    {ψ u:SM.Base→ ℝ}
    (hb:ContDiffOn ℝ ∞ (zb0 ψ u) c.target)
    (hsp: ∀ x∈ c.source,c.coord x∈ tsupport ψ→ x∈ S)
    (δ τ:ℝ) (q:ℕ):
    ContMDiff pM sM ∞ (c.increment ψ u δ τ q)∧
      tsupport (c.increment ψ u δ τ q) ⊆ S:=by
  have hv:=zmO c.smooth_model c.model_domain δ τ hb
  have hz:=zgZ τ (c.model_domain.zet c.smooth_model)
    hv.smooth (f:=fun _=>0) contDiffOn_const q
  have hr:=zrD hz τ
  have hloc:=sC.symm.contDiff.contMDiff.comp_contMDiffOn
    (hr.contMDiffOn.comp c.smooth_coord c.coord_target)
  apply zJF c.open_source c.closed_support c.support_source hloc
  intro x hx hxS
  have hxψ:c.coord x ∉ tsupport ψ:=fun hp=>hxS (hsp x hx hp)
  have hm:zbR τ (fun y=>complexify (c.model y))
      (zc1 δ τ (zb0 ψ u) c.model) (fun _=>0) q (c.coord x)=0:=by
    simpa only [zkv,Function.comp_apply,id_eq] using
      zvO (U:=Set.univ) (S:=tsupport ψ) (χ:=id)
        (fun _ _ hp=>hp) δ τ c.model u q (c.coord x) (Set.mem_univ _) hxψ
  change sC.symm (realOsc τ (zbR τ
    (fun y=>complexify (c.model y))
    (zc1 δ τ (zb0 ψ u) c.model) (fun _=>0) q) (c.coord x))=0
  simp only [realOsc,oscillate,hm,smul_zero]
  have hzreal:zav.realPart (0:Fin 4→ ℂ)=0:=by ext i; rfl
  rw [hzreal,map_zero]
lemma XmQ (c:zto F S)
    (ψ u:SM.Base→ ℝ) (δ τ:ℝ) (q:ℕ)
    {x:M} (hx:x∈ c.source):
    sC (c.increment ψ u δ τ q x)=
      realOsc τ (zbR τ (fun y=>complexify (c.model y))
        (zc1 δ τ (zb0 ψ u) c.model) (fun _=>0) q) (c.coord x):=by
  rw [increment,indicator_of_mem hx,sC.apply_symm_apply]
lemma XmR (c:zto F S)
    (hS:IsCompact S) {ψ u:SM.Base→ ℝ}
    (hb:ContDiffOn ℝ ∞ (zb0 ψ u) c.target)
    (hsp: ∀ x∈ c.source,c.coord x∈ tsupport ψ→ x∈ S)
    (δ τ:ℝ) (q:ℕ):HasCompactSupport (c.increment ψ u δ τ q):=
  hS.of_isClosed_subset isClosed_closure (c.zYw hb hsp δ τ q).2
end zto
lemma XjH {ι:Type*} [Fintype ι]
    {F:M→ Space} {S:ι→ Set M} (c: ∀ i,zto F (S i))
    (ψ u:ι→ SM.Base→ ℝ)
    (hb: ∀ i,ContDiffOn ℝ ∞ (zb0 (ψ i) (u i)) (c i).target)
    (hsp: ∀ i x,x∈ (c i).source→ (c i).coord x∈ tsupport (ψ i)→ x∈ S i)
    (δ τ:ℝ) (q:ℕ):
    ContMDiff pM sM ∞ (fun x=> ∑ i,(c i).increment (ψ i) (u i) δ τ q x)∧
      tsupport (fun x=> ∑ i,(c i).increment (ψ i) (u i) δ τ q x) ⊆ ⋃ i,S i:=by
  classical
  have hloc (i):=(c i).zYw (hb i) (hsp i) δ τ q
  refine ⟨ContMDiff.sum (fun i _=>(hloc i).1),?_⟩
  apply closure_minimal _ (isClosed_iUnion_of_finite (fun i=>(c i).closed_support))
  intro x hx
  by_contra hnot
  have hz (i:ι):(c i).increment (ψ i) (u i) δ τ q x=0:=
    image_eq_zero_of_notMem_tsupport (fun h=>hnot (mem_iUnion.mpr ⟨i,(hloc i).2 h⟩))
  exact hx (by simp only [hz,Finset.sum_const_zero])
end SR
end
section
open scoped ContDiff BigOperators
namespace SR.WE
variable {A E:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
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
lemma WB.smul_real {U:Set A} (hU:UniqueDiffOn ℝ U)
    {s C D:ℝ} {m:ℕ} {c:A→ ℝ} {f:A→ E}
    (hs:0≤ s) (hC:0≤ C) (hD:0≤ D)
    (hc:ContDiffOn ℝ ∞ c U) (hf:ContDiffOn ℝ ∞ f U)
    (hbc:WB U s m C c) (hbf:WB U s m D f):
    WB U s m (2 ^ m * C * D) (fun x=>c x • f x):=by
  have h:=hbc.bilinear hU hs hC hD hc hf hbf (ContinuousLinearMap.lsmul ℝ ℝ)
  apply h.mono_const
  exact mul_le_of_le_one_left (by positivity) ContinuousLinearMap.opNorm_lsmul_le
lemma WB.finset_prod {ι:Type*} {U:Set A} (hU:UniqueDiffOn ℝ U)
    {s:ℝ} {m:ℕ} (hs:0≤ s) (a:Finset ι) (C:ι→ ℝ) (f:ι→ A→ ℝ)
    (hC: ∀ i∈ a,0≤ C i) (hf: ∀ i∈ a,ContDiffOn ℝ ∞ (f i) U)
    (hb: ∀ i∈ a,WB U s m (C i) (f i)):
    WB U s m ((2 ^ m) ^ a.card * ∏ i∈ a,C i) (fun x=> ∏ i∈ a,f i x):=by
  classical
  induction a using Finset.induction_on with
  | empty=>simpa using zyi U s m (1:ℝ)
  | @insert i a hi ih=>
    have hCa: ∀ j∈ a,0≤ C j:=fun j hj=>hC j (Finset.mem_insert_of_mem hj)
    have hfa: ∀ j∈ a,ContDiffOn ℝ ∞ (f j) U:=
      fun j hj=>hf j (Finset.mem_insert_of_mem hj)
    have hba: ∀ j∈ a,WB U s m (C j) (f j):=
      fun j hj=>hb j (Finset.mem_insert_of_mem hj)
    have hh:=(hb i (Finset.mem_insert_self i a)).mul_real hU hs
      (hC i (Finset.mem_insert_self i a))
      (mul_nonneg (by positivity) (Finset.prod_nonneg hCa))
      (hf i (Finset.mem_insert_self i a)) (contDiffOn_prod hfa) (ih hCa hfa hba)
    have he:2 ^ m * C i * ((2 ^ m) ^ a.card * ∏ j∈ a,C j)=
        (2 ^ m) ^ (a.card + 1) * (C i * ∏ j∈ a,C j):=by rw [pow_succ]; ring
    rw [he] at hh
    simpa only [Finset.card_insert_of_notMem hi,Finset.prod_insert hi] using hh
lemma WB.ZyJ {ι:Type*} {U:Set A} (hU:UniqueDiffOn ℝ U)
    {s:ℝ} {m:ℕ} (hs:0 < s) (a:Finset ι) (C:ι→ ℝ) (p:ι→ ℕ)
    (f:ι→ A→ ℝ) (hC: ∀ i∈ a,0≤ C i)
    (hf: ∀ i∈ a,ContDiffOn ℝ ∞ (f i) U)
    (hb: ∀ i∈ a,WB U s m (C i / s ^ p i) (f i)):
    WB U s m
      (((2 ^ m) ^ a.card * ∏ i∈ a,C i) / s ^ (∑ i∈ a,p i))
      (fun x=> ∏ i∈ a,f i x):=by
  have h:=WB.finset_prod hU hs.le a (fun i=>C i / s ^ p i) f
    (fun i hi=>div_nonneg (hC i hi) (pow_nonneg hs.le _)) hf hb
  simpa only [Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,mul_div_assoc] using h
lemma WB.ZyK {ι:Type*} {U:Set A} (hU:UniqueDiffOn ℝ U)
    {s:ℝ} {m p:ℕ} (hs:0 < s) (hs1:s≤ 1) (a:Finset ι)
    (C:ι→ ℝ) (loss:ι→ ℕ) (f:ι→ A→ E)
    (hC: ∀ i∈ a,0≤ C i) (hp: ∀ i∈ a,loss i≤ p)
    (hf: ∀ i∈ a,ContDiffOn ℝ ∞ (f i) U)
    (hb: ∀ i∈ a,WB U s m (C i / s ^ loss i) (f i)):
    WB U s m ((∑ i∈ a,C i) / s ^ p) (fun x=> ∑ i∈ a,f i x):=by
  have hm (i:ι) (hi:i∈ a):WB U s m (C i / s ^ p) (f i):=by
    apply (hb i hi).mono_const
    exact div_le_div_of_nonneg_left (hC i hi) (pow_pos hs p)
      (pow_le_pow_of_le_one hs.le hs1 (hp i hi))
  simpa only [Finset.sum_div] using
    WB.finset_sum hU hs.le a (fun i=>C i / s ^ p) f hf hm
end SR.WE
end
section
open scoped ContDiff
namespace SR.WE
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
lemma WB.zcw {U:Set A} (hU:IsOpen U) {f:A→ E}
    {s C:ℝ} (hs:0 < s) (hC:0≤ C) (hf:ContDiffOn ℝ ∞ f U)
    (vs:List A) (hv: ∀ v∈ vs,‖v‖ ≤ 1) (m:ℕ)
    (hb:WB U s (m + vs.length) C f):
    WB U s m (C / s ^ vs.length) (zcw vs f):=by
  induction vs generalizing m with
  | nil=>simpa [SR.WE.zcw] using hb
  | cons v vs ih=>
    have he:m + (v::vs).length=(m + 1) + vs.length:=by simp; omega
    have ht:=ih (fun w hw=>hv w (List.mem_cons_of_mem v hw)) (m + 1) (he ▸ hb)
    have hd:=ht.directional hU hs (znH hU hf vs) v
    apply hd.mono_const
    have hn:‖v‖ ≤ 1:=hv v (List.mem_cons_self ..)
    have hc:0≤ C / s ^ vs.length / s:=by positivity
    calc
      ‖v‖ * (C / s ^ vs.length / s)≤ C / s ^ vs.length / s:=mul_le_of_le_one_left hc hn
      _=C / s ^ (v::vs).length:=by simp [pow_succ,div_div]
lemma ZXE {ι:Type*} {U:Set A} (hU:IsOpen U)
    {s:ℝ} (hs:0 < s) (a:Finset ι) (C:ι→ ℝ) (vs:ι→ List A)
    (f:ι→ A→ ℝ) (m:ℕ) (hC: ∀ i∈ a,0≤ C i)
    (hv: ∀ i∈ a,∀ v∈ vs i,‖v‖ ≤ 1)
    (hf: ∀ i∈ a,ContDiffOn ℝ ∞ (f i) U)
    (hb: ∀ i∈ a,WB U s (m + (vs i).length) (C i) (f i)):
    WB U s m
      (((2 ^ m) ^ a.card * ∏ i∈ a,C i) / s ^ (∑ i∈ a,(vs i).length))
      (fun x=> ∏ i∈ a,zcw (vs i) (f i) x):=by
  apply WB.ZyJ hU.uniqueDiffOn hs a C (fun i=>(vs i).length)
    (fun i=>zcw (vs i) (f i)) hC
  · intro i hi
    exact znH hU (hf i hi) (vs i)
  · intro i hi
    exact (hb i hi).zcw hU hs (hC i hi) (hf i hi) (vs i) (hv i hi) m
end SR.WE
end
section
open scoped ContDiff BigOperators
namespace SR.JP
open WE
public abbrev Base:=Fin 2→ ℝ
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
public def zn9 (i:zlI):LowJet:=Pi.single i 1
public def zgM (G:Base→ Space) (v:Fin 2) (p:Base):LowJet
  | Sum.inl i=>cvV v i
  | Sum.inr (w,a)=>jet G (v::lowWord w) a p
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
lemma ZCF (G:Base→ Space) (v:Fin 2) (w:List (Fin 2)) (a:Fin 4) (p:Base):
    jet G (v::w) a p=fderiv ℝ (jet G w a) p (cvV v):=rfl
lemma zL9 (G:Base→ Space) (v:Fin 2) (i:zlI) (p:Base):
    fderiv ℝ (fun q=>lowJet G q i) p (cvV v)=zgM G v p i:=by
  cases i with
  | inl i=>
    change fderiv ℝ (ContinuousLinearMap.proj i:Base→L[ℝ] ℝ) p (cvV v)=_
    rw [(ContinuousLinearMap.proj i:Base→L[ℝ] ℝ).fderiv]
    rfl
  | inr i=>rfl
lemma zuo {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (v:Fin 2) (p:Base):
    fderiv ℝ (lowJet G) p (cvV v)=zgM G v p:=by
  ext i
  have h:=congrArg (fun L:Base→L[ℝ] ℝ=>L (cvV v))
    (fderiv_apply ((zep hG).differentiable (by simp) p) i)
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,
    zL9] using h.symm
lemma ZEd (J:LowJet):J= ∑ i:zlI,J i • zn9 i:=by
  ext i
  simp [zn9,Pi.single_apply]
lemma ZnV {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G:Base→ Space} (hG:ContDiff ℝ ∞ G) {c:LowJet→ E}
    (v:Fin 2) (p:Base) (hc:DifferentiableAt ℝ c (lowJet G p)):
    fderiv ℝ (fun q=>c (lowJet G q)) p (cvV v)=
      ∑ i:zlI,(zgM G v p i) • fderiv ℝ c (lowJet G p) (zn9 i):=by
  have hQ:=(zep hG).differentiable (by simp) p
  change fderiv ℝ (c ∘ lowJet G) p (cvV v)=_
  rw [fderiv_comp p hc hQ,ContinuousLinearMap.comp_apply,zuo hG]
  conv_lhs=>rw [ZEd (zgM G v p),map_sum]
  simp only [map_smul]
end SR.JP
end
section
open scoped BigOperators Matrix
namespace SR.FS
open MeasureTheory
open JP (Base)
lemma Zwd (r:ℕ) (b:Fin (r + 1)→ ℝ)
    (hb:Function.Injective b):
    ∃ c:Fin (r + 1)→ ℝ,∀ j:Fin (r + 1),
      ∑ i,c i * b i ^ j.val=if j=0 then 1 else 0:=by
  let A:Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ:=(Matrix.vandermonde b).transpose
  have hdet:A.det≠ 0:=by
    simpa only [A,Matrix.det_transpose] using Matrix.det_vandermonde_ne_zero_iff.mpr hb
  have hunit:IsUnit A:=(Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet)
  obtain ⟨c,hc⟩:=(Matrix.mulVec_surjective_iff_isUnit.mpr hunit) (Pi.single 0 1)
  refine ⟨c,?_⟩
  intro j
  have h:=congrFun hc j
  simpa only [A,Matrix.mulVec,dotProduct,Matrix.transpose_apply,
    Matrix.vandermonde_apply,Pi.single_apply,mul_comm] using h
lemma ZwI (r:ℕ):
    ∃ c:Fin (r + 1)→ ℝ,∀ j:Fin (r + 1),
      ∑ i,c i * ((i.val + 1:ℕ):ℝ) ^ j.val=if j=0 then 1 else 0:=by
  apply Zwd r
  intro i j hij
  apply Fin.ext
  exact Nat.add_right_cancel (Nat.cast_injective hij)
public def monomial (α:Fin 2→ ℕ) (x:Base):ℝ:= ∏ i,x i ^ α i
public def degree (α:Fin 2→ ℕ):ℕ:= ∑ i,α i
lemma ZFw (α:Fin 2→ ℕ) (a:ℝ) (x:Base):
    monomial α (a • x)=a ^ degree α * monomial α x:=by
  simp only [monomial,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.prod_mul_distrib,
    degree,Finset.prod_pow_eq_pow_sum]
public def dilate (K:Base→ ℝ) (a:ℝ) (x:Base):ℝ:=(a ^ 2)⁻¹ * K (a⁻¹ • x)
lemma Zax (K:Base→ ℝ) (α:Fin 2→ ℕ) {a:ℝ} (ha:0 < a):
    (∫ x,monomial α x * dilate K a x)=a ^ degree α * ∫ x,monomial α x * K x:=by
  have hdim:Module.finrank ℝ Base=2:=by simp [Base]
  have hm (x:Base):monomial α x=a ^ degree α * monomial α (a⁻¹ • x):=by
    rw [← ZFw,smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
  have heq:(fun x=>monomial α x * dilate K a x)=
      (fun x=>(a ^ degree α / a ^ 2) *
        ((fun y=>monomial α y * K y) (a⁻¹ • x))):=by
    funext x
    rw [hm x]
    unfold dilate
    ring
  rw [heq,integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume (fun x=>monomial α x * K x) ha.le]
  rw [hdim,smul_eq_mul]
  field_simp [ha.ne']
end SR.FS
end
section
open scoped ContDiff BigOperators
namespace SR.FS
open MeasureTheory
open JP (Base)
lemma Zrd (α:Fin 2→ ℕ):Continuous (monomial α):=by
  unfold monomial
  fun_prop
lemma zpq {K:Base→ ℝ} (hK:ContDiff ℝ ∞ K) (a:ℝ):
    ContDiff ℝ ∞ (dilate K a):=
  contDiff_const.mul (hK.comp (contDiff_id.const_smul a⁻¹))
lemma zmA {K:Base→ ℝ} (hK:HasCompactSupport K) {a:ℝ} (ha:a≠ 0):
    HasCompactSupport (dilate K a):=by
  let e:Base ≃ₜ Base:=Homeomorph.smul (Units.mk0 a⁻¹ (inv_ne_zero ha))
  have h:=(hK.comp_homeomorph e).mul_left (f:=fun _=>(a ^ 2)⁻¹)
  exact h
lemma ZBK {K:Base→ ℝ} (hK:Continuous K) (hKc:HasCompactSupport K)
    (α:Fin 2→ ℕ) {a:ℝ} (ha:a≠ 0):
    Integrable (fun x=>monomial α x * dilate K a x):=by
  have hd:Continuous (dilate K a):=
    continuous_const.mul (hK.comp (continuous_id.const_smul a⁻¹))
  exact ((Zrd α).mul hd).integrable_of_hasCompactSupport
    (zmA hKc ha).mul_left
lemma Zay {r:ℕ} {K:Base→ ℝ}
    (hK:Continuous K) (hKc:HasCompactSupport K)
    (b c:Fin (r + 1)→ ℝ) (hb: ∀ i,0 < b i) (α:Fin 2→ ℕ):
    (∫ x,monomial α x * (∑ i,c i * dilate K (b i) x))=
      (∑ i,c i * b i ^ degree α) * ∫ x,monomial α x * K x:=by
  have hi (i:Fin (r + 1)):Integrable (fun x=>c i * (monomial α x * dilate K (b i) x)):=
    (ZBK hK hKc α (hb i).ne').const_mul (c i)
  have heq:(fun x=>monomial α x * (∑ i,c i * dilate K (b i) x))=
      (fun x=> ∑ i,c i * (monomial α x * dilate K (b i) x)):=by
    funext x
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [heq,integral_finsetSum _ (fun i _=>hi i)]
  simp_rw [integral_const_mul,Zax K α (hb _)]
  simp only [← mul_assoc,← Finset.sum_mul]
public def zCG:ContDiffBump (0:Base):=⟨1,2,by norm_num,by norm_num⟩
public def zCH:Base→ ℝ:=zCG.normed volume
lemma ZRB:ContDiff ℝ ∞ zCH:=zCG.contDiff_normed
lemma Zoo:HasCompactSupport zCH:=zCG.hasCompactSupport_normed
lemma ZBN:(∫ x,zCH x)=1:=zCG.integral_normed
lemma zzA (r:ℕ):
    ∃ K:Base→ ℝ,ContDiff ℝ ∞ K∧HasCompactSupport K∧
      (∫ x,K x)=1∧ ∀ α:Fin 2→ ℕ,1≤ degree α→ degree α≤ r→
        (∫ x,monomial α x * K x)=0:=by
  let f:Base→ ℝ:=zCH
  have hfs:ContDiff ℝ ∞ f:=ZRB
  have hfc:HasCompactSupport f:=Zoo
  have hfi:(∫ x,f x)=1:=ZBN
  let b:Fin (r + 1)→ ℝ:=fun i=>((i.val + 1:ℕ):ℝ)
  have hb (i:Fin (r + 1)):0 < b i:=by dsimp [b]; positivity
  obtain ⟨c,hc⟩:=ZwI r
  let K:Base→ ℝ:=fun x=> ∑ i,c i * dilate f (b i) x
  have hs:ContDiff ℝ ∞ K:=ContDiff.sum (fun i _=>(contDiff_const (c:=c i)).mul (zpq hfs (b i)))
  have hk:HasCompactSupport K:=by
    have hh:=HasCompactSupport.finset_sum (s:=Finset.univ)
      (f:=fun i x=>c i * dilate f (b i) x)
      (fun i _=>(zmA hfc (hb i).ne').mul_left)
    have heq:(∑ i,fun x=>c i * dilate f (b i) x)=K:=by
      funext x
      simp only [K,Finset.sum_apply]
    exact heq ▸ hh
  refine ⟨K,hs,hk,?_,?_⟩
  · let α:Fin 2→ ℕ:=fun _=>0
    have hm:=Zay hfs.continuous hfc b c hb α
    have hm':(∫ x,K x)=(∑ i,c i) * ∫ x,f x:=by
      simpa only [α,degree,Finset.sum_const_zero,monomial,pow_zero,
        Finset.prod_const_one,one_mul,mul_one] using hm
    rw [hfi,mul_one] at hm'
    exact hm'.trans (by simpa using hc 0)
  · intro α hα hαr
    have hm:=Zay hfs.continuous hfc b c hb α
    let j:Fin (r + 1):=⟨degree α,by omega⟩
    have hj:j≠ 0:=by intro he; have:=congrArg Fin.val he; dsimp [j] at this; omega
    have hcancel:=hc j
    simp only [ite_eq_right_iff.mpr (fun h=>(hj h).elim)] at hcancel
    have heq:(∑ i,c i * b i ^ degree α)=0:=hcancel
    exact hm.trans (by rw [heq,zero_mul])
end SR.FS
end
section
open scoped ContDiff Convolution
namespace SR.FS
open MeasureTheory ContinuousLinearMap
open JP (Base)
public def kernel (r:ℕ):Base→ ℝ:=Classical.choose (zzA r)
lemma zo4 (r:ℕ):ContDiff ℝ ∞ (kernel r):=
  (Classical.choose_spec (zzA r)).1
lemma zn5 (r:ℕ):HasCompactSupport (kernel r):=
  (Classical.choose_spec (zzA r)).2.1
lemma zLV (r:ℕ):(∫ x,kernel r x)=1:=
  (Classical.choose_spec (zzA r)).2.2.1
lemma Xqf (r:ℕ) (α:Fin 2→ ℕ) (hα:1≤ degree α) (hαr:degree α≤ r):
    (∫ x,monomial α x * kernel r x)=0:=
  (Classical.choose_spec (zzA r)).2.2.2 α hα hαr
lemma zEW (K:Base→ ℝ) {s:ℝ} (hs:0 < s):
    (∫ x,dilate K s x)= ∫ x,K x:=by
  simpa only [monomial,degree,Finset.sum_const_zero,pow_zero,
    Finset.prod_const_one,one_mul] using Zax K (fun _=>0) hs
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
public def smooth (r:ℕ) (s:ℝ) (f:Base→ E):Base→ E:=
  (dilate (kernel r) s) ⋆[lsmul ℝ ℝ,volume] f
omit [CompleteSpace E] in
lemma zol (r:ℕ) {s:ℝ} (hs:0 < s) {f:Base→ E}
    (hf:LocallyIntegrable f volume):ContDiff ℝ ∞ (smooth r s f):=
  (zmA (zn5 r) hs.ne').contDiff_convolution_left (lsmul ℝ ℝ)
    (zpq (zo4 r) s) hf
omit [CompleteSpace E] in
lemma Zf7 (r:ℕ) {s:ℝ} (hs:0 < s) {f g:Base→ E}
    (hf:LocallyIntegrable f volume) (hg:LocallyIntegrable g volume):
    smooth r s (f + g)=smooth r s f + smooth r s g:=by
  have hc:=zmA (zn5 r) hs.ne'
  have hcont:=(zpq (zo4 r) s).continuous
  exact (hc.convolutionExists_left (lsmul ℝ ℝ) hcont hf).distrib_add
    (hc.convolutionExists_left (lsmul ℝ ℝ) hcont hg)
omit [CompleteSpace E] in
lemma Zgj (r:ℕ) (s a:ℝ) (f:Base→ E):
    smooth r s (a • f)=a • smooth r s f:=
  convolution_smul
lemma XED (r:ℕ) {s:ℝ} (hs:0 < s) (v:E):
    smooth r s (fun _=>v)=fun _=>v:=by
  funext x
  change (∫ y,dilate (kernel r) s y • v)=v
  rw [integral_smul_const,zEW (kernel r) hs,zLV,one_smul]
end SR.FS
end
section
open scoped ContDiff
namespace SR.FS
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
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
end SR.FS
end
section
open scoped ContDiff Convolution
namespace SR.FS
open MeasureTheory ContinuousLinearMap
open JP (Base)
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
end SR.FS
end
section
open scoped ContDiff
namespace SR.FS
open MeasureTheory WE
open JP (Base)
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma ZCk (r:ℕ) {s:ℝ} (hs:0 < s) (n:ℕ)
    {f:Base→ E} (hf:ContDiff ℝ ∞ f) (hfc:HasCompactSupport f) {C:ℝ}
    (hb: ∀ x,‖iteratedFDeriv ℝ n f x‖ ≤ C) (x:Base):
    ‖iteratedFDeriv ℝ n (smooth r s f) x‖ ≤ (∫ y,‖kernel r y‖) * C:=by
  induction n generalizing E with
  | zero=>
    simp only [norm_iteratedFDeriv_zero] at hb ⊢
    exact Zgg r hs hb x
  | succ n ih=>
    rw [← norm_iteratedFDeriv_fderiv]
    have heq:fderiv ℝ (smooth r s f)=smooth r s (fderiv ℝ f):=
      funext (zWH r hs hf hfc)
    rw [heq]
    apply ih (hf.fderiv_right (m:= ∞) (by simp)) (hfc.fderiv ℝ)
    intro y
    rw [norm_iteratedFDeriv_fderiv]
    exact hb y
lemma XEI (r:ℕ) {s t C:ℝ} (hs:0 < s) (ht:0 < t)
    (m:ℕ) {f:Base→ E} (hf:ContDiff ℝ ∞ f) (hfc:HasCompactSupport f)
    (hb:WB Set.univ t m C f):
    WB Set.univ t m ((∫ y,‖kernel r y‖) * C) (smooth r s f):=by
  intro j hj x _
  rw [iteratedFDerivWithin_univ]
  have hd: ∀ y,‖iteratedFDeriv ℝ j f y‖ ≤ C / t ^ j:=by
    intro y
    simpa only [iteratedFDerivWithin_univ] using hb.zgn ht hj (Set.mem_univ y)
  have h:=ZCk r hs j hf hfc hd x
  calc
    _≤ t ^ j * ((∫ y,‖kernel r y‖) * (C / t ^ j)):=
      mul_le_mul_of_nonneg_left h (pow_nonneg ht.le _)
    _=_:=by field_simp
end SR.FS
end
section
open scoped ContDiff Convolution
universe u v w
namespace SR.FS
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
end SR.FS
end
section
open scoped ContDiff Convolution
namespace SR.FS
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
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
end SR.FS
end
section
open scoped ContDiff
namespace SR.FS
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
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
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
end SR.FS
end
section
open scoped ContDiff
namespace SR.FS
open MeasureTheory
open JP (Base)
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def residual (s:ℝ):ℕ→ (Base→ E)→ (Base→ E)
  | 0,f=>f
  | n + 1,f=>residual s n f - smooth 0 s (residual s n f)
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
end SR.FS
end
section
open scoped ContDiff
namespace SR.FS
open MeasureTheory
open JP (Base)
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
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
end SR.FS
end
section
open scoped ContDiff
namespace SR.FS
open MeasureTheory
open JP (Base)
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
end SR.FS
end
section
open scoped ContDiff
namespace SR.FS
open MeasureTheory
open JP (Base)
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def zd3 (n:ℕ) (s:ℝ) (f:Base→ E):Base→ E:=
  ∑ i∈ Finset.range n,smooth 0 s (residual s i f)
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
lemma XjD (n:ℕ) {s:ℝ} (hs:0 < s)
    {f:Base→ E} (hfc:HasCompactSupport f):HasCompactSupport (zd3 n s f):=by
  rw [zp9]
  exact hfc.sub (zOs hs n hfc)
lemma Zxr (n:ℕ) {s:ℝ} (hs:0 < s)
    {f:Base→ E} (hf:ContDiff ℝ ∞ f) (hfc:HasCompactSupport f):
    fderiv ℝ (zd3 n s f)=zd3 n s (fderiv ℝ f):=by
  rw [zp9,zp9]
  funext x
  rw [fderiv_sub (hf.differentiable (by simp) x)
    ((zlx hs n hf).differentiable (by simp) x),
    zEd hs n hf hfc]
  rfl
end SR.FS
end
section
open scoped ContDiff
namespace SR.FS
open MeasureTheory
open JP (Base)
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
end SR.FS
end
section
open scoped ContDiff
namespace SR.FS
open MeasureTheory
open JP (Base)
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
end SR.FS
end
section
open scoped ContDiff
namespace SR.FS
open JP (Base)
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma ZO4 (n:ℕ) {s:ℝ} (hs:0 < s) {f g:Base→ E}
    (hf:ContDiff ℝ ∞ f) (hg:ContDiff ℝ ∞ g):
    residual s n (f + g)=residual s n f + residual s n g:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    simp only [residual,ih]
    rw [Zf7 0 hs (zlx hs n hf).continuous.locallyIntegrable
      (zlx hs n hg).continuous.locallyIntegrable]
    abel
lemma ZPa (n:ℕ) (s a:ℝ) (f:Base→ E):
    residual s n (a • f)=a • residual s n f:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    simp only [residual,ih,Zgj,smul_sub]
lemma zWU (n:ℕ) {s:ℝ} (hs:0 < s) {f g:Base→ E}
    (hf:ContDiff ℝ ∞ f) (hg:ContDiff ℝ ∞ g):
    zd3 n s (f + g)=zd3 n s f + zd3 n s g:=by
  simp only [zp9,ZO4 n hs hf hg]
  abel
lemma zWX (n:ℕ) (s a:ℝ) (f:Base→ E):
    zd3 n s (a • f)=a • zd3 n s f:=by
  simp only [zp9,ZPa,smul_sub]
end SR.FS
end
section
open scoped ContDiff Manifold Topology
namespace SR.FS
open Set Manifold
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
public def chart (p:M):OpenPartialHomeomorph M Base:=
  (chartAt Plane p).trans
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.toOpenPartialHomeomorph
lemma chart_source (p:M):(chart p).source=(chartAt Plane p).source:=by
  simp [chart]
variable [IsManifold pM ∞ M]
lemma chart_smooth (p:M):
    ContMDiffOn pM 𝓘(ℝ,Base) ∞ (chart p) (chart p).source:=by
  rw [chart_source]
  exact (EuclideanSpace.equiv (Fin 2) ℝ).contDiff.contMDiff.comp_contMDiffOn contMDiffOn_chart
lemma zd1 (p:M):
    ContMDiffOn 𝓘(ℝ,Base) pM ∞ (chart p).symm (chart p).target:=by
  have h:=(contMDiffOn_chart_symm (I:=pM) (x:=p) (n:= ∞)).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contMDiff.contMDiffOn
    (fun x (hx:x∈ (chart p).target)=>by simpa [chart] using hx)
  simpa [chart] using h
public structure SmoothingAtlas (M:Type*) [TopologicalSpace M] [ChartedSpace Plane M]
    [IsManifold pM ∞ M] where
  centers:Finset M
  weight:centers→ M→ ℝ
  outer:centers→ M→ ℝ
  weight_smooth: ∀ i,ContMDiff pM 𝓘(ℝ) ∞ (weight i)
  weight_support: ∀ i,tsupport (weight i) ⊆ (chart (i:M)).source
  outer_smooth: ∀ i,ContMDiff pM 𝓘(ℝ) ∞ (outer i)
  outer_support: ∀ i,tsupport (outer i) ⊆ (chart (i:M)).source
  outer_one: ∀ i x,x∈ tsupport (weight i)→ outer i x=1
  partition: ∀ x,∑ i,(weight i x) ^ 2=1
variable [T2Space M] [CompactSpace M]
lemma exists_smoothingAtlas:Nonempty (SmoothingAtlas M):=by
  classical
  obtain ⟨t,ψ,hψ,hsupp,_,_,hsum⟩:=
    zai.zwr (E:=Plane)
      (fun p:M=>(chart p).source) (fun p=>(chart p).open_source)
      (fun p=>by rw [chart_source]; exact mem_chart_source Plane p)
  have hout: ∀ i:t,∃ χ:M→ ℝ,
      ContMDiff pM 𝓘(ℝ) ∞ χ∧
      tsupport χ ⊆ (chart (i:M)).source∧
      ∀ x∈ tsupport (ψ i),χ x=1:=by
    intro i
    have hc:IsCompact (tsupport (ψ i)):=(isClosed_tsupport _).isCompact
    obtain ⟨O,hO,hKO,hOc⟩:=hc.exists_isOpen_closure_subset
      ((chart (i:M)).open_source.mem_nhdsSet.mpr (hsupp i))
    obtain ⟨χ,hχ,_,hχs,hχone⟩:=
      exists_contMDiff_support_eq_eq_one_iff (I:=pM) (n:=(⊤ :ℕ∞))
        hO (isClosed_tsupport (ψ i)) hKO
    refine ⟨χ,hχ,?_,fun x hx=>(hχone x).mp hx⟩
    change closure (Function.support χ) ⊆ _
    rw [hχs]
    exact hOc
  choose χ hχ hχs hχone using hout
  exact ⟨⟨t,ψ,χ,hψ,hsupp,hχ,hχs,hχone,hsum⟩⟩
end SR.FS
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.zai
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
end SR.zai
namespace SR.zai
open SR.SM SR.RM SR.zae Set
lemma XjI {X:ℕ→ ℕ→ Type*}
    [∀ i j,TopologicalSpace (X i j)] [∀ i j,CompactSpace (X i j)] {n:ℕ}
    (B: ∀ i j,X i j→ Fin 3→ RVec n) (L R: ∀ i j,X i j→ Base)
    (hB: ∀ i j,Continuous (B i j)) (hL: ∀ i j,Continuous (L i j))
    (hR: ∀ i j,Continuous (R i j))
    (hgood: ∀ i j,i < j→ ∀ p,Good (B i j p) (R i j p)) (N:ℕ):
    ∃ w:ℕ→ ℝ,(∀ i,i < N→ 0 < w i)∧
      ∀ i j,i < j→ j < N→ ∀ p,
        Good (B i j p) (w i • L i j p + w j • R i j p)∧
        Good (B i j p) (w i • L i j p - w j • R i j p):=by
  classical
  induction N with
  | zero=>
      refine ⟨fun _=>1,?_,?_⟩
      · intro i hi; omega
      · intro i j hij hj; omega
  | succ N ih=>
      obtain ⟨w,hwpos,hwgood⟩:=ih
      obtain ⟨lam,hlam,hlamgood⟩:=zWs
        (ι:=Fin N) (X:=fun i=>X i N)
        (fun i=>B i N) (fun i=>R i N) (fun i=>L i N)
        (fun i=>hB i N) (fun i=>hR i N) (fun i=>hL i N)
        (fun i p=>hgood i N i.isLt p) (fun i=>w i)
      let w':ℕ→ ℝ:=fun i=>if i=N then lam else w i
      refine ⟨w',?_,?_⟩
      · intro i hi
        by_cases hiN:i=N
        · simpa [w',hiN] using hlam
        · have hiN':i < N:=by omega
          simpa [w',hiN] using hwpos i hiN'
      · intro i j hij hj p
        by_cases hjN:j=N
        · subst j
          have hiN:i≠ N:=Nat.ne_of_lt hij
          have hp:=hlamgood ⟨i,hij⟩ p
          constructor
          · simpa [w',hiN,add_comm] using hp.1
          · have hn:=zub hp.2
            simpa [w',hiN,neg_sub] using hn
        · have hjN':j < N:=by omega
          have hiN:i≠ N:=Nat.ne_of_lt (hij.trans hjN')
          simpa [w',hiN,hjN] using hwgood i j hij hjN' p
end SR.zai
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.zai
open SM RM zae Set
lemma ZoS {X ι:Type*} [TopologicalSpace X]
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
public structure zaT where
  ξ:Fin 3→ Base
  Q:Fin 3→ zae.Tensor→L[ℝ] ℝ
  decomposition: ∀ H,∑ i,Q i H • zdC (ξ i)=H
  nonzero: ∀ i,ξ i≠ 0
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
end SR.zai
namespace SR.zai
open SM RM zae Set
lemma zxI {n:ℕ} (B:Fin 3→ RVec n) (v:Base) (a:ℝ):
    zaF (a • B) v=a • zaF B v:=by
  ext i
  simp only [zaF,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring
lemma ZAc {n:ℕ} {B:Fin 3→ RVec n} {ξ:Base} {a:ℝ}
    (ha:a≠ 0):Good (a • B) ξ↔Good B ξ:=by
  constructor
  · rintro ⟨hξ,hq⟩
    refine ⟨hξ,fun hz=>hq ?_⟩
    rw [zxI,hz,smul_zero]
  · rintro ⟨hξ,hq⟩
    exact ⟨hξ,by rw [zxI]; exact smul_ne_zero ha hq⟩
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
lemma XIf {n:ℕ} {ξ:Base} (hξ:ξ≠ 0)
    {ε C:ℝ} (hε:0 < ε):
    ∃ δ:ℝ,0 < δ∧ ∀ (B:Fin 3→ RVec n) (υ:Base),
      ‖B‖ =1→ ε≤ ‖zaF B (-ξ.2,ξ.1)‖ → ‖υ‖ ≤ C→
      ∀ t:ℝ,|t| < δ→ Good B (ξ + t • υ):=by
  let K₀:Set (Fin 3→ RVec n):=
    Metric.sphere 0 1 ∩ {B | ε≤ ‖zaF B (-ξ.2,ξ.1)‖}
  have hk₀:IsCompact K₀:=(isCompact_sphere _ _).inter_right
    (isClosed_le continuous_const
      (ztH.comp (continuous_id.prodMk continuous_const)).norm)
  let K:Set ((Fin 3→ RVec n) × Base):=K₀ ×ˢ Metric.closedBall 0 C
  have hk:IsCompact K:=hk₀.prod (isCompact_closedBall _ _)
  obtain ⟨δ,hδ,hd⟩:=zP9 hk continuous_fst continuous_const continuous_snd
    (fun p hp=>⟨hξ,norm_pos_iff.mp (hε.trans_le hp.1.2)⟩)
  refine ⟨δ,hδ,fun B υ hB hmargin hυ t ht=>hd t ht (B,υ) ?_⟩
  exact ⟨⟨by simpa [Metric.mem_sphere,dist_zero_right] using hB,hmargin⟩,
    by simpa [Metric.mem_closedBall,dist_zero_right] using hυ⟩
end SR.zai
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.zai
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
lemma ZKY {n:ℕ} {B:Fin 3→ RVec n} {ξ υ:Base}
    {ε a:ℝ} (ha:1≤ a) (haε:1 < ε * a)
    (hmargin: ∀ t:ℝ,|t| < ε→ Good B (ξ + t • υ))
    {i j:ℕ} (hij:i < j):
    Good B (a^i • υ + a^j • ξ)∧Good B (a^i • υ - a^j • ξ):=by
  have ha0:0 < a:=lt_of_lt_of_le zero_lt_one ha
  have hp:=zVV ha haε hij
  have hplus:=zqg (pow_ne_zero j ha0.ne') (hmargin (a^i/a^j) hp)
  have hminus:=zqg (pow_ne_zero j ha0.ne')
    (hmargin (-(a^i/a^j)) (by simpa using hp))
  constructor
  · convert hplus using 1
    rw [smul_add,smul_smul,mul_div_cancel₀ _ (pow_ne_zero j ha0.ne')]
    exact add_comm _ _
  · have hn:=zub hminus
    convert hn using 1
    rw [smul_add,smul_smul,mul_neg,mul_div_cancel₀ _ (pow_ne_zero j ha0.ne')]
    simp only [neg_smul,neg_add_rev,neg_neg,sub_eq_add_neg]
lemma ZlS {ι X:Type*} {n N:ℕ} (label:ι→ Fin N)
    (B:X→ Fin 3→ RVec n) (ξ:ι→ X→ Base) (overlap:ι→ ι→ X→ Prop)
    {ε:ℝ} (hε:0 < ε)
    (hlabels: ∀ i j x,overlap i j x→ (label i).val < (label j).val)
    (hmargin: ∀ i j x,overlap i j x→ ∀ t:ℝ,|t| < ε→
      Good (B x) (ξ j x + t • ξ i x)):
    ∃ w:ι→ ℝ,(∀ i,0 < w i)∧
      (∀ i,w i≤ (1 + 1/ε)^N)∧
      (∀ i j x,overlap i j x→
        Good (B x) (w i • ξ i x + w j • ξ j x)∧
        Good (B x) (w i • ξ i x - w j • ξ j x)):=by
  let a:ℝ:=1 + 1/ε
  have ha:1≤ a:=by dsimp [a]; linarith [one_div_pos.mpr hε]
  have ha0:0 < a:=lt_of_lt_of_le zero_lt_one ha
  have haε:1 < ε * a:=by
    dsimp [a]
    rw [mul_add,mul_one,mul_one_div_cancel hε.ne']
    linarith
  refine ⟨fun i=>a^(label i).val,fun i=>pow_pos ha0 _,?_,?_⟩
  · intro i
    exact pow_le_pow_right₀ ha (label i).isLt.le
  · intro i j x hx
    exact ZKY ha haε (hmargin i j x hx) (hlabels i j x hx)
lemma ZlT {ι X:Type*} {n N:ℕ} (label:ι→ Fin N)
    (B:X→ Fin 3→ RVec n) (ξ:ι→ X→ Base) (overlap:ι→ ι→ X→ Prop)
    {ε:ℝ} (hε:0 < ε)
    (hsym: ∀ i j x,overlap i j x→ overlap j i x)
    (hlabels: ∀ i j x,overlap i j x→ label i≠ label j)
    (hmargin: ∀ i j x,overlap i j x→ ∀ t:ℝ,|t| < ε→
      Good (B x) (ξ j x + t • ξ i x)):
    ∃ w:ι→ ℝ,(∀ i,0 < w i)∧
      (∀ i,w i≤ (1 + 1/ε)^N)∧
      (∀ i j x,overlap i j x→
        Good (B x) (w i • ξ i x + w j • ξ j x)∧
        Good (B x) (w i • ξ i x - w j • ξ j x)):=by
  let ordered (i j:ι) (x:X):=overlap i j x∧(label i).val < (label j).val
  obtain ⟨w,hwp,hwb,hw⟩:=ZlS label B ξ ordered hε
    (fun _ _ _ h=>h.2) (fun i j x h=>hmargin i j x h.1)
  refine ⟨w,hwp,hwb,fun i j x hij=> ?_⟩
  have hne:(label i).val≠ (label j).val:=
    fun he=>hlabels i j x hij (Fin.ext he)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hw i j x ⟨hij,hlt⟩
  · obtain ⟨hp,hm⟩:=hw j i x ⟨hsym i j x hij,hgt⟩
    exact ⟨by simpa only [add_comm] using hp,
      by simpa only [neg_sub] using zub hm⟩
end SR.zai
namespace SR.zai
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
lemma ZWF {n:ℕ} {ε C:ℝ} (hε:0 < ε):
    ∃ δ:ℝ,0 < δ∧ ∀ (B:Fin 3→ RVec n) (ξ υ:Base),
      B≠ 0→ ‖ξ‖ ≤ C→ ‖υ‖ ≤ C→
      ε * ‖B‖ ≤ ‖zaF B (-ξ.2,ξ.1)‖ →
      ∀ t:ℝ,|t| < δ→ Good B (ξ+t • υ):=by
  obtain ⟨δ,hδ,hd⟩:=Zir (n:=n) (C:=C) hε
  refine ⟨δ,hδ,fun B ξ υ hB hξ hυ hm t ht=> ?_⟩
  have hn:0 < ‖B‖ :=norm_pos_iff.mpr hB
  have hu:‖(‖B‖⁻¹:ℝ) • B‖ =1:=by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hn,inv_mul_cancel₀ hn.ne']
  have hm':ε≤ ‖zaF ((‖B‖⁻¹:ℝ) • B) (-ξ.2,ξ.1)‖ :=by
    rw [zxI,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hn]
    have hl:=mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hn.le)
    simpa [mul_assoc,← mul_assoc (‖B‖⁻¹) ε,mul_comm (‖B‖⁻¹) ε,
      mul_assoc,inv_mul_cancel₀ hn.ne'] using hl
  exact (ZAc (inv_ne_zero hn.ne')).mp (hd _ ξ υ hu hξ hυ hm' t ht)
lemma XH6 {n N:ℕ} {ε C:ℝ} (hε:0 < ε):
    ∃ W:ℝ,0 < W∧ ∀ (ι X:Type*) (label:ι→ Fin N)
      (B:X→ Fin 3→ RVec n) (ξ:ι→ X→ Base) (support:ι→ Set X),
      (∀ i x,x∈ support i→ ‖ξ i x‖ ≤ C)→
      (∀ i x,x∈ support i→ B x≠ 0∧ε*‖B x‖ ≤ ‖zaF (B x) (-(ξ i x).2,(ξ i x).1)‖)→
      (∀ i j x,i≠ j→ x∈ support i→ x∈ support j→ label i≠ label j)→
      ∃ w:ι→ ℝ,(∀ i,0 < w i∧w i≤ W)∧
        ∀ i j x,i≠ j→ x∈ support i→ x∈ support j→
          Good (B x) (w i • ξ i x+w j • ξ j x)∧
          Good (B x) (w i • ξ i x-w j • ξ j x):=by
  obtain ⟨δ,hδ,hd⟩:=ZWF (n:=n) (C:=C) hε
  refine ⟨(1+1/δ)^N,by positivity,fun ι X label B ξ S hC hm hl=> ?_⟩
  let O (i j:ι) (x:X):=i≠ j∧x∈ S i∧x∈ S j
  obtain ⟨w,hwp,hwb,hw⟩:=ZlT label B ξ O hδ
    (fun i j x hij=>⟨hij.1.symm,hij.2.2,hij.2.1⟩)
    (fun i j x hij=>hl i j x hij.1 hij.2.1 hij.2.2)
    (fun i j x hij t ht=>hd (B x) (ξ j x) (ξ i x) (hm j x hij.2.2).1
      (hC j x hij.2.2) (hC i x hij.2.1) (hm j x hij.2.2).2 t ht)
  exact ⟨w,fun i=>⟨hwp i,hwb i⟩,fun i j x hij hi hj=>hw i j x ⟨hij,hi,hj⟩⟩
end SR.zai
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.zai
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
end SR.zai
namespace SR.zai
open SM RM
lemma zAq {n:ℕ} (B:Fin 3→ RVec n) (ξ:Base) (a:ℝ):
    ‖zaF B (-(a • ξ).2,(a • ξ).1)‖ =
      a^2*‖zaF B (-ξ.2,ξ.1)‖ :=by
  have he:(-(a • ξ).2,(a • ξ).1)=a • (-ξ.2,ξ.1):=by
    ext <;> simp [mul_neg]
  rw [he,zu4,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg a)]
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
lemma zr7 {n:ℕ} (B:Fin 3→ RVec n) (ξ:Base)
    (h:0 < ‖zaF B (-ξ.2,ξ.1)‖):Good B ξ:=by
  refine ⟨?_,norm_pos_iff.mp h⟩
  intro hξ
  simp [hξ,zaF] at h
lemma ZdO {ι X:Type*} {n N:ℕ}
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
lemma XBp {ι X:Type*} {n N:ℕ}
    (label:ι→ Fin N) {ε C:ℝ} (hε:0 < ε):
    ∃ W κ:ℝ,0 < W∧0 < κ∧
      ∀ (B:X→ Fin 3→ RVec n) (ξ:ι→ X→ Base) (active:ι→ X→ Prop),
      (∀ i j x,i≠ j→ active i x→ active j x→ label i≠ label j)→
      (∀ i x,active i x→ B x≠ 0∧‖ξ i x‖ ≤ C∧
        ε*‖B x‖ ≤ ‖zaF (B x) (-(ξ i x).2,(ξ i x).1)‖)→
      ∃ w:ι→ ℝ,(∀ i,1≤ w i∧w i≤ W)∧
      ∀ i j x,i≠ j→ active i x→ active j x→
        κ*‖B x‖ ≤ ‖zaF (B x) (-(w i • ξ i x+w j • ξ j x).2,(w i • ξ i x+w j • ξ j x).1)‖ ∧
        κ*‖B x‖ ≤ ‖zaF (B x) (-(w i • ξ i x-w j • ξ j x).2,(w i • ξ i x-w j • ξ j x).1)‖ ∧
        Good (B x) (w i • ξ i x+w j • ξ j x)∧Good (B x) (w i • ξ i x-w j • ξ j x):=by
  obtain ⟨stock,W,κ,hW,hκ,h⟩:=ZdO
    (n:=n) (C:=C) label hε
  refine ⟨W,κ,hW,hκ,?_⟩
  intro B ξ active hlabels hdata
  obtain ⟨w,_,hw,hm⟩:=h B ξ active hlabels hdata
  exact ⟨w,hw,hm⟩
end SR.zai
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.RM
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
end SR.RM
namespace SR.RM
open SM zai Set Filter
lemma zX6 {F:RField 4} {φ:Base→ Base}
    (hF:ContDiff ℝ ∞ F) (hφ:ContDiff ℝ ∞ φ) (p:Base):
    NF.gramDet (zaa dx (F ∘ φ) p) (zaa dy (F ∘ φ) p)=
    ((fderiv ℝ φ p dx).1*(fderiv ℝ φ p dy).2-
      (fderiv ℝ φ p dx).2*(fderiv ℝ φ p dy).1)^2 *
      NF.gramDet (zaa dx F (φ p)) (zaa dy F (φ p)):=by
  rw [zwa hF hφ,zwa hF hφ]
  change NF.gramDet (zaa (fderiv ℝ φ p dx) F (φ p))
    (zaa (fderiv ℝ φ p dy) F (φ p))=_
  rw [zh1 F (fderiv ℝ φ p dx),zh1 F (fderiv ℝ φ p dy),
    zuc]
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
end SR.RM
namespace SR.RM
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
end SR.RM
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
public def za5 (ξ:SM.Base):SM.Base→L[ℝ] ℝ:=
  ξ.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + ξ.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
lemma zg6 (ξ x:SM.Base):za5 ξ x=ξ.1*x.1+ξ.2*x.2:=rfl
public def zdH (p:M) (ξ:SM.Base):M→ ℝ:=za5 ξ ∘ ccV p
lemma ZkR (p:M) (ξ:SM.Base):
    ContMDiffOn pM 𝓘(ℝ) ∞ (zdH p ξ) (ccV p).source:=
  (za5 ξ).contDiff.contMDiff.comp_contMDiffOn (zoO p)
public def zaz (f:SM.Base→ ℝ) (x:SM.Base):SM.Base:=
  (fderiv ℝ f x dx,fderiv ℝ f x dy)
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
public def zcE (q p:M) (ξ:SM.Base) (a:M):SM.Base:=
  zaz (zdH q ξ ∘ (ccV p).symm) (ccV p a)
lemma zQ1 {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (q p:M) {a:M}
    (hap:a∈ (ccV p).source) (haq:a∈ (ccV q).source)
    (ξ:SM.Base) {d L ε:ℝ} (hd:0 < d) (hL:0 < L) (hε:0 < ε)
    (hD:NF.gramDet (zaa dx (zaG F q) (ccV q a))
      (zaa dy (zaG F q) (ccV q a))≠ 0)
    (hdet:d≤ |zbJ (fderiv ℝ (zbL q p) (ccV p a))|)
    (hA:‖fderiv ℝ (zbL q p) (ccV p a)‖ ≤ L)
    (hB:zak (zaG F q) (ccV q a)≠ 0)
    (hmargin:ε*‖zak (zaG F q) (ccV q a)‖ ≤
      ‖zaF (zak (zaG F q) (ccV q a)) (-ξ.2,ξ.1)‖):
    ‖zcE q p ξ a‖ ≤ 2*L*‖ξ‖ ∧
    d^2*ε/(4*L^2)*‖zak (zaG F p) (ccV p a)‖ ≤
      ‖zaF (zak (zaG F p) (ccV p a))
        (-(zcE q p ξ a).2,(zcE q p ξ a).1)‖ ∧
    Good (zak (zaG F p) (ccV p a))
      (zcE q p ξ a)∧
    zak (zaG F p) (ccV p a)≠ 0:=by
  have hx:=znM q p hap haq
  have he:=zwh q p hap
  have h:=zHV hF q p hx ξ hd hL hε
    (by simpa only [he] using hD) hdet hA
    (by simpa only [he] using hB) (by simpa only [he] using hmargin)
  unfold zcE
  rw [zQ0 q p ξ hx]
  exact h
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR.zai
open SR.SM Set
public def zAG (ξ:Base):Base→ₗ[ℝ] Base where
  toFun p:=(ξ.1 * p.1 + ξ.2 * p.2,-ξ.2 * p.1 + ξ.1 * p.2)
  map_add' p q:=by ext <;> simp <;> ring
  map_smul' c p:=by ext <;> simp <;> ring
public def zAH (ξ:Base):Base→ₗ[ℝ] Base where
  toFun p:=((ξ.1 * p.1 - ξ.2 * p.2) / (ξ.1^2 + ξ.2^2),
    (ξ.2 * p.1 + ξ.1 * p.2) / (ξ.1^2 + ξ.2^2))
  map_add' p q:=by ext <;> simp <;> ring
  map_smul' c p:=by ext <;> simp <;> ring
lemma ztP {ξ:Base} (hξ:ξ≠ 0):0 < ξ.1^2 + ξ.2^2:=by
  by_contra h
  have ha:ξ.1=0:=by nlinarith [sq_nonneg ξ.1,sq_nonneg ξ.2]
  have hb:ξ.2=0:=by nlinarith [sq_nonneg ξ.1,sq_nonneg ξ.2]
  exact hξ (Prod.ext ha hb)
lemma ZIr {ξ:Base} (hξ:ξ≠ 0):
    Function.LeftInverse (zAH ξ) (zAG ξ):=by
  intro p
  have hd:=(ztP hξ).ne'
  ext <;> simp only [zAG,zAH,LinearMap.coe_mk,AddHom.coe_mk] <;>
    field_simp <;> ring
lemma ZIs {ξ:Base} (hξ:ξ≠ 0):
    Function.RightInverse (zAH ξ) (zAG ξ):=by
  intro p
  have hd:=(ztP hξ).ne'
  ext <;> simp only [zAG,zAH,LinearMap.coe_mk,AddHom.coe_mk] <;>
    field_simp <;> ring
public def zbf (ξ:Base) (hξ:ξ≠ 0):Base ≃L[ℝ] Base:=
  (LinearEquiv.ofLinearMap (zAG ξ) (zAH ξ)
    (LinearMap.ext (ZIs hξ))
    (LinearMap.ext (ZIr hξ))).toContinuousLinearEquiv
@[simp] lemma Zb5 (ξ:Base) (hξ:ξ≠ 0) (p:Base):
    zbf ξ hξ p=(ξ.1 * p.1 + ξ.2 * p.2,-ξ.2 * p.1 + ξ.1 * p.2):=rfl
@[simp] lemma zNc (ξ:Base) (hξ:ξ≠ 0) (p:Base):
    (zbf ξ hξ).symm p=((ξ.1 * p.1 - ξ.2 * p.2) / (ξ.1^2 + ξ.2^2),
      (ξ.2 * p.1 + ξ.1 * p.2) / (ξ.1^2 + ξ.2^2)):=rfl
lemma XiC {ξ:Base} (hξ:ξ≠ 0):
    ∃ χ:Base ≃L[ℝ] Base,
      (∀ p,(χ p).1=ξ.1 * p.1 + ξ.2 * p.2)∧
      χ.symm (0,1)=(ξ.1^2 + ξ.2^2)⁻¹ • (-ξ.2,ξ.1):=by
  refine ⟨zbf ξ hξ,fun p=>rfl,?_⟩
  ext <;> simp [div_eq_mul_inv,mul_comm]
end SR.zai
end
section
namespace SR.RM
open SM zai Set
open scoped ContDiff
lemma ZIC {ξ:Base} (hξ:ξ≠ 0):
    (((zbf ξ hξ).symm dx).1 * ((zbf ξ hξ).symm dy).2 -
      ((zbf ξ hξ).symm dx).2 * ((zbf ξ hξ).symm dy).1)≠ 0:=by
  have hd:ξ.1 ^ 2 + ξ.2 ^ 2≠ 0:=(ztP hξ).ne'
  have he:
      (((zbf ξ hξ).symm dx).1 * ((zbf ξ hξ).symm dy).2 -
        ((zbf ξ hξ).symm dx).2 * ((zbf ξ hξ).symm dy).1)=
        (ξ.1 ^ 2 + ξ.2 ^ 2)⁻¹:=by
    simp only [zNc,dx,dy]
    field_simp
    ring
  rw [he]
  exact inv_ne_zero hd
lemma ZID {ξ:Base} (hξ:ξ≠ 0):
    (zbf ξ hξ).symm dy=(ξ.1 ^ 2 + ξ.2 ^ 2)⁻¹ • (-ξ.2,ξ.1):=by
  ext <;> simp [dy,div_eq_mul_inv,mul_comm]
lemma Zed {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {ξ:Base} (hξ:ξ≠ 0) (p:Base)
    (hImm:Function.Injective (fderiv ℝ F ((zbf ξ hξ).symm p))):
    zgw (F ∘ (zbf ξ hξ).symm) p=
      ((ξ.1 ^ 2 + ξ.2 ^ 2)⁻¹) ^ 2 •
        zaF (zak F ((zbf ξ hξ).symm p)) (-ξ.2,ξ.1):=by
  change zaf (F ∘ (zbf ξ hξ).symm) dy dy p=_
  have he:=ZNG hF (zbf ξ hξ).symm.toContinuousLinearMap
    dy dy p (zfX _ hImm) (ZIC hξ)
  simp only [ContinuousLinearEquiv.coe_coe] at he
  rw [he]
  rw [ZID,zsP hF,zu4]
lemma zBf {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {O:Set Base} (hO:IsOpen O) {ξ:Base} (hξ:ξ≠ 0)
    (hImm: ∀ p∈ O,Function.Injective (fderiv ℝ F p))
    (hgood: ∀ p∈ O,Good (zak F p) ξ):
    zb6 (F ∘ (zbf ξ hξ).symm) ((zbf ξ hξ) '' O):=by
  refine ⟨(zbf ξ hξ).isOpenMap O hO,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    apply zfX
    rw [fderiv_comp _ (hF.differentiable (by simp) _)
      (zbf ξ hξ).symm.differentiableAt]
    simpa only [ContinuousLinearEquiv.fderiv,ContinuousLinearMap.coe_comp,
      ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using
      (hImm p hp).comp (zbf ξ hξ).symm.injective
  · rintro _ ⟨p,hp,rfl⟩
    have hi:Function.Injective (fderiv ℝ F
        ((zbf ξ hξ).symm ((zbf ξ hξ) p))):=by
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hImm p hp
    rw [Zed hF hξ _ hi,ContinuousLinearEquiv.symm_apply_apply]
    exact smul_ne_zero (pow_ne_zero 2 (inv_ne_zero (ztP hξ).ne'))
      (hgood p hp).2
public def XFr {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {O S:Set Base} (hO:IsOpen O) (hS:IsClosed S) (hSO:S ⊆ O)
    {ξ:Base} (hξ:ξ≠ 0) (ψ:Base→ ℝ)
    (hImm: ∀ p∈ O,Function.Injective (fderiv ℝ F p))
    (hgood: ∀ p∈ O,Good (zak F p) ξ)
    (hsupp: ∀ p∈ O,zbf ξ hξ p∈ tsupport ψ→ p∈ S):
    zeM F (fun p=>ξ.1 * p.1 + ξ.2 * p.2) ψ S where
  U:=O
  V:=(zbf ξ hξ) '' O
  χ:=zbf ξ hξ
  e:=(zbf ξ hξ).symm
  openU:=hO
  closedS:=hS
  supportU:=hSO
  smoothFe:=hF.comp (zbf ξ hξ).symm.contDiff
  domain:=zBf hF hO hξ hImm hgood
  smoothχ:=(zbf ξ hξ).contDiff.contDiffOn
  maps:=fun p hp=>⟨p,hp,rfl⟩
  inverse:=fun _ _=>(zbf ξ hξ).symm_apply_apply _
  phase:=fun _ _=>rfl
  cutoff:=hsupp
end SR.RM
end
section
open Set
open scoped ContDiff
namespace SR.zai
open SM
public def zby (ξ:Base) (hξ:ξ≠ 0) (U:Set Base) (hU:IsOpen U):
    OpenPartialHomeomorph Base Base where
  toFun:=zbf ξ hξ
  invFun:=(zbf ξ hξ).symm
  source:=U
  target:=(zbf ξ hξ) '' U
  map_source':=fun x hx=>⟨x,hx,rfl⟩
  map_target':=by
    rintro y ⟨x,hx,rfl⟩
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hx
  left_inv':=fun x _=>(zbf ξ hξ).symm_apply_apply x
  right_inv':=fun x _=>(zbf ξ hξ).apply_symm_apply x
  open_source:=hU
  open_target:=(zbf ξ hξ).isOpenMap U hU
  continuousOn_toFun:=(zbf ξ hξ).continuous.continuousOn
  continuousOn_invFun:=(zbf ξ hξ).symm.continuous.continuousOn
@[simp] lemma zAa (ξ:Base) (hξ:ξ≠ 0) (U:Set Base) (hU:IsOpen U):
    (zby ξ hξ U hU).source=U:=rfl
@[simp] lemma zL1 (ξ:Base) (hξ:ξ≠ 0) (U:Set Base) (hU:IsOpen U):
    (zby ξ hξ U hU).target=(zbf ξ hξ) '' U:=rfl
@[simp] lemma Xqp (ξ:Base) (hξ:ξ≠ 0) (U:Set Base) (hU:IsOpen U)
    (x:Base):zby ξ hξ U hU x=zbf ξ hξ x:=rfl
@[simp] lemma zL0 (ξ:Base) (hξ:ξ≠ 0) (U:Set Base) (hU:IsOpen U)
    (x:Base):(zby ξ hξ U hU).symm x=(zbf ξ hξ).symm x:=rfl
lemma zh3 (ξ:Base) (hξ:ξ≠ 0) (U:Set Base) (hU:IsOpen U):
    ContDiff ℝ ∞ (zby ξ hξ U hU)∧
      ContDiff ℝ ∞ (zby ξ hξ U hU).symm:=
  ⟨(zbf ξ hξ).contDiff,(zbf ξ hξ).symm.contDiff⟩
lemma zZG (ξ:Base) (hξ:ξ≠ 0) (U:Set Base) (hU:IsOpen U)
    (x:Base):(zby ξ hξ U hU x).1=za5 ξ x:=rfl
lemma zZF {F:RM.RField 4} (hF:ContDiff ℝ ∞ F)
    {U:Set Base} (hU:IsOpen U) {ξ:Base} (hξ:ξ≠ 0)
    (hImm: ∀ x∈ U,Function.Injective (fderiv ℝ F x))
    (hgood: ∀ x∈ U,Good (RM.zak F x) ξ):
    RM.zb6 (F ∘ (zby ξ hξ U hU).symm)
      (zby ξ hξ U hU).target:=
  RM.zBf hF hU hξ hImm hgood
end SR.zai
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR.zai
open SM
lemma zuJ (φ:Base→ ℝ) (p:Base):
    za5 (zaz φ p)=fderiv ℝ φ p:=by
  apply ContinuousLinearMap.ext
  intro v
  have he:v=v.1 • dx + v.2 • dy:=by ext <;> simp [dx,dy]
  conv_rhs=>rw [he]
  simp only [map_add,map_smul,smul_eq_mul,zg6,zaz]
  ring
lemma zKZ {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    {p:Base} (hp:zaz φ p≠ 0):
    ∃ e:OpenPartialHomeomorph Base Base,p∈ e.source∧
      (∀ x,(e x).1=φ x)∧ContDiff ℝ ∞ e∧ContDiffOn ℝ ∞ e.symm e.target:=by
  let L:=zbf (zaz φ p) hp
  let f:Base→ Base:=fun x=>(φ x,(L x).2)
  have hf:ContDiff ℝ ∞ f:=hφ.prodMk (contDiff_snd.comp L.contDiff)
  have hφ':HasFDerivAt φ (za5 (zaz φ p)) p:=by
    rw [zuJ]
    exact (hφ.differentiable (by simp) p).hasFDerivAt
  have hf':HasFDerivAt f L.toContinuousLinearMap p:=by
    have hprod:=hφ'.prodMk ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp p L.hasFDerivAt)
    have heq:(za5 (zaz φ p)).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp L.toContinuousLinearMap)=L.toContinuousLinearMap:=by
      apply ContinuousLinearMap.ext
      intro v
      rfl
    rw [heq] at hprod
    exact hprod
  let e₀:=hf.contDiffAt.toOpenPartialHomeomorph f hf' (by simp)
  let W:={x:Base | IsUnit (fderiv ℝ f x)}
  have hW:IsOpen W:=Units.isOpen.preimage (hf.continuous_fderiv (by simp))
  have hpW:p∈ W:=by
    change IsUnit (fderiv ℝ f p)
    rw [hf'.fderiv]
    exact L.toUnit.isUnit
  let e:=e₀.restrOpen W hW
  have he:(e:Base→ Base)=f:=rfl
  refine ⟨e,?_,?_,?_,?_⟩
  · exact ⟨hf.contDiffAt.mem_toOpenPartialHomeomorph_source hf' (by simp),hpW⟩
  · exact fun x=>rfl
  · simpa only [he] using hf
  · intro y hy
    have hunit:IsUnit (fderiv ℝ f (e.symm y)):=(e.map_target hy).2
    obtain ⟨u,hu⟩:=hunit
    let D:=ContinuousLinearEquiv.ofUnit u
    have hd:HasFDerivAt e D.toContinuousLinearMap (e.symm y):=by
      rw [he]
      have hfd:=(hf.differentiable (by simp) (e.symm y)).hasFDerivAt
      rw [← hu] at hfd
      exact hfd
    exact (e.contDiffAt_symm hy hd (by rw [he]; exact hf.contDiffAt)).contDiffWithinAt
end SR.zai
end
section
open Set
open scoped ContDiff
namespace SR.zai
open SM
public def zec (ell:Base) (L:ℝ) (p:Base):ℝ:=
  za5 ell p + (L / 2) * (p.1^2 + p.2^2)
lemma zUb (ell:Base) (L:ℝ):
    ContDiff ℝ ∞ (zec ell L):=by
  exact (za5 ell).contDiff.add
    (contDiff_const.mul ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)))
lemma zDm (ell:Base) (L:ℝ) (p:Base):
    HasFDerivAt (zec ell L) (za5 (ell + L • p)) p:=by
  have h1:=(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x:=p)
  have h2:=(ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x:=p)
  have hh:=(za5 ell).hasFDerivAt (x:=p) |>.add
    (((h1.pow 2).add (h2.pow 2)).const_mul (L / 2))
  apply hh.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  simp only [add_apply,smul_apply,zg6,
    ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',
    Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    two_smul,smul_eq_mul]
  ring
lemma Zrj (ell:Base) (L:ℝ) (p v:Base):
    zaa v (zec ell L) p=za5 (ell + L • p) v:=by
  exact congrArg (fun f:Base→L[ℝ] ℝ=>f v)
    (zDm ell L p).fderiv
lemma zv8 (ell:Base) (L:ℝ) (p:Base):
    zaz (zec ell L) p=ell + L • p:=by
  unfold zaz
  rw [(zDm ell L p).fderiv]
  ext <;> simp [zg6,dx,dy]
lemma Zrl {ell p:Base} {L:ℝ} (hL:0≤ L)
    (hp:L * ‖p‖ < ‖ell‖):zaz (zec ell L) p≠ 0:=by
  rw [zv8]
  intro he
  have heq:ell= -(L • p):=eq_neg_of_add_eq_zero_left he
  rw [heq,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg hL] at hp
  exact (lt_irrefl _ hp)
lemma zT9 {ell p:Base} {L:ℝ} (hL:0≤ L)
    (hp:L * ‖p‖ < ‖ell‖):
    ∃ e:OpenPartialHomeomorph Base Base,p∈ e.source∧
      (∀ x,(e x).1=zec ell L x)∧
      ContDiff ℝ ∞ e∧ContDiffOn ℝ ∞ e.symm e.target:=
  zKZ (zUb ell L)
    (Zrl hL hp)
lemma Zrm (ell:Base) (L:ℝ) (p v w:Base):
    zaa v (zaa w (zec ell L)) p=
      L * (v.1*w.1 + v.2*w.2):=by
  have he:zaa w (zec ell L)=
      fun p=>za5 ell w + L * za5 w p:=by
    funext q
    rw [Zrj]
    simp only [zg6,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul]
    ring
  rw [he]
  have hh:=(hasFDerivAt_const (za5 ell w) p).add
    ((za5 w).hasFDerivAt (x:=p) |>.const_mul L)
  change (fderiv ℝ ((fun _:Base=>za5 ell w) +
    fun p=>L * za5 w p) p) v=_
  rw [hh.fderiv]
  simp only [smul_apply,smul_eq_mul,zero_add,zg6]
  ring
public abbrev ziY:=zae.Tensor × (Base→L[ℝ] zae.Tensor)
public def zj1 (J:ziY):ℝ:=J.1 0 * J.1 2 - (J.1 1)^2
public def zgq (J:ziY):Fin 3→ Base:=
  let a:Fin 3→ ℝ:= ![J.2 dx 0 / 2,J.2 dy 0 / 2,J.2 dy 1 - J.2 dx 2 / 2]
  let b:Fin 3→ ℝ:= ![J.2 dx 1 - J.2 dy 0 / 2,J.2 dx 2 / 2,J.2 dy 2 / 2]
  fun i=>((J.1 2 * a i - J.1 1 * b i) / zj1 J,
    (J.1 0 * b i - J.1 1 * a i) / zj1 J)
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
public def zjN (Gamma:Fin 3→ Base) (v w:Base):Base:=
  (v.1*w.1) • Gamma 0 + (v.1*w.2 + v.2*w.1) • Gamma 1 + (v.2*w.2) • Gamma 2
public def zcp (h:Base→ zae.Tensor) (phi:Base→ ℝ)
    (p v w:Base):ℝ:=
  zaa v (zaa w phi) p -
    za5 (zaz phi p) (zjN (zgq (h p,fderiv ℝ h p)) v w)
lemma zUa (h:Base→ zae.Tensor) (ell:Base) (L:ℝ)
    (p v w:Base):
    zcp h (zec ell L) p v w=
      L * (v.1*w.1 + v.2*w.2) - za5 (ell + L • p)
        (zjN (zgq (h p,fderiv ℝ h p)) v w):=by
  rw [zcp,Zrm,
    zv8]
lemma zJR (h:Base→ zae.Tensor) (p:Base):
    zcp h (Prod.fst:Base→ ℝ) p dy dy=
      -(zgq (h p,fderiv ℝ h p) 2).1:=by
  have he:zec dx 0=(Prod.fst:Base→ ℝ):=by
    funext q
    simp [zec,zg6,dx]
  have hh:=zUa h dx 0 p dy dy
  rw [he] at hh
  simpa [zjN,zg6,dx,dy] using hh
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
lemma Zrk {h:Base→ zae.Tensor}
    {ell p:Base} {L B K r:ℝ} (hL:0≤ L) (hB:0≤ B)
    (hK:‖ell‖ ≤ K) (hp:‖p‖ ≤ r)
    (hGamma: ∀ i,‖zgq (h p,fderiv ℝ h p) i‖ ≤ B)
    (v:Base):
    (L - 4*B*(K+L*r)) * (v.1^2+v.2^2)≤
      zcp h (zec ell L) p v v:=by
  have hg1: |ell.1+L*p.1| ≤ K+L*r:=by
    calc
      _≤ |ell.1|+|L*p.1| :=abs_add_le _ _
      _≤ K+L*r:=by
        rw [abs_mul,abs_of_nonneg hL]
        exact add_le_add ((norm_fst_le ell).trans hK)
          (mul_le_mul_of_nonneg_left ((norm_fst_le p).trans hp) hL)
  have hg2: |ell.2+L*p.2| ≤ K+L*r:=by
    calc
      _≤ |ell.2|+|L*p.2| :=abs_add_le _ _
      _≤ K+L*r:=by
        rw [abs_mul,abs_of_nonneg hL]
        exact add_le_add ((norm_snd_le ell).trans hK)
          (mul_le_mul_of_nonneg_left ((norm_snd_le p).trans hp) hL)
  obtain ⟨hc1,hc2⟩:=zTD hB hGamma v
  let C:=zjN (zgq (h p,fderiv ℝ h p)) v v
  have hdot: |za5 (ell+L • p) C| ≤ 4*B*(K+L*r)*(v.1^2+v.2^2):=by
    have hk:0≤ K+L*r:=(abs_nonneg _).trans hg1
    calc
      _≤ |ell.1+L*p.1| * |C.1| + |ell.2+L*p.2| * |C.2| :=by
        simpa only [zg6,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
          Prod.smul_snd,smul_eq_mul,abs_mul] using
          abs_add_le ((ell.1+L*p.1)*C.1) ((ell.2+L*p.2)*C.2)
      _≤ (K+L*r)*(2*B*(v.1^2+v.2^2)) +
          (K+L*r)*(2*B*(v.1^2+v.2^2)):=
        add_le_add (mul_le_mul hg1 hc1 (abs_nonneg _) hk)
          (mul_le_mul hg2 hc2 (abs_nonneg _) hk)
      _=_:=by ring
  rw [zUa]
  have hh:=(le_abs_self (za5 (ell+L • p) C)).trans hdot
  dsimp only [C] at hh
  nlinarith
lemma Zxe {B K:ℝ} (hB:0≤ B) (hK:0≤ K):
    ∃ L r:ℝ,0 < L∧0 < r∧
      ∀ (h:Base→ zae.Tensor) (ell p:Base),‖ell‖ ≤ K→ ‖p‖ ≤ r→
        (∀ i,‖zgq (h p,fderiv ℝ h p) i‖ ≤ B)→
        ∀ v:Base,(L/2)*(v.1^2+v.2^2)≤
          zcp h (zec ell L) p v v:=by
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
  refine ⟨L,r,hL,hr,fun h ell p hell hp hGamma v=> ?_⟩
  have hb:=Zrk hL.le hB hell hp hGamma v
  nlinarith [mul_le_mul_of_nonneg_right hsmall (add_nonneg (sq_nonneg v.1) (sq_nonneg v.2))]
lemma zTn {J:Set ziY}
    (hJ:IsCompact J) (hdet: ∀ j∈ J,zj1 j≠ 0)
    {K:ℝ} (hK:0≤ K):
    ∃ L r:ℝ,0 < L∧0 < r∧
      ∀ (h:Base→ zae.Tensor) (ell p:Base),‖ell‖ ≤ K→ ‖p‖ ≤ r→
        (h p,fderiv ℝ h p)∈ J→ ∀ v:Base,
        (L/2)*(v.1^2+v.2^2)≤
          zcp h (zec ell L) p v v:=by
  obtain ⟨B,hB,hbound⟩:=zJc hJ hdet
  obtain ⟨L,r,hL,hr,hphase⟩:=Zxe hB hK
  exact ⟨L,r,hL,hr,fun h ell p hell hp hj v=>hphase h ell p hell hp (hbound _ hj) v⟩
lemma ZyH {J:Set ziY}
    (hJ:IsCompact J) (hdet: ∀ j∈ J,zj1 j≠ 0)
    (ell:Fin 3→ Base) (hell: ∀ i,ell i≠ 0):
    ∃ L r:ℝ,0 < L∧0 < r∧
      ∀ (h:Base→ zae.Tensor) (p:Base),‖p‖ ≤ r→
        (h p,fderiv ℝ h p)∈ J→ ∀ i,
          (∀ v:Base,v≠ 0→
            0 < zcp h (zec (ell i) L) p v v)∧
          ∃ e:OpenPartialHomeomorph Base Base,p∈ e.source∧
            (∀ x,(e x).1=zec (ell i) L x)∧
            ContDiff ℝ ∞ e∧ContDiffOn ℝ ∞ e.symm e.target:=by
  obtain ⟨L,r,hL,hr,hphase⟩:=zTn hJ hdet (norm_nonneg ell)
  let a:=Finset.univ.inf' Finset.univ_nonempty (fun i:Fin 3=>‖ell i‖)
  have ha:0 < a:=(Finset.lt_inf'_iff _).mpr
    (fun i _=>norm_pos_iff.mpr (hell i))
  let r':=min r (a/(2*L))
  have hr':0 < r':=lt_min hr (div_pos ha (mul_pos (by norm_num) hL))
  refine ⟨L,r',hL,hr',fun h p hp hj i=> ?_⟩
  have hp':‖p‖ ≤ r:=hp.trans (min_le_left _ _)
  have ha_i:a≤ ‖ell i‖ :=Finset.inf'_le _ (Finset.mem_univ i)
  have hregular:L*‖p‖ < ‖ell i‖ :=by
    have hsmall:L*‖p‖ ≤ a/2:=by
      calc
        _≤ L*(a/(2*L)):=mul_le_mul_of_nonneg_left (hp.trans (min_le_right _ _)) hL.le
        _=a/2:=by field_simp [hL.ne']
    linarith
  refine ⟨?_,zT9 hL.le hregular⟩
  intro v hv
  have hq0:v.1^2+v.2^2≠ 0:=by
    intro hz
    have ⟨hv1,hv2⟩:v.1=0∧v.2=0:=⟨by nlinarith,by nlinarith⟩
    exact hv (Prod.ext hv1 hv2)
  have hq:0 < v.1^2+v.2^2:=lt_of_le_of_ne
    (add_nonneg (sq_nonneg v.1) (sq_nonneg v.2)) (Ne.symm hq0)
  exact (mul_pos (half_pos hL) hq).trans_le
    (hphase h (ell i) p (norm_le_pi_norm ell i) hp' hj v)
end SR.zai
end
section
open Set Function Filter
open scoped Topology
open scoped ContDiff
namespace SR.zai
open SM
public def zcn (c p:Base):ℝ:=(p.1-c.1)^2 + (p.2-c.2)^2
public def zhc (c:Base) (r:ℝ) (p:Base):ℝ:=
  expNegInvGlue (r^2 - zcn c p)
lemma zlP (c:Base):
    ContDiff ℝ ∞ (zcn c):=by
  unfold zcn
  fun_prop
lemma zvV:
    ContDiff ℝ ∞ (fun z:(Base × ℝ) × Base=>zhc z.1.1 z.1.2 z.2):=by
  apply expNegInvGlue.contDiff.comp
  unfold zcn
  fun_prop
lemma zSk (c:Base) (r:ℝ):
    ContDiff ℝ ∞ (zhc c r):=by
  exact expNegInvGlue.contDiff.comp (contDiff_const.sub (zlP c))
lemma Znj (c:Base) (r:ℝ) (p:Base):
    0≤ zhc c r p:=expNegInvGlue.nonneg _
lemma zvW (c:Base) (r:ℝ) (p:Base):
    zhc c r p=0↔r^2≤ zcn c p:=by
  simp only [zhc,expNegInvGlue.zero_iff_nonpos,sub_nonpos]
lemma Znk (c:Base) (r:ℝ) (p:Base):
    0 < zhc c r p↔zcn c p < r^2:=by
  constructor
  · intro hp
    apply lt_of_not_ge
    intro hge
    exact (ne_of_gt hp) ((zvW c r p).mpr hge)
  · intro hp
    exact expNegInvGlue.pos_of_pos (sub_pos.mpr hp)
lemma Znn (c:Base) (r:ℝ):
    support (zhc c r)={p | zcn c p < r^2}:=by
  ext p
  change ¬ zhc c r p=0↔zcn c p < r^2
  rw [zvW,not_le]
lemma zyP {c p:Base} {r:ℝ}
    (hp:zcn c p≤ r^2):‖p-c‖ ≤ |r| :=by
  have h₁: |p.1-c.1| ≤ |r| :=by
    apply sq_le_sq.mp
    unfold zcn at hp
    nlinarith [sq_nonneg (p.2-c.2)]
  have h₂: |p.2-c.2| ≤ |r| :=by
    apply sq_le_sq.mp
    unfold zcn at hp
    nlinarith [sq_nonneg (p.1-c.1)]
  simpa only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,max_le_iff]
    using And.intro h₁ h₂
lemma Xc9 (c:Base) (r:ℝ):
    HasCompactSupport (zhc c r):=by
  apply (isCompact_closedBall c |r|).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal
  · intro p hp
    rw [Znn] at hp
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact zyP hp.le
  · exact Metric.isClosed_closedBall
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
lemma Xdc (c:Base) {r:ℝ} (hr:0 < r)
    {p:Base} (hp:zcn c p=r^2):
    zaz (zcn c) p≠ 0:=by
  intro hz
  have hx:=congrArg Prod.fst hz
  have hy:=congrArg Prod.snd hz
  change zaa dx (zcn c) p=0 at hx
  change zaa dy (zcn c) p=0 at hy
  rw [zIP] at hx hy
  simp only [dx,dy] at hx hy
  unfold zcn at hp
  nlinarith [sq_pos_of_pos hr]
lemma Znl (q:Base × ℝ) (p:Base):
    fderiv ℝ (zhc q.1 q.2) p=
      (fderiv ℝ (fun z:(Base × ℝ) × Base=>zhc z.1.1 z.1.2 z.2) (q,p)).comp
        (ContinuousLinearMap.inr ℝ (Base × ℝ) Base):=by
  have hi:HasFDerivAt (fun x:Base=>(q,x))
      (ContinuousLinearMap.inr ℝ (Base × ℝ) Base) p:=by
    exact (hasFDerivAt_const q p).prodMk (hasFDerivAt_id p)
  exact (zvV.differentiable (by simp) (q,p) |>.hasFDerivAt.comp p hi).fderiv
lemma Znm:
    Continuous (fun z:(Base × ℝ) × Base=>fderiv ℝ (zhc z.1.1 z.1.2) z.2):=by
  have hc:=(zvV.continuous_fderiv (by simp)).clm_comp
    (continuous_const:Continuous (fun _:(Base × ℝ) × Base=>
      ContinuousLinearMap.inr ℝ (Base × ℝ) Base))
  simpa only [Znl] using hc
private lemma Zpk {E:Type*} [NormedAddCommGroup E]
    (f:(Base × ℝ) × Base→ E) (hf:Continuous f)
    {K:Set Base} (hK:IsCompact K) (q:Base × ℝ) {eps:ℝ} (heps:0 < eps):
    ∃ delta:ℝ,0 < delta∧ ∀ q':Base × ℝ,‖q'-q‖ < delta→ ∀ p∈ K,
      ‖f (q',p)-f (q,p)‖ < eps:=by
  have hc:Continuous (fun z:(Base × ℝ) × Base=>‖f z-f (q,z.2)‖):=
    (hf.sub (hf.comp (continuous_const.prodMk continuous_snd))).norm
  have hev: ∀ᶠ q' in 𝓝 q,∀ p∈ K,‖f (q',p)-f (q,p)‖ < eps:=by
    apply hK.eventually_forall_of_forall_eventually
    intro p _
    have he:‖f (q,p)-f (q,p)‖ < eps:=by simpa only [sub_self,norm_zero] using heps
    exact (hc.continuousAt (x:=(q,p))).eventually (gt_mem_nhds he)
  obtain ⟨delta,hdelta,hnear⟩:=Metric.eventually_nhds_iff.mp hev
  exact ⟨delta,hdelta,fun q' hq'=>hnear (by simpa only [dist_eq_norm] using hq')⟩
lemma Xc8 {K:Set Base} (hK:IsCompact K)
    (q:Base × ℝ) {eps:ℝ} (heps:0 < eps):
    ∃ delta:ℝ,0 < delta∧ ∀ q':Base × ℝ,‖q'-q‖ < delta→ ∀ p∈ K,
      |zhc q'.1 q'.2 p - zhc q.1 q.2 p| < eps∧
      ‖fderiv ℝ (zhc q'.1 q'.2) p -
        fderiv ℝ (zhc q.1 q.2) p‖ < eps:=by
  let f:(Base × ℝ) × Base→ ℝ × (Base→L[ℝ] ℝ):=fun z=>
    (zhc z.1.1 z.1.2 z.2,fderiv ℝ (zhc z.1.1 z.1.2) z.2)
  have hf:Continuous f:=
    zvV.continuous.prodMk Znm
  obtain ⟨delta,hdelta,hnear⟩:=Zpk f hf hK q heps
  refine ⟨delta,hdelta,fun q' hq' p hp=> ?_⟩
  have hh:=hnear q' hq' p hp
  constructor
  · exact (norm_fst_le (f (q',p)-f (q,p))).trans_lt hh
  · exact (norm_snd_le (f (q',p)-f (q,p))).trans_lt hh
end SR.zai
end
end OAI
end

section
open Bundle Manifold
open scoped ContDiff Topology
open OMA.S_mo_78026 (Plane Space I₂ I₄)
universe u
private theorem mo78026_shrink
    (h : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace Plane M] [IsManifold I₂ ∞ M] [CompactSpace M]
      (g : ContMDiffRiemannianMetric I₂ ∞ Plane (fun p : M ↦ TangentSpace I₂ p)),
      ∃ F : M → Space, ContMDiff I₂ I₄ ∞ F ∧
        (∀ p, Function.Injective (mfderiv I₂ I₄ F p)) ∧
        ∀ p (v w : TangentSpace I₂ p),
          inner ℝ (mfderiv I₂ I₄ F p v) (mfderiv I₂ I₄ F p w) = g.inner p v w)
    (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold I₂ ∞ M] [CompactSpace M]
    (g : ContMDiffRiemannianMetric I₂ ∞ Plane (fun p : M ↦ TangentSpace I₂ p)) :
    ∃ F : M → Space, ContMDiff I₂ I₄ ∞ F ∧
      (∀ p, Function.Injective (mfderiv I₂ I₄ F p)) ∧
      ∀ p (v w : TangentSpace I₂ p),
        inner ℝ (mfderiv I₂ I₄ F p v) (mfderiv I₂ I₄ F p w) = g.inner p v w := by
  have : Small.{0} M := by
    obtain ⟨B, hBcount, _, hBbasis⟩ := TopologicalSpace.exists_countable_basis M
    have hinj : Function.Injective (fun p : M => {U : B | p ∈ U.val}) := by
      intro p q hpq
      by_contra hne
      obtain ⟨V, W, hVopen, _, hpV, hqW, hdisj⟩ := t2_separation hne
      obtain ⟨U, hUB, hpU, hUV⟩ := hBbasis.isOpen_iff.mp hVopen p hpV
      have hmem : (⟨U, hUB⟩ : B) ∈ {U : B | p ∈ U.val} := hpU
      dsimp only at hpq; rw [hpq] at hmem
      exact Set.disjoint_left.mp hdisj (hUV hmem) hqW
    have : Countable B := hBcount.to_subtype
    exact small_of_injective hinj
  let e : M ≃ Shrink.{0} M := equivShrink M
  letI tS : TopologicalSpace (Shrink.{0} M) := TopologicalSpace.induced e.symm inferInstance
  let he : M ≃ₜ Shrink.{0} M :=
    { e with
      continuous_toFun := continuous_induced_rng.mpr (by
        convert (continuous_id : Continuous (id : M → M)) using 1
        funext x; exact e.symm_apply_apply x)
      continuous_invFun := continuous_induced_dom }
  have : T2Space (Shrink.{0} M) := he.symm.isEmbedding.t2Space
  have : SecondCountableTopology (Shrink.{0} M) := he.symm.isEmbedding.secondCountableTopology
  have : CompactSpace (Shrink.{0} M) := he.compactSpace
  letI cS : ChartedSpace Plane (Shrink.{0} M) :=
    { atlas := (fun φ : OpenPartialHomeomorph M Plane => he.symm.toOpenPartialHomeomorph.trans φ) '' atlas Plane M
      chartAt := fun x => he.symm.toOpenPartialHomeomorph.trans (chartAt Plane (e.symm x))
      mem_chart_source := fun x => ⟨trivial, mem_chart_source Plane (e.symm x)⟩
      chart_mem_atlas := fun x => ⟨chartAt Plane (e.symm x), chart_mem_atlas Plane (e.symm x), rfl⟩ }
  have hcm : ∀ {φ ψ : OpenPartialHomeomorph M Plane},
      (he.symm.toOpenPartialHomeomorph.trans φ).symm.trans (he.symm.toOpenPartialHomeomorph.trans ψ) =
        φ.symm.trans ψ := by
    intro φ ψ
    ext y
    · simp [
        Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.toOpenPartialHomeomorph_symm_apply]
    · simp [OpenPartialHomeomorph.trans_toPartialEquiv, PartialEquiv.trans_symm_eq_symm_trans_symm,
        PartialEquiv.symm_symm, Homeomorph.toOpenPartialHomeomorph_apply,
        Homeomorph.toOpenPartialHomeomorph_symm_apply]
    · simp [OpenPartialHomeomorph.trans_toPartialEquiv, PartialEquiv.trans_symm_eq_symm_trans_symm,
        PartialEquiv.symm_symm, Homeomorph.toOpenPartialHomeomorph_apply,
        Homeomorph.toOpenPartialHomeomorph_symm_apply]
  have : HasGroupoid (Shrink.{0} M) (contDiffGroupoid ∞ I₂) := by
    refine ⟨?_⟩
    rintro _ _ ⟨φ, hφ, rfl⟩ ⟨ψ, hψ, rfl⟩
    rw [hcm]
    exact StructureGroupoid.compatible (contDiffGroupoid ∞ I₂) hφ hψ
  have : IsManifold I₂ ∞ (Shrink.{0} M) := ⟨⟩
  have hhe_smooth : ContMDiff I₂ I₂ ∞ (he : M → Shrink.{0} M) := by
    intro p
    rw [contMDiffAt_iff]
    refine ⟨he.continuous.continuousAt, ?_⟩
    rw [show Set.range (I₂ : Plane → Plane) = Set.univ from Set.range_id, contDiffWithinAt_univ]
    refine (contDiffAt_id (x := extChartAt I₂ p p)).congr_of_eventuallyEq ?_
    have ht : (chartAt Plane p).target ∈ 𝓝 ((chartAt Plane p) p) :=
      (chartAt Plane p).open_target.mem_nhds (mem_chart_target Plane p)
    filter_upwards [ht] with y hy
    change (chartAt Plane (e.symm (e p))) (e.symm (e ((chartAt Plane p).symm y))) = y
    simp [(chartAt Plane p).right_inv hy]
  have hhe_symm_smooth : ContMDiff I₂ I₂ ∞ (he.symm : Shrink.{0} M → M) := by
    intro x
    rw [contMDiffAt_iff]
    refine ⟨he.symm.continuous.continuousAt, ?_⟩
    rw [show Set.range (I₂ : Plane → Plane) = Set.univ from Set.range_id, contDiffWithinAt_univ]
    refine (contDiffAt_id (x := extChartAt I₂ x x)).congr_of_eventuallyEq ?_
    have ht : (chartAt Plane (e.symm x)).target ∈ 𝓝 ((chartAt Plane (e.symm x)) (e.symm x)) :=
      (chartAt Plane (e.symm x)).open_target.mem_nhds (mem_chart_target Plane (e.symm x))
    filter_upwards [ht] with y hy
    change (chartAt Plane (e.symm x)) (e.symm (he ((chartAt Plane (e.symm x)).symm y))) = y
    simp [he, (chartAt Plane (e.symm x)).right_inv hy]
  have htcc : ∀ (a b y : Shrink.{0} M),
      tangentCoordChange I₂ a b y = tangentCoordChange I₂ (e.symm a) (e.symm b) (e.symm y) := by
    intro a b y
    have hch : ∀ z : Shrink.{0} M, (chartAt Plane z : Shrink.{0} M → Plane) = (chartAt Plane (e.symm z)) ∘ e.symm := fun _ => rfl
    have hchs : ∀ z : Shrink.{0} M, ((chartAt Plane z).symm : Plane → Shrink.{0} M) = e ∘ (chartAt Plane (e.symm z)).symm := fun _ => rfl
    simp only [tangentCoordChange, tangentBundleCore_coordChange, achart, extChartAt,
      I₂, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, Set.range_id, id_eq, Function.comp_def, hch, hchs]
    congr 1; funext z
    exact congrArg (chartAt Plane (e.symm b)) (e.symm_apply_apply _)
  let g' : ContMDiffRiemannianMetric I₂ ∞ Plane (fun x : Shrink.{0} M ↦ TangentSpace I₂ x) :=
    { inner := fun x => g.inner (e.symm x)
      symm := fun x v w => g.symm (e.symm x) v w
      pos := fun x v hv => g.pos (e.symm x) v hv
      isVonNBounded := fun x => g.isVonNBounded (e.symm x)
      contMDiff := by
        intro x
        refine (contMDiffAt_section (IB := I₂) (n := ∞) (F := Plane →L[ℝ] Plane →L[ℝ] ℝ)
          (E := fun y : Shrink.{0} M => TangentSpace I₂ y →L[ℝ] TangentSpace I₂ y →L[ℝ] ℝ) x).mpr ?_
        have hgp := (contMDiffAt_section (IB := I₂) (n := ∞) (F := Plane →L[ℝ] Plane →L[ℝ] ℝ)
          (E := fun q : M => TangentSpace I₂ q →L[ℝ] TangentSpace I₂ q →L[ℝ] ℝ) (e.symm x)).mp
          (g.contMDiff (e.symm x))
        refine (hgp.comp x (hhe_symm_smooth x)).congr_of_eventuallyEq ?_
        have hmem : (trivializationAt (Plane →L[ℝ] Plane →L[ℝ] ℝ)
            (fun y : Shrink.{0} M => TangentSpace I₂ y →L[ℝ] TangentSpace I₂ y →L[ℝ] ℝ) x).baseSet ∈ 𝓝 x :=
          (trivializationAt _ _ x).open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ x)
        filter_upwards [hmem] with y hy
        ext v w
        simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
          ContinuousLinearMap.comp_apply, Function.comp_apply]
        have hys : y ∈ (chartAt Plane x).source := by
          have : y ∈ (trivializationAt Plane (TangentSpace I₂) x).baseSet := hy.1
          simpa only [TangentBundle.trivializationAt_baseSet] using this
        have hys' : e.symm y ∈ (chartAt Plane (e.symm x)).source := hys.2
        have hsym : ∀ u : Plane,
            (trivializationAt Plane (TangentSpace I₂) x).symmL ℝ y u =
            (trivializationAt Plane (TangentSpace I₂) (e.symm x)).symmL ℝ (e.symm y) u := by
          intro u
          rw [TangentBundle.symmL_trivializationAt_eq_core hys,
              TangentBundle.symmL_trivializationAt_eq_core hys']
          exact congrFun (congrArg DFunLike.coe (htcc x y y)) u
        have hclm : ∀ L : TangentSpace I₂ y →L[ℝ] ℝ,
            (trivializationAt (Plane →L[ℝ] ℝ) (fun z : Shrink.{0} M => TangentSpace I₂ z →L[ℝ] ℝ) x).continuousLinearMapAt ℝ y L =
            (trivializationAt (Plane →L[ℝ] ℝ) (fun q : M => TangentSpace I₂ q →L[ℝ] ℝ) (e.symm x)).continuousLinearMapAt ℝ (e.symm y) L := by
          intro L
          ext u
          have h1 : y ∈ (trivializationAt (Plane →L[ℝ] ℝ) (fun z : Shrink.{0} M => TangentSpace I₂ z →L[ℝ] ℝ) x).baseSet := hy.2
          have h2 : e.symm y ∈ (trivializationAt (Plane →L[ℝ] ℝ) (fun q : M => TangentSpace I₂ q →L[ℝ] ℝ) (e.symm x)).baseSet := ⟨hys', trivial⟩
          rw [Trivialization.continuousLinearMapAt_apply, Trivialization.continuousLinearMapAt_apply,
              Trivialization.coe_linearMapAt_of_mem _ h1, Trivialization.coe_linearMapAt_of_mem _ h2]
          simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
            ContinuousLinearMap.comp_apply, hsym]
          rfl
        rw [hclm]
        change ((trivializationAt (Plane →L[ℝ] ℝ) (fun q : M => TangentSpace I₂ q →L[ℝ] ℝ) (e.symm x)).continuousLinearMapAt ℝ (e.symm y)
          (g.inner (e.symm y) ((trivializationAt Plane (TangentSpace I₂) x).symmL ℝ y v))) w =
          ((trivializationAt (Plane →L[ℝ] ℝ) (fun q : M => TangentSpace I₂ q →L[ℝ] ℝ) (e.symm x)).continuousLinearMapAt ℝ (e.symm y)
          (g.inner (e.symm y) ((trivializationAt Plane (TangentSpace I₂) (e.symm x)).symmL ℝ (e.symm y) v))) w
        rw [hsym] }
  obtain ⟨F', hF's, hF'i, hF'iso⟩ := h (Shrink.{0} M) g'
  have hmf : ∀ p : M, mfderiv I₂ I₄ (F' ∘ he) p = mfderiv I₂ I₄ F' (he p) := by
    intro p
    rw [mfderiv_comp p (hF's.mdifferentiable (by simp) (he p)) (hhe_smooth.mdifferentiable (by simp) p)]
    have hid : mfderiv I₂ I₂ he p = ContinuousLinearMap.id ℝ Plane := by
      have heq : writtenInExtChartAt I₂ I₂ p he =ᶠ[𝓝 (extChartAt I₂ p p)] id := by
        have ht : (chartAt Plane p).target ∈ 𝓝 ((chartAt Plane p) p) :=
          (chartAt Plane p).open_target.mem_nhds (mem_chart_target Plane p)
        filter_upwards [ht] with y hy
        change (chartAt Plane (e.symm (e p))) (e.symm (e ((chartAt Plane p).symm y))) = y
        simp [(chartAt Plane p).right_inv hy]
      have hmd : MDifferentiableAt I₂ I₂ (he : M → Shrink.{0} M) p :=
        hhe_smooth.mdifferentiable (by simp) p
      have hfd : fderivWithin ℝ (writtenInExtChartAt I₂ I₂ p (he : M → Shrink.{0} M))
          (Set.range (I₂ : Plane → Plane)) (extChartAt I₂ p p) = ContinuousLinearMap.id ℝ Plane := by
        rw [show Set.range (I₂ : Plane → Plane) = Set.univ from Set.range_id, fderivWithin_univ]
        exact ((hasFDerivAt_id _).congr_of_eventuallyEq heq).fderiv
      exact (show HasMFDerivAt I₂ I₂ (he : M → Shrink.{0} M) p (ContinuousLinearMap.id ℝ Plane) from ⟨hmd.continuousAt, by rw [show Set.range (I₂ : Plane → Plane) = Set.univ from Set.range_id]; exact hasFDerivWithinAt_univ.mpr ((hasFDerivAt_id _).congr_of_eventuallyEq heq)⟩).mfderiv
    rw [hid]
    ext v; rfl
  refine ⟨F' ∘ he, hF's.comp hhe_smooth, fun p => by rw [hmf]; exact hF'i (he p),
    fun p v w => by rw [hmf]; exact (hF'iso (he p) v w).trans (congrArg (fun q => g.inner q v w) (e.symm_apply_apply p))⟩

end
section
open Bundle Manifold
open scoped ContDiff
open OMA.S_mo_78026 (Plane Space I₂ I₄)
namespace OMA.R_mo_78026_R2

def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold I₂ ∞ M] [CompactSpace M]
    (g : ContMDiffRiemannianMetric I₂ ∞ Plane (fun p : M ↦ TangentSpace I₂ p)) (F : M → Space),
    (∀ p (v w : TangentSpace I₂ p),
      inner ℝ (mfderiv I₂ I₄ F p v) (mfderiv I₂ I₄ F p w) = g.inner p v w) →
    ∀ p, Function.Injective (mfderiv I₂ I₄ F p)

def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold I₂ ∞ M] [CompactSpace M]
    (g : ContMDiffRiemannianMetric I₂ ∞ Plane (fun p : M ↦ TangentSpace I₂ p)),
    ∃ F : M → Space, ContMDiff I₂ I₄ ∞ F ∧
    ∀ p (v w : TangentSpace I₂ p),
      inner ℝ (mfderiv I₂ I₄ F p v) (mfderiv I₂ I₄ F p w) = g.inner p v w

theorem main : H1 → H2 → type_of% @OMA.S_mo_78026.main :=
  by
  intro hd he M _ _ _ _ _ _ _ g
  apply mo78026_shrink _ M g
  intro N _ _ _ _ _ _ h
  obtain ⟨F, hF, hi⟩ := he N h
  exact ⟨F, hF, hd N h F hi, hi⟩

end OMA.R_mo_78026_R2
end
