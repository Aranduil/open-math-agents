import OMAReductions.R_mo_78026_R3_H3_R1
/- Apache-2.0. Adapted from mo-78026.R1 (laurilehtinen), mo-78026.R2, openai/math and sphere-eversion.
See mo-78026.R3 for the full attribution and shallow-tree reorganization. -/

noncomputable section
namespace OAI
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace SM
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
public def zlo {n:ℕ} (G Z:Field n) (v w:Base) (p:Base):ℂ:=
  zaa v G p ⬝ᵥ zaa w Z p + zaa w G p ⬝ᵥ zaa v Z p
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
public def zgm (τ:ℝ) (G Z:Field n) (v w:Base) (p:Base):ℂ:=
  zlo G Z v w p + (Complex.I / (τ:ℂ)) *
    ((v.1:ℂ) * covector G Z w p + (w.1:ℂ) * covector G Z v p)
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
public def zlD (hxx hxy hyy:Scalar):Tensor:=fun p=> ![hxx p,hxy p,hyy p]
public def zfj (τ:ℝ) (G Z:Field n):Tensor:=
  zlD (zgm τ G Z dx dx) (zgm τ G Z dx dy)
    (zgm τ G Z dy dy)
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
lemma WB.zdg {U:Set E} {s t C:ℝ} {m:ℕ} {f:E→ F}
    (h:WB U s m C f) (ht:0≤ t) (hts:t≤ s):WB U t m C f:=by
  intro j hj x hx
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hts j) (norm_nonneg _)).trans (h j hj x hx)
lemma WB.fderivWithin {U:Set E} (hU:UniqueDiffOn ℝ U) {s C:ℝ} {m:ℕ} {f:E→ F}
    (hs:0 < s) (hb:WB U s (m + 1) C f):
    WB U s m (C / s) (fderivWithin ℝ f U):=by
  intro j hj x hx
  rw [norm_iteratedFDerivWithin_fderivWithin hU hx]
  apply (le_div_iff₀ hs).2
  have hh:=hb (j + 1) (Nat.add_le_add_right hj 1) x hx
  rw [pow_succ] at hh
  nlinarith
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
public def zcO (m:ℕ) (K:ℝ):ℝ:=
  2 * znb m K * (1 + 2 ^ (m + 1) * K)
lemma zDf {G:Field n} {U:Set Base} (h:zbD G U)
    {V:Field n} {f:Tensor} (hV:ContDiffOn ℝ ∞ V U) (hf:ContDiffOn ℝ ∞ f U) (q:ℕ):
    ContDiffOn ℝ ∞ (zlV G V f q) U:=by
  intro p hp
  exact (zTK (h.zix hp)
    ((hV p hp).contDiffAt (h.isOpen.mem_nhds hp)) ((hf p hp).contDiffAt (h.isOpen.mem_nhds hp))
    (h.determinant p hp) (h.good p hp) q).contDiffWithinAt
lemma Zji {U:Set Base} (hU:UniqueDiffOn ℝ U)
    {s C:ℝ} {m:ℕ} {f:Tensor} (hs:0 < s) (hC:0≤ C)
    (hf:ContDiffOn ℝ ∞ f U) (hb:WB U s m C f) (a:ℂ):
    WB U s m (‖a‖ * C) (fun p=>a • f p):=by
  apply WB.pi hU hs (mul_nonneg (norm_nonneg _) hC)
  · intro i
    exact contDiffOn_const.mul (contDiffOn_pi.mp hf i)
  · intro i
    exact (hb.component hU hs.le hC hf i).const_mul hU (contDiffOn_pi.mp hf i) a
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
end Quantitative
end SM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zav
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
end zav
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace SM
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
end SM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zav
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
lemma zrE {n:ℕ} {U:Set Base} {A B:Base→ CVec n}
    (hA:ContDiffOn ℝ ∞ A U) (hB:ContDiffOn ℝ ∞ B U):
    ContDiffOn ℝ ∞ (fun p=>zca (A p) (B p)) U:=by
  have hc:=zDd hB
  have hd:ContDiffOn ℝ ∞ (fun p=>A p ⬝ᵥ conjugate (B p)) U:=
    ContDiffOn.sum (fun i _=>(contDiffOn_pi.mp hA i).mul (contDiffOn_pi.mp hc i))
  simpa only [Function.comp_def,zLA,zca] using
    zzP.contDiff.comp_contDiffOn hd
end zav
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace SM
open SR.WE
public structure zgA {n:ℕ} (G:Field n) (U:Set Base) (V:Field n):Prop where
  smooth:ContDiffOn ℝ ∞ V U
  perpX: ∀ p∈ U,zaa dx G p ⬝ᵥ V p=0
  perpY: ∀ p∈ U,zaa dy G p ⬝ᵥ V p=0
  perpSecond: ∀ p∈ U,zbQ G p ⬝ᵥ V p=0
public def zfm {n:ℕ} (τ:ℝ) (V:Field n) (v:Base):Field n:=
  fun p=>(Complex.I / (τ:ℂ) * (v.1:ℂ)) • V p
lemma zjO {n:ℕ} (τ:ℝ) {V:Field n} {U:Set Base}
    (hV:ContDiffOn ℝ ∞ V U) (v:Base):
    ContDiffOn ℝ ∞ (zfm τ V v) U:=by
  unfold zfm
  simpa only [Pi.smul_def'] using
    (contDiffOn_const (c:=Complex.I / (τ:ℂ) * (v.1:ℂ))).smul hV
end SM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace NF
public def minor3 (X Y B:Vec) (i j k:Fin 4):ℝ:=
  X i * (Y j * B k - Y k * B j) - X j * (Y i * B k - Y k * B i) +
    X k * (Y i * B j - Y j * B i)
public def zf9 (X Y B:Vec):Vec:=
  ![-minor3 X Y B 1 2 3,minor3 X Y B 0 2 3,
    -minor3 X Y B 0 1 3,minor3 X Y B 0 1 2]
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
end NF
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zbj
open Set
public def cell (h R:ℝ) (a:Index):Set Base:=
  {x | |x.1 - h * a.1| < R * h∧ |x.2 - h * a.2| < R * h}
end zbj
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zbj
open Set
public def center (a:Index):Base:=((a.1:ℝ),(a.2:ℝ))
public def cutoff (h:ℝ) (a:Index) (x:Base):ℝ:=
  zlm (h⁻¹ • x - center a)
lemma zoR (h:ℝ) (a:Index):ContDiff ℝ ∞ (cutoff h a):=by
  have hs:ContDiff ℝ ∞ (fun x:Base=>h⁻¹ • x):=contDiff_const_smul _
  exact zlm.contDiff.comp (hs.sub contDiff_const)
lemma zGB {h R x:ℝ} {a:ℤ} (hh:0 < h):
    |h⁻¹ * x - a| < R↔ |x - h * a| < R * h:=by
  have he:h⁻¹ * x - a=(x-h*a)/h:=by field_simp
  rw [he,abs_div,abs_of_pos hh,div_lt_iff₀ hh]
lemma zKl {h:ℝ} (hh:0 < h) (a:Index) {x:Base}
    (hx:x∈ cell h 1 a):cutoff h a x=1:=by
  apply zlm.one_of_mem_closedBall
  simp only [Metric.mem_closedBall,dist_zero_right,zlm]
  change ‖h⁻¹ • x - center a‖ ≤ 1
  rw [Prod.norm_def,max_le_iff]
  have hx1:=(zGB hh).mpr hx.1
  have hx2:=(zGB hh).mpr hx.2
  exact ⟨hx1.le,hx2.le⟩
end zbj
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace SM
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
lemma zC7 {F:RField 4} (hF:ContDiff ℝ ∞ F) (p:Base):
    complexify (zgw F p)=zbQ (fun p=>complexify (F p)) p:=by
  have hd (v:Base):zaa v (fun q=>complexify (F q))=
      fun q=>complexify (zaa v F q):=by
    funext q; exact znJ (hF.differentiable (by simp) q) v
  unfold zgw zbQ zdc
  rw [hd dx,hd dy,znJ ((zbK hF dy).differentiable (by simp) p)]
  exact ztB _ _ _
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
end RM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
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
end RM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zdV
open SR.WE
open Set
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def zGu (p:Fin 2→ ℝ):ℝ:=
  (Real.sqrt (p 0) + Real.sqrt (p 1))⁻¹
lemma ZgD {u v:ℝ} (hu:0 < u) (hv:0 < v):
    Real.sqrt u - Real.sqrt v=(u - v) * zGu ![u,v]:=by
  have hh:Real.sqrt u + Real.sqrt v≠ 0:=ne_of_gt
    (add_pos (Real.sqrt_pos.2 hu) (Real.sqrt_pos.2 hv))
  dsimp [zGu]
  rw [← div_eq_mul_inv]
  apply (eq_div_iff hh).2
  nlinarith [Real.sq_sqrt hu.le,Real.sq_sqrt hv.le]
end zdV
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zae
open SR.SM SR.RM
open SR.zdV SR.WE
open Set
lemma zr2 (i:Fin 3):‖zbV i‖ ≤ 1:=by
  fin_cases i <;> norm_num [zbV,dx,dy,Prod.norm_def]
lemma zsT (i:Fin 3):‖zbW i‖ ≤ 1:=by
  fin_cases i <;> norm_num [zbW,dx,dy,Prod.norm_def]
end zae
end SR
namespace SR
namespace zae
open SR.SM SR.RM SR.zdV
open SR.WE SR.zbx
open Set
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
end zae
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace WE
open Set
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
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
end WE
end SR
namespace SR
namespace WE
open Set
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma WB.zcr {U:Set E} (hU:IsOpen U) {f:E→ F}
    {s C:ℝ} {m:ℕ} (hb:WB univ s m C f):WB U s m C f:=by
  intro j hj x hx
  rw [iteratedFDerivWithin_of_isOpen j hU hx]
  simpa only [iteratedFDerivWithin_univ] using hb j hj x (mem_univ x)
lemma WB.zl1 {U K:Set E} (hU:IsOpen U) (hK:IsClosed K)
    (hKU:K ⊆ U) {f:E→ F} {s C:ℝ} {m:ℕ} (hC:0≤ C)
    (hb:WB U s m C f) (hz: ∀ x∈ U,x ∉ K→ f x=0):
    WB univ s m C (U.indicator f):=by
  classical
  apply WB.zeO hU ((zlF hK hz).trans hKU) hC
  apply hb.congr
  intro x hx
  exact indicator_of_mem hx f
end WE
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zbj
open Set Function WE
open scoped Classical
public def zjH (s:Finset Index) (h:ℝ) (x:Base):ℝ:=
  ∑ a∈ s,(cutoff h a x)^2
public def zd4 (s:Finset Index) (h:ℝ) (a:Index) (x:Base):ℝ:=
  cutoff h a x / Real.sqrt (zjH s h x)
lemma ZgE (s:Finset Index) (h:ℝ):ContDiff ℝ ∞ (zjH s h):=
  ContDiff.sum (fun a _=>(zoR h a).pow 2)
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
end zbj
end SR
namespace SR
namespace zbj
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
end zbj
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zbj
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
end zbj
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM Set Bundle Manifold
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
public def zeA (p:M):Set Base:=
  za9.symm ⁻¹' (extChartAt pM p).target
public def zaG (F:M→ Space) (p:M):RField 4:=
  sC ∘ F ∘ (extChartAt pM p).symm ∘ za9.symm
lemma zhJ (p:M):IsOpen (zeA p):=by
  apply IsOpen.preimage za9.symm.continuous
  simpa [extChartAt_target,pM] using (chartAt Plane p).open_target
lemma zpX [IsManifold pM ∞ M] {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (p:M):
    ContDiffOn ℝ ∞ (zaG F p) (zeA p):=by
  apply ContMDiffOn.contDiffOn
  have hChart:=contMDiffOn_extChartAt_symm (I:=pM) (n:=(∞ :ℕ∞ω)) p
  have h1:=hF.comp_contMDiffOn hChart
  have h2:=sC.contDiff.contMDiff.comp_contMDiffOn h1
  exact h2.comp za9.symm.contDiff.contMDiff.contMDiffOn
    (fun x hx=>hx)
lemma zeQ (v w:Space):
    sC v ⬝ᵥ sC w=inner ℝ v w:=by
  simp [sC,dotProduct,PiLp.inner_apply,mul_comm]
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM Set Bundle Manifold
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma zrJ (p:M):
    ContMDiffOn 𝓘(ℝ,Base) pM ∞ (zdn p) (zeA p):=by
  exact (contMDiffOn_extChartAt_symm (I:=pM) (n:=(∞ :ℕ∞ω)) p).comp
    za9.symm.contDiff.contMDiff.contMDiffOn (fun x hx=>hx)
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace SM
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
public def zbY (F:RField 4) (p:Base):zeL:=
  ![zaa dx F p,zaa dy F p,zaa dx (zaa dx F) p,
    zaa dx (zaa dy F) p,zaa dy (zaa dy F) p]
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
lemma zrG {F:RField 4} (hF:ContDiff ℝ ∞ F):ContDiff ℝ ∞ (zbY F):=by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact zbK hF dx
  · exact zbK hF dy
  · exact zbK (zbK hF dx) dx
  · exact zbK (zbK hF dy) dx
  · exact zbK (zbK hF dy) dy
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
end zai
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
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
end RM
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
open Set Function Filter zai SM RM zbj
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [CompactSpace M]
public def zds (p:M) (ψ:M→ ℝ) (s:Finset Index) (h:ℝ) (a:Index):M→ ℝ:=
  fun q=>ψ q * zd4 s h a (ziE p q)
omit [IsManifold pM ∞ M] [T2Space M] [CompactSpace M] in
lemma zj8 (p:M) (ψ:M→ ℝ) (s:Finset Index) (h:ℝ) (a:Index):
    tsupport (zds p ψ s h a) ⊆ tsupport ψ:=tsupport_mul_subset_left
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
end RM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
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
end RM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM zai Set Filter
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
lemma zcD (p:M):
    (ccV p).source=(chartAt Plane p).source:=by
  simp [ccV]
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
namespace SR
namespace RM
open SR.SM SR.WE
open SR.zav (zh6)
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
public def za7 {n:ℕ} (F:RField n):Base→ Fin 3→ ℝ:=
  fun p=> ![zaq F dx dx p,zaq F dx dy p,zaq F dy dy p]
public def zbA {n:ℕ} (F U:RField n):Base→ Fin 3→ ℝ:=
  fun p=> ![zgR F U dx dx p,zgR F U dx dy p,
    zgR F U dy dy p]
end RM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
open SR.SM SR.WE
open SR.zae (zbV zbW)
lemma zmg {n:ℕ} (F:RField n) (p:Base) (i:Fin 3):
    za7 F p i=zaq F (zbV i) (zbW i) p:=by
  fin_cases i <;> rfl
lemma zme {n:ℕ} (F U:RField n) (p:Base) (i:Fin 3):
    zbA F U p i=zgR F U (zbV i) (zbW i) p:=by
  fin_cases i <;> rfl
lemma zsr (i:Fin 3):‖zbV i‖ ≤ 1:=by
  fin_cases i <;> norm_num [zbV,dx,dy,Prod.norm_def]
lemma zss (i:Fin 3):‖zbW i‖ ≤ 1:=by
  fin_cases i <;> norm_num [zbW,dx,dy,Prod.norm_def]
end RM
end SR
namespace SR
namespace WE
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
end WE
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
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
end RM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zae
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
lemma zC5 {χ e:Base→ Base} {p:Base}
    (hχ:DifferentiableAt ℝ χ p) (he:DifferentiableAt ℝ e (χ p))
    (hinv:e ∘ χ=ᶠ[nhds p] id) (A:zbg):
    zjn χ p (zjn e (χ p) A)=A:=by
  unfold zjn
  rw [Zqh,← fderiv_comp p he hχ,
    hinv.fderiv_eq,fderiv_id,Zqi]
end zae
end SR
namespace SR
namespace zae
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
end zae
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
open SR.SM SR.WE
open SR.zae (zbV zbW)
lemma zqI {n:ℕ} {F X:RField n} {p:Base}
    (hF:DifferentiableAt ℝ F p) (hX:DifferentiableAt ℝ X p):
    za7 (fun q=>F q + X q) p=
      za7 F p + zbA F X p + za7 X p:=by
  ext i
  simp only [Pi.add_apply,zmg,zme,
    ZNz hF hX]
end RM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
open SR.SM
open SR.zav (zca zdo conjugate displacement ztW ztQ zcV zew zF9 ZdL zKq)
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
end RM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zae
open SR.SM (Base zaa)
open SR.WE
open SR.RM (complexify)
lemma zDc {n:ℕ} {U:Set Base} {A:Base→ Fin n→ ℝ}
    (hA:ContDiffOn ℝ ∞ A U):ContDiffOn ℝ ∞ (fun p=>complexify (A p)) U:=by
  apply contDiffOn_pi.mpr
  intro i
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_pi.mp hA i)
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
end zae
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace SM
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
end SM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
open SR.SM SR.zae SR.WE
open SR.zav (zdo conjugate displacement zew)
public def zeD {n:ℕ} {ι:Type*} (τ:ℝ) (φ:ι→ Base→ ℝ)
    (Z:ι→ Field n):zb4 ι→ SM.Tensor
  | .inl i=>zFt τ (φ i) (Z i)
  | .inr ⟨i,j,b⟩=>if b then zpb τ (φ i) (φ j) (Z i) (Z j)
    else zm8 τ (φ i) (φ j) (Z i) (Z j)
end RM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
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
end RM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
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
end RM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zav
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
end zav
end SR
namespace SR
namespace RM
open SR.SM SR.zae
open SR.zav (zca zdo Zjs Zjt zQI zQJ Zju)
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
end RM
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
lemma zFx {n:ℕ} (τ:ℝ) (φ:Base→ ℝ) (p:Base):
    zcz τ φ (fun _=>(0:Ambient n)) p=0:=by
  ext i
  simp [zcz,zdo,zca]
end RM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zae
open SR.SM SR.RM SR.zdV
open SR.WE SR.zbx
open Set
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
end zae
end SR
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
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
open WE
public def zn9 (i:zlI):LowJet:=Pi.single i 1
end JP
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zai
open SM RM
lemma zAq {n:ℕ} (B:Fin 3→ RVec n) (ξ:Base) (a:ℝ):
    ‖zaF B (-(a • ξ).2,(a • ξ).1)‖ =
      a^2*‖zaF B (-ξ.2,ξ.1)‖ :=by
  have he:(-(a • ξ).2,(a • ξ).1)=a • (-ξ.2,ξ.1):=by
    ext <;> simp [mul_neg]
  rw [he,zu4,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg a)]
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
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM zai Set Filter
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma zg6 (ξ x:SM.Base):za5 ξ x=ξ.1*x.1+ξ.2*x.2:=rfl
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
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [CompactSpace M]
lemma zjW (p:M) {ψ:M→ ℝ} (hψ:tsupport ψ ⊆ (chart p).source)
    (f:M→ V):HasCompactSupport (localize p ψ f):=
  ((isClosed_tsupport ψ).isCompact.image_of_continuousOn
    ((chart p).continuousOn.mono hψ)).of_isClosed_subset (isClosed_tsupport _) (zAb p hψ f)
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
  [IsManifold pM ∞ M]
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma ze2 (p:M) {χ:M→ ℝ}
    (hχ:ContMDiff pM 𝓘(ℝ) ∞ χ)
    (hs:tsupport χ ⊆ (chart p).source) {h:Base→ V} (hh:ContDiff ℝ ∞ h):
    ContMDiff pM 𝓘(ℝ,V) ∞ (restore p χ h):=by
  apply (zJF (chart p).open_source
    (isClosed_tsupport χ) hs
    (hχ.contMDiffOn.smul (hh.contMDiff.comp_contMDiffOn (chart_smooth p))) ?_).1
  intro x _ hx
  change χ x • h (chart p x)=0
  rw [image_eq_zero_of_notMem_tsupport hx,zero_smul]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
variable [CompactSpace M]
omit [CompactSpace M] in
lemma ZPh (i:A.centers) (f:M→ V) (x:M):
    restore (i:M) (A.outer i) (localize (i:M) (A.weight i) f) x=
      (A.weight i x) ^ 2 • f x:=by
  by_cases hx:x∈ (chart (i:M)).source
  · rw [restore,indicator_of_mem hx,zsh _ _ _ hx]
    by_cases hzero:A.weight i x=0
    · simp only [hzero,zero_pow (by decide:2≠ 0),zero_smul,smul_zero]
    · rw [A.outer_one i x (subset_tsupport _ hzero),one_smul]
  · have hz:A.weight i x=0:=image_eq_zero_of_notMem_tsupport
      (fun h=>hx (A.weight_support i h))
    simp only [restore,indicator_of_notMem hx,hz,zero_pow (by decide:2≠ 0),zero_smul]
omit [CompactSpace M] in
lemma zGT (f:M→ V):
    (∑ i:A.centers,restore (i:M) (A.outer i) (localize (i:M) (A.weight i) f))=f:=by
  funext x
  simp only [Finset.sum_apply,A.ZPh]
  rw [← Finset.sum_smul,A.partition,one_smul]
end SmoothingAtlas
end FS
end SR
end
section
open scoped ContDiff Topology
namespace SR
namespace FS
open Set WE
open JP (Base)
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma zC3 {O K:Set Base}
    (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    {χ:Base→ ℝ} (hχ:ContDiff ℝ ∞ χ) (hχK:tsupport χ ⊆ K)
    {T:Base→ Base} (hT:ContDiffOn ℝ ∞ T O) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (f:Base→ V) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContDiff ℝ ∞ f→
      WB Set.univ s m C f→
      WB Set.univ s m (D * C) (fun x=>χ x • f (T x)):=by
  obtain ⟨U,hU,hKU,hUO,hUc⟩:=exists_open_between_and_isCompact_closure hK hO hKO
  have hsub:U ⊆ O:=subset_closure.trans hUO
  obtain ⟨A,hA,hbA⟩:=zjm hO.uniqueDiffOn hUc hUO hχ.contDiffOn m
  obtain ⟨B,hB,hbB⟩:=zjm hO.uniqueDiffOn hUc hUO hT m
  refine ⟨2 ^ m * A * ((m.factorial:ℝ) * B ^ m),by positivity,?_⟩
  intro f s C hs hs1 hC hf hb
  have hTj: ∀ j,1≤ j→ j≤ m→ ∀ x∈ U,
      ‖iteratedFDerivWithin ℝ j T U x‖ ≤ B:=by
    intro j _ hj x hx
    have ht:ContDiffAt ℝ (j:ℕ∞ω) T x:=
      (hT.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt (hO.mem_nhds (hsub hx))
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn ht hx]
    have h:=hbB j hj x (subset_closure hx)
    rwa [iteratedFDerivWithin_eq_iteratedFDeriv hO.uniqueDiffOn ht (hsub hx)] at h
  have hχb:WB U s m A χ:=by
    intro j hj x hx
    have ht:ContDiffAt ℝ (j:ℕ∞ω) χ x:=(hχ.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn ht hx]
    have h:=hbA j hj x (subset_closure hx)
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hO.uniqueDiffOn ht (hsub hx)] at h
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hs.le hs1)).trans h
  have hc:=hb.zgY hU.uniqueDiffOn uniqueDiffOn_univ hs hs1 hB hC
    (hT.mono hsub) hf.contDiffOn (fun _ _=>mem_univ _) hTj
  have hcomp:ContDiffOn ℝ ∞ (fun x=>f (T x)) U:=
    hf.contDiffOn.comp (hT.mono hsub) (fun _ _=>mem_univ _)
  have hp:=hχb.smul_real hU.uniqueDiffOn hs.le (zero_le_one.trans hA)
    (by positivity) hχ.contDiffOn hcomp hc
  have hlocal:ContDiffOn ℝ ∞ (fun x=>χ x • f (T x)) U:=hχ.contDiffOn.smul hcomp
  intro j hj x _
  rw [iteratedFDerivWithin_univ]
  by_cases hx:x∈ U
  · have ht:ContDiffAt ℝ (j:ℕ∞ω) (fun x=>χ x • f (T x)) x:=
      (hlocal.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt (hU.mem_nhds hx)
    have h:=hp j hj x hx
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn ht hx] at h
    convert h using 1
    ring
  · have hxK:x ∉ K:=fun hk=>hx (hKU hk)
    have hxχ:x ∉ tsupport χ:=fun hx'=>hxK (hχK hx')
    have heq:(fun y=>χ y • f (T y))=ᶠ[𝓝 x] (fun _=>(0:V)):=by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hxχ] with y hy
      simp only [Pi.zero_apply] at hy
      rw [hy,zero_smul]
    have hd:=(heq.iteratedFDeriv ℝ j).self_of_nhds
    rw [hd]
    simp only [iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,mul_zero]
    positivity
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
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
variable [CompactSpace M]
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
omit [CompactSpace M] in
lemma zL6 (i j:A.centers) (h:Base→ V):
    localize (i:M) (A.weight i) (restore (j:M) (A.outer j) h)=
      fun x=>A.zpa i j x • h (transition (i:M) (j:M) x):=by
  funext x
  by_cases hi:x∈ (chart (i:M)).target
  · by_cases hj:(chart (i:M)).symm x∈ (chart (j:M)).source
    · simp only [localize,restore,zpa,indicator_of_mem hi,indicator_of_mem hj]
      rw [smul_smul]
      rfl
    · have hz:A.outer j ((chart (i:M)).symm x)=0:=
        image_eq_zero_of_notMem_tsupport (fun hp=>hj (A.outer_support j hp))
      simp only [localize,restore,zpa,indicator_of_mem hi,indicator_of_notMem hj,
        hz,smul_zero,zero_smul]
  · simp only [localize,zpa,indicator_of_notMem hi,zero_smul]
lemma Zbv (i j:A.centers) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (h:Base→ V) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContDiff ℝ ∞ h→ WE.WB Set.univ s m C h→
      WE.WB Set.univ s m (D * C)
        (localize (i:M) (A.weight i) (restore (j:M) (A.outer j) h)):=by
  obtain ⟨D,hD,hb⟩:=zC3 (V:=V)
    (transition (i:M) (j:M)).open_source (A.zxb i j)
    (A.zxc i j) (A.zFl i j) (A.zFm i j)
    (zjd (i:M) (j:M)) m
  refine ⟨D,hD,?_⟩
  intro h s C hs hs1 hC hh hbh
  rw [A.zL6]
  exact hb h s C hs hs1 hC hh hbh
end SmoothingAtlas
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
omit [IsManifold pM ∞ M] in
lemma zul {ι:Type*} (b:Finset ι) (p:M) (ψ:M→ ℝ) (f:ι→ M→ V):
    localize p ψ (∑ i∈ b,f i)=fun x=> ∑ i∈ b,localize p ψ (f i) x:=by
  funext x
  by_cases hx:x∈ (chart p).target <;>
    simp [localize,hx,Finset.sum_apply,Finset.smul_sum]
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
open scoped ContDiff
namespace SR
namespace FS
open WE MeasureTheory
open JP (Base)
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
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
variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
lemma zVO {A E:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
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
lemma ZuE {A E:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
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
public def zeE (H:Base→ Space) (p:Base):LowJet
  | .inl _=>0
  | .inr (i,a)=>jet H (lowWord i) a p
lemma ztb {H:Base→ Space} (hH:ContDiff ℝ ∞ H):
    ContDiff ℝ ∞ (zeE H):=by
  apply contDiff_pi.mpr
  intro i
  cases i with
  | inl i=>exact contDiff_const
  | inr i=>exact zim hH (lowWord i.1) i.2
end JP
end SR
end
section
open TopologicalSpace
open scoped Distributions NNReal
namespace SR
namespace JP
open WE
variable {A:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
public abbrev zah (K:Compacts A):=ContDiffMapSupportedIn A F ⊤ K
public def zal (K:Compacts A) (s:ℝ≥0) (m:ℕ):
    Seminorm ℝ (zah (F:=F) K):=
  (Finset.range (m + 1)).sup fun j=>
    s ^ j • ContDiffMapSupportedIn.seminorm ℝ A F ⊤ K j
lemma ZgP {K:Compacts A} (s:ℝ≥0) (m j:ℕ)
    (hj:j≤ m) (f:zah (F:=F) K):
    (s:ℝ) ^ j * ContDiffMapSupportedIn.seminorm ℝ A F ⊤ K j f≤
      zal K s m f:=by
  let q:ℕ→ Seminorm ℝ (zah (F:=F) K):=
    fun j=>s ^ j • ContDiffMapSupportedIn.seminorm ℝ A F ⊤ K j
  have h:q j f≤ (Finset.range (m + 1)).sup q f:=
    Seminorm.le_finset_sup_apply (show j∈ Finset.range (m + 1) by simpa using hj)
  simpa only [q,zal,smul_apply,NNReal.smul_def,
    NNReal.coe_pow,smul_eq_mul] using h
lemma zdl {K:Compacts A} (s:ℝ≥0) (m:ℕ)
    (f:zah (F:=F) K):
    WB Set.univ s m (zal K s m f) f:=by
  intro j hj x _
  rw [iteratedFDerivWithin_univ]
  calc
    (s:ℝ) ^ j * ‖iteratedFDeriv ℝ j f x‖ ≤
        (s:ℝ) ^ j * ContDiffMapSupportedIn.seminorm ℝ A F ⊤ K j f:=
      mul_le_mul_of_nonneg_left (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ)
        (pow_nonneg s.coe_nonneg _)
    _≤ _:=ZgP s m j hj f
lemma zdL {K:Compacts A} {s:ℝ≥0} (hs:0 < (s:ℝ))
    {m:ℕ} {C:ℝ} (hC:0≤ C) (f:zah (F:=F) K)
    (hb:WB Set.univ s m C f):zal K s m f≤ C:=by
  apply Seminorm.finset_sup_apply_le hC
  intro j hj
  have hjm:j≤ m:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  change (s:ℝ) ^ j * ContDiffMapSupportedIn.seminorm ℝ A F ⊤ K j f≤ C
  have hn:ContDiffMapSupportedIn.seminorm ℝ A F ⊤ K j f≤ C / (s:ℝ) ^ j:=by
    apply (ContDiffMapSupportedIn.seminorm_top_le_iff ℝ (div_nonneg hC (pow_nonneg s.coe_nonneg _)) j f).2
    intro x _
    simpa only [iteratedFDerivWithin_univ] using hb.zgn hs hjm (Set.mem_univ x)
  calc
    _≤ (s:ℝ) ^ j * (C / (s:ℝ) ^ j):=mul_le_mul_of_nonneg_left hn (pow_nonneg s.coe_nonneg _)
    _=C:=by field_simp [ne_of_gt hs]
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
open WE
variable {A B F:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup F] [NormedSpace ℝ F]
public def zuV (e:A ≃ₗᵢ[ℝ] B) (K:Compacts A) (f:zah (F:=F) K):
    zah (F:=F) (K.map e e.continuous):=
  ⟨f ∘ e.symm,f.contDiff.comp e.symm.contDiff,fun y hy=>by
    apply f.zero_on_compl
    intro hx
    exact hy ⟨e.symm y,hx,e.apply_symm_apply y⟩⟩
public def Zdu (e:A ≃ₗᵢ[ℝ] B) (K:Compacts A)
    (f:zah (F:=F) (K.map e e.continuous)):zah (F:=F) K:=
  ⟨f ∘ e,f.contDiff.comp e.contDiff,fun x hx=>by
    apply f.zero_on_compl
    rintro ⟨z,hz,hzx⟩
    exact hx (e.injective hzx ▸ hz)⟩
public def zke (e:A ≃ₗᵢ[ℝ] B) (K:Compacts A):
    zah (F:=F) K ≃ₗ[ℝ] zah (F:=F) (K.map e e.continuous) where
  toFun:=zuV e K
  invFun:=Zdu e K
  left_inv f:=by
    apply DFunLike.ext
    intro x
    change f (e.symm (e x))=f x
    rw [e.symm_apply_apply]
  right_inv f:=by
    apply DFunLike.ext
    intro x
    change f (e (e.symm x))=f x
    rw [e.apply_symm_apply]
  map_add' f g:=by
    apply DFunLike.ext
    intro x
    rfl
  map_smul' c f:=by
    apply DFunLike.ext
    intro x
    rfl
end JP
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold
open JP (Base pI zeF)
variable {M V:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zff (f:A.centers→ SM.Base→ V):M→ V:=
  ∑ i:A.centers,restore (i:M) (A.outer i) (f i ∘ pI)
lemma ztg (f:A.centers→ SM.Base→ V)
    (hf: ∀ i,ContDiff ℝ ∞ (f i)):ContMDiff pM 𝓘(ℝ,V) ∞ (A.zff f):=by
  have hh:ContMDiff pM 𝓘(ℝ,V) ∞
      (fun x=> ∑ i:A.centers,restore (i:M) (A.outer i) (f i ∘ pI) x):=
    ContMDiff.sum (fun i _=>ze2 (i:M) (A.outer_smooth i) (A.outer_support i)
      ((hf i).comp pI.contDiff))
  convert hh using 1
  funext x
  simp only [zff,Finset.sum_apply]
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
lemma zlY (H:Tensor) (v w:Plane):
    zaU H v w=evaluate H (za9 v) (za9 w):=by
  simp [zaU,zAR,zAT,evaluate]
  ring
end FS
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold Bundle
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {E:M→ Type*} [∀ x,TopologicalSpace (E x)]
  [∀ x,AddCommGroup (E x)] [∀ x,Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
variable (e:A.centers→ Trivialization F (TotalSpace.proj:TotalSpace F E→ M))
  [∀ i,MemTrivializationAtlas (e i)]
lemma zvJ (i:A.centers) (f g:Base→ F):
    A.zaL e i (f + g)=A.zaL e i f + A.zaL e i g:=by
  funext x
  simp only [zaL,Pi.add_apply,map_add,smul_add]
lemma zCM (i:A.centers) (a:ℝ) (f:Base→ F):
    A.zaL e i (a • f)=a • A.zaL e i f:=by
  funext x
  simp only [zaL,Pi.smul_apply,map_smul,smul_smul]
  rw [mul_comm]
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
lemma zmn {f:A.centers→ SM.Base→ Tensor}
    (hf: ∀ i,ContDiff ℝ ∞ (f i)):
    ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (A.zba f p)):=by
  apply ContMDiff.sum_section
  intro i _
  exact A.zmy A.zap A.zb1 i
    (zaU.contDiff.comp ((hf i).comp pI.contDiff))
variable [CompactSpace M]
lemma zkg (i:A.centers) {u: ∀ x:M,CT x}
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (u p))):
    ContDiff ℝ ∞ (A.zaw i u):=
  (A.zq3 i hu).comp pI.symm.contDiff
lemma zk3 (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (f:A.centers→ SM.Base→ Tensor) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ (∀ i,ContDiff ℝ ∞ (f i))→
      (∀ i,SR.WE.WB univ s m C (f i))→
      A.TW s m (D*C) (A.zba f):=by
  obtain ⟨D,hD,hd⟩:=A.zCN A.zap A.zb1 m
  refine ⟨D * ‖zaU‖,mul_nonneg hD (norm_nonneg _),?_⟩
  intro f s C hs hs1 hC hf hb
  have hh:=hd (fun i y=>zaU (f i (pI y))) s
    (‖zaU‖ * C) hs hs1 (mul_nonneg (norm_nonneg _) hC)
    (fun i=>zaU.contDiff.comp ((hf i).comp pI.contDiff))
    (fun i=>(zeF pI (hf i) (hb i)).linear
      uniqueDiffOn_univ hs.le ((hf i).comp pI.contDiff).contDiffOn zaU)
  have hout:A.TW s m (D * (‖zaU‖ * C))
      (A.zba f):=hh
  convert hout using 1
  ring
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance XBQ: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zh9 (f g:A.centers→ SM.Base→ Tensor):
    A.zba (f+g)=A.zba f + A.zba g:=by
  funext p
  simp only [zba,Pi.add_apply,map_add,zaL,smul_add,
    Finset.sum_add_distrib]
lemma zx0 (a:ℝ) (f:A.centers→ SM.Base→ Tensor):
    A.zba (a • f)=a • A.zba f:=by
  funext p
  simp only [zba,Pi.smul_apply,map_smul,zaL,smul_smul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]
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
public def zaY (i:A.centers):SM.Base→ ℝ:=
  A.zbk i ∘ pI.symm
variable [CompactSpace M]
lemma zjy (i:A.centers):ContDiff ℝ ∞ (A.zaY i):=
  (A.zjk i).comp pI.symm.contDiff
end SmoothingAtlas
end FS
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
open WE
variable {A B F:Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
public def zbv (e:OpenPartialHomeomorph A B) (K:Compacts A)
    (hK:(K:Set A) ⊆ e.source):Compacts B:=
  ⟨e '' K,K.isCompact.image_of_continuousOn (e.continuousOn.mono hK)⟩
omit [NormedSpace ℝ A] [NormedSpace ℝ B] in
lemma zgG (e:OpenPartialHomeomorph A B) (K:Compacts A)
    (hK:(K:Set A) ⊆ e.source):(zbv e K hK:Set B) ⊆ e.target:=by
  rintro _ ⟨x,hx,rfl⟩
  exact e.map_source (hK hx)
omit [NormedSpace ℝ B] in
lemma zCR (e:OpenPartialHomeomorph A B) (K:Compacts A)
    (hK:(K:Set A) ⊆ e.source) (f:zah (F:=F) K):
    ∀ y∈ e.target,y ∉ (zbv e K hK:Set B)→ f (e.symm y)=0:=by
  intro y hy hn
  apply f.zero_on_compl
  intro hx
  exact hn ⟨e.symm y,hx,e.right_inv hy⟩
public def zla (e:OpenPartialHomeomorph A B)
    (he:ContDiffOn ℝ ∞ e.symm e.target) (K:Compacts A)
    (hK:(K:Set A) ⊆ e.source) (f:zah (F:=F) K):
    zah (F:=F) (zbv e K hK):=
  ContDiffMapSupportedIn.of_support_subset
    (zmD e.open_target (zbv e K hK).isCompact.isClosed
      (zgG e K hK) (f.contDiff.comp_contDiffOn he) (zCR e K hK f))
    (subset_closure.trans (zlF (zbv e K hK).isCompact.isClosed
      (zCR e K hK f)))
@[simp] lemma zvQ (e:OpenPartialHomeomorph A B)
    (he:ContDiffOn ℝ ∞ e.symm e.target) (K:Compacts A)
    (hK:(K:Set A) ⊆ e.source) (f:zah (F:=F) K) (y:B):
    zla e he K hK f y=e.target.indicator (f ∘ e.symm) y:=rfl
public def zR0 (e:OpenPartialHomeomorph A B)
    (he:ContDiffOn ℝ ∞ e.symm e.target) (K:Compacts A)
    (hK:(K:Set A) ⊆ e.source):
    zah (F:=F) K→ₗ[ℝ] zah (F:=F) (zbv e K hK) where
  toFun:=zla e he K hK
  map_add' f g:=by
    apply DFunLike.ext
    intro y
    by_cases hy:y∈ e.target <;> simp [zvQ,hy]
  map_smul' c f:=by
    apply DFunLike.ext
    intro y
    by_cases hy:y∈ e.target <;> simp [zvQ,hy]
lemma zIG (e:OpenPartialHomeomorph A B)
    (he:ContDiffOn ℝ ∞ e.symm e.target) (K:Compacts A)
    (hK:(K:Set A) ⊆ e.source) (f:zah (F:=F) K)
    {x:A} (hx:x∈ e.source):zla e he K hK f (e x)=f x:=by
  rw [zvQ,Set.indicator_of_mem (e.map_source hx)]
  simp only [Function.comp_apply,e.left_inv hx]
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
open WE
variable {A B F:Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
omit [NormedSpace ℝ A] in
lemma zvP (e:OpenPartialHomeomorph A B) (K:Compacts A)
    (hK:(K:Set A) ⊆ e.source) (f:zah (F:=F) (zbv e K hK)):
    ∀ x∈ e.source,x ∉ (K:Set A)→ f (e x)=0:=by
  intro x hx hn
  apply f.zero_on_compl
  rintro ⟨z,hz,hez⟩
  have hzx:z=x:=by
    have hh:=congrArg e.symm hez
    simpa only [e.left_inv (hK hz),e.left_inv hx] using hh
  exact hn (hzx ▸ hz)
public def zfi (e:OpenPartialHomeomorph A B)
    (he:ContDiffOn ℝ ∞ e e.source) (K:Compacts A)
    (hK:(K:Set A) ⊆ e.source) (f:zah (F:=F) (zbv e K hK)):
    zah (F:=F) K:=
  ContDiffMapSupportedIn.of_support_subset
    (zmD e.open_source K.isCompact.isClosed hK
      (f.contDiff.comp_contDiffOn he) (zvP e K hK f))
    (subset_closure.trans (zlF K.isCompact.isClosed (zvP e K hK f)))
@[simp] lemma zyK (e:OpenPartialHomeomorph A B)
    (he:ContDiffOn ℝ ∞ e e.source) (K:Compacts A)
    (hK:(K:Set A) ⊆ e.source) (f:zah (F:=F) (zbv e K hK)) (x:A):
    zfi e he K hK f x=e.source.indicator (f ∘ e) x:=rfl
lemma ZmI (e:OpenPartialHomeomorph A B)
    (he:ContDiffOn ℝ ∞ e e.source) (hi:ContDiffOn ℝ ∞ e.symm e.target) (K:Compacts A)
    (hK:(K:Set A) ⊆ e.source) (f:zah (F:=F) K):
    zfi e he K hK (zla e hi K hK f)=f:=by
  apply DFunLike.ext
  intro x
  by_cases hx:x∈ e.source
  · rw [zyK,Set.indicator_of_mem hx]
    exact zIG e hi K hK f hx
  · rw [zyK,Set.indicator_of_notMem hx]
    exact (f.zero_on_compl (fun hk=>hx (hK hk))).symm
lemma ZmK (e:OpenPartialHomeomorph A B)
    (he:ContDiffOn ℝ ∞ e e.source) (hi:ContDiffOn ℝ ∞ e.symm e.target) (K:Compacts A)
    (hK:(K:Set A) ⊆ e.source) (f:zah (F:=F) (zbv e K hK)):
    zla e hi K hK (zfi e he K hK f)=f:=by
  apply DFunLike.ext
  intro y
  by_cases hy:y∈ e.target
  · rw [zvQ,Set.indicator_of_mem hy]
    change zfi e he K hK f (e.symm y)=f y
    rw [zyK,Set.indicator_of_mem (e.map_target hy)]
    simp only [Function.comp_apply,e.right_inv hy]
  · rw [zvQ,Set.indicator_of_notMem hy]
    exact (f.zero_on_compl (fun hk=>hy (zgG e K hK hk))).symm
public def zRY (e:OpenPartialHomeomorph A B)
    (he:ContDiffOn ℝ ∞ e e.source) (hi:ContDiffOn ℝ ∞ e.symm e.target) (K:Compacts A)
    (hK:(K:Set A) ⊆ e.source):
    zah (F:=F) K ≃ₗ[ℝ] zah (F:=F) (zbv e K hK) where
  toFun:=zla e hi K hK
  invFun:=zfi e he K hK
  left_inv:=ZmI e he hi K hK
  right_inv:=ZmK e he hi K hK
  map_add':=(zR0 e hi K hK).map_add
  map_smul':=(zR0 e hi K hK).map_smul
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
open WE zae
variable (e:OpenPartialHomeomorph SM.Base SM.Base)
    (he:ContDiffOn ℝ ∞ e e.source) (hi:ContDiffOn ℝ ∞ e.symm e.target)
    (K:Compacts SM.Base) (hK:(K:Set SM.Base) ⊆ e.source)
lemma zPz (f:zah (F:=zbg) K):
    ∀ y∈ e.target,y ∉ (zbv e K hK:Set SM.Base)→
      zfu e.symm f y=0:=by
  intro y hy hn
  simp only [zfu,zCR e K hK f y hy hn,map_zero]
public def zkf (f:zah (F:=zbg) K):
    zah (F:=zbg) (zbv e K hK):=
  ContDiffMapSupportedIn.of_support_subset
    (zmD e.open_target (zbv e K hK).isCompact.isClosed
      (zgG e K hK)
      (zDe e.open_target f.contDiff.contDiffOn hi (fun _ _=>Set.mem_univ _))
      (zPz e K hK f))
    (subset_closure.trans (zlF (zbv e K hK).isCompact.isClosed
      (zPz e K hK f)))
@[simp] lemma zvi (f:zah (F:=zbg) K) (y:SM.Base):
    zkf e hi K hK f y=e.target.indicator (zfu e.symm f) y:=rfl
public def Zhn:
    zah (F:=zbg) K→ₗ[ℝ] zah (F:=zbg) (zbv e K hK) where
  toFun:=zkf e hi K hK
  map_add' f g:=by
    apply DFunLike.ext
    intro y
    by_cases hy:y∈ e.target <;>
      simp [zvi,hy,zfu,map_add]
  map_smul' c f:=by
    apply DFunLike.ext
    intro y
    by_cases hy:y∈ e.target <;>
      simp [zvi,hy,zfu]
lemma zPy (f:zah (F:=zbg) (zbv e K hK)):
    ∀ x∈ e.source,x ∉ (K:Set SM.Base)→ zfu e f x=0:=by
  intro x hx hn
  simp only [zfu,zvP e K hK f x hx hn,map_zero]
public def zxW (f:zah (F:=zbg) (zbv e K hK)):
    zah (F:=zbg) K:=
  ContDiffMapSupportedIn.of_support_subset
    (zmD e.open_source K.isCompact.isClosed hK
      (zDe e.open_source f.contDiff.contDiffOn he (fun _ _=>Set.mem_univ _))
      (zPy e K hK f))
    (subset_closure.trans (zlF K.isCompact.isClosed
      (zPy e K hK f)))
@[simp] lemma zPx (f:zah (F:=zbg) (zbv e K hK))
    (x:SM.Base):
    zxW e he K hK f x=e.source.indicator (zfu e f) x:=rfl
lemma ZT3 (f:zah (F:=zbg) K):
    zxW e he K hK (zkf e hi K hK f)=f:=by
  apply DFunLike.ext
  intro x
  by_cases hx:x∈ e.source
  · rw [zPx,Set.indicator_of_mem hx]
    change zjn e x (zkf e hi K hK f (e x))=f x
    rw [zvi,Set.indicator_of_mem (e.map_source hx)]
    change zjn e x (zjn e.symm (e x) (f (e.symm (e x))))=f x
    rw [e.left_inv hx]
    apply zC5
    · exact (he.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)
    · exact (hi.contDiffAt (e.open_target.mem_nhds (e.map_source hx))).differentiableAt (by simp)
    · filter_upwards [e.open_source.mem_nhds hx] with z hz using e.left_inv hz
  · rw [zPx,Set.indicator_of_notMem hx]
    exact (f.zero_on_compl (fun hk=>hx (hK hk))).symm
lemma ZT4 (f:zah (F:=zbg) (zbv e K hK)):
    zkf e hi K hK (zxW e he K hK f)=f:=by
  apply DFunLike.ext
  intro y
  by_cases hy:y∈ e.target
  · rw [zvi,Set.indicator_of_mem hy]
    change zjn e.symm y (zxW e he K hK f (e.symm y))=f y
    rw [zPx,Set.indicator_of_mem (e.map_target hy)]
    change zjn e.symm y (zjn e (e.symm y) (f (e (e.symm y))))=f y
    rw [e.right_inv hy]
    apply zC5
    · exact (hi.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
    · exact (he.contDiffAt (e.open_source.mem_nhds (e.map_target hy))).differentiableAt (by simp)
    · filter_upwards [e.open_target.mem_nhds hy] with z hz using e.right_inv hz
  · rw [zvi,Set.indicator_of_notMem hy]
    exact (f.zero_on_compl (fun hk=>hy (zgG e K hK hk))).symm
public def ZT2:
    zah (F:=zbg) K ≃ₗ[ℝ] zah (F:=zbg) (zbv e K hK) where
  toFun:=zkf e hi K hK
  invFun:=zxW e he K hK
  left_inv:=ZT3 e he hi K hK
  right_inv:=ZT4 e he hi K hK
  map_add':=(Zhn e hi K hK).map_add
  map_smul':=(Zhn e hi K hK).map_smul
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
open WE zae
variable (e:OpenPartialHomeomorph SM.Base SM.Base)
    (K:Compacts SM.Base) (hK:(K:Set SM.Base) ⊆ e.source)
public def zd6 (m:ℕ) (J D:ℝ):ℝ:=
  4 * (2 ^ m * (2 ^ m * ((m.factorial:ℝ) * J ^ m) * D) * D)
public def zCS (he:ContDiffOn ℝ ∞ e e.source)
    (hi:ContDiffOn ℝ ∞ e.symm e.target)
    (R:zah (F:=Fin 4→ ℂ) K→ₗ[ℝ] zah (F:=zbg) K):
    zah (F:=Fin 4→ ℂ) (zbv e K hK)→ₗ[ℝ]
      zah (F:=zbg) (zbv e K hK):=
  (ZT2 e he hi K hK).toLinearMap.comp
    (R.comp (zRY e he hi K hK).symm.toLinearMap)
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
open zae WE
variable (e:OpenPartialHomeomorph SM.Base SM.Base)
    (he:ContDiffOn ℝ ∞ e e.source) (K:Compacts SM.Base)
    (hK:(K:Set SM.Base) ⊆ e.source)
lemma zOd (f:zah (F:=Tensor) (zbv e K hK)):
    ∀ x∈ e.source,x ∉ (K:Set SM.Base)→ zcS e x (f (e x))=0:=by
  intro x hx hn
  rw [zvP e K hK f x hx hn,map_zero]
public def zqJ (f:zah (F:=Tensor) (zbv e K hK)):
    zah (F:=Tensor) K:=
  ContDiffMapSupportedIn.of_support_subset
    (zmD e.open_source K.isCompact.isClosed hK
      (ZqX e.open_source (f.contDiff.comp_contDiffOn he) he)
      (zOd e K hK f))
    (subset_closure.trans (zlF K.isCompact.isClosed
      (zOd e K hK f)))
@[simp] lemma zBk
    (f:zah (F:=Tensor) (zbv e K hK)) (x:SM.Base):
    zqJ e he K hK f x=
      e.source.indicator (fun x=>zcS e x (f (e x))) x:=rfl
end JP
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace SM
lemma ZHR {n:ℕ} (a:ℂ) {Z:Field n} {p:Base}
    (hZ:DifferentiableAt ℝ Z p) (v:Base):
    zaa v (fun q=>a • Z q) p=a • zaa v Z p:=by
  rw [ZbF (differentiableAt_const a) hZ]
  simp [zaa]
lemma ZN2 {n:ℕ} (a:ℂ) (G V:Field n) (f g:Scalar):
    zgx G (fun p=>a • V p) (fun p=>a * f p) (fun p=>a * g p)=
      fun p=>a * zgx G V f g p:=by
  funext p
  simp only [zgx,dotProduct_smul,smul_eq_mul]
  ring
lemma ZN5 {n:ℕ} (a:ℂ) (G V:Field n) (f g:Scalar):
    zf2 G (fun p=>a • V p) (fun p=>a * f p) (fun p=>a * g p)=
      fun p=>a * zf2 G V f g p:=by
  funext p
  simp only [zf2,dotProduct_smul,smul_eq_mul]
  ring
lemma Zqo (a:ℂ) (f:Tensor) (i:Fin 3):
    component (fun p=>a • f p) i=fun p=>a * component f i p:=rfl
lemma Zj8 {n:ℕ} (a:ℂ) {G V:Field n} {f:Tensor} {p:Base}
    (hG:ContDiffAt ℝ ∞ G p) (hV:ContDiffAt ℝ ∞ V p) (hf:ContDiffAt ℝ ∞ f p)
    (hD:gramDet (zaa dx G p) (zaa dy G p)≠ 0)
    (hb:zbQ G p ⬝ᵥ zbQ G p≠ 0):
    zkr G (fun q=>a • V q) (fun q=>a • f q) p=
      a • zkr G V f p:=by
  have hy:=zoJ hG hV (contDiffAt_pi.mp hf 1) (contDiffAt_pi.mp hf 2) hD hb
  change ContDiffAt ℝ ∞ (zf2 G V (component f 1) (component f 2)) p at hy
  simp only [zkr,Zqo]
  rw [ZN2,ZN5,zsB (a:=a) (hy.differentiableAt (by simp)) dy,
    ztD]
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring
lemma zYC {n:ℕ} (τ:ℝ) (a:ℂ) {G V:Field n} {f:Tensor} {p:Base}
    (hG:ContDiffAt ℝ ∞ G p) (hV:ContDiffAt ℝ ∞ V p) (hf:ContDiffAt ℝ ∞ f p)
    (hD:gramDet (zaa dx G p) (zaa dy G p)≠ 0)
    (hb:zbQ G p ⬝ᵥ zbQ G p≠ 0):
    zeu τ G (fun q=>a • V q) (fun q=>a • f q) p=
      a • zeu τ G V f p:=by
  rw [zud τ hG (hV.const_smul a) (hf.const_smul a) hD hb,
    zud τ hG hV hf hD hb,
    Zj8 a hG hV hf hD hb]
  ext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring
lemma Zqv {n:ℕ} (τ:ℝ) (a:ℂ) (G:Field n) {Z:Field n}
    {p:Base} (hZ:DifferentiableAt ℝ Z p) (v w:Base):
    zgm τ G (fun q=>a • Z q) v w p=a * zgm τ G Z v w p:=by
  simp only [zgm,zlo,ZHR a hZ,
    covector,dotProduct_smul,smul_eq_mul]
  ring
lemma zTw {n:ℕ} (τ:ℝ) (a:ℂ) (G:Field n) {Z:Field n}
    {p:Base} (hZ:DifferentiableAt ℝ Z p):
    zfj τ G (fun q=>a • Z q) p=a • zfj τ G Z p:=by
  ext i
  fin_cases i <;> simp [zfj,zlD,Zqv τ a G hZ]
lemma zMr {n:ℕ} (τ:ℝ) (a:ℂ) {G V:Field n} {U:Set Base}
    (hG:ContDiff ℝ ∞ G) (h:zbD G U) (hV:ContDiffOn ℝ ∞ V U)
    {f:Tensor} (hf:ContDiffOn ℝ ∞ f U) (q:ℕ):
    EqOn (zbR τ G (fun p=>a • V p) (fun p=>a • f p) q)
      (fun p=>a • zbR τ G V f q p) U:=by
  have atU {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {b:Base→ E} (hb:ContDiffOn ℝ ∞ b U) {p:Base} (hp:p∈ U):
      ContDiffAt ℝ ∞ b p:=(hb p hp).contDiffAt (h.isOpen.mem_nhds hp)
  induction q with
  | zero=>
    intro p hp
    exact zYC τ a hG.contDiffAt (atU hV hp) (atU hf hp)
      (h.determinant p hp) (h.good p hp)
  | succ q ih=>
    have hZ:=zgZ τ h hV hf q
    have he:EqOn
        (residual τ G (fun p=>a • f p)
          (zbR τ G (fun p=>a • V p) (fun p=>a • f p) q))
        (fun p=>a • residual τ G f (zbR τ G V f q) p) U:=by
      intro p hp
      have hei:=Filter.Eventually.mono (h.isOpen.mem_nhds hp) (fun z hz=>ih hz)
      unfold residual
      rw [zC8 τ G hei,
        zTw τ a G ((atU hZ hp).differentiableAt (by simp))]
      exact (smul_sub a _ _).symm
    intro p hp
    have hee:=Filter.Eventually.mono (h.isOpen.mem_nhds hp) (fun z hz=>he hz)
    change zbR τ G _ _ q p - zeu τ G (fun _=>0) _ p=_
    rw [ih hp,zEA τ G (Filter.EventuallyEq.refl _ _) hee]
    have hh:=zYC τ a hG.contDiffAt (contDiffAt_const (c:=(0:Ambient n)))
      (ztE τ hG.contDiffAt (atU hZ hp) (atU hf hp))
      (h.determinant p hp) (h.good p hp)
    simp only [smul_zero] at hh
    rw [hh]
    simp only [zbR,zlH,smul_sub]
end SM
end SR
end
section
open TopologicalSpace Set
open scoped ContDiff
namespace SR
namespace SM
open JP WE
variable {n:ℕ} {G:Field n} {U:Set Base}
lemma ZVt (τ:ℝ) (G Z:Field n):
    tsupport (zfj τ G Z) ⊆ tsupport Z:=by
  apply closure_minimal _ (isClosed_tsupport Z)
  intro p hp
  by_contra hn
  have hz:Z=ᶠ[nhds p] 0:=notMem_tsupport_iff_eventuallyEq.mp hn
  exact hp (by rw [zC8 τ G hz]; exact congrFun (zTx τ G) p)
public def zgl (τ:ℝ) (hG:ContDiff ℝ ∞ G) (K:Compacts Base):
    zah (F:=Ambient n) K→ₗ[ℂ] zah (F:=Fin 3→ ℂ) K where
  toFun Z:=ContDiffMapSupportedIn.of_support_subset
    (contDiff_iff_contDiffAt.mpr (fun _=>zTH τ hG.contDiffAt Z.contDiff.contDiffAt))
    (subset_closure.trans ((ZVt τ G Z).trans Z.tsupport_subset))
  map_add' Z W:=by
    apply DFunLike.ext
    intro p
    change zfj τ G (fun q=>Z q + W q) p=
      zfj τ G Z p + zfj τ G W p
    have hh:=zJo τ G ((Z.contDiff.add W.contDiff).differentiable (by simp) p)
      (W.contDiff.differentiable (by simp) p)
    have he:(fun q=>(Z q + W q) - W q)=(Z:Field n):=by
      funext q
      exact add_sub_cancel_right _ _
    rw [he] at hh
    exact sub_eq_iff_eq_add.mp hh.symm
  map_smul' c Z:=by
    apply DFunLike.ext
    intro p
    exact zTw τ c G (Z.contDiff.differentiable (by simp) p)
public def zkF (τ:ℝ) (h:zbD G U) (K:Compacts Base)
    (hKU:(K:Set Base) ⊆ U) (q:ℕ) (f:zah (F:=Fin 3→ ℂ) K):
    zah (F:=Ambient n) K:=
  ContDiffMapSupportedIn.of_support_subset
    (zoM h.isOpen
      ((zEj τ G f q).trans (f.tsupport_subset.trans hKU))
      (zgZ τ h contDiffOn_const f.contDiff.contDiffOn q))
    (subset_closure.trans ((zEj τ G f q).trans f.tsupport_subset))
lemma Zzi (τ:ℝ) (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) (q:ℕ)
    (f g:zah (F:=Fin 3→ ℂ) K):
    zkF τ h K hKU q (f - g)=
      zkF τ h K hKU q f - zkF τ h K hKU q g:=by
  apply DFunLike.ext
  intro p
  by_cases hp:p∈ U
  · have hh:=zMs τ hG h (V:=fun _=>0) (W:=fun _=>0)
      contDiffOn_const contDiffOn_const f.contDiff.contDiffOn g.contDiff.contDiffOn q hp
    change zbR τ G (fun _=>0) (fun p=>f p - g p) q p=
      zbR τ G (fun _=>0) f q p - zbR τ G (fun _=>0) g q p
    simpa only [sub_self] using hh
  · have hk:p ∉ (K:Set Base):=fun hmem=>hp (hKU hmem)
    change zkF τ h K hKU q (f - g) p=
      zkF τ h K hKU q f p - zkF τ h K hKU q g p
    rw [(zkF τ h K hKU q (f - g)).zero_on_compl hk,
      (zkF τ h K hKU q f).zero_on_compl hk,
      (zkF τ h K hKU q g).zero_on_compl hk]
    exact (sub_self _).symm
public def zhw (τ:ℝ) (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) (q:ℕ):
    zah (F:=Fin 3→ ℂ) K→ₗ[ℂ] zah (F:=Ambient n) K where
  toFun:=zkF τ h K hKU q
  map_add' f g:=by
    have hh:=Zzi τ hG h K hKU q (f + g) g
    rw [add_sub_cancel_right] at hh
    exact sub_eq_iff_eq_add.mp hh.symm
  map_smul' c f:=by
    apply DFunLike.ext
    intro p
    by_cases hp:p∈ U
    · have hh:=zMr τ c hG h (V:=fun _=>0)
        contDiffOn_const f.contDiff.contDiffOn q hp
      change zbR τ G (fun _=>0) (fun p=>c • f p) q p=
        c • zbR τ G (fun _=>0) f q p
      simpa only [smul_zero] using hh
    · have hk:p ∉ (K:Set Base):=fun hmem=>hp (hKU hmem)
      change zkF τ h K hKU q (c • f) p=c • zkF τ h K hKU q f p
      rw [(zkF τ h K hKU q (c • f)).zero_on_compl hk,
        (zkF τ h K hKU q f).zero_on_compl hk]
      simp only [Pi.zero_apply,smul_zero]
end SM
end SR
end
section
namespace SR
namespace zch
variable {E F:Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
public def improve (A:E→ₗ[ℝ] F) (S:F→ₗ[ℝ] E) (b:F) (z:E):ℕ→ E
  | 0=>z
  | j + 1=>improve A S b z j - S (A (improve A S b z j) - b)
public def zdi (L:ℕ) (K C:ℕ→ ℝ):ℕ→ ℕ→ ℝ
  | 0,m=>C m
  | j + 1,m=>K m * zdi L K C j (m + L)
end zch
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR
namespace JP
open WE
variable {A F E ι:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [AddCommGroup E] [Module ℝ E]
  [Fintype ι]
public def zHw (K:Compacts A) (L:ι→ E→ₗ[ℝ] zah (F:=F) K):
    E→ₗ[ℝ] zah (F:=ι→ F) K where
  toFun z:=⟨fun p i=>L i z p,
    contDiff_pi.mpr (fun i=>(L i z).contDiff),fun p hp=>by
      funext i
      exact (L i z).zero_on_compl hp⟩
  map_add' z w:=by
    apply DFunLike.ext
    intro p
    funext i
    exact congrArg (fun f:zah (F:=F) K=>f p) ((L i).map_add z w)
  map_smul' c z:=by
    apply DFunLike.ext
    intro p
    funext i
    exact congrArg (fun f:zah (F:=F) K=>f p) ((L i).map_smul c z)
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace SM
open JP WE
variable {n:ℕ} {G:Field n} {U:Set Base}
public def zxd (τ:ℝ) (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    (R:zah (F:=Ambient n) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (f:zah (F:=Fin 3→ ℂ) K) (q:ℕ):zah (F:=Ambient n) K:=
  zch.improve ((zgl τ hG K).restrictScalars ℝ + R)
    ((zhw τ hG h K hKU 0).restrictScalars ℝ) f
    (zhw τ hG h K hKU 0 f) q
end SM
end SR
end
section
open TopologicalSpace
open scoped NNReal
namespace SR
namespace JP
variable {A B F G:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
public def zx7 (e:A ≃ₗᵢ[ℝ] B) (K:Compacts A)
    (L:zah (F:=F) K→ₗ[ℝ] zah (F:=G) K):
    zah (F:=F) (K.map e e.continuous)→ₗ[ℝ]
      zah (F:=G) (K.map e e.continuous):=
  (zke e K).toLinearMap.comp
    (L.comp (zke e K).symm.toLinearMap)
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
namespace Expression
public def order:Expression→ ℕ
  | .coeff _=>2
  | .atom w _ e=>max w.length e.order
  | .add e f=>max e.order f.order
public def loss:Expression→ ℕ
  | .coeff _=>0
  | .atom w _ e=>(w.length - 2) + e.loss
  | .add e f=>max e.loss f.loss
@[simp] lemma zsx (e:Expression) (f):(e.mapCoeff f).order=e.order:=by
  induction e with
  | coeff c=>rfl
  | atom w a e ih=>simp only [mapCoeff,order,ih]
  | add e g ihe ihg=>simp only [mapCoeff,order,ihe,ihg]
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
public def variation:Expression→ (Base→ Space)→ (Base→ Space)→ Base × ℝ→ ℝ
  | .coeff c,G,H,z=>
      fderiv ℝ c (lowJet G z.1,z.2) (zeE H z.1,0)
  | .atom w a e,G,H,z=>
      jet H w a z.1 * e.eval G z + jet G w a z.1 * e.variation G H z
  | .add e f,G,H,z=>e.variation G H z + f.variation G H z
lemma zra {O:Set LowJet} (hO:IsOpen O) {U:Set Base}
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    (hQ:Set.MapsTo (lowJet G) U O) {e:Expression} (he:e.zam O):
    ContDiffOn ℝ ∞ (e.variation G H) (U ×ˢ Set.univ):=by
  induction e with
  | coeff c=>
    have hc:ContDiffOn ℝ ∞ (fderiv ℝ c) (O ×ˢ Set.univ):=
      he.fderiv_of_isOpen (hO.prod isOpen_univ) (m:= ∞) (by simp)
    exact (hc.comp (((zep hG).comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun z hz=>⟨hQ hz.1,hz.2⟩)).clm_apply
        (((ztb hH).comp contDiff_fst).prodMk contDiff_const).contDiffOn
  | atom w a e ih=>
    exact (((zim hH w a).comp contDiff_fst).contDiffOn.mul (zmJ (e:=e) hG hQ he)).add
      (((zim hG w a).comp contDiff_fst).contDiffOn.mul (ih he))
  | add e f ihe ihf=>exact (ihe he.1).add (ihf he.2)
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
public def zdS:Expression→ zbi
  | .coeff c=> .coeff c
  | .atom w a e=> .atom 0 w a (zdS e)
  | .add e f=> .add (zdS e) (zdS f)
public def sumList {ι:Type*}:List ι→ (ι→ zbi)→ zbi
  | [],_=> .coeff (fun _=>0)
  | i::l,f=> .add (f i) (sumList l f)
public def zlf (c:LowJet × ℝ→ ℝ) (i:Fin 7 × Fin 4):LowJet × ℝ→ ℝ:=
  fun z=>fderiv ℝ c z (zn9 (.inr i),0)
public def differentiate (j:Fin 3):zbi→ zbi
  | .coeff c=>sumList Finset.univ.toList (fun i:Fin 7 × Fin 4=>
      .atom j.succ (lowWord i.1) i.2 (.coeff (zlf c i)))
  | .atom i w a e=>if i=0 then
      .add (.atom j.succ w a e) (.atom i w a (differentiate j e))
    else .atom i w a (differentiate j e)
  | .add e f=> .add (differentiate j e) (differentiate j f)
end zbi
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
namespace zbi
lemma zGI {O:Set LowJet} {e:Expression} (he:e.zam O):
    (zdS e).zam O:=by
  induction e with
  | coeff=>exact he
  | atom _ _ _ ih=>exact ih he
  | add _ _ ihe ihf=>exact ⟨ihe he.1,ihf he.2⟩
end zbi
end JP
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace zbi
lemma zxP {ι:Type*} {O:Set LowJet} (l:List ι) (f:ι→ zbi)
    (h: ∀ i∈ l,(f i).zam O):(sumList l f).zam O:=by
  induction l with
  | nil=>exact contDiffOn_const
  | cons i l ih=>exact ⟨h i (List.mem_cons_self ..),
      ih (fun j hj=>h j (List.mem_cons_of_mem _ hj))⟩
lemma zKr {O:Set LowJet} (hO:IsOpen O) (j:Fin 3)
    {e:zbi} (he:e.zam O):(e.differentiate j).zam O:=by
  induction e with
  | coeff c=>
    apply zxP
    intro i _
    exact (he.fderiv_of_isOpen (hO.prod isOpen_univ) (m:= ∞) (by simp)).clm_apply contDiffOn_const
  | atom i w a e ih=>
    by_cases hi:i=0
    · simpa only [differentiate,hi,↓reduceIte,zam] using And.intro he (ih he)
    · simpa only [differentiate,hi,↓reduceIte,zam] using ih he
  | add e f ihe ihf=>exact ⟨ihe he.1,ihf he.2⟩
end zbi
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
namespace zbi
public inductive zc9 (j:Fin 3):zbi→ ℕ→ Prop
  | coeff (c):zc9 j (.coeff c) 0
  | zero (n):zc9 j (.coeff (fun _=>0)) n
  | other {e n} (i w a) (hi:i≠ j.succ) (h:zc9 j e n):
      zc9 j (.atom i w a e) n
  | same {e n} (w a) (h:zc9 j e n):zc9 j (.atom j.succ w a e) (n + 1)
  | add {e f n} (he:zc9 j e n) (hf:zc9 j f n):zc9 j (.add e f) n
lemma zVA {ι:Type*} (j:Fin 3) (n:ℕ) (l:List ι) (f:ι→ zbi)
    (h: ∀ i∈ l,zc9 j (f i) n):zc9 j (sumList l f) n:=by
  induction l with
  | nil=>exact zc9.zero n
  | cons i l ih=>
    exact zc9.add (h i (List.mem_cons_self ..))
      (ih (fun a ha=>h a (List.mem_cons_of_mem _ ha)))
lemma Zud (j:Fin 3) (e:Expression):zc9 j (zdS e) 0:=by
  induction e with
  | coeff c=>exact zc9.coeff c
  | atom w a e ih=>exact zc9.other 0 w a (Ne.symm (Fin.succ_ne_zero j)) ih
  | add e f ihe ihf=>exact zc9.add ihe ihf
lemma ZnS (i:Fin 7 × Fin 4):
    zlf (fun _=>0) i=fun _=>0:=by
  funext z
  simp [zlf]
lemma zc9.differentiate {j:Fin 3} {e:zbi} {n:ℕ}
    (h:zc9 j e n) (k:Fin 3):
    zc9 j (e.differentiate k) (n + if k=j then 1 else 0):=by
  induction h with
  | coeff c=>
    apply zVA
    intro i _
    by_cases hk:k=j
    · subst k
      simpa only [↓reduceIte,Nat.zero_add] using
        zc9.same (j:=j) (lowWord i.1) i.2 (zc9.coeff (zlf c i))
    · simpa only [hk,↓reduceIte,Nat.zero_add] using
        zc9.other k.succ (lowWord i.1) i.2 (by simpa using hk)
          (zc9.coeff (zlf c i))
  | zero n=>
    apply zVA
    intro i _
    rw [ZnS]
    by_cases hk:k=j
    · subst k
      simpa only [↓reduceIte] using
        zc9.same (j:=j) (lowWord i.1) i.2 (zc9.zero n)
    · simpa only [hk,↓reduceIte,Nat.add_zero] using
        zc9.other k.succ (lowWord i.1) i.2 (by simpa using hk) (zc9.zero n)
  | @other e n i w a hi h ih=>
    by_cases hi0:i=0
    · subst i
      simp only [zbi.differentiate,↓reduceIte]
      apply zc9.add
      · by_cases hk:k=j
        · subst k
          simpa only [↓reduceIte] using zc9.same w a h
        · simpa only [hk,↓reduceIte,Nat.add_zero] using
            zc9.other k.succ w a (by simpa using hk) h
      · exact zc9.other 0 w a hi ih
    · simpa only [zbi.differentiate,hi0,↓reduceIte] using zc9.other i w a hi ih
  | @same e n w a h ih=>
    simpa only [zbi.differentiate,Fin.succ_ne_zero,↓reduceIte,Nat.add_right_comm n 1]
      using zc9.same w a ih
  | add he hf ihe ihf=>exact zc9.add ihe ihf
end zbi
end JP
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
open WE zbi
namespace Expression
public def variations (e:Expression):Fin 3→ zbi:=
  ![(zdS e).differentiate 0,
    ((zdS e).differentiate 0).differentiate 1,
    (((zdS e).differentiate 0).differentiate 1).differentiate 2]
lemma zmr {O:Set LowJet} (hO:IsOpen O)
    {e:Expression} (he:e.zam O) (i:Fin 3):
    (e.variations i).zam O:=by
  have h₀:=zGI he
  have h₁:=zKr hO 0 h₀
  have h₂:=zKr hO 1 h₁
  have h₃:=zKr hO 2 h₂
  fin_cases i
  · exact h₁
  · exact h₂
  · exact h₃
end Expression
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
open zbi
namespace Expression
lemma ztc (e:Expression) (i j:Fin 3):
    zc9 j (e.variations i) (if j≤ i then 1 else 0):=by
  have h₀:=Zud j e
  have h₁:=h₀.differentiate 0
  have h₂:=h₁.differentiate 1
  have h₃:=h₂.differentiate 2
  fin_cases i <;> fin_cases j <;> simp_all [variations]
end Expression
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
namespace zbi
public abbrev JetData:=Fin 4→ List (Fin 2)→ Fin 4→ Base→ ℂ
public def zcq:zbi→ (Base→ Space)→ JetData→ Base × ℝ→ ℂ
  | .coeff c,G,_,z=>(c (lowJet G z.1,z.2):ℂ)
  | .atom i w a e,G,J,z=>J i w a z.1 * e.zcq G J z
  | .add e f,G,J,z=>e.zcq G J z + f.zcq G J z
public def znh (J:JetData) (j:Fin 3) (c:Base→ ℂ):JetData:=
  fun i w a p=>if i=j.succ then c p * J i w a p else J i w a p
lemma zc9.zzx {j:Fin 3} {e:zbi} {n:ℕ}
    (he:zc9 j e n) (G:Base→ Space) (J:JetData) (c:Base→ ℂ) (z:Base × ℝ):
    e.zcq G (znh J j c) z=c z.1 ^ n * e.zcq G J z:=by
  induction he with
  | coeff d=>simp only [zcq,pow_zero,one_mul]
  | zero n=>simp only [zcq,Complex.ofReal_zero,mul_zero]
  | other i w a hi h ih=>
    simp only [zcq,znh,hi,↓reduceIte,ih]
    ring
  | same w a h ih=>
    simp only [zcq,znh,↓reduceIte,ih,pow_succ]
    ring
  | add he hf ihe ihf=>simp only [zcq,ihe,ihf,mul_add]
public def zsS (J:JetData) (c:Fin 3→ Base→ ℂ):JetData:=
  znh (znh (znh J 0 (c 0)) 1 (c 1)) 2 (c 2)
lemma zWe {e:zbi} {n:Fin 3→ ℕ}
    (he: ∀ j,zc9 j e (n j)) (G:Base→ Space) (J:JetData)
    (c:Fin 3→ Base→ ℂ) (z:Base × ℝ):
    e.zcq G (zsS J c) z=
      ((c 0 z.1) ^ n 0 * (c 1 z.1) ^ n 1 * (c 2 z.1) ^ n 2) * e.zcq G J z:=by
  simp only [zsS,(he 2).zzx,(he 1).zzx,
    (he 0).zzx]
  ring
lemma Zvo {O:Set LowJet} {U:Set Base} {G:Base→ Space}
    (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) U O)
    {J:JetData} (hJ: ∀ i w a,ContDiffOn ℝ ∞ (J i w a) U)
    {e:zbi} (he:e.zam O):
    ContDiffOn ℝ ∞ (e.zcq G J) (U ×ˢ Set.univ):=by
  induction e with
  | coeff c=>
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn
      (he.comp (((zep hG).comp contDiff_fst).prodMk contDiff_snd).contDiffOn
        (fun z hz=>⟨hQ hz.1,hz.2⟩))
  | atom i w a e ih=>
    exact ((hJ i w a).comp contDiffOn_fst (fun _ hz=>hz.1)).mul (ih he)
  | add e f ihe ihf=>exact (ihe he.1).add (ihf he.2)
lemma zzw {O:Set LowJet} {U:Set Base} {G:Base→ Space}
    (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) U O)
    {J:JetData} (hJ: ∀ i w a,ContDiffOn ℝ ∞ (J i w a) U)
    {e:zbi} (he:e.zam O) (t:ℝ):
    ContDiffOn ℝ ∞ (fun p=>e.zcq G J (p,t)) U:=
  (Zvo hG hQ hJ he).comp (contDiffOn_id.prodMk contDiffOn_const)
    (fun _ hp=>⟨hp,Set.mem_univ t⟩)
end zbi
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
namespace zeU
open WE
public def zrj (τ:ℝ) (φ:Base→ ℝ) (v:Base) (Z:Base→ ℂ):Base→ ℂ:=
  fun p=>fderiv ℝ Z p v + (Complex.I / (τ:ℂ) * (fderiv ℝ φ p v:ℂ)) * Z p
public def zny (τ:ℝ) (φ:Base→ ℝ):List Base→ (Base→ ℂ)→ Base→ ℂ
  | [],Z=>Z
  | v::w,Z=>zrj τ φ v (zny τ φ w Z)
lemma Zkc {φ:Base→ ℝ} {Z:Base→ ℂ}
    (hφ:ContDiff ℝ ∞ φ) (hZ:ContDiff ℝ ∞ Z) (τ:ℝ) (v:Base):
    ContDiff ℝ ∞ (zrj τ φ v Z):=by
  have hdZ:=(hZ.fderiv_right (m:= ∞) (by simp)).clm_apply (contDiff_const (c:=v))
  have hdφ:=(hφ.fderiv_right (m:= ∞) (by simp)).clm_apply (contDiff_const (c:=v))
  exact hdZ.add ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hdφ)).mul hZ)
lemma zCs {φ:Base→ ℝ} {Z:Base→ ℂ}
    (hφ:ContDiff ℝ ∞ φ) (hZ:ContDiff ℝ ∞ Z) (τ:ℝ) (w:List Base):
    ContDiff ℝ ∞ (zny τ φ w Z):=by
  induction w with
  | nil=>exact hZ
  | cons v w ih=>exact Zkc hφ ih τ v
lemma Zut {φ:Base→ ℝ} {Z:Base→ ℂ} {p:Base}
    (hφ:DifferentiableAt ℝ φ p) (hZ:DifferentiableAt ℝ Z p) (τ:ℝ) (v:Base):
    fderiv ℝ (fun q=>phase τ φ q * Z q) p v=
      phase τ φ p * zrj τ φ v Z p:=by
  have hp:=((Complex.ofRealCLM.hasFDerivAt.comp p hφ.hasFDerivAt).const_mul
    (Complex.I / (τ:ℂ))).cexp
  have h:=hp.mul hZ.hasFDerivAt
  have hfun:((fun x=>Complex.exp (Complex.I / (τ:ℂ) *
      (Complex.ofRealCLM ∘ φ) x)) * Z)=(fun q=>phase τ φ q * Z q):=rfl
  rw [← hfun,h.fderiv]
  simp only [zrj,phase,add_apply,smul_apply,
    ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,smul_eq_mul,
    Function.comp_def]
  ring
lemma ZCi {φ:Base→ ℝ} {Z:Base→ ℂ}
    (hφ:ContDiff ℝ ∞ φ) (hZ:ContDiff ℝ ∞ Z) (τ:ℝ) (w:List Base):
    zcw w (fun p=>phase τ φ p * Z p)=
      fun p=>phase τ φ p * zny τ φ w Z p:=by
  induction w with
  | nil=>rfl
  | cons v w ih=>
    rw [zcw,ih]
    funext p
    exact Zut (hφ.differentiable (by simp) p)
      ((zCs hφ hZ τ w).differentiable (by simp) p) τ v
end zeU
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
open WE zbi
namespace zbi
lemma Zff (J:JetData) (c:Fin 3→ Base→ ℂ) (w:List (Fin 2)) (a:Fin 4) (p:Base):
    zsS J c 0 w a p=J 0 w a p:=by
  simp [zsS,znh]
lemma Zfg (J:JetData) (c:Fin 3→ Base→ ℂ) (j:Fin 3)
    (w:List (Fin 2)) (a:Fin 4) (p:Base):
    zsS J c j.succ w a p=c j p * J j.succ w a p:=by
  fin_cases j <;> simp [zsS,znh]
end zbi
namespace zeU
public abbrev zhq:=Fin 3→ Base→ Fin 4→ ℂ
public def zks (G:Base→ Space) (φ:Fin 3→ Base→ ℝ)
    (H:zhq) (τ:ℝ):JetData:=
  Fin.cases (fun w a p=>(jet G w a p:ℂ))
    (fun j w a=>zny τ (φ j) (w.map cvV) (fun p=>H j p a))
public def zAy (G:Base→ Space) (φ:Fin 3→ Base→ ℝ)
    (H:zhq) (τ:ℝ):JetData:=
  Fin.cases (fun w a p=>(jet G w a p:ℂ))
    (fun j w a=>zcw (w.map cvV)
      (fun p=>phase τ (φ j) p * H j p a))
lemma ZHz (G:Base→ Space) {φ:Fin 3→ Base→ ℝ}
    {H:zhq} (hφ: ∀ j,ContDiff ℝ ∞ (φ j))
    (hH: ∀ j,ContDiff ℝ ∞ (H j)) (τ:ℝ):
    zAy G φ H τ=zsS (zks G φ H τ) (fun j=>phase τ (φ j)):=by
  funext i w a p
  refine Fin.cases ?_ (fun j=> ?_) i
  · exact (Zff (zks G φ H τ) (fun j=>phase τ (φ j)) w a p).symm
  · rw [Zfg]
    exact congrFun (ZCi (hφ j) (contDiff_pi.mp (hH j) a)
      τ (w.map cvV)) p
lemma zH2 {G:Base→ Space} {φ:Fin 3→ Base→ ℝ}
    {H:zhq} (hG:ContDiff ℝ ∞ G) (hφ: ∀ j,ContDiff ℝ ∞ (φ j))
    (hH: ∀ j,ContDiff ℝ ∞ (H j)) (τ:ℝ):
    ∀ i w a,ContDiff ℝ ∞ (zks G φ H τ i w a):=by
  intro i w a
  refine Fin.cases ?_ (fun j=> ?_) i
  · exact Complex.ofRealCLM.contDiff.comp (zim hG w a)
  · exact zCs (hφ j) (contDiff_pi.mp (hH j) a) τ (w.map cvV)
lemma ZWT (e:Expression) (G:Base→ Space) {φ:Fin 3→ Base→ ℝ}
    {H:zhq} (hφ: ∀ j,ContDiff ℝ ∞ (φ j))
    (hH: ∀ j,ContDiff ℝ ∞ (H j)) (τ:ℝ) (z:Base × ℝ) (i:Fin 3):
    (e.variations i).zcq G (zAy G φ H τ) z=
      (phase τ (φ 0) z.1 * (if 1≤ i then phase τ (φ 1) z.1 else 1) *
        (if 2≤ i then phase τ (φ 2) z.1 else 1)) *
      (e.variations i).zcq G (zks G φ H τ) z:=by
  rw [ZHz G hφ hH τ]
  have h:=zWe (fun j=>e.ztc i j) G
    (zks G φ H τ) (fun j=>phase τ (φ j)) z
  fin_cases i <;> simpa using h
end zeU
end JP
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace zeU
open WE zbi
public def zqC (φ:Fin 3→ Base→ ℝ) (τ:ℝ) (i:Fin 3) (p:Base):ℂ:=
  phase τ (φ 0) p * (if 1≤ i then phase τ (φ 1) p else 1) *
    (if 2≤ i then phase τ (φ 2) p else 1)
lemma Zcc (φ:Fin 3→ Base→ ℝ) (τ:ℝ) (i:Fin 3) (p:Base):
    zqC φ τ i p≠ 0:=by
  have h (j:Fin 3):phase τ (φ j) p≠ 0:=Complex.exp_ne_zero _
  apply mul_ne_zero
  · exact mul_ne_zero (h 0) (by split_ifs; exact h 1; exact one_ne_zero)
  · split_ifs
    · exact h 2
    · exact one_ne_zero
public def zfH (e:Expression) (G:Base→ Space)
    (φ:Fin 3→ Base→ ℝ) (H:zhq) (τ:ℝ) (i:Fin 3) (z:Base × ℝ):ℂ:=
  (zqC φ τ i z.1)⁻¹ * (e.variations i).zcq G (zAy G φ H τ) z
lemma zyR (e:Expression) (G:Base→ Space) {φ:Fin 3→ Base→ ℝ}
    {H:zhq} (hφ: ∀ j,ContDiff ℝ ∞ (φ j))
    (hH: ∀ j,ContDiff ℝ ∞ (H j)) (τ:ℝ) (i:Fin 3) (z:Base × ℝ):
    zfH e G φ H τ i z=
      (e.variations i).zcq G (zks G φ H τ) z:=by
  rw [zfH,ZWT e G hφ hH τ z i]
  change (zqC φ τ i z.1)⁻¹ *
    (zqC φ τ i z.1 * (e.variations i).zcq G (zks G φ H τ) z)=_
  rw [← mul_assoc,inv_mul_cancel₀ (Zcc φ τ i z.1),one_mul]
end zeU
end JP
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace Perturbation
open WE zbi zeU
variable {n:ℕ}
public def order (P:Fin n→ Expression):ℕ:=Finset.univ.sup (fun l=>(P l).order)
public def loss (P:Fin n→ Expression):ℕ:=Finset.univ.sup (fun l=>(P l).loss + 6)
public def conjugated (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (φ:Fin 3→ Base→ ℝ) (H:zhq) (τ:ℝ) (i:Fin 3) (z:Base × ℝ):ℂ:=
  ∑ l,ε ^ (l.val + 1) • zfH (P l) G φ H τ i z
lemma zrB {U:Set Base} {O:Set LowJet} {e:Expression}
    (he:e.zam O) {G:Base→ Space} {φ:Fin 3→ Base→ ℝ} {H:zhq}
    (hG:ContDiff ℝ ∞ G) (hφ: ∀ j,ContDiff ℝ ∞ (φ j))
    (hH: ∀ j,ContDiff ℝ ∞ (H j)) (hO:IsOpen O)
    (hQ:Set.MapsTo (lowJet G) U O) (τ:ℝ) (i:Fin 3) (t:ℝ):
    ContDiffOn ℝ ∞ (fun p=>zfH e G φ H τ i (p,t)) U:=by
  have h:=zzw hG hQ
    (fun j w a=>(zH2 hG hφ hH τ j w a).contDiffOn)
    (e:=e.variations i) (e.zmr hO he i) t
  convert h using 1
  funext p
  exact zyR e G hφ hH τ i (p,t)
end Perturbation
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff
namespace SR
namespace JP
variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [SMulCommClass ℂ ℝ F]
public def ZaA (K:Compacts Base) (a:Base→ ℂ) (ha:ContDiff ℝ ∞ a):
    zah (F:=F) K→ₗ[ℝ] zah (F:=F) K where
  toFun H:=⟨fun p=>a p • H p,ha.smul H.contDiff,fun p hp=>by
    change a p • H p=0
    simp only [H.zero_on_compl hp,Pi.zero_apply,smul_zero]⟩
  map_add' H J:=by
    apply DFunLike.ext
    intro p
    exact smul_add (a p) (H p) (J p)
  map_smul' c H:=by
    apply DFunLike.ext
    intro p
    exact smul_comm (a p) c (H p)
namespace zeU
lemma zFA (τ:ℝ) (φ:Base→ ℝ) (p:Base):
    phase τ (fun q=> -φ q) p=(phase τ φ p)⁻¹:=by
  simp only [phase,Complex.ofReal_neg,mul_neg,Complex.exp_neg]
public def phaseLM (K:Compacts Base) {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (τ:ℝ):
    zah (F:=F) K→ₗ[ℝ] zah (F:=F) K:=
  ZaA K (phase τ φ) (zgP hφ τ)
public def zY2 (K:Compacts Base) {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (τ:ℝ):
    zah (F:=F) K→ₗ[ℝ] zah (F:=F) K:=
  phaseLM K hφ.neg τ
end zeU
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
lemma ZWP {H K:Base→ Space}
    (hH:ContDiff ℝ ∞ H) (hK:ContDiff ℝ ∞ K) (p:Base):
    zeE (fun q=>H q + K q) p=zeE H p + zeE K p:=by
  funext i
  cases i with
  | inl i=>simp [zeE]
  | inr i=>exact jet_add hH hK (lowWord i.1) i.2 p
lemma ZWR {H:Base→ Space} (hH:ContDiff ℝ ∞ H)
    (c:ℝ) (p:Base):
    zeE (fun q=>c • H q) p=c • zeE H p:=by
  funext i
  cases i with
  | inl i=>simp [zeE]
  | inr i=>exact zui hH c (lowWord i.1) i.2 p
namespace Expression
lemma zHC (e:Expression) (G:Base→ Space) {H K:Base→ Space}
    (hH:ContDiff ℝ ∞ H) (hK:ContDiff ℝ ∞ K) (z:Base × ℝ):
    e.variation G (fun q=>H q + K q) z=e.variation G H z + e.variation G K z:=by
  induction e with
  | coeff c=>
    simp only [variation,ZWP hH hK]
    have hp:(zeE H z.1 + zeE K z.1,(0:ℝ))=
        (zeE H z.1,0) + (zeE K z.1,0):=by simp
    rw [hp,map_add]
  | atom w a e ih=>
    simp only [variation,jet_add hH hK,ih]
    ring
  | add e f ihe ihf=>
    simp only [variation,ihe,ihf]
    ring
lemma variation_smul (e:Expression) (G:Base→ Space) {H:Base→ Space}
    (hH:ContDiff ℝ ∞ H) (c:ℝ) (z:Base × ℝ):
    e.variation G (fun q=>c • H q) z=c * e.variation G H z:=by
  induction e with
  | coeff d=>
    simp only [variation,ZWR hH]
    have hp:(c • zeE H z.1,(0:ℝ))=c • (zeE H z.1,(0:ℝ)):=by simp
    rw [hp,map_smul]
    rfl
  | atom w a e ih=>
    simp only [variation,zui hH,ih]
    ring
  | add e f ihe ihf=>
    simp only [variation,ihe,ihf]
    ring
end Expression
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
open WE
lemma ZhW {A E:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (w:List A) (f:A→ E):
    tsupport (zcw w f) ⊆ tsupport f:=by
  induction w with
  | nil=>exact Set.Subset.rfl
  | cons v w ih=>exact (tsupport_fderiv_apply_subset ℝ v).trans ih
lemma zP5 (H:Base→ Space) (w:List (Fin 2)) (a:Fin 4):
    tsupport (jet H w a) ⊆ tsupport H:=
  (ZhW (w.map cvV) (fun p=>H p a)).trans
    (tsupport_comp_subset (g:=fun v:Space=>v a) rfl H)
lemma ZWS {H:Base→ Space} {p:Base} (hp:p ∉ tsupport H):
    zeE H p=0:=by
  funext i
  cases i with
  | inl i=>rfl
  | inr i=>
    change jet H (lowWord i.1) i.2 p=0
    exact image_eq_zero_of_notMem_tsupport (fun h=>hp (zP5 H (lowWord i.1) i.2 h))
namespace Expression
lemma zB0 (e:Expression) (G:Base→ Space) {H:Base→ Space}
    {p:Base} (hp:p ∉ tsupport H) (t:ℝ):e.variation G H (p,t)=0:=by
  induction e with
  | coeff c=>
    simp only [variation,ZWS hp]
    change fderiv ℝ c (lowJet G p,t) (0:LowJet × ℝ)=0
    exact map_zero _
  | atom w a e ih=>
    have hj:jet H w a p=0:=
      image_eq_zero_of_notMem_tsupport (fun h=>hp (zP5 H w a h))
    simp only [variation,hj,ih,zero_mul,mul_zero,add_zero]
  | add e f ihe ihf=>simp only [variation,ihe,ihf,add_zero]
lemma ZhX (e:Expression) (G H:Base→ Space) (t:ℝ):
    tsupport (fun p=>e.variation G H (p,t)) ⊆ tsupport H:=by
  apply closure_minimal _ (isClosed_tsupport H)
  intro p hp
  by_contra h
  exact hp (e.zB0 G h t)
lemma Ziy {O:Set LowJet} (hO:IsOpen O) {U K:Set Base}
    (hU:IsOpen U) (hK:IsClosed K) (hKU:K ⊆ U) {e:Expression}
    (he:e.zam O) {G H:Base→ Space}
    (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    (hQ:Set.MapsTo (lowJet G) U O) (hHsupp:tsupport H ⊆ K) (t:ℝ):
    ContDiff ℝ ∞ (fun p=>e.variation G H (p,t)):=by
  have hlocal:=(zra hO hG hH hQ he).comp
    (contDiffOn_id.prodMk contDiffOn_const) (fun _ hp=>⟨hp,Set.mem_univ t⟩)
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp:p∈ U
  · exact (hlocal p hp).contDiffAt (hU.mem_nhds hp)
  · have hpk:p ∉ K:=fun hk=>hp (hKU hk)
    have heq:(fun q=>e.variation G H (q,t))=ᶠ[nhds p] (fun _=>0):=by
      filter_upwards [hK.isOpen_compl.mem_nhds hpk] with q hq
      exact e.zB0 G (fun hs=>hq (hHsupp hs)) t
    exact contDiffAt_const.congr_of_eventuallyEq heq
end Expression
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
namespace Expression
open WE
variable {O:Set LowJet} {U:Set Base} {G:Base→ Space} {e:Expression}
public def zHB (hO:IsOpen O) (hU:IsOpen U) (he:e.zam O)
    (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) U O)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) (t:ℝ):
    zah (F:=Space) K→ₗ[ℝ] zah (F:=ℝ) K where
  toFun H:=ContDiffMapSupportedIn.of_support_subset
    (e.Ziy hO hU K.isCompact.isClosed hKU he hG H.contDiff hQ H.tsupport_subset t)
    (subset_closure.trans ((e.ZhX G H t).trans H.tsupport_subset))
  map_add' H J:=by
    apply DFunLike.ext
    intro p
    exact e.zHC G H.contDiff J.contDiff (p,t)
  map_smul' c H:=by
    apply DFunLike.ext
    intro p
    exact e.variation_smul G H.contDiff c (p,t)
end Expression
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
open WE
lemma zDT {A E F:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L:E→L[ℝ] F) {f:A→ E} (hf:ContDiff ℝ ∞ f) (w:List A):
    zcw w (L ∘ f)=L ∘ zcw w f:=by
  induction w with
  | nil=>rfl
  | cons v w ih=>
    rw [zcw,ih]
    funext p
    have hs:=contDiffOn_univ.mp (znH isOpen_univ hf.contDiffOn w)
    exact congrArg (fun T:A→L[ℝ] F=>T v)
      ((L.hasFDerivAt.comp p (hs.differentiable (by simp) p).hasFDerivAt).fderiv)
public def zeo (H:Base→ Fin 4→ ℂ) (w:List (Fin 2)) (a:Fin 4):Base→ ℂ:=
  zcw (w.map cvV) (fun p=>H p a)
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff
namespace SR
namespace JP
open zbi
public def ZNq:(Fin 4→ ℂ)→L[ℝ] Space:=
  ContinuousLinearMap.pi fun a=>Complex.reCLM.comp (ContinuousLinearMap.proj a)
public def ZAP:(Fin 4→ ℂ)→L[ℝ] Space:=
  ContinuousLinearMap.pi fun a=>Complex.imCLM.comp (ContinuousLinearMap.proj a)
namespace Expression
public def zJm {O:Set LowJet} {U:Set Base} {G:Base→ Space} {e:Expression}
    (hO:IsOpen O) (hU:IsOpen U) (he:e.zam O)
    (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) U O)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) (t:ℝ):
    zah (F:=Fin 4→ ℂ) K→ₗ[ℝ] zah (F:=ℂ) K:=
  let R:=zHB hO hU he hG hQ K hKU t
  (ContDiffMapSupportedIn.postcompLM Complex.ofRealCLM).comp
      (R.comp (ContDiffMapSupportedIn.postcompLM ZNq)) +
    (ContDiffMapSupportedIn.postcompLM (Complex.I • Complex.ofRealCLM)).comp
      (R.comp (ContDiffMapSupportedIn.postcompLM ZAP))
end Expression
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff
namespace SR
namespace JP
open WE zbi zeU
lemma zz2 {A F:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (w:List A):
    zcw w (fun _:A=>(0:F))=fun _=>0:=by
  induction w with
  | nil=>rfl
  | cons v w ih=>simp [zcw,ih]
namespace Expression
public def ztC {O:Set LowJet} {U:Set Base} {G:Base→ Space} {e:Expression}
    (hO:IsOpen O) (hU:IsOpen U) (he:e.zam O)
    (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) U O)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) {φ:Base→ ℝ}
    (hφ:ContDiff ℝ ∞ φ) (τ t:ℝ):
    zah (F:=Fin 4→ ℂ) K→ₗ[ℝ] zah (F:=ℂ) K:=
  (zY2 K hφ τ).comp
    ((zJm hO hU he hG hQ K hKU t).comp (phaseLM K hφ τ))
end Expression
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR
namespace JP
namespace Perturbation
open WE zeU
variable {n:ℕ} {U:Set Base} {O:Set LowJet} {G:Base→ Space}
public def zmC (hO:IsOpen O) (hU:IsOpen U) (P:Fin n→ Expression)
    (hP: ∀ l,(P l).zam O) (hG:ContDiff ℝ ∞ G)
    (hQ:Set.MapsTo (lowJet G) U O) (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (τ ε t:ℝ):
    zah (F:=Fin 4→ ℂ) K→ₗ[ℝ] zah (F:=ℂ) K:=
  ∑ l,ε ^ (l.val + 1) •
    (P l).ztC hO hU (hP l) hG hQ K hKU hφ τ t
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
open WE
variable {n:ℕ} {U:Set Base} {O:Set LowJet} {G:Base→ Space}
public def zat (P:Fin 3→ Fin n→ Expression):ℕ:=Finset.univ.sup (fun i=>order (P i))
public def zaK (P:Fin 3→ Fin n→ Expression):ℕ:=Finset.univ.sup (fun i=>loss (P i))
public def zvj (hO:IsOpen O) (hU:IsOpen U) (P:Fin 3→ Fin n→ Expression)
    (hP: ∀ i l,(P i l).zam O) (hG:ContDiff ℝ ∞ G)
    (hQ:Set.MapsTo (lowJet G) U O) (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (τ ε t:ℝ):
    zah (F:=Fin 4→ ℂ) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K:=
  zHw K (fun i=>zmC hO hU (P i) (hP i) hG hQ K hKU hφ τ ε t)
end Perturbation
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace SM
open JP WE
variable {n:ℕ} {G:Field n} {U:Set Base}
lemma ZBp (τ:ℝ) (G V:Field n) (f:Tensor):
    tsupport (zeu τ G V f) ⊆ tsupport V ∪ tsupport f:=
  zMt τ G V f 0
public def ze0 (τ:ℝ) (h:zbD G U) (K:Compacts Base)
    (hKU:(K:Set Base) ⊆ U) (V:zah (F:=Ambient n) K)
    (f:zah (F:=Fin 3→ ℂ) K):zah (F:=Ambient n) K:=
  let hs:=(ZBp τ G V f).trans (Set.union_subset V.tsupport_subset f.tsupport_subset)
  ContDiffMapSupportedIn.of_support_subset
    (zoM h.isOpen (hs.trans hKU)
      (zJz τ h V.contDiff.contDiffOn f.contDiff.contDiffOn))
    (subset_closure.trans hs)
end SM
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace SM
open JP WE
variable {n:ℕ} {G:Field n} {U:Set Base}
public def zkP (τ:ℝ) (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    (R:zah (F:=Ambient n) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (V:zah (F:=Ambient n) K) (q:ℕ):zah (F:=Ambient n) K:=
  zch.improve ((zgl τ hG K).restrictScalars ℝ + R)
    ((zhw τ hG h K hKU 0).restrictScalars ℝ) 0 (ze0 τ h K hKU V 0) q
end SM
end SR
end
section
namespace SR
namespace zch
variable {E F:Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
public def zEx (A:E→ₗ[ℝ] F) (S:F→ₗ[ℝ] E):ℕ→ E→ₗ[ℝ] E
  | 0=>LinearMap.id
  | j + 1=>(LinearMap.id - S.comp A).comp (zEx A S j)
lemma ZAO (A:E→ₗ[ℝ] F) (S:F→ₗ[ℝ] E) (j:ℕ) (z:E):
    zEx A S j z=improve A S 0 z j:=by
  induction j with
  | zero=>rfl
  | succ j ih=>
    simp only [zEx,LinearMap.comp_apply,LinearMap.sub_apply,
      LinearMap.id_apply,ih,improve,sub_zero]
end zch
end SR
end
section
open TopologicalSpace
open scoped ContDiff
namespace SR
namespace SM
open JP
variable {n:ℕ} {G:Field n} {U:Set Base}
public def ZBq (τ:ℝ) (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U):
    zah (F:=Ambient n) K→ₗ[ℂ] zah (F:=Ambient n) K where
  toFun V:=ze0 τ h K hKU V 0
  map_add' V W:=by
    apply DFunLike.ext
    intro p
    by_cases hp:p∈ U
    · have hh:=zMs τ hG h (V.contDiff.add W.contDiff).contDiffOn W.contDiff.contDiffOn
        (f:=fun _=>0) (g:=fun _=>0) contDiffOn_const contDiffOn_const 0 hp
      change zeu τ G (fun x=>V x + W x) (fun _=>0) p=
        zeu τ G V (fun _=>0) p + zeu τ G W (fun _=>0) p
      simp only [zbR,add_sub_cancel_right,sub_self] at hh
      exact sub_eq_iff_eq_add.mp hh.symm
    · have hk:p ∉ (K:Set Base):=fun hk=>hp (hKU hk)
      change ze0 τ h K hKU (V + W) 0 p=
        ze0 τ h K hKU V 0 p + ze0 τ h K hKU W 0 p
      rw [(ze0 τ h K hKU (V + W) 0).zero_on_compl hk,
        (ze0 τ h K hKU V 0).zero_on_compl hk,
        (ze0 τ h K hKU W 0).zero_on_compl hk]
      simp only [Pi.zero_apply,zero_add]
  map_smul' c V:=by
    apply DFunLike.ext
    intro p
    by_cases hp:p∈ U
    · have hh:=zMr τ c hG h V.contDiff.contDiffOn
        (f:=fun _=>0) contDiffOn_const 0 hp
      change zeu τ G (fun x=>c • V x) (fun _=>0) p=
        c • zeu τ G V (fun _=>0) p
      simpa only [zbR,smul_zero] using hh
    · have hk:p ∉ (K:Set Base):=fun hk=>hp (hKU hk)
      change ze0 τ h K hKU (c • V) 0 p=c • ze0 τ h K hKU V 0 p
      rw [(ze0 τ h K hKU (c • V) 0).zero_on_compl hk,
        (ze0 τ h K hKU V 0).zero_on_compl hk]
      simp only [Pi.zero_apply,smul_zero]
public def zfL (τ:ℝ) (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    (R:zah (F:=Ambient n) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (q:ℕ):zah (F:=Ambient n) K→ₗ[ℝ] zah (F:=Ambient n) K:=
  (zch.zEx ((zgl τ hG K).restrictScalars ℝ + R)
    ((zhw τ hG h K hKU 0).restrictScalars ℝ) q).comp
    ((ZBq τ hG h K hKU).restrictScalars ℝ)
lemma zFq (τ:ℝ) (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    (R:zah (F:=Ambient n) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (q:ℕ) (V:zah (F:=Ambient n) K):
    zfL τ hG h K hKU R q V=zkP τ hG h K hKU R V q:=by
  exact zch.ZAO _ _ q _
end SM
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR
namespace SM
open JP WE
public def zmN (n L:ℕ) (B D:ℕ→ ℝ) (q m:ℕ):ℝ:=
  (∑ i∈ Finset.range q,zb7 n m (B m) *
    zch.zdi (L + 1)
      (fun r=>max (zcO r (B r)) (D r * zb7 n (r + L) (B (r + L))))
      (fun r=>max (zck n r (B r)) (D r * zb7 n (r + L) (B (r + L))))
      i (m + (L + 1))) + zgE n m (B m)
end SM
end SR
end
section
open TopologicalSpace
open scoped ContDiff
namespace SR
namespace SM
open JP
variable {n:ℕ} {K:Compacts Base}
public def zfx (τ:ℝ)
    (T:zah (F:=Ambient n) K→ₗ[ℝ] zah (F:=Ambient n) K)
    (V W:zah (F:=Ambient n) K) (v w p:Base):ℝ:=
  zav.zca (zcv τ (T V) v p) (zcv τ (T W) w p) -
    zav.zca (zfm τ V v p) (zfm τ W w p)
lemma zni (τ:ℝ)
    (T:zah (F:=Ambient n) K→ₗ[ℝ] zah (F:=Ambient n) K)
    (V W:zah (F:=Ambient n) K) (v w:Base):
    ContDiff ℝ ∞ (zfx τ T V W v w):=by
  apply contDiffOn_univ.mp
  exact (zav.zrE
    (ziG isOpen_univ (T V).contDiff.contDiffOn τ v)
    (ziG isOpen_univ (T W).contDiff.contDiffOn τ w)).sub
    (zav.zrE (zjO τ V.contDiff.contDiffOn v)
      (zjO τ W.contDiff.contDiffOn w))
end SM
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace RM
open SM WE
open JP (zah zal zdl zdL)
lemma Zzw (δ τ:ℝ) (b:Base→ ℝ) (F:RField 4):
    tsupport (zc1 δ τ b F) ⊆ tsupport b:=by
  apply closure_mono
  intro p hp
  by_contra hn
  have hb:b p=0:=by simpa only [Function.mem_support,not_not] using hn
  exact hp (by simp only [zc1,hb,mul_zero,Complex.ofReal_zero,zero_smul])
public def zfP (δ τ:ℝ) {F:RField 4} {U:Set Base}
    (hF:ContDiff ℝ ∞ F) (h:zb6 F U) (K:Compacts Base)
    (hKU:(K:Set Base) ⊆ U) (b:zah (F:=ℝ) K):
    zah (F:=Ambient 4) K:=
  let hs:=(Zzw δ τ b F).trans b.tsupport_subset
  ContDiffMapSupportedIn.of_support_subset
    (zoM h.isOpen (hs.trans hKU)
      (zmO hF h δ τ b.contDiff.contDiffOn).smooth)
    (subset_closure.trans hs)
lemma Zst (δ:ℝ) {τ:ℝ} (hτ:τ≠ 0) {F:RField 4} {U:Set Base}
    (hF:ContDiff ℝ ∞ F) (h:zb6 F U) (K:Compacts Base)
    (hKU:(K:Set Base) ⊆ U) (b:zah (F:=ℝ) K)
    (T:zah (F:=Ambient 4) K→ₗ[ℝ] zah (F:=Ambient 4) K)
    (v w p:Base) (hp:p∈ U):
    let V:=zfP δ τ hF h K hKU b
    zav.zca (zcv τ (T V) v p) (zcv τ (T V) w p)=
      δ ^ 2 * b p ^ 2 * v.1 * w.1 + zfx τ T V V v w p:=by
  dsimp only
  have hh:=zXJ h hτ δ b v w hp
  change zav.zca (zfm τ (zfP δ τ hF h K hKU b) v p)
      (zfm τ (zfP δ τ hF h K hKU b) w p)=_ at hh
  rw [zfx,hh]
  ring
end RM
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace RM
open SM WE
open JP (zah zal)
variable {F:RField 4} {U:Set Base}
public def zh4 (δ τ:ℝ) (hF:ContDiff ℝ ∞ F) (h:zb6 F U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    (R:zah (F:=Ambient 4) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (q:ℕ) (b:zah (F:=ℝ) K) (v w p:Base):ℝ:=
  let V:=zfP δ τ hF h K hKU b
  let T:=zfL τ (zfV hF) (h.zet hF) K hKU R q
  δ⁻¹ ^ 2 * zfx τ T V V v w p
lemma ZbU (δ τ:ℝ) (hδ:δ≠ 0) (hτ:τ≠ 0)
    (hF:ContDiff ℝ ∞ F) (h:zb6 F U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    (R:zah (F:=Ambient 4) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (q:ℕ) (b:zah (F:=ℝ) K) (v w p:Base) (hp:p∈ U):
    let V:=zfP δ τ hF h K hKU b
    let T:=zfL τ (zfV hF) (h.zet hF) K hKU R q
    zav.zca (zcv τ (T V) v p) (zcv τ (T V) w p)=
      δ ^ 2 * (b p ^ 2 * v.1 * w.1 + zh4 δ τ hF h K hKU R q b v w p):=by
  dsimp only
  rw [Zst δ hτ hF h K hKU b _ v w p hp,zh4]
  field_simp [hδ]
end RM
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace RM
open SM WE
open JP (zah zal)
variable {F:RField 4} {U:Set Base}
public def zpZ (δ τ:ℝ) (hF:ContDiff ℝ ∞ F) (h:zb6 F U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    (R:zah (F:=Ambient 4) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (q:ℕ) (b:zah (F:=ℝ) K):zah (F:=Ambient 4) K:=
  zfL τ (zfV hF) (h.zet hF) K hKU R q
    (zfP δ τ hF h K hKU b)
public def zi1 (L:ℕ) (B D:ℕ→ ℝ) (q m:ℕ) (N:ℝ):ℝ:=
  (1 + zmN 4 L B D q m) *
    (Real.sqrt 2 * 2 ^ (m + (q + 1) * (L + 1)) * N)
end RM
end SR
end
section
namespace SR
namespace JP
namespace zbi
private theorem zVz {j:Fin 3} {e:zbi} {n:ℕ}
    (he:zc9 j e n) (G:Base→ Space) (J₁ J₂ J₃:JetData) (z:Base × ℝ)
    (h₂: ∀ i,i≠ j.succ→ ∀ w a,J₂ i w a z.1=J₁ i w a z.1)
    (h₃: ∀ i,i≠ j.succ→ ∀ w a,J₃ i w a z.1=J₁ i w a z.1)
    (hadd: ∀ w a,J₃ j.succ w a z.1=J₁ j.succ w a z.1 + J₂ j.succ w a z.1):
    (n=0→ e.zcq G J₁ z=e.zcq G J₂ z∧
      e.zcq G J₃ z=e.zcq G J₁ z)∧
    (n=1→ e.zcq G J₃ z=e.zcq G J₁ z + e.zcq G J₂ z):=by
  induction he with
  | coeff c=>
    constructor
    · intro _; exact ⟨rfl,rfl⟩
    · intro hn; omega
  | zero k=>simp [zcq]
  | other i w a hi h ih=>
    constructor
    · intro hn
      obtain ⟨h12,h31⟩:=ih.1 hn
      simp only [zcq,h₂ i hi,h₃ i hi,h12,h31,and_self]
    · intro hn
      simp only [zcq,h₂ i hi,h₃ i hi,ih.2 hn,mul_add]
  | @same e k w a h ih=>
    constructor
    · intro hn; omega
    · intro hn
      have hk:k=0:=by omega
      obtain ⟨h12,h31⟩:=ih.1 hk
      simp only [zcq,hadd,h31,← h12,add_mul]
  | add he hf ihe ihf=>
    constructor
    · intro hn
      obtain ⟨he12,he31⟩:=ihe.1 hn
      obtain ⟨hf12,hf31⟩:=ihf.1 hn
      simp only [zcq,he12,he31,hf12,hf31,and_self]
    · intro hn
      simp only [zcq,ihe.2 hn,ihf.2 hn]
      ring
lemma zc9.zWc {j:Fin 3} {e:zbi}
    (he:zc9 j e 1) (G:Base→ Space) (J₁ J₂ J₃:JetData) (z:Base × ℝ)
    (h₂: ∀ i,i≠ j.succ→ ∀ w a,J₂ i w a z.1=J₁ i w a z.1)
    (h₃: ∀ i,i≠ j.succ→ ∀ w a,J₃ i w a z.1=J₁ i w a z.1)
    (hadd: ∀ w a,J₃ j.succ w a z.1=J₁ j.succ w a z.1 + J₂ j.succ w a z.1):
    e.zcq G J₃ z=e.zcq G J₁ z + e.zcq G J₂ z:=
  (zVz he G J₁ J₂ J₃ z h₂ h₃ hadd).2 rfl
end zbi
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
open zbi
public abbrev zg9:=List (Fin 2)→ Fin 4→ Base→ ℂ
public def zip (G:Base→ Space) (J K:zg9):JetData:=
  ![fun w a p=>(jet G w a p:ℂ),J,K,0]
public def zeJ (e:Expression) (G:Base→ Space)
    (J K:zg9) (z:Base × ℝ):ℂ:=
  (e.variations 1).zcq G (zip G J K) z
lemma zF4 (e:Expression) (G:Base→ Space)
    (J K L:zg9) (z:Base × ℝ):
    zeJ e G (J + K) L z=zeJ e G J L z + zeJ e G K L z:=by
  apply zc9.zWc (j:=0)
    (show zc9 0 (e.variations 1) 1 by simpa using e.ztc 1 0)
  · intro i hi w a
    fin_cases i <;> simp_all [zip]
  · intro i hi w a
    fin_cases i <;> simp_all [zip]
  · intro w a
    rfl
lemma zA4 (e:Expression) (G:Base→ Space)
    (J K L:zg9) (z:Base × ℝ):
    zeJ e G J (K + L) z=zeJ e G J K z + zeJ e G J L z:=by
  apply zc9.zWc (j:=1)
    (show zc9 1 (e.variations 1) 1 by simpa using e.ztc 1 1)
  · intro i hi w a
    fin_cases i <;> simp_all [zip]
  · intro i hi w a
    fin_cases i <;> simp_all [zip]
  · intro w a
    rfl
lemma zF5 (e:Expression) (G:Base→ Space)
    (J K:zg9) (c:ℂ) (z:Base × ℝ):
    zeJ e G (c • J) K z=c * zeJ e G J K z:=by
  have hh:=(show zc9 0 (e.variations 1) 1 by simpa using e.ztc 1 0).zzx
    G (zip G J K) (fun _=>c) z
  have he:znh (zip G J K) 0 (fun _=>c)=zip G (c • J) K:=by
    funext i w a p
    fin_cases i <;> simp [znh,zip]
  rw [he,pow_one] at hh
  exact hh
lemma zF6 (e:Expression) (G:Base→ Space)
    (J K:zg9) (c:ℂ) (z:Base × ℝ):
    zeJ e G J (c • K) z=c * zeJ e G J K z:=by
  have hh:=(show zc9 1 (e.variations 1) 1 by simpa using e.ztc 1 1).zzx
    G (zip G J K) (fun _=>c) z
  have he:znh (zip G J K) 1 (fun _=>c)=zip G J (c • K):=by
    funext i w a p
    fin_cases i <;> simp [znh,zip]
  rw [he,pow_one] at hh
  exact hh
public def zgy (J:zg9):zg9:=fun w a p=>star (J w a p)
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
open WE zbi zeU
public def zgs (φ ψ:Base→ ℝ):Fin 3→ Base→ ℝ:= ![φ,ψ,0]
public def zg5 (H K:Base→ Fin 4→ ℂ):zhq:= ![H,K,0]
public def zfa (H:Base→ Fin 4→ ℂ):Base→ Fin 4→ ℂ:=fun p a=>star (H p a)
lemma zsZ {H:Base→ Fin 4→ ℂ} (hH:ContDiff ℝ ∞ H):
    ContDiff ℝ ∞ (zfa H):=by
  apply contDiff_pi.mpr
  intro a
  exact Complex.conjCLE.contDiff.comp (contDiff_pi.mp hH a)
lemma zJk {H:Base→ Fin 4→ ℂ} (hH:ContDiff ℝ ∞ H):
    zeo (zfa H)=zgy (zeo H):=by
  funext w a p
  exact congrFun (zDT Complex.conjCLE.toContinuousLinearMap
    (contDiff_pi.mp hH a) (w.map cvV)) p
lemma ZJn (τ:ℝ) (φ:Base→ ℝ) (p:Base):
    star (phase τ φ p)=phase τ (fun q=> -φ q) p:=by
  simp only [phase,Complex.star_def,← Complex.exp_conj,map_mul,map_div₀,
    Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_neg]
  congr 1
  ring
lemma zPa (τ:ℝ) (φ:Base→ ℝ) (H:Base→ Fin 4→ ℂ):
    zfa (fun p=>phase τ φ p • H p)=
      fun p=>phase τ (fun q=> -φ q) p • zfa H p:=by
  funext p a
  simp only [zfa,Pi.smul_apply,smul_eq_mul,star_mul',ZJn]
lemma ZHG (G:Base→ Space) (φ ψ:Base→ ℝ)
    (H K:Base→ Fin 4→ ℂ) (τ:ℝ):
    zAy G (zgs φ ψ) (zg5 H K) τ=
      zip G (zeo (fun p=>phase τ φ p • H p))
        (zeo (fun p=>phase τ ψ p • K p)):=by
  funext i w a p
  fin_cases i
  · rfl
  · rfl
  · rfl
  · change zcw (w.map cvV)
      (fun p=>phase τ (fun _=>0) p * (0:ℂ)) p=0
    simp only [mul_zero,zz2]
lemma zxq (e:Expression) (G:Base→ Space) (φ ψ:Base→ ℝ)
    (H K:Base→ Fin 4→ ℂ) (τ:ℝ) (z:Base × ℝ):
    zeJ e G (zeo (fun p=>phase τ φ p • H p))
        (zeo (fun p=>phase τ ψ p • K p)) z=
      (phase τ φ z.1 * phase τ ψ z.1) *
        zfH e G (zgs φ ψ) (zg5 H K) τ 1 z:=by
  have he:zqC (zgs φ ψ) τ 1 z.1=phase τ φ z.1 * phase τ ψ z.1:=by
    simp [zqC,zgs]
  rw [zeJ,← ZHG,zfH,← he,← mul_assoc,
    mul_inv_cancel₀ (Zcc _ _ _ _),one_mul]
end JP
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
open WE zbi zeU
lemma zqx {φ ψ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (hψ:ContDiff ℝ ∞ ψ):
    ∀ j,ContDiff ℝ ∞ (zgs φ ψ j):=by
  intro j
  fin_cases j
  · exact hφ
  · exact hψ
  · exact contDiff_const
lemma zqw {H K:Base→ Fin 4→ ℂ}
    (hH:ContDiff ℝ ∞ H) (hK:ContDiff ℝ ∞ K):
    ∀ j,ContDiff ℝ ∞ (zg5 H K j):=by
  intro j
  fin_cases j
  · exact hH
  · exact hK
  · exact contDiff_const
namespace Perturbation
public def zeK {n:ℕ} (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (φ:Base→ ℝ) (H:Base→ Fin 4→ ℂ) (τ t:ℝ) (p:Base):ℝ:=
  (conjugated P ε G (zgs φ (fun p=> -φ p)) (zg5 H (zfa H)) τ 1 (p,t)).re / 4
lemma zF8 {n:ℕ} {P:Fin n→ Expression}
    {U:Set Base} {O:Set LowJet} (hO:IsOpen O) (hP: ∀ l,(P l).zam O)
    {G:Base→ Space} {φ:Base→ ℝ} {H:Base→ Fin 4→ ℂ}
    (hG:ContDiff ℝ ∞ G) (hφ:ContDiff ℝ ∞ φ) (hH:ContDiff ℝ ∞ H)
    (hQ:Set.MapsTo (lowJet G) U O) (ε τ t:ℝ):
    ContDiffOn ℝ ∞ (zeK P ε G φ H τ t) U:=by
  have hs:=fun l=>zrB (hP l) hG (zqx hφ hφ.neg)
    (zqw hH (zsZ hH)) hO hQ τ 1 t
  exact (Complex.reCLM.contDiff.comp_contDiffOn
    (ContDiffOn.sum fun l _=>(hs l).const_smul (ε ^ (l.val + 1)))).div_const 4
end Perturbation
end JP
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
open WE zbi zeU
public def zNS (e:Expression) (G:Base→ Space) (z:Base × ℝ):
    zg9→ₗ[ℂ] zg9→ₗ[ℂ] ℂ where
  toFun J:={
    toFun:=fun K=>zeJ e G J K z
    map_add':=fun K L=>zA4 e G J K L z
    map_smul':=fun c K=>zF6 e G J K c z }
  map_add' J K:=by
    ext L
    exact zF4 e G J K L z
  map_smul' c J:=by
    ext K
    exact zF5 e G J K c z
end JP
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
open zbi zeU
lemma Zdz (e:Expression) (G:Base→ Space)
    {φ:Base→ ℝ} {H K:Base→ Fin 4→ ℂ}
    (hφ:ContDiff ℝ ∞ φ) (hK:ContDiff ℝ ∞ K) (τ:ℝ) (z:Base × ℝ):
    zeJ e G (zeo (fun p=>phase τ φ p • H p))
      (zgy (zeo (fun p=>phase τ φ p • K p))) z=
      zfH e G (zgs φ (fun p=> -φ p)) (zg5 H (zfa K)) τ 1 z:=by
  have hsm:ContDiff ℝ ∞ (fun p=>phase τ φ p • K p):=(zgP hφ τ).smul hK
  rw [← zJk hsm,zPa,zxq,
    zFA,mul_inv_cancel₀ (show phase τ φ z.1≠ 0 from Complex.exp_ne_zero _),one_mul]
namespace Perturbation
public def ze8 {n:ℕ} (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (φ:Base→ ℝ) (H K:Base→ Fin 4→ ℂ) (τ t:ℝ) (p:Base):ℝ:=
  ∑ l,ε ^ (l.val + 1) *
    (zeJ (P l) G (zeo (fun p=>phase τ φ p • H p))
      (zgy (zeo (fun p=>phase τ φ p • K p))) (p,t)).re / 4
lemma zA9 {n:ℕ} (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) {H:Base→ Fin 4→ ℂ}
    (hH:ContDiff ℝ ∞ H) (τ t:ℝ) (p:Base):
    ze8 P ε G φ H H τ t p=zeK P ε G φ H τ t p:=by
  simp only [ze8,Zdz _ G hφ hH,
    zeK,conjugated,Complex.re_sum,Complex.real_smul,
    Finset.sum_div,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
end Perturbation
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff BigOperators
namespace SR
namespace JP
open WE zbi zeU
lemma zbi.zWd (e:zbi) (G:Base→ Space)
    (J K:JetData) (z:Base × ℝ)
    (h: ∀ i w a,J i w a z.1=K i w a z.1):
    e.zcq G J z=e.zcq G K z:=by
  induction e with
  | coeff c=>rfl
  | atom i w a e ih=>simp only [zcq,h,ih]
  | add e f ihe ihf=>simp only [zcq,ihe,ihf]
lemma zNT (e:Expression) (G:Base→ Space)
    (J K:zg9) (z:Base × ℝ) (hJ: ∀ w a,J w a z.1=0):
    zeJ e G J K z=0:=by
  have he:zeJ e G J K z=zeJ e G 0 K z:=by
    apply zbi.zWd
    intro i w a
    fin_cases i
    · rfl
    · exact hJ w a
    · rfl
    · rfl
  rw [he]
  change zNS e G z 0 K=0
  rw [map_zero,LinearMap.zero_apply]
lemma zJl {H:Base→ Fin 4→ ℂ} {p:Base}
    (hp:p ∉ tsupport H) (w:List (Fin 2)) (a:Fin 4):zeo H w a p=0:=by
  apply image_eq_zero_of_notMem_tsupport
  exact fun hx=>hp (((ZhW (w.map cvV) (fun p=>H p a)).trans
    (tsupport_comp_subset (g:=fun v:Fin 4→ ℂ=>v a) rfl H)) hx)
namespace Perturbation
lemma ZMG {n:ℕ} (P:Fin n→ Expression) (ε:ℝ)
    (G:Base→ Space) (φ:Base→ ℝ) (H J:Base→ Fin 4→ ℂ)
    (τ t:ℝ) {p:Base} (hp:p ∉ tsupport H):
    ze8 P ε G φ H J τ t p=0:=by
  have hp':p ∉ tsupport (fun x=>phase τ φ x • H x):=
    fun hx=>hp (tsupport_smul_subset_right (phase τ φ) H hx)
  apply Finset.sum_eq_zero
  intro l _
  rw [zNT (P l) G _ _ (p,t)
    (fun w a=>zJl hp' w a)]
  simp only [Complex.zero_re,mul_zero,zero_div]
lemma ZME {n:ℕ} (P:Fin n→ Expression) (ε:ℝ)
    (G:Base→ Space) (φ:Base→ ℝ) (H J:Base→ Fin 4→ ℂ) (τ t:ℝ):
    tsupport (ze8 P ε G φ H J τ t) ⊆ tsupport H:=by
  apply closure_minimal _ (isClosed_tsupport H)
  intro p hp
  by_contra hn
  exact hp (ZMG P ε G φ H J τ t hn)
lemma ZdF {n:ℕ} (P:Fin n→ Expression) (ε:ℝ)
    (G:Base→ Space) {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    {H:Base→ Fin 4→ ℂ} (hH:ContDiff ℝ ∞ H) (τ t:ℝ):
    tsupport (zeK P ε G φ H τ t) ⊆ tsupport H:=by
  have he:zeK P ε G φ H τ t=ze8 P ε G φ H H τ t:=by
    funext p
    exact (zA9 P ε G hφ hH τ t p).symm
  rw [he]
  exact ZME P ε G φ H H τ t
public def zeI {n:ℕ} {P:Fin n→ Expression}
    {U:Set Base} {O:Set LowJet} (hU:IsOpen U) (hO:IsOpen O)
    (hP: ∀ l,(P l).zam O) {G:Base→ Space} {φ:Base→ ℝ}
    (hG:ContDiff ℝ ∞ G) (hφ:ContDiff ℝ ∞ φ)
    (hQ:Set.MapsTo (lowJet G) U O) (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    (H:zah (F:=Fin 4→ ℂ) K) (ε τ t:ℝ):zah (F:=ℝ) K:=
  let hs:=(ZdF P ε G hφ H.contDiff τ t).trans H.tsupport_subset
  ContDiffMapSupportedIn.of_support_subset
    (zoM hU (hs.trans hKU)
      (zF8 hO hP hG hφ H.contDiff hQ ε τ t))
    (subset_closure.trans hs)
end Perturbation
end JP
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
open zbi zeU
namespace Perturbation
public def zgQ {n:ℕ} (P:Fin n→ Expression) (ε:ℝ)
    (G:Base→ Space) (φ ψ:Base→ ℝ) (H K:Base→ Fin 4→ ℂ)
    (τ t:ℝ) (p:Base):ℂ:=
  conjugated P ε G (zgs φ ψ) (zg5 H K) τ 1 (p,t) / 4
end Perturbation
end JP
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace Perturbation
open zeU
public def zxr {ι:Type*} (φ:ι→ Base→ ℝ):
    RM.zb4 ι→ Base→ ℝ
  | .inl i=>fun p=>2 * φ i p
  | .inr ⟨i,j,b⟩=>if b then (fun p=>φ i p - φ j p) else (fun p=>φ i p + φ j p)
public def zmc {n:ℕ} {ι:Type*}
    (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (φ:ι→ Base→ ℝ) (H:ι→ Base→ Fin 4→ ℂ) (τ t:ℝ):
    RM.zb4 ι→ Base→ ℂ
  | .inl i=>zgQ P ε G (φ i) (φ i) (H i) (H i) τ t
  | .inr ⟨i,j,b⟩=>if b then
      zgQ P ε G (φ i) (fun p=> -φ j p) (H i) (zfa (H j)) τ t
    else zgQ P ε G (φ i) (φ j) (H i) (H j) τ t
end Perturbation
end JP
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace Perturbation
open zbi zeU
public abbrev zcM (H:Base→ Fin 4→ ℂ):SM.Field 4:=H ∘ pI.symm
public def znK {n:ℕ} {ι:Type*} [Fintype ι]
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (φ:ι→ Base→ ℝ) (H:ι→ Base→ Fin 4→ ℂ) (τ t:ℝ):
    SM.Base→ Fin 3→ ℝ:=
  fun p k=> ∑ i,zeK (P k) ε G (φ i) (H i) τ t (pI.symm p)
public def zoQ {n:ℕ} {ι:Type*}
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (φ:ι→ Base→ ℝ) (H:ι→ Base→ Fin 4→ ℂ) (τ t:ℝ)
    (l:RM.zb4 ι):SM.Tensor:=
  fun p k=>zmc (P k) ε G φ H τ t l (pI.symm p)
end Perturbation
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
namespace Perturbation
open WE zeU
variable {n:ℕ} {U:Set Base} {O:Set LowJet} {G:Base→ Space}
public def zuI (hO:IsOpen O) (hU:IsOpen U)
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k l,(P k l).zam O)
    (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) U O)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (τ ε:ℝ):
    zah (F:=Fin 4→ ℂ) (zad K)→ₗ[ℝ]
      zah (F:=zae.zbg) (zad K):=
  zx7 pI K
    (zvj hO hU P hP hG hQ K hKU hφ τ ε 0)
end Perturbation
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
namespace Perturbation
open zae
variable {n:ℕ} {U:Set Base} {O:Set LowJet} {G:Base→ Space}
public def zkR (hO:IsOpen O) (hU:IsOpen U)
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k l,(P k l).zam O)
    (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) U O)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (τ ε:ℝ)
    (e:OpenPartialHomeomorph SM.Base SM.Base)
    (he:ContDiffOn ℝ ∞ e e.source) (hi:ContDiffOn ℝ ∞ e.symm e.target)
    (hKe:(zad K:Set SM.Base) ⊆ e.source):
    zah (F:=Fin 4→ ℂ) (zbv e (zad K) hKe)→ₗ[ℝ]
      zah (F:=zbg) (zbv e (zad K) hKe):=
  zCS e (zad K) hKe he hi
    (zuI hO hU P hP hG hQ K hKU hφ τ ε)
end Perturbation
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
namespace Perturbation
open WE zae
public structure zau {n:ℕ} (P:Fin 3→ Fin n→ Expression)
    (ε:ℝ) (G:Base→ Space) (hG:ContDiff ℝ ∞ G)
    (φ:Base→ ℝ) (K:Compacts Base) (τ:ℝ) (s:ℝ≥0) where
  U:Set Base
  O:Set LowJet
  openU:IsOpen U
  openO:IsOpen O
  smoothP: ∀ k l,(P k l).zam O
  mapsG:Set.MapsTo (lowJet G) U O
  supportU:(K:Set Base) ⊆ U
  smoothPhase:ContDiff ℝ ∞ φ
  e:OpenPartialHomeomorph SM.Base SM.Base
  smoothForward:ContDiffOn ℝ ∞ e e.source
  smoothInverse:ContDiffOn ℝ ∞ e.symm e.target
  supportChart:(zad K:Set SM.Base) ⊆ e.source
  phase: ∀ x∈ e.source,(e x).1=zaB φ x
  smoothMap:ContDiff ℝ ∞ ((G ∘ pI.symm) ∘ e.symm)
  domain:SM.zbD (fun p=>RM.complexify
    (G (pI.symm (e.symm p)))) e.target
  C:ℕ→ ℝ
  D:ℕ→ ℝ
  J:ℕ→ ℝ
  nonnegC: ∀ m,0≤ C m
  nonnegD: ∀ m,0≤ D m
  oneLEJ: ∀ m,1≤ J m
  coordinates: ∀ m j,1≤ j→ j≤ m→ ∀ x∈ e.source,
    ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ J m
  coefficients: ∀ m,SM.zbX
    (fun p=>RM.complexify (G (pI.symm (e.symm p))))
    e.target s (m + 1) (C m)
  polynomial: ∀ m Z,zal (zbv e (zad K) supportChart) s m
    (zkR openO openU P smoothP hG mapsG K supportU smoothPhase
      τ ε e smoothForward smoothInverse supportChart Z)≤
    ε / τ ^ zaK P * D m * zal
      (zbv e (zad K) supportChart) s (m + zat P) Z
end Perturbation
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace RM
open SM
lemma zb6.ZGT {F:RField 4} {U:Set Base}
    (hF:ContDiff ℝ ∞ F) (h:zbD (fun p=>complexify (F p)) U):
    zb6 F U:=by
  refine ⟨h.isOpen,?_,?_⟩
  · intro p hp hz
    have hd:=h.determinant p hp
    rw [znJ (hF.differentiable (by simp) p),
      znJ (hF.differentiable (by simp) p),zrA,hz,
      Complex.ofReal_zero] at hd
    exact hd rfl
  · intro p hp hz
    have hg:=h.good p hp
    rw [← zC7 hF,hz] at hg
    simp only [complexify,map_zero,dotProduct,Pi.zero_apply,zero_mul,Finset.sum_const_zero] at hg
    exact hg rfl
end RM
end SR
namespace SR
namespace JP
namespace Perturbation
namespace zau
open WE RM
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {s:ℝ≥0}
    (c:zau P ε G hG φ K τ s)
public abbrev zbG:Compacts SM.Base:=zbv c.e (zad K) c.supportChart
public abbrev realMap:RM.RField 4:=(G ∘ pI.symm) ∘ c.e.symm
lemma zmd:zb6 c.realMap c.e.target:=zb6.ZGT c.smoothMap c.domain
public def operator:zah (F:=SM.Ambient 4) c.zbG→ₗ[ℝ]
    zah (F:=zae.zbg) c.zbG:=
  zkR c.openO c.openU P c.smoothP hG c.mapsG K c.supportU c.smoothPhase
    τ ε c.e c.smoothForward c.smoothInverse c.supportChart
public def zc1 (δ:ℝ) (q:ℕ) (b:zah (F:=ℝ) c.zbG):
    zah (F:=SM.Ambient 4) c.zbG:=
  zpZ δ τ c.smoothMap c.zmd c.zbG
    (zgG c.e (zad K) c.supportChart) c.operator q b
public def zed (δ:ℝ) (q:ℕ) (b:zah (F:=ℝ) c.zbG):
    zah (F:=Fin 4→ ℂ) K:=
  (zke pI K).symm
    ((zRY c.e c.smoothForward c.smoothInverse (zad K) c.supportChart).symm
      (c.zc1 δ q b))
end zau
end Perturbation
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace RM
open SM
open zav (zdo)
lemma Zcj {n:ℕ} {φ ψ:Base→ ℝ} {Z W:Field n} {p:Base}
    (hφ:φ=ᶠ[nhds p] ψ) (hZ:Z=ᶠ[nhds p] W) (τ:ℝ):
    zcz τ φ Z p=zcz τ ψ W p:=by
  unfold zcz zdo
  rw [Filter.EventuallyEq.fderiv_eq hφ,Filter.EventuallyEq.fderiv_eq hZ,hZ.eq_of_nhds]
lemma ZIV {n:ℕ}
    (e:OpenPartialHomeomorph Base Base) (he:ContDiffOn ℝ ∞ e e.source)
    (K:Compacts Base) (hK:(K:Set Base) ⊆ e.source)
    {φ:Base→ ℝ} (hφ: ∀ x∈ e.source,(e x).1=φ x) (τ:ℝ)
    (Z:JP.zah (F:=Ambient n) (JP.zbv e K hK))
    {p:Base} (hp:p∈ e.source):
    zcz τ φ (JP.zfi e he K hK Z) p=
      zae.zcS e p (zcz τ Prod.fst Z (e p)):=by
  have hphase:φ=ᶠ[nhds p] (fun x=>(e x).1):=by
    filter_upwards [e.open_source.mem_nhds hp] with x hx using (hφ x hx).symm
  have hseed:(JP.zfi e he K hK Z:Field n)=ᶠ[nhds p] Z ∘ e:=by
    filter_upwards [e.open_source.mem_nhds hp] with x hx
    exact Set.indicator_of_mem hx _
  rw [Zcj hphase hseed τ]
  exact Zck (Z.contDiff.differentiable (by simp) _)
    ((he.contDiffAt (e.open_source.mem_nhds hp)).differentiableAt (by simp)) τ
end RM
end SR
namespace SR
namespace JP
namespace Perturbation
namespace zau
open zae RM
open SM (zcv)
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {s:ℝ≥0}
    (c:zau P ε G hG φ K τ s)
public def zw1 (δ:ℝ) (q:ℕ) (b:zah (F:=ℝ) c.zbG):
    SM.Base→ Tensor:=fun y k=>
  zh4 δ τ c.smoothMap c.zmd c.zbG
    (zgG c.e (zad K) c.supportChart) c.operator q b
    (zbV k) (zbW k) y
public def zLX (b:zah (F:=ℝ) c.zbG):SM.Base→ Tensor:=
  fun y k=>b y ^ 2 * (zbV k).1 * (zbW k).1
lemma Zzx {δ:ℝ} (hδ:δ≠ 0) (hτ:τ≠ 0) (q:ℕ)
    (b:zah (F:=ℝ) c.zbG) {y:SM.Base} (hy:y∈ c.e.target):
    zcz τ Prod.fst (c.zc1 δ q b) y=
      δ ^ 2 • (c.zLX b y + c.zw1 δ q b y):=by
  funext k
  simp only [zcz,← SM.zEt,Pi.smul_apply,smul_eq_mul,Pi.add_apply]
  exact ZbU δ τ hδ hτ c.smoothMap c.zmd c.zbG
    (zgG c.e (zad K) c.supportChart) c.operator q b
    (zbV k) (zbW k) y hy
lemma ZHw {δ:ℝ} (hδ:δ≠ 0) (hτ:τ≠ 0) (q:ℕ)
    (b:zah (F:=ℝ) c.zbG) {x:SM.Base} (hx:x∈ c.e.source):
    zcz τ (zaB φ) (zcM (c.zed δ q b)) x=
      δ ^ 2 • (zcS c.e x (c.zLX b (c.e x)) +
        zcS c.e x (c.zw1 δ q b (c.e x))):=by
  have he:zcM (c.zed δ q b)=
      (zfi c.e c.smoothForward (zad K) c.supportChart (c.zc1 δ q b):SM.Field 4):=by
    funext y
    change (zfi c.e c.smoothForward (zad K) c.supportChart (c.zc1 δ q b))
      (pI (pI.symm y))=_
    rw [pI.apply_symm_apply]
  rw [he,ZIV c.e c.smoothForward (zad K) c.supportChart c.phase τ _ hx,
    c.Zzx hδ hτ q b (c.e.map_source hx),map_smul,map_add]
end zau
end Perturbation
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
namespace Perturbation
open WE
public def zfo {n:ℕ} (P:Fin n→ Expression) (δ ε:ℝ)
    (G:Base→ Space) (φ:Base→ ℝ) (H:Base→ Fin 4→ ℂ) (τ t:ℝ):Base→ ℝ:=
  fun p=>δ⁻¹ ^ 2 * zeK P ε G φ H τ t p
end Perturbation
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
namespace Perturbation
open WE
lemma zAt {n:ℕ} (P:Fin n→ Expression) (δ ε:ℝ)
    (G:Base→ Space) {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    {H:Base→ Fin 4→ ℂ} (hH:ContDiff ℝ ∞ H) (τ t:ℝ):
    tsupport (zfo P δ ε G φ H τ t) ⊆ tsupport H:=
  tsupport_mul_subset_right.trans (ZdF P ε G hφ hH τ t)
lemma zFd {n:ℕ} {P:Fin n→ Expression}
    {U:Set Base} {O:Set LowJet} (hU:IsOpen U) (hO:IsOpen O)
    (hP: ∀ l,(P l).zam O) {G:Base→ Space} {φ:Base→ ℝ}
    (hG:ContDiff ℝ ∞ G) (hφ:ContDiff ℝ ∞ φ)
    (hQ:Set.MapsTo (lowJet G) U O) (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    (H:zah (F:=Fin 4→ ℂ) K) (δ ε τ t:ℝ):
    ContDiff ℝ ∞ (zfo P δ ε G φ H τ t):=by
  exact ((zeI hU hO hP hG hφ hQ K hKU H ε τ t).contDiff).const_smul (δ⁻¹ ^ 2)
end Perturbation
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace SM
open JP
lemma Zfx {n:ℕ} (τ:ℝ) (K:Compacts Base)
    (T:zah (F:=Ambient n) K→ₗ[ℝ] zah (F:=Ambient n) K)
    (V W:zah (F:=Ambient n) K) (v w p:Base) (hp:p ∉ (K:Set Base)):
    zfx τ T V W v w p=0:=by
  have hV:p ∉ tsupport V:=fun hx=>hp (V.tsupport_subset hx)
  have hTV:p ∉ tsupport (T V):=fun hx=>hp ((T V).tsupport_subset hx)
  have hd:zcv τ (T V) v p=0:=by
    simp only [zcv,zaa,fderiv_of_notMem_tsupport ℝ hTV,
      zero_apply,image_eq_zero_of_notMem_tsupport hTV,smul_zero,add_zero]
  have hl:zfm τ V v p=0:=by
    simp only [zfm,image_eq_zero_of_notMem_tsupport hV,smul_zero]
  simp only [zfx,hd,hl,zav.zca,zero_dotProduct,Complex.zero_re,
    zero_div,sub_self]
end SM
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace RM
open SM JP
lemma ZGv {F:RField 4} {U:Set SM.Base}
    (hF:ContDiff ℝ ∞ F) (h:zb6 F U) (K:Compacts SM.Base)
    (hKU:(K:Set SM.Base) ⊆ U)
    (R:zah (F:=Ambient 4) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (δ τ:ℝ) (q:ℕ) (b:zah (F:=ℝ) K) (v w:SM.Base):
    ContDiff ℝ ∞ (zh4 δ τ hF h K hKU R q b v w):=
  (zni τ (zfL τ (zfV hF) (h.zet hF) K hKU R q)
    (zfP δ τ hF h K hKU b) (zfP δ τ hF h K hKU b) v w).const_smul (δ⁻¹ ^ 2)
end RM
end SR
namespace SR
namespace JP
namespace Perturbation
namespace zau
open zae RM WE
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {s:ℝ≥0}
    (c:zau P ε G hG φ K τ s)
public def zuv (δ:ℝ) (q:ℕ) (b:zah (F:=ℝ) c.zbG):
    zah (F:=Tensor) c.zbG:=
  ⟨c.zw1 δ q b,
    contDiff_pi.mpr (fun k=>ZGv c.smoothMap c.zmd
      c.zbG (zgG c.e (zad K) c.supportChart) c.operator δ τ q b
      (zbV k) (zbW k)),
    fun y hy=>by
      ext k
      change δ⁻¹ ^ 2 * SM.zfx τ _ _ _ (zbV k) (zbW k) y=0
      rw [SM.Zfx τ c.zbG _ _ _ _ _ _ hy,mul_zero]⟩
public def zhk (δ:ℝ) (q:ℕ) (b:zah (F:=ℝ) c.zbG):
    zah (F:=Tensor) (zad K):=
  zqJ c.e c.smoothForward (zad K) c.supportChart (c.zuv δ q b)
lemma zMl (δ:ℝ) (q:ℕ) (b:zah (F:=ℝ) c.zbG)
    (x:SM.Base):
    c.zhk δ q b x=c.e.source.indicator
      (fun x=>zcS c.e x (c.zw1 δ q b (c.e x))) x:=rfl
end zau
end Perturbation
end JP
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace Perturbation
public def zhe {n:ℕ} {ι:Type*} [Fintype ι]
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (φ:ι→ Base→ ℝ) (H:ι→ Base→ Fin 4→ ℂ) (τ t:ℝ):
    SM.Base→ zae.Tensor:=
  RM.zfC τ (fun i=>zaB (φ i))
    (fun i=>zcM (H i)) + znK P ε G φ H τ t
public def zry {n:ℕ} {ι:Type*}
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (φ:ι→ Base→ ℝ) (H:ι→ Base→ Fin 4→ ℂ) (τ t:ℝ)
    (l:RM.zb4 ι):SM.Tensor:=
  RM.zeD τ (fun i=>zaB (φ i))
    (fun i=>zcM (H i)) l + zoQ P ε G φ H τ t l
end Perturbation
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace Perturbation
open zae
lemma zUi {K:Compacts Base}
    (H:zah (F:=Fin 4→ ℂ) K):
    tsupport (zcM H) ⊆ (zad K:Set SM.Base):=
  (zuV pI K H).tsupport_subset
end Perturbation
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
namespace Perturbation
namespace zau
open zae RM WE
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {s:ℝ≥0}
    (c:zau P ε G hG φ K τ s)
public def zeI (δ:ℝ) (q:ℕ) (b:zah (F:=ℝ) c.zbG):
    zah (F:=Tensor) K:=
  ⟨(fun x k=>zfo (P k) δ ε G φ (c.zed δ q b) τ 0 x),
    contDiff_pi.mpr (fun k=>zFd c.openU c.openO (c.smoothP k)
      hG c.smoothPhase c.mapsG K c.supportU (c.zed δ q b) δ ε τ 0),
    fun x hx=>by
      ext k
      exact image_eq_zero_of_notMem_tsupport (fun hz=>hx
        ((c.zed δ q b).tsupport_subset
          (zAt (P k) δ ε G c.smoothPhase
            (c.zed δ q b).contDiff τ 0 hz)))⟩
public def zh0 (δ:ℝ) (q:ℕ) (b:zah (F:=ℝ) c.zbG):
    zah (F:=Tensor) (zad K):=
  c.zhk δ q b + zuV pI K (c.zeI δ q b)
public def ZCW (b:zah (F:=ℝ) c.zbG):
    zah (F:=Tensor) c.zbG:=
  ⟨c.zLX b,
    contDiff_pi.mpr (fun k=>((b.contDiff.pow 2).mul contDiff_const).mul contDiff_const),
    fun x hx=>by
      ext k
      change b x ^ 2 * _ * _=0
      have hb:b x=(0:ℝ):=b.zero_on_compl hx
      simp only [hb,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul]⟩
public def zqo (b:zah (F:=ℝ) c.zbG):
    zah (F:=Tensor) (zad K):=
  zqJ c.e c.smoothForward (zad K) c.supportChart (c.ZCW b)
lemma ZFj {δ:ℝ} (hδ:δ≠ 0) (hτ:τ≠ 0) (q:ℕ)
    (b:zah (F:=ℝ) c.zbG) (x:SM.Base):
    zcz τ (zaB φ) (zcM (c.zed δ q b)) x=
      δ ^ 2 • (c.zqo b x + c.zhk δ q b x):=by
  by_cases hx:x∈ c.e.source
  · rw [c.ZHw hδ hτ q b hx]
    simp only [zqo,zBk,zMl,Set.indicator_of_mem hx]
    rfl
  · have hn:x ∉ tsupport (zcM (c.zed δ q b)):=
      fun hs=>hx (c.supportChart (zUi (c.zed δ q b) hs))
    have hz:=RM.Zcj (φ:=zaB φ) (ψ:=zaB φ)
      Filter.EventuallyEq.rfl (notMem_tsupport_iff_eventuallyEq.mp hn) τ
    rw [hz]
    change zcz τ (zaB φ) (fun _=>(0:SM.Ambient 4)) x=_
    rw [RM.zFx]
    simp only [zqo,zBk,zMl,
      Set.indicator_of_notMem hx,zero_add,smul_zero]
lemma Zn8 {δ:ℝ} (hδ:δ≠ 0) (hτ:τ≠ 0) (q:ℕ)
    (b:zah (F:=ℝ) c.zbG) (x:SM.Base):
    zcz τ (zaB φ) (zcM (c.zed δ q b)) x +
      (fun k=>zeK (P k) ε G φ (c.zed δ q b) τ 0
        (pI.symm x))=
      δ ^ 2 • (c.zqo b x + c.zh0 δ q b x):=by
  rw [c.ZFj hδ hτ q b x]
  funext k
  change δ ^ 2 * (_ + _) + _=δ ^ 2 * (_ + (_ +
    zfo (P k) δ ε G φ (c.zed δ q b) τ 0 (pI.symm x)))
  unfold zfo
  field_simp [hδ]
  ring
end zau
end Perturbation
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace RM
open SM WE zdV
open JP (zah zal zdl zdL)
lemma ZId (ψ u:Base→ ℝ):
    tsupport (zb0 ψ u) ⊆ tsupport ψ:=by
  apply closure_mono
  intro p hp
  by_contra hn
  have hψ:ψ p=0:=by simpa only [Function.mem_support,not_not] using hn
  exact hp (by simp only [zb0,hψ,zero_mul])
public def znp {U:Set Base} (hU:IsOpen U) (K:Compacts Base)
    (hKU:(K:Set Base) ⊆ U) (ψ:zah (F:=ℝ) K)
    (u:Base→ ℝ) (hu:ContDiffOn ℝ ∞ u U) (hpos: ∀ p∈ U,0 < u p):
    zah (F:=ℝ) K:=
  let hs:=(ZId ψ u).trans ψ.tsupport_subset
  ContDiffMapSupportedIn.of_support_subset
    (zoM hU (hs.trans hKU)
      (zy3 ψ.contDiff.contDiffOn hu hpos))
    (subset_closure.trans hs)
end RM
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
namespace Perturbation
namespace zau
open zae RM zdV WE zbx
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {s:ℝ≥0}
    (c:zau P ε G hG φ K τ s)
    {r ρ R:ℝ} {reference:SM.Base→ Tensor}
    (ψ:zah (F:=ℝ) c.zbG)
    (Q:SM.Base→ Tensor→L[ℝ] ℝ)
    (h:zdu c.e.source c.e.target s r ρ R reference c.realMap ψ Q c.e c.e.symm)
public def ziA (hρ:0 < ρ) (A:SM.Base→ Tensor):
    zah (F:=ℝ) c.zbG:=by
  classical
  exact if ha:ContDiffOn ℝ ∞ A c.e.source∧zaW c.e.source reference r A then
    znp h.domain.isOpen c.zbG
      (zgG c.e (zad K) c.supportChart) ψ (coefficient Q c.e.symm A)
      (zpU h.smoothQ h.smoothInv h.invInto ha.1)
      (fun _ hp=>hρ.trans_le (zoG h.invInto h.margin ha.2 hp).1)
    else 0
lemma zs7 (hρ:0 < ρ) {A:SM.Base→ Tensor}
    (hA:ContDiffOn ℝ ∞ A c.e.source) (hball:zaW c.e.source reference r A)
    (y:SM.Base):
    c.ziA ψ Q h hρ A y=zb0 ψ (coefficient Q c.e.symm A) y:=by
  classical
  simp only [ziA,dif_pos (show ContDiffOn ℝ ∞ A c.e.source∧
    zaW c.e.source reference r A from ⟨hA,hball⟩)]
  rfl
end zau
end Perturbation
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
namespace Perturbation
open zae RM WE zbx
public structure zbM {n:ℕ} {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {s:ℝ≥0} (c:zau P ε G hG φ K τ s)
    (r ρ R:ℝ) (reference:SM.Base→ Tensor) where
  cutoff:zah (F:=ℝ) c.zbG
  form:SM.Base→ Tensor→L[ℝ] ℝ
  localBounds:zdu c.e.source c.e.target s r ρ R reference c.realMap cutoff form c.e c.e.symm
  budgets:Budgets c.e.source c.e.target s c.realMap cutoff form c.e c.e.symm
  compactJets:Set LowJet
  compact:IsCompact compactJets
  subsetDomain:compactJets ⊆ c.O
  mapsJets:Set.MapsTo (lowJet G) c.U compactJets
  B:ℕ→ ℝ
  F:ℕ→ ℝ
  oneLEB: ∀ m,1≤ B m
  nonnegF: ∀ m,0≤ F m
  jetsBound: ∀ m,WB c.U s (m + zat P) (B m) (lowJet G)
  phaseBound: ∀ m v,WB c.U s (m + zat P) (F m)
    (fun x=>fderiv ℝ φ x (cvV v))
namespace zbM
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {s:ℝ≥0} {c:zau P ε G hG φ K τ s}
    {r ρ R:ℝ} {reference:SM.Base→ Tensor}
    (d:zbM c r ρ R reference)
public def amplitude (hρ:0 < ρ) (A:SM.Base→ Tensor):zah (F:=ℝ) c.zbG:=
  c.ziA d.cutoff d.form d.localBounds hρ A
public def mean (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (A:SM.Base→ Tensor):SM.Base→ Tensor:=
  c.zh0 δ q (d.amplitude hρ A)
public def leading (hρ:0 < ρ) (A:SM.Base→ Tensor):SM.Base→ Tensor:=
  c.zqo (d.amplitude hρ A)
public def zcj (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (A:SM.Base→ Tensor):
    zah (F:=Fin 4→ ℂ) K:=c.zed δ q (d.amplitude hρ A)
lemma ZYk (hρ:0 < ρ) {δ:ℝ} (hδ:δ≠ 0) (hτ:τ≠ 0) (q:ℕ)
    (A:SM.Base→ Tensor) (x:SM.Base):
    zcz τ (zaB φ) (zcM (d.zcj hρ δ q A)) x +
      (fun k=>zeK (P k) ε G φ (d.zcj hρ δ q A) τ 0
        (pI.symm x))=
      δ ^ 2 • (d.leading hρ A x + d.mean hρ δ q A x):=
  c.Zn8 hδ hτ q (d.amplitude hρ A) x
end zbM
end Perturbation
end JP
end SR
end
section
open TopologicalSpace Set
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Manifold Bundle zae WE
open JP JP.Perturbation
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zGW (i:A.centers):zah (F:=ℝ) (A.zan i):=
  ⟨A.zbk i,A.zjk i,by
    intro x hx
    by_cases hxt:x∈ (chart (i:M)).target
    · change (chart (i:M)).target.indicator
        (fun y=>A.weight i ((chart (i:M)).symm y)) x=0
      rw [indicator_of_mem hxt]
      by_contra hn
      exact hx ⟨(chart (i:M)).symm x,subset_tsupport (A.weight i) hn,(chart (i:M)).right_inv hxt⟩
    · exact indicator_of_notMem hxt _⟩
public def zer (i:A.centers):
    zah (F:=ℝ) (zad (A.zan i)):=
  zuV pI (A.zan i) (A.zGW i)
@[simp] lemma ZgN (i:A.centers) (x:SM.Base):
    A.zer i x=A.zaY i x:=rfl
public def zNm (i:A.centers)
    (e:OpenPartialHomeomorph SM.Base SM.Base)
    (he:ContDiffOn ℝ ∞ e.symm e.target)
    (hK:(zad (A.zan i):Set SM.Base) ⊆ e.source)
    (w:ℝ):zah (F:=ℝ) (SR.JP.zbv e (zad (A.zan i)) hK):=
  w⁻¹ • zla e he (zad (A.zan i)) hK (A.zer i)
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
variable {M V:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zw0 (i:A.centers) {p:M} (hp:p∈ (chart (i:M)).source)
    (h:pI (chart (i:M) p)∈
      (zad (A.zan i):Set SM.Base)):p∈ tsupport (A.weight i):=by
  obtain ⟨y,hy,he⟩:=h
  have hyEq:y=chart (i:M) p:=pI.injective he
  subst y
  obtain ⟨q,hq,hqp⟩:=hy
  have hqEq:q=p:=(chart (i:M)).injOn (A.weight_support i hq) hp hqp
  rwa [hqEq] at hq
lemma zOy (i:A.centers) (f:SM.Base→ V)
    (hf:tsupport f ⊆ (zad (A.zan i):Set SM.Base))
    {p:M} (hp:p∈ (chart (i:M)).source):
    restore (i:M) (A.outer i) (f ∘ pI) p=
      f (pI (chart (i:M) p)):=by
  rw [restore,indicator_of_mem hp]
  change A.outer i p • f (pI (chart (i:M) p))=_
  by_cases hz:f (pI (chart (i:M) p))=0
  · rw [hz,smul_zero]
  · rw [A.outer_one i p (A.zw0 i hp (hf (subset_tsupport f hz))),one_smul]
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Topology Manifold
namespace SR
namespace FS
open JP JP.Perturbation
variable {M V:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zqN (i:A.centers) (f:SM.Base→ V)
    (hf:tsupport f ⊆ (zad (A.zan i):Set SM.Base)):
    tsupport (restore (i:M) (A.outer i) (f ∘ pI)) ⊆
      tsupport (A.weight i):=by
  apply closure_minimal _ (isClosed_tsupport _)
  intro p hp
  by_cases hs:p∈ (chart (i:M)).source
  · apply A.zw0 i hs
    apply hf
    apply subset_tsupport f
    intro hz
    apply hp
    rw [A.zOy i f hf hs,hz]
  · exfalso
    apply hp
    simp only [restore,indicator_of_notMem hs]
lemma ZeK (i:A.centers) (f:SM.Base→ V)
    (hf:tsupport f ⊆ (zad (A.zan i):Set SM.Base))
    {p:M} (hp:p∈ (chart (i:M)).source)
    (hd:DifferentiableAt ℝ f (pI (chart (i:M) p))):
    mfderiv pM 𝓘(ℝ,V)
      (restore (i:M) (A.outer i) (f ∘ pI)) p=
    (fderiv ℝ f (pI (chart (i:M) p))).comp
      (pI.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (mfderiv pM 𝓘(ℝ,JP.Base) (chart (i:M)) p)):=by
  have he:restore (i:M) (A.outer i) (f ∘ pI)=ᶠ[𝓝 p]
      (f ∘ pI) ∘ chart (i:M):=by
    filter_upwards [(chart (i:M)).open_source.mem_nhds hp] with x hx
    exact A.zOy i f hf hx
  have hc:=((chart_smooth (i:M)) p hp).contMDiffAt
    ((chart (i:M)).open_source.mem_nhds hp)
  have hfc:DifferentiableAt ℝ (f ∘ pI) (chart (i:M) p):=
    hd.comp _ pI.differentiableAt
  rw [he.mfderiv_eq]
  change mfderiv pM 𝓘(ℝ,V) ((f ∘ pI) ∘ chart (i:M)) p=_
  rw [mfderiv_comp p hfc.mdifferentiableAt (hc.mdifferentiableAt (by simp))]
  rw [mfderiv_eq_fderiv]
  change (fderiv ℝ (f ∘ pI) (chart (i:M) p)).comp
    (mfderiv pM 𝓘(ℝ,JP.Base) (chart (i:M)) p)=_
  have heq:fderiv ℝ (f ∘ pI) (chart (i:M) p)=
      (fderiv ℝ f (pI (chart (i:M) p))).comp
        pI.toContinuousLinearEquiv.toContinuousLinearMap:=by
    exact (hd.hasFDerivAt.comp _ pI.toContinuousLinearEquiv.hasFDerivAt).fderiv
  rw [heq]
  exact ContinuousLinearMap.comp_assoc _ _ _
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
local instance XDt:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance XDq: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XDr: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XDu (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XDv (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
end FS
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold Bundle zae zai
local instance Xvx:NormedAddCommGroup TF:=inferInstance
local instance Xvy:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance Xvv: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zoo (i:A.centers) (u: ∀ p:M,CT p)
    {p:M} (hp:p∈ (chart (i:M)).source) (v w:Plane):
    A.zdm A.zap i u p v w=
      u p ((trivializationAt Plane (TangentSpace pM) (i:M)).symm p v)
        ((trivializationAt Plane (TangentSpace pM) (i:M)).symm p w):=by
  have ht:p∈ (trivializationAt Plane (TangentSpace pM) (i:M)).baseSet:=by
    simpa only [TangentBundle.trivializationAt_baseSet,chart_source] using hp
  unfold zdm
  rw [(A.zap i).continuousLinearMapAt_apply_of_mem ℝ (A.zb1 i hp)]
  unfold zap
  simp only [hom_trivializationAt_apply]
  rw [inCoordinates_apply_eq₂ ht ht (mem_univ p)]
  simp
lemma zPE (i:A.centers) (u: ∀ p:M,CT p)
    {p:M} (hp:p∈ (chart (i:M)).source) (v w:TangentSpace pM p):
    A.zdm A.zap i u p
      ((trivializationAt Plane (TangentSpace pM) (i:M)).continuousLinearMapAt ℝ p v)
      ((trivializationAt Plane (TangentSpace pM) (i:M)).continuousLinearMapAt ℝ p w)=
      u p v w:=by
  have ht:p∈ (trivializationAt Plane (TangentSpace pM) (i:M)).baseSet:=by
    simpa only [TangentBundle.trivializationAt_baseSet,chart_source] using hp
  rw [A.zoo i u hp]
  rw [← Trivialization.symmL_apply (R:=ℝ) _ ht,← Trivialization.symmL_apply (R:=ℝ) _ ht,
    Trivialization.symmL_continuousLinearMapAt _ ht,Trivialization.symmL_continuousLinearMapAt _ ht]
lemma zoq (i:A.centers) (f:JP.Base→ TF)
    {p:M} (hp:p∈ (chart (i:M)).source) (v w:TangentSpace pM p):
    A.zaL A.zap i f p v w=A.outer i p *
      f (chart (i:M) p)
        ((trivializationAt Plane (TangentSpace pM) (i:M)).continuousLinearMapAt ℝ p v)
        ((trivializationAt Plane (TangentSpace pM) (i:M)).continuousLinearMapAt ℝ p w):=by
  rw [← A.zPE i (A.zaL A.zap i f) hp]
  have hc:A.zdm A.zap i (A.zaL A.zap i f) p=
      A.outer i p • f (chart (i:M) p):=by
    change (A.zap i).continuousLinearMapAt ℝ p
      (A.outer i p • (A.zap i).symmL ℝ p (f (chart (i:M) p)))=_
    rw [map_smul,(A.zap i).continuousLinearMapAt_symmL (A.zb1 i hp)]
  rw [hc]
  rfl
lemma zze (i:A.centers) {p:M}
    (hp:p∈ (chart (i:M)).source):
    mfderiv pM 𝓘(ℝ,SM.Base) (ccV (i:M)) p=
      za9.toContinuousLinearMap.comp
        ((trivializationAt Plane (TangentSpace pM) (i:M)).continuousLinearMapAt ℝ p):=by
  have hp':p∈ (chartAt Plane (i:M)).source:=by simpa only [chart_source] using hp
  have hcs:ContMDiffOn pM pM ∞ (chartAt Plane (i:M))
      (chartAt Plane (i:M)).source:=contMDiffOn_chart
  have hc:=(hcs p hp').contMDiffAt ((chartAt Plane (i:M)).open_source.mem_nhds hp')
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hp']
  change mfderiv pM 𝓘(ℝ,SM.Base) (za9 ∘ chartAt Plane (i:M)) p=
    za9.toContinuousLinearMap.comp (mfderiv pM pM (chartAt Plane (i:M)) p)
  rw [mfderiv_comp p
    (((za9.contDiff (n:=(∞ :ℕ∞ω))).contMDiff.mdifferentiable (by simp)).mdifferentiableAt)
    (hc.mdifferentiableAt (by simp)),mfderiv_eq_fderiv,za9.fderiv]
  rfl
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace SR
variable {M V:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
public def zcy (F:M→ V) (p:M) (v w:TangentSpace pM p):ℝ:=
  inner ℝ (zbB F p v) (zbB F p w)
public def zg3 (F U:M→ V) (p:M) (v w:TangentSpace pM p):ℝ:=
  inner ℝ (zbB F p v) (zbB U p w) +
  inner ℝ (zbB U p v) (zbB F p w)
lemma zPi {F U:M→ V} {p:M}
    (hF:MDifferentiableAt pM 𝓘(ℝ,V) F p)
    (hU:MDifferentiableAt pM 𝓘(ℝ,V) U p):
    zbB (F+U) p=zbB F p + zbB U p:=
  mfderiv_add hF hU
lemma ZBi {F U:M→ V} {p:M}
    (hF:MDifferentiableAt pM 𝓘(ℝ,V) F p)
    (hU:MDifferentiableAt pM 𝓘(ℝ,V) U p) (v w:TangentSpace pM p):
    zcy (F+U) p v w - zcy F p v w=
      zg3 F U p v w + zcy U p v w:=by
  unfold zcy zg3
  rw [zPi hF hU]
  simp only [add_apply,inner_add_left,inner_add_right]
  ring
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Topology Manifold BigOperators
namespace SR
open FS JP
lemma zGY
    {M V:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (F:M→ V) {p:M}
    (hp:p ∉ tsupport F):zbB F p=0:=by
  have he:F=ᶠ[𝓝 p] (fun _=>(0:V)):=notMem_tsupport_iff_eventuallyEq.mp hp
  unfold zbB
  rw [he.mfderiv_eq,mfderiv_const]
  ext v; rfl
lemma zzv (f:SM.Base→ Space)
    {y:SM.Base} (hf:DifferentiableAt ℝ f y) (v w:SM.Base):
    zae.evaluate (RM.za7 (sC ∘ f) y) v w=
      inner ℝ (fderiv ℝ f y v) (fderiv ℝ f y w):=by
  rw [RM.zKO]
  simp only [RM.zaq,SM.zaa]
  rw [(sC.hasFDerivAt.comp y hf.hasFDerivAt).fderiv]
  exact zeQ _ _
namespace FS
namespace SmoothingAtlas
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
variable (A:SmoothingAtlas M)
lemma ZPj (i:A.centers) (f:SM.Base→ Space)
    (hf:tsupport f ⊆ (Perturbation.zad (A.zan i):Set SM.Base))
    {p:M} (hp:p∈ (chart (i:M)).source)
    (hd:DifferentiableAt ℝ f (pI (chart (i:M) p)))
    (v w:TangentSpace pM p):
    zcy (restore (i:M) (A.outer i) (f ∘ pI)) p v w=
      zae.evaluate
        (RM.za7 (sC ∘ f)
          (pI (chart (i:M) p)))
        (pI (zbB (chart (i:M)) p v))
        (pI (zbB (chart (i:M)) p w)):=by
  rw [zzv f hd]
  unfold zcy
  have he:=A.ZeK i f hf hp hd
  change zbB (restore (i:M) (A.outer i) (f ∘ pI)) p=_ at he
  rw [he]
  rfl
lemma ZPi (i:A.centers) (f:SM.Base→ Space)
    (hf:tsupport f ⊆ (Perturbation.zad (A.zan i):Set SM.Base))
    {p:M} (hp:p ∉ tsupport (A.weight i)) (v w:TangentSpace pM p):
    zcy (restore (i:M) (A.outer i) (f ∘ pI)) p v w=0:=by
  have hzero:=zGY
    (restore (i:M) (A.outer i) (f ∘ pI))
    (fun h=>hp (A.zqN i f hf h))
  simp only [zcy,hzero,zero_apply,inner_zero_right]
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
local instance (p:M):NormedAddCommGroup (TangentSpace pM p):=
  inferInstanceAs (NormedAddCommGroup Plane)
local instance (p:M):NormedSpace ℝ (TangentSpace pM p):=
  inferInstanceAs (NormedSpace ℝ Plane)
local instance XsZ: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
public def zbN (F U:M→ Space) (p:M):CT p:=
  zmZ F U p + zmZ U F p
lemma zEz (F:M→ Space) (p:M) (v w:TangentSpace pM p):
    zaA F p v w=zcy F p v w:=rfl
lemma zwI {F U:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hU:ContMDiff pM sM ∞ U):
    zaA (F+U)=zaA F + zbN F U + zaA U:=by
  funext p
  ext v w
  have h:=ZBi ((hF p).mdifferentiableAt (by simp))
    ((hU p).mdifferentiableAt (by simp)) v w
  change zcy (F+U) p v w=zcy F p v w +
    zg3 F U p v w + zcy U p v w
  linarith
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP JP.Perturbation
local instance XC3:NormedAddCommGroup TF:=inferInstance
local instance XC4:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XC1: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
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
lemma zFH (i:A.centers) {p:M} (hp:p∈ (chart (i:M)).source):
    pI.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (zbB (chart (i:M)) p)=
      za9.toContinuousLinearMap.comp
        ((trivializationAt Plane (TangentSpace pM) (i:M)).continuousLinearMapAt ℝ p):=by
  have hc:=((chart_smooth (i:M)) p hp).contMDiffAt
    ((chart (i:M)).open_source.mem_nhds hp)
  have he:(pI:JP.Base→ SM.Base) ∘ chart (i:M)=
      ccV (i:M):=by
    funext x
    rfl
  have hd:=mfderiv_comp p
    ((pI.contDiff (n:=(∞ :ℕ∞ω))).contMDiff.mdifferentiable (by simp)).mdifferentiableAt
    (hc.mdifferentiableAt (by simp))
  rw [he,mfderiv_eq_fderiv] at hd
  change zbB (ccV (i:M)) p=
    (fderiv ℝ pI (chart (i:M) p)).comp
      (zbB (chart (i:M)) p) at hd
  have hi:fderiv ℝ (pI:JP.Base→ SM.Base)
      (chart (i:M) p)=pI.toContinuousLinearEquiv.toContinuousLinearMap:=
    pI.toContinuousLinearEquiv.hasFDerivAt.fderiv
  rw [hi] at hd
  exact hd.symm.trans (A.zze i hp)
lemma zOA (i:A.centers) (f:SM.Base→ Space)
    (hf:ContDiff ℝ ∞ f)
    (hsp:tsupport f ⊆ (zad (A.zan i):Set SM.Base)):
    zaA (restore (i:M) (A.outer i) (f ∘ pI))=
      A.zaL A.zap i (fun y=>
        zaU (RM.za7 (sC ∘ f) (pI y))):=by
  funext p
  ext v w
  by_cases hp:p∈ (chart (i:M)).source
  · rw [zEz,A.ZPj i f hsp hp
      (hf.differentiable (by simp) _),A.zoq i _ hp,
      zlY]
    have hd:=A.zFH i hp
    have hv:=congrArg (fun L=>L v) hd
    have hw:=congrArg (fun L=>L w) hd
    change pI (zbB (chart (i:M)) p v)=_ at hv
    change pI (zbB (chart (i:M)) p w)=_ at hw
    simp only [ContinuousLinearMap.comp_apply] at hv hw
    rw [hv,hw]
    by_cases hs:p∈ tsupport (A.weight i)
    · rw [A.outer_one i p hs,one_mul]
      rfl
    · have hn:pI (chart (i:M) p) ∉ tsupport f:=by
        intro hh
        exact hs (A.zw0 i hp (hsp hh))
      simp only [zzv f (hf.differentiable (by simp) _),
        fderiv_of_notMem_tsupport ℝ hn,zero_apply,inner_zero_right,mul_zero]
  · have hs:p ∉ tsupport (A.weight i):=fun h=>hp (A.weight_support i h)
    rw [zEz,A.ZPi i f hsp hs]
    have ho:A.outer i p=0:=image_eq_zero_of_notMem_tsupport
      (fun h=>hp (A.outer_support i h))
    simp only [zaL,ho,zero_smul,zero_apply]
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP JP.Perturbation
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xa6: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zH8 (f:A.centers→ SM.Base→ Space): ∀ p:M,CT p:=by
  classical
  exact fun p=> ∑ i:A.centers,∑ j∈ Finset.univ.erase i,
    zmZ (restore (i:M) (A.outer i) (f i ∘ pI))
      (restore (j:M) (A.outer j) (f j ∘ pI)) p
end SmoothingAtlas
end FS
end SR
end
section
open Set
open scoped ContDiff Topology
namespace SR
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma zLR {χ:E→ ℝ} (hχ:Continuous χ)
    {U:Set E} (hU:IsOpen U) (hK:tsupport χ ⊆ U)
    {f g:E→ F} (hf:ContDiffOn ℝ ∞ f U) (hg:ContDiffOn ℝ ∞ g U)
    (he:EqOn f g (tsupport χ)) (m:ℕ):
    EqOn (iteratedFDeriv ℝ m f) (iteratedFDeriv ℝ m g) (tsupport χ):=by
  have hfc:ContinuousOn (iteratedFDeriv ℝ m f) U:=by
    apply (hf.continuousOn_iteratedFDerivWithin (WithTop.coe_le_coe.mpr le_top) hU.uniqueDiffOn).congr
    intro x hx
    exact (iteratedFDerivWithin_of_isOpen m hU hx).symm
  have hgc:ContinuousOn (iteratedFDeriv ℝ m g) U:=by
    apply (hg.continuousOn_iteratedFDerivWithin (WithTop.coe_le_coe.mpr le_top) hU.uniqueDiffOn).congr
    intro x hx
    exact (iteratedFDerivWithin_of_isOpen m hU hx).symm
  have ho:EqOn (iteratedFDeriv ℝ m f) (iteratedFDeriv ℝ m g) (Function.support χ):=by
    intro x hx
    have hh:f=ᶠ[𝓝 x] g:=by
      filter_upwards [hχ.isOpen_support.mem_nhds hx] with y hy
      exact he (subset_tsupport χ hy)
    exact (hh.iteratedFDeriv ℝ m).self_of_nhds
  exact ho.of_subset_closure (hfc.mono hK) (hgc.mono hK) subset_closure Subset.rfl
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP
variable {M V:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zlN (i:A.centers):
    tsupport (A.zbk i)=(A.zan i:Set JP.Base):=by
  apply Subset.antisymm (A.zGW i).tsupport_subset
  rintro x ⟨p,hp,rfl⟩
  have hc:ContinuousAt (chart (i:M)) p:=
    ((chart (i:M)).continuousOn p (A.weight_support i hp)).continuousAt
      ((chart (i:M)).open_source.mem_nhds (A.weight_support i hp))
  have hh:=mem_closure_image hc hp
  apply closure_mono _ hh
  rintro y ⟨q,hq,rfl⟩
  change A.weight i q≠ 0 at hq
  have hs:=A.weight_support i (subset_tsupport (A.weight i) hq)
  change A.zbk i (chart (i:M) q)≠ 0
  simpa only [zbk,indicator_of_mem ((chart (i:M)).map_source hs),
    (chart (i:M)).left_inv hs] using hq
lemma zcx (i:A.centers) {F:M→ V}
    (hF:ContMDiff pM 𝓘(ℝ,V) ∞ F):ContDiff ℝ ∞ (A.zay i F):=
  zdf (i:M) (A.outer_smooth i) (A.outer_support i) hF
lemma zbl (i:A.centers) {F:M→ V}
    (hF:ContMDiff pM 𝓘(ℝ,V) ∞ F):ContDiff ℝ ∞ (A.zab i F):=
  (A.zcx i hF).comp pI.symm.contDiff
lemma zB2 (i:A.centers) (F:M→ V)
    {x:JP.Base} (hx:x∈ (A.zan i:Set JP.Base)):
    A.zay i F x=F ((chart (i:M)).symm x):=by
  obtain ⟨p,hp,rfl⟩:=hx
  rw [zay,zsh _ _ _ (A.weight_support i hp),A.outer_one i p hp,
    (chart (i:M)).left_inv (A.weight_support i hp),one_pow,one_smul]
lemma ZWY (i:A.centers) {F:M→ V}
    (hF:ContMDiff pM 𝓘(ℝ,V) ∞ F) (m:ℕ)
    {x:JP.Base} (hx:x∈ (A.zan i:Set JP.Base)):
    iteratedFDeriv ℝ m (A.zay i F) x=
      iteratedFDeriv ℝ m (F ∘ (chart (i:M)).symm) x:=by
  have hk:tsupport (A.zbk i) ⊆ (chart (i:M)).target:=by
    rw [A.zlN]
    rintro y ⟨p,hp,rfl⟩
    exact (chart (i:M)).map_source (A.weight_support i hp)
  have hg:ContDiffOn ℝ ∞ (F ∘ (chart (i:M)).symm) (chart (i:M)).target:=
    (hF.comp_contMDiffOn (zd1 (i:M))).contDiffOn
  apply zLR (A.zjk i).continuous
    (chart (i:M)).open_target hk (A.zcx i hF).contDiffOn hg
    (fun y hy=>A.zB2 i F (A.zlN i ▸ hy)) m
  rwa [A.zlN]
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP WE
variable {M V:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma ZDI (i j:A.centers) (f:JP.Base→ V):
    localize (i:M) (A.outer i) (restore (j:M) (A.outer j) f)=
      fun x=>localize (i:M) (A.outer i) (A.outer j) x •
        f (transition (i:M) (j:M) x):=by
  funext x
  by_cases hi:x∈ (chart (i:M)).target
  · by_cases hj:(chart (i:M)).symm x∈ (chart (j:M)).source
    · simp only [localize,restore,indicator_of_mem hi,indicator_of_mem hj]
      rw [smul_smul]
      rfl
    · have hz:A.outer j ((chart (i:M)).symm x)=0:=
        image_eq_zero_of_notMem_tsupport (fun h=>hj (A.outer_support j h))
      simp only [localize,restore,indicator_of_mem hi,indicator_of_notMem hj,hz,smul_zero,zero_smul]
  · simp only [localize,indicator_of_notMem hi,zero_smul]
lemma zES (i j:A.centers) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (f:JP.Base→ V) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContDiff ℝ ∞ f→
      WE.WB univ s m C f→
      WE.WB univ s m (D*C)
        (localize (i:M) (A.outer i) (restore (j:M) (A.outer j) f)):=by
  let K:=(chart (i:M)) '' (tsupport (A.outer i) ∩ tsupport (A.outer j))
  have hK:IsCompact K:=
    ((isClosed_tsupport _).inter (isClosed_tsupport _)).isCompact.image_of_continuousOn
      ((chart (i:M)).continuousOn.mono (fun _ h=>A.outer_support i h.1))
  have hKO:K ⊆ (transition (i:M) (j:M)).source:=by
    rintro x ⟨p,hp,rfl⟩
    refine ⟨(chart (i:M)).map_source (A.outer_support i hp.1),?_⟩
    change (chart (i:M)).symm (chart (i:M) p)∈ (chart (j:M)).source
    rw [(chart (i:M)).left_inv (A.outer_support i hp.1)]
    exact A.outer_support j hp.2
  obtain ⟨D,hD,hd⟩:=zC3 (V:=V)
    (transition (i:M) (j:M)).open_source hK hKO
    (zdf (i:M) (A.outer_smooth i) (A.outer_support i) (A.outer_smooth j))
    (zsi (i:M) (A.outer_support i) (A.outer j))
    (zjd (i:M) (j:M)) m
  refine ⟨D,hD,?_⟩
  intro f s C hs hs1 hC hf hb
  rw [A.ZDI]
  exact hd f s C hs hs1 hC hf hb
lemma zrb (i:A.centers) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (F:M→ V) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContMDiff pM 𝓘(ℝ,V) ∞ F→
      A.WB s m C F→
      WE.WB univ s m (D*C) (A.zay i F):=by
  classical
  choose D hD hd using fun j:A.centers=>A.zES (V:=V) i j m
  refine ⟨∑ j:A.centers,D j,Finset.sum_nonneg (fun j _=>hD j),?_⟩
  intro F s C hs hs1 hC hF hb
  have he:A.zay i F=fun x=> ∑ j:A.centers,
      localize (i:M) (A.outer i)
        (restore (j:M) (A.outer j) (localize (j:M) (A.weight j) F)) x:=by
    unfold zay
    conv_lhs=>rw [← A.zGT F]
    exact zul Finset.univ _ _ _
  rw [he,Finset.sum_mul]
  apply WE.WB.finset_sum uniqueDiffOn_univ hs.le
  · intro j _
    exact (zdf (i:M) (A.outer_smooth i) (A.outer_support i)
      (ze2 (j:M) (A.outer_smooth j) (A.outer_support j)
        (zdf (j:M) (A.weight_smooth j) (A.weight_support j) hF))).contDiffOn
  · intro j _
    exact hd j _ s C hs hs1 hC
      (zdf (j:M) (A.weight_smooth j) (A.weight_support j) hF) (hb j)
lemma ziW (i:A.centers) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (F:M→ V) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContMDiff pM 𝓘(ℝ,V) ∞ F→
      A.WB s m C F→
      WE.WB univ s m (D*C) (A.zab i F):=by
  obtain ⟨D,hD,hd⟩:=A.zrb (V:=V) i m
  refine ⟨D,hD,?_⟩
  intro F s C hs hs1 hC hF hb
  exact zeF pI.symm
    (A.zcx i hF) (hd F s C hs hs1 hC hF hb)
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP
variable {M V:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zHE (i:A.centers) {F:M→ V}
    (hF:ContMDiff pM 𝓘(ℝ,V) ∞ F)
    {x:JP.Base} (hx:x∈ (A.zan i:Set JP.Base)):
    fderiv ℝ (A.zay i F) x=fderiv ℝ (F ∘ (chart (i:M)).symm) x:=by
  ext v
  have hh:=congrArg (fun T=>T (fun _:Fin 1=>v)) (A.ZWY i hF 1 hx)
  simpa only [iteratedFDeriv_one_apply] using hh
lemma zHD (i:A.centers) {F:M→ V}
    (hF:ContMDiff pM 𝓘(ℝ,V) ∞ F) {p:M} (hp:p∈ tsupport (A.weight i)):
    zbB F p=(fderiv ℝ (A.zay i F) (chart (i:M) p)).comp
      (zbB (chart (i:M)) p):=by
  have hs:=A.weight_support i hp
  have hx:=(chart (i:M)).map_source hs
  have hc:=((chart_smooth (i:M)) p hs).contMDiffAt
    ((chart (i:M)).open_source.mem_nhds hs)
  have hi:DifferentiableAt ℝ (F ∘ (chart (i:M)).symm) (chart (i:M) p):=
    (((hF.comp_contMDiffOn (zd1 (i:M))).contDiffOn).contDiffAt
      ((chart (i:M)).open_target.mem_nhds hx)).differentiableAt (by simp)
  rw [A.zHE i hF ⟨p,hp,rfl⟩]
  have he:F=ᶠ[𝓝 p] (F ∘ (chart (i:M)).symm) ∘ chart (i:M):=by
    filter_upwards [(chart (i:M)).open_source.mem_nhds hs] with q hq
    simp only [Function.comp_apply,(chart (i:M)).left_inv hq]
  unfold zbB
  rw [he.mfderiv_eq]
  change zbB ((F ∘ (chart (i:M)).symm) ∘ chart (i:M)) p=_
  have hm:=mfderiv_comp p hi.mdifferentiableAt (hc.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hm
  exact hm
lemma ZW2 (i:A.centers) {F:M→ V}
    (hF:ContMDiff pM 𝓘(ℝ,V) ∞ F) (x:JP.Base):
    (fderiv ℝ (A.zab i F) (pI x)).comp
      pI.toContinuousLinearEquiv.toContinuousLinearMap=
        fderiv ℝ (A.zay i F) x:=by
  have hh:=(((A.zcx i hF).differentiable (by simp)
    (pI.symm (pI x))).hasFDerivAt.comp (pI x)
      pI.symm.toContinuousLinearEquiv.hasFDerivAt).fderiv
  simp only [LinearIsometryEquiv.symm_apply_apply] at hh
  change fderiv ℝ (A.zab i F) (pI x)=_ at hh
  rw [hh]
  ext v
  simp only [ContinuousLinearMap.comp_apply,LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe,LinearIsometryEquiv.symm_apply_apply]
lemma zB3 (i:A.centers) {F:M→ V}
    (hF:ContMDiff pM 𝓘(ℝ,V) ∞ F) {p:M} (hp:p∈ tsupport (A.weight i)):
    zbB F p=
      (fderiv ℝ (A.zab i F) (pI (chart (i:M) p))).comp
        (pI.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (zbB (chart (i:M)) p)):=by
  rw [← ContinuousLinearMap.comp_assoc,A.ZW2 i hF]
  exact A.zHD i hF hp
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
local instance Xsv:NormedAddCommGroup TF:=inferInstance
local instance Xsw:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xsn: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zsp {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F):
    A.zba (fun i y=>(A.zaY i y)^2 •
      RM.za7 (sC ∘ A.zab i F) y)=zaA F:=by
  funext p
  have he (i:A.centers):
      A.zaL A.zap i (fun y=>
        zaU ((A.zaY i (pI y))^2 •
          RM.za7 (sC ∘ A.zab i F)
            (pI y))) p=(A.weight i p)^2 • zaA F p:=by
    ext v w
    by_cases hp:p∈ (chart (i:M)).source
    · rw [A.zoq i _ hp]
      have hwgt:A.zaY i (pI (chart (i:M) p))=A.weight i p:=by
        simp only [zaY,Function.comp_apply,LinearIsometryEquiv.symm_apply_apply,
          zbk,indicator_of_mem ((chart (i:M)).map_source hp),
          (chart (i:M)).left_inv hp]
      rw [hwgt,map_smul]
      change A.outer i p * ((A.weight i p)^2 * _)=(A.weight i p)^2 * _
      by_cases hw:A.weight i p=0
      · simp only [hw,zero_pow (by decide:2≠ 0),zero_mul,mul_zero]
      · have hsp:=subset_tsupport (A.weight i) hw
        rw [A.outer_one i p hsp,one_mul]
        congr 1
        change zaU
          (RM.za7 (sC ∘ A.zab i F)
            (pI (chart (i:M) p)))
          ((trivializationAt Plane (TangentSpace pM) (i:M)).continuousLinearMapAt ℝ p v)
          ((trivializationAt Plane (TangentSpace pM) (i:M)).continuousLinearMapAt ℝ p w)=
          zcy F p v w
        rw [zlY]
        have hd:=A.zB3 i hF hsp
        rw [A.zFH i hp] at hd
        have hv:=congrArg (fun L=>L v) hd
        have hw':=congrArg (fun L=>L w) hd
        simp only [ContinuousLinearMap.comp_apply] at hv hw'
        rw [zzv (A.zab i F)
          ((A.zbl i hF).differentiable (by simp) _)]
        exact congrArg₂ (inner ℝ) hv.symm hw'.symm
    · have ho:A.outer i p=0:=image_eq_zero_of_notMem_tsupport
        (fun h=>hp (A.outer_support i h))
      have hw:A.weight i p=0:=image_eq_zero_of_notMem_tsupport
        (fun h=>hp (A.weight_support i h))
      simp only [zaL,ho,hw,zero_pow (by decide:2≠ 0),zero_smul,zero_apply]
  change (∑ i:A.centers,A.zaL A.zap i _ p)=_
  simp_rw [he]
  rw [← Finset.sum_smul,A.partition,one_smul]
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xqu (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma ZiE {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (i:A.centers) (F G:M→ V):
    A.zab i (F+G)=A.zab i F + A.zab i G:=by
  funext x
  by_cases hx:pI.symm x∈ (chart (i:M)).target <;>
    simp [zab,zay,localize,hx,smul_add]
lemma zz9 {F G:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hG:ContMDiff pM sM ∞ G):
    A.zba (fun i y=>(A.zaY i y)^2 •
      RM.zbA (sC ∘ A.zab i F)
        (sC ∘ A.zab i G) y)=zbN F G:=by
  have he:=A.zsp (hF.add hG)
  rw [zwI hF hG] at he
  have hlocal:(fun i y=>(A.zaY i y)^2 •
      RM.za7 (sC ∘ A.zab i (F+G)) y)=
      (fun i y=>(A.zaY i y)^2 •
        RM.za7 (sC ∘ A.zab i F) y) +
      (fun i y=>(A.zaY i y)^2 •
        RM.zbA (sC ∘ A.zab i F)
          (sC ∘ A.zab i G) y) +
      (fun i y=>(A.zaY i y)^2 •
        RM.za7 (sC ∘ A.zab i G) y):=by
    funext i y
    rw [A.ZiE]
    have hc:sC ∘ (A.zab i F + A.zab i G)=
        fun x=>(sC ∘ A.zab i F) x +
          (sC ∘ A.zab i G) x:=by
      funext x
      exact map_add sC _ _
    rw [hc,RM.zqI
      ((sC.contDiff.comp (A.zbl i hF)).differentiable (by simp) y)
      ((sC.contDiff.comp (A.zbl i hG)).differentiable (by simp) y)]
    simp only [smul_add,Pi.add_apply]
  rw [hlocal,A.zh9,A.zh9,
    A.zsp hF,A.zsp hG] at he
  exact add_left_cancel (add_right_cancel he)
end SmoothingAtlas
end FS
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
lemma zAU (i:A.centers) (m:ℕ):
    ∃ C:ℝ,0≤ C∧ ∀ s:ℝ,0 < s→ s≤ 1→
      WE.WB univ s m C (fun x=>(A.zaY i x)^2):=by
  let C:=zal (zad (A.zan i)) 1 m
    (A.zer i)
  have hC:0≤ C:=apply_nonneg _ _
  refine ⟨2^m*C*C,by positivity,?_⟩
  intro s hs hs1
  have hb:WE.WB univ s m C (A.zaY i):=
    (zdl 1 m (A.zer i)).zdg hs.le hs1
  have hh:=hb.mul_real uniqueDiffOn_univ hs.le hC hC
    (A.zjy i).contDiffOn (A.zjy i).contDiffOn hb
  simpa only [pow_two] using hh
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP JP.Perturbation zae WE
local instance Xrw:NormedAddCommGroup TF:=inferInstance
local instance Xrx:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xru: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xrv: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
include A
lemma zgL {F:M→ Space} (hF:ContMDiff pM sM ∞ F):
    ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (zaA F p)):=by
  rw [← A.zsp hF]
  apply A.zmn
  intro i
  apply ((A.zjy i).pow 2).smul
  exact contDiffOn_univ.mp (RM.zlg isOpen_univ
    (sC.contDiff.comp (A.zbl i hF)).contDiffOn)
lemma zn7 {F G:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hG:ContMDiff pM sM ∞ G):
    ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (zbN F G p)):=by
  rw [← A.zz9 hF hG]
  apply A.zmn
  intro i
  apply ((A.zjy i).pow 2).smul
  exact contDiffOn_univ.mp (RM.zgJ isOpen_univ
    (sC.contDiff.comp (A.zbl i hF)).contDiffOn
    (sC.contDiff.comp (A.zbl i hG)).contDiffOn)
lemma zia {T S: ∀ p:M,CT p}
    (hT:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (T p)))
    (hS:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (S p)))
    {s C D:ℝ} {m:ℕ} (hs:0≤ s)
    (hbT:A.TW s m C T) (hbS:A.TW s m D S):
    A.TW s m (C+D) (T+S):=by
  intro i
  change WE.WB univ s m (C+D) (A.zcd A.zap i (T+S))
  rw [A.zIt]
  exact (hbT i).add uniqueDiffOn_univ hs
    (A.zgW A.zap A.zb1 i hT).contDiffOn
    (A.zgW A.zap A.zb1 i hS).contDiffOn (hbS i)
end SmoothingAtlas
end FS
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
end RM
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace WE
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma zeX {V Ω K:Set E}
    (hV:IsOpen V) (hΩ:IsOpen Ω) (hK:IsCompact K)
    (hVK:V ⊆ K) (hKΩ:K ⊆ Ω) {f:E→ F}
    (hf:ContDiffOn ℝ ∞ f Ω) (m:ℕ):
    ∃ C:ℝ,1≤ C∧ ∀ s:ℝ,0≤ s→ s≤ 1→ WB V s m C f:=by
  obtain ⟨C,hC,hb⟩:=zjm hΩ.uniqueDiffOn hK hKΩ hf m
  refine ⟨C,hC,?_⟩
  intro s hs hs1 j hj x hx
  rw [iteratedFDerivWithin_of_isOpen j hV hx]
  have hh:=hb j hj x (hVK hx)
  rw [iteratedFDerivWithin_of_isOpen j hΩ (hKΩ (hVK hx))] at hh
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hs hs1)).trans hh
end WE
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace SM
open RM WE
public def zCm:Set (TwoJet 4):=
  {J | gramDet (J 0) (J 1)≠ 0∧
    zf0 (J 0) (J 1) (J 4) ⬝ᵥ zf0 (J 0) (J 1) (J 4)≠ 0}
lemma zQ4:LowJet.Domain zCm:=by
  refine ⟨?_,fun _ h=>h.1,fun _ h=>h.2⟩
  apply isOpen_iff_mem_nhds.mpr
  intro J hJ
  have hs (i:Fin 5):ContDiffAt ℝ ∞ (fun K:TwoJet 4=>K i) J:=
    (ContinuousLinearMap.proj i:TwoJet 4→L[ℝ] Ambient 4).contDiff.contDiffAt
  have hd:=LowJet.zv2 (hs 0) (hs 1)
  have hn:=LowJet.zv3 (hs 0) (hs 1) (hs 4) hJ.1
  exact (hd.continuousAt.eventually_ne hJ.1).and
    ((LowJet.zd2 hn hn).continuousAt.eventually_ne hJ.2)
public def zjo:zeL→L[ℝ] TwoJet 4:=
  ContinuousLinearMap.pi fun i=>(zlQ 4).comp (ContinuousLinearMap.proj i)
lemma zTu {J:zeL}
    (hD:NF.gramDet (J 0) (J 1)≠ 0)
    (hB:zaQ (J 0) (J 1) (J 4)≠ 0):
    zjo J∈ zCm:=by
  constructor
  · change gramDet (complexify (J 0)) (complexify (J 1))≠ 0
    rw [zrA]
    exact Complex.ofReal_ne_zero.mpr hD
  · change zf0 (complexify (J 0)) (complexify (J 1)) (complexify (J 4)) ⬝ᵥ
      zf0 (complexify (J 0)) (complexify (J 1)) (complexify (J 4))≠ 0
    rw [← ztB,znG]
    exact Complex.ofReal_ne_zero.mpr ((dotProduct_self_eq_zero).not.mpr hB)
lemma zHx {F:RField 4} (hF:ContDiff ℝ ∞ F):
    twoJet (fun p=>complexify (F p))=zjo ∘ zbY F:=by
  have hfirst (v:Base):zaa v (fun p=>complexify (F p))=
      fun p=>complexify (zaa v F p):=by
    funext p
    exact znJ (hF.differentiable (by simp) p) v
  have hsecond (v w:Base):zaa v (fun p=>complexify (zaa w F p))=
      fun p=>complexify (zaa v (zaa w F) p):=by
    funext p
    exact znJ ((zbK hF w).differentiable (by simp) p) v
  funext p i
  fin_cases i
  · change zaa dx (fun p=>complexify (F p)) p=complexify (zaa dx F p)
    exact congrFun (hfirst dx) p
  · change zaa dy (fun p=>complexify (F p)) p=complexify (zaa dy F p)
    exact congrFun (hfirst dy) p
  · change zaa dx (zaa dx (fun p=>complexify (F p))) p=
      complexify (zaa dx (zaa dx F) p)
    rw [hfirst dx]
    exact congrFun (hsecond dx dx) p
  · change zaa dx (zaa dy (fun p=>complexify (F p))) p=
      complexify (zaa dx (zaa dy F) p)
    rw [hfirst dy]
    exact congrFun (hsecond dx dy) p
  · change zaa dy (zaa dy (fun p=>complexify (F p))) p=
      complexify (zaa dy (zaa dy F) p)
    rw [hfirst dy]
    exact congrFun (hsecond dy dy) p
end SM
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP WE
variable {M V:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma zFP {f:SM.Base→ V} (hf:ContDiff ℝ ∞ f)
    {s C:ℝ} {m:ℕ} (hs:0 < s) (hC:0≤ C)
    (hb: ∀ j≤ m+1,WE.WB univ 1 j (C/s^(j-1)) f)
    (v:SM.Base) (hv:‖v‖ ≤ 1):
    WE.WB univ s m C (SM.zaa v f):=by
  intro j hj x _
  have hh:=((hb (j+1) (by omega)).directional isOpen_univ zero_lt_one hf.contDiffOn v) j le_rfl x (mem_univ x)
  simp only [one_pow,one_mul,div_one,Nat.add_sub_cancel] at hh
  calc
    _≤ s^j*(‖v‖*(C/s^j)):=mul_le_mul_of_nonneg_left hh (pow_nonneg hs.le _)
    _=‖v‖*C:=by field_simp
    _≤ C:=mul_le_of_le_one_left hC hv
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
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR
namespace JP
namespace Perturbation
open zae RM WE zbx
variable {n:ℕ} {ι:Type*} [Fintype ι]
    {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:ι→ Base→ ℝ}
    {K:ι→ Compacts Base} {s:ℝ≥0}
    {c: ∀ i,zau P ε G hG (φ i) (K i) τ s}
    {r ρ R:ℝ} {reference:SM.Base→ Tensor}
    (d: ∀ i,zbM (c i) r ρ R reference)
public def zez (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (A:SM.Base→ Tensor):
    SM.Base→ Tensor:=fun x=> ∑ i,(d i).mean hρ δ q A x
public def zlb (hρ:0 < ρ) (A:SM.Base→ Tensor):
    SM.Base→ Tensor:=fun x=> ∑ i,(d i).leading hρ A x
lemma zIK (hρ:0 < ρ) {δ:ℝ}
    (hδ:δ≠ 0) (hτ:τ≠ 0) (q:ℕ) (A:SM.Base→ Tensor):
    zhe P ε G φ (fun i=>(d i).zcj hρ δ q A) τ 0=
      δ ^ 2 • (zlb d hρ A + zez d hρ δ q A):=by
  funext x k
  simp only [zhe,zfC,znK,Pi.add_apply,
    Finset.sum_apply]
  change (∑ i,zcz τ (zaB (φ i))
      (zcM ((d i).zcj hρ δ q A)) x k) +
      (∑ i,zeK (P k) ε G (φ i) ((d i).zcj hρ δ q A) τ 0
        (pI.symm x))=_
  rw [← Finset.sum_add_distrib]
  simp_rw [show ∀ i,zcz τ (zaB (φ i))
      (zcM ((d i).zcj hρ δ q A)) x k +
      zeK (P k) ε G (φ i) ((d i).zcj hρ δ q A) τ 0
        (pI.symm x)=
      δ ^ 2 * ((d i).leading hρ A x k + (d i).mean hρ δ q A x k) from
    fun i=>congrFun ((d i).ZYk hρ hδ hτ q A x) k]
  simp only [Finset.mul_sum,Finset.sum_add_distrib,Pi.smul_apply,smul_eq_mul,
    Pi.add_apply,zlb,zez,Finset.sum_apply,mul_add]
end Perturbation
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
namespace Perturbation
open zae RM WE zbx
public structure zcs {n:ℕ} (P:Fin 3→ Fin n→ Expression)
    (ε τ:ℝ) (s:ℝ≥0) (r ρ R:ℝ) (reference:SM.Base→ Tensor) where
  G:Base→ Space
  smoothG:ContDiff ℝ ∞ G
  phase:Fin 3→ Base→ ℝ
  support:Fin 3→ Compacts Base
  solver: ∀ j,zau P ε G smoothG (phase j) (support j) τ s
  data: ∀ j,zbM (solver j) r ρ R reference
end Perturbation
end JP
end SR
end
section
open Set TopologicalSpace
open scoped ContDiff
namespace SR
namespace WE
variable {E V:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
end
section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR
namespace JP
namespace Perturbation
open WE zae SM
lemma zuH {n:ℕ} {U:Set Base} {O:Set LowJet}
    {G:Base→ Space} (hO:IsOpen O) (hU:IsOpen U)
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k l,(P k l).zam O)
    (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) U O)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (τ:ℝ)
    (e:OpenPartialHomeomorph SM.Base SM.Base)
    (he:ContDiffOn ℝ ∞ e e.source) (hi:ContDiffOn ℝ ∞ e.symm e.target)
    (hKe:(zad K:Set SM.Base) ⊆ e.source):
    zkR hO hU P hP hG hQ K hKU hφ τ 0 e he hi hKe=0:=by
  have hz:zvj hO hU P hP hG hQ K hKU hφ τ 0 0=0:=by
    ext Z x k
    simp [zvj,zHw,zmC]
    rfl
  simp only [zkR,zuI,hz,
    zx7,zCS,LinearMap.zero_comp,LinearMap.comp_zero]
end Perturbation
end JP
end SR
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
namespace Perturbation
open WE zae RM
public def za8:Fin 3→ Fin 0→ Expression:=fun _=>Fin.elim0
end Perturbation
end JP
end SR
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR
namespace JP
namespace Perturbation
open WE RM zae zai
@[simp] lemma zk2:zat za8=0:=by
  simp [zat,order,za8]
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
open zae RM WE zbx
variable {n:ℕ} {ι:Type*} [Fintype ι]
    {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:ι→ Base→ ℝ}
    {K:ι→ Compacts Base} {s:ℝ≥0}
    {c: ∀ i,zau P ε G hG (φ i) (K i) τ s}
    {r ρ R:ℝ} {reference:SM.Base→ Tensor}
public def zgX (d: ∀ i,zbM (c i) r ρ R reference)
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (A:SM.Base→ Tensor):RField 4:=
  zav.zew τ (fun i=>zaB (φ i))
    (fun i=>zcM ((d i).zcj hρ δ q A))
end Perturbation
end JP
end SR
end
section
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open Set Manifold Bundle zae WE zbx
open JP (Base)
open JP.Perturbation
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
public def zid
    {n:A.centers→ ℕ} {P:(i:A.centers)→ Fin 3→ Fin (n i)→ JP.Expression}
    {ε τ:ℝ} {s:ℝ≥0} {r:A.centers→ ℝ} {ρ R:ℝ}
    {reference:A.centers→ SM.Base→ Tensor}
    (d: ∀ i,zcs (P i) ε τ s (r i) ρ R (reference i))
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (u: ∀ x:M,CT x):M→ RM.RVec 4:=
  A.zff (fun i=>zgX (d i).data hρ δ q (A.zaw i u))
end SmoothingAtlas
end FS
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace Perturbation
public def zrx {n:ℕ} {ι:Type*} [Fintype ι] [DecidableEq ι]
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (φ:ι→ Base→ ℝ) (H:ι→ Base→ Fin 4→ ℂ) (τ:ℝ):
    SM.Base→ zae.Tensor:=
  fun p=> ∑ l:RM.zb4 ι,
    zav.displacement τ
      (RM.zgv (fun i=>zaB (φ i)) l)
      (zry P ε G φ H τ 0 l) p
end Perturbation
end JP
end SR
end
section
open scoped ContDiff BigOperators NNReal
namespace SR
namespace JP
namespace Perturbation
open zae RM
namespace zcs
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ} {s:ℝ≥0}
  {r ρ R:ℝ} {reference:SM.Base→ Tensor}
public def zsM (d:zcs P ε τ s r ρ R reference)
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (f:SM.Base→ Tensor):SM.Base→ Tensor:=
  zrx P ε d.G d.phase
    (fun j=>(d.data j).zcj hρ δ q f) τ
end zcs
end Perturbation
end JP
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open zae JP.Perturbation
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XkB: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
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
  {P:(i:A.centers)→ Fin 3→ Fin (n i)→ JP.Expression}
  {ε τ:ℝ} {s:ℝ≥0} {r:A.centers→ ℝ} {ρ R:ℝ}
  {reference:A.centers→ SM.Base→ Tensor}
public def zlL
    (d: ∀ i,zcs (P i) ε τ s (r i) ρ R (reference i))
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (u: ∀ x:M,CT x):
    ∀ x:M,CT x:=
  A.zba (fun i=>(d i).zsM hρ δ q (A.zaw i u)) +
    A.zH8 (fun i=>sC.symm ∘
      zgX (d i).data hρ δ q (A.zaw i u))
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP WE
variable {M V W:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP (pI)
open zav (zcV zh6)
lemma zN9 {n:ℕ} (θ:ℝ):zcV θ (0:Fin n→ ℂ)=0:=by
  change zh6 n (zav.phase θ • (0:Fin n→ ℂ))=0
  rw [smul_zero,map_zero]
lemma zGe {n:ℕ} (τ:ℝ):
    ContDiff ℝ ∞ (fun p:ℝ × (Fin n→ ℂ)=>zcV (p.1/τ) p.2):=by
  change ContDiff ℝ ∞ (fun p:ℝ × (Fin n→ ℂ)=>
    zh6 n (zav.phase (p.1/τ) • p.2))
  apply (zh6 n).contDiff.comp
  apply ContDiff.smul (f:=fun p:ℝ × (Fin n→ ℂ)=>zav.phase (p.1/τ))
    (g:=fun p:ℝ × (Fin n→ ℂ)=>p.2)
  · have ha:ContDiff ℝ ∞ (fun p:ℝ × (Fin n→ ℂ)=>((p.1/τ:ℝ):ℂ)):=
      Complex.ofRealCLM.contDiff.comp (contDiff_fst.div_const τ)
    exact Complex.contDiff_exp.comp (ha.mul contDiff_const)
  · exact contDiff_snd
public def zdh {X:Type*} {n:ℕ} (τ:ℝ) (φ:X→ ℝ) (Z:X→ Fin n→ ℂ):
    X→ Fin n→ ℝ:=fun p=>zcV (φ p/τ) (Z p)
lemma zGZ {X:Type*} [TopologicalSpace X] {n:ℕ}
    (τ:ℝ) (φ:X→ ℝ) (Z:X→ Fin n→ ℂ):
    tsupport (zdh τ φ Z) ⊆ tsupport Z:=by
  apply closure_mono
  intro x hx
  change Z x≠ 0
  intro hz
  exact hx (by simp only [zdh,hz,zN9])
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
omit [IsManifold pM ∞ M] in
lemma zqY {n:ℕ} (τ:ℝ) {φ:M→ ℝ} {Z:M→ Fin n→ ℂ}
    (hφ:ContMDiff pM 𝓘(ℝ) ∞ φ)
    (hZ:ContMDiff pM 𝓘(ℝ,Fin n→ ℂ) ∞ Z):
    ContMDiff pM 𝓘(ℝ,Fin n→ ℝ) ∞ (zdh τ φ Z):=
  (zGe τ).contMDiff.comp (hφ.prodMk_space hZ)
variable [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zxC {n:ℕ} (i:A.centers) (τ:ℝ)
    (φ:SM.Base→ ℝ) (Z:SM.Base→ Fin n→ ℂ)
    (hZ:tsupport Z ⊆ (JP.Perturbation.zad (A.zan i):Set SM.Base)):
    restore (i:M) (A.outer i) (zav.displacement τ φ Z ∘ pI)=
      zdh τ (restore (i:M) (A.outer i) (φ ∘ pI))
        (restore (i:M) (A.outer i) (Z ∘ pI)):=by
  funext p
  by_cases hp:p∈ (chart (i:M)).source
  · simp only [restore,indicator_of_mem hp,Function.comp_apply,zdh,
      zav.displacement]
    by_cases hz:Z (pI (chart (i:M) p))=0
    · simp only [hz,zN9,smul_zero]
    · rw [A.outer_one i p (A.zw0 i hp (hZ (subset_tsupport Z hz))),
        one_smul,one_smul,one_smul]
  · simp only [restore,indicator_of_notMem hp,zdh,zN9]
lemma ZiB {n:ℕ} (i:A.centers) (τ:ℝ)
    (φ:M→ ℝ) (Z:M→ Fin n→ ℂ) {x:JP.Base}
    (hx:x∈ (A.zan i:Set JP.Base)):
    A.zay i (zdh τ φ Z) x=
      zcV (A.zay i φ x/τ) (A.zay i Z x):=by
  rw [A.zB2 i _ hx,A.zB2 i _ hx,
    A.zB2 i _ hx]
  rfl
lemma ZW0 {n:ℕ} (i:A.centers) (τ:ℝ)
    {φ:M→ ℝ} {Z:M→ Fin n→ ℂ}
    (hφ:ContMDiff pM 𝓘(ℝ) ∞ φ)
    (hZ:ContMDiff pM 𝓘(ℝ,Fin n→ ℂ) ∞ Z) (m:ℕ)
    {x:JP.Base} (hx:x∈ (A.zan i:Set JP.Base)):
    iteratedFDeriv ℝ m (A.zay i (zdh τ φ Z)) x=
      iteratedFDeriv ℝ m (fun y=>
        zcV (A.zay i φ y/τ) (A.zay i Z y)) x:=by
  apply zLR (A.zjk i).continuous
    isOpen_univ (subset_univ _) (A.zcx i (zqY τ hφ hZ)).contDiffOn
    ((zGe τ).comp ((A.zcx i hφ).prodMk
      (A.zcx i hZ))).contDiffOn
    (fun y hy=>A.ZiB i τ φ Z (A.zlN i ▸ hy)) m
  rwa [A.zlN]
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open JP JP.Perturbation zae
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zwb {K:TopologicalSpace.Compacts JP.Base}
    (Z:zah (F:=Fin 4→ ℂ) K):
    tsupport (zcM Z) ⊆ (zad K:Set SM.Base):=
  (zuV pI K Z).tsupport_subset
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP (pI)
open zav (zcV zh6)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZWZ {n:ℕ} (i:A.centers) (τ:ℝ)
    {φ:M→ ℝ} {Z:M→ Fin n→ ℂ}
    (hφ:ContMDiff pM 𝓘(ℝ) ∞ φ)
    (hZ:ContMDiff pM 𝓘(ℝ,Fin n→ ℂ) ∞ Z)
    {x:JP.Base} (hx:x∈ (A.zan i:Set JP.Base)):
    fderiv ℝ (A.zay i (zdh τ φ Z)) x=
      fderiv ℝ (fun y=>zcV (A.zay i φ y/τ) (A.zay i Z y)) x:=by
  ext v:1
  have hh:=congrArg (fun T=>T (fun _:Fin 1=>v)) (A.ZW0 i τ hφ hZ 1 hx)
  simpa only [iteratedFDeriv_one_apply] using hh
lemma ZiJ {n:ℕ} (i:A.centers) (τ:ℝ)
    {φ:M→ ℝ} {Z:M→ Fin n→ ℂ}
    (hφ:ContMDiff pM 𝓘(ℝ) ∞ φ)
    (hZ:ContMDiff pM 𝓘(ℝ,Fin n→ ℂ) ∞ Z)
    {x:SM.Base}
    (hx:x∈ (JP.Perturbation.zad (A.zan i):Set SM.Base)):
    fderiv ℝ (A.zab i (zdh τ φ Z)) x=
      fderiv ℝ (zav.displacement τ (A.zab i φ) (A.zab i Z)) x:=by
  obtain ⟨y,hy,rfl⟩:=hx
  let f:=fun y=>zcV (A.zay i φ y/τ) (A.zay i Z y)
  have hf:ContDiff ℝ ∞ f:=(zGe τ).comp
    ((A.zcx i hφ).prodMk (A.zcx i hZ))
  change fderiv ℝ (A.zay i (zdh τ φ Z) ∘ pI.symm) _=
    fderiv ℝ (f ∘ pI.symm) _
  rw [fderiv_comp _ ((A.zcx i (zqY τ hφ hZ)).differentiable
      (by simp) _) (pI.symm.differentiableAt),
    fderiv_comp _ (hf.differentiable (by simp) _) (pI.symm.differentiableAt),
    LinearIsometryEquiv.symm_apply_apply,A.ZWZ i τ hφ hZ hy]
omit [CompactSpace M] in
lemma ZiF {V W:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (i:A.centers)
    (L:V→L[ℝ] W) (F:M→ V):
    A.zab i (L ∘ F)=L ∘ A.zab i F:=by
  funext x
  change localize (i:M) (A.outer i) (L ∘ F) (pI.symm x)=
    L (localize (i:M) (A.outer i) F (pI.symm x))
  by_cases hx:pI.symm x∈ (chart (i:M)).target <;>
    simp [localize,hx,map_smul]
omit [CompactSpace M] in
lemma ZW8 {V ι:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype ι] (i:A.centers) (F:ι→ M→ V):
    A.zab i (∑ j,F j)= ∑ j,A.zab i (F j):=by
  funext x
  simpa only [zab,zay,Function.comp_apply,Finset.sum_apply] using
    congrFun (zul Finset.univ (i:M) (A.outer i) F) (pI.symm x)
omit [CompactSpace M] in
lemma ZiG {n:ℕ} (i:A.centers) (c:ℂ) (Z:M→ Fin n→ ℂ):
    A.zab i (fun p=>c • Z p)=fun x=>c • A.zab i Z x:=by
  funext x
  by_cases hx:pI.symm x∈ (chart (i:M)).target
  · simp only [zab,zay,localize,Function.comp_apply,indicator_of_mem hx]
    exact smul_comm _ _ _
  · simp only [zab,zay,localize,Function.comp_apply,indicator_of_notMem hx,
      smul_zero]
lemma ZW5 {ι:Type*} [Fintype ι] (i:A.centers) (τ:ℝ)
    (φ:ι→ M→ ℝ) (Z:ι→ M→ Fin 4→ ℂ)
    (hφ: ∀ j,ContMDiff pM 𝓘(ℝ) ∞ (φ j))
    (hZ: ∀ j,ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z j))
    {x:SM.Base}
    (hx:x∈ (JP.Perturbation.zad (A.zan i):Set SM.Base)):
    fderiv ℝ (A.zab i (∑ j,zdh τ (φ j) (Z j))) x=
      fderiv ℝ (zav.zew τ
        (fun j=>A.zab i (φ j)) (fun j=>A.zab i (Z j))) x:=by
  classical
  rw [A.ZW8]
  change fderiv ℝ (∑ j,A.zab i (zdh τ (φ j) (Z j))) x=
    fderiv ℝ (fun y=> ∑ j,zav.displacement τ (A.zab i (φ j))
      (A.zab i (Z j)) y) x
  have he:(∑ j,A.zab i (zdh τ (φ j) (Z j)))=
      fun y=> ∑ j,A.zab i (zdh τ (φ j) (Z j)) y:=by
    funext y
    exact Finset.sum_apply _ _ _
  have hloc (j:ι):DifferentiableAt ℝ (zav.displacement τ
      (A.zab i (φ j)) (A.zab i (Z j))) x:=
    ((zGe τ).comp ((A.zbl i (hφ j)).prodMk
      (A.zbl i (hZ j)))).differentiable (by simp) x
  rw [he,fderiv_fun_sum (fun j _=>
    (A.zbl i (zqY τ (hφ j) (hZ j))).differentiable (by simp) x),
    fderiv_fun_sum (fun j _=>hloc j)]
  apply Finset.sum_congr rfl
  intro j _
  exact A.ZiJ i τ (hφ j) (hZ j) hx
lemma ZW6 {ι:Type*} [Fintype ι] [DecidableEq ι] (i:A.centers) (τ:ℝ)
    (φ:ι→ M→ ℝ) (Z:ι→ M→ Fin 4→ ℂ)
    (hφ: ∀ j,ContMDiff pM 𝓘(ℝ) ∞ (φ j))
    (hZ: ∀ j,ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z j))
    {x:SM.Base}
    (hx:x∈ (JP.Perturbation.zad (A.zan i):Set SM.Base)):
    RM.za7 (A.zab i (∑ j,zdh τ (φ j) (Z j))) x=
      RM.zfC τ (fun j=>A.zab i (φ j))
        (fun j=>A.zab i (Z j)) x +
      RM.zgO τ (fun j=>A.zab i (φ j))
        (fun j=>A.zab i (Z j)) x:=by
  classical
  have hd:=A.ZW5 i τ φ Z hφ hZ hx
  have he:RM.za7 (A.zab i (∑ j,zdh τ (φ j) (Z j))) x=
      RM.za7 (zav.zew τ
        (fun j=>A.zab i (φ j)) (fun j=>A.zab i (Z j))) x:=by
    ext k
    simp only [RM.zmg,RM.zaq,SM.zaa,hd]
  rw [he]
  exact RM.zN6
    (fun j=>(A.zbl i (hφ j)).differentiable (by simp) x)
    (fun j=>(A.zbl i (hZ j)).differentiable (by simp) x) τ
end SmoothingAtlas
end FS
end SR
end
section
open Set Complex
open scoped ContDiff BigOperators
namespace SR
namespace zav
lemma Zqq {n:ℕ} (B:CVec n):
    conjugate (Complex.I • B)=(-Complex.I) • conjugate B:=by
  ext k
  simp [conjugate,Pi.smul_apply,smul_eq_mul]
lemma ZYf {n:ℕ} (θ:ℝ) (A B:CVec n):
    2 * zca A B=zcV θ A ⬝ᵥ zcV θ B +
      zcV θ (Complex.I • A) ⬝ᵥ zcV θ (Complex.I • B):=by
  have hc:(Complex.I • A) ⬝ᵥ conjugate (Complex.I • B)=A ⬝ᵥ conjugate B:=by
    rw [Zqq,smul_dotProduct,dotProduct_smul]
    simp [smul_eq_mul,← mul_assoc]
  have hd:(Complex.I • A) ⬝ᵥ (Complex.I • B)= -(A ⬝ᵥ B):=by
    rw [smul_dotProduct,dotProduct_smul]
    simp [smul_eq_mul,← mul_assoc]
  rw [zGf,zGf,hc,hd]
  simp only [zca,mul_neg,neg_re]
  ring
lemma zVD {n:ℕ} {φ:Base→ ℝ} {Z:Base→ CVec n}
    {p:Base} (hZ:DifferentiableAt ℝ Z p) (τ:ℝ) (c:ℂ) (v:Base):
    zdo τ φ (fun x=>c • Z x) v p=c • zdo τ φ Z v p:=by
  unfold zdo
  have hd:fderiv ℝ (fun x=>c • Z x) p=c • fderiv ℝ Z p:=
    (hZ.hasFDerivAt.const_smul c).fderiv
  rw [hd]
  simp only [smul_apply,smul_add,smul_smul]
  congr 1
  rw [mul_comm]
end zav
end SR
namespace SR
namespace RM
open zav zae
lemma Zcl {n:ℕ} {φ:SM.Base→ ℝ}
    {Z:SM.Base→ zav.CVec n} {p:SM.Base}
    (hφ:DifferentiableAt ℝ φ p) (hZ:DifferentiableAt ℝ Z p) (τ:ℝ):
    (2:ℝ) • zcz τ φ Z p=
      za7 (displacement τ φ Z) p +
      za7 (displacement τ φ (fun x=>Complex.I • Z x)) p:=by
  ext k
  simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,zcz,zmg,
    zaq,SM.zaa]
  have hi:DifferentiableAt ℝ (fun x=>Complex.I • Z x) p:=hZ.const_smul Complex.I
  rw [zwo hφ hZ,zwo hφ hZ,
    zwo hφ hi,
    zwo hφ hi,
    zVD hZ,zVD hZ]
  exact ZYf _ _ _
end RM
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xla: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zXZ (τ:ℝ) (φ:M→ ℝ) (Z:M→ Fin 4→ ℂ)
    (hφ:ContMDiff pM 𝓘(ℝ) ∞ φ)
    (hZ:ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ Z):
    zaA (sC.symm ∘ zdh τ φ Z)=
      A.zba (fun i x=>(A.zaY i x)^2 •
        RM.za7 (zav.displacement τ
          (A.zab i φ) (A.zab i Z)) x):=by
  have he (i:A.centers):
      sC ∘ A.zab i (sC.symm ∘ zdh τ φ Z)=
        A.zab i (zdh τ φ Z):=by
    have hr:A.zab i (sC.symm ∘ zdh τ φ Z)=
        sC.symm ∘ A.zab i (zdh τ φ Z):=
      A.ZiF i sC.symm.toContinuousLinearMap (zdh τ φ Z)
    rw [hr]
    funext x
    exact sC.apply_symm_apply _
  rw [← A.zsp
    (sC.symm.contDiff.contMDiff.comp (zqY τ hφ hZ))]
  simp_rw [he]
  congr 1
  funext i x
  by_cases hw:A.zaY i x=0
  · simp only [hw,zero_pow (by decide:2≠ 0),zero_smul]
  · have hx:x∈ (JP.Perturbation.zad (A.zan i):Set SM.Base):=
      (A.zer i).tsupport_subset (subset_tsupport (A.zaY i) hw)
    have hd:=A.ZiJ i τ hφ hZ hx
    congr 1
    ext k
    simp only [RM.zmg,RM.zaq,SM.zaa,hd]
lemma Zz9 (τ:ℝ) (φ:M→ ℝ) (Z:M→ Fin 4→ ℂ)
    (hφ:ContMDiff pM 𝓘(ℝ) ∞ φ)
    (hZ:ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ Z):
    (2:ℝ) • A.zba (fun i x=>(A.zaY i x)^2 •
      RM.zcz τ (A.zab i φ) (A.zab i Z) x)=
      zaA (sC.symm ∘ zdh τ φ Z) +
      zaA (sC.symm ∘ zdh τ φ (fun p=>Complex.I • Z p)):=by
  have hIc:ContDiff ℝ ∞ (fun z:Fin 4→ ℂ=>Complex.I • z):=
    (contDiff_const (c:=Complex.I)).smul contDiff_id
  have hi:ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (fun p=>Complex.I • Z p):=
    hIc.contMDiff.comp hZ
  rw [A.zXZ τ φ Z hφ hZ,A.zXZ τ φ _ hφ hi,
    ← A.zh9,← A.zx0]
  congr 1
  funext i x
  simp only [Pi.smul_apply,Pi.add_apply,A.ZiG]
  rw [smul_comm (2:ℝ) ((A.zaY i x)^2),
    RM.Zcl
      ((A.zbl i hφ).differentiable (by simp) x)
      ((A.zbl i hZ).differentiable (by simp) x),smul_add]
lemma zLu {ι:Type*} [Fintype ι] [DecidableEq ι] (τ:ℝ)
    (φ:ι→ M→ ℝ) (Z:ι→ M→ Fin 4→ ℂ)
    (hφ: ∀ j,ContMDiff pM 𝓘(ℝ) ∞ (φ j))
    (hZ: ∀ j,ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z j)):
    zaA (sC.symm ∘ ∑ j,zdh τ (φ j) (Z j))=
      A.zba (fun i x=>(A.zaY i x)^2 •
        RM.zfC τ (fun j=>A.zab i (φ j))
          (fun j=>A.zab i (Z j)) x) +
      A.zba (fun i x=>(A.zaY i x)^2 •
        RM.zgO τ (fun j=>A.zab i (φ j))
          (fun j=>A.zab i (Z j)) x):=by
  classical
  let U:M→ RM.RVec 4:= ∑ j,zdh τ (φ j) (Z j)
  have hU:ContMDiff pM 𝓘(ℝ,RM.RVec 4) ∞ U:=by
    have hh:=ContMDiff.sum (t:=Finset.univ) (fun j _=>zqY τ (hφ j) (hZ j))
    have heq:U=fun x=> ∑ i,zdh τ (φ i) (Z i) x:=by
      funext x
      simp only [U,Finset.sum_apply]
    rw [heq]
    exact hh
  have he (i:A.centers):
      sC ∘ A.zab i (sC.symm ∘ U)=A.zab i U:=by
    have hr:A.zab i (sC.symm ∘ U)=
        sC.symm ∘ A.zab i U:=
      A.ZiF i sC.symm.toContinuousLinearMap U
    rw [hr]
    funext x
    exact sC.apply_symm_apply _
  rw [← A.zsp (sC.symm.contDiff.contMDiff.comp hU)]
  simp_rw [he]
  rw [← A.zh9]
  congr 1
  funext i x
  by_cases hw:A.zaY i x=0
  · simp only [hw,zero_pow (by decide:2≠ 0),zero_smul,Pi.add_apply,zero_add]
  · have hx:x∈ (JP.Perturbation.zad (A.zan i):Set SM.Base):=
      (A.zer i).tsupport_subset (subset_tsupport (A.zaY i) hw)
    rw [A.ZW6 i τ φ Z hφ hZ hx,smul_add]
    rfl
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP JP.Perturbation
local instance XBL:NormedAddCommGroup TF:=inferInstance
local instance XBM:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XBJ: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zeh (i:A.centers) (f:SM.Base→ RM.RVec 4)
    (hf:ContDiff ℝ ∞ f)
    (hsp:tsupport f ⊆ (zad (A.zan i):Set SM.Base)):
    zaA (sC.symm ∘ restore (i:M) (A.outer i) (f ∘ pI))=
      A.zaL A.zap i (fun y=>
        zaU (RM.za7 f (pI y))):=by
  have hrest:=A.zOA i (sC.symm ∘ f)
    (sC.symm.contDiff.comp hf)
    ((tsupport_comp_subset (g:=sC.symm) (map_zero _) f).trans hsp)
  have he:restore (i:M) (A.outer i) ((sC.symm ∘ f) ∘ pI)=
      sC.symm ∘ restore (i:M) (A.outer i) (f ∘ pI):=by
    funext p
    by_cases hp:p∈ (chart (i:M)).source <;>
      simp [restore,hp,Function.comp_apply,map_smul]
  have hcoord:sC ∘ (sC.symm ∘ f)=f:=by
    funext x
    exact sC.apply_symm_apply _
  rw [he,hcoord] at hrest
  exact hrest
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP JP.Perturbation
local instance XCX:NormedAddCommGroup TF:=inferInstance
local instance XCY:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XCV: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zOB (i:A.centers) (τ:ℝ)
    (φ:SM.Base→ ℝ) (Z:SM.Base→ Fin 4→ ℂ)
    (hφ:ContDiff ℝ ∞ φ) (hZ:ContDiff ℝ ∞ Z)
    (hs:tsupport Z ⊆ (zad (A.zan i):Set SM.Base)):
    let Φ:=restore (i:M) (A.outer i) (φ ∘ pI)
    let W:=restore (i:M) (A.outer i) (Z ∘ pI)
    A.zba (fun j x=>(A.zaY j x)^2 •
      RM.zcz τ (A.zab j Φ) (A.zab j W) x)=
    A.zaL A.zap i (fun y=>
      zaU (RM.zcz τ φ Z (pI y))):=by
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
  have hsdisp:tsupport (zav.displacement τ φ Z) ⊆
      (zad (A.zan i):Set SM.Base):=
    (zGZ τ φ Z).trans hs
  have hsdispI:tsupport (zav.displacement τ φ ZI) ⊆
      (zad (A.zan i):Set SM.Base):=
    (zGZ τ φ ZI).trans hsI
  have he:=A.Zz9 τ Φ W hΦ hW
  rw [hWI,← A.zxC i τ φ Z hs,← A.zxC i τ φ ZI hsI,
    A.Zeh i _ hdisp hsdisp,A.Zeh i _ hdispI hsdispI] at he
  have hc:
      (fun y=>zaU (RM.za7 (zav.displacement τ φ Z)
        (pI y))) +
      (fun y=>zaU (RM.za7 (zav.displacement τ φ ZI)
        (pI y)))=
      (2:ℝ) • (fun y=>zaU (RM.zcz τ φ Z (pI y))):=by
    funext y
    change zaU _ + zaU _=(2:ℝ) • zaU _
    rw [← map_add,← RM.Zcl
      (hφ.differentiable (by simp) _) (hZ.differentiable (by simp) _) τ,map_smul]
  rw [← A.zvJ,hc,A.zCM] at he
  funext p
  ext v w
  have hv:=congrArg (fun T=>T p v w) he
  change (2:ℝ) * _=2 * _ at hv
  exact mul_left_cancel₀ (by norm_num:(2:ℝ)≠ 0) hv
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XGr: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def ZUz:(A.centers→ SM.Base→ zae.Tensor)→ₗ[ℝ]
    ((p:M)→ CT p) where
  toFun:=A.zba
  map_add':=A.zh9
  map_smul':=A.zx0
omit [CompactSpace M] in
lemma zPQ {ι:Type*} [Fintype ι]
    (f:ι→ A.centers→ SM.Base→ zae.Tensor):
    A.zba (∑ j,f j)= ∑ j,A.zba (f j):=
  map_sum A.ZUz f Finset.univ
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP JP.Perturbation
lemma zs8 {X Y V:Type*} [TopologicalSpace X] [TopologicalSpace Y] [Zero V]
    (f:X→ V) (g:Y→ X) (hg:Continuous g):tsupport (f ∘ g) ⊆ g ⁻¹' tsupport f:=by
  apply closure_minimal _ ((isClosed_tsupport f).preimage hg)
  intro y hy
  exact subset_tsupport f hy
variable {M V:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zvq (k:A.centers) (F:M→ V)
    {x:SM.Base} (hx:x∈ (zad (A.zan k):Set SM.Base))
    (hF:x∈ tsupport (A.zab k F)):
    (chart (k:M)).symm (pI.symm x)∈ tsupport F:=by
  obtain ⟨y,⟨p,hp,rfl⟩,rfl⟩:=hx
  have hr:=zs8 (A.zay k F) pI.symm
    pI.symm.continuous hF
  change pI.symm (pI (chart (k:M) p))∈
    tsupport (localize (k:M) (A.outer k) F) at hr
  rw [LinearIsometryEquiv.symm_apply_apply] at hr
  obtain ⟨q,⟨hq,hqF⟩,he⟩:=zsi (k:M) (A.outer_support k) F hr
  have hqp:q=p:=(chart (k:M)).injOn (A.outer_support k hq) (A.weight_support k hp) he
  subst q
  simpa only [LinearIsometryEquiv.symm_apply_apply,(chart (k:M)).left_inv (A.weight_support k hp)]
    using hqF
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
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
end SmoothingAtlas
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
namespace FS
open JP JP.Perturbation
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
end FS
end SR
end
section
open Set Manifold Filter
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP RM SM NF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zmV (i:A.centers) (n:M→ Space):RField 4:=
  sC ∘ localize (i:M) (A.weight i) n ∘ pI.symm
public def zl2 (i:A.centers) (F n:M→ Space):RField 4:=fun x=>
  zaQ
    (zaa dx (sC ∘ A.zab i F) x)
    (zaa dy (sC ∘ A.zab i F) x)
    (A.zmV i n x)
lemma ZDP (i:A.centers) {n:M→ Space}
    (hn:ContMDiff pM sM ∞ n):
    ContDiff ℝ ∞ (A.zmV i n):=
  sC.contDiff.comp
    ((zdf (i:M) (A.weight_smooth i) (A.weight_support i) hn).comp
      pI.symm.contDiff)
omit [CompactSpace M] in
lemma ZDQ (i:A.centers) (n:M→ Space):
    tsupport (A.zmV i n) ⊆ tsupport (A.zaY i):=by
  apply closure_mono
  intro x hx
  contrapose! hx
  apply not_not.mpr
  have hw:A.zaY i x=0:=by
    simpa only [Function.mem_support,not_not] using hx
  clear hx
  have hx:=hw
  dsimp [zmV]
  by_cases hxt:pI.symm x∈ (chart (i:M)).target
  · simp only [zaY,zbk,Function.comp_apply,indicator_of_mem hxt] at hx
    simp [localize,hxt,hx]
  · simp [localize,hxt]
lemma ZDu (i:A.centers) {F n:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hn:ContMDiff pM sM ∞ n)
    (hD: ∀ x∈ tsupport (A.zaY i),
      gramDet (zaa dx (sC ∘ A.zab i F) x)
        (zaa dy (sC ∘ A.zab i F) x)≠ 0):
    ContDiff ℝ ∞ (A.zl2 i F n):=by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx:x∈ tsupport (A.zaY i)
  · exact zgI
      (zbK (sC.contDiff.comp (A.zbl i hF)) dx).contDiffAt
      (zbK (sC.contDiff.comp (A.zbl i hF)) dy).contDiffAt
      (A.ZDP i hn).contDiffAt (hD x hx)
  · have hz:A.zmV i n=ᶠ[𝓝 x] 0:=
      notMem_tsupport_iff_eventuallyEq.mp (fun hs=>hx (A.ZDQ i n hs))
    apply (contDiffAt_const (c:=(0:RVec 4))).congr_of_eventuallyEq
    filter_upwards [hz] with y hy
    simp [zl2,hy,zaQ]
public def ze7 (F n:M→ Space):M→ Space:=
  A.zff (fun i=>sC.symm ∘ A.zl2 i F n)
lemma zNN {F n:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hn:ContMDiff pM sM ∞ n)
    (hD: ∀ i x,x∈ tsupport (A.zaY i)→
      gramDet (zaa dx (sC ∘ A.zab i F) x)
        (zaa dy (sC ∘ A.zab i F) x)≠ 0):
    ContMDiff pM sM ∞ (A.ze7 F n):=
  A.ztg _ (fun i=>sC.symm.contDiff.comp
    (A.ZDu i hF hn (hD i)))
omit [CompactSpace M] in
lemma zL3 (i:A.centers) (F n:M→ Space) {x:SM.Base}
    (hx:A.zaY i x=0):A.zl2 i F n x=0:=by
  have hz:A.zmV i n x=0:=by
    dsimp [zmV]
    by_cases hxt:pI.symm x∈ (chart (i:M)).target
    · simp only [zaY,zbk,Function.comp_apply,indicator_of_mem hxt] at hx
      simp [localize,hxt,hx]
    · simp [localize,hxt]
  simp [zl2,hz,zaQ]
lemma ZDt (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (n:M→ Space)
    (p:M) (hp:p∈ tsupport (A.weight i))
    (hD:gramDet
      (zaa dx (sC ∘ A.zab i F)
        (pI (chart (i:M) p)))
      (zaa dy (sC ∘ A.zab i F)
        (pI (chart (i:M) p)))≠ 0)
    (v:TangentSpace pM p):
    inner ℝ (show Space from mfderiv pM sM F p v)
      (sC.symm (A.zl2 i F n
        (pI (chart (i:M) p))))=0:=by
  let x:=pI (chart (i:M) p)
  let u:=pI (zbB (chart (i:M)) p v)
  have hd:=congrArg (fun L:TangentSpace pM p→L[ℝ] Space=>L v)
    (A.zB3 i hF hp)
  simp only [ContinuousLinearMap.comp_apply] at hd
  have hc:=fderiv_comp x sC.differentiableAt
    ((A.zbl i hF).differentiable (by simp) x)
  have hpj:=zgb
    (zaa dx (sC ∘ A.zab i F) x)
    (zaa dy (sC ∘ A.zab i F) x)
    (A.zmV i n x) hD
  rw [← zeQ,ContinuousLinearEquiv.apply_symm_apply]
  change sC (zbB F p v) ⬝ᵥ _=0
  rw [hd]
  change sC (fderiv ℝ (A.zab i F) x u) ⬝ᵥ
    A.zl2 i F n x=0
  have heval:zaa u (sC ∘ A.zab i F) x=
      sC (fderiv ℝ (A.zab i F) x u):=by
    rw [zaa,hc,sC.fderiv]
    rfl
  rw [← heval,zh1]
  simp only [add_dotProduct,smul_dotProduct,zl2,hpj.1,hpj.2,
    smul_eq_mul,mul_zero,add_zero]
lemma Zdr {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (n:M→ Space)
    (hD: ∀ i x,x∈ tsupport (A.zaY i)→
      gramDet (zaa dx (sC ∘ A.zab i F) x)
        (zaa dy (sC ∘ A.zab i F) x)≠ 0)
    (p:M) (v:TangentSpace pM p):
    inner ℝ (show Space from mfderiv pM sM F p v) (A.ze7 F n p)=0:=by
  classical
  change inner ℝ (zbB F p v) (A.ze7 F n p)=0
  unfold ze7 zff
  rw [Finset.sum_apply,inner_sum]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hz:A.weight i p=0
  · by_cases hs:p∈ (chart (i:M)).source
    · have hx:A.zaY i (pI (chart (i:M) p))=0:=by
        simp [zaY,zbk,(chart (i:M)).map_source hs,
          (chart (i:M)).left_inv hs,hz]
      simp [restore,hs,A.zL3 i F n hx]
    · simp [restore,hs]
  · have hp:=subset_tsupport (A.weight i) hz
    have hs:=A.weight_support i hp
    have hx:pI (chart (i:M) p)∈ tsupport (A.zaY i):=by
      apply subset_tsupport
      simpa [zaY,zbk,(chart (i:M)).map_source hs,
        (chart (i:M)).left_inv hs] using hz
    simp only [restore,indicator_of_mem hs,Function.comp_apply,real_inner_smul_right]
    have hn:=A.ZDt i hF n p hp (hD i _ hx) v
    change inner ℝ (zbB F p v)
      (sC.symm (A.zl2 i F n
        (pI (chart (i:M) p))))=0 at hn
    rw [hn,mul_zero]
public def XA2 {F n:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hn:ContMDiff pM sM ∞ n)
    (hD: ∀ i x,x∈ tsupport (A.zaY i)→
      gramDet (zaa dx (sC ∘ A.zab i F) x)
        (zaa dy (sC ∘ A.zab i F) x)≠ 0)
    (hne: ∀ p,A.ze7 F n p≠ 0):zct F where
  vector p:=‖A.ze7 F n p‖⁻¹ • A.ze7 F n p
  smooth:=by
    have hP:=A.zNN hF hn hD
    intro p
    have hi:=((contDiffAt_norm ℝ (n:=(∞ :ℕ∞ω)) (hne p)).inv
      (norm_ne_zero_iff.mpr (hne p))).contMDiffAt.comp p (hP p)
    exact hi.smul (hP p)
  unit p:=by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne p))]
  normal p v:=by
    rw [real_inner_smul_right,A.Zdr hF n hD p v,mul_zero]
end SmoothingAtlas
end FS
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace WE
lemma ZFF (j:ℕ) {x:ℝ} (hx:x≠ 0):
    ‖iteratedFDerivWithin ℝ j (fun y:ℝ=>y⁻¹) ({0}ᶜ) x‖ =
      (j.factorial:ℝ)*‖x⁻¹‖^(j+1):=by
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
  have h:=iteratedDerivWithin_one_div j isOpen_compl_singleton
    (show x∈ ({0}ᶜ:Set ℝ) from hx)
  simp only [one_div] at h
  rw [h,norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
    Real.norm_natCast,norm_zpow]
  have he:(-1-(j:ℤ))= -((j+1:ℕ):ℤ):=by omega
  rw [he,zpow_neg,zpow_natCast,← inv_pow,← norm_inv]
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma WB.zwN {U:Set E} (hU:UniqueDiffOn ℝ U)
    {s C K:ℝ} {m:ℕ} {f:E→ ℝ}
    (hs:0 < s) (hC:1≤ C) (hK:1≤ K)
    (hf:ContDiffOn ℝ ∞ f U) (hne: ∀ x∈ U,f x≠ 0)
    (hInv: ∀ x∈ U,‖(f x)⁻¹‖ ≤ K) (hb:WB U s m C f):
    WB U s m ((m.factorial:ℝ)^2*K^(m+1)*C^m) (fun x=>(f x)⁻¹):=by
  have hV:UniqueDiffOn ℝ ({0}ᶜ:Set ℝ):=isOpen_compl_singleton.uniqueDiffOn
  have hg:ContDiffOn ℝ ∞ (fun x:ℝ=>x⁻¹) ({0}ᶜ):=
    contDiffOn_id.inv (fun x hx=>hx)
  have hD:0≤ (m.factorial:ℝ)*K^(m+1):=by positivity
  have hd: ∀ j≤ m,∀ x∈ U,
      ‖iteratedFDerivWithin ℝ j (fun y:ℝ=>y⁻¹) ({0}ᶜ) (f x)‖ ≤
        (m.factorial:ℝ)*K^(m+1):=by
    intro j hj x hx
    rw [ZFF j (hne x hx)]
    apply mul_le_mul
    · exact_mod_cast Nat.factorial_le hj
    · exact (pow_le_pow_left₀ (norm_nonneg _) (hInv x hx) _).trans
        (pow_le_pow_right₀ hK (by omega))
    · positivity
    · positivity
  have hh:=hb.comp hU hV hs hC hD hf hg (fun x hx=>hne x hx) hd
  convert hh using 1 <;> first | rfl | ring
end WE
end SR
end
section
open Set Polynomial
open scoped ContDiff BigOperators
namespace SR
namespace WE
lemma ZFG (j:ℕ) {x:ℝ} (hx:0 < x):
    ‖iteratedFDerivWithin ℝ j (fun y:ℝ=>y^(-1/2:ℝ)) (Ioi 0) x‖ =
      ‖(descPochhammer ℝ j).eval (-1/2)‖*x^(-1/2-(j:ℝ)):=by
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
    iteratedDerivWithin_of_isOpen_eq_iterate isOpen_Ioi hx,Real.iter_deriv_rpow_const]
  simp only [norm_mul,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hx _)]
lemma zY4 {x K:ℝ} (hx:0 < x) (hK:1≤ K)
    (hi:x⁻¹≤ K) {j m:ℕ} (hj:j≤ m):
    x^(-1/2-(j:ℝ))≤ K^(m+1):=by
  have he:x^(-1/2-(j:ℝ))=(x⁻¹)^((j:ℝ)+1/2):=by
    rw [← Real.rpow_neg_one x,← Real.rpow_mul hx.le]
    congr 1
    ring
  rw [he]
  have hj0:0≤ (j:ℝ)+1/2:=by positivity
  calc
    (x⁻¹)^((j:ℝ)+1/2)≤ K^((j:ℝ)+1/2):=
      Real.rpow_le_rpow (inv_nonneg.mpr hx.le) hi hj0
    _≤ K^((m+1:ℕ):ℝ):=Real.rpow_le_rpow_of_exponent_le hK (by
      have hj':(j:ℝ)≤ m:=by exact_mod_cast hj
      push_cast
      linarith)
    _=K^(m+1):=Real.rpow_natCast _ _
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma Zi0 (m:ℕ):
    ∃ D:ℝ,1≤ D∧ ∀ {U:Set E},UniqueDiffOn ℝ U→
      ∀ {s C K:ℝ} {f:E→ ℝ},0 < s→ 1≤ C→ 1≤ K→
      ContDiffOn ℝ ∞ f U→ (∀ x∈ U,0 < f x)→
      (∀ x∈ U,(f x)⁻¹≤ K)→ WB U s m C f→
      WB U s m ((m.factorial:ℝ)*D*K^(m+1)*C^m)
        (fun x=>(Real.sqrt (f x))⁻¹):=by
  let D:ℝ:=1+∑ j∈ Finset.range (m+1),‖(descPochhammer ℝ j).eval (-1/2)‖
  have hD:1≤ D:=by
    have hh:0≤ ∑ j∈ Finset.range (m+1),‖(descPochhammer ℝ j).eval (-1/2)‖ :=
      Finset.sum_nonneg (fun _ _=>norm_nonneg _)
    dsimp only [D]
    linarith
  have hDj {j:ℕ} (hj:j≤ m):‖(descPochhammer ℝ j).eval (-1/2)‖ ≤ D:=by
    have hh:=Finset.single_le_sum (fun i (_:i∈ Finset.range (m+1))=>
      norm_nonneg ((descPochhammer ℝ i).eval (-1/2))) (Finset.mem_range.mpr (by omega:j < m+1))
    dsimp only [D]
    linarith
  refine ⟨D,hD,?_⟩
  intro U hU s C K f hs hC hK hf hpos hi hb
  have hg:ContDiffOn ℝ ∞ (fun y:ℝ=>y^(-1/2:ℝ)) (Ioi 0):=by
    intro x hx
    exact (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hx)).contDiffWithinAt
  have hd: ∀ j≤ m,∀ x∈ U,
      ‖iteratedFDerivWithin ℝ j (fun y:ℝ=>y^(-1/2:ℝ)) (Ioi 0) (f x)‖ ≤ D*K^(m+1):=by
    intro j hj x hx
    rw [ZFG j (hpos x hx)]
    exact mul_le_mul (hDj hj) (zY4 (hpos x hx) hK (hi x hx) hj)
      (Real.rpow_nonneg (hpos x hx).le _) (zero_le_one.trans hD)
  have hbound:=hb.comp hU isOpen_Ioi.uniqueDiffOn hs hC (by positivity:0≤ D*K^(m+1))
    hf hg hpos hd
  have hbound':WB U s m ((m.factorial:ℝ)*D*K^(m+1)*C^m)
      ((fun y:ℝ=>y^(-1/2:ℝ)) ∘ f):=by
    convert hbound using 1
    ring
  apply hbound'.congr
  intro x hx
  simp only [Function.comp_apply,Real.sqrt_eq_rpow]
  rw [show (-1/2:ℝ)= -(1/2) by ring,Real.rpow_neg (hpos x hx).le]
end WE
end SR
end
section
open Set
open scoped ContDiff BigOperators
namespace SR
namespace WE
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma zdM {ι:Type*} [Fintype ι] {U:Set E} {f g:E→ ι→ ℝ}
    (hf:ContDiffOn ℝ ∞ f U) (hg:ContDiffOn ℝ ∞ g U):
    ContDiffOn ℝ ∞ (fun x=>dotProduct (f x) (g x)) U:=
  ContDiffOn.sum (fun i _=>(contDiffOn_pi.mp hf i).mul (contDiffOn_pi.mp hg i))
lemma WB.zsY {ι:Type*} [Fintype ι] {U:Set E}
    (hU:UniqueDiffOn ℝ U) {s C D:ℝ} {m:ℕ} {f:E→ ℝ} {g:E→ ι→ ℝ}
    (hs:0 < s) (hC:0≤ C) (hD:0≤ D)
    (hf:ContDiffOn ℝ ∞ f U) (hg:ContDiffOn ℝ ∞ g U)
    (hbf:WB U s m C f) (hbg:WB U s m D g):
    WB U s m (2^m*C*D) (fun x=>f x • g x):=by
  apply WB.pi hU hs (by positivity)
  · intro i
    exact hf.mul (contDiffOn_pi.mp hg i)
  · intro i
    exact hbf.mul_real hU hs.le hC hD hf (contDiffOn_pi.mp hg i)
      (hbg.component hU hs.le hD hg i)
end WE
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace RM
open WE
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def zfl (m:ℕ) (C:ℝ):ℝ:=4*(2^m*C*C)
public def zoh (m:ℕ) (C:ℝ):ℝ:=1+2*(2^m*zfl m C*zfl m C)
public def zo2 (m:ℕ) (C K:ℝ):ℝ:=
  (m.factorial:ℝ)^2*K^(m+1)*(zoh m C)^m
public def zmT (m:ℕ) (C K:ℝ):ℝ:=2^m*zoh m C*zo2 m C K
public def zfK (m:ℕ) (C K:ℝ):ℝ:=C+2*(2^m*zmT m C K*C)
lemma zrT (m:ℕ) {C:ℝ} (hC:0≤ C):0≤ zfl m C:=by
  unfold zfl
  positivity
lemma zA3 (m:ℕ) {C:ℝ} (hC:0≤ C):1≤ zoh m C:=by
  have hd:=zrT m hC
  unfold zoh
  have hh:0≤ 2*(2^m*zfl m C*zfl m C):=by positivity
  linarith
lemma zzY (m:ℕ) {C K:ℝ} (hC:0≤ C) (hK:0≤ K):
    0≤ zo2 m C K:=by
  have hd:=(zA3 m hC).trans' zero_le_one
  unfold zo2
  positivity
lemma zEN (m:ℕ) {C K:ℝ} (hC:0≤ C) (hK:0≤ K):
    0≤ zmT m C K:=by
  have hq:=(zA3 m hC).trans' zero_le_one
  have hi:=zzY m hC hK
  unfold zmT
  positivity
lemma zyk {U:Set E} (hU:UniqueDiffOn ℝ U)
    {s C:ℝ} {m:ℕ} (hs:0≤ s) (hC:0≤ C)
    {X Y Z W:E→ RVec 4}
    (hX:ContDiffOn ℝ ∞ X U) (hY:ContDiffOn ℝ ∞ Y U)
    (hZ:ContDiffOn ℝ ∞ Z U) (hW:ContDiffOn ℝ ∞ W U)
    (bX:WB U s m C X) (bY:WB U s m C Y)
    (bZ:WB U s m C Z) (bW:WB U s m C W):
    WB U s m (zoh m C)
      (fun x=>(X x ⬝ᵥ Y x)*(Z x ⬝ᵥ W x)-(X x ⬝ᵥ Z x)*(Y x ⬝ᵥ W x)):=by
  have hd:=zrT m hC
  have bd (A B:E→ RVec 4) (hA:ContDiffOn ℝ ∞ A U) (hB:ContDiffOn ℝ ∞ B U)
      (bA:WB U s m C A) (bB:WB U s m C B):
      WB U s m (zfl m C) (fun x=>A x ⬝ᵥ B x):=
    bA.znS hU hs hC hC hA hB bB
  have hleft:=(bd X Y hX hY bX bY).mul_real hU hs hd hd
    (zdM hX hY) (zdM hZ hW) (bd Z W hZ hW bZ bW)
  have hright:=(bd X Z hX hZ bX bZ).mul_real hU hs hd hd
    (zdM hX hZ) (zdM hY hW) (bd Y W hY hW bY bW)
  exact (hleft.sub hU hs
    ((zdM hX hY).mul (zdM hZ hW))
    ((zdM hX hZ).mul (zdM hY hW)) hright).mono_const (by
      unfold zoh
      linarith)
lemma Zja {U:Set E} (hU:UniqueDiffOn ℝ U)
    {s C K:ℝ} {m:ℕ} (hs:0 < s) (hC:1≤ C) (hK:1≤ K)
    {X Y W:E→ RVec 4}
    (hX:ContDiffOn ℝ ∞ X U) (hY:ContDiffOn ℝ ∞ Y U) (hW:ContDiffOn ℝ ∞ W U)
    (bX:WB U s m C X) (bY:WB U s m C Y)
    (bW:WB U s m C W)
    (hne: ∀ x∈ U,NF.gramDet (X x) (Y x)≠ 0)
    (hInv: ∀ x∈ U,‖(NF.gramDet (X x) (Y x))⁻¹‖ ≤ K):
    WB U s m (zfK m C K) (fun x=>zaQ (X x) (Y x) (W x)):=by
  have hC0:0≤ C:=zero_le_one.trans hC
  have hK0:0≤ K:=zero_le_one.trans hK
  have hquad:=zA3 m hC0
  have hq0:=zero_le_one.trans hquad
  have hG:ContDiffOn ℝ ∞ (fun x=>NF.gramDet (X x) (Y x)) U:=
    ((zdM hX hX).mul (zdM hY hY)).sub
      ((zdM hX hY).pow 2)
  have bG:WB U s m (zoh m C)
      (fun x=>NF.gramDet (X x) (Y x)):=by
    convert zyk hU hs.le hC0 hX hX hY hY bX bX bY bY using 1
    funext x
    unfold NF.gramDet
    ring
  have bInv:WB U s m (zo2 m C K)
      (fun x=>(NF.gramDet (X x) (Y x))⁻¹):=
    bG.zwN hU hs hquad hK hG hne hInv
  have hGI:=hG.inv hne
  have bnX:=zyk hU hs.le hC0 hY hY hX hW bY bY bX bW
  have bnY:=zyk hU hs.le hC0 hX hX hY hW bX bX bY bW
  have hnX:=((zdM hY hY).mul (zdM hX hW)).sub
    ((zdM hY hX).mul (zdM hY hW))
  have hnY:=((zdM hX hX).mul (zdM hY hW)).sub
    ((zdM hX hY).mul (zdM hX hW))
  have bi:=zzY m hC0 hK0
  have blX:=bnX.mul_real hU hs.le hq0 bi hnX hGI bInv
  have blY:=bnY.mul_real hU hs.le hq0 bi hnY hGI bInv
  have hlX:=hnX.mul hGI
  have hlY:=hnY.mul hGI
  have hbl:=zEN m hC0 hK0
  have btX:=blX.zsY hU hs hbl hC0 hlX hX bX
  have btY:=blY.zsY hU hs hbl hC0 hlY hY bY
  have hout:=(bW.sub hU hs.le hW (hlX.smul hX) btX).sub hU hs.le
    (hW.sub (hlX.smul hX)) (hlY.smul hY) btY
  have hout':=hout.mono_const (show C+2^m*zmT m C K*C+2^m*zmT m C K*C≤
      zfK m C K from by unfold zfK; ring_nf; rfl)
  apply hout'.congr
  intro x hx
  change zaQ (X x) (Y x) (W x)=
    W x-(((Y x ⬝ᵥ Y x)*(X x ⬝ᵥ W x)-(Y x ⬝ᵥ X x)*(Y x ⬝ᵥ W x))*
      (NF.gramDet (X x) (Y x))⁻¹) • X x-
      (((X x ⬝ᵥ X x)*(Y x ⬝ᵥ W x)-(X x ⬝ᵥ Y x)*(X x ⬝ᵥ W x))*
        (NF.gramDet (X x) (Y x))⁻¹) • Y x
  simp only [zaQ,div_eq_mul_inv,dotProduct_comm]
end RM
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace RM
open WE
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def zrM (m:ℕ) (C:ℝ):=2*(2^m*C*C)
public def zAm (m:ℕ) (C:ℝ):=2^m*C*zrM m C
public def zj5 (m:ℕ) (C:ℝ):=3*zAm m C
lemma ZbL (m:ℕ) {C:ℝ} (hC:0≤ C):0≤ zj5 m C:=by
  unfold zj5 zAm zrM
  positivity
lemma zHM {U:Set E} (hU:UniqueDiffOn ℝ U)
    {s C:ℝ} {m:ℕ} (hs:0 < s) (hC:0≤ C)
    {X Y B:E→ RVec 4}
    (hX:ContDiffOn ℝ ∞ X U) (hY:ContDiffOn ℝ ∞ Y U) (hB:ContDiffOn ℝ ∞ B U)
    (bX:WB U s m C X) (bY:WB U s m C Y)
    (bB:WB U s m C B) (i j k:Fin 4):
    WB U s m (zj5 m C) (fun x=>NF.minor3 (X x) (Y x) (B x) i j k):=by
  have hy (a:Fin 4):=contDiffOn_pi.mp hY a
  have hb (a:Fin 4):=contDiffOn_pi.mp hB a
  have hx (a:Fin 4):=contDiffOn_pi.mp hX a
  have hcross (a b:Fin 4):=((hy a).mul (hb b)).sub ((hy b).mul (hb a))
  have bcross (a b:Fin 4):WB U s m (zrM m C)
      (fun x=>Y x a*B x b-Y x b*B x a):=by
    have h₁:=(bY.component hU hs.le hC hY a).mul_real hU hs.le hC hC (hy a) (hb b)
      (bB.component hU hs.le hC hB b)
    have h₂:=(bY.component hU hs.le hC hY b).mul_real hU hs.le hC hC (hy b) (hb a)
      (bB.component hU hs.le hC hB a)
    exact ((h₁.sub hU hs.le ((hy a).mul (hb b)) ((hy b).mul (hb a)) h₂).congr (fun _ _=>rfl)).mono_const (by unfold zrM; linarith)
  have hcb:0≤ zrM m C:=by unfold zrM; positivity
  have hterm (a b c:Fin 4):=(hx a).mul (hcross b c)
  have bterm (a b c:Fin 4):WB U s m (zAm m C)
      (fun x=>X x a*(Y x b*B x c-Y x c*B x b)):=
    (bX.component hU hs.le hC hX a).mul_real hU hs.le hC hcb (hx a) (hcross b c) (bcross b c)
  have ht:=((bterm i j k).sub hU hs.le (hterm i j k) (hterm j i k) (bterm j i k)).add
    hU hs.le ((hterm i j k).sub (hterm j i k)) (hterm k i j) (bterm k i j)
  convert ht using 1 <;> first | rfl | (unfold zj5; ring)
lemma ZqW {U:Set E} {X Y B:E→ RVec 4}
    (hX:ContDiffOn ℝ ∞ X U) (hY:ContDiffOn ℝ ∞ Y U) (hB:ContDiffOn ℝ ∞ B U):
    ContDiffOn ℝ ∞ (fun x=>NF.zf9 (X x) (Y x) (B x)) U:=by
  have hm (i j k:Fin 4):ContDiffOn ℝ ∞
      (fun x=>NF.minor3 (X x) (Y x) (B x) i j k) U:=by
    unfold NF.minor3
    fun_prop
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · exact (hm 1 2 3).neg
  · exact hm 0 2 3
  · exact (hm 0 1 3).neg
  · exact hm 0 1 2
lemma ZXP {U:Set E} (hU:UniqueDiffOn ℝ U)
    {s C:ℝ} {m:ℕ} (hs:0 < s) (hC:0≤ C)
    {X Y B:E→ RVec 4}
    (hX:ContDiffOn ℝ ∞ X U) (hY:ContDiffOn ℝ ∞ Y U) (hB:ContDiffOn ℝ ∞ B U)
    (bX:WB U s m C X) (bY:WB U s m C Y)
    (bB:WB U s m C B):
    WB U s m (zj5 m C) (fun x=>NF.zf9 (X x) (Y x) (B x)):=by
  have hminor (i j k:Fin 4):ContDiffOn ℝ ∞
      (fun x=>NF.minor3 (X x) (Y x) (B x) i j k) U:=by
    unfold NF.minor3
    fun_prop
  apply WB.pi hU hs (ZbL m hC)
  · intro i
    fin_cases i
    · exact (hminor 1 2 3).neg
    · exact hminor 0 2 3
    · exact (hminor 0 1 3).neg
    · exact hminor 0 1 2
  · intro i
    fin_cases i
    · exact (zHM hU hs hC hX hY hB bX bY bB 1 2 3).neg hU (hminor 1 2 3)
    · exact zHM hU hs hC hX hY hB bX bY bB 0 2 3
    · exact (zHM hU hs hC hX hY hB bX bY bB 0 1 3).neg hU (hminor 0 1 3)
    · exact zHM hU hs hC hX hY hB bX bY bB 0 1 2
end RM
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace RM
open WE
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma ZX7 (m:ℕ):
    ∃ D:ℝ,1≤ D∧ ∀ {U:Set E},UniqueDiffOn ℝ U→
    ∀ {s C K:ℝ} {X Y B:E→ RVec 4},0 < s→ 0≤ C→ 1≤ K→
      ContDiffOn ℝ ∞ X U→ ContDiffOn ℝ ∞ Y U→ ContDiffOn ℝ ∞ B U→
      WB U s m C X→ WB U s m C Y→ WB U s m C B→
      (∀ x∈ U,0 < NF.zf9 (X x) (Y x) (B x) ⬝ᵥ
        NF.zf9 (X x) (Y x) (B x))→
      (∀ x∈ U,(NF.zf9 (X x) (Y x) (B x) ⬝ᵥ
        NF.zf9 (X x) (Y x) (B x))⁻¹≤ K)→
      WB U s m
        (2^m*((m.factorial:ℝ)*D*K^(m+1)*(1+zfl m (zj5 m C))^m)*zj5 m C)
        (fun x=>NF.zkh (X x) (Y x) (B x)):=by
  obtain ⟨D,hD,hroot⟩:=Zi0 (E:=E) m
  refine ⟨D,hD,?_⟩
  intro U hU s C K X Y B hs hC hK hX hY hB bX bY bB hpos hi
  let P:E→ RVec 4:=fun x=>NF.zf9 (X x) (Y x) (B x)
  have hP:ContDiffOn ℝ ∞ P U:=ZqW hX hY hB
  have bP:WB U s m (zj5 m C) P:=
    ZXP hU hs hC hX hY hB bX bY bB
  have hPn:=ZbL m hC
  have hS:=zdM hP hP
  have bS:WB U s m (1+zfl m (zj5 m C)) (fun x=>P x ⬝ᵥ P x):=
    (bP.znS hU hs.le hPn hPn hP hP bP).mono_const (by
      change zfl m (zj5 m C)≤ 1+zfl m (zj5 m C)
      linarith)
  have hS1:1≤ 1+zfl m (zj5 m C):=by
    have hh:=zrT m hPn
    linarith
  have br:=hroot hU hs hS1 hK hS hpos hi bS
  have hrootSmooth:=(hS.sqrt (fun x hx=>(hpos x hx).ne')).inv
    (fun x hx=>(Real.sqrt_pos.mpr (hpos x hx)).ne')
  exact br.zsY hU hs (by positivity) hPn hrootSmooth hP bP
end RM
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace RM
open SM WE
public def zt6 (m:ℕ) (C K:ℝ):ℝ:=1+C+zfK m C K
public def zzL (m:ℕ) (D C K:ℝ):ℝ:=
  let A:=zt6 m C K
  2^m*((m.factorial:ℝ)*D*(K^2)^(m+1)*(1+zfl m (zj5 m A))^m)*zj5 m A
lemma ZaS (m:ℕ) {C K:ℝ} (hC:0≤ C) (hK:0≤ K):
    0≤ zfK m C K:=by
  have hh:=zEN m hC hK
  unfold zfK
  positivity
lemma ZJ7 (m:ℕ):
    ∃ D:ℝ,1≤ D∧ ∀ {U:Set Base} {F:RField 4},ContDiff ℝ ∞ F→
      zb6 F U→ ∀ {s C K:ℝ},0 < s→ 1≤ C→ 1≤ K→
      WB U s m C (zbY F)→
      (∀ x∈ U,‖(NF.gramDet (zaa dx F x) (zaa dy F x))⁻¹‖ ≤ K)→
      (∀ x∈ U,(zgw F x ⬝ᵥ zgw F x)⁻¹≤ K)→
      WB U s m (zzL m D C K) (zdb F):=by
  obtain ⟨D,hD,hunit⟩:=ZX7 (E:=Base) m
  refine ⟨D,hD,?_⟩
  intro U F hF hU s C K hs hC hK hb hG hN
  have hC0:=zero_le_one.trans hC
  have hK0:=zero_le_one.trans hK
  have hj:ContDiffOn ℝ ∞ (zbY F) U:=(zrG hF).contDiffOn
  have hX:ContDiffOn ℝ ∞ (zaa dx F) U:=(zbK hF dx).contDiffOn
  have hY:ContDiffOn ℝ ∞ (zaa dy F) U:=(zbK hF dy).contDiffOn
  have hW:ContDiffOn ℝ ∞ (zaa dy (zaa dy F)) U:=
    (zbK (zbK hF dy) dy).contDiffOn
  have bX:WB U s m C (zaa dx F):=hb.component hU.isOpen.uniqueDiffOn hs.le hC0 hj 0
  have bY:WB U s m C (zaa dy F):=hb.component hU.isOpen.uniqueDiffOn hs.le hC0 hj 1
  have bW:WB U s m C (zaa dy (zaa dy F)):=
    hb.component hU.isOpen.uniqueDiffOn hs.le hC0 hj 4
  have bN:WB U s m (zfK m C K) (zgw F):=
    Zja hU.isOpen.uniqueDiffOn hs hC hK hX hY hW bX bY bW hU.determinant hG
  have hNs:=zTU hF hU
  let A:=zt6 m C K
  have hnn:=ZaS m hC0 hK0
  have hA:0≤ A:=by dsimp [A,zt6]; linarith
  have hCA:C≤ A:=by dsimp [A,zt6]; linarith
  have hNA:zfK m C K≤ A:=by dsimp [A,zt6]; linarith
  have hK2:1≤ K^2:=by nlinarith
  apply hunit hU.isOpen.uniqueDiffOn hs hA hK2 hX hY hNs
    (bX.mono_const hCA) (bY.mono_const hCA) (bN.mono_const hNA)
  · intro x hx
    exact NF.zM5 (hU.determinant x hx) (hU.good x hx)
      (zgb _ _ _ (hU.determinant x hx)).1
      (zgb _ _ _ (hU.determinant x hx)).2
  · intro x hx
    have hn:=zgb (zaa dx F x) (zaa dy F x)
      (zaa dy (zaa dy F) x) (hU.determinant x hx)
    change zaa dx F x ⬝ᵥ zgw F x=0∧
      zaa dy F x ⬝ᵥ zgw F x=0 at hn
    have hgpos:=NF.zLz (hU.determinant x hx)
    have he:NF.zf9 (zaa dx F x) (zaa dy F x) (zgw F x) ⬝ᵥ
        NF.zf9 (zaa dx F x) (zaa dy F x) (zgw F x)=
        NF.gramDet (zaa dx F x) (zaa dy F x)*
          (zgw F x ⬝ᵥ zgw F x):=by
      rw [NF.perp_sq,hn.1,hn.2]
      ring
    rw [he,mul_inv_rev]
    have hgb:(NF.gramDet (zaa dx F x) (zaa dy F x))⁻¹≤ K:=
      (le_abs_self _).trans (hG x hx)
    simpa only [pow_two] using mul_le_mul (hN x hx) hgb
      (inv_nonneg.mpr hgpos.le) hK0
end RM
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace RM
open WE
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def zuW (X Y W:RVec 4):ℝ:=
  ((Y ⬝ᵥ Y)*(X ⬝ᵥ W)-(X ⬝ᵥ Y)*(Y ⬝ᵥ W))/NF.gramDet X Y
public def zxt (X Y W:RVec 4):ℝ:=
  ((X ⬝ᵥ X)*(Y ⬝ᵥ W)-(X ⬝ᵥ Y)*(X ⬝ᵥ W))/NF.gramDet X Y
lemma ZiZ {U:Set E} (hU:UniqueDiffOn ℝ U)
    {s C K:ℝ} {m:ℕ} (hs:0 < s) (hC:1≤ C) (hK:1≤ K)
    {X Y:E→ RVec 4} (hX:ContDiffOn ℝ ∞ X U) (hY:ContDiffOn ℝ ∞ Y U)
    (bX:WB U s m C X) (bY:WB U s m C Y)
    (hne: ∀ x∈ U,NF.gramDet (X x) (Y x)≠ 0)
    (hInv: ∀ x∈ U,‖(NF.gramDet (X x) (Y x))⁻¹‖ ≤ K):
    WB U s m (zo2 m C K)
      (fun x=>(NF.gramDet (X x) (Y x))⁻¹):=by
  have hG:ContDiffOn ℝ ∞ (fun x=>NF.gramDet (X x) (Y x)) U:=
    ((zdM hX hX).mul (zdM hY hY)).sub
      ((zdM hX hY).pow 2)
  have bG:WB U s m (zoh m C)
      (fun x=>NF.gramDet (X x) (Y x)):=by
    convert zyk hU hs.le (zero_le_one.trans hC) hX hX hY hY bX bX bY bY using 1
    funext x
    unfold NF.gramDet
    ring
  exact bG.zwN hU hs (zA3 m (zero_le_one.trans hC)) hK hG hne hInv
lemma ZXT {U:Set E} (hU:UniqueDiffOn ℝ U)
    {s C K:ℝ} {m:ℕ} (hs:0 < s) (hC:1≤ C) (hK:1≤ K)
    {X Y W:E→ RVec 4}
    (hX:ContDiffOn ℝ ∞ X U) (hY:ContDiffOn ℝ ∞ Y U) (hW:ContDiffOn ℝ ∞ W U)
    (bX:WB U s m C X) (bY:WB U s m C Y)
    (bW:WB U s m C W)
    (hne: ∀ x∈ U,NF.gramDet (X x) (Y x)≠ 0)
    (hInv: ∀ x∈ U,‖(NF.gramDet (X x) (Y x))⁻¹‖ ≤ K):
    WB U s m (zmT m C K) (fun x=>zuW (X x) (Y x) (W x))∧
    WB U s m (zmT m C K) (fun x=>zxt (X x) (Y x) (W x)):=by
  have hC0:=zero_le_one.trans hC
  have hK0:=zero_le_one.trans hK
  have hq:=zero_le_one.trans (zA3 m hC0)
  have hi:=zzY m hC0 hK0
  have hG:ContDiffOn ℝ ∞ (fun x=>NF.gramDet (X x) (Y x)) U:=
    ((zdM hX hX).mul (zdM hY hY)).sub
      ((zdM hX hY).pow 2)
  have hGI:=hG.inv hne
  have bInv:=ZiZ hU hs hC hK hX hY bX bY hne hInv
  have hnX:=((zdM hY hY).mul (zdM hX hW)).sub
    ((zdM hY hX).mul (zdM hY hW))
  have hnY:=((zdM hX hX).mul (zdM hY hW)).sub
    ((zdM hX hY).mul (zdM hX hW))
  have bnx:=zyk hU hs.le hC0 hY hY hX hW bY bY bX bW
  have bny:=zyk hU hs.le hC0 hX hX hY hW bX bX bY bW
  constructor
  · apply (bnx.mul_real hU hs.le hq hi hnX hGI bInv).congr
    intro x hx
    change zuW (X x) (Y x) (W x)=_
    simp only [zuW,div_eq_mul_inv,dotProduct_comm]
    rfl
  · apply (bny.mul_real hU hs.le hq hi hnY hGI bInv).congr
    intro x hx
    change zxt (X x) (Y x) (W x)=_
    rfl
end RM
end SR
end
section
open scoped Matrix
namespace SR
namespace RM
open SM
public def zGk (X Y:RVec 4):RVec 4:=
  ((Y ⬝ᵥ Y)/NF.gramDet X Y) • X+(-(X ⬝ᵥ Y)/NF.gramDet X Y) • Y
public def zGl (X Y:RVec 4):RVec 4:=
  (-(X ⬝ᵥ Y)/NF.gramDet X Y) • X+((X ⬝ᵥ X)/NF.gramDet X Y) • Y
public def zfe (J:zeL) (i:Fin 5):=zaQ (J 0) (J 1) (J i)
public def zxx (J:zeL):Fin 8→ ℝ:=
  ![zuW (J 0) (J 1) (J 2),zxt (J 0) (J 1) (J 2),
    zuW (J 0) (J 1) (J 3),zxt (J 0) (J 1) (J 3),
    zuW (J 0) (J 1) (J 4),zxt (J 0) (J 1) (J 4),
    (zfe J 2 ⬝ᵥ zfe J 4)/(zfe J 4 ⬝ᵥ zfe J 4),
    (zfe J 3 ⬝ᵥ zfe J 4)/(zfe J 4 ⬝ᵥ zfe J 4)]
public def zxy (J:zeL):Fin 5→ RVec 4:=
  ![zfe J 2,zfe J 3,zGk (J 0) (J 1),
    zGl (J 0) (J 1),
    (zfe J 4 ⬝ᵥ zfe J 4)⁻¹ • zfe J 4]
lemma Ze9 (J:zeL) (i:Fin 8):
    LowJet.zsR (zjo J) i=(zxx J i:ℂ):=by
  change LowJet.zsR (fun k=>complexify (J k)) i=_
  fin_cases i <;>
    simp [LowJet.zsR,zxx,zuW,
      zxt,liftX,liftY,znG,zrA,
      ← ztB,zfe]
lemma ZiD (J:zeL) (i:Fin 5) (a:Fin 4):
    LowJet.zrc (zjo J) i a=(zxy J i a:ℂ):=by
  change LowJet.zrc (fun k=>complexify (J k)) i a=_
  fin_cases i <;>
    simp [LowJet.zrc,zxy,
      zGk,zGl,zgT,liftX,liftY,znG,zrA,
      ← ztB,zfe]
end RM
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace RM
open WE
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def zon (m:ℕ) (C K:ℝ):=
  2*(2^m*(2^m*zfl m C*zo2 m C K)*C)
public def zw3 (m:ℕ) (C K:ℝ):=
  2^m*((m.factorial:ℝ)^2*K^(m+1)*(1+zfl m C)^m)*C
lemma ZXX {U:Set E} (hU:UniqueDiffOn ℝ U)
    {s C K:ℝ} {m:ℕ} (hs:0 < s) (hC:1≤ C) (hK:1≤ K)
    {X Y:E→ RVec 4} (hX:ContDiffOn ℝ ∞ X U) (hY:ContDiffOn ℝ ∞ Y U)
    (bX:WB U s m C X) (bY:WB U s m C Y)
    (hne: ∀ x∈ U,NF.gramDet (X x) (Y x)≠ 0)
    (hInv: ∀ x∈ U,‖(NF.gramDet (X x) (Y x))⁻¹‖ ≤ K):
    WB U s m (zon m C K) (fun x=>zGk (X x) (Y x))∧
    WB U s m (zon m C K) (fun x=>zGl (X x) (Y x)):=by
  have hC0:=zero_le_one.trans hC
  have hK0:=zero_le_one.trans hK
  have hdb:=zrT m hC0
  have hib:=zzY m hC0 hK0
  have hG:ContDiffOn ℝ ∞ (fun x=>NF.gramDet (X x) (Y x)) U:=
    ((zdM hX hX).mul (zdM hY hY)).sub
      ((zdM hX hY).pow 2)
  have hGI:=hG.inv hne
  have bi:=ZiZ hU hs hC hK hX hY bX bY hne hInv
  have bxx:WB U s m (zfl m C) (fun x=>X x ⬝ᵥ X x):=
    bX.znS hU hs.le hC0 hC0 hX hX bX
  have bxy:WB U s m (zfl m C) (fun x=>X x ⬝ᵥ Y x):=
    bX.znS hU hs.le hC0 hC0 hX hY bY
  have byy:WB U s m (zfl m C) (fun x=>Y x ⬝ᵥ Y x):=
    bY.znS hU hs.le hC0 hC0 hY hY bY
  have hxx:=(zdM hX hX).mul hGI
  have hxy:=(zdM hX hY).mul hGI
  have hyy:=(zdM hY hY).mul hGI
  have cxx:=bxx.mul_real hU hs.le hdb hib (zdM hX hX) hGI bi
  have cxy:=bxy.mul_real hU hs.le hdb hib (zdM hX hY) hGI bi
  have cyy:=byy.mul_real hU hs.le hdb hib (zdM hY hY) hGI bi
  have hc:0≤ 2^m*zfl m C*zo2 m C K:=by positivity
  have vxx:=cxx.zsY hU hs hc hC0 hxx hY bY
  have vyx:=cyy.zsY hU hs hc hC0 hyy hX bX
  have vxy:=cxy.zsY hU hs hc hC0 hxy hX bX
  have vyy:=cxy.zsY hU hs hc hC0 hxy hY bY
  constructor
  · have hh:=vyx.sub hU hs.le (hyy.smul hX) (hxy.smul hY) vyy
    have hh':WB U s m (zon m C K)
        (fun x=>((Y x ⬝ᵥ Y x)*(NF.gramDet (X x) (Y x))⁻¹) • X x-
          ((X x ⬝ᵥ Y x)*(NF.gramDet (X x) (Y x))⁻¹) • Y x):=by
      exact (hh.congr (fun _ _=>rfl)).mono_const (by unfold zon; linarith)
    apply hh'.congr
    intro x hx
    simp [zGk,div_eq_mul_inv,sub_eq_add_neg]
  · have hh:=vxx.sub hU hs.le (hxx.smul hY) (hxy.smul hX) vxy
    have hh':WB U s m (zon m C K)
        (fun x=>((X x ⬝ᵥ X x)*(NF.gramDet (X x) (Y x))⁻¹) • Y x-
          ((X x ⬝ᵥ Y x)*(NF.gramDet (X x) (Y x))⁻¹) • X x):=by
      exact (hh.congr (fun _ _=>rfl)).mono_const (by unfold zon; linarith)
    apply hh'.congr
    intro x hx
    simp [zGl,div_eq_mul_inv,sub_eq_add_neg,add_comm]
lemma ZX8 {U:Set E} (hU:UniqueDiffOn ℝ U)
    {s C K:ℝ} {m:ℕ} (hs:0 < s) (hC:0≤ C) (hK:1≤ K)
    {V:E→ RVec 4} (hV:ContDiffOn ℝ ∞ V U) (bV:WB U s m C V)
    (hpos: ∀ x∈ U,0 < V x ⬝ᵥ V x) (hi: ∀ x∈ U,(V x ⬝ᵥ V x)⁻¹≤ K):
    WB U s m (zw3 m C K) (fun x=>(V x ⬝ᵥ V x)⁻¹ • V x):=by
  have hdot:=zdM hV hV
  have hd:=zrT m hC
  have bdot:WB U s m (1+zfl m C) (fun x=>V x ⬝ᵥ V x):=
    (bV.znS hU hs.le hC hC hV hV bV).mono_const (by change zfl m C≤ _; linarith)
  have hinv: ∀ x∈ U,‖(V x ⬝ᵥ V x)⁻¹‖ ≤ K:=by
    intro x hx
    simpa only [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (hpos x hx).le)] using hi x hx
  have bi:=bdot.zwN hU hs (by linarith:1≤ 1+zfl m C) hK hdot
    (fun x hx=>(hpos x hx).ne') hinv
  exact bi.zsY hU hs (by positivity) hC (hdot.inv (fun x hx=>(hpos x hx).ne')) hV bV
end RM
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace RM
open WE
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def zw4 (m:ℕ) (C K:ℝ):=
  2^m*zfl m C*((m.factorial:ℝ)^2*K^(m+1)*(1+zfl m C)^m)
public def zlu (m:ℕ) (C K:ℝ):=
  1+zmT m C K+zfK m C K+zon m C K+
    zw3 m (zfK m C K) K+zw4 m (zfK m C K) K
lemma Zek (m:ℕ) {C K:ℝ} (hC:0≤ C) (hK:0≤ K):
    1≤ zlu m C K∧
    zmT m C K≤ zlu m C K∧
    zfK m C K≤ zlu m C K∧
    zon m C K≤ zlu m C K∧
    zw3 m (zfK m C K) K≤ zlu m C K∧
    zw4 m (zfK m C K) K≤ zlu m C K:=by
  have hl:=zEN m hC hK
  have hn:0≤ zfK m C K:=by unfold zfK; positivity
  have hi:=zzY m hC hK
  have hd:=zrT m hC
  have hdn:=zrT m hn
  have ht:0≤ zon m C K:=by unfold zon; positivity
  have hnd:0≤ zw3 m (zfK m C K) K:=by unfold zw3; positivity
  have hnr:0≤ zw4 m (zfK m C K) K:=by unfold zw4; positivity
  unfold zlu
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith
lemma ZXU {U:Set E} (hU:UniqueDiffOn ℝ U)
    {J:E→ zeL} (hJ:ContDiff ℝ ∞ J) {s C K:ℝ} {m:ℕ}
    (hs:0 < s) (hC:1≤ C) (hK:1≤ K) (bJ:WB U s m C J)
    (hD: ∀ x∈ U,NF.gramDet (J x 0) (J x 1)≠ 0)
    (hN: ∀ x∈ U,zfe (J x) 4≠ 0)
    (hGD: ∀ x∈ U,‖(NF.gramDet (J x 0) (J x 1))⁻¹‖ ≤ K)
    (hGN: ∀ x∈ U,‖(zfe (J x) 4 ⬝ᵥ zfe (J x) 4)⁻¹‖ ≤ K):
    (∀ i,WB U s m (zlu m C K) (fun x=>zxx (J x) i))∧
    (∀ i,WB U s m (zlu m C K) (fun x=>zxy (J x) i)):=by
  have hC0:=zero_le_one.trans hC
  have hK0:=zero_le_one.trans hK
  have hJs (i:Fin 5):ContDiff ℝ ∞ (fun x=>J x i):=contDiff_pi.mp hJ i
  have bj (i:Fin 5):=bJ.component hU hs.le hC0 hJ.contDiffOn i
  have bc (i:Fin 5):=ZXT hU hs hC hK
    (hJs 0).contDiffOn (hJs 1).contDiffOn (hJs i).contDiffOn (bj 0) (bj 1) (bj i) hD hGD
  have bN (i:Fin 5):WB U s m (zfK m C K) (fun x=>zfe (J x) i):=
    Zja hU hs hC hK (hJs 0).contDiffOn (hJs 1).contDiffOn
      (hJs i).contDiffOn (bj 0) (bj 1) (bj i) hD hGD
  have hNs (i:Fin 5):ContDiffOn ℝ ∞ (fun x=>zfe (J x) i) U:=by
    intro x hx
    exact (zgI (hJs 0).contDiffAt (hJs 1).contDiffAt
      (hJs i).contDiffAt (hD x hx)).contDiffWithinAt
  have hn0:0≤ zfK m C K:=by
    have hh:=zEN m hC0 hK0
    unfold zfK
    positivity
  have hd0:=zrT m hn0
  have hpos: ∀ x∈ U,0 < zfe (J x) 4 ⬝ᵥ zfe (J x) 4:=by
    intro x hx
    have hh:0≤ zfe (J x) 4 ⬝ᵥ zfe (J x) 4:=
      Finset.sum_nonneg (fun i _=>mul_self_nonneg _)
    exact hh.lt_of_ne' ((dotProduct_self_eq_zero).not.mpr (hN x hx))
  have hplain: ∀ x∈ U,(zfe (J x) 4 ⬝ᵥ zfe (J x) 4)⁻¹≤ K:=
    fun x hx=>(le_abs_self _).trans (hGN x hx)
  have hsq:=zdM (hNs 4) (hNs 4)
  have bsq:WB U s m (1+zfl m (zfK m C K))
      (fun x=>zfe (J x) 4 ⬝ᵥ zfe (J x) 4):=
    ((bN 4).znS hU hs.le hn0 hn0 (hNs 4) (hNs 4) (bN 4)).mono_const (by
      change zfl m (zfK m C K)≤ _
      linarith)
  have binv:=bsq.zwN hU hs (by linarith:1≤ 1+zfl m (zfK m C K))
    hK hsq (fun x hx=>(hpos x hx).ne') hGN
  have hsqi:=hsq.inv (fun x hx=>(hpos x hx).ne')
  have hbi:0≤ (m.factorial:ℝ)^2*K^(m+1)*(1+zfl m (zfK m C K))^m:=by positivity
  have bratio (i:Fin 5):WB U s m (zw4 m (zfK m C K) K)
      (fun x=>(zfe (J x) i ⬝ᵥ zfe (J x) 4)/
        (zfe (J x) 4 ⬝ᵥ zfe (J x) 4)):=by
    have hh:=((bN i).znS hU hs.le hn0 hn0 (hNs i) (hNs 4) (bN 4)).mul_real
      hU hs.le hd0 hbi (zdM (hNs i) (hNs 4)) hsqi binv
    exact hh.congr (fun x hx=>div_eq_mul_inv _ _)
  have bduals:=ZXX hU hs hC hK (hJs 0).contDiffOn (hJs 1).contDiffOn
    (bj 0) (bj 1) hD hGD
  have bnormal:=ZX8 hU hs hn0 hK (hNs 4) (bN 4) hpos hplain
  obtain ⟨_,hbl,hbn,hbt,hbnd,hbnr⟩:=Zek m hC0 hK0
  constructor
  · intro i
    fin_cases i
    · exact (bc 2).1.mono_const hbl
    · exact (bc 2).2.mono_const hbl
    · exact (bc 3).1.mono_const hbl
    · exact (bc 3).2.mono_const hbl
    · exact (bc 4).1.mono_const hbl
    · exact (bc 4).2.mono_const hbl
    · exact (bratio 2).mono_const hbnr
    · exact (bratio 3).mono_const hbnr
  · intro i
    fin_cases i
    · exact (bN 2).mono_const hbn
    · exact (bN 3).mono_const hbn
    · exact bduals.1.mono_const hbt
    · exact bduals.2.mono_const hbt
    · exact bnormal.mono_const hbnd
end RM
end SR
end
section
namespace SR
namespace RM
public def zar (f:ℝ→ ℝ):Prop:=
  ∃ d:ℕ,∃ C:ℝ,1≤ C∧ ∀ x:ℝ,1≤ x→ 0≤ f x∧f x≤ C*x^d
lemma za4 {c:ℝ} (hc:0≤ c):zar (fun _=>c):=by
  exact ⟨0,max 1 c,le_max_left _ _,fun x _=>⟨hc,by
    simp only [pow_zero,mul_one]
    exact le_max_right (1:ℝ) c⟩⟩
lemma zga:zar (fun x=>x):=by
  exact ⟨1,1,le_rfl,fun x hx=>⟨zero_le_one.trans hx,by simp⟩⟩
lemma zar.add {f g:ℝ→ ℝ} (hf:zar f)
    (hg:zar g):zar (fun x=>f x+g x):=by
  obtain ⟨d,C,hC,hf⟩:=hf
  obtain ⟨e,D,hD,hg⟩:=hg
  refine ⟨d+e,C+D,by linarith,?_⟩
  intro x hx
  have hf':=hf x hx
  have hg':=hg x hx
  refine ⟨add_nonneg hf'.1 hg'.1,?_⟩
  calc
    f x+g x≤ C*x^d+D*x^e:=add_le_add hf'.2 hg'.2
    _≤ C*x^(d+e)+D*x^(d+e):=add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (Nat.le_add_right d e)) (zero_le_one.trans hC))
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (Nat.le_add_left e d)) (zero_le_one.trans hD))
    _=(C+D)*x^(d+e):=by ring
lemma zar.mul {f g:ℝ→ ℝ} (hf:zar f)
    (hg:zar g):zar (fun x=>f x*g x):=by
  obtain ⟨d,C,hC,hf⟩:=hf
  obtain ⟨e,D,hD,hg⟩:=hg
  refine ⟨d+e,C*D,by
    nlinarith [mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr hD)],?_⟩
  intro x hx
  have hf':=hf x hx
  have hg':=hg x hx
  refine ⟨mul_nonneg hf'.1 hg'.1,?_⟩
  calc
    f x*g x≤ (C*x^d)*(D*x^e):=mul_le_mul hf'.2 hg'.2 hg'.1
      (mul_nonneg (zero_le_one.trans hC) (pow_nonneg (zero_le_one.trans hx) _))
    _=(C*D)*x^(d+e):=by rw [pow_add]; ring
lemma zar.pow {f:ℝ→ ℝ} (hf:zar f) (n:ℕ):
    zar (fun x=>(f x)^n):=by
  obtain ⟨d,C,hC,hf⟩:=hf
  refine ⟨d*n,C^n,one_le_pow₀ hC,?_⟩
  intro x hx
  have hh:=hf x hx
  refine ⟨pow_nonneg hh.1 _,?_⟩
  calc
    (f x)^n≤ (C*x^d)^n:=pow_le_pow_left₀ hh.1 hh.2 _
    _=C^n*x^(d*n):=by rw [mul_pow,pow_mul]
lemma Zzr (m:ℕ) {D:ℝ} (hD:0≤ D):
    zar (fun x=>zzL m D x x):=by
  unfold zzL zt6 zj5 zAm zrM
    zfK zmT zo2 zoh zfl
  repeat first
    | exact zga
    | apply zar.add
    | apply zar.mul
    | apply zar.pow
    | (apply za4; positivity)
lemma ZN0 (m:ℕ):
    zar (fun x=>zlu m x x):=by
  unfold zlu zw4 zw3 zon
    zfK zmT zo2 zoh zfl
  repeat first
    | exact zga
    | apply zar.add
    | apply zar.mul
    | apply zar.pow
    | (apply za4; positivity)
end RM
end SR
end
section
namespace SR
namespace RM
lemma zar.of_le {f g:ℝ→ ℝ} (hg:zar g)
    (h0: ∀ x,1≤ x→ 0≤ f x) (hle: ∀ x,1≤ x→ f x≤ g x):
    zar f:=by
  obtain ⟨d,C,hC,hg⟩:=hg
  exact ⟨d,C,hC,fun x hx=>⟨h0 x hx,(hle x hx).trans (hg x hx).2⟩⟩
lemma zar.max {f g:ℝ→ ℝ} (hf:zar f)
    (hg:zar g):zar (fun x=>max (f x) (g x)):=by
  have hfn: ∀ x,1≤ x→ 0≤ f x:=by
    obtain ⟨_,_,_,h⟩:=hf
    exact fun x hx=>(h x hx).1
  have hgn: ∀ x,1≤ x→ 0≤ g x:=by
    obtain ⟨_,_,_,h⟩:=hg
    exact fun x hx=>(h x hx).1
  exact (hf.add hg).of_le (fun x hx=>(hfn x hx).trans (le_max_left _ _))
    (fun x hx=>max_le (le_add_of_nonneg_right (hgn x hx)) (le_add_of_nonneg_left (hfn x hx)))
lemma zar.sum {ι:Type*} (s:Finset ι) (f:ι→ ℝ→ ℝ)
    (hf: ∀ i∈ s,zar (f i)):
    zar (fun x=> ∑ i∈ s,f i x):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using za4 (show (0:ℝ)≤ 0 by rfl)
  | @insert i s hi ih=>
    have h:=(hf i (Finset.mem_insert_self i s)).add
      (ih (fun j hj=>hf j (Finset.mem_insert_of_mem hj)))
    simpa only [Finset.sum_insert hi] using h
end RM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM zai Set Filter
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] {ι:Type*} [Fintype ι]
lemma zW2 (p:ι→ M) (ψ:ι→ M→ ℝ)
    (hsource: ∀ i,tsupport (ψ i) ⊆ (chartAt Plane (p i)).source)
    (hcompact: ∀ i,HasCompactSupport (ψ i)):
    ∃ d L:ℝ,0 < d∧0 < L∧ ∀ i j:ι,
      ∀ x∈ ccV (p i) '' (tsupport (ψ i) ∩ tsupport (ψ j)),
        d≤ |zbJ (fderiv ℝ (zbL (p j) (p i)) x)| ∧
        ‖fderiv ℝ (zbL (p j) (p i)) x‖ ≤ L:=by
  classical
  have hs (i:ι):tsupport (ψ i) ⊆ (ccV (p i)).source:=by
    rw [zcD]
    exact hsource i
  have hb (a:ι × ι): ∃ d L:ℝ,0 < d∧0 < L∧
      ∀ x∈ ccV (p a.1) '' (tsupport (ψ a.1) ∩ tsupport (ψ a.2)),
        d≤ |zbJ (fderiv ℝ (zbL (p a.2) (p a.1)) x)| ∧
        ‖fderiv ℝ (zbL (p a.2) (p a.1)) x‖ ≤ L:=by
    have hK:=(hcompact a.1).inter_right (isClosed_tsupport (ψ a.2))
    exact zDv (p a.2) (p a.1)
      (zJI hK (p a.1) (fun x hx=>hs a.1 hx.1))
      (zDo (p a.2) (p a.1)
        (fun x hx=>hs a.1 hx.1) (fun x hx=>hs a.2 hx.2))
  choose d L hd hL hbound using hb
  obtain ⟨d₀,hd₀,_,hle⟩:=zgo d hd
  refine ⟨d₀,1+∑ a,L a,hd₀,?_,?_⟩
  · have hn:0≤ ∑ a,L a:=Finset.sum_nonneg (fun a _=>le_of_lt (hL a))
    linarith
  · intro i j x hx
    refine ⟨(hle (i,j)).trans ((hbound (i,j) x hx).1),?_⟩
    have hsL:L (i,j)≤ ∑ a,L a:=
      Finset.single_le_sum (fun a _=>le_of_lt (hL a)) (Finset.mem_univ (i,j))
    exact ((hbound (i,j) x hx).2).trans (by linarith)
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM zai Set Filter zbj
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [CompactSpace M]
  {ι:Type*} [Fintype ι]
public abbrev zcQ:=ι × (Index × Fin 3)
public def zcc (F:M→ Space) (p a:M):Fin 3→ RVec 4:=
  zak (zaG F p) (ccV p a)
public def zk9 (F:M→ Space) (p a:M):ℝ:=
  NF.gramDet (zaa dx (zaG F p) (ccV p a))
    (zaa dy (zaG F p) (ccV p a))
public def zhb (p:ι→ M) (ψ:ι→ M→ ℝ) (s:ι→ Finset Index)
    (h:ℝ) (a:zcQ (ι:=ι)) (q:M):Prop:=
  a.2.1∈ s a.1∧q∈ tsupport (zds (p a.1) (ψ a.1) (s a.1) h a.2.1)
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zai
open SM RM
lemma ZaR {n:ℕ} (B:Fin 3→ RVec n) (v:Base):
    ‖zaF B v‖ ≤ 4*‖B‖*‖v‖^2:=by
  have h1: |v.1| ≤ ‖v‖ :=by simpa only [Real.norm_eq_abs] using norm_fst_le v
  have h2: |v.2| ≤ ‖v‖ :=by simpa only [Real.norm_eq_abs] using norm_snd_le v
  have hq1: |v.1^2| ≤ ‖v‖^2:=by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hq2: |v.2^2| ≤ ‖v‖^2:=by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have hm: |2*v.1*v.2| ≤ 2*‖v‖^2:=by
    simp only [abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)]
    nlinarith [mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg v)]
  unfold zaF
  calc
    _≤ (‖v.1^2 • B 0‖+‖(2*v.1*v.2) • B 1‖)+‖v.2^2 • B 2‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _≤ (‖v‖^2*‖B‖+(2*‖v‖^2)*‖B‖)+‖v‖^2*‖B‖ :=by
      simp only [norm_smul,Real.norm_eq_abs]
      gcongr
      · exact norm_le_pi_norm B 0
      · exact norm_le_pi_norm B 1
      · exact norm_le_pi_norm B 2
    _=_:=by ring
lemma ZaQ (ξ:Base):‖(-ξ.2,ξ.1)‖ =‖ξ‖ :=by
  simp only [Prod.norm_def,norm_neg]
  exact max_comm _ _
end zai
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM zai Set zbj WE
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  {ι:Type*} [Fintype ι]
public def zk5 (p:ι→ M) (ψ:ι→ M→ ℝ) (s:ι→ Finset Index)
    (h κ:ℝ) (ξ:zcQ (ι:=ι)→ SM.Base) (w:zcQ (ι:=ι)→ ℝ)
    (G:M→ Space):Prop:=
  ∀ a b j q,a≠ b→ zhb p ψ s h a q→ zhb p ψ s h b q→
    q∈ tsupport (ψ j)→
    κ*‖zcc G (p j) q‖ ≤ ‖zaF (zcc G (p j) q)
      (-(w a • zcE (p a.1) (p j) (ξ a) q +
         w b • zcE (p b.1) (p j) (ξ b) q).2,
        (w a • zcE (p a.1) (p j) (ξ a) q +
         w b • zcE (p b.1) (p j) (ξ b) q).1)‖ ∧
    κ*‖zcc G (p j) q‖ ≤ ‖zaF (zcc G (p j) q)
      (-(w a • zcE (p a.1) (p j) (ξ a) q -
         w b • zcE (p b.1) (p j) (ξ b) q).2,
        (w a • zcE (p a.1) (p j) (ξ a) q -
         w b • zcE (p b.1) (p j) (ξ b) q).1)‖ ∧
    Good (zcc G (p j) q)
      (w a • zcE (p a.1) (p j) (ξ a) q + w b • zcE (p b.1) (p j) (ξ b) q)∧
    Good (zcc G (p j) q)
      (w a • zcE (p a.1) (p j) (ξ a) q - w b • zcE (p b.1) (p j) (ξ b) q)
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zai
open SM RM
lemma Zew {n:ℕ} (B:Fin 3→ RVec n) (ξ:Base)
    {ε:ℝ} (hB:B≠ 0)
    (hmargin:ε*‖B‖ ≤ ‖zaF B (-ξ.2,ξ.1)‖):
    ε≤ 4*‖ξ‖^2:=by
  have hlen:=ZaR B (-ξ.2,ξ.1)
  rw [ZaQ] at hlen
  have hh:ε*‖B‖ ≤ (4*‖ξ‖^2)*‖B‖ :=hmargin.trans (by nlinarith [hlen])
  exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hB)).mp hh
lemma Zej {n:ℕ} (B:Fin 3→ RVec n) (ξ:Base)
    {ε b:ℝ} (hε:0 < ε) (hb:0 < b) (hB:b≤ ‖B‖)
    (hmargin:ε*‖B‖ ≤ ‖zaF B (-ξ.2,ξ.1)‖):
    ‖zaF B (-ξ.2,ξ.1)‖⁻¹≤ (ε*b)⁻¹:=by
  have hp:=(mul_pos hε hb).trans_le ((mul_le_mul_of_nonneg_left hB hε.le).trans hmargin)
  simpa only [one_div] using one_div_le_one_div_of_le (mul_pos hε hb)
    ((mul_le_mul_of_nonneg_left hB hε.le).trans hmargin)
end zai
end SR
end
section
open Set Filter Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP JP.Perturbation zae
local instance Xym:NormedAddCommGroup TF:=inferInstance
local instance Xyn:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance Xyk: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xyo (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance Xyp (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
end FS
end SR
end
section
open Set
namespace SR
namespace zai
open SM RM
public def zuU (A:zaS→L[ℝ] zaS):zaS→L[ℝ] zaS:=
  (((A dx).1 • ContinuousLinearMap.fst ℝ ℝ ℝ) +
    ((A dx).2 • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
  (((A dy).1 • ContinuousLinearMap.fst ℝ ℝ ℝ) +
    ((A dy).2 • ContinuousLinearMap.snd ℝ ℝ ℝ))
end zai
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace SM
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
end SM
end SR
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
namespace SR
namespace zdV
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
end zdV
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zdV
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
end zdV
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zae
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
end zae
end SR
end
section
namespace SR
namespace SM
open RM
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
end SM
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open JP JP.Perturbation zae
local instance Xi7:NormedAddCommGroup TF:=inferInstance
local instance Xi8:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xi5: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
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
local instance Xjq: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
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
end FS
end SR
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace zbj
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
end zbj
end SR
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
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace RM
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
end RM
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace RM
open SM zai WE
public def zFu (m:ℕ) (B:ℝ):ℝ:=
  1+B*B^(m+2)+4*B^5+16*B^10
end RM
end SR
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace zbj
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
end zbj
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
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
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Filter
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open SM RM zai zbj JP JP.Perturbation
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zhK {s:A.centers→ Finset Index} (a:A.zem s):
    zcQ (ι:=A.centers):=(a.1,a.2.1.val,a.2.2)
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
end zai
end SR
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
namespace Perturbation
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
end Perturbation
end JP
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
local instance XHi: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
end FS
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
namespace Perturbation
open RM SM
public def zin (C J N:ℕ→ ℝ) (q m:ℕ):ℝ:=
  (m.factorial:ℝ)*2^m*zi1 0 C (fun _=>0) q m (N (m+q+1))*J m^m
end Perturbation
end JP
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open JP JP.Perturbation zae
local instance Xmj:NormedAddCommGroup TF:=inferInstance
local instance Xmk:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xmi: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
end FS
end SR
end
end OAI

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
public def R3Prop_GFF : Prop :=
  ∀ {M:Type} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M] [CompactSpace M] (A:SmoothingAtlas M) (V:Finset SM.Base) (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1)) {ε κ b D₀:ℝ} (hε:0 < ε) (hκ:0 < κ) (hb:0 < b) (FJ C J N B:ℕ→ ℝ→ ℝ) (hFJ: ∀ m,RM.zar (FJ m)) (hFJ1: ∀ m x,1≤ x→ 1≤ FJ m x) (hC: ∀ m,RM.zar (C m)) (hJ: ∀ m,RM.zar (J m)) (hN: ∀ m,RM.zar (N m)) (hB: ∀ m,RM.zar (B m)) (hC1: ∀ m x,1≤ x→ 1≤ C m x) (hB1: ∀ m x,1≤ x→ 1≤ B m x) (q:ℕ),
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
          (zaA (F+U)-zaA F-δ^2 • H))
end OAI.SR.FS.SmoothingAtlas
end

end

section
namespace OMA.R_mo_78026_R3_H3_R1_H3_R1

def H1 : Prop :=
  OAI.SR.FS.SmoothingAtlas.R3Prop_GFF

def H2 : Prop :=
  OAI.SR.FS.SmoothingAtlas.R3Prop_GFF → OAI.SR.FS.SmoothingAtlas.R3Prop_ExactMetric

theorem main : H1 → H2 → OMA.R_mo_78026_R3_H3_R1.H3 :=
  fun h1 h2 => h2 h1

end OMA.R_mo_78026_R3_H3_R1_H3_R1
end
