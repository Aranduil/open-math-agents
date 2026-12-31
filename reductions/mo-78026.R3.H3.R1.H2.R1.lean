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
public def zdo {n:ℕ} (τ:ℝ) (φ:Base→ ℝ) (Z:Base→ CVec n)
    (v:Base) (p:Base):CVec n:=
  fderiv ℝ Z p v + (I / (τ:ℂ) * (fderiv ℝ φ p v:ℂ)) • Z p
public def displacement {n:ℕ} (τ:ℝ) (φ:Base→ ℝ) (Z:Base→ CVec n):Base→ RVec n:=
  fun p=>zcV (φ p / τ) (Z p)
lemma ZNF {n:ℕ} (Z:CVec n):zh6 n Z=realPart Z:=rfl
public def zca {n:ℕ} (A B:CVec n):ℝ:=(A ⬝ᵥ conjugate B).re / 2
public def zew {n:ℕ} {ι:Type*} [Fintype ι]
    (τ:ℝ) (φ:ι→ Base→ ℝ) (Z:ι→ Base→ CVec n):Base→ RVec n:=
  fun p=> ∑ i,displacement τ (φ i) (Z i) p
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
namespace SR
namespace WE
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
end WE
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
end zdV
end SR
namespace SR
namespace zdV
open SR.WE
open Set
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
open SM RM Set Bundle Manifold
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
lemma zeQ (v w:Space):
    sC v ⬝ᵥ sC w=inner ℝ v w:=by
  simp [sC,dotProduct,PiLp.inner_apply,mul_comm]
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
open SR.SM SR.WE
open SR.zav (zh6)
lemma ZFP (n:ℕ):‖zh6 n‖ ≤ 1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro Z
  rw [one_mul]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg Z)).2 fun i=>
    ((Complex.abs_re_le_norm (Z i)).trans (norm_le_pi_norm Z i))
lemma Zjb {n:ℕ} {U:Set Base} (hU:UniqueDiffOn ℝ U)
    {s C:ℝ} {m:ℕ} {Z:Field n} (hs:0≤ s) (hC:0≤ C)
    (hZ:ContDiffOn ℝ ∞ Z U) (hb:WB U s m C Z):
    WB U s m C (fun p=>zav.realPart (Z p)):=by
  have hh:=hb.linear hU hs hZ (zh6 n)
  exact hh.mono_const (mul_le_of_le_one_left hC (ZFP n))
public def zgR {n:ℕ} (F U:RField n) (v w p:Base):ℝ:=
  zaa v F p ⬝ᵥ zaa w U p + zaa w F p ⬝ᵥ zaa v U p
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
open SR.SM
open SR.zav (zca zdo conjugate displacement zcV zew)
open SR.zae (zbV zbW)
public def zcz {n:ℕ} (τ:ℝ) (φ:Base→ ℝ) (Z:SM.Field n):
    Base→ zae.Tensor:=
  fun p i=>zca (zdo τ φ Z (zbV i) p)
    (zdo τ φ Z (zbW i) p)
public def zfC {n:ℕ} {ι:Type*} [Fintype ι]
    (τ:ℝ) (φ:ι→ Base→ ℝ) (Z:ι→ SM.Field n):Base→ zae.Tensor:=
  fun p=> ∑ i,zcz τ (φ i) (Z i) p
end RM
end SR
namespace SR
namespace zav
open SR.SM (zaa)
open SR.WE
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
end zav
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
namespace WE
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
end WE
end SR
end
section
open scoped ContDiff
namespace SR
namespace WE
variable {A E:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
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
end WE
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
open SM RM zai Set Filter
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma zg6 (ξ x:SM.Base):za5 ξ x=ξ.1*x.1+ξ.2*x.2:=rfl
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
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
omit [IsManifold pM ∞ M] in
lemma zul {ι:Type*} (b:Finset ι) (p:M) (ψ:M→ ℝ) (f:ι→ M→ V):
    localize p ψ (∑ i∈ b,f i)=fun x=> ∑ i∈ b,localize p ψ (f i) x:=by
  funext x
  by_cases hx:x∈ (chart p).target <;>
    simp [localize,hx,Finset.sum_apply,Finset.smul_sum]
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
end FS
end SR
end
section
namespace SR
namespace JP
open WE
lemma Zwz (w:List (Fin 2)) (hw:w.length≤ 2):
    ∃ i:Fin 7,lowWord i=w:=by
  cases w with
  | nil=>exact ⟨0,rfl⟩
  | cons a w=>
    cases w with
    | nil=>
      fin_cases a
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
    | cons b w=>
      have he:w=[]:=List.eq_nil_of_length_eq_zero (by
        simp only [List.length_cons] at hw
        omega)
      subst w
      fin_cases a <;> fin_cases b
      · exact ⟨3,rfl⟩
      · exact ⟨4,rfl⟩
      · exact ⟨5,rfl⟩
      · exact ⟨6,rfl⟩
lemma ZSB (w:List (Fin 2)):
    ∃ v:List (Fin 2),∃ i:Fin 7,w=v ++ lowWord i∧v.length=w.length - 2:=by
  obtain ⟨i,hi⟩:=Zwz (w.drop (w.length - 2)) (by
    rw [List.length_drop]
    omega)
  refine ⟨w.take (w.length - 2),i,?_,?_⟩
  · rw [hi,List.take_append_drop]
  · rw [List.length_take,Nat.min_eq_left (Nat.sub_le _ _)]
lemma ZCe {A E:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (v w:List A) (f:A→ E):
    zcw (v ++ w) f=zcw v (zcw w f):=by
  induction v with
  | nil=>rfl
  | cons a v ih=>
    simp only [List.cons_append,zcw,ih]
lemma ZCE (w:List (Fin 2)) (a:Fin 4):
    ∃ v:List (Fin 2),∃ i:Fin 7,v.length=w.length - 2∧
      ∀ (G:Base→ Space),jet G w a=
        zcw (v.map cvV) (fun p=>lowJet G p (Sum.inr (i,a))):=by
  obtain ⟨v,i,hw,hv⟩:=ZSB w
  refine ⟨v,i,hv,?_⟩
  intro G
  change zcw (w.map cvV) (fun p=>G p a)=_
  rw [hw,List.map_append,ZCe]
  rfl
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
open WE
lemma zsq (v:Fin 2):‖cvV v‖ ≤ 1:=by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).2
  intro i
  by_cases h:i=v
  · subst i
    simp [cvV]
  · simp [cvV,h]
lemma zB5 {U:Set Base} (hU:IsOpen U) {G:Base→ Space}
    (hG:ContDiff ℝ ∞ G) {s B:ℝ} (hs:0 < s) (hB:0≤ B)
    (m:ℕ) (w:List (Fin 2)) (a:Fin 4)
    (hb:WB U s (m + (w.length - 2)) B (lowJet G)):
    WB U s m (B / s ^ (w.length - 2)) (jet G w a):=by
  obtain ⟨v,i,hv,he⟩:=ZCE w a
  rw [he G]
  have hQ:=(zep hG).contDiffOn (s:=U)
  have hcomp:=hb.component hU.uniqueDiffOn hs.le hB hQ (Sum.inr (i,a))
  have hf:ContDiffOn ℝ ∞ (fun p=>lowJet G p (Sum.inr (i,a))) U:=
    (contDiff_pi.mp (zep hG) (Sum.inr (i,a))).contDiffOn
  have hvnorm: ∀ x∈ v.map cvV,‖x‖ ≤ 1:=by
    intro x hx
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp hx
    exact zsq j
  have hcomp':WB U s (m + (v.map cvV).length) B
      (fun p=>lowJet G p (Sum.inr (i,a))):=by
    simpa only [List.length_map,hv] using hcomp
  have hd:=hcomp'.zcw hU hs hB hf (v.map cvV) hvnorm m
  simpa only [List.length_map,hv] using hd
end JP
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
lemma ZEm {G H:Base→ Space}
    (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H) (p:Base) (t:ℝ):
    HasDerivAt (fun s:ℝ=>lowJet (fun q=>G q + s • H q) p) (zeE H p) t:=by
  have he:(fun s:ℝ=>lowJet (fun q=>G q + s • H q) p)=
      (fun s:ℝ=>lowJet G p + s • zeE H p):=
    funext (fun s=>zwX hG hH s p)
  rw [he]
  simpa only [one_smul,id_eq] using
    ((hasDerivAt_id t).smul_const (zeE H p)).const_add (lowJet G p)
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
lemma zPe (e:A ≃ₗᵢ[ℝ] B) (K:Compacts A)
    {s:ℝ≥0} (hs:0 < (s:ℝ)) (m:ℕ) (f:zah (F:=F) K):
    zal (K.map e e.continuous) s m (zke e K f)=
      zal K s m f:=by
  apply le_antisymm
  · apply zdL hs (apply_nonneg _ _)
    exact zeF e.symm f.contDiff (zdl s m f)
  · have hb:=zeF e (zke e K f).contDiff
      (zdl s m (zke e K f))
    have hid:(zke e K f:B→ F) ∘ e=(f:A→ F):=by
      funext x
      change f (e.symm (e x))=f x
      rw [e.symm_apply_apply]
    rw [hid] at hb
    exact zdL hs (apply_nonneg _ _) f hb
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
lemma zlY (H:Tensor) (v w:Plane):
    zaU H v w=evaluate H (za9 v) (za9 w):=by
  simp [zaU,zAR,zAT,evaluate]
  ring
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
lemma zWI (H:Tensor) (v w:Plane):
    zaU H v w=zaU H w v:=by
  rw [zlY,zlY]
  simp only [evaluate]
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
open Set Manifold Bundle
open JP (Base)
local instance XFU:NormedAddCommGroup TF:=inferInstance
local instance XFV:NormedSpace ℝ TF:=inferInstance
local instance:CompleteSpace TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance XFR: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zhr (i:A.centers) (u: ∀ p:M,CT p)
    {p:M} (hp:p∈ (chart (i:M)).source):
    A.zdm A.zap i (fun p=>zmp (u p)) p=
      (A.zdm A.zap i u p).flip:=by
  have ht:p∈ (trivializationAt Plane (TangentSpace pM) (i:M)).baseSet:=by
    simpa only [TangentBundle.trivializationAt_baseSet,chart_source] using hp
  have hs:p∈ (trivializationAt ℝ (fun _:M=>ℝ) (i:M)).baseSet:=mem_univ p
  unfold zdm
  rw [(A.zap i).continuousLinearMapAt_apply_of_mem ℝ (A.zb1 i hp),
    (A.zap i).continuousLinearMapAt_apply_of_mem ℝ (A.zb1 i hp)]
  unfold zap
  simp only [hom_trivializationAt_apply]
  ext v w
  simp only [ContinuousLinearMap.flip_apply]
  rw [inCoordinates_apply_eq₂ ht ht hs,inCoordinates_apply_eq₂ ht ht hs]
  rfl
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
lemma ZhF (i:A.centers) (h:Base→ TF):
    A.zaL A.zap i (fun x=>(h x).flip)=
      fun p=>zmp (A.zaL A.zap i h p):=by
  funext p
  by_cases hp:p∈ (chart (i:M)).source
  · have hd:=A.zb1 i hp
    have hinj:Function.Injective ((A.zap i).continuousLinearMapAt ℝ p):=by
      intro v w heq
      have heq':=congrArg ((A.zap i).symmL ℝ p) heq
      simpa only [(A.zap i).symmL_continuousLinearMapAt hd] using heq'
    apply hinj
    have hflip:=A.Zhr i (A.zaL A.zap i h) hp
    change (A.zap i).continuousLinearMapAt ℝ p
        (zmp (A.zaL A.zap i h p))=
      ((A.zap i).continuousLinearMapAt ℝ p (A.zaL A.zap i h p)).flip at hflip
    have hcoord (f:Base→ TF):
        (A.zap i).continuousLinearMapAt ℝ p (A.zaL A.zap i f p)=
          A.outer i p • f (chart (i:M) p):=by
      change (A.zap i).continuousLinearMapAt ℝ p
        (A.outer i p • (A.zap i).symmL ℝ p (f (chart (i:M) p)))=_
      rw [(A.zap i).continuousLinearMapAt ℝ p |>.map_smul]
      rw [(A.zap i).continuousLinearMapAt_symmL hd]
    rw [hflip,hcoord,hcoord]
    ext v w
    rfl
  · have ho:A.outer i p=0:=
      image_eq_zero_of_notMem_tsupport (fun hh=>hp (A.outer_support i hh))
    simp only [zaL,ho,zero_smul]
    rfl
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
lemma ZUf {f:Base→ A.centers→ TF}
    (hf: ∀ x i v w,f x i v w=f x i w v):
    ∀ p v w,A.zdt f p v w=A.zdt f p w v:=by
  have ht (i:A.centers):(fun x=>(f x i).flip)=(fun x=>f x i):=by
    funext x
    ext v w
    exact hf x i w v
  intro p v w
  simp only [zdt,sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hh:=A.ZhF i (fun x=>f x i)
  rw [ht] at hh
  exact congrArg (fun b:CT p=>b v w) (congrFun hh p)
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
open scoped ContDiff
namespace SR
namespace JP
open WE
lemma zyh {A B F:Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e:A ≃ₗᵢ[ℝ] B) {U:Set B} (hU:IsOpen U) {f:B→ F}
    (hf:ContDiff ℝ ∞ f) {s C:ℝ} {m:ℕ}
    (hb:WB U s m C f):
    WB (e ⁻¹' U) s m C (f ∘ e):=by
  intro j hj x hx
  rw [iteratedFDerivWithin_of_isOpen j (hU.preimage e.continuous) hx]
  change s ^ j * ‖iteratedFDeriv ℝ j
    (f ∘ (e.toContinuousLinearEquiv.toContinuousLinearMap:A→ B)) x‖ ≤ C
  rw [e.toContinuousLinearEquiv.toContinuousLinearMap.iteratedFDeriv_comp_right hf x (by first | simp | exact WithTop.coe_le_coe.mpr le_top),
    ContinuousMultilinearMap.norm_compContinuous_linearIsometryEquiv]
  change s ^ j * ‖iteratedFDeriv ℝ j f (e x)‖ ≤ C
  have hh:=hb j hj (e x) hx
  rw [iteratedFDerivWithin_of_isOpen j hU hx] at hh
  exact hh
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
lemma zPP (f g:A.centers→ SM.Base→ Tensor):
    A.zba (f-g)=A.zba f - A.zba g:=by
  funext p
  simp only [zba,Pi.sub_apply,map_sub,zaL,smul_sub,
    Finset.sum_sub_distrib]
lemma zmn {f:A.centers→ SM.Base→ Tensor}
    (hf: ∀ i,ContDiff ℝ ∞ (f i)):
    ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (A.zba f p)):=by
  apply ContMDiff.sum_section
  intro i _
  exact A.zmy A.zap A.zb1 i
    (zaU.contDiff.comp ((hf i).comp pI.contDiff))
lemma zvm (f:A.centers→ SM.Base→ Tensor):
    ∀ p v w,A.zba f p v w=A.zba f p w v:=by
  apply A.ZUf
  intro x i v w
  exact zWI _ _ _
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
lemma zRZ (e:OpenPartialHomeomorph A B)
    (he:ContDiffOn ℝ ∞ e e.source) (K:Compacts A)
    (hK:(K:Set A) ⊆ e.source) {s:ℝ≥0} {J:ℝ} {m:ℕ}
    (hs:0 < (s:ℝ)) (hs1:s≤ 1) (hJ:1≤ J)
    (hderiv: ∀ j,1≤ j→ j≤ m→ ∀ x∈ e.source,
      ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ J)
    (f:zah (F:=F) (zbv e K hK)):
    zal K s m (zfi e he K hK f)≤
      (m.factorial:ℝ) * zal (zbv e K hK) s m f * J ^ m:=by
  have hf:=(zdl s m f).zcr e.open_target
  have hb:=hf.zgY e.open_source.uniqueDiffOn e.open_target.uniqueDiffOn hs hs1 hJ
    (apply_nonneg _ _) he f.contDiff.contDiffOn (fun _ hx=>e.map_source hx) hderiv
  apply zdL hs (by positivity)
  exact hb.zl1 e.open_source K.isCompact.isClosed hK (by positivity)
    (zvP e K hK f)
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
lemma zjc (m:ℕ) {J D:ℝ} (hJ:0≤ J) (hD:0≤ D):
    0≤ zd6 m J D:=by unfold zd6; positivity
lemma Zho (hi:ContDiffOn ℝ ∞ e.symm e.target)
    {s:ℝ≥0} {J D:ℝ} {m:ℕ} (hs:0 < (s:ℝ)) (hs1:s≤ 1)
    (hJ:1≤ J) (hD:0≤ D)
    (hderiv: ∀ j,1≤ j→ j≤ m→ ∀ y∈ e.target,
      ‖iteratedFDerivWithin ℝ j e.symm e.target y‖ ≤ J)
    (hfield: ∀ v,‖v‖ ≤ 1→ WB e.target s m D
      (SM.zaa v e.symm)) (f:zah (F:=zbg) K):
    zal (zbv e K hK) s m (zkf e hi K hK f)≤
      zd6 m J D * zal K s m f:=by
  have hN:0≤ zal K s m f:=apply_nonneg _ _
  have hb:=((zdl s m f).zcr e.open_source).zgY
    e.open_target.uniqueDiffOn e.open_source.uniqueDiffOn hs hs1 hJ hN hi
    f.contDiff.contDiffOn (fun _ hy=>e.map_target hy) hderiv
  have ht:=zB7 e.open_target hs (by positivity) hD
    (f.contDiff.comp_contDiffOn hi) hi hb hfield
  have hg:=ht.zl1 e.open_target (zbv e K hK).isCompact.isClosed
    (zgG e K hK) (by positivity) (zPz e K hK f)
  apply zdL hs
    (mul_nonneg (zjc m (zero_le_one.trans hJ) hD) hN)
  convert hg using 1 <;> first | rfl | (unfold zd6; ring)
public def zCS (he:ContDiffOn ℝ ∞ e e.source)
    (hi:ContDiffOn ℝ ∞ e.symm e.target)
    (R:zah (F:=Fin 4→ ℂ) K→ₗ[ℝ] zah (F:=zbg) K):
    zah (F:=Fin 4→ ℂ) (zbv e K hK)→ₗ[ℝ]
      zah (F:=zbg) (zbv e K hK):=
  (ZT2 e he hi K hK).toLinearMap.comp
    (R.comp (zRY e he hi K hK).symm.toLinearMap)
lemma ZmN (he:ContDiffOn ℝ ∞ e e.source)
    (hi:ContDiffOn ℝ ∞ e.symm e.target)
    (R:zah (F:=Fin 4→ ℂ) K→ₗ[ℝ] zah (F:=zbg) K)
    {s:ℝ≥0} {J I D C:ℝ} {m r:ℕ} (hs:0 < (s:ℝ)) (hs1:s≤ 1)
    (hJ:1≤ J) (hI:1≤ I) (hD:0≤ D) (hC:0≤ C)
    (hebound: ∀ j,1≤ j→ j≤ r→ ∀ x∈ e.source,
      ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ J)
    (hibound: ∀ j,1≤ j→ j≤ m→ ∀ x∈ e.target,
      ‖iteratedFDerivWithin ℝ j e.symm e.target x‖ ≤ I)
    (hfield: ∀ v,‖v‖ ≤ 1→ WB e.target s m D
      (SM.zaa v e.symm))
    (hR: ∀ f,zal K s m (R f)≤ C * zal K s r f)
    (f:zah (F:=Fin 4→ ℂ) (zbv e K hK)):
    zal (zbv e K hK) s m (zCS e K hK he hi R f)≤
      (zd6 m I D * C * ((r.factorial:ℝ) * J ^ r)) *
        zal (zbv e K hK) s r f:=by
  have hbudget:=zjc m (zero_le_one.trans hI) hD
  have hpush:=Zho e K hK hi hs hs1 hI hD hibound hfield (R (zfi e he K hK f))
  have hpull:=zRZ e he K hK hs hs1 hJ hebound f
  change zal _ s m (zkf e hi K hK (R (zfi e he K hK f)))≤ _
  calc
    _≤ zd6 m I D * (C * zal K s r (zfi e he K hK f)):=
      hpush.trans (mul_le_mul_of_nonneg_left (hR _) hbudget)
    _≤ zd6 m I D * (C * ((r.factorial:ℝ) *
        zal (zbv e K hK) s r f * J ^ r)):=by gcongr
    _=_:=by ring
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
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace SM
open JP WE
variable {n:ℕ} {G:Field n} {U:Set Base}
lemma zLf (τ:ℝ) (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) {s:ℝ≥0} {B:ℝ}
    (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1) (hB:0≤ B)
    (m:ℕ) (hc:zbX G U s (m + 1) B)
    (f:zah (F:=Fin 3→ ℂ) K):
    zal K s m (zhw τ hG h K hKU 0 f)≤
      zb7 n m B * zal K s (m + 1) f:=by
  let C:=zal K s (m + 1) f
  have hC:0≤ C:=apply_nonneg _ _
  have hb:=(zdl s (m + 1) f).zcr h.isOpen
  have hv:=zCa hτ h hs hτs hs1 hB hC hc
    f.contDiff.contDiffOn (V:=fun _=>0) contDiffOn_const hb
    ((zdF U s (m + 1)).mono_const hC)
  have hg:SR.WE.WB Set.univ s m (zb7 n m B * C)
      (zhw τ hG h K hKU 0 f):=
    hv.zeO h.isOpen
      ((zhw τ hG h K hKU 0 f).tsupport_subset.trans hKU)
      (mul_nonneg (zh2 _ _ hB) hC)
  exact zdL hs
    (mul_nonneg (zh2 _ _ hB) hC) _ hg
lemma ZzM (τ:ℝ) (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) {s:ℝ≥0} {B:ℝ}
    (hτ:0 < τ) (hs:0 < (s:ℝ)) (hs1:s≤ 1) (hB:0≤ B)
    (m:ℕ) (hc:zmu G U s (m + 1) B)
    (f:zah (F:=Fin 3→ ℂ) K):
    zal K s m
      (zgl τ hG K (zhw τ hG h K hKU 0 f) - f)≤
      (τ / s) * zcO m B * zal K s (m + 1) f:=by
  let C:=zal K s (m + 1) f
  have hC:0≤ C:=apply_nonneg _ _
  have hb:=(zdl s (m + 1) f).zcr h.isOpen
  have hv:=ZXZ hτ hG h hs hs1 hB hC
    f.contDiff.contDiffOn 0 m hc hb
  have hn:0≤ zcO m B * (τ / s) * C:=
    mul_nonneg (mul_nonneg (zhv _ hB) (div_nonneg hτ.le hs.le)) hC
  have hg:SR.WE.WB Set.univ s m (zcO m B * (τ / s) * C)
      (zgl τ hG K (zhw τ hG h K hKU 0 f) - f):=by
    apply (show WB U s m (zcO m B * (τ / s) * C)
      (zgl τ hG K (zhw τ hG h K hKU 0 f) - f) by
        change WB U s m (zcO m B * (τ / s) * C)
          (residual τ G f (zbR τ G (fun _=>0) f 0))
        simpa only [Nat.add_zero,zero_add,pow_one] using hv).zeO h.isOpen
      ((zgl τ hG K (zhw τ hG h K hKU 0 f) - f).tsupport_subset.trans hKU) hn
  have hh:=zdL hs hn
    (zgl τ hG K (zhw τ hG h K hKU 0 f) - f) hg
  convert hh using 1
  dsimp only [C]
  ring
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
public def residual (A:E→ₗ[ℝ] F) (S:F→ₗ[ℝ] E) (b:F) (z:E) (j:ℕ):F:=
  A (improve A S b z j) - b
public def defect (A:E→ₗ[ℝ] F) (S:F→ₗ[ℝ] E):F→ₗ[ℝ] F:=
  A.comp S - LinearMap.id
lemma ZPb (A:E→ₗ[ℝ] F) (S:F→ₗ[ℝ] E) (b:F) (z:E) (j:ℕ):
    residual A S b z (j + 1)= -defect A S (residual A S b z j):=by
  simp only [residual,improve,map_sub,defect,LinearMap.sub_apply,
    LinearMap.comp_apply,LinearMap.id_apply]
  abel
lemma zYq (A:E→ₗ[ℝ] F) (S:F→ₗ[ℝ] E) (b:F) (z:E) (j:ℕ):
    improve A S b z (j + 1) - improve A S b z j= -S (residual A S b z j):=by
  simp only [improve,residual]
  abel
public def zdi (L:ℕ) (K C:ℕ→ ℝ):ℕ→ ℕ→ ℝ
  | 0,m=>C m
  | j + 1,m=>K m * zdi L K C j (m + L)
lemma zoy {L:ℕ} {K C:ℕ→ ℝ}
    (hK: ∀ m,0≤ K m) (hC: ∀ m,0≤ C m) (j m:ℕ):
    0≤ zdi L K C j m:=by
  induction j generalizing m with
  | zero=>exact hC m
  | succ j ih=>exact mul_nonneg (hK m) (ih (m + L))
lemma zBt (A:E→ₗ[ℝ] F) (S:F→ₗ[ℝ] E) (b:F) (z:E)
    (p:ℕ→ Seminorm ℝ F) (L:ℕ) (K C:ℕ→ ℝ) {η:ℝ}
    (hη:0≤ η) (hK: ∀ m,0≤ K m)
    (hdef: ∀ m f,p m (defect A S f)≤ η * K m * p (m + L) f)
    (hinit: ∀ m,p m (A z - b)≤ C m) (j m:ℕ):
    p m (residual A S b z j)≤ η ^ j * zdi L K C j m:=by
  induction j generalizing m with
  | zero=>simpa only [residual,improve,zdi,pow_zero,one_mul] using hinit m
  | succ j ih=>
    rw [ZPb,map_neg_eq_map]
    calc
      _≤ η * K m * p (m + L) (residual A S b z j):=hdef m _
      _≤ η * K m * (η ^ j * zdi L K C j (m + L)):=
        mul_le_mul_of_nonneg_left (ih (m + L)) (mul_nonneg hη (hK m))
      _=_:=by simp only [zdi,pow_succ]; ring
end zch
end SR
end
section
open scoped BigOperators
namespace SR
namespace zch
variable {E F:Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
lemma Zuc (A R:E→ₗ[ℝ] F) (S:F→ₗ[ℝ] E) (f:F):
    defect (A + R) S f=defect A S f + R (S f):=by
  simp only [defect,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,
    LinearMap.id_apply]
  abel
lemma ZbR (A R:E→ₗ[ℝ] F) (S:F→ₗ[ℝ] E)
    (p:ℕ→ Seminorm ℝ F) (L:ℕ) (K₀ K₁:ℕ→ ℝ) {a b:ℝ}
    (ha:0≤ a) (hb:0≤ b)
    (h₀: ∀ m f,p m (defect A S f)≤ a * K₀ m * p (m + L) f)
    (h₁: ∀ m f,p m (R (S f))≤ b * K₁ m * p (m + L) f)
    (m:ℕ) (f:F):
    p m (defect (A + R) S f)≤ (a + b) * max (K₀ m) (K₁ m) * p (m + L) f:=by
  rw [Zuc]
  calc
    _≤ p m (defect A S f) + p m (R (S f)):=map_add_le_add _ _ _
    _≤ a * K₀ m * p (m + L) f + b * K₁ m * p (m + L) f:=add_le_add (h₀ m f) (h₁ m f)
    _≤ a * max (K₀ m) (K₁ m) * p (m + L) f +
        b * max (K₀ m) (K₁ m) * p (m + L) f:=by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (apply_nonneg _ _)
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
          (apply_nonneg _ _)
    _=_:=by ring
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
lemma zfq {K:Compacts A} (s:ℝ≥0) {m r:ℕ} (hmr:m≤ r)
    (f:zah (F:=F) K):
    zal K s m f≤ zal K s r f:=by
  apply Seminorm.finset_sup_apply_le (apply_nonneg _ _)
  intro j hj
  have hjm:j≤ m:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact ZgP s r j (hjm.trans hmr) f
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
lemma ZVu (K:Compacts A) (L:ι→ E→ₗ[ℝ] zah (F:=F) K)
    {s:ℝ≥0} (hs:0 < (s:ℝ)) (m:ℕ) (z:E):
    zal K s m (zHw K L z)≤
      ∑ i,zal K s m (L i z):=by
  have hn:0≤ ∑ i,zal K s m (L i z):=
    Finset.sum_nonneg fun i _=>apply_nonneg _ _
  apply zdL hs hn
  apply WB.pi uniqueDiffOn_univ hs hn
  · intro i
    exact (L i z).contDiff.contDiffOn
  · intro i
    exact (zdl s m (L i z)).mono_const
      (Finset.single_le_sum (f:=fun j=>zal K s m (L j z))
        (fun j _=>apply_nonneg _ _) (Finset.mem_univ i))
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
lemma zAE (τ:ℝ) (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) {s:ℝ≥0} {ε:ℝ} {p L:ℕ}
    (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1) (hε:0≤ ε)
    (B D:ℕ→ ℝ) (hB: ∀ m,0≤ B m) (hD: ∀ m,0≤ D m)
    (hc: ∀ m,zbX G U s (m + 1) (B m))
    (R:zah (F:=Ambient n) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (hR: ∀ m Z,zal K s m (R Z)≤
      ε / τ ^ p * D m * zal K s (m + L) Z)
    (m:ℕ) (f:zah (F:=Fin 3→ ℂ) K):
    zal K s m
      (zch.defect ((zgl τ hG K).restrictScalars ℝ + R)
        ((zhw τ hG h K hKU 0).restrictScalars ℝ) f)≤
      (τ / s + ε / τ ^ p) *
        max (zcO m (B m)) (D m * zb7 n (m + L) (B (m + L))) *
        zal K s (m + (L + 1)) f:=by
  apply zch.ZbR
    ((zgl τ hG K).restrictScalars ℝ) R
    ((zhw τ hG h K hKU 0).restrictScalars ℝ)
    (fun r=>zal K s r) (L + 1)
    (fun r=>zcO r (B r))
    (fun r=>D r * zb7 n (r + L) (B (r + L)))
    (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  · intro r g
    have hh:=ZzM τ hG h K hKU hτ hs hs1 (hB r) r
      (hc r).tozpB.tozmu g
    calc
      _≤ (τ / s) * zcO r (B r) * zal K s (r + 1) g:=hh
      _≤ _:=mul_le_mul_of_nonneg_left
        (zfq s (by omega) g)
        (mul_nonneg (div_nonneg hτ.le hs.le) (zhv _ (hB r)))
  · intro r g
    calc
      _≤ ε / τ ^ p * D r * zal K s (r + L)
          (zhw τ hG h K hKU 0 g):=hR r _
      _≤ ε / τ ^ p * D r * (zb7 n (r + L) (B (r + L)) *
          zal K s (r + L + 1) g):=
        mul_le_mul_of_nonneg_left
          (zLf τ hG h K hKU hτ hs hτs hs1 (hB (r + L)) (r + L) (hc (r + L)) g)
          (mul_nonneg (div_nonneg hε (pow_nonneg hτ.le _)) (hD r))
      _=_:=by rw [Nat.add_assoc]; ring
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
lemma ZhU (e:A ≃ₗᵢ[ℝ] B) (K:Compacts A)
    (L:zah (F:=F) K→ₗ[ℝ] zah (F:=G) K)
    {s:ℝ≥0} (hs:0 < (s:ℝ)) (m r:ℕ) (C:ℝ)
    (hL: ∀ f,zal K s m (L f)≤ C * zal K s r f)
    (f:zah (F:=F) (K.map e e.continuous)):
    zal (K.map e e.continuous) s m (zx7 e K L f)≤
      C * zal (K.map e e.continuous) s r f:=by
  change zal (K.map e e.continuous) s m
    (zke e K (L ((zke e K).symm f)))≤ _
  rw [zPe e K hs]
  calc
    _≤ C * zal K s r ((zke e K).symm f):=hL _
    _=_:=by
      have he:=zPe e K hs r ((zke e K).symm f)
      rw [LinearEquiv.apply_symm_apply] at he
      rw [he]
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
open WE
lemma Zi1 {U:Set Base} (hU:IsOpen U) {Q:Base→ LowJet}
    (hQ:ContDiffOn ℝ ∞ Q U) {s B:ℝ} (hs:0 < s) (hB:1≤ B) (m:ℕ)
    (hb:WB U s m B Q) {t:ℝ} (ht:t∈ Set.Icc 0 1):
    WB U s m (2 * B) (fun p=>(Q p,t)):=by
  have hleft:WB U s m B (fun p=>(Q p,(0:ℝ))):=by
    simpa only [ContinuousLinearMap.norm_inl,one_mul,Function.comp_def,
      ContinuousLinearMap.inl_apply] using
      hb.linear hU.uniqueDiffOn hs.le hQ (ContinuousLinearMap.inl ℝ LowJet ℝ)
  have hc:‖((0:LowJet),t)‖ ≤ 1:=by
    rw [Prod.norm_def,norm_zero,Real.norm_of_nonneg ht.1]
    exact max_le (by norm_num) ht.2
  have hright:WB U s m 1 (fun _:Base=>((0:LowJet),t)):=
    (zyi U s m ((0:LowJet),t)).mono_const hc
  have hsum:=hleft.add hU.uniqueDiffOn hs.le (hQ.prodMk contDiffOn_const) contDiffOn_const hright
  have hp:WB U s m (B + 1) (fun p=>(Q p,t)):=by
    simpa only [Prod.mk_add_mk,add_zero,zero_add] using hsum
  exact hp.mono_const (by linarith)
end JP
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
lemma zM1 {F:P × ℝ→ E} (hF:ContDiff ℝ ∞ F) (p:P) (t:ℝ):
    HasFDerivAt (fun q=>F (q,t)) (zkO F (p,t)) p:=by
  have hi:HasFDerivAt (fun q:P=>(q,t)) (ContinuousLinearMap.inl ℝ P ℝ) p:=by
    simpa only [ContinuousLinearMap.inl_apply,Prod.mk_add_mk,add_zero,zero_add] using
      ((ContinuousLinearMap.inl ℝ P ℝ).hasFDerivAt (x:=p)).add_const (0,t)
  exact (hF.differentiable (by simp) (p,t)).hasFDerivAt.comp p hi
end zfg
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
@[simp] lemma zsl (e:Expression) (f):(e.mapCoeff f).loss=e.loss:=by
  induction e with
  | coeff c=>rfl
  | atom w a e ih=>simp only [mapCoeff,loss,ih]
  | add e g ihe ihg=>simp only [mapCoeff,loss,ihe,ihg]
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
lemma zBZ {O:Set LowJet} (hO:IsOpen O)
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    {e:Expression} (he:e.zam O) (z:Base × ℝ)
    (hQ:lowJet G z.1∈ O):
    HasDerivAt (fun s:ℝ=>e.eval (fun p=>G p + s • H p) z) (e.variation G H z) 0:=by
  induction e with
  | coeff c=>
    have hmem:(lowJet G z.1,z.2)∈ O ×ˢ Set.univ:=⟨hQ,Set.mem_univ z.2⟩
    have hc:DifferentiableAt ℝ c (lowJet G z.1,z.2):=
      (he.contDiffAt ((hO.prod isOpen_univ).mem_nhds hmem)).differentiableAt (by simp)
    have hj:=(ZEm hG hH z.1 0).prodMk (hasDerivAt_const 0 z.2)
    have hd:=hc.hasFDerivAt.comp_hasDerivAt_of_eq 0 hj (by simp)
    simpa only [Function.comp_def,zero_smul,add_zero,eval,variation] using hd
  | atom w a e ih=>
    have hj:HasDerivAt (fun s:ℝ=>jet (fun p=>G p + s • H p) w a z.1)
        (jet H w a z.1) 0:=by
      have hpath:(fun s:ℝ=>jet (fun p=>G p + s • H p) w a z.1)=
          (fun s:ℝ=>jet G w a z.1 + s * jet H w a z.1):=by
        funext s
        rw [jet_add (H:=fun p=>s • H p) hG (ContDiff.const_smul s hH),zui hH]
      rw [hpath]
      simpa only [one_mul,id_eq] using
        ((hasDerivAt_id (0:ℝ)).mul_const (jet H w a z.1)).const_add (jet G w a z.1)
    have hzero:(fun p=>G p + (0:ℝ) • H p)=G:=by funext p; simp
    simpa only [eval,variation,hzero,Pi.mul_apply] using hj.fun_mul (ih he)
  | add e f ihe ihf=>
    exact (ihe he.1).add (ihf he.2)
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
open WE
lemma zST {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U:Set Base} {O K:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    {c:LowJet × ℝ→ E} (hc:ContDiffOn ℝ ∞ c (O ×ˢ Set.univ))
    (m:ℕ) (B:ℝ) (hB:1≤ B):
    ∃ D:ℝ,0≤ D∧ ∀ (Q:Base→ LowJet) (s:ℝ),0 < s→
      ContDiffOn ℝ ∞ Q U→ Set.MapsTo Q U K→ WB U s m B Q→
      ∀ t∈ Set.Icc (0:ℝ) 1,WB U s m D (fun p=>c (Q p,t)):=by
  have hsub:K ×ˢ Set.Icc (0:ℝ) 1 ⊆ O ×ˢ Set.univ:=
    fun _ hz=>⟨hKO hz.1,Set.mem_univ _⟩
  obtain ⟨D,hD,hb⟩:=zvb hU.uniqueDiffOn
    (hO.prod isOpen_univ).uniqueDiffOn (hK.prod isCompact_Icc) hsub hc m
  refine ⟨(m.factorial:ℝ) * D * (2 * B) ^ m,by positivity,?_⟩
  intro Q s hs hQ hQK hQB t ht
  exact hb (fun p=>(Q p,t)) s (2 * B) hs (by linarith)
    (hQ.prodMk contDiffOn_const) (fun p hp=>⟨hQK hp,ht⟩)
    (Zi1 hU hQ hs hB m hQB ht)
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
lemma zMO (e:Expression) (G:Fin 4→ Base→ Space) (z:Base × ℝ):
    (zdS e).eval G z=e.eval (G 0) z:=by
  induction e with
  | coeff=>rfl
  | atom _ _ _ ih=>simp only [zdS,eval,Expression.eval,ih]
  | add _ _ ihe ihf=>simp only [zdS,eval,Expression.eval,ihe,ihf]
lemma Zbc (e:Expression):(zdS e).loss=e.loss:=by
  induction e with
  | coeff=>rfl
  | atom _ _ _ ih=>simp only [zdS,loss,↓reduceIte,Expression.loss,ih]
  | add _ _ ihe ihf=>simp only [zdS,loss,Expression.loss,ihe,ihf]
public def sumList {ι:Type*}:List ι→ (ι→ zbi)→ zbi
  | [],_=> .coeff (fun _=>0)
  | i::l,f=> .add (f i) (sumList l f)
lemma zwW {ι:Type*} (l:List ι) (f:ι→ zbi) (N:ℕ)
    (h: ∀ i∈ l,(f i).loss≤ N):(sumList l f).loss≤ N:=by
  induction l with
  | nil=>exact Nat.zero_le _
  | cons i l ih=>
    exact max_le (h i (List.mem_cons_self ..))
      (ih (fun j hj=>h j (List.mem_cons_of_mem _ hj)))
public def zlf (c:LowJet × ℝ→ ℝ) (i:Fin 7 × Fin 4):LowJet × ℝ→ ℝ:=
  fun z=>fderiv ℝ c z (zn9 (.inr i),0)
public def differentiate (j:Fin 3):zbi→ zbi
  | .coeff c=>sumList Finset.univ.toList (fun i:Fin 7 × Fin 4=>
      .atom j.succ (lowWord i.1) i.2 (.coeff (zlf c i)))
  | .atom i w a e=>if i=0 then
      .add (.atom j.succ w a e) (.atom i w a (differentiate j e))
    else .atom i w a (differentiate j e)
  | .add e f=> .add (differentiate j e) (differentiate j f)
lemma zwV (j:Fin 3) (e:zbi):
    (e.differentiate j).loss≤ e.loss + 2:=by
  induction e with
  | coeff c=>
    apply zwW
    intro i _
    have hl:(lowWord i.1).length≤ 2:=by
      obtain ⟨i,a⟩:=i
      fin_cases i <;> simp [lowWord]
    simpa only [loss,Fin.succ_ne_zero,↓reduceIte,Nat.add_zero] using hl
  | atom i w a e ih=>
    by_cases hi:i=0
    · subst i
      simp only [differentiate,loss,Fin.succ_ne_zero,↓reduceIte]
      omega
    · simp only [differentiate,hi,↓reduceIte,loss]
      omega
  | add e f ihe ihf=>
    simp only [differentiate,loss]
    omega
lemma ZEc (e:Expression):
    ((((zdS e).differentiate 0).differentiate 1).differentiate 2).loss≤ e.loss + 6:=by
  have h₁:=zwV 0 (zdS e)
  have h₂:=zwV 1 ((zdS e).differentiate 0)
  have h₃:=zwV 2 (((zdS e).differentiate 0).differentiate 1)
  rw [Zbc] at h₁
  omega
end zbi
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
namespace zbi
public def order:zbi→ ℕ
  | .coeff _=>2
  | .atom _ w _ e=>max w.length e.order
  | .add e f=>max e.order f.order
lemma zw9 {ι:Type*} (l:List ι) (f:ι→ zbi) (N:ℕ)
    (hN:2≤ N) (h: ∀ i∈ l,(f i).order≤ N):(sumList l f).order≤ N:=by
  induction l with
  | nil=>exact hN
  | cons i l ih=>
    exact max_le (h i (List.mem_cons_self ..))
      (ih (fun j hj=>h j (List.mem_cons_of_mem _ hj)))
lemma zMR (j:Fin 3) (e:zbi):
    (e.differentiate j).order≤ e.order:=by
  induction e with
  | coeff c=>
    apply zw9 _ _ 2 (le_refl 2)
    intro i _
    have hl:(lowWord i.1).length≤ 2:=by
      obtain ⟨i,a⟩:=i
      fin_cases i <;> simp [lowWord]
    exact max_le hl (le_refl 2)
  | atom i w a e ih=>
    by_cases hi:i=0
    · simp only [differentiate,hi,↓reduceIte,order]
      omega
    · simp only [differentiate,hi,↓reduceIte,order]
      omega
  | add e f ihe ihf=>
    simp only [differentiate,order]
    omega
lemma ZHb (e:Expression):(zdS e).order=e.order:=by
  induction e with
  | coeff=>rfl
  | atom _ _ _ ih=>simp only [zdS,order,Expression.order,ih]
  | add _ _ ihe ihf=>simp only [zdS,order,Expression.order,ihe,ihf]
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
lemma ZWQ (H:Base→ Space) (p:Base):
    zeE H p= ∑ i:Fin 7 × Fin 4,
      jet H (lowWord i.1) i.2 p • zn9 (.inr i):=by
  funext k
  cases k with
  | inl k=>simp [zeE,zn9]
  | inr k=>simp [zeE,zn9,Pi.single_apply]
lemma zI0 (c:LowJet × ℝ→ ℝ) (G H:Base→ Space) (z:Base × ℝ):
    fderiv ℝ c (lowJet G z.1,z.2) (zeE H z.1,0)=
      ∑ i:Fin 7 × Fin 4,jet H (lowWord i.1) i.2 z.1 *
        fderiv ℝ c (lowJet G z.1,z.2) (zn9 (.inr i),0):=by
  let L:LowJet→L[ℝ] ℝ:=
    (fderiv ℝ c (lowJet G z.1,z.2)).comp (ContinuousLinearMap.inl ℝ LowJet ℝ)
  change L (zeE H z.1)=_
  rw [ZWQ,map_sum]
  simp only [map_smul,smul_eq_mul]
  rfl
namespace zbi
lemma ZSR {ι:Type*} (l:List ι) (f:ι→ zbi)
    (G:Fin 4→ Base→ Space) (z:Base × ℝ):
    (sumList l f).eval G z=(l.map (fun i=>(f i).eval G z)).sum:=by
  induction l with
  | nil=>rfl
  | cons i l ih=>simp only [sumList,eval,List.map_cons,List.sum_cons,ih]
lemma zVI (c:LowJet × ℝ→ ℝ) (j:Fin 3)
    (G:Fin 4→ Base→ Space) (z:Base × ℝ):
    ((coeff c).differentiate j).eval G z=
      fderiv ℝ c (lowJet (G 0) z.1,z.2) (zeE (G j.succ) z.1,0):=by
  rw [zI0]
  simp only [differentiate,ZSR,eval,zlf]
  exact Finset.sum_map_toList _ _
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
lemma ZCC {G H:Base→ Space}
    (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    (w:List (Fin 2)) (a:Fin 4) (p:Base) (t:ℝ):
    HasDerivAt (fun s:ℝ=>jet (fun q=>G q + s • H q) w a p)
      (jet H w a p) t:=by
  have hpath:(fun s:ℝ=>jet (fun q=>G q + s • H q) w a p)=
      (fun s:ℝ=>jet G w a p + s * jet H w a p):=by
    funext s
    rw [jet_add (H:=fun q=>s • H q) hG (ContDiff.const_smul s hH),zui hH]
  rw [hpath]
  simpa only [one_mul,id_eq] using
    ((hasDerivAt_id t).mul_const (jet H w a p)).const_add (jet G w a p)
namespace zbi
public def zeS (G:Fin 4→ Base→ Space) (H:Base→ Space) (s:ℝ):Fin 4→ Base→ Space:=
  fun i p=>if i=0 then G 0 p + s • H p else G i p
lemma zQn (G:Fin 4→ Base→ Space) (H:Base→ Space):zeS G H 0=G:=by
  funext i p
  by_cases hi:i=0 <;> simp [zeS,hi]
lemma ztd (G:Fin 4→ Base→ Space) (H:Base→ Space) (s:ℝ):
    zeS G H s 0=fun p=>G 0 p + s • H p:=by
  funext p
  simp only [zeS,↓reduceIte]
lemma zyd (G:Fin 4→ Base→ Space) (H:Base→ Space) (s:ℝ)
    {i:Fin 4} (hi:i≠ 0):zeS G H s i=G i:=by
  funext p
  simp only [zeS,hi,↓reduceIte]
lemma zDS {O:Set LowJet} (hO:IsOpen O)
    {G:Fin 4→ Base→ Space} (hG: ∀ i,ContDiff ℝ ∞ (G i))
    {e:zbi} (he:e.zam O) (j:Fin 3) (z:Base × ℝ)
    (hQ:lowJet (G 0) z.1∈ O):
    HasDerivAt (fun s:ℝ=>e.eval (zeS G (G j.succ) s) z)
      ((e.differentiate j).eval G z) 0:=by
  induction e with
  | coeff c=>
    have hd:=Expression.zBZ hO (hG 0) (hG j.succ)
      (e:= .coeff c) he z hQ
    simpa only [eval,ztd,Expression.eval,Expression.variation,
      zVI] using hd
  | atom i w a e ih=>
    by_cases hi:i=0
    · subst i
      have hj:=ZCC (hG 0) (hG j.succ) w a z.1 0
      have hd:=hj.fun_mul (ih he)
      simpa only [eval,ztd,zQn,differentiate,↓reduceIte,
        Pi.mul_apply,zero_smul,add_zero] using hd
    · have hj:=(hasDerivAt_const (0:ℝ) (jet (G i) w a z.1)).fun_mul (ih he)
      simpa only [eval,zyd G (G j.succ) _ hi,zQn,
        differentiate,hi,↓reduceIte,zero_mul,zero_add,Pi.mul_apply] using hj
  | add e f ihe ihf=>exact (ihe he.1).add (ihf he.2)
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
lemma zQm (e:Expression) (i:Fin 3):(e.variations i).order≤ e.order:=by
  have h₁:=zMR 0 (zdS e)
  have h₂:=zMR 1 ((zdS e).differentiate 0)
  have h₃:=zMR 2 (((zdS e).differentiate 0).differentiate 1)
  rw [ZHb] at h₁
  fin_cases i
  · exact h₁
  · exact h₂.trans h₁
  · exact h₃.trans (h₂.trans h₁)
lemma Ziz (e:Expression) (i:Fin 3):(e.variations i).loss≤ e.loss + 6:=by
  have h₁:=zwV 0 (zdS e)
  have h₂:=zwV 1 ((zdS e).differentiate 0)
  have h₃:=zwV 2 (((zdS e).differentiate 0).differentiate 1)
  rw [Zbc] at h₁
  fin_cases i
  · change ((zdS e).differentiate 0).loss≤ e.loss + 6
    omega
  · change (((zdS e).differentiate 0).differentiate 1).loss≤ e.loss + 6
    omega
  · exact ZEc e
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
namespace zbi
open WE
public def zOW (i:Fin 4) (w:List (Fin 2)):ℕ:=
  if i=0 then w.length - 2 else w.length
lemma ZoB {U:Set Base} {O K:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    (e:zbi) (he:e.zam O) (m:ℕ) (B:ℝ) (hB:1≤ B):
    ∃ D:ℝ,0≤ D∧ ∀ (G:Base→ Space) (J:JetData) (s τ:ℝ),
      0 < s→ 0 < τ→ τ≤ 1→ ContDiff ℝ ∞ G→ Set.MapsTo (lowJet G) U K→
      WB U s m B (lowJet G)→
      (∀ i w a,ContDiffOn ℝ ∞ (J i w a) U)→
      (∀ i w a,w.length≤ e.order→
        WB U s m (B / τ ^ zOW i w) (J i w a))→
      ∀ t∈ Set.Icc (0:ℝ) 1,
        WB U s m (D / τ ^ e.loss) (fun p=>e.zcq G J (p,t)):=by
  induction e with
  | coeff c=>
    have hc:=Complex.ofRealCLM.contDiff.comp_contDiffOn he
    obtain ⟨D,hD,hd⟩:=zST hU hO hK hKO hc m B hB
    refine ⟨D,hD,?_⟩
    intro G J s τ hs _ _ hG hGK hb _ _ t ht
    simpa only [loss,pow_zero,div_one,zcq,Function.comp_def,
      Complex.ofRealCLM_apply] using hd (lowJet G) s hs (zep hG).contDiffOn hGK hb t ht
  | atom i w a e ih=>
    obtain ⟨D,hD,hd⟩:=ih he
    refine ⟨2 ^ m * B * D,by positivity,?_⟩
    intro G J s τ hs hτ hτ1 hG hGK hb hJ hJB t ht
    have hQ:Set.MapsTo (lowJet G) U O:=fun _ hp=>hKO (hGK hp)
    have htBound:=hd G J s τ hs hτ hτ1 hG hGK hb hJ
      (fun j v b hv=>hJB j v b (hv.trans (le_max_right _ _))) t ht
    have hjBound:=hJB i w a (le_max_left _ _)
    have hp:=hjBound.mul hU.uniqueDiffOn hs.le (by positivity) (by positivity)
      (hJ i w a) (zzw hG hQ hJ (e:=e) he t) htBound
    convert hp using 1 <;> first | rfl | simp only [loss,zOW,pow_add]; ring
  | add e f ihe ihf=>
    obtain ⟨D,hD,hd⟩:=ihe he.1
    obtain ⟨C,hC,hc⟩:=ihf he.2
    refine ⟨D + C,add_nonneg hD hC,?_⟩
    intro G J s τ hs hτ hτ1 hG hGK hb hJ hJB t ht
    have hQ:Set.MapsTo (lowJet G) U O:=fun _ hp=>hKO (hGK hp)
    have hd':=hd G J s τ hs hτ hτ1 hG hGK hb hJ
      (fun i w a hw=>hJB i w a (hw.trans (le_max_left _ _))) t ht
    have hc':=hc G J s τ hs hτ hτ1 hG hGK hb hJ
      (fun i w a hw=>hJB i w a (hw.trans (le_max_right _ _))) t ht
    have hd'':WB U s m (D / τ ^ max e.loss f.loss)
        (fun p=>e.zcq G J (p,t)):=
      hd'.mono_const (div_le_div_of_nonneg_left hD (pow_pos hτ _)
        (pow_le_pow_of_le_one hτ.le hτ1 (le_max_left _ _)))
    have hc'':WB U s m (C / τ ^ max e.loss f.loss)
        (fun p=>f.zcq G J (p,t)):=
      hc'.mono_const (div_le_div_of_nonneg_left hC (pow_pos hτ _)
        (pow_le_pow_of_le_one hτ.le hτ1 (le_max_right _ _)))
    simpa only [loss,add_div,zcq] using hd''.add hU.uniqueDiffOn hs.le
      (zzw hG hQ hJ (e:=e) he.1 t)
      (zzw hG hQ hJ (e:=f) he.2 t) hc''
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
namespace zeU
open WE
lemma zHJ {U:Set Base} (hU:UniqueDiffOn ℝ U)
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
lemma ZXo {U:Set Base} (hU:IsOpen U)
    {φ:Base→ ℝ} {Z:Base→ ℂ} {τ s C P:ℝ} {m:ℕ}
    (hτ:0 < τ) (hs:0 < s) (hτs:τ≤ s) (hC:0≤ C) (hP:0≤ P)
    (hφ:ContDiff ℝ ∞ φ) (hZ:ContDiff ℝ ∞ Z)
    (hb:WB U s (m + 1) C Z) (v:Base) (hv:‖v‖ ≤ 1)
    (hp:WB U s m P (fun p=>fderiv ℝ φ p v)):
    WB U s m ((1 + 2 ^ m * P) * C / τ) (zrj τ φ v Z):=by
  have hd:=(hb.directional hU hs hZ.contDiffOn v).mono_const
    (mul_le_of_le_one_left (div_nonneg hC hs.le) hv)
  have hd':=hd.mono_const (div_le_div_of_nonneg_left hC hτ hτs)
  have hds:ContDiff ℝ ∞ (fun p=>fderiv ℝ φ p v):=
    (hφ.fderiv_right (m:= ∞) (by simp)).clm_apply (contDiff_const (c:=v))
  have hc:=zHJ hU.uniqueDiffOn hs.le hP hds.contDiffOn hp
  have hcs:=Complex.ofRealCLM.contDiff.comp hds
  have hc':=hc.const_mul hU.uniqueDiffOn hcs.contDiffOn (Complex.I / (τ:ℂ))
  have hn:‖Complex.I / (τ:ℂ)‖ =1 / τ:=by
    simp [Complex.norm_I,Complex.norm_real,Real.norm_of_nonneg hτ.le]
  rw [hn] at hc'
  have hcm:=(contDiff_const (c:=Complex.I / (τ:ℂ))).mul hcs
  have hz:=hc'.mul hU.uniqueDiffOn hs.le (by positivity) hC hcm.contDiffOn hZ.contDiffOn
    (hb.zaH (Nat.le_succ m))
  have ha:=hd'.add hU.uniqueDiffOn hs.le
    ((hZ.fderiv_right (m:= ∞) (by simp)).clm_apply (contDiff_const (c:=v))).contDiffOn
    (hcm.mul hZ).contDiffOn hz
  convert ha using 1 <;> first | rfl | ring
public def zuh (P:ℝ):ℕ→ ℕ→ ℝ
  | _,0=>1
  | m,r + 1=>(1 + 2 ^ m * P) * zuh P (m + 1) r
lemma zEI {P:ℝ} (hP:0≤ P) (m r:ℕ):0≤ zuh P m r:=by
  induction r generalizing m with
  | zero=>exact zero_le_one
  | succ r ih=>exact mul_nonneg (by positivity) (ih (m + 1))
lemma ZXp {U:Set Base} (hU:IsOpen U)
    {φ:Base→ ℝ} {Z:Base→ ℂ} {τ s C P:ℝ}
    (hτ:0 < τ) (hs:0 < s) (hτs:τ≤ s) (hC:0≤ C) (hP:0≤ P)
    (hφ:ContDiff ℝ ∞ φ) (hZ:ContDiff ℝ ∞ Z) (w:List Base)
    (hw: ∀ v∈ w,‖v‖ ≤ 1) (m:ℕ)
    (hb:WB U s (m + w.length) C Z)
    (hp: ∀ v∈ w,WB U s (m + w.length) P (fun p=>fderiv ℝ φ p v)):
    WB U s m (zuh P m w.length * C / τ ^ w.length)
      (zny τ φ w Z):=by
  induction w generalizing m with
  | nil=>simpa only [zny,List.length_nil,Nat.add_zero,zuh,one_mul,pow_zero,div_one] using hb
  | cons v w ih=>
    have hlen:m + (v::w).length=(m + 1) + w.length:=by simp; omega
    have hb':=ih (fun x hx=>hw x (List.mem_cons_of_mem _ hx)) (m + 1)
      (hlen ▸ hb) (fun x hx=>hlen ▸ hp x (List.mem_cons_of_mem _ hx))
    have hd:=ZXo hU hτ hs hτs
      (div_nonneg (mul_nonneg (zEI hP _ _) hC) (pow_nonneg hτ.le _)) hP
      hφ (zCs hφ hZ τ w) hb' v (hw v (List.mem_cons_self ..))
      ((hp v (List.mem_cons_self ..)).zaH (by simp))
    convert hd using 1
    · simp only [List.length_cons,zuh,pow_succ]
      ring
    · rfl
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
public def zri (N m:ℕ) (B P:ℝ):ℝ:=
  1 + B + ∑ r∈ Finset.range (N + 1),zuh P m r
lemma Zj7 {N m:ℕ} {B P:ℝ} (hB:0≤ B) (hP:0≤ P):
    1≤ zri N m B P:=by
  have hsum:=Finset.sum_nonneg (s:=Finset.range (N + 1))
    (fun r _=>zEI hP m r)
  dsimp only [zri]
  linarith
lemma zZn {N m:ℕ} {B P:ℝ} (hP:0≤ P):
    B≤ zri N m B P:=by
  have hsum:=Finset.sum_nonneg (s:=Finset.range (N + 1))
    (fun r _=>zEI hP m r)
  dsimp only [zri]
  linarith
lemma ZCt {N m r:ℕ} {B P:ℝ}
    (hB:0≤ B) (hP:0≤ P) (hr:r≤ N):
    zuh P m r≤ zri N m B P:=by
  have h:=Finset.single_le_sum (fun a _=>zEI hP m a)
    (show r∈ Finset.range (N + 1) from Finset.mem_range.mpr (by omega))
  dsimp only [zri]
  linarith
lemma ZXn {U:Set Base} (hU:IsOpen U)
    {G:Base→ Space} {φ:Fin 3→ Base→ ℝ} {H:zhq}
    (hG:ContDiff ℝ ∞ G) (hφ: ∀ j,ContDiff ℝ ∞ (φ j))
    (hH: ∀ j,ContDiff ℝ ∞ (H j)) {τ s B P:ℝ}
    (hτ:0 < τ) (hs:0 < s) (hτs:τ≤ s) (hB:0≤ B) (hP:0≤ P)
    (m N:ℕ) (hGb:WB U s (m + N) B (lowJet G))
    (hHb: ∀ j,WB U s (m + N) 1 (H j))
    (hφb: ∀ j v,WB U s (m + N) P (fun p=>fderiv ℝ (φ j) p (cvV v)))
    (i:Fin 4) (w:List (Fin 2)) (a:Fin 4) (hw:w.length≤ N):
    WB U s m (zri N m B P / τ ^ zOW i w)
      (zks G φ H τ i w a):=by
  refine Fin.cases ?_ (fun j=> ?_) i
  · have hj:=zB5 hU hG hs hB m w a (hGb.zaH (by omega))
    have hc:=zHJ hU.uniqueDiffOn hs.le (by positivity)
      (zim hG w a).contDiffOn hj
    apply hc.mono_const
    calc
      B / s ^ (w.length - 2)≤ B / τ ^ (w.length - 2):=
        div_le_div_of_nonneg_left hB (pow_pos hτ _) (pow_le_pow_left₀ hτ.le hτs _)
      _≤ _:=div_le_div_of_nonneg_right (zZn hP) (pow_nonneg hτ.le _)
  · have hcomp:=(hHb j).component hU.uniqueDiffOn hs.le zero_le_one (hH j).contDiffOn a
    have hc:=ZXp hU hτ hs hτs zero_le_one hP
      (hφ j) (contDiff_pi.mp (hH j) a) (w.map cvV)
      (fun v hv=>by
        obtain ⟨v,_,rfl⟩:=List.mem_map.mp hv
        exact zsq v) m
      (hcomp.zaH (by simp only [List.length_map]; omega))
      (fun v hv=>by
        obtain ⟨v,_,rfl⟩:=List.mem_map.mp hv
        exact (hφb j v).zaH (by simp only [List.length_map]; omega))
    simp only [List.length_map,mul_one] at hc
    apply hc.mono_const
    exact div_le_div_of_nonneg_right (ZCt hB hP hw)
      (pow_nonneg hτ.le _)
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
lemma ZoC {U:Set Base} {O K:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    (e:Expression) (he:e.zam O) (m:ℕ) (B P:ℝ) (hB:1≤ B) (hP:0≤ P):
    ∃ D:ℝ,0≤ D∧ ∀ (G:Base→ Space) (φ:Fin 3→ Base→ ℝ)
      (H:zhq) (s τ:ℝ),
      0 < τ→ 0 < s→ τ≤ s→ s≤ 1→
      ContDiff ℝ ∞ G→ (∀ j,ContDiff ℝ ∞ (φ j))→ (∀ j,ContDiff ℝ ∞ (H j))→
      Set.MapsTo (lowJet G) U K→
      WB U s (m + e.order) B (lowJet G)→
      (∀ j,WB U s (m + e.order) 1 (H j))→
      (∀ j v,WB U s (m + e.order) P
        (fun p=>fderiv ℝ (φ j) p (cvV v)))→
      ∀ t∈ Set.Icc (0:ℝ) 1,∀ i:Fin 3,
        WB U s m (D / τ ^ (e.loss + 6))
          (fun p=>zfH e G φ H τ i (p,t)):=by
  classical
  let A:=zri e.order m B P
  have hA:1≤ A:=Zj7 (zero_le_one.trans hB) hP
  have hex:=fun i:Fin 3=>ZoB hU hO hK hKO (e.variations i)
    (e.zmr hO he i) m A hA
  choose D hD hb using hex
  refine ⟨∑ i,D i,Finset.sum_nonneg (fun i _=>hD i),?_⟩
  intro G φ H s τ hτ hs hτs hs1 hG hφ hH hGK hGb hHb hφb t ht i
  have hdata:=ZXn hU hG hφ hH hτ hs hτs (zero_le_one.trans hB) hP
    m e.order hGb hHb hφb
  have h:=hb i G (zks G φ H τ) s τ hs hτ (hτs.trans hs1) hG hGK
    ((hGb.zaH (by omega)).mono_const (zZn hP))
    (fun j w a=>(zH2 hG hφ hH τ j w a).contDiffOn)
    (fun j w a hw=>hdata j w a (hw.trans (e.zQm i))) t ht
  have hbound:D i / τ ^ (e.variations i).loss≤ (∑ j,D j) / τ ^ (e.loss + 6):=by
    calc
      _≤ D i / τ ^ (e.loss + 6):=div_le_div_of_nonneg_left (hD i) (pow_pos hτ _)
        (pow_le_pow_of_le_one hτ.le (hτs.trans hs1) (e.Ziz i))
      _≤ _:=div_le_div_of_nonneg_right
        (Finset.single_le_sum (fun j _=>hD j) (Finset.mem_univ i)) (pow_nonneg hτ.le _)
  apply (h.mono_const hbound).congr
  intro p _
  exact zyR e G hφ hH τ i (p,t)
end zeU
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
namespace zeU
open WE zbi
lemma Zkb {Z:Base→ ℂ} (hZ:ContDiff ℝ ∞ Z)
    (φ:Base→ ℝ) (τ c:ℝ) (v:Base):
    zrj τ φ v (fun p=>c • Z p)=
      fun p=>c • zrj τ φ v Z p:=by
  funext p
  have hd:=congrArg (fun L:Base→L[ℝ] ℂ=>L v)
    (((hZ.differentiable (by simp) p).hasFDerivAt.const_smul c).fderiv)
  change fderiv ℝ (fun q=>c • Z q) p v=c • fderiv ℝ Z p v at hd
  change fderiv ℝ (fun q=>c • Z q) p v + _=_
  rw [hd]
  simp only [zrj,Complex.real_smul]
  ring
lemma Zkf {φ:Base→ ℝ} {Z:Base→ ℂ}
    (hφ:ContDiff ℝ ∞ φ) (hZ:ContDiff ℝ ∞ Z) (τ c:ℝ) (w:List Base):
    zny τ φ w (fun p=>c • Z p)=fun p=>c • zny τ φ w Z p:=by
  induction w with
  | nil=>rfl
  | cons v w ih=>
    simp only [zny,ih]
    exact Zkb (zCs hφ hZ τ w) φ τ c v
public def zu3 (H:zhq) (c:Fin 3→ ℝ):zhq:=
  fun j p=>c j • H j p
lemma Zfd {H:zhq} (hH: ∀ j,ContDiff ℝ ∞ (H j))
    (c:Fin 3→ ℝ): ∀ j,ContDiff ℝ ∞ (zu3 H c j):=
  fun j=>ContDiff.const_smul (c j) (hH j)
lemma Zka (G:Base→ Space) {φ:Fin 3→ Base→ ℝ}
    {H:zhq} (hφ: ∀ j,ContDiff ℝ ∞ (φ j))
    (hH: ∀ j,ContDiff ℝ ∞ (H j)) (τ:ℝ) (c:Fin 3→ ℝ):
    zks G φ (zu3 H c) τ=
      zsS (zks G φ H τ) (fun j _=>(c j:ℂ)):=by
  funext i w a p
  refine Fin.cases ?_ (fun j=> ?_) i
  · exact (Zff (zks G φ H τ) (fun j _=>(c j:ℂ)) w a p).symm
  · rw [Zfg]
    change zny τ (φ j) (w.map cvV) (fun q=>c j • H j q a) p=_
    rw [Zkf (hφ j) (contDiff_pi.mp (hH j) a)]
    rfl
lemma Zqx (e:Expression) (G:Base→ Space)
    {φ:Fin 3→ Base→ ℝ} {H:zhq}
    (hφ: ∀ j,ContDiff ℝ ∞ (φ j)) (hH: ∀ j,ContDiff ℝ ∞ (H j))
    (τ:ℝ) (c:Fin 3→ ℝ) (i:Fin 3) (z:Base × ℝ):
    zfH e G φ (zu3 H c) τ i z=
      (c 0 * (if 1≤ i then c 1 else 1) * (if 2≤ i then c 2 else 1)) •
        zfH e G φ H τ i z:=by
  rw [zyR e G hφ (Zfd hH c),
    zyR e G hφ hH,Zka G hφ hH τ c]
  have h:=zWe (fun j=>e.ztc i j) G
    (zks G φ H τ) (fun j _=>(c j:ℂ)) z
  fin_cases i <;> simpa [Complex.real_smul] using h
lemma ZP6 (H:zhq) (C:Fin 3→ ℝ) (hC: ∀ j,C j≠ 0):
    zu3 (zu3 H (fun j=>(C j)⁻¹)) C=H:=by
  funext j p
  simp only [zu3,smul_smul,mul_inv_cancel₀ (hC j),one_smul]
end zeU
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
namespace zeU
open WE zbi
lemma zSL {U:Set Base} {O K:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    (e:Expression) (he:e.zam O) (m:ℕ) (B P:ℝ) (hB:1≤ B) (hP:0≤ P):
    ∃ D:ℝ,0≤ D∧ ∀ (G:Base→ Space) (φ:Fin 3→ Base→ ℝ)
      (H:zhq) (s τ:ℝ) (C:Fin 3→ ℝ),
      0 < τ→ 0 < s→ τ≤ s→ s≤ 1→ (∀ j,0 < C j)→
      ContDiff ℝ ∞ G→ (∀ j,ContDiff ℝ ∞ (φ j))→ (∀ j,ContDiff ℝ ∞ (H j))→
      Set.MapsTo (lowJet G) U K→
      WB U s (m + e.order) B (lowJet G)→
      (∀ j,WB U s (m + e.order) (C j) (H j))→
      (∀ j v,WB U s (m + e.order) P
        (fun p=>fderiv ℝ (φ j) p (cvV v)))→
      ∀ t∈ Set.Icc (0:ℝ) 1,∀ i:Fin 3,
        WB U s m
          (D * (C 0 * (if 1≤ i then C 1 else 1) * (if 2≤ i then C 2 else 1)) /
            τ ^ (e.loss + 6)) (fun p=>zfH e G φ H τ i (p,t)):=by
  obtain ⟨D,hD,hb⟩:=ZoC hU hO hK hKO e he m B P hB hP
  refine ⟨D,hD,?_⟩
  intro G φ H s τ C hτ hs hτs hs1 hC hG hφ hH hGK hGb hHb hφb t ht i
  let V:=zu3 H (fun j=>(C j)⁻¹)
  have hV:=Zfd hH (fun j=>(C j)⁻¹)
  have hunit: ∀ j,WB U s (m + e.order) 1 (V j):=by
    intro j
    have h:=(hHb j).const_smul hU.uniqueDiffOn (hH j).contDiffOn (C j)⁻¹
    change WB U s (m + e.order) 1 (fun p=>(C j)⁻¹ • H j p)
    simpa only [abs_of_pos (inv_pos.mpr (hC j)),
      inv_mul_cancel₀ (ne_of_gt (hC j))] using h
  have hbound:=hb G φ V s τ hτ hs hτs hs1 hG hφ hV hGK hGb hunit hφb t ht i
  let W:ℝ:=C 0 * (if 1≤ i then C 1 else 1) * (if 2≤ i then C 2 else 1)
  have hW:0 < W:=by
    have h₀:=hC 0
    have h₁:=hC 1
    have h₂:=hC 2
    dsimp only [W]
    split_ifs <;> positivity
  have heq:(fun p=>zfH e G φ H τ i (p,t))=
      (fun p=>W • zfH e G φ V τ i (p,t)):=by
    funext p
    have h:=Zqx e G hφ hV τ C i (p,t)
    rw [ZP6 H C (fun j=>ne_of_gt (hC j))] at h
    exact h
  rw [heq]
  have hsmooth:ContDiffOn ℝ ∞ (fun p=>zfH e G φ V τ i (p,t)) U:=by
    have h:=zzw hG (fun p hp=>hKO (hGK hp))
      (fun j w a=>(zH2 hG hφ hV τ j w a).contDiffOn)
      (e:=e.variations i) (e.zmr hO he i) t
    convert h using 1
    funext p
    exact zyR e G hφ hV τ i (p,t)
  have h:=hbound.const_smul hU.uniqueDiffOn hsmooth W
  convert h using 1
  rw [abs_of_pos hW]
  ring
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
lemma zC2 {U:Set Base} {O K:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    (P:Fin n→ Expression) (hP: ∀ l,(P l).zam O)
    (m:ℕ) (B Q:ℝ) (hB:1≤ B) (hQ:0≤ Q):
    ∃ D:ℝ,0≤ D∧ ∀ (G:Base→ Space) (φ:Fin 3→ Base→ ℝ)
      (H:zhq) (s τ ε:ℝ) (C:Fin 3→ ℝ),
      0 < τ→ 0 < s→ τ≤ s→ s≤ 1→ 0≤ ε→ ε≤ 1→ (∀ j,0 < C j)→
      ContDiff ℝ ∞ G→ (∀ j,ContDiff ℝ ∞ (φ j))→ (∀ j,ContDiff ℝ ∞ (H j))→
      Set.MapsTo (lowJet G) U K→ WB U s (m + order P) B (lowJet G)→
      (∀ j,WB U s (m + order P) (C j) (H j))→
      (∀ j v,WB U s (m + order P) Q
        (fun p=>fderiv ℝ (φ j) p (cvV v)))→
      ∀ t∈ Set.Icc (0:ℝ) 1,∀ i:Fin 3,
        WB U s m
          (D * ε * (C 0 * (if 1≤ i then C 1 else 1) * (if 2≤ i then C 2 else 1)) /
            τ ^ loss P) (fun p=>conjugated P ε G φ H τ i (p,t)):=by
  classical
  have hex:=fun l=>zSL hU hO hK hKO (P l) (hP l) m B Q hB hQ
  choose D hD hb using hex
  refine ⟨∑ l,D l,Finset.sum_nonneg (fun l _=>hD l),?_⟩
  intro G φ H s τ ε C hτ hs hτs hs1 hε hε1 hC hG hφ hH hGK hGb hHb hφb t ht i
  let W:=C 0 * (if 1≤ i then C 1 else 1) * (if 2≤ i then C 2 else 1)
  have hW:0≤ W:=by
    have h₀:=(hC 0).le
    have h₁:=(hC 1).le
    have h₂:=(hC 2).le
    dsimp only [W]
    split_ifs <;> positivity
  have hval (l:Fin n):WB U s m (D l * ε * W / τ ^ loss P)
      (fun p=>ε ^ (l.val + 1) • zfH (P l) G φ H τ i (p,t)):=by
    have hl:(P l).order≤ order P:=Finset.le_sup (f:=fun k=>(P k).order) (Finset.mem_univ l)
    have hh:=hb l G φ H s τ C hτ hs hτs hs1 hC hG hφ hH hGK
      (hGb.zaH (Nat.add_le_add_left hl m))
      (fun j=>(hHb j).zaH (Nat.add_le_add_left hl m))
      (fun j v=>(hφb j v).zaH (Nat.add_le_add_left hl m)) t ht i
    have hsmooth:=zrB (hP l) hG hφ hH hO
      (fun p hp=>hKO (hGK hp)) τ i t
    have hh':WB U s m (D l * W / τ ^ loss P)
        (fun p=>zfH (P l) G φ H τ i (p,t)):=
      hh.mono_const (div_le_div_of_nonneg_left (mul_nonneg (hD l) hW) (pow_pos hτ _)
        (pow_le_pow_of_le_one hτ.le (hτs.trans hs1)
          (Finset.le_sup (f:=fun k=>(P k).loss + 6) (Finset.mem_univ l))))
    have hscaled:=hh'.const_smul hU.uniqueDiffOn hsmooth (ε ^ (l.val + 1))
    apply hscaled.mono_const
    rw [abs_of_nonneg (pow_nonneg hε _)]
    have heps:ε ^ (l.val + 1)≤ ε:=by
      simpa only [pow_one] using pow_le_pow_of_le_one hε hε1 (show 1≤ l.val + 1 by omega)
    calc
      _≤ ε * (D l * W / τ ^ loss P):=
        mul_le_mul_of_nonneg_right heps
          (div_nonneg (mul_nonneg (hD l) hW) (pow_nonneg hτ.le _))
      _=_:=by ring
  have hsum:=WB.finset_sum hU.uniqueDiffOn hs.le Finset.univ
    (fun l=>D l * ε * W / τ ^ loss P)
    (fun l p=>ε ^ (l.val + 1) • zfH (P l) G φ H τ i (p,t))
    (fun l _=>(zrB (hP l) hG hφ hH hO
      (fun p hp=>hKO (hGK hp)) τ i t).const_smul _) (fun l _=>hval l)
  simpa only [conjugated,← Finset.sum_div,← Finset.sum_mul,W] using hsum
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
public def ze9 (H:Base→ Fin 4→ ℂ):Base→ Space:=fun p a=>(H p a).re
public def zzR (H:Base→ Fin 4→ ℂ):Base→ Space:=fun p a=>(H p a).im
lemma zTr {H:Base→ Fin 4→ ℂ} (hH:ContDiff ℝ ∞ H)
    (w:List (Fin 2)) (a:Fin 4) (p:Base):
    (zeo H w a p).re=jet (ze9 H) w a p:=by
  exact (congrFun (zDT Complex.reCLM (contDiff_pi.mp hH a)
    (w.map cvV)) p).symm
lemma Zqe {H:Base→ Fin 4→ ℂ} (hH:ContDiff ℝ ∞ H)
    (w:List (Fin 2)) (a:Fin 4) (p:Base):
    (zeo H w a p).im=jet (zzR H) w a p:=by
  exact (congrFun (zDT Complex.imCLM (contDiff_pi.mp hH a)
    (w.map cvV)) p).symm
lemma zTq {H:Base→ Fin 4→ ℂ} (hH:ContDiff ℝ ∞ H)
    (w:List (Fin 2)) (a:Fin 4) (p:Base):
    zeo H w a p=(jet (ze9 H) w a p:ℂ) +
      Complex.I * (jet (zzR H) w a p:ℂ):=by
  rw [← zTr hH,← Zqe hH]
  exact Complex.ext (by simp) (by simp)
end JP
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
open zbi
public def zoI (G:Base→ Space) (H:Base→ Fin 4→ ℂ):JetData:=
  Fin.cases (fun w a p=>(jet G w a p:ℂ))
    (fun j w a p=>if j=0 then zeo H w a p else 0)
lemma Zvq {ι:Type*} (l:List ι) (f:ι→ zbi)
    (G:Base→ Space) (J:JetData) (z:Base × ℝ):
    (sumList l f).zcq G J z=(l.map (fun i=>(f i).zcq G J z)).sum:=by
  induction l with
  | nil=>rfl
  | cons i l ih=>simp only [sumList,zcq,List.map_cons,List.sum_cons,ih]
lemma Zvm (e:Expression) (G:Base→ Space)
    (H:Base→ Fin 4→ ℂ) (z:Base × ℝ):
    (zdS e).zcq G (zoI G H) z=(e.eval G z:ℂ):=by
  induction e with
  | coeff c=>rfl
  | atom w a e ih=>simp only [zdS,zcq,zoI,Fin.cases_zero,
      ih,Expression.eval,Complex.ofReal_mul]
  | add e f ihe ihf=>simp only [zdS,zcq,ihe,ihf,Expression.eval,Complex.ofReal_add]
lemma Zqk (c:LowJet × ℝ→ ℝ) (G:Base→ Space)
    (H:Base→ Fin 4→ ℂ) (z:Base × ℝ):
    ((coeff c).differentiate 0).zcq G (zoI G H) z=
      ∑ i:Fin 7 × Fin 4,zeo H (lowWord i.1) i.2 z.1 *
        (zlf c i (lowJet G z.1,z.2):ℂ):=by
  simp only [differentiate,Zvq,zcq,zoI,
    Fin.cases_succ,↓reduceIte]
  exact Finset.sum_map_toList _ _
private lemma Zql {ι:Type*} [Fintype ι] (a b d:ι→ ℝ):
    (∑ i,((a i:ℂ) + Complex.I * (b i:ℂ)) * (d i:ℂ))=
      (∑ i,a i * d i:ℝ) + Complex.I * (∑ i,b i * d i:ℝ):=by
  simp only [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Complex.ofReal_mul,← Complex.ofReal_sum]
lemma zTs (e:Expression) (G:Base→ Space)
    {H:Base→ Fin 4→ ℂ} (hH:ContDiff ℝ ∞ H) (z:Base × ℝ):
    ((zdS e).differentiate 0).zcq G (zoI G H) z=
      (e.variation G (ze9 H) z:ℂ) +
        Complex.I * (e.variation G (zzR H) z:ℂ):=by
  induction e with
  | coeff c=>
    rw [zdS,Zqk]
    simp_rw [zTq hH]
    rw [Zql]
    rw [Expression.variation,Expression.variation,
      zI0,zI0]
    rfl
  | atom w a e ih=>
    simp only [zdS,differentiate,↓reduceIte,zcq,
      zoI,Fin.cases_zero,Fin.cases_succ,Zvm,ih,
      Expression.variation]
    rw [zTq hH]
    push_cast
    ring
  | add e f ihe ihf=>
    simp only [zdS,differentiate,zcq,ihe,ihf,Expression.variation,
      Complex.ofReal_add]
    ring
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
lemma Zqj {O:Set LowJet} {U:Set Base} {G:Base→ Space} {e:Expression}
    (hO:IsOpen O) (hU:IsOpen U) (he:e.zam O)
    (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) U O)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) (t:ℝ)
    (H:zah (F:=Fin 4→ ℂ) K) (p:Base):
    zJm hO hU he hG hQ K hKU t H p=
      ((zdS e).differentiate 0).zcq G (zoI G H) (p,t):=by
  change (e.variation G (ze9 H) (p,t):ℂ) +
    Complex.I * (e.variation G (zzR H) (p,t):ℂ)=_
  exact (zTs e G H.contDiff (p,t)).symm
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
public def zjF (φ:Base→ ℝ):Fin 3→ Base→ ℝ:= ![φ,0,0]
public def zlz (H:Base→ Fin 4→ ℂ):zhq:= ![H,0,0]
lemma ZfL {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ):
    ∀ i,ContDiff ℝ ∞ (zjF φ i):=by
  intro i
  fin_cases i
  · exact hφ
  · exact contDiff_const
  · exact contDiff_const
lemma ZfK {H:Base→ Fin 4→ ℂ} (hH:ContDiff ℝ ∞ H):
    ∀ i,ContDiff ℝ ∞ (zlz H i):=by
  intro i
  fin_cases i
  · exact hH
  · exact contDiff_const
  · exact contDiff_const
lemma ZfO (G:Base→ Space) (φ:Base→ ℝ) (H:Base→ Fin 4→ ℂ) (τ:ℝ):
    zAy G (zjF φ) (zlz H) τ=
      zoI G (fun p=>phase τ φ p • H p):=by
  funext i w a p
  fin_cases i
  · rfl
  · rfl
  · change zcw (w.map cvV)
      (fun q=>phase τ (fun _=>0) q * (0:ℂ)) p=0
    simp only [mul_zero,zz2]
  · change zcw (w.map cvV)
      (fun q=>phase τ (fun _=>0) q * (0:ℂ)) p=0
    simp only [mul_zero,zz2]
namespace Expression
public def ztC {O:Set LowJet} {U:Set Base} {G:Base→ Space} {e:Expression}
    (hO:IsOpen O) (hU:IsOpen U) (he:e.zam O)
    (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) U O)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) {φ:Base→ ℝ}
    (hφ:ContDiff ℝ ∞ φ) (τ t:ℝ):
    zah (F:=Fin 4→ ℂ) K→ₗ[ℝ] zah (F:=ℂ) K:=
  (zY2 K hφ τ).comp
    ((zJm hO hU he hG hQ K hKU t).comp (phaseLM K hφ τ))
lemma zTA {O:Set LowJet} {U:Set Base} {G:Base→ Space} {e:Expression}
    (hO:IsOpen O) (hU:IsOpen U) (he:e.zam O)
    (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) U O)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) {φ:Base→ ℝ}
    (hφ:ContDiff ℝ ∞ φ) (τ t:ℝ) (H:zah (F:=Fin 4→ ℂ) K) (p:Base):
    ztC hO hU he hG hQ K hKU hφ τ t H p=
      zfH e G (zjF φ) (zlz H) τ 0 (p,t):=by
  change phase τ (fun q=> -φ q) p *
    zJm hO hU he hG hQ K hKU t (phaseLM K hφ τ H) p=_
  rw [Zqj,zFA]
  change (phase τ φ p)⁻¹ * ((zdS e).differentiate 0).zcq G
    (zoI G (fun q=>phase τ φ q • H q)) (p,t)=_
  rw [← ZfO]
  simp only [zfH,zqC,zjF,Matrix.cons_val_zero]
  simp only [show ¬ (1:Fin 3)≤ 0 by decide,show ¬ (2:Fin 3)≤ 0 by decide,
    ↓reduceIte,mul_one]
  rfl
end Expression
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
open WE zbi zeU
lemma zGX {F:Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {K:Compacts Base} (s:ℝ≥0) (m:ℕ)
    {f:zah (F:=F) K} (hf:zal K s m f=0):f=0:=by
  apply DFunLike.ext
  intro p
  have h:=(zdl s m f).norm_le (Set.mem_univ p)
  rw [hf] at h
  exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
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
lemma zTy (hO:IsOpen O) (hU:IsOpen U) (P:Fin n→ Expression)
    (hP: ∀ l,(P l).zam O) (hG:ContDiff ℝ ∞ G)
    (hQ:Set.MapsTo (lowJet G) U O) (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (τ ε t:ℝ)
    (H:zah (F:=Fin 4→ ℂ) K) (p:Base):
    zmC hO hU P hP hG hQ K hKU hφ τ ε t H p=
      conjugated P ε G (zjF φ) (zlz H) τ 0 (p,t):=by
  simp only [zmC,LinearMap.sum_apply,LinearMap.smul_apply]
  have hsum:=congrArg (fun f:Base→ ℂ=>f p)
    (map_sum (FunLike.coeAddMonoidHom (zah (F:=ℂ) K) Base ℂ)
      (fun l:Fin n=>ε ^ (l.val + 1) •
        (P l).ztC hO hU (hP l) hG hQ K hKU hφ τ t H) Finset.univ)
  simp only [FunLike.coeAddMonoidHom_apply,Finset.sum_apply] at hsum
  rw [hsum]
  simp only [smul_apply,Expression.zTA,conjugated]
lemma Zqr {Q:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hQcompact:IsCompact Q) (hQO:Q ⊆ O)
    (P:Fin n→ Expression) (hP: ∀ l,(P l).zam O) (K:Compacts Base)
    (hKU:(K:Set Base) ⊆ U) (m:ℕ) (B R:ℝ) (hB:1≤ B) (hR:0≤ R):
    ∃ D:ℝ,0≤ D∧ ∀ (G:Base→ Space) (φ:Base→ ℝ)
      (hG:ContDiff ℝ ∞ G) (hφ:ContDiff ℝ ∞ φ)
      (hGQ:Set.MapsTo (lowJet G) U Q) (s:ℝ≥0) (τ ε:ℝ),
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ 0≤ ε→ ε≤ 1→
      WB U s (m + order P) B (lowJet G)→
      (∀ v,WB U s (m + order P) R
        (fun p=>fderiv ℝ φ p (cvV v)))→
      ∀ t∈ Set.Icc (0:ℝ) 1,∀ H:zah (F:=Fin 4→ ℂ) K,
        zal K s m
          (zmC hO hU P hP hG (fun _ hp=>hQO (hGQ hp)) K hKU hφ τ ε t H)≤
        D * ε / τ ^ loss P * zal K s (m + order P) H:=by
  obtain ⟨D,hD,hd⟩:=zC2 hU hO hQcompact hQO P hP m B R hB hR
  refine ⟨D,hD,?_⟩
  intro G φ hG hφ hGQ s τ ε hτ hs hτs hs1 hε hε1 hGb hφb t ht H
  let C:=zal K s (m + order P) H
  have hC:0≤ C:=apply_nonneg _ _
  by_cases hC0:C=0
  · have hH0:H=0:=zGX s (m + order P) hC0
    simp only [hH0,map_zero,mul_zero,le_refl]
  · have hCpos:0 < C:=lt_of_le_of_ne hC (Ne.symm hC0)
    have hCs: ∀ j:Fin 3,0 < (![C,1,1] j):=by
      intro j
      fin_cases j <;> simp [hCpos]
    have hHb: ∀ j,WB U s (m + order P) (![C,1,1] j) (zlz H j):=by
      intro j
      fin_cases j
      · exact (zdl s (m + order P) H).zcr hU
      · exact (zdF U s (m + order P)).mono_const zero_le_one
      · exact (zdF U s (m + order P)).mono_const zero_le_one
    have hΦb: ∀ j v,WB U s (m + order P) R
        (fun p=>fderiv ℝ (zjF φ j) p (cvV v)):=by
      intro j v
      fin_cases j
      · exact hφb v
      · change WB U s (m + order P) R
          (fun p=>fderiv ℝ (fun _:Base=>(0:ℝ)) p (cvV v))
        simpa only [fderiv_fun_const,Pi.zero_apply,zero_apply] using
          (zdF U s (m + order P) (F:=ℝ)).mono_const hR
      · change WB U s (m + order P) R
          (fun p=>fderiv ℝ (fun _:Base=>(0:ℝ)) p (cvV v))
        simpa only [fderiv_fun_const,Pi.zero_apply,zero_apply] using
          (zdF U s (m + order P) (F:=ℝ)).mono_const hR
    have hv:=hd G (zjF φ) (zlz H) s τ ε ![C,1,1]
      hτ hs hτs hs1 hε hε1 hCs hG (ZfL hφ) (ZfK H.contDiff)
      hGQ hGb hHb hΦb t ht 0
    have hl:WB U s m (D * ε * C / τ ^ loss P)
        (zmC hO hU P hP hG (fun _ hp=>hQO (hGQ hp)) K hKU hφ τ ε t H):=by
      apply (show WB U s m (D * ε * C / τ ^ loss P)
        (fun p=>conjugated P ε G (zjF φ) (zlz H) τ 0 (p,t)) by
          simpa using hv).congr
      intro p _
      exact zTy hO hU P hP hG (fun _ hp=>hQO (hGQ hp)) K hKU hφ τ ε t H p
    have hg:=hl.zeO hU
      ((zmC hO hU P hP hG (fun _ hp=>hQO (hGQ hp)) K hKU hφ τ ε t H).tsupport_subset.trans hKU)
      (by positivity)
    have hn:=zdL hs
      (show 0≤ D * ε * C / τ ^ loss P by positivity)
      (zmC hO hU P hP hG (fun _ hp=>hQO (hGQ hp)) K hKU hφ τ ε t H) hg
    convert hn using 1
    dsimp only [C]
    ring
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
lemma Zht {Q:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hQcompact:IsCompact Q) (hQO:Q ⊆ O)
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ i l,(P i l).zam O) (K:Compacts Base)
    (hKU:(K:Set Base) ⊆ U) (m:ℕ) (B R:ℝ) (hB:1≤ B) (hR:0≤ R):
    ∃ D:ℝ,0≤ D∧ ∀ (G:Base→ Space) (φ:Base→ ℝ)
      (hG:ContDiff ℝ ∞ G) (hφ:ContDiff ℝ ∞ φ)
      (hGQ:Set.MapsTo (lowJet G) U Q) (s:ℝ≥0) (τ ε:ℝ),
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ 0≤ ε→ ε≤ 1→
      WB U s (m + zat P) B (lowJet G)→
      (∀ v,WB U s (m + zat P) R
        (fun p=>fderiv ℝ φ p (cvV v)))→
      ∀ t∈ Set.Icc (0:ℝ) 1,∀ H:zah (F:=Fin 4→ ℂ) K,
        zal K s m
          (zvj hO hU P hP hG (fun _ hp=>hQO (hGQ hp)) K hKU hφ τ ε t H)≤
        D * ε / τ ^ zaK P * zal K s (m + zat P) H:=by
  classical
  have hex:=fun i=>Zqr hU hO hQcompact hQO (P i) (hP i) K hKU m B R hB hR
  choose D hD hd using hex
  refine ⟨∑ i,D i,Finset.sum_nonneg (fun i _=>hD i),?_⟩
  intro G φ hG hφ hGQ s τ ε hτ hs hτs hs1 hε hε1 hGb hφb t ht H
  have hiOrder (i:Fin 3):order (P i)≤ zat P:=
    Finset.le_sup (f:=fun j=>order (P j)) (Finset.mem_univ i)
  have hiLoss (i:Fin 3):loss (P i)≤ zaK P:=
    Finset.le_sup (f:=fun j=>loss (P j)) (Finset.mem_univ i)
  calc
    _≤ ∑ i,zal K s m
        (zmC hO hU (P i) (hP i) hG (fun _ hp=>hQO (hGQ hp)) K hKU hφ τ ε t H):=
      ZVu K _ hs m H
    _≤ ∑ i,D i * ε / τ ^ zaK P * zal K s (m + zat P) H:=by
      apply Finset.sum_le_sum
      intro i _
      have hv:=hd i G φ hG hφ hGQ s τ ε hτ hs hτs hs1 hε hε1
        (hGb.zaH (Nat.add_le_add_left (hiOrder i) m))
        (fun v=>(hφb v).zaH (Nat.add_le_add_left (hiOrder i) m)) t ht H
      apply hv.trans
      apply mul_le_mul
      · exact div_le_div_of_nonneg_left (mul_nonneg (hD i) hε) (pow_pos hτ _)
          (pow_le_pow_of_le_one hτ.le (hτs.trans hs1) (hiLoss i))
      · exact zfq s (Nat.add_le_add_left (hiOrder i) m) H
      · exact apply_nonneg _ _
      · exact div_nonneg (mul_nonneg (hD i) hε) (pow_nonneg hτ.le _)
    _=_:=by rw [← Finset.sum_mul,← Finset.sum_div,← Finset.sum_mul]
end Perturbation
end JP
end SR
end
section
open scoped BigOperators
namespace SR
namespace zch
variable {E F:Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
lemma ZAQ (A:E→ₗ[ℝ] F) (S:F→ₗ[ℝ] E) (b:F) (z:E) (j:ℕ):
    improve A S b z j - z= -∑ i∈ Finset.range j,S (residual A S b z i):=by
  induction j with
  | zero=>simp [improve]
  | succ j ih=>
    rw [Finset.sum_range_succ,neg_add]
    have h:=zYq A S b z j
    rw [← ih]
    rw [← h]
    abel
lemma ZAR (A:E→ₗ[ℝ] F) (S:F→ₗ[ℝ] E) (b:F) (z:E)
    (p:ℕ→ Seminorm ℝ F) (q:ℕ→ Seminorm ℝ E) (L:ℕ) (K C B:ℕ→ ℝ)
    {η:ℝ} (hη:0≤ η) (hK: ∀ m,0≤ K m) (hB: ∀ m,0≤ B m)
    (hdef: ∀ m f,p m (defect A S f)≤ η * K m * p (m + L) f)
    (hS: ∀ m f,q m (S f)≤ B m * p (m + L) f)
    (hinit: ∀ m,p m (A z - b)≤ C m) (j m:ℕ):
    q m (improve A S b z j - z)≤
      ∑ i∈ Finset.range j,B m * η ^ i * zdi L K C i (m + L):=by
  rw [ZAQ,map_neg_eq_map]
  have hsum:q m (∑ i∈ Finset.range j,S (residual A S b z i))≤
      ∑ i∈ Finset.range j,q m (S (residual A S b z i)):=by
    induction j with
    | zero=>simp
    | succ j ih=>
      rw [Finset.sum_range_succ,Finset.sum_range_succ]
      exact (map_add_le_add _ _ _).trans (add_le_add ih le_rfl)
  apply hsum.trans
  apply Finset.sum_le_sum
  intro i _
  calc
    _≤ B m * p (m + L) (residual A S b z i):=hS m _
    _≤ B m * (η ^ i * zdi L K C i (m + L)):=
      mul_le_mul_of_nonneg_left (zBt A S b z p L K C hη hK hdef hinit i (m + L)) (hB m)
    _=_:=by ring
end zch
end SR
end
section
open scoped BigOperators
namespace SR
namespace zch
lemma zIl (L:ℕ) (K C:ℕ→ ℝ) (a:ℝ) (j m:ℕ):
    zdi L K (fun r=>a * C r) j m=a * zdi L K C j m:=by
  induction j generalizing m with
  | zero=>rfl
  | succ j ih=>rw [zdi,ih,zdi]; ring
variable {E F:Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
lemma zYr (A:E→ₗ[ℝ] F) (S:F→ₗ[ℝ] E) (b:F) (z:E)
    (p:ℕ→ Seminorm ℝ F) (q:ℕ→ Seminorm ℝ E) (L:ℕ) (K C B:ℕ→ ℝ)
    {η:ℝ} (hη:0≤ η) (hη1:η≤ 1) (hK: ∀ m,0≤ K m)
    (hC: ∀ m,0≤ C m) (hB: ∀ m,0≤ B m)
    (hdef: ∀ m f,p m (defect A S f)≤ η * K m * p (m + L) f)
    (hS: ∀ m f,q m (S f)≤ B m * p (m + L) f)
    (hinit: ∀ m,p m (A z - b)≤ η * C m) (j m:ℕ):
    q m (improve A S b z j - z)≤
      η * ∑ i∈ Finset.range j,B m * zdi L K C i (m + L):=by
  have hh:=ZAR A S b z p q L K (fun r=>η * C r) B
    hη hK hB hdef hS hinit j m
  apply hh.trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [zIl]
  calc
    _=η * (B m * zdi L K C i (m + L)) * η ^ i:=by ring
    _≤ η * (B m * zdi L K C i (m + L)) * 1:=
      mul_le_mul_of_nonneg_left (pow_le_one₀ hη hη1)
        (mul_nonneg hη (mul_nonneg (hB m) (zoy hK hC i (m + L))))
    _=_:=mul_one _
end zch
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
lemma ZBr (τ:ℝ) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) {s:ℝ≥0} {B:ℝ}
    (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1) (hB:0≤ B)
    (m:ℕ) (hc:zbX G U s (m + 1) B)
    (V:zah (F:=Ambient n) K):
    zal K s m (ze0 τ h K hKU V 0)≤
      zb7 n m B * zal K s (m + 1) V:=by
  let C:=zal K s (m + 1) V
  have hC:0≤ C:=apply_nonneg _ _
  have hv:=zCa hτ h hs hτs hs1 hB hC hc
    (f:=fun _=>0) contDiffOn_const V.contDiff.contDiffOn
    ((zdF U s (m + 1)).mono_const hC)
    ((zdl s (m + 1) V).zcr h.isOpen)
  have hglobal:SR.WE.WB Set.univ s m (zb7 n m B * C)
      (ze0 τ h K hKU V 0):=
    hv.zeO h.isOpen ((ze0 τ h K hKU V 0).tsupport_subset.trans hKU)
      (mul_nonneg (zh2 _ _ hB) hC)
  exact zdL hs
    (mul_nonneg (zh2 _ _ hB) hC) _ hglobal
lemma ZBs (τ:ℝ) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) {s:ℝ≥0} {B:ℝ}
    (hτ:0 < τ) (hs:0 < (s:ℝ)) (hs1:s≤ 1) (hB:0≤ B)
    (m:ℕ) (hc:zbX G U s (m + 1) B)
    (V:zah (F:=Ambient n) K):
    zal K s m (ze0 τ h K hKU V 0 - V)≤
      zgE n m B * (τ / s) * zal K s (m + 1) V:=by
  let C:=zal K s (m + 1) V
  have hC:0≤ C:=apply_nonneg _ _
  have hv:=ZiY hτ h hs hs1 hB hC hc V.contDiff.contDiffOn
    ((zdl s (m + 1) V).zcr h.isOpen)
  have hn:0≤ zgE n m B * (τ / s) * C:=
    mul_nonneg (mul_nonneg (znx _ _ hB) (div_nonneg hτ.le hs.le)) hC
  have hl:WB U s m (zgE n m B * (τ / s) * C)
      (ze0 τ h K hKU V 0 - V):=hv
  have hg:=hl.zeO h.isOpen ((ze0 τ h K hKU V 0 - V).tsupport_subset.trans hKU) hn
  exact zdL hs hn _ hg
lemma ZBt (τ:ℝ) (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) {s:ℝ≥0} {B:ℝ}
    (hτ:0 < τ) (hs:0 < (s:ℝ)) (hs1:s≤ 1) (hB:0≤ B)
    (m:ℕ) (hc:zpB G U s (m + 1) B)
    (V:zah (F:=Ambient n) K)
    (hX: ∀ p∈ U,zaa dx G p ⬝ᵥ V p=0)
    (hY: ∀ p∈ U,zaa dy G p ⬝ᵥ V p=0)
    (hV: ∀ p∈ U,zbQ G p ⬝ᵥ V p=0):
    zal K s m (zgl τ hG K (ze0 τ h K hKU V 0))≤
      zck n m B * (τ / s) * zal K s (m + 1) V:=by
  let C:=zal K s (m + 1) V
  have hC:0≤ C:=apply_nonneg _ _
  have hv:=zCc hτ hG h hs hs1 hB hC
    (f:=fun _=>0) contDiffOn_const V.contDiff.contDiffOn hX hY hV 0 m hc
    ((zdF U s (m + 1)).mono_const hC)
    ((zdl s (m + 1) V).zcr h.isOpen)
  have hn:0≤ zck n m B * (τ / s) * C:=
    mul_nonneg (mul_nonneg (zf7 _ _ hB) (div_nonneg hτ.le hs.le)) hC
  have hl:WB U s m (zck n m B * (τ / s) * C)
      (zgl τ hG K (ze0 τ h K hKU V 0)):=by
    change WB U s m (zck n m B * (τ / s) * C)
      (zfj τ G (zeu τ G V (fun _=>0)))
    simp only [Nat.add_zero,zero_add,pow_one,zbR] at hv
    change WB U s m (zck n m B * (τ / s) * C)
      (fun p=>zfj τ G (zeu τ G V (fun _=>0)) p - (0:Fin 3→ ℂ)) at hv
    simpa only [sub_zero] using hv
  have hg:=hl.zeO h.isOpen
    ((zgl τ hG K (ze0 τ h K hKU V 0)).tsupport_subset.trans hKU) hn
  exact zdL hs hn _ hg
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
lemma ZbS (τ:ℝ) (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) {s:ℝ≥0} {ε:ℝ} {p L:ℕ}
    (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1) (hε:0≤ ε)
    (B D:ℕ→ ℝ) (hB: ∀ m,0≤ B m) (hD: ∀ m,0≤ D m)
    (hc: ∀ m,zbX G U s (m + 1) (B m))
    (R:zah (F:=Ambient n) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (hR: ∀ m Z,zal K s m (R Z)≤
      ε / τ ^ p * D m * zal K s (m + L) Z)
    (V:zah (F:=Ambient n) K)
    (hX: ∀ x∈ U,zaa dx G x ⬝ᵥ V x=0)
    (hY: ∀ x∈ U,zaa dy G x ⬝ᵥ V x=0)
    (hV: ∀ x∈ U,zbQ G x ⬝ᵥ V x=0) (m:ℕ):
    zal K s m
      (((zgl τ hG K).restrictScalars ℝ + R) (ze0 τ h K hKU V 0))≤
      (τ / s + ε / τ ^ p) *
        max (zck n m (B m)) (D m * zb7 n (m + L) (B (m + L))) *
        zal K s (m + (L + 1)) V:=by
  have h0:=ZBt τ hG h K hKU hτ hs hs1 (hB m) m
    (hc m).tozpB V hX hY hV
  have h1:=hR m (ze0 τ h K hKU V 0)
  have hS:=ZBr τ h K hKU hτ hs hτs hs1 (hB (m + L))
    (m + L) (hc (m + L)) V
  have hnon:0≤ ε / τ ^ p * D m:=mul_nonneg (div_nonneg hε (pow_nonneg hτ.le _)) (hD m)
  have h1':=h1.trans (mul_le_mul_of_nonneg_left hS hnon)
  have h0':=h0.trans (mul_le_mul_of_nonneg_left
    (zfq s (show m + 1≤ m + (L + 1) by omega) V)
    (mul_nonneg (zf7 _ _ (hB m)) (div_nonneg hτ.le hs.le)))
  change zal K s m
    (zgl τ hG K (ze0 τ h K hKU V 0) + R (ze0 τ h K hKU V 0))≤ _
  calc
    _≤ zal K s m (zgl τ hG K (ze0 τ h K hKU V 0)) +
        zal K s m (R (ze0 τ h K hKU V 0)):=map_add_le_add _ _ _
    _≤ zck n m (B m) * (τ / s) * zal K s (m + (L + 1)) V +
        (ε / τ ^ p * D m) * (zb7 n (m + L) (B (m + L)) *
          zal K s (m + L + 1) V):=add_le_add h0' h1'
    _≤ (τ / s) * max (zck n m (B m)) (D m * zb7 n (m + L) (B (m + L))) *
          zal K s (m + (L + 1)) V +
        (ε / τ ^ p) * max (zck n m (B m)) (D m * zb7 n (m + L) (B (m + L))) *
          zal K s (m + (L + 1)) V:=by
      rw [Nat.add_assoc]
      apply add_le_add
      · rw [mul_comm (zck n m (B m)) (τ / s)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (div_nonneg hτ.le hs.le)) (apply_nonneg (zal K s (m + (L + 1))) V)
      · rw [mul_assoc,← mul_assoc (D m),mul_assoc (ε / τ ^ p)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (apply_nonneg (zal K s (m + (L + 1))) V))
          (div_nonneg hε (pow_nonneg hτ.le _))
    _=_:=by ring
end SM
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR
namespace SM
open JP WE
variable {n:ℕ} {G:Field n} {U:Set Base}
lemma ZH8 (τ:ℝ) (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) {s:ℝ≥0} {ε:ℝ} {p L:ℕ}
    (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1) (hε:0≤ ε)
    (hsmall:τ / s + ε / τ ^ p≤ 1)
    (B D:ℕ→ ℝ) (hB: ∀ m,0≤ B m) (hD: ∀ m,0≤ D m)
    (hc: ∀ m,zbX G U s (m + 1) (B m))
    (R:zah (F:=Ambient n) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (hR: ∀ m Z,zal K s m (R Z)≤
      ε / τ ^ p * D m * zal K s (m + L) Z)
    (V:zah (F:=Ambient n) K)
    (hX: ∀ x∈ U,zaa dx G x ⬝ᵥ V x=0)
    (hY: ∀ x∈ U,zaa dy G x ⬝ᵥ V x=0)
    (hV: ∀ x∈ U,zbQ G x ⬝ᵥ V x=0) (q m:ℕ):
    let η:=τ / s + ε / τ ^ p
    let κ:=fun r=>max (zcO r (B r)) (D r * zb7 n (r + L) (B (r + L)))
    let C:=fun r=>max (zck n r (B r)) (D r * zb7 n (r + L) (B (r + L))) *
      zal K s (r + (L + 1)) V
    zal K s m (zkP τ hG h K hKU R V q - V)≤
      η * ((∑ i∈ Finset.range q,zb7 n m (B m) *
        zch.zdi (L + 1) κ C i (m + (L + 1))) +
        zgE n m (B m) * zal K s (m + (L + 1)) V):=by
  let η:=τ / s + ε / τ ^ p
  let κ:=fun r=>max (zcO r (B r)) (D r * zb7 n (r + L) (B (r + L)))
  let C:=fun r=>max (zck n r (B r)) (D r * zb7 n (r + L) (B (r + L))) *
    zal K s (r + (L + 1)) V
  have hη:0≤ η:=add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  have hκ: ∀ r,0≤ κ r:=fun r=>(zhv _ (hB r)).trans (le_max_left _ _)
  have hC: ∀ r,0≤ C r:=fun r=>mul_nonneg
    ((zf7 _ _ (hB r)).trans (le_max_left _ _)) (apply_nonneg _ _)
  have hdef:=zAE τ hG h K hKU hτ hs hτs hs1 hε B D hB hD hc R hR
  have hinit:=ZbS τ hG h K hKU hτ hs hτs hs1 hε B D hB hD hc R hR V hX hY hV
  have hS: ∀ r f,zal K s r (zhw τ hG h K hKU 0 f)≤
      zb7 n r (B r) * zal K s (r + (L + 1)) f:=by
    intro r f
    apply (zLf τ hG h K hKU hτ hs hτs hs1 (hB r) r (hc r) f).trans
    exact mul_le_mul_of_nonneg_left (zfq s (by omega) f)
      (zh2 _ _ (hB r))
  have hfinite:=zch.zYr
    ((zgl τ hG K).restrictScalars ℝ + R)
    ((zhw τ hG h K hKU 0).restrictScalars ℝ) 0 (ze0 τ h K hKU V 0)
    (fun r=>zal K s r) (fun r=>zal K s r)
    (L + 1) κ C (fun r=>zb7 n r (B r)) hη hsmall hκ hC
    (fun r=>zh2 _ _ (hB r)) hdef hS
    (fun r=>by simpa only [sub_zero,C,η,mul_assoc] using hinit r) q m
  have hseed:=ZBs τ h K hKU hτ hs hs1 (hB m) m (hc m) V
  have hseed':zal K s m (ze0 τ h K hKU V 0 - V)≤
      η * (zgE n m (B m) * zal K s (m + (L + 1)) V):=by
    apply hseed.trans
    have hle:τ / s≤ η:=le_add_of_nonneg_right (div_nonneg hε (pow_nonneg hτ.le _))
    calc
      _≤ zgE n m (B m) * η * zal K s (m + 1) V:=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle
          (znx _ _ (hB m))) (apply_nonneg _ _)
      _≤ zgE n m (B m) * η * zal K s (m + (L + 1)) V:=
        mul_le_mul_of_nonneg_left (zfq s (by omega) V)
          (mul_nonneg (znx _ _ (hB m)) hη)
      _=_:=by ring
  change zal K s m (zkP τ hG h K hKU R V q - V)≤ _
  have heq:zkP τ hG h K hKU R V q - V=
      (zkP τ hG h K hKU R V q - ze0 τ h K hKU V 0) +
        (ze0 τ h K hKU V 0 - V):=by abel
  rw [heq]
  calc
    _≤ zal K s m (zkP τ hG h K hKU R V q - ze0 τ h K hKU V 0) +
        zal K s m (ze0 τ h K hKU V 0 - V):=map_add_le_add _ _ _
    _≤ _:=(add_le_add hfinite hseed').trans_eq (by ring)
end SM
end SR
end
section
namespace SR
namespace zch
lemma zIm (L:ℕ) (K C f:ℕ→ ℝ) (j m:ℕ):
    zdi L K (fun r=>C r * f (r + L)) j m=
      zdi L K C j m * f (m + (j + 1) * L):=by
  induction j generalizing m with
  | zero=>simp only [zdi,zero_add,one_mul]
  | succ j ih=>
    rw [zdi,ih,zdi]
    have he:m + L + (j + 1) * L=m + (j + 1 + 1) * L:=by ring
    rw [he,mul_assoc]
end zch
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR
namespace SM
open JP WE
lemma zW9 {n:ℕ} (K:Compacts Base) (s:ℝ≥0) (L q m:ℕ)
    (B κ γ:ℕ→ ℝ) (hB: ∀ r,0≤ B r) (hκ: ∀ r,0≤ κ r) (hγ: ∀ r,0≤ γ r)
    (V:zah (F:=Ambient n) K):
    (∑ i∈ Finset.range q,B m * zch.zdi L κ
      (fun r=>γ r * zal K s (r + L) V) i (m + L))≤
    (∑ i∈ Finset.range q,B m * zch.zdi L κ γ i (m + L)) *
      zal K s (m + (q + 1) * L) V:=by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [zch.zIm L κ γ
    (fun r=>zal K s r V),← mul_assoc]
  apply mul_le_mul_of_nonneg_left
  · apply zfq s _ V
    have hi':=Finset.mem_range.mp hi
    have hmul:=Nat.mul_le_mul_right L (show i + 2≤ q + 1 by omega)
    convert Nat.add_le_add_left hmul m using 1
    ring
  · exact mul_nonneg (hB m) (zch.zoy hκ hγ i (m + L))
lemma ZbN (τ:ℝ) {n:ℕ} {G:Field n} {U:Set Base}
    (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) {s:ℝ≥0} {ε:ℝ} {p L:ℕ}
    (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1) (hε:0≤ ε)
    (hsmall:τ / s + ε / τ ^ p≤ 1)
    (B D:ℕ→ ℝ) (hB: ∀ m,0≤ B m) (hD: ∀ m,0≤ D m)
    (hc: ∀ m,zbX G U s (m + 1) (B m))
    (R:zah (F:=Ambient n) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (hR: ∀ m Z,zal K s m (R Z)≤
      ε / τ ^ p * D m * zal K s (m + L) Z)
    (V:zah (F:=Ambient n) K)
    (hX: ∀ x∈ U,zaa dx G x ⬝ᵥ V x=0)
    (hY: ∀ x∈ U,zaa dy G x ⬝ᵥ V x=0)
    (hV: ∀ x∈ U,zbQ G x ⬝ᵥ V x=0) (q m:ℕ):
    let η:=τ / s + ε / τ ^ p
    let κ:=fun r=>max (zcO r (B r)) (D r * zb7 n (r + L) (B (r + L)))
    let γ:=fun r=>max (zck n r (B r)) (D r * zb7 n (r + L) (B (r + L)))
    zal K s m (zkP τ hG h K hKU R V q - V)≤
      η * ((∑ i∈ Finset.range q,zb7 n m (B m) *
        zch.zdi (L + 1) κ γ i (m + (L + 1))) + zgE n m (B m)) *
        zal K s (m + (q + 1) * (L + 1)) V:=by
  dsimp only
  have hη:0≤ τ / s + ε / τ ^ p:=
    add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  apply (ZH8 τ hG h K hKU hτ hs hτs hs1 hε hsmall B D hB hD hc R hR V hX hY hV q m).trans
  have hsum:=zW9 K s (L + 1) q m
    (fun r=>zb7 n r (B r))
    (fun r=>max (zcO r (B r)) (D r * zb7 n (r + L) (B (r + L))))
    (fun r=>max (zck n r (B r)) (D r * zb7 n (r + L) (B (r + L))))
    (fun r=>zh2 _ _ (hB r))
    (fun r=>(zhv _ (hB r)).trans (le_max_left _ _))
    (fun r=>(zf7 _ _ (hB r)).trans (le_max_left _ _)) V
  have hseed:=mul_le_mul_of_nonneg_left
    (zfq s (show m + (L + 1)≤ m + (q + 1) * (L + 1) by
      have hh:=Nat.mul_le_mul_right (L + 1) (show 1≤ q + 1 by omega)
      omega) V) (znx n m (hB m))
  calc
    _≤ (τ / s + ε / τ ^ p) * (_ * zal K s (m + (q + 1) * (L + 1)) V +
        zgE n m (B m) * zal K s (m + (q + 1) * (L + 1)) V):=
      mul_le_mul_of_nonneg_left (add_le_add hsum hseed) hη
    _=_:=by ring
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
lemma zzK (n L:ℕ) (B D:ℕ→ ℝ) (hB: ∀ m,0≤ B m) (q m:ℕ):
    0≤ zmN n L B D q m:=by
  apply add_nonneg _ (znx _ _ (hB m))
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg (zh2 _ _ (hB m))
  exact zch.zoy
    (fun r=>(zhv _ (hB r)).trans (le_max_left _ _))
    (fun r=>(zf7 _ _ (hB r)).trans (le_max_left _ _)) _ _
lemma zXD {n:ℕ} {G:Field n} {U:Set Base}
    (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) {s:ℝ≥0} {ε τ:ℝ} {p L:ℕ}
    (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1) (hε:0≤ ε)
    (hsmall:τ / s + ε / τ ^ p≤ 1)
    (B D:ℕ→ ℝ) (hB: ∀ m,0≤ B m) (hD: ∀ m,0≤ D m)
    (hc: ∀ m,zbX G U s (m + 1) (B m))
    (R:zah (F:=Ambient n) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (hR: ∀ m Z,zal K s m (R Z)≤
      ε / τ ^ p * D m * zal K s (m + L) Z)
    (q m:ℕ) (V:zah (F:=Ambient n) K) (hV:zgA G U V):
    zal K s m (zfL τ hG h K hKU R q V - V)≤
      (τ / s + ε / τ ^ p) * zmN n L B D q m *
        zal K s (m + (q + 1) * (L + 1)) V:=by
  rw [zFq]
  exact ZbN τ hG h K hKU hτ hs hτs hs1 hε hsmall
    B D hB hD hc R hR V hV.perpX hV.perpY hV.perpSecond q m
lemma zXF {n:ℕ} {G:Field n} {U:Set Base}
    (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) {s:ℝ≥0} {ε τ:ℝ} {p L:ℕ}
    (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1) (hε:0≤ ε)
    (hsmall:τ / s + ε / τ ^ p≤ 1)
    (B D:ℕ→ ℝ) (hB: ∀ m,0≤ B m) (hD: ∀ m,0≤ D m)
    (hc: ∀ m,zbX G U s (m + 1) (B m))
    (R:zah (F:=Ambient n) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (hR: ∀ m Z,zal K s m (R Z)≤
      ε / τ ^ p * D m * zal K s (m + L) Z)
    (q m:ℕ) (V:zah (F:=Ambient n) K) (hV:zgA G U V):
    zal K s m (zfL τ hG h K hKU R q V)≤
      (1 + zmN n L B D q m) *
        zal K s (m + (q + 1) * (L + 1)) V:=by
  have hh:=zXD hG h K hKU hτ hs hτs hs1 hε hsmall B D hB hD hc R hR q m V hV
  have hn:0≤ zmN n L B D q m *
      zal K s (m + (q + 1) * (L + 1)) V:=
    mul_nonneg (zzK n L B D hB q m) (apply_nonneg _ _)
  have he:zal K s m (zfL τ hG h K hKU R q V - V)≤
      zmN n L B D q m * zal K s (m + (q + 1) * (L + 1)) V:=by
    apply hh.trans
    simpa only [mul_assoc,one_mul] using mul_le_mul_of_nonneg_right hsmall hn
  have hmono:=zfq s
    (show m≤ m + (q + 1) * (L + 1) by omega) V
  calc
    _=zal K s m ((zfL τ hG h K hKU R q V - V) + V):=by
      rw [sub_add_cancel]
    _≤ zal K s m (zfL τ hG h K hKU R q V - V) +
        zal K s m V:=map_add_le_add _ _ _
    _≤ zmN n L B D q m * zal K s (m + (q + 1) * (L + 1)) V +
        zal K s (m + (q + 1) * (L + 1)) V:=add_le_add he hmono
    _=_:=by ring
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
lemma zs0 (δ τ:ℝ) {F:RField 4} {U:Set Base}
    (hF:ContDiff ℝ ∞ F) (h:zb6 F U) (K:Compacts Base)
    (hKU:(K:Set Base) ⊆ U) (b:zah (F:=ℝ) K):
    zgA (fun p=>complexify (F p)) U (zfP δ τ hF h K hKU b):=
  zmO hF h δ τ b.contDiff.contDiffOn
lemma zps {δ τ:ℝ} {F:RField 4} {U:Set Base}
    (hF:ContDiff ℝ ∞ F) (h:zb6 F U) (K:Compacts Base)
    (hKU:(K:Set Base) ⊆ U) (b:zah (F:=ℝ) K)
    {s:ℝ≥0} {B D:ℝ} (hδ:0≤ δ) (hτ:0≤ τ) (hs:0 < (s:ℝ))
    (hB:0≤ B) (hD:0≤ D) (m:ℕ)
    (hb:zal K s m b≤ B)
    (hN:WB U s m D (zdb F)):
    zal K s m (zfP δ τ hF h K hKU b)≤
      (Real.sqrt 2 * 2 ^ m * B * D) * (δ * τ):=by
  have hh:=zvu hF h hδ hτ hs hB hD b.contDiff.contDiffOn
    (((zdl s m b).mono_const hb).zcr h.isOpen) hN
  have hn:0≤ (Real.sqrt 2 * 2 ^ m * B * D) * (δ * τ):=by positivity
  have hl:WB U s m ((Real.sqrt 2 * 2 ^ m * B * D) * (δ * τ))
      (zfP δ τ hF h K hKU b):=hh
  exact zdL hs hn _
    (hl.zeO h.isOpen ((zfP δ τ hF h K hKU b).tsupport_subset.trans hKU) hn)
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
lemma zwi (L:ℕ) (B D:ℕ→ ℝ) (hB: ∀ m,0≤ B m)
    (q m:ℕ) {N:ℝ} (hN:0≤ N):0≤ zi1 L B D q m N:=by
  have h:=zzK 4 L B D hB q m
  dsimp only [zi1]
  positivity
lemma zJ2 (δ τ:ℝ) (hF:ContDiff ℝ ∞ F) (h:zb6 F U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) {s:ℝ≥0} {ε:ℝ} {p L:ℕ}
    (hδ:0≤ δ) (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1) (hε:0≤ ε)
    (hsmall:τ / s + ε / τ ^ p≤ 1)
    (B D:ℕ→ ℝ) (hB: ∀ m,0≤ B m) (hD: ∀ m,0≤ D m)
    (hc: ∀ m,zbX (fun p=>complexify (F p)) U s (m + 1) (B m))
    (R:zah (F:=Ambient 4) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (hR: ∀ m Z,zal K s m (R Z)≤
      ε / τ ^ p * D m * zal K s (m + L) Z)
    (q m:ℕ) (A N:ℝ) (hA:0≤ A) (hN:0≤ N)
    (hbN:WB U s (m + (q + 1) * (L + 1)) N (zdb F))
    (b:zah (F:=ℝ) K)
    (hb:zal K s (m + (q + 1) * (L + 1)) b≤ A):
    zal K s m (zpZ δ τ hF h K hKU R q b)≤
      zi1 L B D q m N * A * (δ * τ):=by
  have hv:=zps hF h K hKU b hδ hτ.le hs hA hN
    (m + (q + 1) * (L + 1)) hb hbN
  have ht:=zXF (zfV hF) (h.zet hF)
    K hKU hτ hs hτs hs1 hε hsmall B D hB hD hc R hR q m
    (zfP δ τ hF h K hKU b) (zs0 δ τ hF h K hKU b)
  have hbudget:=zzK 4 L B D hB q m
  calc
    _≤ (1 + zmN 4 L B D q m) *
        zal K s (m + (q + 1) * (L + 1))
          (zfP δ τ hF h K hKU b):=ht
    _≤ (1 + zmN 4 L B D q m) *
        ((Real.sqrt 2 * 2 ^ (m + (q + 1) * (L + 1)) * A * N) * (δ * τ)):=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _=_:=by dsimp only [zi1]; ring
end RM
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
open WE
lemma zY5 {A B F:Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e:A ≃ₗᵢ[ℝ] B) (K:Compacts A) {s:ℝ≥0} (hs:0 < (s:ℝ)) (m:ℕ)
    (f:zah (F:=F) (K.map e e.continuous)):
    zal K s m ((zke e K).symm f)=
      zal (K.map e e.continuous) s m f:=by
  have hh:=zPe e K hs m ((zke e K).symm f)
  rw [LinearEquiv.apply_symm_apply] at hh
  exact hh.symm
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff BigOperators
namespace SR
namespace JP
open zbi zeU
namespace Perturbation
public def linearized {n:ℕ} (P:Fin n→ Expression) (ε:ℝ) (G H:Base→ Space)
    (t:ℝ) (p:Base):ℝ:= ∑ l,ε ^ (l.val + 1) * (P l).variation G H (p,t)
lemma zZJ {n:ℕ} (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    {H K:Base→ Space} (hH:ContDiff ℝ ∞ H) (hK:ContDiff ℝ ∞ K)
    (t:ℝ) (p:Base):
    linearized P ε G (fun x=>H x + K x) t p=
      linearized P ε G H t p + linearized P ε G K t p:=by
  simp only [linearized,Expression.zHC _ G hH hK,mul_add,Finset.sum_add_distrib]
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
open zeU
public def zeY {n:ℕ} (P:Fin 3→ Fin n→ Expression) (ε:ℝ)
    (G:Base→ Space) (X:RM.RField 4) (t:ℝ):SM.Base→ Fin 3→ ℝ:=
  fun p i=>linearized (P i) ε G (X ∘ pI) t (pI.symm p)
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
open SM
public def zcU {n:ℕ} (P:Fin 3→ Fin n→ Expression) (ε:ℝ)
    (G:Base→ Space) (X:RM.RField 4):SM.Base→ Fin 3→ ℝ:=
  RM.zbA (G ∘ pI.symm) X +
    zeY P ε G X 0
end Perturbation
end JP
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
lemma zQy {U:Set Base} (hU:UniqueDiffOn ℝ U) {s C:ℝ} {m:ℕ}
    {H:Base→ Fin 4→ ℂ} (hs:0 < s) (hC:0≤ C) (hH:ContDiff ℝ ∞ H)
    (hb:WB U s m C H):WB U s m C (zfa H):=by
  apply WB.pi hU hs hC
  · intro a
    exact (Complex.conjCLE.contDiff.comp (contDiff_pi.mp hH a)).contDiffOn
  · intro a
    have hh:=(hb.component hU hs.le hC hH.contDiffOn a).linear hU hs.le
      (contDiff_pi.mp hH a).contDiffOn Complex.conjCLE.toContinuousLinearMap
    apply hh.mono_const
    apply mul_le_of_le_one_left hC
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    simp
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
lemma zJj {H K:Base→ Fin 4→ ℂ}
    (hH:ContDiff ℝ ∞ H) (hK:ContDiff ℝ ∞ K):
    zeo (fun p=>H p + K p)=zeo H + zeo K:=by
  funext w a p
  exact congrFun (zVO (contDiff_pi.mp hH a) (contDiff_pi.mp hK a)
    (w.map cvV)) p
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
public def zc5 {n:ℕ} (P:Fin 3→ Fin n→ Expression) (ε:ℝ)
    (G:Base→ Space) (X:RM.RField 4) (t:ℝ):SM.Base→ Fin 3→ ℝ:=
  fun p k=> ∑ l,ε ^ (l.val + 1) * ((1 / 2:ℝ) * ((P k l).variations 1).eval
    ![G,X ∘ pI,X ∘ pI,0] (pI.symm p,t))
public def znK {n:ℕ} {ι:Type*} [Fintype ι]
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (φ:ι→ Base→ ℝ) (H:ι→ Base→ Fin 4→ ℂ) (τ t:ℝ):
    SM.Base→ Fin 3→ ℝ:=
  fun p k=> ∑ i,zeK (P k) ε G (φ i) (H i) τ t (pI.symm p)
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
lemma ZIt {Q:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k l,(P k l).zam O)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    (B F:ℕ→ ℝ) (hB: ∀ m,1≤ B m) (hF: ∀ m,0≤ F m):
    ∃ D:ℕ→ ℝ,(∀ m,0≤ D m)∧ ∀ (G:Base→ Space) (φ:Base→ ℝ)
      (hG:ContDiff ℝ ∞ G) (hφ:ContDiff ℝ ∞ φ)
      (hGQ:Set.MapsTo (lowJet G) U Q) (s:ℝ≥0) (τ ε:ℝ),
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ 0≤ ε→ ε≤ 1→
      (∀ m,WB U s (m + zat P) (B m) (lowJet G))→
      (∀ m v,WB U s (m + zat P) (F m)
        (fun p=>fderiv ℝ φ p (cvV v)))→
      ∀ m Z,zal (zad K) s m
        (zuI hO hU P hP hG (fun _ hp=>hQO (hGQ hp))
          K hKU hφ τ ε Z)≤
        ε / τ ^ zaK P * D m * zal (zad K) s (m + zat P) Z:=by
  have hex (m:ℕ):=Zht hU hO hQ hQO P hP K hKU m (B m) (F m) (hB m) (hF m)
  choose D hD hd using hex
  refine ⟨D,hD,?_⟩
  intro G φ hG hφ hGQ s τ ε hτ hs hτs hs1 hε hε1 hGb hφb m Z
  have hl:=hd m G φ hG hφ hGQ s τ ε hτ hs hτs hs1 hε hε1
    (hGb m) (hφb m) 0 (by simp)
  have ht:=ZhU pI K
    (zvj hO hU P hP hG (fun _ hp=>hQO (hGQ hp)) K hKU hφ τ ε 0)
    hs m (m + zat P) (D m * ε / τ ^ zaK P) hl Z
  change zal _ s m (zx7 pI K _ Z)≤ _
  convert ht using 1
  ring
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
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
open SR.SM SR.zae SR.WE
open SR.zbx Set
open SR.zdV
lemma zvt {U:Set Base} (hU:IsOpen U)
    {f:Base→ Base} (hf:ContDiffOn ℝ ∞ f U) {τ D:ℝ} {m:ℕ}
    (hτ:0≤ τ) (hτ1:τ≤ 1) (hD:0≤ D)
    (hb: ∀ j,1≤ j→ j≤ m + 1→ ∀ p∈ U,
      ‖iteratedFDerivWithin ℝ j f U p‖ ≤ D) (v:Base) (hv:‖v‖ ≤ 1):
    WB U τ m D (zaa v f):=by
  have hd:WB U τ m D (fderivWithin ℝ f U):=by
    intro j hj p hp
    rw [norm_iteratedFDerivWithin_fderivWithin hU.uniqueDiffOn hp]
    exact (mul_le_mul_of_nonneg_left (hb (j+1) (by omega) (by omega) p hp)
      (pow_nonneg hτ j)).trans (mul_le_of_le_one_left hD (pow_le_one₀ hτ hτ1))
  have hh:=hd.zIS hU.uniqueDiffOn hτ
    (hf.fderivWithin hU.uniqueDiffOn le_rfl) v
  apply (hh.mono_const (mul_le_of_le_one_left hD hv)).congr
  intro p hp
  simp only [zaa,fderivWithin_of_isOpen hU hp]
end RM
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
namespace Perturbation
open WE
variable {n:ℕ} {U:Set Base} {O Q:Set LowJet}
lemma zAF
    (hU:IsOpen U) (hO:IsOpen O) (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k l,(P k l).zam O)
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
    ∃ D:ℕ→ ℝ,(∀ m,0≤ D m)∧ ∀ (G:Base→ Space) (φ:Base→ ℝ)
      (hG:ContDiff ℝ ∞ G) (hφ:ContDiff ℝ ∞ φ)
      (hGQ:Set.MapsTo (lowJet G) U Q) (s:ℝ≥0) (τ ε:ℝ),
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ 0≤ ε→ ε≤ 1→
      (∀ m,WB U s (m + zat P) (B m) (lowJet G))→
      (∀ m v,WB U s (m + zat P) (F m)
        (fun p=>fderiv ℝ φ p (cvV v)))→
      ∀ m Z,zal (zbv e (zad K) hKe) s m
        (zkR hO hU P hP hG (fun _ hp=>hQO (hGQ hp))
          K hKU hφ τ ε e he hi hKe Z)≤
        ε / τ ^ zaK P * D m *
          zal (zbv e (zad K) hKe) s (m + zat P) Z:=by
  obtain ⟨D,hD,hd⟩:=ZIt hU hO hQ hQO P hP K hKU B F hB hF
  let E:=fun m=>zd6 m (I m) (I m) * D m *
    (((m + zat P).factorial:ℝ) * J (m + zat P) ^ (m + zat P))
  have hI0 (m:ℕ):0≤ I m:=zero_le_one.trans (hI m)
  have hJ0 (m:ℕ):0≤ J m:=zero_le_one.trans (hJ m)
  refine ⟨E,fun m=>mul_nonneg (mul_nonneg (zjc m (hI0 m) (hI0 m)) (hD m))
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hJ0 _) _)),?_⟩
  intro G φ hG hφ hGQ s τ ε hτ hs hτs hs1 hε hε1 hGb hφb m Z
  have hDm:=hD m
  have hR:=hd G φ hG hφ hGQ s τ ε hτ hs hτs hs1 hε hε1 hGb hφb m
  have hfield:=RM.zvt e.open_target hi s.coe_nonneg hs1
    (hI0 m) (hibound m)
  have hb:=ZmN e (zad K) hKe he hi
    (zuI hO hU P hP hG (fun _ hp=>hQO (hGQ hp)) K hKU hφ τ ε)
    hs hs1 (hJ (m + zat P)) (hI m) (hI0 m) (by positivity)
    (hebound (m + zat P))
    (fun j hj hjm=>hibound m j hj (hjm.trans (Nat.le_succ m))) hfield hR Z
  change zal _ s m (zCS e (zad K) hKe he hi _ Z)≤ _
  convert hb using 1
  dsimp only [E]
  ring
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
lemma zsz {δ:ℝ} (hδ:0≤ δ)
    (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1) (hε:0≤ ε)
    (hsmall:τ / s + ε / τ ^ zaK P≤ 1) (q m:ℕ) {A N:ℝ}
    (hA:0≤ A) (hN:0≤ N)
    (hn:WB c.e.target s (m + (q + 1) * (zat P + 1)) N (zdb c.realMap))
    (b:zah (F:=ℝ) c.zbG)
    (hb:zal c.zbG s (m + (q + 1) * (zat P + 1)) b≤ A):
    zal K s m (c.zed δ q b)≤
      ((m.factorial:ℝ) * c.J m ^ m * zi1 (zat P) c.C c.D q m N) * A * (δ * τ):=by
  have hz:=zJ2 δ τ c.smoothMap c.zmd c.zbG
    (zgG c.e (zad K) c.supportChart) hδ hτ hs hτs hs1 hε hsmall
    c.C c.D c.nonnegC c.nonnegD c.coefficients c.operator c.polynomial q m A N hA hN hn b hb
  unfold zed
  rw [zY5 _ _ hs]
  have hp:=zRZ c.e c.smoothForward (zad K) c.supportChart hs hs1
    (c.oneLEJ m) (c.coordinates m) (c.zc1 δ q b)
  apply hp.trans
  calc
    _≤ (m.factorial:ℝ) *
        (zi1 (zat P) c.C c.D q m N * A * (δ * τ)) * c.J m ^ m:=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _))
        (pow_nonneg (zero_le_one.trans (c.oneLEJ m)) _)
    _=_:=by ring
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
lemma zMM {δ τ s ε E A D:ℝ} {r p:ℕ}
    (hδ:0 < δ) (hτ:0 < τ) (hs:0 < s) (hτ1:τ≤ 1)
    (hε:0≤ ε) (hE:0≤ E) (hA:0≤ A) (hD:0≤ D) (hp:r≤ p):
    δ⁻¹ ^ 2 * (E * ε * (A * (δ * τ)) * (D * (δ * τ)) / τ ^ r)≤
      (τ / s + ε / τ ^ p) * E * A * D:=by
  have hfrac:ε / τ ^ r≤ ε / τ ^ p:=
    div_le_div_of_nonneg_left hε (pow_pos hτ p) (pow_le_pow_of_le_one hτ.le hτ1 hp)
  have hsmall:ε * τ ^ 2 / τ ^ r≤ τ / s + ε / τ ^ p:=by
    calc
      _=(ε / τ ^ r) * τ ^ 2:=by ring
      _≤ ε / τ ^ r:=mul_le_of_le_one_right (div_nonneg hε (pow_nonneg hτ.le _))
        (pow_le_one₀ hτ.le hτ1)
      _≤ ε / τ ^ p:=hfrac
      _≤ _:=le_add_of_nonneg_left (div_nonneg hτ.le hs.le)
  calc
    _=(ε * τ ^ 2 / τ ^ r) * (E * A * D):=by
      field_simp [hδ.ne']
    _≤ (τ / s + ε / τ ^ p) * (E * A * D):=
      mul_le_mul_of_nonneg_right hsmall (mul_nonneg (mul_nonneg hE hA) hD)
    _=_:=by ring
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
public def zoX (n L:ℕ) (B D:ℕ→ ℝ) (q m:ℕ):ℝ:=
  let A:=zmN n L B D q (m + 1)
  (n:ℝ) * 2 ^ m * ((1 + 2 * A) * (2 + 2 * A) + (1 + 2 * A))
end SM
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
public def zcj (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (A:SM.Base→ Tensor):
    zah (F:=Fin 4→ ℂ) K:=c.zed δ q (d.amplitude hρ A)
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
lemma Zar {ι:Type*} (s:Finset ι) (f:ι→ M→ V) {p:M}
    (hf: ∀ i∈ s,MDifferentiableAt pM 𝓘(ℝ,V) (f i) p):
    zbB (∑ i∈ s,f i) p=
      ∑ i∈ s,zbB (f i) p:=by
  have hsum: ∀ (t:Finset ι),(∀ i∈ t,MDifferentiableAt pM 𝓘(ℝ,V) (f i) p)→
      zbB (∑ i∈ t,f i) p= ∑ i∈ t,zbB (f i) p:=fun t=>by
    induction t using Finset.cons_induction with
    | empty=>
      intro _
      simp only [Finset.sum_empty,zbB]
      have:mfderiv pM 𝓘(ℝ,V) (0:M→ V) p=0:=mfderiv_const
      rw [this]; ext v; rfl
    | cons a t ha ih=>
      intro ht
      rw [Finset.sum_cons,Finset.sum_cons]
      have ha':=ht a (Finset.mem_cons_self a t)
      have ht': ∀ i∈ t,MDifferentiableAt pM 𝓘(ℝ,V) (f i) p:=
        fun i hi=>ht i (Finset.mem_cons_of_mem hi)
      have hst:MDifferentiableAt pM 𝓘(ℝ,V) (∑ i∈ t,f i) p:=by
        clear ih ha' ha ht
        induction t using Finset.cons_induction with
        | empty=>
          rw [Finset.sum_empty]
          exact mdifferentiableAt_const (I:=pM) (I':=𝓘(ℝ,V)) (c:=(0:V))
        | cons b u hb ihu=>
          rw [Finset.sum_cons]
          exact (ht' b (Finset.mem_cons_self b u)).add (ihu (fun i hi=>ht' i (Finset.mem_cons_of_mem hi)))
      have hadd:zbB (f a + ∑ i∈ t,f i) p=
          zbB (f a) p + zbB (∑ i∈ t,f i) p:=by
        unfold zbB
        rw [(ha'.hasMFDerivAt.add hst.hasMFDerivAt).mfderiv]
      exact hadd.trans (congrArg _ (ih ht'))
  exact hsum s hf
lemma ZDj {ι:Type*} [Fintype ι]
    (F:M→ V) (f:ι→ M→ V) {p:M}
    (hf: ∀ i,MDifferentiableAt pM 𝓘(ℝ,V) (f i) p)
    (v w:TangentSpace pM p):
    zg3 F (∑ i,f i) p v w= ∑ i,zg3 F (f i) p v w:=by
  unfold zg3
  rw [Zar Finset.univ f (fun i _=>hf i)]
  simp only [sum_apply,inner_sum,sum_inner,Finset.sum_add_distrib]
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
lemma zLZ (F U:M→ Space) (p:M) (v w:TangentSpace pM p):
    zbN F U p v w=zg3 F U p v w:=rfl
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
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XaS: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
omit [IsManifold pM ∞ M] [CompactSpace M] in
lemma zZD {ι:Type*} [Fintype ι]
    (F:M→ Space) (f:ι→ M→ Space) (hf: ∀ i,ContMDiff pM sM ∞ (f i)):
    zbN F (∑ i,f i)=fun p=> ∑ i,zbN F (f i) p:=by
  funext p
  ext v w
  simpa only [sum_apply,zLZ] using
    ZDj F f (fun i=>((hf i) p).mdifferentiableAt (by simp)) v w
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
local instance (p:M):NormedAddCommGroup (CT p):=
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
namespace RM
open SM zai
public def zqS (J:zeL):Fin 3→ RVec 4:=
  ![zaQ (J 0) (J 1) (J 2),zaQ (J 0) (J 1) (J 3),
    zaQ (J 0) (J 1) (J 4)]
@[simp] lemma XDJ (F:RField 4) (p:Base):
    zqS (zbY F p)=zak F p:=rfl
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
end RM
end SR
end
section
open Set Filter TopologicalSpace
open scoped ContDiff Topology
namespace SR
namespace zai
open SM RM
public structure zhX (F:RField 4) (φ:Base→ ℝ) where
  chart:OpenPartialHomeomorph Base Base
  phase: ∀ x,(chart x).1=φ x
  smooth:ContDiff ℝ ∞ chart
  smoothInverse:ContDiff ℝ ∞ chart.symm
  sourceCompact:Compacts Base
  targetCompact:Compacts Base
  domain:Set Base
  sourceBound:chart.source ⊆ sourceCompact
  targetBound:chart.target ⊆ targetCompact
  targetInside:(targetCompact:Set Base) ⊆ domain
  good:zb6 (F ∘ chart.symm) domain
end zai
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
public def Zqm:zeL→ₗᵢ[ℝ] TwoJet 4 where
  toLinearMap:=zjo.toLinearMap
  norm_map' J:=by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg J)).mpr
      intro i
      exact (zMx (J i)).trans_le (norm_le_pi_norm J i)
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (zjo J))).mpr
      intro i
      exact (zMx (J i)).symm.trans_le (norm_le_pi_norm (zjo J) i)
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
lemma zS8 {U:Set Base} (hU:IsOpen U)
    {Ω K:Set zeL} (hΩ:zyu Ω) (hK:IsCompact K) (hKΩ:K ⊆ Ω)
    (m:ℕ):
    ∃ D:ℝ,1≤ D∧ ∀ (F:RField 4) (s C:ℝ),0 < s→ 1≤ C→
      ContDiff ℝ ∞ F→ MapsTo (zbY F) U K→
      WB U s m C (zbY F)→
      zbX (fun p=>complexify (F p)) U s m
        ((m.factorial:ℝ) * D * C^m):=by
  have hKc:IsCompact (zjo '' K):=hK.image zjo.continuous
  have hKo:zjo '' K ⊆ zCm:=by
    rintro _ ⟨J,hJ,rfl⟩
    exact zTu (hΩ.determinant J (hKΩ hJ)) (hΩ.good J (hKΩ hJ))
  obtain ⟨D,hD,hd⟩:=ZpD hU
    zQ4 hKc hKo m
  refine ⟨D,hD,?_⟩
  intro F s C hs hC hF hFK hb
  apply hd (fun p=>complexify (F p)) s C hs hC (zfV hF).contDiffOn
  · intro p hp
    rw [zHx hF]
    exact mem_image_of_mem zjo (hFK hp)
  · rw [zHx hF]
    exact zCb hU.uniqueDiffOn (zrG hF).contDiffOn hb Zqm
end SM
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace RM
open SM WE
public def zCn:Set zeL:=
  {J | NF.gramDet (J 0) (J 1)≠ 0∧zaQ (J 0) (J 1) (J 4)≠ 0}
lemma zCo:zyu zCn:=by
  refine ⟨?_,fun _ h=>h.1,fun _ h=>h.2⟩
  apply isOpen_iff_mem_nhds.mpr
  intro J hJ
  have hs (i:Fin 5):ContDiffAt ℝ ∞ (fun K:zeL=>K i) J:=
    (ContinuousLinearMap.proj i:zeL→L[ℝ] RVec 4).contDiff.contDiffAt
  have hd:Continuous (fun K:zeL=>NF.gramDet (K 0) (K 1)):=by
    unfold NF.gramDet dotProduct
    fun_prop
  exact (hd.continuousAt.eventually_ne hJ.1).and
    ((zgI (hs 0) (hs 1) (hs 4) hJ.1).continuousAt.eventually_ne hJ.2)
lemma zS7 {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (K:TopologicalSpace.Compacts Base)
    (hD: ∀ p∈ (K:Set Base),
      NF.gramDet (zaa dx F p) (zaa dy F p)≠ 0)
    (hB: ∀ p∈ (K:Set Base),zgw F p≠ 0):
    ∃ (ε:ℝ) (Q:Set zeL),0 < ε∧IsCompact Q∧Q ⊆ zCn∧
      ∀ G:RField 4,(∀ p∈ (K:Set Base),‖zbY G p - zbY F p‖ < ε)→
        MapsTo (zbY G) K Q:=by
  let J:=zbY F '' (K:Set Base)
  have hJ:IsCompact J:=K.isCompact.image (zrG hF).continuous
  have hJa:J ⊆ zCn:=by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨hD p hp,hB p hp⟩
  obtain ⟨ε,hε,he⟩:=hJ.exists_cthickening_subset_open zCo.isOpen hJa
  refine ⟨ε,Metric.cthickening ε J,hε,hJ.cthickening,he,?_⟩
  intro G hGF p hp
  apply Metric.thickening_subset_cthickening
  apply Metric.mem_thickening_iff.mpr
  exact ⟨zbY F p,mem_image_of_mem _ hp,by simpa only [dist_eq_norm] using hGF p hp⟩
end RM
end SR
end
section
open Set TopologicalSpace
open scoped ContDiff
namespace SR
namespace RM
open SM WE
lemma ZFS {U:Set Base} (hU:IsOpen U) {F:RField 4}
    (hF:ContDiff ℝ ∞ F) {C:ℝ} (hC:0≤ C)
    (hb:WB U 1 2 C F) {p:Base} (hp:p∈ U):
    ‖zbY F p‖ ≤ C:=by
  have h1 (v:Base) (hv:‖v‖ =1):WB U 1 1 C (zaa v F):=by
    change WB U 1 1 C (fun x=>fderiv ℝ F x v)
    simpa only [hv,div_one,one_mul] using hb.directional hU zero_lt_one hF.contDiffOn v
  have h2 (v w:Base) (hv:‖v‖ =1) (hw:‖w‖ =1):
      ‖zaa v (zaa w F) p‖ ≤ C:=by
    have hd:=(h1 w hw).directional hU zero_lt_one (zbK hF w).contDiffOn v
    simpa only [zaa,hv,div_one,one_mul] using hd.norm_le hp
  have hx:‖dx‖ =1:=by simp [dx]
  have hy:‖dy‖ =1:=by simp [dy]
  apply (pi_norm_le_iff_of_nonneg hC).mpr
  intro i
  fin_cases i
  · exact (h1 dx hx).norm_le hp
  · exact (h1 dy hy).norm_le hp
  · exact h2 dx dx hx hx
  · exact h2 dx dy hx hy
  · exact h2 dy dy hy hy
lemma Zp3 {T:Base→ Base} (hT:ContDiff ℝ ∞ T)
    (K:Compacts Base):
    ∃ D:ℝ,1≤ D∧ ∀ (F:RField 4),ContDiff ℝ ∞ F→ ∀ C:ℝ,
      0≤ C→ SR.WE.WB univ 1 2 C F→
      ∀ p∈ (K:Set Base),‖zbY (F ∘ T) p‖ ≤ D*C:=by
  obtain ⟨r,hr⟩:=K.isCompact.isBounded.subset_ball (0:Base)
  obtain ⟨B,hB,hb⟩:=zeX Metric.isOpen_ball isOpen_univ
    (isCompact_closedBall (0:Base) r) Metric.ball_subset_closedBall (subset_univ _)
    hT.contDiffOn 2
  let D:ℝ:=((2:ℕ).factorial:ℝ)*B^2
  have hD:1≤ D:=by dsimp [D]; nlinarith [sq_nonneg (B-1)]
  refine ⟨D,hD,?_⟩
  intro F hF C hC hFC p hp
  have hcoord (j:ℕ) (_:1≤ j) (hj:j≤ 2) (x:Base)
      (hx:x∈ Metric.ball (0:Base) r):
      ‖iteratedFDerivWithin ℝ j T (Metric.ball (0:Base) r) x‖ ≤ B:=by
    simpa only [one_pow,one_mul] using hb 1 zero_le_one le_rfl j hj x hx
  have hc:=hFC.zgY Metric.isOpen_ball.uniqueDiffOn uniqueDiffOn_univ
    zero_lt_one le_rfl hB hC hT.contDiffOn hF.contDiffOn (mapsTo_univ _ _) hcoord
  have hn:=ZFS Metric.isOpen_ball (hF.comp hT) (by positivity) hc (hr hp)
  simpa only [D,mul_assoc,mul_left_comm,mul_comm] using hn
end RM
end SR
namespace SR
namespace zai
open SM RM WE
lemma zhX.Zia {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {φ:Base→ ℝ} (c:zhX F φ):
    ∃ (ρ:ℝ) (Q:Set zeL),0 < ρ∧IsCompact Q∧Q ⊆ zCn∧
      ∀ (G:RField 4),ContDiff ℝ ∞ G→ ∀ C:ℝ,0≤ C→ C < ρ→
      SR.WE.WB univ 1 2 C (G-F)→
      MapsTo (zbY (G ∘ c.chart.symm)) c.chart.target Q∧
        zb6 (G ∘ c.chart.symm) c.chart.target:=by
  obtain ⟨ε,Q,hε,hQ,hQa,hclose⟩:=zS7 (hF.comp c.smoothInverse)
    c.targetCompact (fun p hp=>c.good.determinant p (c.targetInside hp))
    (fun p hp=>c.good.good p (c.targetInside hp))
  obtain ⟨D,hD,hd⟩:=Zp3 c.smoothInverse c.targetCompact
  have hDp:0 < D:=zero_lt_one.trans_le hD
  refine ⟨ε/D,Q,div_pos hε hDp,hQ,hQa,?_⟩
  intro G hG C hC hCρ hb
  have hDC:D*C < ε:=by
    simpa only [mul_comm] using (lt_div_iff₀ hDp).mp hCρ
  have hsmall (p:Base) (hp:p∈ (c.targetCompact:Set Base)):
      ‖zbY (G ∘ c.chart.symm) p - zbY (F ∘ c.chart.symm) p‖ < ε:=by
    have hj:=hd (G-F) (hG.sub hF) C hC hb p hp
    have he:(G-F) ∘ c.chart.symm=(G ∘ c.chart.symm) - (F ∘ c.chart.symm):=rfl
    rw [he,zGm (hG.comp c.smoothInverse) (hF.comp c.smoothInverse)] at hj
    exact hj.trans_lt hDC
  have hmaps:MapsTo (zbY (G ∘ c.chart.symm)) c.chart.target Q:=
    fun p hp=>hclose (G ∘ c.chart.symm) hsmall (c.targetBound hp)
  refine ⟨hmaps,c.chart.open_target,?_,?_⟩
  · intro p hp
    exact (hQa (hmaps hp)).1
  · intro p hp
    exact (hQa (hmaps hp)).2
end zai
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
namespace RM
open SM WE FS
lemma zJg {T:Base→ Base} (hT:ContDiff ℝ ∞ T)
    (K:Compacts Base) {U:Set Base} (hU:IsOpen U) (hUK:U ⊆ K) (m:ℕ):
    ∃ D:ℝ,1≤ D∧ ∀ (F:RField 4),ContDiff ℝ ∞ F→ ∀ s C:ℝ,
      0 < s→ s≤ 1→ 0≤ C→
      (∀ j≤ m+2,SR.WE.WB univ 1 j (C/s^(j-2)) F)→
      WB U s m (D*C) (zbY (F ∘ T)):=by
  obtain ⟨B,hB,hb⟩:=zeX hU isOpen_univ K.isCompact hUK
    (subset_univ _) hT.contDiffOn (m+2)
  let D:ℝ:=((m+2).factorial:ℝ)*B^(m+2)
  have hD:1≤ D:=one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (m+2))) (one_le_pow₀ hB)
  refine ⟨D,hD,?_⟩
  intro F hF s C hs hs1 hC hp
  have hcomp (j:ℕ) (hj:j≤ m+2):
      WB U 1 j (D*C/s^(j-2)) (F ∘ T):=by
    have hc (k:ℕ) (_:1≤ k) (hk:k≤ j) (x:Base) (hx:x∈ U):
        ‖iteratedFDerivWithin ℝ k T U x‖ ≤ B:=by
      simpa only [one_pow,one_mul] using hb 1 zero_le_one le_rfl k (hk.trans hj) x hx
    have hh:=(hp j hj).zgY hU.uniqueDiffOn uniqueDiffOn_univ
      zero_lt_one le_rfl hB (div_nonneg hC (pow_nonneg hs.le _))
      hT.contDiffOn hF.contDiffOn (mapsTo_univ _ _) hc
    apply hh.mono_const
    calc
      (j.factorial:ℝ)*(C/s^(j-2))*B^j=((j.factorial:ℝ)*B^j)*C/s^(j-2):=by ring
      _≤ D*C/s^(j-2):=by
        apply div_le_div_of_nonneg_right _ (pow_nonneg hs.le _)
        apply mul_le_mul_of_nonneg_right _ hC
        dsimp [D]
        gcongr
  have hfirst (v:Base) (hv:‖v‖ =1) (j:ℕ) (hj:j≤ m+1):
      WB U 1 j (D*C/s^(j-1)) (zaa v (F ∘ T)):=by
    have hh:=(hcomp (j+1) (by omega)).directional hU zero_lt_one (hF.comp hT).contDiffOn v
    change WB U 1 j (D*C/s^(j-1)) (fun x=>fderiv ℝ (F ∘ T) x v)
    have he:j+1-2=j-1:=by omega
    simpa only [hv,one_mul,div_one,he] using hh
  have hC':0≤ D*C:=mul_nonneg (zero_le_one.trans hD) hC
  have hd (f:RField 4) (hf:ContDiff ℝ ∞ f)
      (hf': ∀ j≤ m+1,WB U 1 j (D*C/s^(j-1)) f)
      (v:Base) (hv:‖v‖ =1):WB U s m (D*C) (zaa v f):=by
    intro j hj x hx
    have hh:=((hf' (j+1) (by omega)).directional hU zero_lt_one hf.contDiffOn v)
      j le_rfl x hx
    simp only [one_pow,one_mul,div_one,hv,Nat.add_sub_cancel] at hh
    calc
      _≤ s^j*(D*C/s^j):=mul_le_mul_of_nonneg_left hh (pow_nonneg hs.le _)
      _=D*C:=by field_simp
  have hf (v:Base) (hv:‖v‖ =1):
      WB U s m (D*C) (zaa v (F ∘ T)):=by
    apply hd (F ∘ T) (hF.comp hT) _ v hv
    intro j hj
    apply (hcomp j (by omega)).mono_const
    exact div_le_div_of_nonneg_left hC' (pow_pos hs _)
      (pow_le_pow_of_le_one hs.le hs1 (by omega))
  have hdd (v w:Base) (hv:‖v‖ =1) (hw:‖w‖ =1):
      WB U s m (D*C) (zaa v (zaa w (F ∘ T))):=
    hd _ (zbK (hF.comp hT) w) (hfirst w hw) v hv
  have hx:‖dx‖ =1:=by simp [dx]
  have hy:‖dy‖ =1:=by simp [dy]
  change WB U s m (D*C) (fun x i=>zbY (F ∘ T) x i)
  apply WB.pi hU.uniqueDiffOn hs hC'
  · intro i
    fin_cases i <;> first
      | exact (zbK (hF.comp hT) _).contDiffOn
      | exact (zbK (zbK (hF.comp hT) _) _).contDiffOn
  · intro i
    fin_cases i
    · exact hf dx hx
    · exact hf dy hy
    · exact hdd dx dx hx hx
    · exact hdd dx dy hx hy
    · exact hdd dy dy hy hy
end RM
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP zai WE RM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma zor {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (i:A.centers) (F G:M→ V):
    A.zab i (F-G)=A.zab i F - A.zab i G:=by
  funext x
  by_cases hx:pI.symm x∈ (chart (i:M)).target <;>
    simp [zab,zay,localize,hx,smul_sub]
end SmoothingAtlas
end FS
end SR
end
section
open scoped ContDiff
namespace SR
namespace zae
open SM RM zdV WE zbx
lemma ZVW {V:Set Base} (hV:IsOpen V)
    {ρ R:ℝ} (hρ:0 < ρ) (m:ℕ) (C I Q Ψ:ℝ)
    (hI:1≤ I) (hQ:1≤ Q) (hΨ:1≤ Ψ):
    let J:=2 ^ m * Q * (m.factorial:ℝ) * I ^ m
    ∃ A₀:ℝ,1≤ A₀∧ ∀ (U:Set Base) (s r:ℝ)
      (reference:Base→ Tensor) (F:RField 4) (ψ:Base→ ℝ)
      (forms:Base→ Tensor→L[ℝ] ℝ) (χ e:Base→ Base)
      (_h:zdu U V s r ρ R reference F ψ forms χ e)
      (d:Budgets U V s F ψ forms χ e),
      d.inv m=I→ d.forms m=Q→ d.psi m=Ψ→ 0 < s→ s≤ 1→
      ∀ (A B:Base→ Tensor) (D:ℝ),0≤ C→ 0≤ D→
      ContDiffOn ℝ ∞ A U→ ContDiffOn ℝ ∞ B U→
      zaW U reference r A→ zaW U reference r B→
      WB U s m C A→ WB U s m C B→
      WB U s m D (A - B)→
      WB V s m A₀ (zb0 ψ (coefficient forms e A))∧
      WB V s m A₀ (zb0 ψ (coefficient forms e B))∧
      WB V s m (A₀ * J * D)
        (fun x=>zb0 ψ (coefficient forms e A) x -
          zb0 ψ (coefficient forms e B) x):=by
  dsimp only
  let J:=2 ^ m * Q * (m.factorial:ℝ) * I ^ m
  let C':=max 1 (J * C)
  obtain ⟨A₀,hA₀,ha⟩:=zC1 (R:=R) hV.uniqueDiffOn hρ
    (show 1≤ C' from le_max_left _ _) (zero_le_one.trans hΨ) m
  refine ⟨A₀,hA₀,?_⟩
  intro U s r reference F ψ forms χ e h d hi hq hψ hs hs1 A B D hC hD hA hB hballA hballB hbA hbB hbD
  have heq:zfY d m=J:=by simp only [zfY,hi,hq,J]
  have hcoeff (X:Base→ Tensor) (hX:ContDiffOn ℝ ∞ X U)
      (hbX:WB U s m C X):WB V s m C' (coefficient forms e X):=by
    have hh:=zHI h.openU.uniqueDiffOn hV.uniqueDiffOn hs hs1
      (d.inv_pos m) (zero_le_one.trans (d.forms_pos m)) hC h.smoothQ h.smoothInv
      h.invInto hX (d.inv_bound m) (d.forms_bound m) hbX
    change WB V s m (zfY d m * C) _ at hh
    rw [heq] at hh
    exact hh.mono_const (le_max_right _ _)
  have hdiff:=zQr h.openU.uniqueDiffOn hV.uniqueDiffOn
    hs hs1 (d.inv_pos m) (zero_le_one.trans (d.forms_pos m)) hD h.smoothQ h.smoothInv
    h.invInto hA hB (d.inv_bound m) (d.forms_bound m) hbD
  change WB V s m (zfY d m * D) _ at hdiff
  rw [heq] at hdiff
  have hJ:0≤ J:=by dsimp [J]; positivity
  have hcut:WB V s m Ψ ψ:=by simpa only [hψ] using d.psi_bound m
  have hh:=ha s (J * D) ψ (coefficient forms e A) (coefficient forms e B) hs
    (mul_nonneg hJ hD) h.smoothPsi
    (zpU h.smoothQ h.smoothInv h.invInto hA)
    (zpU h.smoothQ h.smoothInv h.invInto hB)
    (zoG h.invInto h.margin hballA)
    (zoG h.invInto h.margin hballB) hcut (hcoeff A hA hbA)
    (hcoeff B hB hbB) hdiff
  exact ⟨hh.1,hh.2.1,by simpa only [J,mul_assoc] using hh.2.2⟩
end zae
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
namespace Perturbation
open zae RM WE zbx
lemma zP8 {V:Set SM.Base} (hV:IsOpen V)
    {ρ R:ℝ} (hρ:0 < ρ) (m:ℕ) (A I Q Ψ:ℝ)
    (hI:1≤ I) (hQ:1≤ Q) (hΨ:1≤ Ψ):
    let J:=2 ^ m * Q * (m.factorial:ℝ) * I ^ m
    ∃ A₀:ℝ,1≤ A₀∧ ∀ {n:ℕ} {P:Fin 3→ Fin n→ Expression}
      {ε τ:ℝ} {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
      {K:Compacts Base} {s:ℝ≥0} (c:zau P ε G hG φ K τ s)
      {r:ℝ} {reference:SM.Base→ Tensor}
      (ψ:zah (F:=ℝ) c.zbG)
      (Qf:SM.Base→ Tensor→L[ℝ] ℝ)
      (h:zdu c.e.source c.e.target s r ρ R reference c.realMap ψ Qf c.e c.e.symm)
      (d:Budgets c.e.source c.e.target s c.realMap ψ Qf c.e c.e.symm),
      c.e.target=V→ d.inv m=I→ d.forms m=Q→ d.psi m=Ψ→
      0 < (s:ℝ)→ s≤ 1→
      ∀ (B C:SM.Base→ Tensor) (D:ℝ),0≤ A→ 0≤ D→
      ContDiffOn ℝ ∞ B c.e.source→ ContDiffOn ℝ ∞ C c.e.source→
      zaW c.e.source reference r B→ zaW c.e.source reference r C→
      WB c.e.source s m A B→ WB c.e.source s m A C→
      WB c.e.source s m D (B - C)→
      zal c.zbG s m (c.ziA ψ Qf h hρ B)≤ A₀∧
      zal c.zbG s m (c.ziA ψ Qf h hρ C)≤ A₀∧
      zal c.zbG s m
        (c.ziA ψ Qf h hρ B - c.ziA ψ Qf h hρ C)≤ A₀ * J * D:=by
  obtain ⟨A₀,hA₀,ha⟩:=ZVW (R:=R) hV hρ m A I Q Ψ hI hQ hΨ
  refine ⟨A₀,hA₀,?_⟩
  intro n P ε τ G hG φ K s c r reference ψ Qf h d hv hi hq hψ hs hs1 B C D hA hD hB hC
    hballB hballC hbB hbC hbD
  rw [← hv] at ha
  obtain ⟨hu,hv',hd⟩:=ha c.e.source s r reference c.realMap ψ Qf c.e c.e.symm h d
    hi hq hψ hs hs1 B C D hA hD hB hC hballB hballC hbB hbC hbD
  let b:=c.ziA ψ Qf h hρ B
  let e:=c.ziA ψ Qf h hρ C
  have heb:(b:SM.Base→ ℝ)=zdV.zb0 ψ (coefficient Qf c.e.symm B):=
    funext (c.zs7 ψ Qf h hρ hB hballB)
  have hec:(e:SM.Base→ ℝ)=zdV.zb0 ψ (coefficient Qf c.e.symm C):=
    funext (c.zs7 ψ Qf h hρ hC hballC)
  let J:=2 ^ m * Q * (m.factorial:ℝ) * I ^ m
  have hJ:0≤ J:=by dsimp [J]; positivity
  have hA0:0≤ A₀:=zero_le_one.trans hA₀
  have hD0:0≤ A₀ * J * D:=mul_nonneg (mul_nonneg hA0 hJ) hD
  have hb:WB c.e.target s m A₀ b:=by simpa only [heb] using hu
  have he:WB c.e.target s m A₀ e:=by simpa only [hec] using hv'
  have hdiff:WB c.e.target s m (A₀ * J * D) (b - e):=by
    change WB c.e.target s m _ (fun x=>b x - e x)
    simpa only [heb,hec] using hd
  have hsp:=zgG c.e (zad K) c.supportChart
  exact ⟨zdL hs hA0 b
      (hb.zeO c.e.open_target (b.tsupport_subset.trans hsp) hA0),
    zdL hs hA0 e
      (he.zeO c.e.open_target (e.tsupport_subset.trans hsp) hA0),
    zdL hs hD0 (b - e)
      (hdiff.zeO c.e.open_target ((b - e).tsupport_subset.trans hsp) hD0)⟩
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
open zae RM WE
public structure zc7 {n:ℕ} (P:Fin 3→ Fin n→ Expression) where
  U:Set Base
  O:Set LowJet
  Q:Set LowJet
  V:Set SM.Base
  openU:IsOpen U
  openO:IsOpen O
  openV:IsOpen V
  compact:IsCompact Q
  subsetDomain:Q ⊆ O
  smoothP: ∀ k l,(P k l).zam O
  C:ℕ→ ℝ
  D:ℕ→ ℝ
  J:ℕ→ ℝ
  inv:ℕ→ ℝ
  forms:ℕ→ ℝ
  psi:ℕ→ ℝ
  normal:ℕ→ ℝ
  B:ℕ→ ℝ
  F:ℕ→ ℝ
  nonnegC: ∀ m,0≤ C m
  oneLEJ: ∀ m,1≤ J m
  oneLEInv: ∀ m,1≤ inv m
  oneLEForms: ∀ m,1≤ forms m
  oneLEPsi: ∀ m,1≤ psi m
  oneLENormal: ∀ m,1≤ normal m
  oneLEB: ∀ m,1≤ B m
  nonnegF: ∀ m,0≤ F m
namespace zc7
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression}
    (p:zc7 P) {ε τ:ℝ} {s:ℝ≥0}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ} {K:Compacts Base}
    {c:zau P ε G hG φ K τ s}
    {r ρ R:ℝ} {reference:SM.Base→ Tensor}
public structure Fits (d:zbM c r ρ R reference):Prop where
  domain:c.U=p.U
  coefficients:c.C=p.C
  perturbation:c.D=p.D
  coordinates:c.J=p.J
  target:c.e.target=p.V
  inverse:d.budgets.inv=p.inv
  forms:d.budgets.forms=p.forms
  cutoff:d.budgets.psi=p.psi
  normal:d.budgets.normal=p.normal
  jets:d.B=p.B
  phase:d.F=p.F
  range:d.compactJets=p.Q
end zc7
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
namespace zcs
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ} {s:ℝ≥0}
  {r ρ R:ℝ} {reference:SM.Base→ Tensor}
public def Fits (d:zcs P ε τ s r ρ R reference)
    (p:Fin 3→ zc7 P):Prop:= ∀ j,(p j).Fits (d.data j)
public def zf1 (d:zcs P ε τ s r ρ R reference)
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (f:SM.Base→ Tensor):SM.Base→ Tensor:=
  zhe P ε d.G d.phase
    (fun j=>(d.data j).zcj hρ δ q f) τ 0
end zcs
end Perturbation
end JP
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zai
open SM RM WE
lemma zhX.zQc {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {φ:Base→ ℝ} (c:zhX F φ):
    ∃ (ρ:ℝ) (D E:ℕ→ ℝ),0 < ρ∧(∀ m,1≤ D m)∧(∀ m,1≤ E m)∧
      ∀ (G:RField 4),ContDiff ℝ ∞ G→ ∀ C₀:ℝ,0≤ C₀→ C₀ < ρ→
      SR.WE.WB univ 1 2 C₀ (G-F)→
      zb6 (G ∘ c.chart.symm) c.chart.target∧
      ∀ (m:ℕ) (s C:ℝ),0 < s→ 1≤ C→
        WB c.chart.target s m C (zbY (G ∘ c.chart.symm))→
        zbX (fun p=>complexify ((G ∘ c.chart.symm) p))
          c.chart.target s m ((m.factorial:ℝ) * D m * C^m)∧
        WB c.chart.target s m ((m.factorial:ℝ) * E m * C^m)
          (zdb (G ∘ c.chart.symm)):=by
  obtain ⟨ρ,Q,hρ,hQ,hQa,hnear⟩:=c.Zia hF
  choose D hD hd using fun m=>zS8 c.chart.open_target
    zCo hQ hQa m
  choose E hE he using fun m=>ZoT c.chart.open_target
    zCo hQ hQa m
  refine ⟨ρ,D,E,hρ,hD,hE,?_⟩
  intro G hG C₀ hC₀ hCρ hb
  obtain ⟨hmap,hdom⟩:=hnear G hG C₀ hC₀ hCρ hb
  refine ⟨hdom,?_⟩
  intro m s C hs hC hj
  exact ⟨hd m (G ∘ c.chart.symm) s C hs hC (hG.comp c.smoothInverse) hmap hj,
    he m (G ∘ c.chart.symm) s C hs hC (hG.comp c.smoothInverse) hmap hj⟩
end zai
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
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open JP JP.Perturbation zae
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
variable {n:A.centers→ ℕ}
  {P:(i:A.centers)→ Fin 3→ Fin (n i)→ JP.Expression}
  {ε τ:ℝ} {s:ℝ≥0} {r:A.centers→ ℝ} {ρ R:ℝ}
  {reference:A.centers→ SM.Base→ Tensor}
public def zdX
    (d: ∀ i,zcs (P i) ε τ s (r i) ρ R (reference i))
    (i:A.centers) (j:Fin 3):M→ ℝ:=
  restore (i:M) (A.outer i) ((d i).phase j)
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
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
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
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
variable {n:A.centers→ ℕ}
public def zdP (P:(i:A.centers)→ Fin 3→ Fin (n i)→ Expression)
    (ε:ℝ) (G X:M→ Space): ∀ x:M,CT x:=
  A.zba (fun i=>zeY (P i) ε (A.zaj i G)
    (A.zaj i X ∘ pI.symm) 0)
public def zdq (P:(i:A.centers)→ Fin 3→ Fin (n i)→ Expression)
    (ε:ℝ) (G X:M→ Space): ∀ x:M,CT x:=
  A.zba (fun i=>zc5 (P i) ε (A.zaj i G)
    (A.zaj i X ∘ pI.symm) 0)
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
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open zae
open JP (pI)
open JP.Perturbation (zad)
local instance XsH:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance XsF: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
end FS
end SR
end
section
open Set
open scoped ContDiff BigOperators Topology
namespace SR
namespace JP
private lemma ZCf {f g:Base→ ℝ} {x:Base}
    (h:f=ᶠ[𝓝 x] g) (vs:List Base):
    WE.zcw vs f=ᶠ[𝓝 x]
      WE.zcw vs g:=by
  induction vs with
  | nil=>exact h
  | cons v vs ih=>
    filter_upwards [ih.fderiv (𝕜:=ℝ)] with y hy
    exact congrArg (fun L:Base→L[ℝ] ℝ=>L v) hy
lemma zMa {G H:Base→ Space} {x:Base}
    (h:G=ᶠ[𝓝 x] H):lowJet G x=lowJet H x:=by
  funext i
  cases i with
  | inl i=>rfl
  | inr i=>
    have ha:(fun y=>G y i.2)=ᶠ[𝓝 x] (fun y=>H y i.2):=
      h.mono (fun _ he=>congrFun he i.2)
    exact (ZCf ha ((lowWord i.1).map cvV)).self_of_nhds
end JP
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
lemma zPD {ι:Type*} [Fintype ι] (i:A.centers)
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
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP JP.Perturbation zae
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
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zk6 {n:A.centers→ ℕ} {m:ℕ}
    (P: ∀ j:A.centers,Fin 3→ Fin (n j)→ Expression)
    (Q:A.centers→ Fin 3→ Fin m→ Expression):Prop:=
  ∀ (F X:M→ Space),ContMDiff pM sM ∞ F→
    ContMDiff pM sM ∞ X→ ∀ i:A.centers,
      ∀ x∈ (A.zan i:Set Base),∀ ε:ℝ,
        zc5 (Q i) ε (A.zaj i F)
            (A.zaj i X ∘ pI.symm) 0 (pI x)=
          A.zbw i (A.zdq P ε F X) x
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
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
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
local instance XFD:NormedAddCommGroup TF:=inferInstance
local instance XFE:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XFB: ∀ p:M,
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
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace JP
namespace Perturbation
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
end Perturbation
end JP
end SR
namespace SR
namespace FS
open JP JP.Perturbation zae
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XxB: ∀ p:M,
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
local instance Xwx: ∀ p:M,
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
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open JP JP.Perturbation zae WE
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
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open JP JP.Perturbation zae WE
local instance Xya:NormedAddCommGroup TF:=inferInstance
local instance Xyb:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xx8: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xx9: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
end FS
end SR
end
end OAI

section
namespace OAI.SR.FS.SmoothingAtlas
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
open JP JP.Perturbation zae WE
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
public def R3Prop_IPS : Prop :=
  ∀ {M:Type} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M] [CompactSpace M] (A:SmoothingAtlas M) {n:A.centers→ ℕ} {nq:ℕ} (Pol: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression) (hPol: ∀ i k l,(Pol i k l).zam univ) (Q:A.centers→ Fin 3→ Fin nq→ Expression) (hQ: ∀ i k l,(Q i k l).zam univ) (hquad:A.zk6 Pol Q) (hlin:A.zow Pol Q) (F:M→ Space) (hF:ContMDiff pM sM ∞ F) (φ:A.centers × Fin 3→ M→ ℝ) (hφ: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (φ a)) (hImm: ∀ k l x,x∈ (zad
      (A.zcT (fun a:A.centers × Fin 3=>tsupport (A.weight a.1))
        (fun a=>isClosed_tsupport (A.weight a.1)) k l):Set SM.Base)→
      Function.Injective (fderiv ℝ (sC ∘ A.zab k F) x)) (hgood: ∀ k l x,x∈ (zad
      (A.zcT (fun a:A.centers × Fin 3=>tsupport (A.weight a.1))
        (fun a=>isClosed_tsupport (A.weight a.1)) k l):Set SM.Base)→
      zai.Good (RM.zak (sC ∘ A.zab k F) x)
        (zaz (zaB (A.zc8
          φ k l)) x)) (Ω:A.centers→ Set JP.Base) (hΩ: ∀ i,IsOpen (Ω i)) (KΩ:A.centers→ TopologicalSpace.Compacts JP.Base) (hΩK: ∀ i,Ω i ⊆ KΩ i) (hweight: ∀ i,(A.zan i:Set JP.Base) ⊆ Ω i) (houter: ∀ i:A.centers,(chart (i:M)) '' tsupport (A.outer i) ⊆ Ω i),
    ∃ ρ₀:ℝ,0 < ρ₀∧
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
          (A.zcK Pol ε (G+X)-A.zcK Pol ε G-δ^2 • H))
end OAI.SR.FS.SmoothingAtlas
end

end

section
namespace OMA.R_mo_78026_R3_H3_R1_H2_R1

def H1 : Prop :=
  OAI.SR.FS.SmoothingAtlas.R3Prop_IPS

def H2 : Prop :=
  OAI.SR.FS.SmoothingAtlas.R3Prop_IPS → OAI.SR.FS.zaI.R3Prop_PolyMean

theorem main : H1 → H2 → OMA.R_mo_78026_R3_H3_R1.H2 :=
  fun h1 h2 => h2 h1

end OMA.R_mo_78026_R3_H3_R1_H2_R1
end
