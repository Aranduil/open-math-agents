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
lemma WB.congr {U:Set E} {s C:ℝ} {m:ℕ} {f g:E→ F}
    (hf:WB U s m C f) (he:EqOn g f U):WB U s m C g:=by
  intro j hj x hx
  rw [iteratedFDerivWithin_congr he hx]
  exact hf j hj x hx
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
namespace zav
public def realPart {n:ℕ} (Z:CVec n):RVec n:=fun i=>(Z i).re
lemma ZNF {n:ℕ} (Z:CVec n):zh6 n Z=realPart Z:=rfl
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
public def center (a:Index):Base:=((a.1:ℝ),(a.2:ℝ))
public def cutoff (h:ℝ) (a:Index) (x:Base):ℝ:=
  zlm (h⁻¹ • x - center a)
lemma zoR (h:ℝ) (a:Index):ContDiff ℝ ∞ (cutoff h a):=by
  have hs:ContDiff ℝ ∞ (fun x:Base=>h⁻¹ • x):=contDiff_const_smul _
  exact zlm.contDiff.comp (hs.sub contDiff_const)
end zbj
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
public def zeA (p:M):Set Base:=
  za9.symm ⁻¹' (extChartAt pM p).target
public def zaG (F:M→ Space) (p:M):RField 4:=
  sC ∘ F ∘ (extChartAt pM p).symm ∘ za9.symm
lemma zhJ (p:M):IsOpen (zeA p):=by
  apply IsOpen.preimage za9.symm.continuous
  simpa [extChartAt_target,pM] using (chartAt Plane p).open_target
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
lemma Zae (g:SmoothMetric M) {φ:Base→ M} {x:Base}
    (hi:Function.Injective (mfderiv 𝓘(ℝ,Base) pM φ x)) {v:Base} (hv:v≠ 0):
    0 < zAk g φ x v v:=by
  apply g.pos
  intro hz
  apply hv
  apply hi
  exact hz.trans (map_zero _).symm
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
lemma zEP (A:Base→L[ℝ] Base) (v:Base):
    A v=v.1 • A dx + v.2 • A dy:=by
  calc A v=A (v.1 • dx + v.2 • dy):=congrArg A (zpI v)
       _=_:=by simp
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
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
open SR.SM SR.WE
open SR.zav (zh6)
public def za7 {n:ℕ} (F:RField n):Base→ Fin 3→ ℝ:=
  fun p=> ![zaq F dx dx p,zaq F dx dy p,zaq F dy dy p]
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
end RM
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
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zae
open SR.SM (Base dx dy)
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
lemma zGh (J:Base→L[ℝ] Base) (A:zbg):
    SR.zav.realPart (zpR J A)=pullback J (SR.zav.realPart A):=by
  ext i
  change (zmB A _ _).re=evaluate (SR.zav.realPart A) _ _
  simp [zmB,evaluate,SR.zav.realPart,Complex.mul_re]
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
lemma zuo {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (v:Fin 2) (p:Base):
    fderiv ℝ (lowJet G) p (cvV v)=zgM G v p:=by
  ext i
  have h:=congrArg (fun L:Base→L[ℝ] ℝ=>L (cvV v))
    (fderiv_apply ((zep hG).differentiable (by simp) p) i)
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,
    zL9] using h.symm
end JP
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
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
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace zai
open SM
lemma zuJ (φ:Base→ ℝ) (p:Base):
    za5 (zaz φ p)=fderiv ℝ φ p:=by
  apply ContinuousLinearMap.ext
  intro v
  have he:v=v.1 • dx + v.2 • dy:=by ext <;> simp [dx,dy]
  conv_rhs=>rw [he]
  simp only [map_add,map_smul,smul_eq_mul,zg6,zaz]
  ring
end zai
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zai
open SM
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
lemma zlP (c:Base):
    ContDiff ℝ ∞ (zcn c):=by
  unfold zcn
  fun_prop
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
lemma zIM (p:M) (r:ℝ):
    IsCompact (zbU p r):=by
  apply (isCompact_closedBall (ccV p p) |r|).of_isClosed_subset
    (isClosed_le (zlP _).continuous continuous_const)
  intro x hx
  rw [Metric.mem_closedBall,dist_eq_norm]
  exact zyP hx
variable [IsManifold pM ∞ M]
omit [IsManifold pM ∞ M] in
lemma zvU (p:M) (r:ℝ):
    IsOpen (zcf p r):=by
  exact (ccV p).continuousOn.isOpen_inter_preimage
    (ccV p).open_source
    (isOpen_lt (zlP _).continuous continuous_const)
variable [T2Space M]
omit [IsManifold pM ∞ M] [T2Space M] in
lemma zru (p:M) (r:ℝ)
    (hregion:zbU p r ⊆ (ccV p).target):
    IsCompact (zdW p r):=
  (zIM p r).image_of_continuousOn
    ((ccV p).continuousOn_symm.mono hregion)
end FS
end SR
end
section
open Set Metric Filter
open scoped ContDiff Topology
namespace SR
namespace zax
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
lemma zE3 {K U:Set E} (hK:IsCompact K)
    (hU:IsOpen U) (hKU:K ⊆ U):
    ∃ W:Set E,IsOpen W∧K ⊆ W∧W ⊆ U∧
      ∃ φ χ:E→ ℝ,ContDiff ℝ ∞ φ∧ContDiff ℝ ∞ χ∧
        HasCompactSupport φ∧HasCompactSupport χ∧
        (∀ x,φ x∈ Icc (0:ℝ) 1)∧(∀ x,χ x∈ Icc (0:ℝ) 1)∧
        tsupport χ ⊆ U∧tsupport φ ⊆ U∧
        (∀ x∈ W,φ x=1)∧(∀ x∈ tsupport φ,χ x=1):=by
  obtain ⟨V,hV,hKV,hVc,hVU⟩:=zjM hK hU hKU
  obtain ⟨W,hW,hKW,hWc,hWV⟩:=zjM hK hV hKV
  obtain ⟨φ,hφ,hφc,hφr,hφs,hφone⟩:=zky hWc hV hWV
  obtain ⟨χ,hχ,hχc,hχr,hχs,hχone⟩:=zky hVc hU hVU
  refine ⟨W,hW,hKW,?_,φ,χ,hφ,hχ,hφc,hχc,hφr,hχr,hχs,
    hφs.trans (subset_closure.trans hVU),?_,?_⟩
  · exact subset_closure.trans (hWV.trans (subset_closure.trans hVU))
  · exact fun x hx=>hφone x (subset_closure hx)
  · exact fun x hx=>hχone x (subset_closure (hφs hx))
omit [FiniteDimensional ℝ E] in
lemma ZgQ {χ f:E→ ℝ} {U:Set E}
    (hU:IsOpen U) (hχ:ContDiff ℝ ∞ χ)
    (hf:ContDiffOn ℝ ∞ f U) (hs:tsupport χ ⊆ U):
    ContDiff ℝ ∞ (fun x=>χ x * f x):=by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx:x∈ U
  · exact hχ.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hx))
  · have hn:x ∉ tsupport χ:=fun h=>hx (hs h)
    have hz:=notMem_tsupport_iff_eventuallyEq.mp hn
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [hz] with y hy
    exact (congrArg (fun t:ℝ=>t * f y) hy).trans (zero_mul _)
omit [FiniteDimensional ℝ E] in
lemma ZgR {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {χ:E→ ℝ} {f:E→ F} {U:Set E}
    (hU:IsOpen U) (hχ:ContDiff ℝ ∞ χ)
    (hf:ContDiffOn ℝ ∞ f U) (hs:tsupport χ ⊆ U):
    ContDiff ℝ ∞ (fun x=>χ x • f x):=by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx:x∈ U
  · exact hχ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
  · have hn:x ∉ tsupport χ:=fun h=>hx (hs h)
    have hz:=notMem_tsupport_iff_eventuallyEq.mp hn
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [hz] with y hy
    exact (congrArg (fun t:ℝ=>t • f y) hy).trans (zero_smul ℝ _)
lemma zfT {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K U:Set E} (hK:IsCompact K) (hU:IsOpen U) (hKU:K ⊆ U)
    {f:E→ F} (hf:ContDiffOn ℝ ∞ f U):
    ∃ W:Set E,IsOpen W∧K ⊆ W∧W ⊆ U∧
      ∃ g:E→ F,ContDiff ℝ ∞ g∧EqOn g f W:=by
  obtain ⟨W,hW,hKW,hWU,φ,χ,hφ,_,_,_,_,_,_,hφs,hφone,_⟩:=
    zE3 hK hU hKU
  exact ⟨W,hW,hKW,hWU,fun x=>φ x • f x,
    ZgR hU hφ hf hφs,fun x hx=>by simp only [hφone x hx,one_smul]⟩
end zax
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
namespace JP
open WE
lemma zsq (v:Fin 2):‖cvV v‖ ≤ 1:=by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).2
  intro i
  by_cases h:i=v
  · subst i
    simp [cvV]
  · simp [cvV,h]
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
open WE
public def zeE (H:Base→ Space) (p:Base):LowJet
  | .inl _=>0
  | .inr (i,a)=>jet H (lowWord i) a p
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
lemma zK3 (B:TF) (k:Fin 3):
    zdx B k=B (za9.symm (zbV k))
      (za9.symm (zbW k)):=rfl
lemma zlY (H:Tensor) (v w:Plane):
    zaU H v w=evaluate H (za9 v) (za9 w):=by
  simp [zaU,zAR,zAT,evaluate]
  ring
lemma zzB (H:Tensor):zdx (zaU H)=H:=by
  ext k
  change zaU H (za9.symm (zbV k))
    (za9.symm (zbW k))=H k
  rw [zlY]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  fin_cases k <;> simp [evaluate,zbV,zbW,SM.dx,SM.dy]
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
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology
universe u
namespace SR
namespace zfg
variable {P E:Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
omit [FiniteDimensional ℝ P] [CompleteSpace E] in
lemma zT3 {F:P × ℝ→ E} {S:Set P} (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ F (S ×ˢ univ)) {χ:P→ ℝ}
    (hχ:ContDiff ℝ ∞ χ) (hsupp:tsupport χ ⊆ S):
    ContDiff ℝ ∞ (fun z:P × ℝ=>χ z.1 • F z):=by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz:z.1∈ S
  · exact (hχ.comp contDiff_fst).contDiffAt.smul
      ((hF z ⟨hz,mem_univ z.2⟩).contDiffAt ((hS.prod isOpen_univ).mem_nhds ⟨hz,mem_univ z.2⟩))
  · have hn:z.1 ∉ tsupport χ:=fun h=>hz (hsupp h)
    have he:χ=ᶠ[𝓝 z.1] fun _=>0:=by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hn] with p hp
      exact image_eq_zero_of_notMem_tsupport hp
    have he':=he.comp_tendsto (continuous_fst.continuousAt:
      Tendsto Prod.fst (𝓝 z) (𝓝 z.1))
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [he'] with w hw
    exact (congrArg (fun a:ℝ=>a • F w) hw).trans (zero_smul ℝ (F w))
omit [CompleteSpace E] in
lemma zEa {F:P × ℝ→ E} {S:Set P} (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ F (S ×ˢ univ)) {p:P} (hp:p∈ S):
    ∃ G:P × ℝ→ E,ContDiff ℝ ∞ G∧
      ∀ᶠ q in 𝓝 p,∀ t:ℝ,G (q,t)=F (q,t):=by
  obtain ⟨ε,hε,hball⟩:=Metric.isOpen_iff.mp hS p hp
  let χ:ContDiffBump p:=⟨ε / 4,ε / 2,by positivity,by linarith⟩
  have hsupp:tsupport (χ:P→ ℝ) ⊆ S:=by
    rw [χ.tsupport_eq]
    exact (closedBall_subset_ball (by change ε / 2 < ε; linarith)).trans hball
  refine ⟨fun z=>χ z.1 • F z,zT3 hS hF χ.contDiff hsupp,?_⟩
  filter_upwards [χ.eventuallyEq_one] with q hq
  intro t
  rw [show χ q=1 from hq,one_smul]
lemma zy2 {F:P × ℝ→ E} {S:Set P} (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ F (S ×ˢ univ)) (a b:ℝ):
    ContDiffOn ℝ ∞ (fun p=> ∫ t in a..b,F (p,t)) S:=by
  apply hS.contDiffOn_iff.mpr
  intro p hp
  obtain ⟨G,hG,he⟩:=zEa hS hF hp
  apply (zoL hG a b).contDiffAt.congr_of_eventuallyEq
  filter_upwards [he] with q hq
  exact intervalIntegral.integral_congr (fun t _=>(hq t).symm)
end zfg
end SR
end
section
open MeasureTheory Set Filter
open scoped ContDiff Topology
universe u
namespace SR
namespace zbT
variable {P E:Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
lemma zJC {F:P × ℝ→ E} {S:Set P} (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ F (S ×ˢ univ)):
    ContDiffOn ℝ ∞ (fun z:P × ℝ=>primitive (fun t=>F (z.1,t)) z.2) (S ×ˢ univ):=by
  apply (hS.prod isOpen_univ).contDiffOn_iff.mpr
  intro z hz
  obtain ⟨G,hG,he⟩:=zfg.zEa hS hF hz.1
  apply (zDl hG).contDiffAt.congr_of_eventuallyEq
  have he':=(continuous_fst.continuousAt:
    Tendsto Prod.fst (𝓝 z) (𝓝 z.1)).eventually he
  filter_upwards [he'] with w hw
  have hf:(fun t=>F (w.1,t))=fun t=>G (w.1,t):=funext (fun t=>(hw t).symm)
  rw [hf]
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
omit [CompleteSpace E] in
lemma znA {f g:Period→ E} (hf:Continuous f) (hg:Continuous g):
    average (fun t=>f t - g t)=average f - average g:=
  integral_sub (zn3 hf) (zn3 hg)
@[simp] lemma average_const (v:E):average (fun _:Period=>v)=v:=by
  simp [average]
omit [CompleteSpace E] in
lemma zpH (c:ℝ) (f:Period→ E):
    average (fun t=>c • f t)=c • average f:=integral_smul c f
public def covariance (V:Period→ E) (v m:E):E:=
  average (fun t=>inner ℝ (V t - v) m • (V t - v))
public def fluctuation (r:Period→ ℝ):Period→ ℝ:=fun t=>r t - average r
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
namespace SR
namespace zCj
open zaR zbT
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
omit [CompleteSpace E] in
lemma zM4 {f:ℝ→ E} (hp:Function.Periodic f 1):
    Function.Periodic (deriv f) 1:=by
  intro x
  have he:(fun t=>f (t + 1))=f:=funext hp
  have hd:=congrArg (fun g:ℝ→ E=>deriv g x) he
  simpa only [deriv_comp_add_const] using hd
end zCj
end SR
end
section
open MeasureTheory
open scoped ContDiff
universe u
namespace SR
namespace zha
open zaR zbT zCj
variable {A E:Type u} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
public def zhZ (F:A × ℝ→ E) (z:A × ℝ):E:=
  fderiv ℝ F z (0,1)
lemma zJD {F:A × ℝ→ E} (hF:ContDiff ℝ ∞ F):
    ContDiff ℝ ∞ (zhZ F):=
  (hF.fderiv_right (m:= ∞) (by simp)).clm_apply contDiff_const
lemma zji {F:A × ℝ→ E} (hF:ContDiff ℝ ∞ F) (p:A) (t:ℝ):
    HasDerivAt (fun s=>F (p,s)) (zhZ F (p,t)) t:=by
  have hi:HasFDerivAt (fun s:ℝ=>(p,s)) (ContinuousLinearMap.inr ℝ A ℝ) t:=by
    simpa only [ContinuousLinearMap.inr_apply,Prod.mk_add_mk,add_zero,zero_add] using
      ((ContinuousLinearMap.inr ℝ A ℝ).hasFDerivAt (x:=t)).add_const (p,0)
  have hd:=((hF.differentiable (by simp) (p,t)).hasFDerivAt.comp t hi).hasDerivAt
  simpa only [Function.comp_def,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply,
    zhZ] using hd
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
lemma ZH2 {F:A × ℝ→ E} (hF:ContDiff ℝ ∞ F)
    (hp: ∀ p,Function.Periodic (fun t=>F (p,t)) 1) (p:A):
    Function.Periodic (fun t=>zhZ F (p,t)) 1:=by
  have he:(fun t=>zhZ F (p,t))=deriv (fun t=>F (p,t)):=
    funext (fun t=>(zji hF p t).deriv.symm)
  rw [he]
  exact zM4 (hp p)
omit [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedSpace ℝ E] in
lemma zsC (F:A→ C(Period,E)) (p:A):
    Function.Periodic (fun t:ℝ=>F p (t:Period)) 1:=by
  intro t
  change F p ((t + 1:ℝ):Period)=_
  rw [AddCircle.coe_add_period]
public def zrS (F:A→ C(Period,E))
    (hF:ContDiff ℝ ∞ (fun z:A × ℝ=>F z.1 (z.2:Period))):A→ C(Period,E):=
  zCL (zhZ (fun z:A × ℝ=>F z.1 (z.2:Period)))
    (zJD hF) (ZH2 hF (zsC F))
lemma zVF (F:A→ C(Period,E))
    (hF:ContDiff ℝ ∞ (fun z:A × ℝ=>F z.1 (z.2:Period))):
    ContDiff ℝ ∞ (fun z:A × ℝ=>zrS F hF z.1 (z.2:Period)):=
  zJD hF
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
open scoped ContDiff
namespace SR
namespace zha
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
public def ziT (F:A × ℝ→ E) (v:A) (z:A × ℝ):E:=
  fderiv ℝ F z (v,0)
lemma zT1 {F:A × ℝ→ E} (hF:ContDiff ℝ ∞ F) (v:A):
    ContDiff ℝ ∞ (ziT F v):=
  (hF.fderiv_right (m:= ∞) (by simp)).clm_apply contDiff_const
lemma ziL {F:A × ℝ→ E} (hF:ContDiff ℝ ∞ F) (p v:A) (t:ℝ):
    fderiv ℝ (fun q=>F (q,t)) p v=ziT F v (p,t):=by
  rw [(zfg.zM1 hF p t).fderiv]
  rfl
lemma ZH4 {F:A × ℝ→ E} (hF:ContDiff ℝ ∞ F)
    (hp: ∀ p,Function.Periodic (fun t=>F (p,t)) 1) (v p:A):
    Function.Periodic (fun t=>ziT F v (p,t)) 1:=by
  intro t
  have he:(fun q=>F (q,t + 1))=fun q=>F (q,t):=funext (fun q=>hp q t)
  have hd:=congrArg (fun f:A→ E=>fderiv ℝ f p v) he
  simpa only [ziL hF] using hd
public def zBC (F:A→ C(zaR.Period,E))
    (hF:ContDiff ℝ ∞ (fun z:A × ℝ=>F z.1 (z.2:zaR.Period))) (v:A):
    A→ C(zaR.Period,E):=
  zCL (ziT (fun z:A × ℝ=>F z.1 (z.2:zaR.Period)) v)
    (zT1 hF v) (ZH4 hF (zsC F) v)
lemma ZfS (F:A→ C(zaR.Period,E))
    (hF:ContDiff ℝ ∞ (fun z:A × ℝ=>F z.1 (z.2:zaR.Period))) (v:A):
    ContDiff ℝ ∞ (fun z:A × ℝ=>zBC F hF v z.1
      (z.2:zaR.Period)):=zT1 hF v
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
lemma zH3 {F:P × ℝ→ E} {S:Set P} (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ F (S ×ˢ Set.univ)):
    ContDiffOn ℝ ∞ (zhZ F) (S ×ˢ Set.univ):=
  (hF.fderiv_of_isOpen (hS.prod isOpen_univ) (by simp)).clm_apply contDiffOn_const
lemma ZfX {F:P × ℝ→ E} {S:Set P} (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ F (S ×ˢ Set.univ)) (v:P):
    ContDiffOn ℝ ∞ (ziT F v) (S ×ˢ Set.univ):=
  (hF.fderiv_of_isOpen (hS.prod isOpen_univ) (by simp)).clm_apply contDiffOn_const
lemma zji {F:P × ℝ→ E} {S:Set P} (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ F (S ×ˢ Set.univ)) {p:P} (hp:p∈ S) (t:ℝ):
    HasDerivAt (fun s=>F (p,s)) (zhZ F (p,t)) t:=by
  have hi:HasFDerivAt (fun s:ℝ=>(p,s)) (ContinuousLinearMap.inr ℝ P ℝ) t:=by
    simpa only [ContinuousLinearMap.inr_apply,Prod.mk_add_mk,add_zero,zero_add] using
      ((ContinuousLinearMap.inr ℝ P ℝ).hasFDerivAt (x:=t)).add_const (p,0)
  have hd:=((hF.contDiffAt ((hS.prod isOpen_univ).mem_nhds ⟨hp,Set.mem_univ t⟩)).differentiableAt
    (by simp)).hasFDerivAt.comp t hi
  simpa only [Function.comp_def,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply,
    zhZ] using hd.hasDerivAt
lemma ziL {F:P × ℝ→ E} {S:Set P} (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ F (S ×ˢ Set.univ)) {p:P} (hp:p∈ S) (v:P) (t:ℝ):
    fderiv ℝ (fun q=>F (q,t)) p v=ziT F v (p,t):=by
  have hi:HasFDerivAt (fun q:P=>(q,t)) (ContinuousLinearMap.inl ℝ P ℝ) p:=by
    simpa only [ContinuousLinearMap.inl_apply,Prod.mk_add_mk,add_zero,zero_add] using
      ((ContinuousLinearMap.inl ℝ P ℝ).hasFDerivAt (x:=p)).add_const (0,t)
  have hd:=((hF.contDiffAt ((hS.prod isOpen_univ).mem_nhds ⟨hp,Set.mem_univ t⟩)).differentiableAt
    (by simp)).hasFDerivAt.comp p hi
  change fderiv ℝ (F ∘ fun q=>(q,t)) p v=_
  rw [hd.fderiv]
  rfl
lemma ZH1 {F:P × ℝ→ E} {S:Set P} (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ F (S ×ˢ Set.univ))
    (hper: ∀ p∈ S,Function.Periodic (fun t=>F (p,t)) 1) {p:P} (hp:p∈ S):
    Function.Periodic (fun t=>zhZ F (p,t)) 1:=by
  have he:(fun t=>zhZ F (p,t))=deriv (fun t=>F (p,t)):=
    funext (fun t=>(zji hS hF hp t).deriv.symm)
  rw [he]
  exact zCj.zM4 (hper p hp)
lemma ZH3 (F:P→ C(Period,E)) {S:Set P} (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ (fun z:P × ℝ=>F z.1 (z.2:Period)) (S ×ˢ Set.univ))
    (v:P) {p:P} (hp:p∈ S):
    Function.Periodic (fun t=>ziT (fun z:P × ℝ=>F z.1 (z.2:Period)) v (p,t)) 1:=by
  intro t
  have he:(fun q=>F q ((t + 1:ℝ):Period))=fun q=>F q (t:Period):=
    funext (fun q=>zsC F q t)
  have hd:=congrArg (fun f:P→ E=>fderiv ℝ f p v) he
  simpa only [ziL hS hF hp] using hd
public def angleOn (F:P→ C(Period,E)) (S:Set P) (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ (fun z:P × ℝ=>F z.1 (z.2:Period)) (S ×ˢ Set.univ)):
    P→ C(Period,E):=
  zpJ (zhZ (fun z:P × ℝ=>F z.1 (z.2:Period))) S hS
    (zH3 hS hF) (fun _ hp=>ZH1 hS hF (fun p _=>zsC F p) hp)
lemma zCv (F:P→ C(Period,E)) (S:Set P) (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ (fun z:P × ℝ=>F z.1 (z.2:Period)) (S ×ˢ Set.univ))
    {p:P} (hp:p∈ S) (t:ℝ):
    HasDerivAt (fun s:ℝ=>F p (s:Period)) (angleOn F S hS hF p (t:Period)) t:=by
  rw [angleOn,ztu _ _ _ _ _ hp]
  exact zji hS hF hp t
lemma zRe (F:P→ C(Period,E)) (S:Set P) (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ (fun z:P × ℝ=>F z.1 (z.2:Period)) (S ×ˢ Set.univ)):
    ContDiffOn ℝ ∞ (fun z:P × ℝ=>angleOn F S hS hF z.1 (z.2:Period))
      (S ×ˢ Set.univ):=zyE _ _ _ _ _
public def slowOn (F:P→ C(Period,E)) (S:Set P) (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ (fun z:P × ℝ=>F z.1 (z.2:Period)) (S ×ˢ Set.univ))
    (v:P):P→ C(Period,E):=
  zpJ (ziT (fun z:P × ℝ=>F z.1 (z.2:Period)) v) S hS
    (ZfX hS hF v) (fun _ hp=>ZH3 F hS hF v hp)
lemma zBD (F:P→ C(Period,E)) (S:Set P) (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ (fun z:P × ℝ=>F z.1 (z.2:Period)) (S ×ˢ Set.univ))
    (v:P) {p:P} (hp:p∈ S) (t:ℝ):
    slowOn F S hS hF v p (t:Period)=
      ziT (fun z:P × ℝ=>F z.1 (z.2:Period)) v (p,t):=
  ztu _ _ _ _ _ hp t
lemma ZfU (F:P→ C(Period,E)) (S:Set P) (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ (fun z:P × ℝ=>F z.1 (z.2:Period)) (S ×ˢ Set.univ)) (v:P):
    ContDiffOn ℝ ∞ (fun z:P × ℝ=>slowOn F S hS hF v z.1 (z.2:Period))
      (S ×ˢ Set.univ):=zyE _ _ _ _ _
variable [FiniteDimensional ℝ P] [CompleteSpace E]
public def zm9 (F:P→ C(Period,E)) (S:Set P) (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ (fun z:P × ℝ=>F z.1 (z.2:Period)) (S ×ˢ Set.univ))
    (hm: ∀ p∈ S,average (F p)=0):P→ C(Period,E):=
  zpJ (fun z:P × ℝ=>zbT.primitive (fun t=>F z.1 (t:Period)) z.2)
    S hS (zbT.zJC hS hF)
    (fun p hp=>zbT.zFX
      ((F p).continuous.comp (AddCircle.continuous_mk' 1)) (zsC F p)
      ((zbT.zfJ (F p)).trans (hm p hp)))
lemma zFS (F:P→ C(Period,E)) (S:Set P) (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ (fun z:P × ℝ=>F z.1 (z.2:Period)) (S ×ˢ Set.univ))
    (hm: ∀ p∈ S,average (F p)=0):
    ContDiffOn ℝ ∞ (fun z:P × ℝ=>zm9 F S hS hF hm z.1 (z.2:Period))
      (S ×ˢ Set.univ):=zyE _ _ _ _ _
end zeT
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
namespace Expression
public def mul:Expression→ Expression→ Expression
  | .coeff c,f=>mapCoeff (fun d z=>c z * d z) f
  | .atom w a e,f=> .atom w a (mul e f)
  | .add e g,f=> .add (mul e f) (mul g f)
lemma zu7 {O:Set LowJet} (e:Expression) (f)
    (hf: ∀ c,ContDiffOn ℝ ∞ c (O ×ˢ Set.univ)→ ContDiffOn ℝ ∞ (f c) (O ×ˢ Set.univ))
    (he:e.zam O):(e.mapCoeff f).zam O:=by
  induction e with
  | coeff c=>exact hf c he
  | atom w a e ih=>exact ih he
  | add e g ihe ihg=>exact ⟨ihe he.1,ihg he.2⟩
lemma zlA {O:Set LowJet} {e f:Expression}
    (he:e.zam O) (hf:f.zam O):(e.mul f).zam O:=by
  induction e with
  | coeff c=>exact zu7 f _ (fun d hd=>he.mul hd) hf
  | atom w a e ih=>exact ih he
  | add e g ihe ihg=>exact ⟨ihe he.1,ihg he.2⟩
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
public def sumList {ι:Type*}:List ι→ (ι→ zbi)→ zbi
  | [],_=> .coeff (fun _=>0)
  | i::l,f=> .add (f i) (sumList l f)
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
end zbi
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
end SmoothingAtlas
end FS
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM zai Set Filter Bundle Manifold
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zqO (i:A.centers) (Q:Tensor→L[ℝ] ℝ) (w:ℝ)
    (u: ∀ x:M,CT x):M→ ℝ:=
  fun p=>A.weight i p * (Real.sqrt (Q (A.zbw i u (chart (i:M) p))) / w)
end SmoothingAtlas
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
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Topology Manifold BigOperators
namespace SR
open FS JP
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
lemma zLP (e:OpenPartialHomeomorph Base Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm) {y:Base} (hy:y∈ e.target):
    (fderiv ℝ e (e.symm y)).comp (fderiv ℝ e.symm y)=ContinuousLinearMap.id ℝ Base:=by
  have hh:e ∘ e.symm=ᶠ[𝓝 y] id:=by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    exact e.right_inv hz
  rw [← fderiv_comp y (he.differentiable (by simp) _) (hi.differentiable (by simp) _),
    hh.fderiv_eq,fderiv_id]
lemma zsd (e:OpenPartialHomeomorph Base Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm) {y:Base} (hy:y∈ e.target):
    Function.Injective (fderiv ℝ e.symm y):=by
  have hh:=zLP e he hi hy
  intro u v huv
  have h:=congrArg (fderiv ℝ e (e.symm y)) huv
  change ((fderiv ℝ e (e.symm y)).comp (fderiv ℝ e.symm y)) u=
    ((fderiv ℝ e (e.symm y)).comp (fderiv ℝ e.symm y)) v at h
  simpa only [hh,ContinuousLinearMap.id_apply] using h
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
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
local instance XpZ:NormedAddCommGroup TF:=inferInstance
local instance Xp0:NormedSpace ℝ TF:=inferInstance
local instance:CompleteSpace TF:=inferInstance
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
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
private def zvl
    (A: ∀ p:M,CT p→L[ℝ] CT p) (p x:M):
    TF→L[ℝ] TF:=
  ContinuousLinearMap.inCoordinates TF (CT (M:=M))
    TF (CT (M:=M)) p x p x (A x)
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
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
local instance XyP:NormedAddCommGroup TF:=inferInstance
local instance XyQ:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance XyN: ∀ p:M,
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
variable (A:SmoothingAtlas M) (P:A.centers→ zaT)
  (u: ∀ p:M,CT p)
public def zkT (a:A.centers × Fin 3):M→ ℝ:=
  A.zqE.zqO a.1 ((P a.1).Q a.2) 1 u
public def zuO (a:A.centers × Fin 3) (p:M):CT p:=
  (A.zkT P u a p)^2 •
    A.zaL A.zap a.1
      (fun _=>zaU (zdC ((P a.1).ξ a.2))) p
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
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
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
variable (A:SmoothingAtlas M) (P:A.centers→ JP.Base→ zaT)
  (u: ∀ p:M,CT p)
public def zKh (i:A.centers) (j:Fin 3) (y:JP.Base):ℝ:=
  (P i y).Q j (zdx (A.zaC u y i))
public def zDN (i:A.centers) (j:Fin 3):JP.Base→ TF:=
  fun y=>A.zKh P u i j y • zaU (zdC ((P i y).ξ j))
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology BigOperators
namespace SR
namespace FS
local instance ZLw:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
local instance:CompleteSpace TF:=inferInstance
local instance XzG:ContinuousAdd (Plane→L[ℝ] ℝ):=inferInstance
local instance XzH:ContinuousSMul ℝ (Plane→L[ℝ] ℝ):=inferInstance
local instance XzJ:AddCommGroup TF:=
  ZLw.toAddCommGroup
public def zfA:TF→L[ℝ] TF:=
  (1/2:ℝ) • (ContinuousLinearMap.id ℝ TF +
    (ContinuousLinearMap.flipₗᵢ ℝ Plane Plane ℝ).toContinuousLinearMap)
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
open Filter
open scoped Topology ContDiff Matrix
namespace SR
namespace RM
open SM
lemma zlh {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g:Base→ E} {p:Base} (h:f=ᶠ[𝓝 p] g) (v:Base):
    zaa v f=ᶠ[𝓝 p] zaa v g:=
  h.fderiv.mono (fun _ he=>congrArg (fun L:Base→L[ℝ] E=>L v) he)
end RM
end SR
end
section
open MeasureTheory
open scoped ContDiff BigOperators
namespace SR
namespace zb2
public abbrev Moments:=Fin 3→ ℝ
public def density (ε:ℝ) (ψ:Fin 3→ ℝ→ ℝ) (w:Moments) (t:ℝ):ℝ:=
  ε + ∑ i,w i * ψ i t
lemma zp4 {ε:ℝ} (hε:0 < ε) {ψ:Fin 3→ ℝ→ ℝ} {w:Moments}
    (hψ: ∀ i t,0≤ ψ i t) (hw: ∀ i,0≤ w i) (t:ℝ):0 < density ε ψ w t:=by
  apply add_pos_of_pos_of_nonneg hε
  exact Finset.sum_nonneg (fun i _=>mul_nonneg (hw i) (hψ i t))
end zb2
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
public def first (u v:Vec) (t:ℝ):Vec:=normalize (blend u v t)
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
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma zoa {v:E→ Vec} {x:E} (hv:ContDiffAt ℝ ∞ v x) (hn:v x≠ 0):
    ContDiffAt ℝ ∞ (fun z=>normalize (v z)) x:=by
  have hd:ContDiffAt ℝ ∞ (fun z=>v z ⬝ᵥ v z) x:=
    ContDiffAt.sum (fun i _=>(contDiffAt_pi.mp hv i).mul (contDiffAt_pi.mp hv i))
  have hp:=zhu hn
  exact ((hd.sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne').smul hv
lemma zXp {u v:E→ Vec} {t:E→ ℝ} {x:E}
    (hu:ContDiffAt ℝ ∞ u x) (hv:ContDiffAt ℝ ∞ v x) (ht:ContDiffAt ℝ ∞ t x)
    (hn:blend (u x) (v x) (t x)≠ 0):
    ContDiffAt ℝ ∞ (fun z=>first (u z) (v z) (t z)) x:=
  zoa (((contDiffAt_const.sub ht).smul hu).add (ht.smul hv)) hn
end VF
end SR
end
section
open scoped Matrix
namespace SR
namespace VF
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
end VF
end SR
end
section
open scoped Matrix
namespace SR
namespace VF
open NF RM
public def direction (e₁ e₂:Vec) (α:ℝ):Vec:=Real.cos α • e₁ + Real.sin α • e₂
public def zgi (e₁ e₂:Vec) (α:ℝ):Vec:= -Real.sin α • e₁ + Real.cos α • e₂
lemma zzs {X Y w m:Vec} (hX:m ⬝ᵥ X=0) (hY:m ⬝ᵥ Y=0):
    m ⬝ᵥ zaQ X Y w=m ⬝ᵥ w:=by
  simp [zaQ,dotProduct_sub,dotProduct_smul,hX,hY]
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
lemma zth {v:E→ Vec} {a:E→ ℝ} {U:Set E}
    (hv:ContDiffOn ℝ ∞ v U) (ha:ContDiffOn ℝ ∞ a U)
    (hn: ∀ x∈ U,v x≠ 0 ∨ a x≠ 0):
    ContDiffOn ℝ ∞ (fun x=>zcY (v x) (a x)) U:=by
  apply ((zjS hv hv).add (ha.pow 2)).sqrt
  intro x hx
  have hp:=zrd (hn x hx)
  exact (Real.sqrt_pos.mp hp).ne'
end VF
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace VF
open NF RM
public abbrev zlJ:=Fin 3→ Vec
end VF
end SR
end
section
open Set Filter
open scoped ContDiff Matrix Topology
namespace SR
namespace za2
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
end za2
end SR
end
section
open scoped Matrix
namespace SR
namespace za2
open NF RM VF
lemma zNM {J:zbI} (hJ:J∈ zcG):
    zbt J ⬝ᵥ zbt J=1:=zo8 hJ.2
lemma zF1 {J:zbI} (hJ:J∈ zcG):
    J 0 ⬝ᵥ zbt J=0∧J 1 ⬝ᵥ zbt J=0:=by
  have hh:=zgb (J 0) (J 1) (J 2) hJ.1
  exact ⟨zjR hh.1,zjR hh.2⟩
end za2
end SR
end
section
open scoped Matrix
namespace SR
namespace za2
open NF RM VF
public def zrt (X Y C W e₁ e₂:Vec) (R α β:ℝ):zbI:=
  ![zg2 X Y C (R • direction e₁ e₂ α),Y,C,W,
    (R*β) • zgi e₁ e₂ α]
end za2
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace za2
open NF VF RM
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def zld (Q X Y C:E→ Vec) (R:E→ ℝ)
    (e₁ e₂:E→ Vec) (α:E × ℝ→ ℝ) (d:E) (z:E × ℝ):zbI:=
  zrt (X z.1) (Y z.1) (C z.1)
    (fderiv ℝ (fun w:E × ℝ=>Q w.1 + R w.1 • direction (e₁ w.1) (e₂ w.1) (α w)) z (d,0))
    (e₁ z.1) (e₂ z.1) (R z.1) (α z) (fderiv ℝ α z (0,1))
end za2
end SR
end
section
open scoped ContDiff Matrix
namespace SR
namespace RM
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
end RM
end SR
end
section
open Set Filter
open scoped ContDiff Matrix Topology
namespace SR
namespace VF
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
end VF
end SR
end
section
open Filter Set
open scoped ContDiff Topology
namespace SR
namespace zcm
variable {B:Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {ρ:B × ℝ→ ℝ} {U:Set B}
public def clock (ρ:B × ℝ→ ℝ) (b:B) (t:ℝ):ℝ:= ∫ s in 0..t,ρ (b,s)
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
omit [NormedAddCommGroup B] [NormedSpace ℝ B] in
@[simp] lemma zrv (ρ:B × ℝ→ ℝ) (b:B):clock ρ b 0=0:=by simp [clock]
lemma zIU (hU:IsOpen U) (hρ:ContDiffOn ℝ ∞ ρ (U ×ˢ univ))
    (hper: ∀ b∈ U,Function.Periodic (fun t=>ρ (b,t)) 1)
    (hmass: ∀ b∈ U,(∫ t in 0..1,ρ (b,t))=1)
    {b:B} (hb:b∈ U):Function.Surjective (clock ρ b):=by
  exact (zIT hU hρ hb).surjective
    ((hper b hb).tendsto_atTop_intervalIntegral_of_pos (by rw [hmass b hb]; norm_num) zero_lt_one)
    ((hper b hb).tendsto_atBot_intervalIntegral_of_pos (by rw [hmass b hb]; norm_num) zero_lt_one)
end zcm
end SR
end
section
open Filter Set
open scoped ContDiff Topology
namespace SR
namespace zcm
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
end zcm
end SR
end
section
open MeasureTheory
open scoped ContDiff
namespace SR
namespace zeH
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
end zeH
end SR
end
section
open MeasureTheory
open scoped ContDiff
namespace SR
namespace zaR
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
public def ztv (V:C(Period,E)):C(Period,E):=
  V - ContinuousMap.const Period (zrl V)
end PeriodicMaps
variable {E P:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
public def zwl (V:C(Period,E)):E→L[ℝ] E:=
  zrl (zuF (InnerProductSpace.rankOne ℝ)
    (ztv V) (ztv V))
public def meanCLM (V:C(Period,E)) (q:ℝ):E→L[ℝ] E:=
  ContinuousLinearMap.id ℝ E - q⁻¹ • zwl V
public def zvs (V:C(Period,E)) (r:C(Period,ℝ)):E:=
  zrl (zuF (ContinuousLinearMap.lsmul ℝ ℝ) r V)
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
@[simp] theorem ZXg (V:C(Period,E)) (r:C(Period,ℝ)):
    zvs V r=average (fun t=>r t • V t):=rfl
end zaR
end SR
end
section
open scoped ContDiff
universe u
namespace SR
namespace zaR
variable {P E:Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
lemma zDj {V:P→ C(Period,E)}
    (hV:ContDiff ℝ ∞ (fun p:P × ℝ=>V p.1 (p.2:Period))):
    ContDiff ℝ ∞ (fun p=>average (V p)):=by
  have hi:=zfg.zoL hV 0 1
  simpa only [zbT.zfJ,average] using hi
end zaR
end SR
end
section
open scoped ContDiff
universe u
namespace SR
namespace zaR
variable {P E:Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
lemma zy1 {V:P→ C(Period,E)} {S:Set P} (hS:IsOpen S)
    (hV:ContDiffOn ℝ ∞ (fun z:P × ℝ=>V z.1 (z.2:Period)) (S ×ˢ Set.univ)):
    ContDiffOn ℝ ∞ (fun p=>average (V p)) S:=by
  have hi:=zfg.zy2 hS hV 0 1
  simpa only [zbT.zfJ,average] using hi
end zaR
end SR
end
section
open MeasureTheory
open scoped ContDiff
namespace SR
namespace zaR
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
end zaR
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
lemma smooth (F:Family O E):
    ContDiffOn ℝ ∞ (fun z:A × ℝ=>F.val z.1 (z.2:Period))
      ((O:Set A) ×ˢ Set.univ):=F.2.1
lemma outside (F:Family O E) {p:A} (hp:p ∉ O):F.val p=0:=F.2.2 p hp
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
end Family
end zbm
end SR
end
section
open scoped ContDiff
namespace SR
namespace zbm
namespace Family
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
end Family
end zbm
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace zbm
open zaR
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {O:TopologicalSpace.Opens A}
public def zbp (F:A→ E) (U:ℕ→ Family O E) (ℓ:A→L[ℝ] ℝ)
    (L:ℕ) (z:ℝ) (p:A):E:=
  F p + ∑ i∈ Finset.range L,z ^ (i + 1) • (U i).zbc ℓ z p
end zbm
end SR
end
section
namespace SR
namespace zbm
namespace Family
open zaR zeT
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {O:TopologicalSpace.Opens A} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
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
end Family
end zbm
end SR
namespace SR
namespace zbm
namespace Family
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
namespace Geometry
variable {v:A} (g:Geometry (E:=E) O v)
public def longitudinal:Family O E:=Family.constant g.X₀ g.smoothX₀ + g.V
end Geometry
end zbm
end SR
end
section
open scoped ContDiff
namespace SR
namespace zbm
open zaR zeT
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {O:TopologicalSpace.Opens A}
namespace Geometry
variable {v:A} (g:Geometry (E:=E) O v)
public def initial:Family O E:=
  (g.V - g.V.zte).primitive (fun p _=>g.V.zRT p)
end Geometry
end zbm
end SR
end
section
open scoped ContDiff
namespace SR
namespace zbz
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
end Family
end zbz
end SR
end
section
open scoped ContDiff Topology
namespace SR
namespace zbm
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
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma Zxy (F:A→ E) (U:ℕ→ Family O E)
    {K:Set A} (hz: ∀ i p,p ∉ K→ (U i).val p=0)
    (ℓ:A→L[ℝ] ℝ) (L:ℕ) (z:ℝ) {p:A} (hp:p ∉ K):
    zbp F U ℓ L z p=F p:=by
  simp only [zbp,Family.zbc,hz _ p hp,ContinuousMap.zero_apply,
    smul_zero,Finset.sum_const_zero,add_zero]
end zbm
end SR
end
section
open scoped ContDiff
namespace SR
namespace zax
public def density (a t:ℝ):ℝ:=(1 + (a * Real.cos t) ^ 2) / (1 + a ^ 2 / 2)
lemma znz (a t:ℝ):0 < 1 + (a * Real.cos t) ^ 2:=by positivity
lemma ztT (a:ℝ):0 < 1 + a ^ 2 / 2:=by positivity
lemma zp4 (a t:ℝ):0 < density a t:=
  div_pos (znz a t) (ztT a)
@[simp] lemma Zul (t:ℝ):density 0 t=1:=by simp [density]
end zax
end SR
end
section
open Filter
open scoped Topology ContDiff
namespace SR
namespace zax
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
end zax
end SR
end
section
open Filter
open scoped Topology ContDiff
namespace SR
namespace zax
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
end zax
end SR
end
section
open scoped ContDiff
namespace SR
namespace zax
public def zfE (a t:ℝ):ℝ:=2 * Real.arctan (a * Real.cos t)
public def angle (a θ:ℝ):ℝ:=zfE a (zb3 a θ)
lemma zIh:ContDiff ℝ ∞ (fun z:ℝ × ℝ=>zfE z.1 z.2):=
  contDiff_const.mul ((contDiff_fst.mul contDiff_snd.cos).arctan)
end zax
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zax
open RM zf4
public abbrev JetBase:=Base × zeL
public def zaZ (F:RField 4) (x:Base):JetBase:=(x,zbY F x)
lemma zjU {F:RField 4} (hF:ContDiff ℝ ∞ F):
    ContDiff ℝ ∞ (zaZ F):=contDiff_id.prodMk (zrG hF)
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
lemma zp3:ContDiff ℝ ∞ decode:=by
  apply ContDiff.prodMk
  · exact (ContinuousLinearMap.proj (.inl 0):JP.LowJet→L[ℝ] ℝ).contDiff.prodMk
      (ContinuousLinearMap.proj (.inl 1):JP.LowJet→L[ℝ] ℝ).contDiff
  · apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro a
    exact (ContinuousLinearMap.proj (.inr (![1,2,3,4,6] i,a)):
      JP.LowJet→L[ℝ] ℝ).contDiff
lemma ZuB (f:Base→ ℝ) (hf:ContDiff ℝ ∞ f) (w:List (Fin 2)):
    zcw (w.map JP.cvV) (f ∘ zac)=
      (zcw (w.map (fun i=>zac (JP.cvV i))) f) ∘ zac:=by
  induction w with
  | nil=>rfl
  | cons i w ih=>
    simp only [List.map_cons,zcw]
    rw [ih]
    funext p
    have hs:ContDiff ℝ ∞
        (zcw (w.map (fun i=>zac (JP.cvV i))) f):=
      contDiffOn_univ.mp (znH isOpen_univ hf.contDiffOn _)
    rw [fderiv_comp p (hs.differentiable (by simp) _) zac.differentiableAt,
      zac.fderiv,ContinuousLinearMap.comp_apply]
    rfl
lemma ZuC {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (w:List Base) (a:Fin 4):
    zcw w (fun p=>F p a)=fun p=>zcw w F p a:=by
  induction w with
  | nil=>rfl
  | cons v w ih=>
    simp only [zcw]
    rw [ih]
    funext p
    have hs:ContDiff ℝ ∞ (zcw w F):=
      contDiffOn_univ.mp (znH isOpen_univ hF.contDiffOn w)
    rw [fderiv_apply (hs.differentiable (by simp) p) a]
    rfl
lemma zkB {F:RField 4} (hF:ContDiff ℝ ∞ F) (p:JP.Base):
    decode (JP.lowJet (F ∘ zac) p)=zax.zaZ F (zac p):=by
  apply Prod.ext
  · rfl
  · funext i a
    change JP.jet (F ∘ zac) (JP.lowWord (![1,2,3,4,6] i)) a p=
      zbY F (zac p) i a
    have he (w:List (Fin 2)):JP.jet (F ∘ zac) w a p=
        zcw (w.map (fun j=>zac (JP.cvV j))) F (zac p) a:=by
      change zcw (w.map JP.cvV)
        ((fun q=>F q a) ∘ zac) p=_
      rw [ZuB _ (contDiff_pi.mp hF a) w,Function.comp_apply,ZuC hF]
    rw [he]
    fin_cases i <;> simp [JP.lowWord,zbY,zcw,zaa,
      JP.cvV,dx,dy] <;> rfl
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
open Set
open scoped ContDiff
namespace SR
namespace SV
open RM JP zaE zbh
public def zg1 (Ω:TopologicalSpace.Opens zax.JetBase):
    TopologicalSpace.Opens LowJet:=
  ⟨decode ⁻¹' Ω,Ω.isOpen.preimage zp3.continuous⟩
public def Loop.Zbd {Ω:TopologicalSpace.Opens zax.JetBase}
    {a:zax.JetBase→ ℝ} {V:zax.JetBase × ℝ→ RVec 4}
    (ha:ContDiffOn ℝ ∞ a Ω) (hV:ContDiffOn ℝ ∞ V (Ω ×ˢ univ))
    (hper: ∀ j∈ Ω,Function.Periodic (fun t=>V (j,t)) 1)
    (hD: ∀ j∈ Ω,NF.gramDet (j.2 1) (j.2 4)≠ 0)
    (hn: ∀ j∈ Ω,zaQ (j.2 1) (j.2 4) (j.2 0)≠ 0 ∨ a j≠ 0)
    (hy: ∀ j∈ Ω,∀ t,j.2 1 ⬝ᵥ V (j,t)=0)
    (hc: ∀ j∈ Ω,∀ t,j.2 4 ⬝ᵥ V (j,t)=0)
    (hlen: ∀ j∈ Ω,∀ t,V (j,t) ⬝ᵥ V (j,t)=
      zaQ (j.2 1) (j.2 4) (j.2 0) ⬝ᵥ
        zaQ (j.2 1) (j.2 4) (j.2 0) + a j ^ 2)
    (hm: ∀ j∈ Ω,(∫ t in 0..1,V (j,t))=zaQ (j.2 1) (j.2 4) (j.2 0)):
    Loop (zg1 Ω) where
  amplitude:=a ∘ decode
  smoothAmplitude:=ha.comp zp3.contDiffOn (fun _ hJ=>hJ)
  velocity z:=V (decode z.1,z.2)
  smoothVelocity:=hV.comp
    ((zp3.contDiffOn.comp contDiffOn_fst (fun z _=>mem_univ z.1)).prodMk
      contDiffOn_snd) (fun _ hz=>⟨hz.1,hz.2⟩)
  periodic J hJ:=hper (decode J) hJ
  gram_ne J hJ:=hD (decode J) hJ
  nonzero J hJ:=hn (decode J) hJ
  perpY J hJ:=hy (decode J) hJ
  perpC J hJ:=hc (decode J) hJ
  length J hJ:=hlen (decode J) hJ
  mean J hJ:=hm (decode J) hJ
end SV
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace SV
open RM JP zaE zbh
open VF NF zf4
public def zdj (j:zax.JetBase):Vec:=
  zaQ (j.2 1) (j.2 4) (j.2 0)
end SV
end SR
end
section
open Set Filter
open scoped ContDiff Topology Matrix
namespace SR
namespace SV
open SM RM VF NF zai
public abbrev zbo:=zax.JetBase
public def zqn (j:zbo):ℝ:=gramDet (j.2 0) (j.2 1)
public def zn4 (j:zbo):Base:=
  (((j.2 1 ⬝ᵥ j.2 1)*(j.2 0 ⬝ᵥ j.2 4)-(j.2 0 ⬝ᵥ j.2 1)*(j.2 1 ⬝ᵥ j.2 4))/zqn j,
   ((j.2 0 ⬝ᵥ j.2 0)*(j.2 1 ⬝ᵥ j.2 4)-(j.2 0 ⬝ᵥ j.2 1)*(j.2 0 ⬝ᵥ j.2 4))/zqn j)
public def zz5 (n:Base→ Vec) (j:zbo):Vec:=
  zaQ (j.2 0) (j.2 1) (n j.1)
end SV
end SR
end
section
open Set Filter
open scoped ContDiff Topology Matrix
namespace SR
namespace SV
open SM RM VF NF zai
public def zpd (U:Set Base) (n:Base→ Vec):Set zbo:=
  {j | j.1∈ U∧zqn j≠ 0∧
    (zn4 j).1 < 0∧zz5 n j≠ 0}
end SV
end SR
end
section
open Set Filter
open scoped ContDiff Topology Matrix
namespace SR
namespace SV
open SM RM VF NF zai
public def zkZ (U:Set Base) (n:Base→ Vec) (a:Base→ ℝ):Set zbo:=
  {j | j∈ zpd U n∧(zdj j≠ 0 ∨ a j.1≠ 0)}
end SV
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace SV
open SM RM VF NF za2
public def zfr (F:Base→ Vec) (a:Base→ ℝ)
    (e₁ e₂:zbo→ Vec) (α:zbo × ℝ→ ℝ):Base × ℝ→ zbI:=
  zld
    (fun x=>zaa dx F x - zdj (zax.zaZ F x))
    (zaa dx F) (zaa dy F) (zaa dy (zaa dy F))
    (fun x=>zcY (zdj (zax.zaZ F x)) (a x))
    (e₁ ∘ zax.zaZ F) (e₂ ∘ zax.zaZ F)
    (fun z=>α (zax.zaZ F z.1,z.2)) dy
end SV
end SR
end
section
open scoped ContDiff
namespace SR
namespace zcR
public abbrev Space:=EuclideanSpace ℝ (Fin 4)
end zcR
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace zcR
public def zdr (x:Space):Space:=‖x‖⁻¹ • x
end zcR
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zxa (i:A.centers) {p:M}
    (hp:A.weight i p≠ 0):
    A.outer i=ᶠ[𝓝 p] (fun _=>1):=by
  have hn: ∀ᶠ q in 𝓝 p,A.weight i q≠ 0:=
    (isOpen_ne.preimage (A.weight_smooth i).continuous).mem_nhds hp
  filter_upwards [hn] with q hq
  exact A.outer_one i q (subset_tsupport (A.weight i) hq)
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
open scoped ContDiff Matrix
namespace SR
namespace za2
open SM RM NF VF
public def zaO (F:RField 4) (z:ℝ) (p:Base):zbI:=
  ![zaa dx F p,zaa dy F p,zaa dy (zaa dy F) p,
    zaa dx (zaa dy F) p,z • zaa dx (zaa dx F) p]
end za2
end SR
end
section
open Set
open scoped ContDiff BigOperators
namespace SR
namespace zbz
open zaR WE
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def zaM (F:A→ E) (v:A):A→ E:=fun p=>fderiv ℝ F p v
lemma ztV {F:A→ E} (hF:ContDiff ℝ ∞ F) (v:A):
    ContDiff ℝ ∞ (zaM F v):=
  (hF.fderiv_right (m:= ∞) (by simp)).clm_apply contDiff_const
end zbz
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace SV
open RM JP zaE zaR
open zbm
lemma ZyY {G:JP.Base→ JP.Space}
    (hG:ContDiff ℝ ∞ G) (i:Fin 2) (p:JP.Base):
    slot (![1,2] i) (lowJet G p)=fderiv ℝ G p (cvV i):=by
  funext a
  have he:=congrArg (fun L:JP.Base→L[ℝ] ℝ=>L (cvV i))
    (fderiv_apply (hG.differentiable (by simp) p) a)
  calc
    _=fderiv ℝ (fun q=>G q a) p (cvV i):=by fin_cases i <;> rfl
    _=_:=he
lemma zrY {G:JP.Base→ JP.Space}
    (hG:ContDiff ℝ ∞ G) (i:Fin 2) (p:JP.Base):
    fderiv ℝ (fun q=>zaE.toEuclidean (G q)) p (cvV i)=
      zaE.toEuclidean (slot (![1,2] i) (lowJet G p)):=by
  have hd:=(zaE.toEuclidean.hasFDerivAt.comp p
    (hG.differentiable (by simp) p).hasFDerivAt).fderiv
  calc
    _=zaE.toEuclidean (fderiv ℝ G p (cvV i)):=
      congrArg (fun L:JP.Base→L[ℝ] Euclidean=>L (cvV i)) hd
    _=_:=congrArg zaE.toEuclidean (ZyY hG i p).symm
namespace Loop
variable {O:TopologicalSpace.Opens LowJet} (l:Loop O)
variable {S:TopologicalSpace.Opens JP.Base}
    {G:JP.Base→ JP.Space} (hG:ContDiff ℝ ∞ G)
    (hGO:MapsTo (lowJet G) S O)
lemma zr4 {p:JP.Base} (hp:p∈ S):
    (l.geometry G hG hGO).V.val p=l.ziK (lowJet G p):=by
  apply ContinuousMap.ext
  intro t
  change (Family.ofLocal (fun q=>l.ziK (lowJet G q)) _).val p t=_
  exact Family.zj2 _ _ hp t
end Loop
end SV
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
open zha
namespace Expression
public def sumList {ι:Type*}:List ι→ (ι→ Expression)→ Expression
  | [],_=> .coeff (fun _=>0)
  | i::l,f=> .add (f i) (sumList l f)
lemma zxP {ι:Type*} {O:Set LowJet} (l:List ι) (f:ι→ Expression)
    (hf: ∀ i∈ l,(f i).zam O):(sumList l f).zam O:=by
  induction l with
  | nil=>exact contDiffOn_const
  | cons i l ih=>exact ⟨hf i (List.mem_cons_self ..),
      ih (fun j hj=>hf j (List.mem_cons_of_mem _ hj))⟩
public def zo5 (v:Fin 2):zlI→ Expression
  | .inl i=> .coeff (fun _=>cvV v i)
  | .inr (w,a)=> .atom (v::lowWord w) a (.coeff (fun _=>1))
lemma ZRv (O:Set LowJet) (v:Fin 2) (i:zlI):
    (zo5 v i).zam O:=by
  cases i with
  | inl i=>exact contDiffOn_const
  | inr i=>exact contDiffOn_const
public def slow (v:Fin 2):Expression→ Expression
  | .coeff c=>sumList Finset.univ.toList (fun i:zlI=>
      (zo5 v i).mul (.coeff (ziT c (zn9 i))))
  | .atom w a e=> .add (.atom (v::w) a e) (.atom w a (slow v e))
  | .add e f=> .add (slow v e) (slow v f)
lemma zlB {O:Set LowJet} (hO:IsOpen O) (v:Fin 2)
    {e:Expression} (he:e.zam O):(e.slow v).zam O:=by
  induction e with
  | coeff c=>
    apply zxP
    intro i _
    exact zlA (ZRv O v i)
      (zeT.ZfX hO he (zn9 i))
  | atom w a e ih=>exact ⟨he,ih he⟩
  | add e f ihe ihf=>exact ⟨ihe he.1,ihf he.2⟩
end Expression
end JP
end SR
end
section
open MeasureTheory
open scoped ContDiff
namespace SR
namespace JP
open zha
namespace Expression
public def angle (e:Expression):Expression:=e.mapCoeff zhZ
public def mean (e:Expression):Expression:=
  e.mapCoeff (fun c z=> ∫ t in 0..1,c (z.1,t))
public def primitive (e:Expression):Expression:=
  e.mapCoeff (fun c z=>zbT.primitive (fun t=>c (z.1,t)) z.2)
end Expression
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
namespace Expression
public def zsg (T:LowJet→ (ℝ→ ℝ)→ ℝ→ ℝ) (e:Expression):Expression:=
  e.mapCoeff (fun c z=>T z.1 (fun t=>c (z.1,t)) z.2)
end Expression
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
namespace Expression
open zaR
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
public def covariance (V:LowJet→ C(Period,E)) (q:LowJet→ ℝ) (L:E→L[ℝ] ℝ)
    (e:Expression):Expression:=
  e.zsg (fun Q f t=>L (zls (V Q) (q Q) f t))
end Expression
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
namespace Expression
public def neg (e:Expression):Expression:=e.mapCoeff (fun c z=> -c z)
public def sub (e f:Expression):Expression:= .add e f.neg
public def fluct (e:Expression):Expression:=e.sub e.mean
end Expression
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
open zeH zaR
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
public def zGP (Y C:LowJet→ E) (L:E→L[ℝ] ℝ) (b:ℝ × ℝ):LowJet × ℝ→ ℝ:=
  fun z=>L (zeq (Y z.1) (C z.1) b)
public def zmX (Y C X₀:LowJet→ E) (V:LowJet→ C(Period,E))
    (b:ℝ × ℝ):LowJet × ℝ→ ℝ:=
  fun z=>inner ℝ (X₀ z.1 + V z.1 (z.2:Period)) (zeq (Y z.1) (C z.1) b)
namespace Expression
public def zom (Y C:LowJet→ E) (L:E→L[ℝ] ℝ) (H K:Expression):Expression:=
  Expression.add ((Expression.coeff (zGP Y C L (1,0))).mul H)
    ((Expression.coeff (zGP Y C L (0,1))).mul K)
public def zox (Y C X₀:LowJet→ E) (V:LowJet→ C(Period,E))
    (h K e:Expression):Expression:=
  e.sub (Expression.add ((Expression.coeff (zmX Y C X₀ V (1,0))).mul h)
    ((Expression.coeff (zmX Y C X₀ V (0,1))).mul K.angle)).fluct
public def zt8 (Y C X₀:LowJet→ E) (V:LowJet→ C(Period,E))
    (q:LowJet→ ℝ) (L:E→L[ℝ] ℝ) (v:Fin 2) (h j e:Expression):Expression:=
  let H:=h.primitive
  let K:=(H.slow v).sub j
  Expression.add (zom Y C L H K) ((zox Y C X₀ V h K e).covariance V q L).primitive
end Expression
end JP
end SR
end
section
open scoped ContDiff Topology BigOperators
namespace SR
namespace JP
open zbm zha
public abbrev R4:=EuclideanSpace ℝ (Fin 4)
public abbrev zaD:=Fin 4→ Expression
namespace zaD
public def Represents {S:TopologicalSpace.Opens Base} (G:Base→ Space)
    (R:zaD) (U:Family S R4):Prop:=
  ∀ i p,p∈ S→ ∀ t:ℝ,(R i).eval G (p,t)=U.val p (t:zaR.Period) i
public def add (R T:zaD):zaD:=fun i=> .add (R i) (T i)
public def slow (R:zaD) (v:Fin 2):zaD:=fun i=>(R i).slow v
public def angle (R:zaD):zaD:=fun i=>(R i).angle
public def dot (R T:zaD):Expression:=
  Expression.sumList Finset.univ.toList (fun i:Fin 4=>(R i).mul (T i))
end zaD
end JP
end SR
end
section
open scoped BigOperators
namespace SR
namespace JP
namespace Expression
open zbm zaR
public def scale (a:ℝ) (e:Expression):Expression:=
  e.mapCoeff (fun c z=>a * c z)
public def ziy {ι:Type*} (s:Finset ι) (f:ι→ Expression):Expression:=
  sumList s.toList f
lemma zsW {ι:Type*} {O:Set LowJet} (a:Finset ι) (e:ι→ Expression)
    (he: ∀ i∈ a,(e i).zam O):(ziy a e).zam O:=by
  apply zxP
  intro i hi
  exact he i (Finset.mem_toList.mp hi)
end Expression
end JP
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace zbq
public def zgd (dx:Fin 2) (U:ℕ→ zaD) (i:ℕ):zaD:=
  ((U (i - 1)).slow dx).add (U i).angle
public def zeG (dy:Fin 2) (U:ℕ→ zaD) (i:ℕ):zaD:=
  (U (i - 1)).slow dy
public def zjI (dx:Fin 2) (U:ℕ→ zaD) (r:ℕ):Expression:=
  Expression.ziy (Finset.Ico 1 r) (fun i=>
    (zgd dx U i).dot (zgd dx U (r - i)))
public def zkl (dx dy:Fin 2) (U:ℕ→ zaD) (r:ℕ):Expression:=
  Expression.ziy (Finset.Ico 1 r) (fun i=>
    (zgd dx U i).dot (zeG dy U (r - i)))
public def zhW (dy:Fin 2) (U:ℕ→ zaD) (r:ℕ):Expression:=
  Expression.ziy (Finset.Ico 1 r) (fun i=>
    (zeG dy U i).dot (zeG dy U (r - i)))
end zbq
end JP
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace zbq
public def zw2 (X Y:zaD) (dx dy:Fin 2) (U:ℕ→ zaD)
    (r:ℕ):Expression:=
  .add (.add (X.dot (zeG dy U r)) (Y.dot ((U (r - 1)).slow dx)))
    (zkl dx dy U r)
public def zwU (X:zaD) (dx:Fin 2) (U:ℕ→ zaD)
    (r:ℕ):Expression:=
  .add (X.dot ((U (r - 1)).slow dx)) ((zjI dx U r).scale (1 / 2))
public def zBU (dy:Fin 2) (U:ℕ→ zaD) (r:ℕ):Expression:=
  zhW dy U (r + 1)
end zbq
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
namespace zbq
open Expression
public def longitudinal (X₀:LowJet→ R4) (V:LowJet→ C(zaR.Period,R4)):
    zaD:=fun a=> .coeff (fun z=>(X₀ z.1 + V z.1 (z.2:zaR.Period)) a)
public def transverse (Y:LowJet→ R4):zaD:=fun a=> .coeff (fun z=>Y z.1 a)
public def initial (V:LowJet→ C(zaR.Period,R4)):zaD:=fun a=>
  (Expression.coeff (fun z=>V z.1 (z.2:zaR.Period) a)).fluct.primitive
public def step (Y C X₀:LowJet→ R4) (V:LowJet→ C(zaR.Period,R4))
    (q:LowJet→ ℝ) (dx dy:Fin 2) (U:ℕ→ zaD) (r:ℕ):zaD:=
  fun a=>zt8 Y C X₀ V q (EuclideanSpace.proj a) dy
    ((zw2 (longitudinal X₀ V) (transverse Y) dx dy U r).fluct.scale (-1))
    ((zBU dy U r).fluct.scale (-1 / 2))
    ((zwU (longitudinal X₀ V) dx U r).fluct.scale (-1))
public def coefficients (Y C X₀:LowJet→ R4) (V:LowJet→ C(zaR.Period,R4))
    (q:LowJet→ ℝ) (dx dy:Fin 2):ℕ→ ℕ→ zaD
  | 0=>fun _=>initial V
  | n + 1=>Function.update (coefficients Y C X₀ V q dx dy n) (n + 1)
      (step Y C X₀ V q dx dy (coefficients Y C X₀ V q dx dy n) (n + 1))
end zbq
end JP
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace SV
open RM JP zaE zbm
open zaR WE
namespace Loop
variable {O:TopologicalSpace.Opens LowJet} (l:Loop O)
public def yData (J:LowJet):Euclidean:=zaE.toEuclidean (slot 2 J)
public def cData (J:LowJet):Euclidean:=zaE.toEuclidean (slot 6 J)
public def xData (J:LowJet):Euclidean:=zaE.toEuclidean (tangent J)
public def zf5 (n:ℕ):ℕ→ zaD:=
  zbq.coefficients yData cData xData l.ziK l.q 0 1 n
end Loop
end SV
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace zbq
open zbm
public def zzC (L r:ℕ) (X Y:ℕ→ zaD):Expression:=
  Expression.ziy (Finset.range (L + 1)) (fun i=>
    Expression.ziy (Finset.range (L + 1)) (fun j=>
      if i + j=r then (X i).dot (Y j) else .coeff (fun _=>0)))
public def zge (X:zaD) (dx:Fin 2) (U:ℕ→ zaD) (L i:ℕ):
    zaD:=
  if i=0 then X else if i=L then (U (i - 1)).slow dx else zgd dx U i
public def zgz (Y:zaD) (dy:Fin 2) (U:ℕ→ zaD) (i:ℕ):
    zaD:=if i=0 then Y else zeG dy U i
end zbq
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
namespace zbq
open zbm WE
public def zxV (X Y:zaD) (R:ℕ→ zaD)
    (dx dy:Fin 2) (L:ℕ) (b:Bool):ℕ→ zaD:=
  if b then zge X dx R L else zgz Y dy R
end zbq
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
open zbm WE zaR
namespace zbq
public def zfn (dx dy:Base) (b:Bool):Base:=if b then dx else dy
end zbq
end JP
end SR
end
section
open Set
open scoped ContDiff BigOperators
namespace SR
namespace SV
open RM JP zaE zbm zaR
namespace Loop
variable {O:TopologicalSpace.Opens LowJet} (l:Loop O)
public def zMf (n:ℕ) (b:Bool):ℕ→ zaD:=
  zbq.zxV (zbq.longitudinal xData l.ziK)
    (zbq.transverse yData) (l.zf5 n) 0 1 (n+1) b
public def zkJ (n:ℕ) (b c:Bool):Fin n→ Expression:=fun r=>
  (zbq.zzC (n+1) (r.val+1)
    (l.zMf n (b || c)) (l.zMf n (b && c))).mean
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
open RM JP zaE zbm zaR
open WE NF
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
public def zeC (f:JP.Base→ Euclidean) (p:JP.Base):
    VF.zlJ:=
  ![sC (fderiv ℝ f p (cvV 0)),
    sC (fderiv ℝ f p (cvV 1)),
    sC (fderiv ℝ (fun q=>fderiv ℝ f q (cvV 1))
      p (cvV 1))]
end Loop
end SV
end SR
end
section
open Set
open scoped ContDiff Matrix Topology
namespace SR
namespace SV
namespace Loop
open JP zaE zbm zaR WE
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
public def zdO (f:JP.Base→ Euclidean) (z:ℝ)
    (p:JP.Base):Fin 5→ Euclidean:=
  ![zbz.zaM f (cvV 0) p,
    zbz.zaM f (cvV 1) p,
    zbz.zaM (zbz.zaM f (cvV 1))
      (cvV 1) p,
    zbz.zaM (zbz.zaM f (cvV 0))
      (cvV 1) p,
    z • zbz.zaM (zbz.zaM f (cvV 0))
      (cvV 0) p]
end Loop
end SV
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace za2
open RM NF zbh zaE
open SV.Loop
public abbrev zrf:=Fin 5→ Euclidean
public def zc0:zrf→L[ℝ] zbI:=
  ContinuousLinearMap.pi fun i=>
    sC.toContinuousLinearMap.comp (ContinuousLinearMap.proj i)
@[simp] lemma Xb6 (J:zrf) (i:Fin 5):
    zc0 J i=sC (J i):=rfl
private lemma zVP {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (v:JP.Base):
    zbz.zaM (fun q=>zaE.toEuclidean (F (zac q))) v=
      fun q=>zaE.toEuclidean (SM.zaa (zac v) F (zac q)):=by
  funext q
  change fderiv ℝ ((zaE.toEuclidean ∘ F) ∘ zac) q v=_
  rw [fderiv_comp q ((zaE.toEuclidean.contDiff.comp hF).differentiable (by simp) _)
    zac.differentiableAt,ContinuousLinearMap.comp_apply,zac.fderiv]
  rw [fderiv_comp (zac q) zaE.toEuclidean.differentiableAt
    (hF.differentiable (by simp) _),ContinuousLinearMap.comp_apply,zaE.toEuclidean.fderiv]
  rfl
lemma zRJ {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (z:ℝ) (p:JP.Base):
    zc0 (zdO (fun q=>zaE.toEuclidean (F (zac q))) z p)=
      zaO F z (zac p):=by
  have hfirst (v:JP.Base):=zVP hF v
  have hsecond (v w:JP.Base):
      zbz.zaM
        (zbz.zaM (fun q=>zaE.toEuclidean (F (zac q))) v) w=
      fun q=>zaE.toEuclidean (SM.zaa (zac w)
        (SM.zaa (zac v) F) (zac q)):=by
    rw [hfirst]
    exact zVP (zbK hF _) w
  funext j
  fin_cases j
  · change sC (zbz.zaM _ (JP.cvV 0) p)=_
    rw [hfirst]
    simp only [zIi,zaE.toEuclidean,ContinuousLinearEquiv.apply_symm_apply]
    rfl
  · change sC (zbz.zaM _ (JP.cvV 1) p)=_
    rw [hfirst]
    simp only [zCF,zaE.toEuclidean,ContinuousLinearEquiv.apply_symm_apply]
    rfl
  · change sC (zbz.zaM
      (zbz.zaM _ (JP.cvV 1))
      (JP.cvV 1) p)=_
    rw [hsecond]
    simp only [zCF,zaE.toEuclidean,ContinuousLinearEquiv.apply_symm_apply]
    rfl
  · change sC (zbz.zaM
      (zbz.zaM _ (JP.cvV 0))
      (JP.cvV 1) p)=_
    rw [hsecond]
    simp only [zIi,zCF,zaE.toEuclidean,
      ContinuousLinearEquiv.apply_symm_apply]
    exact zqK hF (zac p) SM.dy SM.dx
  · change sC (z • zbz.zaM
      (zbz.zaM _ (JP.cvV 0))
      (JP.cvV 0) p)=_
    rw [hsecond,map_smul]
    simp only [zIi,zaE.toEuclidean,ContinuousLinearEquiv.apply_symm_apply]
    rfl
end za2
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace JP
open WE
lemma zSJ {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T:Base→ Base} (hT:ContDiff ℝ ∞ T)
    {S:Set Base} (hS:IsOpen S) (hSc:IsCompact (closure S)) (m:ℕ):
    ∃ D:ℝ,1≤ D∧ ∀ (f:Base→ E) (C:ℝ),
      0≤ C→ ContDiff ℝ ∞ f→ SR.WE.WB univ 1 m C f→
      WB S 1 m (D*C) (f ∘ T):=by
  obtain ⟨B,hB,hTb⟩:=zeX hS isOpen_univ hSc
    subset_closure (subset_univ _) hT.contDiffOn m
  let D:ℝ:=(m.factorial:ℝ)*B^m
  have hD:1≤ D:=one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.factorial_pos m) (one_le_pow₀ hB)
  refine ⟨D,hD,?_⟩
  intro f C hC hf hb
  have hcoord: ∀ k,1≤ k→ k≤ m→ ∀ x∈ S,
      ‖iteratedFDerivWithin ℝ k T S x‖ ≤ B:=by
    intro k _ hk x hx
    simpa only [one_pow,one_mul] using hTb 1 zero_le_one le_rfl k hk x hx
  have hh:=hb.zgY hS.uniqueDiffOn uniqueDiffOn_univ zero_lt_one le_rfl
    hB hC hT.contDiffOn hf.contDiffOn (fun _ _=>mem_univ _) hcoord
  convert hh using 1
  dsimp only [D]
  ring
end JP
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace SV
namespace Loop
open JP zaE WE zbz
private lemma zKu {f g:JP.Base→ Euclidean}
    (hf:ContDiff ℝ ∞ f) (hg:ContDiff ℝ ∞ g) (v:JP.Base):
    zaM (f-g) v=zaM f v-zaM g v:=by
  funext p
  change (fderiv ℝ (fun q=>f q-g q) p) v=(fderiv ℝ f p) v-(fderiv ℝ g p) v
  rw [fderiv_fun_sub (hf.differentiable (by simp) p) (hg.differentiable (by simp) p)]
  rfl
lemma Zde {f g:JP.Base→ Euclidean}
    (hf:ContDiff ℝ ∞ f) (hg:ContDiff ℝ ∞ g) (z:ℝ) (p:JP.Base):
    zdO (f-g) z p=zdO f z p-zdO g z p:=by
  have hsecond (v w:JP.Base):
      zaM (zaM (f-g) v) w=
        zaM (zaM f v) w-zaM (zaM g v) w:=by
    rw [zKu hf hg,zKu (ztV hf v) (ztV hg v)]
  unfold zdO
  simp only [hsecond]
  simp only [zKu hf hg]
  ext i
  fin_cases i <;> simp [smul_sub]
end Loop
end SV
end SR
namespace SR
namespace FS
open JP SV.Loop
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma zQp (i:A.centers) (F G:M→ Space):
    A.zay i (G-F)=A.zay i G-A.zay i F:=by
  funext x
  unfold zay localize
  by_cases hx:x∈ (chart (i:M)).target <;> simp [hx,smul_sub]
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma zLS (i:A.centers) (F G:M→ Space):
    A.zaj i (G-F)=fun p=>A.zaj i G p-A.zaj i F p:=by
  unfold zaj
  rw [A.zQp]
  funext p
  exact map_sub sC _ _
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zfM (i:A.centers)
    {T:JP.Base→ JP.Base} (hT:ContDiff ℝ ∞ T) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F):
    ContDiff ℝ ∞ (A.zao i T F):=
  (A.za3 i hF).comp (hT.comp zac.symm.contDiff)
lemma zNi (i:A.centers)
    {T:JP.Base→ JP.Base} (hT:ContDiff ℝ ∞ T) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (z:ℝ) (p:JP.Base):
    zc0 (SV.Loop.zdO (A.zay i F ∘ T) z p)=
      zaO (A.zao i T F) z (zac p):=by
  have he:(fun q=>zaE.toEuclidean (A.zao i T F (zac q)))=
      A.zay i F ∘ T:=by
    funext q
    change sC.symm
      (A.zaj i F (T (zac.symm (zac q))))=A.zay i F (T q)
    rw [zac.symm_apply_apply]
    exact sC.symm_apply_apply _
  simpa only [he] using zRJ (A.zfM i hT hF) z p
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
lemma zG0 (q:M)
    (e:OpenPartialHomeomorph JP.Base JP.Base) (p:M):
    zas q e p=zac (e (FS.chart q p)):=rfl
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
open Set Manifold Filter TopologicalSpace
open scoped ContDiff Manifold Topology BigOperators
namespace SR
open SM RM zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff
namespace SR
namespace FS
open JP RM SM NF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zef (F n:M→ Space):M→ Space:=
  zcR.zdr ∘ A.ze7 F n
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
local instance XsI:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace SR
namespace FS
open JP zbh RM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zm7 (i:A.centers) (e:OpenPartialHomeomorph JP.Base JP.Base)
    (n:SM.Base→ NF.Vec):M→ Space:=
  fun p=>sC.symm (n (zac (e (chart (i:M) p))))
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP zbh
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma zAM (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (ν:SM.Base→ NF.Vec) (p:M):
    sC (A.zm7 i e ν p)=ν (zac (e (chart (i:M) p))):=
  sC.apply_symm_apply _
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
lemma zux {v m:Vec} (h:0 < v ⬝ᵥ m):v≠ 0:=by
  intro hz
  rw [hz,zero_dotProduct] at h
  exact (lt_irrefl _ h)
lemma zsv {v m:Vec} (h:0 < v ⬝ᵥ m):0 < normalize v ⬝ᵥ m:=by
  have hv:=zux h
  have hnorm:0 < Real.sqrt (v ⬝ᵥ v):=Real.sqrt_pos.mpr (zhu hv)
  simpa only [normalize,smul_dotProduct,smul_eq_mul] using mul_pos (inv_pos.mpr hnorm) h
end VF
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
open scoped ContDiff BigOperators Topology
namespace SR
namespace JP
public def zcA (f:Base→ ℝ) (v:Fin 2):Base→ ℝ:=
  fun x=>fderiv ℝ f x (cvV v)
lemma zjs {f:Base→ ℝ} (hf:ContDiff ℝ ∞ f) (v:Fin 2):
    ContDiff ℝ ∞ (zcA f v):=
  (hf.fderiv_right (m:= ∞) (by simp)).clm_apply contDiff_const
public def znW:Fin 2→ Fin 7:= ![1,2]
public def zBy:Fin 2→ Fin 2→ Fin 7:= ![![3,4],![5,6]]
public def zzc (T:Base→ Base) (x:Base) (J:LowJet)
    (v:Fin 2) (a:Fin 4):ℝ:=
  ∑ i:Fin 2,zcA (fun y=>T y i) v x * J (.inr (znW i,a))
public def ztI (T:Base→ Base) (x:Base) (J:LowJet)
    (v w:Fin 2) (a:Fin 4):ℝ:=
  ∑ i:Fin 2,
    (zcA (fun y=>T y i) w x *
      (∑ j:Fin 2,zcA (fun y=>T y j) v x * J (.inr (zBy j i,a))) +
    zcA (zcA (fun y=>T y i) w) v x * J (.inr (znW i,a)))
public def zAd (T:Base→ Base) (p:Base × LowJet):LowJet
  | .inl i=>p.1 i
  | .inr (w,a)=> ![p.2 (.inr (0,a)),
      zzc T p.1 p.2 0 a,
      zzc T p.1 p.2 1 a,
      ztI T p.1 p.2 0 0 a,
      ztI T p.1 p.2 0 1 a,
      ztI T p.1 p.2 1 0 a,
      ztI T p.1 p.2 1 1 a] w
lemma zUj {T:Base→ Base} (hT:ContDiff ℝ ∞ T)
    (v:Fin 2) (a:Fin 4):
    ContDiff ℝ ∞ (fun p:Base × LowJet=>zzc T p.1 p.2 v a):=by
  apply ContDiff.sum
  intro i _
  exact ((zjs (contDiff_pi.mp hT i) v).comp contDiff_fst).mul
    ((ContinuousLinearMap.proj (.inr (znW i,a)):LowJet→L[ℝ] ℝ).contDiff.comp contDiff_snd)
lemma zDn {T:Base→ Base} (hT:ContDiff ℝ ∞ T)
    (v w:Fin 2) (a:Fin 4):
    ContDiff ℝ ∞ (fun p:Base × LowJet=>ztI T p.1 p.2 v w a):=by
  apply ContDiff.sum
  intro i _
  apply ContDiff.add
  · apply ContDiff.mul
    · exact (zjs (contDiff_pi.mp hT i) w).comp contDiff_fst
    · apply ContDiff.sum
      intro j _
      exact ((zjs (contDiff_pi.mp hT j) v).comp contDiff_fst).mul
        ((ContinuousLinearMap.proj (.inr (zBy j i,a)):LowJet→L[ℝ] ℝ).contDiff.comp
          contDiff_snd)
  · exact ((zjs
      (zjs (contDiff_pi.mp hT i) w) v).comp contDiff_fst).mul
      ((ContinuousLinearMap.proj (.inr (znW i,a)):LowJet→L[ℝ] ℝ).contDiff.comp contDiff_snd)
lemma ZEi {T:Base→ Base} (hT:ContDiff ℝ ∞ T):
    ContDiff ℝ ∞ (zAd T):=by
  apply contDiff_pi.mpr
  intro i
  cases i with
  | inl i=>
    exact (ContinuousLinearMap.proj i:Base→L[ℝ] ℝ).contDiff.comp
      (contDiff_fst:ContDiff ℝ ∞ (Prod.fst:Base × LowJet→ Base))
  | inr i=>
    rcases i with ⟨w,a⟩
    fin_cases w
    · exact (ContinuousLinearMap.proj (.inr (0,a)):LowJet→L[ℝ] ℝ).contDiff.comp
        (contDiff_snd:ContDiff ℝ ∞ (Prod.snd:Base × LowJet→ LowJet))
    · exact zUj hT 0 a
    · exact zUj hT 1 a
    · exact zDn hT 0 0 a
    · exact zDn hT 0 1 a
    · exact zDn hT 1 0 a
    · exact zDn hT 1 1 a
end JP
end SR
end
section
open Set
open scoped ContDiff BigOperators Topology
namespace SR
namespace JP
public def zjX:LowJet→L[ℝ] Base:=
  ContinuousLinearMap.pi (fun i=>ContinuousLinearMap.proj (.inl i))
@[simp] lemma zwY (G:Base→ Space) (x:Base):
    zjX (lowJet G x)=x:=rfl
public def zLO (T S:Base→ Base) (i k:Fin 2):LowJet × ℝ→ ℝ:=
  fun z=>(fderiv ℝ S (T (zjX z.1)) (cvV i)) k
lemma ZBV {T S:Base→ Base}
    (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S) (i k:Fin 2):
    ContDiff ℝ ∞ (zLO T S i k):=by
  have hs:ContDiff ℝ ∞ (fun x=>(fderiv ℝ S x (cvV i)) k):=
    contDiff_pi.mp ((hS.fderiv_right (m:= ∞) (by simp)).clm_apply contDiff_const) k
  exact hs.comp (hT.comp (zjX.contDiff.comp contDiff_fst))
public def zqm (T S:Base→ Base):List (Fin 2)→ Fin 4→ Expression
  | [],a=> .coeff (fun z=>z.1 (.inr (0,a)))
  | i::w,a=>Expression.sumList Finset.univ.toList (fun k:Fin 2=>
      (Expression.coeff (zLO T S i k)).mul ((zqm T S w a).slow k))
lemma zZg {T S:Base→ Base}
    (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S) (w:List (Fin 2)) (a:Fin 4):
    (zqm T S w a).zam univ:=by
  induction w with
  | nil=>
    change ContDiffOn ℝ ∞ (fun z:LowJet × ℝ=>z.1 (.inr (0,a))) (univ ×ˢ univ)
    exact ((ContinuousLinearMap.proj (.inr (0,a)):LowJet→L[ℝ] ℝ).contDiff.comp
      (contDiff_fst:ContDiff ℝ ∞ (Prod.fst:LowJet × ℝ→ LowJet))).contDiffOn
  | cons i w ih=>
    apply Expression.zxP
    intro k _
    exact Expression.zlA (ZBV hT hS i k).contDiffOn
      (Expression.zlB isOpen_univ k ih)
namespace Expression
public def zjQ (T S:Base→ Base) (K:LowJet→ LowJet):Expression→ Expression
  | .coeff c=> .coeff (fun z=>c (K z.1,z.2))
  | .atom w a e=>(zqm T S w a).mul (zjQ T S K e)
  | .add e f=> .add (zjQ T S K e) (zjQ T S K f)
lemma zJV {T S:Base→ Base} {K:LowJet→ LowJet}
    (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S) (hK:ContDiff ℝ ∞ K)
    {e:Expression} (he:e.zam univ):
    (e.zjQ T S K).zam univ:=by
  induction e with
  | coeff c=>
    have hc:ContDiff ℝ ∞ c:=contDiffOn_univ.mp (by simpa only [zam,univ_prod_univ] using he)
    exact (hc.comp ((hK.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn
  | atom w a e ih=>exact zlA (zZg hT hS w a) (ih he)
  | add e f ihe ihf=>exact ⟨ihe he.1,ihf he.2⟩
end Expression
end JP
end SR
end
section
open Set
open scoped ContDiff Topology
namespace SR
namespace JP
public def zUs (T S:Base→ Base) (J:LowJet):LowJet:=
  zAd S (T (zjX J),J)
lemma ZrD {T S:Base→ Base}
    (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S):
    ContDiff ℝ ∞ (zUs T S):=
  (ZEi hS).comp
    ((hT.comp zjX.contDiff).prodMk contDiff_id)
namespace Expression
public def zwR (e:Expression) (T S:Base→ Base):Expression:=
  e.zjQ T S (zUs T S)
lemma zZL {T S:Base→ Base}
    (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S)
    {e:Expression} (he:e.zam univ):
    (e.zwR T S).zam univ:=
  zJV hT hS (ZrD hT hS) he
end Expression
end JP
end SR
end
section
open Set
open scoped ContDiff BigOperators Matrix Topology
namespace SR
namespace JP
public abbrev zhY:=Fin 3→ Expression
public def zpv (T:Base→ Base) (x:Base):
    SM.Base→L[ℝ] SM.Base:=
  pI.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((fderiv ℝ T x).comp
      pI.symm.toContinuousLinearEquiv.toContinuousLinearMap)
public def zhD (T:Base→ Base) (x:Base):
    zae.Tensor→L[ℝ] zae.Tensor:=
  zae.pullback (zpv T x)
public def zs3 (T:Base→ Base) (k l:Fin 3) (x:Base):ℝ:=
  let u:=fderiv ℝ T x (pI.symm (zae.zbV k))
  let v:=fderiv ℝ T x (pI.symm (zae.zbW k))
  ![u 0 * v 0,u 0 * v 1 + u 1 * v 0,u 1 * v 1] l
lemma Zhu {T:Base→ Base} (hT:ContDiff ℝ ∞ T)
    (k l:Fin 3):ContDiff ℝ ∞ (zs3 T k l):=by
  have hd (v:Base) (a:Fin 2):ContDiff ℝ ∞ (fun x=>fderiv ℝ T x v a):=
    contDiff_pi.mp ((hT.fderiv_right (m:= ∞) (by simp)).clm_apply contDiff_const) a
  fin_cases l
  · exact (hd _ 0).mul (hd _ 0)
  · exact ((hd _ 0).mul (hd _ 1)).add ((hd _ 1).mul (hd _ 0))
  · exact (hd _ 1).mul (hd _ 1)
lemma zPF (T:Base→ Base) (x:Base)
    (A:zae.Tensor) (k:Fin 3):
    (∑ l:Fin 3,zs3 T k l x * A l)=
      zhD T x A k:=by
  rw [Fin.sum_univ_three]
  let u:=fderiv ℝ T x (pI.symm (zae.zbV k))
  let v:=fderiv ℝ T x (pI.symm (zae.zbW k))
  change u 0 * v 0 * A 0 + (u 0 * v 1 + u 1 * v 0) * A 1 + u 1 * v 1 * A 2=
    A 0 * u 0 * v 0 + A 1 * (u 0 * v 1 + u 1 * v 0) + A 2 * u 1 * v 1
  ring
public def zHe (T:Base→ Base) (k l:Fin 3):LowJet × ℝ→ ℝ:=
  fun z=>zs3 T k l (zjX z.1)
lemma ZUo {T:Base→ Base} (hT:ContDiff ℝ ∞ T)
    (k l:Fin 3):ContDiff ℝ ∞ (zHe T k l):=
  (Zhu hT k l).comp (zjX.contDiff.comp contDiff_fst)
namespace zhY
public def zjQ (E:zhY) (T S:Base→ Base):zhY:=
  fun k=>Expression.ziy Finset.univ (fun l:Fin 3=>
    (Expression.coeff (zHe T k l)).mul ((E l).zwR T S))
lemma zJV {T S:Base→ Base}
    (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S)
    {E:zhY} (hE: ∀ k,(E k).zam univ) (k:Fin 3):
    (zjQ E T S k).zam univ:=by
  apply Expression.zsW
  intro l _
  exact Expression.zlA (ZUo hT k l).contDiffOn
    (Expression.zZL hT hS (hE l))
end zhY
namespace Perturbation
public def zk4 {n:ℕ} (P:Fin 3→ Fin n→ Expression)
    (T S:Base→ Base):Fin 3→ Fin n→ Expression:=
  fun k r=>zhY.zjQ (fun l=>P l r) T S k
lemma zHk {n:ℕ}
    {P:Fin 3→ Fin n→ Expression} (hP: ∀ k r,(P k r).zam univ)
    {T S:Base→ Base} (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S)
    (k:Fin 3) (r:Fin n):
    (zk4 P T S k r).zam univ:=
  zhY.zJV hT hS (fun l=>hP l r) k
end Perturbation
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
open Set
open scoped ContDiff BigOperators Topology
namespace SR
namespace JP
open WE
public def zPG (k l:Fin 3):zae.Tensor→L[ℝ] zae.Tensor:=
  (ContinuousLinearMap.proj l).smulRight (Pi.single k 1)
lemma ZT8 (T:Base→ Base) (x:Base):
    zhD T x=
      ∑ k:Fin 3,∑ l:Fin 3,
        zs3 T k l x • zPG k l:=by
  ext A k
  simp only [sum_apply,smul_apply,
    Finset.sum_apply,Pi.smul_apply,zPG,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.proj_apply,smul_eq_mul,
    Pi.single_apply]
  simp only [mul_ite,mul_one,mul_zero]
  have hi (j:Fin 3):
      (∑ l:Fin 3,if k=j then zs3 T j l x * A l else 0)=
        if k=j then ∑ l:Fin 3,zs3 T j l x * A l else 0:=by
    split_ifs <;> simp_all
  simp_rw [hi]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  exact (zPF T x A k).symm
lemma zBL {T:Base→ Base} (hT:ContDiff ℝ ∞ T):
    ContDiff ℝ ∞ (zhD T):=by
  have he:zhD T=fun x=>
      ∑ k:Fin 3,∑ l:Fin 3,
        zs3 T k l x • zPG k l:=
    funext (ZT8 T)
  rw [he]
  apply ContDiff.sum
  intro k _
  apply ContDiff.sum
  intro l _
  exact (Zhu hT k l).smul contDiff_const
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
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open SM RM zbh
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
lemma ZtC (A B:SmoothingAtlas M)
    (i:A.centers) (j:B.centers)
    (e f:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    (hf:ContDiff ℝ ∞ f) (hfi:ContDiff ℝ ∞ f.symm)
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    (β:SM.Base→ ℝ)
    {x:SM.Base} (hx:x∈ (zbS (j:M) f (i:M) e).source)
    (hwB:B.weight j ((zas (j:M) f).symm x)≠ 0)
    (hwA:A.weight i ((zas (j:M) f).symm x)≠ 0)
    (hβ:β x=1):
    let T:=zbS (j:M) f (i:M) e
    sC (B.zxg j f β F (fun _=>dy) (fun _=>dy)
      ((zas (j:M) f).symm x))=
      zaf (A.zao i e.symm F)
        (fderiv ℝ T x dy) (fderiv ℝ T x dy) (T x):=by
  have hxj:x∈ (zas (j:M) f).target:=hx.1
  have hp:=(zas (j:M) f).map_target hxj
  have hread:=B.Zb3 j f β F (fun _=>dy) (fun _=>dy)
    hp.1 (B.outer_one j _ (subset_tsupport (B.weight j) hwB)) (by
      change β ((zas (j:M) f) ((zas (j:M) f).symm x))=1
      rwa [(zas (j:M) f).right_inv hxj])
  have hr:zac (f (chart (j:M) ((zas (j:M) f).symm x)))=x:=
    (zas (j:M) f).right_inv hxj
  simp only [hr] at hread
  rw [hread]
  exact B.zFB A j i f e hf hfi he hi hF hx hwB hwA dy dy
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
end FS
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace za2
open SM RM NF VF
lemma zGj {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {U:Set Base}
    (hD: ∀ x∈ U,gramDet (zaa dx F x) (zaa dy F x)≠ 0)
    (v w:Base):ContDiffOn ℝ ∞ (zaf F v w) U:=by
  intro x hx
  exact (zgI
    (zbK hF dx).contDiffAt
    (zbK hF dy).contDiffAt
    (zbK (zbK hF w) v).contDiffAt
    (hD x hx)).contDiffWithinAt
lemma zpk {F:RField 4} (hF:ContDiff ℝ ∞ F) (z:ℝ):
    ContDiff ℝ ∞ (zaO F z):=by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact zbK hF dx
  · exact zbK hF dy
  · exact zbK (zbK hF dy) dy
  · exact zbK (zbK hF dy) dx
  · exact (contDiff_const:ContDiff ℝ ∞ (fun _:Base=>z)).smul (zbK (zbK hF dx) dx)
end za2
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace SV
namespace Loop
open JP zaE WE zbz
lemma ZLy {f:JP.Base→ Euclidean}
    {S:Set JP.Base} (hS:IsOpen S)
    (hf:ContDiff ℝ ∞ f) {C z:ℝ} (hC:0≤ C) (hz:0≤ z) (hz1:z≤ 1)
    (hb:WB S 1 2 C f) {p:JP.Base} (hp:p∈ S):
    ‖zdO f z p‖ ≤ C:=by
  have hw (vs:List (Fin 2)) (hlen:vs.length≤ 2):
      ‖zcw (vs.map cvV) f p‖ ≤ C:=by
    have hv: ∀ v∈ vs.map cvV,‖v‖ ≤ 1:=by
      intro v hv
      obtain ⟨j,_,rfl⟩:=List.mem_map.mp hv
      exact zsq j
    have hb':WB S 1 (0+(vs.map cvV).length) C f:=
      hb.zaH (by simpa only [zero_add,List.length_map] using hlen)
    have hh:=hb'.zcw hS zero_lt_one hC hf.contDiffOn
      (vs.map cvV) hv 0
    simpa only [one_pow,div_one] using hh.norm_le hp
  have hx:‖zaM f (cvV 0) p‖ ≤ C:=by
    dsimp only [zaM]
    simpa only [List.map_cons,List.map_nil,zcw,zaM] using hw [0] (by decide)
  have hy:‖zaM f (cvV 1) p‖ ≤ C:=by
    dsimp only [zaM]
    simpa only [List.map_cons,List.map_nil,zcw,zaM] using hw [1] (by decide)
  have hdir (v:JP.Base):zaM f v=(fun q=>fderiv ℝ f q v):=rfl
  have hxx:‖zaM (zaM f (cvV 0)) (cvV 0) p‖ ≤ C:=by
    dsimp only [zaM]
    rw [hdir]
    simpa only [List.map_cons,List.map_nil,zcw,zaM] using hw [0,0] (by decide)
  have hxy:‖zaM (zaM f (cvV 0)) (cvV 1) p‖ ≤ C:=by
    dsimp only [zaM]
    rw [hdir]
    simpa only [List.map_cons,List.map_nil,zcw,zaM] using hw [1,0] (by decide)
  have hyy:‖zaM (zaM f (cvV 1)) (cvV 1) p‖ ≤ C:=by
    dsimp only [zaM]
    rw [hdir]
    simpa only [List.map_cons,List.map_nil,zcw,zaM] using hw [1,1] (by decide)
  apply (pi_norm_le_iff_of_nonneg hC).mpr
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hyy
  · exact hxy
  · change ‖z • zaM (zaM f (cvV 0)) (cvV 0) p‖ ≤ C
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hz]
    exact (mul_le_mul_of_nonneg_left hxx hz).trans (mul_le_of_le_one_left hC hz1)
end Loop
end SV
end SR
namespace SR
namespace FS
open JP SV.Loop
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zNp (i:A.centers)
    {T:JP.Base→ JP.Base} (hT:ContDiff ℝ ∞ T)
    {S:Set JP.Base} (hS:IsOpen S) (hSc:IsCompact (closure S)):
    ∃ D:ℝ,0≤ D∧ ∀ F G:M→ Space,
      ContMDiff pM sM ∞ F→ ContMDiff pM sM ∞ G→
      ∀ C z:ℝ,0≤ C→ 0≤ z→ z≤ 1→ A.WB 1 2 C (G-F)→
      ∀ p∈ S,
      ‖zdO (A.zay i G ∘ T) z p-
        zdO (A.zay i F ∘ T) z p‖ ≤ D*C:=by
  obtain ⟨D₀,hD₀,hd⟩:=A.zrb (V:=Space) i 2
  obtain ⟨D₁,hD₁,hcomp⟩:=zSJ (E:=Space) hT hS hSc 2
  refine ⟨D₁*D₀,mul_nonneg (by linarith) hD₀,?_⟩
  intro F G hF hG C z hC hz hz1 hdiff p hp
  have hb:=hd (G-F) 1 C zero_lt_one le_rfl hC (hG.sub hF) hdiff
  have hc:=hcomp (A.zay i (G-F)) (D₀*C)
    (mul_nonneg hD₀ hC) (A.zcx i (hG.sub hF)) hb
  have hid:A.zay i (G-F) ∘ T=
      (A.zay i G ∘ T)-(A.zay i F ∘ T):=by
    rw [A.zQp]
    rfl
  rw [hid] at hc
  rw [← Zde ((A.zcx i hG).comp hT)
    ((A.zcx i hF).comp hT)]
  have hh:=ZLy hS
    (((A.zcx i hG).comp hT).sub ((A.zcx i hF).comp hT))
    (mul_nonneg (by linarith:0≤ D₁) (mul_nonneg hD₀ hC)) hz hz1 hc hp
  change ‖zdO ((A.zay i G ∘ T)-(A.zay i F ∘ T)) z p‖ ≤
    D₁*(D₀*C) at hh
  exact hh.trans_eq (mul_assoc D₁ D₀ C).symm
end SmoothingAtlas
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
lemma zGE (A:SmoothingAtlas M) (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    {p:M} (hp:p∈ c.carrier)
    (hps:p∈ (zas (i:M) e).source) (hw:A.weight i p≠ 0):
    let T:=zbS (c.index:M) c.phase (i:M) e
    c.second F p=zaf (A.zao i e.symm F)
      (fderiv ℝ T (c.coordinate p) dy) (fderiv ℝ T (c.coordinate p) dy)
      (zac (e (chart (i:M) p))):=by
  have hpc:p∈ (zas (c.index:M) c.phase).source:=c.source hp
  have hback:(zas (c.index:M) c.phase).symm (c.coordinate p)=p:=
    (zas (c.index:M) c.phase).left_inv hpc
  have hx:c.coordinate p∈ (zbS (c.index:M) c.phase (i:M) e).source:=by
    refine ⟨(zas (c.index:M) c.phase).map_source hpc,?_⟩
    change (zas (c.index:M) c.phase).symm (c.coordinate p)∈
      (zas (i:M) e).source
    rwa [hback]
  have h:=A.ZtC B i c.index e c.phase he hi c.smooth c.inverse_smooth
    hF c.cutoff hx (by rw [hback]; exact c.active p hp) (by rwa [hback])
    (c.zDO.2.2.1 _ ⟨p,hp,rfl⟩)
  have ht:zbS (c.index:M) c.phase (i:M) e (c.coordinate p)=
      zac (e (chart (i:M) p)):=by
    change (zas (i:M) e)
      ((zas (c.index:M) c.phase).symm (c.coordinate p))=_
    rw [hback]
    rfl
  change sC (B.zxg c.index c.phase c.cutoff F
    (fun _=>dy) (fun _=>dy)
    ((zas (c.index:M) c.phase).symm (c.coordinate p)))=
    zaf (A.zao i e.symm F)
      (fderiv ℝ (zbS (c.index:M) c.phase (i:M) e) (c.coordinate p) dy)
      (fderiv ℝ (zbS (c.index:M) c.phase (i:M) e) (c.coordinate p) dy)
      (zbS (c.index:M) c.phase (i:M) e (c.coordinate p)) at h
  rw [hback,ht] at h
  exact h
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
lemma zKe (A:SmoothingAtlas M) (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    {p:M} (hc:p∈ c.carrier) (hd:p∈ d.carrier)
    (hp:p∈ (zas (i:M) e).source) (hw:A.weight i p≠ 0):
    let H:=A.zao i e.symm F
    let vc:=fderiv ℝ (zbS (c.index:M) c.phase (i:M) e) (c.coordinate p) dy
    let vd:=fderiv ℝ (zbS (d.index:M) d.phase (i:M) e) (d.coordinate p) dy
    let q:=zac (e (chart (i:M) p))
    c.crossing d F p=zbs H vc vd q
      (zcu (zaq H dx dx) (zaq H dx dy) (zaq H dy dy) q):=by
  have hpc:p∈ (zas (c.index:M) c.phase).source:=c.source hc
  have hpd:p∈ (zas (d.index:M) d.phase).source:=d.source hd
  have hback:(zas (c.index:M) c.phase).symm (c.coordinate p)=p:=
    (zas (c.index:M) c.phase).left_inv hpc
  have hx:c.coordinate p∈ (zbS (c.index:M) c.phase (i:M) e).source:=
    zs2 _ _ _ _ hpc hp
  let u:=fderiv ℝ (zbS (d.index:M) d.phase (c.index:M) c.phase)
    (d.coordinate p) dy
  have ht:=B.Zcw A c.index i c.phase e c.smooth c.inverse_smooth
    he hi hF hx (by rw [hback]; exact c.active p hc) (by rwa [hback]) dy u
  have hq:zbS (c.index:M) c.phase (i:M) e (c.coordinate p)=
      zac (e (chart (i:M) p)):=zPm _ _ _ _ hpc
  have hcoc:=zG1 (d.index:M) (c.index:M) (i:M)
    d.phase c.phase e d.inverse_smooth c.smooth c.inverse_smooth he hpd hpc hp
  have hvec:fderiv ℝ (zbS (c.index:M) c.phase (i:M) e) (c.coordinate p) u=
      fderiv ℝ (zbS (d.index:M) d.phase (i:M) e) (d.coordinate p) dy:=by
    exact (congrArg (fun L:SM.Base→L[ℝ] SM.Base=>L dy) hcoc).symm
  dsimp only at ht ⊢
  change c.crossing d F p=_ at ht
  rw [hq,hvec] at ht
  exact ht
end zcb
end FS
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
open scoped ContDiff Manifold Topology
namespace SR
namespace zai
open SM RM
public def zle (c:zaS) (r t:ℝ):zaS:=
  (c.1+r*Real.cos t,c.2+r*Real.sin t)
lemma Zns (c:zaS) (r:ℝ):ContDiff ℝ ∞ (zle c r):=by
  change ContDiff ℝ ∞ (fun t=>(c.1+r*Real.cos t,c.2+r*Real.sin t))
  fun_prop
lemma zSn (c:zaS) (r t:ℝ):
    zcn c (zle c r t)=r^2:=by
  dsimp [zcn,zle]
  nlinarith [Real.sin_sq_add_cos_sq t]
lemma Znr {c x:zaS} {r:ℝ} (hr:0 < r)
    (hx:zcn c x=r^2):
    ∃ t∈ Icc (-Real.pi) Real.pi,zle c r t=x:=by
  let z:ℂ:=⟨x.1-c.1,x.2-c.2⟩
  have hn:‖z‖ =r:=by
    have hs:‖z‖^2=r^2:=by
      rw [Complex.sq_norm]
      simpa [Complex.normSq_apply,z,zcn,pow_two] using hx
    nlinarith [norm_nonneg z]
  refine ⟨z.arg,⟨(Complex.neg_pi_lt_arg z).le,Complex.arg_le_pi z⟩,?_⟩
  have hcos:=Complex.norm_mul_cos_arg z
  have hsin:=Complex.norm_mul_sin_arg z
  rw [hn] at hcos hsin
  apply Prod.ext <;> dsimp [zle]
  · dsimp [z] at hcos
    linarith
  · dsimp [z] at hsin
    linarith
end zai
end SR
namespace SR
namespace FS
open zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M]
public def zlc (p:M) (r:ℝ) (t:ℝ):M:=
  (ccV p).symm (zle (ccV p p) r t)
omit [IsManifold pM ∞ M] in
lemma zvT (p:M) {r:ℝ}
    (hreg:zbU p r ⊆ (ccV p).target) (t:ℝ):
    zle (ccV p p) r t∈ (ccV p).target:=
  hreg (le_of_eq (zSn _ _ _))
lemma zCV (p:M) {r:ℝ}
    (hreg:zbU p r ⊆ (ccV p).target):
    ContMDiff 𝓘(ℝ) pM ∞ (zlc p r):=by
  intro t
  exact (((zJJ p) _ (zvT p hreg t)).contMDiffAt
    ((ccV p).open_target.mem_nhds (zvT p hreg t))).comp t
      ((Zns _ r).contMDiff.contMDiffAt)
omit [IsManifold pM ∞ M] in
lemma zSe (p:M) {r:ℝ} (hr:0 < r)
    (hreg:zbU p r ⊆ (ccV p).target):
    zcL p r=zlc p r '' Icc (-Real.pi) Real.pi:=by
  ext x
  constructor
  · rintro ⟨hxs,hx⟩
    obtain ⟨t,ht,he⟩:=Znr hr hx
    exact ⟨t,ht,by rw [zlc,he,(ccV p).left_inv hxs]⟩
  · rintro ⟨t,ht,rfl⟩
    have htgt:=zvT p hreg t
    refine ⟨(ccV p).map_target htgt,?_⟩
    change zcn _ ((ccV p) ((ccV p).symm _))=_
    rw [(ccV p).right_inv htgt,zSn]
lemma zIL (p:M) {r:ℝ} (hr:0 < r)
    (hreg:zbU p r ⊆ (ccV p).target):
    IsCompact (zcL p r):=by
  rw [zSe p hr hreg]
  exact isCompact_Icc.image (zCV p hreg).continuous
end FS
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
lemma ZnR (c:Base) {r:ℝ} (hr:0 < r):
    closure {x | zcn c x < r^2}={x | zcn c x≤ r^2}:=by
  rw [zSv c hr]
  change closure (Complex.equivRealProdCLM.symm.toHomeomorph ⁻¹' ball
    (Complex.equivRealProdCLM.symm c) r)=_
  rw [← Complex.equivRealProdCLM.symm.toHomeomorph.preimage_closure,closure_ball _ hr.ne']
  exact (zSw c hr).symm
end zai
end SR
namespace SR
namespace FS
open zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M]
omit [IsManifold pM ∞ M] [T2Space M] in
lemma zpP (q:M) {r:ℝ}
    (hreg:zbU q r ⊆ (ccV q).target) (p:M):
    p∈ zdW q r↔p∈ (ccV q).source∧
      zcn (ccV q q) (ccV q p)≤ r^2:=by
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨(ccV q).map_target (hreg hx),?_⟩
    rwa [(ccV q).right_inv (hreg hx)]
  · rintro ⟨hp,hx⟩
    exact ⟨ccV q p,hx,(ccV q).left_inv hp⟩
omit [IsManifold pM ∞ M] in
lemma zyN (q:M) {r:ℝ} (hr:0 < r)
    (hreg:zbU q r ⊆ (ccV q).target):
    closure (zcf q r)=zdW q r:=by
  let S:={x:SM.Base | zcn (ccV q q) x < r^2}
  have hI:(ccV q).IsImage (zcf q r) S:=by
    intro p hp
    exact ⟨fun hx=>⟨hp,hx⟩,fun hx=>hx.2⟩
  have hc:closure (zcf q r) ⊆ zdW q r:=by
    apply closure_minimal _ (zru q r hreg).isClosed
    intro p hp
    exact (zpP q hreg p).mpr ⟨hp.1,hp.2.le⟩
  apply Subset.antisymm hc
  intro p hp
  obtain ⟨hs,hx⟩:=(zpP q hreg p).mp hp
  apply (hI.closure hs).mp
  simpa only [S,ZnR _ hr,mem_ofPred] using hx
omit [IsManifold pM ∞ M] in
lemma zSg (q:M) {r:ℝ} (hr:0 < r)
    (hreg:zbU q r ⊆ (ccV q).target):
    frontier (zcf q r)=zcL q r:=by
  rw [frontier,zyN q hr hreg,
    (zvU q r).interior_eq]
  ext p
  simp only [Set.mem_sdiff,zpP q hreg p,zcf,zcL,
    mem_inter_iff,mem_preimage,mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hp,hle⟩,hn⟩
    exact ⟨hp,le_antisymm hle (not_lt.mp (fun hlt=>hn ⟨hp,hlt⟩))⟩
  · rintro ⟨hp,he⟩
    exact ⟨⟨hp,he.le⟩,fun hlt=>(lt_irrefl _ (he ▸ hlt.2))⟩
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open zbh SM RM zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (B:SmoothingAtlas M)
public def zIO (i:B.centers) {r r₀:ℝ} (hr:0 < r)
    (hsmall:r^2 < r₀^2)
    (hpos: ∀ p,0 < B.weight i p↔p∈ zcf (i:M) r₀)
    (hreg:zbU (i:M) r ⊆ (ccV (i:M)).target)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    (hcover: ∀ x∈ zbU (i:M) r,zac.symm x∈ e.source):
    zcb B where
  index:=i
  phase:=e
  smooth:=he
  inverse_smooth:=hi
  carrier:=zcL (i:M) r
  compact:=zIL (i:M) hr hreg
  source:=by
    intro p hp
    refine ⟨?_,?_⟩
    · change p∈ (chart (i:M)).source
      rw [chart_source]
      simpa only [zcD] using hp.1
    · have hx:=hcover (ccV (i:M) p) hp.2.le
      change zac.symm (zac (chart (i:M) p))∈ e.source at hx
      change chart (i:M) p∈ e.source
      simpa only [zac.symm_apply_apply] using hx
  active:=by
    intro p hp
    apply ne_of_gt ((hpos p).mpr ?_)
    exact ⟨hp.1,hp.2.trans_lt hsmall⟩
omit [CompactSpace M] in
@[simp] lemma Xdb (i:B.centers) {r r₀:ℝ} (hr:0 < r)
    (hsmall:r^2 < r₀^2)
    (hpos: ∀ p,0 < B.weight i p↔p∈ zcf (i:M) r₀)
    (hreg:zbU (i:M) r ⊆ (ccV (i:M)).target)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    (hcover: ∀ x∈ zbU (i:M) r,zac.symm x∈ e.source):
    (B.zIO i hr hsmall hpos hreg e he hi hcover).carrier=
      zcL (i:M) r:=rfl
omit [CompactSpace M] in
lemma zSu [T2Space M]
    (i:B.centers) {r:ℝ} (hr:0 < r)
    (hreg:zbU (i:M) r ⊆ (ccV (i:M)).target)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (hcover: ∀ x∈ zbU (i:M) r,zac.symm x∈ e.source):
    closure (zcf (i:M) r) ⊆ (zas (i:M) e).source:=by
  rw [zyN (i:M) hr hreg]
  intro p hp
  obtain ⟨hs,hx⟩:=(zpP (i:M) hreg p).mp hp
  refine ⟨?_,?_⟩
  · change p∈ (chart (i:M)).source
    rw [chart_source]
    simpa only [zcD] using hs
  · have h:=hcover (ccV (i:M) p) hx
    change zac.symm (zac (chart (i:M) p))∈ e.source at h
    change chart (i:M) p∈ e.source
    simpa only [zac.symm_apply_apply] using h
end SmoothingAtlas
end FS
end SR
end
section
open Set
open scoped ContDiff Topology
namespace SR
namespace JP
public def zg7 (e:OpenPartialHomeomorph Base Base):
    OpenPartialHomeomorph SM.Base SM.Base:=
  (pI.symm.toHomeomorph.transOpenPartialHomeomorph e).transHomeomorph
    pI.toHomeomorph
lemma zGi (e:OpenPartialHomeomorph Base Base) (x:SM.Base):
    (zg7 e).symm x=pI (e.symm (pI.symm x)):=rfl
lemma zBj (e:OpenPartialHomeomorph Base Base) (he:ContDiff ℝ ∞ e):
    ContDiff ℝ ∞ (zg7 e):=
  pI.contDiff.comp (he.comp pI.symm.contDiff)
lemma zxw (e:OpenPartialHomeomorph Base Base) (hi:ContDiff ℝ ∞ e.symm):
    ContDiff ℝ ∞ (zg7 e).symm:=
  pI.contDiff.comp (hi.comp pI.symm.contDiff)
end JP
end SR
end
section
open Set
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
public def zkY (e:OpenPartialHomeomorph Base Base) (χ:Base→ ℝ)
    (f:Base→ V) (x:Base):V:=χ x • f (e x)
lemma ZgM (e:OpenPartialHomeomorph Base Base)
    (hi:ContDiff ℝ ∞ e.symm) {χ:Base→ ℝ} {f:Base→ V} {K:Set Base}
    (hK:IsCompact K) (hχ:tsupport χ ⊆ e.source) (hf:tsupport f ⊆ K):
    tsupport (zkY e χ f) ⊆ e.symm '' K:=by
  apply closure_minimal _ (hK.image hi.continuous).isClosed
  intro x hx
  have hn:χ x • f (e x)≠ 0:=hx
  have hc:χ x≠ 0:=fun hz=>hn (by rw [hz,zero_smul])
  have hfx:f (e x)≠ 0:=fun hz=>hn (by rw [hz,smul_zero])
  exact ⟨e x,hf (subset_tsupport f hfx),e.left_inv (hχ (subset_tsupport χ hc))⟩
lemma ZgK (e:OpenPartialHomeomorph Base Base)
    {χ:Base→ ℝ} {f:Base→ V} {K:Set Base}
    (hf:tsupport f ⊆ K) (hχ: ∀ x∈ e.symm '' K,χ x=1)
    {x:Base} (hx:x∈ e.source):
    zkY e χ f x=f (e x):=by
  by_cases hz:f (e x)=0
  · simp only [zkY,hz,smul_zero]
  · have hxK:x∈ e.symm '' K:=⟨e x,hf (subset_tsupport f hz),e.left_inv hx⟩
    simp only [zkY,hχ x hxK,one_smul]
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace zbm
open zaR
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {O:TopologicalSpace.Opens A}
lemma zp8 (F:A→ E) (U:ℕ→ Family O E)
    {K:Set A} (hK:IsClosed K) (hzero: ∀ i p,p ∉ K→ (U i).val p=0)
    (ℓ:A→L[ℝ] ℝ) (L:ℕ) (z:ℝ):
    tsupport (fun p=>zbp F U ℓ L z p-F p) ⊆ K:=by
  apply closure_minimal _ hK
  intro p hp
  by_contra hpK
  apply (Function.mem_support.mp hp)
  rw [Zxy F U hzero ℓ L z hpK,sub_self]
end zbm
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace SR
namespace FS
open JP JP.Perturbation zbm zaR
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zsD (i:A.centers) (F:M→ Space)
    (e:OpenPartialHomeomorph JP.Base JP.Base) (χ:JP.Base→ ℝ)
    {O:TopologicalSpace.Opens JP.Base} (U:ℕ→ Family O Space)
    (ℓ:JP.Base→L[ℝ] ℝ) (L:ℕ) (z:ℝ):JP.Base→ Space:=
  zkY e χ
    (zbp (A.zay i F ∘ e.symm) U ℓ L z - (A.zay i F ∘ e.symm))
public def zir (i:A.centers) (F:M→ Space)
    (e:OpenPartialHomeomorph JP.Base JP.Base) (χ:JP.Base→ ℝ)
    {O:TopologicalSpace.Opens JP.Base} (U:ℕ→ Family O Space)
    (ℓ:JP.Base→L[ℝ] ℝ) (L:ℕ) (z:ℝ):M→ Space:=
  F + restore (i:M) (A.outer i) (A.zsD i F e χ U ℓ L z)
omit [CompactSpace M] in
lemma zFs (i:A.centers) (F:M→ Space)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (hi:ContDiff ℝ ∞ e.symm) {χ:JP.Base→ ℝ} (hχ:tsupport χ ⊆ e.source)
    {O:TopologicalSpace.Opens JP.Base} (U:ℕ→ Family O Space)
    {K:Set JP.Base} (hK:IsCompact K)
    (hzero: ∀ j x,x ∉ K→ (U j).val x=0)
    (ℓ:JP.Base→L[ℝ] ℝ) (L:ℕ) (z:ℝ):
    tsupport (A.zsD i F e χ U ℓ L z) ⊆ e.symm '' K:=
  ZgM e hi hK hχ
    (zp8 _ U hK.isClosed hzero ℓ L z)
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zev (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (K:Set JP.Base):Set M:=
  closure ((chart (i:M)).symm '' (e.symm '' K))
end SmoothingAtlas
end FS
end SR
end
section
open Set
open scoped ContDiff Topology
namespace SR
namespace JP
open WE
public def zcP (T:Base→ Base) (χ:Base→ ℝ)
    (f:Base→ zae.Tensor) (x:Base):zae.Tensor:=
  χ x • zhD T x (f (T x))
end JP
end SR
end
section
open Set Filter Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP zbh SM RM zai VF
local instance XuF:NormedAddCommGroup TF:=inferInstance
local instance XuG:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
local instance XuD: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
public structure zjg (A:SmoothingAtlas M) (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (F:M→ Space) (amp phi:M→ ℝ) (D:Set M) where
  zgP:ContDiff ℝ ∞ e
  inverse_smooth:ContDiff ℝ ∞ e.symm
  outer: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1)
  cover:(A.zan i:Set JP.Base) ⊆ e.source
  cutoff:JP.Base→ ℝ
  zoR:ContDiff ℝ ∞ cutoff
  cutoff_compact:HasCompactSupport cutoff
  cutoff_source:tsupport cutoff ⊆ e.source
  amplitude:SM.Base→ ℝ
  zgh:ContDiff ℝ ∞ amplitude
  amplitude_nonneg: ∀ x,0≤ amplitude x
  amplitude_surface: ∀ p∈ (zas (i:M) e).source,
    amplitude (zas (i:M) e p)=amp p
  amplitude_positive: ∀ x,0 < amplitude x↔x∈ (zas (i:M) e) '' D
  compactSet:Set JP.Base
  compact:IsCompact compactSet
  target:compactSet ⊆ e.target
  support:A.zev i e compactSet=closure D
  inverse_support:e.symm '' compactSet ⊆ (A.zan i:Set JP.Base)
  cutoff_one: ∀ x∈ e.symm '' compactSet,cutoff x=1
  amplitude_off: ∀ x ∉ compactSet,amplitude (zac x)=0
  compact_active: ∀ x∈ compactSet,A.zbk i (e.symm x)≠ 0
  closed_coordinates: ∀ p∈ closure D,e (chart (i:M) p)∈ compactSet
  source_closed:closure D ⊆ (zas (i:M) e).source
  active_closed: ∀ p∈ closure D,A.weight i p≠ 0
  window:TopologicalSpace.Opens JP.Base
  window_compact:IsCompact (closure (window:Set JP.Base))
  phase_window:MapsTo e e.source window
  support_window:compactSet ⊆ window
  region:Set SM.Base
  region_compact:IsCompact region
  window_region:zac '' closure (window:Set JP.Base) ⊆ region
  openRegion:Set SM.Base
  open_region:IsOpen openRegion
  zsQ:region ⊆ openRegion
  normal:SM.Base→ NF.Vec
  normal_smooth:ContDiffOn ℝ ∞ normal openRegion
  immersion: ∀ x∈ openRegion,Function.Injective (fderiv ℝ (A.zao i e.symm F) x)
  normal_properties: ∀ x∈ openRegion,
    zaa dx (A.zao i e.symm F) x ⬝ᵥ normal x=0∧
    zaa dy (A.zao i e.symm F) x ⬝ᵥ normal x=0∧normal x ⬝ᵥ normal x=1
  convexity: ∀ x∈ openRegion,0 < zcp
    (zcB (A.zao i e.symm F)) Prod.fst x dy dy
  boundary: ∀ x∈ region,amplitude x=0→
    zaf (A.zao i e.symm F) dy dy x≠ 0∧
    normalize (zaf (A.zao i e.symm F) dy dy x)≠ -normal x
  tensor:A.zaL A.zap i
    (fun y=>zaU (zcP e cutoff (fun q=> ![(amplitude (zac q))^2,0,0]) y))=
      fun p=>(amp p)^2 • SmoothingAtlas.zgt phi p
end FS
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace JP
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
end JP
end SR
namespace SR
namespace SV
namespace Loop
open RM JP zaE zbm zaR
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
public def zdG (a:Base→ ℝ):Prop:=
  ∀ J∈ O,l.amplitude J=a (zdJ J)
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
end Loop
end SV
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
end FS
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace SV
namespace Loop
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
end Loop
end SV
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
end SmoothingAtlas
end FS
end SR
end
section
open Set
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace Perturbation
public def zlS {n:ℕ} (χ:Base→ ℝ)
    (P:Fin 3→ Fin n→ Expression):Fin 3→ Fin n→ Expression:=
  fun k r=>(Expression.coeff (fun z=>χ (zjX z.1))).mul (P k r)
lemma zKk {n:ℕ} {χ:Base→ ℝ}
    (hχ:ContDiff ℝ ∞ χ) {P:Fin 3→ Fin n→ Expression}
    (hP: ∀ k r,(P k r).zam univ) (k:Fin 3) (r:Fin n):
    (zlS χ P k r).zam univ:=
  Expression.zlA
    ((hχ.comp (zjX.contDiff.comp contDiff_fst)).contDiffOn) (hP k r)
end Perturbation
end JP
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP JP.Perturbation zbm zaR
local instance XvF:NormedAddCommGroup TF:=inferInstance
local instance XvG:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XvD: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XvE: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
end FS
end SR
end
end OAI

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
public def R3Prop_SuppPhasePrim : Prop :=
  ∀ {M:Type} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M] [CompactSpace M] (A:SmoothingAtlas M) (i:A.centers) (e:OpenPartialHomeomorph JP.Base JP.Base) (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm) {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ) (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source) {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O) {a:JP.Base→ ℝ} (ha:ContDiff ℝ ∞ a) (hamp:l.zdG a) (S:TopologicalSpace.Opens JP.Base) (hTS:MapsTo e e.source S) {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O) (n:ℕ) (ℓ:JP.Base→L[ℝ] ℝ) (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0),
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
              (zcP e χ (fun q=> ![a q^2,0,0]) y))))
end OAI.SR.FS.SmoothingAtlas
end

section
namespace OAI.SR.SV.Loop
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
open RM JP zaE zbm zaR
open WE NF
public def R3Prop_AllOrdNorm : Prop :=
  ∀ {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O) {S:TopologicalSpace.Opens JP.Base} {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O) (ℓ:JP.Base→L[ℝ] ℝ) (hx:ℓ (cvV 0)=1) (hy:ℓ (cvV 1)=0),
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
        gramDet (H 0) (H 1)≠ 0∧c < ‖zaQ (H 0) (H 1) (H 2)‖
end OAI.SR.SV.Loop
end

section
namespace OAI.SR.SV.Loop
open Set
open scoped ContDiff Matrix Topology
open JP zaE zbm zaR WE
public def R3Prop_FiveProf : Prop :=
  ∀ {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O) {S:TopologicalSpace.Opens JP.Base} {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O) (n:ℕ) (ℓ:JP.Base→L[ℝ] ℝ) (hx:ℓ (cvV 0)=1) (hy:ℓ (cvV 1)=0),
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
            (g.longitudinal.slow (cvV 1)).val p t,g.V.angle.val p t]‖ ≤ D*z/s^loss
end OAI.SR.SV.Loop
end

section
namespace OAI.SR.SV
open Set Filter
open scoped ContDiff Topology Matrix
open SM RM VF NF za2 zax zai zbh
public def R3Prop_CurveLoop : Prop :=
  ∀ {ι:Type} [Finite ι] {F n:Base→ Vec} {a:Base→ ℝ} (hF:ContDiff ℝ ∞ F) (ha:ContDiff ℝ ∞ a) {T U:Set Base} (hT:IsCompact T) (hU:IsOpen U) (hTU:T ⊆ U) (hn:ContDiffOn ℝ ∞ n U) (hI: ∀ p∈ U,Function.Injective (fderiv ℝ F p)) (hN: ∀ p∈ U,zaa dx F p ⬝ᵥ n p=0∧zaa dy F p ⬝ᵥ n p=0∧n p ⬝ᵥ n p=1) (hHess: ∀ p∈ U,0 < zcp (zcB F) Prod.fst p dy dy) (haT: ∀ p∈ T,0≤ a p) (hboundary: ∀ p∈ T,a p=0→ zaf F dy dy p≠ 0∧
      normalize (zaf F dy dy p)≠ -n p) {K:ι→ Set Base} (hK: ∀ i,IsCompact (K i)) (hKT: ∀ i,K i ⊆ T) {P:Set Base} (hP:P.Finite) (hlocal: ∀ p∈ (⋃ i,K i) \ P,∃ N:Set Base,IsOpen N∧p∈ N∧
      ∃ f:Base→ ℝ,ContDiffOn ℝ ∞ f N∧(∀ x∈ (⋃ i,K i) ∩ N,f x=0)∧
        fderiv ℝ f p (0,1)≠ 0) {E:Set Base} (hE:E.Finite) (hET:E ⊆ T) (haE: ∀ x∈ E,0 < a x) (slopeBound:ℝ) (hSlope:0≤ slopeBound) {b c k:ι→ Base→ ℝ} (hb: ∀ i,ContDiff ℝ ∞ (b i)) (hc: ∀ i,ContDiff ℝ ∞ (c i)) (hk: ∀ i,ContDiff ℝ ∞ (k i)) (hbc: ∀ i,∀ x∈ K i,b i x≠ 0 ∨ c i x≠ 0) (B:ℝ) (hB:0≤ B) (hkb: ∀ i,∀ x∈ K i,-B≤ k i x) (hold: ∀ i,∀ x∈ K i,a x=0→
      0 < ((zaa dy (zaa dx F) x ⬝ᵥ normalize (zaf F dy dy x))*b i x +
        Real.sqrt (zaf F dy dy x ⬝ᵥ zaf F dy dy x)*c i x)^2 + k i x*(b i x)^2),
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
             0 < zaf G (1,s) (1,s) p ⬝ᵥ w))
end OAI.SR.SV
end

section
namespace OAI.SR.FS.SmoothingAtlas
open Set Filter Manifold
open scoped ContDiff Topology
open JP zbh RM SM NF VF za2
public def R3Prop_GeomNorm : Prop :=
  ∀ {M κ:Type} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M] [CompactSpace M] [T2Space M] [Fintype κ] (A B:SmoothingAtlas M) {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F) (n:zct F) (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1)) (curves:κ→ zcb B) (hold: ∀ k p,p∈ (curves k).carrier→ (curves k).second F p≠ 0∧
      sC (n.vector p)≠ -normalize ((curves k).second F p)) (i:A.centers) (e:OpenPartialHomeomorph JP.Base JP.Base) (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm) {D:Set M} (hD:IsOpen D) (hDr:interior (closure D)=D) (hDs:closure D ⊆ (chart (i:M)).source) (hDe:MapsTo (chart (i:M)) (closure D) e.source) (hDw: ∀ p∈ closure D,A.weight i p≠ 0) (E:Set M) (hE:E.Finite) (hEf:Disjoint E (frontier D)) (v:κ→ SM.Base→ SM.Base) (hv: ∀ k,Continuous (v k)) (hvector: ∀ k p,p∈ (curves k).carrier→ p∈ closure D→
      v k (zac (e (chart (i:M) p)))=
        fderiv ℝ (zbS ((curves k).index:M) (curves k).phase (i:M) e)
          ((curves k).coordinate p) dy) (hboundary: ∀ p∈ frontier D,
      zaf (A.zao i e.symm F) dy dy
        (zac (e (chart (i:M) p)))≠ 0∧
      sC (n.vector p)≠ -normalize (zaf (A.zao i e.symm F)
        dy dy (zac (e (chart (i:M) p))))) (hpositive: ∀ k p,p∈ (curves k).carrier→ p∈ frontier D→
      0 < (curves k).second F p ⬝ᵥ sC (n.vector p)) (hcross: ∀ k p,p∈ (curves k).carrier→ p∈ frontier D→
      let q:=zac (e (chart (i:M) p))
      let H:=A.zao i e.symm F
      0 < zbs H dy (v k q) q
        (zcu (zaq H dx dx) (zaq H dx dy) (zaq H dy dy) q)),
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
          (p ∉ D→ N.vector p=A.zef W n.vector p)
end OAI.SR.FS.SmoothingAtlas
end

section
namespace OAI.SR.FS.zcb
open Set Filter Manifold
open scoped ContDiff Topology
open zbh SM RM zai VF
public def R3Prop_SuppPatch : Prop :=
  ∀ {M:Type} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M] [CompactSpace M] [T2Space M] {B:SmoothingAtlas M} (c:zcb B) {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F) (n:zct F) {r r₀ R:ℝ} (hr:0 < r) (hrr₀:r^2 < r₀^2) (hrR:r < R) (hpos: ∀ p,0 < B.weight c.index p↔p∈ zcf (c.index:M) r₀) (hreg:zbU (c.index:M) r ⊆ (ccV (c.index:M)).target) (hfront:c.carrier=zcL (c.index:M) r) (hcover: ∀ x∈ zbU (c.index:M) r,zac.symm x∈ c.phase.source) {localPhase:Base→ ℝ} (hlocalPhase:ContDiff ℝ ∞ localPhase) (hphase: ∀ x,(JP.zg7 c.phase x).1=localPhase x) (hconvex: ∀ p∈ tsupport (B.weight c.index),
      ‖ccV (c.index:M) p-ccV (c.index:M) (c.index:M)‖ ≤ R→
      ∀ v:Base,v≠ 0→ 0 < zcp (zbP g (c.index:M))
        localPhase (ccV (c.index:M) p) v v) (hboundary: ∀ p∈ c.carrier,c.second F p≠ 0∧
      sC (n.vector p)≠ -normalize (c.second F p)) {amp phi:M→ ℝ} (hamp:ContMDiff pM 𝓘(ℝ) ∞ amp) (hamp0: ∀ p,0≤ amp p) (hamppos: ∀ p,0 < amp p↔p∈ zcf (c.index:M) r) (hphi: ∀ p∈ zcf (c.index:M) r,
      phi=ᶠ[𝓝 p] (fun q=>(c.phase (chart (c.index:M) q)) 0)),
    ∃ (A:SmoothingAtlas M) (i:A.centers)
      (e:OpenPartialHomeomorph JP.Base JP.Base),
      (i:M)=(c.index:M)∧(∀ x,e x=c.phase x)∧(∀ x,e.symm x=c.phase.symm x)∧
      Nonempty (zjg A i e F amp phi (zcf (c.index:M) r))
end OAI.SR.FS.zcb
end

section
namespace OAI.SR.FS.SmoothingAtlas
open Set Filter Manifold
open scoped ContDiff Topology
open JP zbh RM SM VF
public def R3Prop_FinExtCross : Prop :=
  ∀ {M ι:Type} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M] [CompactSpace M] [Fintype ι] (A B:SmoothingAtlas M) {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F) (n:zct F) (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1)) (curves:ι→ zcb B) {D:Set M} (hDr:interior (closure D)=D) {E:Set M} (hE:E.Finite) (hold: ∀ j k,j≠ k→ ∀ p∈ E,p∈ (curves j).carrier→ p∈ (curves k).carrier→
      (0 < (curves j).second F p ⬝ᵥ sC (n.vector p)∧
       0 < (curves k).second F p ⬝ᵥ sC (n.vector p))∧
      0 < (curves j).crossing (curves k) F p∧0 < (curves k).crossing (curves j) F p),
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
      0 < (curves j).crossing (curves k) W p∧0 < (curves k).crossing (curves j) W p
end OAI.SR.FS.SmoothingAtlas
end

end

section
namespace OMA.R_mo_78026_R3_H3_R1_H4_R1

def H1 : Prop :=
  OAI.SR.FS.SmoothingAtlas.R3Prop_SuppPhasePrim ∧ OAI.SR.SV.Loop.R3Prop_AllOrdNorm ∧ OAI.SR.SV.Loop.R3Prop_FiveProf

def H2 : Prop :=
  OAI.SR.SV.R3Prop_CurveLoop

def H3 : Prop :=
  OAI.SR.FS.SmoothingAtlas.R3Prop_GeomNorm ∧ OAI.SR.FS.zcb.R3Prop_SuppPatch ∧ OAI.SR.FS.SmoothingAtlas.R3Prop_FinExtCross

def H4 : Prop :=
  (OAI.SR.FS.SmoothingAtlas.R3Prop_SuppPhasePrim ∧ OAI.SR.SV.Loop.R3Prop_AllOrdNorm ∧ OAI.SR.SV.Loop.R3Prop_FiveProf) →
  OAI.SR.SV.R3Prop_CurveLoop →
  (OAI.SR.FS.SmoothingAtlas.R3Prop_GeomNorm ∧ OAI.SR.FS.zcb.R3Prop_SuppPatch ∧ OAI.SR.FS.SmoothingAtlas.R3Prop_FinExtCross) →
  OAI.SR.FS.zaI.R3Prop_PolyMean → OAI.SR.FS.SmoothingAtlas.R3Prop_ExactMetric →
  OAI.SR.FS.SmoothingAtlas.R3Prop_IndepCircReal

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_78026_R3_H3_R1.H4 :=
  fun h1 h2 h3 h4 hp he => h4 h1 h2 h3 hp he

end OMA.R_mo_78026_R3_H3_R1_H4_R1
end
