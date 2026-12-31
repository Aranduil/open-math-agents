import OMAReductions.R_mo_78026_R3_H3_R1_H3_R1
/- Apache-2.0. Adapted from mo-78026.R1 (laurilehtinen), mo-78026.R2, openai/math and sphere-eversion.
See mo-78026.R3 for the full attribution and shallow-tree reorganization. -/

noncomputable section
namespace OAI
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zbj
open Set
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
end zbj
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zbj
open Set
lemma ZtZ {h:ℝ} (hh:0 < h) (a:Index):
    Function.support (cutoff h a)=cell h 2 a:=by
  ext x
  change zlm (h⁻¹ • x - center a)≠ 0↔_
  rw [← Function.mem_support,zlm.support_eq]
  simp only [Metric.mem_ball,dist_zero_right,zlm,Prod.norm_def]
  change (max |h⁻¹*x.1-a.1| |h⁻¹*x.2-a.2| < 2)↔_
  rw [max_lt_iff]
  exact and_congr (zGB hh) (zGB hh)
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
lemma zVt {h:ℝ} (hh:0 < h) {a b:Index} (hne:a≠ b)
    (he:color 6 a=color 6 b):
    Disjoint (tsupport (cutoff h a)) (tsupport (cutoff h b)):=
  (ZPP (by norm_num:0 < 6) hh (by norm_num:(2:ℝ)*3≤ 6) hne he).mono
    (zDP hh a) (zDP hh b)
end zbj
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
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold Bundle WE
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
lemma zq4 (u v: ∀ x:M,CT x):
    A.zaC (u - v)=A.zaC u - A.zaC v:=by
  funext x i
  change A.zcd A.zap i (u - v) x=
    A.zcd A.zap i u x - A.zcd A.zap i v x
  by_cases hx:x∈ (chart (i:M)).target
  · simp only [zcd,localize,indicator_of_mem hx,zdm,
      Pi.sub_apply,map_sub,smul_sub]
  · simp only [zcd,localize,indicator_of_notMem hx,sub_self]
variable [CompactSpace M]
lemma zk1 {u: ∀ x:M,CT x}
    (hu:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (u x)))
    {s C:ℝ} {m:ℕ} (hs:0 < s) (hC:0≤ C) (hb:A.TW s m C u):
    SR.WE.WB univ s m C (A.zaC u):=
  WB.pi uniqueDiffOn_univ hs hC
    (contDiffOn_pi.mp (A.zop hu).contDiffOn) hb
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
open Set
open scoped ContDiff
namespace SR
namespace zai
open SM RM zae
lemma zA2 {ξ:Base} (hξ:ξ≠ 0) {U:Set Base} (hU:IsOpen U)
    (x:Base):zcS (zby ξ hξ U hU) x=
      pullback (zbf ξ hξ).toContinuousLinearMap:=by
  change pullback (fderiv ℝ (zbf ξ hξ) x)=_
  rw [ContinuousLinearEquiv.fderiv]
end zai
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold Bundle zae WE zbx
open JP (Base)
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
public def zgj (μ:A.centers→ (SM.Base→ Tensor)→ SM.Base→ Tensor)
    (u: ∀ x:M,CT x): ∀ x:M,CT x:=
  A.zba (fun i=>μ i (A.zaw i u))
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
lemma zPN (g:SmoothMetric M) (i:A.centers):
    ContDiff ℝ ∞ (A.zaw i g.inner):=
  A.zkg i (ZFe g)
end SmoothingAtlas
end FS
end SR
end
section
namespace SR
namespace RM
lemma zar.nonneg {f:ℝ→ ℝ} (hf:zar f)
    {x:ℝ} (hx:1≤ x):0≤ f x:=by
  obtain ⟨_,_,_,h⟩:=hf
  exact (h x hx).1
end RM
end SR
end
section
open Set
namespace SR
namespace zai
open SM
lemma Zb6 (ξ:Base) (hξ:ξ≠ 0):
    ‖(zbf ξ hξ).toContinuousLinearMap‖ ≤ 2*‖ξ‖ :=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖zbf ξ hξ v‖ ≤ 2*‖ξ‖*‖v‖
  rw [Zb5,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
  have hξ1: |ξ.1| ≤ ‖ξ‖ :=by simpa only [Real.norm_eq_abs] using norm_fst_le ξ
  have hξ2: |ξ.2| ≤ ‖ξ‖ :=by simpa only [Real.norm_eq_abs] using norm_snd_le ξ
  have hv1: |v.1| ≤ ‖v‖ :=by simpa only [Real.norm_eq_abs] using norm_fst_le v
  have hv2: |v.2| ≤ ‖v‖ :=by simpa only [Real.norm_eq_abs] using norm_snd_le v
  constructor
  · calc
      _≤ |ξ.1*v.1|+|ξ.2*v.2| :=abs_add_le _ _
      _≤ ‖ξ‖*‖v‖+‖ξ‖*‖v‖ :=by rw [abs_mul,abs_mul]; gcongr
      _=_:=by ring
  · calc
      _≤ |(-ξ.2)*v.1|+|ξ.1*v.2| :=abs_add_le _ _
      _≤ ‖ξ‖*‖v‖+‖ξ‖*‖v‖ :=by rw [abs_mul,abs_neg,abs_mul]; gcongr
      _=_:=by ring
lemma zNB (L:Base→L[ℝ] Base)
    {U:Set Base} (hU:IsOpen U) {j:ℕ} (hj:1≤ j) {x:Base} (hx:x∈ U):
    ‖iteratedFDerivWithin ℝ j L U x‖ ≤ ‖L‖ :=by
  rw [iteratedFDerivWithin_of_isOpen j hU hx]
  cases j with
  | zero=>omega
  | succ j=>
    rw [← norm_iteratedFDeriv_fderiv]
    have he:fderiv ℝ L=fun _=>L:=funext fun _=>L.fderiv
    rw [he]
    cases j with
    | zero=>rw [norm_iteratedFDeriv_zero]
    | succ j=>
      rw [iteratedFDeriv_succ_const]
      simpa only [Pi.zero_apply,norm_zero] using norm_nonneg L
lemma zZE {ξ:Base} (hξ:ξ≠ 0)
    {U:Set Base} (hU:IsOpen U) {j:ℕ} (hj:1≤ j) {x:Base} (hx:x∈ U):
    ‖iteratedFDerivWithin ℝ j (zby ξ hξ U hU) U x‖ ≤ 2*‖ξ‖ :=
  (zNB (zbf ξ hξ).toContinuousLinearMap hU hj hx).trans
    (Zb6 ξ hξ)
end zai
end SR
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
open WE zai RM
public def zm6 (m:ℕ) (C J W:ℝ):ℝ:=W*((m.factorial:ℝ)*C*J^m)
end JP
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open JP JP.Perturbation zae RM
local instance Xxf:NormedAddCommGroup TF:=inferInstance
local instance Xxg:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xxd: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xxe: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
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
end zae
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zae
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
end zae
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zae
open SM RM zai WE
public def zhN (p:ℕ→ ℕ) (A B P:ℕ→ ℝ) (m:ℕ):ℝ:=
  1+3*B m+16*(B m)^2+P m+A m*(B m)^(p m)
end zae
end SR
end
end OAI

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
public def R3Prop_PFT : Prop :=
  ∀ {M:Type} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M] [CompactSpace M] (A:SmoothingAtlas M) (q:ℕ) (B H Y:ℕ→ ℝ→ ℝ) (hB: ∀ m,zar (B m)) (hH: ∀ m,zar (H m)) (hY: ∀ m,zar (Y m)),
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
          (u+A.zgj (fun i=>zez (d i) hρ δ q) u-f))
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
public def R3Prop_PGM : Prop :=
  ∀ {M:Type} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M] [CompactSpace M] (A:SmoothingAtlas M) (g:SmoothMetric M) {a₀ C₀ H:ℝ} (ha₀:0 < a₀) (hC₀:0≤ C₀) (hH:0≤ H),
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
          (d i j).budgets.psi m≤ b∧(d i j).budgets.normal m≤ b∧(d i j).budgets.mode m≤ b
end OAI.SR.FS.SmoothingAtlas
end

end

section
namespace OMA.R_mo_78026_R3_H3_R1_H3_R1_H2_R1

def H1 : Prop :=
  OAI.SR.FS.SmoothingAtlas.R3Prop_PFT ∧ OAI.SR.FS.SmoothingAtlas.R3Prop_PGM

def H2 : Prop :=
  (OAI.SR.FS.SmoothingAtlas.R3Prop_PFT ∧ OAI.SR.FS.SmoothingAtlas.R3Prop_PGM) →
  OAI.SR.FS.SmoothingAtlas.R3Prop_GFF → OAI.SR.FS.SmoothingAtlas.R3Prop_ExactMetric

theorem main : H1 → H2 → OMA.R_mo_78026_R3_H3_R1_H3_R1.H2 :=
  fun h1 h2 hgff => h2 h1 hgff

end OMA.R_mo_78026_R3_H3_R1_H3_R1_H2_R1
end
