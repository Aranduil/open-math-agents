import OMAReductions.R_mo_78026_R3_H3_R1_H3_R1
/- Apache-2.0. Adapted from mo-78026.R1 (laurilehtinen), mo-78026.R2, openai/math and sphere-eversion.
See mo-78026.R3 for the full attribution and shallow-tree reorganization. -/

noncomputable section
namespace OAI
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace SM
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
lemma ZDp (τ:ℝ) {G Z:Field n} {p:Base}
    (hZ:DifferentiableAt ℝ Z p) (v w:Base):
    zlo G (oscillate τ Z) v w p=
      zic τ p * zgm τ G Z v w p:=by
  unfold zgm zlo covector
  rw [zUf τ hZ w,zUf τ hZ v]
  simp only [dotProduct_smul,dotProduct_add,smul_eq_mul]
  ring
end Phase
end SM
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
end Quantitative
end SM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace SM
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
end SM
end SR
namespace SR
namespace SM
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
end SM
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
lemma zxu {n:ℕ} {F:RField n} {Z:Field n} {p:Base}
    (hF:DifferentiableAt ℝ F p) (hZ:DifferentiableAt ℝ Z p) (τ:ℝ) (f:Tensor):
    zbA F (realOsc τ Z) p - realOsc τ f p=
      realOsc τ (SM.residual τ (fun q=>complexify (F q)) f Z) p:=by
  ext i
  fin_cases i <;>
    simp [zbA,ZNt hF hZ,realOsc,zav.realPart,
      oscillate,SM.residual,zfj,zlD,mul_sub,Matrix.vecHead,Matrix.vecTail]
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
lemma zv5 {n:ℕ} {U:Set Base} {X Y:Field n}
    (hX:ContDiffOn ℝ ∞ X U) (hY:ContDiffOn ℝ ∞ Y U):
    ContDiffOn ℝ ∞ (fun p=>X p ⬝ᵥ Y p) U:=by
  exact ContDiffOn.sum fun i _=>(contDiffOn_pi.mp hX i).mul (contDiffOn_pi.mp hY i)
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
lemma zN8 (J:Base→L[ℝ] Base) (A:zbg) (θ:ℝ):
    zcV θ (zpR J A)=pullback J (zcV θ A):=by
  unfold zcV
  rw [← map_smul,zGh]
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
lemma zN3 {n:ℕ} {F X Y:RField n} {p:Base}
    (hX:DifferentiableAt ℝ X p) (hY:DifferentiableAt ℝ Y p) (v w:Base):
    zgR F (fun q=>X q + Y q) v w p=
      zgR F X v w p + zgR F Y v w p:=by
  simp only [zgR,partial_add hX hY,dotProduct_add]
  ring
end RM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zav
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
end zav
end SR
namespace SR
namespace RM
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
lemma zHJ {n:ℕ} {U:Set Base} (hU:UniqueDiffOn ℝ U)
    {A:Base→ Fin n→ ℝ} {s C:ℝ} {m:ℕ} (hs:0 < s) (hC:0≤ C)
    (hA:ContDiffOn ℝ ∞ A U) (hb:WB U s m C A):
    WB U s m C (fun p=>complexify (A p)):=by
  apply WB.pi hU hs hC (contDiffOn_pi.mp (zDc hA))
  intro i
  exact ztk hU hs.le hC (contDiffOn_pi.mp hA i)
    (hb.component hU hs.le hC hA i)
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
namespace RM
open Set SR.SM SR.zae SR.WE
open SR.zav (displacement)
lemma zsN {n:ℕ} {F X Y:RField n} {p:Base}
    (h:X=ᶠ[nhds p] Y):zbA F X p=zbA F Y p:=by
  ext i
  simp only [zme,zgR,zaa,h.fderiv_eq]
lemma zBd {n:ℕ} (F:RField n) (p:Base):
    zbA F (fun _=>0) p=0:=by
  ext i
  simp [zme,zgR,zaa]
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
lemma znR {n:ℕ} (τ:ℝ) (φ:Base→ ℝ) {A:Field n}
    {p:Base} (hA:A p=0):displacement τ φ A p=0:=by
  ext i
  simp [displacement,zav.zcV,zav.realPart,hA]
end RM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
open SR.SM SR.zae SR.WE
open SR.zav (zdo conjugate displacement zew)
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
end RM
end SR
namespace SR
namespace RM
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
end RM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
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
end RM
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
end zai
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
variable [CompactSpace M]
lemma ztf (m:ℕ): ∃ D:ℝ,0≤ D∧
    ∀ (f:A.centers→ SM.Base→ V) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ (∀ i,ContDiff ℝ ∞ (f i))→
      (∀ i,WE.WB univ s m C (f i))→
      A.WB s m (D*C) (A.zff f):=by
  obtain ⟨D,hD,hd⟩:=A.zxB (V:=V) m
  refine ⟨D,hD,?_⟩
  intro f s C hs hs1 hC hf hb
  exact hd (fun i=>f i ∘ pI) s C hs hs1 hC
    (fun i=>(hf i).comp pI.contDiff)
    (fun i=>zeF pI (hf i) (hb i))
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
    (K:Compacts SM.Base) (hK:(K:Set SM.Base) ⊆ e.source)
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
lemma ZIb (τ:ℝ) (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) {s:ℝ≥0} {ε:ℝ} {p L:ℕ}
    (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1) (hε:0≤ ε)
    (B D:ℕ→ ℝ) (hB: ∀ m,0≤ B m) (hD: ∀ m,0≤ D m)
    (hc: ∀ m,zbX G U s (m + 1) (B m))
    (R:zah (F:=Ambient n) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (hR: ∀ m Z,zal K s m (R Z)≤
      ε / τ ^ p * D m * zal K s (m + L) Z)
    (f:zah (F:=Fin 3→ ℂ) K) (q m:ℕ):
    let η:=τ / s + ε / τ ^ p
    let κ:=fun r=>max (zcO r (B r)) (D r * zb7 n (r + L) (B (r + L)))
    zal K s m
      (((zgl τ hG K).restrictScalars ℝ + R)
        (zxd τ hG h K hKU R f q) - f)≤
      η ^ q * zch.zdi (L + 1) κ
        (fun r=>η * κ r * zal K s (r + (L + 1)) f) q m:=by
  dsimp only
  let κ:=fun r=>max (zcO r (B r)) (D r * zb7 n (r + L) (B (r + L)))
  have hη:0≤ τ / s + ε / τ ^ p:=
    add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  have hκ: ∀ r,0≤ κ r:=fun r=>(zhv _ (hB r)).trans (le_max_left _ _)
  have hd:=zAE τ hG h K hKU hτ hs hτs hs1 hε B D hB hD hc R hR
  exact zch.zBt
    ((zgl τ hG K).restrictScalars ℝ + R)
    ((zhw τ hG h K hKU 0).restrictScalars ℝ) f
    (zhw τ hG h K hKU 0 f) (fun r=>zal K s r)
    (L + 1) κ _ hη hκ hd (fun r=>hd r f) q m
end SM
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
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
open WE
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
namespace Expression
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
public def zjF (φ:Base→ ℝ):Fin 3→ Base→ ℝ:= ![φ,0,0]
public def zlz (H:Base→ Fin 4→ ℂ):zhq:= ![H,0,0]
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
open scoped ContDiff NNReal BigOperators
namespace SR
namespace JP
namespace Perturbation
open WE zeU
variable {n:ℕ} {U:Set Base} {O:Set LowJet} {G:Base→ Space}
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
end Perturbation
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
open WE
public abbrev zqb:Base→ ℝ:=fun p=>p 0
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
lemma ZeC (A:E→ₗ[ℝ] F) (S:F→ₗ[ℝ] E) (b:F) (z:E)
    (p:ℕ→ Seminorm ℝ F) (L:ℕ) (K C:ℕ→ ℝ) {η:ℝ}
    (hη:0≤ η) (hK: ∀ m,0≤ K m)
    (hdef: ∀ m f,p m (defect A S f)≤ η * K m * p (m + L) f)
    (hinit: ∀ m,p m (A z - b)≤ η * C m) (j m:ℕ):
    p m (residual A S b z j)≤ η ^ (j + 1) * zdi L K C j m:=by
  have hh:=zBt A S b z p L K (fun r=>η * C r) hη hK hdef hinit j m
  rw [zIl] at hh
  convert hh using 1
  rw [pow_succ]
  ring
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
open scoped ContDiff NNReal
namespace SR
namespace SM
open JP WE
variable {n:ℕ} {G:Field n} {U:Set Base}
lemma ZH9 (τ:ℝ) (hG:ContDiff ℝ ∞ G) (h:zbD G U)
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
    (hV: ∀ x∈ U,zbQ G x ⬝ᵥ V x=0) (q m:ℕ):
    let η:=τ / s + ε / τ ^ p
    let κ:=fun r=>max (zcO r (B r)) (D r * zb7 n (r + L) (B (r + L)))
    let C:=fun r=>max (zck n r (B r)) (D r * zb7 n (r + L) (B (r + L))) *
      zal K s (r + (L + 1)) V
    zal K s m
      (((zgl τ hG K).restrictScalars ℝ + R) (zkP τ hG h K hKU R V q))≤
      η ^ (q + 1) * zch.zdi (L + 1) κ C q m:=by
  dsimp only
  have hη:0≤ τ / s + ε / τ ^ p:=
    add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  have hdef:=zAE τ hG h K hKU hτ hs hτs hs1 hε B D hB hD hc R hR
  have hinit:=ZbS τ hG h K hKU hτ hs hτs hs1 hε B D hB hD hc R hR V hX hY hV
  have hh:=zch.ZeC
    ((zgl τ hG K).restrictScalars ℝ + R)
    ((zhw τ hG h K hKU 0).restrictScalars ℝ) 0
    (ze0 τ h K hKU V 0) (fun r=>zal K s r) (L + 1)
    (fun r=>max (zcO r (B r)) (D r * zb7 n (r + L) (B (r + L))))
    (fun r=>max (zck n r (B r)) (D r * zb7 n (r + L) (B (r + L))) *
      zal K s (r + (L + 1)) V)
    hη (fun r=>(zhv _ (hB r)).trans (le_max_left _ _)) hdef
    (fun r=>by simpa only [sub_zero,mul_assoc] using hinit r) q m
  simpa only [zch.residual,sub_zero,zkP] using hh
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
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR
namespace SM
open JP WE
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
open scoped ContDiff NNReal
namespace SR
namespace RM
open SM WE
open JP (zah zal zdl zdL)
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
namespace Perturbation
open RM SM
variable {F:RField 4} {V:Set SM.Base}
public def zjP (δ τ:ℝ) (hF:ContDiff ℝ ∞ F) (h:zb6 F V)
    (K:Compacts Base) (hKV:(zad K:Set SM.Base) ⊆ V)
    (R:zah (F:=Ambient 4) (zad K)→ₗ[ℝ]
      zah (F:=Fin 3→ ℂ) (zad K))
    (q:ℕ) (b:zah (F:=ℝ) (zad K)):zah (F:=Fin 4→ ℂ) K:=
  (zke pI K).symm
    (zpZ δ τ hF h (zad K) hKV R q b)
end Perturbation
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff
namespace SR
namespace zae
open WE
lemma ZNU {χ e:SM.Base→ SM.Base} {x:SM.Base}
    (hχ:DifferentiableAt ℝ χ x) (he:DifferentiableAt ℝ e (χ x))
    (hi:e ∘ χ=ᶠ[nhds x] id) (A:Tensor):
    zcS χ x (zcS e (χ x) A)=A:=by
  have hc:=congrArg zav.realPart
    (zC5 hχ he hi (RM.complexify A))
  simpa only [zjn,zGh,zOc,zcS] using hc
lemma Zjf
    (e:OpenPartialHomeomorph SM.Base SM.Base)
    (he:ContDiffOn ℝ ∞ e e.source) (hi:ContDiffOn ℝ ∞ e.symm e.target)
    {R:SM.Base→ Tensor} (hRs:tsupport R ⊆ e.source)
    {τ C J D:ℝ} {m:ℕ} (hτ:0 < τ) (hτ1:τ≤ 1)
    (hC:0≤ C) (hJ:1≤ J) (hD:0≤ D)
    (hcoords: ∀ j,1≤ j→ j≤ m→ ∀ x∈ e.source,
      ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ J)
    (hfield: ∀ v,‖v‖ ≤ 1→ WB e.source τ m D (SM.zaa v e))
    (hsm:ContDiffOn ℝ ∞ (fun y=>zcS e.symm y (R (e.symm y))) e.target)
    (hb:WB e.target τ m C (fun y=>zcS e.symm y (R (e.symm y)))):
    SR.WE.WB Set.univ τ m (JP.zd6 m J D * C) R:=by
  have hc:=hb.zgY e.open_source.uniqueDiffOn e.open_target.uniqueDiffOn hτ hτ1 hJ hC
    he hsm (fun _ hx=>e.map_source hx) hcoords
  have hp:=zHO e.open_source hτ (by positivity) hD
    (hsm.comp he (fun _ hx=>e.map_source hx)) he hc hfield
  have hid (x:SM.Base) (hx:x∈ e.source):
      zcS e x (zcS e.symm (e x) (R (e.symm (e x))))=R x:=by
    rw [e.left_inv hx]
    apply ZNU
    · exact (he.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)
    · exact (hi.contDiffAt (e.open_target.mem_nhds (e.map_source hx))).differentiableAt (by simp)
    · filter_upwards [e.open_source.mem_nhds hx] with z hz using e.left_inv hz
  have hl:WB e.source τ m (JP.zd6 m J D * C) R:=by
    have hh:=hp.congr (fun x hx=>(hid x hx).symm)
    convert hh using 1
    unfold JP.zd6
    ring
  exact hl.zeO e.open_source hRs
    (mul_nonneg (JP.zjc m (zero_le_one.trans hJ) hD) hC)
end zae
end SR
end
section
open TopologicalSpace
open scoped ContDiff BigOperators
namespace SR
namespace JP
open zbi zeU
lemma Zy0 (e:Expression) (G:Base→ Space)
    (φ:Base→ ℝ) (H:Base→ Fin 4→ ℂ) (τ:ℝ) (z:Base × ℝ):
    phase τ φ z.1 * zfH e G (zjF φ) (zlz H) τ 0 z=
      ((zdS e).differentiate 0).zcq G
        (zoI G (fun p=>phase τ φ p • H p)) z:=by
  have hp:zqC (zjF φ) τ 0 z.1=phase τ φ z.1:=by
    simp [zqC,zjF]
  rw [zfH,hp,← mul_assoc,
    mul_inv_cancel₀ (show phase τ φ z.1≠ 0 from Complex.exp_ne_zero _),one_mul,
    ZfO]
  rfl
namespace Perturbation
public def linearized {n:ℕ} (P:Fin n→ Expression) (ε:ℝ) (G H:Base→ Space)
    (t:ℝ) (p:Base):ℝ:= ∑ l,ε ^ (l.val + 1) * (P l).variation G H (p,t)
lemma ZDr {n:ℕ} (P:Fin n→ Expression) (ε:ℝ)
    (G:Base→ Space) {φ:Base→ ℝ} {H:Base→ Fin 4→ ℂ}
    (hφ:ContDiff ℝ ∞ φ) (hH:ContDiff ℝ ∞ H) (τ t:ℝ) (p:Base):
    linearized P ε G (ze9 (fun x=>phase τ φ x • H x)) t p=
      (phase τ φ p * conjugated P ε G (zjF φ) (zlz H) τ 0 (p,t)).re:=by
  have hs:ContDiff ℝ ∞ (fun x=>phase τ φ x • H x):=(zgP hφ τ).smul hH
  unfold linearized conjugated
  simp only [Finset.mul_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [show phase τ φ p * (ε ^ (l.val + 1) •
      zfH (P l) G (zjF φ) (zlz H) τ 0 (p,t))=
      ε ^ (l.val + 1) • (phase τ φ p *
        zfH (P l) G (zjF φ) (zlz H) τ 0 (p,t)) by
    simp only [Complex.real_smul]; ring]
  rw [Zy0 (P l) G φ H τ (p,t),zTs (P l) G hs]
  simp [-Complex.ofReal_pow]
lemma zTz {n:ℕ} {O:Set LowJet} {U:Set Base}
    {G:Base→ Space} (hO:IsOpen O) (hU:IsOpen U) (P:Fin n→ Expression)
    (hP: ∀ l,(P l).zam O) (hG:ContDiff ℝ ∞ G)
    (hQ:Set.MapsTo (lowJet G) U O) (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (τ ε t:ℝ)
    (H:zah (F:=Fin 4→ ℂ) K) (p:Base):
    linearized P ε G (ze9 (fun x=>phase τ φ x • H x)) t p=
      (phase τ φ p * zmC hO hU P hP hG hQ K hKU hφ τ ε t H p).re:=by
  rw [zTy]
  exact ZDr P ε G hφ H.contDiff τ t p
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
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace Perturbation
open zbi zeU
lemma zzl (τ:ℝ) (φ:Base→ ℝ) (x:Base):
    zav.phase (φ x / τ)=phase τ φ x:=by
  simp only [zav.phase,phase,Complex.ofReal_div]
  congr 1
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
open WE zeU
variable {n:ℕ} {U:Set Base} {O:Set LowJet} {G:Base→ Space}
lemma ZIu
    (hO:IsOpen O) (hU:IsOpen U) (P:Fin 3→ Fin n→ Expression)
    (hP: ∀ k l,(P k l).zam O) (hG:ContDiff ℝ ∞ G)
    (hQ:Set.MapsTo (lowJet G) U O) (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (τ ε:ℝ)
    (Z:zah (F:=Fin 4→ ℂ) (zad K)):
    zeY P ε G (zav.displacement τ (zaB φ) Z) 0=
      zav.displacement τ (zaB φ)
        (zuI hO hU P hP hG hQ K hKU hφ τ ε Z):=by
  let H:=(zke pI K).symm Z
  have hf:zav.displacement τ (zaB φ) Z ∘ pI=
      ze9 (fun x=>phase τ φ x • H x):=by
    funext x a
    change (zav.phase (φ (pI.symm (pI x)) / τ) *
      Z (pI x) a).re=(phase τ φ x * H x a).re
    rw [pI.symm_apply_apply,zzl]
    rfl
  funext p k
  change linearized (P k) ε G
      (zav.displacement τ (zaB φ) Z ∘ pI) 0
      (pI.symm p)=
    (zav.phase (φ (pI.symm p) / τ) *
      zmC hO hU (P k) (hP k) hG hQ K hKU hφ τ ε 0 H (pI.symm p)).re
  rw [zzl,hf,zTz hO hU (P k) (hP k) hG hQ K hKU hφ τ ε 0 H]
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
lemma zR4 (e:OpenPartialHomeomorph SM.Base SM.Base)
    (he:ContDiffOn ℝ ∞ e e.source) (K:Compacts SM.Base)
    (hK:(K:Set SM.Base) ⊆ e.source) (φ:SM.Base→ ℝ)
    (hphase: ∀ x∈ e.source,(e x).1=φ x) (τ:ℝ)
    (Z:zah (F:=Fin 4→ ℂ) (zbv e K hK))
    {y:SM.Base} (hy:y∈ e.target):
    zav.displacement τ φ (zfi e he K hK Z) (e.symm y)=
      RM.realOsc τ Z y:=by
  rw [RM.zuX]
  have hp:=hphase (e.symm y) (e.map_target hy)
  rw [e.right_inv hy] at hp
  have hz:zfi e he K hK Z (e.symm y)=Z y:=by
    rw [zyK,Set.indicator_of_mem (e.map_target hy)]
    simp only [Function.comp_apply,e.right_inv hy]
  simp only [zav.displacement,← hp,hz]
lemma ZIq
    (hO:IsOpen O) (hU:IsOpen U) (P:Fin 3→ Fin n→ Expression)
    (hP: ∀ k l,(P k l).zam O) (hG:ContDiff ℝ ∞ G)
    (hQ:Set.MapsTo (lowJet G) U O) (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (τ ε:ℝ)
    (e:OpenPartialHomeomorph SM.Base SM.Base)
    (he:ContDiffOn ℝ ∞ e e.source) (hi:ContDiffOn ℝ ∞ e.symm e.target)
    (hKe:(zad K:Set SM.Base) ⊆ e.source)
    (hphase: ∀ x∈ e.source,(e x).1=zaB φ x)
    (Z:zah (F:=Fin 4→ ℂ) (zbv e (zad K) hKe))
    {y:SM.Base} (hy:y∈ e.target):
    let X:=zav.displacement τ (zaB φ) (zfi e he (zad K) hKe Z)
    zcS e.symm y (zeY P ε G X 0 (e.symm y))=
      RM.realOsc τ (zkR hO hU P hP hG hQ K hKU hφ τ ε e he hi hKe Z) y:=by
  dsimp only
  rw [ZIu hO hU P hP hG hQ K hKU hφ τ ε]
  have hp:=hphase (e.symm y) (e.map_target hy)
  rw [e.right_inv hy] at hp
  rw [RM.zuX]
  change zcS e.symm y (zav.zcV (zaB φ (e.symm y) / τ)
      ((zuI hO hU P hP hG hQ K hKU hφ τ ε)
        (zfi e he (zad K) hKe Z) (e.symm y)))=
    zav.zcV (y.1 / τ)
      (zkf e hi (zad K) hKe
        ((zuI hO hU P hP hG hQ K hKU hφ τ ε)
          (zfi e he (zad K) hKe Z)) y)
  rw [zvi,Set.indicator_of_mem hy,← hp]
  exact (zN8 (fderiv ℝ e.symm y) _ _).symm
lemma ZmT (e:OpenPartialHomeomorph SM.Base SM.Base)
    (he:ContDiffOn ℝ ∞ e e.source) (hi:ContDiffOn ℝ ∞ e.symm e.target)
    (K:Compacts SM.Base) (hK:(K:Set SM.Base) ⊆ e.source)
    {F:RM.RField 4} (hF:ContDiff ℝ ∞ F) {φ:SM.Base→ ℝ}
    (hφ:ContDiff ℝ ∞ φ) (hphase: ∀ x∈ e.source,(e x).1=φ x) (τ:ℝ)
    (Z:zah (F:=Fin 4→ ℂ) (zbv e K hK))
    {y:SM.Base} (hy:y∈ e.target):
    let X:=zav.displacement τ φ (zfi e he K hK Z)
    zcS e.symm y (RM.zbA F X (e.symm y))=
      RM.zbA (F ∘ e.symm) (RM.realOsc τ Z) y:=by
  let X:=zav.displacement τ φ (zfi e he K hK Z)
  have hX:ContDiff ℝ ∞ X:=contDiffOn_univ.mp
    (RM.zjq hφ.contDiffOn (zfi e he K hK Z).contDiff.contDiffOn τ)
  have hid:X ∘ e.symm=ᶠ[nhds y] RM.realOsc τ Z:=by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    exact zR4 e he K hK φ hphase τ Z hz
  have hc:=RM.zGd (hF.differentiable (by simp) _)
    (hX.differentiable (by simp) _) ((hi.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp))
  exact hc.symm.trans (RM.zsN hid)
end Perturbation
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace RM
lemma Zd5 {n:ℕ} (τ:ℝ) (Z W:SM.Field n) (p:SM.Base):
    realOsc τ (Z + W) p=realOsc τ Z p + realOsc τ W p:=by
  ext k
  simp [realOsc,SM.oscillate,zav.realPart,mul_add]
lemma ZNs {n:ℕ} {F:RField n} {Z:SM.Field n}
    {p:SM.Base} (hF:DifferentiableAt ℝ F p) (hZ:DifferentiableAt ℝ Z p) (τ:ℝ):
    zbA F (realOsc τ Z) p=
      realOsc τ (SM.zfj τ (fun q=>complexify (F q)) Z) p:=by
  have hr:=zxu hF hZ τ (0:SM.Tensor)
  have hz:realOsc τ (0:SM.Tensor) p=0:=by
    ext k
    simp [realOsc,SM.oscillate,zav.realPart]
  rw [hz,sub_zero] at hr
  have he:SM.residual τ (fun q=>complexify (F q)) 0 Z=
      SM.zfj τ (fun q=>complexify (F q)) Z:=by
    funext q
    simp only [SM.residual,Pi.zero_apply,sub_zero]
  rwa [he] at hr
end RM
end SR
namespace SR
namespace JP
namespace Perturbation
open zae
variable {n:ℕ} {U:Set Base} {O:Set LowJet} {G:Base→ Space}
lemma Zb1
    (hO:IsOpen O) (hU:IsOpen U) (P:Fin 3→ Fin n→ Expression)
    (hP: ∀ k l,(P k l).zam O) (hG:ContDiff ℝ ∞ G)
    (hQ:Set.MapsTo (lowJet G) U O) (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (τ ε:ℝ)
    (e:OpenPartialHomeomorph SM.Base SM.Base)
    (he:ContDiffOn ℝ ∞ e e.source) (hi:ContDiffOn ℝ ∞ e.symm e.target)
    (hKe:(zad K:Set SM.Base) ⊆ e.source)
    (hphase: ∀ x∈ e.source,(e x).1=zaB φ x)
    (Z:zah (F:=Fin 4→ ℂ) (zbv e (zad K) hKe))
    {y:SM.Base} (hy:y∈ e.target):
    let X:=zav.displacement τ (zaB φ) (zfi e he (zad K) hKe Z)
    let F:=(G ∘ pI.symm) ∘ e.symm
    let R:=zkR hO hU P hP hG hQ K hKU hφ τ ε e he hi hKe
    zcS e.symm y (zcU P ε G X (e.symm y))=
      RM.realOsc τ (SM.zfj τ (fun p=>RM.complexify (F p)) Z + (R Z:SM.Tensor)) y:=by
  dsimp only
  change zcS e.symm y
    (RM.zbA (G ∘ pI.symm) _ (e.symm y) +
      zeY P ε G _ 0 (e.symm y))=_
  rw [map_add,ZmT e he hi (zad K) hKe
    (hG.comp pI.symm.contDiff)
    (hφ.comp pI.symm.contDiff) hphase τ Z hy,
    ZIq hO hU P hP hG hQ K hKU hφ τ ε e he hi hKe hphase Z hy]
  have hF:DifferentiableAt ℝ ((G ∘ pI.symm) ∘ e.symm) y:=
    ((hG.comp pI.symm.contDiff).differentiable (by simp) _).comp y
      ((hi.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp))
  rw [RM.ZNs hF (Z.contDiff.differentiable (by simp) y) τ,
    RM.Zd5]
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
variable (e:OpenPartialHomeomorph SM.Base SM.Base)
    (he:ContDiffOn ℝ ∞ e e.source) (hi:ContDiffOn ℝ ∞ e.symm e.target)
    (K:Compacts SM.Base) (hK:(K:Set SM.Base) ⊆ e.source)
    (φ:SM.Base→ ℝ) (hphase: ∀ x∈ e.source,(e x).1=φ x)
include hphase in
lemma ZmO (τ:ℝ)
    (Z:zah (F:=Fin 4→ ℂ) (zbv e K hK)):
    zav.displacement τ φ (zfi e he K hK Z)=
      e.source.indicator (RM.realOsc τ Z ∘ e):=by
  funext x
  by_cases hx:x∈ e.source
  · rw [Set.indicator_of_mem hx]
    change zav.displacement τ φ (zfi e he K hK Z) x=RM.realOsc τ Z (e x)
    have hh:=zR4 e he K hK φ hphase τ Z (e.map_source hx)
    simpa only [e.left_inv hx] using hh
  · rw [Set.indicator_of_notMem hx]
    apply RM.znR
    rw [zyK,Set.indicator_of_notMem hx]
lemma zR5 (hφ:ContDiff ℝ ∞ φ) (τ:ℝ)
    (Z:zah (F:=Fin 4→ ℂ) (zbv e K hK)):
    ContDiff ℝ ∞ (zav.displacement τ φ (zfi e he K hK Z))∧
      tsupport (zav.displacement τ φ (zfi e he K hK Z)) ⊆ K:=by
  refine ⟨contDiffOn_univ.mp (RM.zjq hφ.contDiffOn
    (zfi e he K hK Z).contDiff.contDiffOn τ),?_⟩
  apply closure_minimal _ K.isCompact.isClosed
  intro x hx
  by_contra hn
  exact hx (RM.znR τ φ ((zfi e he K hK Z).zero_on_compl hn))
include hphase in
lemma zR3 {s:ℝ≥0} {τ C J:ℝ} {m:ℕ}
    (_hs:0 < (s:ℝ)) (hτ:0 < τ) (hτs:τ≤ s) (hτ1:τ≤ 1)
    (hC:0≤ C) (hJ:1≤ J)
    (hcoords: ∀ j,1≤ j→ j≤ m→ ∀ x∈ e.source,
      ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ J)
    (Z:zah (F:=Fin 4→ ℂ) (zbv e K hK))
    (hZ:zal (zbv e K hK) s m Z≤ C):
    SR.WE.WB Set.univ τ m ((m.factorial:ℝ) * (2 ^ m * C) * J ^ m)
      (zav.displacement τ φ (zfi e he K hK Z)):=by
  have hr:=RM.zvw isOpen_univ hτ hτs hC Z.contDiff.contDiffOn
    ((zdl s m Z).mono_const hZ)
  have hrs:ContDiffOn ℝ ∞ (RM.realOsc τ Z) e.target:=
    RM.zrD Z.contDiff.contDiffOn τ
  have hc:=(hr.zcr e.open_target).zgY e.open_source.uniqueDiffOn
    e.open_target.uniqueDiffOn hτ hτ1 hJ (by positivity) he hrs (fun _ hx=>e.map_source hx) hcoords
  have hz: ∀ x∈ e.source,x ∉ (K:Set SM.Base)→ RM.realOsc τ Z (e x)=0:=by
    intro x hx hn
    rw [RM.zuX]
    exact RM.znR τ Prod.fst (zvP e K hK Z x hx hn)
  rw [ZmO e he K hK φ hphase]
  exact hc.zl1 e.open_source K.isCompact.isClosed hK (by positivity) hz
include hphase in
lemma ZmP (τ:ℝ) (f:zah (F:=zbg) K)
    {y:SM.Base} (hy:y∈ e.target):
    zcS e.symm y (zav.displacement τ φ f (e.symm y))=
      RM.realOsc τ (zkf e hi K hK f) y:=by
  have hp:=hphase (e.symm y) (e.map_target hy)
  rw [e.right_inv hy] at hp
  rw [RM.zuX]
  change zcS e.symm y (zav.zcV (φ (e.symm y) / τ) (f (e.symm y)))=
    zav.zcV (y.1 / τ) (zkf e hi K hK f y)
  rw [zvi,Set.indicator_of_mem hy,← hp]
  exact (zN8 (fderiv ℝ e.symm y) _ _).symm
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
open scoped ContDiff NNReal BigOperators
namespace SR
namespace SM
open JP WE
public def zoW (n L:ℕ) (B D:ℕ→ ℝ) (q m:ℕ):ℝ:=
  zb7 n m (B m) +
    ∑ i∈ Finset.range q,zb7 n m (B m) *
      zch.zdi (L + 1)
        (fun r=>max (zcO r (B r)) (D r * zb7 n (r + L) (B (r + L))))
        (fun r=>max (zcO r (B r)) (D r * zb7 n (r + L) (B (r + L))))
        i (m + (L + 1))
lemma zLe (n L:ℕ) (B D:ℕ→ ℝ)
    (hB: ∀ m,0≤ B m) (q m:ℕ):0≤ zoW n L B D q m:=by
  apply add_nonneg (zh2 _ _ (hB m))
  apply Finset.sum_nonneg
  intro i hi
  apply mul_nonneg (zh2 _ _ (hB m))
  exact zch.zoy
    (fun r=>(zhv _ (hB r)).trans (le_max_left _ _))
    (fun r=>(zhv _ (hB r)).trans (le_max_left _ _)) _ _
lemma ZIc (τ:ℝ) {n:ℕ} {G:Field n} {U:Set Base}
    (hG:ContDiff ℝ ∞ G) (h:zbD G U)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U) {s:ℝ≥0} {ε:ℝ} {p L:ℕ}
    (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1) (hε:0≤ ε)
    (hsmall:τ / s + ε / τ ^ p≤ 1)
    (B D:ℕ→ ℝ) (hB: ∀ m,0≤ B m) (hD: ∀ m,0≤ D m)
    (hc: ∀ m,zbX G U s (m + 1) (B m))
    (R:zah (F:=Ambient n) K→ₗ[ℝ] zah (F:=Fin 3→ ℂ) K)
    (hR: ∀ m Z,zal K s m (R Z)≤
      ε / τ ^ p * D m * zal K s (m + L) Z)
    (f:zah (F:=Fin 3→ ℂ) K) (q m:ℕ):
    zal K s m (zxd τ hG h K hKU R f q)≤
      zoW n L B D q m *
        zal K s (m + (q + 1) * (L + 1)) f:=by
  let A:=(zgl τ hG K).restrictScalars ℝ + R
  let S:=(zhw τ hG h K hKU 0).restrictScalars ℝ
  let κ:=fun r=>max (zcO r (B r)) (D r * zb7 n (r + L) (B (r + L)))
  let N:=fun r=>κ r * zal K s (r + (L + 1)) f
  have hη:0≤ τ / s + ε / τ ^ p:=
    add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  have hκ: ∀ r,0≤ κ r:=fun r=>(zhv _ (hB r)).trans (le_max_left _ _)
  have hd:=zAE τ hG h K hKU hτ hs hτs hs1 hε B D hB hD hc R hR
  have hS: ∀ r g,zal K s r (S g)≤
      zb7 n r (B r) * zal K s (r + (L + 1)) g:=by
    intro r g
    exact (zLf τ hG h K hKU hτ hs hτs hs1 (hB r) r (hc r) g).trans
      (mul_le_mul_of_nonneg_left (zfq s (by omega) g)
        (zh2 _ _ (hB r)))
  have hdev:=zch.zYr A S f (S f)
    (fun r=>zal K s r) (fun r=>zal K s r)
    (L + 1) κ N (fun r=>zb7 n r (B r)) hη hsmall hκ
    (fun r=>mul_nonneg (hκ r) (apply_nonneg _ _))
    (fun r=>zh2 _ _ (hB r)) hd hS (by
      intro r
      simpa only [A,S,N,κ,zch.defect,LinearMap.sub_apply,
        LinearMap.comp_apply,LinearMap.id_apply,mul_assoc] using hd r f) q m
  have hsum:=zW9 K s (L + 1) q m
    (fun r=>zb7 n r (B r)) κ κ
    (fun r=>zh2 _ _ (hB r)) hκ hκ f
  have hsum0:0≤ ∑ i∈ Finset.range q,zb7 n m (B m) *
      zch.zdi (L + 1) κ N i (m + (L + 1)):=by
    exact Finset.sum_nonneg fun i _=>mul_nonneg (zh2 _ _ (hB m))
      (zch.zoy hκ (fun r=>mul_nonneg (hκ r) (apply_nonneg _ _)) _ _)
  have hdev':zal K s m
      (zxd τ hG h K hKU R f q - S f)≤
      (∑ i∈ Finset.range q,zb7 n m (B m) *
        zch.zdi (L + 1) κ κ i (m + (L + 1))) *
        zal K s (m + (q + 1) * (L + 1)) f:=by
    exact hdev.trans ((mul_le_of_le_one_left hsum0 hsmall).trans hsum)
  have hinit:zal K s m (S f)≤
      zb7 n m (B m) * zal K s
        (m + (q + 1) * (L + 1)) f:=(hS m f).trans (mul_le_mul_of_nonneg_left
    (zfq s (by
      have hm:=Nat.mul_le_mul_right (L + 1) (show 1≤ q + 1 by omega)
      omega) f) (zh2 _ _ (hB m)))
  calc
    _=zal K s m
        ((zxd τ hG h K hKU R f q - S f) + S f):=by rw [sub_add_cancel]
    _≤ zal K s m (zxd τ hG h K hKU R f q - S f) +
        zal K s m (S f):=map_add_le_add _ _ _
    _≤ _:=add_le_add hdev' hinit
    _=_:=by dsimp only [zoW,κ]; ring
end SM
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
namespace Perturbation
open WE zae
variable {n:ℕ} {U:Set Base} {O:Set LowJet} {G:Base→ Space}
lemma ZmY
    (hO:IsOpen O) (hU:IsOpen U) (P:Fin 3→ Fin n→ Expression)
    (hP: ∀ k l,(P k l).zam O) (hG:ContDiff ℝ ∞ G)
    (hQ:Set.MapsTo (lowJet G) U O) (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (τ ε:ℝ)
    (e:OpenPartialHomeomorph SM.Base SM.Base)
    (he:ContDiffOn ℝ ∞ e e.source) (hi:ContDiffOn ℝ ∞ e.symm e.target)
    (hKe:(zad K:Set SM.Base) ⊆ e.source)
    (hphase: ∀ x∈ e.source,(e x).1=zaB φ x)
    (hFc:ContDiff ℝ ∞ ((G ∘ pI.symm) ∘ e.symm))
    (hM:SM.zbD (fun p=>RM.complexify
      (G (pI.symm (e.symm p)))) e.target)
    {s:ℝ≥0} (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1)
    (hε:0≤ ε) (hsmall:τ / s + ε / τ ^ zaK P≤ 1)
    (C D J:ℕ→ ℝ) (hC: ∀ m,0≤ C m) (hD: ∀ m,0≤ D m) (hJ: ∀ m,1≤ J m)
    (hcoords: ∀ m j,1≤ j→ j≤ m→ ∀ x∈ e.source,
      ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ J m)
    (hc: ∀ m,SM.zbX
      (fun p=>RM.complexify (G (pI.symm (e.symm p))))
      e.target s (m + 1) (C m))
    (hR: ∀ m Z,zal (zbv e (zad K) hKe) s m
      (zkR hO hU P hP hG hQ K hKU hφ τ ε e he hi hKe Z)≤
      ε / τ ^ zaK P * D m *
        zal (zbv e (zad K) hKe) s (m + zat P) Z)
    (f:zah (F:=zbg) (zad K)) (q:ℕ):
    let Kc:=zbv e (zad K) hKe
    let fc:=zkf e hi (zad K) hKe f
    let κ:=fun m=>max (SM.zcO m (C m))
      (D m * SM.zb7 4 (m + zat P) (C (m + zat P)))
    ∃ X:RM.RField 4,ContDiff ℝ ∞ X∧tsupport X ⊆ (zad K:Set SM.Base)∧
      ContDiffOn ℝ ∞ (fun y=>zcS e.symm y
        (zcU P ε G X (e.symm y) +
          zav.displacement τ (zaB φ) f (e.symm y))) e.target∧
      (∀ m,SR.WE.WB Set.univ τ m
        ((m.factorial:ℝ) * (2 ^ m * (SM.zoW 4 (zat P) C D q m *
          zal Kc s (m + (q + 1) * (zat P + 1)) fc)) * J m ^ m) X)∧
      (∀ m,WB e.target τ m
        (2 ^ m * ((τ / s + ε / τ ^ zaK P) ^ (q + 1) *
          zch.zdi (zat P + 1) κ
            (fun r=>κ r * zal Kc s (r + (zat P + 1)) fc) q m))
        (fun y=>zcS e.symm y
          (zcU P ε G X (e.symm y) +
            zav.displacement τ (zaB φ) f (e.symm y)))):=by
  let Kc:=zbv e (zad K) hKe
  let fc:=zkf e hi (zad K) hKe f
  let Fc:=(G ∘ pI.symm) ∘ e.symm
  let Gc:=fun p=>RM.complexify (Fc p)
  have hGc:ContDiff ℝ ∞ Gc:=(RM.zlQ 4).contDiff.comp hFc
  let R:=zkR hO hU P hP hG hQ K hKU hφ τ ε e he hi hKe
  let Z:=SM.zxd τ hGc hM Kc (zgG e (zad K) hKe) R (-fc) q
  let A:=(SM.zgl τ hGc Kc).restrictScalars ℝ + R
  let W:=A Z + fc
  let X:=zav.displacement τ (zaB φ) (zfi e he (zad K) hKe Z)
  have hx:=zR5 e he (zad K) hKe (zaB φ)
    (hφ.comp pI.symm.contDiff) τ Z
  have hid (y:SM.Base) (hy:y∈ e.target):
      zcS e.symm y (zcU P ε G X (e.symm y) +
        zav.displacement τ (zaB φ) f (e.symm y))=RM.realOsc τ W y:=by
    rw [map_add,Zb1 hO hU P hP hG hQ K hKU hφ τ ε e he hi hKe hphase Z hy,
      ZmP e hi (zad K) hKe (zaB φ) hphase τ f hy]
    change RM.realOsc τ _ y + RM.realOsc τ fc y=RM.realOsc τ W y
    rw [← RM.Zd5]
    rfl
  dsimp only
  refine ⟨X,hx.1,hx.2,?_,?_,?_⟩
  · exact (RM.zrD W.contDiff.contDiffOn τ).congr hid
  · intro m
    have hb:=SM.ZIc τ hGc hM Kc (zgG e (zad K) hKe)
      hτ hs hτs hs1 hε hsmall C D hC hD hc R hR (-fc) q m
    simp only [map_neg_eq_map] at hb
    exact zR3 e he (zad K) hKe (zaB φ) hphase
      hs hτ hτs (hτs.trans (show (s:ℝ)≤ 1 from hs1))
      (mul_nonneg (SM.zLe 4 (zat P) C D hC q m) (apply_nonneg _ _))
      (hJ m) (hcoords m) Z hb
  · intro m
    let κ:=fun r=>max (SM.zcO r (C r))
      (D r * SM.zb7 4 (r + zat P) (C (r + zat P)))
    let E:=(τ / s + ε / τ ^ zaK P) ^ (q + 1) *
      zch.zdi (zat P + 1) κ
        (fun r=>κ r * zal Kc s (r + (zat P + 1)) fc) q m
    have hr:=SM.ZIb τ hGc hM Kc (zgG e (zad K) hKe)
      hτ hs hτs hs1 hε C D hC hD hc R hR (-fc) q m
    have hb:zal Kc s m W≤ E:=by
      dsimp only at hr
      simp only [map_neg_eq_map,sub_neg_eq_add,mul_assoc] at hr
      rw [zch.zIl] at hr
      simpa only [W,Z,A,E,κ,pow_succ,mul_assoc] using hr
    have hE:0≤ E:=(apply_nonneg _ _).trans hb
    have hw:=RM.zvw isOpen_univ hτ hτs hE W.contDiff.contDiffOn
      ((zdl s m W).mono_const hb)
    apply (hw.zcr e.open_target).congr
    intro y hy
    exact hid y hy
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
lemma zJM {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    {X:RM.RField 4} {p:SM.Base} (hp:p ∉ tsupport X):
    zcU P ε G X p=0:=by
  have hx:X=ᶠ[nhds p] (fun _=>0):=notMem_tsupport_iff_eventuallyEq.mp hp
  have hc:(X ∘ pI)=ᶠ[nhds (pI.symm p)] (fun _=>0):=by
    apply hx.comp_tendsto
    simpa only [pI.apply_symm_apply] using
      (pI.continuous.continuousAt (x:=pI.symm p)).tendsto
  have hn:pI.symm p ∉ tsupport (X ∘ pI):=
    notMem_tsupport_iff_eventuallyEq.mpr hc
  have hm:RM.zbA (G ∘ pI.symm) X p=0:=by
    rw [RM.zsN hx,RM.zBd]
  funext k
  simp only [zcU,Pi.add_apply,hm,Pi.zero_apply,zero_add,
    zeY,linearized]
  apply Finset.sum_eq_zero
  intro l _
  rw [(P k l).zB0 G hn 0,mul_zero]
lemma Zrw {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) (G:Base→ Space) (X:RM.RField 4):
    tsupport (zcU P ε G X) ⊆ tsupport X:=by
  apply closure_minimal _ (isClosed_tsupport X)
  intro p hp
  by_contra hn
  exact hp (zJM P ε G hn)
lemma ZzH {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    {X:RM.RField 4} {f:SM.Tensor} {S:Set SM.Base}
    (hS:IsClosed S) (hX:tsupport X ⊆ S) (hf:tsupport f ⊆ S)
    (τ:ℝ) (φ:SM.Base→ ℝ):
    tsupport (fun p=>zcU P ε G X p + zav.displacement τ φ f p) ⊆ S:=by
  apply closure_minimal _ hS
  intro p hp
  by_contra hn
  apply hp
  change zcU P ε G X p + zav.displacement τ φ f p=0
  rw [zJM P ε G (fun hx=>hn (hX hx)),
    RM.znR τ φ (image_eq_zero_of_notMem_tsupport (fun hx=>hn (hf hx))),
    add_zero]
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
variable {n:ℕ} {U:Set Base} {O:Set LowJet} {G:Base→ Space}
lemma ZzY
    (hO:IsOpen O) (hU:IsOpen U) (P:Fin 3→ Fin n→ Expression)
    (hP: ∀ k l,(P k l).zam O) (hG:ContDiff ℝ ∞ G)
    (hQ:Set.MapsTo (lowJet G) U O) (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (τ ε:ℝ)
    (e:OpenPartialHomeomorph SM.Base SM.Base)
    (he:ContDiffOn ℝ ∞ e e.source) (hi:ContDiffOn ℝ ∞ e.symm e.target)
    (hKe:(zad K:Set SM.Base) ⊆ e.source)
    (hphase: ∀ x∈ e.source,(e x).1=zaB φ x)
    (hFc:ContDiff ℝ ∞ ((G ∘ pI.symm) ∘ e.symm))
    (hM:SM.zbD (fun p=>RM.complexify
      (G (pI.symm (e.symm p)))) e.target)
    {s:ℝ≥0} (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1)
    (hε:0≤ ε) (hsmall:τ / s + ε / τ ^ zaK P≤ 1)
    (C D J:ℕ→ ℝ) (hC: ∀ m,0≤ C m) (hD: ∀ m,0≤ D m) (hJ: ∀ m,1≤ J m)
    (hcoords: ∀ m j,1≤ j→ j≤ m→ ∀ x∈ e.source,
      ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ J m)
    (hc: ∀ m,SM.zbX
      (fun p=>RM.complexify (G (pI.symm (e.symm p))))
      e.target s (m + 1) (C m))
    (hR: ∀ m Z,zal (zbv e (zad K) hKe) s m
      (zkR hO hU P hP hG hQ K hKU hφ τ ε e he hi hKe Z)≤
      ε / τ ^ zaK P * D m *
        zal (zbv e (zad K) hKe) s (m + zat P) Z)
    (f:zah (F:=zbg) (zad K)) (q:ℕ):
    let Kc:=zbv e (zad K) hKe
    let fc:=zkf e hi (zad K) hKe f
    let κ:=fun m=>max (SM.zcO m (C m))
      (D m * SM.zb7 4 (m + zat P) (C (m + zat P)))
    ∃ X:RM.RField 4,ContDiff ℝ ∞ X∧tsupport X ⊆ (zad K:Set SM.Base)∧
      (∀ m,SR.WE.WB Set.univ τ m
        ((m.factorial:ℝ) * (2 ^ m * (SM.zoW 4 (zat P) C D q m *
          zal Kc s (m + (q + 1) * (zat P + 1)) fc)) * J m ^ m) X)∧
      (∀ m,SR.WE.WB Set.univ τ m
        (zd6 m (J m) (J (m + 1)) *
          (2 ^ m * ((τ / s + ε / τ ^ zaK P) ^ (q + 1) *
            zch.zdi (zat P + 1) κ
              (fun r=>κ r * zal Kc s (r + (zat P + 1)) fc) q m)))
        (fun x=>zcU P ε G X x + zav.displacement τ (zaB φ) f x)):=by
  obtain ⟨X,hX,hsp,hsm,hsize,hres⟩:=ZmY hO hU P hP hG hQ K hKU hφ τ ε e he hi hKe
    hphase hFc hM hτ hs hτs hs1 hε hsmall C D J hC hD hJ hcoords hc hR f q
  dsimp only
  refine ⟨X,hX,hsp,hsize,?_⟩
  intro m
  let Kc:=zbv e (zad K) hKe
  let fc:=zkf e hi (zad K) hKe f
  let κ:=fun r=>max (SM.zcO r (C r))
    (D r * SM.zb7 4 (r + zat P) (C (r + zat P)))
  have hκ (r:ℕ):0≤ κ r:=(SM.zhv r (hC r)).trans (le_max_left _ _)
  have hη:0≤ τ / s + ε / τ ^ zaK P:=
    add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  have herror:0≤ 2 ^ m * ((τ / s + ε / τ ^ zaK P) ^ (q + 1) *
      zch.zdi (zat P + 1) κ
        (fun r=>κ r * zal Kc s (r + (zat P + 1)) fc) q m):=
    mul_nonneg (by positivity) (mul_nonneg (pow_nonneg hη _)
      (zch.zoy hκ (fun r=>mul_nonneg (hκ r) (apply_nonneg _ _)) q m))
  have hsupp:=(ZzH P ε G (zad K).isCompact.isClosed hsp
    f.tsupport_subset τ (zaB φ)).trans hKe
  have hτ1:τ≤ 1:=hτs.trans (show (s:ℝ)≤ 1 from hs1)
  have hfield:=RM.zvt e.open_source he hτ.le hτ1
    (zero_le_one.trans (hJ (m + 1))) (hcoords (m + 1))
  exact Zjf e he hi hsupp hτ hτ1 herror (hJ m)
    (zero_le_one.trans (hJ (m + 1))) (hcoords m) hfield hsm (hres m)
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
namespace zau
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {s:ℝ≥0}
    (c:zau P ε G hG φ K τ s)
public def norm (f:zah (F:=zbg) (zad K)) (m:ℕ):ℝ:=
  zal (zbv c.e (zad K) c.supportChart) s m
    (zkf c.e c.smoothInverse (zad K) c.supportChart f)
public def κ (m:ℕ):ℝ:=max (SM.zcO m (c.C m))
  (c.D m * SM.zb7 4 (m + zat P) (c.C (m + zat P)))
public def size (f:zah (F:=zbg) (zad K)) (q m:ℕ):ℝ:=
  (m.factorial:ℝ) * (2 ^ m * (SM.zoW 4 (zat P) c.C c.D q m *
    c.norm f (m + (q + 1) * (zat P + 1)))) * c.J m ^ m
public def residual (f:zah (F:=zbg) (zad K)) (q m:ℕ):ℝ:=
  zd6 m (c.J m) (c.J (m + 1)) *
    (2 ^ m * ((τ / s + ε / τ ^ zaK P) ^ (q + 1) *
      zch.zdi (zat P + 1) c.κ
        (fun r=>c.κ r * c.norm f (r + (zat P + 1))) q m))
lemma Zw6 (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1)
    (hε:0≤ ε) (hsmall:τ / s + ε / τ ^ zaK P≤ 1)
    (f:zah (F:=zbg) (zad K)) (q:ℕ):
    ∃ X:RM.RField 4,ContDiff ℝ ∞ X∧tsupport X ⊆ (zad K:Set SM.Base)∧
      (∀ m,SR.WE.WB Set.univ τ m (c.size f q m) X)∧
      (∀ m,SR.WE.WB Set.univ τ m (c.residual f q m)
        (fun x=>zcU P ε G X x + zav.displacement τ (zaB φ) f x)):=by
  exact ZzY c.openO c.openU P c.smoothP hG c.mapsG K c.supportU
    c.smoothPhase τ ε c.e c.smoothForward c.smoothInverse c.supportChart c.phase c.smoothMap c.domain
    hτ hs hτs hs1 hε hsmall c.C c.D c.J c.nonnegC c.nonnegD c.oneLEJ c.coordinates c.coefficients c.polynomial f q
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
namespace zau
open WE RM
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {s:ℝ≥0}
    (c:zau P ε G hG φ K τ s)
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
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
namespace Perturbation
open WE RM
variable {n:ℕ} {U:Set Base} {O Q:Set LowJet}
variable {F:RField 4} {V:Set SM.Base}
public def zjL (P:Fin n→ Expression) (δ τ ε:ℝ) (G:Base→ Space)
    (hF:ContDiff ℝ ∞ F) (h:zb6 F V)
    (K:Compacts Base) (hKV:(zad K:Set SM.Base) ⊆ V)
    (R:zah (F:=SM.Ambient 4) (zad K)→ₗ[ℝ]
      zah (F:=Fin 3→ ℂ) (zad K))
    (q:ℕ) (b:zah (F:=ℝ) (zad K)) (v w:SM.Base) (x:Base):ℝ:=
  zh4 δ τ hF h (zad K) hKV R q b v w (pI x) +
    zfo P δ ε G zqb (zjP δ τ hF h K hKV R q b) τ 0 x
end Perturbation
end JP
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace SR
variable {M V:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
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
lemma zYA {F U V':M→ V} {p:M}
    (hF:MDifferentiableAt pM 𝓘(ℝ,V) F p)
    (hU:MDifferentiableAt pM 𝓘(ℝ,V) U p)
    (hV:MDifferentiableAt pM 𝓘(ℝ,V) V' p)
    (v w:TangentSpace pM p) (T:ℝ):
    zcy (F+(U+V')) p v w - zcy F p v w - T=
      zg3 F U p v w + zg3 F V' p v w +
      (zcy U p v w - T) + zg3 U V' p v w +
      zcy V' p v w:=by
  unfold zcy zg3
  rw [zPi hF (hU.add hV),zPi hU hV]
  simp only [add_apply,inner_add_left,inner_add_right]
  ring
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
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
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
lemma zKJ (f:A.centers→ SM.Base→ RM.RVec 4):
    sC.symm ∘ A.zff f=
      A.zff (fun i=>sC.symm ∘ f i):=by
  funext p
  simp only [zff,Function.comp_apply,Finset.sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hp:p∈ (chart (i:M)).source
  · simp only [restore,indicator_of_mem hp,Function.comp_apply,map_smul]
  · simp only [restore,indicator_of_notMem hp,map_zero]
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
lemma Zvi (F U:SM.Base→ Space)
    {y:SM.Base} (hF:DifferentiableAt ℝ F y) (hU:DifferentiableAt ℝ U y)
    (v w:SM.Base):
    zae.evaluate (RM.zbA (sC ∘ F) (sC ∘ U) y) v w=
      inner ℝ (fderiv ℝ F y v) (fderiv ℝ U y w) +
        inner ℝ (fderiv ℝ U y v) (fderiv ℝ F y w):=by
  rw [RM.zWk]
  simp only [RM.zgR,SM.zaa]
  rw [(sC.hasFDerivAt.comp y hF.hasFDerivAt).fderiv,
    (sC.hasFDerivAt.comp y hU.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  change sC (fderiv ℝ F y v) ⬝ᵥ sC (fderiv ℝ U y w) +
    sC (fderiv ℝ F y w) ⬝ᵥ sC (fderiv ℝ U y v)=_
  rw [zeQ,zeQ]
  congr 1
  exact real_inner_comm _ _
namespace FS
open JP JP.Perturbation
local instance XCR:NormedAddCommGroup TF:=inferInstance
local instance XCS:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XCP: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZeN (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (f:SM.Base→ Space)
    (hf:ContDiff ℝ ∞ f)
    (hsp:tsupport f ⊆ (zad (A.zan i):Set SM.Base)):
    zbN F (restore (i:M) (A.outer i) (f ∘ pI))=
      A.zaL A.zap i (fun y=>zaU
        (RM.zbA (sC ∘ A.zab i F)
          (sC ∘ f) (pI y))):=by
  funext p
  ext v w
  by_cases hp:p∈ (chart (i:M)).source
  · rw [zLZ,A.zoq i _ hp,zlY]
    have hd:=A.zFH i hp
    have hv:=congrArg (fun L=>L v) hd
    have hw:=congrArg (fun L=>L w) hd
    change pI (zbB (chart (i:M)) p v)=_ at hv
    change pI (zbB (chart (i:M)) p w)=_ at hw
    simp only [ContinuousLinearMap.comp_apply] at hv hw
    change pI.toContinuousLinearEquiv.toContinuousLinearMap
      (zbB (chart (i:M)) p v)=_ at hv
    change pI.toContinuousLinearEquiv.toContinuousLinearMap
      (zbB (chart (i:M)) p w)=_ at hw
    rw [Zvi _ _
      ((A.zbl i hF).differentiable (by simp) _) (hf.differentiable (by simp) _)]
    have hu:=A.ZeK i f hsp hp (hf.differentiable (by simp) _)
    change zbB (restore (i:M) (A.outer i) (f ∘ pI)) p=
      (fderiv ℝ f (pI (chart (i:M) p))).comp
        (pI.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (zbB (chart (i:M)) p)) at hu
    unfold zg3
    rw [hu]
    by_cases hs:p∈ tsupport (A.weight i)
    · rw [A.zB3 i hF hs,A.outer_one i p hs,one_mul]
      simp only [ContinuousLinearMap.comp_apply,hv,hw]
      rfl
    · have hn:pI (chart (i:M) p) ∉ tsupport f:=by
        intro hh
        exact hs (A.zw0 i hp (hsp hh))
      rw [fderiv_of_notMem_tsupport ℝ hn]
      simp only [ContinuousLinearMap.zero_comp,zero_apply,inner_zero_left,inner_zero_right,add_zero,mul_zero]
  · have hs:p ∉ tsupport (A.weight i):=fun h=>hp (A.weight_support i h)
    have hu:=zGY
      (restore (i:M) (A.outer i) (f ∘ pI))
      (fun h=>hs (A.zqN i f hsp h))
    have ho:A.outer i p=0:=image_eq_zero_of_notMem_tsupport
      (fun h=>hp (A.outer_support i h))
    simp only [zLZ,zg3,hu,zero_apply,inner_zero_left,
      inner_zero_right,add_zero,zaL,ho,zero_smul]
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
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZW9 {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (f:A.centers→ SM.Base→ Space) (hf: ∀ i,ContDiff ℝ ∞ (f i))
    (hsp: ∀ i,tsupport (f i) ⊆ (zad (A.zan i):Set SM.Base)):
    zbN F (A.zff f)=
      A.zba (fun i=>RM.zbA
        (sC ∘ A.zab i F) (sC ∘ f i)):=by
  unfold zff
  rw [zZD F
    (fun i:A.centers=>restore (i:M) (A.outer i) (f i ∘ pI))
    (fun i=>ze2 (i:M) (A.outer_smooth i) (A.outer_support i)
      ((hf i).comp pI.contDiff))]
  funext p
  apply Finset.sum_congr rfl
  intro i _
  exact congrFun (A.ZeN i hF (f i) (hf i) (hsp i)) p
lemma zD4 {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (f:A.centers→ SM.Base→ RM.RVec 4) (hf: ∀ i,ContDiff ℝ ∞ (f i))
    (hsp: ∀ i,tsupport (f i) ⊆ (zad (A.zan i):Set SM.Base)):
    zbN F (sC.symm ∘ A.zff f)=
      A.zba (fun i=>RM.zbA
        (sC ∘ A.zab i F) (f i)):=by
  rw [A.zKJ]
  have hh:=A.ZW9 hF (fun i=>sC.symm ∘ f i)
    (fun i=>sC.symm.contDiff.comp (hf i))
    (fun i=>(tsupport_comp_subset (g:=sC.symm) (map_zero _) (f i)).trans (hsp i))
  have he (i:A.centers):sC ∘ (sC.symm ∘ f i)=f i:=by
    funext x
    simp only [Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply]
  simpa only [he] using hh
lemma zEq (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (F:M→ Space),ContMDiff pM sM ∞ F→
      ∀ (f:A.centers→ SM.Base→ RM.RVec 4),
      (∀ i,ContDiff ℝ ∞ (f i))→
      (∀ i,tsupport (f i) ⊆ (zad (A.zan i):Set SM.Base))→
      ∀ (T:A.centers→ SM.Base→ Tensor),(∀ i,ContDiff ℝ ∞ (T i))→
      ∀ s C:ℝ,0 < s→ s≤ 1→ 0≤ C→
      (∀ i,WE.WB univ s m C
        (RM.zbA (sC ∘ A.zab i F) (f i) + T i))→
      A.TW s m (D*C)
        (zbN F (sC.symm ∘ A.zff f) + A.zba T):=by
  obtain ⟨D,hD,hd⟩:=A.zk3 m
  refine ⟨D,hD,?_⟩
  intro F hF f hf hsp T hT s C hs hs1 hC hb
  rw [A.zD4 hF f hf hsp,← A.zh9]
  apply hd _ s C hs hs1 hC _ hb
  intro i
  apply ContDiff.add _ (hT i)
  exact contDiffOn_univ.mp (RM.zgJ isOpen_univ
    (sC.contDiff.comp (A.zbl i hF)).contDiffOn (hf i).contDiffOn)
end SmoothingAtlas
end FS
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace Perturbation
lemma zUm {n:ℕ} (P:Fin 3→ Fin n→ Expression) (ε:ℝ)
    (G:Base→ Space) {X Y:RM.RField 4}
    (hX:ContDiff ℝ ∞ X) (hY:ContDiff ℝ ∞ Y):
    zcU P ε G (X + Y)=
      zcU P ε G X + zcU P ε G Y:=by
  have ha:X + Y=(fun x=>X x + Y x):=rfl
  have hc:(X + Y) ∘ pI=
      (fun x=>(X ∘ pI) x + (Y ∘ pI) x):=rfl
  funext p k
  simp only [zcU,Pi.add_apply,zeY,
    RM.zme]
  rw [hc,zZJ _ ε G (hX.comp pI.contDiff)
    (hY.comp pI.contDiff),ha,
    RM.zN3 (hX.differentiable (by simp) p) (hY.differentiable (by simp) p)]
  ring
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
lemma Zrx {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) (G:Base→ Space):
    zcU P ε G 0=0:=by
  funext p
  exact zJM P ε G (by simp)
lemma ztK {n:ℕ} {ι:Type*}
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (a:Finset ι) (X:ι→ RM.RField 4) (hX: ∀ i,ContDiff ℝ ∞ (X i)):
    zcU P ε G (fun p=> ∑ i∈ a,X i p)=
      fun p=> ∑ i∈ a,zcU P ε G (X i) p:=by
  classical
  induction a using Finset.induction_on with
  | empty=>
    simp only [Finset.sum_empty]
    change zcU P ε G 0=0
    exact Zrx P ε G
  | @insert i a hi ih=>
    have hs:ContDiff ℝ ∞ (fun p=> ∑ j∈ a,X j p):=ContDiff.sum fun j _=>hX j
    simp only [Finset.sum_insert hi]
    change zcU P ε G (X i + fun p=> ∑ j∈ a,X j p)=_
    rw [zUm P ε G (hX i) hs,ih]
    rfl
lemma ztJ {n:ℕ} {O:Set LowJet} {U:Set Base}
    (hO:IsOpen O) (hU:IsOpen U) (P:Fin 3→ Fin n→ Expression)
    (hP: ∀ k l,(P k l).zam O) {G:Base→ Space}
    (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) U O)
    (K:Compacts Base) (hKU:(K:Set Base) ⊆ U)
    {X:RM.RField 4} (hX:ContDiff ℝ ∞ X)
    (hXs:tsupport X ⊆ (zad K:Set SM.Base)) (ε:ℝ):
    ContDiff ℝ ∞ (zcU P ε G X):=by
  let Xs:zah (F:=Fin 4→ ℝ) (zad K):=
    ContDiffMapSupportedIn.of_support_subset hX (subset_closure.trans hXs)
  let Xp:=Zdu pI K Xs
  have hp:ContDiff ℝ ∞ (zeY P ε G X 0):=by
    apply contDiff_pi.mpr
    intro k
    have hs:ContDiff ℝ ∞ (fun x=> ∑ l,ε ^ (l.val + 1) * (P k l).variation G Xp (x,0)):=
      ContDiff.sum (s:=Finset.univ) (fun l _=>
      contDiff_const.mul ((P k l).Ziy hO hU K.isCompact.isClosed hKU
        (hP k l) hG Xp.contDiff hQ Xp.tsupport_subset 0))
    exact hs.comp pI.symm.contDiff
  exact (contDiffOn_univ.mp (RM.zgJ isOpen_univ
    (hG.comp pI.symm.contDiff).contDiffOn hX.contDiffOn)).add hp
end Perturbation
end JP
end SR
end
section
open TopologicalSpace
open scoped ContDiff BigOperators NNReal
namespace SR
namespace JP
namespace Perturbation
open WE zae
lemma zt3 {n:ℕ} {ι:Type*} [Fintype ι]
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) {G:Base→ Space}
    (hG:ContDiff ℝ ∞ G) (φ:ι→ Base→ ℝ) (K:ι→ Compacts Base)
    {τ:ℝ} {s:ℝ≥0} (c: ∀ i,zau P ε G hG (φ i) (K i) τ s)
    (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1)
    (hε:0≤ ε) (hsmall:τ / s + ε / τ ^ zaK P≤ 1)
    (f: ∀ i,zah (F:=zbg) (zad (K i))) (q:ℕ):
    ∃ X:RM.RField 4,ContDiff ℝ ∞ X∧
      tsupport X ⊆ ⋃ i,(zad (K i):Set SM.Base)∧
      (∀ m,SR.WE.WB Set.univ τ m (∑ i,(c i).size (f i) q m) X)∧
      (∀ m,SR.WE.WB Set.univ τ m (∑ i,(c i).residual (f i) q m)
        (fun x=>zcU P ε G X x +
          ∑ i,zav.displacement τ (zaB (φ i)) (f i) x)):=by
  classical
  choose X hsm hsp hb hr using fun i=>(c i).Zw6 hτ hs hτs hs1 hε hsmall (f i) q
  refine ⟨(fun p=> ∑ i,X i p),ContDiff.sum (fun i _=>hsm i),?_,?_,?_⟩
  · apply closure_minimal _ (isClosed_iUnion_of_finite fun i=>(zad (K i)).isCompact.isClosed)
    intro p hp
    by_contra hn
    apply hp
    apply Finset.sum_eq_zero
    intro i _
    exact image_eq_zero_of_notMem_tsupport (fun hx=>hn (Set.mem_iUnion.mpr ⟨i,hsp i hx⟩))
  · intro m
    exact WB.finset_sum isOpen_univ.uniqueDiffOn hτ.le Finset.univ _ _
      (fun i _=>(hsm i).contDiffOn) (fun i _=>hb i m)
  · intro m
    have he:(fun x=>zcU P ε G (fun p=> ∑ i,X i p) x +
        ∑ i,zav.displacement τ (zaB (φ i)) (f i) x)=
        (fun x=> ∑ i,(zcU P ε G (X i) x +
          zav.displacement τ (zaB (φ i)) (f i) x)):=by
      rw [ztK P ε G Finset.univ X hsm]
      funext x
      exact Finset.sum_add_distrib.symm
    rw [he]
    apply WB.finset_sum isOpen_univ.uniqueDiffOn hτ.le Finset.univ _ _
      (fun i _=> ?_) (fun i _=>hr i m)
    exact ((ztJ (c i).openO (c i).openU P (c i).smoothP hG
      (c i).mapsG (K i) (c i).supportU (hsm i) (hsp i) ε).add
      (contDiffOn_univ.mp (RM.zjq
        (((c i).smoothPhase.comp pI.symm.contDiff).contDiffOn)
        (f i).contDiff.contDiffOn τ))).contDiffOn
end Perturbation
end JP
end SR
end
section
open scoped NNReal ContDiff
namespace SR
namespace JP
namespace Perturbation
namespace zau
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:TopologicalSpace.Compacts Base} {s:ℝ≥0}
    (c:zau P ε G hG φ K τ s)
public def za0 (q m:ℕ):ℕ:=m + (q + 1) * (zat P + 1)
public def zfO (q m:ℕ):ℝ:=
  (m.factorial:ℝ) * 2 ^ m * SM.zoW 4 (zat P) c.C c.D q m * c.J m ^ m
public def zjE (q m:ℕ):ℝ:=
  zd6 m (c.J m) (c.J (m + 1)) * 2 ^ m *
    zch.zdi (zat P + 1) c.κ c.κ q m
lemma zsV (q m:ℕ):0≤ c.zfO q m:=by
  have hj:0≤ c.J m:=zero_le_one.trans (c.oneLEJ m)
  exact mul_nonneg (mul_nonneg (by positivity)
    (SM.zLe 4 (zat P) c.C c.D c.nonnegC q m)) (pow_nonneg hj _)
lemma zQM (m:ℕ):0≤ c.κ m:=
  (SM.zhv m (c.nonnegC m)).trans (le_max_left _ _)
lemma zBr (q m:ℕ):0≤ c.zjE q m:=by
  exact mul_nonneg (mul_nonneg (zjc m
    (zero_le_one.trans (c.oneLEJ m)) (zero_le_one.trans (c.oneLEJ (m + 1)))) (by positivity))
    (zch.zoy c.zQM c.zQM q m)
lemma zxM (f:zah (F:=zae.zbg) (zad K)) (q m:ℕ):
    c.size f q m=c.zfO q m * c.norm f (za0 (P:=P) q m):=by
  unfold size zfO za0
  ring
lemma zxA (f:zah (F:=zae.zbg) (zad K)) (q m:ℕ):
    c.residual f q m=(τ / s + ε / τ ^ zaK P) ^ (q + 1) *
      c.zjE q m * c.norm f (za0 (P:=P) q m):=by
  unfold residual zjE za0
  rw [zch.zIm]
  ring
end zau
end Perturbation
end JP
end SR
end
section
open scoped ContDiff NNReal
namespace SR
namespace JP
namespace Perturbation
open zae
lemma zpW {n:ℕ} (P:Fin 3→ Fin n→ Expression)
    (G:Base→ Space) (X:RM.RField 4):
    zcU P 0 G X=
      RM.zbA (G ∘ pI.symm) X:=by
  funext x k
  simp [zcU,zeY,linearized]
end Perturbation
end JP
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace zai
open SM
lemma Zxi (e:OpenPartialHomeomorph Base Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiffOn ℝ ∞ e.symm e.target)
    {p:Base} (hp:p∈ e.source):
    ∃ d:OpenPartialHomeomorph Base Base,p∈ d.source∧
      (d:Base→ Base)=e∧d.source ⊆ e.source∧d.target ⊆ e.target∧
      ContDiff ℝ ∞ d∧ContDiff ℝ ∞ d.symm:=by
  obtain ⟨B,hB,_,_,hEq⟩:=znl e.open_target hi.contMDiffOn (e.map_source hp)
  have hN:{y:Base | B y=e.symm y} ∩ e.target∈ 𝓝 (e p):=
    inter_mem hEq (e.open_target.mem_nhds (e.map_source hp))
  obtain ⟨V,hV,hVo,hVp⟩:=mem_nhds_iff.mp hN
  have hvEq {y:Base} (hy:y∈ V):B y=e.symm y:=(hV hy).1
  let d:OpenPartialHomeomorph Base Base:={
    toFun:=e
    invFun:=B
    source:=e.source ∩ e ⁻¹' V
    target:=e.target ∩ V
    map_source':=fun x hx=>⟨e.map_source hx.1,hx.2⟩
    map_target':=by
      intro y hy
      rw [hvEq hy.2]
      refine ⟨e.map_target hy.1,?_⟩
      change e (e.symm y)∈ V
      simpa only [e.right_inv hy.1] using hy.2
    left_inv':=by
      intro x hx
      rw [hvEq hx.2]
      exact e.left_inv hx.1
    right_inv':=by
      intro y hy
      rw [hvEq hy.2]
      exact e.right_inv hy.1
    open_source:=e.open_source.inter (hVo.preimage he.continuous)
    open_target:=e.open_target.inter hVo
    continuousOn_toFun:=he.continuous.continuousOn
    continuousOn_invFun:=hB.contDiff.continuous.continuousOn
  }
  exact ⟨d,⟨hp,hVp⟩,rfl,fun _ h=>h.1,fun _ h=>h.1,he,hB.contDiff⟩
lemma zWt {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    {p:Base} (hp:zaz φ p≠ 0):
    ∃ e:OpenPartialHomeomorph Base Base,p∈ e.source∧
      (∀ x,(e x).1=φ x)∧ContDiff ℝ ∞ e∧ContDiff ℝ ∞ e.symm:=by
  obtain ⟨e,hep,hphase,he,hi⟩:=zKZ hφ hp
  obtain ⟨d,hdp,hde,_,_,hd,hdi⟩:=Zxi e he hi hep
  exact ⟨d,hdp,fun x=>by rw [hde]; exact hphase x,hd,hdi⟩
end zai
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace zai
open SM RM
lemma zNa {φ:Base→ ℝ} {f:Base→ Base}
    (hφ:ContDiff ℝ ∞ φ) (hf:ContDiff ℝ ∞ f) (p:Base):
    zaz (φ ∘ f) p=zc6 (fderiv ℝ f p) (zaz φ (f p)):=by
  unfold zaz
  rw [fderiv_comp p (hφ.differentiable (by simp) _) (hf.differentiable (by simp) _)]
  change ((fderiv ℝ φ (f p)) ((fderiv ℝ f p) dx),
    (fderiv ℝ φ (f p)) ((fderiv ℝ f p) dy))=_
  conv_lhs=>rw [← zuJ φ (f p)]
  rfl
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
lemma zY3 {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    (e:OpenPartialHomeomorph Base Base) (hi:ContDiff ℝ ∞ e.symm)
    (hphase: ∀ x,(e x).1=φ x) {y:Base} (hy:y∈ e.target):
    zc6 (fderiv ℝ e.symm y) (zaz φ (e.symm y))=dx:=by
  have hh:φ ∘ e.symm=ᶠ[𝓝 y] Prod.fst:=by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    change φ (e.symm z)=z.1
    rw [← hphase,e.right_inv hz]
  rw [← zNa hφ hi]
  unfold zaz
  rw [hh.fderiv_eq,fderiv_fst]
  rfl
lemma zN7 {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    (e:OpenPartialHomeomorph Base Base) (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    (hphase: ∀ x,(e x).1=φ x)
    (hImm: ∀ x∈ e.source,Function.Injective (fderiv ℝ F x))
    (hgood: ∀ x∈ e.source,Good (zak F x) (zaz φ x)):
    zb6 (F ∘ e.symm) e.target:=by
  refine ⟨e.open_target,?_,?_⟩
  · intro y hy
    apply zfX
    rw [fderiv_comp y (hF.differentiable (by simp) _) (hi.differentiable (by simp) _)]
    exact (hImm _ (e.map_target hy)).comp (zsd e he hi hy)
  · intro y hy
    have hD:=zfX (fderiv ℝ F (e.symm y)) (hImm _ (e.map_target hy))
    have hdet:zbJ (fderiv ℝ e.symm y)≠ 0:=
      zkz e.open_target e.open_source
        hi.contDiffOn he.contDiffOn (fun _ hz=>e.map_target hz) (fun z hz=>e.right_inv hz) hy
    have hq:=zNn hF hi (zaz φ (e.symm y)) y hD hdet
    rw [zY3 hφ e hi hphase hy] at hq
    have hn:zaF (zak (F ∘ e.symm) y) dy≠ 0:=by
      simp only [dx,neg_zero] at hq
      change zaF (zak (F ∘ e.symm) y) (0,1)≠ 0
      rw [hq]
      exact smul_ne_zero (pow_ne_zero 2 hdet) (hgood _ (e.map_target hy)).2
    change zaf (F ∘ e.symm) dy dy y≠ 0
    rw [zsP (hF.comp hi)]
    exact hn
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
lemma ZW3 (i:A.centers) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (F:M→ V) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContMDiff pM 𝓘(ℝ,V) ∞ F→
      A.za1 1 m s C F→ ∀ v:SM.Base,‖v‖ ≤ 1→
      WE.WB univ s m (D*C) (SM.zaa v (A.zab i F)):=by
  obtain ⟨D,hD,hd⟩:=A.zpx (V:=V) i 1 m
  refine ⟨D,hD,?_⟩
  intro F s C hs hs1 hC hF hb v hv
  exact zFP (A.zbl i hF) hs (mul_nonneg hD hC)
    (fun j hj=>hd F s C hs hs1 hC hF hb j (by omega)) v hv
end SmoothingAtlas
end FS
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
open SR.SM SR.zae SR.WE
open SR.zdV Set Filter
public structure zd8 {n:ℕ} {F:RField n} {φ:Base→ ℝ} {S:Set Base}
    (c:zgg F φ S) (τ s:ℝ) (q m:ℕ) where
  K:ℝ
  J:ℝ
  D:ℝ
  E:ℝ
  T:ℝ
  nonnegK:0≤ K
  oneLEJ:1≤ J
  nonnegD:0≤ D
  oneLEE:1≤ E
  nonnegT:0≤ T
  coefficients:zbX (fun p=>complexify (F (c.e p)))
    c.V s (m + q + 1) K
  coordinate: ∀ j,1≤ j→ j≤ m→ ∀ p∈ c.U,
    ‖iteratedFDerivWithin ℝ j c.χ c.U p‖ ≤ J
  coordinateDerivative: ∀ v,‖v‖ ≤ 1→ WB c.U τ m D (zaa v c.χ)
  inverseCoordinate: ∀ j,1≤ j→ j≤ m + q + 1→ ∀ p∈ c.V,
    ‖iteratedFDerivWithin ℝ j c.e c.V p‖ ≤ E
  inverseDerivative: ∀ v,‖v‖ ≤ 1→ WB c.V s (m + q + 1) T (zaa v c.e)
public def zd8.zt5 {n:ℕ} {F:RField n} {φ:Base→ ℝ} {S:Set Base}
    {c:zgg F φ S} {τ s:ℝ} {q m:ℕ}
    (b:zd8 c τ s q m):ℝ:=
  4 * (2 ^ (m + q + 1) * (2 ^ (m + q + 1) *
    ((m + q + 1).factorial:ℝ) * b.E ^ (m + q + 1) * b.T) * b.T)
lemma zd8.zLg {n:ℕ} {F:RField n}
    {φ:Base→ ℝ} {S:Set Base} {c:zgg F φ S} {τ s:ℝ} {q m:ℕ}
    (b:zd8 c τ s q m):0≤ b.zt5:=by
  have he:=zero_le_one.trans b.oneLEE
  have ht:=b.nonnegT
  unfold zd8.zt5
  positivity
end RM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
open SR.SM SR.zae SR.WE
open Set
public def zd8.zfO {n:ℕ} {F:RField n} {φ:Base→ ℝ} {S:Set Base}
    {c:zgg F φ S} {τ s:ℝ} {q m:ℕ}
    (b:zd8 c τ s q m):ℝ:=
  (m.factorial:ℝ) * (2 ^ m * (zll n m b.K q * b.zt5)) * b.J ^ m
lemma zd8.zsV {n:ℕ} {F:RField n}
    {φ:Base→ ℝ} {S:Set Base} {c:zgg F φ S} {τ s:ℝ} {q m:ℕ}
    (b:zd8 c τ s q m):0≤ b.zfO:=by
  have hc:=zzI n m q b.nonnegK
  have hj:=zero_le_one.trans b.oneLEJ
  have hf:=b.zLg
  unfold zd8.zfO
  positivity
end RM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
open SR.SM SR.zae SR.WE
open Set
open SR.zav (zew displacement)
lemma zJE {n:ℕ} {ι:Type*} [Fintype ι] [DecidableEq ι]
    {φ:ι→ Base→ ℝ} {Z:ι→ Field n} (hφ: ∀ i,ContDiff ℝ ∞ (φ i))
    (hZ: ∀ i,ContDiff ℝ ∞ (Z i)) (τ:ℝ):ContDiff ℝ ∞ (zgO τ φ Z):=by
  rw [zAo]
  exact ContDiff.sum fun l _=>
    contDiffOn_univ.mp (zjq ((zNW hφ) l).contDiffOn
      ((zqH hφ hZ τ) l).contDiffOn τ)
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
open zae RM WE
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {s:ℝ≥0} (c:zau P ε G hG φ K τ s)
lemma zJ1 (δ:ℝ) (q:ℕ)
    (b:zah (F:=ℝ) c.zbG):
    zcM (c.zed δ q b)=
      (zfi c.e c.smoothForward (zad K) c.supportChart (c.zc1 δ q b):
        SM.Field 4):=by
  funext x
  change (zfi c.e c.smoothForward (zad K) c.supportChart (c.zc1 δ q b))
    (pI (pI.symm x))=_
  rw [pI.apply_symm_apply]
public def zl0 (δ:ℝ) (q:ℕ) (b:zah (F:=ℝ) c.zbG):RField 4:=
  zav.displacement τ (zaB φ) (zcM (c.zed δ q b))
lemma zXA (δ:ℝ) (q:ℕ)
    (b:zah (F:=ℝ) c.zbG):
    ContDiff ℝ ∞ (c.zl0 δ q b)∧
      tsupport (c.zl0 δ q b) ⊆ (zad K:Set SM.Base):=by
  unfold zl0
  rw [c.zJ1]
  exact zR5 c.e c.smoothForward (zad K) c.supportChart
    (zaB φ) (c.smoothPhase.comp pI.symm.contDiff) τ (c.zc1 δ q b)
public def zt7 (q m:ℕ) (N:ℝ):ℝ:=
  (m.factorial:ℝ) * 2 ^ m * zi1 (zat P) c.C c.D q m N * c.J m ^ m
lemma zXy {δ A N:ℝ} (hδ:0≤ δ) (hτ:0 < τ)
    (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1) (hε:0≤ ε)
    (hsmall:τ / s + ε / τ ^ zaK P≤ 1) (q m:ℕ) (hA:0≤ A) (hN:0≤ N)
    (hn:WB c.e.target s (za0 (P:=P) q m) N (zdb c.realMap))
    (b:zah (F:=ℝ) c.zbG)
    (hb:zal c.zbG s (za0 (P:=P) q m) b≤ A):
    SR.WE.WB Set.univ τ m (c.zt7 q m N * A * (δ * τ)) (c.zl0 δ q b):=by
  have hz:=zJ2 δ τ c.smoothMap c.zmd c.zbG
    (zgG c.e (zad K) c.supportChart) hδ hτ hs hτs hs1 hε hsmall
    c.C c.D c.nonnegC c.nonnegD c.coefficients c.operator c.polynomial q m A N hA hN hn b hb
  have hbudget:=zwi (zat P) c.C c.D c.nonnegC q m hN
  have hh:=zR3 c.e c.smoothForward (zad K) c.supportChart
    (zaB φ) c.phase hs hτ hτs (hτs.trans (show (s:ℝ)≤ 1 from hs1))
    (show 0≤ zi1 (zat P) c.C c.D q m N * A * (δ * τ) by positivity)
    (c.oneLEJ m) (c.coordinates m) (c.zc1 δ q b) hz
  unfold zl0
  rw [c.zJ1]
  convert hh using 1
  unfold zt7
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
namespace JP
namespace Perturbation
namespace zau
open zae RM WE
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {s:ℝ≥0} (c:zau P ε G hG φ K τ s)
public def zwB (δ:ℝ) (q:ℕ) (b:zah (F:=ℝ) c.zbG):
    zah (F:=zbg) c.zbG:=
  ((SM.zgl τ (zfV c.smoothMap) c.zbG).restrictScalars ℝ +
    c.operator) (c.zc1 δ q b)
public def zqd (m:ℕ):ℝ:=max (SM.zck 4 m (c.C m))
  (c.D m * SM.zb7 4 (m + zat P) (c.C (m + zat P)))
public def zwA (q m:ℕ) (N:ℝ):ℝ:=
  zch.zdi (zat P + 1) c.κ c.zqd q m *
    (Real.sqrt 2 * 2 ^ (za0 (P:=P) q m) * N)
public def zwC (q m:ℕ) (N:ℝ):ℝ:=
  zd6 m (c.J m) (c.J (m + 1)) * 2 ^ m * c.zwA q m N
lemma Zzu {δ A N:ℝ} (hδ:0≤ δ) (hτ:0 < τ)
    (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1) (hε:0≤ ε)
    (q m:ℕ) (hA:0≤ A) (hN:0≤ N)
    (hn:WB c.e.target s (za0 (P:=P) q m) N (zdb c.realMap))
    (b:zah (F:=ℝ) c.zbG)
    (hb:zal c.zbG s (za0 (P:=P) q m) b≤ A):
    zal c.zbG s m (c.zwB δ q b)≤
      (τ / s + ε / τ ^ zaK P) ^ (q + 1) * c.zwA q m N * A * (δ * τ):=by
  let V:=zfP δ τ c.smoothMap c.zmd c.zbG
    (zgG c.e (zad K) c.supportChart) b
  have hv:=zs0 δ τ c.smoothMap c.zmd c.zbG
    (zgG c.e (zad K) c.supportChart) b
  have hr:=SM.ZH9 τ (zfV c.smoothMap)
    (c.zmd.zet c.smoothMap) c.zbG
    (zgG c.e (zad K) c.supportChart) hτ hs hτs hs1 hε
    c.C c.D c.nonnegC c.nonnegD c.coefficients c.operator c.polynomial V
    hv.perpX hv.perpY hv.perpSecond q m
  rw [← SM.zFq] at hr
  change zal c.zbG s m (c.zwB δ q b)≤
    (τ / s + ε / τ ^ zaK P) ^ (q + 1) *
      zch.zdi (zat P + 1) c.κ
        (fun r=>c.zqd r * zal c.zbG s
          (r + (zat P + 1)) V) q m at hr
  rw [zch.zIm (zat P + 1) c.κ c.zqd
    (fun r=>zal c.zbG s r V) q m] at hr
  have hseed:=zps c.smoothMap c.zmd c.zbG
    (zgG c.e (zad K) c.supportChart) b hδ hτ.le hs hA hN
    (za0 (P:=P) q m) hb hn
  have hγ (j:ℕ):0≤ c.zqd j:=
    (SM.zf7 4 j (c.nonnegC j)).trans (le_max_left _ _)
  have hp:=zch.zoy (L:=zat P + 1) c.zQM hγ q m
  have hη:0≤ τ / s + ε / τ ^ zaK P:=
    add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  apply hr.trans
  calc
    _≤ (τ / s + ε / τ ^ zaK P) ^ (q + 1) *
        (zch.zdi (zat P + 1) c.κ c.zqd q m *
          ((Real.sqrt 2 * 2 ^ (za0 (P:=P) q m) * A * N) * (δ * τ))):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hseed hp) (pow_nonneg hη _)
    _=_:=by unfold zwA; ring
lemma zXH (δ:ℝ) (q:ℕ) (b:zah (F:=ℝ) c.zbG)
    {y:SM.Base} (hy:y∈ c.e.target):
    zcS c.e.symm y (zcU P ε G (c.zl0 δ q b) (c.e.symm y))=
      realOsc τ (c.zwB δ q b) y:=by
  unfold zl0
  rw [c.zJ1,
    Zb1 c.openO c.openU P c.smoothP hG c.mapsG K c.supportU
      c.smoothPhase τ ε c.e c.smoothForward c.smoothInverse c.supportChart c.phase (c.zc1 δ q b) hy]
  rfl
lemma zXz {δ A N:ℝ} (hδ:0≤ δ) (hτ:0 < τ)
    (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1) (hε:0≤ ε)
    (q m:ℕ) (hA:0≤ A) (hN:0≤ N)
    (hn:WB c.e.target s (za0 (P:=P) q m) N (zdb c.realMap))
    (b:zah (F:=ℝ) c.zbG)
    (hb:zal c.zbG s (za0 (P:=P) q m) b≤ A):
    SR.WE.WB Set.univ τ m
      ((τ / s + ε / τ ^ zaK P) ^ (q + 1) * c.zwC q m N * A * (δ * τ))
      (zcU P ε G (c.zl0 δ q b)):=by
  let E:=(τ / s + ε / τ ^ zaK P) ^ (q + 1) * c.zwA q m N * A * (δ * τ)
  have hb':=c.Zzu hδ hτ hs hτs hs1 hε q m hA hN hn b hb
  have hE:0≤ E:=(apply_nonneg _ _).trans hb'
  have hw:=RM.zvw isOpen_univ hτ hτs hE (c.zwB δ q b).contDiff.contDiffOn
    ((zdl s m (c.zwB δ q b)).mono_const hb')
  have hr:WB c.e.target τ m (2 ^ m * E)
      (fun y=>zcS c.e.symm y
        (zcU P ε G (c.zl0 δ q b) (c.e.symm y))):=
    (hw.zcr c.e.open_target).congr (fun y hy=>c.zXH δ q b hy)
  have hsm:ContDiffOn ℝ ∞ (fun y=>zcS c.e.symm y
      (zcU P ε G (c.zl0 δ q b) (c.e.symm y))) c.e.target:=
    (RM.zrD (c.zwB δ q b).contDiff.contDiffOn τ).congr
      (fun y hy=>c.zXH δ q b hy)
  have hsupport:=((Zrw P ε G (c.zl0 δ q b)).trans
    (c.zXA δ q b).2).trans c.supportChart
  have hτ1:τ≤ 1:=hτs.trans (show (s:ℝ)≤ 1 from hs1)
  have hfield:=RM.zvt c.e.open_source c.smoothForward hτ.le hτ1
    (zero_le_one.trans (c.oneLEJ (m + 1))) (c.coordinates (m + 1))
  have hh:=Zjf c.e c.smoothForward c.smoothInverse hsupport hτ hτ1
    (show 0≤ 2 ^ m * E by positivity) (c.oneLEJ m)
    (zero_le_one.trans (c.oneLEJ (m + 1))) (c.coordinates m) hfield hsm hr
  convert hh using 1
  unfold zwC E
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
namespace JP
namespace Perturbation
open zae RM WE zbx
namespace zbM
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {s:ℝ≥0} {c:zau P ε G hG φ K τ s}
    {r ρ R:ℝ} {reference:SM.Base→ Tensor}
public def displacement (d:zbM c r ρ R reference) (hρ:0 < ρ)
    (δ:ℝ) (q:ℕ) (A:SM.Base→ Tensor):RField 4:=
  c.zl0 δ q (d.amplitude hρ A)
lemma zlk (d:zbM c r ρ R reference) (hρ:0 < ρ)
    (δ:ℝ) (q:ℕ) (A:SM.Base→ Tensor):
    ContDiff ℝ ∞ (d.displacement hρ δ q A)∧
      tsupport (d.displacement hρ δ q A) ⊆ (zad K:Set SM.Base):=
  c.zXA δ q (d.amplitude hρ A)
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
open zae RM WE zbx
variable {n:ℕ} {ι:Type*} [Fintype ι]
    {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:ι→ Base→ ℝ}
    {K:ι→ Compacts Base} {s:ℝ≥0}
    {c: ∀ i,zau P ε G hG (φ i) (K i) τ s}
    {r ρ R:ℝ} {reference:SM.Base→ Tensor}
lemma zyL (d: ∀ i,zbM (c i) r ρ R reference)
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (A:SM.Base→ Tensor):
    zgX d hρ δ q A=fun x=> ∑ i,(d i).displacement hρ δ q A x:=rfl
lemma zoA (d: ∀ i,zbM (c i) r ρ R reference)
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (A:SM.Base→ Tensor):
    ContDiff ℝ ∞ (zgX d hρ δ q A)∧
      tsupport (zgX d hρ δ q A) ⊆ ⋃ i,(zad (K i):Set SM.Base):=by
  rw [zyL]
  refine ⟨ContDiff.sum (fun i _=>((d i).zlk hρ δ q A).1),?_⟩
  apply closure_minimal _ (isClosed_iUnion_of_finite fun i=>(zad (K i)).isCompact.isClosed)
  intro x hx
  by_contra hn
  apply hx
  apply Finset.sum_eq_zero
  intro i _
  exact image_eq_zero_of_notMem_tsupport (fun hz=>hn (Set.mem_iUnion.mpr
    ⟨i,((d i).zlk hρ δ q A).2 hz⟩))
end Perturbation
end JP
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
omit [IsManifold pM ∞ M] [CompactSpace M] in
lemma zER (p:M) (χ:M→ ℝ) (L:V→L[ℝ] W) (F:M→ V):
    localize p χ (L ∘ F)=L ∘ localize p χ F:=by
  funext x
  by_cases hx:x∈ (chart p).target <;> simp [localize,hx,map_smul]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zyg (L:V→L[ℝ] W) {F:M→ V}
    (hF:ContMDiff pM 𝓘(ℝ,V) ∞ F) {s C:ℝ} {m:ℕ}
    (hs:0≤ s) (hb:A.WB s m C F):
    A.WB s m (‖L‖*C) (L ∘ F):=by
  intro i
  rw [zER]
  exact (hb i).linear uniqueDiffOn_univ hs
    (zdf (i:M) (A.weight_smooth i) (A.weight_support i) hF).contDiffOn L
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
lemma Zd2 {n:ℕ} (θ a:ℝ) (Z:Fin n→ ℂ):
    zcV θ (a • Z)=a • zcV θ Z:=by
  change zh6 n (zav.phase θ • (a • Z))=
    a • zh6 n (zav.phase θ • Z)
  rw [smul_comm,map_smul]
end FS
end SR
end
section
open Set TopologicalSpace
open scoped ContDiff BigOperators NNReal
namespace SR
namespace JP
namespace Perturbation
public def zmS (K:Compacts SM.Base):Compacts Base:=
  K.map pI.symm pI.symm.continuous
@[simp] lemma zAn (K:Compacts SM.Base):
    zad (zmS K)=K:=by
  apply SetLike.coe_injective
  change pI '' (pI.symm '' (K:Set SM.Base))=K
  ext x
  constructor
  · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
    simpa only [pI.apply_symm_apply] using hz
  · intro hx
    exact ⟨pI.symm x,⟨x,hx,rfl⟩,
      pI.apply_symm_apply x⟩
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def zuC (K:Compacts SM.Base) (f:zah (F:=E) K):
    zah (F:=E) (zad (zmS K)):=
  ⟨f,f.contDiff,fun x hx=>f.zero_on_compl (by simpa only [zAn] using hx)⟩
@[simp] lemma Xt7 (K:Compacts SM.Base)
    (f:zah (F:=E) K) (x:SM.Base):zuC K f x=f x:=rfl
public def Zbe (K:Compacts SM.Base):
    zah (F:=E) K→ₗ[ℝ] zah (F:=E) (zad (zmS K)) where
  toFun:=zuC K
  map_add' _ _:=by apply DFunLike.ext; intro x; rfl
  map_smul' _ _:=by apply DFunLike.ext; intro x; rfl
lemma Zbf (K:Compacts SM.Base) (s:ℝ≥0)
    (hs:0 < (s:ℝ)) (m:ℕ) (f:zah (F:=E) K):
    zal (zad (zmS K)) s m (zuC K f)=
      zal K s m f:=by
  apply le_antisymm
  · exact zdL hs (apply_nonneg _ _)
      (zuC K f) (zdl s m f)
  · exact zdL hs (apply_nonneg _ _)
      f (zdl s m (zuC K f))
end Perturbation
end JP
end SR
end
section
open Set Manifold TopologicalSpace
open scoped ContDiff Topology BigOperators
namespace SR
namespace zlK
open SM (Base)
public structure zes (ι:Type*) [Fintype ι]
    (K:Set Base) (U:ι→ Set Base) where
  weight:ι→ Base→ ℝ
  smooth: ∀ i,ContDiff ℝ ∞ (weight i)
  nonneg: ∀ i x,0≤ weight i x
  le_one: ∀ i x,weight i x≤ 1
  compact_support: ∀ i,HasCompactSupport (weight i)
  subordinate: ∀ i,tsupport (weight i) ⊆ U i
  sum_eq_one: ∀ x∈ K,∑ i,weight i x=1
namespace zes
variable {ι:Type*} [Fintype ι] {K:Set Base} {U:ι→ Set Base}
public def zGV (P:zes ι K U) (i:ι):Compacts Base:=
  ⟨tsupport (P.weight i),P.compact_support i⟩
@[simp] theorem Xdh (P:zes ι K U) (i:ι):
    (P.zGV i:Set Base)=tsupport (P.weight i):=rfl
end zes
lemma zzz {ι:Type*} [Fintype ι]
    {K:Set Base} (hK:IsCompact K) (U:ι→ Set Base)
    (hU: ∀ i,IsOpen (U i)) (hcover:K ⊆ ⋃ i,U i):
    Nonempty (zes ι K U):=by
  classical
  obtain ⟨r,hr⟩:=hK.isBounded.subset_ball (0:Base)
  let V:ι→ Set Base:=fun i=>U i ∩ Metric.ball 0 r
  have hV: ∀ i,IsOpen (V i):=fun i=>(hU i).inter Metric.isOpen_ball
  have hcoverV:K ⊆ ⋃ i,V i:=by
    intro x hx
    obtain ⟨i,hi⟩:=mem_iUnion.mp (hcover hx)
    exact mem_iUnion.mpr ⟨i,hi,hr hx⟩
  obtain ⟨ρ,hρ⟩:=SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ,Base))
    hK.isClosed V hV hcoverV
  refine ⟨{
    weight:=fun i=>ρ i
    smooth:=fun i=>(ρ i).contMDiff.contDiff
    nonneg:=ρ.nonneg
    le_one:=ρ.le_one
    compact_support:= ?_
    subordinate:=fun i x hx=>(hρ i hx).1
    sum_eq_one:= ?_ }⟩
  · intro i
    apply (isCompact_closedBall (0:Base) r).of_isClosed_subset (isClosed_tsupport _)
    intro x hx
    exact Metric.ball_subset_closedBall ((hρ i hx).2)
  · intro x hx
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hx
end zlK
end SR
end
section
open Set TopologicalSpace
open scoped ContDiff Topology BigOperators
namespace SR
namespace zlK
open SM (Base)
open JP (zah)
open zae (zbg)
namespace zes
variable {ι:Type*} [Fintype ι] {K:Compacts Base} {U:ι→ Set Base}
variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
public def zj7 (P:zes ι (K:Set Base) U) (i:ι):
    Compacts Base:=
  ⟨(K:Set Base) ∩ tsupport (P.weight i),
    K.isCompact.inter_right (isClosed_tsupport _)⟩
@[simp] theorem Xdg (P:zes ι (K:Set Base) U) (i:ι):
    (P.zj7 i:Set Base)=(K:Set Base) ∩ tsupport (P.weight i):=rfl
lemma zNq (P:zes ι (K:Set Base) U) (i:ι):
    (P.zj7 i:Set Base) ⊆ K:=fun _ hx=>hx.1
lemma zFC (P:zes ι (K:Set Base) U) (i:ι):
    (P.zj7 i:Set Base) ⊆ U i:=fun _ hx=>P.subordinate i hx.2
public def znm (P:zes ι (K:Set Base) U)
    (A:zah (F:=F) K) (i:ι):zah (F:=F) (P.zj7 i):=
  ContDiffMapSupportedIn.of_support_subset ((P.smooth i).smul A.contDiff)
    (subset_closure.trans (fun _x hx=>
      ⟨A.tsupport_subset (tsupport_smul_subset_right (P.weight i) A hx),
        tsupport_smul_subset_left (P.weight i) A hx⟩))
@[simp] theorem ZSy (P:zes ι (K:Set Base) U)
    (A:zah (F:=F) K) (i:ι) (x:Base):
    P.znm A i x=P.weight i x • A x:=rfl
public def Zgy (P:zes ι (K:Set Base) U) (i:ι):
    zah (F:=F) K→ₗ[ℝ] zah (F:=F) (P.zj7 i) where
  toFun:=fun A=>P.znm A i
  map_add' A B:=by
    apply DFunLike.ext
    intro x
    change P.weight i x • (A x + B x)=P.weight i x • A x + P.weight i x • B x
    exact smul_add _ _ _
  map_smul' c A:=by
    apply DFunLike.ext
    intro x
    change P.weight i x • (c • A x)=c • (P.weight i x • A x)
    exact smul_comm _ _ _
lemma zGU (P:zes ι (K:Set Base) U)
    (A:zah (F:=F) K) (x:Base):
    ∑ i,P.znm A i x=A x:=by
  classical
  simp only [ZSy,← Finset.sum_smul]
  by_cases hx:x∈ (K:Set Base)
  · rw [P.sum_eq_one x hx,one_smul]
  · simp only [A.zero_on_compl hx,Pi.zero_apply,smul_zero]
end zes
end zlK
end SR
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR
namespace zlK
namespace zes
open SM (Base)
open JP (zah zal zdl zdL)
open WE
variable {ι:Type*} [Fintype ι] {K:Compacts Base} {U:ι→ Set Base}
public def zPh (P:zes ι (K:Set Base) U) (i:ι):
    zah (F:=ℝ) (P.zGV i):=
  ContDiffMapSupportedIn.of_support_subset (P.smooth i) subset_closure
@[simp] theorem XFH (P:zes ι (K:Set Base) U)
    (i:ι) (x:Base):P.zPh i x=P.weight i x:=rfl
public def zos (P:zes ι (K:Set Base) U) (m:ℕ) (i:ι):ℝ:=
  zal (P.zGV i) 1 m (P.zPh i)
lemma zHH (P:zes ι (K:Set Base) U) (m:ℕ) (i:ι):
    0≤ P.zos m i:=apply_nonneg _ _
lemma ZXf (P:zes ι (K:Set Base) U)
    (m:ℕ) (i:ι) (s:ℝ≥0) (hs:(s:ℝ)≤ 1):
    SR.WE.WB univ s m (P.zos m i) (P.weight i):=by
  exact (zdl (1:ℝ≥0) m
    (P.zPh i)).zdg s.coe_nonneg hs
variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma ZSz (P:zes ι (K:Set Base) U)
    (m:ℕ) (i:ι) (s:ℝ≥0) (hs:0 < (s:ℝ)) (hs1:(s:ℝ)≤ 1)
    (A:zah (F:=F) K):
    zal (P.zj7 i) s m (P.znm A i)≤
      (2 ^ m * P.zos m i) * zal K s m A:=by
  have hA:=zdl s m A
  have hprod:=(P.ZXf m i s hs1).smul_real uniqueDiffOn_univ
    s.coe_nonneg (P.zHH m i) (apply_nonneg _ _)
    (P.smooth i).contDiffOn A.contDiff.contDiffOn hA
  exact zdL hs
    (mul_nonneg (mul_nonneg (by positivity) (P.zHH m i))
      (apply_nonneg _ _)) (P.znm A i) hprod
public def zqV (P:zes ι (K:Set Base) U) (m:ℕ):ℝ:=
  1 + ∑ i,2 ^ m * P.zos m i
lemma zMP (P:zes ι (K:Set Base) U) (m:ℕ):
    1≤ P.zqV m:=by
  have hsum:0≤ ∑ i,2 ^ m * P.zos m i:=
    Finset.sum_nonneg (fun i _=>mul_nonneg (by positivity) (P.zHH m i))
  change 1≤ 1 + ∑ i,2 ^ m * P.zos m i
  linarith
lemma ZnX (P:zes ι (K:Set Base) U)
    (m:ℕ) (i:ι):2 ^ m * P.zos m i≤ P.zqV m:=by
  classical
  have hi:2 ^ m * P.zos m i≤ ∑ j,2 ^ m * P.zos m j:=
    Finset.single_le_sum (fun j _=>mul_nonneg (by positivity) (P.zHH m j))
      (Finset.mem_univ i)
  change 2 ^ m * P.zos m i≤ 1 + ∑ j,2 ^ m * P.zos m j
  linarith
lemma Zgz (P:zes ι (K:Set Base) U)
    (m:ℕ) (i:ι) (s:ℝ≥0) (hs:0 < (s:ℝ)) (hs1:(s:ℝ)≤ 1)
    (A:zah (F:=F) K):
    zal (P.zj7 i) s m (P.znm A i)≤
      P.zqV m * zal K s m A:=
  (P.ZSz m i s hs hs1 A).trans
    (mul_le_mul_of_nonneg_right (P.ZnX m i) (apply_nonneg _ _))
end zes
end zlK
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
namespace Perturbation
namespace zau
open zae WE
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:Compacts Base} {s:ℝ≥0} (c:zau P ε G hG φ K τ s)
lemma zAp (hs:0 < (s:ℝ)) (hs1:s≤ 1)
    (I:ℕ→ ℝ) (hI: ∀ m,1≤ I m)
    (hcoords: ∀ m j,1≤ j→ j≤ m→ ∀ x∈ c.e.target,
      ‖iteratedFDerivWithin ℝ j c.e.symm c.e.target x‖ ≤ I m)
    (m:ℕ) {C:ℝ} (hC:0≤ C)
    (f:zah (F:=zbg) (zad K))
    (hb:SR.WE.WB Set.univ s m C f):
    c.norm f m≤ zd6 m (I m) (I (m + 1)) * C:=by
  have hn:=zdL hs hC f hb
  have hfield:=RM.zvt c.e.open_target c.smoothInverse s.coe_nonneg hs1
    (zero_le_one.trans (hI (m + 1))) (hcoords (m + 1))
  have hh:=Zho c.e (zad K) c.supportChart c.smoothInverse hs hs1
    (hI m) (zero_le_one.trans (hI (m + 1))) (hcoords m) hfield f
  exact hh.trans (mul_le_mul_of_nonneg_left hn
    (zjc m (zero_le_one.trans (hI m)) (zero_le_one.trans (hI (m + 1)))))
end zau
end Perturbation
end JP
end SR
end
section
open scoped BigOperators
namespace SR
namespace zav
lemma zBg {n:ℕ} {ι:Type*} [Fintype ι] (θ:ℝ) (A:ι→ CVec n):
    zcV θ (∑ i,A i)= ∑ i,zcV θ (A i):=by
  funext k
  simp [zcV,realPart,Finset.mul_sum]
end zav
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
public def zn0 (τ:ℝ) (φ:ι→ M→ ℝ) (Z:ι→ M→ Fin 4→ ℂ)
    (hφ: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (φ a))
    (hZ: ∀ a,ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z a))
    (k:A.centers) (l:RM.zb4 ι):
    zah (F:=zbg) (zad (A.zan k)) where
  toFun:=fun x=>(A.zaY k x)^2 • RM.zeD τ
    (fun a=>A.zab k (φ a)) (fun a=>A.zab k (Z a)) l x
  contDiff':=((A.zjy k).pow 2).smul
    (RM.zqH (fun a=>A.zbl k (hφ a))
      (fun a=>A.zbl k (hZ a)) τ l)
  zero_on_compl':=by
    intro x hx
    have hw:=(A.zer k).zero_on_compl hx
    change A.zaY k x=0 at hw
    simp only [hw,zero_pow (by decide:2≠ 0),zero_smul,Pi.zero_apply]
lemma zEp (τ:ℝ) (φ:ι→ M→ ℝ) (Z:ι→ M→ Fin 4→ ℂ)
    (hφ: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (φ a))
    (hZ: ∀ a,ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z a)):
    A.zba (fun k x=>(A.zaY k x)^2 • RM.zgO τ
      (fun a=>A.zab k (φ a)) (fun a=>A.zab k (Z a)) x)=
    A.zba (fun k x=> ∑ l:RM.zb4 ι,
      zav.displacement τ (zaB (A.zc8 φ k l))
        (A.zn0 τ φ Z hφ hZ k l) x):=by
  congr 1
  funext k x
  rw [RM.zAo]
  simp only [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro l _
  change (A.zaY k x)^2 • zav.zcV
    (RM.zgv (fun a=>A.zab k (φ a)) l x / τ)
    (RM.zeD τ (fun a=>A.zab k (φ a))
      (fun a=>A.zab k (Z a)) l x)=_
  simp only [zav.displacement,zaB,zc8,
    Function.comp_apply,LinearIsometryEquiv.apply_symm_apply,zn0]
  exact (Zd2 _ _ _).symm
end SmoothingAtlas
end FS
end SR
end
section
open scoped ContDiff
namespace SR
namespace RM
open SM WE
lemma Zfl {n:ℕ} {ι:Type*} {U:Set Base}
    (hU:IsOpen U) {φ:ι→ Base→ ℝ} {Z:ι→ Field n}
    (hφ: ∀ i,ContDiffOn ℝ ∞ (φ i) U) (hZ: ∀ i,ContDiffOn ℝ ∞ (Z i) U)
    {s τ δ A P:ℝ} (hτ:0 < τ) (hs:0 < s) (hτs:τ≤ s)
    (hδ:0≤ δ) (hA:0≤ A) (hP:0≤ P) (m:ℕ)
    (hb: ∀ i,WB U s (m + 1) (A * (δ * τ)) (Z i))
    (hp: ∀ i v,‖v‖ ≤ 1→ WB U s m P (zaa v (φ i)))
    (l:zb4 ι):
    WB U s m (δ ^ 2 * ((n:ℝ) * 2 ^ m * ((1 + 2 ^ m * P) * A) ^ 2))
      (zeD τ φ Z l):=by
  have hh (i j:ι):=Zi7 hU hτ hs hτs
    (show 0≤ A * (δ * τ) by positivity) (show 0≤ A * (δ * τ) by positivity) hP
    (hφ i) (hφ j) (hZ i) (hZ j) (hb i) (hb j) (hp i) (hp j)
  have he:(n:ℝ) * (2 ^ m * ((1 + 2 ^ m * P) * (A * (δ * τ)) / τ) *
      ((1 + 2 ^ m * P) * (A * (δ * τ)) / τ))=
      δ ^ 2 * ((n:ℝ) * 2 ^ m * ((1 + 2 ^ m * P) * A) ^ 2):=by
    field_simp [hτ.ne']
  rcases l with i | ⟨i,j,b⟩
  · change WB U s m _ (zm8 τ (φ i) (φ i) (Z i) (Z i))
    simpa only [he] using (hh i i).1
  · cases b
    · simpa only [zeD,Bool.false_eq_true,↓reduceIte,he] using (hh i j).1
    · simpa only [zeD,↓reduceIte,he] using (hh i j).2
end RM
end SR
end
section
open Set
open scoped ContDiff NNReal
namespace SR
namespace JP
open WE
lemma zVu {K:TopologicalSpace.Compacts SM.Base}
    (χ:zah (F:=ℝ) K) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ s:ℝ,0 < s→ s≤ 1→
      SR.WE.WB univ s m D (fun x=>((χ x * χ x:ℝ):ℂ)):=by
  let C:=zal K 1 m χ
  have hC:0≤ C:=apply_nonneg _ _
  refine ⟨2^m*C*C,by positivity,?_⟩
  intro s hs hs1
  have hb:SR.WE.WB univ s m C χ:=
    (zdl 1 m χ).zdg hs.le hs1
  have hχc:ContDiffOn ℝ ∞ (fun x=>(χ x:ℂ)) univ:=
    Complex.ofRealCLM.contDiff.comp_contDiffOn χ.contDiff.contDiffOn
  have hbc:=zav.ztk isOpen_univ.uniqueDiffOn hs.le hC χ.contDiff.contDiffOn hb
  have hm:SR.WE.WB univ s m (2^m*C*C) (fun x=>(χ x:ℂ)*(χ x:ℂ)):=
    WB.mul isOpen_univ.uniqueDiffOn hs.le hC hC hχc hχc hbc hbc
  simpa only [Complex.ofReal_mul] using hm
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
omit [Fintype ι] [DecidableEq ι] in
lemma ZzW (τ:ℝ) (φ:ι→ M→ ℝ) (Z:ι→ M→ Fin 4→ ℂ)
    (hφ: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (φ a))
    (hZ: ∀ a,ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z a))
    (S:ι→ Set M) (hS: ∀ a,IsClosed (S a)) (hSZ: ∀ a,tsupport (Z a) ⊆ S a)
    (k:A.centers) (l:RM.zb4 ι):
    tsupport (A.zn0 τ φ Z hφ hZ k l) ⊆
      (zad (A.zcT S hS k l):Set SM.Base):=by
  intro x hx
  let Q:=RM.zeD τ (fun a=>A.zab k (φ a))
    (fun a=>A.zab k (Z a)) l
  have hw:x∈ tsupport (fun y=>(A.zaY k y)^2):=
    tsupport_smul_subset_left (fun y=>(A.zaY k y)^2) Q hx
  have hw':x∈ tsupport (A.zaY k):=by
    have hs:tsupport (fun y=>(A.zaY k y)^2) ⊆ tsupport (A.zaY k):=by
      simpa only [pow_two] using (tsupport_mul_subset_left (f:=A.zaY k) (g:=A.zaY k))
    exact hs hw
  have hkx:x∈ (zad (A.zan k):Set SM.Base):=
    (A.zer k).tsupport_subset hw'
  have hq:x∈ tsupport Q:=tsupport_smul_subset_right (fun y=>(A.zaY k y)^2) Q hx
  have hqq:=RM.zF3 τ (fun a=>A.zab k (φ a))
    (fun a=>A.zab k (Z a)) (fun _=>Subset.rfl) l hq
  have hpx:(chart (k:M)).symm (pI.symm x)∈ zr6 S l:=by
    rcases l with a | ⟨a,b,c⟩
    · exact hSZ a (A.zvq k (Z a) hkx hqq)
    · exact ⟨hSZ a (A.zvq k (Z a) hkx hqq.1),
        hSZ b (A.zvq k (Z b) hkx hqq.2)⟩
  obtain ⟨y,⟨p,hp,rfl⟩,rfl⟩:=hkx
  have hpS:p∈ zr6 S l:=by
    simpa only [LinearIsometryEquiv.symm_apply_apply,(chart (k:M)).left_inv (A.weight_support k hp)] using hpx
  exact ⟨chart (k:M) p,⟨p,⟨hp,hpS⟩,rfl⟩,rfl⟩
public def zo0 (τ:ℝ) (φ:ι→ M→ ℝ) (Z:ι→ M→ Fin 4→ ℂ)
    (hφ: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (φ a))
    (hZ: ∀ a,ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z a))
    (S:ι→ Set M) (hS: ∀ a,IsClosed (S a)) (hSZ: ∀ a,tsupport (Z a) ⊆ S a)
    (k:A.centers) (l:RM.zb4 ι):
    zah (F:=zbg) (zad (A.zcT S hS k l)):=
  ContDiffMapSupportedIn.of_support_subset (A.zn0 τ φ Z hφ hZ k l).contDiff
    (subset_closure.trans (A.ZzW τ φ Z hφ hZ S hS hSZ k l))
end SmoothingAtlas
end FS
end SR
end
section
open scoped ContDiff Topology
namespace SR
namespace WE
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma WB.ZeQ {U V:Set E} (hU:IsOpen U) (hV:IsOpen V)
    (hVU:V ⊆ U) {s C:ℝ} {m:ℕ} {f:E→ F}
    (hb:WB U s m C f):WB V s m C f:=by
  intro j hj p hp
  rw [iteratedFDerivWithin_of_isOpen j hV hp]
  have h:=hb j hj p (hVU hp)
  rwa [iteratedFDerivWithin_of_isOpen j hU (hVU hp)] at h
end WE
end SR
end
section
namespace SR
namespace RM
lemma zar.comp {f g:ℝ→ ℝ} (hf:zar f)
    (hg:zar g) (hge: ∀ x,1≤ x→ 1≤ g x):
    zar (fun x=>f (g x)):=by
  obtain ⟨d,C,hC,hf⟩:=hf
  obtain ⟨e,D,hD,hg⟩:=hg
  refine ⟨e*d,C*D^d,one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hD),?_⟩
  intro x hx
  refine ⟨(hf (g x) (hge x hx)).1,?_⟩
  calc
    f (g x)≤ C*(g x)^d:=(hf (g x) (hge x hx)).2
    _≤ C*(D*x^e)^d:=mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hg x hx).1 (hg x hx).2 _) (zero_le_one.trans hC)
    _=(C*D^d)*x^(e*d):=by rw [mul_pow,pow_mul]; ring
end RM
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
local instance: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xyl: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
end FS
end SR
end
section
namespace SR
namespace SM
open RM
lemma zD1 (m:ℕ):
    zar (zcO m):=by
  unfold zcO znb
  repeat first
    | exact zga
    | apply zar.add
    | apply zar.mul
    | apply zar.pow
    | (apply za4; positivity)
end SM
end SR
namespace SR
namespace zch
open RM
lemma zCJ (L:ℕ) (K C:ℕ→ ℝ→ ℝ)
    (hK: ∀ m,zar (K m)) (hC: ∀ m,zar (C m))
    (q m:ℕ):zar (fun x=>zdi L (fun r=>K r x) (fun r=>C r x) q m):=by
  induction q generalizing m with
  | zero=>exact hC m
  | succ q ih=>exact (hK m).mul (ih (m+L))
end zch
end SR
namespace SR
namespace SM
open RM
lemma Zzh (n L:ℕ) (B D:ℕ→ ℝ→ ℝ)
    (hB: ∀ m,zar (B m)) (hD: ∀ m,zar (D m))
    (hB1: ∀ m x,1≤ x→ 1≤ B m x) (q m:ℕ):
    zar (fun x=>zoW n L (fun r=>B r x) (fun r=>D r x) q m):=by
  let κ:=fun r x=>max (zcO r (B r x))
    (D r x * zb7 n (r+L) (B (r+L) x))
  have hκ (r:ℕ):zar (κ r):=
    ((zD1 r).comp (hB r) (hB1 r)).max
      ((hD r).mul ((zwJ n (r+L)).comp (hB (r+L)) (hB1 (r+L))))
  have hi:=(zwJ n m).comp (hB m) (hB1 m)
  have hsum:=zar.sum (Finset.range q)
    (fun i x=>zb7 n m (B m x)*
      zch.zdi (L+1) (fun r=>κ r x) (fun r=>κ r x) i (m+(L+1)))
    (fun i _=>hi.mul (zch.zCJ (L+1) κ κ hκ hκ i (m+(L+1))))
  exact hi.add hsum
end SM
end SR
end
section
open scoped BigOperators ContDiff
namespace SR
namespace RM
public def zNV (Γ:Finset (SM.Base→ ℝ)):
    Finset (SM.Base→ ℝ):=by
  classical
  exact Γ.image (fun f x=>2*f x) ∪
    (Γ.product Γ).image (fun p x=>p.1 x-p.2 x) ∪
    (Γ.product Γ).image (fun p x=>p.1 x+p.2 x)
lemma ZMN {ι:Type*} (Γ:Finset (SM.Base→ ℝ))
    (φ:ι→ SM.Base→ ℝ) (hφ: ∀ i,φ i∈ Γ) (l:zb4 ι):
    zgv φ l∈ zNV Γ:=by
  classical
  rcases l with i | ⟨i,j,b⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨φ i,hφ i,rfl⟩))
  · cases b with
    | false=>
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(φ i,φ j),Finset.mem_product.mpr ⟨hφ i,hφ j⟩,rfl⟩)
    | true=>
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(φ i,φ j),Finset.mem_product.mpr ⟨hφ i,hφ j⟩,rfl⟩))
lemma ZMK (Γ:Finset (SM.Base→ ℝ))
    (hΓ: ∀ f∈ Γ,ContDiff ℝ ∞ f):
    ∀ f∈ zNV Γ,ContDiff ℝ ∞ f:=by
  classical
  intro f hf
  rcases Finset.mem_union.mp hf with hf | hf
  · rcases Finset.mem_union.mp hf with hf | hf
    · obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hf
      exact contDiff_const.mul (hΓ g hg)
    · obtain ⟨⟨g,h⟩,hp,rfl⟩:=Finset.mem_image.mp hf
      exact (hΓ g (Finset.mem_product.mp hp).1).sub (hΓ h (Finset.mem_product.mp hp).2)
  · obtain ⟨⟨g,h⟩,hp,rfl⟩:=Finset.mem_image.mp hf
    exact (hΓ g (Finset.mem_product.mp hp).1).add (hΓ h (Finset.mem_product.mp hp).2)
end RM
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
variable {ι:A.centers→ Type*} [∀ i,Fintype (ι i)]
    {n:A.centers→ ℕ} {P: ∀ i,Fin 3→ Fin (n i)→ Expression}
    {G:A.centers→ Base→ JP.Space} {hG: ∀ i,ContDiff ℝ ∞ (G i)}
    {φ: ∀ i,ι i→ Base→ ℝ} {K: ∀ i,ι i→ TopologicalSpace.Compacts Base}
    {τ:ℝ} {s:ℝ≥0}
    {c: ∀ i j,zau (P i) 0 (G i) (hG i) (φ i j) (K i j) τ s}
    {r:A.centers→ ℝ} {ρ R:ℝ}
    {reference:A.centers→ SM.Base→ Tensor}
local instance:DecidableEq (Σ i,ι i):=Classical.decEq _
omit [CompactSpace M] in
lemma zK6
    (d: ∀ i j,zbM (c i j) (r i) ρ R (reference i))
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (u: ∀ x:M,CT x):
    ContMDiff pM 𝓘(ℝ,RM.RVec 4) ∞
      (A.zjT d hρ δ q u):=by
  have hh:=ContMDiff.sum (t:=Finset.univ) (fun (a:Σ i,ι i) _=>zqY τ
    (ze2 (a.1:M) (A.outer_smooth a.1) (A.outer_support a.1)
      (c a.1 a.2).smoothPhase)
    (ze2 (a.1:M) (A.outer_smooth a.1) (A.outer_support a.1)
      ((d a.1 a.2).zcj hρ δ q (A.zaw a.1 u)).contDiff))
  have heq:A.zjT d hρ δ q u=
      fun x=> ∑ i:Σ i,ι i,
        zdh τ (restore (↑i.fst) (A.outer i.fst) (φ i.fst i.snd))
          (restore (↑i.fst) (A.outer i.fst) ⇑((d i.fst i.snd).zcj hρ δ q (A.zaw i.fst u))) x:=by
    funext x
    simp only [zjT,ziN,ziM,Finset.sum_apply]
  rw [heq]; exact hh
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold BigOperators
namespace SR
namespace FS
open zai JP JP.Perturbation
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zn8 (V:Finset SM.Base):Finset (M→ ℝ):=by
  classical
  exact Finset.univ.biUnion fun i:A.centers=>V.image fun v=>
    restore (i:M) (A.outer i) (za5 v ∘ pI)
lemma zOz (V:Finset SM.Base)
    (i:A.centers) {v:SM.Base} (hv:v∈ V):
    restore (i:M) (A.outer i) (za5 v ∘ pI)∈
      A.zn8 V:=by
  classical
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨v,hv,rfl⟩⟩
lemma zEO (V:Finset SM.Base):
    ∀ f∈ A.zn8 V,ContMDiff pM 𝓘(ℝ) ∞ f:=by
  classical
  intro f hf
  obtain ⟨i,_,hi⟩:=Finset.mem_biUnion.mp hf
  obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp hi
  exact ze2 (i:M) (A.outer_smooth i) (A.outer_support i)
    ((za5 v).contDiff.comp pI.contDiff)
public def zL4 (V:Finset SM.Base) (k:A.centers):
    Finset (SM.Base→ ℝ):=by
  classical
  exact RM.zNV ((A.zn8 V).image (A.zab k))
lemma ZzU (V:Finset SM.Base)
    {ι:Type*} [Fintype ι] [DecidableEq ι] (φ:ι→ M→ ℝ)
    (hφ: ∀ a,φ a∈ A.zn8 V) (k:A.centers)
    (l:RM.zb4 ι):
    zaB (A.zc8 φ k l)∈ A.zL4 V k:=by
  classical
  have he:zaB (A.zc8 φ k l)=
      RM.zgv (fun a=>A.zab k (φ a)) l:=by
    funext x
    simp only [zaB,zc8,Function.comp_apply,
      LinearIsometryEquiv.apply_symm_apply]
  rw [he]
  apply RM.ZMN
  intro a
  exact Finset.mem_image.mpr ⟨φ a,hφ a,rfl⟩
variable [CompactSpace M]
lemma ZDv (V:Finset SM.Base) (k:A.centers):
    ∀ f∈ A.zL4 V k,ContDiff ℝ ∞ f:=by
  classical
  apply RM.ZMK
  intro f hf
  obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hf
  exact A.zbl k (A.zEO V g hg)
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open WE
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZDl (V:Finset SM.Base):
    ∃ P:ℕ→ ℝ,(∀ m,1≤ P m)∧
      ∀ φ∈ A.zn8 V,∀ k:A.centers,
      ∀ (s:ℝ),0 < s→ s≤ 1→ ∀ m v,‖v‖ ≤ 1→
        WE.WB univ s m (P m) (SM.zaa v (A.zab k φ)):=by
  classical
  choose C hC hc using fun (φ:A.zn8 V) m=>
    A.zp7 1 m (A.zEO V φ.val φ.property)
  choose D hD hd using fun (k:A.centers) m=>
    A.ZW3 (V:=ℝ) k m
  let C₀:=fun m=> ∑ φ:A.zn8 V,C φ m
  let D₀:=fun m=> ∑ k:A.centers,D k m
  have hC₀ (m:ℕ):0≤ C₀ m:=Finset.sum_nonneg (fun φ _=>hC φ m)
  have hD₀ (m:ℕ):0≤ D₀ m:=Finset.sum_nonneg (fun k _=>hD k m)
  refine ⟨fun m=>1+D₀ m*C₀ m,fun m=>le_add_of_nonneg_right
    (mul_nonneg (hD₀ m) (hC₀ m)),?_⟩
  intro φ hφ k s hs hs1 m v hv
  let f:A.zn8 V:=⟨φ,hφ⟩
  have hscale:A.za1 1 m s (C f m) φ:=by
    intro i j hj x
    have hh:=hc f m i j hj x
    simp only [one_pow,one_mul] at hh
    calc
      _≤ 1*‖iteratedFDeriv ℝ j (localize (i:M) (A.weight i) φ) x‖ :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ hs.le hs1) (norm_nonneg _)
      _≤ C f m:=by simpa only [one_mul] using hh
  have hc':C f m≤ C₀ m:=
    Finset.single_le_sum (fun g _=>hC g m) (Finset.mem_univ f)
  have hd':D k m≤ D₀ m:=
    Finset.single_le_sum (fun i _=>hD i m) (Finset.mem_univ k)
  apply (hd k m φ s (C f m) hs hs1 (hC f m)
    (A.zEO V φ hφ) hscale v hv).mono_const
  exact (mul_le_mul hd' hc' (hC f m) (hD₀ m)).trans
    (le_add_of_nonneg_left zero_le_one)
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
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
lemma ZxE
    (d: ∀ i j,zbM (c i j) (r i) ρ R (reference i))
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (u: ∀ x:M,CT x)
    (hK: ∀ i j,(zad (K i j):Set SM.Base) ⊆
      (zad (A.zan i):Set SM.Base)):
    A.zjT d hρ δ q u=
      A.zff (fun i=>zgX (d i) hρ δ q (A.zaw i u)):=by
  classical
  have hj (i:A.centers) (j:ι i):
      restore (i:M) (A.outer i)
        ((d i j).displacement hρ δ q (A.zaw i u) ∘ pI)=
      zdh τ (A.ziN (φ:=φ) i j) (A.ziM d hρ δ q u i j):=by
    have hh:=A.zxC i τ (zaB (φ i j))
      (zcM ((d i j).zcj hρ δ q (A.zaw i u)))
      ((zwb _).trans (hK i j))
    simpa only [zbM.displacement,zau.zl0,
      zbM.zcj,ziN,ziM,
      zaB,zcM,Function.comp_def,LinearIsometryEquiv.symm_apply_apply] using hh
  have hi (i:A.centers):
      restore (i:M) (A.outer i)
        (zgX (d i) hρ δ q (A.zaw i u) ∘ pI)=
      ∑ j:ι i,zdh τ (A.ziN (φ:=φ) i j)
        (A.ziM d hρ δ q u i j):=by
    calc
      _= ∑ j:ι i,restore (i:M) (A.outer i)
          ((d i j).displacement hρ δ q (A.zaw i u) ∘ pI):=by
        funext p
        by_cases hp:p∈ (chart (i:M)).source
        · simp only [restore,indicator_of_mem hp,Function.comp_apply,zyL,
            Finset.sum_apply,Finset.smul_sum]
        · simp only [restore,indicator_of_notMem hp,Finset.sum_apply,Finset.sum_const_zero]
      _=_:=Finset.sum_congr rfl (fun j _=>hj i j)
  rw [zjT,Fintype.sum_sigma]
  exact (Finset.sum_congr rfl (fun i _=>hi i)).symm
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
local instance XwV: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zz0 (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ A₀ B₀:ℝ,0≤ A₀→ 0≤ B₀→ ∀ (τ δ:ℝ),0 < τ→ τ≤ 1→ 0≤ δ→ δ≤ τ→
      ∀ (U V:M→ Space),ContMDiff pM sM ∞ U→
      ContMDiff pM sM ∞ V→
      A.WB τ (m+1) (A₀*(δ*τ)) U→
      A.WB τ (m+1) (B₀*δ^2) V→
      A.TW τ m (D*(2*A₀*B₀+B₀^2)*(δ^3/τ)) (zbN U V + zaA V):=by
  classical
  choose E hE he using fun i:A.centers=>A.ziW (V:=Space) i (m+1)
  choose Q hQ hq using fun i:A.centers=>A.zAU i m
  obtain ⟨D,hD,hd⟩:=A.zk3 m
  let L:ℝ:=‖sC.toContinuousLinearMap‖
  let C:=fun i:A.centers=>L*E i
  let B:=fun i:A.centers=>4*2^m*(C i)^2
  let K:=fun i:A.centers=>2^m*Q i*B i
  have hC (i):0≤ C i:=mul_nonneg (norm_nonneg _) (hE i)
  have hB' (i):0≤ B i:=by
    have hc:=hC i
    dsimp [B]
    positivity
  have hK (i):0≤ K i:=by
    have hb:=hB' i
    have hqi:=hQ i
    dsimp [K]
    positivity
  have hsum:0≤ ∑ i,K i:=Finset.sum_nonneg (fun i _=>hK i)
  refine ⟨D*∑ i,K i,mul_nonneg hD (Finset.sum_nonneg (fun i _=>hK i)),?_⟩
  intro A₀ B₀ hA hB τ δ hτ hτ1 hδ hδτ U V hU hV hbU hbV
  let S:ℝ:=2*A₀*B₀+B₀^2
  have hS:0≤ S:=add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA) hB) (sq_nonneg _)
  have hreadU (i):=sC.contDiff.comp (A.zbl i hU)
  have hreadV (i):=sC.contDiff.comp (A.zbl i hV)
  have hbu (i):WE.WB univ τ (m+1) ((C i*A₀)*δ*τ)
      (sC ∘ A.zab i U):=by
    have hh:=(he i U τ (A₀*(δ*τ)) hτ hτ1 (by positivity) hU hbU).linear
      uniqueDiffOn_univ hτ.le (A.zbl i hU).contDiffOn
      sC.toContinuousLinearMap
    convert hh using 1 <;> dsimp [C,L]
    all_goals ring
  have hbv (i):WE.WB univ τ (m+1) ((C i*B₀)*δ^2)
      (sC ∘ A.zab i V):=by
    have hh:=(he i V τ (B₀*δ^2) hτ hτ1 (by positivity) hV hbV).linear
      uniqueDiffOn_univ hτ.le (A.zbl i hV).contDiffOn
      sC.toContinuousLinearMap
    convert hh using 1 <;> dsimp [C,L]
    all_goals ring
  let T:=fun i x=>RM.zbA
      (sC ∘ A.zab i U) (sC ∘ A.zab i V) x +
      RM.za7 (sC ∘ A.zab i V) x
  have hT (i):ContDiff ℝ ∞ (T i):=contDiffOn_univ.mp
    ((RM.zgJ isOpen_univ (hreadU i).contDiffOn
      (hreadV i).contDiffOn).add (RM.zlg isOpen_univ (hreadV i).contDiffOn))
  have hbT (i):WE.WB univ τ m (B i*S*(δ^3/τ)) (T i):=by
    convert RM.zB9 isOpen_univ hτ hδ hδτ
      (mul_nonneg (hC i) hA) (mul_nonneg (hC i) hB)
      (hreadU i).contDiffOn (hreadV i).contDiffOn (hbu i) (hbv i) using 1
    dsimp [B,S]
    ring
  have hprod (i):WE.WB univ τ m
      ((∑ j,K j)*S*(δ^3/τ)) (fun x=>(A.zaY i x)^2 • T i x):=by
    have hh:=(hq i τ hτ hτ1).smul_real uniqueDiffOn_univ hτ.le (hQ i)
      (mul_nonneg (mul_nonneg (hB' i) hS) (by positivity))
      ((A.zjy i).pow 2).contDiffOn (hT i).contDiffOn (hbT i)
    apply hh.mono_const
    calc
      2^m*Q i*(B i*S*(δ^3/τ))=K i*S*(δ^3/τ):=by dsimp [K]; ring
      _≤ (∑ j,K j)*S*(δ^3/τ):=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun j _=>hK j) (Finset.mem_univ i)) hS) (by positivity)
  have hout:=hd (fun i x=>(A.zaY i x)^2 • T i x) τ
    ((∑ i,K i)*S*(δ^3/τ)) hτ hτ1 (by positivity)
    (fun i=>((A.zjy i).pow 2).smul (hT i)) hprod
  have heq:A.zba (fun i x=>(A.zaY i x)^2 • T i x)=
      zbN U V + zaA V:=by
    have ht:(fun i x=>(A.zaY i x)^2 • T i x)=
        (fun i x=>(A.zaY i x)^2 • RM.zbA
          (sC ∘ A.zab i U) (sC ∘ A.zab i V) x) +
        (fun i x=>(A.zaY i x)^2 •
          RM.za7 (sC ∘ A.zab i V) x):=by
      funext i x
      exact smul_add _ _ _
    rw [ht,A.zh9,A.zz9 hU hV,A.zsp hV]
  rw [heq] at hout
  convert hout using 1
  dsimp [S]
  ring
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
local instance Xjs:NormedAddCommGroup TF:=inferInstance
local instance Xjt:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xjr: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xjv (p:M):NormedAddCommGroup (CT p):=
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
local instance:DecidableEq (Σ i,ι i):=Classical.decEq _
lemma ZxF
    (d: ∀ i j,zbM (c i j) (r i) ρ R (reference i))
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (u: ∀ x:M,CT x):
    ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (A.zr0 d hρ δ q u x)):=by
  classical
  apply A.zmn
  intro k
  apply ((A.zjy k).pow 2).smul
  apply RM.zJE
  · intro a
    exact A.zbl k (ze2 (a.1:M) (A.outer_smooth a.1)
      (A.outer_support a.1) (c a.1 a.2).smoothPhase)
  · intro a
    exact A.zbl k (ze2 (a.1:M) (A.outer_smooth a.1)
      (A.outer_support a.1) ((d a.1 a.2).zcj hρ δ q (A.zaw a.1 u)).contDiff)
end SmoothingAtlas
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZxV (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ {ι:A.centers→ Type*} [∀ i,Fintype (ι i)]
      {n:A.centers→ ℕ} {P: ∀ i,Fin 3→ Fin (n i)→ Expression}
      {G:A.centers→ Base→ JP.Space} {hG: ∀ i,ContDiff ℝ ∞ (G i)}
      {φ: ∀ i,ι i→ Base→ ℝ} {K: ∀ i,ι i→ TopologicalSpace.Compacts Base}
      {τ:ℝ} {s:ℝ≥0}
      {c: ∀ i j,zau (P i) 0 (G i) (hG i) (φ i j) (K i j) τ s}
      {r:A.centers→ ℝ} {ρ R:ℝ} {reference:A.centers→ SM.Base→ Tensor}
      (d: ∀ i j,zbM (c i j) (r i) ρ R (reference i))
      (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (u: ∀ x:M,CT x)
      (_hK: ∀ i j,(zad (K i j):Set SM.Base) ⊆
        (zad (A.zan i):Set SM.Base))
      (F V:M→ Space),ContMDiff pM sM ∞ F→ ContMDiff pM sM ∞ V→
      ∀ H: ∀ x:M,CT x,
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (H x))→
      0 < τ→ τ≤ 1→ 0 < δ→ δ≤ τ→ ∀ A₀ B₀ C₁ C₂ C₃:ℝ,
      0≤ A₀→ 0≤ B₀→
      let U:=sC.symm ∘ A.zjT d hρ δ q u
      A.WB τ (m+1) (A₀*(δ*τ)) U→
      A.WB τ (m+1) (B₀*δ^2) V→
      A.TW τ m C₁ (zbN F U)→
      A.TW τ m C₂ (zbN F V + A.zr0 d hρ δ q u)→
      A.TW τ m C₃ (A.zrZ d hρ δ q u - δ^2 • H)→
      A.TW τ m (C₁+C₂+C₃+D*(2*A₀*B₀+B₀^2)*(δ^3/τ))
        (zaA (F+(U+V)) - zaA F - δ^2 • H):=by
  obtain ⟨D,hD,hd⟩:=A.Zz0 m
  refine ⟨D,hD,?_⟩
  intro ι _ n P G hG φ K τ s c r ρ R reference d hρ δ q u hK F V hF hV H hH hτ hτ1 hδ hδτ A₀ B₀ C₁ C₂ C₃ hA hB
  dsimp only
  intro hbU hbV h₁ h₂ h₃
  let U:=sC.symm ∘ A.zjT d hρ δ q u
  let T:=A.zrZ d hρ δ q u
  let O:=A.zr0 d hρ δ q u
  have hU:ContMDiff pM sM ∞ U:=
    sC.symm.contDiff.contMDiff.comp (A.zK6 d hρ δ q u)
  have hO:=A.ZxF d hρ δ q u
  have hm:zaA U=T+O:=A.zW1 d hρ hδ.ne' hτ.ne' q u hK
  have hT:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (T x)):=by
    have he:T=zaA U-O:=eq_sub_of_add_eq hm.symm
    rw [he]
    exact (A.zgL hU).sub_section hO
  have hs₁:=A.zn7 hF hU
  have hs₂:=(A.zn7 hF hV).add_section hO
  have hs₃:=hT.sub_section (hH.const_smul_section (a:=δ^2))
  have hs₄:=(A.zn7 hU hV).add_section (A.zgL hV)
  have hout:=A.zia ((hs₁.add_section hs₂).add_section hs₃) hs₄ hτ.le
    (A.zia (hs₁.add_section hs₂) hs₃ hτ.le
      (A.zia hs₁ hs₂ hτ.le h₁ h₂) h₃)
    (hd A₀ B₀ hA hB τ δ hτ hτ1 hδ.le hδτ U V hU hV hbU hbV)
  have he:zaA (F+(U+V))-zaA F-δ^2 • H=
      (zbN F U+(zbN F V+O)+(T-δ^2 • H))+
        (zbN U V+zaA V):=by
    funext x
    ext v w
    have hmean:=congrArg (fun t: ∀ x:M,CT x=>t x v w) hm
    have hid:=zYA ((hF x).mdifferentiableAt (by simp))
      ((hU x).mdifferentiableAt (by simp)) ((hV x).mdifferentiableAt (by simp)) v w (δ^2*H x v w)
    change zcy (F+(U+V)) x v w-zcy F x v w-δ^2*H x v w=
      (zg3 F U x v w+(zg3 F V x v w+O x v w)+(T x v w-δ^2*H x v w))+
        (zg3 U V x v w+zcy V x v w)
    change zcy U x v w=T x v w+O x v w at hmean
    linarith only [hid,hmean]
  rw [he]
  exact hout
end SmoothingAtlas
end FS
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
lemma ZPg {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (i:A.centers) (a:Finset Index) (h:ℝ) (k:Index)
    (f:JP.Base→ V)
    (hf:tsupport f ⊆ (A.zif i a h k:Set JP.Base)):
    tsupport (restore (i:M) (A.outer i) f) ⊆
      tsupport (zds (i:M) (A.weight i) a h k):=by
  apply closure_minimal _ (isClosed_tsupport _)
  intro p hp
  by_cases hs:p∈ (chart (i:M)).source
  · have hn:f (chart (i:M) p)≠ 0:=by
      intro hz
      apply hp
      simp only [restore,indicator_of_mem hs,hz,smul_zero]
    obtain ⟨q,hq,he⟩:=hf (subset_tsupport f hn)
    have hqs:=A.weight_support i
      (zj8 (i:M) (A.weight i) a h k hq)
    have hqp:q=p:=(chart (i:M)).injOn hqs hs he
    simpa only [hqp] using hq
  · exfalso
    apply hp
    simp only [restore,indicator_of_notMem hs]
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR
open SM RM zai zbj
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] {ι:Type*} [Fintype ι]
lemma ZxX (p:ι→ M) (ψ:ι→ M→ ℝ)
    (hsource: ∀ i,tsupport (ψ i) ⊆ (chartAt Plane (p i)).source)
    (hcompact: ∀ i,HasCompactSupport (ψ i)) {ε:ℝ} (hε:0 < ε):
    ∃ e:ℝ,0 < e∧ ∀ (h:ℝ) (s:ι→ Finset Index)
      (ξ:zcQ (ι:=ι)→ SM.Base)
      (G:M→ Space),ContMDiff pM sM ∞ G→
      (∀ a q,zhb p ψ s h a q→
        zk9 G (p a.1) q≠ 0∧zcc G (p a.1) q≠ 0∧
        ε*‖zcc G (p a.1) q‖ ≤
          ‖zaF (zcc G (p a.1) q) (-(ξ a).2,(ξ a).1)‖)→
      ∀ a j q,zhb p ψ s h a q→ q∈ tsupport (ψ j)→
        e*‖zcc G (p j) q‖ ≤
          ‖zaF (zcc G (p j) q)
            (-(zcE (p a.1) (p j) (ξ a) q).2,
              (zcE (p a.1) (p j) (ξ a) q).1)‖ :=by
  obtain ⟨d,L,hd,hL,hbound⟩:=zW2 p ψ hsource hcompact
  let e:=d^2*ε/(4*L^2)
  have he:0 < e:=div_pos (mul_pos (sq_pos_of_pos hd) hε)
    (mul_pos (by norm_num) (sq_pos_of_pos hL))
  refine ⟨e,he,?_⟩
  intro h s ξ G hG hlocal a j q ha hq
  have hqa:q∈ tsupport (ψ a.1):=
    zj8 (p a.1) (ψ a.1) (s a.1) h a.2.1 ha.2
  have hap:q∈ (ccV (p a.1)).source:=by
    rw [zcD]
    exact hsource a.1 hqa
  have hjp:q∈ (ccV (p j)).source:=by
    rw [zcD]
    exact hsource j hq
  have hc:=hbound j a.1 (ccV (p j) q) ⟨q,⟨hq,hqa⟩,rfl⟩
  have hl:=hlocal a q ha
  exact (zQ1 hG (p a.1) (p j) hjp hap (ξ a)
    hd hL hε hl.1 hc.1 hc.2 hl.2.1 hl.2.2).2.1
lemma zRn (q p:M) (ξ:SM.Base) (w:ℝ) {a:M}
    (hap:a∈ (ccV p).source) (haq:a∈ (ccV q).source):
    zcE q p (w • ξ) a=w • zcE q p ξ a:=by
  have he:zdH q (w • ξ)=w • zdH q ξ:=by
    funext z
    simp only [zdH,Function.comp_apply,zg6,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul,Pi.smul_apply]
    ring
  unfold zcE
  rw [he]
  change zaz (w • (zdH q ξ ∘ (ccV p).symm))
    (ccV p a)=_
  exact zqB (zvF q p ξ hap haq) w
end SR
end
section
open Set Manifold Filter
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open SM RM zai JP JP.Perturbation
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZPk (i k:A.centers) (ξ:SM.Base)
    (houter: ∀ j p,p∈ tsupport (A.weight j)→ A.outer j=ᶠ[𝓝 p] (fun _=>1))
    {p:M} (hpi:p∈ tsupport (A.weight i)) (hpk:p∈ tsupport (A.weight k)):
    zaz (A.zab k
      (restore (i:M) (A.outer i) (za5 ξ ∘ pI)))
      (ccV (k:M) p)=zcE (i:M) (k:M) ξ p:=by
  have hi:restore (i:M) (A.outer i) (za5 ξ ∘ pI)=ᶠ[𝓝 p]
      zdH (i:M) ξ:=by
    filter_upwards [houter i p hpi,
      (chart (i:M)).open_source.mem_nhds (A.weight_support i hpi)] with x ho hx
    rw [restore,indicator_of_mem hx,ho,one_smul]
    rfl
  have hpK:p∈ (ccV (k:M)).source:=by
    simpa only [zcD,chart_source] using A.weight_support k hpk
  have hc:=(ccV (k:M)).continuousAt_symm
    ((ccV (k:M)).map_source hpK)
  have ht:Tendsto (ccV (k:M)).symm
      (𝓝 (ccV (k:M) p)) (𝓝 p):=by
    simpa only [ContinuousAt,(ccV (k:M)).left_inv hpK] using hc
  have he:=(A.ZiI
    (restore (i:M) (A.outer i) (za5 ξ ∘ pI)) k
      (houter k) hpk).trans (hi.comp_tendsto ht)
  unfold zaz zcE
  rw [he.fderiv_eq (𝕜:=ℝ)]
  rfl
variable [CompactSpace M]
lemma ZPr {ι:Type*} [Fintype ι] [DecidableEq ι]
    (i:ι→ A.centers) (ξ:ι→ SM.Base) (S:ι→ Set M)
    (hS: ∀ a,IsClosed (S a)) (hSi: ∀ a,S a ⊆ tsupport (A.weight (i a)))
    (houter: ∀ j p,p∈ tsupport (A.weight j)→ A.outer j=ᶠ[𝓝 p] (fun _=>1))
    (F:M→ Space) {ε:ℝ}
    (hpure: ∀ a k p,p∈ S a→ p∈ tsupport (A.weight k)→
      ε*‖zak (sC ∘ A.zab k F) (ccV (k:M) p)‖ ≤
        ‖zaF
          (zak (sC ∘ A.zab k F) (ccV (k:M) p))
          (-(zcE (i a:M) (k:M) (ξ a) p).2,
            (zcE (i a:M) (k:M) (ξ a) p).1)‖)
    (hpairs: ∀ a b k p,a≠ b→ p∈ S a→ p∈ S b→ p∈ tsupport (A.weight k)→
      let B:=zak (sC ∘ A.zab k F) (ccV (k:M) p)
      let u:=zcE (i a:M) (k:M) (ξ a) p
      let v:=zcE (i b:M) (k:M) (ξ b) p
      ε*‖B‖ ≤ ‖zaF B (-(u+v).2,(u+v).1)‖ ∧
      ε*‖B‖ ≤ ‖zaF B (-(u-v).2,(u-v).1)‖):
    let φ:=fun a=>restore (i a:M) (A.outer (i a)) (za5 (ξ a) ∘ pI)
    ∀ k l y,y∈ (zad (A.zcT S hS k l):Set SM.Base)→
      ε*‖zak (sC ∘ A.zab k F) y‖ ≤
        ‖zaF (zak (sC ∘ A.zab k F) y)
          (-(zaz (zaB (A.zc8 φ k l)) y).2,
            (zaz (zaB (A.zc8 φ k l)) y).1)‖ :=by
  intro φ k l y hy
  change y∈ pI '' ((chart (k:M)) ''
    (tsupport (A.weight k) ∩ zr6 S l)) at hy
  rcases hy with ⟨_,⟨p,⟨hpk,hpl⟩,rfl⟩,rfl⟩
  have he:zaB (A.zc8 φ k l)=
      zgv (fun a=>A.zab k (φ a)) l:=by
    funext x
    simp only [zaB,zc8,Function.comp_apply,
      LinearIsometryEquiv.apply_symm_apply]
  rw [he]
  change ε*‖zak (sC ∘ A.zab k F)
    (ccV (k:M) p)‖ ≤
    ‖zaF (zak (sC ∘ A.zab k F)
      (ccV (k:M) p))
      (-(zaz (zgv (fun a=>A.zab k (φ a)) l)
          (ccV (k:M) p)).2,
        (zaz (zgv (fun a=>A.zab k (φ a)) l)
          (ccV (k:M) p)).1)‖
  have hd (a:ι):DifferentiableAt ℝ (A.zab k (φ a))
      (ccV (k:M) p):=by
    have hs:=A.zbl k (ze2 (i a:M) (A.outer_smooth (i a))
      (A.outer_support (i a)) ((za5 (ξ a)).contDiff.comp pI.contDiff))
    exact hs.differentiable (by simp) _
  have hder (a:ι) (ha:p∈ S a):
      zaz (A.zab k (φ a)) (ccV (k:M) p)=
        zcE (i a:M) (k:M) (ξ a) p:=
    A.ZPk (i a) k (ξ a) houter (hSi a ha) hpk
  rcases l with a | ⟨a,b,c⟩
  · change ε*‖_‖ ≤ ‖zaF _
      (-(zaz ((2:ℝ) • A.zab k (φ a)) _).2,
        (zaz ((2:ℝ) • A.zab k (φ a)) _).1)‖
    rw [zqB (hd a) 2,hder a hpl,zAq]
    have hh:=hpure a k p hpl hpk
    nlinarith [norm_nonneg (zaF
      (zak (sC ∘ A.zab k F) (ccV (k:M) p))
      (-(zcE (i a:M) (k:M) (ξ a) p).2,
        (zcE (i a:M) (k:M) (ξ a) p).1))]
  · have hh:=hpairs a b.1 k p b.2.symm hpl.1 hpl.2 hpk
    cases c
    · change ε*‖_‖ ≤ ‖zaF _
        (-(zaz (A.zab k (φ a)+A.zab k (φ b.1)) _).2,
          (zaz (A.zab k (φ a)+A.zab k (φ b.1)) _).1)‖
      rw [zM9 (hd a) (hd b.1),hder a hpl.1,hder b.1 hpl.2]
      exact hh.1
    · change ε*‖_‖ ≤ ‖zaF _
        (-(zaz (A.zab k (φ a)-A.zab k (φ b.1)) _).2,
          (zaz (A.zab k (φ a)-A.zab k (φ b.1)) _).1)‖
      rw [zNb (hd a) (hd b.1),hder a hpl.1,hder b.1 hpl.2]
      exact hh.2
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
omit [CompactSpace M] in
lemma ZAt (s:A.centers→ Finset Index):
    Function.Injective (A.zhK (s:=s)):=by
  rintro ⟨i,a,j⟩ ⟨k,b,l⟩ h
  have hik:i=k:=congrArg Prod.fst h
  subst k
  have hab:a=b:=Subtype.ext (congrArg (fun x=>x.2.1) h)
  have hjl:j=l:=congrArg (fun x=>x.2.2) h
  subst b
  subst l
  rfl
public def zo1 (h:ℝ) {s:A.centers→ Finset Index} (a:A.zem s):Set M:=
  tsupport (zds (a.1:M) (A.weight a.1) (s a.1) h a.2.1.val)
public def zn1 {s:A.centers→ Finset Index}
    (ξ:zcQ (ι:=A.centers)→ SM.Base)
    (w:zcQ (ι:=A.centers)→ ℝ) (a:A.zem s):M→ ℝ:=
  restore (a.1:M) (A.outer a.1)
    (za5 (w (A.zhK a) • ξ (A.zhK a)) ∘ pI)
lemma ZAD
    (houter: ∀ j p,p∈ tsupport (A.weight j)→ A.outer j=ᶠ[𝓝 p] (fun _=>1))
    {ε κ:ℝ} (hε:0 < ε) (hκ:0 < κ):
    ∃ e:ℝ,0 < e∧ ∀ (h:ℝ) (s:A.centers→ Finset Index)
      (ξ:zcQ (ι:=A.centers)→ SM.Base)
      (w:zcQ (ι:=A.centers)→ ℝ),(∀ a,1≤ w a)→
      ∀ G:M→ Space,ContMDiff pM sM ∞ G→
      (∀ a p,zhb (fun i:A.centers=>(i:M)) A.weight s h a p→
        zk9 G (a.1:M) p≠ 0∧zcc G (a.1:M) p≠ 0∧
        ε*‖zcc G (a.1:M) p‖ ≤
          ‖zaF (zcc G (a.1:M) p) (-(ξ a).2,(ξ a).1)‖)→
      zk5 (fun i:A.centers=>(i:M)) A.weight s h κ ξ w G→
      ∀ k l y,y∈ (zad (A.zcT
        (A.zo1 h (s:=s)) (fun _=>isClosed_tsupport _) k l):Set SM.Base)→
        e*‖zak (sC ∘ A.zab k G) y‖ ≤
          ‖zaF (zak (sC ∘ A.zab k G) y)
            (-(zaz (zaB
              (A.zc8 (A.zn1 ξ w (s:=s)) k l)) y).2,
              (zaz (zaB
                (A.zc8 (A.zn1 ξ w (s:=s)) k l)) y).1)‖ :=by
  classical
  have hsource (i:A.centers):tsupport (A.weight i) ⊆ (chartAt Plane (i:M)).source:=
    by simpa only [chart_source] using A.weight_support i
  obtain ⟨e,he,htransfer⟩:=ZxX
    (fun i:A.centers=>(i:M)) A.weight hsource
    (fun i=>HasCompactSupport.of_compactSpace (A.weight i)) hε
  refine ⟨min e κ,lt_min he hκ,?_⟩
  intro h s ξ w hw G hG hlocal hpairs
  have hlocalw (a:zcQ (ι:=A.centers)) (p:M)
      (ha:zhb (fun i:A.centers=>(i:M)) A.weight s h a p):
      zk9 G (a.1:M) p≠ 0∧zcc G (a.1:M) p≠ 0∧
      ε*‖zcc G (a.1:M) p‖ ≤
        ‖zaF (zcc G (a.1:M) p)
          (-(w a • ξ a).2,(w a • ξ a).1)‖ :=by
    obtain ⟨hg,hb,hm⟩:=hlocal a p ha
    refine ⟨hg,hb,?_⟩
    rw [zAq]
    have hw2:1≤ (w a)^2:=by nlinarith [hw a]
    have hn:=norm_nonneg
      (zaF (zcc G (a.1:M) p) (-(ξ a).2,(ξ a).1))
    nlinarith
  have hS (a:A.zem s):A.zo1 h a ⊆ tsupport (A.weight a.1):=
    zj8 (a.1:M) (A.weight a.1) (s a.1) h a.2.1.val
  have hactive (a:A.zem s) (p:M) (ha:p∈ A.zo1 h a):
      zhb (fun i:A.centers=>(i:M)) A.weight s h (A.zhK a) p:=
    ⟨a.2.1.property,ha⟩
  have hB (k:A.centers) (p:M) (hp:p∈ tsupport (A.weight k)):
      zak (sC ∘ A.zab k G) (ccV (k:M) p)=
        zcc G (k:M) p:=
    (zg8
      (A.zki G k (houter k) hp)).eq_of_nhds
  apply A.ZPr (fun a:A.zem s=>a.1)
    (fun a=>w (A.zhK a) • ξ (A.zhK a))
    (A.zo1 h) (fun _=>isClosed_tsupport _) hS houter G
  · intro a k p ha hp
    rw [hB k p hp]
    exact (mul_le_mul_of_nonneg_right (min_le_left e κ) (norm_nonneg _)).trans
      (htransfer h s (fun a=>w a • ξ a) G hG hlocalw (A.zhK a) k p
        (hactive a p ha) hp)
  · intro a b k p hab ha hb hp
    have has:=hsource a.1 (hS a ha)
    have hbs:=hsource b.1 (hS b hb)
    have hks:=hsource k hp
    have has':p∈ (ccV (a.1:M)).source:=by
      simpa only [zcD] using has
    have hbs':p∈ (ccV (b.1:M)).source:=by
      simpa only [zcD] using hbs
    have hks':p∈ (ccV (k:M)).source:=by
      simpa only [zcD] using hks
    dsimp only
    rw [hB k p hp,
      zRn (a.1:M) (k:M) _ _ hks' has',
      zRn (b.1:M) (k:M) _ _ hks' hbs']
    have hh:=hpairs (A.zhK a) (A.zhK b) k p
      (fun heq=>hab (A.ZAt s heq)) (hactive a p ha) (hactive b p hb) hp
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_right e κ) (norm_nonneg _)).trans hh.1,
      (mul_le_mul_of_nonneg_right (min_le_right e κ) (norm_nonneg _)).trans hh.2.1⟩
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology NNReal
namespace SR
namespace FS
open JP JP.Perturbation zae zbj zai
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
lemma ZxI
    {a:A.centers→ Finset Index} {h:ℝ}
    {G:A.centers→ JP.Base→ JP.Space} {hG: ∀ i,ContDiff ℝ ∞ (G i)}
    {φ: ∀ i,((a i) × Fin 3)→ JP.Base→ ℝ} {τ:ℝ} {s:ℝ≥0}
    {c: ∀ i j,zau za8 0 (G i) (hG i) (φ i j)
      (A.zif i (a i) h j.1.val) τ s}
    {r:A.centers→ ℝ} {ρ R:ℝ} {reference:A.centers→ SM.Base→ Tensor}
    (d: ∀ i j,zbM (c i j) (r i) ρ R (reference i))
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (u: ∀ x:M,CT x)
    (i:A.centers) (j:(a i) × Fin 3):
    tsupport (A.ziM d hρ δ q u i j) ⊆
      A.zo1 h ⟨i,j⟩:=by
  exact A.ZPg i (a i) h j.1.val
    ((d i j).zcj hρ δ q (A.zaw i u))
    ((d i j).zcj hρ δ q (A.zaw i u)).tsupport_subset
omit [CompactSpace M] in
lemma ZxJ
    {a:A.centers→ Finset Index}
    (φ: ∀ i,((a i) × Fin 3)→ JP.Base→ ℝ)
    (ξ:zcQ (ι:=A.centers)→ SM.Base)
    (w:zcQ (ι:=A.centers)→ ℝ)
    (hφ: ∀ i j,φ i j=za5 (w (i,j.1.val,j.2) • ξ (i,j.1.val,j.2)) ∘
      pI) (i:A.centers) (j:(a i) × Fin 3):
    A.ziN (ι:=fun i=>(a i) × Fin 3) (φ:=φ) i j=A.zn1 (s:=a) ξ w ⟨i,j⟩:=by
  simp only [ziN,hφ,zn1,zhK]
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
local instance XqA: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZVX:
    ∃ Dv Dt:ℕ→ ℝ,(∀ m,0≤ Dv m)∧(∀ m,0≤ Dt m)∧
      ∀ {ι:A.centers→ Type*} [∀ i,Fintype (ι i)],
      ∀ (F:M→ Space) (_hF:ContMDiff pM sM ∞ F)
        (φ:(i:A.centers)→ ι i→ SM.Base→ ℝ)
        (_hφ: ∀ i j,ContDiff ℝ ∞ (φ i j))
        (K:(i:A.centers)→ ι i→ TopologicalSpace.Compacts SM.Base),
      (∀ i j,(K i j:Set SM.Base) ⊆
        (zad (A.zan i):Set SM.Base))→
      ∀ τ:ℝ,0 < τ→ τ≤ 1→
      ∀ (X:(i:A.centers)→ ι i→ RM.RField 4),
      (∀ i j,ContDiff ℝ ∞ (X i j))→ (∀ i j,tsupport (X i j) ⊆ K i j)→
      ∀ (target: ∀ i j,zah (F:=zbg) (K i j))
        (Cv Ct:(i:A.centers)→ ι i→ ℕ→ ℝ),
      (∀ i j m,0≤ Cv i j m)→ (∀ i j m,0≤ Ct i j m)→
      (∀ i j m,WE.WB univ τ m (Cv i j m) (X i j))→
      (∀ i j m,WE.WB univ τ m (Ct i j m)
        (RM.zbA (sC ∘ A.zab i F) (X i j) +
          zav.displacement τ (φ i j) (target i j)))→
      ∃ W:M→ RM.RVec 4,ContMDiff pM 𝓘(ℝ,RM.RVec 4) ∞ W∧
        (∀ m,A.WB τ m (Dv m*∑ i:A.centers,∑ j,Cv i j m) W)∧
        (∀ m,A.TW τ m (Dt m*∑ i:A.centers,∑ j,Ct i j m)
          (zbN F (sC.symm ∘ W) +
            A.zba (fun i x=> ∑ j,
              zav.displacement τ (φ i j) (target i j) x))):=by
  classical
  choose Dv hDv hv using fun m=>A.ztf (V:=RM.RVec 4) m
  choose Dt hDt ht using fun m=>A.zEq m
  refine ⟨Dv,Dt,hDv,hDt,?_⟩
  intro ι inst F hF φ hφ K hK τ hτ hτ1 X hX hsp target Cv Ct hCv hCt hsize hres
  let Y:A.centers→ RM.RField 4:=fun i x=> ∑ j,X i j x
  have hY (i:A.centers):ContDiff ℝ ∞ (Y i):=ContDiff.sum (fun j _=>hX i j)
  have hYs (i:A.centers):tsupport (Y i) ⊆
      (zad (A.zan i):Set SM.Base):=by
    apply closure_minimal _ (zad (A.zan i)).isCompact.isClosed
    intro x hx
    by_contra hn
    apply hx
    apply Finset.sum_eq_zero
    intro j _
    exact image_eq_zero_of_notMem_tsupport (fun hj=>hn (hK i j (hsp i j hj)))
  let T:A.centers→ SM.Base→ Tensor:=fun i x=> ∑ j,
    zav.displacement τ (φ i j) (target i j) x
  have htarget (i:A.centers) (j:ι i):ContDiff ℝ ∞
      (zav.displacement τ (φ i j) (target i j)):=
    contDiffOn_univ.mp (RM.zjq (hφ i j).contDiffOn
      (target i j).contDiff.contDiffOn τ)
  have hT (i:A.centers):ContDiff ℝ ∞ (T i):=ContDiff.sum (fun j _=>htarget i j)
  have hvn (i:A.centers) (m:ℕ):0≤ ∑ j,Cv i j m:=
    Finset.sum_nonneg (fun j _=>hCv i j m)
  have htn (i:A.centers) (m:ℕ):0≤ ∑ j,Ct i j m:=
    Finset.sum_nonneg (fun j _=>hCt i j m)
  have hyv (i:A.centers) (m:ℕ):WE.WB univ τ m
      (∑ j,Cv i j m) (Y i):=
    WE.WB.finset_sum uniqueDiffOn_univ hτ.le Finset.univ _ _
      (fun j _=>(hX i j).contDiffOn) (fun j _=>hsize i j m)
  have hlin (i:A.centers):
      RM.zbA (sC ∘ A.zab i F) (Y i)=
        fun x=> ∑ j,RM.zbA
          (sC ∘ A.zab i F) (X i j) x:=by
    simpa only [zpW,A.zei] using
      ztK za8 0 (A.zaj i F)
        Finset.univ (X i) (hX i)
  have hyr (i:A.centers) (m:ℕ):WE.WB univ τ m
      (∑ j,Ct i j m)
      (RM.zbA (sC ∘ A.zab i F) (Y i)+T i):=by
    have he:(RM.zbA (sC ∘ A.zab i F) (Y i)+T i)=
        fun x=> ∑ j,(RM.zbA
          (sC ∘ A.zab i F) (X i j) x+
            zav.displacement τ (φ i j) (target i j) x):=by
      funext x
      rw [Pi.add_apply,hlin]
      exact Finset.sum_add_distrib.symm
    rw [he]
    exact WE.WB.finset_sum uniqueDiffOn_univ hτ.le Finset.univ _ _
      (fun j _=>(RM.zgJ isOpen_univ
        (sC.contDiff.comp (A.zbl i hF)).contDiffOn
        (hX i j).contDiffOn).add (htarget i j).contDiffOn)
      (fun j _=>hres i j m)
  refine ⟨A.zff Y,A.ztg Y hY,?_,?_⟩
  · intro m
    apply hv m Y τ (∑ i:A.centers,∑ j,Cv i j m) hτ hτ1
      (Finset.sum_nonneg (fun i _=>hvn i m)) hY
    intro i
    exact (hyv i m).mono_const
      (Finset.single_le_sum (fun k _=>hvn k m) (Finset.mem_univ i))
  · intro m
    apply ht m F hF Y hY hYs T hT τ (∑ i:A.centers,∑ j,Ct i j m) hτ hτ1
      (Finset.sum_nonneg (fun i _=>htn i m))
    intro i
    exact (hyr i m).mono_const
      (Finset.single_le_sum (fun k _=>htn k m) (Finset.mem_univ i))
end SmoothingAtlas
end FS
end SR
end
section
open scoped BigOperators
namespace SR
namespace SM
open RM
lemma zXE (n L:ℕ) (B D:ℕ→ ℝ→ ℝ)
    (hB: ∀ m,zar (B m)) (hD: ∀ m,zar (D m))
    (hB1: ∀ m x,1≤ x→ 1≤ B m x) (q m:ℕ):
    zar (fun x=>zmN n L (fun r=>B r x) (fun r=>D r x) q m):=by
  let κ:=fun r x=>max (zcO r (B r x))
    (D r x * zb7 n (r+L) (B (r+L) x))
  let κ₀:=fun r x=>max (zck n r (B r x))
    (D r x * zb7 n (r+L) (B (r+L) x))
  have hκ (r:ℕ):zar (κ r):=
    ((zD1 r).comp (hB r) (hB1 r)).max
      ((hD r).mul ((zwJ n (r+L)).comp (hB (r+L)) (hB1 (r+L))))
  have hκ₀ (r:ℕ):zar (κ₀ r):=
    ((zLo n r).comp (hB r) (hB1 r)).max
      ((hD r).mul ((zwJ n (r+L)).comp (hB (r+L)) (hB1 (r+L))))
  have hi:=(zwJ n m).comp (hB m) (hB1 m)
  have hsum:=zar.sum (Finset.range q)
    (fun i x=>zb7 n m (B m x)*
      zch.zdi (L+1) (fun r=>κ r x) (fun r=>κ₀ r x) i (m+(L+1)))
    (fun i _=>hi.mul (zch.zCJ (L+1) κ κ₀ hκ hκ₀ i (m+(L+1))))
  exact hsum.add ((zH1 n m).comp (hB m) (hB1 m))
end SM
end SR
namespace SR
namespace RM
open SM
lemma Zsr (L:ℕ) (B D:ℕ→ ℝ→ ℝ) (N:ℝ→ ℝ)
    (hB: ∀ m,zar (B m)) (hD: ∀ m,zar (D m))
    (hN:zar N) (hB1: ∀ m x,1≤ x→ 1≤ B m x) (q m:ℕ):
    zar (fun x=>zi1 L (fun r=>B r x) (fun r=>D r x) q m (N x)):=by
  exact ((za4 zero_le_one).add
    (zXE 4 L B D hB hD hB1 q m)).mul
      (((za4 (Real.sqrt_nonneg 2)).mul
        (za4 (show (0:ℝ)≤ 2^(m+(q+1)*(L+1)) by positivity))).mul hN)
end RM
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
namespace Perturbation
open RM SM
public def zsm (C J N:ℕ→ ℝ) (q m:ℕ):ℝ:=
  (m.factorial:ℝ)*(2^m*(zoW 4 0 C (fun _=>0) q m*N (m+q+1)))*J m^m
public def zuu (C J N:ℕ→ ℝ) (q m:ℕ):ℝ:=
  zd6 m (J m) (J (m+1)) * (2^m *
    zch.zdi 1 (fun r=>zcO r (C r))
      (fun r=>zcO r (C r)*N (r+1)) q m)
lemma ZES (C J N:ℕ→ ℝ→ ℝ)
    (hC: ∀ m,zar (C m)) (hJ: ∀ m,zar (J m))
    (hN: ∀ m,zar (N m))
    (hC1: ∀ m x,1≤ x→ 1≤ C m x) (q m:ℕ):
    zar (fun x=>zsm
      (fun r=>C r x) (fun r=>J r x) (fun r=>N r x) q m):=by
  have hz: ∀ m:ℕ,zar (fun _:ℝ=>(0:ℝ)):=
    fun _=>za4 le_rfl
  exact ((za4 (Nat.cast_nonneg m.factorial)).mul
    ((za4 (show (0:ℝ)≤ 2^m by positivity)).mul
      ((Zzh 4 0 C (fun _ _=>0) hC hz hC1 q m).mul
        (hN (m+q+1))))).mul ((hJ m).pow m)
lemma ZER (C J N:ℕ→ ℝ→ ℝ)
    (hC: ∀ m,zar (C m)) (hJ: ∀ m,zar (J m))
    (hN: ∀ m,zar (N m))
    (hC1: ∀ m x,1≤ x→ 1≤ C m x) (q m:ℕ):
    zar (fun x=>zuu
      (fun r=>C r x) (fun r=>J r x) (fun r=>N r x) q m):=by
  have he (r:ℕ):=(zD1 r).comp (hC r) (hC1 r)
  have hb:=zch.zCJ 1
    (fun r x=>zcO r (C r x))
    (fun r x=>zcO r (C r x)*N (r+1) x) he
    (fun r=>(he r).mul (hN (r+1))) q m
  have ht:zar (fun x=>zd6 m (J m x) (J (m+1) x)):=by
    unfold zd6
    exact (za4 (show (0:ℝ)≤ 4 by norm_num)).mul
      (((za4 (show (0:ℝ)≤ 2^m by positivity)).mul
        (((za4 (show (0:ℝ)≤ 2^m by positivity)).mul
          ((za4 (Nat.cast_nonneg m.factorial)).mul ((hJ m).pow m))).mul
            (hJ (m+1)))).mul (hJ (m+1)))
  exact ht.mul ((za4 (show (0:ℝ)≤ 2^m by positivity)).mul hb)
end Perturbation
end JP
end SR
end
section
open scoped ContDiff NNReal BigOperators
namespace SR
namespace RM
lemma Zme (ι:Type*) [Fintype ι] [DecidableEq ι]:
    Fintype.card (zb4 ι)≤ Fintype.card ι + 2*(Fintype.card ι)^2:=by
  change Fintype.card (ι ⊕ (Σ i:ι,{j:ι // j≠ i} × Bool))≤ _
  rw [Fintype.card_sum,Fintype.card_sigma]
  apply Nat.add_le_add_left
  calc
    (∑ i:ι,Fintype.card ({j:ι // j≠ i} × Bool))≤
        ∑ _i:ι,Fintype.card ι*2:=by
      apply Finset.sum_le_sum
      intro i _
      rw [Fintype.card_prod,Fintype.card_bool]
      exact Nat.mul_le_mul_right 2 (Fintype.card_subtype_le _)
    _=2*(Fintype.card ι)^2:=by simp; ring
end RM
end SR
namespace SR
namespace JP
namespace Perturbation
namespace zau
open SM RM
variable {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:TopologicalSpace.Compacts Base} {τ:ℝ} {s:ℝ≥0}
lemma ZFg (c:zau za8 0 G hG φ K τ s)
    (hD: ∀ m,c.D m=0) (q m:ℕ):
    c.zfO q m=zsm c.C c.J (fun _=>1) q m:=by
  have hD':c.D=(fun _=>0):=funext hD
  simp only [zfO,zsm,zk2,hD',mul_one]
  ring
lemma ZFf (c:zau za8 0 G hG φ K τ s)
    (hD: ∀ m,c.D m=0) (q m:ℕ):
    c.zjE q m=zuu c.C c.J (fun _=>1) q m:=by
  have hκ:c.κ=fun r=>zcO r (c.C r):=by
    funext r
    simp only [κ,hD r,zero_mul,max_eq_left (zhv r (c.nonnegC r))]
  simp only [zjE,zuu,hκ,zk2,
    Nat.zero_add,mul_one]
  ring
end zau
end Perturbation
end JP
end SR
end
section
open Set TopologicalSpace
open scoped ContDiff BigOperators NNReal
namespace SR
namespace zai
open JP JP.Perturbation zae WE
 public def splitInputBudget (q m:ℕ) (I S:ℕ→ ℝ):ℝ:=
  let k:=zau.za0 (P:=za8) q m
  zd6 k (I k) (I (k+1))*S k
 public def splitSizeBudget (q m:ℕ) (C J I S:ℕ→ ℝ):ℝ:=
  max 1 (zsm C J (fun _=>1) q m)*splitInputBudget q m I S
 public def splitResidualBudget (q m:ℕ) (C J I S:ℕ→ ℝ):ℝ:=
  max 1 (zuu C J (fun _=>1) q m)*splitInputBudget q m I S
 theorem explicit_finite_split_cancellation {ι:Type*} [Fintype ι]
    {G:JP.Base→ JP.Space} (hG:ContDiff ℝ ∞ G)
    (φ:JP.Base→ ℝ) (K:Compacts SM.Base)
    (L:ι→ Compacts JP.Base)
    (T:(i:ι)→ zah (F:=zbg) K→ₗ[ℝ]
      zah (F:=zbg) (zad (L i)))
    {τ:ℝ} {s:ℝ≥0}
    (c:(i:ι)→ zau za8 0 G hG φ (L i) τ s)
    (hτ:0 < τ) (hs:0 < (s:ℝ)) (hτs:τ≤ s) (hs1:s≤ 1)
    (hLK: ∀ i,(zad (L i):Set SM.Base) ⊆ K)
    (C J I S:ℕ→ ℝ) (hI: ∀ m,1≤ I m) (hS: ∀ m,1≤ S m)
    (hc: ∀ i,(c i).C=C∧(c i).D=(fun _=>0)∧(c i).J=J)
    (hi: ∀ i m j,1≤ j→ j≤ m→ ∀ x∈ (c i).e.target,
      ‖iteratedFDerivWithin ℝ j (c i).e.symm (c i).e.target x‖ ≤ I m)
    (hT: ∀ m i A,zal (zad (L i)) s m (T i A)≤
      S m * zal K s m A)
    (hsum: ∀ A x,∑ i,T i A x=A x) (q:ℕ)
    (A:zah (F:=zbg) K):
    ∃ X:RM.RField 4,ContDiff ℝ ∞ X∧tsupport X ⊆ K∧
      (∀ m,SR.WE.WB univ τ m
        ((Fintype.card ι:ℝ)*splitSizeBudget q m C J I S *
          zal K s (zau.za0
            (P:=za8) q m) A) X)∧
      (∀ m,SR.WE.WB univ τ m
        ((τ/s)^(q+1)*(Fintype.card ι:ℝ)*splitResidualBudget q m C J I S *
          zal K s (zau.za0
            (P:=za8) q m) A)
        (RM.zbA (G ∘ pI.symm) X +
          zav.displacement τ (zaB φ) A)):=by
  classical
  have hsmall:τ/s+(0:ℝ)/τ^zaK za8≤ 1:=by
    simpa only [zero_div,add_zero] using (div_le_one₀ hs).mpr hτs
  obtain ⟨X,hX,hsp,hb,hr⟩:=zt3 za8 0 hG
    (fun _:ι=>φ) L c hτ hs hτs hs1 le_rfl hsmall (fun i=>T i A) q
  have hn (i:ι) (m:ℕ):(c i).norm (T i A) m≤
      (zd6 m (I m) (I (m+1))*S m)*zal K s m A:=by
    have hh:=(c i).zAp hs hs1 I hI (hi i) m
      (mul_nonneg (zero_le_one.trans (hS m)) (apply_nonneg _ _)) (T i A)
      ((zdl s m (T i A)).mono_const (hT m i A))
    simpa only [mul_assoc] using hh
  have hsize (i:ι) (m:ℕ):(c i).size (T i A) q m≤
      splitSizeBudget q m C J I S * zal K s
        (zau.za0 (P:=za8) q m) A:=by
    rw [(c i).zxM]
    calc
      _≤ (c i).zfO q m * (splitInputBudget q m I S *
          zal K s
            (zau.za0 (P:=za8) q m) A):=
        mul_le_mul_of_nonneg_left (hn i _) ((c i).zsV q m)
      _≤ max 1 (zsm C J (fun _=>1) q m) *
          (splitInputBudget q m I S * zal K s
            (zau.za0 (P:=za8) q m) A):=by
        have hf:(c i).zfO q m≤
            max 1 (zsm C J (fun _=>1) q m):=by
          rw [(c i).ZFg (fun r=>congrFun (hc i).2.1 r),
            (hc i).1,(hc i).2.2]
          exact le_max_right _ _
        apply mul_le_mul_of_nonneg_right hf
        exact mul_nonneg (mul_nonneg (zjc _
          (zero_le_one.trans (hI _)) (zero_le_one.trans (hI _)))
            (zero_le_one.trans (hS _))) (apply_nonneg _ _)
      _=_:=by unfold splitSizeBudget; ring
  have hres (i:ι) (m:ℕ):(c i).residual (T i A) q m≤
      (τ/s)^(q+1)*splitResidualBudget q m C J I S * zal K s
        (zau.za0 (P:=za8) q m) A:=by
    rw [(c i).zxA]
    simp only [zero_div,add_zero]
    calc
      _≤ (τ/s)^(q+1)*(c i).zjE q m * (splitInputBudget q m I S *
          zal K s
            (zau.za0 (P:=za8) q m) A):=
        mul_le_mul_of_nonneg_left (hn i _) (mul_nonneg
          (pow_nonneg (div_nonneg hτ.le hs.le) _) ((c i).zBr q m))
      _≤ (τ/s)^(q+1)*max 1 (zuu C J (fun _=>1) q m) *
          (splitInputBudget q m I S * zal K s
            (zau.za0 (P:=za8) q m) A):=by
        apply mul_le_mul_of_nonneg_right
        · apply mul_le_mul_of_nonneg_left _ (pow_nonneg (div_nonneg hτ.le hs.le) _)
          rw [(c i).ZFf (fun r=>congrFun (hc i).2.1 r),
            (hc i).1,(hc i).2.2]
          exact le_max_right _ _
        · exact mul_nonneg (mul_nonneg (zjc _
            (zero_le_one.trans (hI _)) (zero_le_one.trans (hI _)))
              (zero_le_one.trans (hS _))) (apply_nonneg _ _)
      _=_:=by unfold splitResidualBudget; ring
  have hdisp (x:SM.Base):
      ∑ i,zav.displacement τ (zaB φ) (T i A) x=
        zav.displacement τ (zaB φ) A x:=by
    simp only [zav.displacement]
    rw [← zav.zBg,hsum A x]
  refine ⟨X,hX,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩:=mem_iUnion.mp (hsp hx)
    exact hLK i hi
  · intro m
    apply (hb m).mono_const
    calc
      _≤ ∑ _i:ι,splitSizeBudget q m C J I S * zal K s
          (zau.za0 (P:=za8) q m) A:=
        Finset.sum_le_sum (fun i _=>hsize i m)
      _=_:=by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring
  · intro m
    have hsumres:(∑ i,(c i).residual (T i A) q m)≤
        (τ/s)^(q+1)*(Fintype.card ι:ℝ)*splitResidualBudget q m C J I S *
          zal K s (zau.za0
            (P:=za8) q m) A:=by
      calc
        _≤ ∑ _i:ι,(τ/s)^(q+1)*splitResidualBudget q m C J I S *
            zal K s (zau.za0
              (P:=za8) q m) A:=
          Finset.sum_le_sum (fun i _=>hres i m)
        _=_:=by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring
    simpa only [zpW,hdisp,Pi.add_def] using
      (hr m).mono_const hsumres
end zai
end SR
end
section
namespace SR
namespace zai
open JP JP.Perturbation RM
lemma ZT1 (m:ℕ) (I J:ℝ→ ℝ)
    (hI:zar I) (hJ:zar J):
    zar (fun x=>zd6 m (I x) (J x)):=by
  unfold zd6
  repeat first
    | exact hI
    | exact hJ
    | apply zar.mul
    | apply zar.pow
    | (apply za4; positivity)
lemma Zgx (q m:ℕ) (I S:ℕ→ ℝ→ ℝ)
    (hI: ∀ j,zar (I j)) (hS: ∀ j,zar (S j)):
    zar (fun x=>splitInputBudget q m (fun j=>I j x) (fun j=>S j x)):=by
  unfold splitInputBudget
  exact (ZT1 _ _ _ (hI _) (hI _)).mul (hS _)
lemma ZSx (q m:ℕ) (C J I S:ℕ→ ℝ→ ℝ)
    (hC: ∀ j,zar (C j)) (hJ: ∀ j,zar (J j))
    (hI: ∀ j,zar (I j)) (hS: ∀ j,zar (S j))
    (hC1: ∀ j x,1≤ x→ 1≤ C j x):
    zar (fun x=>splitSizeBudget q m
      (fun j=>C j x) (fun j=>J j x) (fun j=>I j x) (fun j=>S j x)):=by
  exact ((za4 zero_le_one).max
    (ZES C J (fun _ _=>1) hC hJ
      (fun _=>za4 zero_le_one) hC1 q m)).mul
        (Zgx q m I S hI hS)
lemma ZSw (q m:ℕ) (C J I S:ℕ→ ℝ→ ℝ)
    (hC: ∀ j,zar (C j)) (hJ: ∀ j,zar (J j))
    (hI: ∀ j,zar (I j)) (hS: ∀ j,zar (S j))
    (hC1: ∀ j x,1≤ x→ 1≤ C j x):
    zar (fun x=>splitResidualBudget q m
      (fun j=>C j x) (fun j=>J j x) (fun j=>I j x) (fun j=>S j x)):=by
  exact ((za4 zero_le_one).max
    (ZER C J (fun _ _=>1) hC hJ
      (fun _=>za4 zero_le_one) hC1 q m)).mul
        (Zgx q m I S hI hS)
end zai
end SR
end
section
open Set Filter TopologicalSpace
open scoped ContDiff Topology
namespace SR
namespace zai
open SM
public structure zys (φ:Base→ ℝ) where
  chart:OpenPartialHomeomorph Base Base
  phase: ∀ x,(chart x).1=φ x
  smooth:ContDiff ℝ ∞ chart
  smoothInverse:ContDiff ℝ ∞ chart.symm
  sourceCompact:Compacts Base
  targetCompact:Compacts Base
  sourceBound:chart.source ⊆ sourceCompact
  targetBound:chart.target ⊆ targetCompact
 theorem exists_noncriticalPhaseChart {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    {p:Base} (hp:zaz φ p≠ 0):
    ∃ c:zys φ,p∈ c.chart.source:=by
  obtain ⟨e,hep,hphase,he,hi⟩:=zWt hφ hp
  obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.mp e.open_source p hep
  let V:=Metric.ball p (r/2)
  let KE:=Metric.closedBall p (r/2)
  have hKE:IsCompact KE:=isCompact_closedBall p (r/2)
  let KV:=e '' KE
  have hKV:IsCompact KV:=hKE.image he.continuous
  let d:=e.restrOpen V Metric.isOpen_ball
  refine ⟨⟨d,hphase,he,hi,⟨KE,hKE⟩,⟨KV,hKV⟩,?_,?_⟩,?_⟩
  · intro x hx
    exact Metric.ball_subset_closedBall hx.2
  · intro y hy
    refine ⟨d.symm y,Metric.ball_subset_closedBall (d.map_target hy).2,?_⟩
    exact d.right_inv hy
  · exact ⟨hep,Metric.mem_ball_self (by linarith)⟩
 theorem finite_noncritical_phase_cover {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    (K:Compacts Base) (hφK: ∀ p∈ (K:Set Base),zaz φ p≠ 0):
    ∃ (t:Finset K) (c:t→ zys φ),
      (K:Set Base) ⊆ ⋃ i:t,(c i).chart.source:=by
  classical
  choose c hc using fun p:K=>exists_noncriticalPhaseChart hφ (hφK p p.property)
  have hcover:(K:Set Base) ⊆ ⋃ p:K,(c p).chart.source:=by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p,hp⟩,hc ⟨p,hp⟩⟩
  obtain ⟨t,ht⟩:=K.isCompact.elim_finite_subcover (fun p:K=>(c p).chart.source)
    (fun p=>(c p).chart.open_source) hcover
  refine ⟨t,fun i=>c i.val,?_⟩
  intro p hp
  obtain ⟨i,hit,hi⟩:=mem_iUnion₂.mp (ht hp)
  exact mem_iUnion.mpr ⟨⟨i,hit⟩,hi⟩
end zai
end SR
end
section
open scoped ContDiff
namespace SR
namespace RM
open SM
public def zl8 (A:Base→L[ℝ] Base):Base→L[ℝ] Base:=
  (((A dy).2 • ContinuousLinearMap.fst ℝ ℝ ℝ -
    (A dy).1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (-(A dx).2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (A dx).1 • ContinuousLinearMap.snd ℝ ℝ ℝ))
lemma zFE (A:Base→L[ℝ] Base) (v:Base):
    zl8 A v=((A dy).2*v.1-(A dy).1*v.2,
      -(A dx).2*v.1+(A dx).1*v.2):=rfl
lemma ZJr (A:Base→L[ℝ] Base):
    (zl8 A).comp A=zbJ A • ContinuousLinearMap.id ℝ Base:=by
  apply ContinuousLinearMap.ext
  intro v
  change zl8 A (A v)=zbJ A • v
  rw [zFE,zEP A v]
  apply Prod.ext <;>
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,zbJ] <;> ring
lemma ZcA (A:Base→L[ℝ] Base):‖zl8 A‖ ≤ 2*‖A‖ :=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [zFE,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
  have hdx:‖A dx‖ ≤ ‖A‖ :=by simpa [dx] using A.le_opNorm dx
  have hdy:‖A dy‖ ≤ ‖A‖ :=by simpa [dy] using A.le_opNorm dy
  have ha:=(norm_fst_le (A dx)).trans hdx
  have hb:=(norm_snd_le (A dx)).trans hdx
  have hc:=(norm_fst_le (A dy)).trans hdy
  have hd:=(norm_snd_le (A dy)).trans hdy
  have hv1:=norm_fst_le v
  have hv2:=norm_snd_le v
  simp only [Real.norm_eq_abs] at ha hb hc hd hv1 hv2
  constructor
  · calc
      _≤ |(A dy).2*v.1|+|(A dy).1*v.2| :=abs_sub _ _
      _≤ ‖A‖*‖v‖+‖A‖*‖v‖ :=by rw [abs_mul,abs_mul]; gcongr
      _=_:=by ring
  · calc
      _≤ |-(A dx).2*v.1|+|(A dx).1*v.2| :=abs_add_le _ _
      _≤ ‖A‖*‖v‖+‖A‖*‖v‖ :=by rw [abs_mul,abs_neg,abs_mul]; gcongr
      _=_:=by ring
public def zFD:(Base→L[ℝ] Base)→L[ℝ] (Base→L[ℝ] Base):=
  LinearMap.mkContinuous
    { toFun:=zl8
      map_add':=by
        intro A B
        apply ContinuousLinearMap.ext
        intro v
        change zl8 (A+B) v=zl8 A v + zl8 B v
        simp only [zFE,add_apply,Prod.fst_add,Prod.snd_add]
        ext <;> dsimp <;> ring
      map_smul':=by
        intro c A
        apply ContinuousLinearMap.ext
        intro v
        change zl8 (c • A) v=c • zl8 A v
        simp only [zFE,smul_apply,Prod.smul_fst,
          Prod.smul_snd,smul_eq_mul,Prod.smul_mk]
        ext <;> dsimp <;> ring }
    2 ZcA
lemma ZJq:‖zFD‖ ≤ 2:=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) ZcA
lemma ZB2 (A:Base→L[ℝ] Base) (hA:zbJ A≠ 0):
    ((zbJ A)⁻¹ • zl8 A).comp A=ContinuousLinearMap.id ℝ Base:=by
  rw [ContinuousLinearMap.smul_comp,ZJr,smul_smul,inv_mul_cancel₀ hA,one_smul]
end RM
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace RM
open SM WE
public def zzZ (A:Base→ Base→L[ℝ] Base) (x:Base):Base→L[ℝ] Base:=
  (zbJ (A x))⁻¹ • zl8 (A x)
lemma zJy {U:Set Base} {A:Base→ Base→L[ℝ] Base}
    (hA:ContDiffOn ℝ ∞ A U):ContDiffOn ℝ ∞ (fun x=>zbJ (A x)) U:=by
  have hx:ContDiffOn ℝ ∞ (fun x=>A x dx) U:=hA.clm_apply contDiffOn_const
  have hy:ContDiffOn ℝ ∞ (fun x=>A x dy) U:=hA.clm_apply contDiffOn_const
  exact (hx.fst.mul hy.snd).sub (hx.snd.mul hy.fst)
lemma ZqV {U:Set Base} {A:Base→ Base→L[ℝ] Base}
    (hA:ContDiffOn ℝ ∞ A U) (hne: ∀ x∈ U,zbJ (A x)≠ 0):
    ContDiffOn ℝ ∞ (zzZ A) U:=
  ((zJy hA).inv hne).smul
    (zFD.contDiff.comp_contDiffOn hA)
lemma ZXs {U:Set Base} (hU:UniqueDiffOn ℝ U)
    {A:Base→ Base→L[ℝ] Base} (hA:ContDiffOn ℝ ∞ A U)
    {s C:ℝ} {m:ℕ} (hs:0≤ s) (hC:0≤ C)
    (hb:WB U s m C A):
    WB U s m (2^(m+1)*C^2) (fun x=>zbJ (A x)):=by
  have he (v:Base) (hv:‖v‖ ≤ 1) (π:Base→L[ℝ] ℝ) (hπ:‖π‖ ≤ 1):
      WB U s m C (fun x=>π (A x v)):=by
    have hh:=(hb.zIS hU hs hA v).linear hU hs
      (hA.clm_apply contDiffOn_const) π
    apply hh.mono_const
    calc
      ‖π‖*(‖v‖*C)≤ 1*(1*C):=by gcongr
      _=C:=by ring
  have hdx:‖dx‖ ≤ (1:ℝ):=by simp [dx]
  have hdy:‖dy‖ ≤ (1:ℝ):=by simp [dy]
  have ha:=he dx hdx (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.norm_fst_le ..)
  have hb':=he dy hdy (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.norm_fst_le ..)
  have hc:=he dx hdx (ContinuousLinearMap.snd ℝ ℝ ℝ) (ContinuousLinearMap.norm_snd_le ..)
  have hd:=he dy hdy (ContinuousLinearMap.snd ℝ ℝ ℝ) (ContinuousLinearMap.norm_snd_le ..)
  have hx:ContDiffOn ℝ ∞ (fun x=>A x dx) U:=hA.clm_apply contDiffOn_const
  have hy:ContDiffOn ℝ ∞ (fun x=>A x dy) U:=hA.clm_apply contDiffOn_const
  have had:=ha.mul_real hU hs hC hC hx.fst hy.snd hd
  have hcb:=hc.mul_real hU hs hC hC hx.snd hy.fst hb'
  have hh:=had.sub hU hs (hx.fst.mul hy.snd) (hx.snd.mul hy.fst) hcb
  exact (hh.congr (fun _ _=>rfl)).mono_const (by rw [pow_succ]; linarith)
public def zuf (m:ℕ) (C K:ℝ):ℝ:=
  2^m*((m.factorial:ℝ)^2*K^(m+1)*(1+2^(m+1)*C^2)^m)*(2*C)
lemma ZXH {U:Set Base} (hU:UniqueDiffOn ℝ U)
    {A:Base→ Base→L[ℝ] Base} (hA:ContDiffOn ℝ ∞ A U)
    {s C K:ℝ} {m:ℕ} (hs:0 < s) (hC:1≤ C) (hK:1≤ K)
    (hb:WB U s m C A)
    (hne: ∀ x∈ U,zbJ (A x)≠ 0)
    (hinv: ∀ x∈ U,‖(zbJ (A x))⁻¹‖ ≤ K):
    WB U s m (zuf m C K) (zzZ A):=by
  have hC0:=zero_le_one.trans hC
  have hd:=ZXs hU hA hs.le hC0 hb
  have hD:0≤ 2^(m+1)*C^2:=by positivity
  have hd':=hd.mono_const (le_add_of_nonneg_left zero_le_one)
  have hi:=hd'.zwN hU hs (by linarith:1≤ 1+2^(m+1)*C^2) hK
    (zJy hA) hne hinv
  have ha:=(hb.linear hU hs.le hA zFD).mono_const
    (mul_le_mul_of_nonneg_right ZJq hC0)
  exact hi.smul_real hU hs.le (by positivity) (by positivity)
    ((zJy hA).inv hne) (zFD.contDiff.comp_contDiffOn hA) ha
lemma ZBW (m:ℕ) (C K:ℝ→ ℝ)
    (hC:zar C) (hK:zar K):
    zar (fun x=>zuf m (C x) (K x)):=by
  unfold zuf
  repeat first
    | exact hC
    | exact hK
    | apply zar.add
    | apply zar.mul
    | apply zar.pow
    | (apply za4; positivity)
end RM
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zai
open SM RM
public def zqk:ℕ→ ℝ→ ℝ
  | 0,_=>1
  | n+1,B=>zqk n B +
      (n.factorial:ℝ)*B*(zqk n B)^n
lemma zLM (n:ℕ) {B:ℝ} (hB:0≤ B):
    1≤ zqk n B:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    have hpos:0≤ (n.factorial:ℝ)*B*(zqk n B)^n:=by
      have hb:=zero_le_one.trans ih
      positivity
    exact ih.trans (le_add_of_nonneg_right hpos)
lemma ZBS (n:ℕ) {B:ℝ} (hB:0≤ B):
    zqk n B≤ zqk (n+1) B:=by
  have hb:=zero_le_one.trans (zLM n hB)
  change _≤ _ + _
  exact le_add_of_nonneg_right (by positivity)
lemma ZBT (n:ℕ):
    zar (zqk n):=by
  induction n with
  | zero=>exact za4 zero_le_one
  | succ n ih=>
    exact ih.add (((za4 (Nat.cast_nonneg n.factorial)).mul
      zga).mul (ih.pow n))
lemma ZBY
    (e:OpenPartialHomeomorph Base Base)
    (hi:ContDiff ℝ ∞ e.symm) (J:Base→ Base→L[ℝ] Base)
    (hJ:ContDiffOn ℝ ∞ J e.source)
    (heq: ∀ y∈ e.target,fderiv ℝ e.symm y=J (e.symm y))
    {m:ℕ} {B:ℝ} (hB:0≤ B)
    (hjets: ∀ k≤ m,∀ x∈ e.source,
      ‖iteratedFDerivWithin ℝ k J e.source x‖ ≤ B):
    ∀ j,1≤ j→ j≤ m+1→ ∀ y∈ e.target,
      ‖iteratedFDerivWithin ℝ j e.symm e.target y‖ ≤ zqk (m+1) B:=by
  have hstep: ∀ n≤ m+1,∀ j,1≤ j→ j≤ n→ ∀ y∈ e.target,
      ‖iteratedFDerivWithin ℝ j e.symm e.target y‖ ≤ zqk n B:=by
    intro n
    induction n with
    | zero=>intro hn j hj hjn; omega
    | succ n ih=>
      intro hn j hj hjn y hy
      by_cases hjold:j≤ n
      · exact (ih (by omega) j hj hjold y hy).trans (ZBS n hB)
      have hjnew:j=n+1:=by omega
      subst j
      have hcomp:=norm_iteratedFDerivWithin_comp_le hJ hi.contDiffOn
        (WithTop.coe_le_coe.mpr le_top) e.open_source.uniqueDiffOn
        e.open_target.uniqueDiffOn (fun x hx=>e.map_target hx) hy
        (fun k hk=>hjets k (by omega) _ (e.map_target hy))
        (fun k hk hkn=>(ih (by omega) k hk hkn y hy).trans
          (by
            simpa only [pow_one] using
              pow_le_pow_right₀ (zLM n hB) hk))
      have heq':EqOn (fderivWithin ℝ e.symm e.target) (J ∘ e.symm) e.target:=by
        intro x hx
        rw [fderivWithin_of_isOpen e.open_target hx]
        exact heq x hx
      rw [← norm_iteratedFDerivWithin_fderivWithin e.open_target.uniqueDiffOn hy,
        iteratedFDerivWithin_congr heq' hy]
      exact hcomp.trans (le_add_of_nonneg_left
        (zero_le_one.trans (zLM n hB)))
  exact hstep (m+1) le_rfl
end zai
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zai
open SM RM WE
lemma ZBX
    (e:OpenPartialHomeomorph Base Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm) {y:Base} (hy:y∈ e.target):
    fderiv ℝ e.symm y=zzZ (fderiv ℝ e) (e.symm y):=by
  have hdet:=zkz e.open_source e.open_target
    he.contDiffOn hi.contDiffOn (fun x hx=>e.map_source hx)
    (fun x hx=>e.left_inv hx) (e.map_target hy)
  have hleft:=ZB2 (fderiv ℝ e (e.symm y)) hdet
  have hright:=zLP e he hi hy
  change fderiv ℝ e.symm y=
    (zbJ (fderiv ℝ e (e.symm y)))⁻¹ • zl8 (fderiv ℝ e (e.symm y))
  rw [← ContinuousLinearMap.id_comp (fderiv ℝ e.symm y),← hleft,
    ContinuousLinearMap.comp_assoc,hright,ContinuousLinearMap.comp_id]
lemma ZKa (m:ℕ):
    ∃ d:ℕ,∃ C:ℝ,1≤ C∧
    ∀ (e:OpenPartialHomeomorph Base Base),
      ContDiff ℝ ∞ e→ ContDiff ℝ ∞ e.symm→
    ∀ B:ℝ,1≤ B→
      (∀ j,1≤ j→ j≤ m+1→ ∀ x∈ e.source,
        ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ B)→
      (∀ x∈ e.source,‖(zbJ (fderiv ℝ e x))⁻¹‖ ≤ B)→
      ∀ j,1≤ j→ j≤ m+1→ ∀ y∈ e.target,
        ‖iteratedFDerivWithin ℝ j e.symm e.target y‖ ≤ C*B^d:=by
  have hpoly:=(ZBT (m+1)).comp
    ((za4 zero_le_one).add
      (ZBW m (fun x=>x) (fun x=>x)
        zga zga))
    (fun B hB=>le_add_of_nonneg_right (by
      dsimp [zuf]
      have hB0:=zero_le_one.trans hB
      positivity))
  obtain ⟨d,C,hC,hpoly⟩:=hpoly
  refine ⟨d,C,hC,?_⟩
  intro e he hi B hB hfwd hdet j hj hjm y hy
  have hB0:=zero_le_one.trans hB
  have hA:ContDiffOn ℝ ∞ (fderiv ℝ e) e.source:=
    (he.fderiv_right (m:= ∞) (by simp)).contDiffOn
  have hbA:WB e.source 1 m B (fderiv ℝ e):=by
    intro k hk x hx
    simp only [one_pow,one_mul]
    have hsame:=iteratedFDerivWithin_congr
      (fun z hz=>fderivWithin_of_isOpen e.open_source hz
        (𝕜:=ℝ) (f:=(e:Base→ Base))) hx (𝕜:=ℝ) (n:=k)
    rw [← hsame,norm_iteratedFDerivWithin_fderivWithin e.open_source.uniqueDiffOn hx]
    exact hfwd (k+1) (by omega) (by omega) x hx
  have hne: ∀ x∈ e.source,zbJ (fderiv ℝ e x)≠ 0:=fun x hx=>
    zkz e.open_source e.open_target
      he.contDiffOn hi.contDiffOn (fun z hz=>e.map_source hz) (fun z hz=>e.left_inv hz) hx
  have hbJ:=ZXH e.open_source.uniqueDiffOn hA
    zero_lt_one hB hB hbA hne hdet
  have hJ:=ZqV hA hne
  have hbound: ∀ k≤ m,∀ x∈ e.source,
      ‖iteratedFDerivWithin ℝ k (zzZ (fderiv ℝ e)) e.source x‖ ≤
        1+zuf m B B:=by
    intro k hk x hx
    have hh:=hbJ k hk x hx
    simp only [one_pow,one_mul] at hh
    exact hh.trans (le_add_of_nonneg_left zero_le_one)
  have hJB:0≤ 1+zuf m B B:=by
    dsimp [zuf]
    positivity
  exact (ZBY e hi (zzZ (fderiv ℝ e)) hJ
    (fun z hz=>ZBX e he hi hz) hJB hbound j hj hjm y hy).trans
      (hpoly B hB).2
end zai
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zai
open SM RM
lemma zLQ (e:OpenPartialHomeomorph Base Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm) {y:Base} (hy:y∈ e.target):
    (zbJ (fderiv ℝ e.symm y))⁻¹=zbJ (fderiv ℝ e (e.symm y)):=by
  have hd:=congrArg zbJ (zLP e he hi hy)
  rw [zza,zJH] at hd
  have hn:zbJ (fderiv ℝ e.symm y)≠ 0:=by
    intro hz
    rw [hz,mul_zero] at hd
    exact zero_ne_one hd
  have hh:=congrArg (fun t=>t*(zbJ (fderiv ℝ e.symm y))⁻¹) hd
  simpa only [mul_assoc,mul_inv_cancel₀ hn,mul_one,one_mul] using hh.symm
lemma ZNM {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    (e:OpenPartialHomeomorph Base Base) (he:ContDiff ℝ ∞ e)
    (hi:ContDiff ℝ ∞ e.symm) (hphase: ∀ x,(e x).1=φ x)
    {y:Base} (hy:y∈ e.target)
    (hImm:Function.Injective (fderiv ℝ F (e.symm y))):
    zgw (F ∘ e.symm) y=(zbJ (fderiv ℝ e.symm y))^2 •
      zaF (zak F (e.symm y))
        (-(zaz φ (e.symm y)).2,(zaz φ (e.symm y)).1):=by
  have hdet:=zkz e.open_target e.open_source
    hi.contDiffOn he.contDiffOn (fun z hz=>e.map_target hz) (fun z hz=>e.right_inv hz) hy
  have hh:=zNn hF hi (zaz φ (e.symm y)) y
    (zfX _ hImm) hdet
  rw [zY3 hφ e hi hphase hy] at hh
  have hdx:(-(dx:Base).2,(dx:Base).1)=dy:=by simp [dx,dy]
  rw [hdx] at hh
  change zaF (zak (F ∘ e.symm) y) dy=_ at hh
  change zaf (F ∘ e.symm) dy dy y=_
  rw [zsP (hF.comp hi)]
  exact hh
lemma ZB0 {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (e:OpenPartialHomeomorph Base Base) (he:ContDiff ℝ ∞ e)
    (hi:ContDiff ℝ ∞ e.symm) {y:Base} (hy:y∈ e.target)
    {D K:ℝ} (_hD:0≤ D) (hK:0≤ K)
    (hdet: |zbJ (fderiv ℝ e (e.symm y))| ≤ D)
    (hG:‖(NF.gramDet (zaa dx F (e.symm y))
      (zaa dy F (e.symm y)))⁻¹‖ ≤ K):
    ‖(NF.gramDet (zaa dx (F ∘ e.symm) y)
      (zaa dy (F ∘ e.symm) y))⁻¹‖ ≤ K*D^2:=by
  have hg:=zX6 hF hi y
  change _=(zbJ (fderiv ℝ e.symm y))^2 * _ at hg
  rw [hg,mul_inv_rev,← inv_pow,norm_mul,norm_pow,zLQ e he hi hy,
    Real.norm_eq_abs]
  exact mul_le_mul hG (pow_le_pow_left₀ (abs_nonneg _) hdet 2) (by positivity) hK
lemma ZB3 {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    (e:OpenPartialHomeomorph Base Base) (he:ContDiff ℝ ∞ e)
    (hi:ContDiff ℝ ∞ e.symm) (hphase: ∀ x,(e x).1=φ x)
    {y:Base} (hy:y∈ e.target) {D K:ℝ} (_hD:0≤ D)
    (hdet: |zbJ (fderiv ℝ e (e.symm y))| ≤ D)
    (hImm:Function.Injective (fderiv ℝ F (e.symm y)))
    (hgood:Good (zak F (e.symm y)) (zaz φ (e.symm y)))
    (hN:‖zaF (zak F (e.symm y))
      (-(zaz φ (e.symm y)).2,(zaz φ (e.symm y)).1)‖⁻¹≤ K):
    ‖(zgw (F ∘ e.symm) y ⬝ᵥ zgw (F ∘ e.symm) y)⁻¹‖ ≤ K^2*D^4:=by
  let S:=zaF (zak F (e.symm y))
    (-(zaz φ (e.symm y)).2,(zaz φ (e.symm y)).1)
  have hSn:0 < ‖S‖ :=norm_pos_iff.mpr hgood.2
  have hSi:‖(S ⬝ᵥ S)⁻¹‖ ≤ K^2:=by
    have hh:=zMy hSn le_rfl
    rw [← inv_pow] at hh
    exact hh.trans (pow_le_pow_left₀ (inv_nonneg.mpr hSn.le) hN 2)
  rw [ZNM hF hφ e he hi hphase hy hImm,
    smul_dotProduct,dotProduct_smul]
  simp only [smul_eq_mul,mul_inv_rev,← inv_pow,norm_mul,norm_pow,
    zLQ e he hi hy]
  calc
    _≤ K^2*D^2*D^2:=by
      gcongr
      · simpa only [Real.norm_eq_abs] using hdet
      · simpa only [Real.norm_eq_abs] using hdet
    _=K^2*D^4:=by ring
end zai
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zai
open SM RM
lemma zUh (A:Base→L[ℝ] Base): |zbJ A| ≤ 2*‖A‖^2:=by
  have hx:‖A dx‖ ≤ ‖A‖ :=by simpa [dx] using A.le_opNorm dx
  have hy:‖A dy‖ ≤ ‖A‖ :=by simpa [dy] using A.le_opNorm dy
  have ha:=(norm_fst_le (A dx)).trans hx
  have hb:=(norm_snd_le (A dx)).trans hx
  have hc:=(norm_fst_le (A dy)).trans hy
  have hd:=(norm_snd_le (A dy)).trans hy
  simp only [Real.norm_eq_abs] at ha hb hc hd
  calc
    |zbJ A| ≤ |(A dx).1*(A dy).2|+|(A dx).2*(A dy).1| :=abs_sub _ _
    _≤ ‖A‖*‖A‖+‖A‖*‖A‖ :=by rw [abs_mul,abs_mul]; gcongr
    _=2*‖A‖^2:=by ring
lemma ZmR (e:OpenPartialHomeomorph Base Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm) {J:ℝ}
    (_hJ:0≤ J)
    (hf: ∀ x∈ e.source,‖fderiv ℝ e x‖ ≤ J)
    (hb: ∀ x∈ e.target,‖fderiv ℝ e.symm x‖ ≤ J):
    ∀ x∈ e.source,|zbJ (fderiv ℝ e x)| ≤ 2*J^2∧
      ‖(zbJ (fderiv ℝ e x))⁻¹‖ ≤ 2*J^2:=by
  intro x hx
  constructor
  · exact (zUh _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hf x hx) 2)
        (by norm_num))
  · have hh:=zLQ e.symm hi he hx
    change (zbJ (fderiv ℝ e x))⁻¹=zbJ (fderiv ℝ e.symm (e x)) at hh
    rw [hh,Real.norm_eq_abs]
    exact (zUh _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (hb (e x) (e.map_source hx)) 2) (by norm_num))
lemma ZPt (e:OpenPartialHomeomorph Base Base)
    (U:Set Base) (hU:IsOpen U) (J:ℕ→ ℝ)
    (hb: ∀ m j,j≤ m→ ∀ x∈ e.source,
      ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ J m):
    ∀ m j,j≤ m→ ∀ x∈ (e.restrOpen U hU).source,
      ‖iteratedFDerivWithin ℝ j (e.restrOpen U hU)
        (e.restrOpen U hU).source x‖ ≤ J m:=by
  intro m j hj x hx
  have hh:=hb m j hj x hx.1
  rw [iteratedFDerivWithin_of_isOpen j e.open_source hx.1] at hh
  simpa only [OpenPartialHomeomorph.coe_restrOpen,
    iteratedFDerivWithin_of_isOpen j (e.restrOpen U hU).open_source hx] using hh
lemma ZPu (e:OpenPartialHomeomorph Base Base)
    (U:Set Base) (hU:IsOpen U) (J:ℕ→ ℝ)
    (hb: ∀ m j,j≤ m→ ∀ x∈ e.target,
      ‖iteratedFDerivWithin ℝ j e.symm e.target x‖ ≤ J m):
    ∀ m j,j≤ m→ ∀ x∈ (e.restrOpen U hU).target,
      ‖iteratedFDerivWithin ℝ j (e.restrOpen U hU).symm
        (e.restrOpen U hU).target x‖ ≤ J m:=by
  intro m j hj x hx
  have hh:=hb m j hj x hx.1
  rw [iteratedFDerivWithin_of_isOpen j e.open_target hx.1] at hh
  simpa only [OpenPartialHomeomorph.coe_restrOpen_symm,
    iteratedFDerivWithin_of_isOpen j (e.restrOpen U hU).open_target hx] using hh
end zai
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace RM
open SM WE zai
lemma ZNO
    {T:Base→ Base} (hT:ContDiff ℝ ∞ T)
    {U V:Set Base} (hU:IsOpen U) (hV:IsOpen V) (hTU:MapsTo T V U)
    {m:ℕ} {s C D:ℝ} (hs:0 < s) (hs1:s≤ 1) (hC:0≤ C) (hD:1≤ D)
    (hTd: ∀ j,1≤ j→ j≤ m+2→ ∀ x∈ V,
      ‖iteratedFDerivWithin ℝ j T V x‖ ≤ D)
    {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (hb: ∀ j≤ m+2,WB U 1 j (C/s^(j-2)) F):
    WB V s m (((m+2).factorial:ℝ)*D^(m+2)*C) (zbY (F ∘ T)):=by
  apply zOe hV (hF.comp hT) hs hs1 (by positivity)
  intro j hj
  have hc (k:ℕ) (hk:1≤ k) (hkj:k≤ j) (x:Base) (hx:x∈ V):
      ‖iteratedFDerivWithin ℝ k T V x‖ ≤ D:=hTd k hk (hkj.trans hj) x hx
  have hh:=(hb j hj).zgY hV.uniqueDiffOn hU.uniqueDiffOn zero_lt_one le_rfl
    hD (div_nonneg hC (pow_nonneg hs.le _)) hT.contDiffOn hF.contDiffOn hTU hc
  apply hh.mono_const
  calc
    (j.factorial:ℝ)*(C/s^(j-2))*D^j=((j.factorial:ℝ)*D^j)*C/s^(j-2):=by ring
    _≤ (((m+2).factorial:ℝ)*D^(m+2)*C)/s^(j-2):=by
      apply div_le_div_of_nonneg_right _ (pow_nonneg hs.le _)
      apply mul_le_mul_of_nonneg_right _ hC
      gcongr
lemma ZKb (m:ℕ):
    ∃ d:ℕ,∃ C:ℝ,1≤ C∧
    ∀ (F:RField 4) (e:OpenPartialHomeomorph Base Base),
      ContDiff ℝ ∞ F→ ContDiff ℝ ∞ e→ ContDiff ℝ ∞ e.symm→
    ∀ s B:ℝ,0 < s→ s≤ 1→ 1≤ B→
      (∀ j≤ m+2,WB e.source 1 j (B/s^(j-2)) F)→
      (∀ j,1≤ j→ j≤ m+2→ ∀ x∈ e.source,
        ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ B)→
      (∀ x∈ e.source,‖(zbJ (fderiv ℝ e x))⁻¹‖ ≤ B)→
      WB e.target s m (C*B^d) (zbY (F ∘ e.symm)):=by
  obtain ⟨d₀,C₀,hC₀,hInv⟩:=ZKa (m+1)
  have hp:=((za4 (Nat.cast_nonneg (m+2).factorial)).mul
    (((za4 (zero_le_one.trans hC₀)).mul (zga.pow d₀)).pow
      (m+2))).mul zga
  obtain ⟨d,C,hC,hpoly⟩:=hp
  refine ⟨d,C,hC,?_⟩
  intro F e hF he hi s B hs hs1 hB hFjet hejet hdet
  have hD:1≤ C₀*B^d₀:=one_le_mul_of_one_le_of_one_le hC₀ (one_le_pow₀ hB)
  have hb:=ZNO hi e.open_source e.open_target
    (fun x hx=>e.map_target hx) hs hs1 (zero_le_one.trans hB) hD
    (fun j hj hjm x hx=>hInv e he hi B hB hejet hdet j hj (by omega) x hx) hF hFjet
  exact hb.mono_const (hpoly B hB).2
end RM
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace RM
open SM zai WE
lemma ZKn (m:ℕ):
    ∃ d:ℕ,∃ A:ℝ,1≤ A∧
    ∀ (F:RField 4) (φ:Base→ ℝ) (e:OpenPartialHomeomorph Base Base),
      ContDiff ℝ ∞ F→ ContDiff ℝ ∞ φ→ ContDiff ℝ ∞ e→ ContDiff ℝ ∞ e.symm→
      (∀ x,(e x).1=φ x)→
    ∀ s B:ℝ,0 < s→ s≤ 1→ 1≤ B→
      (∀ j≤ m+2,WB e.source 1 j (B/s^(j-2)) F)→
      (∀ j,1≤ j→ j≤ m+2→ ∀ x∈ e.source,
        ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ B)→
      (∀ x∈ e.source,‖(zbJ (fderiv ℝ e x))⁻¹‖ ≤ B)→
      (∀ x∈ e.source,|zbJ (fderiv ℝ e x)| ≤ B)→
      (∀ x∈ e.source,Function.Injective (fderiv ℝ F x))→
      (∀ x∈ e.source,Good (zak F x) (zaz φ x))→
      (∀ x∈ e.source,
        ‖(NF.gramDet (zaa dx F x) (zaa dy F x))⁻¹‖ ≤ B)→
      (∀ x∈ e.source,‖zaF (zak F x)
        (-(zaz φ x).2,(zaz φ x).1)‖⁻¹≤ B)→
      zbX (fun x=>complexify ((F ∘ e.symm) x))
        e.target s m (A*B^d)∧
      WB e.target s m (A*B^d) (zdb (F ∘ e.symm)):=by
  obtain ⟨d₀,A₀,hA₀,hjet⟩:=ZKb m
  obtain ⟨q,C,hC,hframe⟩:=zNw m
  let S:ℝ→ ℝ:=fun B=>1+A₀*B^d₀+B^3+B^6
  have hp:zar S:=by
    dsimp [S]
    repeat first
      | exact zga
      | apply zar.add
      | apply zar.mul
      | apply zar.pow
      | (apply za4; positivity)
  obtain ⟨d,A,hA,hpoly⟩:=(za4 (zero_le_one.trans hC)).mul (hp.pow q)
  refine ⟨d,A,hA,?_⟩
  intro F φ e hF hφ he hi hphase s B hs hs1 hB hFj hej heinv hedet hImm hgood hG hN
  have hB0:=zero_le_one.trans hB
  have hterms:1≤ S B∧A₀*B^d₀≤ S B∧B^3≤ S B∧B^6≤ S B:=by
    have h0:0≤ A₀*B^d₀:=mul_nonneg (zero_le_one.trans hA₀) (pow_nonneg hB0 _)
    have h3:0≤ B^3:=pow_nonneg hB0 _
    have h6:0≤ B^6:=pow_nonneg hB0 _
    dsimp [S]
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> linarith
  have hj:=(hjet F e hF he hi s B hs hs1 hB hFj hej heinv).mono_const hterms.2.1
  have hdomain:=zN7 hF hφ e he hi hphase hImm hgood
  obtain ⟨hc,hf⟩:=hframe (hF.comp hi) hdomain hs hterms.1 hj
    (fun y hy=>(ZB0 hF e he hi hy hB0 hB0
      (hedet _ (e.map_target hy)) (hG _ (e.map_target hy))).trans (by linarith [hterms.2.2.1]))
    (fun y hy=>(ZB3 hF hφ e he hi hphase hy hB0
      (hedet _ (e.map_target hy)) (hImm _ (e.map_target hy))
      (hgood _ (e.map_target hy)) (hN _ (e.map_target hy))).trans (by linarith [hterms.2.2.2]))
  exact ⟨hc.mono_const (hpoly B hB).2,hf.mono_const (hpoly B hB).2⟩
end RM
end SR
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
namespace Perturbation
open WE zae RM zai
lemma ZKo:
    ∃ (p:ℕ→ ℕ) (A:ℕ→ ℝ),(∀ m,1≤ A m)∧
    ∀ {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (K:Compacts Base)
      {φ:Base→ ℝ} (_hφ:ContDiff ℝ ∞ φ)
      (e:OpenPartialHomeomorph SM.Base SM.Base)
      (_he:ContDiff ℝ ∞ e) (_hi:ContDiff ℝ ∞ e.symm),
      (∀ x,(e x).1=zaB φ x)→
      (zad K:Set SM.Base) ⊆ e.source→
      (∀ x∈ e.source,Function.Injective (fderiv ℝ (G ∘ pI.symm) x))→
      (∀ x∈ e.source,Good (zak (G ∘ pI.symm) x)
        (zaz (zaB φ) x))→
      ∀ (τ:ℝ) (s:ℝ≥0),0 < (s:ℝ)→ s≤ 1→
      ∀ B:ℕ→ ℝ,(∀ m,1≤ B m)→
      (∀ m,
        (∀ j≤ m+3,WB e.source 1 j (B m/(s:ℝ)^(j-2))
          (G ∘ pI.symm))∧
        (∀ j,1≤ j→ j≤ m+3→ ∀ x∈ e.source,
          ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ B m)∧
        (∀ x∈ e.source,‖(zbJ (fderiv ℝ e x))⁻¹‖ ≤ B m)∧
        (∀ x∈ e.source,|zbJ (fderiv ℝ e x)| ≤ B m)∧
        (∀ x∈ e.source,‖(NF.gramDet
          (SM.zaa SM.dx (G ∘ pI.symm) x)
          (SM.zaa SM.dy (G ∘ pI.symm) x))⁻¹‖ ≤ B m)∧
        (∀ x∈ e.source,‖zaF (zak (G ∘ pI.symm) x)
          (-(zaz (zaB φ) x).2,
            (zaz (zaB φ) x).1)‖⁻¹≤ B m))→
      ∃ c:zau za8 0 G hG φ K τ s,
        c.e=e∧(∀ m,c.C m=A m*(B m)^(p m))∧
        (∀ m,c.D m=0)∧(∀ m,c.J m=B m):=by
  classical
  choose p A hA hframe using fun m=>ZKn (m+1)
  refine ⟨p,A,hA,?_⟩
  intro G hG K φ hφ e he hi hphase hKe hImm hgood τ s hs hs1 B hB hb
  have hF:ContDiff ℝ ∞ (G ∘ pI.symm):=
    hG.comp pI.symm.contDiff
  have hφ':ContDiff ℝ ∞ (zaB φ):=hφ.comp pI.symm.contDiff
  have hdom:=zN7 hF hφ' e he hi hphase hImm hgood
  have hc (m:ℕ):SM.zbX
      (fun x=>complexify (G (pI.symm (e.symm x))))
      e.target s (m+1) (A m*(B m)^(p m)):=by
    obtain ⟨hFj,hej,hei,hed,hgram,hnormal⟩:=hb m
    have hh:=(hframe m _ _ e hF hφ' he hi hphase s (B m) hs hs1 (hB m)
      (fun j hj=>hFj j (by omega))
      (fun j hj hjm x hx=>hej j hj (by omega) x hx)
      hei hed hImm hgood hgram hnormal).1
    exact hh
  have hC (m:ℕ):0≤ A m*(B m)^(p m):=
    mul_nonneg (zero_le_one.trans (hA m)) (pow_nonneg (zero_le_one.trans (hB m)) _)
  let c:=Zix hG K hφ e he hi hKe (fun x _=>hphase x)
    hdom τ s (fun m=>A m*(B m)^(p m)) B hC hB hc
      (fun m j hj hjm x hx=>(hb m).2.1 j hj (by omega) x hx)
  exact ⟨c,rfl,fun _=>rfl,fun _=>rfl,fun _=>rfl⟩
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
open WE zae RM zai
public def zgp (J B:ℕ→ ℝ) (D:ℝ) (m:ℕ):ℝ:=
  1+B m+J (m+3)+2*(J 1)^2+2*D
lemma Zy1 (J:ℕ→ ℝ) (B:ℕ→ ℝ→ ℝ)
    {D:ℝ} (hJ: ∀ m,0≤ J m) (hD:0≤ D)
    (hB: ∀ m,zar (B m)) (m:ℕ):
    zar (fun x=>zgp J (fun j=>B j x) D m):=by
  exact ((((za4 zero_le_one).add (hB m)).add
    (za4 (hJ (m+3)))).add
      (za4 (mul_nonneg (by norm_num) (sq_nonneg (J 1))))).add
        (za4 (mul_nonneg (by norm_num) hD))
lemma Zy6:
    ∃ (p:ℕ→ ℕ) (A:ℕ→ ℝ),(∀ m,1≤ A m)∧
    ∀ {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (K:Compacts Base)
      {φ:Base→ ℝ} (_hφ:ContDiff ℝ ∞ φ)
      (e:zys (zaB φ)),
      (zad K:Set SM.Base) ⊆ e.chart.source→
      ∀ J:ℕ→ ℝ,(∀ m,1≤ J m)→
      (∀ m j,j≤ m→ ∀ x∈ e.chart.source,
        ‖iteratedFDerivWithin ℝ j e.chart e.chart.source x‖ ≤ J m)→
      (∀ m j,j≤ m→ ∀ x∈ e.chart.target,
        ‖iteratedFDerivWithin ℝ j e.chart.symm e.chart.target x‖ ≤ J m)→
      ∀ D:ℝ,1≤ D→
      (∀ x∈ (zad K:Set SM.Base),
        Function.Injective (fderiv ℝ (G ∘ pI.symm) x))→
      (∀ x∈ (zad K:Set SM.Base),
        Good (zak (G ∘ pI.symm) x)
          (zaz (zaB φ) x))→
      (∀ x∈ (zad K:Set SM.Base),
        ‖(NF.gramDet
          (SM.zaa SM.dx (G ∘ pI.symm) x)
          (SM.zaa SM.dy (G ∘ pI.symm) x))⁻¹‖ ≤ D)→
      (∀ x∈ (zad K:Set SM.Base),
        ‖zaF (zak (G ∘ pI.symm) x)
          (-(zaz (zaB φ) x).2,
            (zaz (zaB φ) x).1)‖⁻¹≤ D)→
      ∀ (τ:ℝ) (s:ℝ≥0),0 < (s:ℝ)→ s≤ 1→
      ∀ B:ℕ→ ℝ,(∀ m,1≤ B m)→
      (∀ m j,j≤ m+3→ WB e.chart.source 1 j
        (B m/(s:ℝ)^(j-2)) (G ∘ pI.symm))→
      ∃ c:zau za8 0 G hG φ K τ s,
        (∀ m,c.C m=A m*(zgp J B D m)^(p m))∧
        (∀ m,c.D m=0)∧(∀ m,c.J m=zgp J B D m)∧
        (∀ m j,j≤ m→ ∀ x∈ c.e.target,
          ‖iteratedFDerivWithin ℝ j c.e.symm c.e.target x‖ ≤ J m):=by
  obtain ⟨p,A,hA,hsolve⟩:=ZKo
  refine ⟨p,A,hA,?_⟩
  intro G hG K φ hφ e hKe J hJ hf hi D hD hImm hgood hgram hnormal τ s hs hs1 B hB hFj
  have hF:=hG.comp pI.symm.contDiff
  have hφ':=hφ.comp pI.symm.contDiff
  obtain ⟨U,hU,hKU,hgeom⟩:=Zcq hF hφ' (zad K)
    (zero_lt_one.trans_le hD) hImm hgood hgram hnormal
  let d:=e.chart.restrOpen U hU
  have hd:ContDiff ℝ ∞ d:=e.smooth
  have hdi:ContDiff ℝ ∞ d.symm:=e.smoothInverse
  have hf':=ZPt e.chart U hU J hf
  have hi':=ZPu e.chart U hU J hi
  have hdf (x:SM.Base) (hx:x∈ e.chart.source):
      ‖fderiv ℝ e.chart x‖ ≤ J 1:=by
    have hh:=hf 1 1 le_rfl x hx
    rwa [iteratedFDerivWithin_of_isOpen 1 e.chart.open_source hx,norm_iteratedFDeriv_one] at hh
  have hdb (x:SM.Base) (hx:x∈ e.chart.target):
      ‖fderiv ℝ e.chart.symm x‖ ≤ J 1:=by
    have hh:=hi 1 1 le_rfl x hx
    rwa [iteratedFDerivWithin_of_isOpen 1 e.chart.open_target hx,norm_iteratedFDeriv_one] at hh
  have hjac:=ZmR e.chart e.smooth e.smoothInverse
    (zero_le_one.trans (hJ 1)) hdf hdb
  let E:=zgp J B D
  have heach (m:ℕ):1≤ E m∧B m≤ E m∧J (m+3)≤ E m∧
      2*(J 1)^2≤ E m∧2*D≤ E m:=by
    have hb0:=zero_le_one.trans (hB m)
    have hj0:=zero_le_one.trans (hJ (m+3))
    have hd0:=zero_le_one.trans hD
    have hs0:=sq_nonneg (J 1)
    dsimp [E,zgp]
    constructor
    · linarith
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> linarith
  obtain ⟨c,he,hC,hzero,hcj⟩:=hsolve hG K hφ d hd hdi e.phase
    (fun x hx=>⟨hKe hx,hKU hx⟩)
    (fun x hx=>(hgeom x hx.2).1) (fun x hx=>(hgeom x hx.2).2.1)
    τ s hs hs1 E (fun m=>(heach m).1) (by
      intro m
      refine ⟨?_,?_,?_,?_,?_,?_⟩
      · intro j hj
        have hh:WB d.source 1 j (B m/(s:ℝ)^(j-2))
            (G ∘ pI.symm):=by
          intro k hk x hx
          rw [iteratedFDerivWithin_of_isOpen k d.open_source hx]
          have hv:=hFj m j hj k hk x hx.1
          rwa [iteratedFDerivWithin_of_isOpen k e.chart.open_source hx.1] at hv
        exact hh.mono_const (div_le_div_of_nonneg_right (heach m).2.1 (pow_nonneg hs.le _))
      · intro j _ hj x hx
        exact (hf' (m+3) j hj x hx).trans (heach m).2.2.1
      · intro x hx
        exact (hjac x hx.1).2.trans (heach m).2.2.2.1
      · intro x hx
        exact (hjac x hx.1).1.trans (heach m).2.2.2.1
      · intro x hx
        exact (hgeom x hx.2).2.2.1.trans (heach m).2.2.2.2
      · intro x hx
        exact (hgeom x hx.2).2.2.2.trans (heach m).2.2.2.2)
  refine ⟨c,hC,hzero,hcj,?_⟩
  intro m j hj x hx
  rw [he] at hx ⊢
  exact hi' m j hj x hx
end Perturbation
end JP
end SR
end
section
open Set TopologicalSpace
open scoped ContDiff Topology BigOperators
namespace SR
namespace zai
open SM WE
lemma ZaC {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    (K:Compacts Base) (hφK: ∀ x∈ (K:Set Base),zaz φ x≠ 0):
    ∃ (t:Finset K) (c:t→ zys φ) (J:ℕ→ ℝ),
      (K:Set Base) ⊆ ⋃ i:t,(c i).chart.source∧(∀ m,1≤ J m)∧
      (∀ i m j,j≤ m→ ∀ x∈ (c i).chart.source,
        ‖iteratedFDerivWithin ℝ j (c i).chart (c i).chart.source x‖ ≤ J m)∧
      (∀ i m j,j≤ m→ ∀ x∈ (c i).chart.target,
        ‖iteratedFDerivWithin ℝ j (c i).chart.symm (c i).chart.target x‖ ≤ J m):=by
  classical
  obtain ⟨t,c,hcover⟩:=finite_noncritical_phase_cover hφ K hφK
  choose D hD hd using fun (i:t) m=>zeX
    (c i).chart.open_source isOpen_univ (c i).sourceCompact.isCompact (c i).sourceBound
    (subset_univ _) (c i).smooth.contDiffOn m
  choose E hE he using fun (i:t) m=>zeX
    (c i).chart.open_target isOpen_univ (c i).targetCompact.isCompact (c i).targetBound
    (subset_univ _) (c i).smoothInverse.contDiffOn m
  let J:=fun m=>1+∑ i:t,(D i m+E i m)
  have hJ (m):1≤ J m:=by
    have hh:0≤ ∑ i:t,(D i m+E i m):=
      Finset.sum_nonneg (fun i _=>add_nonneg (zero_le_one.trans (hD i m)) (zero_le_one.trans (hE i m)))
    exact le_add_of_nonneg_right hh
  have hDE (i:t) (m):D i m≤ J m∧E i m≤ J m:=by
    have hh:=Finset.single_le_sum (s:=Finset.univ) (f:=fun i:t=>D i m+E i m)
      (fun i _=>add_nonneg (zero_le_one.trans (hD i m)) (zero_le_one.trans (hE i m))) (Finset.mem_univ i)
    have hs:D i m+E i m≤ J m:=hh.trans (le_add_of_nonneg_left zero_le_one)
    exact ⟨(le_add_of_nonneg_right (zero_le_one.trans (hE i m))).trans hs,
      (le_add_of_nonneg_left (zero_le_one.trans (hD i m))).trans hs⟩
  refine ⟨t,c,J,hcover,hJ,?_,?_⟩
  · intro i m j hj x hx
    have hh:=hd i m 1 zero_le_one le_rfl j hj x hx
    simpa only [one_pow,one_mul] using hh.trans (hDE i m).1
  · intro i m j hj x hx
    have hh:=he i m 1 zero_le_one le_rfl j hj x hx
    simpa only [one_pow,one_mul] using hh.trans (hDE i m).2
end zai
end SR
end
section
open Set TopologicalSpace
open scoped ContDiff
namespace SR
namespace zlK
namespace zes
open SM
variable {ι:Type*} [Fintype ι] {K:Compacts Base} {U:ι→ Set Base}
public def restrictTarget (P:zes ι (K:Set Base) U)
    (L:Compacts Base) (hL:(L:Set Base) ⊆ K):
    zes ι (L:Set Base) U where
  weight:=P.weight
  smooth:=P.smooth
  nonneg:=P.nonneg
  le_one:=P.le_one
  compact_support:=P.compact_support
  subordinate:=P.subordinate
  sum_eq_one:=fun x hx=>P.sum_eq_one x (hL hx)
end zes
end zlK
end SR
end
section
open Set TopologicalSpace
open scoped ContDiff Topology
namespace SR
namespace zai
open SM RM
public def zsG {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    (K:Compacts Base) (ε:ℝ):Compacts Base:=
  ⟨(K:Set Base) ∩ {x | ε≤ 4*‖zaz φ x‖^2},
    K.isCompact.inter_right (isClosed_le continuous_const
      (continuous_const.mul ((zv7 hφ).norm.pow 2)))⟩
lemma Zb8 {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    (K:Compacts Base) {ε:ℝ} (hε:0 < ε) {x:Base}
    (hx:x∈ (zsG hφ K ε:Set Base)):zaz φ x≠ 0:=by
  intro hz
  have hh:ε≤ 4*‖zaz φ x‖^2:=hx.2
  rw [hz,norm_zero] at hh
  norm_num at hh
  exact (not_le_of_gt hε) hh
lemma ZEO {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    (K:Compacts Base) {ε:ℝ} {x:Base} (hx:x∈ (K:Set Base))
    (B:Fin 3→ RVec 4) (hB:B≠ 0)
    (hm:ε*‖B‖ ≤ ‖zaF B (-(zaz φ x).2,(zaz φ x).1)‖):
    x∈ (zsG hφ K ε:Set Base):=
  ⟨hx,Zew B (zaz φ x) hB hm⟩
end zai
end SR
end
section
open Set TopologicalSpace
open scoped ContDiff BigOperators NNReal
namespace SR
namespace zai
open JP JP.Perturbation zae WE
lemma Zy8
    {φ:JP.Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    (K₀:Compacts SM.Base)
    (hnoncritical: ∀ x∈ (K₀:Set SM.Base),
      zaz (zaB φ) x≠ 0):
    ∃ (t:Finset K₀) (J S:ℕ→ ℝ) (p:ℕ→ ℕ) (A:ℕ→ ℝ),
      (∀ m,1≤ J m)∧(∀ m,1≤ S m)∧(∀ m,1≤ A m)∧
      ∀ {G:JP.Base→ JP.Space} (hG:ContDiff ℝ ∞ G)
        (K:Compacts SM.Base),(K:Set SM.Base) ⊆ K₀→
      ∀ D:ℝ,1≤ D→
      (∀ x∈ (K:Set SM.Base),
        Function.Injective (fderiv ℝ (G ∘ pI.symm) x))→
      (∀ x∈ (K:Set SM.Base),
        Good (RM.zak (G ∘ pI.symm) x)
          (zaz (zaB φ) x))→
      (∀ x∈ (K:Set SM.Base),
        ‖(NF.gramDet
          (SM.zaa SM.dx (G ∘ pI.symm) x)
          (SM.zaa SM.dy (G ∘ pI.symm) x))⁻¹‖ ≤ D)→
      (∀ x∈ (K:Set SM.Base),
        ‖zaF (RM.zak (G ∘ pI.symm) x)
          (-(zaz (zaB φ) x).2,
            (zaz (zaB φ) x).1)‖⁻¹≤ D)→
      ∀ (τ:ℝ) (s:ℝ≥0),0 < (s:ℝ)→ s≤ 1→
      ∀ B:ℕ→ ℝ,(∀ m,1≤ B m)→
      (∀ m j,j≤ m+3→ SR.WE.WB univ 1 j
        (B m/(s:ℝ)^(j-2)) (G ∘ pI.symm))→
      ∃ (L:t→ Compacts JP.Base)
        (T:(i:t)→ zah (F:=zbg) K→ₗ[ℝ]
          zah (F:=zbg) (zad (L i)))
        (c:(i:t)→ zau za8 0 G hG φ (L i) τ s),
        (∀ i,(zad (L i):Set SM.Base) ⊆ K)∧
        (∀ i m,(c i).C m=A m*(zgp J B D m)^(p m))∧
        (∀ i m,(c i).D m=0)∧
        (∀ i m,(c i).J m=zgp J B D m)∧
        (∀ i m j,j≤ m→ ∀ x∈ (c i).e.target,
          ‖iteratedFDerivWithin ℝ j (c i).e.symm (c i).e.target x‖ ≤ J m)∧
        (∀ m i f,zal (zad (L i)) s m (T i f)≤
          S m * zal K s m f)∧
        (∀ f x,∑ i,T i f x=f x):=by
  classical
  have hφ':=hφ.comp pI.symm.contDiff
  obtain ⟨t,e,J,hcover,hJ,hf,hi⟩:=ZaC hφ' K₀ hnoncritical
  obtain ⟨P⟩:=zlK.zzz K₀.isCompact
    (fun i:t=>(e i).chart.source) (fun i=>(e i).chart.open_source) hcover
  obtain ⟨p,A,hA,hsolver⟩:=Zy6
  refine ⟨t,J,P.zqV,p,A,hJ,P.zMP,hA,?_⟩
  intro G hG K hK D hD hImm hgood hgram hnormal τ s hs hs1 B hB hFj
  let Q:zlK.zes t (K:Set SM.Base)
      (fun i=>(e i).chart.source):=P.restrictTarget K hK
  let L:t→ Compacts JP.Base:=fun i=>zmS (Q.zj7 i)
  let T:(i:t)→ zah (F:=zbg) K→ₗ[ℝ]
      zah (F:=zbg) (zad (L i)):=
    fun i=>(Zbe (Q.zj7 i)).comp (Q.Zgy i)
  have hLK (i:t):(zad (L i):Set SM.Base) ⊆ K:=by
    simpa only [L,zAn] using Q.zNq i
  have hLe (i:t):(zad (L i):Set SM.Base) ⊆ (e i).chart.source:=by
    simpa only [L,zAn] using Q.zFC i
  have hc (i:t):=hsolver hG (L i) hφ (e i) (hLe i) J hJ (hf i) (hi i) D hD
    (fun x hx=>hImm x (hLK i hx)) (fun x hx=>hgood x (hLK i hx))
    (fun x hx=>hgram x (hLK i hx)) (fun x hx=>hnormal x (hLK i hx))
    τ s hs hs1 B hB (fun m j hj=>(hFj m j hj).ZeQ
      isOpen_univ (e i).chart.open_source (subset_univ _))
  choose c hC hzero hCJ hInv using hc
  refine ⟨L,T,c,hLK,hC,hzero,hCJ,hInv,?_,?_⟩
  · intro m i f
    change zal (zad (zmS (Q.zj7 i))) s m
      (zuC (Q.zj7 i) (Q.znm f i))≤ _
    rw [Zbf _ s hs]
    exact Q.Zgz m i s hs hs1 f
  · intro f x
    exact Q.zGU f x
end zai
end SR
end
section
open Set TopologicalSpace
open scoped ContDiff BigOperators NNReal
namespace SR
namespace zai
open JP JP.Perturbation zae WE
lemma Zy7
    {φ:JP.Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    (K₀:Compacts SM.Base)
    (hnoncritical: ∀ x∈ (K₀:Set SM.Base),
      zaz (zaB φ) x≠ 0):
    ∃ (N:ℕ) (J S:ℕ→ ℝ) (p:ℕ→ ℕ) (A:ℕ→ ℝ),
      (∀ m,1≤ J m)∧(∀ m,1≤ S m)∧(∀ m,1≤ A m)∧
      ∀ {G:JP.Base→ JP.Space} (_hG:ContDiff ℝ ∞ G)
        (K:Compacts SM.Base),(K:Set SM.Base) ⊆ K₀→
      ∀ D:ℝ,1≤ D→
      (∀ x∈ (K:Set SM.Base),
        Function.Injective (fderiv ℝ (G ∘ pI.symm) x))→
      (∀ x∈ (K:Set SM.Base),
        Good (RM.zak (G ∘ pI.symm) x)
          (zaz (zaB φ) x))→
      (∀ x∈ (K:Set SM.Base),
        ‖(NF.gramDet
          (SM.zaa SM.dx (G ∘ pI.symm) x)
          (SM.zaa SM.dy (G ∘ pI.symm) x))⁻¹‖ ≤ D)→
      (∀ x∈ (K:Set SM.Base),
        ‖zaF (RM.zak (G ∘ pI.symm) x)
          (-(zaz (zaB φ) x).2,
            (zaz (zaB φ) x).1)‖⁻¹≤ D)→
      ∀ (τ:ℝ) (s:ℝ≥0),0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      ∀ B:ℕ→ ℝ,(∀ m,1≤ B m)→
      (∀ m j,j≤ m+3→ SR.WE.WB univ 1 j
        (B m/(s:ℝ)^(j-2)) (G ∘ pI.symm))→
      ∀ q:ℕ,∀ f:zah (F:=zbg) K,
      ∃ X:RM.RField 4,ContDiff ℝ ∞ X∧tsupport X ⊆ K∧
        (∀ m,SR.WE.WB univ τ m
          ((N:ℝ)*splitSizeBudget q m
            (fun r=>A r*(zgp J B D r)^(p r))
            (zgp J B D) J S * zal K s
              (zau.za0 (P:=za8) q m) f) X)∧
        (∀ m,SR.WE.WB univ τ m
          ((τ/s)^(q+1)*(N:ℝ)*splitResidualBudget q m
            (fun r=>A r*(zgp J B D r)^(p r))
            (zgp J B D) J S * zal K s
              (zau.za0 (P:=za8) q m) f)
          (RM.zbA (G ∘ pI.symm) X +
            zav.displacement τ (zaB φ) f)):=by
  obtain ⟨t,J,S,p,A,hJ,hS,hA,hfamily⟩:=
    Zy8 hφ K₀ hnoncritical
  refine ⟨Fintype.card t,J,S,p,A,hJ,hS,hA,?_⟩
  intro G hG K hK D hD hImm hgood hgram hnormal τ s hτ hs hτs hs1 B hB hFj q f
  obtain ⟨L,T,c,hLK,hC,hzero,hCJ,hi,hT,hsum⟩:=
    hfamily hG K hK D hD hImm hgood hgram hnormal τ s hs hs1 B hB hFj
  exact explicit_finite_split_cancellation hG φ K L T c hτ hs hτs hs1 hLK
    (fun r=>A r*(zgp J B D r)^(p r))
    (zgp J B D) J S hJ hS
    (fun i=>⟨funext (hC i),funext (hzero i),funext (hCJ i)⟩)
    (fun i m j _ hj=>hi i m j hj) hT hsum q f
end zai
end SR
end
section
open Set TopologicalSpace
open scoped ContDiff BigOperators NNReal
namespace SR
namespace zai
open JP JP.Perturbation zae WE
lemma ZOz
    {φ:JP.Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    (K₀:Compacts SM.Base)
    {ε b:ℝ} (hε:0 < ε) (hb:0 < b):
    ∃ (N:ℕ) (J S:ℕ→ ℝ) (p:ℕ→ ℕ) (A:ℕ→ ℝ),
      (∀ m,1≤ J m)∧(∀ m,1≤ S m)∧(∀ m,1≤ A m)∧
      ∀ {G:JP.Base→ JP.Space} (_hG:ContDiff ℝ ∞ G)
        (K:Compacts SM.Base),(K:Set SM.Base) ⊆ K₀→
      ∀ D:ℝ,1≤ D→ (ε*b)⁻¹≤ D→
      (∀ x∈ (K:Set SM.Base),
        Function.Injective (fderiv ℝ (G ∘ pI.symm) x))→
      (∀ x∈ (K:Set SM.Base),
        b≤ ‖RM.zak (G ∘ pI.symm) x‖)→
      (∀ x∈ (K:Set SM.Base),
        ε*‖RM.zak (G ∘ pI.symm) x‖ ≤
          ‖zaF (RM.zak (G ∘ pI.symm) x)
            (-(zaz (zaB φ) x).2,
              (zaz (zaB φ) x).1)‖)→
      (∀ x∈ (K:Set SM.Base),
        ‖(NF.gramDet
          (SM.zaa SM.dx (G ∘ pI.symm) x)
          (SM.zaa SM.dy (G ∘ pI.symm) x))⁻¹‖ ≤ D)→
      ∀ (τ:ℝ) (s:ℝ≥0),0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      ∀ B:ℕ→ ℝ,(∀ m,1≤ B m)→
      (∀ m j,j≤ m+3→ SR.WE.WB univ 1 j
        (B m/(s:ℝ)^(j-2)) (G ∘ pI.symm))→
      ∀ q:ℕ,∀ f:zah (F:=zbg) K,
      ∃ X:RM.RField 4,ContDiff ℝ ∞ X∧tsupport X ⊆ K∧
        (∀ m,SR.WE.WB univ τ m
          ((N:ℝ)*splitSizeBudget q m
            (fun r=>A r*(zgp J B D r)^(p r))
            (zgp J B D) J S * zal K s
              (zau.za0 (P:=za8) q m) f) X)∧
        (∀ m,SR.WE.WB univ τ m
          ((τ/s)^(q+1)*(N:ℝ)*splitResidualBudget q m
            (fun r=>A r*(zgp J B D r)^(p r))
            (zgp J B D) J S * zal K s
              (zau.za0 (P:=za8) q m) f)
          (RM.zbA (G ∘ pI.symm) X +
            zav.displacement τ (zaB φ) f)):=by
  have hφ':=hφ.comp pI.symm.contDiff
  obtain ⟨N,J,S,p,A,hJ,hS,hA,hcancel⟩:=Zy7 hφ
    (zsG hφ' K₀ ε)
    (fun x hx=>Zb8 hφ' K₀ hε hx)
  refine ⟨N,J,S,p,A,hJ,hS,hA,?_⟩
  intro G hG K hK D hD hDB hImm hB hrel hgram τ s hτ hs hτs hs1 B hBP hFj q f
  have hn (x:SM.Base) (hx:x∈ (K:Set SM.Base)):
      RM.zak (G ∘ pI.symm) x≠ 0:=
    norm_pos_iff.mp (hb.trans_le (hB x hx))
  have hKK:(K:Set SM.Base) ⊆ zsG hφ' K₀ ε:=by
    intro x hx
    exact ZEO hφ' K₀ (hK hx) _ (hn x hx) (hrel x hx)
  have hgood (x:SM.Base) (hx:x∈ (K:Set SM.Base)):
      Good (RM.zak (G ∘ pI.symm) x)
        (zaz (zaB φ) x):=
    zr7 _ _ ((mul_pos hε (hb.trans_le (hB x hx))).trans_le (hrel x hx))
  have hnormal (x:SM.Base) (hx:x∈ (K:Set SM.Base)):
      ‖zaF (RM.zak (G ∘ pI.symm) x)
        (-(zaz (zaB φ) x).2,
          (zaz (zaB φ) x).1)‖⁻¹≤ D:=
    (Zej _ _ hε hb (hB x hx) (hrel x hx)).trans hDB
  exact hcancel hG K hKK D hD hImm hgood hgram hnormal τ s hτ hs hτs hs1 B hBP hFj q f
end zai
end SR
end
section
namespace SR
namespace zai
open RM JP JP.Perturbation
lemma Zy5 (N q m:ℕ)
    (J S A:ℕ→ ℝ) (p:ℕ→ ℕ) (B:ℕ→ ℝ→ ℝ) {D:ℝ}
    (hJ: ∀ r,1≤ J r) (hS: ∀ r,1≤ S r) (hA: ∀ r,1≤ A r) (hD:1≤ D)
    (hB: ∀ r,zar (B r)) (hB1: ∀ r x,1≤ x→ 1≤ B r x):
    zar (fun x=>(N:ℝ)*splitSizeBudget q m
      (fun r=>A r*(zgp J (fun j=>B j x) D r)^(p r))
      (zgp J (fun j=>B j x) D) J S)∧
    zar (fun x=>(N:ℝ)*splitResidualBudget q m
      (fun r=>A r*(zgp J (fun j=>B j x) D r)^(p r))
      (zgp J (fun j=>B j x) D) J S):=by
  let E:ℕ→ ℝ→ ℝ:=fun r x=>zgp J (fun j=>B j x) D r
  have hE (r:ℕ):zar (E r):=
    Zy1 J B (fun r=>zero_le_one.trans (hJ r))
      (zero_le_one.trans hD) hB r
  have hE1 (r:ℕ) (x:ℝ) (hx:1≤ x):1≤ E r x:=by
    have hb0:=zero_le_one.trans (hB1 r x hx)
    have hj0:=zero_le_one.trans (hJ (r+3))
    have hd0:=zero_le_one.trans hD
    have hs0:=sq_nonneg (J 1)
    dsimp [E,zgp]
    linarith
  have hC (r:ℕ):zar (fun x=>A r*(E r x)^(p r)):=
    (za4 (zero_le_one.trans (hA r))).mul ((hE r).pow (p r))
  have hC1 (r:ℕ) (x:ℝ) (hx:1≤ x):1≤ A r*(E r x)^(p r):=
    one_le_mul_of_one_le_of_one_le (hA r) (one_le_pow₀ (hE1 r x hx))
  have hJp (r:ℕ):zar (fun _:ℝ=>J r):=
    za4 (zero_le_one.trans (hJ r))
  have hSp (r:ℕ):zar (fun _:ℝ=>S r):=
    za4 (zero_le_one.trans (hS r))
  exact ⟨(za4 (Nat.cast_nonneg N)).mul
    (ZSx q m (fun r x=>A r*(E r x)^(p r)) E
      (fun r _=>J r) (fun r _=>S r) hC hE hJp hSp hC1),
    (za4 (Nat.cast_nonneg N)).mul
    (ZSw q m (fun r x=>A r*(E r x)^(p r)) E
      (fun r _=>J r) (fun r _=>S r) hC hE hJp hSp hC1)⟩
end zai
end SR
end
section
open Set TopologicalSpace
open scoped ContDiff BigOperators NNReal
namespace SR
namespace zai
open JP JP.Perturbation zae WE RM
lemma zUu (φ:SM.Base→ ℝ):
    zaB (φ ∘ pI)=φ:=by
  funext x
  simp only [zaB,Function.comp_apply,LinearIsometryEquiv.apply_symm_apply]
lemma Zx1
    (Γ:Finset (SM.Base→ ℝ)) (hΓ: ∀ φ∈ Γ,ContDiff ℝ ∞ φ)
    (K₀:Compacts SM.Base) {ε b D:ℝ}
    (hε:0 < ε) (hb:0 < b) (hD:1≤ D) (hDB:(ε*b)⁻¹≤ D)
    (B:ℕ→ ℝ→ ℝ) (hB: ∀ m,zar (B m))
    (hB1: ∀ m x,1≤ x→ 1≤ B m x) (q:ℕ):
    ∃ (d:ℕ→ ℕ) (E:ℕ→ ℝ),(∀ m,1≤ E m)∧
      ∀ x:ℝ,1≤ x→ ∀ φ∈ Γ,
      ∀ {G:JP.Base→ JP.Space} (_hG:ContDiff ℝ ∞ G)
        (K:Compacts SM.Base),(K:Set SM.Base) ⊆ K₀→
      (∀ y∈ (K:Set SM.Base),
        Function.Injective (fderiv ℝ (G ∘ pI.symm) y))→
      (∀ y∈ (K:Set SM.Base),b≤ ‖zak (G ∘ pI.symm) y‖)→
      (∀ y∈ (K:Set SM.Base),
        ε*‖zak (G ∘ pI.symm) y‖ ≤
          ‖zaF (zak (G ∘ pI.symm) y)
            (-(zaz φ y).2,(zaz φ y).1)‖)→
      (∀ y∈ (K:Set SM.Base),
        ‖(NF.gramDet
          (SM.zaa SM.dx (G ∘ pI.symm) y)
          (SM.zaa SM.dy (G ∘ pI.symm) y))⁻¹‖ ≤ D)→
      ∀ (τ:ℝ) (s:ℝ≥0),0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      (∀ m j,j≤ m+3→ SR.WE.WB univ 1 j
        (B m x/(s:ℝ)^(j-2)) (G ∘ pI.symm))→
      ∀ f:zah (F:=zbg) K,
      ∃ X:RField 4,ContDiff ℝ ∞ X∧tsupport X ⊆ K∧
        (∀ m,SR.WE.WB univ τ m
          (E m*x^(d m)*zal K s
            (zau.za0 (P:=za8) q m) f) X)∧
        (∀ m,SR.WE.WB univ τ m
          ((τ/s)^(q+1)*(E m*x^(d m))*zal K s
            (zau.za0 (P:=za8) q m) f)
          (zbA (G ∘ pI.symm) X +
            zav.displacement τ φ f)):=by
  classical
  have hsmooth (φ:Γ):ContDiff ℝ ∞ (φ.val ∘ pI):=
    (hΓ φ.val φ.property).comp pI.contDiff
  choose N J S p A hJ hS hA hc using fun φ:Γ=>
    ZOz (hsmooth φ) K₀ hε hb
  let C:=fun (φ:Γ) m x=>(N φ:ℝ)*splitSizeBudget q m
    (fun r=>A φ r*(zgp (J φ) (fun j=>B j x) D r)^(p φ r))
    (zgp (J φ) (fun j=>B j x) D) (J φ) (S φ)
  let R:=fun (φ:Γ) m x=>(N φ:ℝ)*splitResidualBudget q m
    (fun r=>A φ r*(zgp (J φ) (fun j=>B j x) D r)^(p φ r))
    (zgp (J φ) (fun j=>B j x) D) (J φ) (S φ)
  have hpoly (φ:Γ) (m:ℕ):zar (C φ m)∧zar (R φ m):=
    Zy5 (N φ) q m (J φ) (S φ) (A φ) (p φ) B
      (hJ φ) (hS φ) (hA φ) hD hB hB1
  let H:=fun m x=> ∑ φ:Γ,(C φ m x+R φ m x)
  have hH (m:ℕ):zar (H m):=
    zar.sum Finset.univ (fun φ:Γ=>fun x=>C φ m x+R φ m x)
      (fun φ _=>(hpoly φ m).1.add (hpoly φ m).2)
  choose d E hE hbound using hH
  have hnonneg (φ:Γ) (m:ℕ) (x:ℝ) (hx:1≤ x):0≤ C φ m x∧0≤ R φ m x:=by
    obtain ⟨_,_,_,h⟩:=(hpoly φ m).1
    obtain ⟨_,_,_,h'⟩:=(hpoly φ m).2
    exact ⟨(h x hx).1,(h' x hx).1⟩
  have hmajor (φ:Γ) (m:ℕ) (x:ℝ) (hx:1≤ x):
      C φ m x≤ E m*x^(d m)∧R φ m x≤ E m*x^(d m):=by
    have hh:C φ m x+R φ m x≤ H m x:=
      Finset.single_le_sum (fun ψ _=>add_nonneg (hnonneg ψ m x hx).1 (hnonneg ψ m x hx).2)
        (Finset.mem_univ φ)
    exact ⟨((le_add_of_nonneg_right (hnonneg φ m x hx).2).trans hh).trans (hbound m x hx).2,
      ((le_add_of_nonneg_left (hnonneg φ m x hx).1).trans hh).trans (hbound m x hx).2⟩
  refine ⟨d,E,hE,?_⟩
  intro x hx φ hφ G hG K hK hImm hBnorm hrel hgram τ s hτ hs hτs hs1 hFj f
  let γ:Γ:=⟨φ,hφ⟩
  have hrel': ∀ y∈ (K:Set SM.Base),
      ε*‖zak (G ∘ pI.symm) y‖ ≤
        ‖zaF (zak (G ∘ pI.symm) y)
          (-(zaz (zaB (γ.val ∘ pI)) y).2,
            (zaz (zaB (γ.val ∘ pI)) y).1)‖ :=by
    simpa only [zUu] using hrel
  obtain ⟨X,hX,hsp,hv,hr⟩:=hc γ hG K hK D hD hDB hImm hBnorm hrel' hgram
    τ s hτ hs hτs hs1 (fun j=>B j x) (fun j=>hB1 j x hx) hFj q f
  refine ⟨X,hX,hsp,?_,?_⟩
  · intro m
    exact (hv m).mono_const (mul_le_mul_of_nonneg_right (hmajor γ m x hx).1 (apply_nonneg _ _))
  · intro m
    have hh:=hr m
    simp only [zUu] at hh
    apply hh.mono_const
    have hm:=mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hmajor γ m x hx).2
        (pow_nonneg (div_nonneg hτ.le hs.le) (q+1)))
      (show 0≤ zal K s
        (zau.za0 (P:=za8) q m) f from apply_nonneg _ _)
    simpa only [R,mul_assoc] using hm
end zai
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
local instance Xcy: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zx0
    (Γ:A.centers→ Finset (SM.Base→ ℝ))
    (hΓ: ∀ i φ,φ∈ Γ i→ ContDiff ℝ ∞ φ)
    {ε b D:ℝ} (hε:0 < ε) (hb:0 < b) (hD:1≤ D) (hDB:(ε*b)⁻¹≤ D)
    (B:ℕ→ ℝ→ ℝ) (hB: ∀ m,RM.zar (B m))
    (hB1: ∀ m x,1≤ x→ 1≤ B m x) (q:ℕ):
    ∃ (d:ℕ→ ℕ) (E:ℕ→ ℝ),(∀ m,1≤ E m)∧
      ∀ {ι:A.centers→ Type*} [∀ i,Fintype (ι i)],
      ∀ x:ℝ,1≤ x→
      ∀ (F:M→ Space) (_hF:ContMDiff pM sM ∞ F)
        (φ:(i:A.centers)→ ι i→ SM.Base→ ℝ),
      (∀ i j,φ i j∈ Γ i)→
      ∀ K:(i:A.centers)→ ι i→ TopologicalSpace.Compacts SM.Base,
      (∀ i j,(K i j:Set SM.Base) ⊆
        (zad (A.zan i):Set SM.Base))→
      (∀ i j y,y∈ (K i j:Set SM.Base)→
        Function.Injective (fderiv ℝ (sC ∘ A.zab i F) y))→
      (∀ i j y,y∈ (K i j:Set SM.Base)→
        b≤ ‖RM.zak (sC ∘ A.zab i F) y‖)→
      (∀ i j y,y∈ (K i j:Set SM.Base)→
        ε*‖RM.zak (sC ∘ A.zab i F) y‖ ≤
          ‖zai.zaF
            (RM.zak (sC ∘ A.zab i F) y)
            (-(zaz (φ i j) y).2,(zaz (φ i j) y).1)‖)→
      (∀ i j y,y∈ (K i j:Set SM.Base)→
        ‖(NF.gramDet
          (SM.zaa SM.dx (sC ∘ A.zab i F) y)
          (SM.zaa SM.dy (sC ∘ A.zab i F) y))⁻¹‖ ≤ D)→
      ∀ (τ:ℝ) (s:ℝ≥0),0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      (∀ i m j,j≤ m+3→ WE.WB univ 1 j
        (B m x/(s:ℝ)^(j-2)) (sC ∘ A.zab i F))→
      ∀ target: ∀ i j,zah (F:=zbg) (K i j),
      ∃ W:M→ RM.RVec 4,ContMDiff pM 𝓘(ℝ,RM.RVec 4) ∞ W∧
        (∀ m,A.WB τ m
          (E m*x^(d m)*(∑ i:A.centers,∑ j,zal (K i j) s
            (zau.za0 (P:=za8) q m) (target i j))) W)∧
        (∀ m,A.TW τ m
          ((τ/s)^(q+1)*(E m*x^(d m))*(∑ i:A.centers,∑ j,
            zal (K i j) s
              (zau.za0 (P:=za8) q m) (target i j)))
          (zbN F (sC.symm ∘ W) +
            A.zba (fun i y=> ∑ j,
              zav.displacement τ (φ i j) (target i j) y))):=by
  classical
  choose e C hC solve using fun i:A.centers=>
    zai.Zx1 (Γ i) (hΓ i)
      (zad (A.zan i)) hε hb hD hDB B hB hB1 q
  obtain ⟨Dv,Dt,hDv,hDt,assemble⟩:=A.ZVX
  let S:=fun m x=> ∑ i:A.centers,C i m*x^(e i m)
  have hS (m:ℕ):RM.zar (S m):=
    RM.zar.sum Finset.univ
      (fun i:A.centers=>fun x=>C i m*x^(e i m)) (fun i _=>
        (RM.za4 (zero_le_one.trans (hC i m))).mul
          (RM.zga.pow (e i m)))
  let H:=fun m x=>(Dv m+Dt m+1)*S m x
  have hH (m:ℕ):RM.zar (H m):=
    (RM.za4 (by linarith [hDv m,hDt m])).mul (hS m)
  choose d E hE hpoly using hH
  have hSn (m:ℕ) (x:ℝ) (hx:1≤ x):0≤ S m x:=
    Finset.sum_nonneg (fun i _=>mul_nonneg (zero_le_one.trans (hC i m))
      (pow_nonneg (zero_le_one.trans hx) _))
  have hlocal (i:A.centers) (m:ℕ) (x:ℝ) (hx:1≤ x):C i m*x^(e i m)≤ S m x:=
    Finset.single_le_sum (fun j _=>mul_nonneg (zero_le_one.trans (hC j m))
      (pow_nonneg (zero_le_one.trans hx) (e j m))) (Finset.mem_univ i)
  have hrestore (m:ℕ) (x:ℝ) (hx:1≤ x):
      Dv m*S m x≤ E m*x^(d m)∧Dt m*S m x≤ E m*x^(d m):=by
    constructor
    · exact (mul_le_mul_of_nonneg_right (by linarith [hDt m]:Dv m≤ Dv m+Dt m+1)
        (hSn m x hx)).trans (hpoly m x hx).2
    · exact (mul_le_mul_of_nonneg_right (by linarith [hDv m]:Dt m≤ Dv m+Dt m+1)
        (hSn m x hx)).trans (hpoly m x hx).2
  refine ⟨d,E,hE,?_⟩
  intro ι inst x hx F hF φ hφ K hK hImm hnormal hrel hgram τ s hτ hs hτs hs1 hFj target
  have hsolve (i:A.centers) (j:ι i):=solve i x hx (φ i j) (hφ i j)
    (A.za3 i hF) (K i j) (hK i j)
    (by simpa only [A.zei] using hImm i j)
    (by simpa only [A.zei] using hnormal i j)
    (by simpa only [A.zei] using hrel i j)
    (by simpa only [A.zei] using hgram i j)
    τ s hτ hs hτs hs1 (by simpa only [A.zei] using hFj i) (target i j)
  choose X hX hsp hv hr using hsolve
  let N:=fun i (j:ι i) m=>zal (K i j) s
    (zau.za0 (P:=za8) q m) (target i j)
  let Cv:=fun i (j:ι i) m=>S m x*N i j m
  let Ct:=fun i (j:ι i) m=>(τ/s)^(q+1)*S m x*N i j m
  have hη:0≤ (τ/(s:ℝ))^(q+1):=pow_nonneg (div_nonneg hτ.le hs.le) _
  have hnv (i:A.centers) (j:ι i) (m:ℕ):0≤ Cv i j m:=
    mul_nonneg (hSn m x hx) (apply_nonneg _ _)
  have hnt (i:A.centers) (j:ι i) (m:ℕ):0≤ Ct i j m:=
    mul_nonneg (mul_nonneg hη (hSn m x hx)) (apply_nonneg _ _)
  obtain ⟨W,hW,hvW,hrW⟩:=assemble F hF φ (fun i j=>hΓ i _ (hφ i j)) K hK
    τ hτ (hτs.trans hs1) X hX hsp target Cv Ct hnv hnt
    (fun i j m=>(hv i j m).mono_const
      (mul_le_mul_of_nonneg_right (hlocal i m x hx) (apply_nonneg _ _)))
    (fun i j m=>(by
      have hh:=hr i j m
      simp only [A.zei] at hh
      exact hh.mono_const (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hlocal i m x hx) hη) (apply_nonneg _ _))))
  refine ⟨W,hW,?_,?_⟩
  · intro m k
    apply (hvW m k).mono_const
    have he:(∑ i:A.centers,∑ j,Cv i j m)=S m x*(∑ i:A.centers,∑ j,N i j m):=by
      simp only [Cv,Finset.mul_sum]
    rw [he,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hrestore m x hx).1
      (Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>apply_nonneg _ _)))
  · intro m k
    apply (hrW m k).mono_const
    have he:(∑ i:A.centers,∑ j,Ct i j m)=
        ((τ/s)^(q+1)*S m x)*(∑ i:A.centers,∑ j,N i j m):=by
      simp only [Ct,Finset.mul_sum]
    rw [he]
    have hh:=mul_le_mul_of_nonneg_left (hrestore m x hx).2 hη
    have hnorm:0≤ ∑ i:A.centers,∑ j:ι i,N i j m:=
      Finset.sum_nonneg (fun (i:A.centers) _=>
        Finset.sum_nonneg (fun (j:ι i) _=>(show 0≤ N i j m from apply_nonneg _ _)))
    linarith [mul_le_mul_of_nonneg_right hh hnorm]
end SmoothingAtlas
end FS
end SR
end
section
open Set
open scoped ContDiff NNReal
namespace SR
namespace JP
open WE
public def zpj (m:ℕ) (D A P:ℝ):ℝ:=
  2^m*D*(4*2^m*((1+2^m*P)*A)^2)
lemma ZtY {ι:Type*} {K:TopologicalSpace.Compacts SM.Base}
    (χ:zah (F:=ℝ) K) (m:ℕ) {D:ℝ} (hD:0≤ D)
    (hd: ∀ s:ℝ,0 < s→ s≤ 1→
      SR.WE.WB univ s m D (fun x=>((χ x * χ x:ℝ):ℂ)))
    (A P:ℝ):
    ∀ (τ s δ:ℝ)
      (φ:ι→ SM.Base→ ℝ) (Z:ι→ SM.Field 4),
      (∀ a,ContDiff ℝ ∞ (φ a))→ (∀ a,ContDiff ℝ ∞ (Z a))→
      0 < τ→ 0 < s→ τ≤ s→ s≤ 1→ 0≤ δ→ 0≤ A→ 0≤ P→
      (∀ a,SR.WE.WB univ s (m+1) (A*(δ*τ)) (Z a))→
      (∀ a v,‖v‖ ≤ 1→ SR.WE.WB univ s m P (SM.zaa v (φ a)))→
      ∀ l:RM.zb4 ι,
      SR.WE.WB univ s m (zpj m D A P*δ^2)
        (fun x=>(χ x)^2 • RM.zeD τ φ Z l x):=by
  let C:=4 * 2^m * ((1+2^m*P)*A)^2
  intro τ s δ φ Z hφ hZ hτ hs hτs hs1 hδ hA hP hb hp l
  have hquad:SR.WE.WB univ s m (δ^2*C) (RM.zeD τ φ Z l):=
    RM.Zfl isOpen_univ (fun a=>(hφ a).contDiffOn)
      (fun a=>(hZ a).contDiffOn) hτ hs hτs hδ hA hP m hb hp l
  have hcs:ContDiffOn ℝ ∞ (fun x=>((χ x * χ x:ℝ):ℂ)) univ:=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (χ.contDiff.contDiffOn.mul χ.contDiff.contDiffOn)
  have hqs:ContDiffOn ℝ ∞ (RM.zeD τ φ Z l) univ:=
    (RM.zqH hφ hZ τ l).contDiffOn
  have hout:SR.WE.WB univ s m (2^m*D*(δ^2*C))
      (fun x=>((χ x * χ x:ℝ):ℂ) • RM.zeD τ φ Z l x):=
    SM.zvx isOpen_univ.uniqueDiffOn hs hD
      (by dsimp [C]; positivity) hcs hqs (hd s hs hs1) hquad
  have he:(fun x=>(χ x)^2 • RM.zeD τ φ Z l x)=
      (fun x=>((χ x * χ x:ℝ):ℂ) • RM.zeD τ φ Z l x):=by
    funext x j
    rw [Pi.smul_apply,Pi.smul_apply,pow_two]
    rfl
  rw [he]
  convert hout using 1
  dsimp [zpj,C]
  ring
lemma ZMO (m:ℕ) (D A P:ℝ→ ℝ)
    (hD:RM.zar D) (hA:RM.zar A)
    (hP:RM.zar P):
    RM.zar (fun x=>zpj m (D x) (A x) (P x)):=by
  unfold zpj
  repeat first
    | exact hD
    | exact hA
    | exact hP
    | apply RM.zar.add
    | apply RM.zar.mul
    | apply RM.zar.pow
    | (apply RM.za4; positivity)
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
local instance XcE: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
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
local instance Xmb: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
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
end Perturbation
end JP
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open JP JP.Perturbation zae RM
local instance XwR:NormedAddCommGroup TF:=inferInstance
local instance XwS:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XwQ: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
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
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open JP JP.Perturbation zae RM
local instance Xx4:NormedAddCommGroup TF:=inferInstance
local instance Xx5:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xx3: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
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
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open JP JP.Perturbation zae
local instance XlP:NormedAddCommGroup TF:=inferInstance
local instance XlQ:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XlN: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XlO: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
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
end FS
end SR
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
namespace Perturbation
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
local instance XwF:NormedAddCommGroup TF:=inferInstance
local instance XwG:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XwE: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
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
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open JP JP.Perturbation zae RM
local instance Xxl:NormedAddCommGroup TF:=inferInstance
local instance Xxm:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xxk: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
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
lemma prove_R3Prop_GFF : R3Prop_GFF := by
  intro M _ _ _ _ A V houter ε κ b D₀ hε hκ hb FJ C J N B hFJ hFJ1 hC hJ hN hB hC1 hB1 q
  exact ZAx A V houter hε hκ hb FJ C J N B hFJ hFJ1 hC hJ hN hB hC1 hB1 q
end OAI.SR.FS.SmoothingAtlas
end

end

theorem OMA.solution : OMA.R_mo_78026_R3_H3_R1_H3_R1.H1 :=
  OAI.SR.FS.SmoothingAtlas.prove_R3Prop_GFF
