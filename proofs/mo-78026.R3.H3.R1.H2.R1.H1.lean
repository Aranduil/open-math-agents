import OMAReductions.R_mo_78026_R3_H3_R1_H2_R1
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
namespace zav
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
end zav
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
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
open SR.SM SR.WE
open SR.zav (zh6)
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
namespace JP
open WE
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
open Set Manifold
open JP (Base pI zeF)
variable {M V:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ztg (f:A.centers→ SM.Base→ V)
    (hf: ∀ i,ContDiff ℝ ∞ (f i)):ContMDiff pM 𝓘(ℝ,V) ∞ (A.zff f):=by
  have hh:ContMDiff pM 𝓘(ℝ,V) ∞
      (fun x=> ∑ i:A.centers,restore (i:M) (A.outer i) (f i ∘ pI) x):=
    ContMDiff.sum (fun i _=>ze2 (i:M) (A.outer_smooth i) (A.outer_support i)
      ((hf i).comp pI.contDiff))
  convert hh using 1
  funext x
  simp only [zff,Finset.sum_apply]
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
namespace SM
open JP WE
variable {n:ℕ} {G:Field n} {U:Set Base}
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
open scoped ContDiff
namespace SR
namespace JP
open WE
lemma zSS {U:Set Base} {O K:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    {c:LowJet × ℝ→ ℝ} (hc:ContDiffOn ℝ ∞ c (O ×ˢ Set.univ))
    (m:ℕ) (B:ℝ) (hB:1≤ B):
    ∃ D:ℝ,0≤ D∧ ∀ (Q:Base→ LowJet) (s:ℝ),0 < s→
      ContDiffOn ℝ ∞ Q U→ Set.MapsTo Q U K→ WB U s m B Q→
      ∀ t∈ Set.Icc (0:ℝ) 1,WB U s m D (fun p=>c (Q p,t)):=by
  have hcompact:IsCompact (K ×ˢ Set.Icc (0:ℝ) 1):=hK.prod isCompact_Icc
  have hsub:K ×ˢ Set.Icc (0:ℝ) 1 ⊆ O ×ˢ Set.univ:=
    fun _ hz=>⟨hKO hz.1,Set.mem_univ _⟩
  obtain ⟨D,hD,hb⟩:=zvb hU.uniqueDiffOn
    (hO.prod isOpen_univ).uniqueDiffOn hcompact hsub hc m
  refine ⟨(m.factorial:ℝ) * D * (2 * B) ^ m,by positivity,?_⟩
  intro Q s hs hQ hQK hQB t ht
  exact hb (fun p=>(Q p,t)) s (2 * B) hs (by linarith)
    (hQ.prodMk contDiffOn_const) (fun p hp=>⟨hQK hp,ht⟩)
    (Zi1 hU hQ hs hB m hQB ht)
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
omit [FiniteDimensional ℝ P] [CompleteSpace E] in
lemma zy6 {F:P × ℝ→ E} (hF:ContDiff ℝ ∞ F):
    ContDiff ℝ ∞ (zkO F):=
  (hF.fderiv_right (m:= ∞) (by simp)).clm_comp contDiff_const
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
universe u
namespace SR
namespace zha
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
end zha
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
namespace Expression
open WE
lemma zkN {O:Set LowJet} {U:Set Base} {G:Base→ Space}
    (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) U O)
    {e:Expression} (he:e.zam O) (t:ℝ):
    ContDiffOn ℝ ∞ (fun p=>e.eval G (p,t)) U:=
  (zmJ hG hQ he).comp (contDiffOn_id.prodMk contDiffOn_const)
    (fun _ hp=>⟨hp,Set.mem_univ t⟩)
end Expression
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
open WE
lemma Zi8 {U:Set Base} (hU:IsOpen U) {H:Base→ Space}
    (hH:ContDiff ℝ ∞ H) {s C:ℝ} (hs:0 < s) (hC:0≤ C)
    (m:ℕ) (w:List (Fin 2)) (a:Fin 4)
    (hb:WB U s (m + w.length) C H):
    WB U s m (C / s ^ w.length) (jet H w a):=by
  have hc:=hb.component hU.uniqueDiffOn hs.le hC hH.contDiffOn a
  have hcw:WB U s (m + (w.map cvV).length) C (fun p=>H p a):=by
    simpa only [List.length_map] using hc
  change WB U s m (C / s ^ w.length)
    (zcw (w.map cvV) (fun x=>H x a))
  simpa only [List.length_map] using hcw.zcw hU hs hC
    (contDiff_pi.mp hH a).contDiffOn (w.map cvV)
    (fun v hv=>by
      obtain ⟨i,_,rfl⟩:=List.mem_map.mp hv
      exact zsq i) m
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
namespace zbi
lemma zmJ {O:Set LowJet} {U:Set Base} {G:Fin 4→ Base→ Space}
    (hG: ∀ i,ContDiff ℝ ∞ (G i)) (hQ:Set.MapsTo (lowJet (G 0)) U O)
    {e:zbi} (he:e.zam O):
    ContDiffOn ℝ ∞ (e.eval G) (U ×ˢ Set.univ):=by
  induction e with
  | coeff c=>
    exact he.comp (((zep (hG 0)).comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun z hz=>⟨hQ hz.1,hz.2⟩)
  | atom i w a e ih=>
    exact (((zim (hG i) w a).comp contDiff_fst).contDiffOn.mul (ih he))
  | add e f ihe ihf=>exact (ihe he.1).add (ihf he.2)
lemma zkN {O:Set LowJet} {U:Set Base} {G:Fin 4→ Base→ Space}
    (hG: ∀ i,ContDiff ℝ ∞ (G i)) (hQ:Set.MapsTo (lowJet (G 0)) U O)
    {e:zbi} (he:e.zam O) (t:ℝ):
    ContDiffOn ℝ ∞ (fun p=>e.eval G (p,t)) U:=
  (zmJ hG hQ he).comp (contDiffOn_id.prodMk contDiffOn_const)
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
lemma Zpd {U:Set Base} {O K:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    (e:zbi) (he:e.zam O) (m:ℕ) (B:ℝ) (hB:1≤ B):
    ∃ D:ℝ,0≤ D∧ ∀ (G:Fin 4→ Base→ Space) (s:ℝ),0 < s→ s≤ 1→
      (∀ i,ContDiff ℝ ∞ (G i))→ Set.MapsTo (lowJet (G 0)) U K→
      WB U s (m + e.order) B (lowJet (G 0))→
      (∀ i:Fin 3,WB U s (m + e.order) 1 (G i.succ))→
      ∀ t∈ Set.Icc (0:ℝ) 1,
        WB U s m (D / s ^ e.loss) (fun p=>e.eval G (p,t)):=by
  induction e with
  | coeff c=>
    obtain ⟨D,hD,hd⟩:=zSS hU hO hK hKO he m B hB
    refine ⟨D,hD,?_⟩
    intro G s hs _ hG hGK hb _ t ht
    simpa only [loss,pow_zero,div_one,eval] using
      hd (lowJet (G 0)) s hs (zep (hG 0)).contDiffOn hGK
        (hb.zaH (by omega)) t ht
  | atom i w a e ih=>
    obtain ⟨D,hD,hd⟩:=ih he
    refine ⟨2 ^ m * B * D,by positivity,?_⟩
    intro G s hs hs1 hG hGK hb hv t ht
    have hQ:Set.MapsTo (lowJet (G 0)) U O:=fun _ hp=>hKO (hGK hp)
    have htail:=hd G s hs hs1 hG hGK
      (hb.zaH (by simp only [order]; omega))
      (fun j=>(hv j).zaH (by simp only [order]; omega)) t ht
    have hj:WB U s m
        (B / s ^ (if i=0 then w.length - 2 else w.length)) (jet (G i) w a):=by
      by_cases hi:i=0
      · subst i
        simp only [↓reduceIte]
        exact zB5 hU (hG 0) hs (zero_le_one.trans hB) m w a
          (hb.zaH (by simp only [order]; omega))
      · let j:Fin 3:=i.pred hi
        have hij:i=j.succ:=(Fin.succ_pred i hi).symm
        rw [hij]
        simp only [Fin.succ_ne_zero,↓reduceIte]
        exact (Zi8 hU (hG j.succ) hs zero_le_one m w a
          ((hv j).zaH (by simp only [order]; omega))).mono_const
            (div_le_div_of_nonneg_right hB (pow_nonneg hs.le _))
    have hp:=hj.mul_real hU.uniqueDiffOn hs.le (by positivity) (by positivity)
      (zim (hG i) w a).contDiffOn (zkN hG hQ (e:=e) he t) htail
    convert hp using 1 <;> first | rfl | simp only [loss,pow_add]; ring
  | add e f ihe ihf=>
    obtain ⟨D,hD,hd⟩:=ihe he.1
    obtain ⟨C,hC,hc⟩:=ihf he.2
    refine ⟨D + C,add_nonneg hD hC,?_⟩
    intro G s hs hs1 hG hGK hb hv t ht
    have hQ:Set.MapsTo (lowJet (G 0)) U O:=fun _ hp=>hKO (hGK hp)
    have hd':=hd G s hs hs1 hG hGK (hb.zaH (by simp only [order]; omega))
      (fun j=>(hv j).zaH (by simp only [order]; omega)) t ht
    have hc':=hc G s hs hs1 hG hGK (hb.zaH (by simp only [order]; omega))
      (fun j=>(hv j).zaH (by simp only [order]; omega)) t ht
    have hd'':WB U s m (D / s ^ max e.loss f.loss) (fun p=>e.eval G (p,t)):=
      hd'.mono_const (div_le_div_of_nonneg_left hD (pow_pos hs _)
        (pow_le_pow_of_le_one hs.le hs1 (le_max_left _ _)))
    have hc'':WB U s m (C / s ^ max e.loss f.loss) (fun p=>f.eval G (p,t)):=
      hc'.mono_const (div_le_div_of_nonneg_left hC (pow_pos hs _)
        (pow_le_pow_of_le_one hs.le hs1 (le_max_right _ _)))
    simpa only [loss,add_div,eval] using hd''.add hU.uniqueDiffOn hs.le
      (zkN hG hQ (e:=e) he.1 t) (zkN hG hQ (e:=f) he.2 t) hc''
end zbi
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
namespace zbi
public def zj9 (G:Fin 4→ Base→ Space) (j:Fin 3) (c:ℝ):Fin 4→ Base→ Space:=
  fun i p=>if i=j.succ then c • G i p else G i p
lemma ZP9 (G:Fin 4→ Base→ Space) (j:Fin 3) (c:ℝ):
    zj9 G j c 0=G 0:=by
  funext p
  simp only [zj9,Ne.symm (Fin.succ_ne_zero j),↓reduceIte]
lemma zOI {G:Fin 4→ Base→ Space} (hG: ∀ i,ContDiff ℝ ∞ (G i))
    (j:Fin 3) (c:ℝ): ∀ i,ContDiff ℝ ∞ (zj9 G j c i):=by
  intro i
  change ContDiff ℝ ∞ (fun p=>if i=j.succ then c • G i p else G i p)
  by_cases hi:i=j.succ
  · simpa only [zj9,hi,↓reduceIte] using ContDiff.const_smul c (hG j.succ)
  · simpa only [zj9,hi,↓reduceIte] using hG i
lemma zc9.zD6 {j:Fin 3} {e:zbi} {n:ℕ}
    (h:zc9 j e n) {G:Fin 4→ Base→ Space}
    (hG: ∀ i,ContDiff ℝ ∞ (G i)) (c:ℝ) (z:Base × ℝ):
    e.eval (zj9 G j c) z=c ^ n * e.eval G z:=by
  induction h with
  | coeff d=>simp only [eval,ZP9,pow_zero,one_mul]
  | zero n=>simp only [eval,mul_zero]
  | other i w a hi h ih=>
    have he:zj9 G j c i=G i:=by
      funext p
      simp only [zj9,hi,↓reduceIte]
    simp only [eval,he,ih]
    ring
  | same w a h ih=>
    have he:zj9 G j c j.succ=fun p=>c • G j.succ p:=by
      funext p
      simp only [zj9,↓reduceIte]
    simp only [eval,he,zui (hG j.succ),ih,pow_succ]
    ring
  | add he hf ihe ihf=>simp only [eval,ihe,ihf,mul_add]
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
lemma ZyZ {O:Set LowJet} (hO:IsOpen O) {e:Expression}
    (he:e.zam O) {G:Fin 4→ Base→ Space}
    (hG: ∀ i,ContDiff ℝ ∞ (G i)) (z:Base × ℝ) (hQ:lowJet (G 0) z.1∈ O):
    (e.variations 0).eval G z=e.variation (G 0) (G 1) z:=by
  have ha:=zDS hO hG (zGI he) 0 z hQ
  have hb:=zBZ hO (hG 0) (hG 1) he z hQ
  have ha':HasDerivAt (fun s:ℝ=>e.eval (fun p=>G 0 p + s • G 1 p) z)
      ((e.variations 0).eval G z) 0:=by
    change HasDerivAt _ (((zdS e).differentiate 0).eval G z) 0
    simpa only [zMO,ztd,Fin.succ_zero_eq_one] using ha
  exact ha'.unique hb
lemma ZpW {U:Set Base} {O K:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    (e:Expression) (he:e.zam O) (m:ℕ) (B:ℝ) (hB:1≤ B):
    ∃ D:ℝ,0≤ D∧ ∀ (G:Fin 4→ Base→ Space) (s:ℝ),0 < s→ s≤ 1→
      (∀ i,ContDiff ℝ ∞ (G i))→ Set.MapsTo (lowJet (G 0)) U K→
      WB U s (m + e.order) B (lowJet (G 0))→
      (∀ i:Fin 3,WB U s (m + e.order) 1 (G i.succ))→
      ∀ t∈ Set.Icc (0:ℝ) 1,∀ i:Fin 3,
        WB U s m (D / s ^ (e.loss + 6))
          (fun p=>(e.variations i).eval G (p,t)):=by
  classical
  have hex:=fun i:Fin 3=>Zpd hU hO hK hKO (e.variations i)
    (e.zmr hO he i) m B hB
  choose D hD hb using hex
  refine ⟨∑ i,D i,Finset.sum_nonneg (fun i _=>hD i),?_⟩
  intro G s hs hs1 hG hGK hGb hHb t ht i
  have hi:=hb i G s hs hs1 hG hGK
    (hGb.zaH (Nat.add_le_add_left (e.zQm i) m))
    (fun j=>(hHb j).zaH (Nat.add_le_add_left (e.zQm i) m)) t ht
  apply hi.mono_const
  calc
    D i / s ^ (e.variations i).loss≤ D i / s ^ (e.loss + 6):=
      div_le_div_of_nonneg_left (hD i) (pow_pos hs _)
        (pow_le_pow_of_le_one hs.le hs1 (e.Ziz i))
    _≤ (∑ j,D j) / s ^ (e.loss + 6):=
      div_le_div_of_nonneg_right (Finset.single_le_sum (fun j _=>hD j) (Finset.mem_univ i))
        (pow_nonneg hs.le _)
end Expression
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
open zbi
namespace zbi
public def rescale (G:Fin 4→ Base→ Space) (c:Fin 3→ ℝ):Fin 4→ Base→ Space:=
  ![G 0,fun p=>c 0 • G 1 p,fun p=>c 1 • G 2 p,fun p=>c 2 • G 3 p]
lemma ZO1 {G:Fin 4→ Base→ Space} (hG: ∀ i,ContDiff ℝ ∞ (G i))
    (c:Fin 3→ ℝ): ∀ i,ContDiff ℝ ∞ (rescale G c i):=by
  intro i
  fin_cases i
  · exact hG 0
  · exact ContDiff.const_smul (c 0) (hG 1)
  · exact ContDiff.const_smul (c 1) (hG 2)
  · exact ContDiff.const_smul (c 2) (hG 3)
lemma rescale_eq (G:Fin 4→ Base→ Space) (c:Fin 3→ ℝ):
    rescale G c=zj9 (zj9 (zj9 G 0 (c 0)) 1 (c 1)) 2 (c 2):=by
  funext i p
  fin_cases i <;> simp [rescale,zj9]
lemma ZvA {e:zbi} {n:Fin 3→ ℕ}
    (he: ∀ j,zc9 j e (n j)) {G:Fin 4→ Base→ Space}
    (hG: ∀ i,ContDiff ℝ ∞ (G i)) (c:Fin 3→ ℝ) (z:Base × ℝ):
    e.eval (rescale G c) z=
      (c 0 ^ n 0 * c 1 ^ n 1 * c 2 ^ n 2) * e.eval G z:=by
  rw [rescale_eq,(he 2).zD6
    (zOI (zOI hG 0 (c 0)) 1 (c 1)),
    (he 1).zD6 (zOI hG 0 (c 0)),(he 0).zD6 hG]
  ring
end zbi
namespace Expression
lemma ZWU (e:Expression) {G:Fin 4→ Base→ Space}
    (hG: ∀ i,ContDiff ℝ ∞ (G i)) (c:Fin 3→ ℝ) (z:Base × ℝ) (i:Fin 3):
    (e.variations i).eval (rescale G c) z=
      (c 0 * (if 1≤ i then c 1 else 1) * (if 2≤ i then c 2 else 1)) *
        (e.variations i).eval G z:=by
  have h:=ZvA (fun j=>e.ztc i j) hG c z
  fin_cases i <;> simpa using h
end Expression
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
open scoped ContDiff NNReal
namespace SR
namespace JP
open WE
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
end Perturbation
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
open zbi
lemma Zvp (e:zbi) (G:Base→ Space) (J:JetData) (z:Base × ℝ):
    e.zcq G (fun i w a p=>star (J i w a p)) z=star (e.zcq G J z):=by
  induction e with
  | coeff c=>simp only [zcq,Complex.star_def,Complex.conj_ofReal]
  | atom i w a e ih=>simp only [zcq,ih,star_mul']
  | add e f ihe ihf=>simp only [zcq,ihe,ihf,star_add]
lemma ZdA (e:Expression) (G:Base→ Space)
    (J K:zg9) (z:Base × ℝ):
    zeJ e G (zgy J) (zgy K) z=
      star (zeJ e G J K z):=by
  have he:zip G (zgy J) (zgy K)=
      fun i w a p=>star (zip G J K i w a p):=by
    funext i w a p
    fin_cases i <;> simp [zip,zgy]
  change (e.variations 1).zcq G _ z=_
  rw [he]
  exact Zvp (e.variations 1) G (zip G J K) z
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
open zbi
public def zBc (J:zg9):zg9:=fun w a p=>(J w a p).re
lemma ZSL (J:zg9):
    zgy (zgy J)=J:=by
  funext w a p
  exact star_star _
lemma ZNp (J:zg9):
    zBc J=(1 / 2:ℂ) • (J + zgy J):=by
  funext w a p
  apply Complex.ext <;> simp [zBc,zgy]
  ring
lemma ZMo (e:Expression) (G:Base→ Space)
    (J:zg9) (z:Base × ℝ):
    zeJ e G (zBc J) (zBc J) z=
      (((zeJ e G J J z).re +
        (zeJ e G J (zgy J) z).re) / 2:ℝ):=by
  rw [ZNp,zF5,zF6,
    zF4,zA4,zA4,
    ZdA]
  have hcross:=ZdA e G J (zgy J) z
  rw [ZSL] at hcross
  rw [hcross]
  apply Complex.ext <;> simp
  ring
lemma Zvn (e:zbi) (F:Fin 4→ Base→ Space) (z:Base × ℝ):
    e.zcq (F 0) (fun i w a p=>(jet (F i) w a p:ℂ)) z=(e.eval F z:ℂ):=by
  induction e with
  | coeff c=>rfl
  | atom i w a e ih=>simp only [zcq,eval,ih,Complex.ofReal_mul]
  | add e f ihe ihf=>simp only [zcq,eval,ihe,ihf,Complex.ofReal_add]
lemma ZCI (w:List (Fin 2)) (a:Fin 4) (p:Base):
    jet (0:Base→ Space) w a p=0:=by
  exact congrFun (zz2 (w.map cvV)) p
lemma zsL (e:Expression) (G H K:Base→ Space) (z:Base × ℝ):
    zeJ e G (fun w a p=>(jet H w a p:ℂ)) (fun w a p=>(jet K w a p:ℂ)) z=
      ((e.variations 1).eval ![G,H,K,0] z:ℂ):=by
  have he:zip G (fun w a p=>(jet H w a p:ℂ)) (fun w a p=>(jet K w a p:ℂ))=
      fun i w a p=>(jet (![G,H,K,0] i) w a p:ℂ):=by
    funext i w a p
    fin_cases i <;> simp [zip,ZCI]
  change (e.variations 1).zcq G _ z=_
  rw [he]
  exact Zvn (e.variations 1) ![G,H,K,0] z
lemma zEw (e:Expression) (G:Base→ Space)
    {H:Base→ Fin 4→ ℂ} (hH:ContDiff ℝ ∞ H) (z:Base × ℝ):
    (1 / 2:ℝ) * (e.variations 1).eval ![G,ze9 H,ze9 H,0] z=
      ((zeJ e G (zeo H) (zeo H) z).re +
        (zeJ e G (zeo H) (zgy (zeo H)) z).re) / 4:=by
  have he:(fun w a p=>(jet (ze9 H) w a p:ℂ))=zBc (zeo H):=by
    funext w a p
    exact congrArg Complex.ofReal (zTr hH w a p).symm
  have hh:=ZMo e G (zeo H) z
  rw [← he,zsL] at hh
  have hr:=congrArg Complex.re hh
  simp only [Complex.ofReal_re] at hr
  linarith
end JP
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
open WE zbi zeU
lemma ZdB {ι κ:Type*} (a:Finset ι) (b:Finset κ)
    (e:Expression) (G:Base→ Space) (J:ι→ zg9) (K:κ→ zg9)
    (z:Base × ℝ):
    zeJ e G (∑ i∈ a,J i) (∑ j∈ b,K j) z=
      ∑ i∈ a,∑ j∈ b,zeJ e G (J i) (K j) z:=by
  change zNS e G z (∑ i∈ a,J i) (∑ j∈ b,K j)=_
  rw [map_sum]
  simp only [LinearMap.sum_apply,map_sum]
  rw [Finset.sum_comm]
  rfl
lemma Zqg:zeo (0:Base→ Fin 4→ ℂ)=0:=by
  funext w a p
  exact congrFun (zz2 (w.map cvV)) p
lemma Zqf {ι:Type*} (a:Finset ι) (H:ι→ Base→ Fin 4→ ℂ)
    (hH: ∀ i∈ a,ContDiff ℝ ∞ (H i)):
    zeo (fun p=> ∑ i∈ a,H i p)= ∑ i∈ a,zeo (H i):=by
  classical
  induction a using Finset.induction_on with
  | empty=>
    simp only [Finset.sum_empty]
    exact Zqg
  | @insert i a hi ih=>
    have hsm:ContDiff ℝ ∞ (fun p=> ∑ j∈ a,H j p):=
      ContDiff.sum (fun j hj=>hH j (Finset.mem_insert_of_mem hj))
    simp only [Finset.sum_insert hi]
    rw [zJj (hH i (Finset.mem_insert_self _ _)) hsm,
      ih (fun j hj=>hH j (Finset.mem_insert_of_mem hj))]
lemma ZSM {ι:Type*} (a:Finset ι) (J:ι→ zg9):
    zgy (∑ i∈ a,J i)= ∑ i∈ a,zgy (J i):=by
  funext w b p
  simp [zgy,Finset.sum_apply,star_sum]
end JP
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
open zbi zeU
lemma ZAK {ι:Type*} [Fintype ι]
    (e:Expression) (G:Base→ Space) (H:ι→ Base→ Fin 4→ ℂ)
    (hH: ∀ i,ContDiff ℝ ∞ (H i)) (z:Base × ℝ):
    (1 / 2:ℝ) * (e.variations 1).eval
      ![G,ze9 (fun p=> ∑ i,H i p),ze9 (fun p=> ∑ i,H i p),0] z=
      (∑ i,∑ j,(zeJ e G (zeo (H i)) (zeo (H j)) z).re / 4) +
      ∑ i,∑ j,(zeJ e G (zeo (H i))
        (zgy (zeo (H j))) z).re / 4:=by
  have hsum:ContDiff ℝ ∞ (fun p=> ∑ i,H i p):=ContDiff.sum (fun i _=>hH i)
  rw [zEw e G hsum,Zqf Finset.univ H (fun i _=>hH i),
    ZSM,ZdB,ZdB]
  simp only [Complex.re_sum,Finset.sum_div,add_div]
public def zqv {ι:Type*} [Fintype ι] (τ:ℝ) (φ:ι→ Base→ ℝ)
    (H:ι→ Base→ Fin 4→ ℂ):Base→ Fin 4→ ℂ:=
  fun p=> ∑ i,phase τ (φ i) p • H i p
lemma ZAI {ι:Type*} [Fintype ι]
    (e:Expression) (G:Base→ Space) (φ:ι→ Base→ ℝ) (H:ι→ Base→ Fin 4→ ℂ)
    (hφ: ∀ i,ContDiff ℝ ∞ (φ i)) (hH: ∀ i,ContDiff ℝ ∞ (H i)) (τ:ℝ) (z:Base × ℝ):
    (1 / 2:ℝ) * (e.variations 1).eval
      ![G,ze9 (zqv τ φ H),ze9 (zqv τ φ H),0] z=
      (∑ i,∑ j,((phase τ (φ i) z.1 * phase τ (φ j) z.1) *
        zfH e G (zgs (φ i) (φ j)) (zg5 (H i) (H j)) τ 1 z).re / 4) +
      ∑ i,∑ j,((phase τ (φ i) z.1 * phase τ (fun p=> -φ j p) z.1) *
        zfH e G (zgs (φ i) (fun p=> -φ j p))
          (zg5 (H i) (zfa (H j))) τ 1 z).re / 4:=by
  have hsm (i:ι):ContDiff ℝ ∞ (fun p=>phase τ (φ i) p • H i p):=
    (zgP (hφ i) τ).smul (hH i)
  rw [show zqv τ φ H=fun p=> ∑ i,phase τ (φ i) p • H i p from rfl,
    ZAK e G _ hsm]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [zxq]
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [← zJk (hsm j),zPa,zxq]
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
lemma ZJd (τ:ℝ) (φ ψ:Base→ ℝ) (p:Base):
    phase τ φ p * phase τ ψ p=phase τ (fun x=>φ x + ψ x) p:=by
  simp only [phase,Complex.ofReal_add,mul_add,Complex.exp_add]
public def zsM {n:ℕ} {ι:Type*} [Fintype ι] [DecidableEq ι]
    (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (φ:ι→ Base→ ℝ) (H:ι→ Base→ Fin 4→ ℂ) (τ t:ℝ) (p:Base):ℝ:=
  (∑ i,∑ j,(phase τ (fun x=>φ i x + φ j x) p *
    zgQ P ε G (φ i) (φ j) (H i) (H j) τ t p).re) +
  ∑ i,∑ j∈ Finset.univ.erase i,
    (phase τ (fun x=>φ i x - φ j x) p *
      zgQ P ε G (φ i) (fun x=> -φ j x)
        (H i) (zfa (H j)) τ t p).re
lemma ZMA {n:ℕ}
    (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (φ:Base→ ℝ) (H:Base→ Fin 4→ ℂ) (τ t:ℝ) (p:Base):
    zeK P ε G φ H τ t p=
      (zgQ P ε G φ (fun x=> -φ x) H (zfa H) τ t p).re:=by
  simp only [zeK,zgQ,Complex.div_ofNat_re]
lemma ZdN {n:ℕ}
    (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (φ ψ:Base→ ℝ) (H K:Base→ Fin 4→ ℂ) (τ:ℝ) (z:Base × ℝ):
    (phase τ (fun x=>φ x + ψ x) z.1 *
      zgQ P ε G φ ψ H K τ z.2 z.1).re=
    ∑ l,ε ^ (l.val + 1) *
      ((phase τ φ z.1 * phase τ ψ z.1) *
        zfH (P l) G (zgs φ ψ) (zg5 H K) τ 1 z).re / 4:=by
  rw [← ZJd]
  simp only [zgQ,conjugated,div_eq_mul_inv,Finset.mul_sum,
    Finset.sum_mul,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro l hl
  simp only [Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,Complex.inv_re,Complex.inv_im,
    Complex.normSq_ofNat]
  norm_num
  ring
lemma ZXD {n:ℕ} {ι:Type*} [Fintype ι]
    (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (φ:ι→ Base→ ℝ) (H:ι→ Base→ Fin 4→ ℂ)
    (hφ: ∀ i,ContDiff ℝ ∞ (φ i)) (hH: ∀ i,ContDiff ℝ ∞ (H i))
    (τ:ℝ) (z:Base × ℝ):
    (∑ l:Fin n,ε ^ (l.val + 1) * ((1 / 2:ℝ) * ((P l).variations 1).eval
      ![G,ze9 (zqv τ φ H),ze9 (zqv τ φ H),0] z))=
    (∑ i,∑ j,(phase τ (fun x=>φ i x + φ j x) z.1 *
      zgQ P ε G (φ i) (φ j) (H i) (H j) τ z.2 z.1).re) +
    ∑ i,∑ j,(phase τ (fun x=>φ i x - φ j x) z.1 *
      zgQ P ε G (φ i) (fun x=> -φ j x)
        (H i) (zfa (H j)) τ z.2 z.1).re:=by
  classical
  simp only [ZAI _ G φ H hφ hH τ z,
    mul_add,Finset.mul_sum,Finset.sum_add_distrib]
  congr 1 <;> rw [Finset.sum_comm] <;> apply Finset.sum_congr rfl <;> intro i hi <;>
    rw [Finset.sum_comm] <;> apply Finset.sum_congr rfl <;> intro j hj
  · simpa only [mul_div_assoc] using (ZdN P ε G (φ i) (φ j) (H i) (H j) τ z).symm
  · simpa only [mul_div_assoc,sub_eq_add_neg] using (ZdN P ε G (φ i) (fun x=> -φ j x)
      (H i) (zfa (H j)) τ z).symm
lemma ZMY {n:ℕ} {ι:Type*} [Fintype ι] [DecidableEq ι]
    (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (φ:ι→ Base→ ℝ) (H:ι→ Base→ Fin 4→ ℂ)
    (hφ: ∀ i,ContDiff ℝ ∞ (φ i)) (hH: ∀ i,ContDiff ℝ ∞ (H i))
    (τ t:ℝ) (p:Base):
    (∑ l:Fin n,ε ^ (l.val + 1) * ((1 / 2:ℝ) * ((P l).variations 1).eval
      ![G,ze9 (zqv τ φ H),ze9 (zqv τ φ H),0] (p,t)))=
    (∑ i,zeK P ε G (φ i) (H i) τ t p) +
      zsM P ε G φ H τ t p:=by
  rw [ZXD P ε G φ H hφ hH τ (p,t)]
  have hrow (i:ι):
      (∑ j,(phase τ (fun x=>φ i x - φ j x) p *
        zgQ P ε G (φ i) (fun x=> -φ j x)
          (H i) (zfa (H j)) τ t p).re)=
      zeK P ε G (φ i) (H i) τ t p +
      ∑ j∈ Finset.univ.erase i,(phase τ (fun x=>φ i x - φ j x) p *
        zgQ P ε G (φ i) (fun x=> -φ j x)
          (H i) (zfa (H j)) τ t p).re:=by
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]
    have hz:phase τ (fun _:Base=>(0:ℝ)) p=1:=by simp [phase]
    simp only [sub_self,hz,one_mul,ZMA]
    ring
  simp only [hrow,Finset.sum_add_distrib,zsM]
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
open zbi zeU WE
lemma ZMp (e:Expression) (G:Base→ Space)
    (J K:zg9) (z:Base × ℝ) (hK: ∀ w a,K w a z.1=0):
    zeJ e G J K z=0:=by
  have he:zeJ e G J K z=zeJ e G J 0 z:=by
    apply zbi.zWd
    intro i w a
    fin_cases i
    · rfl
    · rfl
    · exact hK w a
    · rfl
  rw [he]
  change zNS e G z J 0=0
  exact map_zero _
namespace Perturbation
lemma zGa {n:ℕ} {P:Fin n→ Expression}
    {U:Set Base} {O:Set LowJet} (hO:IsOpen O) (hP: ∀ l,(P l).zam O)
    {G:Base→ Space} {φ ψ:Base→ ℝ} {H K:Base→ Fin 4→ ℂ}
    (hG:ContDiff ℝ ∞ G) (hφ:ContDiff ℝ ∞ φ) (hψ:ContDiff ℝ ∞ ψ)
    (hH:ContDiff ℝ ∞ H) (hK:ContDiff ℝ ∞ K)
    (hQ:Set.MapsTo (lowJet G) U O) (ε τ t:ℝ):
    ContDiffOn ℝ ∞ (zgQ P ε G φ ψ H K τ t) U:=by
  exact (ContDiffOn.sum fun l _=>
    (zrB (hP l) hG (zqx hφ hψ)
      (zqw hH hK) hO hQ τ 1 t).const_smul _).div_const 4
lemma ZMM {n:ℕ} (P:Fin n→ Expression) (ε:ℝ)
    (G:Base→ Space) (φ ψ:Base→ ℝ) (H K:Base→ Fin 4→ ℂ)
    (τ t:ℝ) {p:Base} (hp:p ∉ tsupport H ∩ tsupport K):
    zgQ P ε G φ ψ H K τ t p=0:=by
  have hz (l:Fin n):zfH (P l) G (zgs φ ψ)
      (zg5 H K) τ 1 (p,t)=0:=by
    have hn:phase τ φ p * phase τ ψ p≠ 0:=
      mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
    have he:zeJ (P l) G (zeo (fun x=>phase τ φ x • H x))
        (zeo (fun x=>phase τ ψ x • K x)) (p,t)=0:=by
      by_cases hH:p∈ tsupport H
      · have hK:p ∉ tsupport K:=fun hk=>hp ⟨hH,hk⟩
        have hk:p ∉ tsupport (fun x=>phase τ ψ x • K x):=
          fun hx=>hK (tsupport_smul_subset_right (phase τ ψ) K hx)
        exact ZMp (P l) G _ _ _
          (fun w a=>zJl hk w a)
      · have hh:p ∉ tsupport (fun x=>phase τ φ x • H x):=
          fun hx=>hH (tsupport_smul_subset_right (phase τ φ) H hx)
        exact zNT (P l) G _ _ _
          (fun w a=>zJl hh w a)
    rw [zxq] at he
    exact (mul_eq_zero.mp he).resolve_left hn
  simp only [zgQ,conjugated,hz,smul_zero,Finset.sum_const_zero,
    zero_div]
lemma zGb {n:ℕ} (P:Fin n→ Expression) (ε:ℝ)
    (G:Base→ Space) (φ ψ:Base→ ℝ) (H K:Base→ Fin 4→ ℂ) (τ t:ℝ):
    tsupport (zgQ P ε G φ ψ H K τ t) ⊆ tsupport H ∩ tsupport K:=by
  apply closure_minimal _ ((isClosed_tsupport H).inter (isClosed_tsupport K))
  intro p hp
  by_contra hn
  exact hp (ZMM P ε G φ ψ H K τ t hn)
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
public def zA7 {ι:Type*} (S:ι→ Set Base):
    RM.zb4 ι→ Set Base
  | .inl i=>S i
  | .inr ⟨i,j,_⟩=>S i ∩ S j
lemma ZSN (H:Base→ Fin 4→ ℂ):tsupport (zfa H) ⊆ tsupport H:=by
  apply closure_minimal _ (isClosed_tsupport H)
  intro p hp
  by_contra hn
  apply hp
  funext a
  simp only [zfa,image_eq_zero_of_notMem_tsupport hn,Pi.zero_apply,star_zero]
lemma ZMx {n:ℕ} {ι:Type*}
    (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (φ:ι→ Base→ ℝ) (H:ι→ Base→ Fin 4→ ℂ) (τ t:ℝ)
    {S:ι→ Set Base} (hH: ∀ i,tsupport (H i) ⊆ S i):
    ∀ l,tsupport (zmc P ε G φ H τ t l) ⊆ zA7 S l:=by
  intro l
  rcases l with i | ⟨i,j,b⟩
  · exact (zGb P ε G (φ i) (φ i) (H i) (H i) τ t).trans
      (fun _ hp=>hH i hp.1)
  · cases b
    · exact (zGb P ε G (φ i) (φ j) (H i) (H j) τ t).trans
        (Set.inter_subset_inter (hH i) (hH j))
    · exact (zGb P ε G (φ i) (fun p=> -φ j p)
        (H i) (zfa (H j)) τ t).trans
        (Set.inter_subset_inter (hH i) ((ZSN (H j)).trans (hH j)))
lemma ZMI {n:ℕ} {ι:Type*} [Fintype ι] [DecidableEq ι]
    (P:Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (φ:ι→ Base→ ℝ) (H:ι→ Base→ Fin 4→ ℂ) (τ t:ℝ) (p:Base):
    zsM P ε G φ H τ t p=
      ∑ l:RM.zb4 ι,
        (phase τ (zxr φ l) p * zmc P ε G φ H τ t l p).re:=by
  have hsplit (i:ι):
      (∑ j,(phase τ (fun x=>φ i x + φ j x) p *
        zgQ P ε G (φ i) (φ j) (H i) (H j) τ t p).re)=
      (phase τ (fun x=>2 * φ i x) p *
        zgQ P ε G (φ i) (φ i) (H i) (H i) τ t p).re +
      ∑ j∈ Finset.univ.erase i,(phase τ (fun x=>φ i x + φ j x) p *
        zgQ P ε G (φ i) (φ j) (H i) (H j) τ t p).re:=by
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]
    have hh:(fun x=>φ i x + φ i x)=(fun x=>2 * φ i x):=by funext x; ring
    rw [hh,add_comm]
  rw [zsM,Fintype.sum_sum_type]
  simp only [hsplit,Finset.sum_add_distrib]
  change _=_ + ∑ l:Σ i:ι,{j:ι // j≠ i} × Bool,_
  rw [Fintype.sum_sigma]
  have hcross:
      (∑ i,∑ j∈ Finset.univ.erase i,(phase τ (fun x=>φ i x + φ j x) p *
        zgQ P ε G (φ i) (φ j) (H i) (H j) τ t p).re) +
      (∑ i,∑ j∈ Finset.univ.erase i,(phase τ (fun x=>φ i x - φ j x) p *
        zgQ P ε G (φ i) (fun x=> -φ j x) (H i) (zfa (H j)) τ t p).re)=
      ∑ i,∑ l:{j:ι // j≠ i} × Bool,
        (phase τ (zxr φ (.inr ⟨i,l⟩)) p *
          zmc P ε G φ H τ t (.inr ⟨i,l⟩) p).re:=by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Fintype.sum_prod_type,← Finset.sum_add_distrib]
    trans ∑ j:{j:ι // j≠ i},
      ((phase τ (fun x=>φ i x + φ j x) p *
        zgQ P ε G (φ i) (φ j) (H i) (H j) τ t p).re +
       (phase τ (fun x=>φ i x - φ j x) p *
        zgQ P ε G (φ i) (fun x=> -φ j x)
          (H i) (zfa (H j)) τ t p).re)
    · exact Finset.sum_subtype (Finset.univ.erase i) (fun j=>by simp) _
    apply Finset.sum_congr rfl
    intro j hj
    rw [Fintype.sum_bool]
    simp only [zxr,zmc,Bool.false_eq_true,↓reduceIte]
    ring
  change (_ + _) + _=_ + _
  rw [add_assoc,hcross]
  rfl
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
lemma ZNS {ι:Type*} [Fintype ι]
    (τ:ℝ) (φ:ι→ Base→ ℝ) (H:ι→ Base→ Fin 4→ ℂ):
    ze9 (zqv τ φ H)=
      zav.zew τ (fun i=>zaB (φ i))
        (fun i=>zcM (H i)) ∘ pI:=by
  funext x a
  simp only [ze9,zqv,Finset.sum_apply,Complex.re_sum,
    zav.zew,Function.comp_apply,zav.displacement,
    zav.zcV,zav.realPart,zaB,zcM,
    pI.symm_apply_apply,Pi.smul_apply,smul_eq_mul,zzl]
lemma Zse {ι:Type*} (φ:ι→ Base→ ℝ)
    (l:RM.zb4 ι) (x:SM.Base):
    zxr φ l (pI.symm x)=
      RM.zgv (fun i=>zaB (φ i)) l x:=by
  rcases l with i | ⟨i,j,b⟩
  · rfl
  · cases b <;> rfl
public def zoQ {n:ℕ} {ι:Type*}
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (φ:ι→ Base→ ℝ) (H:ι→ Base→ Fin 4→ ℂ) (τ t:ℝ)
    (l:RM.zb4 ι):SM.Tensor:=
  fun p k=>zmc (P k) ε G φ H τ t l (pI.symm p)
lemma zUG {n:ℕ} {ι:Type*}
    [Fintype ι] [DecidableEq ι]
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (φ:ι→ Base→ ℝ) (H:ι→ Base→ Fin 4→ ℂ)
    (hφ: ∀ i,ContDiff ℝ ∞ (φ i)) (hH: ∀ i,ContDiff ℝ ∞ (H i)) (τ t:ℝ):
    let X:=zav.zew τ (fun i=>zaB (φ i))
      (fun i=>zcM (H i))
    zc5 P ε G X t=
      znK P ε G φ H τ t +
        fun p=> ∑ l:RM.zb4 ι,
          zav.displacement τ
            (RM.zgv (fun i=>zaB (φ i)) l)
            (zoQ P ε G φ H τ t l) p:=by
  dsimp only
  funext p k
  unfold zc5
  rw [← ZNS τ φ H]
  rw [ZMY (P k) ε G φ H hφ hH τ t (pI.symm p),
    ZMI]
  simp only [Pi.add_apply,Finset.sum_apply,znK]
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  simp only [zav.displacement,zav.zcV,zav.realPart,
    Pi.smul_apply,smul_eq_mul,zoQ]
  rw [← Zse φ l p]
  exact congrArg Complex.re (congrArg (fun z:ℂ=>z *
    zmc (P k) ε G φ H τ t l (pI.symm p))
      (zzl τ (zxr φ l) (pI.symm p))).symm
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
open TopologicalSpace
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace Perturbation
open WE
lemma zF7 {n:ℕ} {ι:Type*}
    {P:Fin n→ Expression} {U:Set Base} {O:Set LowJet}
    (hO:IsOpen O) (hP: ∀ j,(P j).zam O) {G:Base→ Space}
    {φ:ι→ Base→ ℝ} {H:ι→ Base→ Fin 4→ ℂ}
    (hG:ContDiff ℝ ∞ G) (hφ: ∀ i,ContDiff ℝ ∞ (φ i))
    (hH: ∀ i,ContDiff ℝ ∞ (H i)) (hQ:Set.MapsTo (lowJet G) U O)
    (ε τ t:ℝ) (l:RM.zb4 ι):
    ContDiffOn ℝ ∞ (zmc P ε G φ H τ t l) U:=by
  rcases l with i | ⟨i,j,b⟩
  · exact zGa hO hP hG (hφ i) (hφ i) (hH i) (hH i) hQ ε τ t
  · cases b
    · exact zGa hO hP hG (hφ i) (hφ j) (hH i) (hH j) hQ ε τ t
    · exact zGa hO hP hG (hφ i) (hφ j).neg
        (hH i) (zsZ (hH j)) hQ ε τ t
public def zA8 {n:ℕ} {ι:Type*}
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (φ:ι→ Base→ ℝ) (H:ι→ Base→ Fin 4→ ℂ) (τ t:ℝ)
    (l:RM.zb4 ι):Base→ Fin 3→ ℂ:=
  fun x k=>zmc (P k) ε G φ H τ t l x
lemma ZdE {n:ℕ} {ι:Type*}
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (φ:ι→ Base→ ℝ) (H:ι→ Base→ Fin 4→ ℂ) (τ t:ℝ)
    {S:ι→ Set Base} (hS: ∀ i,IsClosed (S i)) (hH: ∀ i,tsupport (H i) ⊆ S i)
    (l:RM.zb4 ι):
    tsupport (zA8 P ε G φ H τ t l) ⊆ zA7 S l:=by
  have hclosed:IsClosed (zA7 S l):=by
    rcases l with i | ⟨i,j,b⟩
    · exact hS i
    · exact (hS i).inter (hS j)
  apply closure_minimal _ hclosed
  intro x hx
  by_contra hn
  apply hx
  funext k
  change zmc (P k) ε G φ H τ t l x=0
  exact image_eq_zero_of_notMem_tsupport (fun hp=>hn
    (ZMx (P k) ε G φ H τ t hH l hp))
end Perturbation
end JP
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace Perturbation
public def zry {n:ℕ} {ι:Type*}
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    (φ:ι→ Base→ ℝ) (H:ι→ Base→ Fin 4→ ℂ) (τ t:ℝ)
    (l:RM.zb4 ι):SM.Tensor:=
  RM.zeD τ (fun i=>zaB (φ i))
    (fun i=>zcM (H i)) l + zoQ P ε G φ H τ t l
lemma zVT (τ:ℝ) (φ:SM.Base→ ℝ) (A B:SM.Tensor):
    zav.displacement τ φ (A + B)=
      zav.displacement τ φ A + zav.displacement τ φ B:=by
  funext p i
  simp only [zav.displacement,zav.zcV,zav.realPart,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Complex.add_re]
end Perturbation
end JP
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
local instance XDu (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance XDv (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace SR
variable {M V:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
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
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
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
local instance XgB: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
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
lemma zLt (m:ℕ) (A₀ B₀:ℝ) (hA:0≤ A₀) (hB:0≤ B₀):
    ∃ D:ℝ,0≤ D∧ ∀ (τ δ:ℝ),0 < τ→ τ≤ 1→ 0≤ δ→ δ≤ τ→
      ∀ (U V:M→ Space),ContMDiff pM sM ∞ U→
      ContMDiff pM sM ∞ V→
      A.WB τ (m+1) (A₀*(δ*τ)) U→
      A.WB τ (m+1) (B₀*δ^2) V→
      A.TW τ m (D*(δ^3/τ)) (zbN U V + zaA V):=by
  classical
  choose E hE he using fun i:A.centers=>A.ziW (V:=Space) i (m+1)
  choose Q hQ hq using fun i:A.centers=>A.zAU i m
  obtain ⟨D,hD,hd⟩:=A.zk3 m
  let L:ℝ:=‖sC.toContinuousLinearMap‖
  let C:=fun i:A.centers=>L*E i
  let B:=fun i:A.centers=>4*2^m*(2*(C i*A₀)*(C i*B₀)+(C i*B₀)^2)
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
  intro τ δ hτ hτ1 hδ hδτ U V hU hV hbU hbV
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
  have hbT (i):WE.WB univ τ m (B i*(δ^3/τ)) (T i):=by
    exact RM.zB9 isOpen_univ hτ hδ hδτ
      (mul_nonneg (hC i) hA) (mul_nonneg (hC i) hB)
      (hreadU i).contDiffOn (hreadV i).contDiffOn (hbu i) (hbv i)
  have hprod (i):WE.WB univ τ m
      ((∑ j,K j)*(δ^3/τ)) (fun x=>(A.zaY i x)^2 • T i x):=by
    have hh:=(hq i τ hτ hτ1).smul_real uniqueDiffOn_univ hτ.le (hQ i)
      (mul_nonneg (hB' i) (by positivity))
      ((A.zjy i).pow 2).contDiffOn (hT i).contDiffOn (hbT i)
    apply hh.mono_const
    calc
      2^m*Q i*(B i*(δ^3/τ))=K i*(δ^3/τ):=by dsimp [K]; ring
      _≤ (∑ j,K j)*(δ^3/τ):=mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _=>hK j) (Finset.mem_univ i)) (by positivity)
  have hout:=hd (fun i x=>(A.zaY i x)^2 • T i x) τ
    ((∑ i,K i)*(δ^3/τ)) hτ hτ1 (by positivity)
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
  ring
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
include A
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
end SmoothingAtlas
end FS
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
open zbi
lemma ZCD {G H:Base→ Space}
    (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H) (w:List (Fin 2)) (a:Fin 4):
    ContDiff ℝ ∞ (fun z:Base × ℝ=>jet (fun p=>G p + z.2 • H p) w a z.1):=by
  have he:(fun z:Base × ℝ=>jet (fun p=>G p + z.2 • H p) w a z.1)=
      fun z=>jet G w a z.1 + z.2 * jet H w a z.1:=by
    funext z
    rw [jet_add hG (hH.const_smul z.2),zui hH]
  rw [he]
  exact ((zim hG w a).comp contDiff_fst).add
    (contDiff_snd.mul ((zim hH w a).comp contDiff_fst))
lemma ZEn {G H:Base→ Space}
    (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H):
    ContDiff ℝ ∞ (fun z:Base × ℝ=>lowJet (fun p=>G p + z.2 • H p) z.1):=by
  have he:(fun z:Base × ℝ=>lowJet (fun p=>G p + z.2 • H p) z.1)=
      fun z=>lowJet G z.1 + z.2 • zeE H z.1:=by
    funext z
    exact zwX hG hH z.2 z.1
  rw [he]
  exact ((zep hG).comp contDiff_fst).add
    (contDiff_snd.smul ((ztb hH).comp contDiff_fst))
namespace zbi
lemma ZCH {G:Fin 4→ Base→ Space} {H:Base→ Space}
    (hG: ∀ i,ContDiff ℝ ∞ (G i)) (hH:ContDiff ℝ ∞ H)
    (i:Fin 4) (w:List (Fin 2)) (a:Fin 4):
    ContDiff ℝ ∞ (fun z:Base × ℝ=>jet (zeS G H z.2 i) w a z.1):=by
  by_cases hi:i=0
  · subst i
    simpa only [ztd] using ZCD (hG 0) hH w a
  · simpa only [zyd G H _ hi,Function.comp_def] using (zim (hG i) w a).comp contDiff_fst
lemma zKN {G:Fin 4→ Base→ Space} {H:Base→ Space}
    (hG: ∀ i,ContDiff ℝ ∞ (G i)) (hH:ContDiff ℝ ∞ H)
    {e:zbi} (he:e.zam Set.univ) (θ:ℝ):
    ContDiff ℝ ∞ (fun z:Base × ℝ=>e.eval (zeS G H z.2) (z.1,θ)):=by
  induction e with
  | coeff c=>
    have hc:ContDiff ℝ ∞ c:=contDiffOn_univ.mp (by simpa only [zam,Set.univ_prod_univ] using he)
    have hh:=hc.comp ((ZEn (hG 0) hH).prodMk (contDiff_const (c:=θ)))
    simpa only [eval,ztd,Function.comp_def] using hh
  | atom i w a e ih=>
    exact (ZCH hG hH i w a).mul (ih he)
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
lemma ZiA {G:Fin 4→ Base→ Space} {H:Base→ Space}
    (hG: ∀ i,ContDiff ℝ ∞ (G i)) (hH:ContDiff ℝ ∞ H) (t:ℝ):
    ∀ i,ContDiff ℝ ∞ (zeS G H t i):=by
  intro i
  by_cases hi:i=0
  · subst i
    rw [ztd]
    exact (hG 0).add (hH.const_smul t)
  · rw [zyd G H t hi]
    exact hG i
lemma ZWV (G:Fin 4→ Base→ Space) (H:Base→ Space) (t s:ℝ):
    zeS (zeS G H t) H s=zeS G H (t + s):=by
  funext i p
  by_cases hi:i=0
  · simp only [zeS,hi,↓reduceIte,add_smul]
    abel
  · simp only [zeS,hi,↓reduceIte]
lemma Zux {O:Set LowJet} (hO:IsOpen O)
    {G:Fin 4→ Base→ Space} (hG: ∀ i,ContDiff ℝ ∞ (G i))
    {e:zbi} (he:e.zam O) (j:Fin 3) (t:ℝ) (z:Base × ℝ)
    (hQ:lowJet (zeS G (G j.succ) t 0) z.1∈ O):
    HasDerivAt (fun s:ℝ=>e.eval (zeS G (G j.succ) s) z)
      ((e.differentiate j).eval (zeS G (G j.succ) t) z) t:=by
  have hd:=zDS hO (ZiA hG (hG j.succ) t) he j z hQ
  rw [zyd G (G j.succ) t (Fin.succ_ne_zero j)] at hd
  have hd':HasDerivAt
      (fun s:ℝ=>e.eval (zeS (zeS G (G j.succ) t) (G j.succ) s) z)
      ((e.differentiate j).eval (zeS G (G j.succ) t) z) (t - t):=by
    simpa only [sub_self] using hd
  have hs:=hd'.comp_sub_const t t
  have heq:(fun s=>e.eval (zeS (zeS G (G j.succ) t) (G j.succ) (s - t)) z)=
      (fun s=>e.eval (zeS G (G j.succ) s) z):=by
    funext s
    rw [ZWV]
    congr 2
    ring
  rw [← heq]
  exact hs
end zbi
end JP
end SR
end
section
open Set MeasureTheory
open scoped ContDiff
namespace SR
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
omit [CompleteSpace E] in
lemma ZMP {f:ℝ→ E} (hf:ContDiff ℝ ∞ f):
    taylorWithinEval f 2 (uIcc (0:ℝ) 1) 0 1=
      f 0 + deriv f 0 + (1 / 2:ℝ) • iteratedDeriv 2 f 0:=by
  have hi (k:ℕ):iteratedDerivWithin k f (uIcc (0:ℝ) 1) 0=iteratedDeriv k f 0:=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (by norm_num))
      ((hf.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt) (by simp)
  rw [show 2=1 + 1 from rfl,taylorWithinEval_succ,taylorWithinEval_succ,
    taylor_within_zero_eval,hi 1,hi 2]
  norm_num
lemma zVc {f:ℝ→ E} (hf:ContDiff ℝ ∞ f):
    f 1 - f 0 - deriv f 0 - (1 / 2:ℝ) • iteratedDeriv 2 f 0=
      ∫ t in (0:ℝ)..1,((1 - t) ^ 2 / 2) • iteratedDeriv 3 f t:=by
  have ht:=taylor_integral_remainder (f:=f) (n:=2) (x₀:=0) (x:=1)
    (hf.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
  rw [ZMP hf] at ht
  have hi:(∫ t in (0:ℝ)..1,((1 - t) ^ 2 / (Nat.factorial 2:ℝ)) •
      iteratedDerivWithin 3 f (uIcc (0:ℝ) 1) t)=
      ∫ t in (0:ℝ)..1,((1 - t) ^ 2 / 2) • iteratedDeriv 3 f t:=by
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (by norm_num))
      ((hf.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt) ht]
    norm_num
  rw [hi] at ht
  convert ht using 1
  abel
end SR
end
section
open MeasureTheory
open scoped ContDiff
universe u
namespace SR
namespace zfg
variable {P E:Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
public def zj3 (n:ℕ) (F:P × ℝ→ E) (z:P × ℝ):P [×n]→L[ℝ] E:=
  iteratedFDeriv ℝ n (fun p=>F (p,z.2)) z.1
omit [FiniteDimensional ℝ P] [CompleteSpace E] in
lemma ZbD {F:P × ℝ→ E} (n:ℕ)
    (h:ContDiff ℝ ∞ (zj3 n F)):
    zj3 (n + 1) F=fun z=>
      (continuousMultilinearCurryLeftEquiv ℝ (fun _:Fin (n + 1)=>P) E).symm
        (zkO (zj3 n F) z):=by
  funext z
  change (continuousMultilinearCurryLeftEquiv ℝ (fun _:Fin (n + 1)=>P) E).symm
    (fderiv ℝ (fun p=>zj3 n F (p,z.2)) z.1)=_
  rw [(zM1 h z.1 z.2).fderiv]
omit [FiniteDimensional ℝ P] [CompleteSpace E] in
lemma Zq8 {F:P × ℝ→ E} (hF:ContDiff ℝ ∞ F) (n:ℕ):
    ContDiff ℝ ∞ (zj3 n F):=by
  induction n with
  | zero=>
    exact (continuousMultilinearCurryFin0 ℝ P E).symm.contDiff.comp hF
  | succ n ih=>
    rw [ZbD n ih]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _:Fin (n + 1)=>P) E).symm.contDiff.comp
      (zy6 ih)
lemma ZCh {F:P × ℝ→ E} (hF:ContDiff ℝ ∞ F)
    (a b:ℝ) (n:ℕ) (p:P):
    iteratedFDeriv ℝ n (fun q=> ∫ t in a..b,F (q,t)) p=
      ∫ t in a..b,zj3 n F (p,t):=by
  induction n generalizing p with
  | zero=>
    let L:E→L[ℝ] (P [×0]→L[ℝ] E):=
      (continuousMultilinearCurryFin0 ℝ P E).symm.toContinuousLinearEquiv.toContinuousLinearMap
    change L (∫ t in a..b,F (p,t))= ∫ t in a..b,L (F (p,t))
    exact (L.intervalIntegral_comp_comm
      ((hF.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b)).symm
  | succ n ih=>
    let L:(P→L[ℝ] P [×n]→L[ℝ] E)→L[ℝ] (P [×(n + 1)]→L[ℝ] E):=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _:Fin (n + 1)=>P) E).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hFn:=Zq8 hF n
    have he:iteratedFDeriv ℝ n (fun q=> ∫ t in a..b,F (q,t))=
        fun q=> ∫ t in a..b,zj3 n F (q,t):=funext ih
    change L (fderiv ℝ (iteratedFDeriv ℝ n (fun q=> ∫ t in a..b,F (q,t))) p)=_
    rw [he,(zzQ hFn a b p).fderiv]
    have hInt:IntervalIntegrable (fun t=>zkO (zj3 n F) (p,t))
        volume a b:=((zy6 hFn).continuous.comp
          (continuous_const.prodMk continuous_id)).intervalIntegrable a b
    rw [← L.intervalIntegral_comp_comm hInt]
    apply intervalIntegral.integral_congr
    intro t _
    exact (congrFun (ZbD n hFn) (p,t)).symm
end zfg
end SR
namespace SR
namespace WE
open zfg
variable {P E:Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
lemma ZXO {F:P × ℝ→ E} (hF:ContDiff ℝ ∞ F)
    {U:Set P} (hU:IsOpen U) {s C:ℝ} (hs:0 < s) (m:ℕ) (a b:ℝ)
    (hb: ∀ j≤ m,∀ p∈ U,∀ t∈ Set.uIcc a b,
      s ^ j * ‖zj3 j F (p,t)‖ ≤ C):
    WB U s m (C * |b - a|) (fun p=> ∫ t in a..b,F (p,t)):=by
  have hI:=zoL hF a b
  intro j hj p hp
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
    ((hI.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt) hp,
    ZCh hF]
  have hn:‖∫ t in a..b,zj3 j F (p,t)‖ ≤ C / s ^ j * |b - a| :=by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    exact (le_div_iff₀ (pow_pos hs j)).mpr (by
      simpa only [mul_comm] using hb j hj p hp t (Set.uIoc_subset_uIcc ht))
  calc
    s ^ j * ‖∫ t in a..b,zj3 j F (p,t)‖ ≤
        s ^ j * (C / s ^ j * |b - a|):=
      mul_le_mul_of_nonneg_left hn (pow_nonneg hs.le j)
    _=C * |b - a| :=by field_simp [hs.ne']
end WE
end SR
end
section
open Set MeasureTheory
open scoped ContDiff
universe u
namespace SR
namespace zyt
open zha zfg WE
variable {A E:Type u} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
public def zi7:ℕ→ (A × ℝ→ E)→ A × ℝ→ E
  | 0,F=>F
  | j + 1,F=>zhZ (zi7 j F)
lemma zFo {F:A × ℝ→ E} (hF:ContDiff ℝ ∞ F) (j:ℕ):
    ContDiff ℝ ∞ (zi7 j F):=by
  induction j with
  | zero=>exact hF
  | succ j ih=>exact zJD ih
lemma ZHQ {F:A × ℝ→ E} (hF:ContDiff ℝ ∞ F) (j:ℕ) (p:A) (t:ℝ):
    zi7 j F (p,t)=iteratedDeriv j (fun r=>F (p,r)) t:=by
  induction j generalizing t with
  | zero=>rfl
  | succ j ih=>
    change zhZ (zi7 j F) (p,t)=_
    rw [← (zji (zFo hF j) p t).deriv]
    have he:(fun r=>zi7 j F (p,r))=iteratedDeriv j (fun r=>F (p,r)):=funext ih
    rw [he,← iteratedDeriv_succ]
public def ztR (F:A × ℝ→ E) (p:A):E:=
  F (p,1) - F (p,0) - zi7 1 F (p,0) - (1 / 2:ℝ) • zi7 2 F (p,0)
lemma Zts {F:A × ℝ→ E} (hF:ContDiff ℝ ∞ F):
    ContDiff ℝ ∞ (ztR F):=
  (((hF.comp (contDiff_id.prodMk contDiff_const)).sub
    (hF.comp (contDiff_id.prodMk contDiff_const))).sub
    ((zFo hF 1).comp (contDiff_id.prodMk contDiff_const))).sub
    (((zFo hF 2).comp (contDiff_id.prodMk contDiff_const)).const_smul (1 / 2:ℝ))
variable [CompleteSpace E]
lemma zVb {F:A × ℝ→ E} (hF:ContDiff ℝ ∞ F) (p:A):
    ztR F p= ∫ t in (0:ℝ)..1,((1 - t) ^ 2 / 2) • zi7 3 F (p,t):=by
  have hslice:ContDiff ℝ ∞ (fun t=>F (p,t)):=hF.comp (contDiff_const.prodMk contDiff_id)
  simp only [ztR,ZHQ hF,iteratedDeriv_one]
  exact zVc hslice
variable [FiniteDimensional ℝ A]
lemma ZXu {F:A × ℝ→ E} (hF:ContDiff ℝ ∞ F)
    {U:Set A} (hU:IsOpen U) {s M:ℝ} (hs:0 < s) (hM:0≤ M) (m:ℕ)
    (hb: ∀ j≤ m,∀ p∈ U,∀ t∈ Icc (0:ℝ) 1,
      s ^ j * ‖zj3 j (zi7 3 F) (p,t)‖ ≤ M):
    WB U s m (M / 2) (ztR F):=by
  let R:A × ℝ→ E:=fun z=>((1 - z.2) ^ 2 / 2) • zi7 3 F z
  have hJ:=zFo hF 3
  have hR:ContDiff ℝ ∞ R:=
    (((contDiff_const.sub contDiff_snd).pow 2).div_const 2).smul hJ
  have hi:=ZXO (C:=M / 2) hR hU hs m 0 1
  have hbound:WB U s m ((M / 2) * |1 - 0|) (fun p=> ∫ t in (0:ℝ)..1,R (p,t)):=by
    apply hi
    intro j hj p hp t ht
    have htp:t∈ Icc (0:ℝ) 1:=by simpa using ht
    have hpart:zj3 j R (p,t)=
        ((1 - t) ^ 2 / 2) • zj3 j (zi7 3 F) (p,t):=by
      change iteratedFDeriv ℝ j (fun q=>((1 - t) ^ 2 / 2) • zi7 3 F (q,t)) p=_
      exact iteratedFDeriv_const_smul_apply'
        (((hJ.comp (contDiff_id.prodMk contDiff_const)).of_le
          (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
    rw [hpart,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤ (1 - t) ^ 2 / 2)]
    have hw:(1 - t) ^ 2 / 2≤ (1 / 2:ℝ):=by nlinarith [htp.1,htp.2]
    calc
      _=((1 - t) ^ 2 / 2) * (s ^ j * ‖zj3 j (zi7 3 F) (p,t)‖):=by ring
      _≤ ((1 - t) ^ 2 / 2) * M:=mul_le_mul_of_nonneg_left (hb j hj p hp t htp) (by positivity)
      _≤ (1 / 2:ℝ) * M:=mul_le_mul_of_nonneg_right hw hM
      _=M / 2:=by ring
  have he:(fun p=> ∫ t in (0:ℝ)..1,R (p,t))=ztR F:=by
    funext p
    exact (zVb hF p).symm
  simpa only [he,sub_zero,abs_one,mul_one] using hbound
end zyt
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
open zbi zyt zha
public def zkC (G H:Base→ Space):Fin 4→ Base→ Space:=
  Fin.cases G (fun _=>H)
lemma ztU {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H):
    ∀ i,ContDiff ℝ ∞ (zkC G H i):=by
  intro i
  refine Fin.cases hG (fun _=>hH) i
lemma zVH (G H:Base→ Space) (j:Fin 3):zkC G H j.succ=H:=rfl
lemma zKp {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    {e:zbi} (he:e.zam Set.univ) (j:Fin 3) (θ:ℝ) (z:Base × ℝ):
    zhZ (fun x:Base × ℝ=>e.eval (zeS (zkC G H) H x.2) (x.1,θ)) z=
      (e.differentiate j).eval (zeS (zkC G H) H z.2) (z.1,θ):=by
  have hs:=zKN (ztU hG hH) hH he θ
  have hd:=Zux isOpen_univ (ztU hG hH) he j z.2
    (z.1,θ) (Set.mem_univ _)
  simp only [zVH] at hd
  exact (zji hs z.1 z.2).unique hd
namespace Expression
public def zpD (e:Expression) (G H:Base→ Space) (θ:ℝ):Base × ℝ→ ℝ:=
  fun z=>(zdS e).eval (zeS (zkC G H) H z.2) (z.1,θ)
lemma zHY {e:Expression} (he:e.zam Set.univ)
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H) (θ:ℝ):
    ContDiff ℝ ∞ (e.zpD G H θ):=
  zKN (ztU hG hH) hH (zGI he) θ
lemma zQ8 {e:Expression} (he:e.zam Set.univ)
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H) (θ:ℝ):
    zi7 1 (e.zpD G H θ)=
      fun z=>(e.variations 0).eval (zeS (zkC G H) H z.2) (z.1,θ):=by
  funext z
  exact zKp hG hH (zGI he) 0 θ z
lemma zQ9 {e:Expression} (he:e.zam Set.univ)
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H) (θ:ℝ):
    zi7 2 (e.zpD G H θ)=
      fun z=>(e.variations 1).eval (zeS (zkC G H) H z.2) (z.1,θ):=by
  change zhZ (zi7 1 (e.zpD G H θ))=_
  rw [zQ8 he hG hH]
  funext z
  exact zKp hG hH (e.zmr isOpen_univ he 0) 1 θ z
lemma zRa {e:Expression} (he:e.zam Set.univ)
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H) (θ:ℝ):
    zi7 3 (e.zpD G H θ)=
      fun z=>(e.variations 2).eval (zeS (zkC G H) H z.2) (z.1,θ):=by
  change zhZ (zi7 2 (e.zpD G H θ))=_
  rw [zQ9 he hG hH]
  funext z
  exact zKp hG hH (e.zmr isOpen_univ he 1) 2 θ z
end Expression
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
namespace Expression
open zbi zyt zfg WE
lemma Zj4 (e:Expression) (G H:Base→ Space) (θ:ℝ) (z:Base × ℝ):
    e.zpD G H θ z=e.eval (fun p=>G p + z.2 • H p) (z.1,θ):=by
  rw [zpD,zMO,ztd]
  rfl
public def zh8 (e:Expression) (G H:Base→ Space) (θ:ℝ) (p:Base):ℝ:=
  e.eval (fun q=>G q + H q) (p,θ) - e.eval G (p,θ) - e.variation G H (p,θ) -
    (1 / 2:ℝ) * (e.variations 1).eval (zkC G H) (p,θ)
lemma zKf {e:Expression} (he:e.zam Set.univ)
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H) (θ:ℝ):
    ztR (e.zpD G H θ)=e.zh8 G H θ:=by
  funext p
  unfold ztR zh8
  rw [zQ8 he hG hH,zQ9 he hG hH]
  simp only [Zj4,one_smul,zero_smul,add_zero,zQn]
  rw [e.ZyZ isOpen_univ he (ztU hG hH) (p,θ) (Set.mem_univ _)]
  rfl
lemma ZX4 {e:Expression} (he:e.zam Set.univ)
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H) (θ:ℝ)
    {U:Set Base} (hU:IsOpen U) {s M:ℝ} (hs:0 < s) (hM:0≤ M) (m:ℕ)
    (hb: ∀ j≤ m,∀ p∈ U,∀ t∈ Set.Icc (0:ℝ) 1,
      s ^ j * ‖zj3 j
        (fun z:Base × ℝ=>(e.variations 2).eval (zeS (zkC G H) H z.2) (z.1,θ))
        (p,t)‖ ≤ M):
    WB U s m (M / 2) (e.zh8 G H θ):=by
  rw [← zKf he hG hH θ]
  apply ZXu (zHY he hG hH θ) hU hs hM m
  simpa only [zRa he hG hH] using hb
end Expression
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
open zbi
lemma Zfu (e:Expression) {G H:Base→ Space}
    (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H) (z:Base × ℝ):
    (e.variations 1).eval (zkC G H) z=
      (e.variations 1).eval ![G,H,H,0] z:=by
  have hd:zc9 2 (e.variations 1) 0:=by simpa using e.ztc 1 2
  have hh:=hd.zD6 (ztU hG hH) 0 z
  have hf:zj9 (zkC G H) 2 0= ![G,H,H,0]:=by
    funext i p
    fin_cases i
    · rfl
    · rfl
    · rfl
    · simp [zj9]
  rw [hf,pow_zero,one_mul] at hh
  exact hh.symm
lemma ZNV (e:Expression) (G:Base→ Space)
    {H K:Base→ Space} (hH:ContDiff ℝ ∞ H) (hK:ContDiff ℝ ∞ K)
    (J:Base→ Space) (z:Base × ℝ):
    (e.variations 1).eval ![G,(fun x=>H x + K x),J,0] z=
      (e.variations 1).eval ![G,H,J,0] z + (e.variations 1).eval ![G,K,J,0] z:=by
  have hj:(fun w a p=>(jet (fun x=>H x + K x) w a p:ℂ))=
      (fun w a p=>(jet H w a p:ℂ)) + (fun w a p=>(jet K w a p:ℂ)):=by
    funext w a p
    simp only [jet_add hH hK,Complex.ofReal_add,Pi.add_apply]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,← zsL,← zsL,
    ← zsL,hj,zF4]
lemma ZNW (e:Expression) (G:Base→ Space)
    (J:Base→ Space) {H K:Base→ Space} (hH:ContDiff ℝ ∞ H) (hK:ContDiff ℝ ∞ K)
    (z:Base × ℝ):
    (e.variations 1).eval ![G,J,(fun x=>H x + K x),0] z=
      (e.variations 1).eval ![G,J,H,0] z + (e.variations 1).eval ![G,J,K,0] z:=by
  have hj:(fun w a p=>(jet (fun x=>H x + K x) w a p:ℂ))=
      (fun w a p=>(jet H w a p:ℂ)) + (fun w a p=>(jet K w a p:ℂ)):=by
    funext w a p
    simp only [jet_add hH hK,Complex.ofReal_add,Pi.add_apply]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,← zsL,← zsL,
    ← zsL,hj,zA4]
end JP
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace Perturbation
public def zwd {n:ℕ} (P:Fin 3→ Fin n→ Expression) (ε:ℝ)
    (G:Base→ Space) (X:RM.RField 4):SM.Base→ zae.Tensor:=
  RM.za7 X + zc5 P ε G X 0
public def zmF {n:ℕ} (P:Fin 3→ Fin n→ Expression) (ε:ℝ)
    (G:Base→ Space) (X:RM.RField 4):SM.Base→ zae.Tensor:=
  fun p k=> ∑ l,ε ^ (l.val + 1) *
    (P k l).zh8 G (X ∘ pI) 0 (pI.symm p)
end Perturbation
end JP
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace Perturbation
public def zrL {n:ℕ} (P:Fin 3→ Fin n→ Expression) (ε:ℝ)
    (G:Base→ Space) (X Y:RM.RField 4):SM.Base→ zae.Tensor:=
  fun p k=>RM.zbA X Y p k + RM.za7 Y p k +
    (∑ l,ε ^ (l.val + 1) * (1 / 2:ℝ) *
      (((P k l).variations 1).eval ![G,X ∘ pI,Y ∘ pI,0]
        (pI.symm p,0) +
       ((P k l).variations 1).eval ![G,Y ∘ pI,X ∘ pI,0]
        (pI.symm p,0))) +
    zc5 P ε G Y 0 p k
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
lemma zUn {n:ℕ} (P:Fin 3→ Fin n→ Expression) (ε:ℝ)
    (G:Base→ Space) {X Y:RM.RField 4}
    (hX:ContDiff ℝ ∞ X) (hY:ContDiff ℝ ∞ Y):
    zwd P ε G (X + Y)=
      zwd P ε G X + zrL P ε G X Y:=by
  have hx:=hX.comp pI.contDiff
  have hy:=hY.comp pI.contDiff
  have ha:X + Y=(fun x=>X x + Y x):=rfl
  have hc:(X + Y) ∘ pI=
      (fun x=>(X ∘ pI) x + (Y ∘ pI) x):=rfl
  funext p k
  simp only [zwd,Pi.add_apply,zrL]
  rw [ha,RM.zqI (hX.differentiable (by simp) p) (hY.differentiable (by simp) p)]
  simp only [Pi.add_apply,zc5]
  rw [← ha,hc]
  simp_rw [ZNV _ G hx hy,
    ZNW _ G _ hx hy]
  simp only [mul_add,Finset.sum_add_distrib]
  ring_nf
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
lemma zQM (m:ℕ):0≤ c.κ m:=
  (SM.zhv m (c.nonnegC m)).trans (le_max_left _ _)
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
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace zai
open SM RM
lemma zv7 {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ):
    Continuous (zaz φ):=by
  exact ((hφ.fderiv_right (m:= ∞) (by simp)).clm_apply contDiff_const).continuous.prodMk
    ((hφ.fderiv_right (m:= ∞) (by simp)).clm_apply contDiff_const).continuous
lemma Zws {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) {p:Base}
    (hImm:Function.Injective (fderiv ℝ F p))
    (hgood:Good (zak F p) (zaz φ p)):
    ∃ (d:OpenPartialHomeomorph Base Base) (KE KV Ω:Set Base),
      p∈ d.source∧(∀ x,(d x).1=φ x)∧
      ContDiff ℝ ∞ d∧ContDiff ℝ ∞ d.symm∧
      IsCompact KE∧IsCompact KV∧d.source ⊆ KE∧d.target ⊆ KV∧KV ⊆ Ω∧
      zb6 (F ∘ d.symm) Ω:=by
  have hD:=zfX (fderiv ℝ F p) hImm
  have hde: ∀ᶠ x in 𝓝 p,
      NF.gramDet (zaa dx F x) (zaa dy F x)≠ 0:=
    (zy7 hF).continuousAt.eventually_ne hD
  have hge:=zua (zv4 hF p hD).continuousAt
    (zv7 hφ).continuousAt hgood
  obtain ⟨U,hUs,hU,hpU⟩:=mem_nhds_iff.mp (hde.and hge)
  obtain ⟨e₀,hep,hphase,he₀,hi₀⟩:=zWt hφ hgood.1
  let e:=e₀.restrOpen U hU
  have hep':p∈ e.source:=⟨hep,hpU⟩
  have he:ContDiff ℝ ∞ e:=he₀
  have hi:ContDiff ℝ ∞ e.symm:=hi₀
  have hdom:zb6 (F ∘ e.symm) e.target:=
    zN7 hF hφ e he hi hphase
      (fun x hx=>zmP _ (hUs hx.2).1)
      (fun x hx=>(hUs hx.2).2)
  obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.mp e.open_source p hep'
  let V:=Metric.ball p (r/2)
  let KE:=Metric.closedBall p (r/2)
  have hKE:IsCompact KE:=isCompact_closedBall p (r/2)
  have hKEe:KE ⊆ e.source:=
    (Metric.closedBall_subset_ball (by linarith:r/2 < r)).trans hball
  let d:=e.restrOpen V Metric.isOpen_ball
  let KV:=e '' KE
  have hKV:IsCompact KV:=hKE.image he.continuous
  refine ⟨d,KE,KV,e.target,?_,hphase,he,hi,hKE,hKV,?_,?_,?_,hdom⟩
  · exact ⟨hep',Metric.mem_ball_self (by linarith)⟩
  · intro x hx
    exact Metric.ball_subset_closedBall hx.2
  · intro y hy
    refine ⟨d.symm y,?_,?_⟩
    · exact Metric.ball_subset_closedBall (d.map_target hy).2
    · exact d.right_inv hy
  · rintro y ⟨x,hx,rfl⟩
    exact e.map_source (hKEe hx)
end zai
end SR
end
section
open Set Filter TopologicalSpace
open scoped ContDiff Topology
namespace SR
namespace zai
open SM RM
lemma Zwr {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) {p:Base}
    (hImm:Function.Injective (fderiv ℝ F p))
    (hgood:Good (zak F p) (zaz φ p)):
    ∃ c:zhX F φ,p∈ c.chart.source:=by
  obtain ⟨d,KE,KV,Ω,hp,hphase,he,hi,hKE,hKV,hsource,htarget,hinside,hdom⟩:=
    Zws hF hφ hImm hgood
  exact ⟨⟨d,hphase,he,hi,⟨KE,hKE⟩,⟨KV,hKV⟩,Ω,hsource,htarget,hinside,hdom⟩,hp⟩
lemma Zyo {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (K:Compacts Base)
    (hImm: ∀ p∈ (K:Set Base),Function.Injective (fderiv ℝ F p))
    (hgood: ∀ p∈ (K:Set Base),Good (zak F p) (zaz φ p)):
    ∃ (t:Finset K) (c:t→ zhX F φ),
      (K:Set Base) ⊆ ⋃ i:t,(c i).chart.source:=by
  classical
  choose c hc using fun p:K=>Zwr hF hφ (hImm p p.property) (hgood p p.property)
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
open Set
open scoped ContDiff
namespace SR
namespace zae
open SM RM WE
lemma zOf {G:Field 4} {U:Set SM.Base}
    {s t C:ℝ} {m:ℕ} (h:zbX G U s m C)
    (ht:0≤ t) (hts:t≤ s):zbX G U t m C:=
  ⟨⟨⟨h.xxX.zdg ht hts,h.xxY.zdg ht hts,
    h.xyX.zdg ht hts,h.xyY.zdg ht hts,
    h.yyX.zdg ht hts,h.yyY.zdg ht hts,
    h.ratioxx.zdg ht hts,h.ratioxy.zdg ht hts⟩,
    h.secondxx.zdg ht hts,h.secondxy.zdg ht hts⟩,
    h.dualx.zdg ht hts,h.dualy.zdg ht hts,h.dualn.zdg ht hts⟩
end zae
end SR
end
section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR
namespace JP
namespace Perturbation
open WE zae SM
namespace zau
variable {n:ℕ} {P:Fin 3→ Fin n→ Expression}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ} {K:Compacts Base}
public def zyz (c:zau P 0 G hG φ K 1 1)
    (τ:ℝ) (s:ℝ≥0) (hs:s≤ 1):zau P 0 G hG φ K τ s where
  U:=c.U
  O:=c.O
  openU:=c.openU
  openO:=c.openO
  smoothP:=c.smoothP
  mapsG:=c.mapsG
  supportU:=c.supportU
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
  coefficients:=fun m=>zOf (c.coefficients m) s.coe_nonneg hs
  polynomial:=by
    intro m Z
    rw [zuH]
    simp only [LinearMap.zero_apply,map_zero,zero_div,zero_mul,le_refl]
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
lemma Zh3 {n:ℕ} {P:Fin 3→ Fin n→ Expression}
    (p:zc7 P) {ρ R:ℝ} (hρ:0 < ρ) (q m:ℕ) (C:ℝ):
    ∃ B E:ℝ,1≤ B∧1≤ E∧ ∀ {G:Base→ Space} {hG:ContDiff ℝ ∞ G}
      {φ:Base→ ℝ} {K:Compacts Base} {ε τ:ℝ} {s:ℝ≥0}
      {c:zau P ε G hG φ K τ s}
      {r:ℝ} {reference:SM.Base→ Tensor}
      (d:zbM c r ρ R reference),p.Fits d→
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ 0≤ ε→
      τ / s + ε / τ ^ zaK P≤ 1→ ∀ δ:ℝ,0≤ δ→
      ∀ A:SM.Base→ Tensor,0≤ C→ ContDiff ℝ ∞ A→ zaW Set.univ reference r A→
      SR.WE.WB Set.univ s (zau.za0 (P:=P) q m) C A→
      SR.WE.WB Set.univ τ m (B * (δ * τ)) (d.displacement hρ δ q A)∧
      SR.WE.WB Set.univ τ m (E * (δ * τ) * (τ / s + ε / τ ^ zaK P) ^ (q + 1))
        (zcU P ε G (d.displacement hρ δ q A)):=by
  let j:=zau.za0 (P:=P) q m
  obtain ⟨A₀,hA₀,ha⟩:=zP8 (R:=R) p.openV hρ j C
    (p.inv j) (p.forms j) (p.psi j) (p.oneLEInv j) (p.oneLEForms j) (p.oneLEPsi j)
  let B₀:=(m.factorial:ℝ) * 2 ^ m * zi1 (zat P) p.C p.D q m (p.normal j) *
    p.J m ^ m
  let κ:=fun k=>max (SM.zcO k (p.C k))
    (p.D k * SM.zb7 4 (k + zat P) (p.C (k + zat P)))
  let γ:=fun k=>max (SM.zck 4 k (p.C k))
    (p.D k * SM.zb7 4 (k + zat P) (p.C (k + zat P)))
  let E₀:=zd6 m (p.J m) (p.J (m + 1)) * 2 ^ m *
    (zch.zdi (zat P + 1) κ γ q m * (Real.sqrt 2 * 2 ^ j * p.normal j))
  refine ⟨max 1 (B₀ * A₀),max 1 (E₀ * A₀),le_max_left _ _,le_max_left _ _,?_⟩
  intro G hG φ K ε τ s c r reference d hd hτ hs hτs hs1 hε hsmall δ hδ A hC hA hball hbA
  have hi:d.budgets.inv j=p.inv j:=congrFun hd.inverse j
  have hq:d.budgets.forms j=p.forms j:=congrFun hd.forms j
  have hp:d.budgets.psi j=p.psi j:=congrFun hd.cutoff j
  have hz:WB c.e.source s j 0 (A - A):=by
    apply (zdF c.e.source s j (F:=Tensor)).congr
    intro x _
    exact sub_self (A x)
  obtain ⟨hu,_,_⟩:=ha c d.cutoff d.form d.localBounds d.budgets hd.target hi hq hp hs hs1
    A A 0 hC le_rfl hA.contDiffOn hA.contDiffOn
    (fun x _=>hball x (Set.mem_univ x)) (fun x _=>hball x (Set.mem_univ x))
    (hbA.zcr c.e.open_source) (hbA.zcr c.e.open_source) hz
  have hn:WB c.e.target s j (p.normal j) (zdb c.realMap):=by
    simpa only [hd.normal] using d.budgets.normal_bound j
  have hsize:=c.zXy hδ hτ hs hτs hs1 hε hsmall q m
    (zero_le_one.trans hA₀) (zero_le_one.trans (p.oneLENormal j)) hn (d.amplitude hρ A) hu
  have hres:=c.zXz hδ hτ hs hτs hs1 hε q m
    (zero_le_one.trans hA₀) (zero_le_one.trans (p.oneLENormal j)) hn (d.amplitude hρ A) hu
  have heqB:c.zt7 q m (p.normal j)=B₀:=by
    simp only [zau.zt7,hd.coefficients,hd.perturbation,hd.coordinates,B₀]
  have heqE:c.zwC q m (p.normal j)=E₀:=by
    have hk:c.κ=κ:=by
      funext k
      simp only [zau.κ,hd.coefficients,hd.perturbation,κ]
    have hg:c.zqd=γ:=by
      funext k
      simp only [zau.zqd,hd.coefficients,hd.perturbation,γ]
    simp only [zau.zwC,zau.zwA,
      hk,hg,hd.coordinates,E₀,j]
  rw [heqB] at hsize
  rw [heqE] at hres
  constructor
  · apply hsize.mono_const
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (le_max_right 1 (B₀ * A₀))
      (mul_nonneg hδ hτ.le)
  · apply hres.mono_const
    have hη:0≤ (τ / s + ε / τ ^ zaK P) ^ (q + 1):=
      pow_nonneg (add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))) _
    calc
      _=(E₀ * A₀) * (δ * τ) * (τ / s + ε / τ ^ zaK P) ^ (q + 1):=by ring
      _≤ _:=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hδ hτ.le)) hη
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
lemma zP7 (p:ι→ zc7 P)
    (hρ:0 < ρ) (q m:ℕ) (C:ℝ):
    ∃ B E:ℝ,1≤ B∧1≤ E∧ ∀ {G:Base→ Space} {hG:ContDiff ℝ ∞ G}
      {φ:ι→ Base→ ℝ} {K:ι→ Compacts Base} {ε τ:ℝ} {s:ℝ≥0}
      {c: ∀ i,zau P ε G hG (φ i) (K i) τ s}
      (d: ∀ i,zbM (c i) r ρ R reference),(∀ i,(p i).Fits (d i))→
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ 0≤ ε→
      τ / s + ε / τ ^ zaK P≤ 1→ ∀ δ:ℝ,0≤ δ→
      ∀ A:SM.Base→ Tensor,0≤ C→ ContDiff ℝ ∞ A→ zaW Set.univ reference r A→
      SR.WE.WB Set.univ s (zau.za0 (P:=P) q m) C A→
      SR.WE.WB Set.univ τ m (B * (δ * τ)) (zgX d hρ δ q A)∧
      SR.WE.WB Set.univ τ m (E * (δ * τ) * (τ / s + ε / τ ^ zaK P) ^ (q + 1))
        (zcU P ε G (zgX d hρ δ q A)):=by
  classical
  choose B E hB hE he using fun i=>Zh3 (R:=R) (p i) hρ q m C
  refine ⟨1 + ∑ i,B i,1 + ∑ i,E i,?_,?_,?_⟩
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _=>zero_le_one.trans (hB i))
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _=>zero_le_one.trans (hE i))
  intro G hG φ K ε τ s c d hd hτ hs hτs hs1 hε hsmall δ hδ A hC hA hball hbA
  have hm (i:ι):=he i (d i) (hd i) hτ hs hτs hs1 hε hsmall δ hδ A hC hA hball hbA
  rw [zyL]
  constructor
  · have hh:=WB.finset_sum isOpen_univ.uniqueDiffOn hτ.le Finset.univ
      (fun i=>B i * (δ * τ)) (fun i=>(d i).displacement hρ δ q A)
      (fun i _=>((d i).zlk hρ δ q A).1.contDiffOn)
      (fun i _=>(hm i).1)
    apply hh.mono_const
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (mul_nonneg hδ hτ.le)
  · rw [ztK P ε G Finset.univ _
      (fun i=>((d i).zlk hρ δ q A).1)]
    have hh:=WB.finset_sum isOpen_univ.uniqueDiffOn hτ.le Finset.univ
      (fun i=>E i * (δ * τ) * (τ / s + ε / τ ^ zaK P) ^ (q + 1))
      (fun i=>zcU P ε G ((d i).displacement hρ δ q A))
      (fun i _=>(ztJ (c i).openO (c i).openU P (c i).smoothP hG
        (c i).mapsG (K i) (c i).supportU ((d i).zlk hρ δ q A).1
        ((d i).zlk hρ δ q A).2 ε).contDiffOn)
      (fun i _=>(hm i).2)
    apply hh.mono_const
    rw [← Finset.sum_mul,← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (mul_nonneg hδ hτ.le))
      (pow_nonneg (add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))) _)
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
local instance XaI:NormedAddCommGroup TF:=inferInstance
local instance XaJ:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XaH: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma zCy
    {n:A.centers→ ℕ} {P:(i:A.centers)→ Fin 3→ Fin (n i)→ JP.Expression}
    {ε τ:ℝ} {s:ℝ≥0} {r:A.centers→ ℝ} {ρ R:ℝ}
    {reference:A.centers→ SM.Base→ Tensor}
    (d: ∀ i,zcs (P i) ε τ s (r i) ρ R (reference i))
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (u: ∀ x:M,CT x):
    ContMDiff pM 𝓘(ℝ,RM.RVec 4) ∞ (A.zid d hρ δ q u):=
  A.ztg _ (fun i=>(zoA
    (d i).data hρ δ q (A.zaw i u)).1)
lemma ZhY
    {n:A.centers→ ℕ} {P:(i:A.centers)→ Fin 3→ Fin (n i)→ JP.Expression}
    (p: ∀ i,Fin 3→ zc7 (P i)) {ρ R:ℝ} (hρ:0 < ρ)
    (r:A.centers→ ℝ) (reference:A.centers→ SM.Base→ Tensor)
    (q m:ℕ) (C:ℝ) (hC:0≤ C):
    let N:=Finset.univ.sup (fun i:A.centers=>zau.za0 (P:=P i) q m)
    let loss:=Finset.univ.sup (fun i:A.centers=>zaK (P i))
    ∃ B:ℝ,1≤ B∧ ∀ {ε τ:ℝ} {s:ℝ≥0}
      (d: ∀ i,zcs (P i) ε τ s (r i) ρ R (reference i)),
      (∀ i,(d i).Fits (p i))→ 0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      0≤ ε→ τ/s + ε/τ^loss≤ 1→ ∀ δ:ℝ,0≤ δ→
      ∀ u: ∀ x:M,CT x,
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (u x))→
      (∀ i,zaW univ (reference i) (r i) (A.zaw i u))→
      A.TW s N C u→
      A.WB τ m (B*(δ*τ)) (A.zid d hρ δ q u):=by
  classical
  dsimp only
  let N:=Finset.univ.sup (fun i:A.centers=>zau.za0 (P:=P i) q m)
  choose D hD hread using fun i:A.centers=>A.zq6 i
    (zau.za0 (P:=P i) q m)
  let C':=fun i=>max 1 (D i*C)
  choose B E hB hE hfree using fun i:A.centers=>
    zP7 (R:=R) (r:=r i) (reference:=reference i) (p i) hρ q m (C' i)
  let S:=1 + ∑ i:A.centers,B i
  have hS (i:A.centers):B i≤ S:=by
    have hh:=Finset.single_le_sum (s:=(Finset.univ:Finset A.centers))
      (f:=B) (fun i _=>zero_le_one.trans (hB i)) (Finset.mem_univ i)
    change B i≤ 1 + ∑ i:A.centers,B i
    linarith
  have hS0:0≤ S:=by
    have hh:0≤ ∑ i:A.centers,B i:=Finset.sum_nonneg (fun i _=>zero_le_one.trans (hB i))
    change 0≤ 1 + ∑ i:A.centers,B i
    linarith
  obtain ⟨D₀,hD₀,hrestore⟩:=A.ztf (V:=RM.RVec 4) m
  refine ⟨max 1 (D₀*S),le_max_left _ _,?_⟩
  intro ε τ s d hd hτ hs hτs hs1 hε hsmall δ hδ u hu hball hbu
  have hη (i:A.centers):τ/s + ε/τ^zaK (P i)≤ 1:=by
    apply le_trans _ hsmall
    apply add_le_add le_rfl
    apply div_le_div_of_nonneg_left hε (pow_pos hτ _)
    apply pow_le_pow_of_le_one hτ.le (hτs.trans hs1)
    exact Finset.le_sup (f:=fun i:A.centers=>zaK (P i)) (Finset.mem_univ i)
  have hlocal (i:A.centers):WE.WB univ s
      (zau.za0 (P:=P i) q m) (C' i) (A.zaw i u):=by
    have horder:zau.za0 (P:=P i) q m≤ N:=Finset.le_sup
      (f:=fun i:A.centers=>zau.za0 (P:=P i) q m)
      (Finset.mem_univ i)
    have hbu':A.TW s (zau.za0 (P:=P i) q m) C u:=
      fun k=>(hbu k).zaH horder
    exact (hread i u s C hs hs1 hC hu hbu').mono_const (le_max_right _ _)
  have hsize (i:A.centers):WE.WB univ τ m (S*(δ*τ))
      (zgX (d i).data hρ δ q (A.zaw i u)):=by
    have hh:=(hfree i (d i).data (hd i) hτ hs hτs hs1 hε (hη i) δ hδ
      (A.zaw i u) (zero_le_one.trans (le_max_left _ _))
      (A.zkg i hu) (hball i) (hlocal i)).1
    exact hh.mono_const (mul_le_mul_of_nonneg_right (hS i) (mul_nonneg hδ hτ.le))
  have hh:=hrestore _ τ (S*(δ*τ)) hτ (hτs.trans hs1)
    (mul_nonneg hS0 (mul_nonneg hδ hτ.le))
    (fun i=>(zoA (d i).data hρ δ q (A.zaw i u)).1) hsize
  intro i
  apply (hh i).mono_const
  calc
    D₀*(S*(δ*τ))=(D₀*S)*(δ*τ):=by ring
    _≤ _:=mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hδ hτ.le)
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
open TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace JP
namespace Perturbation
open zae RM WE zbx
lemma Zh4 {n:ℕ} {P:Fin 3→ Fin n→ Expression}
    (p:zc7 P) {ρ R:ℝ} (hρ:0 < ρ) (q m:ℕ) (C:ℝ):
    ∃ B:ℝ,1≤ B∧ ∀ {G:Base→ Space} {hG:ContDiff ℝ ∞ G}
      {φ:Base→ ℝ} {K:Compacts Base} {ε τ:ℝ} {s:ℝ≥0}
      {c:zau P ε G hG φ K τ s}
      {r:ℝ} {reference:SM.Base→ Tensor}
      (d:zbM c r ρ R reference),p.Fits d→
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ 0≤ ε→
      τ / s + ε / τ ^ zaK P≤ 1→ ∀ δ:ℝ,0≤ δ→
      ∀ A:SM.Base→ Tensor,0≤ C→ ContDiff ℝ ∞ A→ zaW Set.univ reference r A→
      SR.WE.WB Set.univ s (zau.za0 (P:=P) q m) C A→
      SR.WE.WB Set.univ s m (B * (δ * τ)) (d.zcj hρ δ q A):=by
  let j:=zau.za0 (P:=P) q m
  obtain ⟨A₀,hA₀,ha⟩:=zP8 (R:=R) p.openV hρ j C
    (p.inv j) (p.forms j) (p.psi j) (p.oneLEInv j) (p.oneLEForms j) (p.oneLEPsi j)
  let B₀:=(m.factorial:ℝ) * p.J m ^ m *
    zi1 (zat P) p.C p.D q m (p.normal j)
  refine ⟨max 1 (B₀ * A₀),le_max_left _ _,?_⟩
  intro G hG φ K ε τ s c r reference d hd hτ hs hτs hs1 hε hsmall δ hδ A hC hA hball hbA
  have hz:WB c.e.source s j 0 (A - A):=by
    apply (zdF c.e.source s j (F:=Tensor)).congr
    intro x _
    exact sub_self (A x)
  obtain ⟨hu,_,_⟩:=ha c d.cutoff d.form d.localBounds d.budgets hd.target
    (congrFun hd.inverse j) (congrFun hd.forms j) (congrFun hd.cutoff j) hs hs1
    A A 0 hC le_rfl hA.contDiffOn hA.contDiffOn
    (fun x _=>hball x (Set.mem_univ x)) (fun x _=>hball x (Set.mem_univ x))
    (hbA.zcr c.e.open_source) (hbA.zcr c.e.open_source) hz
  have hn:WB c.e.target s j (p.normal j) (zdb c.realMap):=by
    simpa only [hd.normal] using d.budgets.normal_bound j
  have hb:=c.zsz hδ hτ hs hτs hs1 hε hsmall q m
    (zero_le_one.trans hA₀) (zero_le_one.trans (p.oneLENormal j)) hn (d.amplitude hρ A) hu
  have hb':zal K s m (d.zcj hρ δ q A)≤
      B₀ * A₀ * (δ * τ):=by
    simpa only [zbM.zcj,hd.coefficients,hd.perturbation,hd.coordinates,B₀] using hb
  exact ((zdl s m (d.zcj hρ δ q A)).mono_const hb').mono_const
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hδ hτ.le))
end Perturbation
end JP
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
variable {n:A.centers→ ℕ}
  {P:(i:A.centers)→ Fin 3→ Fin (n i)→ JP.Expression}
  {ε τ:ℝ} {s:ℝ≥0} {r:A.centers→ ℝ} {ρ R:ℝ}
  {reference:A.centers→ SM.Base→ Tensor}
public def zf6
    (d: ∀ i,zcs (P i) ε τ s (r i) ρ R (reference i))
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (u: ∀ x:M,CT x)
    (i:A.centers) (j:Fin 3):M→ Fin 4→ ℂ:=
  restore (i:M) (A.outer i) ((d i).data j |>.zcj hρ δ q (A.zaw i u))
omit [CompactSpace M] in
lemma zzJ
    (d: ∀ i,zcs (P i) ε τ s (r i) ρ R (reference i))
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (u: ∀ x:M,CT x)
    (i:A.centers) (j:Fin 3):
    ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (A.zf6 d hρ δ q u i j):=
  ze2 (i:M) (A.outer_smooth i) (A.outer_support i)
    ((d i).data j |>.zcj hρ δ q (A.zaw i u)).contDiff
lemma zRt
    (d: ∀ i,zcs (P i) ε τ s (r i) ρ R (reference i))
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (u: ∀ x:M,CT x)
    (hK: ∀ i j,(zad ((d i).support j):Set SM.Base) ⊆
      (zad (A.zan i):Set SM.Base)):
    A.zid d hρ δ q u= ∑ i:A.centers,∑ j:Fin 3,
      zdh τ (A.zdX d i j) (A.zf6 d hρ δ q u i j):=by
  classical
  unfold zid zff
  apply Finset.sum_congr rfl
  intro i _
  have he:(zgX (d i).data hρ δ q (A.zaw i u)) ∘ pI=
      ∑ j:Fin 3,(zav.displacement τ (zaB ((d i).phase j))
        (zcM ((d i).data j |>.zcj hρ δ q (A.zaw i u)))) ∘
          pI:=by
    funext x
    simp only [zgX,zav.zew,Function.comp_apply,Finset.sum_apply]
  rw [he]
  have hsum (f:Fin 3→ JP.Base→ RM.RVec 4):
      restore (i:M) (A.outer i) (∑ j,f j)= ∑ j,restore (i:M) (A.outer i) (f j):=by
    funext p
    by_cases hp:p∈ (chart (i:M)).source <;>
      simp [restore,hp,Finset.smul_sum]
  rw [hsum]
  apply Finset.sum_congr rfl
  intro j _
  have hs:=(zwb
    ((d i).data j |>.zcj hρ δ q (A.zaw i u))).trans (hK i j)
  simpa only [zdX,zf6,zaB,zcM,
    Function.comp_def,LinearIsometryEquiv.symm_apply_apply] using A.zxC i τ (zaB ((d i).phase j))
      (zcM ((d i).data j |>.zcj hρ δ q (A.zaw i u))) hs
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
lemma zXB
    {n:A.centers→ ℕ} {P:(i:A.centers)→ Fin 3→ Fin (n i)→ JP.Expression}
    {ε τ:ℝ} {s:ℝ≥0} {r:A.centers→ ℝ} {ρ R:ℝ}
    {reference:A.centers→ SM.Base→ Tensor}
    (d: ∀ i,zcs (P i) ε τ s (r i) ρ R (reference i))
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (u: ∀ x:M,CT x)
    (hK: ∀ i j,(zad ((d i).support j):Set SM.Base) ⊆
      (zad (A.zan i):Set SM.Base))
    (i:A.centers) (j:Fin 3):
    tsupport (A.zf6 d hρ δ q u i j) ⊆ tsupport (A.weight i):=by
  have hs:=(zwb
    ((d i).data j |>.zcj hρ δ q (A.zaw i u))).trans (hK i j)
  have hh:=A.zqN i
    (zcM ((d i).data j |>.zcj hρ δ q (A.zaw i u))) hs
  simpa only [zf6,zcM,Function.comp_def,
    LinearIsometryEquiv.symm_apply_apply] using hh
end SmoothingAtlas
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
open Set TopologicalSpace
open scoped ContDiff BigOperators NNReal
namespace SR
namespace zai
open JP JP.Perturbation zae WE
public structure zov (F:JP.Base→ JP.Space)
    (φ:JP.Base→ ℝ) (K:Compacts SM.Base) where
  centers:Finset K
  charts:centers→ zhX (F ∘ pI.symm) (zaB φ)
  partition:zlK.zes centers K (fun i=>(charts i).chart.source)
lemma zWr
    {F:JP.Base→ JP.Space} (hF:ContDiff ℝ ∞ F)
    {φ:JP.Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (K:Compacts SM.Base)
    (hImm: ∀ p∈ (K:Set SM.Base),
      Function.Injective (fderiv ℝ (F ∘ pI.symm) p))
    (hgood: ∀ p∈ (K:Set SM.Base),
      Good (RM.zak (F ∘ pI.symm) p)
        (zaz (zaB φ) p)):Nonempty (zov F φ K):=by
  obtain ⟨t,e,hcover⟩:=Zyo
    (hF.comp pI.symm.contDiff)
    (hφ.comp pI.symm.contDiff) K hImm hgood
  obtain ⟨P⟩:=zlK.zzz K.isCompact
    (fun i:t=>(e i).chart.source) (fun i=>(e i).chart.open_source) hcover
  exact ⟨⟨t,e,P⟩⟩
namespace zov
variable {F:JP.Base→ JP.Space} {φ:JP.Base→ ℝ}
  {K:Compacts SM.Base} (a:zov F φ K)
public def support (i:a.centers):Compacts JP.Base:=
  zmS (a.partition.zj7 i)
public def split (i:a.centers):zah (F:=zbg) K→ₗ[ℝ]
    zah (F:=zbg) (zad (a.support i)):=
  (Zbe (a.partition.zj7 i)).comp (a.partition.Zgy i)
lemma support_subset (i:a.centers):(zad (a.support i):Set SM.Base) ⊆ K:=by
  simpa only [support,zAn] using a.partition.zNq i
lemma ZgJ (i:a.centers):
    (zad (a.support i):Set SM.Base) ⊆ (a.charts i).chart.source:=by
  simpa only [support,zAn] using a.partition.zFC i
lemma ZgB (f:zah (F:=zbg) K) (x:SM.Base):
    ∑ i,a.split i f x=f x:=a.partition.zGU f x
lemma ZgA (s:ℝ≥0) (hs:0 < (s:ℝ)) (hs1:s≤ 1)
    (m:ℕ) (i:a.centers) (f:zah (F:=zbg) K):
    zal (zad (a.support i)) s m (a.split i f)≤
      a.partition.zqV m * zal K s m f:=by
  change zal (zad (zmS (a.partition.zj7 i))) s m
    (zuC (a.partition.zj7 i) (a.partition.znm f i))≤ _
  rw [Zbf _ s hs]
  exact a.partition.Zgz m i s hs hs1 f
end zov
end zai
end SR
end
section
open scoped ContDiff NNReal
namespace SR
namespace JP
namespace Perturbation
namespace zau
variable {n:ℕ}
public def zCh (P:Fin 3→ Fin n→ Expression) (C D:ℕ→ ℝ) (m:ℕ):ℝ:=
  max (SM.zcO m (C m))
    (D m * SM.zb7 4 (m + zat P) (C (m + zat P)))
public def zBA (P:Fin 3→ Fin n→ Expression) (C D J:ℕ→ ℝ) (q m:ℕ):ℝ:=
  (m.factorial:ℝ) * 2 ^ m *
    SM.zoW 4 (zat P) C D q m * J m ^ m
public def zBs (P:Fin 3→ Fin n→ Expression) (C D J:ℕ→ ℝ) (q m:ℕ):ℝ:=
  zd6 m (J m) (J (m + 1)) * 2 ^ m *
    zch.zdi (zat P + 1)
      (zCh P C D) (zCh P C D) q m
lemma Zjv (P:Fin 3→ Fin n→ Expression) (C D:ℕ→ ℝ)
    (hC: ∀ m,0≤ C m) (m:ℕ):0≤ zCh P C D m:=
  (SM.zhv m (hC m)).trans (le_max_left _ _)
lemma ZfQ (P:Fin 3→ Fin n→ Expression) (C D J:ℕ→ ℝ)
    (hC: ∀ m,0≤ C m) (hJ: ∀ m,0≤ J m) (q m:ℕ):
    0≤ zBA P C D J q m:=
  mul_nonneg (mul_nonneg (by positivity)
    (SM.zLe 4 (zat P) C D hC q m))
    (pow_nonneg (hJ m) _)
lemma ZeB (P:Fin 3→ Fin n→ Expression) (C D J:ℕ→ ℝ)
    (hC: ∀ m,0≤ C m) (hJ: ∀ m,0≤ J m) (q m:ℕ):
    0≤ zBs P C D J q m:=
  mul_nonneg (mul_nonneg (zjc m (hJ m) (hJ (m + 1))) (by positivity))
    (zch.zoy (Zjv P C D hC)
      (Zjv P C D hC) q m)
variable {P:Fin 3→ Fin n→ Expression} {ε τ:ℝ}
    {G:Base→ Space} {hG:ContDiff ℝ ∞ G} {φ:Base→ ℝ}
    {K:TopologicalSpace.Compacts Base} {s:ℝ≥0}
    (c:zau P ε G hG φ K τ s)
lemma ZYl {C D:ℕ→ ℝ} (hC:c.C=C) (hD:c.D=D):
    c.κ=zCh P C D:=by
  funext m
  simp only [κ,zCh,hC,hD]
lemma zGF {C D J:ℕ→ ℝ}
    (hC:c.C=C) (hD:c.D=D) (hJ:c.J=J) (q m:ℕ):
    c.zfO q m=zBA P C D J q m:=by
  simp only [zfO,zBA,hC,hD,hJ]
lemma zGt {C D J:ℕ→ ℝ}
    (hC:c.C=C) (hD:c.D=D) (hJ:c.J=J) (q m:ℕ):
    c.zjE q m=zBs P C D J q m:=by
  simp only [zjE,zBs,hJ,c.ZYl hC hD]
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
lemma Zcz {ι:Type*} [Fintype ι]
    (φ:ι→ M→ ℝ) (hφ: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (φ a)) (m:ℕ):
    ∃ P:ℝ,0≤ P∧ ∀ k a (s:ℝ),0≤ s→ s≤ 1→
      ∀ v:SM.Base,‖v‖ ≤ 1→ WE.WB univ s m P
        (SM.zaa v (A.zab k (φ a))):=by
  classical
  choose C hC hc using fun (k:A.centers) (a:ι)=>zoH
    (A.zcx k (hφ a))
    (zjW (k:M) (A.outer_support k) (φ a)) (m+1)
  let P:= ∑ k:A.centers,∑ a:ι,C k a
  have hP:0≤ P:=Finset.sum_nonneg (fun k _=>Finset.sum_nonneg (fun a _=>hC k a))
  refine ⟨P,hP,?_⟩
  intro k a s hs hs1 v hv
  have hb:=zeF pI.symm
    (A.zcx k (hφ a)) (hc k a)
  change WE.WB univ 1 (m+1) (C k a) (A.zab k (φ a)) at hb
  have hd:=hb.directional isOpen_univ (by norm_num:(0:ℝ)<1)
    (A.zbl k (hφ a)).contDiffOn v
  have hsize:‖v‖*(C k a/1)≤ C k a:=by
    simpa only [div_one] using mul_le_of_le_one_left (hC k a) hv
  have hd':=(hd.mono_const hsize).zdg hs hs1
  apply hd'.mono_const
  have h₁:C k a≤ ∑ b:ι,C k b:=Finset.single_le_sum
    (fun b _=>hC k b) (Finset.mem_univ a)
  have h₂:(∑ b:ι,C k b)≤ P:=Finset.single_le_sum
    (fun j _=>Finset.sum_nonneg (fun b _=>hC j b)) (Finset.mem_univ k)
  exact h₁.trans h₂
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
lemma zLr (φ:ι→ M→ ℝ)
    (hφ: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (φ a))
    (k:A.centers) (l:RM.zb4 ι):
    ContDiff ℝ ∞ (A.zc8 φ k l):=
  (RM.zNW (fun a=>A.zbl k (hφ a)) l).comp
    pI.contDiff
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
lemma ZtX {ι:Type*} {K:TopologicalSpace.Compacts SM.Base}
    (χ:zah (F:=ℝ) K) (m:ℕ) (A P:ℝ):
    ∃ B:ℝ,0≤ B∧ ∀ (τ s δ:ℝ)
      (φ:ι→ SM.Base→ ℝ) (Z:ι→ SM.Field 4),
      (∀ a,ContDiff ℝ ∞ (φ a))→ (∀ a,ContDiff ℝ ∞ (Z a))→
      0 < τ→ 0 < s→ τ≤ s→ s≤ 1→ 0≤ δ→ 0≤ A→ 0≤ P→
      (∀ a,SR.WE.WB univ s (m+1) (A*(δ*τ)) (Z a))→
      (∀ a v,‖v‖ ≤ 1→ SR.WE.WB univ s m P (SM.zaa v (φ a)))→
      ∀ l:RM.zb4 ι,
      SR.WE.WB univ s m (B*δ^2)
        (fun x=>(χ x)^2 • RM.zeD τ φ Z l x):=by
  obtain ⟨D,hD,hd⟩:=zVu χ m
  let C:=4 * 2^m * ((1+2^m*P)*A)^2
  refine ⟨2^m*D*C,by dsimp [C]; positivity,?_⟩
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
  ring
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
lemma zLs (k:A.centers) (m:ℕ) (A₀ P₀:ℝ):
    ∃ B:ℝ,0≤ B∧ ∀ (τ s δ:ℝ) (φ:ι→ M→ ℝ) (Z:ι→ M→ Fin 4→ ℂ)
      (hφ: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (φ a))
      (hZ: ∀ a,ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z a)),
      0 < τ→ 0 < s→ τ≤ s→ s≤ 1→ 0≤ δ→ 0≤ A₀→ 0≤ P₀→
      (∀ a,WE.WB univ s (m+1) (A₀*(δ*τ)) (A.zab k (Z a)))→
      (∀ a v,‖v‖ ≤ 1→ WE.WB univ s m P₀
        (SM.zaa v (A.zab k (φ a))))→
      ∀ l:RM.zb4 ι,WE.WB univ s m (B*δ^2)
        (A.zn0 τ φ Z hφ hZ k l):=by
  obtain ⟨B,hB,hb⟩:=ZtX (ι:=ι) (A.zer k) m A₀ P₀
  refine ⟨B,hB,?_⟩
  intro τ s δ φ Z hφ hZ hτ hs hτs hs1 hδ hA hP hz hp l
  exact hb τ s δ (fun a=>A.zab k (φ a)) (fun a=>A.zab k (Z a))
    (fun a=>A.zbl k (hφ a)) (fun a=>A.zbl k (hZ a))
    hτ hs hτs hs1 hδ hA hP hz hp l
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
open Set Manifold
open scoped ContDiff Manifold
namespace SR
namespace FS
open JP WE
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
namespace JP
namespace Perturbation
lemma Zsc {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) {G:Base→ Space}
    {X:RM.RField 4} (hG:ContDiff ℝ ∞ G) (hX:ContDiff ℝ ∞ X):
    zb5 P ε (fun x=>G x+X (pI x)) 0-
      zb5 P ε G 0=
      zeY P ε G X 0 + zc5 P ε G X 0 +
        zmF P ε G X:=by
  funext p k
  simp only [zeY,zc5,zb5,
    zmF,linearized,Pi.add_apply,Pi.sub_apply,Expression.zh8]
  simp only [Zfu _ hG (hX.comp pI.contDiff),
    mul_sub,Finset.sum_sub_distrib,Function.comp_apply]
  ring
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
public def zpG (P:(i:A.centers)→ Fin 3→ Fin (n i)→ Expression)
    (ε:ℝ) (G X:M→ Space): ∀ x:M,CT x:=
  A.zba (fun i=>zmF (P i) ε (A.zaj i G)
    (A.zaj i X ∘ pI.symm))
lemma Zli
    (P:(i:A.centers)→ Fin 3→ Fin (n i)→ Expression) (ε:ℝ)
    {G X:M→ Space} (hG:ContMDiff pM sM ∞ G)
    (hX:ContMDiff pM sM ∞ X):
    A.zen P ε (G+X)-A.zen P ε G=
      A.zdP P ε G X+A.zdq P ε G X+
        A.zpG P ε G X:=by
  unfold zen zdP zdq zpG
  rw [← A.zPP,← A.zh9,← A.zh9]
  congr 1
  funext i
  simp only [Pi.sub_apply,Pi.add_apply]
  rw [A.zql]
  have hh:=Zsc (P i) ε (A.za3 i hG)
    ((A.za3 i hX).comp pI.symm.contDiff)
  change zb5 (P i) ε (fun x=>A.zaj i G x+A.zaj i X x) 0-
    zb5 (P i) ε (A.zaj i G) 0=_
  simpa only [Function.comp_apply,pI.symm_apply_apply] using hh
lemma Zlc
    (P:(i:A.centers)→ Fin 3→ Fin (n i)→ Expression) (ε:ℝ)
    {G X:M→ Space} (hG:ContMDiff pM sM ∞ G)
    (hX:ContMDiff pM sM ∞ X):
    A.zcK P ε (G+X)-A.zcK P ε G=
      (zbN G X+A.zdP P ε G X)+
      (zaA X+A.zdq P ε G X)+
        A.zpG P ε G X:=by
  have hp:=A.Zli P ε hG hX
  have hm:=zwI hG hX
  unfold zcK
  rw [hm]
  have hi:(zaA G+zbN G X+zaA X+
      A.zen P ε (G+X))-(zaA G+A.zen P ε G)=
      zbN G X+zaA X+
        (A.zen P ε (G+X)-A.zen P ε G):=by abel
  rw [hi,hp]
  abel
end SmoothingAtlas
end FS
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
open WE
lemma zZ0 {U:Set Base} (hU:IsOpen U)
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    {s B C:ℝ} {m:ℕ} (hs:0 < s) (hs1:s≤ 1) (hC:0≤ C)
    (hGb:WB U s m B (lowJet G))
    (hHb:WB U s (m + 2) C H) {t:ℝ} (ht:t∈ Set.Icc 0 1):
    WB U s m (B + C / s ^ 2) (lowJet (fun p=>G p + t • H p)):=by
  have hv:=zCd hU hH hs hs1 hC m hHb
  have hscl:=hv.const_smul hU.uniqueDiffOn (ztb hH).contDiffOn t
  have ht1: |t| ≤ 1:=by rw [abs_of_nonneg ht.1]; exact ht.2
  have hb:=hscl.mono_const (mul_le_of_le_one_left (div_nonneg hC (sq_nonneg s)) ht1)
  have ha:=hGb.add hU.uniqueDiffOn hs.le (zep hG).contDiffOn
    ((ztb hH).const_smul t).contDiffOn hb
  exact ha.congr (fun p _=>zwX hG hH t p)
end JP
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
end SmoothingAtlas
end FS
end SR
end
section
open scoped ContDiff Topology
namespace SR
namespace JP
lemma zZh {G H:Base→ Space} {x:Base}
    (h:G=ᶠ[𝓝 x] H) (w:List (Fin 2)) (a:Fin 4):
    jet G w a=ᶠ[𝓝 x] jet H w a:=by
  induction w with
  | nil=>exact h.mono (fun _ he=>congrFun he a)
  | cons i w ih=>
    filter_upwards [ih.fderiv (𝕜:=ℝ)] with y hy
    exact congrArg (fun L:Base→L[ℝ] ℝ=>L (cvV i)) hy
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
open scoped ContDiff
namespace SR
namespace JP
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
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
namespace Expression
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
end Expression
end JP
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace Perturbation
open zbi zyt WE
variable {n:ℕ}
public def zh8 (P:Fin n→ Expression) (ε:ℝ) (G H:Base→ Space) (θ:ℝ):Base→ ℝ:=
  fun p=> ∑ l,ε ^ (l.val + 1) * (P l).zh8 G H θ p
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
end Perturbation
end JP
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace Perturbation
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
end Perturbation
end JP
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace Perturbation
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
end Perturbation
end JP
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace Perturbation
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
end Perturbation
end JP
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace Perturbation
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
end Perturbation
end JP
end SR
end
section
namespace SR
namespace JP
namespace Perturbation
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
end Perturbation
end JP
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace Perturbation
open WE
lemma zwg {n:ℕ} {P:Fin 3→ Fin n→ Expression}
    (hP: ∀ k l,(P k l).zam Set.univ) {G:Base→ Space}
    {X:RM.RField 4} (hG:ContDiff ℝ ∞ G) (hX:ContDiff ℝ ∞ X) (ε t:ℝ):
    ContDiff ℝ ∞ (zc5 P ε G X t):=by
  rw [zJY]
  exact ((zq7 hP hG (hX.comp pI.contDiff)
    (hX.comp pI.contDiff) ε t).comp
    pI.symm.contDiff).const_smul (1 / 2:ℝ)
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
end Perturbation
end JP
end SR
end
section
open Set
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace Perturbation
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
local instance Xxr:NormedAddCommGroup TF:=inferInstance
local instance Xxs:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xxp: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xxq: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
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
local instance Xyg:NormedAddCommGroup TF:=inferInstance
local instance Xyh:NormedSpace ℝ TF:=inferInstance
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xyf: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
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
local instance Xxx:NormedAddCommGroup TF:=inferInstance
local instance Xxy:NormedSpace ℝ TF:=inferInstance
local instance Xxv: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xxw: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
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
local instance XGc:NormedAddCommGroup TF:=inferInstance
local instance XGd:NormedSpace ℝ TF:=inferInstance
local instance XGa: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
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
end FS
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace Perturbation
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
end Perturbation
end JP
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
end FS
end SR
end
section
open Set
open scoped ContDiff Pointwise
namespace SR
namespace JP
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
end JP
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold NNReal
namespace SR
namespace FS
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
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology NNReal BigOperators Pointwise
namespace SR
namespace FS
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
end FS
end SR
end
section
open Set Manifold Filter
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP JP.Perturbation
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma ZCp (i:A.centers) (X:M→ RM.RVec 4):
    A.zaj i (sC.symm ∘ X)=A.zay i X:=by
  funext x
  change sC (localize (i:M) (A.outer i) (sC.symm ∘ X) x)=_
  by_cases hx:x∈ (chart (i:M)).target
  · simp only [localize,indicator_of_mem hx,Function.comp_apply,map_smul,
      ContinuousLinearEquiv.apply_symm_apply,zay]
  · simp only [localize,indicator_of_notMem hx,map_zero,zay]
lemma zZb {ι:Type*} [Fintype ι]
    (i:A.centers) (τ:ℝ) (φ:ι→ M→ ℝ) (Z:ι→ M→ Fin 4→ ℂ)
    {x:Base} (hx:A.zbk i x≠ 0):
    A.zaj i (sC.symm ∘ ∑ j,zdh τ (φ j) (Z j))=ᶠ[𝓝 x]
      (zav.zew τ
        (fun j=>zaB (A.zay i (φ j)))
        (fun j=>zcM (A.zay i (Z j))) ∘ pI):=by
  have hopen:=(A.zjk i).continuous.isOpen_support
  rw [A.ZCp]
  filter_upwards [hopen.mem_nhds hx] with y hy
  have hys:y∈ (A.zan i:Set Base):=by
    rw [← A.zlN i]
    exact subset_tsupport (A.zbk i) hy
  change localize (i:M) (A.outer i) (∑ j,zdh τ (φ j) (Z j)) y=_
  rw [zul]
  simp only [Function.comp_apply,zav.zew,
    zav.displacement,zaB,zcM,
    pI.symm_apply_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact A.ZiB i τ (φ j) (Z j) hys
end SmoothingAtlas
end FS
end SR
end
section
open scoped ContDiff Topology BigOperators
namespace SR
namespace JP
lemma zbi.zWh {F G:Fin 4→ Base→ Space} {x:Base}
    (h: ∀ i,F i=ᶠ[𝓝 x] G i) (e:zbi) (t:ℝ):
    e.eval F (x,t)=e.eval G (x,t):=by
  induction e with
  | coeff c=>
    change c (lowJet (F 0) x,t)=c (lowJet (G 0) x,t)
    rw [zMa (h 0)]
  | atom i w a e ih=>
    change jet (F i) w a x * e.eval F (x,t)=jet (G i) w a x * e.eval G (x,t)
    rw [(zZh (h i) w a).self_of_nhds,ih]
  | add e f ihe ihf=>
    change e.eval F (x,t)+f.eval F (x,t)=e.eval G (x,t)+f.eval G (x,t)
    rw [ihe,ihf]
namespace Perturbation
lemma zUy {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    {X Y:RM.RField 4} {x:Base}
    (h:X ∘ pI=ᶠ[𝓝 x] Y ∘ pI) (t:ℝ):
    zc5 P ε G X t (pI x)=
      zc5 P ε G Y t (pI x):=by
  have hf: ∀ i:Fin 4,(![G,X ∘ pI,X ∘ pI,0] i)=ᶠ[𝓝 x]
      (![G,Y ∘ pI,Y ∘ pI,0] i):=by
    intro i
    fin_cases i
    · exact Filter.EventuallyEq.rfl
    · exact h
    · exact h
    · exact Filter.EventuallyEq.rfl
  funext k
  simp only [zc5,pI.symm_apply_apply]
  apply Finset.sum_congr rfl
  intro l _
  rw [zbi.zWh hf ((P k l).variations 1) t]
end Perturbation
end JP
end SR
end
section
open Set Manifold Filter
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP JP.Perturbation
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZDA {n:ℕ} {ι:Type*}
    [Fintype ι] [DecidableEq ι] (i:A.centers)
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) (G:Base→ JP.Space)
    (τ:ℝ) (φ:ι→ M→ ℝ) (Z:ι→ M→ Fin 4→ ℂ)
    (hφ: ∀ j,ContMDiff pM 𝓘(ℝ) ∞ (φ j))
    (hZ: ∀ j,ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z j))
    {x:Base} (hx:A.zbk i x≠ 0):
    let φlocal:=fun j=>A.zay i (φ j)
    let Zlocal:=fun j=>A.zay i (Z j)
    zc5 P ε G
        (A.zaj i (sC.symm ∘ ∑ j,zdh τ (φ j) (Z j)) ∘
          pI.symm) 0 (pI x)=
      znK P ε G φlocal Zlocal τ 0 (pI x)+
        ∑ l:RM.zb4 ι,
          zav.displacement τ
            (RM.zgv (fun j=>zaB (φlocal j)) l)
            (zoQ P ε G φlocal Zlocal τ 0 l)
            (pI x):=by
  dsimp only
  let V:=zav.zew τ
    (fun j=>zaB (A.zay i (φ j)))
    (fun j=>zcM (A.zay i (Z j)))
  have hg:
      (A.zaj i (sC.symm ∘ ∑ j,zdh τ (φ j) (Z j)) ∘
        pI.symm) ∘ pI=ᶠ[𝓝 x]
          V ∘ pI:=by
    have hh:=A.zZb i τ φ Z hx
    simpa only [Function.comp_def,pI.symm_apply_apply,V] using hh
  rw [zUy P ε G hg 0]
  exact congrFun (zUG P ε G
    (fun j=>A.zay i (φ j)) (fun j=>A.zay i (Z j))
    (fun j=>A.zcx i (hφ j))
    (fun j=>A.zcx i (hZ j)) τ 0) (pI x)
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
lemma Zk7 {n:A.centers→ ℕ} {m:ℕ}
    {ι:Type*} [Fintype ι] [DecidableEq ι]
    (P: ∀ j:A.centers,Fin 3→ Fin (n j)→ Expression)
    (Q:A.centers→ Fin 3→ Fin m→ Expression)
    (hrep:A.zk6 P Q)
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F) (ε τ:ℝ)
    (φ:ι→ M→ ℝ) (Z:ι→ M→ Fin 4→ ℂ)
    (hφ: ∀ j,ContMDiff pM 𝓘(ℝ) ∞ (φ j))
    (hZ: ∀ j,ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z j)):
    A.zdq P ε F
        (sC.symm ∘ ∑ j,zdh τ (φ j) (Z j))=
      A.zba (fun i x=>(A.zaY i x)^2 •
        znK (Q i) ε (A.zaj i F)
          (fun j=>A.zay i (φ j)) (fun j=>A.zay i (Z j)) τ 0 x)+
      A.zba (fun i x=>(A.zaY i x)^2 •
        ∑ l:RM.zb4 ι,
          zav.displacement τ
            (RM.zgv (fun j=>zaB (A.zay i (φ j))) l)
            (zoQ (Q i) ε (A.zaj i F)
              (fun j=>A.zay i (φ j)) (fun j=>A.zay i (Z j)) τ 0 l) x):=by
  let W:M→ Space:=sC.symm ∘ ∑ j,zdh τ (φ j) (Z j)
  have hsum:ContMDiff pM 𝓘(ℝ,RM.RVec 4) ∞
      (∑ j,zdh τ (φ j) (Z j)):=by
    convert ContMDiff.sum (t:=Finset.univ) (fun j _=>zqY τ (hφ j) (hZ j)) using 1
    funext p
    simp only [Finset.sum_apply]
  have hW:ContMDiff pM sM ∞ W:=
    sC.symm.contDiff.contMDiff.comp hsum
  have hsym: ∀ p v w,A.zdq P ε F W p v w=
      A.zdq P ε F W p w v:=A.zvm _
  change A.zdq P ε F W=_
  rw [← A.zHj (A.zdq P ε F W) hsym,
    ← A.zh9]
  congr 1
  funext i y
  rw [A.zHg]
  by_cases hz:A.zaY i y=0
  · simp only [hz,zero_pow (by decide:2≠ 0),zero_smul,Pi.add_apply,zero_add]
  · have hx:A.zbk i (pI.symm y)≠ 0:=hz
    have hs:pI.symm y∈ (A.zan i:Set Base):=by
      rw [← A.zlN i]
      exact subset_tsupport (A.zbk i) hx
    have hr:=hrep F W hF hW i (pI.symm y) hs ε
    simp only [pI.apply_symm_apply] at hr
    have he:=A.ZDA i (Q i) ε (A.zaj i F)
      τ φ Z hφ hZ hx
    simp only [pI.apply_symm_apply] at he
    change (A.zaY i y)^2 • A.zbw i (A.zdq P ε F W)
      (pI.symm y)=_
    rw [← hr,he,smul_add]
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
local instance Xdt: ∀ p:M,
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
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
public def zr5 {m:ℕ}
    (Q:A.centers→ Fin 3→ Fin m→ Expression) (F:M→ Space) (ε τ:ℝ)
    (φ:ι→ M→ ℝ) (Z:ι→ M→ Fin 4→ ℂ): ∀ p:M,CT p:=
  A.zba (fun i x=>(A.zaY i x)^2 •
    zhe (Q i) ε (A.zaj i F)
      (fun j=>A.zay i (φ j)) (fun j=>A.zay i (Z j)) τ 0 x)
public def zt9 {m:ℕ}
    (Q:A.centers→ Fin 3→ Fin m→ Expression)
    (hQ: ∀ i k l,(Q i k l).zam univ)
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F) (ε τ:ℝ)
    (φ:ι→ M→ ℝ) (Z:ι→ M→ Fin 4→ ℂ)
    (hφ: ∀ j,ContMDiff pM 𝓘(ℝ) ∞ (φ j))
    (hZ: ∀ j,ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z j))
    (i:A.centers) (l:RM.zb4 ι):
    zah (F:=zbg) (zad (A.zan i)) where
  toFun:=fun x=>(A.zaY i x)^2 •
    zry (Q i) ε (A.zaj i F)
      (fun j=>A.zay i (φ j)) (fun j=>A.zay i (Z j)) τ 0 l x
  contDiff':=by
    apply ((A.zjy i).pow 2).smul
    apply ContDiff.add
    · exact RM.zqH
        (fun j=>A.zbl i (hφ j))
        (fun j=>A.zbl i (hZ j)) τ l
    · apply contDiff_pi.mpr
      intro k
      exact (contDiffOn_univ.mp (zF7 isOpen_univ (hQ i k)
        (A.za3 i hF) (fun j=>A.zcx i (hφ j))
        (fun j=>A.zcx i (hZ j)) (fun _ _=>mem_univ _) ε τ 0 l)).comp
          pI.symm.contDiff
  zero_on_compl':=by
    intro x hx
    have hw:=(A.zer i).zero_on_compl hx
    change A.zaY i x=0 at hw
    simp only [hw,zero_pow (by decide:2≠ 0),zero_smul,Pi.zero_apply]
lemma ZzS {m:ℕ}
    (Q:A.centers→ Fin 3→ Fin m→ Expression)
    (hQ: ∀ i k l,(Q i k l).zam univ)
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F) (ε τ:ℝ)
    (φ:ι→ M→ ℝ) (Z:ι→ M→ Fin 4→ ℂ)
    (hφ: ∀ j,ContMDiff pM 𝓘(ℝ) ∞ (φ j))
    (hZ: ∀ j,ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z j)):
    A.zba (fun i x=> ∑ l:RM.zb4 ι,
      zav.displacement τ (zaB (A.zc8 φ i l))
        (A.zt9 Q hQ F hF ε τ φ Z hφ hZ i l) x)=
      A.zba (fun i x=>(A.zaY i x)^2 •
        (RM.zgO τ (fun j=>A.zab i (φ j))
          (fun j=>A.zab i (Z j)) x +
         ∑ l:RM.zb4 ι,
          zav.displacement τ
            (RM.zgv (fun j=>zaB (A.zay i (φ j))) l)
            (zoQ (Q i) ε (A.zaj i F)
              (fun j=>A.zay i (φ j)) (fun j=>A.zay i (Z j)) τ 0 l) x)):=by
  congr 1
  funext i x
  rw [RM.zAo,← Finset.sum_add_distrib,
    Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro l _
  have hp:zaB (A.zc8 φ i l)=
      RM.zgv (fun j=>A.zab i (φ j)) l:=by
    funext y
    simp only [zaB,zc8,Function.comp_apply,
      pI.apply_symm_apply]
  rw [hp]
  change zav.zcV _ ((A.zaY i x)^2 • (_ + _))=_
  rw [Zd2]
  change (A.zaY i x)^2 • zav.displacement τ _
    (zry (Q i) ε (A.zaj i F)
      (fun j=>A.zay i (φ j)) (fun j=>A.zay i (Z j)) τ 0 l) x=_
  rw [zry,zVT]
  rfl
lemma Zz2 {n:A.centers→ ℕ} {m:ℕ}
    (P: ∀ j:A.centers,Fin 3→ Fin (n j)→ Expression)
    (Q:A.centers→ Fin 3→ Fin m→ Expression)
    (hQ: ∀ i k l,(Q i k l).zam univ)
    (hrep:A.zk6 P Q)
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F) (ε τ:ℝ)
    (φ:ι→ M→ ℝ) (Z:ι→ M→ Fin 4→ ℂ)
    (hφ: ∀ j,ContMDiff pM 𝓘(ℝ) ∞ (φ j))
    (hZ: ∀ j,ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z j)):
    let W:=sC.symm ∘ ∑ j,zdh τ (φ j) (Z j)
    zaA W + A.zdq P ε F W=
      A.zr5 Q F ε τ φ Z +
      A.zba (fun i x=> ∑ l:RM.zb4 ι,
        zav.displacement τ (zaB (A.zc8 φ i l))
          (A.zt9 Q hQ F hF ε τ φ Z hφ hZ i l) x):=by
  dsimp only
  rw [A.zLu τ φ Z hφ hZ,
    A.Zk7 P Q hrep F hF ε τ φ Z hφ hZ,
    A.ZzS Q hQ F hF ε τ φ Z hφ hZ]
  have hm:A.zr5 Q F ε τ φ Z=
      A.zba (fun i x=>(A.zaY i x)^2 •
        RM.zfC τ (fun j=>A.zab i (φ j))
          (fun j=>A.zab i (Z j)) x) +
      A.zba (fun i x=>(A.zaY i x)^2 •
        znK (Q i) ε (A.zaj i F)
          (fun j=>A.zay i (φ j)) (fun j=>A.zay i (Z j)) τ 0 x):=by
    rw [← A.zh9]
    unfold zr5
    congr 1
    funext i x
    exact smul_add _ _ _
  rw [hm]
  have ha (f g:A.centers→ SM.Base→ Tensor):
      A.zba (fun i x=>(A.zaY i x)^2 • (f i x + g i x))=
        A.zba (fun i x=>(A.zaY i x)^2 • f i x) +
        A.zba (fun i x=>(A.zaY i x)^2 • g i x):=by
    rw [← A.zh9]
    congr 1
    funext i x
    exact smul_add _ _ _
  rw [ha]
  abel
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
local instance XBl:NormedAddCommGroup TF:=inferInstance
local instance XBm:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XBj: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
lemma Zfv (e:Expression) (G:Base→ JP.Space)
    {H:Base→ JP.Space} {p:Base} (hp:p ∉ tsupport H) (t:ℝ):
    (e.variations 1).eval ![G,H,H,0] (p,t)=0:=by
  let J:zg9:=fun w a p=>(jet H w a p:ℂ)
  have hz:zeJ e G J J (p,t)=0:=by
    apply zNT
    intro w a
    change (jet H w a p:ℂ)=0
    rw [image_eq_zero_of_notMem_tsupport (fun h=>hp (zP5 H w a h))]
    rfl
  have he:=zsL e G H H (p,t)
  rw [show zeJ e G (fun w a p=>(jet H w a p:ℂ))
    (fun w a p=>(jet H w a p:ℂ)) (p,t)=0 from hz] at he
  exact Complex.ofReal_eq_zero.mp he.symm
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma ZkU {n:A.centers→ ℕ}
    (P: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression) (ε:ℝ)
    (F X:M→ Space) {p:M} (hp:p ∉ tsupport X):
    A.zdq P ε F X p=0:=by
  classical
  unfold zdq zba
  apply Finset.sum_eq_zero
  intro i _
  by_cases ho:A.outer i p=0
  · simp only [zaL,ho,zero_smul]
  · have hps:=A.outer_support i (subset_tsupport (A.outer i) ho)
    have hz:=A.zz3 i hps (notMem_tsupport_iff_eventuallyEq.mp hp)
    have hn:chart (i:M) p ∉ tsupport (A.zaj i X):=
      notMem_tsupport_iff_eventuallyEq.mpr hz
    have hcomp:(A.zaj i X ∘ pI.symm) ∘
        pI=A.zaj i X:=by
      funext y
      simp only [Function.comp_apply,pI.symm_apply_apply]
    have he:zc5 (P i) ε (A.zaj i F)
        (A.zaj i X ∘ pI.symm) 0
        (pI (chart (i:M) p))=0:=by
      funext k
      simp only [zc5,hcomp,
        pI.symm_apply_apply,Pi.zero_apply]
      apply Finset.sum_eq_zero
      intro l _
      rw [Zfv (P i k l) (A.zaj i F) hn 0,mul_zero,mul_zero]
    simp only [zaL,he,map_zero,smul_zero]
lemma ZS7 {n:A.centers→ ℕ} {m:ℕ}
    (P: ∀ j:A.centers,Fin 3→ Fin (n j)→ Expression)
    (i:A.centers) (Q:Fin 3→ Fin m→ Expression)
    (F X:M→ Space)
    (hsp:tsupport X ⊆ tsupport (A.weight i)) (ε:ℝ)
    (hread: ∀ x∈ (A.zan i:Set Base),
      zc5 Q ε (A.zaj i F)
          (A.zaj i X ∘ pI.symm) 0 (pI x)=
        A.zbw i (A.zdq P ε F X) x):
    A.zdq P ε F X=A.zaL A.zap i
      (fun x=>zaU (zc5 Q ε (A.zaj i F)
        (A.zaj i X ∘ pI.symm) 0 (pI x))):=by
  funext p
  by_cases hp:p∈ tsupport (A.weight i)
  · have he:=A.ZeJ i (A.zdq P ε F X) hp
      (A.zvm _ p)
    have hr:=hread (chart (i:M) p) ⟨p,hp,rfl⟩
    change _=A.outer i p • (A.zap i).symmL ℝ p (zaU _)
    rw [hr]
    exact he.symm
  · have hX:p ∉ tsupport X:=fun hx=>hp (hsp hx)
    rw [A.ZkU P ε F X hX]
    by_cases ho:A.outer i p=0
    · simp only [zaL,ho,zero_smul]
    · have hsource:=A.outer_support i (subset_tsupport (A.outer i) ho)
      have hn:chart (i:M) p ∉ tsupport (A.zaj i X):=
        notMem_tsupport_iff_eventuallyEq.mpr
          (A.zz3 i hsource (notMem_tsupport_iff_eventuallyEq.mp hX))
      have hcomp:(A.zaj i X ∘ pI.symm) ∘
          pI=A.zaj i X:=by
        funext y
        simp only [Function.comp_apply,pI.symm_apply_apply]
      have hz:zc5 Q ε (A.zaj i F)
          (A.zaj i X ∘ pI.symm) 0
          (pI (chart (i:M) p))=0:=by
        funext k
        simp only [zc5,hcomp,
          pI.symm_apply_apply,Pi.zero_apply]
        apply Finset.sum_eq_zero
        intro l _
        rw [Zfv (Q k l) (A.zaj i F) hn 0,mul_zero,mul_zero]
      simp only [zaL,hz,map_zero,smul_zero]
lemma ZPp {n:A.centers→ ℕ} {m:ℕ}
    (P: ∀ j:A.centers,Fin 3→ Fin (n j)→ Expression)
    (i:A.centers) (Q:Fin 3→ Fin m→ Expression)
    (F:M→ Space) (X:RM.RField 4)
    (hsp:tsupport X ⊆ (zad (A.zan i):Set SM.Base)) (ε:ℝ)
    (hread: ∀ x∈ (A.zan i:Set Base),
      zc5 Q ε (A.zaj i F) X 0 (pI x)=
        A.zbw i (A.zdq P ε F
          (restore (i:M) (A.outer i) ((sC.symm ∘ X) ∘ pI))) x):
    A.zdq P ε F
      (restore (i:M) (A.outer i) ((sC.symm ∘ X) ∘ pI))=
      A.zaL A.zap i (fun x=>zaU
        (zc5 Q ε (A.zaj i F) X 0 (pI x))):=by
  have hs:=A.zqN i (sC.symm ∘ X)
    ((tsupport_comp_subset (g:=sC.symm) (map_zero _) X).trans hsp)
  have he:A.zaj i (restore (i:M) (A.outer i)
      ((sC.symm ∘ X) ∘ pI)) ∘ pI.symm=X:=by
    rw [A.zz4 i X hsp]
    funext y
    simp only [Function.comp_apply,pI.apply_symm_apply]
  have hh:=A.ZS7 P i Q F
    (restore (i:M) (A.outer i) ((sC.symm ∘ X) ∘ pI)) hs ε
  simpa only [he] using hh (by simpa only [he] using hread)
end SmoothingAtlas
end FS
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
open zbi zeU
lemma Zqd {H:Base→ Fin 4→ ℂ}
    (hH:ContDiff ℝ ∞ H) (c:ℂ):
    zeo (fun p=>c • H p)=c • zeo H:=by
  funext w a p
  exact congrFun (zDT (c • ContinuousLinearMap.id ℝ ℂ)
    (contDiff_pi.mp hH a) (w.map cvV)) p
lemma ZSK (J:zg9) (c:ℂ):
    zgy (c • J)=star c • zgy J:=by
  funext w a p
  simp only [zgy,Pi.smul_apply,smul_eq_mul,star_mul']
lemma ZAJ (e:Expression) (G:Base→ Space)
    {H:Base→ Fin 4→ ℂ} (hH:ContDiff ℝ ∞ H) (z:Base × ℝ):
    (1 / 2:ℝ) * (e.variations 1).eval ![G,ze9 H,ze9 H,0] z +
      (1 / 2:ℝ) * (e.variations 1).eval
        ![G,ze9 (fun p=>Complex.I • H p),ze9 (fun p=>Complex.I • H p),0] z=
      2 * (zeJ e G (zeo H)
        (zgy (zeo H)) z).re / 4:=by
  have hI:ContDiff ℝ ∞ (fun p=>Complex.I • H p):=
    (contDiff_const (c:=Complex.I)).smul hH
  rw [zEw e G hH,zEw e G hI,
    Zqd hH,ZSK,
    zF5,zF6,
    zF5,zF6]
  simp only [Complex.star_def,Complex.conj_I]
  simp only [← mul_assoc,Complex.I_mul_I,neg_mul,mul_neg,neg_neg,one_mul,
    Complex.neg_re]
  ring
namespace Perturbation
lemma ZKu {n:ℕ} (P:Fin n→ Expression) (ε:ℝ)
    (G:Base→ Space) {φ:Base→ ℝ} {H:Base→ Fin 4→ ℂ}
    (hφ:ContDiff ℝ ∞ φ) (hH:ContDiff ℝ ∞ H) (τ t:ℝ) (x:Base):
    (∑ l,ε^(l.val+1) * ((1/2:ℝ) * ((P l).variations 1).eval
      ![G,ze9 (fun p=>phase τ φ p • H p),ze9 (fun p=>phase τ φ p • H p),0] (x,t))) +
    (∑ l,ε^(l.val+1) * ((1/2:ℝ) * ((P l).variations 1).eval
      ![G,ze9 (fun p=>phase τ φ p • (Complex.I • H p)),
        ze9 (fun p=>phase τ φ p • (Complex.I • H p)),0] (x,t)))=
    2 * zeK P ε G φ H τ t x:=by
  rw [← zA9 P ε G hφ hH]
  unfold ze8
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  have he:(fun p=>phase τ φ p • (Complex.I • H p))=
      fun p=>Complex.I • (phase τ φ p • H p):=by
    funext p
    exact smul_comm _ _ _
  rw [he,← mul_add]
  rw [ZAJ (P l) G
    (H:=fun p=>phase τ φ p • H p) ((zgP hφ τ).smul hH)]
  ring
lemma ZNR (τ:ℝ) (φ:Base→ ℝ) (H:Base→ Fin 4→ ℂ):
    ze9 (fun p=>phase τ φ p • H p)=
      zav.displacement τ (zaB φ) (zcM H) ∘
        pI:=by
  funext x a
  simp only [ze9,zav.displacement,zav.zcV,
    zav.realPart,Function.comp_apply,zaB,zcM,
    pI.symm_apply_apply,Pi.smul_apply,smul_eq_mul,zzl]
lemma zUF {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) (G:Base→ Space)
    {φ:Base→ ℝ} {H:Base→ Fin 4→ ℂ}
    (hφ:ContDiff ℝ ∞ φ) (hH:ContDiff ℝ ∞ H) (τ t:ℝ):
    zc5 P ε G
        (zav.displacement τ (zaB φ) (zcM H)) t +
      zc5 P ε G
        (zav.displacement τ (zaB φ)
          (zcM (fun p=>Complex.I • H p))) t=
      (2:ℝ) • (fun y k=>zeK (P k) ε G φ H τ t
        (pI.symm y)):=by
  ext y k
  have hh:=ZKu (P k) ε G hφ hH τ t
    (pI.symm y)
  simp only [ZNR,zc5,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul] at hh ⊢
  exact hh
end Perturbation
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xta: ∀ p:M,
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
public def zAW {m:ℕ}
    (Q:A.centers→ Fin 3→ Fin m→ Expression) (F:M→ Space) (ε τ:ℝ)
    (φ:M→ ℝ) (Z:M→ Fin 4→ ℂ): ∀ p:M,CT p:=
  A.zba (fun i y=>(A.zaY i y)^2 •
    (fun k=>zeK (Q i k) ε (A.zaj i F)
      (A.zay i φ) (A.zay i Z) τ 0 (pI.symm y)))
lemma zZQ {m:ℕ} (i:A.centers)
    (Q:Fin 3→ Fin m→ Expression) (ε:ℝ) (G:Base→ JP.Space)
    (τ:ℝ) (φ:M→ ℝ) (Z:M→ Fin 4→ ℂ)
    {x:Base} (hx:A.zbk i x≠ 0):
    zc5 Q ε G
      (A.zaj i (sC.symm ∘ zdh τ φ Z) ∘ pI.symm)
      0 (pI x)=
    zc5 Q ε G
      (zav.displacement τ (A.zab i φ) (A.zab i Z))
      0 (pI x):=by
  have hh:=A.zZb (ι:=Unit) i τ (fun _=>φ) (fun _=>Z) hx
  have he:(A.zaj i (sC.symm ∘ zdh τ φ Z) ∘
      pI.symm) ∘ pI=ᶠ[𝓝 x]
      zav.displacement τ (A.zab i φ) (A.zab i Z) ∘
        pI:=by
    simpa only [Fintype.sum_unique,zav.zew,zab,
      Function.comp_def,pI.symm_apply_apply] using hh
  exact zUy Q ε G he 0
lemma ZKm {n:A.centers→ ℕ} {m:ℕ}
    (P: ∀ j:A.centers,Fin 3→ Fin (n j)→ Expression)
    (Q:A.centers→ Fin 3→ Fin m→ Expression)
    (hrep:A.zk6 P Q)
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F) (ε τ:ℝ)
    (φ:M→ ℝ) (Z:M→ Fin 4→ ℂ)
    (hφ:ContMDiff pM 𝓘(ℝ) ∞ φ)
    (hZ:ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ Z):
    A.zdq P ε F (sC.symm ∘ zdh τ φ Z)+
      A.zdq P ε F
        (sC.symm ∘ zdh τ φ (fun p=>Complex.I • Z p))=
      (2:ℝ) • A.zAW Q F ε τ φ Z:=by
  let W:=sC.symm ∘ zdh τ φ Z
  let WI:=sC.symm ∘ zdh τ φ (fun p=>Complex.I • Z p)
  have hi:ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (fun p=>Complex.I • Z p):=
    ((contDiff_const (c:=Complex.I)).smul contDiff_id).contMDiff.comp hZ
  have hW:ContMDiff pM sM ∞ W:=
    sC.symm.contDiff.contMDiff.comp (zqY τ hφ hZ)
  have hWI:ContMDiff pM sM ∞ WI:=
    sC.symm.contDiff.contMDiff.comp (zqY τ hφ hi)
  let R:=A.zdq P ε F W+A.zdq P ε F WI
  have hs: ∀ p v w,R p v w=R p w v:=by
    intro p v w
    exact congrArg₂ (· + ·) (A.zvm _ p v w)
      (A.zvm _ p v w)
  change R=_
  rw [← A.zHj R hs]
  unfold zAW
  rw [← A.zx0]
  congr 1
  funext i y
  rw [A.zHg]
  by_cases hz:A.zaY i y=0
  · simp only [hz,zero_pow (by decide:2≠ 0),zero_smul,Pi.smul_apply,smul_zero]
  · have hx:A.zbk i (pI.symm y)≠ 0:=hz
    have hc:pI.symm y∈ (A.zan i:Set Base):=by
      rw [← A.zlN i]
      exact subset_tsupport _ hx
    have hr:=hrep F W hF hW i _ hc ε
    have hri:=hrep F WI hF hWI i _ hc ε
    have he:=A.zZQ i (Q i) ε (A.zaj i F) τ φ Z hx
    have hei:=A.zZQ i (Q i) ε (A.zaj i F) τ φ
      (fun p=>Complex.I • Z p) hx
    simp only [pI.apply_symm_apply] at hr hri he hei
    change (A.zaY i y)^2 • A.zbw i R (pI.symm y)=_
    dsimp only [R]
    rw [A.zPA]
    simp only [Pi.add_apply]
    rw [← hr,← hri,he,hei]
    have hreadI:A.zab i (fun p=>Complex.I • Z p)=
        zcM (fun x=>Complex.I • A.zay i Z x):=by
      rw [A.ZiG]
      rfl
    rw [hreadI]
    have hq:=congrFun (zUF (Q i) ε (A.zaj i F)
      (A.zcx i hφ) (A.zcx i hZ) τ 0) y
    simp only [Pi.add_apply,Pi.smul_apply] at hq ⊢
    rw [show A.zab i φ=zaB (A.zay i φ) from rfl,
      show A.zab i Z=zcM (A.zay i Z) from rfl,hq]
    exact smul_comm _ _ _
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
local instance XDf:NormedAddCommGroup TF:=inferInstance
local instance XDg:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XDd: ∀ p:M,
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
lemma Zei {n:A.centers→ ℕ} {m:ℕ}
    (P: ∀ j:A.centers,Fin 3→ Fin (n j)→ Expression)
    (Q:A.centers→ Fin 3→ Fin m→ Expression)
    (hrep:A.zk6 P Q)
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F) (ε:ℝ)
    (i:A.centers) (X:RM.RField 4) (hX:ContDiff ℝ ∞ X)
    (hsp:tsupport X ⊆ (zad (A.zan i):Set SM.Base)):
    A.zdq P ε F
      (sC.symm ∘ restore (i:M) (A.outer i) (X ∘ pI))=
      A.zaL A.zap i (fun x=>zaU
        (zc5 (Q i) ε (A.zaj i F) X 0
          (pI x))):=by
  let W:=restore (i:M) (A.outer i)
    ((sC.symm ∘ X) ∘ pI)
  have hW:ContMDiff pM sM ∞ W:=ze2 (i:M)
    (A.outer_smooth i) (A.outer_support i)
    ((sC.symm.contDiff.comp hX).comp pI.contDiff)
  have he:W=sC.symm ∘
      restore (i:M) (A.outer i) (X ∘ pI):=by
    funext p
    by_cases hp:p∈ (chart (i:M)).source <;>
      simp [W,restore,hp,Function.comp_apply,map_smul]
  have hj:A.zaj i W ∘ pI.symm=X:=by
    rw [A.zz4 i X hsp]
    funext x
    simp only [Function.comp_apply,pI.apply_symm_apply]
  rw [← he]
  apply A.ZPp P i (Q i) F X hsp ε
  intro x hx
  have hr:=hrep F W hF hW i x hx ε
  simpa only [hj] using hr
lemma ZPo {n:A.centers→ ℕ} {m:ℕ}
    (P: ∀ j:A.centers,Fin 3→ Fin (n j)→ Expression)
    (Q:A.centers→ Fin 3→ Fin m→ Expression)
    (hrep:A.zk6 P Q)
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F) (ε τ:ℝ)
    (i:A.centers) (φ:SM.Base→ ℝ) (Z:SM.Base→ Fin 4→ ℂ)
    (hφ:ContDiff ℝ ∞ φ) (hZ:ContDiff ℝ ∞ Z)
    (hs:tsupport Z ⊆ (zad (A.zan i):Set SM.Base)):
    let Φ:=restore (i:M) (A.outer i) (φ ∘ pI)
    let W:=restore (i:M) (A.outer i) (Z ∘ pI)
    A.zAW Q F ε τ Φ W=
      A.zaL A.zap i (fun y=>zaU
        (fun k=>zeK (Q i k) ε (A.zaj i F)
          (φ ∘ pI) (Z ∘ pI) τ 0 y)):=by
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
  have hsdisp:=(zGZ τ φ Z).trans hs
  have hsdispI:=(zGZ τ φ ZI).trans hsI
  have he:=A.ZKm P Q hrep F hF ε τ Φ W hΦ hW
  rw [hWI,← A.zxC i τ φ Z hs,← A.zxC i τ φ ZI hsI,
    A.Zei P Q hrep F hF ε i _ hdisp hsdisp,
    A.Zei P Q hrep F hF ε i _ hdispI hsdispI] at he
  have hc:
      (fun y=>zaU (zc5 (Q i) ε (A.zaj i F)
        (zav.displacement τ φ Z) 0 (pI y)))+
      (fun y=>zaU (zc5 (Q i) ε (A.zaj i F)
        (zav.displacement τ φ ZI) 0 (pI y)))=
      (2:ℝ) • (fun y=>zaU (fun k=>
        zeK (Q i k) ε (A.zaj i F)
          (φ ∘ pI) (Z ∘ pI) τ 0 y)):=by
    have hq:=zUF (Q i) ε (A.zaj i F)
      (hφ.comp pI.contDiff) (hZ.comp pI.contDiff) τ 0
    have hφback:zaB (φ ∘ pI)=φ:=by
      funext x
      simp only [zaB,Function.comp_apply,pI.apply_symm_apply]
    have hZback:zcM (Z ∘ pI)=Z:=by
      funext x
      simp only [zcM,Function.comp_apply,pI.apply_symm_apply]
    have hZIback:zcM (fun p=>Complex.I • (Z ∘ pI) p)=ZI:=by
      funext x
      simp only [zcM,Function.comp_apply,pI.apply_symm_apply,ZI]
    rw [hφback,hZback,hZIback] at hq
    funext y
    change zaU _ + zaU _=(2:ℝ) • zaU _
    rw [← map_add]
    have hh:=congrFun hq (pI y)
    simp only [Pi.add_apply,Pi.smul_apply,pI.symm_apply_apply] at hh
    rw [hh,map_smul]
  rw [← A.zvJ,hc,A.zCM] at he
  have hh:=congrArg (fun X=>(1/2:ℝ) • X) he
  simpa only [smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul] using hh.symm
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
local instance Xli:NormedAddCommGroup TF:=inferInstance
local instance Xlj:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xlg: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zk5 {n:A.centers→ ℕ} {m:ℕ}
    (P: ∀ j:A.centers,Fin 3→ Fin (n j)→ Expression)
    (Q:A.centers→ Fin 3→ Fin m→ Expression)
    (hrep:A.zk6 P Q)
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
    {ε τ:ℝ} {s:ℝ≥0} {r:A.centers→ ℝ} {ρ R:ℝ}
    {reference:A.centers→ SM.Base→ Tensor}
    (d: ∀ i,zcs (Q i) ε τ s (r i) ρ R (reference i))
    (hmap: ∀ i,(d i).G=A.zaj i F)
    (hρ:0 < ρ) (δ:ℝ) (q:ℕ) (u: ∀ x:M,CT x)
    (hK: ∀ i j,(zad ((d i).support j):Set SM.Base) ⊆
      (zad (A.zan i):Set SM.Base)):
    A.zr5 Q F ε τ
      (fun a:A.centers × Fin 3=>A.zdX d a.1 a.2)
      (fun a:A.centers × Fin 3=>A.zf6 d hρ δ q u a.1 a.2)=
      A.zba (fun i=>(d i).zf1 hρ δ q (A.zaw i u)):=by
  classical
  let Z₀:=fun (a:A.centers × Fin 3) (x:SM.Base)=>
    RM.zcz τ (zaB ((d a.1).phase a.2))
      (zcM ((d a.1).data a.2 |>.zcj hρ δ q (A.zaw a.1 u))) x +
    (fun k=>zeK (Q a.1 k) ε (A.zaj a.1 F)
      ((d a.1).phase a.2)
      ((d a.1).data a.2 |>.zcj hρ δ q (A.zaw a.1 u)) τ 0
      (pI.symm x))
  let T:=fun (a:A.centers × Fin 3) (k:A.centers) (x:SM.Base)=>
    (A.zaY k x)^2 •
      (RM.zcz τ
        (A.zab k (A.zdX d a.1 a.2))
        (A.zab k (A.zf6 d hρ δ q u a.1 a.2)) x +
      (fun j=>zeK (Q k j) ε (A.zaj k F)
        (A.zay k (A.zdX d a.1 a.2))
        (A.zay k (A.zf6 d hρ δ q u a.1 a.2)) τ 0
        (pI.symm x)))
  have ht (a:A.centers × Fin 3):A.zba (T a)=
      A.zaL A.zap a.1 (fun y=>zaU (Z₀ a (pI y))):=by
    have hs:=(zwb
      ((d a.1).data a.2 |>.zcj hρ δ q (A.zaw a.1 u))).trans (hK a.1 a.2)
    have hp:=A.zOB a.1 τ (zaB ((d a.1).phase a.2))
      (zcM ((d a.1).data a.2 |>.zcj hρ δ q (A.zaw a.1 u)))
      (((d a.1).solver a.2).smoothPhase.comp pI.symm.contDiff)
      ((((d a.1).data a.2).zcj hρ δ q (A.zaw a.1 u)).contDiff.comp
        pI.symm.contDiff) hs
    have hpoly:=A.ZPo P Q hrep F hF ε τ a.1
      (zaB ((d a.1).phase a.2))
      (zcM ((d a.1).data a.2 |>.zcj hρ δ q (A.zaw a.1 u)))
      (((d a.1).solver a.2).smoothPhase.comp pI.symm.contDiff)
      ((((d a.1).data a.2).zcj hρ δ q (A.zaw a.1 u)).contDiff.comp
        pI.symm.contDiff) hs
    have hT:T a=
        (fun k x=>(A.zaY k x)^2 • RM.zcz τ
          (A.zab k (A.zdX d a.1 a.2))
          (A.zab k (A.zf6 d hρ δ q u a.1 a.2)) x) +
        (fun k x=>(A.zaY k x)^2 • (fun j=>
          zeK (Q k j) ε (A.zaj k F)
            (A.zay k (A.zdX d a.1 a.2))
            (A.zay k (A.zf6 d hρ δ q u a.1 a.2)) τ 0
            (pI.symm x))):=by
      funext k x
      exact smul_add _ _ _
    rw [hT,A.zh9]
    have hp':A.zba (fun k x=>(A.zaY k x)^2 •
        RM.zcz τ (A.zab k (A.zdX d a.1 a.2))
          (A.zab k (A.zf6 d hρ δ q u a.1 a.2)) x)=
        A.zaL A.zap a.1 (fun y=>zaU
          (RM.zcz τ (zaB ((d a.1).phase a.2))
            (zcM ((d a.1).data a.2 |>.zcj hρ δ q (A.zaw a.1 u)))
            (pI y))):=by
      simpa only [zdX,zf6,zaB,zcM,
        Function.comp_def,pI.symm_apply_apply] using hp
    rw [hp']
    have hpoly':A.zAW Q F ε τ (A.zdX d a.1 a.2)
        (A.zf6 d hρ δ q u a.1 a.2)=
        A.zaL A.zap a.1 (fun y=>zaU
          (fun k=>zeK (Q a.1 k) ε (A.zaj a.1 F)
            ((d a.1).phase a.2)
            ((d a.1).data a.2 |>.zcj hρ δ q (A.zaw a.1 u)) τ 0 y)):=by
      simpa only [zdX,zf6,zaB,zcM,
        Function.comp_def,pI.symm_apply_apply] using hpoly
    change _ + A.zAW Q F ε τ _ _=_
    rw [hpoly',← A.zvJ]
    congr 1
    funext y
    simp only [Pi.add_apply,Z₀,pI.symm_apply_apply,map_add]
  have he:(fun k x=>(A.zaY k x)^2 •
      zhe (Q k) ε (A.zaj k F)
        (fun a:A.centers × Fin 3=>A.zay k (A.zdX d a.1 a.2))
        (fun a:A.centers × Fin 3=>A.zay k (A.zf6 d hρ δ q u a.1 a.2)) τ 0 x)=
        ∑ a:A.centers × Fin 3,T a:=by
    funext k x j
    simp only [T,zhe,RM.zfC,znK,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Finset.mul_sum,
      Finset.sum_add_distrib,mul_add]
    rfl
  have hz (i:A.centers):(d i).zf1 hρ δ q (A.zaw i u)=
      ∑ j:Fin 3,Z₀ (i,j):=by
    ext x k
    simp only [zcs.zf1,zhe,
      znK,RM.zfC,Z₀,hmap,Pi.add_apply,
      Finset.sum_apply,Finset.sum_add_distrib]
  unfold zr5
  rw [he,A.zPQ]
  simp_rw [ht]
  rw [Fintype.sum_prod_type]
  funext p
  simp only [zba,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [hz i]
  simp only [zaL,Finset.sum_apply,map_sum,Finset.smul_sum]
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
local instance ZZD:NormedAddCommGroup TF:=inferInstance
local instance ZZE:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance ZZC: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZV2
    {n:A.centers→ ℕ} {P:(i:A.centers)→ Fin 3→ Fin (n i)→ JP.Expression}
    (p: ∀ i,Fin 3→ zc7 (P i)) {ρ R:ℝ} (hρ:0 < ρ)
    (r:A.centers→ ℝ) (reference:A.centers→ SM.Base→ Tensor)
    (q m:ℕ) (C:ℝ) (hC:0≤ C):
    let N:=Finset.univ.sup (fun i:A.centers=>zau.za0 (P:=P i) q m)
    ∃ B:ℝ,1≤ B∧ ∀ {ε τ:ℝ} {s:ℝ≥0}
      (d: ∀ i,zcs (P i) ε τ s (r i) ρ R (reference i)),
      (∀ i,(d i).Fits (p i))→ 0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      0≤ ε→ (∀ i,τ/s+ε/τ^zaK (P i)≤ 1)→
      ∀ δ:ℝ,0≤ δ→ ∀ u: ∀ x:M,CT x,
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (u x))→
      (∀ i,zbx.zaW univ (reference i) (r i) (A.zaw i u))→
      A.TW s N C u→
      ∀ k i j,WE.WB univ s m (B*(δ*τ))
        (A.zab k (A.zf6 d hρ δ q u i j)):=by
  classical
  dsimp only
  let N:=Finset.univ.sup (fun i:A.centers=>zau.za0 (P:=P i) q m)
  choose D hD hread using fun i:A.centers=>A.zq6 i
    (zau.za0 (P:=P i) q m)
  let C':=fun i=>max 1 (D i*C)
  choose B hB hb using fun (i:A.centers) (j:Fin 3)=>
    Zh4 (R:=R) (p i j) hρ q m (C' i)
  choose E hE he using fun k i:A.centers=>
    A.zES (V:=Fin 4→ ℂ) k i m
  let Q:=fun a:A.centers × A.centers × Fin 3=>E a.1 a.2.1 * B a.2.1 a.2.2
  have hQ (a):0≤ Q a:=mul_nonneg (hE a.1 a.2.1) (zero_le_one.trans (hB a.2.1 a.2.2))
  have htotal:0≤ ∑ a,Q a:=Finset.sum_nonneg (fun a _=>hQ a)
  refine ⟨1+∑ a,Q a,by linarith,?_⟩
  intro ε τ s d hd hτ hs hτs hs1 hε hsmall δ hδ u hu hball hbu k i j
  have horder:zau.za0 (P:=P i) q m≤ N:=Finset.le_sup
    (f:=fun i:A.centers=>zau.za0 (P:=P i) q m) (Finset.mem_univ i)
  have hlocal:=(hread i u s C hs hs1 hC hu (fun k=>(hbu k).zaH horder)).mono_const
    (le_max_right 1 (D i*C))
  have hseed:=hb i j ((d i).data j) (hd i j) hτ hs hτs hs1 hε (hsmall i) δ hδ
    (A.zaw i u) (zero_le_one.trans (le_max_left _ _))
    (A.zkg i hu) (hball i) hlocal
  have hout:=he k i ((d i).data j |>.zcj hρ δ q (A.zaw i u)) s
    (B i j*(δ*τ)) hs hs1 (mul_nonneg (zero_le_one.trans (hB i j)) (mul_nonneg hδ hτ.le))
    (((d i).data j).zcj hρ δ q (A.zaw i u)).contDiff hseed
  have hplane:=zeF pI.symm
    (A.zcx k (A.zzJ d hρ δ q u i j)) hout
  change WE.WB univ s m (E k i*(B i j*(δ*τ)))
    (A.zab k (A.zf6 d hρ δ q u i j)) at hplane
  apply hplane.mono_const
  have ht:E k i*B i j≤ ∑ a,Q a:=
    Finset.single_le_sum (fun a _=>hQ a) (Finset.mem_univ (k,i,j))
  calc
    E k i*(B i j*(δ*τ))=(E k i*B i j)*(δ*τ):=by ring
    _≤ (1+∑ a,Q a)*(δ*τ):=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hδ hτ.le)
end SmoothingAtlas
end FS
end SR
end
section
open Set TopologicalSpace
open scoped ContDiff BigOperators NNReal
namespace SR
namespace zai
open JP JP.Perturbation zae WE
lemma ZKs {n:ℕ} {ι:Type*} [Fintype ι]
    (P:Fin 3→ Fin n→ Expression) (K:Compacts SM.Base)
    (L:ι→ Compacts JP.Base)
    (T:(i:ι)→ zah (F:=zbg) K→ₗ[ℝ]
      zah (F:=zbg) (zad (L i)))
    (hLK: ∀ i,(zad (L i):Set SM.Base) ⊆ K)
    (C D J I:ι→ ℕ→ ℝ) (hC: ∀ i m,0≤ C i m)
    (hJ: ∀ i m,1≤ J i m) (hI: ∀ i m,1≤ I i m)
    (S:ℕ→ ℝ) (hS: ∀ m,1≤ S m)
    (hT: ∀ (s:ℝ≥0),0 < (s:ℝ)→ s≤ 1→ ∀ m i A,
      zal (zad (L i)) s m (T i A)≤
        S m * zal K s m A)
    (hsum: ∀ A x,∑ i,T i A x=A x) (q:ℕ):
    ∃ Cv Ct:ℕ→ ℝ,(∀ m,0≤ Cv m)∧(∀ m,0≤ Ct m)∧
      ∀ (G:JP.Base→ JP.Space) (hG:ContDiff ℝ ∞ G)
        (φ:JP.Base→ ℝ) (τ ε:ℝ) (s:ℝ≥0),
        0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      0≤ ε→ τ/s+ε/τ^zaK P≤ 1→
      ∀ (c:(i:ι)→ zau P ε G hG φ (L i) τ s),
        (∀ i,(c i).C=C i)→ (∀ i,(c i).D=D i)→ (∀ i,(c i).J=J i)→
        (∀ i m j,1≤ j→ j≤ m→ ∀ x∈ (c i).e.target,
          ‖iteratedFDerivWithin ℝ j (c i).e.symm (c i).e.target x‖ ≤ I i m)→
      ∀ A:zah (F:=zbg) K,
      ∃ X:RM.RField 4,ContDiff ℝ ∞ X∧tsupport X ⊆ K∧
        (∀ m,SR.WE.WB univ τ m
          (Cv m * zal K s
            (zau.za0 (P:=P) q m) A) X)∧
        (∀ m,SR.WE.WB univ τ m
          ((τ / s + ε/τ^zaK P) ^ (q + 1) * Ct m * zal K s
            (zau.za0 (P:=P) q m) A)
          (zcU P ε G X +
            zav.displacement τ (zaB φ) A)):=by
  classical
  let b:ι→ ℕ→ ℝ:=fun i m=>
    zd6 m (I i m) (I i (m + 1)) * S m
  have hbn (i:ι) (m:ℕ):0≤ b i m:=
    mul_nonneg (zjc m (zero_le_one.trans (hI i m))
      (zero_le_one.trans (hI i (m + 1)))) (zero_le_one.trans (hS m))
  let V:ι→ ℕ→ ℝ:=fun i m=>
    zau.zBA P (C i) (D i) (J i) q m
  let R:ι→ ℕ→ ℝ:=fun i m=>
    zau.zBs P (C i) (D i) (J i) q m
  have hV (i:ι) (m:ℕ):0≤ V i m:=
    zau.ZfQ P (C i) (D i) (J i) (hC i)
      (fun m=>zero_le_one.trans (hJ i m)) q m
  have hR (i:ι) (m:ℕ):0≤ R i m:=
    zau.ZeB P (C i) (D i) (J i) (hC i)
      (fun m=>zero_le_one.trans (hJ i m)) q m
  let Cv:=fun m=> ∑ i,V i m * b i (zau.za0 (P:=P) q m)
  let Ct:=fun m=> ∑ i,R i m * b i (zau.za0 (P:=P) q m)
  refine ⟨Cv,Ct,?_,?_,?_⟩
  · intro m
    exact Finset.sum_nonneg (fun i _=>mul_nonneg (hV i m) (hbn i _))
  · intro m
    exact Finset.sum_nonneg (fun i _=>mul_nonneg (hR i m) (hbn i _))
  · intro G hG φ τ ε s hτ hs hτs hs1 hε hsmall c hc hd hj hi A
    obtain ⟨X,hX,hsp,hb,hr⟩:=zt3 P ε hG
      (fun _:ι=>φ) L c hτ hs hτs hs1 hε hsmall (fun i=>T i A) q
    have hn (i:ι) (m:ℕ):(c i).norm (T i A) m≤
        b i m * zal K s m A:=by
      have hbound:=(c i).zAp hs hs1 (I i) (hI i) (hi i) m
        (mul_nonneg (zero_le_one.trans (hS m)) (apply_nonneg _ _)) (T i A)
        ((zdl s m (T i A)).mono_const
          (hT s hs hs1 m i A))
      simpa only [b,mul_assoc] using hbound
    have hsz (i:ι) (m:ℕ):(c i).size (T i A) q m≤
        (V i m * b i (zau.za0 (P:=P) q m)) *
          zal K s (zau.za0 (P:=P) q m) A:=by
      rw [(c i).zxM,(c i).zGF (hc i) (hd i) (hj i)]
      exact (mul_le_mul_of_nonneg_left (hn i _) (hV i m)).trans_eq (mul_assoc _ _ _).symm
    have hres (i:ι) (m:ℕ):(c i).residual (T i A) q m≤
        (τ / s + ε/τ^zaK P) ^ (q + 1) * (R i m * b i (zau.za0 (P:=P) q m)) *
          zal K s (zau.za0 (P:=P) q m) A:=by
      rw [(c i).zxA,(c i).zGt (hc i) (hd i) (hj i)]
      calc
        _≤ ((τ / s + ε/τ^zaK P) ^ (q + 1) * R i m) *
            (b i (zau.za0 (P:=P) q m) *
              zal K s (zau.za0 (P:=P) q m) A):=
          mul_le_mul_of_nonneg_left (hn i _)
            (mul_nonneg (pow_nonneg (add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))) _) (hR i m))
        _=_:=by ring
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
        _≤ ∑ i,(V i m * b i (zau.za0 (P:=P) q m)) *
              zal K s (zau.za0 (P:=P) q m) A:=
          Finset.sum_le_sum (fun i _=>hsz i m)
        _=_:=(Finset.sum_mul _ _ _).symm
    · intro m
      have hbound:(∑ i,(c i).residual (T i A) q m)≤
          (τ / s + ε/τ^zaK P) ^ (q + 1) * Ct m *
            zal K s (zau.za0 (P:=P) q m) A:=by
        calc
          _≤ ∑ i,(τ / s + ε/τ^zaK P) ^ (q + 1) *
              (R i m * b i (zau.za0 (P:=P) q m)) *
              zal K s (zau.za0 (P:=P) q m) A:=
            Finset.sum_le_sum (fun i _=>hres i m)
          _=_:=by rw [← Finset.sum_mul,← Finset.mul_sum]
      simpa only [hdisp,Pi.add_def] using
        (hr m).mono_const hbound
end zai
end SR
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR
namespace zai
open JP JP.Perturbation WE RM zai
lemma zhX.zQd {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k j,(P k j).zam univ)
    {F:JP.Base→ JP.Space} (hF:ContDiff ℝ ∞ F)
    {φ:JP.Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    (g:zhX (F ∘ pI.symm) (zaB φ))
    (S:Compacts JP.Base) (hS:(zad S:Set SM.Base) ⊆ g.chart.source)
    {U₀:Set JP.Base} (hU₀:IsOpen U₀) (K₀:Compacts JP.Base)
    (hU₀K:U₀ ⊆ K₀) (hSU₀:(S:Set JP.Base) ⊆ U₀)
    :
    ∃ ρ₀:ℝ,0 < ρ₀∧ ∀ (H Pjet:ℕ→ ℝ),
      (∀ m,1≤ H m)→ (∀ m,0≤ Pjet m)→
      ∃ (Qjet:Set LowJet) (C D J I:ℕ→ ℝ),IsCompact Qjet∧
      (∀ m,0≤ C m)∧(∀ m,0≤ D m)∧
      (∀ m,1≤ J m)∧(∀ m,1≤ I m)∧
      ∀ (G:JP.Base→ JP.Space) (hG:ContDiff ℝ ∞ G) (C₀:ℝ),
      0≤ C₀→ C₀ < ρ₀→
      SR.WE.WB univ 1 2 C₀
        ((G ∘ pI.symm) - (F ∘ pI.symm))→
      ∀ s:ℝ≥0,0 < (s:ℝ)→ s≤ 1→
      (∀ m,WB g.chart.target s (m + 1) (H (m + 1))
        (zbY ((G ∘ pI.symm) ∘
          g.chart.symm)))→
      (∀ m j,j≤ m + 2→ WB U₀ 1 j
        (Pjet m / (s:ℝ) ^ (j - 2)) G)→
      ∀ τ ε:ℝ,0 < τ→ τ≤ s→ 0≤ ε→ ε≤ 1→
      MapsTo (lowJet G) U₀ Qjet∧
      ∃ c:zau P ε G hG φ S τ s,
        c.U=U₀∧c.O=univ∧c.e=g.chart∧
        c.C=C∧c.D=D∧c.J=J∧
        ∀ m j,1≤ j→ j≤ m→ ∀ x∈ c.e.target,
          ‖iteratedFDerivWithin ℝ j c.e.symm c.e.target x‖ ≤ I m:=by
  classical
  let e:=g.chart
  have hsm:=And.intro g.smooth g.smoothInverse
  obtain ⟨ρ₀,R,N,hρ₀,hR,_hN,hnear⟩:=
    g.zQc (hF.comp pI.symm.contDiff)
  choose J hJ hj using fun m=>zeX e.open_source isOpen_univ
    g.sourceCompact.isCompact g.sourceBound (subset_univ _) hsm.1.contDiffOn m
  choose I hI hi using fun m=>zeX e.open_target isOpen_univ
    g.targetCompact.isCompact g.targetBound (subset_univ _) hsm.2.contDiffOn (m + 1)
  have hJb (m j:ℕ) (_:1≤ j) (hjm:j≤ m)
      (x:SM.Base) (hx:x∈ e.source):
      ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ J m:=by
    simpa only [one_pow,one_mul] using hj m 1 zero_le_one le_rfl j hjm x hx
  have hIb (m j:ℕ) (_:1≤ j) (hjm:j≤ m + 1)
      (x:SM.Base) (hx:x∈ e.target):
      ‖iteratedFDerivWithin ℝ j e.symm e.target x‖ ≤ I m:=by
    simpa only [one_pow,one_mul] using hi m 1 zero_le_one le_rfl j hjm x hx
  have hφd (v:Fin 2):ContDiff ℝ ∞ (fun x=>fderiv ℝ φ x (cvV v)):=
    (hφ.fderiv_right (m:= ∞) (by simp)).clm_apply contDiff_const
  choose Fp hFp hf using fun m v=>zeX hU₀ isOpen_univ
    K₀.isCompact hU₀K (subset_univ _) (hφd v).contDiffOn (m + zat P)
  let Ph:ℕ→ ℝ:=fun m=> ∑ v:Fin 2,Fp m v
  have hPh (m:ℕ):0≤ Ph m:=
    Finset.sum_nonneg (fun v _=>zero_le_one.trans (hFp m v))
  refine ⟨ρ₀,hρ₀,?_⟩
  intro H Pjet hH hPjet
  choose B₀ hB₀ hb using fun m=>zts hU₀ K₀ hU₀K (m + zat P)
  let B:ℕ→ ℝ:=fun m=>B₀ m + Pjet (m + zat P)
  have hB (m:ℕ):1≤ B m:=
    (hB₀ m).trans (le_add_of_nonneg_right (hPjet _))
  obtain ⟨Qjet,hQjet,hQrange⟩:=zyD hU₀ K₀ hU₀K (hPjet 0)
  obtain ⟨D,hD,hd⟩:=zAF hU₀ isOpen_univ hQjet
    (subset_univ _) P hP S hSU₀ e hsm.1.contDiffOn hsm.2.contDiffOn hS
    B Ph J I hB hPh hJ hI hJb hIb
  let C:ℕ→ ℝ:=fun m=>((m + 1).factorial:ℝ) * R (m + 1) * H (m + 1) ^ (m + 1)
  have hC (m:ℕ):0≤ C m:=mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (hR _)))
    (pow_nonneg (zero_le_one.trans (hH _)) _)
  refine ⟨Qjet,C,D,J,I,hQjet,hC,hD,hJ,hI,?_⟩
  intro G hG C₀ hC₀ hCρ hclose s hs hs1 hjet hpref τ ε hτ hτs hε hε1
  have hGQ:MapsTo (lowJet G) U₀ Qjet:=by
    apply hQrange G hG
    simpa only [Nat.sub_self,pow_zero,div_one] using hpref 0 2 (by omega)
  have hGb (m:ℕ):WB U₀ s (m + zat P) (B m) (lowJet G):=
    hb m G hG s (Pjet (m + zat P)) hs hs1 (hPjet _) (hpref _)
  have hφb (m:ℕ) (v:Fin 2):WB U₀ s (m + zat P) (Ph m)
      (fun x=>fderiv ℝ φ x (cvV v)):=
    (hf m v s s.coe_nonneg hs1).mono_const (Finset.single_le_sum
      (fun w _=>zero_le_one.trans (hFp m w)) (Finset.mem_univ v))
  obtain ⟨hdom,hbounds⟩:=hnear (G ∘ pI.symm)
    (hG.comp pI.symm.contDiff) C₀ hC₀ hCρ hclose
  have hmap:ContDiff ℝ ∞ ((G ∘ pI.symm) ∘ e.symm):=
    (hG.comp pI.symm.contDiff).comp hsm.2
  let c:zau P ε G hG φ S τ s:={
    U:=U₀
    O:=univ
    openU:=hU₀
    openO:=isOpen_univ
    smoothP:=hP
    mapsG:=mapsTo_univ _ _
    supportU:=hSU₀
    smoothPhase:=hφ
    e:=e
    smoothForward:=hsm.1.contDiffOn
    smoothInverse:=hsm.2.contDiffOn
    supportChart:=hS
    phase:=fun x _=>g.phase x
    smoothMap:=hmap
    domain:=by simpa only [Function.comp_def] using hdom.zet hmap
    C:=C
    D:=D
    J:=J
    nonnegC:=hC
    nonnegD:=hD
    oneLEJ:=hJ
    coordinates:=hJb
    coefficients:=by
      intro m
      simpa only [C,Function.comp_def] using
        (hbounds (m + 1) s (H (m + 1)) hs (hH _) (hjet m)).1
    polynomial:=hd G φ hG hφ hGQ s τ ε hτ hs hτs hs1 hε hε1 hGb hφb
  }
  refine ⟨hGQ,c,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro m j hj hjm x hx
  exact hIb m j hj (hjm.trans (Nat.le_succ m)) x hx
end zai
end SR
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace SR
namespace zai
open JP JP.Perturbation WE zae RM zai
lemma zhX.ZV7 {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k j,(P k j).zam univ)
    {F:JP.Base→ JP.Space} (hF:ContDiff ℝ ∞ F)
    {φ:JP.Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    (e:zhX (F ∘ pI.symm) (zaB φ))
    (K:Compacts JP.Base) (hK:(zad K:Set SM.Base) ⊆ e.chart.source)
    {U:Set JP.Base} (hU:IsOpen U) (KU:Compacts JP.Base)
    (hUK:U ⊆ KU) (hKU:(K:Set JP.Base) ⊆ U):
    ∃ ρ:ℝ,0 < ρ∧ ∀ R:ℕ→ ℝ,(∀ m,0≤ R m)→
    ∃ C D J I:ℕ→ ℝ,(∀ m,0≤ C m)∧(∀ m,0≤ D m)∧
      (∀ m,1≤ J m)∧(∀ m,1≤ I m)∧
      ∀ (G:JP.Base→ JP.Space) (hG:ContDiff ℝ ∞ G) (B:ℝ),
      0≤ B→ B < ρ→ SR.WE.WB univ 1 2 B
        ((G ∘ pI.symm)-(F ∘ pI.symm))→
      ∀ (τ ε:ℝ) (s:ℝ≥0),0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      0≤ ε→ ε≤ 1→
      (∀ m j,j≤ m+2→ SR.WE.WB univ 1 j (R m/(s:ℝ)^(j-2))
        (G ∘ pI.symm))→
      ∃ c:zau P ε G hG φ K τ s,
        c.e=e.chart∧c.C=C∧c.D=D∧c.J=J∧
        ∀ m j,1≤ j→ j≤ m→ ∀ x∈ c.e.target,
          ‖iteratedFDerivWithin ℝ j c.e.symm c.e.target x‖ ≤ I m:=by
  obtain ⟨ρ,hρ,hall⟩:=e.zQd P hP hF hφ K hK hU KU hUK hKU
  refine ⟨ρ,hρ,?_⟩
  intro R hR
  choose E hE he using fun m=>zJg e.smoothInverse
    e.targetCompact e.chart.open_target e.targetBound m
  let H:=fun m=>1+E m*R m
  have hH (m):1≤ H m:=le_add_of_nonneg_right
    (mul_nonneg (zero_le_one.trans (hE m)) (hR m))
  obtain ⟨Q,C,D,J,I,_,hC,hD,hJ,hI,hsolve⟩:=hall H R hH hR
  refine ⟨C,D,J,I,hC,hD,hJ,hI,?_⟩
  intro G hG B hB hBρ hb τ ε s hτ hs hτs hs1 hε hε1 hp
  have hjet (m):WB e.chart.target s (m+1) (H (m+1))
      (zbY ((G ∘ pI.symm) ∘ e.chart.symm)):=by
    apply (he (m+1) (G ∘ pI.symm)
      (hG.comp pI.symm.contDiff) s (R (m+1)) hs hs1 (hR _) (hp _)).mono_const
    exact le_add_of_nonneg_left zero_le_one
  have hpref (m j) (hj:j≤ m+2):WB U 1 j (R m/(s:ℝ)^(j-2)) G:=by
    have hh:=zeF pI
      (hG.comp pI.symm.contDiff) (hp m j hj)
    have hcomp:(G ∘ pI.symm) ∘ pI=G:=by
      funext x
      simp only [Function.comp_apply,pI.symm_apply_apply]
    rw [hcomp] at hh
    exact hh.zcr hU
  obtain ⟨_,c,_,_,heq,hc,hd,hj,hi⟩:=
    hsolve G hG B hB hBρ hb s hs hs1 hjet hpref τ ε hτ hτs hε hε1
  exact ⟨c,heq,hc,hd,hj,hi⟩
end zai
end SR
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR
namespace zai
open JP JP.Perturbation zae WE
lemma zov.zQd {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k j,(P k j).zam univ)
    {F:JP.Base→ JP.Space} (hF:ContDiff ℝ ∞ F)
    {φ:JP.Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    {K:Compacts SM.Base} (a:zov F φ K)
    {U:Set JP.Base} (hU:IsOpen U) (KU:Compacts JP.Base)
    (hUK:U ⊆ KU) (hKU:(zmS K:Set JP.Base) ⊆ U):
    ∃ ρ:ℝ,0 < ρ∧ ∀ R:ℕ→ ℝ,(∀ m,0≤ R m)→
    ∃ C D J I:a.centers→ ℕ→ ℝ,
      (∀ i m,0≤ C i m)∧(∀ i m,0≤ D i m)∧
      (∀ i m,1≤ J i m)∧(∀ i m,1≤ I i m)∧
      ∀ (G:JP.Base→ JP.Space) (hG:ContDiff ℝ ∞ G) (B:ℝ),
      0≤ B→ B < ρ→ SR.WE.WB univ 1 2 B
        ((G ∘ pI.symm)-(F ∘ pI.symm))→
      ∀ (τ ε:ℝ) (s:ℝ≥0),0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      0≤ ε→ ε≤ 1→
      (∀ m j,j≤ m+2→ SR.WE.WB univ 1 j (R m/(s:ℝ)^(j-2))
        (G ∘ pI.symm))→
      ∃ c:(i:a.centers)→ zau P ε G hG φ (a.support i) τ s,
        (∀ i,(c i).C=C i)∧(∀ i,(c i).D=D i)∧(∀ i,(c i).J=J i)∧
        ∀ i m j,1≤ j→ j≤ m→ ∀ x∈ (c i).e.target,
          ‖iteratedFDerivWithin ℝ j (c i).e.symm (c i).e.target x‖ ≤ I i m:=by
  classical
  have hs (i:a.centers):(a.support i:Set JP.Base) ⊆ U:=by
    intro x hx
    apply hKU
    have hp:pI x∈ (K:Set SM.Base):=
      a.support_subset i ⟨x,hx,rfl⟩
    exact ⟨pI x,hp,pI.symm_apply_apply x⟩
  choose r hr hall using fun i=>(a.charts i).ZV7
    P hP hF hφ (a.support i) (a.ZgJ i) hU KU hUK (hs i)
  obtain ⟨ρ,hρ,_,hρr⟩:=zgo r hr
  refine ⟨ρ,hρ,?_⟩
  intro R hR
  choose C D J I hC hD hJ hI hsolve using fun i=>hall i R hR
  refine ⟨C,D,J,I,hC,hD,hJ,hI,?_⟩
  intro G hG B hB hBρ hb τ ε s hτ hs hτs hs1 hε hε1 hp
  choose c _ hc hd hj hi using fun i=>hsolve i G hG B hB (hBρ.trans_le (hρr i))
    hb τ ε s hτ hs hτs hs1 hε hε1 hp
  exact ⟨c,hc,hd,hj,hi⟩
end zai
end SR
end
section
open Set TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace SR
namespace zai
open JP JP.Perturbation zae WE
lemma ZV6 {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k j,(P k j).zam univ)
    {F:JP.Base→ JP.Space} (hF:ContDiff ℝ ∞ F)
    {φ:JP.Base→ ℝ} (hφ:ContDiff ℝ ∞ φ) (K:Compacts SM.Base)
    (hImm: ∀ x∈ (K:Set SM.Base),
      Function.Injective (fderiv ℝ (F ∘ pI.symm) x))
    (hgood: ∀ x∈ (K:Set SM.Base),
      Good (RM.zak (F ∘ pI.symm) x)
        (zaz (zaB φ) x))
    {U:Set JP.Base} (hU:IsOpen U) (KU:Compacts JP.Base)
    (hUK:U ⊆ KU) (hKU:(zmS K:Set JP.Base) ⊆ U):
    ∃ ρ:ℝ,0 < ρ∧ ∀ R:ℕ→ ℝ,(∀ m,0≤ R m)→ ∀ q:ℕ,
    ∃ Cv Ct:ℕ→ ℝ,(∀ m,0≤ Cv m)∧(∀ m,0≤ Ct m)∧
      ∀ (G:JP.Base→ JP.Space) (_hG:ContDiff ℝ ∞ G) (B:ℝ),
      0≤ B→ B < ρ→ SR.WE.WB univ 1 2 B
        ((G ∘ pI.symm)-(F ∘ pI.symm))→
      ∀ (τ ε:ℝ) (s:ℝ≥0),0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      0≤ ε→ ε≤ 1→ τ/s+ε/τ^zaK P≤ 1→
      (∀ m j,j≤ m+2→ SR.WE.WB univ 1 j (R m/(s:ℝ)^(j-2))
        (G ∘ pI.symm))→
      ∀ A:zah (F:=zbg) K,
      ∃ X:RM.RField 4,ContDiff ℝ ∞ X∧tsupport X ⊆ K∧
        (∀ m,SR.WE.WB univ τ m (Cv m * zal K s
          (zau.za0 (P:=P) q m) A) X)∧
        (∀ m,SR.WE.WB univ τ m ((τ/s+ε/τ^zaK P)^(q+1)*Ct m *
          zal K s (zau.za0 (P:=P) q m) A)
          (zcU P ε G X+zav.displacement τ (zaB φ) A)):=by
  classical
  obtain ⟨a⟩:=zWr hF hφ K hImm hgood
  obtain ⟨ρ,hρ,hall⟩:=a.zQd P hP hF hφ hU KU hUK hKU
  refine ⟨ρ,hρ,?_⟩
  intro R hR q
  obtain ⟨C,D,J,I,hC,_,hJ,hI,hsol⟩:=hall R hR
  obtain ⟨Cv,Ct,hCv,hCt,hcancel⟩:=ZKs P K
    a.support a.split a.support_subset C D J I hC hJ hI a.partition.zqV
    a.partition.zMP a.ZgA a.ZgB q
  refine ⟨Cv,Ct,hCv,hCt,?_⟩
  intro G hG B hB hBρ hb τ ε s hτ hs hτs hs1 hε hε1 hsmall hp A
  obtain ⟨c,hc,hd,hj,hi⟩:=hsol G hG B hB hBρ hb τ ε s hτ hs hτs hs1 hε hε1 hp
  exact hcancel G hG φ τ ε s hτ hs hτs hs1 hε hsmall c hc hd hj hi A
end zai
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open JP JP.Perturbation zae WE
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xts: ∀ p:M,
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
lemma Zld
    {ι:A.centers→ Type*} [∀ i,Fintype (ι i)]
    {n:A.centers→ ℕ} {nq:ℕ}
    (P: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression)
    (Q:A.centers→ Fin 3→ Fin nq→ Expression)
    (hQ: ∀ i k l,(Q i k l).zam univ)
    (hrepr:A.zow P Q)
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
    (φ:(i:A.centers)→ ι i→ JP.Base→ ℝ)
    (hφ: ∀ i j,ContDiff ℝ ∞ (φ i j))
    (K:(i:A.centers)→ ι i→ TopologicalSpace.Compacts JP.Base)
    (hK: ∀ i j,(zad (K i j):Set SM.Base) ⊆
      (zad (A.zan i):Set SM.Base))
    (hImm: ∀ i j p,p∈ (zad (K i j):Set SM.Base)→
      Function.Injective (fderiv ℝ (sC ∘ A.zab i F) p))
    (hgood: ∀ i j p,p∈ (zad (K i j):Set SM.Base)→
      zai.Good (RM.zak (sC ∘ A.zab i F) p)
        (zaz (zaB (φ i j)) p))
    (U:A.centers→ Set JP.Base) (hU: ∀ i,IsOpen (U i))
    (KU:A.centers→ TopologicalSpace.Compacts JP.Base)
    (hUK: ∀ i,U i ⊆ KU i) (hKU: ∀ i j,(K i j:Set JP.Base) ⊆ U i)
    : ∃ ρ:(i:A.centers)→ ι i→ ℝ,(∀ i j,0 < ρ i j)∧
      ∀ (R:A.centers→ ℕ→ ℝ),(∀ i m,0≤ R i m)→ ∀ q:ℕ,
      ∃ C D:(i:A.centers)→ ι i→ ℕ→ ℝ,
      (∀ i j m,0≤ C i j m)∧(∀ i j m,0≤ D i j m)∧
      ∀ (G:M→ Space) (_hG:ContMDiff pM sM ∞ G)
        (B:(i:A.centers)→ ι i→ ℝ),
        (∀ i j,0≤ B i j)→ (∀ i j,B i j < ρ i j)→
        (∀ i j,WE.WB univ 1 2 (B i j)
          ((sC ∘ A.zab i G) -
            (sC ∘ A.zab i F)))→
      ∀ (τ ε η:ℝ) (s:ℝ≥0),0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
        0≤ ε→ ε≤ 1→ 0≤ η→ η≤ 1→
        (∀ i,τ/s+ε/τ^zaK (Q i)≤ η)→
        (∀ i m l,l≤ m + 2→ WE.WB univ 1 l
          (R i m / (s:ℝ) ^ (l - 2)) (sC ∘ A.zab i G))→
      ∀ target: ∀ i j,zah (F:=zbg) (zad (K i j)),
      ∃ W:M→ RM.RVec 4,ContMDiff pM 𝓘(ℝ,RM.RVec 4) ∞ W∧
        (∀ m,A.WB τ m
          (∑ i:A.centers,∑ j,C i j m * zal (zad (K i j))
            s (zau.za0 (P:=Q i) q m) (target i j)) W)∧
        (∀ m,A.TW τ m
          (η ^ (q + 1) * ∑ i:A.centers,∑ j,D i j m *
            zal (zad (K i j)) s
              (zau.za0 (P:=Q i) q m) (target i j))
          (zbN G (sC.symm ∘ W) +
            A.zdP P ε G (sC.symm ∘ W) +
            A.zba (fun i x=> ∑ j,
              zav.displacement τ (zaB (φ i j)) (target i j) x))):=by
  classical
  have hlocal (i:A.centers) (j:ι i):=
    zai.ZV6 (Q i) (hQ i) (A.za3 i hF)
      (hφ i j) (zad (K i j))
      (by simpa only [A.zei] using hImm i j)
      (by simpa only [A.zei] using hgood i j)
      (hU i) (KU i) (hUK i) (by
        rintro x ⟨y,⟨z,hz,rfl⟩,rfl⟩
        simpa only [pI.symm_apply_apply] using hKU i j hz)
  choose ρ hρ hall using hlocal
  refine ⟨ρ,hρ,?_⟩
  intro R hR q
  choose Cv Ct hCv hCt solve using fun i j=>hall i j (R i) (hR i) q
  choose Dv hDv hv using fun m=>A.ztf (V:=RM.RVec 4) m
  choose Dt hDt ht using fun m=>A.zk3 m
  refine ⟨fun i j m=>Dv m * Cv i j m,fun i j m=>Dt m * Ct i j m,
    fun i j m=>mul_nonneg (hDv m) (hCv i j m),
    fun i j m=>mul_nonneg (hDt m) (hCt i j m),?_⟩
  intro G hG B hB hBρ hnear τ ε η s hτ hs hτs hs1 hε hε1 hη hη1 hsmall hprefix target
  choose X hX hsp hb hr using fun i j=>solve i j (A.zaj i G)
    (A.za3 i hG) (B i j) (hB i j) (hBρ i j)
    (by simpa only [A.zei] using hnear i j) τ ε s hτ hs hτs hs1 hε hε1 ((hsmall i).trans hη1)
    (by simpa only [A.zei] using hprefix i) (target i j)
  let Y:A.centers→ RM.RField 4:=fun i x=> ∑ j,X i j x
  have hY (i:A.centers):ContDiff ℝ ∞ (Y i):=
    ContDiff.sum (fun j _=>hX i j)
  have hYs (i:A.centers):tsupport (Y i) ⊆
      (zad (A.zan i):Set SM.Base):=by
    apply closure_minimal _ (zad (A.zan i)).isCompact.isClosed
    intro x hx
    by_contra hn
    apply hx
    apply Finset.sum_eq_zero
    intro j _
    exact image_eq_zero_of_notMem_tsupport (fun hxj=>hn (hK i j (hsp i j hxj)))
  let T:A.centers→ SM.Base→ Tensor:=fun i x=> ∑ j,
    zav.displacement τ (zaB (φ i j)) (target i j) x
  have hd (i:A.centers) (j:ι i):ContDiff ℝ ∞
      (zav.displacement τ (zaB (φ i j)) (target i j)):=
    contDiffOn_univ.mp (RM.zjq
      ((hφ i j).comp pI.symm.contDiff).contDiffOn
      (target i j).contDiff.contDiffOn τ)
  have hT (i:A.centers):ContDiff ℝ ∞ (T i):=ContDiff.sum (fun j _=>hd i j)
  let v:A.centers→ ℕ→ ℝ:=fun i m=> ∑ j,Cv i j m *
    zal (zad (K i j)) s
      (zau.za0 (P:=Q i) q m) (target i j)
  let t:A.centers→ ℕ→ ℝ:=fun i m=> ∑ j,Ct i j m *
    zal (zad (K i j)) s
      (zau.za0 (P:=Q i) q m) (target i j)
  have hvn (i:A.centers) (m:ℕ):0≤ v i m:=
    Finset.sum_nonneg (fun j _=>mul_nonneg (hCv i j m) (apply_nonneg _ _))
  have htn (i:A.centers) (m:ℕ):0≤ t i m:=
    Finset.sum_nonneg (fun j _=>mul_nonneg (hCt i j m) (apply_nonneg _ _))
  have hsize (i:A.centers) (m:ℕ):WE.WB univ τ m (v i m) (Y i):=
    WE.WB.finset_sum uniqueDiffOn_univ hτ.le Finset.univ _ _
      (fun j _=>(hX i j).contDiffOn) (fun j _=>hb i j m)
  have hlin (i:A.centers):
      zcU (Q i) ε (A.zaj i G) (Y i)=
        fun x=> ∑ j,zcU (Q i) ε (A.zaj i G) (X i j) x:=by
    exact ztK (Q i) ε (A.zaj i G)
        Finset.univ (X i) (hX i)
  have hres (i:A.centers) (m:ℕ):WE.WB univ τ m
      (η ^ (q + 1) * t i m)
      (zcU (Q i) ε (A.zaj i G) (Y i) + T i):=by
    have he:(zcU (Q i) ε (A.zaj i G) (Y i) + T i)=
        fun x=> ∑ j,(zcU (Q i) ε (A.zaj i G) (X i j) x +
            zav.displacement τ (zaB (φ i j)) (target i j) x):=by
      funext x
      rw [Pi.add_apply,hlin]
      exact Finset.sum_add_distrib.symm
    rw [he]
    have hsum:=WE.WB.finset_sum uniqueDiffOn_univ hτ.le Finset.univ
      (fun j=>η ^ (q + 1) * Ct i j m *
        zal (zad (K i j)) s
          (zau.za0 (P:=Q i) q m) (target i j))
      (fun j=>zcU (Q i) ε (A.zaj i G) (X i j) +
        zav.displacement τ (zaB (φ i j)) (target i j))
      (fun j _=>(ztJ isOpen_univ isOpen_univ (Q i) (hQ i)
        (A.za3 i hG) (fun _ _=>mem_univ _) (A.zan i)
        (subset_univ _) (hX i j) ((hsp i j).trans (hK i j)) ε).contDiffOn.add (hd i j).contDiffOn)
      (fun j _=>(hr i j m).mono_const (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
          (add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _)))
          (hsmall i) (q+1)) (hCt i j m)) (apply_nonneg _ _)))
    simpa only [t,Finset.mul_sum,mul_assoc,Pi.add_apply] using hsum
  refine ⟨A.zff Y,A.ztg Y hY,?_,?_⟩
  · intro m
    have hh:=hv m Y τ (∑ i,v i m) hτ (hτs.trans hs1)
      (Finset.sum_nonneg (fun i _=>hvn i m)) hY
      (fun i=>(hsize i m).mono_const
        (Finset.single_le_sum (fun k _=>hvn k m) (Finset.mem_univ i)))
    simpa only [v,Finset.mul_sum,mul_assoc] using hh
  · intro m
    have hηpow:0≤ η ^ (q + 1):=pow_nonneg hη _
    rw [hrepr G hG Y hY hYs ε,← A.zh9]
    have hh:=ht m (fun i=>zcU (Q i) ε (A.zaj i G) (Y i)+T i)
      τ (η^(q+1) * ∑ i,t i m) hτ (hτs.trans hs1)
      (mul_nonneg hηpow (Finset.sum_nonneg (fun i _=>htn i m)))
      (fun i=>(ztJ isOpen_univ isOpen_univ (Q i) (hQ i)
        (A.za3 i hG) (fun _ _=>mem_univ _) (A.zan i)
        (subset_univ _) (hY i) (hYs i) ε).add (hT i))
      (fun i=>(hres i m).mono_const (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun k _=>htn k m) (Finset.mem_univ i)) hηpow))
    have he:Dt m * (η^(q+1) * ∑ i,t i m)=
        η^(q+1) * ∑ i:A.centers,∑ j,(Dt m * Ct i j m) *
          zal (zad (K i j)) s
            (zau.za0 (P:=Q i) q m) (target i j):=by
      calc
        _=η^(q+1) * (Dt m * ∑ i,t i m):=by ring
        _=_:=by simp only [t,Finset.mul_sum,mul_assoc]
    rw [he] at hh
    exact hh
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open JP JP.Perturbation zae WE
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xo5: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zk9
    {ι:A.centers→ Type*} [∀ i,Fintype (ι i)]
    {n:A.centers→ ℕ} {nq:ℕ}
    (Pol: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression)
    (Q:A.centers→ Fin 3→ Fin nq→ Expression)
    (hQ: ∀ i k l,(Q i k l).zam univ)
    (hrepr:A.zow Pol Q)
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
    (φ:(i:A.centers)→ ι i→ JP.Base→ ℝ)
    (hφ: ∀ i j,ContDiff ℝ ∞ (φ i j))
    (K:(i:A.centers)→ ι i→ TopologicalSpace.Compacts JP.Base)
    (hK: ∀ i j,(zad (K i j):Set SM.Base) ⊆
      (zad (A.zan i):Set SM.Base))
    (hImm: ∀ i j p,p∈ (zad (K i j):Set SM.Base)→
      Function.Injective (fderiv ℝ (sC ∘ A.zab i F) p))
    (hgood: ∀ i j p,p∈ (zad (K i j):Set SM.Base)→
      zai.Good (RM.zak (sC ∘ A.zab i F) p)
        (zaz (zaB (φ i j)) p))
    (U:A.centers→ Set JP.Base) (hU: ∀ i,IsOpen (U i))
    (KU:A.centers→ TopologicalSpace.Compacts JP.Base)
    (hUK: ∀ i,U i ⊆ KU i) (hKU: ∀ i j,(K i j:Set JP.Base) ⊆ U i)
    : ∃ ρ:ℝ,0 < ρ∧ ∀ (P:ℕ→ ℝ),(∀ m,0≤ P m)→ ∀ q:ℕ,
    ∃ C D:(i:A.centers)→ ι i→ ℕ→ ℝ,
      (∀ i j m,0≤ C i j m)∧(∀ i j m,0≤ D i j m)∧
      ∀ (G:M→ Space) (_hG:ContMDiff pM sM ∞ G) (B:ℝ),
        0≤ B→ B < ρ→ A.WB 1 2 B (G-F)→
      ∀ (τ ε η:ℝ) (s:ℝ≥0),0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
        0≤ ε→ ε≤ 1→ 0≤ η→ η≤ 1→
        (∀ i,τ/s+ε/τ^zaK (Q i)≤ η)→
        (∀ m,A.za1 2 m s (P m) G)→
      ∀ target: ∀ i j,zah (F:=zbg) (zad (K i j)),
      ∃ W:M→ RM.RVec 4,ContMDiff pM 𝓘(ℝ,RM.RVec 4) ∞ W∧
        (∀ m,A.WB τ m
          (∑ i:A.centers,∑ j,C i j m * zal (zad (K i j))
            s (zau.za0 (P:=Q i) q m) (target i j)) W)∧
        (∀ m,A.TW τ m
          (η^(q+1) * ∑ i:A.centers,∑ j,D i j m *
            zal (zad (K i j)) s
              (zau.za0 (P:=Q i) q m) (target i j))
          (zbN G (sC.symm ∘ W) +
            A.zdP Pol ε G (sC.symm ∘ W) +
            A.zba (fun i x=> ∑ j,
              zav.displacement τ (zaB (φ i j)) (target i j) x))):=by
  classical
  choose E hE he using fun (i:A.centers) m=>A.zpx (V:=Space) i 2 m
  choose E₀ hE₀ he₀ using fun i:A.centers=>A.ziW (V:=Space) i 2
  let L:ℝ:=‖sC.toContinuousLinearMap‖
  obtain ⟨r,hr,hall⟩:=A.Zld Pol Q hQ hrepr F hF φ hφ K hK
    hImm hgood U hU KU hUK hKU
  have hL₀ (i):0≤ L*E₀ i:=mul_nonneg (norm_nonneg _) (hE₀ i)
  obtain ⟨ρ,hρ,_,hρr⟩:=zgo
    (fun a:(i:A.centers) × ι i=>r a.1 a.2/(1+L*E₀ a.1))
    (fun a=>div_pos (hr a.1 a.2) (by linarith [hL₀ a.1]))
  refine ⟨ρ,hρ,?_⟩
  intro P hP q
  let R:=fun i m=>L*E i m*P m
  have hR (i m):0≤ R i m:=mul_nonneg (mul_nonneg (norm_nonneg _) (hE i m)) (hP m)
  obtain ⟨C,D,hC,hD,hsolve⟩:=hall R hR q
  refine ⟨C,D,hC,hD,?_⟩
  intro G hG B hB hBρ hb τ ε η s hτ hs hτs hs1 hε hε1 hη hη1 hsmall hp target
  have hbnd (i j):L*E₀ i*B < r i j:=by
    have hh:=(lt_div_iff₀ (show 0 < 1+L*E₀ i by linarith [hL₀ i])).mp
      (hBρ.trans_le (hρr ⟨i,j⟩))
    nlinarith
  apply hsolve G hG (fun i _=>L*E₀ i*B)
    (fun i _=>mul_nonneg (hL₀ i) hB) hbnd _ τ ε η s hτ hs hτs hs1 hε hε1 hη hη1 hsmall _ target
  · intro i _
    have hh:=(he₀ i (G-F) 1 B zero_lt_one le_rfl hB (hG.sub hF) hb).linear
      uniqueDiffOn_univ zero_le_one (A.zbl i (hG.sub hF)).contDiffOn
      sC.toContinuousLinearMap
    simp only [ContinuousLinearEquiv.coe_coe] at hh
    change WE.WB univ 1 2 _
      (sC ∘ A.zab i (G-F)) at hh
    have hsub:sC ∘ A.zab i (G-F)=
        (sC ∘ A.zab i G) -
          (sC ∘ A.zab i F):=by
      rw [A.zor]
      funext x
      exact map_sub sC _ _
    rw [hsub] at hh
    simpa only [L,mul_assoc] using hh
  · intro i m j hj
    have hh:=(he i m G s (P m) hs hs1 (hP m) hG (hp m) j (by omega)).linear
      uniqueDiffOn_univ zero_le_one (A.zbl i hG).contDiffOn
      sC.toContinuousLinearMap
    simpa only [R,L,mul_assoc,mul_div_assoc,ContinuousLinearEquiv.coe_coe] using hh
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
lemma ZzT {m:ℕ}
    (Q:A.centers→ Fin 3→ Fin m→ Expression)
    (hQ: ∀ i k l,(Q i k l).zam univ)
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F) (ε τ:ℝ)
    (φ:ι→ M→ ℝ) (Z:ι→ M→ Fin 4→ ℂ)
    (hφ: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (φ a))
    (hZ: ∀ a,ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z a))
    (S:ι→ Set M) (hS: ∀ a,IsClosed (S a)) (hSZ: ∀ a,tsupport (Z a) ⊆ S a)
    (k:A.centers) (l:RM.zb4 ι):
    tsupport (A.zt9 Q hQ F hF ε τ φ Z hφ hZ k l) ⊆
      (zad (A.zcT S hS k l):Set SM.Base):=by
  intro x hx
  let V:=zry (Q k) ε (A.zaj k F)
    (fun a=>A.zay k (φ a)) (fun a=>A.zay k (Z a)) τ 0 l
  have hw:x∈ tsupport (fun y=>(A.zaY k y)^2):=
    tsupport_smul_subset_left (fun y=>(A.zaY k y)^2) V hx
  have hw':x∈ tsupport (A.zaY k):=by
    have hs:tsupport (fun y=>(A.zaY k y)^2) ⊆ tsupport (A.zaY k):=by
      simpa only [pow_two] using
        (tsupport_mul_subset_left (f:=A.zaY k) (g:=A.zaY k))
    exact hs hw
  have hkx:=(A.zer k).tsupport_subset hw'
  have hv:x∈ tsupport V:=tsupport_smul_subset_right (fun y=>(A.zaY k y)^2) V hx
  have hqq:x∈ RM.zpi (fun a=>tsupport (A.zab k (Z a))) l:=by
    have hadd:=tsupport_add
      (RM.zeD τ (fun a=>A.zab k (φ a))
        (fun a=>A.zab k (Z a)) l)
      (zoQ (Q k) ε (A.zaj k F)
        (fun a=>A.zay k (φ a)) (fun a=>A.zay k (Z a)) τ 0 l) hv
    rcases hadd with hm | hp
    · exact RM.zF3 τ _ _ (fun _=>Subset.rfl) l hm
    · have hc:=zs8
        (zA8 (Q k) ε (A.zaj k F)
          (fun a=>A.zay k (φ a)) (fun a=>A.zay k (Z a)) τ 0 l)
        pI.symm pI.symm.continuous hp
      have hh:=ZdE (Q k) ε (A.zaj k F)
        (fun a=>A.zay k (φ a)) (fun a=>A.zay k (Z a)) τ 0
        (fun a=>isClosed_tsupport (A.zay k (Z a))) (fun _=>Subset.rfl) l hc
      have hread (a) (ha:pI.symm x∈ tsupport (A.zay k (Z a))):
          x∈ tsupport (A.zab k (Z a)):=by
        have he:A.zab k (Z a) ∘ pI=A.zay k (Z a):=by
          funext y
          simp only [zab,Function.comp_apply,pI.symm_apply_apply]
        rw [← he] at ha
        have hv:=zs8 (A.zab k (Z a)) pI
          pI.continuous ha
        simpa only [Set.mem_preimage,pI.apply_symm_apply] using hv
      rcases l with a | ⟨a,b,c⟩
      · exact hread a hh
      · exact ⟨hread a hh.1,hread b hh.2⟩
  have hpx:(chart (k:M)).symm (pI.symm x)∈ zr6 S l:=by
    rcases l with a | ⟨a,b,c⟩
    · exact hSZ a (A.zvq k (Z a) hkx hqq)
    · exact ⟨hSZ a (A.zvq k (Z a) hkx hqq.1),
        hSZ b (A.zvq k (Z b) hkx hqq.2)⟩
  obtain ⟨y,⟨p,hp,rfl⟩,rfl⟩:=hkx
  have hpS:p∈ zr6 S l:=by
    simpa only [pI.symm_apply_apply,
      (chart (k:M)).left_inv (A.weight_support k hp)] using hpx
  exact ⟨chart (k:M) p,⟨p,⟨hp,hpS⟩,rfl⟩,rfl⟩
public def ZzQ {m:ℕ}
    (Q:A.centers→ Fin 3→ Fin m→ Expression)
    (hQ: ∀ i k l,(Q i k l).zam univ)
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F) (ε τ:ℝ)
    (φ:ι→ M→ ℝ) (Z:ι→ M→ Fin 4→ ℂ)
    (hφ: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (φ a))
    (hZ: ∀ a,ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z a))
    (S:ι→ Set M) (hS: ∀ a,IsClosed (S a)) (hSZ: ∀ a,tsupport (Z a) ⊆ S a)
    (k:A.centers) (l:RM.zb4 ι):
    zah (F:=zbg) (zad (A.zcT S hS k l)):=
  ContDiffMapSupportedIn.of_support_subset
    (A.zt9 Q hQ F hF ε τ φ Z hφ hZ k l).contDiff
    (subset_closure.trans
      (A.ZzT Q hQ F hF ε τ φ Z hφ hZ S hS hSZ k l))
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
lemma ZI1 {ι:Type*} [Fintype ι]
    (φ:ι→ M→ ℝ) (hφ: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (φ a)) (m:ℕ):
    ∃ P:ℝ,0≤ P∧ ∀ k a (s:ℝ),0≤ s→ s≤ 1→ ∀ v:Fin 2,
      WE.WB univ s m P
        (fun x=>fderiv ℝ (A.zay k (φ a)) x (cvV v)):=by
  classical
  choose C hC hc using fun (k:A.centers) (a:ι)=>zoH
    (A.zcx k (hφ a))
    (zjW (k:M) (A.outer_support k) (φ a)) (m+1)
  let P:= ∑ k:A.centers,∑ a:ι,C k a
  have hP:0≤ P:=Finset.sum_nonneg (fun k _=>Finset.sum_nonneg (fun a _=>hC k a))
  refine ⟨P,hP,?_⟩
  intro k a s hs hs1 v
  have hd:=(hc k a).directional isOpen_univ (by norm_num:(0:ℝ)<1)
    (A.zcx k (hφ a)).contDiffOn (cvV v)
  have hv:‖cvV v‖ =1:=by simp only [cvV,Pi.norm_single,norm_one]
  have hd':=hd.mono_const (show ‖cvV v‖*(C k a/1)≤ C k a by rw [hv]; simp)
  apply (hd'.zdg hs hs1).mono_const
  exact (Finset.single_le_sum (fun b _=>hC k b) (Finset.mem_univ a)).trans
    (Finset.single_le_sum (fun j _=>Finset.sum_nonneg (fun b _=>hC j b)) (Finset.mem_univ k))
end SmoothingAtlas
end FS
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace Perturbation
open WE zbi zeU
lemma ZML {n:ℕ} {U:Set Base} {O Q:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (P:Fin n→ Expression) (hP: ∀ l,(P l).zam O)
    (m:ℕ) (B F:ℝ) (hB:1≤ B) (hF:0≤ F):
    ∃ E:ℝ,0≤ E∧ ∀ (G:Base→ Space) (φ ψ:Base→ ℝ)
      (H K:Base→ Fin 4→ ℂ) (s τ ε C D:ℝ),
      0 < τ→ 0 < s→ τ≤ s→ s≤ 1→ 0≤ ε→ ε≤ 1→ 0 < C→ 0 < D→
      ContDiff ℝ ∞ G→ ContDiff ℝ ∞ φ→ ContDiff ℝ ∞ ψ→
      ContDiff ℝ ∞ H→ ContDiff ℝ ∞ K→
      Set.MapsTo (lowJet G) U Q→ WB U s (m + order P) B (lowJet G)→
      WB U s (m + order P) C H→ WB U s (m + order P) D K→
      (∀ v,WB U s (m + order P) F (fun p=>fderiv ℝ φ p (cvV v)))→
      (∀ v,WB U s (m + order P) F (fun p=>fderiv ℝ ψ p (cvV v)))→
      ∀ t∈ Set.Icc (0:ℝ) 1,
        WB U s m (E * ε * C * D / τ ^ loss P)
          (zgQ P ε G φ ψ H K τ t):=by
  obtain ⟨E,hE,he⟩:=zC2 hU hO hQ hQO P hP m B F hB hF
  refine ⟨E / 4,div_nonneg hE (by norm_num),?_⟩
  intro G φ ψ H K s τ ε C D hτ hs hτs hs1 hε hε1 hC hD hG hφ hψ hH hK hGQ hGb hHb hKb hφb hψb t ht
  have hpb: ∀ j v,WB U s (m + order P) F
      (fun p=>fderiv ℝ (zgs φ ψ j) p (cvV v)):=by
    intro j v
    fin_cases j
    · exact hφb v
    · exact hψb v
    · change WB U s (m + order P) F
        (fun p=>fderiv ℝ (fun _:Base=>(0:ℝ)) p (cvV v))
      simpa only [fderiv_fun_const,Pi.zero_apply,zero_apply] using
        (zdF U s (m + order P)).mono_const hF
  have hhb: ∀ j,WB U s (m + order P) (![C,D,1] j) (zg5 H K j):=by
    intro j
    fin_cases j
    · exact hHb
    · exact hKb
    · exact (zdF U s (m + order P)).mono_const zero_le_one
  have hh:=he G (zgs φ ψ) (zg5 H K) s τ ε ![C,D,1]
    hτ hs hτs hs1 hε hε1 (fun j=>by fin_cases j; exact hC; exact hD; norm_num)
    hG (zqx hφ hψ) (zqw hH hK) hGQ hGb hhb hpb t ht 1
  have hsm:ContDiffOn ℝ ∞ (fun p=>conjugated P ε G
      (zgs φ ψ) (zg5 H K) τ 1 (p,t)) U:=
    ContDiffOn.sum fun l _=>
      (zrB (hP l) hG (zqx hφ hψ)
        (zqw hH hK) hO (fun _ hp=>hQO (hGQ hp)) τ 1 t).const_smul _
  have hf:=hh.const_smul hU.uniqueDiffOn hsm (1 / 4:ℝ)
  convert hf using 1
  · simp only [Matrix.cons_val_zero,Matrix.cons_val_one,show (1:Fin 3)≤ 1 by decide,
      show ¬ (2:Fin 3)≤ 1 by decide,↓reduceIte,abs_of_pos (by norm_num:(0:ℝ) < 1 / 4)]
    ring
  · funext p
    simp only [zgQ,Complex.real_smul,Complex.ofReal_div,
      Complex.ofReal_one,Complex.ofReal_ofNat]
    ring
end Perturbation
end JP
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace Perturbation
open WE
lemma ZMw {n:ℕ} {ι:Type*}
    {U:Set Base} {O Q:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (P:Fin n→ Expression) (hP: ∀ l,(P l).zam O)
    (m:ℕ) (B F:ℝ) (hB:1≤ B) (hF:0≤ F):
    ∃ E:ℝ,0≤ E∧ ∀ (G:Base→ Space) (φ:ι→ Base→ ℝ)
      (H:ι→ Base→ Fin 4→ ℂ) (s τ ε C:ℝ),
      0 < τ→ 0 < s→ τ≤ s→ s≤ 1→ 0≤ ε→ ε≤ 1→ 0 < C→
      ContDiff ℝ ∞ G→ (∀ i,ContDiff ℝ ∞ (φ i))→ (∀ i,ContDiff ℝ ∞ (H i))→
      Set.MapsTo (lowJet G) U Q→ WB U s (m + order P) B (lowJet G)→
      (∀ i,WB U s (m + order P) C (H i))→
      (∀ i v,WB U s (m + order P) F
        (fun p=>fderiv ℝ (φ i) p (cvV v)))→
      ∀ (l:RM.zb4 ι),∀ t∈ Set.Icc (0:ℝ) 1,
        WB U s m (E * ε * C ^ 2 / τ ^ loss P)
          (zmc P ε G φ H τ t l):=by
  obtain ⟨E,hE,he⟩:=ZML hU hO hQ hQO P hP m B F hB hF
  refine ⟨E,hE,?_⟩
  intro G φ H s τ ε C hτ hs hτs hs1 hε hε1 hC hG hφ hH hGQ hGb hHb hφb l t ht
  have hneg (i:ι) (v:Fin 2):WB U s (m + order P) F
      (fun p=>fderiv ℝ (fun x=> -φ i x) p (cvV v)):=by
    have hh:=(hφb i v).neg hU.uniqueDiffOn
      (((hφ i).fderiv_right (m:= ∞) (by simp)).clm_apply contDiff_const).contDiffOn
    simpa only [fderiv_fun_neg,neg_apply] using hh
  rcases l with i | ⟨i,j,b⟩
  · simpa only [zmc,pow_two,mul_assoc] using
      he G (φ i) (φ i) (H i) (H i) s τ ε C C hτ hs hτs hs1 hε hε1 hC hC
        hG (hφ i) (hφ i) (hH i) (hH i) hGQ hGb (hHb i) (hHb i) (hφb i) (hφb i) t ht
  · cases b
    · simpa only [zmc,Bool.false_eq_true,↓reduceIte,pow_two,mul_assoc] using
        he G (φ i) (φ j) (H i) (H j) s τ ε C C hτ hs hτs hs1 hε hε1 hC hC
          hG (hφ i) (hφ j) (hH i) (hH j) hGQ hGb (hHb i) (hHb j) (hφb i) (hφb j) t ht
    · simpa only [zmc,↓reduceIte,pow_two,mul_assoc] using
        he G (φ i) (fun x=> -φ j x) (H i) (zfa (H j)) s τ ε C C hτ hs hτs hs1 hε hε1 hC hC
          hG (hφ i) (hφ j).neg (hH i) (zsZ (hH j)) hGQ hGb (hHb i)
          (zQy hU.uniqueDiffOn hs hC.le (hH j) (hHb j)) (hφb i) (hneg j) t ht
end Perturbation
end JP
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace Perturbation
open WE
lemma ZMy {n:ℕ} {ι:Type*}
    {U:Set Base} {O Q:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k l,(P k l).zam O)
    (m:ℕ) (B F:ℝ) (hB:1≤ B) (hF:0≤ F):
    ∃ E:ℝ,0≤ E∧ ∀ (G:Base→ Space) (φ:ι→ Base→ ℝ)
      (H:ι→ Base→ Fin 4→ ℂ) (s τ ε C:ℝ),
      0 < τ→ 0 < s→ τ≤ s→ s≤ 1→ 0≤ ε→ ε≤ 1→ 0 < C→
      ContDiff ℝ ∞ G→ (∀ i,ContDiff ℝ ∞ (φ i))→ (∀ i,ContDiff ℝ ∞ (H i))→
      Set.MapsTo (lowJet G) U Q→ WB U s (m + zat P) B (lowJet G)→
      (∀ i,WB U s (m + zat P) C (H i))→
      (∀ i v,WB U s (m + zat P) F
        (fun p=>fderiv ℝ (φ i) p (cvV v)))→
      ∀ (l:RM.zb4 ι),∀ t∈ Set.Icc (0:ℝ) 1,
        WB U s m (E * ε * C ^ 2 / τ ^ zaK P)
          (zA8 P ε G φ H τ t l):=by
  have hex (k:Fin 3):=ZMw (ι:=ι)
    hU hO hQ hQO (P k) (hP k) m B F hB hF
  choose E hE he using hex
  let E₀:= ∑ k,E k
  have hE₀:0≤ E₀:=Finset.sum_nonneg (fun k _=>hE k)
  refine ⟨E₀,hE₀,?_⟩
  intro G φ H s τ ε C hτ hs hτs hs1 hε hε1 hC hG hφ hH hGQ hGb hHb hφb l t ht
  apply WB.pi hU.uniqueDiffOn hs (by positivity)
  · intro k
    exact zF7 hO (hP k) hG hφ hH
      (fun _ hp=>hQO (hGQ hp)) ε τ t l
  · intro k
    have hord:order (P k)≤ zat P:=
      Finset.le_sup (f:=fun j=>order (P j)) (Finset.mem_univ k)
    have hloss:loss (P k)≤ zaK P:=
      Finset.le_sup (f:=fun j=>loss (P j)) (Finset.mem_univ k)
    have hb:=he k G φ H s τ ε C hτ hs hτs hs1 hε hε1 hC hG hφ hH hGQ
      (hGb.zaH (Nat.add_le_add_left hord m))
      (fun i=>(hHb i).zaH (Nat.add_le_add_left hord m))
      (fun i v=>(hφb i v).zaH (Nat.add_le_add_left hord m)) l t ht
    apply hb.mono_const
    calc
      _≤ E k * ε * C ^ 2 / τ ^ zaK P:=
        div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (hE k) hε) (sq_nonneg C)) (pow_pos hτ _)
          (pow_le_pow_of_le_one hτ.le (hτs.trans hs1) hloss)
      _≤ _:=by
        apply div_le_div_of_nonneg_right _ (pow_nonneg hτ.le _)
        gcongr
        exact Finset.single_le_sum (fun j _=>hE j) (Finset.mem_univ k)
end Perturbation
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
namespace Perturbation
open WE
lemma ZMX {δ τ s ε E A:ℝ} {r p:ℕ}
    (hδ:0 < δ) (hτ:0 < τ) (hs:0 < s) (hτ1:τ≤ 1)
    (hε:0≤ ε) (hE:0≤ E) (hA:0≤ A) (hp:r≤ p):
    E * ε * (A * (δ * τ)) ^ 2 / τ ^ r≤
      δ ^ 2 * (τ / s + ε / τ ^ p) * E * A ^ 2:=by
  have hh:=zMM hδ hτ hs hτ1 hε hE hA hA hp
  calc
    _=δ ^ 2 * (δ⁻¹ ^ 2 * (E * ε * (A * (δ * τ)) * (A * (δ * τ)) / τ ^ r)):=by
      field_simp [hδ.ne']
    _≤ δ ^ 2 * ((τ / s + ε / τ ^ p) * E * A * A):=
      mul_le_mul_of_nonneg_left hh (sq_nonneg δ)
    _=_:=by ring
lemma ZQk {n:ℕ} {ι:Type*}
    {U:Set Base} {O Q:Set LowJet}
    (hU:IsOpen U) (hO:IsOpen O) (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (P:Fin 3→ Fin n→ Expression) (hP: ∀ k l,(P k l).zam O)
    (m:ℕ) (B F:ℝ) (hB:1≤ B) (hF:0≤ F):
    ∃ E:ℝ,0≤ E∧ ∀ (G:Base→ Space) (φ:ι→ Base→ ℝ)
      (H:ι→ Base→ Fin 4→ ℂ) (s δ τ ε A:ℝ) (p:ℕ),
      0 < δ→ 0 < τ→ 0 < s→ τ≤ s→ s≤ 1→ 0≤ ε→ ε≤ 1→ 0 < A→
      zaK P≤ p→ ContDiff ℝ ∞ G→ (∀ i,ContDiff ℝ ∞ (φ i))→
      (∀ i,ContDiff ℝ ∞ (H i))→ Set.MapsTo (lowJet G) U Q→
      WB U s (m + zat P) B (lowJet G)→
      (∀ i,WB U s (m + zat P) (A * (δ * τ)) (H i))→
      (∀ i v,WB U s (m + zat P) F
        (fun x=>fderiv ℝ (φ i) x (cvV v)))→
      ∀ (l:RM.zb4 ι),∀ t∈ Set.Icc (0:ℝ) 1,
        WB U s m (δ ^ 2 * (τ / s + ε / τ ^ p) * E * A ^ 2)
          (zA8 P ε G φ H τ t l):=by
  obtain ⟨E,hE,he⟩:=ZMy (ι:=ι) hU hO hQ hQO P hP m B F hB hF
  refine ⟨E,hE,?_⟩
  intro G φ H s δ τ ε A p hδ hτ hs hτs hs1 hε hε1 hA hp hG hφ hH hGQ hGb hHb hφb l t ht
  exact (he G φ H s τ ε (A * (δ * τ)) hτ hs hτs hs1 hε hε1 (by positivity)
    hG hφ hH hGQ hGb hHb hφb l t ht).mono_const
      (ZMX hδ hτ hs (hτs.trans hs1) hε hE hA.le hp)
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
lemma ZzR {n:ℕ}
    (Q:A.centers→ Fin 3→ Fin n→ Expression)
    (hQ: ∀ i k l,(Q i k l).zam univ) (k:A.centers)
    {U:Set Base} (hU:IsOpen U) (hKU:(A.zan k:Set Base) ⊆ U)
    {K:Set LowJet} (hK:IsCompact K) (m:ℕ)
    (B F₀ A₀ P₀:ℝ) (hB:1≤ B) (hF₀:0≤ F₀) (hA₀:0 < A₀) (hP₀:0≤ P₀):
    ∃ E:ℝ,0≤ E∧ ∀ (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
      (φ:ι→ M→ ℝ) (Z:ι→ M→ Fin 4→ ℂ)
      (hφ: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (φ a))
      (hZ: ∀ a,ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z a))
      (s δ τ ε:ℝ),0 < δ→ 0 < τ→ 0 < s→ τ≤ s→ s≤ 1→
      0≤ ε→ ε≤ 1→ τ/s+ε/τ^zaK (Q k)≤ 1→
      MapsTo (lowJet (A.zaj k F)) U K→
      WE.WB U s (m+zat (Q k)) B (lowJet (A.zaj k F))→
      (∀ a,WE.WB univ s (m+zat (Q k)+1)
        (A₀*(δ*τ)) (A.zay k (Z a)))→
      (∀ a v,WE.WB U s (m+zat (Q k)) F₀
        (fun x=>fderiv ℝ (A.zay k (φ a)) x (cvV v)))→
      (∀ a v,‖v‖ ≤ 1→ WE.WB univ s m P₀
        (SM.zaa v (A.zab k (φ a))))→
      ∀ l:RM.zb4 ι,WE.WB univ s m (E*δ^2)
        (A.zt9 Q hQ F hF ε τ φ Z hφ hZ k l):=by
  obtain ⟨M,hM,hm⟩:=A.zLs (ι:=ι) k m A₀ P₀
  obtain ⟨D,hD,hd⟩:=A.zAU k m
  obtain ⟨E,hE,he⟩:=ZQk (ι:=ι)
    hU isOpen_univ hK (subset_univ _) (Q k) (hQ k) m B F₀ hB hF₀
  let C:=2^m*D*(E*A₀^2)
  have hC:0≤ C:=by dsimp [C]; positivity
  refine ⟨M+C,add_nonneg hM hC,?_⟩
  intro F hF φ Z hφ hZ s δ τ ε hδ hτ hs hτs hs1 hε hε1 hsmall hjet hb hZb hφb hφm l
  have hpoly:=he (A.zaj k F) (fun a=>A.zay k (φ a))
    (fun a=>A.zay k (Z a)) s δ τ ε A₀ (zaK (Q k))
    hδ hτ hs hτs hs1 hε hε1 hA₀ le_rfl (A.za3 k hF)
    (fun a=>A.zcx k (hφ a)) (fun a=>A.zcx k (hZ a))
    hjet hb (fun a=>((hZb a).zaH (by omega)).zcr hU) hφb l 0 (by simp)
  have hpoly':=hpoly.mono_const
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsmall (sq_nonneg δ)) hE) (sq_nonneg A₀))
  simp only [mul_one] at hpoly'
  have hsm:ContDiff ℝ ∞ (zA8 (Q k) ε (A.zaj k F)
      (fun a=>A.zay k (φ a)) (fun a=>A.zay k (Z a)) τ 0 l):=by
    apply contDiff_pi.mpr
    intro j
    exact contDiffOn_univ.mp (zF7 isOpen_univ (hQ k j)
      (A.za3 k hF) (fun a=>A.zcx k (hφ a))
      (fun a=>A.zcx k (hZ a)) (fun _ _=>mem_univ _) ε τ 0 l)
  let V:=pI.symm ⁻¹' U
  have hV:IsOpen V:=hU.preimage pI.symm.continuous
  have hpc:=zyh pI.symm hU hsm hpoly'
  have hcs:ContDiff ℝ ∞ (zoQ (Q k) ε (A.zaj k F)
      (fun a=>A.zay k (φ a)) (fun a=>A.zay k (Z a)) τ 0 l):=
    hsm.comp pI.symm.contDiff
  let T:=fun x=>(A.zaY k x)^2 •
    zoQ (Q k) ε (A.zaj k F)
      (fun a=>A.zay k (φ a)) (fun a=>A.zay k (Z a)) τ 0 l x
  have hT:ContDiff ℝ ∞ T:=((A.zjy k).pow 2).smul hcs
  have hprod:=((hd s hs hs1).zcr hV).smul_real hV.uniqueDiffOn hs.le hD
    (by positivity:0≤ δ^2*E*A₀^2) ((A.zjy k).pow 2).contDiffOn hcs.contDiffOn hpc
  have hsp:tsupport T ⊆ V:=by
    intro x hx
    have hw:=tsupport_smul_subset_left (fun x=>(A.zaY k x)^2) _ hx
    have hw':x∈ tsupport (A.zaY k):=by
      apply (show tsupport (fun x=>(A.zaY k x)^2) ⊆ tsupport (A.zaY k) from ?_) hw
      simpa only [pow_two] using (tsupport_mul_subset_left (f:=A.zaY k) (g:=A.zaY k))
    obtain ⟨y,hy,heq⟩:=(A.zer k).tsupport_subset hw'
    change pI.symm x∈ U
    rw [← heq,pI.symm_apply_apply]
    exact hKU hy
  have hpg:WE.WB univ s m (C*δ^2) T:=by
    have hh:=hprod.zeO hV hsp (by positivity)
    convert hh using 1
    dsimp [C]
    ring
  have hmetric:=hm τ s δ φ Z hφ hZ hτ hs hτs hs1 hδ.le hA₀.le hP₀
    (fun a=>zeF pI.symm
      (A.zcx k (hZ a)) ((hZb a).zaH (by omega))) hφm l
  have hms:=(A.zn0 τ φ Z hφ hZ k l).contDiff
  have hadd:=hmetric.add uniqueDiffOn_univ hs.le hms.contDiffOn hT.contDiffOn hpg
  have heq:A.zt9 Q hQ F hF ε τ φ Z hφ hZ k l=
      (fun x=>A.zn0 τ φ Z hφ hZ k l x+T x):=by
    funext x
    exact smul_add ((A.zaY k x)^2)
      (RM.zeD τ (fun a=>A.zab k (φ a))
        (fun a=>A.zab k (Z a)) l x)
      (zoQ (Q k) ε (A.zaj k F)
        (fun a=>A.zay k (φ a)) (fun a=>A.zay k (Z a)) τ 0 l x)
  rw [heq]
  convert hadd using 1
  ring
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology NNReal BigOperators
namespace SR
namespace FS
open JP JP.Perturbation zae
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zlh {n:ℕ} {ι:Type*} [Fintype ι] [DecidableEq ι]
    (Q:A.centers→ Fin 3→ Fin n→ Expression)
    (hQ: ∀ i k l,(Q i k l).zam univ)
    (φ:ι→ M→ ℝ) (hφ: ∀ a,ContMDiff pM 𝓘(ℝ) ∞ (φ a))
    (U:A.centers→ Set JP.Base) (hU: ∀ i,IsOpen (U i))
    (KU:A.centers→ TopologicalSpace.Compacts JP.Base) (hUK: ∀ i,U i ⊆ KU i)
    (hweight: ∀ i,(A.zan i:Set JP.Base) ⊆ U i)
    (R a:ℕ→ ℝ) (hR: ∀ m,0≤ R m) (ha: ∀ m,0≤ a m):
    ∃ E:A.centers→ ℕ→ ℝ,(∀ i m,0≤ E i m)∧
      ∀ (G:M→ Space) (hG:ContMDiff pM sM ∞ G)
        (Z:ι→ M→ Fin 4→ ℂ) (hZ: ∀ b,ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z b))
        (s:ℝ≥0) (δ τ ε:ℝ),0 < δ→ 0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      0≤ ε→ ε≤ 1→ (∀ i,τ/s+ε/τ^zaK (Q i)≤ 1)→
      (∀ m,A.za1 2 m s (R m) G)→
      (∀ i b m,WE.WB univ s m (a m*(δ*τ)) (A.zab i (Z b)))→
      ∀ i m l,WE.WB univ s m (E i m*δ^2)
        (A.zt9 Q hQ G hG ε τ φ Z hφ hZ i l):=by
  classical
  obtain ⟨K,B,hK,hB,hjet⟩:=A.zCz U hU KU hUK R hR
  choose Fp hFp hfp using fun m=>A.ZI1 φ hφ m
  choose Mp hMp hmp using fun m=>A.Zcz φ hφ m
  let Ap:=fun i m=>1+a (m+zat (Q i)+1)
  have hAp (i m):0 < Ap i m:=by dsimp [Ap]; linarith [ha (m+zat (Q i)+1)]
  choose E hE he using fun i m=>A.ZzR Q hQ i
    (hU i) (hweight i) (hK i) m (B i (m+zat (Q i)))
    (Fp (m+zat (Q i))) (Ap i m) (Mp m)
    (hB i _) (hFp _) (hAp i m) (hMp m)
  refine ⟨E,hE,?_⟩
  intro G hG Z hZ s δ τ ε hδ hτ hs hτs hs1 hε hε1 hsmall hr hz i m l
  obtain ⟨hmap,hbound⟩:=hjet G hG s hs hs1 hr
  apply he i m G hG φ Z hφ hZ s δ τ ε hδ hτ hs hτs hs1 hε hε1 (hsmall i)
    (hmap i) (hbound i _) _ _ _ l
  · intro b
    have hh:=zeF pI
      (A.zbl i (hZ b)) (hz i b (m+zat (Q i)+1))
    have heq:A.zab i (Z b) ∘ pI=A.zay i (Z b):=by
      funext x
      simp only [zab,Function.comp_apply,pI.symm_apply_apply]
    rw [heq] at hh
    apply hh.mono_const
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (mul_nonneg hδ.le hτ.le)
  · intro b v
    exact (hfp (m+zat (Q i)) i b s s.coe_nonneg hs1 v).zcr (hU i)
  · intro b v hv
    exact hmp m i b s s.coe_nonneg hs1 v hv
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open JP JP.Perturbation zae WE
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xpj: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xpn (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M) {ι:Type*} [Fintype ι] [DecidableEq ι]
lemma ZBH
    {n:A.centers→ ℕ} {nq:ℕ}
    (Pol: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression)
    (Q:A.centers→ Fin 3→ Fin nq→ Expression)
    (hQ: ∀ i k l,(Q i k l).zam univ)
    (hquad:A.zk6 Pol Q)
    (hlin:A.zow Pol Q)
    (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
    (φ:ι→ M→ ℝ) (hφ: ∀ i,ContMDiff pM 𝓘(ℝ) ∞ (φ i))
    (S:ι→ Set M) (hS: ∀ i,IsClosed (S i))
    (hImm: ∀ k l x,x∈ (zad (A.zcT S hS k l):Set SM.Base)→
      Function.Injective (fderiv ℝ (sC ∘ A.zab k F) x))
    (hgood: ∀ k l x,x∈ (zad (A.zcT S hS k l):Set SM.Base)→
      zai.Good (RM.zak (sC ∘ A.zab k F) x)
        (zaz (zaB (A.zc8 φ k l)) x))
    (U:A.centers→ Set JP.Base) (hU: ∀ i,IsOpen (U i))
    (KU:A.centers→ TopologicalSpace.Compacts JP.Base)
    (hUK: ∀ i,U i ⊆ KU i)
    (hweight: ∀ i,(A.zan i:Set JP.Base) ⊆ U i)
    : ∃ ρ:ℝ,0 < ρ∧ ∀ (P a:ℕ→ ℝ),
      (∀ m,0≤ P m)→ (∀ m,0≤ a m)→ ∀ q:ℕ,
    ∃ Cv Ct:ℕ→ ℝ,(∀ m,0≤ Cv m)∧(∀ m,0≤ Ct m)∧
      ∀ (G:M→ Space),ContMDiff pM sM ∞ G→ ∀ B:ℝ,
        0≤ B→ B < ρ→ A.WB 1 2 B (G-F)→
      ∀ (τ δ ε η:ℝ) (s:ℝ≥0),0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→ 0 < δ→
        0≤ ε→ ε≤ 1→ 0≤ η→ η≤ 1→ (∀ i,τ/s+ε/τ^zaK (Q i)≤ η)→
        (∀ m,A.za1 2 m s (P m) G)→
      ∀ (Z:ι→ M→ Fin 4→ ℂ) (_hZ: ∀ i,ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z i)),
        (∀ i,tsupport (Z i) ⊆ S i)→
        (∀ k i m,WE.WB univ s (m+1) (a m*(δ*τ)) (A.zab k (Z i)))→
      ∃ W:M→ RM.RVec 4,ContMDiff pM 𝓘(ℝ,RM.RVec 4) ∞ W∧
        (∀ m,A.WB τ m (δ^2*Cv m) W)∧
        (∀ m,A.TW τ m (δ^2*η^(q+1)*Ct m)
          (zbN G (sC.symm ∘ W) +
            A.zdP Pol ε G (sC.symm ∘ W) +
            (zaA (sC.symm ∘ ∑ b,zdh τ (φ b) (Z b))+
              A.zdq Pol ε G
                (sC.symm ∘ ∑ b,zdh τ (φ b) (Z b)) -
              A.zr5 Q G ε τ φ Z))):=by
  classical
  obtain ⟨ρ,hρ,hall⟩:=A.Zk9 Pol Q hQ hlin F hF
    (A.zc8 φ) (A.zLr φ hφ)
    (A.zcT S hS)
    (fun k l=>Set.image_mono (A.zph S hS k l))
    hImm hgood U hU KU hUK
    (fun k l=>(A.zph S hS k l).trans (hweight k))
  refine ⟨ρ,hρ,?_⟩
  intro P a hP ha q
  obtain ⟨T,hT,ht⟩:=A.Zlh Q hQ φ hφ U hU KU hUK hweight P a hP ha
  obtain ⟨C,D,hC,hD,hcancel⟩:=hall P hP q
  let N:=fun k=>zau.za0 (P:=Q k) q
  let Cv:=fun m=> ∑ k:A.centers,∑ l,C k l m*T k (N k m)
  let Ct:=fun m=> ∑ k:A.centers,∑ l,D k l m*T k (N k m)
  have hCv (m):0≤ Cv m:=Finset.sum_nonneg fun k _=>
    Finset.sum_nonneg fun l _=>mul_nonneg (hC k l m) (hT k (N k m))
  have hCt (m):0≤ Ct m:=Finset.sum_nonneg fun k _=>
    Finset.sum_nonneg fun l _=>mul_nonneg (hD k l m) (hT k (N k m))
  refine ⟨Cv,Ct,hCv,hCt,?_⟩
  intro G hG B hB hBρ hb τ δ ε η s hτ hs hτs hs1 hδ hε hε1 hη hη1 hsmall hp Z hZ hSZ hz
  let target:=A.ZzQ Q hQ G hG ε τ φ Z hφ hZ S hS hSZ
  have htarget (k l m):zal
      (zad (A.zcT S hS k l)) s m (target k l)≤ T k m*δ^2:=by
    apply zdL hs (mul_nonneg (hT k m) (sq_nonneg δ))
    exact ht G hG Z hZ s δ τ ε hδ hτ hs hτs hs1 hε hε1
      (fun i=>(hsmall i).trans hη1) hp (fun i b m=>(hz i b m).zaH (Nat.le_succ m)) k m l
  obtain ⟨W,hW,hsize,hres⟩:=hcancel G hG B hB hBρ hb τ ε η s hτ hs hτs hs1 hε hε1 hη hη1 hsmall hp target
  have hsum (E:(k:A.centers)→ RM.zb4 ι→ ℝ)
      (hE: ∀ k l,0≤ E k l) (m:ℕ):
      (∑ k:A.centers,∑ l,E k l*zal
        (zad (A.zcT S hS k l)) s (N k m) (target k l))≤
      δ^2*∑ k:A.centers,∑ l,E k l*T k (N k m):=by
    calc
      _≤ ∑ k:A.centers,∑ l,E k l*(T k (N k m)*δ^2):=
        Finset.sum_le_sum fun k _=>Finset.sum_le_sum fun l _=>
          mul_le_mul_of_nonneg_left (htarget k l (N k m)) (hE k l)
      _=_:=by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro l _
        ring
  refine ⟨W,hW,?_,?_⟩
  · intro m k
    exact (hsize m k).mono_const (hsum (fun k l=>C k l m) (fun k l=>hC k l m) m)
  · intro m k
    have hh:=(hres m k).mono_const
      (mul_le_mul_of_nonneg_left (hsum (fun k l=>D k l m) (fun k l=>hD k l m) m)
        (pow_nonneg hη _))
    have he:η^(q+1)*(δ^2*Ct m)=δ^2*η^(q+1)*Ct m:=by ring
    rw [he] at hh
    have hsplit:zaA (sC.symm ∘ ∑ b,zdh τ (φ b) (Z b))+
        A.zdq Pol ε G (sC.symm ∘ ∑ b,zdh τ (φ b) (Z b)) -
        A.zr5 Q G ε τ φ Z=
        A.zba (fun k x=> ∑ l:RM.zb4 ι,
          zav.displacement τ (zaB (A.zc8 φ k l))
            (target k l) x):=by
      rw [A.Zz2 Pol Q hQ hquad G hG ε τ φ Z hφ hZ]
      exact add_sub_cancel_left _ _
    rw [hsplit]
    exact hh
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace SR
namespace FS
open JP JP.Perturbation zae WE
local instance Xpf:NormedAddCommGroup TF:=inferInstance
local instance Xpg:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xpd: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xpe: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZBI
    {n:A.centers→ ℕ} {nq:ℕ}
    (Pol: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression)
    (Q:A.centers→ Fin 3→ Fin nq→ Expression)
    (hQ: ∀ i k l,(Q i k l).zam univ)
    (hquad:A.zk6 Pol Q)
    (hlin:A.zow Pol Q)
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
    (U:A.centers→ Set JP.Base) (hU: ∀ i,IsOpen (U i))
    (KU:A.centers→ TopologicalSpace.Compacts JP.Base) (hUK: ∀ i,U i ⊆ KU i)
    (hweight: ∀ i,(A.zan i:Set JP.Base) ⊆ U i)
    : ∃ ρ₀:ℝ,0 < ρ₀∧
      ∀ (p: ∀ i,Fin 3→ zc7 (Q i)) {ρ R:ℝ} (hρ:0 < ρ),
      ∀ (r:A.centers→ ℝ) (reference:A.centers→ SM.Base→ Tensor)
      (D:ℕ→ ℝ) (_hD: ∀ m,0≤ D m)
    (C:ℕ→ ℝ) (_hC: ∀ m,0≤ C m) (q:ℕ),
    ∃ Cv Ct:ℕ→ ℝ,
      (∀ m,0≤ Cv m)∧(∀ m,0≤ Ct m)∧
      ∀ (G:M→ Space),ContMDiff pM sM ∞ G→ ∀ B:ℝ,
        0≤ B→ B < ρ₀→ A.WB 1 2 B (G-F)→
      ∀ {ε τ:ℝ} {s:ℝ≥0}
      (d: ∀ i,zcs (Q i) ε τ s (r i) ρ R (reference i)),
      (∀ i,(d i).Fits (p i))→ (∀ a:A.centers × Fin 3,A.zdX d a.1 a.2=φ a)→
      (∀ i,(d i).G=A.zaj i G)→
      0 < τ→ 0 < (s:ℝ)→ τ≤ s→ s≤ 1→
      0≤ ε→ ε≤ 1→ ∀ η:ℝ,0≤ η→ η≤ 1→
      (∀ i,τ/s+ε/τ^zaK (Q i)≤ η)→
      (∀ m,A.za1 2 m s (D m) G)→
      (∀ i j,(zad ((d i).support j):Set SM.Base) ⊆
        (zad (A.zan i):Set SM.Base))→
      ∀ δ:ℝ,0 < δ→ ∀ u: ∀ x:M,CT x,
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (u x))→
      (∀ i,zbx.zaW univ (reference i) (r i) (A.zaw i u))→
      (∀ m,A.TW s m (C m) u)→
      ∃ W:M→ RM.RVec 4,ContMDiff pM 𝓘(ℝ,RM.RVec 4) ∞ W∧
        (∀ m,A.WB τ m (δ^2 * Cv m) W)∧
        (∀ m,A.TW τ m (δ^2 * η^(q+1) * Ct m)
          (zbN G (sC.symm ∘ W) +
            A.zdP Pol ε G (sC.symm ∘ W) +
            (zaA (sC.symm ∘ A.zid d hρ δ q u) +
              A.zdq Pol ε G (sC.symm ∘ A.zid d hρ δ q u) -
              A.zba (fun i=>(d i).zf1 hρ δ q (A.zaw i u))))):=by
  classical
  obtain ⟨ρ₀,hρ₀,hall⟩:=A.ZBH Pol Q hQ hquad hlin F hF φ hφ
    (fun a:A.centers × Fin 3=>tsupport (A.weight a.1))
    (fun a=>isClosed_tsupport (A.weight a.1)) hImm hgood U hU KU hUK hweight
  refine ⟨ρ₀,hρ₀,?_⟩
  intro p ρ R hρ r reference D hD C hC q
  let N:=fun m=>Finset.univ.sup
    (fun i:A.centers=>zau.za0 (P:=Q i) q (m+1))
  choose a ha hamp using fun m=>
    A.ZV2 p hρ r reference q (m+1) (C (N m)) (hC (N m))
  obtain ⟨Cv,Ct,hCv,hCt,hcorr⟩:=hall D a hD
    (fun m=>zero_le_one.trans (ha m)) q
  refine ⟨Cv,Ct,hCv,hCt,?_⟩
  intro G hG B hB hBρ hb ε τ s d hfit hphase hdG hτ hs hτs hs1 hε hε1 η hη hη1 hsmall hd hK δ hδ u hu hball hbu
  let Z:=fun a:A.centers × Fin 3=>A.zf6 d hρ δ q u a.1 a.2
  have hZ (a):ContMDiff pM 𝓘(ℝ,Fin 4→ ℂ) ∞ (Z a):=
    A.zzJ d hρ δ q u a.1 a.2
  have hsp (a):tsupport (Z a) ⊆ tsupport (A.weight a.1):=
    A.zXB d hρ δ q u hK a.1 a.2
  have hreads (k a₀ m):WE.WB univ s (m+1)
      (a m*(δ*τ)) (A.zab k (Z a₀)):=
    hamp m d hfit hτ hs hτs hs1 hε (fun i=>(hsmall i).trans hη1) δ hδ.le u hu hball (hbu (N m)) k a₀.1 a₀.2
  obtain ⟨W,hW,hsize,hres⟩:=hcorr G hG B hB hBρ hb τ δ ε η s hτ hs hτs hs1 hδ hε hε1 hη hη1 hsmall hd Z hZ hsp hreads
  have hph (i:A.centers) (j:Fin 3):A.zdX d i j=φ (i,j):=hphase (i,j)
  have hmode:(∑ a:A.centers × Fin 3,zdh τ (φ a) (Z a))=
      A.zid d hρ δ q u:=by
    rw [Fintype.sum_prod_type]
    simpa only [Z,hph] using (A.zRt d hρ δ q u hK).symm
  have hmean:A.zr5 Q G ε τ φ Z=
      A.zba (fun i=>(d i).zf1 hρ δ q (A.zaw i u)):=by
    have hh:=A.Zk5 Pol Q hquad G hG d hdG hρ δ q u hK
    simpa only [hphase,Z] using hh
  refine ⟨W,hW,hsize,?_⟩
  intro m
  simpa only [hmode,hmean] using hres m
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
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
lemma ZBJ
    {n:A.centers→ ℕ} {nq:ℕ}
    (Pol: ∀ i:A.centers,Fin 3→ Fin (n i)→ Expression)
    (hPol: ∀ i k l,(Pol i k l).zam univ)
    (Q:A.centers→ Fin 3→ Fin nq→ Expression)
    (hQ: ∀ i k l,(Q i k l).zam univ)
    (hquad:A.zk6 Pol Q)
    (hlin:A.zow Pol Q)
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
    (Ω:A.centers→ Set JP.Base) (hΩ: ∀ i,IsOpen (Ω i))
    (KΩ:A.centers→ TopologicalSpace.Compacts JP.Base) (hΩK: ∀ i,Ω i ⊆ KΩ i)
    (hweight: ∀ i,(A.zan i:Set JP.Base) ⊆ Ω i)
    (houter: ∀ i:A.centers,(chart (i:M)) '' tsupport (A.outer i) ⊆ Ω i)
    : ∃ ρ₀:ℝ,0 < ρ₀∧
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
          (A.zcK Pol ε (G+X)-A.zcK Pol ε G-δ^2 • H)):=by
  classical
  obtain ⟨ρ₀,hρ₀,hall⟩:=A.ZBI Pol Q hQ hquad hlin
    F hF φ hφ hImm hgood Ω hΩ KΩ hΩK hweight
  refine ⟨ρ₀,hρ₀,?_⟩
  intro p ρ R hρ r reference D hD C E hC hE q
  let N:=fun m=>Finset.univ.sup
    (fun i:A.centers=>zau.za0 (P:=Q i) q m)
  choose Af hAf hfree using fun m=>A.ZhY p hρ r reference q m (C (N m)) (hC (N m))
  choose Ef hEf hfreeRes using fun m=>A.ZVE Pol Q hQ hlin
    p hρ r reference q m (C (N m)) (hC (N m))
  obtain ⟨Cv,Ct,hCv,hCt,hcorr⟩:=hall p hρ r reference D hD C hC q
  let L:ℝ:=‖sC.symm.toContinuousLinearMap‖
  have hL:0≤ L:=norm_nonneg _
  let A₀:=fun m=>L*Af m
  let B₀:=fun m=>L*Cv m
  have hA₀ (m):0≤ A₀ m:=mul_nonneg hL (zero_le_one.trans (hAf m))
  have hB₀ (m):0≤ B₀ m:=mul_nonneg hL (hCv m)
  obtain ⟨E₁,E₂,hE₁,hE₂,hnonlinear⟩:=A.Zle Pol hPol
    Ω hΩ KΩ hΩK houter D A₀ B₀ hD hA₀ hB₀
  choose Dm hDm hincrement using fun m=>A.Zk8 m
    (A₀ (m+1)) (B₀ (m+1)) (hA₀ (m+1)) (hB₀ (m+1))
  let B:=fun m=>A₀ m+B₀ m
  let T:=fun m=>Ef m+Ct m+E m+Dm m+E₁ m+E₂ m
  have hB (m):0≤ B m:=add_nonneg (hA₀ m) (hB₀ m)
  have hT (m):0≤ T m:=by
    dsimp [T]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (add_nonneg (zero_le_one.trans (hEf m)) (hCt m)) (hE m)) (hDm m)) (hE₁ m)) (hE₂ m)
  refine ⟨B,T,hB,hT,?_⟩
  intro G hG b hb hbρ hclose ε τ s d hfit hphase hdG hτ hs hτs hs1 hε hε1
    η hη hη1 hsmall hd hK δ hδ hδτ u H hu hH hball hbu hmean
  have hτ1:τ≤ 1:=hτs.trans hs1
  let loss:=max (Finset.univ.sup (fun i:A.centers=>zaK (Q i)))
    (Finset.univ.sup (fun i:A.centers=>zaK (Pol i)))
  have hle (k:ℕ) (hk:k≤ loss):τ/s+ε/τ^k≤ η:=by
    apply le_trans _ hsmall
    apply add_le_add le_rfl
    apply div_le_div_of_nonneg_left hε (pow_pos hτ _)
    exact pow_le_pow_of_le_one hτ.le hτ1 hk
  have hQsmall (i):τ/s+ε/τ^zaK (Q i)≤ η:=hle _
    ((Finset.le_sup (f:=fun i:A.centers=>zaK (Q i)) (Finset.mem_univ i)).trans (le_max_left _ _))
  have hPsmall (i):ε/τ^zaK (Pol i)≤ 1:=by
    have hh:=hle _ ((Finset.le_sup (f:=fun i:A.centers=>zaK (Pol i))
      (Finset.mem_univ i)).trans (le_max_right _ _))
    linarith [div_nonneg hτ.le hs.le]
  have hfreeSmall:τ/s+ε/τ^(Finset.univ.sup (fun i:A.centers=>zaK (Q i)))≤ 1:=
    (hle _ (le_max_left _ _)).trans hη1
  obtain ⟨W,hW,hwsize,hwres⟩:=hcorr G hG b hb hbρ hclose d hfit hphase hdG hτ hs hτs hs1
    hε hε1 η hη hη1 hQsmall hd hK δ hδ u hu hball hbu
  let U:=sC.symm ∘ A.zid d hρ δ q u
  let V:=sC.symm ∘ W
  have hUr:=A.zCy d hρ δ q u
  have hU:ContMDiff pM sM ∞ U:=sC.symm.contDiff.contMDiff.comp hUr
  have hV:ContMDiff pM sM ∞ V:=sC.symm.contDiff.contMDiff.comp hW
  have hbU (m):A.WB τ m (A₀ m*(δ*τ)) U:=by
    have hh:=A.zyg sC.symm.toContinuousLinearMap hUr hτ.le
      (hfree m d hfit hτ hs hτs hs1 hε hfreeSmall δ hδ.le u hu hball (hbu (N m)))
    convert hh using 1 <;> dsimp [U,A₀,L]
    all_goals ring
  have hbV (m):A.WB τ m (B₀ m*δ^2) V:=by
    have hh:=A.zyg sC.symm.toContinuousLinearMap hW hτ.le (hwsize m)
    convert hh using 1 <;> dsimp [V,B₀,L]
    all_goals ring
  have hfreeResidual (m):A.TW τ m (Ef m*(δ*τ)*η^(q+1))
      (zbN G U+A.zdP Pol ε G U):=
    hfreeRes m G hG d hdG hfit hτ hs hτs hs1 hε hη hη1 hQsmall hK δ hδ.le u hu hball (hbu (N m))
  obtain ⟨hinter,hremainder⟩:=hnonlinear G U V hG hU hV s τ ε δ hτ hs hτs hs1
    hε hε1 hδ hδτ hPsmall hd hbU hbV
  let H₀:=A.zba (fun i=>(d i).zf1 hρ δ q (A.zaw i u))
  have hH₀:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (H₀ x)):=by
    apply A.zmn
    intro i
    exact zSG (hQ i) (d i).smoothG
      (fun j=>((d i).solver j).smoothPhase)
      (fun j=>((d i).data j |>.zcj hρ δ q (A.zaw i u)).contDiff) ε τ
  refine ⟨U+V,hU.add hV,?_,?_⟩
  · intro m k
    apply ((A.zhE hU hV hτ.le (hbU m) (hbV m)) k).mono_const
    have hδ2:δ^2≤ δ*τ:=by nlinarith
    dsimp [B]
    nlinarith [mul_le_mul_of_nonneg_left hδ2 (hB₀ m)]
  · intro m k
    have hforced:A.TW τ m (Ct m*δ^2*η^(q+1))
        (zbN G V+A.zdP Pol ε G V+
          (zaA U+A.zdq Pol ε G U)-H₀):=by
      have hh:=hwres m
      have heq:zbN G V+A.zdP Pol ε G V+
          (zaA U+A.zdq Pol ε G U-H₀)=
          zbN G V+A.zdP Pol ε G V+
          (zaA U+A.zdq Pol ε G U)-H₀:=by abel
      change A.TW τ m _ (zbN G V+
        A.zdP Pol ε G V+(zaA U+A.zdq Pol ε G U-H₀)) at hh
      rw [heq] at hh
      convert hh using 1
      ring
    have hh:=hincrement m Pol hPol G U V hG hU hV (δ^2 • H) H₀
      (hH.const_smul_section (a:=δ^2)) hH₀ τ ε δ
      (Ef m*(δ*τ)*η^(q+1)) (Ct m*δ^2*η^(q+1)) (E m*δ^2*η^(q+1)) (E₁ m) (E₂ m)
      hτ hτ1 hδ.le hδτ (hbU (m+1)) (hbV (m+1)) (hfreeResidual m) hforced (hmean m)
      (hinter m) (hremainder m)
    apply (hh k).mono_const
    have hδ1:δ≤ 1:=hδτ.trans hτ1
    have hδt:δ*τ≤ δ:=mul_le_of_le_one_right hδ.le hτ1
    have hδ2:δ^2≤ δ:=by nlinarith
    have hp:0≤ η^(q+1):=pow_nonneg hη _
    have hx:0≤ δ^3/τ:=by positivity
    have h1:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδt (zero_le_one.trans (hEf m))) hp
    have h2:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ2 (hCt m)) hp
    have h3:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ2 (hE m)) hp
    have h4:0≤ Ef m+Ct m+E m:=add_nonneg (add_nonneg (zero_le_one.trans (hEf m)) (hCt m)) (hE m)
    have h5:0≤ Dm m+E₁ m+E₂ m:=add_nonneg (add_nonneg (hDm m) (hE₁ m)) (hE₂ m)
    dsimp [T]
    nlinarith [mul_nonneg h4 hx,mul_nonneg h5 (mul_nonneg hδ.le hp)]
end SmoothingAtlas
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
lemma prove_R3Prop_IPS : R3Prop_IPS := by
  intro M _ _ _ _ A n nq Pol hPol Q hQ hquad hlin F hF φ hφ hImm hgood Ω hΩ KΩ hΩK hweight houter
  exact ZBJ A Pol hPol Q hQ hquad hlin F hF φ hφ hImm hgood Ω hΩ KΩ hΩK hweight houter
end OAI.SR.FS.SmoothingAtlas
end

end

theorem OMA.solution : OMA.R_mo_78026_R3_H3_R1_H2_R1.H1 :=
  OAI.SR.FS.SmoothingAtlas.prove_R3Prop_IPS
