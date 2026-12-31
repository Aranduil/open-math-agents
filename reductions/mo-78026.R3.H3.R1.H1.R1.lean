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
section SmoothFormulas
variable {n:ℕ}
lemma zeg {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G:Base→ E} {p:Base} (hG:ContDiffAt ℝ ∞ G p) (v:Base):
    ContDiffAt ℝ ∞ (zaa v G) p:=
  (hG.fderiv_right (m:= ∞) (by simp)).clm_apply contDiffAt_const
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
namespace RM
open SR.SM
open SR.WE
public def zlQ (n:ℕ):RVec n→L[ℝ] Ambient n:=
  ContinuousLinearMap.pi (fun i=>Complex.ofRealCLM.comp (ContinuousLinearMap.proj i))
public def complexify {n:ℕ} (X:RVec n):Ambient n:=zlQ n X
@[simp] lemma zJn {n:ℕ} (X:RVec n) (i:Fin n):complexify X i=(X i:ℂ):=rfl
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
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
open SR.SM SR.zai Set
lemma zpI (v:Base):v=v.1 • dx + v.2 • dy:=by ext <;> simp [dx,dy]
end RM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace zai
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
end zai
end SR
namespace SR
namespace zai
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
end zai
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
public def zbJ (A:Base→L[ℝ] Base):ℝ:=
  (A dx).1*(A dy).2-(A dx).2*(A dy).1
public def zc6 (A:Base→L[ℝ] Base) (ξ:Base):Base:=
  (ξ.1*(A dx).1+ξ.2*(A dx).2,ξ.1*(A dy).1+ξ.2*(A dy).2)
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
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM zai Set Filter
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma zg6 (ξ x:SM.Base):za5 ξ x=ξ.1*x.1+ξ.2*x.2:=rfl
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
public def zhc (c:Base) (r:ℝ) (p:Base):ℝ:=
  expNegInvGlue (r^2 - zcn c p)
lemma zlP (c:Base):
    ContDiff ℝ ∞ (zcn c):=by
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
public def zea (p:M) (r:ℝ):M→ ℝ:=
  (ccV p).source.indicator
    (fun x=>zhc (ccV p p) r (ccV p x))
lemma zIM (p:M) (r:ℝ):
    IsCompact (zbU p r):=by
  apply (isCompact_closedBall (ccV p p) |r|).of_isClosed_subset
    (isClosed_le (zlP _).continuous continuous_const)
  intro x hx
  rw [Metric.mem_closedBall,dist_eq_norm]
  exact zyP hx
lemma zCX (p x:M) (r:ℝ):
    0≤ zea p r x:=by
  classical
  by_cases hx:x∈ (ccV p).source
  · rw [zea,indicator_of_mem hx]
    exact Znj _ _ _
  · rw [zea,indicator_of_notMem hx]
lemma zoB (p x:M) (r:ℝ):
    0 < zea p r x↔x∈ zcf p r:=by
  classical
  by_cases hx:x∈ (ccV p).source
  · simp only [zea,indicator_of_mem hx,zcf,
      mem_inter_iff,hx,true_and,mem_preimage,Set.mem_ofPred_eq,Znk]
  · simp only [zea,indicator_of_notMem hx,zcf,
      mem_inter_iff,hx,false_and,lt_self_iff_false]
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
omit [IsManifold pM ∞ M] [T2Space M] in
lemma zyO (p:M) (r:ℝ)
    (hregion:zbU p r ⊆ (ccV p).target):
    zdW p r ⊆ (ccV p).source:=by
  rintro x ⟨y,hy,rfl⟩
  exact (ccV p).map_target (hregion hy)
lemma zoC (p:M) (r:ℝ)
    (hregion:zbU p r ⊆ (ccV p).target):
    ContMDiff pM 𝓘(ℝ) ∞ (zea p r)∧
      tsupport (zea p r) ⊆ zdW p r:=by
  apply zJF (ccV p).open_source
    (zru p r hregion).isClosed
    (zyO p r hregion)
    ((zSk _ r).contMDiff.comp_contMDiffOn (zoO p))
  intro x hx hnot
  apply (zvW _ r _).mpr
  by_contra hlt
  apply hnot
  refine ⟨ccV p x,?_,(ccV p).left_inv hx⟩
  exact (not_le.mp hlt).le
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
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma zuk (p:M) (ψ:M→ ℝ) (a:ℝ) (f:M→ V):
    localize p ψ (a • f)=a • localize p ψ f:=by
  funext x
  by_cases hx:x∈ (chart p).target <;> simp [localize,hx,smul_smul,mul_comm]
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
lemma ZUc (f g:Base→ A.centers→ TF):
    A.zdt (f + g)=A.zdt f + A.zdt g:=by
  funext x
  simp only [zdt,Pi.add_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact congrFun (A.zvJ A.zap i (fun y=>f y i) (fun y=>g y i)) x
lemma ZUe (a:ℝ) (f:Base→ A.centers→ TF):
    A.zdt (a • f)=a • A.zdt f:=by
  funext x
  simp only [zdt,Pi.smul_apply,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact congrFun (A.zCM A.zap i a (fun y=>f y i)) x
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
local instance XDu (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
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
lemma zzT (F:M→ Space) (p:M) (v w:TangentSpace pM p):
    zaA F p v w=zaA F p w v:=by
  change inner ℝ (zbB F p v) (zbB F p w)=
    inner ℝ (zbB F p w) (zbB F p v)
  exact real_inner_comm _ _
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
public lemma zsw {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f:E→L[ℝ] E} (hf:f.IsInvertible):
    ∀ᶠ g:E→L[ℝ] E in nhds f,g.IsInvertible:=by
  obtain ⟨e,rfl⟩:=hf
  have hu:IsUnit (e:E→L[ℝ] E):=⟨ContinuousLinearEquiv.toUnit e,rfl⟩
  filter_upwards [Units.isOpen.mem_nhds hu] with g hg
  obtain ⟨u,rfl⟩:=hg
  exact ⟨ContinuousLinearEquiv.ofUnit u,rfl⟩
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold Bundle WE zbx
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
public def ZUb:(Base→ A.centers→ TF)→ₗ[ℝ] (∀ x:M,CT x) where
  toFun:=A.zdt
  map_add':=A.ZUc
  map_smul':=A.ZUe
public def zBN:(Base→ A.centers→ TF)→ₗ[ℝ] (Base→ A.centers→ TF):=
  A.ZUg.comp A.ZUb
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace zai
open SM
public def ziq (P:zaT) (xi:Fin 3→ Base):
    zae.Tensor→L[ℝ] zae.Tensor:=
  ∑ i,(P.Q i).smulRight (zdC (xi i))
lemma ZbP (P:zaT) (xi:Fin 3→ Base)
    (H:zae.Tensor):
    ziq P xi H= ∑ i,P.Q i H • zdC (xi i):=by
  simp only [ziq,sum_apply,ContinuousLinearMap.smulRight_apply]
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
end zai
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace zai
open SM
public def zk8 (P:zaT) (xi:Fin 3→ Base):Prop:=
  (ziq P xi).IsInvertible∧ ∀ i,xi i≠ 0
public def zpm (P:zaT) (xi:Fin 3→ Base):zaT:=by
  classical
  exact if h:zk8 P xi then
    ⟨xi,zkQ P xi,ZbQ P h.1,h.2⟩
  else P
lemma zOu (P:zaT) {xi:Fin 3→ Base}
    (hxi:zk8 P xi) (i:Fin 3):
    (zpm P xi).Q i=zkQ P xi i:=by
  simp only [zpm,dif_pos hxi]
end zai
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
end FS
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
end SmoothingAtlas
end FS
end SR
end
section
open Set Metric Manifold
open scoped ContDiff Topology Manifold BigOperators
namespace SR
namespace FS
open WE
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zK1 (m:ℕ) {H:M→ Space}
    (hH:ContMDiff pM sM ∞ H):
    ∃ C:ℝ,0≤ C∧A.WB 1 m C H:=by
  classical
  choose C hC hb using fun i:A.centers=>zoH
    (zdf (i:M) (A.weight_smooth i) (A.weight_support i) hH)
    (zjW (i:M) (A.weight_support i) H) m
  exact ⟨∑ i,C i,Finset.sum_nonneg (fun i _=>hC i),fun i=>
    (hb i).mono_const (Finset.single_le_sum (fun j _=>hC j) (Finset.mem_univ i))⟩
end SmoothingAtlas
end FS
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
lemma zr9 {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (a:ℝ):
    zaA (a • F)=a^2 • zaA F:=by
  funext p
  ext v w
  have hd:(mfderiv pM sM (a • F) p:Plane→L[ℝ] Space)=
      a • (mfderiv pM sM F p:Plane→L[ℝ] Space):=
    const_smul_mfderiv ((hF p).mdifferentiableAt (by simp)) a
  change inner ℝ ((mfderiv pM sM (a • F) p:Plane→L[ℝ] Space) v)
    ((mfderiv pM sM (a • F) p:Plane→L[ℝ] Space) w)=
    a^2*inner ℝ (mfderiv pM sM F p v) (mfderiv pM sM F p w)
  have hv:=congrArg (fun L:Plane→L[ℝ] Space=>L (show Plane from v)) hd
  have hw:=congrArg (fun L:Plane→L[ℝ] Space=>L (show Plane from w)) hd
  change (mfderiv pM sM (a • F) p v:Space)=
    a • (mfderiv pM sM F p v:Space) at hv
  change (mfderiv pM sM (a • F) p w:Space)=
    a • (mfderiv pM sM F p w:Space) at hw
  calc
    _=inner ℝ (a • (mfderiv pM sM F p v:Space))
        (a • (mfderiv pM sM F p w:Space)):=
      congrArg₂ (fun x y:Space=>inner ℝ x y) hv hw
    _=_:=by rw [real_inner_smul_left,real_inner_smul_right]; ring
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
end FS
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zai
open SM
lemma zIz (ell:Base) (L:ℝ) (c p:Base):
    HasFDerivAt (zce ell L c) (za5 (ell+L • (p-c))) p:=by
  have ht:HasFDerivAt (fun x:Base=>x-c) (ContinuousLinearMap.id ℝ Base) p:=
    (hasFDerivAt_id p).sub_const c
  simpa only [zce,Function.comp_def,ContinuousLinearMap.comp_id] using!
    (zDm ell L (p-c)).comp p ht
lemma zvK (ell:Base) (L:ℝ) (c p:Base):
    zaz (zce ell L c) p=ell+L • (p-c):=by
  unfold zaz
  rw [(zIz ell L c p).fderiv]
  ext <;> simp [zg6,dx,dy]
public def zrn (P:zaT) (ell:Fin 3→ Base) (L:ℝ)
    (c p:Base):zaT:=
  zpm P (fun i=>zaz (zce (ell i) L c) p)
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
open Set Manifold
open scoped ContDiff Manifold
namespace SR
namespace zai
open SM RM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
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
end SmoothingAtlas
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xgc: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance Xgd: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
end FS
end SR
end
section
open Set
namespace SR
namespace zex
variable {ι:Type*} [DecidableEq ι]
public def zjB (i j:ι):(ι→ ℝ)→L[ℝ] Plane:=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin 2=>ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun a:Fin 2=>ContinuousLinearMap.proj (if a=0 then i else j)))
omit [DecidableEq ι] in
@[simp] lemma XBr (i j:ι) (t:ι→ ℝ):
    zjB i j t 0=t i:=by
  simp [zjB]
omit [DecidableEq ι] in
@[simp] lemma XBq (i j:ι) (t:ι→ ℝ):
    zjB i j t 1=t j:=by
  simp [zjB]
end zex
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
local instance XuR:NormedAddCommGroup TF:=inferInstance
local instance XuS:NormedSpace ℝ TF:=inferInstance
local instance XuP: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XuQ: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zWC (m:ℕ) {T: ∀ p:M,CT p}
    (hT:ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun p=>TotalSpace.mk' TF p (T p))):
    ∃ C:ℝ,0≤ C∧A.TW 1 m C T:=by
  classical
  choose C hC hb using fun i:A.centers=>zoH
    (A.zgW A.zap A.zb1 i hT)
    (zjW (i:M) (A.weight_support i) (A.zdm A.zap i T)) m
  refine ⟨∑ i,C i,Finset.sum_nonneg (fun i _=>hC i),fun i=> ?_⟩
  exact (hb i).mono_const (Finset.single_le_sum (fun j _=>hC j) (Finset.mem_univ i))
lemma zQa {C:ℝ} (hC:0≤ C) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ F:M→ Space,ContMDiff pM sM ∞ F→
      A.WB 1 (m+1) C F→ A.TW 1 m D (zaA F):=by
  obtain ⟨D,hD,hbound⟩:=A.zLt m 0 C le_rfl hC
  refine ⟨D,hD,fun F hF hb=> ?_⟩
  have hz:A.WB 1 (m+1) (0*(1*1)) (0:M→ Space):=by
    intro i
    simp only [zero_mul]
    change WE.WB univ 1 (m+1) 0 (localize (i:M) (A.weight i) 0)
    have he:localize (i:M) (A.weight i) (0:M→ Space)=0:=by
      funext x
      by_cases hx:x∈ (chart (i:M)).target <;> simp [localize,hx]
    rw [he]
    exact zdF univ 1 (m+1)
  have ht:=hbound 1 1 zero_lt_one le_rfl zero_le_one le_rfl 0 F
    contMDiff_const hF hz (by simpa only [one_pow,mul_one] using hb)
  have he:zbN (0:M→ Space) F=0:=by
    funext p
    ext v w
    change inner ℝ (show Space from mfderiv pM sM (0:M→ Space) p v)
        (show Space from mfderiv pM sM F p w) +
      inner ℝ (show Space from mfderiv pM sM F p v)
        (show Space from mfderiv pM sM (0:M→ Space) p w)=0
    have hd:(mfderiv pM sM (fun _:M=>(0:Space)) p:
        TangentSpace pM p→L[ℝ] Space)=0:=mfderiv_const
    change inner ℝ ((mfderiv pM sM (fun _:M=>(0:Space)) p) v)
        (show Space from mfderiv pM sM F p w) +
      inner ℝ (show Space from mfderiv pM sM F p v)
        ((mfderiv pM sM (fun _:M=>(0:Space)) p) w)=0
    rw [hd]
    change inner ℝ (0:Space) (show Space from mfderiv pM sM F p w) +
      inner ℝ (show Space from mfderiv pM sM F p v) (0:Space)=0
    rw [inner_zero_left,inner_zero_right,add_zero]
  simpa only [he,zero_add,one_pow,div_one,mul_one] using ht
end SmoothingAtlas
end FS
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
public structure zdA (A:SmoothingAtlas M) (gref g:SmoothMetric M) (c C:ℝ) where
  B:SmoothingAtlas M
  P:B.centers→ zaT
  L:B.centers→ ℝ
  radius:B.centers→ ℝ
  epsilon:B.centers→ ℝ
  L_pos: ∀ i,0 < L i
  radius_pos: ∀ i,0 < radius i
  epsilon_pos: ∀ i,0 < epsilon i
  region: ∀ i:B.centers,zbU (i:M) (radius i) ⊆ (ccV (i:M)).target
  weight_nonneg: ∀ i p,0≤ B.weight i p
  weight_positive: ∀ i p,0 < B.weight i p↔p∈ zcf (i:M) (radius i)
  outer: ∀ i p,p∈ tsupport (B.weight i)→ B.outer i=ᶠ[𝓝 p] (fun _=>1)
  parameters: ∀ i j ell,ell∈ Metric.closedBall ((P i).ξ j) (epsilon i)→
    ell≠ 0∧‖ell‖ ≤ ‖(P i).ξ‖+1
  admissible: ∀ (i:B.centers) p,p∈ zdW (i:M) (radius i)→
    zk8 (P i) (fun j=>zaz
      (zce ((P i).ξ j) (L i) (ccV (i:M) i)) (ccV (i:M) p))
  positive: ∀ (i:B.centers) p,p∈ zdW (i:M) (radius i)→ ∀ j,
    0 < (zrn (P i) (P i).ξ (L i) (ccV (i:M) i)
      (ccV (i:M) p)).Q j (zbP gref (i:M) (ccV (i:M) p))
  convex: ∀ h:SmoothMetric M,A.TW 1 1 C h.inner→
    (∀ q v,c*g.inner q v v≤ h.inner q v v)→
    ∀ (i:B.centers) p,p∈ zdW (i:M) (radius i)→
      ∀ ell:Base,‖ell‖ ≤ ‖(P i).ξ‖+1→ ∀ v:Base,
        (L i/2)*(v.1^2+v.2^2)≤ zcp (zbP h (i:M))
          (zce ell (L i) (ccV (i:M) i)) (ccV (i:M) p) v v
  charts: ∀ (i:B.centers) j ell,ell∈ Metric.closedBall ((P i).ξ j) (epsilon i)→
    ∃ e:OpenPartialHomeomorph JP.Base JP.Base,
      ContDiff ℝ ∞ e∧ContDiff ℝ ∞ e.symm∧
      (∀ x,(zac (e x)).1=zce ell (L i)
        (ccV (i:M) i) (zac x))∧
      ∀ x∈ zbU (i:M) (radius i),zac.symm x∈ e.source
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
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
public structure zje (B:SmoothingAtlas M) (ι:Type*) [Fintype ι] where
  curves:ι→ zcb B
  radius:ι→ ℝ
  outerRadius:ι→ ℝ
  chartRadius:ι→ ℝ
  linearPart:ι→ Base
  convexPart:ι→ ℝ
  radius_pos: ∀ a,0 < radius a
  radius_outer: ∀ a,(radius a)^2 < (outerRadius a)^2
  radius_chart: ∀ a,radius a < chartRadius a
  weight_positive: ∀ a p,0 < B.weight (curves a).index p↔
    p∈ zcf ((curves a).index:M) (outerRadius a)
  region: ∀ a,zbU ((curves a).index:M) (radius a) ⊆
    (ccV ((curves a).index:M)).target
  carrier: ∀ a,(curves a).carrier=zcL ((curves a).index:M) (radius a)
  cover: ∀ a x,x∈ zbU ((curves a).index:M) (radius a)→
    zac.symm x∈ (curves a).phase.source
  first_coordinate: ∀ a x,(zac ((curves a).phase x)).1=
    zce (linearPart a) (convexPart a)
      (ccV ((curves a).index:M) (curves a).index) (zac x)
  pair_finite: ∀ a b,a≠ b→ ((curves a).carrier ∩ (curves b).carrier).Finite
  triple_empty: ∀ a b c,a≠ b→ a≠ c→ b≠ c→
    (curves a).carrier ∩ (curves b).carrier ∩ (curves c).carrier= ∅
  tangencies_finite: ∀ a b,(zlO ((curves a).index:M) ((curves b).index:M)
    (linearPart a) (convexPart a) (radius b) (radius a)).Finite
  independent: ∀ a b,a≠ b→ ∀ p∈ zdB curves univ,
    p∈ (ccV ((curves a).index:M)).source→
    p∈ (ccV ((curves b).index:M)).source→
    zde
      (zaz (zfG ((curves a).index:M) (linearPart a) (convexPart a) ∘
        (ccV ((curves a).index:M)).symm) (ccV ((curves a).index:M) p))
      (zaz (zfG ((curves b).index:M) (linearPart b) (convexPart b) ∘
        (ccV ((curves a).index:M)).symm) (ccV ((curves a).index:M) p))≠ 0
end FS
end SR
end
end OAI

section
namespace OAI.SR.FS.SmoothingAtlas
open Set Manifold
open scoped ContDiff Topology
open SM RM VF
public def R3Prop_RefStart : Prop :=
  ∀ {M:Type} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M] [CompactSpace M] [T2Space M] (A:SmoothingAtlas M) (g:SmoothMetric M) {I:M→ Space} (hI:ContMDiff pM sM ∞ I) (hunit: ∀ p,‖I p‖ =1) (hImm: ∀ p,Function.Injective (mfderiv pM sM I p)) {η:ℝ} (hη:0 < η),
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
        zgf d.curves (zdB d.curves univ) (r • G) normal
end OAI.SR.FS.SmoothingAtlas
end

section
namespace OAI.SR.FS.SmoothingAtlas
open Set Filter Manifold
open scoped ContDiff Topology
open SM zae zai zbh
public def R3Prop_RefAtlas : Prop :=
  ∀ {M:Type} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M] [CompactSpace M] [T2Space M] (A:SmoothingAtlas M) (gref g:SmoothMetric M) {c C:ℝ} (hc:0 < c) (hC:0≤ C),
    Nonempty (zdA A gref g c C)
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
public def R3Prop_PathBound : Prop :=
  ∀ {M:Type} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M] [CompactSpace M] (A:SmoothingAtlas M) (g:SmoothMetric M) {C:ℝ} (hC:0≤ C) (m:ℕ),
    ∃ D:ℝ,0≤ D∧ ∀ (F:M→ Space) (hF:ContMDiff pM sM ∞ F)
      (hI: ∀ p,Function.Injective (mfderiv pM sM F p))
      (hshort: ∀ p v,zcy F p v v≤ (1/2:ℝ)*g.inner p v v),
      A.WB 1 (m+1) C F→ ∀ s:ℝ,∀ hs:0≤ s,s≤ 1→
      A.TW 1 m D (A.zxL g hF hshort hI s hs).inner
end OAI.SR.FS.SmoothingAtlas
end

end

section
open Bundle Manifold
open scoped ContDiff
open OMA.S_mo_78026 (Plane Space I₂ I₄)
namespace OMA.R_mo_78026_R3_H3_R1_H1_R1

def H1 : Prop :=
  OAI.SR.FS.SmoothingAtlas.R3Prop_RefStart ∧ OAI.SR.FS.SmoothingAtlas.R3Prop_RefAtlas ∧ OAI.SR.FS.SmoothingAtlas.R3Prop_PathBound

def H2 : Prop :=
  (OAI.SR.FS.SmoothingAtlas.R3Prop_RefStart ∧ OAI.SR.FS.SmoothingAtlas.R3Prop_RefAtlas ∧ OAI.SR.FS.SmoothingAtlas.R3Prop_PathBound) →
  OAI.SR.FS.SmoothingAtlas.R3Prop_IndepCircReal →
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold I₂ ∞ M] [CompactSpace M]
    (g : ContMDiffRiemannianMetric I₂ ∞ Plane (fun p : M ↦ TangentSpace I₂ p)),
    (∃ I : M → Space, ContMDiff I₂ I₄ ∞ I ∧ (∀ x, ‖I x‖ = 1) ∧
      ∀ x, Function.Injective (mfderiv I₂ I₄ I x)) →
    ∃ F : M → Space, ContMDiff I₂ I₄ ∞ F ∧
      ∀ p (v w : TangentSpace I₂ p),
        inner ℝ (mfderiv I₂ I₄ F p v) (mfderiv I₂ I₄ F p w) = g.inner p v w

theorem main : H1 → H2 → OMA.R_mo_78026_R3_H3_R1.H1 :=
  fun h1 h2 hind => h2 h1 hind

end OMA.R_mo_78026_R3_H3_R1_H1_R1
end
