import OMAReductions.R_mo_78026_R3_H3_R1_H4_R1
/- Apache-2.0. Adapted from mo-78026.R1 (laurilehtinen), mo-78026.R2, openai/math and sphere-eversion.
See mo-78026.R3 for the full attribution and shallow-tree reorganization. -/

noncomputable section
namespace OAI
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
open Set Manifold Filter
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable [IsManifold pM ∞ M]
variable [T2Space M]
variable [CompactSpace M]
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
lemma zzn (ξ v w:SM.Base):
    zae.evaluate (zdC ξ) v w=za5 ξ v * za5 ξ w:=by
  simp [zae.evaluate,zdC,zg6]
  ring
end SR
end
section
open scoped Matrix ContDiff
namespace SR
namespace VF
open NF
lemma zRD {u v:Vec} (hu:u ⬝ᵥ u=1) (hv:v ⬝ᵥ v=1)
    (huv: -1 < u ⬝ᵥ v) {t:ℝ} (ht:t∈ Set.Icc (0:ℝ) 1):blend u v t≠ 0:=by
  by_cases ht0:t=0
  · intro hz
    have huz:u=0:=by simpa [blend,ht0] using hz
    rw [huz] at hu
    norm_num at hu
  by_cases ht1:t=1
  · intro hz
    have hvz:v=0:=by simpa [blend,ht1] using hz
    rw [hvz] at hv
    norm_num at hv
  have htpos:0 < t:=lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have htlt:t < 1:=lt_of_le_of_ne ht.2 ht1
  have hs:blend u v t ⬝ᵥ blend u v t=
      (1 - 2 * t) ^ 2 + 2 * t * (1 - t) * (1 + u ⬝ᵥ v):=by
    simp only [blend,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,hu,hv,dotProduct_comm v u]
    ring
  have hp:0 < (1 - 2 * t) ^ 2 + 2 * t * (1 - t) * (1 + u ⬝ᵥ v):=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos
      (mul_pos (mul_pos (by norm_num) htpos) (sub_pos.mpr htlt)) (by linarith))
  intro hz
  rw [hz] at hs
  simp only [dotProduct_zero] at hs
  linarith
lemma zEi {u v:Vec} (hu:u ⬝ᵥ u=1) (hv:v ⬝ᵥ v=1)
    (huv: -1 < u ⬝ᵥ v) {t:ℝ} (ht:t∈ Set.Icc (0:ℝ) 1):
    first u v t ⬝ᵥ first u v t=1:=zo8 (zRD hu hv huv ht)
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma zLd {u v:E→ Vec} {t:E→ ℝ} {x:E}
    (hu:ContDiffAt ℝ ∞ u x) (hv:ContDiffAt ℝ ∞ v x) (ht:ContDiffAt ℝ ∞ t x)
    (hu1:u x ⬝ᵥ u x=1) (hv1:v x ⬝ᵥ v x=1)
    (huv: -1 < u x ⬝ᵥ v x) (ht01:t x∈ Set.Icc (0:ℝ) 1):
    ContDiffAt ℝ ∞ (fun z=>first (u z) (v z) (t z)) x:=
  zoa (((contDiffAt_const.sub ht).smul hu).add (ht.smul hv))
    (zRD hu1 hv1 huv ht01)
end VF
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace zcR
lemma zBa {x:Space} (hx:x≠ 0):
    ContDiffAt ℝ ∞ zdr x:=
  ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
end zcR
end SR
end
section
open scoped ContDiff Matrix
namespace SR
namespace za2
open SM RM NF VF
lemma ZNi {F:RField 4} {p:Base} (z:ℝ)
    (hD:gramDet (zaa dx F p) (zaa dy F p)≠ 0)
    (hB:zaf F dy dy p≠ 0):
    zaO F z p∈ zcG:=by
  exact ⟨hD,hB⟩
end za2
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
lemma zEc {f:M→ V}
    (hf:ContMDiff pM 𝓘(ℝ,V) 1 f) (p:M) {x:Base}
    (hx:x∈ (chart p).target):
    fderiv ℝ (f ∘ (chart p).symm) x=
      (mfderiv pM 𝓘(ℝ,V) f ((chart p).symm x)).comp
        (mfderiv 𝓘(ℝ,Base) pM (chart p).symm x):=by
  rw [← mfderiv_eq_fderiv]
  exact mfderiv_comp x (hf.mdifferentiable one_ne_zero).mdifferentiableAt
    ((zjK p).mdifferentiableAt_symm hx)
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
lemma ZW4 (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) {p:M} (hp:p∈ tsupport (A.weight i)):
    fderiv ℝ (A.zab i F) (pI (chart (i:M) p))=
      (mfderiv pM sM F p).comp
        ((mfderiv 𝓘(ℝ,JP.Base) pM (chart (i:M)).symm
          (chart (i:M) p)).comp pI.symm.toContinuousLinearEquiv.toContinuousLinearMap):=by
  have hs:=A.weight_support i hp
  unfold zab
  rw [fderiv_comp _ ((A.zcx i hF).differentiable (by simp) _)
    pI.symm.differentiableAt]
  simp only [LinearIsometryEquiv.symm_apply_apply,pI.symm.fderiv]
  rw [A.zHE i hF ⟨p,hp,rfl⟩,
    zEc (hF.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)) (i:M) ((chart (i:M)).map_source hs),
    (chart (i:M)).left_inv hs]
  rfl
lemma zHF (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (n:M→ Space)
    (hn: ∀ p v,inner ℝ (show Space from mfderiv pM sM F p v) (n p)=0)
    {p:M} (hp:p∈ tsupport (A.weight i)) (u:SM.Base):
    zaa u (sC ∘ A.zab i F)
      (pI (chart (i:M) p)) ⬝ᵥ sC (n p)=0:=by
  rw [zaa,fderiv_comp _ sC.differentiableAt
    ((A.zbl i hF).differentiable (by simp) _),sC.fderiv,
    ContinuousLinearMap.comp_apply,A.ZW4 i hF hp]
  change sC (zbB F p _) ⬝ᵥ sC (n p)=0
  rw [zeQ]
  exact hn p _
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Filter
open scoped ContDiff Topology
namespace SR
namespace FS
open JP RM SM NF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zpN (i:A.centers) (F n:M→ Space) (p:M):Space:=
  sC.symm (zaQ
    (zaa dx (sC ∘ A.zab i F)
      (pI (chart (i:M) p)))
    (zaa dy (sC ∘ A.zab i F)
      (pI (chart (i:M) p))) (sC (n p)))
lemma ZDO (i:A.centers) (n:M→ Space) {p:M}
    (hp:p∈ (chart (i:M)).source):
    A.zmV i n (pI (chart (i:M) p))=
      (A.weight i p)^2 • sC (n p):=by
  simp [zmV,localize,(chart (i:M)).map_source hp,
    (chart (i:M)).left_inv hp]
lemma ZPm (i:A.centers) (F n:M→ Space) (p:M):
    restore (i:M) (A.outer i)
      ((sC.symm ∘ A.zl2 i F n) ∘ pI) p=
        (A.weight i p)^2 • A.zpN i F n p:=by
  by_cases hs:p∈ (chart (i:M)).source
  · simp only [restore,indicator_of_mem hs,Function.comp_apply]
    by_cases hz:A.weight i p=0
    · have hx:A.zaY i (pI (chart (i:M) p))=0:=by
        simp [zaY,zbk,(chart (i:M)).map_source hs,
          (chart (i:M)).left_inv hs,hz]
      simp [A.zL3 i F n hx,hz]
    · have hp:=subset_tsupport (A.weight i) hz
      rw [A.outer_one i p hp,one_smul,zl2,
        A.ZDO i n hs,(zmh _ _).map_smul,
        map_smul]
      rfl
  · have hz:A.weight i p=0:=image_eq_zero_of_notMem_tsupport
      (fun hp=>hs (A.weight_support i hp))
    simp [restore,hs,hz]
lemma ZL3 (F n:M→ Space) (p:M):
    A.ze7 F n p=
      ∑ i:A.centers,(A.weight i p)^2 • A.zpN i F n p:=by
  unfold ze7 zff
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact A.ZPm i F n p
lemma ZL6 (F n:M→ Space) (p:M):
    A.ze7 F n p - n p=
      ∑ i:A.centers,(A.weight i p)^2 • (A.zpN i F n p - n p):=by
  rw [A.ZL3]
  simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,A.partition,one_smul]
lemma ZL5 (F n:M→ Space) (p:M) {ε:ℝ}
    (hlocal: ∀ i:A.centers,A.weight i p≠ 0→
      ‖A.zpN i F n p - n p‖ ≤ ε):
    ‖A.ze7 F n p - n p‖ ≤ ε:=by
  rw [A.ZL6]
  calc
    _≤ ∑ i:A.centers,‖(A.weight i p)^2 • (A.zpN i F n p - n p)‖ :=
      norm_sum_le _ _
    _≤ ∑ i:A.centers,(A.weight i p)^2 * ε:=by
      apply Finset.sum_le_sum
      intro i _
      by_cases hz:A.weight i p=0
      · simp [hz]
      · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hlocal i hz) (sq_nonneg _)
    _=ε:=by rw [← Finset.sum_mul,A.partition,one_mul]
lemma ZL4 (F n:M→ Space) (p:M)
    (hn:‖n p‖ =1) (hclose:‖A.ze7 F n p - n p‖ < 1):
    A.ze7 F n p≠ 0:=by
  intro hz
  simp [hz,hn] at hclose
end SmoothingAtlas
end FS
end SR
namespace SR
namespace za2
open RM NF VF
lemma ZpA {X:Type*} [TopologicalSpace X] [CompactSpace X]
    {A B n:X→ Vec} (hA:Continuous A) (hB:Continuous B) (hn:Continuous n)
    (hD: ∀ x,gramDet (A x) (B x)≠ 0)
    (hunit: ∀ x,n x ⬝ᵥ n x=1)
    (hAn: ∀ x,A x ⬝ᵥ n x=0) (hBn: ∀ x,B x ⬝ᵥ n x=0)
    {ε:ℝ} (hε:0 < ε):
    ∃ δ:ℝ,0 < δ∧ ∀ x,∀ A' B':Vec,
      ‖A'-A x‖ < δ→ ‖B'-B x‖ < δ→
      gramDet A' B'≠ 0∧‖zaQ A' B' (n x)-n x‖ < ε:=by
  let J:X→ zbI:=fun x=> ![A x,B x,n x,0,0]
  have hJ:Continuous J:=by
    apply continuous_pi
    intro i
    fin_cases i
    · exact hA
    · exact hB
    · exact hn
    · exact continuous_const
    · exact continuous_const
  have he (x:X):zpg (J x)=n x:=
    zxv _ _ _ (hAn x) (hBn x)
  have hreg:Set.range J ⊆ zcG:=by
    rintro _ ⟨x,rfl⟩
    refine ⟨hD x,?_⟩
    rw [he]
    intro hz
    have hh:=hunit x
    norm_num [hz] at hh
  have hK:=isCompact_range hJ
  obtain ⟨r,hr,hsub⟩:=hK.exists_cthickening_subset_open zz1 hreg
  have hc:ContinuousOn zpg (Metric.cthickening r (Set.range J)):=
    fun H hH=>(zyW (hsub hH).1).continuousAt.continuousWithinAt
  obtain ⟨d,hd,hclose⟩:=Metric.uniformContinuousOn_iff.mp
    (hK.cthickening.uniformContinuousOn_of_continuous hc) ε hε
  refine ⟨min r d,lt_min hr hd,?_⟩
  intro x A' B' hA' hB'
  let H:zbI:= ![A',B',n x,0,0]
  have herr:‖H-J x‖ < min r d:=by
    have hbnd:‖H-J x‖ ≤ max ‖A'-A x‖ ‖B'-B x‖ :=by
      apply (pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg _) (le_max_left _ _))).mpr
      intro i
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
      · simp [H,J]
      · simp [H,J]
      · simp [H,J]
    exact hbnd.trans_lt (max_lt hA' hB')
  have hH:H∈ Metric.cthickening r (Set.range J):=
    Metric.thickening_subset_cthickening r (Set.range J)
      (Metric.mem_thickening_iff.mpr ⟨J x,mem_range_self x,by
        simpa only [dist_eq_norm] using herr.trans_le (min_le_left r d)⟩)
  have hJ':J x∈ Metric.cthickening r (Set.range J):=
    Metric.self_subset_cthickening (Set.range J) (mem_range_self x)
  have hh:=hclose H hH (J x) hJ' (by
    simpa only [dist_eq_norm] using herr.trans_le (min_le_right r d))
  refine ⟨(hsub hH).1,?_⟩
  change ‖zpg H-n x‖ < ε
  simpa only [dist_eq_norm,he] using hh
end za2
end SR
end
section
open Set Manifold
open scoped ContDiff
namespace SR
namespace zcR
lemma ZM3 {u:Space} (hu:u≠ 0):‖zdr u‖ =1:=by
  rw [zdr,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
lemma ZM2 {u v:Space} (hu:u≠ 0) (hv:‖v‖ =1):
    ‖zdr u-v‖ ≤ 2*‖u-v‖ :=by
  have hn:0 < ‖u‖ :=norm_pos_iff.mpr hu
  have he:‖zdr u-u‖ = |1-‖u‖| :=by
    have he:‖u‖⁻¹ • u-u=(‖u‖⁻¹-1) • u:=by rw [sub_smul,one_smul]
    rw [zdr,he,norm_smul,Real.norm_eq_abs]
    calc
      |‖u‖⁻¹-1| *‖u‖ = |(‖u‖⁻¹-1)*‖u‖| :=by rw [abs_mul,abs_of_nonneg hn.le]
      _= |1-‖u‖| :=by congr 1; field_simp
  have habs: |1-‖u‖| ≤ ‖u-v‖ :=by
    rw [abs_sub_comm,← hv]
    exact abs_norm_sub_norm_le u v
  calc
    ‖zdr u-v‖ ≤ ‖zdr u-u‖+‖u-v‖ :=norm_sub_le_norm_sub_add_norm_sub _ _ _
    _≤ 2*‖u-v‖ :=by rw [he]; linarith
end zcR
end SR
namespace SR
namespace FS
open JP RM SM NF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zip {F n:M→ Space} {U:Set M}
    (hF:ContMDiff pM sM ∞ F) (hn:ContMDiff pM sM ∞ n)
    (hD: ∀ i x,x∈ tsupport (A.zaY i)→
      gramDet (zaa dx (sC ∘ A.zab i F) x)
        (zaa dy (sC ∘ A.zab i F) x)≠ 0)
    (hne: ∀ p∈ U,A.ze7 F n p≠ 0):
    ContMDiffOn pM sM ∞ (A.zef F n) U∧
      (∀ p∈ U,‖A.zef F n p‖ =1)∧
      (∀ p∈ U,∀ v:TangentSpace pM p,
        inner ℝ (zbB F p v) (A.zef F n p)=0):=by
  have hP:=A.zNN hF hn hD
  refine ⟨?_,?_,?_⟩
  · intro p hp
    exact ((zcR.zBa (hne p hp)).contMDiffAt.comp p (hP p)).contMDiffWithinAt
  · intro p hp
    exact zcR.ZM3 (hne p hp)
  · intro p hp v
    change inner ℝ (zbB F p v)
      (‖A.ze7 F n p‖⁻¹ • A.ze7 F n p)=0
    have hh:=A.Zdr hF n hD p v
    change inner ℝ (zbB F p v) (A.ze7 F n p)=0 at hh
    rw [real_inner_smul_right,hh,mul_zero]
omit [CompactSpace M] in
lemma ZWw {F n:M→ Space} {p:M} {δ:ℝ}
    (hn:‖n p‖ =1) (hδ:δ < 1)
    (hlocal: ∀ i:A.centers,A.weight i p≠ 0→
      ‖A.zpN i F n p - n p‖ ≤ δ):
    A.ze7 F n p≠ 0∧
      ‖A.zef F n p-n p‖ ≤ 2*δ:=by
  have hb:=A.ZL5 F n p hlocal
  have hne:=A.ZL4 F n p hn (hb.trans_lt hδ)
  exact ⟨hne,(zcR.ZM2 hne hn).trans
    (mul_le_mul_of_nonneg_left hb (by norm_num))⟩
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP RM SM NF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zou (i:A.centers) {F n:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hn:ContMDiff pM sM ∞ n)
    (hunit: ∀ p,‖n p‖ =1)
    (hN: ∀ p v,inner ℝ (zbB F p v) (n p)=0)
    (hD: ∀ p∈ tsupport (A.weight i),
      gramDet (zaa dx (sC ∘ A.zab i F)
        (pI (chart (i:M) p)))
      (zaa dy (sC ∘ A.zab i F)
        (pI (chart (i:M) p)))≠ 0)
    {ε:ℝ} (hε:0 < ε):
    ∃ δ:ℝ,0 < δ∧ ∀ G:M→ Space,∀ p∈ tsupport (A.weight i),
      ‖zaa dx (sC ∘ A.zab i G)
        (pI (chart (i:M) p))-
        zaa dx (sC ∘ A.zab i F)
        (pI (chart (i:M) p))‖ < δ→
      ‖zaa dy (sC ∘ A.zab i G)
        (pI (chart (i:M) p))-
        zaa dy (sC ∘ A.zab i F)
        (pI (chart (i:M) p))‖ < δ→
      ‖A.zpN i G n p-n p‖ < ε:=by
  let S:={p:M // p∈ tsupport (A.weight i)}
  let:CompactSpace S:=isCompact_iff_compactSpace.mp (isClosed_tsupport (A.weight i)).isCompact
  let c:S→ SM.Base:=fun p=>pI (chart (i:M) p.1)
  have hc:Continuous c:=pI.continuous.comp
    (((chart (i:M)).continuousOn.mono (A.weight_support i)).domRestrict)
  have hread:=sC.contDiff.comp (A.zbl i hF)
  have hX:=(zbK hread dx).continuous.comp hc
  have hY:=(zbK hread dy).continuous.comp hc
  have hnn:Continuous (fun p:S=>sC (n p.1)):=
    sC.continuous.comp (hn.continuous.comp continuous_subtype_val)
  let L:=‖sC.symm.toContinuousLinearMap‖
  have hL:0≤ L:=norm_nonneg _
  obtain ⟨δ,hδ,hnear⟩:=za2.ZpA hX hY hnn
    (fun p=>hD p.1 p.2) (fun p=>by
      rw [zeQ,real_inner_self_eq_norm_sq,hunit]; norm_num)
    (fun p=>A.zHF i hF n hN p.2 dx)
    (fun p=>A.zHF i hF n hN p.2 dy) (div_pos hε (by positivity:0 < L+1))
  refine ⟨δ,hδ,?_⟩
  intro G p hp hx hy
  have hh:=(hnear ⟨p,hp⟩ _ _ hx hy).2
  let r:=zaQ
    (zaa dx (sC ∘ A.zab i G) (c ⟨p,hp⟩))
    (zaa dy (sC ∘ A.zab i G) (c ⟨p,hp⟩))
    (sC (n p))-sC (n p)
  change ‖r‖ < ε/(L+1) at hh
  have he:A.zpN i G n p-n p=sC.symm r:=by
    simp only [r,zpN,map_sub,ContinuousLinearEquiv.symm_apply_apply,c]
  rw [he]
  calc
    ‖sC.symm r‖ ≤ L*‖r‖ :=sC.symm.toContinuousLinearMap.le_opNorm r
    _≤ (L+1)*‖r‖ :=mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (L+1)*(ε/(L+1)):=mul_lt_mul_of_pos_left hh (by positivity)
    _=ε:=mul_div_cancel₀ _ (by positivity)
lemma zSH {F n:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hn:ContMDiff pM sM ∞ n)
    (hunit: ∀ p,‖n p‖ =1)
    (hN: ∀ p v,inner ℝ (zbB F p v) (n p)=0)
    (hD: ∀ i p,p∈ tsupport (A.weight i)→
      gramDet (zaa dx (sC ∘ A.zab i F)
        (pI (chart (i:M) p)))
      (zaa dy (sC ∘ A.zab i F)
        (pI (chart (i:M) p)))≠ 0)
    {ε:ℝ} (hε:0 < ε):
    ∃ δ:ℝ,0 < δ∧ ∀ G:M→ Space,∀ p:M,
      (∀ i:A.centers,A.weight i p≠ 0→ ∀ v∈ ({dx,dy}:Set SM.Base),
        ‖zaa v (sC ∘ A.zab i G)
          (pI (chart (i:M) p))-
          zaa v (sC ∘ A.zab i F)
          (pI (chart (i:M) p))‖ < δ)→
      A.ze7 G n p≠ 0∧
        ‖A.zef G n p-n p‖ < ε:=by
  classical
  let η:=min (1/2:ℝ) (ε/3)
  have hη:0 < η:=lt_min (by norm_num) (by positivity)
  have hi:=fun i=>A.Zou i hF hn hunit hN (hD i) hη
  choose d hd hnear using hi
  obtain ⟨δ,hδ,_,hle⟩:=zgo d hd
  refine ⟨δ,hδ,?_⟩
  intro G p hp
  have hh:=A.ZWw (F:=G) (p:=p) (hunit p)
    (lt_of_le_of_lt (min_le_left _ _) (by norm_num:(1/2:ℝ)<1)) (fun i hz=>
      (hnear i G p (subset_tsupport _ hz)
        ((hp i hz dx (by simp)).trans_le (hle i))
        ((hp i hz dy (by simp)).trans_le (hle i))).le)
  exact ⟨hh.1,hh.2.trans_lt (by have:=min_le_right (1/2:ℝ) (ε/3); dsimp [η] at *; linarith)⟩
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Filter
open scoped ContDiff Topology
namespace SR
namespace FS
open JP RM SM NF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma zAS {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (hI: ∀ p,Function.Injective (zbB F p))
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    (i:A.centers) {p:M} (hp:p∈ tsupport (A.weight i)):
    gramDet (zaa dx (sC ∘ A.zab i F)
      (pI (chart (i:M) p)))
    (zaa dy (sC ∘ A.zab i F)
      (pI (chart (i:M) p)))≠ 0:=by
  have he:=A.zki F i (houter i) hp
  change gramDet (fderiv ℝ (sC ∘ A.zab i F) _ dx)
    (fderiv ℝ (sC ∘ A.zab i F) _ dy)≠ 0
  rw [he.fderiv_eq]
  apply zfX
  apply ztL hF hI (i:M)
  change pI (chart (i:M) p)∈ (ccV (i:M)).target
  rw [zuL]
  exact (ccV (i:M)).map_source (A.weight_support i hp)
lemma ZcD {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (hI: ∀ p,Function.Injective (zbB F p))
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    (i:A.centers) {x:SM.Base} (hx:x∈ tsupport (A.zaY i)):
    gramDet (zaa dx (sC ∘ A.zab i F) x)
      (zaa dy (sC ∘ A.zab i F) x)≠ 0:=by
  have hh:=(A.zer i).tsupport_subset hx
  rcases hh with ⟨q,hq,rfl⟩
  rcases hq with ⟨p,hp,rfl⟩
  exact A.zAS hF hI houter i hp
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace SR
namespace FS
open JP
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma ZWW (i:A.centers) (F:M→ Space)
    {p:M} (hp:p∈ (chart (i:M)).source)
    (houter:A.outer i=ᶠ[𝓝 p] fun _=>(1:ℝ)):
    F=ᶠ[𝓝 p] A.zay i F ∘ chart (i:M):=by
  filter_upwards [(chart (i:M)).open_source.mem_nhds hp,houter] with q hq hone
  simp only [Function.comp_apply,zay,localize,
    indicator_of_mem ((chart (i:M)).map_source hq),
    (chart (i:M)).left_inv hq,hone,one_pow,one_smul]
lemma ZWX (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    {p:M} (hp:p∈ (chart (i:M)).source)
    (houter:A.outer i=ᶠ[𝓝 p] fun _=>(1:ℝ)):
    zbB F p=(fderiv ℝ (A.zay i F) (chart (i:M) p)).comp
      (zbB (chart (i:M)) p):=by
  have hc:=((chart_smooth (i:M)) p hp).contMDiffAt
    ((chart (i:M)).open_source.mem_nhds hp)
  have he:=A.ZWW i F hp houter
  unfold zbB
  rw [he.mfderiv_eq,mfderiv_comp p
    ((A.zcx i hF).differentiable (by simp) _).mdifferentiableAt
    (hc.mdifferentiableAt (by simp)),mfderiv_eq_fderiv]
  rfl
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
lemma zKw {u v:Vec}
    (hu:u ⬝ᵥ u=1) (hv:v ⬝ᵥ v=1) (hne:u≠ -v): -1 < u ⬝ᵥ v:=by
  have hsum:u+v≠ 0:=by
    intro hz
    exact hne (eq_neg_of_add_eq_zero_left hz)
  have hp:=zhu hsum
  simp only [add_dotProduct,dotProduct_add,hu,hv,dotProduct_comm v u] at hp
  linarith
lemma zXo {u v w:Vec} {t:ℝ}
    (ht:t∈ Icc (0:ℝ) 1) (hu:0 < w ⬝ᵥ u) (hv:0 < w ⬝ᵥ v):
    0 < w ⬝ᵥ first u v t:=by
  have hp:0 < w ⬝ᵥ blend u v t:=by
    simp only [blend,dotProduct_add,dotProduct_smul,smul_eq_mul]
    by_cases ht0:t=0
    · simpa only [ht0,sub_zero,one_mul,zero_mul,add_zero] using hu
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr ht.2) hu.le) (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm ht0)) hv)
  have hn:blend u v t≠ 0:=by
    intro hz
    rw [hz,dotProduct_zero] at hp
    exact lt_irrefl 0 hp
  change 0 < w ⬝ᵥ normalize (blend u v t)
  rw [normalize,dotProduct_smul]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (zhu hn))) hp
end VF
end SR
end
section
open Set Manifold Filter
open scoped ContDiff Topology
namespace SR
namespace VF
open NF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
lemma ZyS {a b:M→ Vec} {t:M→ ℝ} {p:M}
    (ha:ContMDiffAt pM 𝓘(ℝ,Vec) ∞ a p)
    (hb:ContMDiffAt pM 𝓘(ℝ,Vec) ∞ b p)
    (ht:ContMDiffAt pM 𝓘(ℝ) ∞ t p)
    (ha1:a p ⬝ᵥ a p=1) (hb1:b p ⬝ᵥ b p=1)
    (hne:a p≠ -b p) (htr:t p∈ Icc (0:ℝ) 1):
    ContMDiffAt pM 𝓘(ℝ,Vec) ∞ (fun x=>first (a x) (b x) (t x)) p:=by
  let H:Vec × (Vec × ℝ)→ Vec:=fun x=>first x.1 x.2.1 x.2.2
  have hH:ContDiffAt ℝ ∞ H (a p,b p,t p):=
    zLd contDiffAt_fst (contDiffAt_snd.fst) (contDiffAt_snd.snd)
      ha1 hb1 (zKw ha1 hb1 hne) htr
  have hm:ContMDiffAt 𝓘(ℝ,Vec × (Vec × ℝ)) 𝓘(ℝ,Vec) ∞ H (a p,b p,t p):=
    hH.contMDiffAt
  have hout:=hm.comp (g:=H) p (ha.prodMk_space (hb.prodMk_space ht))
  exact hout
lemma ZGg {U V:Set M} (hU:IsOpen U) (hV:IsOpen V)
    {a b:M→ Vec} {chi:M→ ℝ}
    (ha:ContMDiffOn pM 𝓘(ℝ,Vec) ∞ a U)
    (hb:ContMDiffOn pM 𝓘(ℝ,Vec) ∞ b V)
    (hchi:ContMDiff pM 𝓘(ℝ) ∞ chi)
    (hchiu:tsupport chi ⊆ U) (hchiv:tsupport (fun x=>1-chi x) ⊆ V)
    (hchi01: ∀ x,chi x∈ Icc (0:ℝ) 1)
    (ha1: ∀ x∈ U,a x ⬝ᵥ a x=1) (hb1: ∀ x∈ V,b x ⬝ᵥ b x=1)
    (hne: ∀ x∈ U ∩ V,b x≠ -a x):
    let g:=fun x=>first (b x) (a x) (chi x)
    ContMDiff pM 𝓘(ℝ,Vec) ∞ g∧(∀ x,g x ⬝ᵥ g x=1)∧
      (∀ x,chi x=1→ g x=a x)∧(∀ x,chi x=0→ g x=b x)∧
      (∀ x (w:Vec),(x∈ U→ w ⬝ᵥ a x=0)→
        (x∈ V→ w ⬝ᵥ b x=0)→ w ⬝ᵥ g x=0)∧
      (∀ x (w:Vec),(x∈ U→ 0 < w ⬝ᵥ a x)→
        (x∈ V→ 0 < w ⬝ᵥ b x)→ 0 < w ⬝ᵥ g x):=by
  dsimp only
  have ha_mem (x:M) (hx:chi x≠ 0):x∈ U:=
    hchiu (subset_tsupport chi hx)
  have hb_mem (x:M) (hx:chi x≠ 1):x∈ V:=by
    apply hchiv
    apply subset_tsupport
    change 1-chi x≠ 0
    exact sub_ne_zero.mpr (Ne.symm hx)
  have ha_eq (x:M) (hx:chi x=1):first (b x) (a x) (chi x)=a x:=by
    rw [hx,zLc (ha1 x (ha_mem x (by simpa only [hx] using one_ne_zero)))]
  have hb_eq (x:M) (hx:chi x=0):first (b x) (a x) (chi x)=b x:=by
    rw [hx,zzF (hb1 x (hb_mem x (by simpa only [hx] using zero_ne_one)))]
  refine ⟨?_,?_,ha_eq,hb_eq,?_,?_⟩
  · intro x
    by_cases hxU:x∈ U
    · by_cases hxV:x∈ V
      · exact ZyS (hb.contMDiffAt (hV.mem_nhds hxV))
          (ha.contMDiffAt (hU.mem_nhds hxU)) (hchi x) (hb1 x hxV) (ha1 x hxU)
          (hne x ⟨hxU,hxV⟩) (hchi01 x)
      · have hz:(fun y=>1-chi y)=ᶠ[𝓝 x] 0:=
          notMem_tsupport_iff_eventuallyEq.mp (fun hs=>hxV (hchiv hs))
        apply (ha.contMDiffAt (hU.mem_nhds hxU)).congr_of_eventuallyEq
        filter_upwards [hz] with y hy
        exact ha_eq y (sub_eq_zero.mp hy).symm
    · have hz:chi=ᶠ[𝓝 x] 0:=
        notMem_tsupport_iff_eventuallyEq.mp (fun hs=>hxU (hchiu hs))
      have hxV:x∈ V:=hb_mem x (by rw [hz.eq_of_nhds]; exact zero_ne_one)
      apply (hb.contMDiffAt (hV.mem_nhds hxV)).congr_of_eventuallyEq
      filter_upwards [hz] with y hy
      exact hb_eq y hy
  · intro x
    by_cases h0:chi x=0
    · rw [hb_eq x h0]; exact hb1 x (hb_mem x (by rw [h0]; exact zero_ne_one))
    by_cases h1:chi x=1
    · rw [ha_eq x h1]; exact ha1 x (ha_mem x h0)
    exact zEi (hb1 x (hb_mem x h1)) (ha1 x (ha_mem x h0))
      (zKw (hb1 x (hb_mem x h1)) (ha1 x (ha_mem x h0))
        (hne x ⟨ha_mem x h0,hb_mem x h1⟩)) (hchi01 x)
  · intro x w hwa hwb
    by_cases h0:chi x=0
    · rw [hb_eq x h0]; exact hwb (hb_mem x (by rw [h0]; exact zero_ne_one))
    by_cases h1:chi x=1
    · rw [ha_eq x h1]; exact hwa (ha_mem x h0)
    exact zoU (hwb (hb_mem x h1)) (hwa (ha_mem x h0)) _
  · intro x w hwa hwb
    by_cases h0:chi x=0
    · rw [hb_eq x h0]; exact hwb (hb_mem x (by rw [h0]; exact zero_ne_one))
    by_cases h1:chi x=1
    · rw [ha_eq x h1]; exact hwa (ha_mem x h0)
    exact zXo (hchi01 x) (hwb (hb_mem x h1)) (hwa (ha_mem x h0))
end VF
end SR
end
section
open Set Manifold Filter
open scoped ContDiff Topology
namespace SR
open RM VF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
lemma zUC {v:Space} (hv:‖v‖ =1):
    sC v ⬝ᵥ sC v=1:=by
  rw [zeQ,real_inner_self_eq_norm_sq,hv]
  norm_num
lemma ZaJ {v:NF.Vec} (hv:v ⬝ᵥ v=1):
    ‖sC.symm v‖ =1:=by
  have he:‖sC.symm v‖^2=(1:ℝ)^2:=by
    rw [← real_inner_self_eq_norm_sq,← zeQ,
      ContinuousLinearEquiv.apply_symm_apply,hv,one_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp he
lemma ZKZ {F a b:M→ Space} {U V:Set M}
    (hU:IsOpen U) (hV:IsOpen V)
    (ha:ContMDiffOn pM sM ∞ a U)
    (hb:ContMDiffOn pM sM ∞ b V)
    (ha1: ∀ p∈ U,‖a p‖ =1) (hb1: ∀ p∈ V,‖b p‖ =1)
    (haN: ∀ p∈ U,∀ v:TangentSpace pM p,
      inner ℝ (zbB F p v) (a p)=0)
    (hbN: ∀ p∈ V,∀ v:TangentSpace pM p,
      inner ℝ (zbB F p v) (b p)=0)
    (hne: ∀ p∈ U ∩ V,b p≠ -a p)
    {chi:M→ ℝ} (hchi:ContMDiff pM 𝓘(ℝ) ∞ chi)
    (hchiu:tsupport chi ⊆ U) (hchiv:tsupport (fun p=>1-chi p) ⊆ V)
    (hchi01: ∀ p,chi p∈ Icc (0:ℝ) 1):
    ∃ N:zct F,
      (∀ p,chi p=1→ N.vector p=a p)∧
      (∀ p,chi p=0→ N.vector p=b p)∧
      (∀ p (w:Space),(p∈ U→ 0 < inner ℝ w (a p))→
        (p∈ V→ 0 < inner ℝ w (b p))→ 0 < inner ℝ w (N.vector p)):=by
  let ac:=sC ∘ a
  let bc:=sC ∘ b
  have hac:ContMDiffOn pM 𝓘(ℝ,NF.Vec) ∞ ac U:=
    sC.contDiff.contMDiff.comp_contMDiffOn ha
  have hbc:ContMDiffOn pM 𝓘(ℝ,NF.Vec) ∞ bc V:=
    sC.contDiff.contMDiff.comp_contMDiffOn hb
  have hne': ∀ p∈ U ∩ V,bc p≠ -ac p:=by
    intro p hp hh
    apply hne p hp
    apply sC.injective
    simpa only [ac,bc,Function.comp_apply,map_neg] using hh
  obtain ⟨hsmooth,hunit,h1,h0,hperp,hpos⟩:=ZGg hU hV hac hbc hchi hchiu hchiv
    hchi01 (fun p hp=>zUC (ha1 p hp))
    (fun p hp=>zUC (hb1 p hp)) hne'
  let n:M→ Space:=fun p=>sC.symm (first (bc p) (ac p) (chi p))
  let hn:zct F:={
    vector:=n
    smooth:=sC.symm.contDiff.contMDiff.comp hsmooth
    unit:=fun p=>ZaJ (hunit p)
    normal:=by
      intro p v
      change inner ℝ (zbB F p v) (n p)=0
      rw [← zeQ]
      change sC (zbB F p v) ⬝ᵥ first (bc p) (ac p) (chi p)=0
      apply hperp
      · intro hp
        exact (zeQ _ _).trans (haN p hp v)
      · intro hp
        exact (zeQ _ _).trans (hbN p hp v)
  }
  refine ⟨hn,?_,?_,?_⟩
  · intro p hp
    change sC.symm (first (bc p) (ac p) (chi p))=a p
    exact (congrArg sC.symm (h1 p hp)).trans
      (sC.symm_apply_apply (a p))
  · intro p hp
    change sC.symm (first (bc p) (ac p) (chi p))=b p
    exact (congrArg sC.symm (h0 p hp)).trans
      (sC.symm_apply_apply (b p))
  · intro p w hwa hwb
    change inner ℝ w (n p) > 0
    rw [← zeQ]
    change 0 < sC w ⬝ᵥ first (bc p) (ac p) (chi p)
    apply hpos
    · intro hp
      simpa only [ac,Function.comp_apply,zeQ] using hwa hp
    · intro hp
      simpa only [bc,Function.comp_apply,zeQ] using hwb hp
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
lemma ZI2 (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {p:M} (hp:p∈ (chart (i:M)).source)
    (houter:A.outer i=ᶠ[𝓝 p] fun _=>(1:ℝ))
    (hx:chart (i:M) p∈ e.source) (n:NF.Vec)
    (hn: ∀ v:SM.Base,
      SM.zaa v (A.zao i e.symm F)
        (zac (e (chart (i:M) p))) ⬝ᵥ n=0)
    (v:TangentSpace pM p):
    inner ℝ (zbB F p v) (sC.symm n)=0:=by
  let x:=chart (i:M) p
  let H:JP.Base→ JP.Space:=
    (sC ∘ A.zay i F) ∘ e.symm
  have hH:ContDiff ℝ ∞ H:=
    (sC.contDiff.comp (A.zcx i hF)).comp hi
  have hHnormal (u:JP.Base):fderiv ℝ H (e x) u ⬝ᵥ n=0:=by
    have hh:=hn (zac u)
    change fderiv ℝ (H ∘ zac.symm) (zac (e x)) (zac u) ⬝ᵥ n=0 at hh
    rw [fderiv_comp _ (hH.differentiable (by simp) _) zac.symm.differentiableAt,
      zac.symm.fderiv,ContinuousLinearMap.comp_apply] at hh
    simpa only [zac.symm_apply_apply,ContinuousLinearEquiv.coe_coe] using hh
  have hrel:H ∘ e=ᶠ[𝓝 x] sC ∘ A.zay i F:=by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    simp only [H,Function.comp_apply,e.left_inv hy]
  have hd:=hrel.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp x (hH.differentiable (by simp) _) (he.differentiable (by simp) _)] at hd
  have hd':=fderiv_comp x sC.differentiableAt
    ((A.zcx i hF).differentiable (by simp) _)
  rw [sC.fderiv] at hd'
  have hnormal (u:JP.Base):
      sC (fderiv ℝ (A.zay i F) x u) ⬝ᵥ n=0:=by
    have hh:=hHnormal (fderiv ℝ e x u)
    have hh':=congrArg (fun L:JP.Base→L[ℝ] JP.Space=>L u) hd
    rw [hd'] at hh'
    change fderiv ℝ H (e x) (fderiv ℝ e x u)=
      sC (fderiv ℝ (A.zay i F) x u) at hh'
    rw [← hh']
    exact hh
  rw [← zeQ,sC.apply_symm_apply,
    A.ZWX i hF hp houter]
  exact hnormal (zbB (chart (i:M)) p v)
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
lemma ZIK (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {U:Set SM.Base} {W:Set M} {n:SM.Base→ NF.Vec}
    (hn:ContDiffOn ℝ ∞ n U) (hnunit: ∀ x∈ U,n x ⬝ᵥ n x=1)
    (hnnormal: ∀ x∈ U,∀ v:SM.Base,
      SM.zaa v (A.zao i e.symm F) x ⬝ᵥ n x=0)
    (hW:W ⊆ (chart (i:M)).source)
    (hWe:MapsTo (chart (i:M)) W e.source)
    (hWU:MapsTo (fun p=>zac (e (chart (i:M) p))) W U)
    (houter: ∀ p∈ W,A.outer i=ᶠ[𝓝 p] fun _=>(1:ℝ)):
    ContMDiffOn pM sM ∞ (A.zm7 i e n) W∧
      (∀ p∈ W,‖A.zm7 i e n p‖ =1)∧
      ∀ p∈ W,∀ v:TangentSpace pM p,
        inner ℝ (zbB F p v) (A.zm7 i e n p)=0:=by
  have hcoord:ContMDiffOn pM 𝓘(ℝ,SM.Base) ∞
      (fun p=>zac (e (chart (i:M) p))) W:=
    (zac.contDiff.comp he).contMDiff.comp_contMDiffOn ((chart_smooth (i:M)).mono hW)
  have hlift:=sC.symm.contDiff.contMDiff.comp_contMDiffOn
    (hn.contMDiffOn.comp hcoord hWU)
  refine ⟨hlift,?_,?_⟩
  · intro p hp
    exact ZaJ (hnunit _ (hWU hp))
  · intro p hp v
    exact A.ZI2 i hF e he hi (hW hp) (houter p hp) (hWe hp)
      (n (zac (e (chart (i:M) p)))) (hnnormal _ (hWU hp)) v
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
lemma ZJe (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {U₀:Set SM.Base} (hU₀:IsOpen U₀) {ν:SM.Base→ NF.Vec}
    (hν:ContDiffOn ℝ ∞ ν U₀) (hunit: ∀ x∈ U₀,ν x ⬝ᵥ ν x=1)
    (hnormal: ∀ x∈ U₀,∀ v:SM.Base,
      SM.zaa v (A.zao i e.symm F) x ⬝ᵥ ν x=0)
    {K:Set M}
    (hKs:K ⊆ (chart (i:M)).source)
    (hKe:MapsTo (chart (i:M)) K e.source)
    (hKU:MapsTo (fun p=>zac (e (chart (i:M) p))) K U₀)
    (hKw: ∀ p∈ K,A.weight i p≠ 0):
    ∃ U:Set M,IsOpen U∧K ⊆ U∧U ⊆ (chart (i:M)).source∧
      MapsTo (chart (i:M)) U e.source∧
      MapsTo (fun p=>zac (e (chart (i:M) p))) U U₀∧
      ContMDiffOn pM sM ∞ (A.zm7 i e ν) U∧
      (∀ p∈ U,‖A.zm7 i e ν p‖ =1)∧
      ∀ p∈ U,∀ v:TangentSpace pM p,
        inner ℝ (zbB F p v) (A.zm7 i e ν p)=0:=by
  let V:=e.source ∩ (fun x=>zac (e x)) ⁻¹' U₀
  have hV:IsOpen V:=e.open_source.inter
    (hU₀.preimage (zac.continuous.comp he.continuous))
  let U:=((chart (i:M)).source ∩ (chart (i:M)) ⁻¹' V) ∩ {p | A.weight i p≠ 0}
  have hU:IsOpen U:=((chart (i:M)).isOpen_inter_preimage hV).inter
    (isOpen_ne.preimage (A.weight_smooth i).continuous)
  have hKU':K ⊆ U:=fun p hp=>⟨⟨hKs hp,⟨hKe hp,hKU hp⟩⟩,hKw p hp⟩
  have hUs:U ⊆ (chart (i:M)).source:=fun _ hp=>hp.1.1
  have hUe:MapsTo (chart (i:M)) U e.source:=fun _ hp=>hp.1.2.1
  have hUU:MapsTo (fun p=>zac (e (chart (i:M) p))) U U₀:=fun _ hp=>hp.1.2.2
  obtain ⟨hs,hu,hn⟩:=A.ZIK i hF e he hi hν hunit hnormal hUs hUe hUU
    (fun p hp=>A.zxa i hp.2)
  exact ⟨U,hU,hKU',hUs,hUe,hUU,hs,hu,hn⟩
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [CompactSpace M]
lemma ZRG {U V:Set M} (hU:IsOpen U) (hV:IsOpen V)
    (hcover:U ∪ V=univ):
    ∃ χ:M→ ℝ,ContMDiff pM 𝓘(ℝ) ∞ χ∧
      tsupport χ ⊆ U∧tsupport (fun p=>1-χ p) ⊆ V∧
      ∀ p,χ p∈ Icc (0:ℝ) 1:=by
  have hd:Disjoint Uᶜ Vᶜ:=by
    apply disjoint_left.mpr
    intro p hpU hpV
    have hp:p∈ U ∪ V:=by rw [hcover]; trivial
    exact hp.elim hpU hpV
  obtain ⟨χ,hzero,hone,hrange⟩:=exists_contMDiffMap_zero_one_nhds_of_isClosed
    pM hU.isClosed_compl hV.isClosed_compl hd (n:=(⊤ :ℕ∞))
  refine ⟨χ,χ.contMDiff,?_,?_,hrange⟩
  · intro p hp
    by_contra hnot
    have hz:(χ:M→ ℝ)=ᶠ[𝓝 p] 0:=hzero.filter_mono (nhds_le_nhdsSet hnot)
    exact (notMem_tsupport_iff_eventuallyEq.mpr hz) hp
  · intro p hp
    by_contra hnot
    have ho:=hone.filter_mono (nhds_le_nhdsSet hnot)
    have hz:(fun q=>1-χ q)=ᶠ[𝓝 p] (0:M→ ℝ):=by
      filter_upwards [ho] with q hq
      simp only [hq,sub_self,Pi.zero_apply]
    exact (notMem_tsupport_iff_eventuallyEq.mpr hz) hp
end SR
end
section
open Set Manifold
open scoped ContDiff
namespace SR
open VF NF
variable {M κ:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
lemma zMv {w n:Vec} (hp:0 < w ⬝ᵥ n):
    n≠ -normalize w:=by
  have hw:w≠ 0:=zux hp
  have hs:0 < normalize w ⬝ᵥ w:=zsv (zhu hw)
  intro he
  rw [he,dotProduct_neg,dotProduct_comm w (normalize w)] at hp
  linarith
lemma ZK0 {F a b:M→ Space} {U V:Set M}
    (hU:IsOpen U) (hV:IsOpen V)
    (ha:ContMDiffOn pM sM ∞ a U)
    (hb:ContMDiffOn pM sM ∞ b V)
    (ha1: ∀ p∈ U,‖a p‖ =1) (hb1: ∀ p∈ V,‖b p‖ =1)
    (haN: ∀ p∈ U,∀ v:TangentSpace pM p,
      inner ℝ (zbB F p v) (a p)=0)
    (hbN: ∀ p∈ V,∀ v:TangentSpace pM p,
      inner ℝ (zbB F p v) (b p)=0)
    (hne: ∀ p∈ U ∩ V,b p≠ -a p)
    {χ:M→ ℝ} (hχ:ContMDiff pM 𝓘(ℝ) ∞ χ)
    (hχU:tsupport χ ⊆ U) (hχV:tsupport (fun p=>1-χ p) ⊆ V)
    (hχ01: ∀ p,χ p∈ Icc (0:ℝ) 1)
    (C:κ→ Set M) (B:κ→ M→ Vec)
    (haAvoid: ∀ k p,p∈ C k→ p∈ U→ sC (a p)≠ -normalize (B k p))
    (hbAvoid: ∀ k p,p∈ C k→ p∈ V→ sC (b p)≠ -normalize (B k p))
    (hpositive: ∀ k p,p∈ C k→ 0 < χ p→ χ p < 1→
      0 < inner ℝ (sC.symm (B k p)) (a p)∧
      0 < inner ℝ (sC.symm (B k p)) (b p)):
    ∃ N:zct F,
      (∀ p,χ p=1→ N.vector p=a p)∧
      (∀ p,χ p=0→ N.vector p=b p)∧
      ∀ k p,p∈ C k→ sC (N.vector p)≠ -normalize (B k p):=by
  obtain ⟨N,hNa,hNb,hNp⟩:=ZKZ hU hV ha hb ha1 hb1 haN hbN hne
    hχ hχU hχV hχ01
  refine ⟨N,hNa,hNb,?_⟩
  intro k p hp
  by_cases h0:χ p=0
  · rw [hNb p h0]
    apply hbAvoid k p hp
    apply hχV
    apply subset_tsupport
    change 1-χ p≠ 0
    simp only [h0,sub_zero,ne_eq,one_ne_zero,not_false_eq_true]
  by_cases h1:χ p=1
  · rw [hNa p h1]
    exact haAvoid k p hp (hχU (subset_tsupport χ (by change χ p≠ 0; rw [h1]; exact one_ne_zero)))
  have hpos:=hpositive k p hp (lt_of_le_of_ne (hχ01 p).1 (Ne.symm h0))
    (lt_of_le_of_ne (hχ01 p).2 h1)
  have hglobal:=hNp p (sC.symm (B k p)) (fun _=>hpos.1) (fun _=>hpos.2)
  apply zMv
  simpa only [← zeQ,sC.apply_symm_apply] using hglobal
end SR
end
section
open Set Manifold
open scoped ContDiff
namespace SR
open VF NF
variable {M κ:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [CompactSpace M]
lemma ZK1 {F a b:M→ Space} {U V:Set M}
    (hU:IsOpen U) (hV:IsOpen V)
    (ha:ContMDiffOn pM sM ∞ a U)
    (hb:ContMDiffOn pM sM ∞ b V)
    (ha1: ∀ p∈ U,‖a p‖ =1) (hb1: ∀ p∈ V,‖b p‖ =1)
    (haN: ∀ p∈ U,∀ v:TangentSpace pM p,
      inner ℝ (zbB F p v) (a p)=0)
    (hbN: ∀ p∈ V,∀ v:TangentSpace pM p,
      inner ℝ (zbB F p v) (b p)=0)
    (hne: ∀ p∈ U ∩ V,b p≠ -a p)
    (hcover:U ∪ V=univ)
    (C:κ→ Set M) (B:κ→ M→ Vec)
    (haAvoid: ∀ k p,p∈ C k→ p∈ U→ sC (a p)≠ -normalize (B k p))
    (hbAvoid: ∀ k p,p∈ C k→ p∈ V→ sC (b p)≠ -normalize (B k p))
    (hpositive: ∀ k p,p∈ C k→ p∈ U ∩ V→
      0 < inner ℝ (sC.symm (B k p)) (a p)∧
      0 < inner ℝ (sC.symm (B k p)) (b p)):
    ∃ N:zct F,
      (∀ p∈ U \ V,N.vector p=a p)∧
      (∀ p∈ V \ U,N.vector p=b p)∧
      ∀ k p,p∈ C k→ sC (N.vector p)≠ -normalize (B k p):=by
  obtain ⟨χ,hχ,hχU,hχV,hχ01⟩:=ZRG hU hV hcover
  obtain ⟨N,hNa,hNb,havoid⟩:=ZK0 hU hV ha hb ha1 hb1 haN hbN hne
    hχ hχU hχV hχ01 C B haAvoid hbAvoid (by
      intro k p hp h0 h1
      apply hpositive k p hp
      constructor
      · exact hχU (subset_tsupport χ (by change χ p≠ 0; exact h0.ne'))
      · apply hχV
        apply subset_tsupport
        change 1-χ p≠ 0
        linarith)
  refine ⟨N,?_,?_,havoid⟩
  · intro p hp
    apply hNa
    have hz:1-χ p=0:=image_eq_zero_of_notMem_tsupport (f:=fun q:M=>(1:ℝ)-χ q) (fun h=>hp.2 (hχV h))
    linarith
  · intro p hp
    exact hNb p (image_eq_zero_of_notMem_tsupport (fun h=>hp.2 (hχU h)))
end SR
end
section
open Set Manifold
open scoped ContDiff
namespace SR
variable {M κ:Type*} [TopologicalSpace M] [Fintype κ]
lemma ZGf {D U V:Set M} (hD:IsOpen D) (hU:IsOpen U) (hV:IsOpen V)
    (hDU:closure D ⊆ U) (hDV:Dᶜ ⊆ V)
    {a b:M→ Space} (ha:ContinuousOn a U) (hb:ContinuousOn b V)
    (hne: ∀ p∈ frontier D,b p≠ -a p)
    (C:κ→ Set M) (hC: ∀ k,IsClosed (C k)) (B:κ→ M→ Space)
    (hB: ∀ k,ContinuousOn (B k) (U ∩ V))
    (hpositive: ∀ k p,p∈ C k→ p∈ frontier D→
      0 < inner ℝ (B k p) (a p)∧0 < inner ℝ (B k p) (b p)):
    ∃ W:Set M,IsOpen W∧frontier D ⊆ W∧W ⊆ U ∩ V∧
      (∀ p∈ W,b p≠ -a p)∧
      ∀ k p,p∈ C k→ p∈ W→
        0 < inner ℝ (B k p) (a p)∧0 < inner ℝ (B k p) (b p):=by
  classical
  have hfUV:frontier D ⊆ U ∩ V:=by
    intro p hp
    refine ⟨hDU (frontier_subset_closure hp),hDV ?_⟩
    change p ∉ D
    simpa only [hD.interior_eq] using hp.2
  let Ω:=U ∩ V
  have hΩ:IsOpen Ω:=hU.inter hV
  let O:=Ω ∩ (fun p=>b p-(-a p)) ⁻¹' ({0}:Set Space)ᶜ
  have hO:IsOpen O:=((hb.mono inter_subset_right).sub
    (ha.mono inter_subset_left).neg).isOpen_inter_preimage hΩ isClosed_singleton.isOpen_compl
  let P:κ→ Set M:=fun k=>Ω ∩
    (fun p=>(inner ℝ (B k p) (a p),inner ℝ (B k p) (b p))) ⁻¹' (Ioi 0 ×ˢ Ioi 0)
  have hP (k:κ):IsOpen (P k):=
    (((hB k).inner (ha.mono inter_subset_left)).prodMk
      ((hB k).inner (hb.mono inter_subset_right))).isOpen_inter_preimage hΩ
      (isOpen_Ioi.prod isOpen_Ioi)
  let W:=O ∩ ⋂ k:κ,(C k)ᶜ ∪ P k
  refine ⟨W,hO.inter (isOpen_iInter_of_finite (fun k=>(hC k).isOpen_compl.union (hP k))),?_,?_,?_,?_⟩
  · intro p hp
    refine ⟨⟨hfUV hp,sub_ne_zero.mpr (hne p hp)⟩,mem_iInter.mpr ?_⟩
    intro k
    by_cases hpk:p∈ C k
    · exact Or.inr ⟨hfUV hp,hpositive k p hpk hp⟩
    · exact Or.inl hpk
  · exact fun _ hp=>hp.1.1
  · intro p hp
    exact sub_ne_zero.mp hp.1.2
  · intro k p hpC hpW
    exact (Or.resolve_left (mem_iInter.mp hpW.2 k) (not_not.mpr hpC)).2
end SR
end
section
open Set Manifold
open scoped ContDiff
namespace SR
open VF NF
variable {M κ:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [CompactSpace M] [Fintype κ]
lemma Zc8 {F a b:M→ Space} {D U V:Set M}
    (O:Set M) (hO:IsOpen O) (hfO:frontier D ⊆ O)
    (hD:IsOpen D) (hU:IsOpen U) (hV:IsOpen V)
    (hDU:closure D ⊆ U) (hDV:Dᶜ ⊆ V)
    (ha:ContMDiffOn pM sM ∞ a U)
    (hb:ContMDiffOn pM sM ∞ b V)
    (ha1: ∀ p∈ U,‖a p‖ =1) (hb1: ∀ p∈ V,‖b p‖ =1)
    (haN: ∀ p∈ U,∀ v:TangentSpace pM p,
      inner ℝ (zbB F p v) (a p)=0)
    (hbN: ∀ p∈ V,∀ v:TangentSpace pM p,
      inner ℝ (zbB F p v) (b p)=0)
    (hne: ∀ p∈ frontier D,b p≠ -a p)
    (C:κ→ Set M) (hC: ∀ k,IsClosed (C k)) (B:κ→ M→ Vec)
    (hB: ∀ k,ContinuousOn (B k) (U ∩ V))
    (haAvoid: ∀ k p,p∈ C k→ p∈ D→ sC (a p)≠ -normalize (B k p))
    (hbAvoid: ∀ k p,p∈ C k→ p ∉ closure D→ sC (b p)≠ -normalize (B k p))
    (hpositive: ∀ k p,p∈ C k→ p∈ frontier D→
      0 < inner ℝ (sC.symm (B k p)) (a p)∧
      0 < inner ℝ (sC.symm (B k p)) (b p)):
    ∃ W:Set M,IsOpen W∧frontier D ⊆ W∧W ⊆ O∧ ∃ N:zct F,
      (∀ p∈ D \ W,N.vector p=a p)∧
      (∀ p∈ (closure D)ᶜ \ W,N.vector p=b p)∧
      ∀ k p,p∈ C k→ sC (N.vector p)≠ -normalize (B k p):=by
  obtain ⟨W₀,hW₀,hfW₀,hW₀UV,hneW₀,hposW₀⟩:=ZGf hD hU hV hDU hDV
    ha.continuousOn hb.continuousOn hne C hC (fun k p=>sC.symm (B k p))
    (fun k=>sC.symm.continuous.comp_continuousOn (hB k)) hpositive
  let W:=W₀ ∩ O
  have hW:IsOpen W:=hW₀.inter hO
  have hfW:frontier D ⊆ W:=fun _ hp=>⟨hfW₀ hp,hfO hp⟩
  have hWUV:W ⊆ U ∩ V:=fun _ hp=>hW₀UV hp.1
  have hneW: ∀ p∈ W,b p≠ -a p:=fun p hp=>hneW₀ p hp.1
  have hposW: ∀ k p,p∈ C k→ p∈ W→
      0 < inner ℝ (sC.symm (B k p)) (a p)∧
      0 < inner ℝ (sC.symm (B k p)) (b p):=
    fun k p hpC hpW=>hposW₀ k p hpC hpW.1
  let U':=D ∪ W
  let V':=(closure D)ᶜ ∪ W
  have hU':IsOpen U':=hD.union hW
  have hV':IsOpen V':=isClosed_closure.isOpen_compl.union hW
  have hUU:U' ⊆ U:=by
    intro p hp
    rcases hp with hp | hp
    · exact hDU (subset_closure hp)
    · exact (hWUV hp).1
  have hVV:V' ⊆ V:=by
    intro p hp
    rcases hp with hp | hp
    · exact hDV (fun h=>hp (subset_closure h))
    · exact (hWUV hp).2
  have hcover:U' ∪ V'=univ:=by
    apply eq_univ_of_forall
    intro p
    by_cases hp:p∈ D
    · exact Or.inl (Or.inl hp)
    by_cases hpc:p∈ closure D
    · have hf:p∈ frontier D:=by
        rw [hD.frontier_eq]
        exact ⟨hpc,hp⟩
      exact Or.inl (Or.inr (hfW hf))
    · exact Or.inr (Or.inl hpc)
  have hUV':U' ∩ V' ⊆ W:=by
    intro p hp
    rcases hp.1 with hpD | hpW
    · rcases hp.2 with hpcl | hpW
      · exact False.elim (hpcl (subset_closure hpD))
      · exact hpW
    · exact hpW
  have havoidW (k:κ) (p:M) (hpC:p∈ C k) (hpW:p∈ W):
      sC (a p)≠ -normalize (B k p)∧
      sC (b p)≠ -normalize (B k p):=by
    have hh:=hposW k p hpC hpW
    have hid (t:Space):B k p ⬝ᵥ sC t=inner ℝ (sC.symm (B k p)) t:=by
      rw [← zeQ,ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨zMv (by rw [hid]; exact hh.1),
      zMv (by rw [hid]; exact hh.2)⟩
  obtain ⟨N,hNa,hNb,havoid⟩:=ZK1 hU' hV' (ha.mono hUU) (hb.mono hVV)
    (fun p hp=>ha1 p (hUU hp)) (fun p hp=>hb1 p (hVV hp))
    (fun p hp=>haN p (hUU hp)) (fun p hp=>hbN p (hVV hp))
    (fun p hp=>hneW p (hUV' hp)) hcover C B
    (by
      intro k p hpC hpU
      rcases hpU with hpD | hpW
      · exact haAvoid k p hpC hpD
      · exact (havoidW k p hpC hpW).1)
    (by
      intro k p hpC hpV
      rcases hpV with hpcl | hpW
      · exact hbAvoid k p hpC hpcl
      · exact (havoidW k p hpC hpW).2)
    (fun k p hpC hpUV=>hposW k p hpC (hUV' hpUV))
  refine ⟨W,hW,hfW,inter_subset_right,N,?_,?_,havoid⟩
  · intro p hp
    exact hNa p ⟨Or.inl hp.1,by
      intro h
      rcases h with hcl | hW
      · exact hcl (subset_closure hp.1)
      · exact hp.2 hW⟩
  · intro p hp
    exact hNb p ⟨Or.inl hp.1,by
      intro h
      rcases h with hD | hW
      · exact hp.1 (subset_closure hD)
      · exact hp.2 hW⟩
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP zbh NF VF
variable {M κ:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M] [Fintype κ]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zcs (i:A.centers) {F n:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (hI: ∀ p,Function.Injective (zbB F p))
    (hn:ContMDiff pM sM ∞ n)
    (houter: ∀ j p,p∈ tsupport (A.weight j)→ A.outer j=ᶠ[𝓝 p] (fun _=>1))
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    (O:Set M) (hO:IsOpen O)
    {D:Set M} (hD:IsOpen D) (hfO:frontier D ⊆ O)
    {U₀:Set SM.Base} (hU₀:IsOpen U₀) {ν:SM.Base→ Vec}
    (hν:ContDiffOn ℝ ∞ ν U₀) (hunit: ∀ x∈ U₀,ν x ⬝ᵥ ν x=1)
    (hnormal: ∀ x∈ U₀,∀ v:SM.Base,
      SM.zaa v (A.zao i e.symm F) x ⬝ᵥ ν x=0)
    (hDs:closure D ⊆ (chart (i:M)).source)
    (hDe:MapsTo (chart (i:M)) (closure D) e.source)
    (hDU:MapsTo (fun p=>zac (e (chart (i:M) p))) (closure D) U₀)
    (hDw: ∀ p∈ closure D,A.weight i p≠ 0)
    (hproj: ∀ p ∉ D,A.ze7 F n p≠ 0)
    (hanti: ∀ p∈ frontier D,sC (A.zef F n p)≠
      -ν (zac (e (chart (i:M) p))))
    (C:κ→ Set M) (hC: ∀ k,IsClosed (C k)) (B:κ→ M→ Vec)
    (hB: ∀ k,Continuous (B k))
    (hin: ∀ k p,p∈ C k→ p∈ D→
      ν (zac (e (chart (i:M) p)))≠ -normalize (B k p))
    (hout: ∀ k p,p∈ C k→ p ∉ closure D→
      sC (A.zef F n p)≠ -normalize (B k p))
    (hpair: ∀ k p,p∈ C k→ p∈ frontier D→
      0 < B k p ⬝ᵥ ν (zac (e (chart (i:M) p)))∧
      0 < B k p ⬝ᵥ sC (A.zef F n p)):
    ∃ W:Set M,IsOpen W∧frontier D ⊆ W∧W ⊆ O∧ ∃ N:zct F,
      (∀ p∈ D \ W,N.vector p=A.zm7 i e ν p)∧
      (∀ p∈ (closure D)ᶜ \ W,N.vector p=A.zef F n p)∧
      ∀ k p,p∈ C k→ sC (N.vector p)≠ -normalize (B k p):=by
  obtain ⟨U,hU,hDU',_,_,_,ha,haunit,hanormal⟩:=
    A.ZJe i hF e he hi hU₀ hν hunit hnormal hDs hDe hDU hDw
  let V:={p | A.ze7 F n p≠ 0}
  have hgram:=fun (j:A.centers) (x:SM.Base) (hx:x∈ tsupport (A.zaY j))=>
    A.ZcD hF hI houter j hx
  have hV:IsOpen V:=isOpen_ne.preimage (A.zNN hF hn hgram).continuous
  have hDV:Dᶜ ⊆ V:=hproj
  obtain ⟨hb,hbunit,hbnormal⟩:=A.Zip hF hn hgram
    (show ∀ p∈ V,A.ze7 F n p≠ 0 from fun _ hp=>hp)
  apply Zc8 O hO hfO hD hU hV hDU' hDV ha hb haunit hbunit hanormal hbnormal
    ?_ C hC B (fun k=>(hB k).continuousOn) ?_ hout ?_
  · intro p hp heq
    apply hanti p hp
    have h:=congrArg sC heq
    simpa only [map_neg,A.zAM] using h
  · intro k p hp hpd
    rw [A.zAM]
    exact hin k p hp hpd
  · intro k p hp hpf
    have hh:=hpair k p hp hpf
    constructor
    · rw [← zeQ,sC.apply_symm_apply,A.zAM]
      exact hh.1
    · rw [← zeQ,sC.apply_symm_apply]
      exact hh.2
end SmoothingAtlas
end FS
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
open SM Set Metric
lemma zrF:ContDiff ℝ ∞ (fun p:zjh=>NF.gramDet p.1 p.2):=by
  unfold NF.gramDet dotProduct
  fun_prop
end RM
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace RM
open SM NF
lemma ZNH {F:RField 4} {v w:Base→ Base}
    (hF:ContDiff ℝ ∞ F) (hv:ContDiff ℝ ∞ v) (hw:ContDiff ℝ ∞ w)
    {p:Base} (hD:gramDet (zaa dx F p) (zaa dy F p)≠ 0):
    ContDiffAt ℝ ∞ (fun q=>zaf F (v q) (w q) q) p:=by
  have hDF:=hF.fderiv_right (m:= ∞) (by simp)
  have hDDF:=hDF.fderiv_right (m:= ∞) (by simp)
  have heq:(fun q=>zaf F (v q) (w q) q)=
      fun q=>zaQ (zaa dx F q) (zaa dy F q)
        (fderiv ℝ (fderiv ℝ F) q (v q) (w q)):=by
    funext q
    unfold zaf
    rw [zu0 ((hDF.differentiable (by simp)) q)]
  rw [heq]
  exact zgI (zbK hF dx).contDiffAt
    (zbK hF dy).contDiffAt
    ((hDDF.clm_apply hv).clm_apply hw).contDiffAt hD
end RM
end SR
namespace SR
namespace FS
open RM SM NF zbh
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZIv (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    {β:SM.Base→ ℝ} (hβ:ContDiff ℝ ∞ β)
    (hs: ∀ p∈ tsupport β,zac.symm p∈ e.target∧
      A.zbk i (e.symm (zac.symm p))≠ 0)
    {v w:SM.Base→ SM.Base} (hv:ContDiff ℝ ∞ v) (hw:ContDiff ℝ ∞ w):
    ContMDiff pM sM ∞ (A.zxg i e β F v w):=by
  have hB:ContDiff ℝ ∞ (fun p=>β p •
      zaf (A.zao i e.symm F) (v p) (w p) p):=by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp:p∈ tsupport β
    · exact hβ.contDiffAt.smul (ZNH
        (A.zfM i hi hF.1) hv hw (A.zAQ i e he hi hF
          (hs p hp).1 (hs p hp).2))
    · apply (contDiffAt_const (c:=(0:Vec))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hp] with q hq
      simp only [Pi.zero_apply] at hq
      simp only [hq,zero_smul]
  exact ze2 (i:M) (A.outer_smooth i) (A.outer_support i)
    (sC.symm.contDiff.comp (hB.comp (zac.contDiff.comp he)))
end SmoothingAtlas
end FS
end SR
end
section
open scoped ContDiff Matrix
namespace SR
namespace VF
open SM RM NF
lemma ZuQ (W n:Vec) (hn:n ⬝ᵥ n=1):
    (W ⬝ᵥ n)^2≤ W ⬝ᵥ W:=by
  have h:0≤ (W-(W ⬝ᵥ n) • n) ⬝ᵥ (W-(W ⬝ᵥ n) • n):=
    Finset.sum_nonneg (fun i _=>mul_self_nonneg _)
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,hn,dotProduct_comm n W] at h
  nlinarith
lemma ZHo {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (p v w:Base) (kappa:ℝ)
    (hD:gramDet (zaa dx F p) (zaa dy F p)≠ 0)
    (hA:zaf F v v p≠ 0)
    (hk:zco (zaq F dx dx) (zaq F dx dy)
      (zaq F dy dy) p=kappa*gramDet (zaa dx F p) (zaa dy F p)):
    zbs F v w p kappa≤
      zaf F v v p ⬝ᵥ zaf F w w p:=by
  have hg:=Zfn hF p v w
  rw [zwE hF p hD,hk] at hg
  have hgram:gramDet (zaa v F p) (zaa w F p)=
      (v.1*w.2-v.2*w.1)^2*gramDet (zaa dx F p) (zaa dy F p):=by
    rw [zh1 F v,zh1 F w,zuc]
  have hp:=ZuQ (zaf F v w p)
    (normalize (zaf F v v p)) (zo8 hA)
  unfold zbs
  rw [hgram]
  nlinarith
lemma ZHp {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (p v w:Base) (kappa:ℝ)
    (hD:gramDet (zaa dx F p) (zaa dy F p)≠ 0)
    (hA:zaf F v v p≠ 0)
    (hk:zco (zaq F dx dx) (zaq F dx dy)
      (zaq F dy dy) p=kappa*gramDet (zaa dx F p) (zaa dy F p))
    (hQ:0 < zbs F v w p kappa):
    0 < zaf F w w p ⬝ᵥ normalize (zaf F v v p):=by
  have hp:=hQ.trans_le (ZHo hF p v w kappa hD hA hk)
  rw [normalize,dotProduct_smul,dotProduct_comm (zaf F w w p)]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (zhu hA))) hp
end VF
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
open SM RM zai Set Bundle Manifold Filter
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma IsSmoothIsometricImmersion.mfderiv_injective {g:SmoothMetric M}
    {F:M→ Space} (h:IsSmoothIsometricImmersion M g F) (p:M):
    Function.Injective (mfderiv pM sM F p):=by
  intro v w hvw
  apply sub_eq_zero.mp
  by_contra hne
  have hv:mfderiv pM sM F p (v - w)=0:=by
    rw [map_sub,hvw,sub_self]
  have hinner:=h.2 p (v - w) (v - w)
  rw [hv,inner_zero_left] at hinner
  exact (ne_of_gt (g.pos p (v - w) hne)) hinner.symm
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open zbh
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
public def zAK (q:M)
    (e:OpenPartialHomeomorph JP.Base JP.Base) (O:Set M):
    Set JP.Base:=
  ((chart q).trans e) '' (O ∩ ((chart q).trans e).source)
lemma zNe (q:M)
    (e:OpenPartialHomeomorph JP.Base JP.Base) (O:Set M):
    ∀ y∈ zAK q e O,
      e.symm y∈ (chart q).target∧(chart q).symm (e.symm y)∈ O:=by
  rintro y ⟨p,⟨hpO,hps⟩,rfl⟩
  have hpe:chart q p∈ e.source:=hps.2
  have he:=e.left_inv hpe
  change e.symm (e (chart q p))∈ (chart q).target∧
    (chart q).symm (e.symm (e (chart q p)))∈ O
  rw [he,(chart q).left_inv hps.1]
  exact ⟨(chart q).map_source hps.1,hpO⟩
lemma zNd (q:M)
    (e:OpenPartialHomeomorph JP.Base JP.Base) (O:Set M)
    {p:M} (hps:p∈ ((chart q).trans e).source) (hpO:p∈ closure O):
    e (chart q p)∈ closure (zAK q e O):=by
  have hc:ContinuousAt ((chart q).trans e) p:=((chart q).trans e).continuousAt hps
  exact mem_closure_image hc (((chart q).trans e).open_source.closure_inter ⟨hpO,hps⟩)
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
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP zbh za2 SV.Loop
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma ZIN (i:A.centers)
    {T:JP.Base→ JP.Base} (hT:ContDiff ℝ ∞ T)
    {F G:M→ Space} {p:JP.Base}
    (hp:T p∈ (chart (i:M)).target)
    (hFG:F=ᶠ[𝓝 ((chart (i:M)).symm (T p))] G):
    A.zao i T F=ᶠ[𝓝 (zac p)] A.zao i T G:=by
  have hsource:=(chart (i:M)).map_target hp
  have hz:F-G=ᶠ[𝓝 ((chart (i:M)).symm (T p))] 0:=by
    filter_upwards [hFG] with q hq
    simp only [Pi.sub_apply,hq,sub_self,Pi.zero_apply]
  have he:=A.zz3 i hsource hz
  rw [(chart (i:M)).right_inv hp] at he
  rw [A.zLS] at he
  have hg:A.zaj i F=ᶠ[𝓝 (T p)] A.zaj i G:=by
    filter_upwards [he] with q hq
    exact sub_eq_zero.mp hq
  have ht:=hT.continuous.tendsto p
  have hb:=zac.symm.continuous.tendsto (zac p)
  rw [zac.symm_apply_apply] at hb
  exact hg.comp_tendsto (ht.comp hb)
lemma ZJk (i:A.centers)
    {T:JP.Base→ JP.Base} (hT:ContDiff ℝ ∞ T)
    {F G:M→ Space} (hF:ContMDiff pM sM ∞ F)
    (hG:ContMDiff pM sM ∞ G) {O:Set JP.Base}
    (hO: ∀ p∈ O,T p∈ (chart (i:M)).target)
    (hext: ∀ p∈ O,F=ᶠ[𝓝 ((chart (i:M)).symm (T p))] G)
    (z:ℝ):
    ∀ p∈ closure O,zaO (A.zao i T F) z (zac p)=
      zaO (A.zao i T G) z (zac p):=by
  have he:EqOn (fun p=>zaO (A.zao i T F) z (zac p))
      (fun p=>zaO (A.zao i T G) z (zac p)) O:=by
    intro p hp
    have hh:=A.ZIN i hT (hO p hp) (hext p hp)
    have hd (v:SM.Base):=RM.zlh hh v
    have hdd (v w:SM.Base):=RM.zlh (hd w) v
    funext j
    fin_cases j
    · exact (hd SM.dx).eq_of_nhds
    · exact (hd SM.dy).eq_of_nhds
    · exact (hdd SM.dy SM.dy).eq_of_nhds
    · exact (hdd SM.dx SM.dy).eq_of_nhds
    · exact congrArg (fun v=>z • v) (hdd SM.dx SM.dx).eq_of_nhds
  exact he.closure ((zpk (A.zfM i hT hF) z).continuous.comp
    zac.continuous) ((zpk (A.zfM i hT hG) z).continuous.comp
    zac.continuous)
lemma ZJl (i:A.centers)
    {T:JP.Base→ JP.Base} (hT:ContDiff ℝ ∞ T)
    {S:Set JP.Base} (hS:IsOpen S) (hSc:IsCompact (closure S)):
    ∃ D:ℝ,0≤ D∧ ∀ F G:M→ Space,
      ContMDiff pM sM ∞ F→ ContMDiff pM sM ∞ G→
      ∀ C z:ℝ,0≤ C→ 0≤ z→ z≤ 1→ A.WB 1 2 C (G-F)→ ∀ p∈ S,
      ‖zaO (A.zao i T G) z (zac p)-
        zaO (A.zao i T F) z (zac p)‖ ≤ D*C:=by
  obtain ⟨D,hD,hbound⟩:=A.zNp i hT hS hSc
  refine ⟨‖zc0‖*D,mul_nonneg (norm_nonneg _) hD,?_⟩
  intro F G hF hG C z hC hz hz1 hb p hp
  rw [← A.zNi i hT hG,← A.zNi i hT hF,← map_sub]
  exact (zc0.le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left (hbound F G hF hG C z hC hz hz1 hb p hp)
      (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)
lemma ZI8 (i:A.centers)
    {T:JP.Base→ JP.Base} (hT:ContDiff ℝ ∞ T)
    {S:Set JP.Base} (hS:IsOpen S) (hSc:IsCompact (closure S)):
    ∃ D:ℝ,0≤ D∧ ∀ F G V W:M→ Space,
      ContMDiff pM sM ∞ F→ ContMDiff pM sM ∞ G→
      ContMDiff pM sM ∞ V→ ContMDiff pM sM ∞ W→
      ∀ b c:ℝ,0≤ b→ 0≤ c→ A.WB 1 2 b (G-F)→ A.WB 1 2 c (W-V)→
      ∀ O:Set JP.Base,(∀ p∈ O,T p∈ (chart (i:M)).target)→
      (∀ p∈ O,V=ᶠ[𝓝 ((chart (i:M)).symm (T p))] G)→
      ∀ p∈ closure O ∩ S,
      ‖zaO (A.zao i T W) 1 (zac p)-
        zaO (A.zao i T F) 1 (zac p)‖ ≤ D*(b+c):=by
  obtain ⟨D,hD,hbound⟩:=A.ZJl i hT hS hSc
  refine ⟨D,hD,?_⟩
  intro F G V W hF hG hV hW b c hb hc hGF hWV O hO hext p hp
  have he:=A.ZJk i hT hV hG hO hext 1 p hp.1
  have hfirst:=hbound V W hV hW c 1 hc zero_le_one le_rfl hWV p hp.2
  have hsecond:=hbound F G hF hG b 1 hb zero_le_one le_rfl hGF p hp.2
  have ht:=norm_sub_le_norm_sub_add_norm_sub (zaO (A.zao i T W) 1 (zac p))
    (zaO (A.zao i T V) 1 (zac p))
    (zaO (A.zao i T F) 1 (zac p))
  rw [he] at ht hfirst
  exact ht.trans ((add_le_add hfirst hsecond).trans_eq (by ring))
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma ZJC {F G:M→ Space} {p:M}
    (hFG:F=ᶠ[𝓝 p] G) (i:A.centers) (hp:p∈ (chart (i:M)).source):
    (sC ∘ A.zab i F)=ᶠ[
      𝓝 (pI (chart (i:M) p))]
        (sC ∘ A.zab i G):=by
  have ht:Tendsto (fun x:SM.Base=>(chart (i:M)).symm (pI.symm x))
      (𝓝 (pI (chart (i:M) p))) (𝓝 p):=by
    have hc:Tendsto (chart (i:M)).symm (𝓝 (chart (i:M) p)) (𝓝 p):=by
      simpa only [(chart (i:M)).left_inv hp] using
        ((chart (i:M)).continuousAt_symm ((chart (i:M)).map_source hp)).tendsto
    have hi:Tendsto pI.symm
        (𝓝 (pI (chart (i:M) p))) (𝓝 (chart (i:M) p)):=by
      simpa only [LinearIsometryEquiv.symm_apply_apply] using
        (pI.symm.continuousAt (x:=pI (chart (i:M) p))).tendsto
    exact hc.comp hi
  filter_upwards [hFG.comp_tendsto ht] with x hx
  change sC (localize (i:M) (A.outer i) F (pI.symm x))=
    sC (localize (i:M) (A.outer i) G (pI.symm x))
  unfold localize
  by_cases hxT:pI.symm x∈ (chart (i:M)).target
  · simp only [indicator_of_mem hxT]
    change F ((chart (i:M)).symm (pI.symm x))=
      G ((chart (i:M)).symm (pI.symm x)) at hx
    rw [hx]
  · simp only [indicator_of_notMem hxT]
lemma ZJD {F G:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hG:ContMDiff pM sM ∞ G)
    {O:Set M} (hext: ∀ p∈ O,F=ᶠ[𝓝 p] G)
    (i:A.centers) (m:ℕ):
    ∀ p∈ closure O,p∈ (chart (i:M)).source→
      iteratedFDeriv ℝ m (sC ∘ A.zab i F)
        (pI (chart (i:M) p))=
      iteratedFDeriv ℝ m (sC ∘ A.zab i G)
        (pI (chart (i:M) p)):=by
  let U:=(chart (i:M)).source
  have hU:IsOpen U:=(chart (i:M)).open_source
  let a:=fun p=>iteratedFDeriv ℝ m (sC ∘ A.zab i F)
    (pI (chart (i:M) p))
  let b:=fun p=>iteratedFDeriv ℝ m (sC ∘ A.zab i G)
    (pI (chart (i:M) p))
  have hca:ContinuousOn a U:=
    ((sC.contDiff.comp (A.zbl i hF)).continuous_iteratedFDeriv
      (WithTop.coe_le_coe.mpr le_top)).comp_continuousOn (pI.continuous.comp_continuousOn (chart (i:M)).continuousOn)
  have hcb:ContinuousOn b U:=
    ((sC.contDiff.comp (A.zbl i hG)).continuous_iteratedFDeriv
      (WithTop.coe_le_coe.mpr le_top)).comp_continuousOn (pI.continuous.comp_continuousOn (chart (i:M)).continuousOn)
  have he:EqOn a b (O ∩ U):=by
    intro p hp
    exact ((A.ZJC (hext p hp.1) i hp.2).iteratedFDeriv ℝ m).eq_of_nhds
  have hclosed:=he.of_subset_closure (hca.mono inter_subset_right) (hcb.mono inter_subset_right)
    (fun p hp=>⟨subset_closure hp.1,hp.2⟩) hU.closure_inter
  exact fun p hp hpU=>hclosed ⟨hp,hpU⟩
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Filter
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP WE
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zWF (j:A.centers):
    ∃ D:ℝ,0≤ D∧ ∀ F G V W:M→ Space,
      ContMDiff pM sM ∞ F→ ContMDiff pM sM ∞ G→
      ContMDiff pM sM ∞ V→ ContMDiff pM sM ∞ W→
      ∀ b c:ℝ,0≤ b→ 0≤ c→
      A.WB 1 2 b (G-F)→ A.WB 1 2 c (W-V)→
      ∀ O:Set M,(∀ q∈ O,V=ᶠ[𝓝 q] G)→
      ∀ p∈ closure O,p∈ tsupport (A.weight j)→
      ∀ m≤ 2,
      ‖iteratedFDeriv ℝ m (sC ∘ A.zab j (W-F))
        (pI (chart (j:M) p))‖ ≤ D*(b+c):=by
  obtain ⟨D,hD,hd⟩:=A.ziW (V:=Space) j 2
  refine ⟨‖sC.toContinuousLinearMap‖*D,
    mul_nonneg (norm_nonneg _) hD,?_⟩
  intro F G V W hF hG hV hW b c hb hc hGF hWV O hext p hpO hp m hm
  let H:=(G-F)+(W-V)
  have hH:ContMDiff pM sM ∞ H:=(hG.sub hF).add (hW.sub hV)
  have hbound:A.WB 1 2 (b+c) H:=by
    intro i
    change WE.WB univ 1 2 (b+c)
      (localize (i:M) (A.weight i) ((G-F)+(W-V)))
    rw [zwS]
    exact WE.WB.add uniqueDiffOn_univ zero_le_one
      (zdf (i:M) (A.weight_smooth i) (A.weight_support i) (hG.sub hF)).contDiffOn
      (zdf (i:M) (A.weight_smooth i) (A.weight_support i) (hW.sub hV)).contDiffOn
      (hGF i) (hWV i)
  have hread:=hd H 1 (b+c) zero_lt_one le_rfl (add_nonneg hb hc) hH hbound
  have hlinear:=hread.linear uniqueDiffOn_univ zero_le_one
    (A.zbl j hH).contDiffOn sC.toContinuousLinearMap
  change WE.WB univ 1 2 _
    (sC ∘ A.zab j H) at hlinear
  have he': ∀ q∈ O,W-F=ᶠ[𝓝 q] H:=by
    intro q hq
    filter_upwards [hext q hq] with x hx
    dsimp [H]
    rw [hx]
    abel
  have hjet:=A.ZJD (hW.sub hF) hH he' j m
    p hpO (A.weight_support j hp)
  change iteratedFDeriv ℝ m (sC ∘ A.zab j (W-F))
    (pI (chart (j:M) p))=_ at hjet
  rw [hjet]
  simpa only [one_pow,one_mul,iteratedFDerivWithin_univ,mul_assoc] using
    hlinear m hm (pI (chart (j:M) p)) (mem_univ _)
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Filter
open scoped ContDiff Topology
namespace SR
namespace FS
open JP RM SM NF WE
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zWD {F n:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hn:ContMDiff pM sM ∞ n)
    (hunit: ∀ p,‖n p‖ =1)
    (hN: ∀ p v,inner ℝ (zbB F p v) (n p)=0)
    (hD: ∀ i p,p∈ tsupport (A.weight i)→
      gramDet (zaa dx (sC ∘ A.zab i F)
        (pI (chart (i:M) p)))
      (zaa dy (sC ∘ A.zab i F)
        (pI (chart (i:M) p)))≠ 0)
    {ε:ℝ} (hε:0 < ε):
    ∃ ρ:ℝ,0 < ρ∧ ∀ G V W:M→ Space,
      ContMDiff pM sM ∞ G→ ContMDiff pM sM ∞ V→
      ContMDiff pM sM ∞ W→ ∀ b c:ℝ,0≤ b→ 0≤ c→ b+c < ρ→
      A.WB 1 2 b (G-F)→ A.WB 1 2 c (W-V)→
      ∀ O:Set M,(∀ q∈ O,V=ᶠ[𝓝 q] G)→
      ∀ p∈ closure O,
      A.ze7 W n p≠ 0∧‖A.zef W n p-n p‖ < ε:=by
  classical
  obtain ⟨δ,hδ,hnear⟩:=A.zSH hF hn hunit hN hD hε
  choose D hD0 hbound using fun i=>A.zWF i
  obtain ⟨ρ,hρ,_,hle⟩:=zgo (fun i=>δ/(D i+1))
    (fun i=>div_pos hδ (by have:=hD0 i; positivity))
  refine ⟨ρ,hρ,?_⟩
  intro G V W hG hV hW b c hb hc hbc hGF hWV O hext p hpO
  apply hnear W p
  intro i hi v hv
  have hp:=subset_tsupport (A.weight i) hi
  have hd:=hbound i F G V W hF hG hV hW b c hb hc hGF hWV O hext p hpO hp 1 (by omega)
  rw [norm_iteratedFDeriv_one] at hd
  have hs:D i*(b+c) < δ:=by
    have ht:=(lt_div_iff₀ (by have:=hD0 i; positivity:0 < D i+1)).mp
      (hbc.trans_le (hle i))
    nlinarith
  have hnV:‖v‖ ≤ 1:=by
    rcases hv with rfl | hv
    · simp [dx]
    · have hv':v=dy:=by simpa only [mem_singleton_iff] using hv
      subst v
      simp [dy]
  have hre:sC ∘ A.zab i (W-F)=
      (sC ∘ A.zab i W)-(sC ∘ A.zab i F):=by
    rw [A.zor]
    funext y
    exact map_sub sC _ _
  rw [hre,fderiv_sub
    (sC.differentiableAt.comp _ ((A.zbl i hW).differentiable (by simp) _))
    (sC.differentiableAt.comp _ ((A.zbl i hF).differentiable (by simp) _))] at hd
  change ‖((fderiv ℝ (sC ∘ A.zab i W) _)-
    (fderiv ℝ (sC ∘ A.zab i F) _)) v‖ < δ
  exact ((ContinuousLinearMap.le_opNorm _ _).trans
    ((mul_le_mul_of_nonneg_left hnV (norm_nonneg _)).trans (by simpa only [mul_one] using hd))).trans_lt hs
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP zbh RM SM za2
variable {M X:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A B:SmoothingAtlas M)
lemma zDE {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (hI: ∀ p,Function.Injective (zbB F p)) (n:zct F)
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    (i:B.centers) {T:JP.Base→ JP.Base} (hT:ContDiff ℝ ∞ T)
    {S:Set JP.Base} (hS:IsOpen S) (hSc:IsCompact (closure S))
    {ε:ℝ} (hε:0 < ε):
    ∃ ρ:ℝ,0 < ρ∧ ∀ G V W:M→ Space,
      ContMDiff pM sM ∞ G→ ContMDiff pM sM ∞ V→
      ContMDiff pM sM ∞ W→ ∀ b c:ℝ,0≤ b→ 0≤ c→ b+c < ρ→
      A.WB 1 2 b (G-F)→ A.WB 1 2 c (W-V)→
      ∀ (O:Set M) (P:Set JP.Base),
      (∀ y∈ P,T y∈ (chart (i:M)).target)→
      (∀ y∈ P,(chart (i:M)).symm (T y)∈ O)→
      (∀ y∈ O,V=ᶠ[𝓝 y] G)→ ∀ p∈ closure O,∀ q∈ closure P ∩ S,
      A.ze7 W n.vector p≠ 0∧
      ‖sC (A.zef W n.vector p)-sC (n.vector p)‖ < ε∧
      ‖zaO (B.zao i T W) 1 (zac q)-
        zaO (B.zao i T F) 1 (zac q)‖ < ε:=by
  obtain ⟨D,hD,hbound⟩:=B.ZI8 i hT hS hSc
  obtain ⟨E,hE,hchange⟩:=A.zti (V:=Space) B 2
  let L:=‖sC.toContinuousLinearMap‖
  have hL:0≤ L:=norm_nonneg _
  have hLp:0 < L+1:=by positivity
  obtain ⟨r,hr,hnorm⟩:=A.zWD hF n.smooth n.unit n.normal
    (fun j y hy=>A.zAS hF hI houter j hy) (div_pos hε hLp)
  have hDE:0≤ D*E:=mul_nonneg hD hE
  refine ⟨min r (ε/(D*E+1)),lt_min hr (div_pos hε (by positivity)),?_⟩
  intro G V W hG hV hW b c hb hc hbc hGF hWV O P hP hPO hext p hp q hq
  obtain ⟨hne,hnear⟩:=hnorm G V W hG hV hW b c hb hc
    (hbc.trans_le (min_le_left _ _)) hGF hWV O hext p hp
  have hprof:=hbound F G V W hF hG hV hW (E*b) (E*c) (mul_nonneg hE hb) (mul_nonneg hE hc)
    (hchange (G-F) 1 b zero_lt_one le_rfl hb (hG.sub hF) hGF)
    (hchange (W-V) 1 c zero_lt_one le_rfl hc (hW.sub hV) hWV)
    P hP (fun y hy=>hext _ (hPO y hy)) q hq
  have hsmall:D*(E*b+E*c) < ε:=by
    have ht:=(lt_div_iff₀ (by positivity:0 < D*E+1)).mp
      (hbc.trans_le (min_le_right _ _))
    have hbc0:0≤ b+c:=add_nonneg hb hc
    nlinarith
  refine ⟨hne,?_,hprof.trans_lt hsmall⟩
  rw [← map_sub]
  calc
    ‖sC (A.zef W n.vector p-n.vector p)‖ ≤
        L*‖A.zef W n.vector p-n.vector p‖ :=
      sC.toContinuousLinearMap.le_opNorm _
    _≤ (L+1)*‖A.zef W n.vector p-n.vector p‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (L+1)*(ε/(L+1)):=mul_lt_mul_of_pos_left hnear hLp
    _=ε:=mul_div_cancel₀ _ hLp.ne'
end SmoothingAtlas
end FS
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace za2
open SM RM NF VF
public def zgk (J:zbI) (v w:Base):Vec:=
  zaQ (J 0) (J 1)
    ((v.1*w.1) • J 4+(v.1*w.2+v.2*w.1) • J 3+(v.2*w.2) • J 2)
public def zvI (J:zbI) (v w:Base) (κ:ℝ):ℝ:=
  (zgk J v w ⬝ᵥ normalize (zgk J v v))^2+
    κ*NF.gramDet (v.1 • J 0+v.2 • J 1) (w.1 • J 0+w.2 • J 1)
lemma zjJ {F:RField 4} (hF:ContDiff ℝ ∞ F) (p v w:Base):
    zgk (zaO F 1 p) v w=zaf F v w p:=by
  unfold zgk zaO zaf
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons,one_smul]
  rw [zON hF v w p]
lemma ztr {F:RField 4} (hF:ContDiff ℝ ∞ F) (p v w:Base) (κ:ℝ):
    zvI (zaO F 1 p) v w κ=zbs F v w p κ:=by
  unfold zvI zbs
  rw [zjJ hF,zjJ hF]
  simp only [zaO,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [← zh1 F v,← zh1 F w]
lemma zrH {J:zbI} (v w:Base)
    (hD:NF.gramDet (J 0) (J 1)≠ 0):
    ContinuousAt (fun a:zbI × (Base × Base)=>zgk a.1 a.2.1 a.2.2)
      (J,v,w):=by
  have h0:ContDiff ℝ ∞ (fun a:zbI × (Base × Base)=>a.1 0):=
    (ContinuousLinearMap.proj 0:zbI→L[ℝ] Vec).contDiff.comp contDiff_fst
  have h1:ContDiff ℝ ∞ (fun a:zbI × (Base × Base)=>a.1 1):=
    (ContinuousLinearMap.proj 1:zbI→L[ℝ] Vec).contDiff.comp contDiff_fst
  have h2:ContDiff ℝ ∞ (fun a:zbI × (Base × Base)=>
      (a.2.1.1*a.2.2.1) • a.1 4+(a.2.1.1*a.2.2.2+a.2.1.2*a.2.2.1) • a.1 3+
        (a.2.1.2*a.2.2.2) • a.1 2):=by fun_prop
  exact (zgI h0.contDiffAt h1.contDiffAt h2.contDiffAt hD).continuousAt
lemma zJG {J:zbI} {v w:Base} {κ:ℝ}
    (hD:NF.gramDet (J 0) (J 1)≠ 0) (hP:zgk J v v≠ 0):
    ContinuousAt (fun a:zbI × (Base × (Base × ℝ))=>
      zvI a.1 a.2.1 a.2.2.1 a.2.2.2) (J,v,w,κ):=by
  let Z:=zbI × (Base × (Base × ℝ))
  have hm:Continuous (fun a:Z=>(a.1,a.2.1,a.2.2.1)):=by fun_prop
  have hp:Continuous (fun a:Z=>(a.1,a.2.1,a.2.1)):=by fun_prop
  have hM:=(zrH v w hD).comp
    (f:=fun a:Z=>(a.1,a.2.1,a.2.2.1)) (x:=(J,v,w,κ)) hm.continuousAt
  have hV:=(zrH v v hD).comp
    (f:=fun a:Z=>(a.1,a.2.1,a.2.1)) (x:=(J,v,w,κ)) hp.continuousAt
  have hn:=(zoa contDiffAt_id hP).continuousAt.comp
    (f:=fun a:Z=>zgk a.1 a.2.1 a.2.1) (x:=(J,v,w,κ)) hV
  have hdot:ContinuousAt (fun a:Z=>zgk a.1 a.2.1 a.2.2.1 ⬝ᵥ
      normalize (zgk a.1 a.2.1 a.2.1)) (J,v,w,κ):=by
    have hd:Continuous (fun p:Vec × Vec=>p.1 ⬝ᵥ p.2):=by
      unfold dotProduct
      fun_prop
    exact hd.continuousAt.comp (f:=fun a:Z=>
      (zgk a.1 a.2.1 a.2.2.1,normalize (zgk a.1 a.2.1 a.2.1)))
      (x:=(J,v,w,κ)) (hM.prodMk hn)
  have hgram:Continuous (fun a:Z=>a.2.2.2*
      NF.gramDet (a.2.1.1 • a.1 0+a.2.1.2 • a.1 1) (a.2.2.1.1 • a.1 0+a.2.2.1.2 • a.1 1)):=by
    have hp:Continuous (fun a:Z=>
        (a.2.1.1 • a.1 0+a.2.1.2 • a.1 1,a.2.2.1.1 • a.1 0+a.2.2.1.2 • a.1 1)):=by
      dsimp [Z]
      fun_prop
    exact (show Continuous (fun a:Z=>a.2.2.2) by fun_prop).mul
      (zrF.continuous.comp hp)
  exact (hdot.pow 2).add hgram.continuousAt
end za2
end SR
end
section
open Set Filter
open scoped ContDiff Matrix Topology
namespace SR
namespace za2
open SM RM NF VF
public def zIn:Set (zbI × (Vec × Base)):=
  {a | NF.gramDet (a.1 0) (a.1 1)≠ 0∧
    zgk a.1 a.2.2 a.2.2≠ 0∧
    a.2.1≠ -normalize (zgk a.1 a.2.2 a.2.2)}
lemma ZB6:IsOpen zIn:=by
  apply isOpen_iff_mem_nhds.mpr
  intro a ha
  let Z:=zbI × (Vec × Base)
  have hd:Continuous (fun a:Z=>NF.gramDet (a.1 0) (a.1 1)):=by
    exact zrF.continuous.comp (show Continuous (fun a:Z=>(a.1 0,a.1 1)) by
      dsimp [Z]
      fun_prop)
  have hm:Continuous (fun a:Z=>(a.1,a.2.2,a.2.2)):=by fun_prop
  have hP:=(zrH a.2.2 a.2.2 ha.1).comp
    (f:=fun a:Z=>(a.1,a.2.2,a.2.2)) (x:=a) hm.continuousAt
  have hnorm:=(zoa contDiffAt_id ha.2.1).continuousAt.comp
    (f:=fun a:Z=>zgk a.1 a.2.2 a.2.2) (x:=a) hP
  have hn:Continuous (fun a:Z=>a.2.1):=by fun_prop
  have hne:=(hn.continuousAt.sub hnorm.neg).eventually_ne (sub_ne_zero.mpr ha.2.2)
  filter_upwards [hd.continuousAt.eventually_ne ha.1,hP.eventually_ne ha.2.1,hne] with b hbD hbP hbn
  exact ⟨hbD,hbP,sub_ne_zero.mp hbn⟩
lemma Zop {X:Type*} [TopologicalSpace X] [CompactSpace X]
    {J:X→ zbI} {n:X→ Vec} {v:X→ Base}
    (hJ:Continuous J) (hn:Continuous n) (hv:Continuous v)
    (hold: ∀ x,(J x,n x,v x)∈ zIn):
    ∃ δ:ℝ,0 < δ∧ ∀ x:X,∀ H:zbI,∀ m:Vec,
      ‖H-J x‖ < δ→ ‖m-n x‖ < δ→ (H,m,v x)∈ zIn:=by
  let f:=fun x=>(J x,n x,v x)
  have hf:Continuous f:=hJ.prodMk (hn.prodMk hv)
  obtain ⟨δ,hδ,hsub⟩:=(isCompact_range hf).exists_cthickening_subset_open
    ZB6 (by rintro _ ⟨x,rfl⟩; exact hold x)
  refine ⟨δ,hδ,?_⟩
  intro x H m hH hm
  apply hsub
  apply Metric.thickening_subset_cthickening
  apply Metric.mem_thickening_iff.mpr
  refine ⟨f x,mem_range_self x,?_⟩
  change dist (H,(m,v x)) (J x,(n x,v x)) < δ
  rw [Prod.dist_eq,dist_prod_same_right,dist_eq_norm,dist_eq_norm]
  exact max_lt hH hm
lemma zI6 {X:Type*} [TopologicalSpace X] [CompactSpace X]
    {F:RField 4} (hF:ContDiff ℝ ∞ F) {p:X→ Base} {n:X→ Vec} {v:X→ Base}
    (hp:Continuous p) (hn:Continuous n) (hv:Continuous v)
    (hD: ∀ x,NF.gramDet (zaa dx F (p x)) (zaa dy F (p x))≠ 0)
    (hP: ∀ x,zaf F (v x) (v x) (p x)≠ 0)
    (havoid: ∀ x,n x≠ -normalize (zaf F (v x) (v x) (p x))):
    ∃ δ:ℝ,0 < δ∧ ∀ x:X,∀ G:RField 4,ContDiff ℝ ∞ G→ ∀ m:Vec,
      ‖zaO G 1 (p x)-zaO F 1 (p x)‖ < δ→
      ‖m-n x‖ < δ→ zaf G (v x) (v x) (p x)≠ 0∧
        m≠ -normalize (zaf G (v x) (v x) (p x)):=by
  have hJ:Continuous (fun x=>zaO F 1 (p x)):=
    (zpk hF 1).continuous.comp hp
  obtain ⟨δ,hδ,hclose⟩:=Zop hJ hn hv (by
    intro x
    refine ⟨hD x,?_,?_⟩ <;> rw [zjJ hF]
    · exact hP x
    · exact havoid x)
  refine ⟨δ,hδ,?_⟩
  intro x G hG m hnear hm
  have hh:=hclose x (zaO G 1 (p x)) m hnear hm
  simpa only [zjJ hG] using hh.2
end za2
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace za2
open SM RM NF
public def zoz (J:zbI):ℝ:=
  (zgk J dx dx ⬝ᵥ zgk J dy dy -
    zgk J dx dy ⬝ᵥ zgk J dx dy) / gramDet (J 0) (J 1)
lemma zIo {F:RField 4} (hF:ContDiff ℝ ∞ F) (p:Base)
    (hD:gramDet (zaa dx F p) (zaa dy F p)≠ 0):
    zoz (zaO F 1 p)=
      zcu (zaq F dx dx) (zaq F dx dy)
        (zaq F dy dy) p:=by
  unfold zoz
  rw [zjJ hF,zjJ hF,zjJ hF,
    zwE hF p hD]
  rfl
lemma zT6 {J:zbI}
    (hD:gramDet (J 0) (J 1)≠ 0):ContinuousAt zoz J:=by
  have hB (v w:Base):ContinuousAt (fun H=>zgk H v w) J:=
    (zrH v w hD).comp
      (f:=fun H=>(H,v,w)) (x:=J) (by fun_prop)
  have hd:Continuous (fun p:Vec × Vec=>p.1 ⬝ᵥ p.2):=by
    unfold dotProduct
    fun_prop
  have hg:Continuous (fun H:zbI=>gramDet (H 0) (H 1)):=
    zrF.continuous.comp
      (show Continuous (fun H:zbI=>(H 0,H 1)) by fun_prop)
  exact ((hd.continuousAt.comp ((hB dx dx).prodMk (hB dy dy))).sub
    (hd.continuousAt.comp ((hB dx dy).prodMk (hB dx dy)))).div hg.continuousAt hD
end za2
end SR
end
section
open Set Filter
open scoped ContDiff Matrix Topology
namespace SR
namespace za2
open SM RM NF VF
public def zIp:Set (zbI × (Vec × Base)):=
  {a | NF.gramDet (a.1 0) (a.1 1)≠ 0∧
    0 < zgk a.1 a.2.2 a.2.2 ⬝ᵥ a.2.1}
lemma ZB7:IsOpen zIp:=by
  apply isOpen_iff_mem_nhds.mpr
  intro a ha
  let Z:=zbI × (Vec × Base)
  have hd:Continuous (fun a:Z=>NF.gramDet (a.1 0) (a.1 1)):=
    zrF.continuous.comp (show Continuous (fun a:Z=>(a.1 0,a.1 1)) by
      dsimp [Z]
      fun_prop)
  have hm:Continuous (fun a:Z=>(a.1,a.2.2,a.2.2)):=by fun_prop
  have hP:=(zrH a.2.2 a.2.2 ha.1).comp
    (f:=fun a:Z=>(a.1,a.2.2,a.2.2)) (x:=a) hm.continuousAt
  have hn:Continuous (fun a:Z=>a.2.1):=by fun_prop
  have hdot:Continuous (fun p:Vec × Vec=>p.1 ⬝ᵥ p.2):=by
    unfold dotProduct
    fun_prop
  have hh:=hdot.continuousAt.comp (f:=fun a:Z=>
    (zgk a.1 a.2.2 a.2.2,a.2.1)) (x:=a) (hP.prodMk hn.continuousAt)
  filter_upwards [hd.continuousAt.eventually_ne ha.1,hh.eventually (isOpen_Ioi.mem_nhds ha.2)] with b hb hp
  exact ⟨hb,hp⟩
lemma Zor {X:Type*} [TopologicalSpace X] [CompactSpace X]
    {J:X→ zbI} {n:X→ Vec} {v:X→ Base}
    (hJ:Continuous J) (hn:Continuous n) (hv:Continuous v)
    (hold: ∀ x,(J x,n x,v x)∈ zIp):
    ∃ δ:ℝ,0 < δ∧ ∀ x:X,∀ H:zbI,∀ m:Vec,
      ‖H-J x‖ < δ→ ‖m-n x‖ < δ→ 0 < zgk H (v x) (v x) ⬝ᵥ m:=by
  let f:=fun x=>(J x,n x,v x)
  have hf:Continuous f:=hJ.prodMk (hn.prodMk hv)
  obtain ⟨δ,hδ,hsub⟩:=(isCompact_range hf).exists_cthickening_subset_open
    ZB7 (by rintro _ ⟨x,rfl⟩; exact hold x)
  refine ⟨δ,hδ,?_⟩
  intro x H m hH hm
  apply And.right (a:=NF.gramDet (H 0) (H 1)≠ 0)
  change (H,m,v x)∈ zIp
  apply hsub
  apply Metric.thickening_subset_cthickening
  apply Metric.mem_thickening_iff.mpr
  refine ⟨f x,mem_range_self x,?_⟩
  change dist (H,(m,v x)) (J x,(n x,v x)) < δ
  rw [Prod.dist_eq,dist_prod_same_right,dist_eq_norm,dist_eq_norm]
  exact max_lt hH hm
lemma zI7 {X:Type*} [TopologicalSpace X] [CompactSpace X]
    {F:RField 4} (hF:ContDiff ℝ ∞ F) {p:X→ Base} {n:X→ Vec} {v:X→ Base}
    (hp:Continuous p) (hn:Continuous n) (hv:Continuous v)
    (hD: ∀ x,NF.gramDet (zaa dx F (p x)) (zaa dy F (p x))≠ 0)
    (hpositive: ∀ x,0 < zaf F (v x) (v x) (p x) ⬝ᵥ n x):
    ∃ δ:ℝ,0 < δ∧ ∀ x:X,∀ G:RField 4,ContDiff ℝ ∞ G→ ∀ m:Vec,
      ‖zaO G 1 (p x)-zaO F 1 (p x)‖ < δ→
      ‖m-n x‖ < δ→ 0 < zaf G (v x) (v x) (p x) ⬝ᵥ m:=by
  have hJ:Continuous (fun x=>zaO F 1 (p x)):=
    (zpk hF 1).continuous.comp hp
  obtain ⟨δ,hδ,hclose⟩:=Zor hJ hn hv (by
    intro x
    refine ⟨hD x,?_⟩
    rw [zjJ hF]
    exact hpositive x)
  refine ⟨δ,hδ,?_⟩
  intro x G hG m hnear hm
  simpa only [zjJ hG] using hclose x (zaO G 1 (p x)) m hnear hm
end za2
end SR
end
section
open Set Filter
open scoped ContDiff Matrix Topology
namespace SR
namespace za2
open SM RM NF VF
public def zyC:Set (zbI × (Base × (Base × ℝ))):=
  {a | NF.gramDet (a.1 0) (a.1 1)≠ 0∧
    zgk a.1 a.2.1 a.2.1≠ 0∧
    zgk a.1 a.2.2.1 a.2.2.1≠ 0∧
    0 < zvI a.1 a.2.1 a.2.2.1 a.2.2.2∧
    0 < zvI a.1 a.2.2.1 a.2.1 a.2.2.2}
lemma zY7:IsOpen zyC:=by
  apply isOpen_iff_mem_nhds.mpr
  intro a ha
  let Z:=zbI × (Base × (Base × ℝ))
  have hd:Continuous (fun a:Z=>NF.gramDet (a.1 0) (a.1 1)):=
    zrF.continuous.comp (show Continuous (fun a:Z=>(a.1 0,a.1 1)) by
      dsimp [Z]
      fun_prop)
  have hm:Continuous (fun a:Z=>(a.1,a.2.1,a.2.1)):=by fun_prop
  have hn:Continuous (fun a:Z=>(a.1,a.2.2.1,a.2.2.1)):=by fun_prop
  have hP:=(zrH a.2.1 a.2.1 ha.1).comp
    (f:=fun a:Z=>(a.1,a.2.1,a.2.1)) (x:=a) hm.continuousAt
  have hQ:=(zrH a.2.2.1 a.2.2.1 ha.1).comp
    (f:=fun a:Z=>(a.1,a.2.2.1,a.2.2.1)) (x:=a) hn.continuousAt
  have hc:=zJG (w:=a.2.2.1) (κ:=a.2.2.2) ha.1 ha.2.1
  have hswap:Continuous (fun a:Z=>(a.1,a.2.2.1,a.2.1,a.2.2.2)):=by fun_prop
  have hr:=(zJG (w:=a.2.1) (κ:=a.2.2.2) ha.1 ha.2.2.1).comp
    (f:=fun a:Z=>(a.1,a.2.2.1,a.2.1,a.2.2.2)) (x:=a) hswap.continuousAt
  filter_upwards [hd.continuousAt.eventually_ne ha.1,hP.eventually_ne ha.2.1,
    hQ.eventually_ne ha.2.2.1,hc.eventually (isOpen_Ioi.mem_nhds ha.2.2.2.1),
    hr.eventually (isOpen_Ioi.mem_nhds ha.2.2.2.2)] with b hb hP hQ hc hr
  exact ⟨hb,hP,hQ,hc,hr⟩
end za2
end SR
end
section
open Set Filter
open scoped ContDiff Matrix Topology
namespace SR
namespace za2
open SM RM NF VF
public def zLL:Set (zbI × (Base × Base)):=
  {a | (a.1,a.2.1,a.2.2,zoz a.1)∈ zyC}
lemma ZCb:IsOpen zLL:=by
  apply isOpen_iff_mem_nhds.mpr
  intro a ha
  have hc:=(zT6 ha.1).comp
    (f:=fun b:zbI × (Base × Base)=>b.1) (x:=a)
    continuous_fst.continuousAt
  have hm:ContinuousAt (fun b:zbI × (Base × Base)=>
      (b.1,b.2.1,b.2.2,zoz b.1)) a:=
    continuous_fst.continuousAt.prodMk
      ((continuous_fst.comp continuous_snd).continuousAt.prodMk
        ((continuous_snd.comp continuous_snd).continuousAt.prodMk hc))
  exact hm.eventually (zY7.mem_nhds ha)
lemma Zo2 {X:Type*} [TopologicalSpace X] [CompactSpace X]
    {J:X→ zbI} {v w:X→ Base}
    (hJ:Continuous J) (hv:Continuous v) (hw:Continuous w)
    (hold: ∀ x,(J x,v x,w x)∈ zLL):
    ∃ δ:ℝ,0 < δ∧ ∀ x:X,∀ H:zbI,
      ‖H-J x‖ < δ→ (H,v x,w x)∈ zLL:=by
  let f:=fun x=>(J x,v x,w x)
  have hf:Continuous f:=hJ.prodMk (hv.prodMk hw)
  obtain ⟨δ,hδ,hsub⟩:=(isCompact_range hf).exists_cthickening_subset_open
    ZCb (by rintro _ ⟨x,rfl⟩; exact hold x)
  refine ⟨δ,hδ,?_⟩
  intro x H hH
  apply hsub
  apply Metric.thickening_subset_cthickening
  apply Metric.mem_thickening_iff.mpr
  refine ⟨f x,mem_range_self x,?_⟩
  change dist (H,(v x,w x)) (J x,(v x,w x)) < δ
  rwa [dist_prod_same_right,dist_eq_norm]
lemma Zoe {X:Type*} [TopologicalSpace X] [CompactSpace X]
    {F:RField 4} (hF:ContDiff ℝ ∞ F) {p:X→ Base} {v w:X→ Base}
    (hp:Continuous p) (hv:Continuous v) (hw:Continuous w)
    (hD: ∀ x,gramDet (zaa dx F (p x)) (zaa dy F (p x))≠ 0)
    (hP: ∀ x,zaf F (v x) (v x) (p x)≠ 0)
    (hQ: ∀ x,zaf F (w x) (w x) (p x)≠ 0)
    (hcross: ∀ x,
      let κ:=zcu (zaq F dx dx) (zaq F dx dy)
        (zaq F dy dy) (p x)
      0 < zbs F (v x) (w x) (p x) κ∧
        0 < zbs F (w x) (v x) (p x) κ):
    ∃ δ:ℝ,0 < δ∧ ∀ x:X,∀ G:RField 4,ContDiff ℝ ∞ G→
      ‖zaO G 1 (p x)-zaO F 1 (p x)‖ < δ→
      let κ:=zcu (zaq G dx dx) (zaq G dx dy)
        (zaq G dy dy) (p x)
      0 < zbs G (v x) (w x) (p x) κ∧
        0 < zbs G (w x) (v x) (p x) κ:=by
  have hJ:Continuous (fun x=>zaO F 1 (p x)):=
    (zpk hF 1).continuous.comp hp
  obtain ⟨δ,hδ,hclose⟩:=Zo2 hJ hv hw (by
    intro x
    change (zaO F 1 (p x),v x,w x,
      zoz (zaO F 1 (p x)))∈ zyC
    rw [zIo hF _ (hD x)]
    refine ⟨hD x,?_,?_,?_,?_⟩
    · rw [zjJ hF]; exact hP x
    · rw [zjJ hF]; exact hQ x
    · rw [ztr hF]; exact (hcross x).1
    · rw [ztr hF]; exact (hcross x).2)
  refine ⟨δ,hδ,?_⟩
  intro x G hG hnear
  have hm:=hclose x (zaO G 1 (p x)) hnear
  have hDG:gramDet (zaa dx G (p x)) (zaa dy G (p x))≠ 0:=hm.1
  have hh:=hm.2.2.2
  rw [zIo hG _ hDG] at hh
  simpa only [ztr hG] using hh
end za2
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP zbh RM SM za2 VF
variable {M X:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [TopologicalSpace X] [CompactSpace X]
namespace SmoothingAtlas
variable (A B:SmoothingAtlas M)
lemma Zpp {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (hI: ∀ p,Function.Injective (zbB F p)) (n:zct F)
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    (i:B.centers) {T:JP.Base→ JP.Base} (hT:ContDiff ℝ ∞ T)
    {S:Set JP.Base} (hS:IsOpen S) (hSc:IsCompact (closure S))
    {p:X→ M} {q:X→ JP.Base} (hp:Continuous p) (hq:Continuous q)
    (O:Set M) (P:Set JP.Base)
    (hP: ∀ y∈ P,T y∈ (chart (i:M)).target)
    (hPO: ∀ y∈ P,(chart (i:M)).symm (T y)∈ O)
    (hpO: ∀ x,p x∈ closure O) (hqP: ∀ x,q x∈ closure P ∩ S)
    (hD: ∀ x,NF.gramDet
      (zaa dx (B.zao i T F) (zac (q x)))
      (zaa dy (B.zao i T F) (zac (q x)))≠ 0)
    {v w:X→ SM.Base} (hv:Continuous v) (hw:Continuous w)
    (hpositive: ∀ x,
      0 < zaf (B.zao i T F) (v x) (v x)
        (zac (q x)) ⬝ᵥ sC (n.vector (p x))∧
      0 < zaf (B.zao i T F) (w x) (w x)
        (zac (q x)) ⬝ᵥ sC (n.vector (p x)))
    (hcross: ∀ x,
      0 < zbs (B.zao i T F) (v x) (w x)
        (zac (q x)) (zcu (zaq (B.zao i T F) dx dx)
        (zaq (B.zao i T F) dx dy)
        (zaq (B.zao i T F) dy dy)
        (zac (q x)))∧
      0 < zbs (B.zao i T F) (w x) (v x)
        (zac (q x)) (zcu (zaq (B.zao i T F) dx dx)
        (zaq (B.zao i T F) dx dy)
        (zaq (B.zao i T F) dy dy)
        (zac (q x)))):
    ∃ ρ:ℝ,0 < ρ∧ ∀ G V W:M→ Space,
      ContMDiff pM sM ∞ G→ ContMDiff pM sM ∞ V→
      ContMDiff pM sM ∞ W→ ∀ b c:ℝ,0≤ b→ 0≤ c→ b+c < ρ→
      A.WB 1 2 b (G-F)→ A.WB 1 2 c (W-V)→
      (∀ y∈ O,V=ᶠ[𝓝 y] G)→
      ∀ x:X,
      (0 < zaf (B.zao i T W) (v x) (v x)
        (zac (q x)) ⬝ᵥ
          sC (A.zef W n.vector (p x))∧
       0 < zaf (B.zao i T W) (w x) (w x)
        (zac (q x)) ⬝ᵥ
          sC (A.zef W n.vector (p x)))∧
      (0 < zbs (B.zao i T W) (v x) (w x)
        (zac (q x)) (zcu (zaq (B.zao i T W) dx dx)
        (zaq (B.zao i T W) dx dy)
        (zaq (B.zao i T W) dy dy)
        (zac (q x)))∧
       0 < zbs (B.zao i T W) (w x) (v x)
        (zac (q x)) (zcu (zaq (B.zao i T W) dx dx)
        (zaq (B.zao i T W) dx dy)
        (zaq (B.zao i T W) dy dy)
        (zac (q x)))):=by
  have hread:=B.zfM i hT hF
  have hcoord:=zac.continuous.comp hq
  have hn:=sC.continuous.comp (n.smooth.continuous.comp hp)
  obtain ⟨δv,hδv,hvclose⟩:=zI7 hread hcoord hn hv hD
    (fun x=>(hpositive x).1)
  obtain ⟨δw,hδw,hwclose⟩:=zI7 hread hcoord hn hw hD
    (fun x=>(hpositive x).2)
  have hB (a:X→ SM.Base) (h: ∀ x,0 < zaf (B.zao i T F)
      (a x) (a x) (zac (q x)) ⬝ᵥ sC (n.vector (p x))):
      ∀ x,zaf (B.zao i T F) (a x) (a x)
        (zac (q x))≠ 0:=by
    intro x he
    have hx:=h x
    rw [he,zero_dotProduct] at hx
    exact lt_irrefl 0 hx
  obtain ⟨δc,hδc,hcclose⟩:=Zoe hread hcoord hv hw hD
    (hB v (fun x=>(hpositive x).1)) (hB w (fun x=>(hpositive x).2)) hcross
  let δ:=min δv (min δw δc)
  have hδ:0 < δ:=lt_min hδv (lt_min hδw hδc)
  have hδv':δ≤ δv:=min_le_left _ _
  have hδw':δ≤ δw:=(min_le_right _ _).trans (min_le_left _ _)
  have hδc':δ≤ δc:=(min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ρ,hρ,hcontrol⟩:=A.zDE B hF hI n houter i hT hS hSc hδ
  refine ⟨ρ,hρ,?_⟩
  intro G V W hG hV hW b c hb hc hbc hGF hWV hext x
  obtain ⟨_,hnorm,hjet⟩:=hcontrol G V W hG hV hW b c hb hc hbc hGF hWV O P hP hPO hext
    (p x) (hpO x) (q x) (hqP x)
  have hW':=B.zfM i hT hW
  exact ⟨⟨hvclose x _ hW' _ (hjet.trans_le hδv') (hnorm.trans_le hδv'),
    hwclose x _ hW' _ (hjet.trans_le hδw') (hnorm.trans_le hδw')⟩,
    hcclose x _ hW' (hjet.trans_le hδc')⟩
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP zbh RM SM za2 VF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A B:SmoothingAtlas M)
lemma zTj
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    (n:zct F)
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    (i:B.centers) (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {C:Set M} (hC:IsCompact C)
    (hCs:C ⊆ ((chart (i:M)).trans e).source)
    (hw: ∀ p∈ C,B.weight i p≠ 0)
    (hB: ∀ p∈ C,zaf (B.zao i e.symm F) dy dy
      (zac (e (chart (i:M) p)))≠ 0)
    (havoid: ∀ p∈ C,sC (n.vector p)≠
      -normalize (zaf (B.zao i e.symm F) dy dy
        (zac (e (chart (i:M) p))))):
    ∃ ρ:ℝ,0 < ρ∧ ∀ G V W:M→ Space,
      ContMDiff pM sM ∞ G→ ContMDiff pM sM ∞ V→
      ContMDiff pM sM ∞ W→ ∀ b c:ℝ,0≤ b→ 0≤ c→ b+c < ρ→
      A.WB 1 2 b (G-F)→ A.WB 1 2 c (W-V)→
      ∀ O:Set M,(∀ y∈ O,V=ᶠ[𝓝 y] G)→ ∀ p∈ C ∩ closure O,
      A.ze7 W n.vector p≠ 0∧
      zaf (B.zao i e.symm W) dy dy
        (zac (e (chart (i:M) p)))≠ 0∧
      sC (A.zef W n.vector p)≠
        -normalize (zaf (B.zao i e.symm W) dy dy
          (zac (e (chart (i:M) p)))):=by
  have:CompactSpace C:=isCompact_iff_compactSpace.mp hC
  let Q:C→ JP.Base:=fun p=>e (chart (i:M) p)
  have hQ:Continuous Q:=((chart (i:M)).trans e).continuousOn.comp_continuous
    continuous_subtype_val (fun p=>hCs p.property)
  have hK:IsCompact (Set.range Q):=isCompact_range hQ
  obtain ⟨S,hS,hKS,hSc,_⟩:=zax.zjM hK isOpen_univ (subset_univ _)
  obtain ⟨δ,hδ,hstab⟩:=zI6 (B.zfM i hi hF.1)
    (zac.continuous.comp hQ) (sC.continuous.comp
      (n.smooth.continuous.comp continuous_subtype_val)) continuous_const
    (fun p:C=>B.zAP i e he hi hF (hCs p.property) (hw p p.property))
    (fun p:C=>hB p p.property) (fun p:C=>havoid p p.property)
  obtain ⟨ρ,hρ,hcontrol⟩:=A.zDE B hF.1 (IsSmoothIsometricImmersion.mfderiv_injective hF)
    n houter i hi hS hSc hδ
  refine ⟨ρ,hρ,?_⟩
  intro G V W hG hV hW b c hb hc hbc hGF hWV O hext p hp
  let P:=zAK (i:M) e O
  have hP:=zNe (i:M) e O
  obtain ⟨hne,hn,hj⟩:=hcontrol G V W hG hV hW b c hb hc hbc hGF hWV O P
    (fun y hy=>(hP y hy).1) (fun y hy=>(hP y hy).2) hext p hp.2
    (Q ⟨p,hp.1⟩) ⟨zNd (i:M) e O (hCs hp.1) hp.2,
      hKS (mem_range_self (⟨p,hp.1⟩:C))⟩
  exact ⟨hne,hstab ⟨p,hp.1⟩ _ (B.zfM i hi hW) _ hj hn⟩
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
lemma ZQA {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F):
    ContMDiff pM 𝓘(ℝ,Vec) ∞ (c.second F):=by
  exact sC.contDiff.contMDiff.comp
    (B.ZIv c.index c.phase c.smooth c.inverse_smooth hF
      c.zDO.1 c.zDO.2.2.2 contDiff_const contDiff_const)
lemma zu5 (F:M→ Space) {p:M} (hp:p∈ c.carrier):
    c.second F p=zaf (B.zao c.index c.phase.symm F)
      dy dy (c.coordinate p):=by
  apply B.Zb3 c.index c.phase c.cutoff F (fun _=>dy) (fun _=>dy)
    (c.source hp).1
  · exact B.outer_one c.index p (subset_tsupport _ (c.active p hp))
  · exact c.zDO.2.2.1 _ ⟨p,hp,rfl⟩
lemma Zxm (A:SmoothingAtlas M)
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    (n:zct F)
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    (hB: ∀ p∈ c.carrier,c.second F p≠ 0)
    (havoid: ∀ p∈ c.carrier,sC (n.vector p)≠ -normalize (c.second F p)):
    ∃ ρ:ℝ,0 < ρ∧ ∀ G V W:M→ Space,
      ContMDiff pM sM ∞ G→ ContMDiff pM sM ∞ V→
      ContMDiff pM sM ∞ W→ ∀ b d:ℝ,0≤ b→ 0≤ d→ b+d < ρ→
      A.WB 1 2 b (G-F)→ A.WB 1 2 d (W-V)→
      ∀ O:Set M,(∀ y∈ O,V=ᶠ[𝓝 y] G)→ ∀ p∈ c.carrier ∩ closure O,
      A.ze7 W n.vector p≠ 0∧c.second W p≠ 0∧
      sC (A.zef W n.vector p)≠ -normalize (c.second W p):=by
  obtain ⟨ρ,hρ,hpres⟩:=A.zTj B hF n houter
    c.index c.phase c.smooth c.inverse_smooth c.compact c.source c.active
    (fun p hp=>by simpa only [c.zu5 F hp,coordinate] using hB p hp)
    (fun p hp=>by simpa only [c.zu5 F hp,coordinate] using havoid p hp)
  refine ⟨ρ,hρ,?_⟩
  intro G V W hG hV hW b d hb hd hbd hGF hWV O hext p hp
  simpa only [c.zu5 W hp.1,coordinate] using hpres G V W hG hV hW b d hb hd hbd hGF hWV O hext p hp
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
lemma ZQx {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    {p:M} (hc:p∈ c.carrier) (hd:p∈ d.carrier):
    c.second F p=zaf (B.zao d.index d.phase.symm F)
      (c.zmH d p) (c.zmH d p) (d.coordinate p):=
  c.zGE B d.index d.phase d.smooth d.inverse_smooth hF hc (d.source hd) (d.active p hd)
lemma ZPz {g:SmoothMetric M} {F:M→ Space}
    (hF:IsSmoothIsometricImmersion M g F) {p:M} (hc:p∈ c.carrier) (hd:p∈ d.carrier):
    let H:=B.zao d.index d.phase.symm F
    c.crossing d F p=zbs H (c.zmH d p) dy (d.coordinate p)
      (zcu (zaq H dx dx) (zaq H dx dy) (zaq H dy dy)
        (d.coordinate p)):=by
  have hh:=c.zKe d B d.index d.phase d.smooth d.inverse_smooth hF hc hd
    (d.source hd) (d.active p hd)
  have hx:d.coordinate p∈ (zas (d.index:M) d.phase).target:=
    (zas (d.index:M) d.phase).map_source (d.source hd)
  dsimp only at hh ⊢
  change c.crossing d F p=zbs _ (c.zmH d p)
    (fderiv ℝ (zbS (d.index:M) d.phase (d.index:M) d.phase) (d.coordinate p) dy)
    (d.coordinate p) _ at hh
  rw [zG2 _ _ hx,ContinuousLinearMap.id_apply] at hh
  exact hh
omit [CompactSpace M] in
lemma Zuy:ContinuousOn (c.zmH d) (c.carrier ∩ d.carrier):=by
  let T:=zbS (c.index:M) c.phase (d.index:M) d.phase
  have ht:ContDiffOn ℝ ∞ (fun x=>fderiv ℝ T x dy) T.source:=
    ((zq0 (c.index:M) c.phase c.inverse_smooth
      (d.index:M) d.phase d.smooth).fderiv_of_isOpen T.open_source (by simp)).clm_apply contDiffOn_const
  apply ht.continuousOn.comp (c.zUB.mono inter_subset_left)
  intro p hp
  exact zs2 _ _ _ _ (c.source hp.1) (d.source hp.2)
end zcb
end FS
end SR
end
section
open Set Filter Manifold
open scoped Topology
namespace SR
open SM
variable {M:Type*} [TopologicalSpace M]
lemma zS2 (E:OpenPartialHomeomorph M Base)
    {D:Set M} (hD:IsOpen D) (hK:IsCompact (closure D))
    (hS:closure D ⊆ E.source):
    IsOpen (E '' D)∧closure (E '' D)=E '' closure D∧
      frontier (E '' D)=E '' frontier D∧IsCompact (closure (E '' D)):=by
  have hSD:D ⊆ E.source:=subset_trans subset_closure hS
  have hI:E.IsImage D (E '' D):=by
    intro p hp
    constructor
    · rintro ⟨q,hq,he⟩
      have hqp:=E.injOn (hSD hq) hp he
      exact hqp ▸ hq
    · exact fun hpD=>⟨p,hpD,rfl⟩
  have hIE:E.target ∩ E '' D=E '' D:=inter_eq_right.mpr (by
    rintro _ ⟨p,hp,rfl⟩
    exact E.map_source (hSD hp))
  have hO:IsOpen (E '' D):=by
    rw [← hIE]
    exact hI.isOpen_iff.mp (E.open_source.inter hD)
  have hC:IsCompact (E '' closure D):=hK.image_of_continuousOn (E.continuousOn.mono hS)
  have hc:closure (E '' D)=E '' closure D:=by
    apply Subset.antisymm
    · exact closure_minimal (image_mono subset_closure) hC.isClosed
    · rintro _ ⟨p,hp,rfl⟩
      exact (hI.closure (hS hp)).mpr hp
  have hf:frontier (E '' D)=E '' frontier D:=by
    rw [frontier,hO.interior_eq,hc,frontier,hD.interior_eq]
    ext y
    constructor
    · rintro ⟨⟨p,hp,rfl⟩,hn⟩
      exact ⟨p,⟨hp,fun hpD=>hn ⟨p,hpD,rfl⟩⟩,rfl⟩
    · rintro ⟨p,⟨hp,hn⟩,rfl⟩
      refine ⟨⟨p,hp,rfl⟩,?_⟩
      rintro ⟨q,hq,he⟩
      have hqp:=E.injOn (hSD hq) (hS hp) he
      exact hn (hqp ▸ hq)
  exact ⟨hO,hc,hf,hc ▸ hC⟩
lemma Zpn {D Ω G:Set Base}
    (hD:IsOpen D) (hK:IsCompact (closure D))
    (hΩ:IsOpen Ω) (hDΩ:closure D ⊆ Ω)
    (hG:IsOpen G) (hDG:frontier D ⊆ G):
    ∃ V:Set Base,IsOpen V∧IsCompact (closure V)∧closure D ⊆ V∧
      closure V ⊆ Ω∧closure V \ D ⊆ G:=by
  have hcover:closure D ⊆ Ω ∩ (D ∪ G):=by
    intro p hp
    refine ⟨hDΩ hp,?_⟩
    by_cases hi:p∈ D
    · exact Or.inl hi
    · exact Or.inr (hDG ⟨hp,by simpa only [hD.interior_eq] using hi⟩)
  obtain ⟨V,hV,hKV,hVG⟩:=hK.exists_isOpen_closure_subset
    ((hΩ.inter (hD.union hG)).mem_nhdsSet.mpr hcover)
  obtain ⟨B,hB,hKB,hBc⟩:=exists_isOpen_superset_and_isCompact_closure hK
  let W:=V ∩ B
  have hWV:closure W ⊆ closure V:=closure_mono inter_subset_left
  have hWB:closure W ⊆ closure B:=closure_mono inter_subset_right
  refine ⟨W,hV.inter hB,hBc.of_isClosed_subset isClosed_closure hWB,
    fun p hp=>⟨hKV hp,hKB hp⟩,fun p hp=>(hVG (hWV hp)).1,?_⟩
  intro p hp
  exact (hVG (hWV hp.1)).2.resolve_left hp.2
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace SR
open zbh SM RM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
namespace zct
variable {F:M→ Space} (n:zct F)
omit [IsManifold pM ∞ M] in
lemma ZMf (hF:ContMDiff pM sM ∞ F)
    {u:Base→ M} {x:Base} (hu:ContMDiffAt 𝓘(ℝ,Base) pM ∞ u x) (v:Base):
    zaa v (sC ∘ F ∘ u) x ⬝ᵥ sC (n.vector (u x))=0:=by
  have hF':ContMDiff pM 𝓘(ℝ,NF.Vec) ∞ (sC ∘ F):=
    sC.contDiff.contMDiff.comp hF
  change fderiv ℝ ((sC ∘ F) ∘ u) x v ⬝ᵥ _=0
  rw [← mfderiv_eq_fderiv,mfderiv_comp x (hF'.mdifferentiable (by simp)).mdifferentiableAt
    (hu.mdifferentiableAt (by simp))]
  rw [mfderiv_comp (u x)
    ((sC.contDiff (n:=(∞ :ℕ∞ω))).contMDiff.mdifferentiable (by simp)).mdifferentiableAt
    (hF.mdifferentiable (by simp)).mdifferentiableAt,
    mfderiv_eq_fderiv,sC.fderiv]
  let vx:TangentSpace 𝓘(ℝ,Base) x:=v
  let w:TangentSpace pM (u x):=mfderiv 𝓘(ℝ,Base) pM u x vx
  change sC (mfderiv pM sM F (u x) w) ⬝ᵥ
    sC (n.vector (u x))=0
  exact (zeQ _ _).trans (n.normal _ w)
public def inPhase (q:M) (e:OpenPartialHomeomorph JP.Base JP.Base):
    Base→ NF.Vec:=sC ∘ n.vector ∘ (zas q e).symm
lemma zYu (q:M) (e:OpenPartialHomeomorph JP.Base JP.Base)
    (hi:ContDiff ℝ ∞ e.symm):
    ContDiffOn ℝ ∞ (n.inPhase q e) (zas q e).target:=
  (sC.contDiff.contMDiff.comp n.smooth |>.comp_contMDiffOn
    (zBJ q e hi)).contDiffOn
omit [IsManifold pM ∞ M] in
lemma ZAU (q:M) (e:OpenPartialHomeomorph JP.Base JP.Base)
    (x:Base):n.inPhase q e x ⬝ᵥ n.inPhase q e x=1:=by
  change sC (n.vector _) ⬝ᵥ sC (n.vector _)=1
  rw [zeQ,real_inner_self_eq_norm_sq,n.unit]
  norm_num
lemma zYt (hF:ContMDiff pM sM ∞ F)
    (q:M) (e:OpenPartialHomeomorph JP.Base JP.Base)
    (hi:ContDiff ℝ ∞ e.symm) {x:Base} (hx:x∈ (zas q e).target)
    (v:Base):zaa v (zqZ q e F) x ⬝ᵥ n.inPhase q e x=0:=by
  exact n.ZMf hF
    ((zBJ q e hi x hx).contMDiffAt
      ((zas q e).open_target.mem_nhds hx)) v
end zct
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open zbh SM RM VF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace zcb
variable {B:SmoothingAtlas M} (c:zcb B)
lemma ZzA {D:Set M} (hD:IsOpen D)
    (hDs:closure D ⊆ (zas (c.index:M) c.phase).source)
    (hfront:c.carrier=frontier D)
    {F:M→ Space} (n:zct F)
    (hold: ∀ p∈ c.carrier,c.second F p≠ 0∧
      sC (n.vector p)≠ -normalize (c.second F p)):
    ∀ x∈ frontier ((zas (c.index:M) c.phase) '' D),
      zaf (B.zao c.index c.phase.symm F) dy dy x≠ 0∧
      normalize (zaf (B.zao c.index c.phase.symm F) dy dy x)≠
        -n.inPhase (c.index:M) c.phase x:=by
  let E:=zas (c.index:M) c.phase
  have hK:IsCompact (closure D):=isClosed_closure.isCompact
  have h:=zS2 E hD hK hDs
  intro x hx
  rw [h.2.2.1] at hx
  obtain ⟨p,hp,rfl⟩:=hx
  have hpc:p∈ c.carrier:=hfront.symm ▸ hp
  have hsec:c.second F p=zaf (B.zao c.index c.phase.symm F)
      dy dy (E p):=c.zu5 F hpc
  have hn:n.inPhase (c.index:M) c.phase (E p)=sC (n.vector p):=by
    change sC (n.vector (E.symm (E p)))=_
    rw [E.left_inv (hDs (frontier_subset_closure hp))]
  rw [← hsec,hn]
  refine ⟨(hold p hpc).1,?_⟩
  intro he
  apply (hold p hpc).2
  rw [he,neg_neg]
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
namespace SmoothingAtlas
variable (B:SmoothingAtlas M)
lemma ZJc (j:B.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    {K:Set M} (hKs:K ⊆ (zas (j:M) e).source)
    (hactive: ∀ p∈ K,B.weight j p≠ 0) {r:ℝ}
    (hsmall: ∀ p∈ K,‖ccV (j:M) p-ccV (j:M) (j:M)‖ < r):
    ∃ Ω:Set Base,IsOpen Ω∧(zas (j:M) e) '' K ⊆ Ω∧
      Ω ⊆ (zas (j:M) e).target∧
      ∀ x∈ Ω,B.weight j ((zas (j:M) e).symm x)≠ 0∧
        ‖ccV (j:M) ((zas (j:M) e).symm x)-
          ccV (j:M) (j:M)‖ < r:=by
  let E:=zas (j:M) e
  let P:={p:M | B.weight j p≠ 0} ∩
    ((ccV (j:M)).source ∩ (ccV (j:M)) ⁻¹'
      Metric.ball (ccV (j:M) (j:M)) r)
  have hP:IsOpen P:=(isOpen_ne.preimage (B.weight_smooth j).continuous).inter
    ((ccV (j:M)).isOpen_inter_preimage Metric.isOpen_ball)
  let W:=E.source ∩ P
  have hW:IsOpen W:=E.open_source.inter hP
  let Ω:=E '' W
  refine ⟨Ω,E.isOpen_image_of_subset_source hW inter_subset_left,?_,?_,?_⟩
  · rintro x ⟨p,hp,rfl⟩
    refine ⟨p,⟨hKs hp,hactive p hp,?_,?_⟩,rfl⟩
    · have hs:p∈ (chart (j:M)).source:=(hKs hp).1
      simpa only [zcD,chart_source] using hs
    · simpa only [Set.mem_preimage,Metric.mem_ball,dist_eq_norm] using hsmall p hp
  · rintro x ⟨p,hp,rfl⟩
    exact E.map_source hp.1
  · rintro x ⟨p,hp,rfl⟩
    rw [E.left_inv hp.1]
    exact ⟨hp.2.1,by simpa only [Set.mem_preimage,Metric.mem_ball,dist_eq_norm] using hp.2.2.2⟩
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Matrix Topology
namespace SR
namespace RM
open SM NF zai
lemma ZBm {F:RField 4} (hF:ContDiff ℝ ∞ F) (p:Base)
    (i:Fin 3):
    zgq (zcB F p,fderiv ℝ (zcB F) p) i=
      let X:=zaa dx F p
      let Y:=zaa dy F p
      let C:=(![zaa dx (zaa dx F) p,
        zaa dx (zaa dy F) p,zaa dy (zaa dy F) p]:Fin 3→ RVec 4) i
      (((Y ⬝ᵥ Y)*(X ⬝ᵥ C)-(X ⬝ᵥ Y)*(Y ⬝ᵥ C))/gramDet X Y,
       ((X ⬝ᵥ X)*(Y ⬝ᵥ C)-(X ⬝ᵥ Y)*(X ⬝ᵥ C))/gramDet X Y):=by
  have hcomm:=zqK hF p dy dx
  fin_cases i <;>
    simp only [zgq,zj1,Matrix.cons_val_zero',Matrix.cons_val_succ']
  all_goals
    simp only [zYz hF]
    simp only [zcB,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
    simp only [zBe hF,hcomm]
    simp only [zaq,NF.gramDet,dotProduct_comm]
    congr 1 <;> congr 1 <;> ring
lemma Zfr {F:RField 4} (hF:ContDiff ℝ ∞ F)
    (p v w:Base):
    let Gamma:=zgq (zcB F p,fderiv ℝ (zcB F) p)
    zaa v (zaa w F) p=
      fderiv ℝ F p (zjN Gamma v w) + zaf F v w p:=by
  dsimp only
  have hb (i:Fin 3):
      (![zaa dx (zaa dx F) p,zaa dx (zaa dy F) p,
        zaa dy (zaa dy F) p]:Fin 3→ RVec 4) i=
      fderiv ℝ F p
        (zgq (zcB F p,fderiv ℝ (zcB F) p) i) +
      zak F p i:=by
    rw [ZBm hF p i]
    change _=zaa _ F p + _
    conv_rhs=>lhs; rw [zh1]
    fin_cases i <;> simp only [zak,Matrix.cons_val_zero',Matrix.cons_val_succ',
      zaf,zaQ] <;> abel
  have h0:=hb 0
  have h1:=hb 1
  have h2:=hb 2
  change zaa dx (zaa dx F) p=_ at h0
  change zaa dx (zaa dy F) p=_ at h1
  change zaa dy (zaa dy F) p=_ at h2
  rw [zON hF,h0,h1,h2,zjN,map_add,map_add,
    map_smul,map_smul,map_smul,zoi hF]
  simp only [zak]
  module
lemma ZP2 {phi:Base→ ℝ} {f:Base→ Base}
    (hphi:ContDiff ℝ ∞ phi) (hf:ContDiff ℝ ∞ f) (v w p:Base):
    zaa v (zaa w (phi ∘ f)) p=
      zaa (fderiv ℝ f p v) (zaa (fderiv ℝ f p w) phi) (f p) +
      fderiv ℝ phi (f p) (zaa v (zaa w f) p):=by
  have hDF:ContDiff ℝ ∞ (fderiv ℝ phi):=hphi.fderiv_right (m:= ∞) (by simp)
  have hD1:=((hDF.differentiable (by simp)) (f p)).hasFDerivAt.comp p
    ((hf.differentiable (by simp)) p).hasFDerivAt
  have hD2:=(((hf.fderiv_right (m:= ∞) (by simp)).clm_apply
      (show ContDiff ℝ ∞ (fun _:Base=>w) from contDiff_const)).differentiable
    (by simp) p).hasFDerivAt
  have hp:=hD1.clm_apply hD2
  have he:(fun q=>(fderiv ℝ phi ∘ f) q (zaa w f q))=zaa w (phi ∘ f):=by
    funext q
    simp only [zaa,fderiv_comp q (hphi.differentiable (by simp) _) (hf.differentiable (by simp) _),
      ContinuousLinearMap.comp_apply,Function.comp_apply]
  change HasFDerivAt (fun q=>(fderiv ℝ phi ∘ f) q (zaa w f q)) _ p at hp
  rw [he] at hp
  have heval:=congrArg (fun L=>L v) hp.fderiv
  have hsecond:=(((hDF.differentiable (by simp)) (f p)).hasFDerivAt.clm_apply
    (hasFDerivAt_const (fderiv ℝ f p w) (f p))).fderiv
  change fderiv ℝ (fun q=>fderiv ℝ phi q (fderiv ℝ f p w)) (f p)=_ at hsecond
  change fderiv ℝ (zaa (fderiv ℝ f p w) phi) (f p)=_ at hsecond
  change fderiv ℝ (zaa w (phi ∘ f)) p v=
    fderiv ℝ (zaa (fderiv ℝ f p w) phi) (f p) (fderiv ℝ f p v) +
    fderiv ℝ phi (f p) (fderiv ℝ (fun x=>fderiv ℝ f x w) p v)
  rw [hsecond]
  simpa only [zaa,add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    zero_apply,map_zero,zero_add,add_zero,Function.comp_apply,add_comm] using heval
lemma ZI0 {F:RField 4} {f:Base→ Base}
    (hF:ContDiff ℝ ∞ F) (hf:ContDiff ℝ ∞ f) (p:Base)
    (hImm:Function.Injective (fderiv ℝ F (f p)))
    (hdet:zbJ (fderiv ℝ f p)≠ 0):
    let oldGamma:=zgq (zcB F (f p),
      fderiv ℝ (zcB F) (f p))
    let newGamma:=zgq (zcB (F ∘ f) p,
      fderiv ℝ (zcB (F ∘ f)) p) 2
    fderiv ℝ f p newGamma=zaa dy (zaa dy f) p +
      zjN oldGamma (fderiv ℝ f p dy) (fderiv ℝ f p dy):=by
  dsimp only
  apply hImm
  have hD:=zfX _ hImm
  have hs:=Zft hF hf dy dy p
  rw [Zfr hF] at hs
  have hn:=Zfr (hF.comp hf) p dy dy
  simp only [zjN,dy,zero_mul,one_mul,mul_zero,add_zero,zero_add,
    zero_smul,one_smul] at hn
  change zaa dy (zaa dy (F ∘ f)) p=
    fderiv ℝ (F ∘ f) p
      (zgq (zcB (F ∘ f) p,
        fderiv ℝ (zcB (F ∘ f)) p) 2) +
      zaf (F ∘ f) dy dy p at hn
  rw [zsO hF hf dy dy p hD hdet] at hn
  have he:=hn.symm.trans hs
  rw [fderiv_comp p (hF.differentiable (by simp) _) (hf.differentiable (by simp) _),
    ContinuousLinearMap.comp_apply] at he
  rw [map_add]
  apply add_right_cancel (b:=zaf F (fderiv ℝ f p dy) (fderiv ℝ f p dy) (f p))
  exact he.trans (by abel)
lemma zFy {F:RField 4} {phi:Base→ ℝ} {f:Base→ Base}
    (hF:ContDiff ℝ ∞ F) (hphi:ContDiff ℝ ∞ phi) (hf:ContDiff ℝ ∞ f)
    (p:Base) (hphase:phi ∘ f=ᶠ[𝓝 p] Prod.fst)
    (hImm:Function.Injective (fderiv ℝ F (f p)))
    (hdet:zbJ (fderiv ℝ f p)≠ 0):
    zcp (zcB (F ∘ f)) Prod.fst p dy dy=
      zcp (zcB F) phi (f p)
        (fderiv ℝ f p dy) (fderiv ℝ f p dy):=by
  let a:=fderiv ℝ f p dy
  let oldGamma:=zgq (zcB F (f p),
      fderiv ℝ (zcB F) (f p))
  let newGamma:=zgq (zcB (F ∘ f) p,
      fderiv ℝ (zcB (F ∘ f)) p) 2
  have hd:(fderiv ℝ phi (f p)).comp (fderiv ℝ f p)=ContinuousLinearMap.fst ℝ ℝ ℝ:=by
    rw [← fderiv_comp p (hphi.differentiable (by simp) _) (hf.differentiable (by simp) _),
      hphase.fderiv_eq,fderiv_fst]
  have hs:zaa dy (zaa dy (phi ∘ f)) p=0:=by
    have he:zaa dy (phi ∘ f)=ᶠ[𝓝 p] zaa dy Prod.fst:=by
      filter_upwards [hphase.eventuallyEq_nhds] with x hx
      exact congrArg (fun L:Base→L[ℝ] ℝ=>L dy) hx.fderiv_eq
    rw [zaa,he.fderiv_eq]
    change zaa dy (zaa dy Prod.fst) p=0
    have he:zaa dy (Prod.fst:Base→ ℝ)=fun _=>0:=by
      funext q
      simp [zaa,fderiv_fst,dy]
    rw [he]
    simp [zaa]
  rw [ZP2 hphi hf] at hs
  have hc:=ZI0 hF hf p hImm hdet
  change fderiv ℝ f p newGamma=_ + zjN oldGamma a a at hc
  have hp:=congrArg (fderiv ℝ phi (f p)) hc
  rw [map_add] at hp
  have hn:fderiv ℝ phi (f p) (fderiv ℝ f p newGamma)=newGamma.1:=by
    change ((fderiv ℝ phi (f p)).comp (fderiv ℝ f p)) newGamma=_
    rw [hd]
    rfl
  rw [hn] at hp
  rw [zJR,zcp,
    zuJ]
  change -newGamma.1=zaa a (zaa a phi) (f p) -
    fderiv ℝ phi (f p) (zjN oldGamma a a)
  change zaa a (zaa a phi) (f p) + _=0 at hs
  linarith
end RM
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
public def zja (i:A.centers) (F:M→ Space):RField 4:=
  A.zaj i F ∘ zac.symm
lemma zGc (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F):
    ContDiff ℝ ∞ (A.zja i F):=
  (A.za3 i hF).comp zac.symm.contDiff
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace SR
open SM RM zai zbh
lemma zUt {h k:Base→ zae.Tensor} {p:Base}
    (hh:h=ᶠ[𝓝 p] k) (phi:Base→ ℝ) (v w:Base):
    zcp h phi p v w=zcp k phi p v w:=by
  simp only [zcp,hh.eq_of_nhds,hh.fderiv_eq]
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace SR
open SM RM zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma zJP {g:SmoothMetric M} {F:M→ Space}
    (hF:IsSmoothIsometricImmersion M g F) (q:M) {x:Base}
    (hx:x∈ zeA q) (v w:Base):
    zaq (zaG F q) v w x=zae.evaluate (zbP g q x) v w:=by
  have hi:=((zrJ q) x hx).contMDiffAt
    ((zhJ q).mem_nhds hx)
  have hm:=(hF.1 (zdn q x)).mdifferentiableAt (by simp)
  have hic:=hi.mdifferentiableAt (by simp)
  have hd:=mfderiv_comp x hm hic
  rw [mfderiv_eq_fderiv] at hd
  have hs:DifferentiableAt ℝ (F ∘ zdn q) x:=(hm.comp x hic).differentiableAt
  have he:fderiv ℝ (zaG F q) x=sC.toContinuousLinearMap.comp
      ((mfderiv pM sM F (zdn q x)).comp
        (mfderiv 𝓘(ℝ,Base) pM (zdn q) x)):=by
    change fderiv ℝ (sC ∘ (F ∘ zdn q)) x=_
    rw [fderiv_comp x sC.differentiableAt hs,sC.fderiv,hd]
    rfl
  rw [zwe]
  change fderiv ℝ (zaG F q) x v ⬝ᵥ fderiv ℝ (zaG F q) x w=_
  rw [he]
  let vv:TangentSpace 𝓘(ℝ,Base) x:=v
  let ww:TangentSpace 𝓘(ℝ,Base) x:=w
  let dv:TangentSpace pM (zdn q x):=
    mfderiv 𝓘(ℝ,Base) pM (zdn q) x vv
  let dw:TangentSpace pM (zdn q x):=
    mfderiv 𝓘(ℝ,Base) pM (zdn q) x ww
  change sC (mfderiv pM sM F (zdn q x) dv) ⬝ᵥ
    sC (mfderiv pM sM F (zdn q x) dw)=g.inner _ dv dw
  exact (zeQ _ _).trans (hF.2 _ dv dw)
lemma ZrH {g:SmoothMetric M} {F:M→ Space}
    (hF:IsSmoothIsometricImmersion M g F) (q:M) {x:Base}
    (hx:x∈ zeA q):
    zcB (zaG F q) x=zbP g q x:=by
  ext k
  fin_cases k
  · change zaq (zaG F q) dx dx x=zbP g q x 0
    simpa [zae.evaluate,dx,dy] using zJP hF q hx dx dx
  · change zaq (zaG F q) dx dy x=zbP g q x 1
    simpa [zae.evaluate,dx,dy] using zJP hF q hx dx dy
  · change zaq (zaG F q) dy dy x=zbP g q x 2
    simpa [zae.evaluate,dx,dy] using zJP hF q hx dy dy
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP zbh SM RM zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zNj (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base) (F:M→ Space)
    {x:SM.Base} (hx:x∈ (zas (i:M) e).target)
    (ho:A.outer i=ᶠ[𝓝 ((zas (i:M) e).symm x)] (fun _=>1)):
    A.zao i e.symm F=ᶠ[𝓝 x] zqZ (i:M) e F:=by
  have hh:=ho.comp_tendsto ((zas (i:M) e).continuousAt_symm hx)
  filter_upwards [(zas (i:M) e).open_target.mem_nhds hx,hh] with y hy hoy
  have hyt:e.symm (zac.symm y)∈ (chart (i:M)).target:=hy.2
  change sC (A.zay i F (e.symm (zac.symm y)))=
    sC (F ((chart (i:M)).symm (e.symm (zac.symm y))))
  change A.outer i ((chart (i:M)).symm (e.symm (zac.symm y)))=1 at hoy
  simp only [zay,localize,indicator_of_mem hyt,hoy,one_pow,one_smul]
lemma ZdW (i:A.centers) (F:M→ Space) {p:M}
    (hp:p∈ (chart (i:M)).source) (ho:A.outer i=ᶠ[𝓝 p] (fun _=>1)):
    A.zja i F=ᶠ[𝓝 (ccV (i:M) p)] zaG F (i:M):=by
  let e:OpenPartialHomeomorph JP.Base JP.Base:= .refl _
  have hx:ccV (i:M) p∈ (zas (i:M) e).target:=by
    change (zac.symm (ccV (i:M) p)∈ Set.univ)∧
      e.symm (zac.symm (ccV (i:M) p))∈ (chart (i:M)).target
    refine ⟨mem_univ _,?_⟩
    rw [show ccV (i:M) p=zac (chart (i:M) p) from rfl,
      zac.symm_apply_apply]
    exact (chart (i:M)).map_source hp
  have hback:(zas (i:M) e).symm (ccV (i:M) p)=p:=by
    change (chart (i:M)).symm (zac.symm (ccV (i:M) p))=p
    rw [show ccV (i:M) p=zac (chart (i:M) p) from rfl,
      zac.symm_apply_apply,(chart (i:M)).left_inv hp]
  have hh:=A.zNj i e F hx (by rwa [hback])
  exact hh
lemma ZNk (i:A.centers) {g:SmoothMetric M} {F:M→ Space}
    (hF:IsSmoothIsometricImmersion M g F) {p:M}
    (hp:p∈ (chart (i:M)).source) (ho:A.outer i=ᶠ[𝓝 p] (fun _=>1)):
    zcB (A.zja i F)=ᶠ[𝓝 (ccV (i:M) p)]
      zbP g (i:M):=by
  have hg:=A.ZdW i F hp ho
  have hpc:p∈ (ccV (i:M)).source:=by
    simpa only [zcD,chart_source] using hp
  have hpt:ccV (i:M) p∈ zeA (i:M):=by
    rw [← zjr]
    exact (ccV (i:M)).map_source hpc
  filter_upwards [hg.eventuallyEq_nhds,(zhJ (i:M)).mem_nhds hpt] with y hy hyt
  rw [← ZrH hF (i:M) hyt]
  simp only [zcB,zaq,zaa,hy.fderiv_eq]
lemma ZdX (i:A.centers) {g:SmoothMetric M} {F:M→ Space}
    (hF:IsSmoothIsometricImmersion M g F) {p:M}
    (hp:p∈ (chart (i:M)).source) (ho:A.outer i=ᶠ[𝓝 p] (fun _=>1)):
    Function.Injective (fderiv ℝ (A.zja i F) (ccV (i:M) p)):=by
  rw [(A.ZdW i F hp ho).fderiv_eq]
  apply ztL hF.1 (IsSmoothIsometricImmersion.mfderiv_injective hF)
  rw [← zjr]
  apply (ccV (i:M)).map_source
  simpa only [zcD,chart_source] using hp
lemma Zc9 (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (n:zct F)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (hi:ContDiff ℝ ∞ e.symm) {x:SM.Base}
    (hx:x∈ (zas (i:M) e).target)
    (ho:A.outer i=ᶠ[𝓝 ((zas (i:M) e).symm x)] (fun _=>1))
    (v:SM.Base):
    zaa v (A.zao i e.symm F) x ⬝ᵥ n.inPhase (i:M) e x=0:=by
  rw [zaa,(A.zNj i e F hx ho).fderiv_eq]
  exact n.zYt hF (i:M) e hi hx v
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
namespace SmoothingAtlas
open JP zbh SM RM zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
variable (A:SmoothingAtlas M)
lemma ZI9 (i:A.centers)
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {phi:SM.Base→ ℝ} (hphi:ContDiff ℝ ∞ phi)
    (hphase: ∀ x,(zg7 e x).1=phi x)
    {p:M} (hp:p∈ (zas (i:M) e).source) (ho:A.outer i=ᶠ[𝓝 p] (fun _=>1))
    (hpositive: ∀ v:SM.Base,v≠ 0→
      0 < zcp (zbP g (i:M)) phi (ccV (i:M) p) v v):
    0 < zcp (zcB (A.zao i e.symm F))
      Prod.fst (zac (e (chart (i:M) p))) dy dy:=by
  let er:=zg7 e
  let x:=zac (e (chart (i:M) p))
  have hx:x∈ er.target:=by
    change zac.symm (zac (e (chart (i:M) p)))∈ e.target
    rw [zac.symm_apply_apply]
    exact e.map_source hp.2
  have hback:er.symm x=ccV (i:M) p:=by
    change zac (e.symm (zac.symm (zac (e (chart (i:M) p)))))=_
    rw [zac.symm_apply_apply]
    have hps:chart (i:M) p∈ e.source:=hp.2
    exact (congrArg zac (e.left_inv hps)).trans (show zac (chart (i:M) p)=ccV (i:M) p from rfl)
  have her:=zBj e he
  have hir:=zxw e hi
  have hcomp:phi ∘ er.symm=ᶠ[𝓝 x] Prod.fst:=by
    filter_upwards [er.open_target.mem_nhds hx] with y hy
    change phi (er.symm y)=y.1
    rw [← hphase,er.right_inv hy]
  have hdet:zbJ (fderiv ℝ er.symm x)≠ 0:=
    zkz er.open_target er.open_source hir.contDiffOn
      her.contDiffOn er.symm.mapsTo (fun y hy=>er.right_inv hy) hx
  have hI:Function.Injective (fderiv ℝ (A.zja i F) (er.symm x)):=by
    rw [hback]
    exact A.ZdX i hF hp.1 ho
  have hH:=zFy (A.zGc i hF.1) hphi hir x hcomp hI hdet
  have hmap:A.zao i e.symm F=A.zja i F ∘ er.symm:=by
    funext y
    simp only [zao,zja,Function.comp_apply,er,zGi]
    have hb:(pI:JP.Base→ SM.Base)=zac:=rfl
    have hbs:(pI.symm:SM.Base→ JP.Base)=zac.symm:=rfl
    rw [hb,hbs,zac.symm_apply_apply]
  rw [hmap,hH,hback,
    zUt (A.ZNk i hF hp.1 ho)]
  apply hpositive
  have hI':=zsd er her hir hx
  intro hz
  have hh:(dy:SM.Base)=0:=hI' (hz.trans (map_zero _).symm)
  exact (show (dy:SM.Base)≠ 0 by simp [dy]) hh
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP zbh SM RM zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma ZIM (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base) (F:M→ Space):
    A.zao i e.symm F=A.zja i F ∘ (zg7 e).symm:=by
  funext y
  simp only [zao,zja,Function.comp_apply,zGi]
  have hb:(pI:JP.Base→ SM.Base)=zac:=rfl
  have hbs:(pI.symm:SM.Base→ JP.Base)=zac.symm:=rfl
  rw [hb,hbs,zac.symm_apply_apply]
lemma ZJa (i:A.centers)
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {p:M} (hp:p∈ (zas (i:M) e).source)
    (ho:A.outer i=ᶠ[𝓝 p] (fun _=>1)):
    Function.Injective (fderiv ℝ (A.zao i e.symm F)
      (zas (i:M) e p)):=by
  let er:=zg7 e
  let x:=zas (i:M) e p
  have hx:x∈ er.target:=by
    change zac.symm (zac (e (chart (i:M) p)))∈ e.target
    rw [zac.symm_apply_apply]
    exact e.map_source hp.2
  have hback:er.symm x=ccV (i:M) p:=by
    change zac (e.symm (zac.symm (zac (e (chart (i:M) p)))))=_
    rw [zac.symm_apply_apply]
    have hps:chart (i:M) p∈ e.source:=hp.2
    exact (congrArg zac (e.left_inv hps)).trans rfl
  have hI:Function.Injective (fderiv ℝ (A.zja i F) (er.symm x)):=by
    rw [hback]
    exact A.ZdX i hF hp.1 ho
  rw [A.ZIM,fderiv_comp _
    ((A.zGc i hF.1).differentiable (by simp) _)
    ((zxw e hi).differentiable (by simp) _)]
  exact hI.comp (zsd er (zBj e he)
    (zxw e hi) hx)
omit [CompactSpace M] in
lemma ZJg (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    {T Ω:Set SM.Base} (hΩ:IsOpen Ω)
    (hTΩ:T ⊆ Ω) (hΩe:Ω ⊆ (zas (i:M) e).target)
    (hT: ∀ x∈ T,A.outer i=ᶠ[𝓝 ((zas (i:M) e).symm x)] (fun _=>1)):
    ∃ U:Set SM.Base,IsOpen U∧T ⊆ U∧U ⊆ Ω∧
      ∀ x∈ U,A.outer i=ᶠ[𝓝 ((zas (i:M) e).symm x)] (fun _=>1):=by
  let P:={p:M | A.outer i=ᶠ[𝓝 p] (fun _=>1)}
  have hP:IsOpen P:=isOpen_setOfPred_eventually_nhds
  let E:=zas (i:M) e
  let U:=Ω ∩ (E.target ∩ E.symm ⁻¹' P)
  have hU:IsOpen U:=hΩ.inter (E.symm.isOpen_inter_preimage hP)
  exact ⟨U,hU,fun x hx=>⟨hTΩ hx,hΩe (hTΩ hx),hT x hx⟩,
    inter_subset_left,fun _ hx=>hx.2.2⟩
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open zbh SM RM VF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
namespace SmoothingAtlas
variable (A B:SmoothingAtlas M)
lemma Zcv (i:A.centers) (j:B.centers)
    (hc:(i:M)=(j:M))
    (e:OpenPartialHomeomorph JP.Base JP.Base) (F:M→ Space)
    {x:Base} (hx:x∈ (zas (j:M) e).target)
    (ho:A.outer i=ᶠ[𝓝 ((zas (j:M) e).symm x)] (fun _=>1))
    (hw:B.weight j ((zas (j:M) e).symm x)≠ 0):
    A.zao i e.symm F=ᶠ[𝓝 x] B.zao j e.symm F:=by
  have hxA:x∈ (zas (i:M) e).target:=by rwa [hc]
  have hoA:A.outer i=ᶠ[𝓝 ((zas (i:M) e).symm x)] (fun _=>1):=by rwa [hc]
  have hA:=A.zNj i e F hxA hoA
  have hB:=B.zxh j e F hx hw
  rw [hc] at hA
  exact hA.trans hB.symm
lemma ZJm (i:A.centers) (j:B.centers)
    (hc:(i:M)=(j:M))
    (e:OpenPartialHomeomorph JP.Base JP.Base) (F:M→ Space)
    {x:Base} (hx:x∈ (zas (j:M) e).target)
    (ho:A.outer i=ᶠ[𝓝 ((zas (j:M) e).symm x)] (fun _=>1))
    (hw:B.weight j ((zas (j:M) e).symm x)≠ 0) (v w:Base):
    zaf (A.zao i e.symm F) v w x=
      zaf (B.zao j e.symm F) v w x:=
  (zjC (A.Zcv B i j hc e F hx ho hw) v w).eq_of_nhds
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
open Set Filter Function Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zu3 (i:A.centers) {K:Set M}
    (hK:IsCompact K) (hKs:K ⊆ (chart (i:M)).source)
    (houter: ∀ j p,p∈ tsupport (A.weight j)→ A.outer j=ᶠ[𝓝 p] (fun _=>1)):
    ∃ B:SmoothingAtlas M,∃ hcenters:B.centers=A.centers,
      (∀ j p,B.weight (hcenters.symm ▸ j) p=A.weight j p)∧
      (∀ j p,p∈ tsupport (B.weight j)→ B.outer j=ᶠ[𝓝 p] (fun _=>1))∧
      ∀ p∈ K,B.outer (hcenters.symm ▸ i)=ᶠ[𝓝 p] (fun _=>1):=by
  classical
  obtain ⟨W,hW,hKW,hWs⟩:=hK.exists_isOpen_closure_subset
    ((chart (i:M)).open_source.mem_nhdsSet.mpr hKs)
  obtain ⟨O,hO,hKO,hOW⟩:=hK.exists_isOpen_closure_subset (hW.mem_nhdsSet.mpr hKW)
  obtain ⟨β,hβ,_,hβs,hβone⟩:=exists_contMDiff_support_eq_eq_one_iff
    (I:=pM) (n:=(⊤ :ℕ∞)) hW isClosed_closure hOW
  have hβsupport:tsupport β ⊆ (chart (i:M)).source:=by
    change closure (support β) ⊆ _
    rw [hβs]
    exact hWs
  have hβgerm: ∀ p∈ K,β=ᶠ[𝓝 p] (fun _=>1):=by
    intro p hp
    filter_upwards [hO.mem_nhds (hKO hp)] with y hy
    exact (hβone y).mp (subset_closure hy)
  let outer:A.centers→ M→ ℝ:=fun j=>
    if j=i then fun p=>A.outer j p + β p - A.outer j p * β p else A.outer j
  have hsmooth (j:A.centers):ContMDiff pM 𝓘(ℝ) ∞ (outer j):=by
    by_cases hj:j=i
    · have he:outer j=(A.outer j + β) - A.outer j * β:=by funext p; simp [outer,hj]
      rw [he]
      exact ((A.outer_smooth j).add hβ).sub ((A.outer_smooth j).mul hβ)
    · simpa only [outer,if_neg hj] using A.outer_smooth j
  have hsupp (j:A.centers):tsupport (outer j) ⊆ (chart (j:M)).source:=by
    by_cases hj:j=i
    · subst j
      apply subset_trans (b:=tsupport (A.outer i) ∪ tsupport β) ?_
        (union_subset (A.outer_support i) hβsupport)
      apply closure_minimal _ ((isClosed_tsupport (A.outer i)).union (isClosed_tsupport β))
      · intro p hp
        by_contra hh
        have ho:A.outer i p=0:=image_eq_zero_of_notMem_tsupport (fun ho=>hh (Or.inl ho))
        have hb:β p=0:=image_eq_zero_of_notMem_tsupport (fun hb=>hh (Or.inr hb))
        apply hp
        simp [outer,ho,hb]
    · simpa only [outer,if_neg hj] using A.outer_support j
  have hgerm (j:A.centers) (p:M) (hp:p∈ tsupport (A.weight j)):
      outer j=ᶠ[𝓝 p] (fun _=>1):=by
    filter_upwards [houter j p hp] with x hx
    by_cases hj:j=i
    · subst j; simp [outer,hx]
    · simp [outer,hj,hx]
  let B:SmoothingAtlas M:=⟨A.centers,A.weight,outer,A.weight_smooth,A.weight_support,
    hsmooth,hsupp,fun j p hp=>(hgerm j p hp).eq_of_nhds,A.partition⟩
  refine ⟨B,rfl,fun _ _=>rfl,hgerm,?_⟩
  intro p hp
  filter_upwards [hβgerm p hp] with x hx
  change outer i x=1
  simp [outer,hx]
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
lemma Zw5 (q:M) {K U P:Set M}
    (hK:IsCompact K) (hqK:q∈ K) (hU:IsOpen U) (hKU:K ⊆ U)
    (hUs:U ⊆ (chart q).source) (hP:IsCompact P) (hPs:P ⊆ (chart q).source):
    ∃ (A:SmoothingAtlas M) (i:A.centers),(i:M)=q∧
      (∀ p∈ K,0 < A.weight i p)∧tsupport (A.weight i) ⊆ U∧
      (∀ j p,p∈ tsupport (A.weight j)→ A.outer j=ᶠ[𝓝 p] (fun _=>1))∧
      ∀ p∈ P,A.outer i=ᶠ[𝓝 p] (fun _=>1):=by
  obtain ⟨A,i,hiq,hpos,hsupp,_hnon,ho⟩:=zWA q hK hqK hU hKU hUs
  have hPs':P ⊆ (chart (i:M)).source:=by simpa only [hiq] using hPs
  obtain ⟨B,hcenters,hw,hout,hplateau⟩:=A.Zu3 i hP hPs' ho
  have hcast {s t:Finset M} (h:s=t) (j:s):
      ((h ▸ j:t):M)=(j:M):=by
    subst t
    rfl
  refine ⟨B,hcenters.symm ▸ i,(hcast hcenters.symm i).trans hiq,?_,?_,hout,hplateau⟩
  · intro p hp
    rw [hw]
    exact hpos p hp
  · have he:B.weight (hcenters.symm ▸ i)=A.weight i:=funext (hw i)
    rwa [he]
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open zbh SM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
lemma ZjX (q:M)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {K:Set M} (hK:IsCompact K) (hqK:q∈ K)
    (hKs:K ⊆ (zas q e).source)
    {V:Set Base} (hV:IsOpen V) (hVc:IsCompact (closure V))
    (hKV:(zas q e) '' K ⊆ V)
    (hVs:closure V ⊆ (zas q e).target):
    ∃ (A:SmoothingAtlas M) (i:A.centers)
      (f:OpenPartialHomeomorph JP.Base JP.Base),
      (i:M)=q∧(∀ x,f x=e x)∧(∀ x,f.symm x=e.symm x)∧
      ContDiff ℝ ∞ f∧ContDiff ℝ ∞ f.symm∧
      (∀ p∈ K,0 < A.weight i p)∧
      (∀ j p,p∈ tsupport (A.weight j)→ A.outer j=ᶠ[𝓝 p] (fun _=>1))∧
      (A.zan i:Set JP.Base) ⊆ f.source∧
      MapsTo f f.source (zac ⁻¹' V)∧
      K ⊆ (zas (i:M) f).source∧
      ∀ x∈ closure V,A.outer i=ᶠ[𝓝 ((zas q e).symm x)] (fun _=>1):=by
  let E:=zas q e
  let U:=E.source ∩ E ⁻¹' V
  have hU:IsOpen U:=E.isOpen_inter_preimage hV
  have hKU:K ⊆ U:=fun p hp=>⟨hKs hp,hKV (mem_image_of_mem E hp)⟩
  let P:=E.symm '' closure V
  have hP:IsCompact P:=hVc.image_of_continuousOn (E.symm.continuousOn.mono hVs)
  have hPs:P ⊆ (chart q).source:=by
    rintro _ ⟨x,hx,rfl⟩
    exact (E.map_target (hVs hx)).1
  obtain ⟨A,i,hiq,hpos,hweight,ho,hplateau⟩:=Zw5 q
    hK hqK hU hKU (fun _ hp=>hp.1.1) hP hPs
  let W:=(fun x:JP.Base=>zac (e x)) ⁻¹' V
  have hW:IsOpen W:=hV.preimage (zac.continuous.comp he.continuous)
  let f:=e.restrOpen W hW
  have hsource:(A.zan i:Set JP.Base) ⊆ f.source:=by
    rintro x ⟨p,hp,rfl⟩
    have hpU:=hweight hp
    change chart (i:M) p∈ e.source ∩ W
    rw [hiq]
    exact ⟨hpU.1.2,hpU.2⟩
  refine ⟨A,i,f,hiq,(fun _=>rfl),(fun _=>rfl),he,hi,hpos,ho,hsource,?_,?_,?_⟩
  · intro x hx
    exact hx.2
  · intro p hp
    have hu:=hKU hp
    change p∈ (chart (i:M)).source∧chart (i:M) p∈ f.source
    rw [hiq]
    exact ⟨hu.1.1,hu.1.2,hu.2⟩
  · intro x hx
    exact hplateau _ ⟨x,hx,rfl⟩
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open zbh JP SM RM zai
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZLP (i:A.centers)
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    (n:zct F)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {phi:SM.Base→ ℝ} (hphi:ContDiff ℝ ∞ phi)
    (hphase: ∀ x,(zg7 e x).1=phi x)
    {T Ω:Set SM.Base} (hΩ:IsOpen Ω) (hTΩ:T ⊆ Ω)
    (hΩe:Ω ⊆ (zas (i:M) e).target)
    (houter: ∀ x∈ T,A.outer i=ᶠ[𝓝 ((zas (i:M) e).symm x)] (fun _=>1))
    (hconvex: ∀ x∈ Ω,∀ v:SM.Base,v≠ 0→
      0 < zcp (zbP g (i:M)) phi
        (ccV (i:M) ((zas (i:M) e).symm x)) v v):
    ∃ U:Set SM.Base,IsOpen U∧T ⊆ U∧U ⊆ Ω∧
      ContDiffOn ℝ ∞ (n.inPhase (i:M) e) U∧
      (∀ x∈ U,Function.Injective (fderiv ℝ (A.zao i e.symm F) x))∧
      (∀ x∈ U,zaa dx (A.zao i e.symm F) x ⬝ᵥ n.inPhase (i:M) e x=0∧
        zaa dy (A.zao i e.symm F) x ⬝ᵥ n.inPhase (i:M) e x=0∧
        n.inPhase (i:M) e x ⬝ᵥ n.inPhase (i:M) e x=1)∧
      ∀ x∈ U,0 < zcp
        (zcB (A.zao i e.symm F)) Prod.fst x dy dy:=by
  obtain ⟨U,hU,hTU,hUΩ,ho⟩:=A.ZJg i e hΩ hTΩ hΩe houter
  let E:=zas (i:M) e
  have hUE:U ⊆ E.target:=hUΩ.trans hΩe
  refine ⟨U,hU,hTU,hUΩ,(n.zYu (i:M) e hi).mono hUE,?_,?_,?_⟩
  · intro x hx
    have hp:=E.map_target (hUE hx)
    have hh:=A.ZJa i hF e he hi hp (ho x hx)
    change Function.Injective (fderiv ℝ (A.zao i e.symm F) (E (E.symm x))) at hh
    rwa [E.right_inv (hUE hx)] at hh
  · intro x hx
    exact ⟨A.Zc9 i hF.1 n e hi (hUE hx) (ho x hx) dx,
      A.Zc9 i hF.1 n e hi (hUE hx) (ho x hx) dy,
      n.ZAU (i:M) e x⟩
  · intro x hx
    have hh:=A.ZI9 i hF e he hi hphi hphase
      (E.map_target (hUE hx)) (ho x hx) (hconvex x (hUΩ hx))
    change 0 < zcp _ Prod.fst (E (E.symm x)) dy dy at hh
    rwa [E.right_inv (hUE hx)] at hh
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace za2
open SM RM NF VF
lemma ZjK {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {U:Set Base} (hD: ∀ x∈ U,gramDet (zaa dx F x) (zaa dy F x)≠ 0)
    (hB: ∀ x∈ U,zaf F dy dy x≠ 0)
    {v:Base→ Base} (hv:ContinuousOn v U):
    ContinuousOn (fun x=>zbs F dy (v x) x
      (zcu (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) x)) U:=by
  let J:=zaO F 1
  have hJ:Continuous J:=(zpk hF 1).continuous
  have hκ:ContinuousOn (fun x=>zoz (J x)) U:=by
    intro x hx
    exact ((zT6 (hD x hx)).comp hJ.continuousAt).continuousWithinAt
  have hcross:ContinuousOn (fun x=>zvI (J x) dy (v x)
      (zoz (J x))) U:=by
    intro x hx
    have hb:zgk (J x) dy dy≠ 0:=by
      rw [zjJ hF]
      exact hB x hx
    exact (zJG (J:=J x) (v:=dy) (w:=v x)
      (κ:=zoz (J x)) (hD x hx) hb).comp_continuousWithinAt
      (f:=fun y=>(J y,dy,v y,zoz (J y)))
      (hJ.continuousAt.continuousWithinAt.prodMk
        (continuousWithinAt_const.prodMk ((hv x hx).prodMk (hκ x hx))))
  exact hcross.congr (fun x hx=>by
    dsimp only [J]
    rw [ztr hF,zIo hF x (hD x hx)])
lemma ZLK {F:RField 4} (hF:ContDiff ℝ ∞ F)
    {Ω D:Set Base} (hΩ:IsOpen Ω) (hD:IsOpen D)
    (hDc:IsCompact (closure D)) (hDΩ:closure D ⊆ Ω)
    (hI: ∀ x∈ Ω,gramDet (zaa dx F x) (zaa dy F x)≠ 0)
    {n:Base→ Vec} (hn:ContDiffOn ℝ ∞ n Ω)
    (hboundary: ∀ x∈ frontier D,zaf F dy dy x≠ 0∧
      normalize (zaf F dy dy x)≠ -n x)
    {ι:Type*} [Finite ι] (C:ι→ Set Base) (hC: ∀ i,IsClosed (C i))
    (v:ι→ Base→ Base) (hv: ∀ i,ContDiff ℝ ∞ (v i))
    (hold: ∀ i x,x∈ C i→ x∈ frontier D→
      0 < zbs F dy (v i x) x
        (zcu (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) x)):
    ∃ V:Set Base,IsOpen V∧IsCompact (closure V)∧closure D ⊆ V∧closure V ⊆ Ω∧
      (∀ x∈ closure V \ D,zaf F dy dy x≠ 0∧
        normalize (zaf F dy dy x)≠ -n x)∧
      ∀ i x,x∈ C i→ x∈ closure V \ D→
        0 < zbs F dy (v i x) x
          (zcu (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) x):=by
  classical
  have:Fintype ι:=Fintype.ofFinite ι
  let N:={x | x∈ Ω∧zaf F dy dy x≠ 0∧
    normalize (zaf F dy dy x)≠ -n x}
  have hN:IsOpen N:=ZaF hΩ (zGj hF hI dy dy) hn
  have hDN:frontier D ⊆ N:=fun x hx=>⟨hDΩ (frontier_subset_closure hx),hboundary x hx⟩
  let Q:=fun i x=>zbs F dy (v i x) x
    (zcu (zaq F dx dx) (zaq F dx dy) (zaq F dy dy) x)
  have hQ (i:ι):ContinuousOn (Q i) N:=
    ZjK hF (fun x hx=>hI x hx.1)
      (fun _ hx=>hx.2.1) ((hv i).continuous.continuousOn)
  let G:=N ∩ ⋂ i,(C i)ᶜ ∪ (N ∩ (Q i) ⁻¹' Ioi 0)
  have hG:IsOpen G:=hN.inter (isOpen_iInter_of_finite (fun i=>
    (hC i).isOpen_compl.union ((hQ i).isOpen_inter_preimage hN isOpen_Ioi)))
  have hDG:frontier D ⊆ G:=by
    intro x hx
    refine ⟨hDN hx,mem_iInter.mpr fun i=> ?_⟩
    by_cases hi:x∈ C i
    · exact Or.inr ⟨hDN hx,hold i x hi hx⟩
    · exact Or.inl hi
  obtain ⟨V,hV,hVc,hDV,hVΩ,hVG⟩:=Zpn hD hDc hΩ hDΩ hG hDG
  refine ⟨V,hV,hVc,hDV,hVΩ,fun x hx=>(hVG hx).1.2,?_⟩
  intro i x hi hx
  exact (Or.resolve_left (mem_iInter.mp (hVG hx).2 i) (not_not.mpr hi)).2
end za2
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open zbh SM RM zai VF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
namespace SmoothingAtlas
variable (B:SmoothingAtlas M)
lemma ZjY (j:B.centers)
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    (n:zct F)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {D:Set M} (hD:IsOpen D) (hqD:(j:M)∈ D)
    (hDs:closure D ⊆ (zas (j:M) e).source)
    {Ω:Set Base} (hΩ:IsOpen Ω)
    (hDΩ:(zas (j:M) e) '' closure D ⊆ Ω)
    (hΩe:Ω ⊆ (zas (j:M) e).target)
    (hactive: ∀ x∈ Ω,B.weight j ((zas (j:M) e).symm x)≠ 0)
    {phi:Base→ ℝ} (hphi:ContDiff ℝ ∞ phi)
    (hphase: ∀ x,(JP.zg7 e x).1=phi x)
    (hconvex: ∀ x∈ Ω,∀ v:Base,v≠ 0→
      0 < zcp (zbP g (j:M)) phi
        (ccV (j:M) ((zas (j:M) e).symm x)) v v)
    (hboundary: ∀ x∈ frontier ((zas (j:M) e) '' D),
      zaf (B.zao j e.symm F) dy dy x≠ 0∧
      normalize (zaf (B.zao j e.symm F) dy dy x)≠ -n.inPhase (j:M) e x):
    ∃ (V:Set Base) (A:SmoothingAtlas M) (i:A.centers)
      (f:OpenPartialHomeomorph JP.Base JP.Base) (U:Set Base),
      IsOpen V∧IsCompact (closure V)∧
      (zas (j:M) e) '' closure D ⊆ V∧closure V ⊆ Ω∧
      (i:M)=(j:M)∧(∀ x,f x=e x)∧(∀ x,f.symm x=e.symm x)∧
      ContDiff ℝ ∞ f∧ContDiff ℝ ∞ f.symm∧
      (∀ p∈ closure D,0 < A.weight i p)∧
      (∀ k p,p∈ tsupport (A.weight k)→ A.outer k=ᶠ[𝓝 p] (fun _=>1))∧
      (A.zan i:Set JP.Base) ⊆ f.source∧
      MapsTo f f.source (zac ⁻¹' V)∧
      closure D ⊆ (zas (i:M) f).source∧
      IsOpen U∧closure V ⊆ U∧U ⊆ Ω∧
      ContDiffOn ℝ ∞ (n.inPhase (j:M) e) U∧
      (∀ x∈ U,Function.Injective (fderiv ℝ (A.zao i f.symm F) x))∧
      (∀ x∈ U,zaa dx (A.zao i f.symm F) x ⬝ᵥ n.inPhase (j:M) e x=0∧
        zaa dy (A.zao i f.symm F) x ⬝ᵥ n.inPhase (j:M) e x=0∧
        n.inPhase (j:M) e x ⬝ᵥ n.inPhase (j:M) e x=1)∧
      (∀ x∈ U,0 < zcp
        (zcB (A.zao i f.symm F)) Prod.fst x dy dy)∧
      ∀ x∈ closure V \ ((zas (j:M) e) '' D),
        zaf (A.zao i f.symm F) dy dy x≠ 0∧
        normalize (zaf (A.zao i f.symm F) dy dy x)≠ -n.inPhase (j:M) e x:=by
  let E:=zas (j:M) e
  have hDc:IsCompact (closure D):=isClosed_closure.isCompact
  obtain ⟨hED,hEDcl,_hEDfront,hEDc⟩:=zS2 E hD hDc hDs
  have hEDΩ:closure (E '' D) ⊆ Ω:=by rwa [hEDcl]
  have hgram: ∀ x∈ Ω,NF.gramDet
      (zaa dx (B.zao j e.symm F) x)
      (zaa dy (B.zao j e.symm F) x)≠ 0:=by
    intro x hx
    have hh:=B.zAP j e he hi hF
      (E.map_target (hΩe hx)) (hactive x hx)
    change NF.gramDet _ _≠ 0 at hh
    have heq:=E.right_inv (hΩe hx)
    change zac (e (chart (j:M) (E.symm x)))=x at heq
    rwa [heq] at hh
  obtain ⟨V,hV,hVc,hDV,hVΩ,hzero,_hcross⟩:=za2.ZLK
    (B.zfM j hi hF.1) hΩ hED hEDc hEDΩ hgram
    ((n.zYu (j:M) e hi).mono hΩe) hboundary
    (fun _:Fin 0=>(∅ :Set Base)) (fun _=>isClosed_empty)
    (fun _:Fin 0=>(fun _:Base=>(0:Base))) (fun _=>contDiff_const)
    (fun i=>Fin.elim0 i)
  have hDV':E '' closure D ⊆ V:=by rwa [← hEDcl]
  obtain ⟨A,i,f,hij,hfe,hfi,hfs,hfis,hw,houter,hcover,hsource,hDf,hplateau⟩:=
    ZjX (j:M) e he hi hDc (subset_closure hqD) hDs hV hVc hDV'
      (hVΩ.trans hΩe)
  have hΩA:Ω ⊆ (zas (i:M) e).target:=by rwa [hij]
  have hpA: ∀ x∈ closure V,
      A.outer i=ᶠ[𝓝 ((zas (i:M) e).symm x)] (fun _=>1):=by
    simpa only [hij] using hplateau
  have hcvA: ∀ x∈ Ω,∀ v:Base,v≠ 0→
      0 < zcp (zbP g (i:M)) phi
        (ccV (i:M) ((zas (i:M) e).symm x)) v v:=by
    simpa only [hij] using hconvex
  obtain ⟨U,hU,hVU,hUΩ,hn,hI,hN,hH⟩:=A.ZLP i hF n e he hi
    hphi hphase hΩ hVΩ hΩA hpA hcvA
  have hm:A.zao i f.symm F=A.zao i e.symm F:=by
    rw [show (f.symm:JP.Base→ JP.Base)=e.symm from funext hfi]
  have hn':n.inPhase (i:M) e=n.inPhase (j:M) e:=by rw [hij]
  refine ⟨V,A,i,f,U,hV,hVc,hDV',hVΩ,hij,hfe,hfi,hfs,hfis,hw,houter,hcover,hsource,hDf,
    hU,hVU,hUΩ,?_,?_,?_,?_,?_⟩
  · rwa [hn'] at hn
  · rwa [hm]
  · rw [hm]
    simpa only [hn'] using hN
  · rwa [hm]
  · intro x hx
    rw [hm,A.ZJm B i j hij e F (hΩe (hVΩ hx.1))
      (hplateau x hx.1) (hactive x (hVΩ hx.1)) dy dy]
    exact hzero x hx
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
open zbh SM
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma ZTM (q:M)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (hi:ContDiff ℝ ∞ e.symm)
    {D:Set M} (hDc:IsCompact (closure D))
    (hDs:closure D ⊆ (zas q e).source)
    {f:M→ ℝ} (hf:ContMDiff pM 𝓘(ℝ) ∞ f)
    (hf0: ∀ p,0≤ f p) (hfpos: ∀ p,0 < f p↔p∈ D):
    ∃ a:SM.Base→ ℝ,ContDiff ℝ ∞ a∧(∀ x,0≤ a x)∧
      (∀ p∈ (zas q e).source,a (zas q e p)=f p)∧
      (∀ x,0 < a x↔x∈ (zas q e) '' D)∧
      ∀ x ∉ (zas q e) '' closure D,a x=0:=by
  let E:=zas q e
  let K:=E '' closure D
  have hK:IsCompact K:=hDc.image_of_continuousOn (E.continuousOn.mono hDs)
  have hKt:K ⊆ E.target:=by
    rintro _ ⟨p,hp,rfl⟩
    exact E.map_source (hDs hp)
  obtain ⟨β,hβ,hβc,hβrange,hβs,hβone⟩:=
    zax.zky hK E.open_target hKt
  have hraw:ContDiffOn ℝ ∞ (f ∘ E.symm) E.target:=by
    exact (hf.comp_contMDiffOn (zBJ q e hi)).contDiffOn
  let a:=fun x=>β x * f (E.symm x)
  have ha:ContDiff ℝ ∞ a:=
    zax.ZgQ E.open_target hβ hraw hβs
  have hzero {p:M} (hp:p ∉ D):f p=0:=
    le_antisymm (le_of_not_gt (fun hh=>hp ((hfpos p).mp hh))) (hf0 p)
  have heq (p:M) (hp:p∈ E.source):a (E p)=f p:=by
    change β (E p)*f (E.symm (E p))=f p
    rw [E.left_inv hp]
    by_cases hpD:p∈ closure D
    · rw [hβone _ (mem_image_of_mem E hpD),one_mul]
    · rw [hzero (fun hh=>hpD (subset_closure hh)),mul_zero]
  refine ⟨a,ha,fun x=>mul_nonneg (hβrange x).1 (hf0 _),heq,?_,?_⟩
  · intro x
    constructor
    · intro hx
      have hbx:β x≠ 0:=by intro hz; change 0 < β x*f (E.symm x) at hx; rw [hz,zero_mul] at hx; exact lt_irrefl _ hx
      have hxt:x∈ E.target:=hβs (subset_tsupport β hbx)
      have hfx:0 < f (E.symm x):=by
        rw [← E.right_inv hxt,heq _ (E.map_target hxt)] at hx
        exact hx
      exact ⟨E.symm x,(hfpos _).mp hfx,E.right_inv hxt⟩
    · rintro ⟨p,hp,rfl⟩
      rw [heq _ (hDs (subset_closure hp))]
      exact (hfpos p).mpr hp
  · intro x hx
    by_cases hb0:β x=0
    · exact by change β x*f (E.symm x)=0; rw [hb0,zero_mul]
    have hxt:x∈ E.target:=hβs (subset_tsupport β hb0)
    have hpD:E.symm x ∉ D:=by
      intro hp
      exact hx ⟨E.symm x,subset_closure hp,E.right_inv hxt⟩
    exact by change β x*f (E.symm x)=0; rw [hzero hpD,mul_zero]
end SR
end
section
open Set Manifold Filter
open scoped ContDiff Topology
namespace SR
namespace FS
open JP
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZIR (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    {C:Set M} (hC:IsClosed C) (hchart:C ⊆ (chart (i:M)).source)
    (hphase:(chart (i:M)) '' C ⊆ e.source):
    A.zev i e (e '' ((chart (i:M)) '' C))=C:=by
  have he:e.symm '' (e '' ((chart (i:M)) '' C))=(chart (i:M)) '' C:=by
    ext y
    constructor
    · rintro ⟨z,⟨q,hq,rfl⟩,rfl⟩
      simpa only [e.left_inv (hphase hq)] using hq
    · intro hy
      exact ⟨e y,⟨y,hy,rfl⟩,e.left_inv (hphase hy)⟩
  have hc:(chart (i:M)).symm '' ((chart (i:M)) '' C)=C:=by
    ext p
    constructor
    · rintro ⟨q,⟨x,hx,rfl⟩,rfl⟩
      simpa only [(chart (i:M)).left_inv (hchart hx)] using hx
    · intro hp
      exact ⟨chart (i:M) p,⟨p,hp,rfl⟩,(chart (i:M)).left_inv (hchart hp)⟩
  rw [zev,he,hc,hC.closure_eq]
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open zbh
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zpx (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) {D:Set M} (hD:IsCompact D)
    (hDs:D ⊆ (zas (i:M) e).source)
    (hactive: ∀ p∈ D,A.weight i p≠ 0):
    ∃ K:Set JP.Base,IsCompact K∧K ⊆ e.target∧
      A.zev i e K=D∧
      e.symm '' K ⊆ (A.zan i:Set JP.Base)∧
      (∀ p∈ D,e (chart (i:M) p)∈ K)∧
      (∀ y∈ K,A.zbk i (e.symm y)≠ 0)∧
      ∃ χ:JP.Base→ ℝ,ContDiff ℝ ∞ χ∧HasCompactSupport χ∧
        tsupport χ ⊆ e.source∧ ∀ x∈ e.symm '' K,χ x=1:=by
  let C:=(chart (i:M)) '' D
  have hC:IsCompact C:=hD.image_of_continuousOn
    ((chart (i:M)).continuousOn.mono (fun _ hp=>(hDs hp).1))
  have hCe:C ⊆ e.source:=by
    rintro _ ⟨p,hp,rfl⟩
    exact (hDs hp).2
  let K:=e '' C
  have hK:IsCompact K:=hC.image he.continuous
  have hinv:e.symm '' K=C:=by
    ext x
    constructor
    · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
      simpa only [e.left_inv (hCe hz)] using hz
    · exact fun hx=>⟨e x,⟨x,hx,rfl⟩,e.left_inv (hCe hx)⟩
  refine ⟨K,hK,?_,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact e.map_source (hCe hx)
  · exact A.ZIR i e hD.isClosed
      (fun _ hp=>(hDs hp).1) hCe
  · rw [hinv]
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨p,subset_tsupport _ (hactive p hp),rfl⟩
  · exact fun p hp=>⟨chart (i:M) p,⟨p,hp,rfl⟩,rfl⟩
  · rintro y ⟨x,⟨p,hp,rfl⟩,rfl⟩
    have hpe:chart (i:M) p∈ e.source:=(hDs hp).2
    rw [e.left_inv hpe,zbk,
      indicator_of_mem ((chart (i:M)).map_source (hDs hp).1),
      (chart (i:M)).left_inv (hDs hp).1]
    exact hactive p hp
  · obtain ⟨χ,hχ,hχc,_,hχs,hχone⟩:=zax.zky hC e.open_source hCe
    exact ⟨χ,hχ,hχc,hχs,fun x hx=>hχone x (hinv ▸ hx)⟩
end SmoothingAtlas
end FS
end SR
end
section
open scoped ContDiff Matrix
namespace SR
namespace JP
public def zzE (T:Base→ Base) (x:Base):SM.Base:=
  ((fderiv ℝ T x (cvV 0)) 0,(fderiv ℝ T x (cvV 1)) 0)
lemma ZT9 (T:Base→ Base) (x:Base) (a:ℝ):
    zhD T x ![a^2,0,0]=
      a^2 • zai.zdC (zzE T x):=by
  have hx:pI.symm SM.dx=cvV 0:=by
    ext i
    fin_cases i <;> rfl
  have hy:pI.symm SM.dy=cvV 1:=by
    ext i
    fin_cases i <;> rfl
  ext k
  rw [← zPF,Fin.sum_univ_three]
  fin_cases k <;> simp [zs3,zzE,
    zai.zdC,zae.zbV,zae.zbW,
    hx,hy] <;> ring
lemma zZU (T:Base→ Base) (χ a:Base→ ℝ) (x:Base):
    zcP T χ (fun y=> ![a y^2,0,0]) x=
      (χ x * (a (T x))^2) • zai.zdC (zzE T x):=by
  rw [zcP,ZT9,smul_smul]
end JP
end SR
end
section
open Set Filter Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
open zbh
namespace JP
lemma ZyR (T:Base→ Base) (x v:Base):
    za5 (zzE T x) (zac v)=(fderiv ℝ T x v) 0:=by
  have hv:v=v 0 • cvV 0 + v 1 • cvV 1:=by
    ext k
    fin_cases k <;> simp [cvV]
  conv_rhs=>rw [hv]
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  change (fderiv ℝ T x (cvV 0)) 0 * v 0 +
    (fderiv ℝ T x (cvV 1)) 0 * v 1=_
  ring
end JP
namespace FS
namespace SmoothingAtlas
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
variable (A:SmoothingAtlas M)
lemma zZd (i:A.centers) {p:M}
    (hp:p∈ (chart (i:M)).source):
    mfderiv pM 𝓘(ℝ,JP.Base) (chart (i:M)) p=
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap.comp
        ((trivializationAt Plane (TangentSpace pM) (i:M)).continuousLinearMapAt ℝ p):=by
  have hp':p∈ (chartAt Plane (i:M)).source:=by simpa only [chart_source] using hp
  have hc:=(contMDiffOn_chart (I:=pM) (n:= ∞) (x:=(i:M)) p hp').contMDiffAt
    ((chartAt Plane (i:M)).open_source.mem_nhds hp')
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hp']
  change mfderiv pM 𝓘(ℝ,JP.Base)
    ((EuclideanSpace.equiv (Fin 2) ℝ) ∘ chartAt Plane (i:M)) p=_
  rw [mfderiv_comp p
    (((EuclideanSpace.equiv (Fin 2) ℝ).contDiff (n:=(∞ :ℕ∞ω))).contMDiff.mdifferentiable (by simp)).mdifferentiableAt
    (hc.mdifferentiableAt (by simp)),mfderiv_eq_fderiv,
    (EuclideanSpace.equiv (Fin 2) ℝ).fderiv]
  rfl
lemma Zb7 (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) {phi:M→ ℝ} {p:M}
    (hp:p∈ (chart (i:M)).source)
    (hphi:phi=ᶠ[𝓝 p] (fun q=>(e (chart (i:M) q)) 0))
    (v:TangentSpace pM p):
    mfderiv pM 𝓘(ℝ) phi p v=
      za5 (JP.zzE e (chart (i:M) p))
        (za9
          ((trivializationAt Plane (TangentSpace pM) (i:M)).continuousLinearMapAt ℝ p v)):=by
  let f:JP.Base→ ℝ:=fun y=>e y 0
  have hf:ContDiff ℝ ∞ f:=(contDiff_pi.mp he 0)
  have hc:=(chart_smooth (i:M) p hp).contMDiffAt ((chart (i:M)).open_source.mem_nhds hp)
  rw [hphi.mfderiv_eq]
  change mfderiv pM 𝓘(ℝ) (f ∘ chart (i:M)) p v=_
  rw [mfderiv_comp p (hf.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
    (hc.mdifferentiableAt (by simp)),mfderiv_eq_fderiv,A.zZd i hp]
  change fderiv ℝ f (chart (i:M) p)
    ((EuclideanSpace.equiv (Fin 2) ℝ)
      ((trivializationAt Plane (TangentSpace pM) (i:M)).continuousLinearMapAt ℝ p v))=_
  rw [fderiv_apply (he.differentiable (by simp) _) 0]
  exact (JP.ZyR e _ _).symm
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP zbh zai
local instance Xlo:NormedAddCommGroup TF:=inferInstance
local instance Xlp:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance Xlm: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZDT (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (χ:JP.Base→ ℝ) (a:SM.Base→ ℝ)
    {phi:M→ ℝ} {p:M} (hp:p∈ (chart (i:M)).source)
    (hphi:phi=ᶠ[𝓝 p] (fun q=>(e (chart (i:M) q)) 0)):
    A.zaL A.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![(a (zac q))^2,0,0]) y)) p=
      (A.outer i p * χ (chart (i:M) p) * (a (zas (i:M) e p))^2) •
        zgt phi p:=by
  ext v w
  rw [A.zoq i _ hp,zZU,map_smul]
  simp only [smul_apply,smul_eq_mul,zlY,zzn]
  rw [← A.Zb7 i e he hp hphi v,← A.Zb7 i e he hp hphi w]
  let dv:ℝ:=mfderiv pM 𝓘(ℝ) phi p v
  let dw:ℝ:=mfderiv pM 𝓘(ℝ) phi p w
  change A.outer i p * (χ (chart (i:M) p) * (a (zac (e (chart (i:M) p))))^2 *
    (dv * dw))=
    (A.outer i p * χ (chart (i:M) p) * (a (zac (e (chart (i:M) p))))^2) *
      (dv * dw)
  ring
lemma ZJj (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) {χ:JP.Base→ ℝ}
    (hχs:tsupport χ ⊆ e.source) {a:SM.Base→ ℝ}
    (ha0: ∀ x,0≤ a x) {D:Set M}
    (hDs:D ⊆ (zas (i:M) e).source)
    (hapos: ∀ x,0 < a x↔x∈ (zas (i:M) e) '' D)
    {f phi:M→ ℝ}
    (haf: ∀ p∈ D,a (zas (i:M) e p)=f p)
    (hfzero: ∀ p ∉ D,f p=0)
    (houter: ∀ p∈ D,A.outer i p=1)
    (hone: ∀ p∈ D,χ (chart (i:M) p)=1)
    (hphi: ∀ p∈ D,phi=ᶠ[𝓝 p] (fun q=>(e (chart (i:M) q)) 0)):
    A.zaL A.zap i
      (fun y=>zaU (zcP e χ (fun q=> ![(a (zac q))^2,0,0]) y))=
      fun p=>(f p)^2 • zgt phi p:=by
  funext p
  by_cases hpD:p∈ D
  · rw [A.ZDT i e he χ a (hDs hpD).1 (hphi p hpD),
      houter p hpD,hone p hpD,haf p hpD,one_mul,one_mul]
  rw [hfzero p hpD,zero_pow (by decide:2≠ 0),zero_smul]
  by_cases hp:p∈ (chart (i:M)).source
  · have hzero:zcP e χ (fun q=> ![(a (zac q))^2,0,0])
        (chart (i:M) p)=0:=by
      by_cases hχ:χ (chart (i:M) p)=0
      · simp only [zcP,hχ,zero_smul]
      have hep:p∈ (zas (i:M) e).source:=
        ⟨hp,hχs (subset_tsupport χ hχ)⟩
      have ha:a (zas (i:M) e p)=0:=by
        apply le_antisymm _ (ha0 _)
        apply le_of_not_gt
        intro hpos
        obtain ⟨q,hq,heq⟩:=(hapos _).mp hpos
        have hqp:q=p:=(zas (i:M) e).injOn (hDs hq) hep heq
        exact hpD (hqp ▸ hq)
      rw [zZU]
      change (χ (chart (i:M) p) * (a (zas (i:M) e p))^2) • _=0
      rw [ha,zero_pow (by decide:2≠ 0),mul_zero,zero_smul]
    ext v w
    rw [A.zoq i _ hp,hzero,map_zero]
    simp
  · have ho:A.outer i p=0:=image_eq_zero_of_notMem_tsupport
      (fun h=>hp (A.outer_support i h))
    simp only [zaL,ho,zero_smul]
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP zbh zai
local instance XeC:NormedAddCommGroup TF:=inferInstance
local instance XeD:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
local instance XeA: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZqG (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {D:Set M} (hDs:closure D ⊆ (zas (i:M) e).source)
    (hactive: ∀ p∈ closure D,A.weight i p≠ 0)
    {f phi:M→ ℝ} (hf:ContMDiff pM 𝓘(ℝ) ∞ f)
    (hf0: ∀ p,0≤ f p) (hfpos: ∀ p,0 < f p↔p∈ D)
    (hphi: ∀ p∈ D,phi=ᶠ[𝓝 p] (fun q=>(e (chart (i:M) q)) 0)):
    ∃ K:Set JP.Base,IsCompact K∧K ⊆ e.target∧
      A.zev i e K=closure D∧
      e.symm '' K ⊆ (A.zan i:Set JP.Base)∧
      (∀ p∈ closure D,e (chart (i:M) p)∈ K)∧
      (∀ y∈ K,A.zbk i (e.symm y)≠ 0)∧
      ∃ χ:JP.Base→ ℝ,ContDiff ℝ ∞ χ∧HasCompactSupport χ∧
        tsupport χ ⊆ e.source∧(∀ x∈ e.symm '' K,χ x=1)∧
      ∃ a:SM.Base→ ℝ,ContDiff ℝ ∞ a∧(∀ x,0≤ a x)∧
        (∀ p∈ (zas (i:M) e).source,a (zas (i:M) e p)=f p)∧
        (∀ x,0 < a x↔x∈ (zas (i:M) e) '' D)∧
        (∀ x ∉ K,a (zac x)=0)∧
        A.zaL A.zap i
          (fun y=>zaU (zcP e χ (fun q=> ![(a (zac q))^2,0,0]) y))=
          fun p=>(f p)^2 • zgt phi p:=by
  have hDc:IsCompact (closure D):=isClosed_closure.isCompact
  obtain ⟨K,hK,hKt,hSupport,hKA,hDK,hactiveK,χ,hχ,hχc,hχs,hχone⟩:=
    A.Zpx i e he hDc hDs hactive
  obtain ⟨a,ha,ha0,haf,hapos,_haoff⟩:=ZTM (i:M) e hi hDc hDs hf hf0 hfpos
  have hfzero (p:M) (hp:p ∉ D):f p=0:=
    le_antisymm (le_of_not_gt (fun hh=>hp ((hfpos p).mp hh))) (hf0 p)
  have hχD (p:M) (hp:p∈ D):χ (chart (i:M) p)=1:=by
    have hpe:chart (i:M) p∈ e.source:=(hDs (subset_closure hp)).2
    apply hχone
    exact ⟨e (chart (i:M) p),hDK p (subset_closure hp),e.left_inv hpe⟩
  have hzero (x:JP.Base) (hx:x ∉ K):a (zac x)=0:=by
    apply le_antisymm _ (ha0 _)
    apply le_of_not_gt
    intro hpos
    obtain ⟨p,hp,heq⟩:=(hapos _).mp hpos
    apply hx
    have heqx:=congrArg zac.symm heq
    change zac.symm (zac (e (chart (i:M) p)))=zac.symm (zac x) at heqx
    have hh:e (chart (i:M) p)=x:=by
      simpa only [zac.symm_apply_apply] using heqx
    exact hh ▸ hDK p (subset_closure hp)
  refine ⟨K,hK,hKt,hSupport,hKA,hDK,hactiveK,χ,hχ,hχc,hχs,hχone,a,ha,ha0,haf,hapos,hzero,?_⟩
  exact A.ZJj i e he hχs ha0
    (fun _ hp=>hDs (subset_closure hp)) hapos (fun p hp=>haf p (hDs (subset_closure hp)))
    hfzero (fun p hp=>A.outer_one i p (subset_tsupport _ (hactive p (subset_closure hp)))) hχD hphi
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open zbh
 public def phaseWindow {V:Set SM.Base} (hV:IsOpen V):TopologicalSpace.Opens JP.Base:=
  ⟨zac ⁻¹' V,hV.preimage zac.continuous⟩
lemma Zci {V:Set SM.Base} (hV:IsOpen V):
    closure (phaseWindow hV:Set JP.Base)=zac ⁻¹' closure V:=
  (zac.toHomeomorph.preimage_closure V).symm
lemma ZIT {V:Set SM.Base} (hV:IsOpen V)
    (hVc:IsCompact (closure V)):IsCompact (closure (phaseWindow hV:Set JP.Base)):=by
  rw [Zci]
  exact zac.toHomeomorph.isCompact_preimage.mpr hVc
lemma ZIU {V:Set SM.Base} (hV:IsOpen V):
    zac '' closure (phaseWindow hV:Set JP.Base)=closure V:=by
  rw [Zci]
  exact Set.image_preimage_eq _ zac.surjective
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZIP (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    {K:Set JP.Base} (hKt:K ⊆ e.target)
    (hKA:e.symm '' K ⊆ (A.zan i:Set JP.Base))
    {y:JP.Base} (hy:y∈ K):
    ∃ p∈ A.zev i e K,zas (i:M) e p=zac y:=by
  obtain ⟨p,hp,hpy⟩:=hKA (mem_image_of_mem e.symm hy)
  have hps:=A.weight_support i hp
  refine ⟨p,?_,?_⟩
  · apply subset_closure
    exact ⟨e.symm y,mem_image_of_mem e.symm hy,by rw [← hpy,(chart (i:M)).left_inv hps]⟩
  · change zac (e (chart (i:M) p))=zac y
    rw [hpy,e.right_inv (hKt hy)]
lemma ZIQ (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    {K:Set JP.Base} (hKt:K ⊆ e.target)
    (hKA:e.symm '' K ⊆ (A.zan i:Set JP.Base))
    {V:Set SM.Base} (hV:IsOpen V)
    (hCV:(zas (i:M) e) '' A.zev i e K ⊆ V):
    K ⊆ (phaseWindow hV:Set JP.Base):=by
  intro y hy
  obtain ⟨p,hp,heq⟩:=A.ZIP i e hKt hKA hy
  change zac y∈ V
  rw [← heq]
  exact hCV (mem_image_of_mem _ hp)
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP zbh SM RM zai VF
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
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
lemma ZS9 (i:A.centers) {F:M→ Space}
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    (houter: ∀ j p,p∈ tsupport (A.weight j)→ A.outer j=ᶠ[𝓝 p] (fun _=>1))
    (hcover:(A.zan i:Set JP.Base) ⊆ e.source)
    {D:Set M} (hDs:closure D ⊆ (zas (i:M) e).source)
    (hactive: ∀ p∈ closure D,A.weight i p≠ 0)
    {amp phi:M→ ℝ} (hamp:ContMDiff pM 𝓘(ℝ) ∞ amp)
    (hamp0: ∀ p,0≤ amp p) (hamppos: ∀ p,0 < amp p↔p∈ D)
    (hphi: ∀ p∈ D,phi=ᶠ[𝓝 p] (fun q=>(e (chart (i:M) q)) 0))
    {V U:Set SM.Base} (hV:IsOpen V) (hVc:IsCompact (closure V))
    (hDV:(zas (i:M) e) '' closure D ⊆ V)
    (heV:MapsTo e e.source (zac ⁻¹' V))
    (hU:IsOpen U) (hVU:closure V ⊆ U)
    {n:SM.Base→ NF.Vec} (hn:ContDiffOn ℝ ∞ n U)
    (hI: ∀ x∈ U,Function.Injective (fderiv ℝ (A.zao i e.symm F) x))
    (hN: ∀ x∈ U,zaa dx (A.zao i e.symm F) x ⬝ᵥ n x=0∧
      zaa dy (A.zao i e.symm F) x ⬝ᵥ n x=0∧n x ⬝ᵥ n x=1)
    (hH: ∀ x∈ U,0 < zcp
      (zcB (A.zao i e.symm F)) Prod.fst x dy dy)
    (hb: ∀ x∈ closure V \ (zas (i:M) e) '' D,
      zaf (A.zao i e.symm F) dy dy x≠ 0∧
      normalize (zaf (A.zao i e.symm F) dy dy x)≠ -n x):
    Nonempty (zjg A i e F amp phi D):=by
  obtain ⟨K,hK,hKt,hs,hKA,hDK,hKa,χ,hχ,hχc,hχs,hχone,a,ha,ha0,haf,hapos,haoff,htensor⟩:=
    A.ZqG i e he hi hDs hactive hamp hamp0 hamppos hphi
  have hKS:K ⊆ (phaseWindow hV:Set JP.Base):=by
    apply A.ZIQ i e hKt hKA hV
    rwa [hs]
  refine ⟨{
    zgP:=he,inverse_smooth:=hi,
    outer:=houter,cover:=hcover,cutoff:=χ,zoR:=hχ,
    cutoff_compact:=hχc,cutoff_source:=hχs,amplitude:=a,zgh:=ha,
    amplitude_nonneg:=ha0,amplitude_surface:=haf,amplitude_positive:=hapos,
    compactSet:=K,compact:=hK,target:=hKt,support:=hs,inverse_support:=hKA,
    cutoff_one:=hχone,amplitude_off:=haoff,compact_active:=hKa,
    closed_coordinates:=hDK,source_closed:=hDs,active_closed:=hactive,
    window:=phaseWindow hV,window_compact:=ZIT hV hVc,
    phase_window:=heV,support_window:=hKS,region:=closure V,region_compact:=hVc,
    window_region:= ?_,openRegion:=U,open_region:=hU,zsQ:=hVU,
    normal:=n,normal_smooth:=hn,immersion:=hI,normal_properties:=hN,
    convexity:=hH,boundary:= ?_,tensor:=htensor }⟩
  · rw [ZIU]
  · intro x hx ha0x
    apply hb x ⟨hx,?_⟩
    intro hin
    have hp:=(hapos x).mpr hin
    rw [ha0x] at hp
    exact lt_irrefl _ hp
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open zbh SM RM zai VF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
namespace SmoothingAtlas
variable (B:SmoothingAtlas M)
lemma ZqD (j:B.centers)
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    (n:zct F)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {D:Set M} (hD:IsOpen D) (hqD:(j:M)∈ D)
    (hDs:closure D ⊆ (zas (j:M) e).source)
    {Ω:Set Base} (hΩ:IsOpen Ω)
    (hDΩ:(zas (j:M) e) '' closure D ⊆ Ω)
    (hΩe:Ω ⊆ (zas (j:M) e).target)
    (hactive: ∀ x∈ Ω,B.weight j ((zas (j:M) e).symm x)≠ 0)
    {localPhase:Base→ ℝ} (hlocalPhase:ContDiff ℝ ∞ localPhase)
    (hphase: ∀ x,(JP.zg7 e x).1=localPhase x)
    (hconvex: ∀ x∈ Ω,∀ v:Base,v≠ 0→
      0 < zcp (zbP g (j:M)) localPhase
        (ccV (j:M) ((zas (j:M) e).symm x)) v v)
    (hboundary: ∀ x∈ frontier ((zas (j:M) e) '' D),
      zaf (B.zao j e.symm F) dy dy x≠ 0∧
      normalize (zaf (B.zao j e.symm F) dy dy x)≠ -n.inPhase (j:M) e x)
    {amp phi:M→ ℝ} (hamp:ContMDiff pM 𝓘(ℝ) ∞ amp)
    (hamp0: ∀ p,0≤ amp p) (hamppos: ∀ p,0 < amp p↔p∈ D)
    (hphi: ∀ p∈ D,phi=ᶠ[𝓝 p] (fun q=>(e (chart (j:M) q)) 0)):
    ∃ (A:SmoothingAtlas M) (i:A.centers)
      (f:OpenPartialHomeomorph JP.Base JP.Base),
      (i:M)=(j:M)∧(∀ x,f x=e x)∧(∀ x,f.symm x=e.symm x)∧
      Nonempty (zjg A i f F amp phi D):=by
  obtain ⟨V,A,i,f,U,hV,hVc,hDV,hVΩ,hij,hfe,hfi,hfs,hfis,hw,houter,hcover,hsource,hDf,
      hU,hVU,_hUΩ,hn,hI,hN,hH,hb⟩:=B.ZjY j hF n e he hi
    hD hqD hDs hΩ hDΩ hΩe hactive hlocalPhase hphase hconvex hboundary
  have hE:(zas (i:M) f:M→ Base)=zas (j:M) e:=by
    funext p
    simp only [zG0,hij,hfe]
  have hph:(fun q=>(f (chart (i:M) q)) 0)=(fun q=>(e (chart (j:M) q)) 0):=by
    funext p
    rw [hij,hfe]
  refine ⟨A,i,f,hij,hfe,hfi,?_⟩
  apply A.ZS9 i f hfs hfis houter hcover hDf
    (fun p hp=>(hw p hp).ne') hamp hamp0 hamppos
    (by simpa only [hph] using hphi) hV hVc
    (by simpa only [hE] using hDV) hsource hU hVU hn hI hN hH
  simpa only [hE] using hb
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open zbh SM RM zai VF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
namespace zcb
variable {B:SmoothingAtlas M} (c:zcb B)
lemma ZS2
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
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
      phi=ᶠ[𝓝 p] (fun q=>(c.phase (chart (c.index:M) q)) 0)):
    ∃ (A:SmoothingAtlas M) (i:A.centers)
      (e:OpenPartialHomeomorph JP.Base JP.Base),
      (i:M)=(c.index:M)∧(∀ x,e x=c.phase x)∧(∀ x,e.symm x=c.phase.symm x)∧
      Nonempty (zjg A i e F amp phi (zcf (c.index:M) r)):=by
  let D:=zcf (c.index:M) r
  have hD:IsOpen D:=zvU (c.index:M) r
  have hDs:closure D ⊆ (zas (c.index:M) c.phase).source:=
    B.zSu c.index hr hreg c.phase hcover
  have hDj:(c.index:M)∈ D:=by
    refine ⟨?_,?_⟩
    · rw [zcD]
      exact mem_chart_source Plane (c.index:M)
    · change zcn (ccV (c.index:M) (c.index:M))
        (ccV (c.index:M) (c.index:M)) < r^2
      simp only [zcn,sub_self,zero_pow (by decide:2≠ 0),add_zero]
      exact sq_pos_of_pos hr
  have hclosed (p:M) (hp:p∈ closure D):
      p∈ (ccV (c.index:M)).source∧
        zcn (ccV (c.index:M) (c.index:M))
          (ccV (c.index:M) p)≤ r^2:=by
    have hc:closure D=zdW (c.index:M) r:=
      zyN (c.index:M) hr hreg
    exact (zpP (c.index:M) hreg p).mp (hc ▸ hp)
  have hw (p:M) (hp:p∈ closure D):B.weight c.index p≠ 0:=by
    apply ne_of_gt ((hpos p).mpr ?_)
    exact ⟨(hclosed p hp).1,((hclosed p hp).2).trans_lt hrr₀⟩
  have hsmall (p:M) (hp:p∈ closure D):
      ‖ccV (c.index:M) p-ccV (c.index:M) (c.index:M)‖ < R:=by
    have hh:=zyP (hclosed p hp).2
    rw [abs_of_pos hr] at hh
    exact hh.trans_lt hrR
  obtain ⟨Ω,hΩ,hDΩ,hΩe,hΩprop⟩:=B.ZJc c.index c.phase hDs hw hsmall
  have hcv: ∀ x∈ Ω,∀ v:Base,v≠ 0→
      0 < zcp (zbP g (c.index:M)) localPhase
        (ccV (c.index:M) ((zas (c.index:M) c.phase).symm x)) v v:=by
    intro x hx v hv
    exact hconvex _ (subset_tsupport _ (hΩprop x hx).1) (hΩprop x hx).2.le v hv
  have hb:=c.ZzA hD hDs
    (hfront.trans (zSg (c.index:M) hr hreg).symm) n hboundary
  exact B.ZqD c.index hF n c.phase c.smooth c.inverse_smooth
    hD hDj hDs hΩ hDΩ hΩe (fun x hx=>(hΩprop x hx).1)
    hlocalPhase hphase hcv hb hamp hamp0 hamppos hphi
end zcb
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Matrix Topology
namespace SR
namespace za2
open SM RM NF VF
public def zIq:Set (zbI × Base):=
  {a | a.1∈ zcG∧0 < zgk a.1 a.2 a.2 ⬝ᵥ zbt a.1}
lemma ZB8:IsOpen zIq:=by
  apply isOpen_iff_mem_nhds.mpr
  intro a ha
  have hr:ContinuousAt (fun b:zbI × Base=>b.1) a:=continuous_fst.continuousAt
  have hp:=(zrH a.2 a.2 ha.1.1).comp
    (f:=fun b:zbI × Base=>(b.1,b.2,b.2)) (x:=a)
    (by fun_prop:ContinuousAt (fun b:zbI × Base=>(b.1,b.2,b.2)) a)
  have hn:=(zyX ha.1).continuousAt.comp hr
  have hdot:Continuous (fun p:Vec × Vec=>p.1 ⬝ᵥ p.2):=by
    unfold dotProduct
    fun_prop
  have hh:=hdot.continuousAt.comp (f:=fun b:zbI × Base=>
    (zgk b.1 b.2 b.2,zbt b.1)) (x:=a) (hp.prodMk hn)
  exact (hr.eventually (zz1.mem_nhds ha.1)).and
    (hh.eventually (isOpen_Ioi.mem_nhds ha.2))
lemma zF2 (F:RField 4) (z:ℝ) (p:Base):
    zbt (zaO F z p)=normalize (zaf F dy dy p):=rfl
lemma Zof {X:Type*} [TopologicalSpace X] [CompactSpace X]
    {F:RField 4} (hF:ContDiff ℝ ∞ F) {p:X→ Base} {v:X→ Base}
    (hp:Continuous p) (hv:Continuous v)
    (hD: ∀ x,NF.gramDet (zaa dx F (p x)) (zaa dy F (p x))≠ 0)
    (hB: ∀ x,zaf F dy dy (p x)≠ 0)
    (hpos: ∀ x,0 < zaf F (v x) (v x) (p x) ⬝ᵥ normalize (zaf F dy dy (p x))):
    ∃ δ:ℝ,0 < δ∧ ∀ x:X,∀ G:RField 4,ContDiff ℝ ∞ G→
      ‖zaO G 1 (p x)-zaO F 1 (p x)‖ < δ→
      ∀ z:ℝ,0 < zaf G (v x) (v x) (p x) ⬝ᵥ zbt (zaO G z (p x)):=by
  let f:=fun x=>(zaO F 1 (p x),v x)
  have hf:Continuous f:=((zpk hF 1).continuous.comp hp).prodMk hv
  have hmem (x:X):f x∈ zIq:=by
    refine ⟨ZNi 1 (hD x) (hB x),?_⟩
    simpa only [f,zjJ hF,zF2] using hpos x
  obtain ⟨δ,hδ,hsub⟩:=(isCompact_range hf).exists_cthickening_subset_open
    ZB8 (by rintro _ ⟨x,rfl⟩; exact hmem x)
  refine ⟨δ,hδ,?_⟩
  intro x G hG hclose z
  have hm:(zaO G 1 (p x),v x)∈ zIq:=by
    apply hsub
    apply Metric.thickening_subset_cthickening
    apply Metric.mem_thickening_iff.mpr
    refine ⟨f x,mem_range_self x,?_⟩
    change dist (zaO G 1 (p x),v x) (zaO F 1 (p x),v x) < δ
    rwa [dist_prod_same_right,dist_eq_norm]
  simpa only [zjJ hG,zF2] using hm.2
lemma Zoc {X:Type*} [TopologicalSpace X] [CompactSpace X]
    {F:RField 4} (hF:ContDiff ℝ ∞ F) {p:X→ Base} {v:X→ Base} {n:X→ Vec}
    (hp:Continuous p) (hv:Continuous v) (hn:Continuous n)
    (hD: ∀ x,NF.gramDet (zaa dx F (p x)) (zaa dy F (p x))≠ 0)
    (hB: ∀ x,zaf F dy dy (p x)≠ 0)
    (havoid: ∀ x,n x≠ -normalize (zaf F dy dy (p x)))
    (hpos: ∀ x,0 < zaf F (v x) (v x) (p x) ⬝ᵥ n x)
    (κ:X→ ℝ)
    (hGauss: ∀ x,zco (zaq F dx dx) (zaq F dx dy)
      (zaq F dy dy) (p x)=κ x * NF.gramDet (zaa dx F (p x)) (zaa dy F (p x)))
    (hQ: ∀ x,0 < zbs F dy (v x) (p x) (κ x)):
    ∃ δ:ℝ,0 < δ∧ ∀ x:X,∀ G:RField 4,ContDiff ℝ ∞ G→ ∀ m:Vec,
      ‖zaO G 1 (p x)-zaO F 1 (p x)‖ < δ→
      ‖m-n x‖ < δ→ ∀ z:ℝ,
      zaf G dy dy (p x)≠ 0∧
      m≠ -zbt (zaO G z (p x))∧
      0 < zaf G (v x) (v x) (p x) ⬝ᵥ m∧
      0 < zaf G (v x) (v x) (p x) ⬝ᵥ zbt (zaO G z (p x)):=by
  obtain ⟨δa,hδa,ha⟩:=zI6 hF hp hn continuous_const hD hB havoid
  obtain ⟨δp,hδp,hpair⟩:=zI7 hF hp hn hv hD hpos
  obtain ⟨δn,hδn,hpref⟩:=Zof hF hp hv hD hB
    (fun x=>ZHp hF (p x) dy (v x) (κ x) (hD x) (hB x) (hGauss x) (hQ x))
  let δ:=min δa (min δp δn)
  have hδa':δ≤ δa:=min_le_left _ _
  have hδp':δ≤ δp:=(min_le_right _ _).trans (min_le_left _ _)
  have hδn':δ≤ δn:=(min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,lt_min hδa (lt_min hδp hδn),?_⟩
  intro x G hG m hGclose hm z
  obtain ⟨hB',hanti⟩:=ha x G hG m (hGclose.trans_le hδa') (hm.trans_le hδa')
  exact ⟨hB',by simpa only [zF2] using hanti,
    hpair x G hG m (hGclose.trans_le hδp') (hm.trans_le hδp'),
    hpref x G hG (hGclose.trans_le hδn') z⟩
end za2
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP zbh RM SM za2 VF
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZpR
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    (n:zct F)
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    (i:A.centers) (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {C:Set M} (hC:IsCompact C)
    (hCs:C ⊆ ((chart (i:M)).trans e).source)
    (hw: ∀ p∈ C,A.weight i p≠ 0)
    (v:SM.Base→ SM.Base) (hv:Continuous v)
    (hB: ∀ p∈ C,zaf (A.zao i e.symm F) dy dy
      (zac (e (chart (i:M) p)))≠ 0)
    (havoid: ∀ p∈ C,sC (n.vector p)≠
      -normalize (zaf (A.zao i e.symm F) dy dy
        (zac (e (chart (i:M) p)))))
    (hpositive: ∀ p∈ C,
      let q:=zac (e (chart (i:M) p))
      0 < zaf (A.zao i e.symm F) (v q) (v q) q ⬝ᵥ
        sC (n.vector p))
    (hcross: ∀ p∈ C,
      let q:=zac (e (chart (i:M) p))
      let H:=A.zao i e.symm F
      0 < zbs H dy (v q) q
        (zcu (zaq H dx dx) (zaq H dx dy) (zaq H dy dy) q)):
    ∃ ρ:ℝ,0 < ρ∧ ∀ G V W:M→ Space,
      ContMDiff pM sM ∞ G→ ContMDiff pM sM ∞ V→
      ContMDiff pM sM ∞ W→ ∀ b c:ℝ,0≤ b→ 0≤ c→ b+c < ρ→
      A.WB 1 2 b (G-F)→ A.WB 1 2 c (W-V)→
      ∀ O:Set M,(∀ y∈ O,V=ᶠ[𝓝 y] G)→ ∀ p∈ C ∩ closure O,∀ z:ℝ,
      let q:=zac (e (chart (i:M) p))
      let H:=A.zao i e.symm W
      0 < zaf H (v q) (v q) q ⬝ᵥ sC (A.zef W n.vector p)∧
      0 < zaf H (v q) (v q) q ⬝ᵥ zbt (zaO H z q):=by
  have:CompactSpace C:=isCompact_iff_compactSpace.mp hC
  let Q:C→ JP.Base:=fun p=>e (chart (i:M) p)
  have hQ:Continuous Q:=((chart (i:M)).trans e).continuousOn.comp_continuous
    continuous_subtype_val (fun p=>hCs p.property)
  have hK:IsCompact (Set.range Q):=isCompact_range hQ
  obtain ⟨S,hS,hKS,hSc,_⟩:=zax.zjM hK isOpen_univ (subset_univ _)
  have hD (p:C):=A.zAP i e he hi hF (hCs p.property) (hw p p.property)
  let H:=A.zao i e.symm F
  let κ:C→ ℝ:=fun p=>zcu (zaq H dx dx)
    (zaq H dx dy) (zaq H dy dy) (zac (Q p))
  obtain ⟨δ,hδ,hstab⟩:=Zoc (A.zfM i hi hF.1)
    (zac.continuous.comp hQ) (hv.comp (zac.continuous.comp hQ))
    (sC.continuous.comp (n.smooth.continuous.comp continuous_subtype_val))
    hD (fun p:C=>hB p p.property) (fun p:C=>havoid p p.property)
    (fun p:C=>hpositive p p.property) κ
    (fun p=>zzh H _ (hD p))
    (fun p:C=>hcross p p.property)
  obtain ⟨ρ,hρ,hcontrol⟩:=A.zDE A hF.1
    (IsSmoothIsometricImmersion.mfderiv_injective hF) n houter i hi hS hSc hδ
  refine ⟨ρ,hρ,?_⟩
  intro G V W hG hV hW b c hb hc hbc hGF hWV O hext p hp z
  let P:=zAK (i:M) e O
  have hP:=zNe (i:M) e O
  obtain ⟨_,hn,hj⟩:=hcontrol G V W hG hV hW b c hb hc hbc hGF hWV O P
    (fun y hy=>(hP y hy).1) (fun y hy=>(hP y hy).2) hext p hp.2
    (Q ⟨p,hp.1⟩) ⟨zNd (i:M) e O (hCs hp.1) hp.2,
      hKS (mem_range_self (⟨p,hp.1⟩:C))⟩
  have hh:=hstab (⟨p,hp.1⟩:C) _ (A.zfM i hi hW) _ hj hn z
  exact ⟨hh.2.2.1,hh.2.2.2⟩
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP zbh NF VF
variable {M κ:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M] [Fintype κ]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Ztr (i:A.centers) {F n:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (hI: ∀ p,Function.Injective (zbB F p))
    (hn:ContMDiff pM sM ∞ n)
    (houter: ∀ j p,p∈ tsupport (A.weight j)→ A.outer j=ᶠ[𝓝 p] (fun _=>1))
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {D:Set M} (hD:IsOpen D)
    (E:Set M) (hE:E.Finite) (hEf:Disjoint E (frontier D))
    {U₀:Set SM.Base} (hU₀:IsOpen U₀) {ν:SM.Base→ Vec}
    (hν:ContDiffOn ℝ ∞ ν U₀) (hunit: ∀ x∈ U₀,ν x ⬝ᵥ ν x=1)
    (hnormal: ∀ x∈ U₀,∀ v:SM.Base,
      SM.zaa v (A.zao i e.symm F) x ⬝ᵥ ν x=0)
    (hDs:closure D ⊆ (chart (i:M)).source)
    (hDe:MapsTo (chart (i:M)) (closure D) e.source)
    (hDU:MapsTo (fun p=>zac (e (chart (i:M) p))) (closure D) U₀)
    (hDw: ∀ p∈ closure D,A.weight i p≠ 0)
    (hproj: ∀ p ∉ D,A.ze7 F n p≠ 0)
    (hanti: ∀ p∈ frontier D,sC (A.zef F n p)≠
      -ν (zac (e (chart (i:M) p))))
    (C:κ→ Set M) (hC: ∀ k,IsClosed (C k)) (B:κ→ M→ Vec)
    (hB: ∀ k,Continuous (B k))
    (hin: ∀ k p,p∈ C k→ p∈ D→
      ν (zac (e (chart (i:M) p)))≠ -normalize (B k p))
    (hout: ∀ k p,p∈ C k→ p ∉ closure D→
      sC (A.zef F n p)≠ -normalize (B k p))
    (hpair: ∀ k p,p∈ C k→ p∈ frontier D→
      0 < B k p ⬝ᵥ ν (zac (e (chart (i:M) p)))∧
      0 < B k p ⬝ᵥ sC (A.zef F n p)):
    ∃ N:zct F,
      (∀ k p,p∈ C k→ sC (N.vector p)≠ -normalize (B k p))∧
      ∀ p∈ E,(p∈ D→ N.vector p=A.zm7 i e ν p)∧
        (p ∉ D→ N.vector p=A.zef F n p):=by
  have hf:frontier D ⊆ Eᶜ:=fun p hp he=>Set.disjoint_left.mp hEf he hp
  obtain ⟨W,hW,_,hWE,N,hNa,hNb,havoid⟩:=A.Zcs i hF hI
    hn houter e he hi Eᶜ hE.isClosed.isOpen_compl hD hf hU₀ hν hunit hnormal
    hDs hDe hDU hDw hproj hanti C hC B hB hin hout hpair
  refine ⟨N,havoid,?_⟩
  intro p hp
  have hpW:p ∉ W:=fun hw=>hWE hw hp
  refine ⟨fun hpD=>hNa p ⟨hpD,hpW⟩,?_⟩
  intro hpD
  have hpc:p ∉ closure D:=by
    intro hpc
    have hpf:p∈ frontier D:=by rw [hD.frontier_eq]; exact ⟨hpc,hpD⟩
    exact Set.disjoint_left.mp hEf hp hpf
  exact hNb p ⟨hpc,hpW⟩
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP zbh RM SM NF VF
variable {M κ:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M] [Fintype κ]
namespace SmoothingAtlas
variable (A B:SmoothingAtlas M)
lemma Zyd
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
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
    (E:Set M) (hE:E.Finite) (hEf:Disjoint E (frontier D)):
    ∃ ρ:ℝ,0 < ρ∧ ∀ G V W:M→ Space,
      ContMDiff pM sM ∞ G→ ContMDiff pM sM ∞ V→
      ∀ h:SmoothMetric M,IsSmoothIsometricImmersion M h W→
      ∀ b d:ℝ,0≤ b→ 0≤ d→ b+d < ρ→
      A.WB 1 2 b (G-F)→ A.WB 1 2 d (W-V)→
      (∀ p ∉ closure D,V=ᶠ[𝓝 p] G)→
      ∀ U₀:Set SM.Base,IsOpen U₀→ ∀ ν:SM.Base→ Vec,
      ContDiffOn ℝ ∞ ν U₀→
      (∀ x∈ U₀,ν x ⬝ᵥ ν x=1)→
      (∀ x∈ U₀,∀ v:SM.Base,
        SM.zaa v (A.zao i e.symm W) x ⬝ᵥ ν x=0)→
      MapsTo (fun p=>zac (e (chart (i:M) p))) (closure D) U₀→
      (∀ p∈ frontier D,sC (A.zef W n.vector p)≠
        -ν (zac (e (chart (i:M) p))))→
      (∀ k p,p∈ (curves k).carrier→ p∈ D→
        (curves k).second W p≠ 0∧
        ν (zac (e (chart (i:M) p)))≠ -normalize ((curves k).second W p))→
      (∀ k p,p∈ (curves k).carrier→ p∈ frontier D→
        0 < (curves k).second W p ⬝ᵥ ν (zac (e (chart (i:M) p)))∧
        0 < (curves k).second W p ⬝ᵥ sC (A.zef W n.vector p))→
      ∃ N:zct W,
        (∀ k p,p∈ (curves k).carrier→ (curves k).second W p≠ 0∧
          sC (N.vector p)≠ -normalize ((curves k).second W p))∧
        ∀ p∈ E,(p∈ D→ N.vector p=A.zm7 i e ν p)∧
          (p ∉ D→ N.vector p=A.zef W n.vector p):=by
  classical
  choose r hr hpres using fun k=>(curves k).Zxm A hF n houter
    (fun p hp=>(hold k p hp).1) (fun p hp=>(hold k p hp).2)
  obtain ⟨s,hs,_,hsr⟩:=zgo r hr
  obtain ⟨t,ht,hproj⟩:=A.zWD hF.1 n.smooth n.unit n.normal
    (fun j p hp=>A.zAS hF.1
      (IsSmoothIsometricImmersion.mfderiv_injective hF) houter j hp) zero_lt_one
  refine ⟨min s t,lt_min hs ht,?_⟩
  intro G V W hG hV h hW b d hb hd hbd hGF hWV hext U₀ hU₀ ν hν hunit hnormal hDU hanti hin hpair
  have hclosure (p:M) (hp:p ∉ D):p∈ closure (closure D)ᶜ:=by
    rwa [closure_compl,hDr]
  have hcurve (k:κ) (p:M) (hp:p∈ (curves k).carrier) (hpD:p ∉ D):=
    hpres k G V W hG hV hW.1 b d hb hd
      ((hbd.trans_le (min_le_left _ _)).trans_le (hsr k)) hGF hWV (closure D)ᶜ
      hext p ⟨hp,hclosure p hpD⟩
  have hpn (p:M) (hpD:p ∉ D):A.ze7 W n.vector p≠ 0:=
    (hproj G V W hG hV hW.1 b d hb hd (hbd.trans_le (min_le_right _ _)) hGF hWV
      (closure D)ᶜ hext p (hclosure p hpD)).1
  obtain ⟨N,havoid,hmatch⟩:=A.Ztr i hW.1
    (IsSmoothIsometricImmersion.mfderiv_injective hW) n.smooth houter e he hi hD E hE hEf
    hU₀ hν hunit hnormal hDs hDe hDU hDw hpn hanti
    (fun k=>(curves k).carrier) (fun k=>(curves k).compact.isClosed)
    (fun k=>(curves k).second W) (fun k=>((curves k).ZQA hW).continuous)
    (fun k p hp hpD=>(hin k p hp hpD).2)
    (fun k p hp hpD=>(hcurve k p hp (fun hpd=>hpD (subset_closure hpd))).2.2) hpair
  refine ⟨N,?_,hmatch⟩
  intro k p hp
  refine ⟨?_,havoid k p hp⟩
  by_cases hpD:p∈ D
  · exact (hin k p hp hpD).1
  · exact (hcurve k p hp hpD).2.1
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP zbh RM SM NF VF za2
variable {M κ:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M] [Fintype κ]
namespace SmoothingAtlas
variable (A B:SmoothingAtlas M)
lemma zXQ
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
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
        (zcu (zaq H dx dx) (zaq H dx dy) (zaq H dy dy) q)):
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
          (p ∉ D→ N.vector p=A.zef W n.vector p):=by
  classical
  have hsource:closure D ⊆ ((chart (i:M)).trans e).source:=
    fun p hp=>⟨hDs hp,hDe hp⟩
  have hread {h:SmoothMetric M} {W:M→ Space} (hW:IsSmoothIsometricImmersion M h W)
      (k:κ) (p:M) (hp:p∈ (curves k).carrier) (hpD:p∈ closure D):
      (curves k).second W p=
        zaf (A.zao i e.symm W)
          (v k (zac (e (chart (i:M) p))))
          (v k (zac (e (chart (i:M) p))))
          (zac (e (chart (i:M) p))):=by
    rw [(curves k).zGE A i e he hi hW hp (hsource hpD) (hDw p hpD),
      hvector k p hp hpD]
  obtain ⟨r,hr,hglue⟩:=A.Zyd B hF n houter curves hold i e he hi
    hD hDr hDs hDe hDw E hE hEf
  obtain ⟨a,ha,hanti⟩:=A.zTj A hF n houter i e he hi
    (isClosed_frontier.isCompact) (fun p hp=>hsource (frontier_subset_closure hp))
    (fun p hp=>hDw p (frontier_subset_closure hp))
    (fun p hp=>(hboundary p hp).1) (fun p hp=>(hboundary p hp).2)
  have hpair (k:κ):=A.ZpR hF n houter i e he hi
    ((curves k).compact.inter_right isClosed_frontier)
    (fun p hp=>hsource (frontier_subset_closure hp.2))
    (fun p hp=>hDw p (frontier_subset_closure hp.2)) (v k) (hv k)
    (fun p hp=>(hboundary p hp.2).1) (fun p hp=>(hboundary p hp.2).2)
    (fun p hp=>by dsimp only; rw [← hread hF k p hp.1 (frontier_subset_closure hp.2)]; exact hpositive k p hp.1 hp.2)
    (fun p hp=>hcross k p hp.1 hp.2)
  choose t ht hpair' using hpair
  obtain ⟨s,hs,_,hst⟩:=zgo t ht
  refine ⟨min r (min a s),lt_min hr (lt_min ha hs),?_⟩
  intro G V W hG hV h hW b d hb hd hbd hGF hWV hext z U₀ hU₀ ν hν hunit hnormal hDU hcanonical hlocal
  have hbd_r:=hbd.trans_le (min_le_left r (min a s))
  have hbd_a:=hbd.trans_le ((min_le_right r (min a s)).trans (min_le_left a s))
  have hbd_s:=hbd.trans_le ((min_le_right r (min a s)).trans (min_le_right a s))
  have hclosure (p:M) (hp:p∈ frontier D):p∈ closure (closure D)ᶜ:=by
    rw [closure_compl,hDr]
    exact hD.frontier_eq ▸ hp |>.2
  apply hglue G V W hG hV h hW b d hb hd hbd_r hGF hWV hext U₀ hU₀ ν hν hunit hnormal hDU
  · intro p hp
    rw [hcanonical p hp,zF2]
    exact (hanti G V W hG hV hW.1 b d hb hd hbd_a hGF hWV (closure D)ᶜ hext p
      ⟨hp,hclosure p hp⟩).2.2
  · intro k p hp hpD
    rw [hread hW k p hp (subset_closure hpD)]
    exact hlocal k p hp hpD
  · intro k p hp hpD
    rw [hread hW k p hp (frontier_subset_closure hpD),hcanonical p hpD]
    have hh:=hpair' k G V W hG hV hW.1 b d hb hd (hbd_s.trans_le (hst k))
      hGF hWV (closure D)ᶜ hext p ⟨⟨hp,hpD⟩,hclosure p hpD⟩ z
    exact ⟨hh.2,hh.1⟩
end SmoothingAtlas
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
lemma Zxl (A:SmoothingAtlas M)
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    (n:zct F)
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    {K:Set M} (hK:IsCompact K) (hKc:K ⊆ c.carrier) (hKd:K ⊆ d.carrier)
    (O:Set M) (hKO:K ⊆ closure O)
    (hpositive: ∀ p∈ K,0 < c.second F p ⬝ᵥ sC (n.vector p)∧
      0 < d.second F p ⬝ᵥ sC (n.vector p))
    (hcross: ∀ p∈ K,0 < c.crossing d F p∧0 < d.crossing c F p):
    ∃ ρ:ℝ,0 < ρ∧ ∀ G V W:M→ Space,
      ContMDiff pM sM ∞ G→ ContMDiff pM sM ∞ V→
      ∀ h:SmoothMetric M,IsSmoothIsometricImmersion M h W→
      ∀ b a:ℝ,0≤ b→ 0≤ a→ b+a < ρ→
      A.WB 1 2 b (G-F)→ A.WB 1 2 a (W-V)→
      (∀ y∈ O,V=ᶠ[𝓝 y] G)→ ∀ p∈ K,
      (0 < c.second W p ⬝ᵥ sC (A.zef W n.vector p)∧
       0 < d.second W p ⬝ᵥ sC (A.zef W n.vector p))∧
      0 < c.crossing d W p∧0 < d.crossing c W p:=by
  have:CompactSpace K:=isCompact_iff_compactSpace.mp hK
  let Q:K→ JP.Base:=fun p=>c.phase (chart (c.index:M) p)
  have hQ:Continuous Q:=((chart (c.index:M)).trans c.phase).continuousOn.comp_continuous
    continuous_subtype_val (fun p=>c.source (hKc p.property))
  obtain ⟨S,hS,hQS,hSc,_⟩:=zax.zjM (isCompact_range hQ)
    isOpen_univ (subset_univ _)
  let P:=zAK (c.index:M) c.phase O
  have hP:=zNe (c.index:M) c.phase O
  have hu:Continuous (fun p:K=>d.zmH c p):=
    (d.Zuy c).comp_continuous continuous_subtype_val
      (fun p=>⟨hKd p.property,hKc p.property⟩)
  have hleft {h:SmoothMetric M} {W:M→ Space} (hW:IsSmoothIsometricImmersion M h W)
      (p:K):=c.zu5 W (hKc p.property)
  have hright {h:SmoothMetric M} {W:M→ Space} (hW:IsSmoothIsometricImmersion M h W)
      (p:K):=d.ZQx c hW (hKd p.property) (hKc p.property)
  have hrev {h:SmoothMetric M} {W:M→ Space} (hW:IsSmoothIsometricImmersion M h W)
      (p:K):=d.ZPz c hW (hKd p.property) (hKc p.property)
  obtain ⟨ρ,hρ,hpres⟩:=A.Zpp B hF.1
    (IsSmoothIsometricImmersion.mfderiv_injective hF) n houter c.index c.inverse_smooth hS hSc
    continuous_subtype_val hQ O P (fun y hy=>(hP y hy).1) (fun y hy=>(hP y hy).2)
    (fun p:K=>hKO p.property)
    (fun p:K=>⟨zNd (c.index:M) c.phase O
      (c.source (hKc p.property)) (hKO p.property),hQS (mem_range_self p)⟩)
    (fun p:K=>B.zAP c.index c.phase c.smooth c.inverse_smooth hF
      (c.source (hKc p.property)) (c.active p (hKc p.property)))
    (v:=fun _=>dy) (w:=fun p:K=>d.zmH c p) continuous_const hu
    (fun p:K=>by
      have hh:=hpositive p p.property
      rw [hleft hF p,hright hF p] at hh
      exact hh)
    (fun p:K=>by
      have hh:=hcross p p.property
      rw [hrev hF p] at hh
      exact hh)
  refine ⟨ρ,hρ,?_⟩
  intro G V W hG hV h hW b a hb ha hba hGF hWV hext p hp
  have hh:=hpres G V W hG hV hW.1 b a hb ha hba hGF hWV hext (⟨p,hp⟩:K)
  rw [hleft hW ⟨p,hp⟩,hright hW ⟨p,hp⟩,hrev hW ⟨p,hp⟩]
  exact hh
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
variable {M ι:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [Fintype ι]
namespace SmoothingAtlas
variable (A B:SmoothingAtlas M)
lemma Zyj
    {g:SmoothMetric M} {F:M→ Space} (hF:IsSmoothIsometricImmersion M g F)
    (n:zct F)
    (houter: ∀ i p,p∈ tsupport (A.weight i)→ A.outer i=ᶠ[𝓝 p] (fun _=>1))
    (curves:ι→ zcb B)
    {D:Set M} (hDr:interior (closure D)=D)
    {E:Set M} (hE:E.Finite)
    (hold: ∀ j k,j≠ k→ ∀ p∈ E,p∈ (curves j).carrier→ p∈ (curves k).carrier→
      (0 < (curves j).second F p ⬝ᵥ sC (n.vector p)∧
       0 < (curves k).second F p ⬝ᵥ sC (n.vector p))∧
      0 < (curves j).crossing (curves k) F p∧0 < (curves k).crossing (curves j) F p):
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
      0 < (curves j).crossing (curves k) W p∧0 < (curves k).crossing (curves j) W p:=by
  classical
  let P:={q:ι × ι // q.1≠ q.2}
  let K:P→ Set M:=fun q=>{p | p∈ E∧p ∉ D∧
    p∈ (curves q.val.1).carrier∧p∈ (curves q.val.2).carrier}
  have hp (q:P):=(curves q.val.1).Zxl (curves q.val.2) A
    hF n houter (hE.subset (fun _ h=>h.1)).isCompact
    (show K q ⊆ (curves q.val.1).carrier from fun _ h=>h.2.2.1)
    (show K q ⊆ (curves q.val.2).carrier from fun _ h=>h.2.2.2)
    (closure D)ᶜ (by
      intro p hp
      rw [closure_compl,hDr]
      exact hp.2.1)
    (fun p hp=>(hold q.val.1 q.val.2 q.property p hp.1 hp.2.2.1 hp.2.2.2).1)
    (fun p hp=>(hold q.val.1 q.val.2 q.property p hp.1 hp.2.2.1 hp.2.2.2).2)
  choose r hr hpres using hp
  obtain ⟨ρ,hρ,_,hle⟩:=zgo r hr
  refine ⟨ρ,hρ,?_⟩
  intro G V W hG hV h hW b a hb ha hba hGF hWV hext N hN j k hjk p hp hpD hpj hpk
  have hh:=hpres ⟨(j,k),hjk⟩ G V W hG hV h hW b a hb ha
    (hba.trans_le (hle ⟨(j,k),hjk⟩)) hGF hWV hext p ⟨hp,hpD,hpj,hpk⟩
  rw [hN p hp hpD]
  exact hh
end SmoothingAtlas
end FS
end SR
end
end OAI

section
namespace OAI.SR.FS.SmoothingAtlas
open Set Filter Manifold
open scoped ContDiff Topology
open JP zbh RM SM NF VF za2
lemma prove_R3Prop_GeomNorm : R3Prop_GeomNorm := by
  intro M κ _ _ _ _ _ _ A B g F hF n houter curves hold i e he hi D hD hDr hDs hDe hDw E hE hEf v hv hvector hboundary hpositive hcross
  exact zXQ A B hF n houter curves hold i e he hi hD hDr hDs hDe hDw E hE hEf v hv hvector hboundary hpositive hcross
end OAI.SR.FS.SmoothingAtlas
end

section
namespace OAI.SR.FS.zcb
open Set Filter Manifold
open scoped ContDiff Topology
open zbh SM RM zai VF
lemma prove_R3Prop_SuppPatch : R3Prop_SuppPatch := by
  intro M _ _ _ _ _ B c g F hF n r r₀ R hr hrr₀ hrR hpos hreg hfront hcover localPhase hlocalPhase hphase hconvex hboundary amp phi hamp hamp0 hamppos hphi
  exact ZS2 c hF n hr hrr₀ hrR hpos hreg hfront hcover hlocalPhase hphase hconvex hboundary hamp hamp0 hamppos hphi
end OAI.SR.FS.zcb
end

section
namespace OAI.SR.FS.SmoothingAtlas
open Set Filter Manifold
open scoped ContDiff Topology
open JP zbh RM SM VF
lemma prove_R3Prop_FinExtCross : R3Prop_FinExtCross := by
  intro M ι _ _ _ _ _ A B g F hF n houter curves D hDr E hE hold
  exact Zyj A B hF n houter curves hDr hE hold
end OAI.SR.FS.SmoothingAtlas
end

end

theorem OMA.solution : OMA.R_mo_78026_R3_H3_R1_H4_R1.H3 :=
  ⟨OAI.SR.FS.SmoothingAtlas.prove_R3Prop_GeomNorm, ⟨OAI.SR.FS.zcb.prove_R3Prop_SuppPatch, OAI.SR.FS.SmoothingAtlas.prove_R3Prop_FinExtCross⟩⟩
