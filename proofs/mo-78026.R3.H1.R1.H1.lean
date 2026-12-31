import OMAReductions.R_mo_78026_R3_H1_R1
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
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable [IsManifold pM ∞ M]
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
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
public def ziO (p:M) (ψ:M→ ℝ):Base→ ℝ:=localize p ψ (fun _=>1)
lemma zwT (p:M) {ψ:M→ ℝ}
    (hψ:ContMDiff pM 𝓘(ℝ) ∞ ψ) (hs:tsupport ψ ⊆ (chart p).source):
    ContDiff ℝ ∞ (ziO p ψ):=zdf p hψ hs contMDiff_const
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
namespace SR
namespace zex
open Filter MeasureTheory Set
open scoped ContDiff Manifold Topology
public abbrev zgD:=EuclideanSpace ℝ (Fin 3)
end zex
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
end SmoothingAtlas
end FS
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
end zcR
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {V:Type*} [NormedAddCommGroup V]
public def zpO (p:M) (δ:Base→ V):M→ V:=
  (chart p).source.indicator (δ ∘ chart p)
lemma zIH (p:M) (δ:Base→ V) {q:M}
    (hq:q∈ (chart p).source):zpO p δ q=δ (chart p q):=
  indicator_of_mem hq _
lemma ZmM (p:M) (δ:Base→ V) {q:M}
    (hq:q ∉ (chart p).symm '' tsupport δ):zpO p δ q=0:=by
  by_cases hs:q∈ (chart p).source
  · rw [zIH p δ hs]
    apply image_eq_zero_of_notMem_tsupport
    intro hz
    exact hq ⟨chart p q,hz,(chart p).left_inv hs⟩
  · exact indicator_of_notMem hs _
variable [T2Space M]
lemma zR1 (p:M) {δ:Base→ V}
    (hc:HasCompactSupport δ) (hs:tsupport δ ⊆ (chart p).target):
    tsupport (zpO p δ) ⊆ (chart p).symm '' tsupport δ:=by
  have hK:IsCompact ((chart p).symm '' tsupport δ):=
    hc.image_of_continuousOn ((chart p).symm.continuousOn.mono hs)
  apply closure_minimal _ hK.isClosed
  intro q hq
  by_contra hn
  exact hq (ZmM p δ hn)
variable [IsManifold pM ∞ M] [NormedSpace ℝ V]
lemma ZmL (p:M) {δ:Base→ V}
    (hd:ContDiff ℝ ∞ δ) (hc:HasCompactSupport δ)
    (hs:tsupport δ ⊆ (chart p).target):
    ContMDiff pM 𝓘(ℝ,V) ∞ (zpO p δ):=by
  intro q
  by_cases hq:q∈ tsupport (zpO p δ)
  · obtain ⟨z,hz,rfl⟩:=zR1 p hc hs hq
    have hsource:=(chart p).map_target (hs hz)
    have hlocal:=hd.contMDiff.contMDiffAt.comp _
      ((chart_smooth p).contMDiffAt ((chart p).open_source.mem_nhds hsource))
    apply hlocal.congr_of_eventuallyEq
    filter_upwards [(chart p).open_source.mem_nhds hsource] with y hy
    exact zIH p δ hy
  · exact contMDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hq)
end FS
end SR
end
section
open Set MeasureTheory
open scoped ContDiff
namespace SR
namespace zex
lemma Zge {n:ℕ} (hn:4≤ n)
    (f:EuclideanSpace ℝ (Fin 3)→ EuclideanSpace ℝ (Fin n))
    (U:Set (EuclideanSpace ℝ (Fin 3))) (hU:IsOpen U)
    (hf:ContDiffOn ℝ ∞ f U):volume (f '' U)=0:=by
  let:ContinuousSMul ℝ (EuclideanSpace ℝ (Fin 3)):=inferInstance
  let:ContinuousSMul ℝ (EuclideanSpace ℝ (Fin (n - 3))):=inferInstance
  let:ContinuousSMul ℝ
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin (n - 3))):=
    Prod.continuousSMul
  let L:EuclideanSpace ℝ (Fin n) ≃L[ℝ]
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin (n - 3)):=
    ContinuousLinearEquiv.ofFinrankEq (by simp; omega)
  let P:EuclideanSpace ℝ (Fin n)→L[ℝ] EuclideanSpace ℝ (Fin 3):=
    (ContinuousLinearMap.fst ℝ _ _).comp L.toContinuousLinearMap
  let g:EuclideanSpace ℝ (Fin n)→ EuclideanSpace ℝ (Fin n):=f ∘ P
  have hfd (x:EuclideanSpace ℝ (Fin n)) (hx:P x∈ U):
      DifferentiableAt ℝ f (P x):=
    (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hg (x:EuclideanSpace ℝ (Fin n)) (hx:P x∈ U):
      DifferentiableAt ℝ g x:=(hfd x hx).comp x P.differentiableAt
  let k:Fin (n - 3):=⟨0,by omega⟩
  let v:EuclideanSpace ℝ (Fin (n - 3)):=PiLp.single 2 k 1
  have hv:v≠ 0:=by
    intro he
    have he':=congrArg (fun z:EuclideanSpace ℝ (Fin (n - 3))=>z k) he
    exact one_ne_zero (by simpa only [v,PiLp.single_apply,ite_true,PiLp.zero_apply] using he')
  have hP:P (L.symm (0,v))=0:=by
    change (L (L.symm (0,v))).1=0
    rw [L.apply_symm_apply]
  have hdet (x:EuclideanSpace ℝ (Fin n)) (hx:P x∈ U):
      LinearMap.det (fderiv ℝ g x).toLinearMap=0:=by
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot,ne_eq,LinearMap.ker_eq_bot]
    intro hi
    have hd:fderiv ℝ g x=(fderiv ℝ f (P x)).comp P:=by
      change fderiv ℝ (f ∘ P) x=_
      rw [fderiv_comp x (hfd x hx) P.differentiableAt,
        P.fderiv]
    have he:fderiv ℝ g x (L.symm (0,v))=fderiv ℝ g x 0:=by
      rw [hd]
      simp only [ContinuousLinearMap.comp_apply,hP,map_zero]
    have hz:L.symm (0,v)=0:=hi he
    have he':=congrArg (fun z=>(L z).2) hz
    exact hv (by simpa using he')
  have hnull:volume (g '' (P ⁻¹' U))=0:=by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f':=fun x=>fderiv ℝ g x)
    · intro x hx
      exact (hg x hx).hasFDerivAt.hasFDerivWithinAt
    · intro x hx
      exact hdet x hx
  have he:g '' (P ⁻¹' U)=f '' U:=by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨P x,hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      refine ⟨L.symm (x,0),?_,?_⟩
      · simpa [P] using hx
      · change f (P (L.symm (x,0)))=f x
        congr 1
        simp [P]
  rwa [he] at hnull
lemma Zf9 {n:ℕ} (hn:4≤ n)
    (f:((Fin 2→ ℝ) × ℝ)→ EuclideanSpace ℝ (Fin n))
    (U:Set ((Fin 2→ ℝ) × ℝ)) (hU:IsOpen U)
    (hf:ContDiffOn ℝ ∞ f U):volume (f '' U)=0:=by
  let:ContinuousSMul ℝ ((Fin 2→ ℝ) × ℝ):=Prod.continuousSMul
  let L:EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ((Fin 2→ ℝ) × ℝ):=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hc:ContDiffOn ℝ ∞ (f ∘ L) (L ⁻¹' U):=
    hf.comp L.contDiff.contDiffOn (fun _ hx=>hx)
  have hnull:=Zge hn (f ∘ L) (L ⁻¹' U)
    (hU.preimage L.continuous) hc
  have he:(f ∘ L) '' (L ⁻¹' U)=f '' U:=by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨L x,hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨L.symm x,by simpa using hx,by simp⟩
  rwa [he] at hnull
end zex
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma Zxb {v:Base} (hv:v≠ 0):
    ∃ (b:Bool) (t c:ℝ),c≠ 0∧v=c • zbb b t:=by
  by_cases h0:v 0=0
  · have h1:v 1≠ 0:=by
      intro h1
      apply hv
      ext i
      fin_cases i <;> simp [h0,h1]
    refine ⟨true,v 0 / v 1,v 1,h1,?_⟩
    ext i
    fin_cases i
    · change v 0=v 1 * (v 0 / v 1)
      field_simp
    · change v 1=v 1 * 1
      rw [mul_one]
  · refine ⟨false,v 1 / v 0,v 0,h0,?_⟩
    ext i
    fin_cases i
    · change v 0=v 0 * 1
      rw [mul_one]
    · change v 1=v 0 * (v 1 / v 0)
      field_simp
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
public def zcF (a:V):V × ℝ→L[ℝ] V:=
  ContinuousLinearMap.fst ℝ V ℝ -
    (ContinuousLinearMap.snd ℝ V ℝ).smulRight a
@[simp] lemma Xly (a:V) (x:V × ℝ):
    zcF a x=x.1 - x.2 • a:=rfl
lemma ZAn (a:V) (H:Base→L[ℝ] V × ℝ)
    (hH:Function.Injective H)
    (ha: ∀ b t,(H (zbb b t)).2≠ 0→
      a≠ ((H (zbb b t)).2)⁻¹ • (H (zbb b t)).1):
    Function.Injective ((zcF a).comp H):=by
  have hker (v:Base) (hv:zcF a (H v)=0):v=0:=by
    by_contra hn
    obtain ⟨b,t,c,hc,he⟩:=Zxb hn
    have hz:zcF a (H (zbb b t))=0:=by
      rw [he,map_smul,map_smul] at hv
      exact (smul_eq_zero.mp hv).resolve_left hc
    have hfst:(H (zbb b t)).1=(H (zbb b t)).2 • a:=
      sub_eq_zero.mp hz
    have hlast:(H (zbb b t)).2≠ 0:=by
      intro hlast
      have hh:H (zbb b t)=H 0:=by
        rw [map_zero]
        apply Prod.ext
        · change (H (zbb b t)).1=0
          simpa only [hlast,zero_smul] using hfst
        · exact hlast
      exact zq2 b t (hH hh)
    apply ha b t hlast
    rw [hfst,smul_smul,inv_mul_cancel₀ hlast,one_smul]
  intro v w h
  apply sub_eq_zero.mp
  apply hker
  change zcF a (H v)=zcF a (H w) at h
  rw [map_sub,map_sub,h,sub_self]
lemma ZiL {w:Base→ ℝ} {l:Base→ V}
    (hw:ContDiff ℝ ∞ w) (hl:ContDiff ℝ ∞ l):
    ContDiff ℝ ∞ (zgU w l):=by
  exact (hw.smul (hl.fderiv_right (m:= ∞) (by simp))).sub
    ((hw.fderiv_right (m:= ∞) (by simp)).smulRight hl)
end FS
end SR
end
section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {n:ℕ}
public def zhC (H:Base→ Base→L[ℝ] PT n × ℝ)
    (b:Bool) (z:Base × ℝ):PT n:=
  ((H z.1 (zbb b z.2)).2)⁻¹ • (H z.1 (zbb b z.2)).1
public def zk0 (H:Base→ Base→L[ℝ] PT n × ℝ)
    (b:Bool):Set (Base × ℝ):=
  {z | (H z.1 (zbb b z.2)).2≠ 0}
lemma zPu {H:Base→ Base→L[ℝ] PT n × ℝ}
    (hH:ContDiff ℝ ∞ H) (b:Bool):IsOpen (zk0 H b):=by
  exact isOpen_compl_singleton.preimage ((hH.comp contDiff_fst).clm_apply
    ((zG7 b).comp contDiff_snd)).continuous.snd
lemma zPv {H:Base→ Base→L[ℝ] PT n × ℝ}
    (hH:ContDiff ℝ ∞ H) (b:Bool):
    ContDiffOn ℝ ∞ (zhC H b) (zk0 H b):=by
  have h:=(hH.comp contDiff_fst).clm_apply
    ((zG7 b).comp contDiff_snd)
  exact (h.snd.contDiffOn.inv (fun _ hx=>hx)).smul h.fst.contDiffOn
lemma ZTW (hn:4≤ n)
    {H:Base→ Base→L[ℝ] PT n × ℝ}
    (hH:ContDiff ℝ ∞ H) (b:Bool):
    volume (zhC H b '' zk0 H b)=0:=
  zex.Zf9 hn _ _
    (zPu hH b) (zPv hH b)
lemma Zv6 (hn:4≤ n)
    {ι:Type*} [Countable ι]
    (H:ι→ Base→ Base→L[ℝ] PT n × ℝ)
    (hH: ∀ i,ContDiff ℝ ∞ (H i))
    (U:Set (PT n)) (hU:IsOpen U) (hne:U.Nonempty):
    ∃ a∈ U,∀ i x,Function.Injective (H i x)→
      Function.Injective ((zcF a).comp (H i x)):=by
  let bad:Set (PT n):=
    ⋃ i,⋃ b:Bool,zhC (H i) b '' zk0 (H i) b
  have hbad:volume bad=0:=
    measure_iUnion_null (fun i=>measure_iUnion_null (fun b=>
      ZTW hn (hH i) b))
  have hae: ∀ᵐ a ∂volume,a ∉ bad:=by
    simp only [ae_iff,not_not]
    change volume bad=0
    exact hbad
  obtain ⟨a,hUa,ha⟩:=(Measure.dense_of_ae hae).inter_open_nonempty U hU hne
  refine ⟨a,hUa,fun i x hi=>ZAn a (H i x) hi ?_⟩
  intro b t ht he
  apply ha
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨b,⟨(x,t),ht,he.symm⟩⟩⟩
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M]
lemma ZmS (p:M) {f:M→ PT 3}
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    {f₀ F:Base→ PT 3} (hF:ContDiff ℝ ∞ F) (hf₀:ContDiff ℝ ∞ f₀)
    (hc:HasCompactSupport (F-f₀))
    (hs:tsupport (F-f₀) ⊆ (chart p).target)
    {O:Set Base} (hO:IsOpen O)
    (hmatch:EqOn (f ∘ (chart p).symm) f₀ O):
    ∃ g:M→ PT 3,ContMDiff pM 𝓘(ℝ,PT 3) ∞ g∧
      (∀ q∈ (chart p).source,chart p q∈ O→
        g=ᶠ[𝓝 q] F ∘ chart p)∧
      ∀ q ∉ (chart p).symm '' tsupport (F-f₀),g=ᶠ[𝓝 q] f:=by
  let δ:=F-f₀
  let g:=f+zpO p δ
  refine ⟨g,hf.add (ZmL p (hF.sub hf₀) hc hs),?_,?_⟩
  · intro q hq hOq
    filter_upwards [(chart p).open_source.mem_nhds hq,
      ((chart p).continuousAt hq).preimage_mem_nhds (hO.mem_nhds hOq)] with y hy hOy
    have hm:=hmatch hOy
    change f ((chart p).symm (chart p y))=f₀ (chart p y) at hm
    rw [(chart p).left_inv hy] at hm
    change f y+zpO p δ y=F (chart p y)
    rw [zIH p δ hy,hm]
    exact add_sub_cancel _ _
  · intro q hq
    have hn:q ∉ tsupport (zpO p δ):=
      fun h=>hq (zR1 p hc hs h)
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with y hy
    change f y+zpO p δ y=f y
    rw [hy]
    exact add_zero _
end FS
end SR
end
section
open Set
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {E V:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma zYl {f:E→ V × ℝ} {D:E→L[ℝ] V × ℝ} {x:E}
    (hf:HasFDerivAt f D x) (a:V) (hn:(f x).2≠ 0)
    (he:(f x).1=(f x).2 • a):
    HasFDerivAt (fun y=>(f y).2⁻¹ • (f y).1)
      ((f x).2⁻¹ • (zcF a).comp D) x:=by
  have h:=((hasFDerivAt_inv hn).comp x hf.snd).smul hf.fst
  convert h using 1
  · rfl
  ext v
  change (f x).2⁻¹ • ((D v).1-(D v).2 • a)=
    (f x).2⁻¹ • (D v).1 + ((D v).2 * (-((f x).2 ^ 2)⁻¹)) • (f x).1
  have hc:(D v).2 * (-((f x).2 ^ 2)⁻¹) * (f x).2=
      -((f x).2⁻¹ * (D v).2):=by
    field_simp
  rw [he,smul_smul,hc,neg_smul,smul_sub,smul_smul,sub_eq_add_neg]
end FS
end SR
end
section
open Set
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {n:ℕ}
lemma zYm
    {H:Base→ Base→L[ℝ] PT n × ℝ}
    (hH:ContDiff ℝ ∞ H) (b:Bool) (z:Base × ℝ):
    HasFDerivAt (fun w:Base × ℝ=>H w.1 (zbb b w.2))
      (zlU H b z) z:=by
  have h:=((hH.differentiable (by simp) z.1).hasFDerivAt.comp z
    hasFDerivAt_fst).clm_apply
      ((Zhj b z.2).hasFDerivAt.comp z hasFDerivAt_snd)
  exact h
lemma ZTV
    {H:Base→ Base→L[ℝ] PT n × ℝ}
    (hH:ContDiff ℝ ∞ H) (a:PT n) (b:Bool) (z:Base × ℝ)
    (hz:z∈ zk0 H b) (ha:zhC H b z=a):
    fderiv ℝ (zhC H b) z=
      (H z.1 (zbb b z.2)).2⁻¹ •
        (zcF a).comp (zlU H b z):=by
  have he:(H z.1 (zbb b z.2)).1=
      (H z.1 (zbb b z.2)).2 • a:=by
    rw [← ha]
    change (H z.1 (zbb b z.2)).1=
      (H z.1 (zbb b z.2)).2 •
        ((H z.1 (zbb b z.2)).2⁻¹ • (H z.1 (zbb b z.2)).1)
    rw [smul_smul,mul_inv_cancel₀ hz,one_smul]
  exact (zYl (zYm hH b z) a hz he).fderiv
lemma ZOv
    {H:Base→ Base→L[ℝ] PT 3 × ℝ}
    (hH:ContDiff ℝ ∞ H) (a:PT 3) (b:Bool) (z:Base × ℝ)
    (hz:z∈ zk0 H b) (ha:zhC H b z=a)
    (hreg:Function.Surjective (fderiv ℝ (zhC H b) z)):
    Function.Bijective ((zcF a).comp (zlU H b z)):=by
  have hs:Function.Surjective ((zcF a).comp (zlU H b z)):=by
    intro y
    obtain ⟨w,hw⟩:=hreg ((H z.1 (zbb b z.2)).2⁻¹ • y)
    rw [ZTV hH a b z hz ha] at hw
    refine ⟨w,?_⟩
    exact (smul_right_injective _ (inv_ne_zero hz)) hw
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mpr hs,hs⟩
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {n:ℕ}
lemma ZXl {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {w:Base→ ℝ} {F l:Base→ V} {x:Base}
    (hw:ContDiff ℝ ∞ w) (hF:ContDiff ℝ ∞ F)
    (he:l=ᶠ[𝓝 x] fun y=>w y • F y):
    zgU w l=ᶠ[𝓝 x] fun y=>(w y)^2 • fderiv ℝ F y:=by
  filter_upwards [he.eventuallyEq_nhds] with y hy
  exact ZiK (hw.differentiable (by simp) y)
    (hF.differentiable (by simp) y) hy
lemma ZuA
    {H K:Base→ Base→L[ℝ] PT n × ℝ}
    {x:Base} (he:H=ᶠ[𝓝 x] K) (b:Bool) (t:ℝ):
    zlU H b (x,t)=zlU K b (x,t):=by
  unfold zlU
  rw [he.self_of_nhds,he.fderiv_eq]
lemma ZL8
    {H:Base→ Base→L[ℝ] PT n × ℝ} {w:Base→ ℝ}
    (hH:ContDiff ℝ ∞ H) (hw:ContDiff ℝ ∞ w)
    (a:PT n) (b:Bool) (x:Base) (t:ℝ)
    (hker:zcF a (H x (zbb b t))=0):
    (zcF a).comp (zlU (fun y=>w y • H y) b (x,t))=
      w x • (zcF a).comp (zlU H b (x,t)):=by
  apply ContinuousLinearMap.ext
  intro z
  have hd:fderiv ℝ (fun y=>w y • H y) x=
      w x • fderiv ℝ H x + (fderiv ℝ w x).smulRight (H x):=
    ((hw.differentiable (by simp) x).hasFDerivAt.smul
      (hH.differentiable (by simp) x).hasFDerivAt).fderiv
  simp only [ContinuousLinearMap.comp_apply,zVJ,hd,
    smul_apply,add_apply,ContinuousLinearMap.smulRight_apply,
    map_add,map_smul,smul_add,smul_smul,hker,smul_zero,add_zero]
  rw [mul_comm z.2 (w x)]
lemma ZOw
    {H:Base→ Base→L[ℝ] PT 3 × ℝ} {w:Base→ ℝ}
    {K:Base→ Base→L[ℝ] PT 3 × ℝ}
    (hH:ContDiff ℝ ∞ H) (hw:ContDiff ℝ ∞ w)
    (a:PT 3) (b:Bool) (x:Base) (t:ℝ)
    (hw0:w x≠ 0) (he:K=ᶠ[𝓝 x] fun y=>w y • H y)
    (hker:zcF a (H x (zbb b t))=0)
    (hbij:Function.Bijective ((zcF a).comp (zlU K b (x,t)))):
    Function.Bijective ((zcF a).comp (zlU H b (x,t))):=by
  rw [ZuA he b t,
    ZL8 hH hw a b x t hker] at hbij
  constructor
  · intro v u h
    apply hbij.1
    exact congrArg (w x • ·) h
  · intro y
    obtain ⟨v,hv⟩:=hbij.2 (w x • y)
    exact ⟨v,(smul_right_injective _ hw0) hv⟩
end FS
end SR
end
section
open Set
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma ZvY {v:Base} (hv:v≠ 0):
    ∃ (b:Bool) (t c:ℝ),t∈ Icc (-1:ℝ) 1∧c≠ 0∧
      v=c • zbb b t:=by
  by_cases h: |v 1| ≤ |v 0|
  · have h0:v 0≠ 0:=by
      intro h0
      have h1:v 1=0:=abs_nonpos_iff.mp (by simpa only [h0,abs_zero] using h)
      apply hv
      ext i
      fin_cases i <;> simp [h0,h1]
    have ht: |v 1 / v 0| ≤ 1:=by
      rw [abs_div]
      exact (div_le_one (abs_pos.mpr h0)).mpr h
    refine ⟨false,v 1 / v 0,v 0,abs_le.mp ht,h0,?_⟩
    ext i
    fin_cases i
    · change v 0=v 0 * 1
      rw [mul_one]
    · change v 1=v 0 * (v 1 / v 0)
      field_simp
  · have h1:v 1≠ 0:=by
      intro h1
      apply h
      simpa only [h1,abs_zero] using abs_nonneg (v 0)
    have ht: |v 0 / v 1| ≤ 1:=by
      rw [abs_div]
      exact (div_le_one (abs_pos.mpr h1)).mpr (le_of_lt (lt_of_not_ge h))
    refine ⟨true,v 0 / v 1,v 1,abs_le.mp ht,h1,?_⟩
    ext i
    fin_cases i
    · change v 0=v 1 * (v 0 / v 1)
      field_simp
    · change v 1=v 1 * 1
      rw [mul_one]
lemma zWp {V:Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L:Base→L[ℝ] V) (hL: ¬ Function.Injective L):
    ∃ (b:Bool) (t:ℝ),t∈ Icc (-1:ℝ) 1∧L (zbb b t)=0:=by
  change ¬ (∀ u v:Base,L u=L v→ u=v) at hL
  push Not at hL
  obtain ⟨u,v,he,hne⟩:=hL
  have hv:u-v≠ 0:=sub_ne_zero.mpr hne
  have hz:L (u-v)=0:=by rw [map_sub,he,sub_self]
  obtain ⟨b,t,c,ht,hc,hec⟩:=ZvY hv
  refine ⟨b,t,ht,?_⟩
  rw [hec,map_smul] at hz
  exact (smul_eq_zero.mp hz).resolve_left hc
end FS
end SR
end
section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace SR
namespace zex
public abbrev zko:=(Fin 2→ ℝ) × ℝ
lemma ZRF
    (f:zko→ zgD)
    (U:Set zko) (hU:IsOpen U) (hf:ContDiffOn ℝ ∞ f U):
    volume (f '' {x | x∈ U∧ ¬ Function.Surjective (fderiv ℝ f x)})=0:=by
  have:ContinuousSMul ℝ zko:=Prod.continuousSMul
  let L:zgD ≃L[ℝ] zko:=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let C:Set zko:=
    {x | x∈ U∧ ¬ Function.Surjective (fderiv ℝ f x)}
  let g:zgD→ zgD:=f ∘ L
  have hg (x:zgD) (hx:L x∈ U):
      HasFDerivAt g ((fderiv ℝ f (L x)).comp L.toContinuousLinearMap) x:=
    ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.comp x
      L.hasFDerivAt
  have hnull:volume (g '' (L ⁻¹' C))=0:=by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f':=fun x=>(fderiv ℝ f (L x)).comp L.toContinuousLinearMap)
    · intro x hx
      exact (hg x hx.1).hasFDerivWithinAt
    · intro x hx
      rw [LinearMap.det_eq_zero_iff_ker_ne_bot,ne_eq,LinearMap.ker_eq_bot]
      intro hinj
      have hsurj:=LinearMap.injective_iff_surjective.mp hinj
      apply hx.2
      intro y
      obtain ⟨z,hz⟩:=hsurj y
      exact ⟨L z,hz⟩
  have he:g '' (L ⁻¹' C)=f '' C:=by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨L x,hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨L.symm x,by simpa using hx,by simp [g]⟩
  rwa [he] at hnull
lemma ZOj
    {f:zko→ zgD}
    {U:Set zko} (hU:IsOpen U) (hf:ContDiffOn ℝ ∞ f U)
    {x:zko} (hx:x∈ U)
    (hreg:Function.Surjective (fderiv ℝ f x)):
    ∃ V:Set zko,IsOpen V∧x∈ V∧V.InjOn f:=by
  have:ContinuousSMul ℝ zko:=Prod.continuousSMul
  have hdim:Module.finrank ℝ zko=Module.finrank ℝ zgD:=by simp
  have hinj:Function.Injective (fderiv ℝ f x):=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hreg
  let L:zko ≃L[ℝ] zgD:=
    ContinuousLinearEquiv.ofBijective (fderiv ℝ f x)
      (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hreg)
  have hfx:ContDiffAt ℝ ∞ f x:=hf.contDiffAt (hU.mem_nhds hx)
  have hd:HasFDerivAt f L.toContinuousLinearMap x:=
    (hfx.differentiableAt (by simp)).hasFDerivAt
  let e:=hfx.toOpenPartialHomeomorph f hd (by simp)
  exact ⟨e.source,e.open_source,hfx.mem_toOpenPartialHomeomorph_source hd (by simp),e.injOn⟩
lemma Zx3
    {f:zko→ zgD}
    {U:Set zko} (hU:IsOpen U) (hf:ContDiffOn ℝ ∞ f U)
    {K:Set zko} (hK:IsCompact K) (hKU:K ⊆ U) (y:zgD)
    (hreg: ∀ x∈ K,f x=y→ Function.Surjective (fderiv ℝ f x)):
    (K ∩ {x | f x=y}).Finite:=by
  have hcompact:IsCompact (K ∩ {x | f x=y}):=
    hK.of_isClosed_subset
      ((hf.continuousOn.mono hKU).preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton)
      inter_subset_left
  apply hcompact.finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro x hx
  obtain ⟨V,hV,hxV,hVinj⟩:=ZOj hU hf
    (hKU hx.1) (hreg x hx.1 hx.2)
  refine ⟨V,hV,?_⟩
  ext z
  constructor
  · rintro ⟨hzV,hzK,hzy⟩
    exact mem_singleton_iff.mpr (hVinj hzV hxV (hzy.trans hx.2.symm))
  · rintro rfl
    exact ⟨hxV,hx⟩
end zex
end SR
end
section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma ZwS {ι:Type*} [Countable ι]
    (H:ι→ Base→ Base→L[ℝ] PT 3 × ℝ)
    (hH: ∀ i,ContDiff ℝ ∞ (H i))
    (U:Set (PT 3)) (hU:IsOpen U) (hne:U.Nonempty):
    ∃ a∈ U,∀ i b z,z∈ zk0 (H i) b→
      zhC (H i) b z=a→
      Function.Surjective (fderiv ℝ (zhC (H i) b) z):=by
  let bad:Set (PT 3):= ⋃ i,⋃ b:Bool,
    zhC (H i) b '' {z | z∈ zk0 (H i) b∧
      ¬ Function.Surjective (fderiv ℝ (zhC (H i) b) z)}
  have hbad:volume bad=0:=measure_iUnion_null (fun i=>
    measure_iUnion_null (fun b=>zex.ZRF
      _ _ (zPu (hH i) b) (zPv (hH i) b)))
  have hae: ∀ᵐ a ∂volume,a ∉ bad:=by
    simp only [ae_iff,not_not]
    change volume bad=0
    exact hbad
  obtain ⟨a,haU,ha⟩:=(Measure.dense_of_ae hae).inter_open_nonempty U hU hne
  refine ⟨a,haU,?_⟩
  intro i b z hz he
  by_contra hn
  apply ha
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨b,⟨z,⟨hz,hn⟩,he⟩⟩⟩
public def zI5 (a:PT 3)
    (H:Base→ Base→L[ℝ] PT 3 × ℝ) (K:Set Base) (b:Bool):
    Set (Base × ℝ):=
  (K ×ˢ Icc (-1:ℝ) 1) ∩ {z | zcF a (H z.1 (zbb b z.2))=0}
lemma Zx5
    {H:Base→ Base→L[ℝ] PT 3 × ℝ}
    (hH:ContDiff ℝ ∞ H) {K:Set Base} (hK:IsCompact K)
    (hI: ∀ x∈ K,Function.Injective (H x)) (a:PT 3) (b:Bool)
    (hreg: ∀ z,z∈ zk0 H b→ zhC H b z=a→
      Function.Surjective (fderiv ℝ (zhC H b) z)):
    (zI5 a H K b).Finite:=by
  let C:=zI5 a H K b
  have hcomp:IsCompact C:=(hK.prod isCompact_Icc).inter_right
    (isClosed_eq ((zcF a).continuous.comp
      ((hH.comp contDiff_fst).clm_apply
        ((zG7 b).comp contDiff_snd)).continuous) continuous_const)
  have hU:C ⊆ zk0 H b:=by
    intro z hz
    have he:(H z.1 (zbb b z.2)).1=
        (H z.1 (zbb b z.2)).2 • a:=sub_eq_zero.mp hz.2
    intro hs
    have he0:H z.1 (zbb b z.2)=H z.1 0:=by
      rw [map_zero]
      apply Prod.ext
      · change (H z.1 (zbb b z.2)).1=0
        simpa only [hs,zero_smul] using he
      · exact hs
    exact zq2 b z.2 (hI z.1 hz.1.1 he0)
  have heq (z) (hz:z∈ C):zhC H b z=a:=by
    have he:(H z.1 (zbb b z.2)).1=
        (H z.1 (zbb b z.2)).2 • a:=sub_eq_zero.mp hz.2
    change (H z.1 (zbb b z.2)).2⁻¹ • (H z.1 (zbb b z.2)).1=a
    rw [he,smul_smul,inv_mul_cancel₀ (hU hz),one_smul]
  have hfin:=zex.Zx3
    (zPu hH b) (zPv hH b) hcomp hU a
    (fun z _ he=>hreg z (hU ‹z∈ C›) he)
  exact hfin.subset (fun z hz=>⟨hz,heq z hz⟩)
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma zQq {V W:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L:V→L[ℝ] W) (w:Base→ ℝ) {l:Base→ V} {x:Base}
    (hl:DifferentiableAt ℝ l x):
    zgU w (L ∘ l) x=L.comp (zgU w l x):=by
  unfold zgU
  rw [fderiv_comp x L.differentiableAt hl,L.fderiv]
  ext v
  simp only [ContinuousLinearMap.comp_apply,sub_apply,
    smul_apply,ContinuousLinearMap.smulRight_apply,
    Function.comp_apply,map_sub,map_smul]
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
lemma SmoothingAtlas.ZwM (A:SmoothingAtlas M)
    {n:ℕ} (hn:4≤ n)
    {F:M→ PT n × ℝ}
    (hF:ContMDiff pM 𝓘(ℝ,PT n × ℝ) ∞ F)
    (hI: ∀ p,Function.Injective
      (mfderiv pM 𝓘(ℝ,PT n × ℝ) F p)):
    ∃ a:PT n,
      ContMDiff pM 𝓘(ℝ,PT n) ∞ (zcF a ∘ F)∧
      ∀ p,Function.Injective
        (mfderiv pM 𝓘(ℝ,PT n) (zcF a ∘ F) p):=by
  classical
  let H (i:A.centers):Base→ Base→L[ℝ] PT n × ℝ:=
    zgU (ziO (i:M) (A.weight i))
      (localize (i:M) (A.weight i) F)
  have hH (i:A.centers):ContDiff ℝ ∞ (H i):=
    ZiL
      (zwT (i:M) (A.weight_smooth i) (A.weight_support i))
      (zdf (i:M) (A.weight_smooth i) (A.weight_support i) hF)
  obtain ⟨a,_ha,ha⟩:=Zv6 hn H hH univ isOpen_univ
    (Set.univ_nonempty:(univ:Set (PT n)).Nonempty)
  have hg:ContMDiff pM 𝓘(ℝ,PT n) ∞ (zcF a ∘ F):=
    (zcF a).contDiff.contMDiff.comp hF
  refine ⟨a,hg,?_⟩
  intro p
  obtain ⟨i,hi⟩:=A.zut p
  let x:=chart (i:M) p
  have hx:x∈ A.ziH i:=mem_image_of_mem _ hi
  have hxT:=A.zmE i hx
  have hw:=A.zrI i hx
  have hf':ContMDiff pM 𝓘(ℝ,PT n × ℝ) 1 F:=hF.of_le (WithTop.coe_le_coe.mpr le_top)
  have hHinj:Function.Injective (H i x):=
    (zsj hf' (i:M) (A.weight_smooth i)
      (A.weight_support i) hxT hw).mpr (hI _)
  have hproj:=ha i x hHinj
  have hnew:Function.Injective (zgU (ziO (i:M) (A.weight i))
      (localize (i:M) (A.weight i) (zcF a ∘ F)) x):=by
    rw [zER,zQq _ _
      ((zdf (i:M) (A.weight_smooth i) (A.weight_support i) hF).differentiable
        (by simp) x)]
    exact hproj
  have hgI:=(zsj (hg.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)) (i:M)
    (A.weight_smooth i) (A.weight_support i) hxT hw).mp hnew
  change Function.Injective (mfderiv pM 𝓘(ℝ,PT n)
    (zcF a ∘ F) ((chart (i:M)).symm (chart (i:M) p))) at hgI
  rwa [(chart (i:M)).left_inv (A.zre i hi)] at hgI
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
public def zD2 (n m:ℕ):PT n→L[ℝ] PT m:=
  (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i:Fin m=>
      if hi:i.val < n then
        (ContinuousLinearMap.proj (⟨i.val,hi⟩:Fin n)).comp
          (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
      else 0)
lemma Zvf {n m:ℕ} (hn:n≤ m):
    Function.Injective (zD2 n m):=by
  intro v w he
  ext i
  have h:=congrArg (fun z:PT m=>z ⟨i.val,lt_of_lt_of_le i.isLt hn⟩) he
  simpa [zD2,i.isLt] using h
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {V W:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
lemma zGN (L:V→L[ℝ] W) (hL:Function.Injective L)
    {F:M→ V} (hF:ContMDiff pM 𝓘(ℝ,V) ∞ F)
    (hI: ∀ p,Function.Injective (mfderiv pM 𝓘(ℝ,V) F p)):
    ContMDiff pM 𝓘(ℝ,W) ∞ (L ∘ F)∧
      ∀ p,Function.Injective (mfderiv pM 𝓘(ℝ,W) (L ∘ F) p):=by
  have hLc:ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,W) ∞ L:=L.contDiff.contMDiff
  refine ⟨hLc.comp hF,?_⟩
  intro p
  rw [mfderiv_comp p (hLc.mdifferentiable (by simp)).mdifferentiableAt
    (hF.mdifferentiable (by simp)).mdifferentiableAt,mfderiv_eq_fderiv,L.fderiv]
  exact hL.comp (hI p)
variable [IsManifold pM ∞ M] [CompactSpace M]
lemma SmoothingAtlas.ZN1 (A:SmoothingAtlas M) (n:ℕ):
    (∃ F:M→ PT n,ContMDiff pM 𝓘(ℝ,PT n) ∞ F∧
      ∀ p,Function.Injective (mfderiv pM 𝓘(ℝ,PT n) F p))→
    ∃ G:M→ PT 4,ContMDiff pM 𝓘(ℝ,PT 4) ∞ G∧
      ∀ p,Function.Injective (mfderiv pM 𝓘(ℝ,PT 4) G p):=by
  induction n using Nat.strong_induction_on with
  | h n ih=>
    rintro ⟨F,hF,hI⟩
    by_cases hn:n≤ 4
    · exact ⟨zD2 n 4 ∘ F,
        zGN (zD2 n 4) (Zvf hn) hF hI⟩
    · have hn0:n≠ 0:=by omega
      obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hn0
      let e:PT (k+1) ≃L[ℝ] PT k × ℝ:=
        ContinuousLinearEquiv.ofFinrankEq (by simp)
      obtain ⟨he,heI⟩:=zGN e.toContinuousLinearMap e.injective hF hI
      obtain ⟨a,hg,hgI⟩:=A.ZwM (show 4≤ k by omega) he heI
      exact ih k (Nat.lt_succ_self k) ⟨zcF a ∘ (e ∘ F),hg,hgI⟩
variable [T2Space M]
lemma zWz:
    ∃ F:M→ PT 4,ContMDiff pM 𝓘(ℝ,PT 4) ∞ F∧
      ∀ p,Function.Injective (mfderiv pM 𝓘(ℝ,PT 4) F p):=by
  obtain ⟨A⟩:=exists_smoothingAtlas (M:=M)
  obtain ⟨n,F,hF,_hclosed,hI⟩:=exists_embedding_euclidean_of_compact (I:=pM) (M:=M)
  exact A.ZN1 n ⟨F,hF,hI⟩
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def ze1 (F:M→ PT 3 × ℝ) (i:A.centers):
    Base→ Base→L[ℝ] PT 3 × ℝ:=
  zgU (ziO (i:M) (A.weight i)) (localize (i:M) (A.weight i) F)
lemma zNQ {F:M→ PT 3 × ℝ}
    (hF:ContMDiff pM 𝓘(ℝ,PT 3 × ℝ) ∞ F) (i:A.centers):
    ContDiff ℝ ∞ (A.ze1 F i):=
  ZiL
    (zwT (i:M) (A.weight_smooth i) (A.weight_support i))
    (zdf (i:M) (A.weight_smooth i) (A.weight_support i) hF)
lemma Zyz {F:M→ PT 3 × ℝ}
    (hF:ContMDiff pM 𝓘(ℝ,PT 3 × ℝ) ∞ F)
    (hI: ∀ p,Function.Injective
      (mfderiv pM 𝓘(ℝ,PT 3 × ℝ) F p))
    (a:PT 3)
    (hreg: ∀ i b z,z∈ zk0 (A.ze1 F i) b→
      zhC (A.ze1 F i) b z=a→
      Function.Surjective (fderiv ℝ (zhC (A.ze1 F i) b) z)):
    {p | ¬ Function.Injective
      (mfderiv pM 𝓘(ℝ,PT 3) (zcF a ∘ F) p)}.Finite:=by
  classical
  have hg:ContMDiff pM 𝓘(ℝ,PT 3) ∞ (zcF a ∘ F):=
    (zcF a).contDiff.contMDiff.comp hF
  have hji (i:A.centers) (x:Base) (hx:x∈ A.ziH i):
      Function.Injective (A.ze1 F i x):=
    (zsj (hF.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)) (i:M)
      (A.weight_smooth i) (A.weight_support i) (A.zmE i hx)
      (A.zrI i hx)).mpr (hI _)
  let D (i:A.centers) (b:Bool):=
    zI5 a (A.ze1 F i) (A.ziH i) b
  have hD (i:A.centers) (b:Bool):(D i b).Finite:=
    Zx5 (A.zNQ hF i)
      (A.zzg i) (hji i) a b (hreg i b)
  have hfinite:(⋃ i:A.centers,⋃ b:Bool,
      (fun z:Base × ℝ=>(chart (i:M)).symm z.1) '' D i b).Finite:=
    Set.finite_iUnion (fun i=>Set.finite_iUnion (fun b=>(hD i b).image _))
  apply hfinite.subset
  intro p hp
  obtain ⟨i,hi⟩:=A.zut p
  let x:=chart (i:M) p
  have hx:x∈ A.ziH i:=mem_image_of_mem _ hi
  have hbad: ¬ Function.Injective ((zcF a).comp (A.ze1 F i x)):=by
    intro hinj
    have hnew:Function.Injective (zgU (ziO (i:M) (A.weight i))
        (localize (i:M) (A.weight i) (zcF a ∘ F)) x):=by
      rw [zER,zQq _ _
        ((zdf (i:M) (A.weight_smooth i) (A.weight_support i) hF).differentiable
          (by simp) x)]
      exact hinj
    have hImm:=(zsj (hg.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)) (i:M)
      (A.weight_smooth i) (A.weight_support i) (A.zmE i hx)
      (A.zrI i hx)).mp hnew
    apply hp
    change Function.Injective (mfderiv pM 𝓘(ℝ,PT 3)
      (zcF a ∘ F) ((chart (i:M)).symm (chart (i:M) p))) at hImm
    rwa [(chart (i:M)).left_inv (A.zre i hi)] at hImm
  obtain ⟨b,t,ht,hker⟩:=zWp _ hbad
  apply mem_iUnion.mpr
  refine ⟨i,mem_iUnion.mpr ⟨b,?_⟩⟩
  refine ⟨(x,t),⟨⟨hx,ht⟩,hker⟩,?_⟩
  exact (chart (i:M)).left_inv (A.zre i hi)
lemma zWu {F:M→ PT 3 × ℝ}
    (hF:ContMDiff pM 𝓘(ℝ,PT 3 × ℝ) ∞ F)
    (hI: ∀ p,Function.Injective
      (mfderiv pM 𝓘(ℝ,PT 3 × ℝ) F p)):
    ∃ a:PT 3,
      (∀ i b z,z∈ zk0 (A.ze1 F i) b→
        zhC (A.ze1 F i) b z=a→
        Function.Surjective (fderiv ℝ (zhC (A.ze1 F i) b) z))∧
      ContMDiff pM 𝓘(ℝ,PT 3) ∞ (zcF a ∘ F)∧
      {p | ¬ Function.Injective
        (mfderiv pM 𝓘(ℝ,PT 3) (zcF a ∘ F) p)}.Finite:=by
  obtain ⟨a,_ha,hreg⟩:=ZwS
    (A.ze1 F) (A.zNQ hF) univ isOpen_univ Set.univ_nonempty
  exact ⟨a,hreg,(zcF a).contDiff.contMDiff.comp hF,
    A.Zyz hF hI a hreg⟩
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZwN {F:M→ PT 3 × ℝ}
    (hF:ContMDiff pM 𝓘(ℝ,PT 3 × ℝ) ∞ F):
    ∃ Φ:A.centers→ Base→ PT 3 × ℝ,
      (∀ i,ContDiff ℝ ∞ (Φ i))∧
      ∀ i x,x∈ A.ziH i→
        Φ i=ᶠ[𝓝 x] F ∘ (chart (i:M)).symm:=by
  have hc (i:A.centers):ContDiffOn ℝ ∞
      (F ∘ (chart (i:M)).symm) (chart (i:M)).target:=
    (hF.comp_contMDiffOn (zd1 (i:M))).contDiffOn
  choose U hU hKU _ Φ hΦ hEq using fun i=>
    zax.zfT (A.zzg i)
      (chart (i:M)).open_target (A.zmE i) (hc i)
  refine ⟨Φ,hΦ,?_⟩
  intro i x hx
  filter_upwards [(hU i).mem_nhds (hKU i hx)] with y hy
  exact hEq i hy
omit [CompactSpace M] in
lemma ZDR (i:A.centers) {x:Base}
    (hx:x∈ A.ziH i):ziO (i:M) (A.weight i) x≠ 0:=by
  have hxT:=A.zmE i hx
  have hw:=A.zrI i hx
  simpa only [ziO,localize,indicator_of_mem hxT,smul_eq_mul,mul_one]
    using pow_ne_zero 2 hw
lemma ZMc {F:M→ PT 3 × ℝ}
    (i:A.centers) {Φ:Base→ PT 3 × ℝ} (hΦ:ContDiff ℝ ∞ Φ)
    {x:Base} (hx:x∈ A.ziH i)
    (he:Φ=ᶠ[𝓝 x] F ∘ (chart (i:M)).symm):
    A.ze1 F i=ᶠ[𝓝 x] fun y=>
      (ziO (i:M) (A.weight i) y)^2 • fderiv ℝ Φ y:=by
  have hp:localize (i:M) (A.weight i) F=ᶠ[𝓝 x]
      fun y=>ziO (i:M) (A.weight i) y • Φ y:=by
    filter_upwards [he,(chart (i:M)).open_target.mem_nhds (A.zmE i hx)]
      with y hy hyT
    simp only [ziO,localize,indicator_of_mem hyT,smul_eq_mul,mul_one,hy]
    rfl
  exact ZXl
    (zwT (i:M) (A.weight_smooth i) (A.weight_support i)) hΦ hp
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
public def zA1 (Φ:Base→ PT 3 × ℝ)
    (a:PT 3) (b:Bool) (x:Base) (t:ℝ):
    Base × ℝ→L[ℝ] PT 3:=
  (zcF a).comp (zlU (fderiv ℝ Φ) b (x,t))
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZOu {F:M→ PT 3 × ℝ}
    (hF:ContMDiff pM 𝓘(ℝ,PT 3 × ℝ) ∞ F)
    (i:A.centers) {Φ:Base→ PT 3 × ℝ}
    (hΦ:ContDiff ℝ ∞ Φ) {x:Base} (hx:x∈ A.ziH i)
    (he:Φ=ᶠ[𝓝 x] F ∘ (chart (i:M)).symm)
    (a:PT 3) (b:Bool) (t:ℝ)
    (hz:(x,t)∈ zk0 (A.ze1 F i) b)
    (ha:zhC (A.ze1 F i) b (x,t)=a)
    (hreg:Function.Surjective (fderiv ℝ (zhC (A.ze1 F i) b) (x,t))):
    zcF a (fderiv ℝ Φ x (zbb b t))=0∧
      Function.Bijective (zA1 Φ a b x t):=by
  let w:=ziO (i:M) (A.weight i)
  have hw:ContDiff ℝ ∞ w:=
    zwT (i:M) (A.weight_smooth i) (A.weight_support i)
  have hw0:(w x)^2≠ 0:=pow_ne_zero 2 (A.ZDR i hx)
  have hK:=A.ZMc i hΦ hx he
  have hzeroK:zcF a (A.ze1 F i x (zbb b t))=0:=by
    rw [← ha]
    change (A.ze1 F i x (zbb b t)).1 -
      (A.ze1 F i x (zbb b t)).2 •
        ((A.ze1 F i x (zbb b t)).2⁻¹ •
          (A.ze1 F i x (zbb b t)).1)=0
    rw [smul_smul,mul_inv_cancel₀ hz,one_smul,sub_self]
  have hzero:zcF a (fderiv ℝ Φ x (zbb b t))=0:=by
    rw [hK.self_of_nhds] at hzeroK
    change zcF a ((w x)^2 • fderiv ℝ Φ x (zbb b t))=0 at hzeroK
    rw [map_smul] at hzeroK
    exact (smul_eq_zero.mp hzeroK).resolve_left hw0
  refine ⟨hzero,?_⟩
  exact ZOw (hΦ.fderiv_right (m:= ∞) (by simp))
    (hw.pow 2) a b x t hw0 hK hzero
    (ZOv (A.zNQ hF i)
      a b (x,t) hz ha hreg)
end SmoothingAtlas
end FS
end SR
end
section
open Set
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma Zg1 {Φ:Base→ PT 3 × ℝ}
    (hΦ:ContDiff ℝ ∞ Φ) (a:PT 3) (b:Bool) (z:Base × ℝ):
    zbn (zcF a ∘ Φ) b z=
      zcF a (fderiv ℝ Φ z.1 (zbb b z.2)):=by
  rw [zbn,fderiv_comp z.1 (zcF a).differentiableAt
    (hΦ.differentiable (by simp) z.1),(zcF a).fderiv]
  rfl
lemma ZTh {Φ:Base→ PT 3 × ℝ}
    (hΦ:ContDiff ℝ ∞ Φ) (a:PT 3) (b:Bool) (z:Base × ℝ):
    fderiv ℝ (zbn (zcF a ∘ Φ) b) z=
      zA1 Φ a b z.1 z.2:=by
  have hd:=(zcF a).hasFDerivAt.comp z
    (zYm (hΦ.fderiv_right (m:= ∞) (by simp)) b z)
  have he:zbn (zcF a ∘ Φ) b=
      zcF a ∘ (fun w:Base × ℝ=>fderiv ℝ Φ w.1 (zbb b w.2)):=by
    funext w
    exact Zg1 hΦ a b w
  rw [he,hd.fderiv]
  rfl
end FS
end SR
end
section
open Set Filter Metric Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M]
lemma ZK9 {f:M→ PT 3}
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (p q:M) (hp:p∈ (chart q).source)
    (hbadp: ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p))
    {φ:Base→ PT 3} (hφ:ContDiff ℝ ∞ φ)
    (heq:φ=ᶠ[𝓝 (chart q p)] f ∘ (chart q).symm) (b:Bool) (t:ℝ)
    (hz:zbn φ b (chart q p,t)=0)
    (hreg:Function.Bijective (fderiv ℝ (zbn φ b) (chart q p,t)))
    {U:Set M} (hU:IsOpen U) (hpU:p∈ U):
    ∃ g:M→ PT 3,ContMDiff pM 𝓘(ℝ,PT 3) ∞ g∧
      tsupport (g-f) ⊆ U∧
      {x | ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) g x)} ⊆
        {x | ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f x)}∧
      (¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) g p))∧
      g=ᶠ[𝓝 p] (zci φ (chart q p)) ∘ chart q:=by
  let a:=chart q p
  obtain ⟨W,hWeq,hW,haW⟩:=_root_.mem_nhds_iff.mp heq
  let O:=((chart q).target ∩ (chart q).symm ⁻¹' U) ∩ W
  have hO:IsOpen O:=((chart q).isOpen_inter_preimage_symm hU).inter hW
  have haO:a∈ O:=by
    refine ⟨⟨(chart q).map_source hp,?_⟩,haW⟩
    change (chart q).symm (chart q p)∈ U
    rwa [(chart q).left_inv hp]
  obtain ⟨ρ,hρ,hρO⟩:=nhds_basis_closedBall.mem_iff.mp (hO.mem_nhds haO)
  obtain ⟨r,G,hr,hrρ,hG,hGT,_hout,hGS,hGlocal⟩:=
    zRU hφ b a t hz hreg hρ
  have hSO:tsupport (G-φ) ⊆ O:=by
    apply hGS.trans
    apply Subset.trans _ hρO
    apply closedBall_subset_closedBall
    linarith
  have hST:tsupport (G-φ) ⊆ (chart q).target:=fun x hx=>(hSO hx).1.1
  have hcompact:HasCompactSupport (G-φ):=
    (isCompact_closedBall a (r/2)).of_isClosed_subset (isClosed_tsupport _) hGS
  obtain ⟨g,hg,hmodel,hext⟩:=ZmS q hf hG hφ hcompact hST hW
    (fun x hx=>(hWeq hx).symm)
  let K:=(chart q).symm '' tsupport (G-φ)
  have hK:IsCompact K:=hcompact.image_of_continuousOn
    ((chart q).symm.continuousOn.mono hST)
  have hKS:tsupport (g-f) ⊆ K:=by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hn
    exact hx (sub_eq_zero.mpr ((hext x hn).self_of_nhds))
  have hKU:K ⊆ U:=by
    rintro x ⟨y,hy,rfl⟩
    exact (hSO hy).1.2
  have hpmodel:g=ᶠ[𝓝 p] G ∘ chart q:=hmodel p hp haW
  refine ⟨g,hg,hKS.trans hKU,?_,?_,?_⟩
  · intro x hbad
    by_cases hx:x∈ K
    · obtain ⟨y,hy,rfl⟩:=hx
      have hyT:=hST hy
      have hs:=(chart q).map_target hyT
      have hyW:chart q ((chart q).symm y)∈ W:=by
        rw [(chart q).right_inv hyT]
        exact (hSO hy).2
      have hgm:=hmodel _ hs hyW
      have hbadG: ¬ Function.Injective (fderiv ℝ G y):=by
        intro hi
        apply hbad
        apply (zrq q hs hG hgm).mpr
        simpa only [(chart q).right_inv hyT] using hi
      have hyball:y∈ ball a r:=by
        have hyhalf:=hGS hy
        have hd:dist y a≤ r/2:=hyhalf
        rw [mem_ball]
        linarith
      have hya:=(hGlocal y hyball).mp hbadG
      have hp':(chart q).symm y=p:=by rw [hya]; exact (chart q).left_inv hp
      change ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f ((chart q).symm y))
      exact (congrArg (fun w:M=> ¬ Function.Injective
        (mfderiv pM 𝓘(ℝ,PT 3) f w)) hp').mpr hbadp
    · intro hgood
      exact hbad (by rw [(hext x hx).mfderiv_eq]; exact hgood)
  · intro hgood
    have hi:=(zrq q hp hG hpmodel).mp hgood
    exact ((hGlocal a (mem_ball_self hr)).mpr rfl) hi
  · exact hpmodel.trans (hGT.comp_tendsto ((chart q).continuousAt hp))
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology BigOperators
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
lemma Zyg {ι:Type*} [Fintype ι]
    (f:M→ PT 3)
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (g:ι→ M→ PT 3)
    (hg: ∀ i,ContMDiff pM 𝓘(ℝ,PT 3) ∞ (g i))
    (K:ι→ Set M) (hs: ∀ i,tsupport (g i-f) ⊆ K i)
    (hd:Pairwise fun i j=>Disjoint (K i) (K j)):
    ∃ F:M→ PT 3,ContMDiff pM 𝓘(ℝ,PT 3) ∞ F∧
      (∀ i p,p∈ K i→ F=ᶠ[𝓝 p] g i)∧
      (∀ p,(∀ i,p ∉ K i)→ F=ᶠ[𝓝 p] f):=by
  classical
  let F:M→ PT 3:=fun x=>f x + ∑ i,(g i x-f x)
  have hF:ContMDiff pM 𝓘(ℝ,PT 3) ∞ F:=
    hf.add (ContMDiff.sum fun i _=>(hg i).sub hf)
  refine ⟨F,hF,?_,?_⟩
  · intro i p hp
    have he:=zcR.zK9 Finset.univ
      (fun i=>g i-f) K (fun j _=>hs j)
      (fun j _ k _ hjk=>hd hjk) (Finset.mem_univ i) hp
    filter_upwards [he] with x hx
    change f x + ∑ j,(g j x-f x)=g i x
    change (∑ j,(g j x-f x))=g i x-f x at hx
    rw [hx]
    abel
  · intro p hp
    have he: ∀ᶠ x in 𝓝 p,∀ i∈ (Finset.univ:Finset ι),(g i-f) x=0:=by
      apply (eventually_all_finset Finset.univ).mpr
      intro i _
      exact notMem_tsupport_iff_eventuallyEq.mp (fun h=>hp i (hs i h))
    filter_upwards [he] with x hx
    change f x + ∑ i,(g i x-f x)=f x
    have hz: ∑ i,(g i x-f x)=0:=Finset.sum_eq_zero fun i hi=>hx i hi
    rw [hz,add_zero]
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZRd {F:M→ PT 3 × ℝ}
    (hF:ContMDiff pM 𝓘(ℝ,PT 3 × ℝ) ∞ F)
    (hI: ∀ p,Function.Injective
      (mfderiv pM 𝓘(ℝ,PT 3 × ℝ) F p))
    (a:PT 3) (p:M)
    (hp: ¬ Function.Injective
      (mfderiv pM 𝓘(ℝ,PT 3) (zcF a ∘ F) p)):
    ∃ (i:A.centers) (b:Bool) (t:ℝ),p∈ A.zvr i∧t∈ Icc (-1:ℝ) 1∧
      (chart (i:M) p,t)∈ zk0 (A.ze1 F i) b∧
      zhC (A.ze1 F i) b (chart (i:M) p,t)=a:=by
  classical
  have hg:ContMDiff pM 𝓘(ℝ,PT 3) ∞ (zcF a ∘ F):=
    (zcF a).contDiff.contMDiff.comp hF
  obtain ⟨i,hi⟩:=A.zut p
  let x:=chart (i:M) p
  have hx:x∈ A.ziH i:=mem_image_of_mem _ hi
  have hbad: ¬ Function.Injective ((zcF a).comp (A.ze1 F i x)):=by
    intro hinj
    have hnew:Function.Injective (zgU (ziO (i:M) (A.weight i))
        (localize (i:M) (A.weight i) (zcF a ∘ F)) x):=by
      rw [zER,zQq _ _
        ((zdf (i:M) (A.weight_smooth i) (A.weight_support i) hF).differentiable
          (by simp) x)]
      exact hinj
    have hImm:=(zsj (hg.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)) (i:M)
      (A.weight_smooth i) (A.weight_support i) (A.zmE i hx)
      (A.zrI i hx)).mp hnew
    apply hp
    change Function.Injective (mfderiv pM 𝓘(ℝ,PT 3)
      (zcF a ∘ F) ((chart (i:M)).symm (chart (i:M) p))) at hImm
    rwa [(chart (i:M)).left_inv (A.zre i hi)] at hImm
  have hjet:Function.Injective (A.ze1 F i x):=
    (zsj (hF.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)) (i:M)
      (A.weight_smooth i) (A.weight_support i) (A.zmE i hx)
      (A.zrI i hx)).mpr (hI _)
  obtain ⟨b,t,ht,hker⟩:=zWp _ hbad
  have hfst:(A.ze1 F i x (zbb b t)).1=
      (A.ze1 F i x (zbb b t)).2 • a:=sub_eq_zero.mp hker
  have hlast:(A.ze1 F i x (zbb b t)).2≠ 0:=by
    intro hz
    have he0:A.ze1 F i x (zbb b t)=A.ze1 F i x 0:=by
      rw [map_zero]
      apply Prod.ext
      · change (A.ze1 F i x (zbb b t)).1=0
        simpa only [hz,zero_smul] using hfst
      · exact hz
    exact zq2 b t (hjet he0)
  refine ⟨i,b,t,hi,ht,hlast,?_⟩
  change (A.ze1 F i x (zbb b t)).2⁻¹ •
    (A.ze1 F i x (zbb b t)).1=a
  rw [hfst,smul_smul,inv_mul_cancel₀ hlast,one_smul]
lemma ZRc {F:M→ PT 3 × ℝ}
    (hF:ContMDiff pM 𝓘(ℝ,PT 3 × ℝ) ∞ F)
    (hI: ∀ p,Function.Injective
      (mfderiv pM 𝓘(ℝ,PT 3 × ℝ) F p))
    (a:PT 3)
    (hreg: ∀ i b z,z∈ zk0 (A.ze1 F i) b→
      zhC (A.ze1 F i) b z=a→
      Function.Surjective (fderiv ℝ (zhC (A.ze1 F i) b) z))
    (p:M) (hp: ¬ Function.Injective
      (mfderiv pM 𝓘(ℝ,PT 3) (zcF a ∘ F) p)):
    ∃ (i:A.centers) (b:Bool) (t:ℝ) (Φ:Base→ PT 3 × ℝ),
      p∈ A.zvr i∧t∈ Icc (-1:ℝ) 1∧ContDiff ℝ ∞ Φ∧
      Φ=ᶠ[𝓝 (chart (i:M) p)] F ∘ (chart (i:M)).symm∧
      zcF a (fderiv ℝ Φ (chart (i:M) p) (zbb b t))=0∧
      Function.Bijective (zA1 Φ a b (chart (i:M) p) t):=by
  obtain ⟨i,b,t,hi,ht,hdom,hval⟩:=A.ZRd hF hI a p hp
  obtain ⟨Φ,hΦ,hgerm⟩:=A.ZwN hF
  have hx:chart (i:M) p∈ A.ziH i:=mem_image_of_mem _ hi
  have hres:=A.ZOu hF i (hΦ i) hx (hgerm i _ hx)
    a b t hdom hval (hreg i b _ hdom hval)
  exact ⟨i,b,t,Φ i,hi,ht,hΦ i,hgerm i _ hx,hres⟩
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
lemma ZwP:
    ∃ f:M→ PT 3,ContMDiff pM 𝓘(ℝ,PT 3) ∞ f∧
      {p | ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)}.Finite∧
      ∀ p,¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)→
        ∃ (q:M) (φ:Base→ PT 3) (b:Bool) (t:ℝ),
          p∈ (chart q).source∧ContDiff ℝ ∞ φ∧
          φ=ᶠ[𝓝 (chart q p)] f ∘ (chart q).symm∧
          zbn φ b (chart q p,t)=0∧
          Function.Bijective (fderiv ℝ (zbn φ b) (chart q p,t)):=by
  obtain ⟨A⟩:=exists_smoothingAtlas (M:=M)
  obtain ⟨F,hF,hI⟩:=zWz (M:=M)
  let e:PT 4 ≃L[ℝ] PT 3 × ℝ:=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨he,heI⟩:=zGN e.toContinuousLinearMap e.injective hF hI
  obtain ⟨a,hreg,hg,hfin⟩:=A.zWu he heI
  refine ⟨zcF a ∘ (e ∘ F),hg,hfin,?_⟩
  intro p hp
  obtain ⟨i,b,t,Φ,hi,_ht,hΦ,heq,hzero,hbij⟩:=
    A.ZRc he heI a hreg p hp
  refine ⟨(i:M),zcF a ∘ Φ,b,t,A.zre i hi,
    (zcF a).contDiff.comp hΦ,?_,?_,?_⟩
  · filter_upwards [heq] with x hx
    exact congrArg (zcF a) hx
  · rw [Zg1 hΦ]
    exact hzero
  · rw [ZTh hΦ]
    exact hbij
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
lemma exists_finite_quadratic_crosscap_map:
    ∃ F:M→ PT 3,ContMDiff pM 𝓘(ℝ,PT 3) ∞ F∧
      {p | ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) F p)}.Finite∧
      ∀ p,¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) F p)→
        ∃ (q:M) (φ:Base→ PT 3) (b:Bool) (t:ℝ),
          p∈ (chart q).source∧ContDiff ℝ ∞ φ∧
          F=ᶠ[𝓝 p] (zci φ (chart q p)) ∘ chart q∧
          zbn φ b (chart q p,t)=0∧
          Function.Bijective (fderiv ℝ (zbn φ b) (chart q p,t)):=by
  classical
  obtain ⟨f,hf,hfin,hrep⟩:=ZwP (M:=M)
  let S:Set M:={p | ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)}
  let:Fintype S:=hfin.fintype
  choose q φ b t hp hφ he hz hr using (fun p:S=>hrep p p.property)
  obtain ⟨V,hV,hd⟩:=hfin.t2_separation
  have hprep (p:S):=ZK9 hf p (q p) (hp p) p.property
    (hφ p) (he p) (b p) (t p) (hz p) (hr p) (hV p).2 (hV p).1
  choose g hg hs hsub hbad hlocal using hprep
  have hd':Pairwise fun p r:S=>Disjoint (V p) (V r):=by
    intro p r hpr
    exact hd p.property r.property (fun h=>hpr (Subtype.ext h))
  obtain ⟨F,hF,hFi,hFe⟩:=Zyg f hf g hg
    (fun p:S=>V p) hs hd'
  have hsing (x:M):
      (¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) F x))↔x∈ S:=by
    constructor
    · intro hx
      by_cases h: ∃ p:S,x∈ V p
      · obtain ⟨p,hpV⟩:=h
        apply hsub p
        change ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) (g p) x)
        intro hgood
        exact hx (by rw [(hFi p x hpV).mfderiv_eq]; exact hgood)
      · have hh: ∀ p:S,x ∉ V p:=by simpa only [not_exists] using h
        change ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f x)
        intro hgood
        exact hx (by rw [(hFe x hh).mfderiv_eq]; exact hgood)
    · intro hx
      let p:S:=⟨x,hx⟩
      rw [(hFi p x (hV p).1).mfderiv_eq]
      exact hbad p
  refine ⟨F,hF,?_,?_⟩
  · have heq:{p | ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) F p)}=S:=
      Set.ext hsing
    rw [heq]
    exact hfin
  · intro x hx
    let p:S:=⟨x,(hsing x).mp hx⟩
    refine ⟨q p,φ p,b p,t p,hp p,hφ p,?_,hz p,hr p⟩
    exact (hFi p x (hV p).1).trans (hlocal p)
end FS
end SR
end
end OAI

section
namespace OAI.SR.FS
open Set Filter Manifold
open scoped ContDiff Topology
open JP (Base)
lemma prove_R3Prop_XMap : R3Prop_XMap := by
  intro M _ _ _ _ _
  exact exists_finite_quadratic_crosscap_map (M := M)
end OAI.SR.FS
end

end

theorem OMA.solution : OMA.R_mo_78026_R3_H1_R1.H1 :=
  OAI.SR.FS.prove_R3Prop_XMap
