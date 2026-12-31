import OMAReductions.R_mo_78026_R3_H1_R1
/- Apache-2.0. Adapted from mo-78026.R1 (laurilehtinen), mo-78026.R2, openai/math and sphere-eversion.
See mo-78026.R3 for the full attribution and shallow-tree reorganization. -/

noncomputable section
open scoped Topology ContDiff
section
section
variable {𝕜 E F G Fₗ Gₗ X:Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedAddCommGroup Fₗ] [NormedAddCommGroup Gₗ] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedSpace 𝕜 E] [NormedSpace 𝕜 Fₗ] [NormedSpace 𝕜 Gₗ] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G]
  [TopologicalSpace X]
lemma ContinuousLinearMap.le_opNorm_of_le' {𝕜:Type*} {𝕜₂:Type*} {E:Type*} {F:Type*}
    [NormedAddCommGroup E] [SeminormedAddCommGroup F] [NontriviallyNormedField 𝕜]
    [NontriviallyNormedField 𝕜₂] [NormedSpace 𝕜 E] [NormedSpace 𝕜₂ F] {σ₁₂:𝕜→+* 𝕜₂}
    [RingHomIsometric σ₁₂] (f:E→SL[σ₁₂] F) {x:E} (hx:x≠ 0) {C:ℝ} (h:C * ‖x‖ ≤ ‖f x‖):
    C≤ ‖f‖ :=by
  apply le_of_mul_le_mul_right (h.trans (f.le_opNorm x))
  rwa [norm_pos_iff]
@[simp]
lemma ContinuousLinearMap.comp_toSpanSingleton_apply {E:Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (φ:E→L[ℝ] ℝ) (v:E)
    (u:F):(ContinuousLinearMap.comp (ContinuousLinearMap.toSpanSingleton ℝ u) φ) v=φ v • u:=
  rfl
universe u₁ u₂ u₃ u₄
public def LinearMap.coprodₗ (R:Type u₁) (M:Type u₂) (M₂:Type u₃) (M₃:Type u₄) [CommRing R]
    [AddCommMonoid M] [AddCommMonoid M₂] [AddCommMonoid M₃] [Module R M] [Module R M₂]
    [Module R M₃]:(M→ₗ[R] M₃) × (M₂→ₗ[R] M₃)→ₗ[R] M × M₂→ₗ[R] M₃ where
  toFun p:=p.1.coprod p.2
  map_add' p q:=by
    apply LinearMap.coe_injective
    ext x
    simp only [Prod.fst_add,LinearMap.coprod_apply,LinearMap.add_apply,Prod.snd_add]; abel
  map_smul' r p:=by
    apply LinearMap.coe_injective
    ext x
    simp only [Prod.smul_fst,Prod.smul_snd,LinearMap.coprod_apply,LinearMap.smul_apply,
      RingHom.id_apply,smul_add]
lemma isBoundedLinearMap_coprod (𝕜:Type*) [NontriviallyNormedField 𝕜] (E:Type*)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (F:Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (G:Type*) [NormedAddCommGroup G] [NormedSpace 𝕜 G]:
    IsBoundedLinearMap 𝕜 fun p:(E→L[𝕜] G) × (F→L[𝕜] G) ↦ p.1.coprod p.2:=
  { map_add:=by
      intros
      apply ContinuousLinearMap.coeFn_injective
      ext u
      simp only [Prod.fst_add,Prod.snd_add,ContinuousLinearMap.coprod_apply,add_apply]
      ac_rfl
    map_smul:=by
      intro r p
      apply ContinuousLinearMap.coeFn_injective
      ext x
      simp
    bound:=by
      refine ⟨2,zero_lt_two,fun ⟨φ,ψ⟩ ↦ ?_⟩
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      rintro ⟨e,f⟩
      calc
        ‖φ e + ψ f‖ ≤ ‖φ e‖ + ‖ψ f‖ :=norm_add_le _ _
        _≤ ‖φ‖ * ‖e‖ + ‖ψ‖ * ‖f‖ :=(add_le_add (φ.le_opNorm e) (ψ.le_opNorm f))
        _≤ 2 * max ‖φ‖ ‖ψ‖ * max ‖e‖ ‖f‖ :=by
          rw [two_mul,add_mul]
          gcongr <;> first | apply le_max_left | apply le_max_right }
public def ContinuousLinearMap.coprodL:(E→L[𝕜] G) × (F→L[𝕜] G)→L[𝕜] E × F→L[𝕜] G:=
  (isBoundedLinearMap_coprod 𝕜 E F G).toContinuousLinearMap
lemma Continuous.coprodL {f:X→ E→L[𝕜] G} {g:X→ F→L[𝕜] G} (hf:Continuous f)
    (hg:Continuous g):Continuous fun x ↦ (f x).coprod (g x):=
  ContinuousLinearMap.coprodL.continuous.comp₂ hf hg
lemma Continuous.prodL' {𝕜:Type*} {E:Type*} {Fₗ:Type*} {Gₗ:Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup Fₗ] [SeminormedAddCommGroup Gₗ]
    [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 Fₗ] [NormedSpace 𝕜 Gₗ]
    {X:Type*} [TopologicalSpace X]
    {f:X→ E→L[𝕜] Fₗ} {g:X→ E→L[𝕜] Gₗ} (hf:Continuous f) (hg:Continuous g):
    Continuous fun x ↦ (f x).prod (g x):=
  (ContinuousLinearMap.prodₗᵢ 𝕜).continuous.comp₂ hf hg
lemma Continuous.prodL {𝕜:Type*} {E:Type*} {Fₗ:Type*} {Gₗ:Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup Fₗ] [SeminormedAddCommGroup Gₗ]
    [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 Fₗ] [NormedSpace 𝕜 Gₗ] {X:Type*}
    [TopologicalSpace X] {f:X→ E→L[𝕜] Fₗ} {g:X→ E→L[𝕜] Gₗ} (hf:Continuous f)
    (hg:Continuous g):Continuous fun x ↦ (f x).prod (g x):=
  hf.prodL' hg
lemma ContinuousAt.compL {f:X→ Fₗ→L[𝕜] Gₗ} {g:X→ E→L[𝕜] Fₗ} {x₀:X}
    (hf:ContinuousAt f x₀) (hg:ContinuousAt g x₀):
    ContinuousAt (fun x ↦ (f x).comp (g x)) x₀:=
  ((ContinuousLinearMap.compL 𝕜 E Fₗ Gₗ).continuous₂.tendsto (f x₀,g x₀)).comp
    (hf.prodMk_nhds hg)
lemma Continuous.compL {f:X→ Fₗ→L[𝕜] Gₗ} {g:X→ E→L[𝕜] Fₗ} (hf:Continuous f)
    (hg:Continuous g):Continuous fun x ↦ (f x).comp (g x):=
  (ContinuousLinearMap.compL 𝕜 E Fₗ Gₗ).continuous₂.comp₂ hf hg
end
section
open Submodule Function
section
variable {R:Type*} {R₂:Type*} {M:Type*} {M₂:Type*} [Semiring R] [Semiring R₂]
  [AddCommMonoid M] [AddCommMonoid M₂] {σ₁₂:R→+* R₂} [Module R M] [Module R₂ M₂]
lemma Submodule.sup_eq_span_union (s t:Submodule R M):s ⊔ t=span R (s ∪ t):=by
  rw [span_union,span_eq s,span_eq t]
end
section
variable {R:Type*} {R₂:Type*} {M:Type*} {M₂:Type*} [Ring R] [Ring R₂] [AddCommGroup M]
  [AddCommGroup M₂] {σ₁₂:R→+* R₂} [Module R M] [Module R₂ M₂] {p q:Submodule R M}
  [RingHomSurjective σ₁₂]
lemma LinearMap.injective_iff_of_direct_sum (f:M→ₛₗ[σ₁₂] M₂) (hpq:p ⊓ q= ⊥)
    (hpq':p ⊔ q= ⊤):
    Injective f↔Disjoint p (LinearMap.ker f)∧Disjoint q (LinearMap.ker f)∧
      Disjoint (map f p) (map f q):=by
  constructor
  · intro h
    simp [disjoint_iff_inf_le,LinearMap.ker_eq_bot.mpr h,← Submodule.map_inf _ h,hpq]
  · rintro ⟨hp,hq,h⟩
    rw [LinearMap.disjoint_ker] at *
    rw [← LinearMap.ker_eq_bot,← @inf_top_eq _ _ _ (LinearMap.ker f),← hpq']
    rw [← le_bot_iff]
    rintro x ⟨hx,hx':x∈ p ⊔ q⟩
    rcases mem_sup.mp hx' with ⟨u,hu,v,hv,rfl⟩
    rw [mem_bot]
    erw [← sub_neg_eq_add,LinearMap.sub_mem_ker_iff] at hx
    have hu':f u∈ map f p:=mem_map_of_mem hu
    have hv':f (-v)∈ map f q:=mem_map_of_mem (q.neg_mem hv)
    rw [← hx] at hv'
    have H:f u∈ map f p ⊓ map f q:=mem_inf.mpr ⟨hu',hv'⟩
    rw [disjoint_iff_inf_le] at h
    rw [hp u hu (h H),zero_add]
    rw [hp u hu (h H),f.map_zero,f.map_neg,eq_comm,neg_eq_zero] at hx
    exact hq v hv hx
end
end
section
open Function ContinuousLinearMap
open LinearMap (ker)
open scoped ContDiff
section NoNorm
variable (E:Type*) {E' F G:Type*}
variable [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
variable [AddCommGroup E'] [Module ℝ E'] [TopologicalSpace E']
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
public structure DualPair where
  π:E→L[ℝ] ℝ
  v:E
  pairing:π v=1
namespace DualPair
variable {E}
lemma pi_ne_zero (p:DualPair E):p.π≠ 0:=fun H ↦ by
  simpa [H] using p.pairing
lemma ker_pi_ne_top (p:DualPair E):p.π.ker≠ ⊤ :=fun H ↦ by
  have:p.π.toLinearMap p.v=1:=p.pairing
  simpa [LinearMap.ker_eq_top.mp H]
lemma v_ne_zero (p:DualPair E):p.v≠ 0:=fun H ↦ by simpa [H] using p.pairing
public def spanV (p:DualPair E):Submodule ℝ E:=
  Submodule.span ℝ {p.v}
lemma mem_spanV (p:DualPair E) {u:E}:u∈ p.spanV↔ ∃ t:ℝ,u=t • p.v:=by
  simp [DualPair.spanV,Submodule.mem_span_singleton,eq_comm]
public def update (p:DualPair E) (φ:E→L[ℝ] F) (w:F):E→L[ℝ] F:=
  φ + (ContinuousLinearMap.comp (ContinuousLinearMap.toSpanSingleton ℝ (w - φ p.v)) p.π)
@[simp]
lemma update_ker_pi (p:DualPair E) (φ:E→L[ℝ] F) (w:F) {u} (hu:u∈ p.π.ker):
    p.update φ w u=φ u:=by
  rw [LinearMap.mem_ker] at hu
  simpa [update] using Or.inl hu
@[simp]
lemma update_v (p:DualPair E) (φ:E→L[ℝ] F) (w:F):p.update φ w p.v=w:=by
  simp [update,p.pairing]
@[simp]
lemma update_self (p:DualPair E) (φ:E→L[ℝ] F):p.update φ (φ p.v)=φ:=by
  simp only [update,add_zero,ContinuousLinearMap.toSpanSingleton_zero,
    ContinuousLinearMap.zero_comp,sub_self]
@[simp]
lemma update_update (p:DualPair E) (φ:E→L[ℝ] F) (w w':F):
    p.update (p.update φ w') w=p.update φ w:=by
  simp_rw [update,add_apply,coe_comp,(· ∘ ·),toSpanSingleton_apply,p.pairing,one_smul,
    add_sub_cancel,add_assoc,← ContinuousLinearMap.add_comp,← toSpanSingleton_add,
    sub_add_eq_add_sub,add_sub_cancel]
lemma inf_eq_bot (p:DualPair E):p.π.ker ⊓ p.spanV= ⊥ :=bot_unique <| fun x hx ↦ by
  have:p.π x=0∧ ∃ a:ℝ,a • p.v=x:=by
    simpa [DualPair.spanV,Submodule.mem_span_singleton] using hx
  rcases this with ⟨H,t,rfl⟩
  rw [p.π.map_smul,p.pairing,smul_eq_mul,mul_one] at H
  simp [H]
lemma sup_eq_top (p:DualPair E):p.π.ker ⊔ p.spanV= ⊤ :=by
  rw [Submodule.sup_eq_top_iff]
  intro x
  refine ⟨x - p.π x • p.v,?_,p.π x • p.v,?_,?_⟩ <;>
    simp [DualPair.spanV,Submodule.mem_span_singleton,p.pairing]
lemma decomp (p:DualPair E) (e:E): ∃ u∈ p.π.ker,∃ t:ℝ,e=u + t • p.v:=by
  have:e∈ p.π.ker ⊔ p.spanV:=by
    rw [p.sup_eq_top]
    exact Submodule.mem_top
  simp_rw [Submodule.mem_sup,DualPair.mem_spanV] at this
  rcases this with ⟨u,hu,-,⟨t,rfl⟩,rfl⟩
  exact ⟨u,hu,t,rfl⟩
lemma update_apply (p:DualPair E) (φ:E→L[ℝ] F) {w:F} {t:ℝ} {u} (hu:u∈ p.π.ker):
    p.update φ w (u + t • p.v)=φ u + t • w:=by
  rw [map_add,map_smul,p.update_v,p.update_ker_pi _ _ hu]
public def map (p:DualPair E) (L:E ≃L[ℝ] E'):DualPair E':=
  ⟨p.π ∘L ↑L.symm,L p.v,(congr_arg p.π <| L.symm_apply_apply p.v).trans p.pairing⟩
lemma update_comp_left (p:DualPair E) (ψ':F→L[ℝ] G) (φ:E→L[ℝ] F) (w:F):
    p.update (ψ' ∘L φ) (ψ' w)=ψ' ∘L p.update φ w:=by
  ext1 u
  simp only [update,add_apply,ContinuousLinearMap.comp_apply,toSpanSingleton_apply,map_add,
    map_smul,map_sub]
lemma map_update_comp_right (p:DualPair E) (ψ':E→L[ℝ] F) (φ:E ≃L[ℝ] E') (w:F):
    (p.map φ).update (ψ' ∘L ↑φ.symm) w=p.update ψ' w ∘L ↑φ.symm:=by
  ext1 u
  simp [update,ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,map_sub,map_smul,DualPair.map]
@[simp]
lemma injective_update_iff (p:DualPair E) {φ:E→L[ℝ] F} (hφ:Injective φ) {w:F}:
    Injective (p.update φ w)↔w ∉ (p.π.ker).map (φ:E→ₛₗ[.id ℝ] F):=by
  constructor
  · rintro h ⟨u,hu,rfl⟩
    have:p.update φ (φ u) p.v=φ u:=p.update_v φ (φ u)
    nth_rw 2 [← p.update_ker_pi φ (φ u) hu] at this
    simp [← h this,p.pairing] at hu
  · intro hw
    refine (injective_iff_map_eq_zero (p.update φ w)).mpr fun x hx ↦ ?_
    rcases p.decomp x with ⟨u,hu,t,rfl⟩
    rw [map_add,map_smul,update_v,p.update_ker_pi _ _ hu] at hx
    obtain rfl:t=0:=by
      by_contra ht
      apply hw
      refine ⟨-t⁻¹ • u,(p.π.ker).smul_mem _ hu,?_⟩
      rw [map_smul]
      have: -t⁻¹ • (φ u + t • w) + w= -t⁻¹ • (0:F) + w:=congr_arg (-t⁻¹ • · + w) hx
      rwa [smul_add,neg_smul,neg_smul,inv_smul_smul₀ ht,smul_zero,zero_add,
        neg_add_cancel_right,← neg_smul] at this
    rw [zero_smul,add_zero] at hx ⊢
    exact (injective_iff_map_eq_zero φ).mp hφ u hx
end DualPair
end NoNorm
namespace DualPair
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F:Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F]
lemma smooth_update [FiniteDimensional ℝ E] (p:DualPair E) {G:Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {φ:G→ E→L[ℝ] F} (hφ:ContDiff ℝ ∞ φ) {w:G→ F} (hw:ContDiff ℝ ∞ w):
    ContDiff ℝ ∞ fun g ↦ p.update (φ g) (w g):=by
  apply hφ.add
  rw [contDiff_clm_apply_iff]
  intro y
  exact (hw.sub (contDiff_clm_apply_iff.mp hφ p.v)).const_smul _
lemma continuous_update [FiniteDimensional ℝ E] (p:DualPair E) {X:Type*} [TopologicalSpace X]
    {φ:X→ E→L[ℝ] F} (hφ:Continuous φ) {w:X→ F} (hw:Continuous w):
    Continuous fun g ↦ p.update (φ g) (w g):=by
  apply hφ.add
  rw [continuous_clm_apply]
  intro y
  exact (hw.sub (continuous_clm_apply.mp hφ p.v)).const_smul _
end DualPair
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F:Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F]
public def Module.Basis.dualPair [FiniteDimensional ℝ E] {ι:Type*} [Fintype ι] [DecidableEq ι]
    (e:Basis ι ℝ E) (i:ι):DualPair E where
  π:=LinearMap.toContinuousLinearMap (e.dualBasis i)
  v:=e i
  pairing:=by simp
end
section
open Set Function Real Filter
open scoped unitInterval Topology ContDiff
variable (E:Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  (F:Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (P:Type*) [NormedAddCommGroup P] [NormedSpace ℝ P]
public abbrev OneJet:=
  E × F × (E→L[ℝ] F)
public instance:MetricSpace (OneJet E F):=inferInstanceAs (MetricSpace (E × F × (E→L[ℝ] F)))
public structure JetSec where
  f:E→ F
  f_diff:ContDiff ℝ ∞ f
  φ:E→ E→L[ℝ] F
  φ_diff:ContDiff ℝ ∞ φ
lemma JetSec.ext {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {𝓕 𝓖:JetSec E F} (hf:𝓕.f=𝓖.f) (hφ:𝓕.φ=𝓖.φ):𝓕=𝓖:=by
  cases 𝓕; cases 𝓖; simp_all
lemma JetSec.ext_iff {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {𝓕 𝓖:JetSec E F}:𝓕=𝓖↔𝓕.f=𝓖.f∧𝓕.φ=𝓖.φ:=
  ⟨fun h=>h ▸ ⟨rfl,rfl⟩,fun ⟨hf,hφ⟩=>JetSec.ext hf hφ⟩
namespace JetSec
variable {E F}
public instance:FunLike (JetSec E F) E (F × (E→L[ℝ] F)) where
  coe 𝓕:=fun x ↦ (𝓕.f x,𝓕.φ x)
  coe_injective:=by
    rintro ⟨⟩ ⟨⟩ h; congr
    exacts [congr_arg (Prod.fst ∘ ·) h,congr_arg (Prod.snd ∘ ·) h]
@[simp]
lemma mk_apply (f:E→ F) (f_diff φ φ_diff) (x:E):mk f f_diff φ φ_diff x=(f x,φ x):=rfl
lemma eq_iff {𝓕 𝓕':JetSec E F} {x:E}:𝓕 x=𝓕' x↔𝓕.f x=𝓕'.f x∧𝓕.φ x=𝓕'.φ x:=
  Prod.ext_iff
lemma coe_apply (𝓕:JetSec E F) (x:E):𝓕 x=(𝓕.f x,𝓕.φ x):=
  rfl
lemma ext' {𝓕 𝓕':JetSec E F} (h: ∀ x,𝓕 x=𝓕' x):𝓕=𝓕':=
  DFunLike.ext _ _ h
public def IsHolonomicAt (𝓕:JetSec E F) (x:E):Prop:=
  fderiv ℝ 𝓕.f x=𝓕.φ x
lemma IsHolonomicAt.congr {𝓕 𝓕':JetSec E F} {x} (h:IsHolonomicAt 𝓕 x) (h':𝓕=ᶠ[𝓝 x] 𝓕'):
    IsHolonomicAt 𝓕' x:=by
  have h'':𝓕.f=ᶠ[𝓝 x] 𝓕'.f:=by
    apply h'.mono
    simp_rw [eq_iff]
    tauto
  unfold JetSec.IsHolonomicAt
  rwa [h''.symm.fderiv_eq,← (eq_iff.mp h'.self_of_nhds).2]
public def IsPartHolonomicAt (𝓕:JetSec E F) (E':Submodule ℝ E) (x:E):=
  ∀ v∈ E',fderiv ℝ 𝓕.f x v=𝓕.φ x v
lemma _root_.Filter.Eventually.isPartHolonomicAt_congr {𝓕 𝓕':JetSec E F} {s:Set E}
    (h: ∀ᶠ x in 𝓝ˢ (s),𝓕 x=𝓕' x) (E':Submodule ℝ E):
    ∀ᶠ x in 𝓝ˢ (s),𝓕.IsPartHolonomicAt E' x↔𝓕'.IsPartHolonomicAt E' x:=by
  apply h.eventually_nhdsSet.mono
  intro x hx
  have hf:𝓕.f=ᶠ[𝓝 x] 𝓕'.f:=by
    apply hx.mono
    simp_rw [eq_iff]
    tauto
  unfold JetSec.IsPartHolonomicAt
  rw [hf.fderiv_eq,(eq_iff.mp hx.self_of_nhds).2]
lemma IsPartHolonomicAt.sup (𝓕:JetSec E F) {E' E'':Submodule ℝ E} {x:E}
    (h':𝓕.IsPartHolonomicAt E' x) (h'':𝓕.IsPartHolonomicAt E'' x):
    𝓕.IsPartHolonomicAt (E' ⊔ E'') x:=LinearMap.eqOn_sup h' h''
lemma isPartHolonomicAt_top {𝓕:JetSec E F} {x:E}:
    IsPartHolonomicAt 𝓕 ⊤ x↔IsHolonomicAt 𝓕 x:=by
  simp only [IsPartHolonomicAt,Submodule.mem_top,forall_true_left,IsHolonomicAt]
  simp only [← funext_iff,DFunLike.ext_iff]
@[simp]
lemma isPartHolonomicAt_bot (𝓕:JetSec E F):IsPartHolonomicAt 𝓕 ⊥ =fun _ ↦ True:=by
  ext x
  simp only [IsPartHolonomicAt,Submodule.mem_bot,forall_eq,map_zero]
end JetSec
section HtpyJetSec
public structure FamilyJetSec where
  f:P→ E→ F
  f_diff:ContDiff ℝ ∞ ↿f
  φ:P→ E→ E→L[ℝ] F
  φ_diff:ContDiff ℝ ∞ ↿φ
lemma FamilyJetSec.ext {E F P:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P]
    {𝓕 𝓖:FamilyJetSec E F P} (hf:𝓕.f=𝓖.f) (hφ:𝓕.φ=𝓖.φ):𝓕=𝓖:=by
  cases 𝓕; cases 𝓖; simp_all
public abbrev HtpyJetSec:=
  FamilyJetSec E F ℝ
variable {E F P}
namespace FamilyJetSec
public instance:FunLike (FamilyJetSec E F P) P (JetSec E F) where
  coe S t:=
    { f:=S.f t
      f_diff:=S.f_diff.comp (contDiff_const.prodMk contDiff_id)
      φ:=S.φ t
      φ_diff:=S.φ_diff.comp (contDiff_const.prodMk contDiff_id) }
  coe_injective:=by
    rintro ⟨⟩ ⟨⟩ h
    simp only [funext_iff,DFunLike.ext_iff,JetSec.mk_apply,Prod.ext_iff] at h
    congr <;> ext <;> simp [h]
@[simp] theorem mk_apply_apply (f:P→ E→ F) (f_diff φ φ_diff t x):
    mk f f_diff φ φ_diff t x=(f t x,φ t x):=
  rfl
@[simp] theorem mk_apply_f (f:P→ E→ F) (f_diff φ φ_diff t):
    (mk f f_diff φ φ_diff t).f=f t:=
  rfl
@[simp] theorem mk_apply_φ (f:P→ E→ F) (f_diff φ φ_diff t):
    (mk f f_diff φ φ_diff t).φ=φ t:=
  rfl
lemma contDiff_f (𝓕:FamilyJetSec E F P) {n:ℕ∞}:ContDiff ℝ n ↿𝓕.f:=
  𝓕.f_diff.of_le (by simp)
lemma contDiff_φ (𝓕:FamilyJetSec E F P) {n:ℕ∞}:ContDiff ℝ n ↿𝓕.φ:=
  𝓕.φ_diff.of_le (by simp)
end FamilyJetSec
public def JetSec.constHtpy (𝓕:JetSec E F):HtpyJetSec E F where
  f _:=𝓕.f
  f_diff:=𝓕.f_diff.snd'
  φ _:=𝓕.φ
  φ_diff:=𝓕.φ_diff.snd'
@[simp]
lemma JetSec.constHtpy_apply (𝓕:JetSec E F): ∀ t,𝓕.constHtpy t=𝓕:=fun t ↦ by
  exact JetSec.ext rfl rfl
public def smoothStep:ℝ→ ℝ:=fun t ↦ smoothTransition (2 * t - 1 / 2)
lemma smoothStep.smooth:ContDiff ℝ ∞ smoothStep:=
  smoothTransition.contDiff.comp <| (contDiff_id.const_smul (2:ℝ)).sub contDiff_const
@[simp]
lemma smoothStep.zero:smoothStep 0=0:=by
  apply smoothTransition.zero_of_nonpos
  norm_num
@[simp]
lemma smoothStep.one:smoothStep 1=1:=by
  apply smoothTransition.one_of_one_le
  norm_num
lemma smoothStep.mem (t:ℝ):smoothStep t∈ I:=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩
lemma smoothStep.abs_le (t:ℝ): |smoothStep t| ≤ 1:=
  _root_.abs_le.mpr ⟨by linarith [(smoothStep.mem t).1],by apply smoothTransition.le_one _⟩
lemma smoothStep.of_lt {t:ℝ} (h:t < 1 / 4):smoothStep t=0:=by
  apply smoothTransition.zero_of_nonpos
  linarith
lemma smoothStep.pos_of_gt {t:ℝ} (h:1 / 4 < t):0 < smoothStep t:=by
  apply smoothTransition.pos_of_pos
  linarith
lemma smoothStep.of_gt {t:ℝ} (h:3 / 4 < t):smoothStep t=1:=by
  apply smoothTransition.one_of_one_le
  linarith
lemma htpy_jet_sec_comp_aux {f g:ℝ→ E→ F} (hf:ContDiff ℝ ∞ ↿f) (hg:ContDiff ℝ ∞ ↿g) (hfg:f 1=g 0):
    ContDiff ℝ ∞ ↿(fun t x ↦ if t≤ 1 / 2 then f (smoothStep <| 2 * t) x
      else g (smoothStep <| 2 * t - 1) x:ℝ→ E→ F):=by
  have s₁:ContDiff ℝ ∞ (fun p ↦ (smoothStep (2 * p.1),p.2):ℝ × E→ ℝ × E):=
    (smoothStep.smooth.comp (contDiff_const.mul contDiff_id)).prodMap contDiff_id
  replace hf:=hf.comp s₁
  have s₂:ContDiff ℝ ∞ (fun p ↦ (smoothStep <| 2 * p.1 - 1,p.2):ℝ × E→ ℝ × E):=
    (smoothStep.smooth.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).prodMap
      contDiff_id
  replace hg:=hg.comp s₂
  rw [contDiff_iff_contDiffAt] at *
  rintro ⟨t₀,x₀⟩
  rcases lt_trichotomy t₀ (1 / 2) with (ht | rfl | ht)
  · apply (hf (t₀,x₀)).congr_of_eventuallyEq
    have:(Iio (1 / 2):Set ℝ) ×ˢ univ∈ 𝓝 (t₀,x₀):=
      prod_mem_nhds_iff.mpr ⟨Iio_mem_nhds ht,univ_mem⟩
    filter_upwards [this] with p hp
    obtain ⟨t,x⟩:=p
    replace hp:t < 1 / 2:=(prodMk_mem_set_prod_eq.mp hp).1
    change ite (t≤ 1 / 2) (f (smoothStep (2 * t)) x) (g (smoothStep (2 * t - 1)) x)=_
    rw [if_pos hp.le]
    rfl
  · apply (hf (1 / 2,x₀)).congr_of_eventuallyEq
    have:(Ioo (3 / 8) (5 / 8):Set ℝ) ×ˢ univ∈ 𝓝 (1 / (2:ℝ),x₀):=by
      refine prod_mem_nhds_iff.mpr ⟨Ioo_mem_nhds ?_ ?_,univ_mem⟩ <;> norm_num
    filter_upwards [this] with p hp
    obtain ⟨t,x⟩:=p
    obtain ⟨lt_t,t_lt⟩:=(prodMk_mem_set_prod_eq.mp hp).1
    change ite (t≤ 1 / 2) (f (smoothStep (2 * t)) x) (g (smoothStep (2 * t - 1)) x)=_
    split_ifs
    · rfl
    · change g _ x=f (smoothStep <| 2 * t) x
      apply congr_fun
      rw [show smoothStep (2 * t - 1)=0 by apply smoothStep.of_lt; linarith,
        show smoothStep (2 * t)=1 by apply smoothStep.of_gt; linarith,hfg]
  · apply (hg (t₀,x₀)).congr_of_eventuallyEq
    have:(Ioi (1 / 2):Set ℝ) ×ˢ univ∈ 𝓝 (t₀,x₀):=
      prod_mem_nhds_iff.mpr ⟨Ioi_mem_nhds ht,univ_mem⟩
    filter_upwards [this] with p hp
    obtain ⟨t,x⟩:=p
    replace hp: ¬t≤ 1 / 2:=by push Not; exact (prodMk_mem_set_prod_eq.mp hp).1
    change ite (t≤ 1 / 2) (f (smoothStep (2 * t)) x) (g (smoothStep (2 * t - 1)) x)=_
    rw [if_neg hp]
    rfl
public def HtpyJetSec.comp (𝓕 𝓖:HtpyJetSec E F) (h:𝓕 1=𝓖 0):HtpyJetSec E F where
  f t x:=if t≤ 1 / 2 then 𝓕.f (smoothStep <| 2 * t) x else 𝓖.f (smoothStep <| 2 * t - 1) x
  f_diff:=htpy_jet_sec_comp_aux 𝓕.f_diff 𝓖.f_diff (show (𝓕 1).f=(𝓖 0).f by rw [h])
  φ t x:=if t≤ 1 / 2 then 𝓕.φ (smoothStep <| 2 * t) x else 𝓖.φ (smoothStep <| 2 * t - 1) x
  φ_diff:=htpy_jet_sec_comp_aux 𝓕.φ_diff 𝓖.φ_diff (show (𝓕 1).φ=(𝓖 0).φ by rw [h])
@[simp]
lemma HtpyJetSec.comp_of_le (𝓕 𝓖:HtpyJetSec E F) (h) {t:ℝ} (ht:t≤ 1 / 2):
    𝓕.comp 𝓖 h t=𝓕 (smoothStep <| 2 * t):=by
  exact JetSec.ext (funext fun x=>if_pos ht) (funext fun x=>if_pos ht)
lemma HtpyJetSec.comp_le_0 (𝓕 𝓖:HtpyJetSec E F) (h):
    ∀ᶠ t in 𝓝ˢ (Iic 0),𝓕.comp 𝓖 h t=𝓕 0:=by
  have:Iio (1 / 8:ℝ)∈ 𝓝ˢ (Iic (0:ℝ)):=
    mem_nhdsSet_iff_forall.mpr fun (x:ℝ) (hx:x≤ 0) ↦ Iio_mem_nhds <| by linarith
  apply mem_of_superset this
  rintro t (ht:t < 1 / 8)
  have ht':t≤ 1 / 2:=by linarith
  change 𝓕.comp 𝓖 h t=𝓕 0
  rw [HtpyJetSec.comp_of_le _ _ h ht']
  have ht'':2 * t < 1 / 4:=by linarith
  rw [smoothStep.of_lt ht'']
lemma HtpyJetSec.comp_0 (𝓕 𝓖:HtpyJetSec E F) (h):𝓕.comp 𝓖 h 0=𝓕 0:=
  (𝓕.comp_le_0 𝓖 h).self_of_nhdsSet 0 self_mem_Iic
@[simp]
lemma HtpyJetSec.comp_of_not_le (𝓕 𝓖:HtpyJetSec E F) (h) {t:ℝ} (ht: ¬t≤ 1 / 2):
    𝓕.comp 𝓖 h t=𝓖 (smoothStep <| 2 * t - 1):=by
  rw [one_div] at ht
  exact JetSec.ext (funext fun x=>by dsimp [HtpyJetSec.comp]; rw [one_div] at *; exact if_neg ht) (funext fun x=>by dsimp [HtpyJetSec.comp]; rw [one_div] at *; exact if_neg ht)
lemma HtpyJetSec.comp_ge_1 (𝓕 𝓖:HtpyJetSec E F) (h): ∀ᶠ t in 𝓝ˢ (Ici 1),𝓕.comp 𝓖 h t=𝓖 1:=by
  have:Ioi (7 / 8:ℝ)∈ 𝓝ˢ (Ici (1:ℝ)):=
    mem_nhdsSet_iff_forall.mpr fun (x:ℝ) (hx:1≤ x) ↦ Ioi_mem_nhds <| by linarith
  apply mem_of_superset this
  rintro t (ht:7 / 8 < t)
  have ht': ¬t≤ 1 / 2:=by linarith
  change 𝓕.comp 𝓖 h t=𝓖 1
  rw [HtpyJetSec.comp_of_not_le _ _ h ht']
  have ht'':3 / 4 < 2 * t - 1:=by linarith
  rw [smoothStep.of_gt ht'']
@[simp]
lemma HtpyJetSec.comp_1 (𝓕 𝓖:HtpyJetSec E F) (h):𝓕.comp 𝓖 h 1=𝓖 1:=
  (𝓕.comp_ge_1 𝓖 h).self_of_nhdsSet 1 self_mem_Iic
end HtpyJetSec
end
section
open Set Function Real Filter
open scoped unitInterval Topology
variable (E:Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  (F:Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (P:Type*) [NormedAddCommGroup P] [NormedSpace ℝ P]
public abbrev RelLoc:=
  Set (OneJet E F)
public instance:Membership (E × F × (E→L[ℝ] F)) (RelLoc E F):=by delta RelLoc; infer_instance
variable {E F}
public def JetSec.IsFormalSol (𝓕:JetSec E F) (R:RelLoc E F):Prop:=
  ∀ x,(x,𝓕.f x,𝓕.φ x)∈ R
namespace RelLoc
public structure FormalSol (R:RelLoc E F) extends JetSec E F where
  is_sol: ∀ x,(x,f x,φ x)∈ R
lemma FormalSol.ext {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {R:RelLoc E F}
    {𝓕 𝓖:FormalSol R} (h:𝓕.toJetSec=𝓖.toJetSec):𝓕=𝓖:=by
  cases 𝓕; cases 𝓖; simp_all
public instance (R:RelLoc E F):CoeOut (FormalSol R) (JetSec E F):=
  ⟨FormalSol.toJetSec⟩
@[simp]
lemma FormalSol.toJetSec_eq_coe {R:RelLoc E F} (𝓕:FormalSol R):
    𝓕.toJetSec=(𝓕:JetSec E F):=
  rfl
@[simp]
lemma FormalSol.coeIsFormalSol {R:RelLoc E F} (𝓕:FormalSol R):
    (𝓕:JetSec E F).IsFormalSol R:=
  𝓕.is_sol
public def _root_.JetSec.IsFormalSol.formalSol {𝓕:JetSec E F} {R:RelLoc E F} (h:𝓕.IsFormalSol R):
    FormalSol R:=
  { 𝓕 with is_sol:=h }
public instance (R:RelLoc E F):FunLike (FormalSol R) E (F × (E→L[ℝ] F)):=
  ⟨fun 𝓕 x ↦ (𝓕.f x,𝓕.φ x),
  by
     intros 𝓕 𝓕' h
     exact FormalSol.ext (JetSec.ext (funext fun x=>(Prod.mk_inj.mp (congrFun h x)).1) (funext fun x=>(Prod.mk_inj.mp (congrFun h x)).2))⟩
@[simp]
lemma FormalSol.coe_apply {R:RelLoc E F} (𝓕:FormalSol R) (x:E):(𝓕:JetSec E F) x=𝓕 x:=
  rfl
variable {R:RelLoc E F}
lemma FormalSol.eq_iff {𝓕 𝓕':FormalSol R} {x:E}:
    𝓕 x=𝓕' x↔𝓕.f x=𝓕'.f x∧𝓕.φ x=𝓕'.φ x:=
  JetSec.eq_iff
public def FormalSol.IsHolonomicAt (𝓕:FormalSol R) (x:E):Prop:=
  fderiv ℝ 𝓕.f x=𝓕.φ x
lemma FormalSol.isHolonomicAt_congr (𝓕 𝓕':FormalSol R) {s:Set E}
    (h: ∀ᶠ x in 𝓝ˢ (s),𝓕 x=𝓕' x): ∀ᶠ x in 𝓝ˢ (s),𝓕.IsHolonomicAt x↔𝓕'.IsHolonomicAt x:=by
  apply h.eventually_nhdsSet.mono
  intro x hx
  have hf:𝓕.f=ᶠ[𝓝 x] 𝓕'.f:=by
    apply hx.mono
    simp_rw [RelLoc.FormalSol.eq_iff]
    tauto
  unfold RelLoc.FormalSol.IsHolonomicAt
  rw [hf.fderiv_eq,(RelLoc.FormalSol.eq_iff.mp hx.self_of_nhds).2]
public structure FamilyFormalSol (R:RelLoc E F) extends FamilyJetSec E F P where
  is_sol: ∀ t x,(x,f t x,φ t x)∈ R
lemma _root_.RelLoc.FamilyFormalSol.ext {E F P:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P] {R:RelLoc E F}
    {𝓕 𝓖:RelLoc.FamilyFormalSol R (P:=P)} (h:𝓕.toFamilyJetSec=𝓖.toFamilyJetSec):𝓕=𝓖:=by
  cases 𝓕; cases 𝓖; simp_all
public abbrev HtpyFormalSol (R:RelLoc E F):=
  R.FamilyFormalSol ℝ
public abbrev HtpyFormalSol.toHtpyJetSec {R:RelLoc E F} (𝓕:R.HtpyFormalSol):HtpyJetSec E F:=
  𝓕.toFamilyJetSec
open RelLoc
public instance (R:RelLoc E F):FunLike (FamilyFormalSol P R) P (JetSec E F):=
  ⟨fun S ↦ S.toFamilyJetSec,by
      intros S S' h
      exact FamilyFormalSol.ext (FamilyJetSec.ext (funext fun p=>(JetSec.ext_iff.1 (congrFun h p)).1) (funext fun p=>(JetSec.ext_iff.1 (congrFun h p)).2))⟩
end RelLoc
end
section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {X:Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable {R:RelLoc E F}
open Set
namespace RelLoc
public def slice (R:RelLoc E F) (p:DualPair E) (θ:E × F × (E→L[ℝ] F)):Set F:=
  {w | (θ.1,θ.2.1,p.update θ.2.2 w)∈ R}
lemma mem_slice (R:RelLoc E F) {p:DualPair E} {θ:E × F × (E→L[ℝ] F)} {w:F}:
    w∈ R.slice p θ↔(θ.1,θ.2.1,p.update θ.2.2 w)∈ R:=
  Iff.rfl
public def IsAmple (R:RelLoc E F):Prop:=
  ∀ (p:DualPair E) (θ:E × F × (E→L[ℝ] F)),AmpleSet (R.slice p θ)
lemma IsAmple.mem_hull (h:IsAmple R) {θ:E × F × (E→L[ℝ] F)} (hθ:θ∈ R) (v:F) (p):
    v∈ convexHull ℝ (connectedComponentIn (R.slice p θ) (θ.2.2 p.v)):=by
  rw [h p θ (θ.2.2 p.v)]
  · exact mem_univ _
  rw [mem_slice,p.update_self]
  exact hθ
lemma slice_update {θ:E × F × (E→L[ℝ] F)} {p:DualPair E} (x:F):
    R.slice p (θ.1,θ.2.1,p.update θ.2.2 x)=R.slice p θ:=by
  ext1 w
  dsimp [slice]
  rw [p.update_update]
lemma isAmple_iff:
    R.IsAmple↔ ∀ ⦃θ:OneJet E F⦄ (p:DualPair E),θ∈ R→ AmpleSet (R.slice p θ):=by
  refine ⟨fun h θ p _ ↦ h p θ,fun h p θ w hw ↦ ?_⟩
  dsimp [slice] at hw
  have:=h p hw
  rw [slice_update] at this
  exact this w hw
open scoped Pointwise
lemma slice_of_ker_eq_ker {θ:OneJet E F} {p p':DualPair E} (hpp':p.π=p'.π):
    R.slice p θ=θ.2.2 (p.v - p'.v) +ᵥ R.slice p' θ:=by
  rcases θ with ⟨x,y,φ⟩
  have key: ∀ w,p'.update φ w=p.update φ (w + φ (p.v - p'.v)):=fun w ↦ by
    simp only [DualPair.update,hpp',map_sub,add_right_inj]
    congr 2
    abel
  ext w
  simp only [slice,mem_ofPred_eq,map_sub,vadd_eq_add,mem_vadd_set_iff_neg_vadd_mem,key]
  have: -(φ p.v - φ p'.v) + w + (φ p.v - φ p'.v)=w:=by abel
  rw [this]
lemma ample_slice_of_ample_slice {θ:OneJet E F} {p p':DualPair E} (hpp':p.π=p'.π)
    (h:AmpleSet (R.slice p θ)):AmpleSet (R.slice p' θ):=by
  rw [slice_of_ker_eq_ker hpp'.symm]
  exact h.vadd
lemma ample_slice_of_forall (R:RelLoc E F) {x y φ} (p:DualPair E)
    (h: ∀ w,(x,y,p.update φ w)∈ R):AmpleSet (R.slice p (x,y,φ)):=by
  rw [show R.slice p (x,y,φ)=univ from eq_univ_of_forall h]
  exact ampleSet_univ
end RelLoc
open RelLoc
namespace JetSec
public def sliceAt (𝓕:JetSec E F) (R:RelLoc E F) (p:DualPair E) (x:E):Set F:=
  R.slice p (x,𝓕.f x,𝓕.φ x)
public def IsShortAt (𝓕:JetSec E F) (R:RelLoc E F) (p:DualPair E) (x:E):Prop:=
  fderiv ℝ 𝓕.f x p.v∈ convexHull ℝ (connectedComponentIn (𝓕.sliceAt R p x) <| 𝓕.φ x p.v)
end JetSec
namespace RelLoc.FormalSol
public def sliceAt (𝓕:FormalSol R) (p:DualPair E) (x:E):Set F:=
  R.slice p (x,𝓕.f x,𝓕.φ x)
public def IsShortAt (𝓕:FormalSol R) (p:DualPair E) (x:E):Prop:=
  fderiv ℝ 𝓕.f x p.v∈ convexHull ℝ (connectedComponentIn (𝓕.sliceAt p x) <| 𝓕.φ x p.v)
end RelLoc.FormalSol
lemma RelLoc.IsAmple.isShortAt (hR:IsAmple R) (𝓕:FormalSol R) (p:DualPair E) (x:E):
    𝓕.IsShortAt p x:=
  hR.mem_hull (𝓕.is_sol x) _ p
end
section
open Set Function Filter TopologicalSpace
open scoped unitInterval Topology uniformity
section Maps
variable {α β:Type*} {f:α→ β} {g:β→ α}
variable [TopologicalSpace α] [TopologicalSpace β]
lemma Function.LeftInverse.isOpenMap {f:α→ β} {g:β→ α} (hfg:LeftInverse g f)
    (hf:IsOpen (range f)) (hg:ContinuousOn g (range f)):IsOpenMap f:=fun U hU ↦ by
  rw [hfg.image_eq]; exact hg.isOpen_inter_preimage hf hU
end Maps
section
lemma Filter.Eventually.closed_neighborhood {α} [TopologicalSpace α] [NormalSpace α] {C:Set α}
    {P:α→ Prop} (hP: ∀ᶠ x in 𝓝ˢ C,P x) (hC:IsClosed C):
    ∃ C'∈ 𝓝ˢ C,IsClosed C'∧ ∀ᶠ x in 𝓝ˢ C',P x:=by
  obtain ⟨O,hO,hCO,hPO⟩:=mem_nhdsSet_iff_exists.mp hP
  obtain ⟨U,hU,hCU,hUO⟩:=normal_exists_closure_subset hC hO hCO
  exact ⟨closure U,mem_of_superset (hU.mem_nhdsSet.mpr hCU) subset_closure,isClosed_closure,
    eventually_of_mem (hO.mem_nhdsSet.mpr hUO) hPO⟩
end
section
lemma support_norm {α E:Type*} [NormedAddCommGroup E] (f:α→ E):
    (support fun a ↦ ‖f a‖)=support f:=
  Function.support_comp_eq norm norm_eq_zero f
lemma hasCompactMulSupport_of_subset {α β:Type*} [TopologicalSpace α] [T2Space α] [One β]
    {f:α→ β} {K:Set α} (hK:IsCompact K) (hf:mulSupport f ⊆ K):HasCompactMulSupport f:=
  hK.of_isClosed_subset (isClosed_mulTSupport f) (closure_minimal hf hK.isClosed)
lemma periodic_const {α β:Type*} [Add α] {a:α} {b:β}:Periodic (fun _ ↦ b) a:=fun _ ↦
  rfl
end
section
public instance:VAdd ℤ ℝ:=
  ⟨fun n x ↦ (n:ℝ) + x⟩
public instance:ProperlyDiscontinuousVAdd ℤ ℝ:=
  ⟨fun {K L} hK hL ↦ by
    rcases eq_empty_or_nonempty K with (rfl | hK') <;>
        rcases eq_empty_or_nonempty L with (rfl | hL') <;>
      try simp only [image_empty,inter_self,ofPred_false,finite_empty,empty_inter,inter_empty,
        Set.not_nonempty_empty,image_inter_nonempty_iff]
    have hSK:=(hK.isLUB_sSup hK').1
    have hIK:=(hK.isGLB_sInf hK').1
    have hSL:=(hL.isLUB_sSup hL').1
    have hIL:=(hL.isGLB_sInf hL').1
    apply (finite_Icc ⌈sInf L - sSup K⌉ ⌊sSup L - sInf K⌋).subset
    intro n ⟨x,hk,hnk⟩
    replace hnk:(n:ℝ) + x∈ L:=hnk
    constructor
    · rw [Int.ceil_le]
      linarith [hIL hnk,hSK hk]
    · rw [Int.le_floor]
      linarith [hSL hnk,hIK hk]⟩
end
section Fract
open Int
lemma Ioo_floor_mem_nhds {x:ℝ} (h:x ∉ range (Int.cast:ℤ→ ℝ)):Ioo (⌊x⌋ :ℝ) (⌊x⌋ + 1:ℝ)∈ 𝓝 x:=
  Ioo_mem_nhds (lt_of_le_of_ne (floor_le x) (fun he=>h ⟨⌊x⌋,he⟩)) (lt_floor_add_one x)
lemma loc_constant_floor {x:ℝ} (h:x ∉ range (Int.cast:ℤ→ ℝ)):floor=ᶠ[𝓝 x] fun _ ↦ ⌊x⌋ :=by
  filter_upwards [Ioo_floor_mem_nhds h]
  intro y hy
  rw [floor_eq_on_Ico]
  exact mem_Ico_of_Ioo hy
lemma fract_eventuallyEq {x:ℝ} (h:fract x≠ 0):fract=ᶠ[𝓝 x] fun x' ↦ x' - floor x:=by
  rw [Int.fract_ne_zero_iff] at h
  exact EventuallyEq.rfl.sub ((loc_constant_floor h).fun_comp _)
lemma Ioo_inter_Iio {α:Type*} [LinearOrder α] {a b c:α}:
    Ioo a b ∩ Iio c=Ioo a (min b c):=by ext; simp [and_assoc]
lemma fract_lt {x y:ℝ} {n:ℤ} (h1:(n:ℝ)≤ x) (h2:x < n + y):fract x < y:=by
  obtain (hy | hy):=le_total y 1
  · rw [← fract_sub_intCast x n,fract_eq_self.mpr]
    · linarith
    · constructor <;> linarith
  · exact (fract_lt_one x).trans_le hy
lemma one_sub_lt_fract {x y:ℝ} {n:ℤ} (hy:y≤ 1) (h1:(n:ℝ) - y < x) (h2:x < n):
    1 - y < fract x:=by
  have I₁:1 - y < x - (n - 1):=by linarith
  have I₂:x - (n - 1) < 1:=by linarith
  norm_cast at I₁ I₂
  rw [← fract_sub_intCast x (n - 1),fract_eq_self.mpr]
  · exact I₁
  · constructor <;> linarith
lemma IsOpen.preimage_fract' {s:Set ℝ} (hs:IsOpen s) (h2s:0∈ s→ s∈ 𝓝[<] (1:ℝ)):
    IsOpen (fract ⁻¹' s):=by
  rw [isOpen_iff_mem_nhds]
  rintro x (hx:fract x∈ s)
  rcases eq_or_ne (fract x) 0 with (hx' | hx')
  · have H:(0:ℝ)∈ s:=by rwa [hx'] at hx
    specialize h2s H
    rcases Int.fract_eq_zero_iff.mp hx' with ⟨n,rfl⟩; clear hx hx'
    have s_mem_0:=hs.mem_nhds H
    rcases(nhds_basis_zero_abs_lt ℝ).mem_iff.mp s_mem_0 with ⟨δ,δ_pos,hδ⟩
    rcases(nhdsWithin_hasBasis (nhds_basis_Ioo_pos (1:ℝ)) _).mem_iff.mp h2s with ⟨ε,ε_pos,hε⟩
    rw [Set.Ioo_inter_Iio,min_eq_right (le_add_of_nonneg_right ε_pos.le)] at hε
    set ε':=min ε (1 / 2)
    have ε'_pos:0 < ε':=lt_min ε_pos (by norm_num:(0:ℝ) < 1 / 2)
    have hε':Ioo (1 - ε') 1 ⊆ s:=by
      apply Subset.trans _ hε
      apply Ioo_subset_Ioo_left
      linarith [min_le_left ε (1 / 2)]
    have mem:Ioo ((n:ℝ) - ε') (n + δ)∈ 𝓝 (n:ℝ):=by apply Ioo_mem_nhds <;> linarith
    apply mem_of_superset mem
    rintro x ⟨hx,hx'⟩
    obtain (hx'' | hx''):=le_or_gt (n:ℝ) x
    · apply hδ
      rw [mem_ofPred_eq,abs_eq_self.mpr (fract_nonneg x)]
      exact fract_lt hx'' hx'
    · apply hε'
      exact ⟨one_sub_lt_fract (by linarith [min_le_right ε (1 / 2)]) (by linarith) hx'',
        fract_lt_one x⟩
  · rw [Int.fract_ne_zero_iff] at hx'
    have H:Ico (⌊x⌋ :ℝ) (⌊x⌋ + 1)∈ 𝓝 x:=
      mem_of_superset (Ioo_floor_mem_nhds hx') Ioo_subset_Ico_self
    exact (continuousOn_fract ⌊x⌋).continuousAt H (hs.mem_nhds hx)
lemma IsOpen.preimage_fract {s:Set ℝ} (hs:IsOpen s) (h2s:(0:ℝ)∈ s→ (1:ℝ)∈ s):
    IsOpen (fract ⁻¹' s):=
  hs.preimage_fract' fun h ↦ nhdsWithin_le_nhds <| hs.mem_nhds (h2s h)
lemma IsClosed.preimage_fract {s:Set ℝ} (hs:IsClosed s)
    (h2s:sᶜ ∉ 𝓝[<] (1:ℝ)→ (0:ℝ)∈ s):IsClosed (fract ⁻¹' s):=
  isOpen_compl_iff.mp <| hs.isOpen_compl.preimage_fract' fun h ↦ by_contra fun h' ↦ h <| h2s h'
lemma fract_preimage_mem_nhds {s:Set ℝ} {x:ℝ} (h1:s∈ 𝓝 (fract x))
    (h2:fract x=0→ s∈ 𝓝 (1:ℝ)):fract ⁻¹' s∈ 𝓝 x:=by
  by_cases hx:fract x=0
  · obtain ⟨u,hus,hu,hxu⟩:=mem_nhds_iff.mp h1
    obtain ⟨v,hvs,hv,h1v⟩:=mem_nhds_iff.mp (h2 hx)
    rw [mem_nhds_iff]
    exact ⟨fract ⁻¹' (u ∪ v),preimage_mono (union_subset hus hvs),
      (hu.union hv).preimage_fract fun _ ↦ subset_union_right h1v,subset_union_left hxu⟩
  · exact (continuousAt_fract (sub_ne_zero.1 hx)).preimage_mem_nhds h1
end Fract
section
variable {α β γ δ ι:Type*} [TopologicalSpace α] [TopologicalSpace β] {x:α}
open scoped Classical in
lemma isOpen_slice_of_isOpen_over {Ω:Set (α × β)} {x₀:α}
    (hΩ_op: ∃ U∈ 𝓝 x₀,IsOpen (Ω ∩ Prod.fst ⁻¹' U)):IsOpen (Prod.mk x₀ ⁻¹' Ω):=by
  rcases hΩ_op with ⟨U,hU,hU_op⟩; convert hU_op.preimage (Continuous.prodMk_right x₀) using 1
  simp_rw [preimage_inter,preimage_preimage,preimage_const,mem_of_mem_nhds hU,if_pos,
    inter_univ]
end
section projI
variable {α β:Type*} [Semiring α] [LinearOrder α] [IsStrictOrderedRing α] {x c:α}
public def projI:α→ α:=fun x ↦ projIcc (0:α) 1 zero_le_one x
lemma projI_def:projI x=max 0 (min 1 x):=
  rfl
lemma projIcc_eq_projI:(projIcc (0:α) 1 zero_le_one x:α)=projI x:=
  rfl
lemma projI_of_le_zero (hx:x≤ 0):projI x=0:=
  congr_arg Subtype.val <| projIcc_of_le_left _ hx
@[simp]
lemma projI_zero:projI (0:α)=0:=
  congr_arg Subtype.val <| projIcc_left _
lemma projI_of_one_le (hx:1≤ x):projI x=1:=
  congr_arg Subtype.val <| projIcc_of_right_le _ hx
@[simp]
lemma projI_one:projI (1:α)=1:=
  congr_arg Subtype.val <| projIcc_right _
@[simp]
lemma projI_eq_zero:projI x=0↔x≤ 0:=by
  rw [← projIcc_eq_left (zero_lt_one' α),Subtype.ext_iff]; rfl
@[simp]
lemma projI_eq_one:projI x=1↔1≤ x:=by
  rw [← projIcc_eq_right (zero_lt_one' α),Subtype.ext_iff]; rfl
lemma projI_mem_Icc:projI x∈ Icc (0:α) 1:=
  (projIcc (0:α) 1 zero_le_one x).prop
lemma projI_eq_self:projI x=x↔x∈ Icc (0:α) 1:=
  ⟨fun h ↦ h ▸ projI_mem_Icc,fun h ↦ congr_arg Subtype.val <| projIcc_of_mem _ h⟩
@[simp]
lemma projI_projI:projI (projI x)=projI x:=
  projI_eq_self.mpr projI_mem_Icc
@[simp]
lemma projIcc_projI:projIcc (0:α) 1 zero_le_one (projI x)=projIcc 0 1 zero_le_one x:=
  projIcc_of_mem _ projI_mem_Icc
@[simp]
lemma range_projI:range projI=Icc 0 1:=by
  erw [range_comp,range_projIcc,image_univ,Subtype.range_coe]
lemma monotone_projI:Monotone (projI:α→ α):=
  monotone_projIcc _
lemma strictMonoOn_projI:StrictMonoOn projI (Icc (0:α) 1):=
  strictMonoOn_projIcc _
lemma projI_le_max:projI x≤ max 0 x:=
  max_le_max le_rfl <| min_le_right ..
lemma min_le_projI:min 1 x≤ projI x:=
  le_max_right ..
lemma projI_le_iff:projI x≤ c↔0≤ c∧(1≤ c ∨ x≤ c):=by
  simp_rw [projI_def,max_le_iff,min_le_iff]
@[simp]
lemma projI_eq_min:projI x=min 1 x↔0≤ x:=by
  simp_rw [projI_def,max_eq_right_iff,le_min_iff,zero_le_one,true_and]
lemma min_projI (h2:0≤ c):min c (projI x)=projI (min c x):=by
  obtain (h3 | h3):=le_total c x <;> simp [h2,h3,projI_le_iff,projI_eq_min.mpr]
  simp [projI_eq_min.mpr,h2.trans h3,min_left_comm c,h3]
lemma continuous_projI [TopologicalSpace α] [OrderTopology α]:Continuous (projI:α→ α):=
  continuous_projIcc.subtype_val
lemma projI_mapsto {s:Set α} (h0s:(0:α)∈ s)
    (h1s:(1:α)∈ s):MapsTo projI s s:=fun x hx ↦
  (le_total 1 x).elim (fun h2x ↦ by rwa [projI_eq_one.mpr h2x]) fun h2x ↦
    (le_total 0 x).elim (fun h3x ↦ by rwa [projI_eq_self.mpr ⟨h3x,h2x⟩]) fun h3x ↦ by
      rwa [projI_eq_zero.mpr h3x]
lemma truncate_projI_right {X:Type*} [TopologicalSpace X] {a b:X} (γ:Path a b) (t₀ t₁:ℝ)
    (s:I):γ.truncate t₀ (projI t₁) s=γ.truncate t₀ t₁ s:=by
  simp_rw [Path.truncate,Path.coe_mk_mk,Path.extend,IccExtend,Function.comp_def]
  rw [min_projI (s.prop.1.trans <| le_max_left _ _),ContinuousMap.coe_mk,projIcc_projI]
end projI
section
open Encodable Option
variable {α β γ:Type*} [TopologicalSpace α] [TopologicalSpace β]
lemma decode₂_locallyFinite {ι} [Encodable ι] {s:ι→ Set α} (hs:LocallyFinite s):
    LocallyFinite fun i ↦ (s <$> decode₂ ι i).getD ∅ :=fun x ↦ by
  obtain ⟨U,hxU,hU⟩:=hs x
  refine ⟨U,hxU,?_⟩
  have:
      encode ⁻¹' {i:ℕ | ((s <$> decode₂ ι i).getD ∅ ∩ U).Nonempty}=
      {i:ι | (s i ∩ U).Nonempty}:=by
    simp_rw [preimage_ofPred_eq,decode₂_encode,map_eq_map,map_some,getD_some]
  rw [← this] at hU
  refine finite_of_finite_preimage hU ?_
  intro n hn
  rw [← decode₂_ne_none_iff]
  intro h
  simp_rw [mem_ofPred_eq,h,map_eq_map,map_none,getD_none,empty_inter] at hn
  exact (not_nonempty_empty hn).elim
variable {X:Type*} [EMetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
lemma exists_locallyFinite_subcover_of_locally {C:Set X} (hC:IsClosed C) {P:Set X→ Prop}
    (hP:Antitone P) (h0:P ∅) (hX: ∀ x∈ C,∃ V∈ 𝓝 (x:X),P V):
    ∃ (K:ℕ→ Set X) (W:ℕ→ Set X),(∀ n,IsCompact (K n))∧(∀ n,IsOpen (W n))∧
      (∀ n,P (W n))∧(∀ n,K n ⊆ W n)∧LocallyFinite W∧C ⊆ ⋃ n,K n:=by
  choose V' hV' hPV' using SetCoe.forall'.mp hX
  choose V hV hVV' hcV using fun x:C ↦ LocallyCompactSpace.local_compact_nhds (↑x) (V' x) (hV' x)
  simp_rw [← mem_interior_iff_mem_nhds] at hV
  have:C ⊆ ⋃ x:C,interior (V x):=fun x hx ↦ by rw [mem_iUnion]; exact ⟨⟨x,hx⟩,hV _⟩
  obtain ⟨s,hs,hsW₂⟩:=isOpen_iUnion_countable (fun x ↦ interior (V x)) fun x ↦ isOpen_interior
  rw [← hsW₂,biUnion_eq_iUnion] at this; clear hsW₂
  obtain ⟨W,hW,hUW,hlW,hWV⟩:=
    precise_refinement_set hC (fun x:s ↦ interior (V x)) (fun x ↦ isOpen_interior) this
  obtain ⟨K,hCK,hK,hKW⟩:=
    exists_subset_iUnion_closed_subset hC (fun x:s ↦ hW x) (fun x _ ↦ hlW.point_finite x) hUW
  have:Encodable s:=hs.toEncodable
  let K':ℕ→ Set X:=fun n ↦ (K <$> decode₂ s n).getD ∅
  let W':ℕ→ Set X:=fun n ↦ (W <$> decode₂ s n).getD ∅
  refine ⟨K',W',?_,?_,?_,?_,?_,?_⟩
  · intro n; cases' h:decode₂ s n with i
    · simp_rw [K',h,map_eq_map,map_none,getD_none,isCompact_empty]
    · simp_rw [K',h,map_eq_map,map_some,getD_some]
      exact (hcV i).of_isClosed_subset (hK i) ((hKW i).trans <| (hWV i).trans interior_subset)
  · intro n; cases h:decode₂ s n
    · simp_rw [W',h,map_eq_map,map_none,getD_none,isOpen_empty]
    · simp_rw [W',h,map_eq_map,map_some,getD_some,hW]
  · intro n; cases' h:decode₂ s n with i
    · simp_rw [W',h,map_eq_map,map_none,getD_none,h0]
    · simp_rw [W',h,map_eq_map,map_some,getD_some]; refine hP ?_ (hPV' i)
      exact (hWV i).trans (interior_subset.trans <| hVV' i)
  · intro n; cases h:decode₂ s n
    · simp_rw [K',W',h,map_eq_map,map_none]; rfl
    · simp_rw [K',W',h,map_eq_map,map_some,getD_some,hKW]
  · exact decode₂_locallyFinite hlW
  · intro x hx; obtain ⟨i,hi⟩:=mem_iUnion.mp (hCK hx)
    refine mem_iUnion.mpr ⟨encode i,?_⟩
    simp_rw [K',decode₂_encode,map_eq_map,map_some,getD_some,hi]
end
section
variable {α β γ:Type*} [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ]
lemma IsCompact.eventually_forall_mem {x₀:α} {K:Set β} (hK:IsCompact K) {f:α→ β→ γ}
    (hf:Continuous ↿f) {U:Set γ} (hU: ∀ y∈ K,U∈ 𝓝 (f x₀ y)):
    ∀ᶠ x in 𝓝 x₀,∀ y∈ K,f x y∈ U:=
  hK.eventually_forall_of_forall_eventually fun y hy ↦
    (hf.tendsto _).eventually <| show U∈ 𝓝 ((↿f) (x₀,y)) from hU y hy
end
section
open Metric
lemma Continuous.infDist {α β:Type*} [TopologicalSpace α] [PseudoMetricSpace β] {s:Set β}
    {f:α→ β} (hf:Continuous f):Continuous fun x ↦ infDist (f x) s:=by fun_prop
end
section NormedSpace
open Metric
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma isPreconnected_ball (x:E) (r:ℝ):IsPreconnected (ball x r):=
  (convex_ball x r).isPreconnected
lemma isConnected_ball {x:E} {r:ℝ}:IsConnected (ball x r)↔0 < r:=by
  exact ⟨fun ⟨hx,_⟩=>by simpa [Metric.mem_ball] using (nonempty_ball.mp hx),fun hr=>⟨nonempty_ball.mpr hr,isPreconnected_ball⟩⟩
end NormedSpace
namespace TopologicalSpace
lemma cover_nat_nhdsWithin {α} [TopologicalSpace α] [SecondCountableTopology α] {f:α→ Set α}
    {s:Set α} (hf: ∀ x∈ s,f x∈ 𝓝[s] x) (hs:s.Nonempty):
    ∃ x:ℕ→ α,range x ⊆ s∧s ⊆ ⋃ n,f (x n):=by
  obtain ⟨t,hts,ht,hsf⟩:=TopologicalSpace.countable_cover_nhdsWithin hf
  rcases t.eq_empty_or_nonempty with rfl | hnt
  · rw [biUnion_empty,subset_empty_iff] at hsf
    exact absurd hsf hs.ne_empty
  obtain ⟨x,rfl⟩:=ht.exists_eq_range hnt
  rw [biUnion_range] at hsf
  exact ⟨x,hts,hsf⟩
open scoped Classical in
lemma cover_nat_nhdsWithin' {α} [TopologicalSpace α] [SecondCountableTopology α] {s:Set α}
    {f: ∀ x∈ s,Set α} (hf: ∀ (x) (hx:x∈ s),f x hx∈ 𝓝[s] x) (hs:s.Nonempty):
    ∃ (x:ℕ→ α) (hx:range x ⊆ s),s ⊆ ⋃ n,f (x n) (range_subset_iff.mp hx n):=by
  let g x:=if hx:x∈ s then f x hx else ∅
  have hg: ∀ x∈ s,g x∈ 𝓝[s] x:=fun x hx ↦ by simp_rw [g,dif_pos hx]; exact hf x hx
  obtain ⟨x,hx,h⟩:=TopologicalSpace.cover_nat_nhdsWithin hg hs
  simp_rw [g,dif_pos (range_subset_iff.mp hx _)] at h
  exact ⟨x,hx,h⟩
end TopologicalSpace
open Subtype
namespace Set
namespace Subtype
variable {α:Type*}
lemma image_coe_eq_iff_eq_univ {s:Set α} {t:Set s}:((↑):s→ α) '' t=s↔t=univ:=by
  convert coe_injective.image_injective.eq_iff; rw [coe_image_univ]
lemma preimage_coe_eq_univ {s t:Set α}:((↑):s→ α) ⁻¹' t=univ↔s ⊆ t:=by
  simp
end Subtype
end Set
section ParacompactSpace
lemma precise_refinement_set' {ι X:Type*} [TopologicalSpace X] {s:Set X} [ParacompactSpace s]
    (hs:IsOpen s) (u:ι→ Set X) (uo: ∀ i,IsOpen (u i)) (us:s ⊆ ⋃ i,u i):
    ∃ v:ι→ Set X,(∀ i,IsOpen (v i))∧(s ⊆ ⋃ i,v i)∧
      (LocallyFinite fun i ↦ ((↑):s→ X) ⁻¹' v i)∧(∀ i,v i ⊆ s)∧ ∀ i,v i ⊆ u i:=by
  obtain ⟨v,vo,vs,vl,vu⟩:=
    precise_refinement (fun i ↦ ((↑):s→ X) ⁻¹' u i)
      (fun i ↦ (uo i).preimage continuous_subtype_val)
      (by rwa [← preimage_iUnion,Subtype.preimage_coe_eq_univ])
  exact ⟨fun i ↦ (↑) '' v i,fun i ↦ hs.isOpenMap_subtype_val _ (vo i),by
      rw [← image_iUnion,vs,Subtype.coe_image_univ],by
      simp_rw [preimage_image_eq _ Subtype.coe_injective,vl],fun i ↦
      Subtype.coe_image_subset _ _,by intro i; rw [image_subset_iff]; exact vu i⟩
lemma point_finite_of_locallyFinite_coe_preimage {ι X:Type*} [TopologicalSpace X] {s:Set X}
    {f:ι→ Set X} (hf:LocallyFinite fun i ↦ ((↑):s→ X) ⁻¹' f i) (hfs: ∀ i,f i ⊆ s)
    {x:X}:{i | x∈ f i}.Finite:=by
  by_cases hx:x∈ s
  · exact hf.point_finite ⟨x,hx⟩
  · have: ∀ i,x ∉ f i:=fun i hxf ↦ hx (hfs i hxf)
    simp [this]
end ParacompactSpace
section ShrinkingLemma
variable {ι X:Type*} [TopologicalSpace X]
variable {u:ι→ Set X} {s:Set X} [NormalSpace s]
lemma exists_subset_iUnion_interior_of_isOpen (hs:IsOpen s) (uo: ∀ i,IsOpen (u i))
    (uc: ∀ i,IsCompact (closure (u i))) (us: ∀ i,closure (u i) ⊆ s)
    (uf: ∀ x∈ s,{i | x∈ u i}.Finite) (uU:s ⊆ ⋃ i,u i):
    ∃ v:ι→ Set X,(s ⊆ ⋃ i,interior (v i))∧(∀ i,IsCompact (v i))∧ ∀ i,v i ⊆ u i:=by
  obtain ⟨v,vU,vo,hv⟩:=
    exists_iUnion_eq_closure_subset
      (fun i ↦ (uo i).preimage (continuous_subtype_val:Continuous ((↑):s→ X)))
      (fun x ↦ uf x x.prop) (by simp_rw [← preimage_iUnion,Subtype.preimage_coe_eq_univ,uU])
  have: ∀ i,IsCompact (closure (((↑):_→ X) '' v i)):=by
    intro i; refine (uc i).of_isClosed_subset isClosed_closure ?_
    apply closure_mono; rw [image_subset_iff]; exact subset_closure.trans (hv i)
  refine ⟨fun i ↦ closure ((↑) '' v i),?_,this,?_⟩
  · refine Subset.trans ?_
      (iUnion_mono fun i ↦ interior_maximal subset_closure (hs.isOpenMap_subtype_val _ (vo i)))
    simp_rw [← image_iUnion,vU,Subtype.coe_image_univ]; rfl
  · intro i
    have:(↑) '' v i ⊆ u i:=by rintro _ ⟨x,hx,rfl⟩; exact hv i (subset_closure hx)
    intro x hx
    have hxs:x∈ s:=us i (closure_mono this hx)
    have:(⟨x,hxs⟩:s)∈ closure (v i):=by
      rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image (v i)]; exact hx
    exact hv i this
end ShrinkingLemma
lemma Filter.EventuallyEq.slice {α β γ:Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f g:α × β→ γ} {a:α} {b:β} (h:f=ᶠ[𝓝 (a,b)] g):
    (fun y ↦ f (a,y))=ᶠ[𝓝 b] fun y ↦ g (a,y):=
  h.curry_nhds.self_of_nhds
lemma exists_compact_between' {α:Type*} [TopologicalSpace α] [LocallyCompactSpace α]
    {K U:Set α} (hK:IsCompact K) (hU:IsOpen U) (h_KU:K ⊆ U):
    ∃ L,IsCompact L∧L∈ 𝓝ˢ K∧L ⊆ U:=
  let ⟨L,L_cpct,L_in,LU⟩:=exists_compact_between hK hU h_KU
  ⟨L,L_cpct,subset_interior_iff_mem_nhdsSet.mp L_in,LU⟩
end
section
open Set Function FiniteDimensional Prod Int
open scoped Topology unitInterval
public structure EquivariantMap where
  toFun:ℝ→ ℝ
  eqv': ∀ t,toFun (t + 1)=toFun t + 1
namespace EquivariantMap
variable (φ:EquivariantMap)
public instance:CoeFun EquivariantMap fun _=>ℝ→ ℝ:=
  ⟨EquivariantMap.toFun⟩
lemma eqv: ∀ t,φ (t + 1)=φ t + 1:=
  φ.eqv'
lemma sub_one (t:ℝ):φ (t - 1)=φ t - 1:=by rw [eq_sub_iff_add_eq,← eqv,sub_add_cancel]
lemma add_coe (t:ℝ) (n:ℤ):φ (t + n)=φ t + n:=by
  refine Int.inductionOn' n 0 ?_ ?_ ?_
  · simp_rw [cast_zero,add_zero]
  · intro k _ h; simp_rw [cast_add,cast_one,← add_assoc,eqv,h]
  · intro k _ h; simp_rw [cast_sub,cast_one,← add_sub_assoc,sub_one,h]
lemma coe_int (n:ℤ):φ n=φ 0 + n:=by convert add_coe φ 0 n; rw [zero_add]
protected theorem one:φ 1=φ 0 + 1:=by rw [← cast_one,φ.coe_int]
protected theorem not_bounded_above (y:ℝ): ∃ x:ℝ,y≤ φ x:=
  ⟨⌈y - φ 0⌉,by simp_rw [φ.coe_int,← sub_le_iff_le_add',le_ceil]⟩
protected theorem not_bounded_below (y:ℝ): ∃ x:ℝ,φ x≤ y:=
  ⟨⌊y - φ 0⌋,by simp_rw [φ.coe_int,← le_sub_iff_add_le',floor_le]⟩
lemma coe_mk (f:ℝ→ ℝ) {eqv}:((⟨f,eqv⟩:EquivariantMap):ℝ→ ℝ)=f:=
  rfl
protected theorem surjective (h:Continuous φ):Surjective φ:=by
  rw [← range_eq_univ,eq_univ_iff_forall]
  exact fun y=>
    mem_range_of_exists_le_of_exists_ge h (φ.not_bounded_below y) (φ.not_bounded_above y)
protected theorem fract_add_floor (t:ℝ):φ (fract t) + ⌊t⌋ =φ t:=by
  rw [← φ.add_coe,fract_add_floor]
protected theorem monotone (h:MonotoneOn φ I):Monotone φ:=fun x y hxy ↦ by
  rw [← φ.fract_add_floor x,← φ.fract_add_floor y]
  obtain (h2 | h2):=(floor_mono hxy).eq_or_lt
  · rw [h2]
    refine add_le_add_left (h (unitInterval.fract_mem _) (unitInterval.fract_mem _) ?_) _
    simp_rw [fract,h2]
    gcongr
  · refine (add_le_add_left (h (unitInterval.fract_mem _) unitInterval.one_mem
      (fract_lt_one _).le) _).trans
      (le_trans ?_ <|
        add_le_add_left (h unitInterval.zero_mem (unitInterval.fract_mem _) (fract_nonneg _)) _)
    rw [φ.one,add_assoc,add_comm (1:ℝ)]
    gcongr
    norm_cast
protected theorem fract_fract (t:ℝ):fract (φ (fract t))=fract (φ t):=by
  rw [← φ.fract_add_floor t,fract_add_intCast]
end EquivariantMap
public def linearReparam:EquivariantMap:=
  ⟨fun t=>t + 4⁻¹ - abs (fract (t - 4⁻¹) - 2⁻¹),fun t=>by
    simp only [← sub_add_eq_add_sub t,fract_add_one]; ring⟩
lemma linearReparam_eq_zero {t:ℝ} (h1: -4⁻¹≤ t) (h2:t≤ 4⁻¹):linearReparam t=0:=by
  rcases h2.eq_or_lt with (rfl | h2)
  · rw [linearReparam]; norm_num
  have: ⌊t - 4⁻¹⌋ = -1:=
    floor_eq_iff.mpr ⟨le_sub_iff_add_le.mpr <| le_trans (by norm_num) h1,
      sub_lt_iff_lt_add.mpr <| h2.trans_le (by norm_num)⟩
  have:(⌊t - 4⁻¹⌋ :ℝ)= -1:=by exact_mod_cast this
  simp_rw [linearReparam,fract,this,sub_eq_zero]
  refine (abs_eq_self.mpr <| ?_).symm.trans (by ring_nf)
  rwa [← sub_le_iff_le_add,zero_sub]
lemma linearReparam_eq_zero' {t:ℝ} (h1:0≤ t) (h2:t≤ 4⁻¹):linearReparam t=0:=
  linearReparam_eq_zero (le_trans (by norm_num) h1) h2
@[simp]
lemma linearReparam_zero:linearReparam 0=0:=
  linearReparam_eq_zero' le_rfl <| by norm_num1
lemma linearReparam_eq_one {t:ℝ} (h1:3 / 4≤ t) (h2:t≤ 5 / 4):linearReparam t=1:=by
  rw [← eq_sub_iff_add_eq.mp (linearReparam.sub_one t),← eq_sub_iff_add_eq,sub_self]
  apply linearReparam_eq_zero
  · rw [le_sub_iff_add_le]; exact le_trans (by norm_num1) h1
  · rw [sub_le_iff_le_add]; exact h2.trans (by norm_num1)
lemma linearReparam_eq_one' {t:ℝ} (h1:3 / 4≤ t) (h2:t≤ 1):linearReparam t=1:=
  linearReparam_eq_one h1 (h2.trans <| by norm_num)
@[simp]
lemma linearReparam_one:linearReparam 1=1:=
  linearReparam_eq_one' (by norm_num1) le_rfl
lemma linearReparam_monotone:Monotone linearReparam:=by
  have: ∀ x∈ Icc (4:ℝ)⁻¹ (3 / 4),linearReparam x=2 * x - 2⁻¹:=fun x hx ↦ by
    have: ⌊x - 4⁻¹⌋ =0:=
      floor_eq_iff.mpr ⟨le_sub_iff_add_le.mpr <| le_trans (by norm_num) hx.1,
        sub_lt_iff_lt_add.mpr <| hx.2.trans_lt (by norm_num)⟩
    have:(⌊x - 4⁻¹⌋ :ℝ)=0:=by exact_mod_cast this
    simp_rw [linearReparam,fract,this,sub_zero,sub_sub,
      show (4:ℝ)⁻¹ + 2⁻¹=3 / 4 by norm_num,abs_eq_neg_self.mpr (sub_nonpos.mpr hx.2)]
    norm_num; linarith
  have:MonotoneOn linearReparam (Icc 4⁻¹ (3 / 4)):=fun x hx y hy hxy ↦ by
    rw [this x hx,this y hy]
    gcongr
  have:MonotoneOn linearReparam (Icc 4⁻¹ 1):=fun x hx y hy hxy ↦ by
    obtain (h1y | h1y):=le_total y (3 / 4)
    · exact this ⟨hx.1,hxy.trans h1y⟩ ⟨hy.1,h1y⟩ hxy
    rw [linearReparam_eq_one' h1y hy.2]
    obtain (h1x | h1x):=le_total x (3 / 4)
    · rw [← linearReparam_eq_one le_rfl (by norm_num)]
      exact this ⟨hx.1,h1x⟩ ⟨by norm_num,le_rfl⟩ h1x
    rw [linearReparam_eq_one' h1x hx.2]
  have:MonotoneOn linearReparam I:=by
    intro x hx y hy hxy
    obtain (h1x | h1x):=le_total x 4⁻¹
    · rw [linearReparam_eq_zero' hx.1 h1x]
      obtain (h1y | h1y):=le_total y 4⁻¹
      · rw [linearReparam_eq_zero' hy.1 h1y]
      rw [← linearReparam_eq_zero (by norm_num) le_rfl]
      exact this ⟨le_rfl,by norm_num⟩ ⟨h1y,hy.2⟩ h1y
    exact this ⟨h1x,hx.2⟩ ⟨h1x.trans hxy,hy.2⟩ hxy
  exact linearReparam.monotone this
lemma linearReparam_nonpos {t:ℝ} (ht:t≤ 4⁻¹):linearReparam t≤ 0:=
  (linearReparam_monotone ht).trans_eq (linearReparam_eq_zero (by norm_num1) le_rfl)
lemma linearReparam_nonneg {t:ℝ} (ht: -4⁻¹≤ t):0≤ linearReparam t:=
  (linearReparam_eq_zero le_rfl (by norm_num1)).symm.trans_le (linearReparam_monotone ht)
lemma linearReparam_le_one {t:ℝ} (ht:t≤ 5 / 4):linearReparam t≤ 1:=
  (linearReparam_monotone ht).trans_eq (linearReparam_eq_one (by norm_num1) le_rfl)
lemma one_le_linearReparam {t:ℝ} (ht:3 / 4≤ t):1≤ linearReparam t:=
  (linearReparam_eq_one le_rfl (by norm_num1)).symm.trans_le (linearReparam_monotone ht)
@[simp]
lemma linearReparam_projI {t:ℝ}:linearReparam (projI t)=projI (linearReparam t):=by
  rw [eq_comm]
  rcases le_total 0 t with (h1t | h1t)
  rcases le_total t 1 with (h2t | h2t)
  · rw [projI_eq_self.mpr ⟨h1t,h2t⟩,projI_eq_self]
    exact ⟨linearReparam_nonneg (le_trans (by norm_num1) h1t),
      linearReparam_le_one (h2t.trans (by norm_num1))⟩
  · rw [projI_eq_one.mpr h2t,linearReparam_one,projI_eq_one]
    exact one_le_linearReparam (le_trans (by norm_num1) h2t)
  · rw [projI_eq_zero.mpr h1t,linearReparam_zero,projI_eq_zero]
    exact linearReparam_nonpos (h1t.trans (by norm_num1))
@[simp]
lemma fract_linearReparam_eq_zero {t:ℝ} (h:fract t≤ 4⁻¹ ∨ 3 / 4≤ fract t):
    fract (linearReparam t)=0:=by
  rw [← linearReparam.fract_fract]; rcases h with (h | h)
  · rw [linearReparam_eq_zero' (fract_nonneg _) h,fract_zero]
  · rw [linearReparam_eq_one' h (fract_lt_one _).le,fract_one]
lemma continuous_linearReparam:Continuous linearReparam:=by
  have h1:Continuous (uncurry fun t x ↦ t + 4⁻¹ - abs (x - 2⁻¹):ℝ × ℝ→ ℝ):=by fun_prop
  exact h1.continuousOn.comp_fract (by fun_prop) fun s ↦ by norm_num
public structure EquivariantEquiv extends ℝ ≃ ℝ where
  map_zero':toFun 0=0
  eqv': ∀ t,toFun (t + 1)=toFun t + 1
namespace EquivariantEquiv
variable (φ:EquivariantEquiv)
public instance:CoeFun EquivariantEquiv fun _=>ℝ→ ℝ:=
  ⟨fun f=>f.toFun⟩
public instance hasCoeToEquiv:Coe EquivariantEquiv (ℝ ≃ ℝ):=
  ⟨toEquiv⟩
protected def equivariantMap:EquivariantMap:=
  { φ with toFun:=φ }
lemma eqv: ∀ t,φ (t + 1)=φ t + 1:=
  φ.eqv'
@[simp]
lemma map_zero:φ 0=0:=
  φ.map_zero'
@[simp]
lemma map_zero'':(⇑(φ:ℝ ≃ ℝ):ℝ→ ℝ) 0=0:=
  φ.map_zero'
@[simp]
lemma map_one:φ 1=1:=by conv_lhs=>rw [← zero_add (1:ℝ),eqv,map_zero,zero_add]
public instance {α:Type*}:HasUncurry (α→ EquivariantEquiv) (α × ℝ) ℝ:=
  ⟨fun φ p=>φ p.1 p.2⟩
@[simp]
lemma coe_mk (f:ℝ ≃ ℝ) (h₀ h₁): ⇑(⟨f,h₀,h₁⟩:EquivariantEquiv)=f:=rfl
lemma coe_toEquiv (e:EquivariantEquiv):(⇑(e:ℝ ≃ ℝ):ℝ→ ℝ)=e:=
  rfl
public def symm (e:EquivariantEquiv):EquivariantEquiv:=
  { (e:ℝ ≃ ℝ).symm with
    map_zero':=by
      rw [← (e:ℝ ≃ ℝ).apply_eq_iff_eq,Equiv.toFun_as_coe,Equiv.apply_symm_apply,coe_toEquiv,
        map_zero]
    eqv':=fun t=>by
      let f:=(e:ℝ ≃ ℝ)
      let g:=(e:ℝ ≃ ℝ).symm
      change g (t + 1)=g t + 1
      calc
        g (t + 1)=g (f (g t) + 1):=by rw [(e:ℝ ≃ ℝ).apply_symm_apply]
        _=g (f (g t + 1)):=by congr; exact (e.eqv (g t)).symm
        _=g t + 1:=(e:ℝ ≃ ℝ).symm_apply_apply _ }
public instance:EquivLike EquivariantEquiv ℝ ℝ where
  coe e:=e.toFun
  inv e:=e.invFun
  left_inv e:=e.left_inv
  right_inv e:=e.right_inv
  coe_injective' e₁ e₂ h₁ h₂:=by
    rcases e₁ with ⟨f₁,hf₁⟩
    rcases e₂ with ⟨f₂,hf₂⟩
    suffices f₁=f₂ by simpa
    ext
    change (f₁:ℝ→ ℝ)  =f₂ at h₁
    rw [h₁]
lemma ext {e₁ e₂:EquivariantEquiv} (h: ∀ x,e₁ x=e₂ x):e₁=e₂:=by
  cases e₁; cases e₂; congr; exact Equiv.ext h
@[simp]
lemma symm_symm (e:EquivariantEquiv):e.symm.symm=e:=by
  apply EquivariantEquiv.ext; intro x
  change (e:ℝ ≃ ℝ).symm.symm x=e x
  simp only [Equiv.symm_symm]
  rfl
@[simp]
lemma apply_symm_apply (e:EquivariantEquiv): ∀ x,e (e.symm x)=x:=
  (e:ℝ ≃ ℝ).apply_symm_apply
@[simp]
lemma symm_apply_apply (e:EquivariantEquiv): ∀ x,e.symm (e x)=x:=
  (e:ℝ ≃ ℝ).symm_apply_apply
end EquivariantEquiv
end
section
open Set Function Filter
open scoped Topology ContDiff
namespace Real
lemma smoothTransition_projI {x:ℝ}:smoothTransition (projI x)=smoothTransition x:=
  smoothTransition.projIcc
end Real
section Calculus
open ContinuousLinearMap
variable {𝕜:Type*} [NontriviallyNormedField 𝕜] {E:Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {E₁:Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] {E₂:Type*}
  [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] {E':Type*} [NormedAddCommGroup E']
  [NormedSpace 𝕜 E'] {F:Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {G:Type*}
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] {n:WithTop ℕ∞}
lemma fderiv_prod_left {x₀:E} {y₀:F}:
    fderiv 𝕜 (fun x ↦ (x,y₀)) x₀=ContinuousLinearMap.inl 𝕜 E F:=
  ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)).fderiv
lemma fderiv_prod_right {x₀:E} {y₀:F}:
    fderiv 𝕜 (fun y ↦ (x₀,y)) y₀=ContinuousLinearMap.inr 𝕜 E F:=
  ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)).fderiv
lemma HasFDerivAt.partial_fst {φ:E→ F→ G} {φ':E × F→L[𝕜] G} {e₀:E} {f₀:F}
    (h:HasFDerivAt (uncurry φ) φ' (e₀,f₀)):
    HasFDerivAt (fun e ↦ φ e f₀) (φ'.comp (inl 𝕜 E F)) e₀:=by
  exact h.comp e₀ <| hasFDerivAt_prodMk_left (𝕜:=𝕜) e₀ f₀
lemma HasFDerivAt.partial_snd {φ:E→ F→ G} {φ':E × F→L[𝕜] G} {e₀:E} {f₀:F}
    (h:HasFDerivAt (uncurry φ) φ' (e₀,f₀)):
    HasFDerivAt (fun f ↦ φ e₀ f) (φ'.comp (inr 𝕜 E F)) f₀:=
  h.comp f₀ <| hasFDerivAt_prodMk_right e₀ f₀
lemma fderiv_prod_eq_add {f:E × F→ G} {p:E × F} (hf:DifferentiableAt 𝕜 f p):
    fderiv 𝕜 f p=
      fderiv 𝕜 (fun z:E × F ↦ f (z.1,p.2)) p + fderiv 𝕜 (fun z:E × F ↦ f (p.1,z.2)) p:=by
  have H₁:fderiv 𝕜 (fun z:E × F ↦ f (z.1,p.2)) p=
      (fderiv 𝕜 f p).comp (.comp (.inl 𝕜 E F) (.fst 𝕜 E F)):=
    (hf.hasFDerivAt.comp p
      ((hasFDerivAt_fst (𝕜:=𝕜) (E:=E) (F:=F)).prodMk (hasFDerivAt_const p.2 _))).fderiv
  have H₂:fderiv 𝕜 (fun z:E × F ↦ f (p.1,z.2)) p=
      (fderiv 𝕜 f p).comp (.comp (.inr 𝕜 E F) (.snd 𝕜 E F)):=
    (hf.hasFDerivAt.comp _ ((hasFDerivAt_const p.1 _).prodMk
      (hasFDerivAt_snd (𝕜:=𝕜) (E:=E) (F:=F)))).fderiv
  rw [H₁,H₂,← comp_add,comp_fst_add_comp_snd,coprod_inl_inr,ContinuousLinearMap.comp_id]
variable (𝕜)
public def partialFDerivFst {F:Type*} (φ:E→ F→ G):E→ F→ E→L[𝕜] G:=fun (e₀:E) (f₀:F) ↦
  fderiv 𝕜 (fun e ↦ φ e f₀) e₀
public def partialFDerivSnd {E:Type*} (φ:E→ F→ G):E→ F→ F→L[𝕜] G:=fun (e₀:E) (f₀:F) ↦
  fderiv 𝕜 (fun f ↦ φ e₀ f) f₀
variable {𝕜}
lemma fderiv_partial_fst {φ:E→ F→ G} {φ':E × F→L[𝕜] G} {e₀:E} {f₀:F}
    (h:HasFDerivAt (uncurry φ) φ' (e₀,f₀)):partialFDerivFst 𝕜 φ e₀ f₀=φ'.comp (inl 𝕜 E F):=
  h.partial_fst.fderiv
lemma fderiv_partial_snd {φ:E→ F→ G} {φ':E × F→L[𝕜] G} {e₀:E} {f₀:F}
    (h:HasFDerivAt (uncurry φ) φ' (e₀,f₀)):partialFDerivSnd 𝕜 φ e₀ f₀=φ'.comp (inr 𝕜 E F):=
  h.partial_snd.fderiv
lemma DifferentiableAt.hasFDerivAt_partial_fst {φ:E→ F→ G} {e₀:E} {f₀:F}
    (h:DifferentiableAt 𝕜 (uncurry φ) (e₀,f₀)):
    HasFDerivAt (fun e ↦ φ e f₀) (partialFDerivFst 𝕜 φ e₀ f₀) e₀:=by
  apply (h.comp e₀ <| differentiableAt_id.prodMk <| differentiableAt_const f₀).hasFDerivAt (𝕜:=𝕜)
lemma DifferentiableAt.hasFDerivAt_partial_snd {φ:E→ F→ G} {e₀:E} {f₀:F}
    (h:DifferentiableAt 𝕜 (uncurry φ) (e₀,f₀)):
    HasFDerivAt (fun f ↦ φ e₀ f) (partialFDerivSnd 𝕜 φ e₀ f₀) f₀:=by
  rw [fderiv_partial_snd h.hasFDerivAt]
  exact h.hasFDerivAt.partial_snd
lemma ContDiff.partial_fst {φ:E→ F→ G} {n:ℕ∞} (h:ContDiff 𝕜 n <| uncurry φ) (f₀:F):
    ContDiff 𝕜 n fun e ↦ φ e f₀:=
  h.comp <| contDiff_prodMk_left f₀
lemma ContDiff.partial_snd {φ:E→ F→ G} {n:ℕ∞} (h:ContDiff 𝕜 n <| uncurry φ) (e₀:E):
    ContDiff 𝕜 n fun f ↦ φ e₀ f:=
  h.comp <| contDiff_prodMk_right e₀
public def ContinuousLinearMap.compRightL (φ:E→L[𝕜] F):(F→L[𝕜] G)→L[𝕜] E→L[𝕜] G:=
  precomp G φ
public def ContinuousLinearMap.compLeftL (φ:F→L[𝕜] G):(E→L[𝕜] F)→L[𝕜] E→L[𝕜] G:=
  postcomp E φ
nonrec theorem Differentiable.fderiv_partial_fst {φ:E→ F→ G}
    (hF:Differentiable 𝕜 (uncurry φ)):
    ↿(partialFDerivFst 𝕜 φ)=precomp G (inl 𝕜 E F) ∘ (fderiv 𝕜 <| uncurry φ):=by
  ext1 ⟨y,t⟩; exact fderiv_partial_fst (hF ⟨y,t⟩).hasFDerivAt
nonrec theorem Differentiable.fderiv_partial_snd {φ:E→ F→ G}
    (hF:Differentiable 𝕜 (uncurry φ)):
    ↿(partialFDerivSnd 𝕜 φ)=precomp G (inr 𝕜 E F) ∘ (fderiv 𝕜 <| uncurry φ):=by
  ext1 ⟨y,t⟩; exact fderiv_partial_snd (hF ⟨y,t⟩).hasFDerivAt
public def partialDerivFst (φ:𝕜→ F→ G):𝕜→ F→ G:=fun k f ↦ partialFDerivFst 𝕜 φ k f 1
public def partialDerivSnd (φ:E→ 𝕜→ G):E→ 𝕜→ G:=fun e k ↦ partialFDerivSnd 𝕜 φ e k 1
omit [NormedAddCommGroup F] [NormedSpace 𝕜 F] in
lemma partialFDerivFst_eq_smulRight (φ:𝕜→ F→ G) (k:𝕜) (f:F):
    partialFDerivFst 𝕜 φ k f=smulRight (1:𝕜→L[𝕜] 𝕜) (partialDerivFst φ k f):=
  toSpanSingleton_deriv.symm
omit [NormedAddCommGroup F] [NormedSpace 𝕜 F] in
@[simp]
lemma partialFDerivFst_one (φ:𝕜→ F→ G) (k:𝕜) (f:F):
    partialFDerivFst 𝕜 φ k f 1=partialDerivFst φ k f:=by
  simp [partialFDerivFst_eq_smulRight]
omit [NormedAddCommGroup E] [NormedSpace 𝕜 E] in
lemma partialFDerivSnd_eq_smulRight (φ:E→ 𝕜→ G) (e:E) (k:𝕜):
    partialFDerivSnd 𝕜 φ e k=smulRight (1:𝕜→L[𝕜] 𝕜) (partialDerivSnd φ e k):=
  toSpanSingleton_deriv.symm
omit [NormedAddCommGroup E] [NormedSpace 𝕜 E] in
lemma partialFDerivSnd_one (φ:E→ 𝕜→ G) (e:E) (k:𝕜):
    partialFDerivSnd 𝕜 φ e k 1=partialDerivSnd φ e k:=by
  simp [partialFDerivSnd_eq_smulRight]
nonrec theorem WithTop.le_mul_self {α:Type*} [CommMonoid α] [PartialOrder α]
    [CanonicallyOrderedMul α] (n m:α):
    (n:WithTop α)≤ (m * n:α):=
  WithTop.coe_le_coe.mpr le_mul_self
nonrec theorem WithTop.le_self_mul {α:Type*} [CommMonoid α] [PartialOrder α]
    [CanonicallyOrderedMul α] (n m:α):
    (n:WithTop α)≤ (n * m:α):=
  WithTop.coe_le_coe.mpr le_self_mul
lemma ContDiff.contDiff_partial_fst {φ:E→ F→ G} {n:ℕ}
    (hF:ContDiff 𝕜 (n + 1) (uncurry φ)):ContDiff 𝕜 n ↿(partialFDerivFst 𝕜 φ):=
  ContDiff.fderiv (hF.comp <| contDiff_snd.prodMk contDiff_fst.snd) contDiff_fst le_rfl
lemma ContDiff.contDiff_partial_fst_apply {φ:E→ F→ G} {n:ℕ}
    (hF:ContDiff 𝕜 (n + 1) (uncurry φ)) {x:E}:ContDiff 𝕜 n ↿fun x' y ↦ partialFDerivFst 𝕜 φ x' y x:=
  (ContinuousLinearMap.apply 𝕜 G x).contDiff.comp hF.contDiff_partial_fst
lemma ContDiff.continuous_partial_fst {φ:E→ F→ G} {n:ℕ}
    (h:ContDiff 𝕜 ((n + 1:ℕ):ℕ∞) <| uncurry φ):Continuous ↿(partialFDerivFst 𝕜 φ):=
  h.contDiff_partial_fst.continuous
lemma ContDiff.contDiff_top_partial_fst {φ:E→ F→ G} (hF:ContDiff 𝕜 ∞ (uncurry φ)):
    ContDiff 𝕜 ∞ ↿(partialFDerivFst 𝕜 φ):=
  contDiff_infty.mpr fun n ↦ (contDiff_infty.mp hF (n + 1)).contDiff_partial_fst
lemma ContDiff.contDiff_partial_snd {φ:E→ F→ G} {n:ℕ}
    (hF:ContDiff 𝕜 (n + 1) (uncurry φ)):ContDiff 𝕜 n ↿(partialFDerivSnd 𝕜 φ):=
  ContDiff.fderiv (hF.comp <| contDiff_fst.fst.prodMk contDiff_snd) contDiff_snd le_rfl
lemma ContDiff.contDiff_partial_snd_apply {φ:E→ F→ G} {n:ℕ}
    (hF:ContDiff 𝕜 (n + 1) (uncurry φ)) {y:F}:ContDiff 𝕜 n ↿fun x y' ↦ partialFDerivSnd 𝕜 φ x y' y:=
  (ContinuousLinearMap.apply 𝕜 G y).contDiff.comp hF.contDiff_partial_snd
lemma ContDiff.continuous_partial_snd {φ:E→ F→ G} {n:ℕ}
    (h:ContDiff 𝕜 ((n + 1:ℕ):ℕ∞) <| uncurry φ):Continuous ↿(partialFDerivSnd 𝕜 φ):=
  h.contDiff_partial_snd.continuous
lemma ContDiff.contDiff_top_partial_snd {φ:E→ F→ G} (hF:ContDiff 𝕜 ∞ (uncurry φ)):
    ContDiff 𝕜 ∞ ↿(partialFDerivSnd 𝕜 φ):=
  contDiff_infty.mpr fun n ↦ (contDiff_infty.mp (hF.of_le (by simp)) (n + 1)).contDiff_partial_snd
end Calculus
section RealCalculus
open ContinuousLinearMap
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F:Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F]
lemma ContDiff.lipschitzOnWith {s:Set E} {f:E→ F} {n} (hf:ContDiff ℝ n f) (hn:1≤ n)
    (hs:Convex ℝ s) (hs':IsCompact s): ∃ K,LipschitzOnWith K f s:=by
  obtain ⟨M,M_nonneg,hM⟩:=(bddAbove_iff_exists_ge (0:ℝ)).mp
    (hs'.image (hf.continuous_fderiv (by positivity)).norm).bddAbove
  simp_rw [forall_mem_image] at hM
  use ⟨M,M_nonneg⟩
  exact Convex.lipschitzOnWith_of_nnnorm_fderiv_le
    (fun x _ ↦ hf.differentiable (by positivity) x) hM hs
end RealCalculus
open Filter
lemma const_mul_one_div_lt {ε:ℝ} (ε_pos:0 < ε) (C:ℝ): ∀ᶠ N:ℝ in atTop,C * ‖1 / N‖ < ε:=
  have h:Tendsto (fun N:ℝ ↦ C * ‖1 / N‖) atTop (𝓝 (C * ‖(0:ℝ)‖)):=
    tendsto_const_nhds.mul (tendsto_const_nhds.div_atTop tendsto_id).norm
  Filter.Tendsto.eventually_lt h tendsto_const_nhds <| by simpa
end
section
open TopologicalSpace MeasureTheory Filter FirstCountableTopology Metric Set Function
open scoped Topology
section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H:Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
open Real ContinuousLinearMap Asymptotics Interval
lemma hasFDerivAt_parametric_primitive_of_lip' (F:H→ ℝ→ E) (F':ℝ→ H→L[ℝ] E) {x₀:H}
    {G':H→L[ℝ] E} {bound:ℝ→ ℝ} {s:H→ ℝ} {ε:ℝ} (ε_pos:0 < ε) {a a₀ b₀:ℝ}
    {s':H→L[ℝ] ℝ} (ha:a∈ Ioo a₀ b₀) (hsx₀:s x₀∈ Ioo a₀ b₀)
    (hF_meas: ∀ x∈ ball x₀ ε,AEStronglyMeasurable (F x) (volume.restrict (Ioo a₀ b₀)))
    (hF_int:IntegrableOn (F x₀) (Ioo a₀ b₀)) (hF_cont:ContinuousAt (F x₀) (s x₀))
    (hF'_meas:AEStronglyMeasurable F' (volume.restrict <| Ι a (s x₀)))
    (h_lipsch:
      ∀ᵐ t ∂volume.restrict <| Ioo a₀ b₀,
        LipschitzOnWith (nnabs <| bound t) (fun x ↦ F x t) (ball x₀ ε))
    (bound_integrable:IntegrableOn bound (Ioo a₀ b₀)) (bound_cont:ContinuousAt bound (s x₀))
    (bound_nonneg: ∀ t,0≤ bound t)
    (h_diff: ∀ᵐ a ∂volume.restrict (Ι a (s x₀)),HasFDerivAt (fun x ↦ F x a) (F' a) x₀)
    (s_diff:HasFDerivAt s s' x₀)
    (hG':(∫ t in a..s x₀,F' t) + (toSpanSingleton ℝ (F x₀ (s x₀))).comp s'=G'):
    IntervalIntegrable F' volume a (s x₀)∧
      HasFDerivAt (fun x:H ↦ ∫ t in a..s x,F x t) G' x₀:=by
  subst hG'
  let φ:H→ ℝ→ E:=fun x t ↦ ∫ s in a..t,F x s
  have Ioo_nhds:Ioo a₀ b₀∈ 𝓝 (s x₀):=Ioo_mem_nhds hsx₀.1 hsx₀.2
  have bound_int: ∀ {s u},s∈ Ioo a₀ b₀→ u∈ Ioo a₀ b₀→
      IntervalIntegrable bound volume s u:=fun hs hu ↦
    (bound_integrable.mono_set <| ordConnected_Ioo.uIcc_subset hs hu).intervalIntegrable
  have mem_nhds:ball x₀ ε ∩ s ⁻¹' Ioo a₀ b₀∈ 𝓝 x₀:=
    Filter.inter_mem (ball_mem_nhds x₀ ε_pos) (s_diff.continuousAt.preimage_mem_nhds Ioo_nhds)
  have x₀_in:x₀∈ ball x₀ ε:=mem_ball_self ε_pos
  have hF_meas_ball: ∀ {x},x∈ ball x₀ ε→ ∀ {s u},s∈ Ioo a₀ b₀→ u∈ Ioo a₀ b₀→
      AEStronglyMeasurable (F x) (volume.restrict <| Ι s u):=fun hx s u hs hu ↦
    (hF_meas _ hx).mono_set (ordConnected_Ioo.uIoc_subset hs hu)
  have hF_int_ball: ∀ x∈ ball x₀ ε,∀ {s u},s∈ Ioo a₀ b₀→ u∈ Ioo a₀ b₀→
      IntervalIntegrable (F x) volume s u:=fun x hx s u hs hu ↦ by
    have:IntegrableOn (F x) (Ioo a₀ b₀):=by
      apply integrable_of_norm_sub_le (hF_meas x hx) hF_int (bound_integrable.mul_const ‖x - x₀‖)
      apply h_lipsch.mono
      intro t ht
      rw [norm_sub_rev]
      rw [lipschitzOnWith_iff_norm_sub_le] at ht
      simpa [bound_nonneg t] using ht hx x₀_in
    exact (this.mono_set <| ordConnected_Ioo.uIcc_subset hs hu).intervalIntegrable
  constructor
  · apply (bound_int ha hsx₀).mono_fun' hF'_meas _
    replace h_lipsch: ∀ᵐ t ∂volume.restrict (Ι a (s x₀)),
        LipschitzOnWith (nnabs (bound t)) (fun x:H ↦ F x t) (ball x₀ ε):=
      ae_restrict_of_ae_restrict_of_subset (ordConnected_Ioo.uIoc_subset ha hsx₀) h_lipsch
    filter_upwards [h_lipsch,h_diff]
    intro t ht_lip ht_diff
    rw [show bound t=nnabs (bound t) by simp [bound_nonneg t] ]
    exact ht_diff.le_of_lipschitzOn (ball_mem_nhds x₀ ε_pos) ht_lip
  · have D₁:HasFDerivAt (fun x ↦ φ x (s x₀)) (∫ t in a..s x₀,F' t) x₀:=by
      replace hF_meas: ∀ᶠ x in 𝓝 x₀,AEStronglyMeasurable (F x) (volume.restrict (Ι a (s x₀))):=
        Eventually.mono (ball_mem_nhds x₀ ε_pos) fun x hx ↦ hF_meas_ball hx ha hsx₀
      replace hF_int:IntervalIntegrable (F x₀) volume a (s x₀):=hF_int_ball x₀ x₀_in ha hsx₀
      exact (hasFDerivAt_integral_of_dominated_loc_of_lip_interval (ball_mem_nhds x₀ ε_pos)
        hF_meas hF_int hF'_meas
        (ae_restrict_of_ae_restrict_of_subset (ordConnected_Ioo.uIoc_subset ha hsx₀) h_lipsch)
        (bound_int ha hsx₀) h_diff).2
    have D₂:HasFDerivAt (fun x ↦ φ x₀ (s x)) ((toSpanSingleton ℝ (F x₀ (s x₀))).comp s') x₀:=by
      suffices HasFDerivAt (φ x₀) (toSpanSingleton ℝ (F x₀ (s x₀))) (s x₀) from this.comp _ s_diff
      rw [hasFDerivAt_iff_hasDerivAt,toSpanSingleton_apply,one_smul]
      exact intervalIntegral.integral_hasDerivAt_right (hF_int_ball x₀ x₀_in ha hsx₀)
        ⟨Ioo a₀ b₀,Ioo_nhds,hF_meas x₀ x₀_in⟩ hF_cont
    have D₃:HasFDerivAt (𝕜:=ℝ) (fun x ↦ ∫ t in s x₀..s x,F x t - F x₀ t) 0 x₀:=by
      refine IsBigO.hasFDerivAt (𝕜:=ℝ) ?_ one_lt_two
      have O₁:(fun x ↦ ∫ s in s x₀..s x,bound s)=O[𝓝 x₀] fun x ↦ ‖x - x₀‖ :=by
        have:(fun x ↦ s x - s x₀)=O[𝓝 x₀] fun x ↦ ‖x - x₀‖ :=s_diff.isBigO_sub.norm_right
        refine IsBigO.trans ?_ this
        change ((fun t ↦ ∫ s in s x₀..t,bound s) ∘ s)=O[𝓝 x₀] ((fun t ↦ t - s x₀) ∘ s)
        refine IsBigO.comp_tendsto ?_ s_diff.continuousAt
        have M:StronglyMeasurableAtFilter bound (𝓝 (s x₀)) volume:=
          ⟨Ioo a₀ b₀,Ioo_nhds,bound_integrable.1⟩
        refine (intervalIntegral.integral_hasDerivAt_right (bound_int ha hsx₀)
          M bound_cont).hasFDerivAt.isBigO_sub.congr' ?_ EventuallyEq.rfl
        filter_upwards [Ioo_nhds]
        rintro t ht
        rw [intervalIntegral.integral_interval_sub_left (bound_int ha ht) (bound_int ha hsx₀)]
      have O₂:(fun x ↦ ‖x - x₀‖)=O[𝓝 x₀] fun x ↦ ‖x - x₀‖ :=isBigO_refl _ _
      have O₃:(fun x ↦ ∫ t:ℝ in s x₀..s x,F x t - F x₀ t)=O[𝓝 x₀] fun x ↦
          (∫ t' in s x₀..s x,bound t') * ‖x - x₀‖ :=by
        have bdd: ∀ᶠ x in 𝓝 x₀,
            ‖∫ s in s x₀..s x,F x s - F x₀ s‖ ≤ |∫ s in s x₀..s x,bound s| * ‖x - x₀‖ :=by
          filter_upwards [mem_nhds]
          rintro x ⟨hx:x∈ ball x₀ ε,hsx:s x∈ Ioo a₀ b₀⟩
          rw [← abs_of_nonneg (norm_nonneg <| x - x₀),← abs_mul,←
            intervalIntegral.integral_mul_const]
          apply intervalIntegral.norm_integral_le_abs_of_norm_le _
            ((bound_int hsx₀ hsx).mul_const _)
          apply ae_restrict_of_ae_restrict_of_subset (ordConnected_Ioo.uIoc_subset hsx₀ hsx)
          apply h_lipsch.mono
          intro t ht
          rw [lipschitzOnWith_iff_norm_sub_le] at ht
          simp only [coe_nnabs] at ht
          rw [← abs_of_nonneg (bound_nonneg t)]
          exact ht hx (mem_ball_self ε_pos)
        rw [← isBigO_norm_right]
        simp only [norm_eq_abs,abs_mul,abs_norm]
        exact bdd.isBigO
      simp_rw [pow_two]
      exact O₃.trans (O₁.mul O₂)
    have: ∀ᶠ x in 𝓝 x₀,
        ∫ t in a..s x,F x t=
          (φ x (s x₀) + φ x₀ (s x) + ∫ t in s x₀..s x,F x t - F x₀ t) - φ x₀ (s x₀):=by
      filter_upwards [mem_nhds]
      rintro x ⟨hx:x∈ ball x₀ ε,hsx:s x∈ Ioo a₀ b₀⟩
      have int₁:IntervalIntegrable (F x₀) volume a (s x₀):=hF_int_ball x₀ x₀_in ha hsx₀
      have int₂:IntervalIntegrable (F x₀) volume (s x₀) (s x):=hF_int_ball x₀ x₀_in hsx₀ hsx
      have int₃:IntervalIntegrable (F x) volume a (s x₀):=hF_int_ball x hx ha hsx₀
      have int₄:IntervalIntegrable (F x) volume (s x₀) (s x):=hF_int_ball x hx hsx₀ hsx
      dsimp [φ]
      rw [intervalIntegral.integral_sub int₄ int₂,add_sub,add_right_comm,sub_sub,
        intervalIntegral.integral_add_adjacent_intervals int₃ int₄,
        ← intervalIntegral.integral_add_adjacent_intervals int₁ int₂]
      abel
    apply HasFDerivAt.congr_of_eventuallyEq _ this
    simpa [Pi.sub_def] using ((D₁.add D₂).add D₃).sub (hasFDerivAt_const (φ x₀ (s x₀)) x₀)
variable [FiniteDimensional ℝ H]
lemma hasFDerivAt_parametric_primitive_of_contDiff' {F:H→ ℝ→ E} (hF:ContDiff ℝ 1 ↿F)
    {s:H→ ℝ} (hs:ContDiff ℝ 1 s) (x₀:H) (a:ℝ):
    (IntervalIntegrable (fun t ↦ fderiv ℝ (fun x ↦ F x t) x₀) volume a <| s x₀)∧
      HasFDerivAt (fun x:H ↦ ∫ t in a..s x,F x t)
        ((∫ t in a..s x₀,fderiv ℝ (fun x ↦ F x t) x₀) + ContinuousLinearMap.comp (ContinuousLinearMap.toSpanSingleton ℝ (F x₀ (s x₀))) (fderiv ℝ s x₀)) x₀:=by
  set a₀:=min a (s x₀) - 1
  set b₀:=max a (s x₀) + 1
  have ha:a∈ Ioo a₀ b₀:=by
    dsimp [a₀,b₀]
    constructor
    · linarith [min_le_left a (s x₀)]
    · linarith [le_max_left a (s x₀)]
  have ht₀:s x₀∈ Ioo a₀ b₀:=by
    dsimp [a₀,b₀]
    constructor
    · linarith [min_le_right a (s x₀)]
    · linarith [le_max_right a (s x₀)]
  have cpct:IsCompact (closedBall x₀ 1 ×ˢ Icc a₀ b₀):=
    (ProperSpace.isCompact_closedBall x₀ 1).prod isCompact_Icc
  obtain ⟨K,F_lip⟩: ∃ K,∀ t∈ Ioo a₀ b₀,LipschitzOnWith K (fun x ↦ F x t) (ball x₀ 1):=by
    have conv:Convex ℝ (closedBall x₀ 1 ×ˢ Icc a₀ b₀):=
      (convex_closedBall x₀ 1).prod (convex_Icc a₀ b₀)
    rcases hF.lipschitzOnWith le_rfl conv cpct with ⟨K,hK⟩
    use K
    intro t t_in
    rw [show (fun x:H ↦ F x t)=uncurry F ∘ fun x:H ↦ (x,t) by ext; simp,← mul_one K]
    apply hK.comp (LipschitzWith.prodMk_right t).lipschitzOnWith
    rw [mapsTo_iff_image_subset]
    rintro ⟨x,s⟩ ⟨x',hx,h⟩; cases h
    exact ⟨ball_subset_closedBall hx,mem_Icc_of_Ioo t_in⟩
  have cont_x (x):Continuous (F x):=hF.continuous.comp (Continuous.prodMk_right x)
  have int_Icc (x):IntegrableOn (F x) (Icc a₀ b₀):=(cont_x x).continuousOn.integrableOn_Icc
  have int_Ioo (x):IntegrableOn (F x) (Ioo a₀ b₀):=(int_Icc x).mono_set Ioo_subset_Icc_self
  apply
    hasFDerivAt_parametric_primitive_of_lip' _ _ zero_lt_one ha ht₀
      (fun x _hx ↦ (cont_x x).aestronglyMeasurable) (int_Ioo x₀) (cont_x x₀).continuousAt _ _ _
      (continuousAt_const:(ContinuousAt fun _:ℝ ↦ (K:ℝ)) <| s x₀) fun _t ↦
      NNReal.coe_nonneg K
  · apply ae_of_all
    intro t
    apply (ContDiff.hasStrictFDerivAt _ one_ne_zero).hasFDerivAt
    rw [show (fun x ↦ F x t)=uncurry F ∘ fun x ↦ (x,t) by ext; simp]
    exact hF.comp ((contDiff_prodMk_left t).of_le le_top)
  · exact (ContDiff.hasStrictFDerivAt hs (by simp)).hasFDerivAt
  · rfl
  · apply Continuous.aestronglyMeasurable
    have:
      (fun t ↦ fderiv ℝ (fun x:H ↦ F x t) x₀)=
        (fun φ:H × ℝ→L[ℝ] E ↦ φ.comp (inl ℝ H ℝ)) ∘
          (fderiv ℝ <| uncurry F) ∘ fun t ↦ (x₀,t):=by
      ext t
      have:HasFDerivAt (fun e ↦ F e t) ((fderiv ℝ (uncurry F) (x₀,t)).comp (inl ℝ H ℝ)) x₀:=
        (hF.hasStrictFDerivAt (by norm_num)).hasFDerivAt.comp _ (hasFDerivAt_prodMk_left _ _)
      rw [this.fderiv]
      rfl
    rw [this]
    exact (inl ℝ H ℝ).compRightL.continuous.comp
      ((hF.continuous_fderiv (by norm_num)).comp <| Continuous.prodMk_right x₀)
  · simp_rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards with t t_in
    rw [nnabs_coe K]
    exact F_lip t t_in
  · exact integrableOn_const measure_Ioo_lt_top.ne
end
section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H:Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
open Real ContinuousLinearMap Asymptotics
lemma contDiff_parametric_primitive_of_contDiff' {F:H→ ℝ→ E} {n:ℕ} (hF:ContDiff ℝ n ↿F)
    {s:H→ ℝ} (hs:ContDiff ℝ n s) (a:ℝ):ContDiff ℝ n fun x:H ↦ ∫ t in a..s x,F x t:=by
  induction n generalizing F with
  | zero=>
    rw [Nat.cast_zero,contDiff_zero] at *
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hF hs
  | succ n ih=>
    have hF₁:ContDiff ℝ 1 ↿F:=hF.one_of_succ (n:=n)
    have hs₁:ContDiff ℝ 1 s:=hs.one_of_succ (n:=n)
    have h:
      ∀ x,
        HasFDerivAt (fun x ↦ ∫ t in a..s x,F x t)
          ((∫ t in a..s x,fderiv ℝ (fun x' ↦ F x' t) x) + ContinuousLinearMap.comp (ContinuousLinearMap.toSpanSingleton ℝ (F x (s x))) (fderiv ℝ s x)) x:=
      fun x ↦ (hasFDerivAt_parametric_primitive_of_contDiff' hF₁ hs₁ x a).2
    rw [show ((n + 1:ℕ):WithTop ℕ∞)=n + 1 by rfl] at hs ⊢
    rw [contDiff_succ_iff_fderiv_apply]
    constructor
    · exact fun x₀ ↦ ⟨_,h x₀⟩
    · simp only [WithTop.natCast_ne_top,IsEmpty.forall_iff,true_and]
      intro x
      rw [fderiv_eq h]
      apply ContDiff.add
      · simp only [ContinuousLinearMap.coe_coe]
        have hD':ContDiff ℝ n ↿fun x₀ t ↦ fderiv ℝ (fun x ↦ F x t) x₀:=
          ContDiff.fderiv (hF.comp₂ contDiff_snd contDiff_fst.snd) contDiff_fst le_rfl
        have hD:ContDiff ℝ n ↿fun x' a ↦ (fderiv ℝ (fun e ↦ F e a) x') x:=
          hD'.clm_apply contDiff_const
        convert ih hD hs.of_succ with x'
        refine ContinuousLinearMap.intervalIntegral_apply ?_ x
        exact (continuous_curry x' hD'.continuous).intervalIntegrable _ _
      · exact ((contDiff_succ_iff_fderiv.mp hs).2.2.smulRight
          (hF.of_succ.comp <| contDiff_id.prodMk hs.of_succ)).clm_apply contDiff_const
end
section
universe v u
variable {E:Type u}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H:Type v}
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
lemma contDiff_parametric_primitive_of_contDiff {F:H→ ℝ→ E} {n:ℕ∞} (hF:ContDiff ℝ n ↿F)
    {s:H→ ℝ} (hs:ContDiff ℝ n s) (a:ℝ):ContDiff ℝ n fun x:H ↦ ∫ t in a..s x,F x t:=by
  induction n using WithTop.recTopCoe
  · change ContDiff ℝ ∞ fun x:H ↦ ∫ t in a..s x,F x t
    rw [contDiff_infty]
    intro k
    exact contDiff_parametric_primitive_of_contDiff' (hF.of_le (WithTop.coe_le_coe.mpr le_top)) (hs.of_le (WithTop.coe_le_coe.mpr le_top)) a
  · exact contDiff_parametric_primitive_of_contDiff' hF hs a
lemma contDiff_parametric_primitive_of_contDiff'' {F:H→ ℝ→ E} {n:ℕ∞} (hF:ContDiff ℝ n ↿F)
    (a:ℝ):ContDiff ℝ n fun x:H × ℝ ↦ ∫ t in a..x.2,F x.1 t:=
  have cd:ContDiff ℝ n ↿fun (x:H × ℝ) (t:ℝ) ↦ F x.1 t:=
    hF.comp (contDiff_fst.prodMap contDiff_id)
  contDiff_parametric_primitive_of_contDiff cd contDiff_snd a
lemma contDiff_parametric_integral_of_contDiff {F:H→ ℝ→ E} {n:ℕ∞} (hF:ContDiff ℝ n ↿F)
    (a b:ℝ):ContDiff ℝ n fun x:H ↦ ∫ t in a..b,F x t:=
  contDiff_parametric_primitive_of_contDiff hF contDiff_const a
lemma ContDiff.fderiv_parametric_integral {F:H→ ℝ→ E} (hF:ContDiff ℝ 1 ↿F) (a b:ℝ):
    (fderiv ℝ fun x:H ↦ ∫ t in a..b,F x t)=fun x:H ↦
      ∫ t in a..b,fderiv ℝ (fun x' ↦ F x' t) x:=by
  ext x₀
  obtain ⟨int,h⟩:=hasFDerivAt_parametric_primitive_of_contDiff' hF contDiff_const x₀ a
  rw [h.fderiv,fderiv_fun_const]
  simp only [ContinuousLinearMap.comp_zero,add_zero,Pi.zero_apply]
end
end
section
open Set Function FiniteDimensional Int TopologicalSpace
open scoped Topology unitInterval
variable {K X X' Y Z:Type*}
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F:Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {F':Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
variable (X)
public structure Loop where
  toFun:ℝ→ X
  per': ∀ t,toFun (t + 1)=toFun t
public instance:CoeFun (Loop X) fun _ ↦ ℝ→ X:=
  ⟨fun γ ↦ γ.toFun⟩
initialize_simps_projections Loop (toFun→ apply)
public instance hasUncurryLoop {α:Type*}:HasUncurry (α→ Loop X) (α × ℝ) X:=
  ⟨fun φ p ↦ φ p.1 p.2⟩
variable {X}
namespace Loop
protected theorem coe_mk {γ:ℝ→ X} (h: ∀ t,γ (t + 1)=γ t): ⇑(⟨γ,h⟩:Loop X)=γ:=
  rfl
protected theorem ext: ∀ {γ₁ γ₂:Loop X},(γ₁:ℝ→ X)=γ₂→ γ₁=γ₂
  | ⟨_x,_h1⟩,⟨.(_x),_h2⟩,rfl=>rfl
protected theorem ext_iff {γ₁ γ₂:Loop X}:γ₁=γ₂↔(γ₁:ℝ→ X)=γ₂:=⟨fun h=>h ▸ rfl,Loop.ext⟩
public def const (f:X):Loop X:=
  ⟨fun _ ↦ f,fun _ ↦ rfl⟩
@[simp] theorem const_apply (f:X) (t:ℝ):(const f).toFun t=f:=rfl
public instance Zero [Zero X]:Zero (Loop X):=
  ⟨const 0⟩
@[simp]
lemma zero_fun [_root_.Zero X]:((0:Loop X):ℝ→ X)=(0:ℝ→ X):=
  rfl
@[simp]
lemma const_zero [_root_.Zero X]:const (0:X)=(0:Loop X):=
  rfl
public instance [Inhabited X]:Inhabited (Loop X):=
  ⟨Loop.const default⟩
lemma per (γ:Loop X): ∀ t,γ (t + 1)=γ t:=
  Loop.per' γ
lemma periodic (γ:Loop X):Function.Periodic γ 1:=
  Loop.per' γ
protected theorem one (γ:Loop X):γ 1=γ 0:=by convert γ.per 0; rw [zero_add]
lemma add_nat_eq (γ:Loop X) (t:ℝ): ∀ n:ℕ,γ (t + n)=γ t
  | 0=>by rw [Nat.cast_zero,add_zero]
  | Nat.succ n=>by rw [← γ.add_nat_eq t n,Nat.cast_succ,← add_assoc,γ.per]
lemma add_int_eq (γ:Loop X) (t:ℝ) (n:ℤ):γ (t + n)=γ t:=by
  induction n using Int.induction_on with
  | zero=>norm_cast; rw [add_zero]
  | succ n hn=>rw [← hn,Int.cast_add,← add_assoc,Int.cast_one,γ.per]
  | pred n hn=>rw [← hn,Int.cast_sub,add_sub,Int.cast_one,← γ.per,sub_add_cancel]
lemma fract_eq (γ:Loop X): ∀ t,γ (fract t)=γ t:=by
  intro t
  unfold fract
  rw [sub_eq_add_neg,← Int.cast_neg]
  exact γ.add_int_eq ..
lemma range_eq_image (γ:Loop X):range γ=γ '' I:=by
  apply eq_of_subset_of_subset
  · rw [range_subset_iff]
    exact fun y ↦ ⟨fract y,unitInterval.fract_mem y,γ.fract_eq _⟩
  · rintro y ⟨x,-,hxy⟩
    exact ⟨x,hxy⟩
public def transform (γ:Loop X) (f:X→ X'):Loop X':=
  ⟨fun t ↦ f (γ t),fun t ↦ by rw [γ.per]⟩
public instance Add [Add X]:Add (Loop X):=
  ⟨fun γ₁ γ₂ ↦ ⟨fun t ↦ γ₁ t + γ₂ t,fun t ↦ by simp_rw [Loop.per]⟩⟩
public instance Neg [Neg X]:Neg (Loop X):=
  ⟨fun γ ↦ ⟨fun t ↦ -γ t,fun t ↦ by simp_rw [Loop.per]⟩⟩
public instance [AddCommGroup X]:AddCommGroup (Loop X):=
  { Loop.Add,Loop.Zero,Loop.Neg with
    add_assoc:=fun γ₁ γ₂ γ₃ ↦ Loop.ext (funext fun t=>add_assoc _ _ _)
    add_comm:=fun γ₁ γ₂ ↦ Loop.ext (funext fun t=>add_comm _ _)
    zero_add:=fun γ ↦ Loop.ext (funext fun t=>zero_add _)
    add_zero:=fun γ ↦ Loop.ext (funext fun t=>add_zero _)
    neg_add_cancel:=fun γ ↦ Loop.ext (funext fun t=>neg_add_cancel _)
    nsmul:=nsmulRec
    zsmul:=zsmulRec }
public instance [_root_.Add X]:VAdd X (Loop X):=
  ⟨fun x γ ↦ γ.transform fun y ↦ x + y⟩
@[simp]
lemma vadd_apply [_root_.Add X] {x:X} {γ:Loop X} {t:ℝ}:(x +ᵥ γ) t=x + γ t:=
  rfl
public instance [SMul K X]:SMul K (Loop X):=
  ⟨fun k γ ↦ γ.transform fun y ↦ k • y⟩
public instance [Semiring K] [AddCommGroup X] [Module K X]:Module K (Loop X) where
  one_smul γ:=Loop.ext (funext fun t=>one_smul _ _)
  mul_smul k₁ k₂ γ:=Loop.ext (funext fun t=>mul_smul _ _ _)
  smul_zero k:=Loop.ext (funext fun _=>smul_zero _)
  smul_add k γ₁ γ₂:=Loop.ext (funext fun t=>smul_add _ _ _)
  add_smul k₁ k₂ γ:=Loop.ext (funext fun t=>add_smul _ _ _)
  zero_smul γ:=Loop.ext (funext fun t=>zero_smul _ _)
@[simp]
lemma smul_apply [SMul K X] {k:K} {γ:Loop X} {t:ℝ}:(k • γ) t=k • γ t:=
  rfl
@[simp] theorem _root_.Loop.add_apply [_root_.Add X] {γ₁ γ₂:Loop X} {t:ℝ}:(γ₁ + γ₂).toFun t=γ₁.toFun t + γ₂.toFun t:=rfl
public def reparam {F:Type*} (γ:Loop F) (φ:EquivariantMap):Loop F where
  toFun:=γ ∘ φ
  per' t:=by rw [comp_apply,φ.eqv,γ.per]; rfl
@[simp] theorem reparam_apply {F:Type*} (γ:Loop F) (φ:EquivariantMap) (t:ℝ):(γ.reparam φ).toFun t=γ.toFun (φ t):=rfl
public def IsConst (γ:Loop X):=
  ∀ t s,γ t=γ s
lemma isConst_of_eq {γ:Loop X} {f:X} (H: ∀ t,γ t=f):γ.IsConst:=fun t t' ↦ by
  rw [H,H]
variable [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Z]
public def support (γ:X→ Loop X'):Set X:=
  closure {x | ¬(γ x).IsConst}
omit [TopologicalSpace X'] in
lemma not_mem_support {γ:X→ Loop X'} {x:X} (h: ∀ᶠ y in 𝓝 x,(γ y).IsConst):
    x ∉ Loop.support γ:=by
  intro hx
  rw [support,mem_closure_iff_nhds] at hx
  rcases hx _ h with ⟨z,hz,hz'⟩
  exact hz' hz
public noncomputable def ofPath {x:X} (γ:Path x x):Loop X where
  toFun t:=γ.extend (fract t)
  per' t:=by rw [fract_add_one]
@[simp] theorem ofPath_apply {x:X} (γ:Path x x) (t:ℝ):(ofPath γ).toFun t=γ.extend (fract t):=rfl
@[simp]
lemma range_ofPath {x:X} (γ:Path x x):range (ofPath γ)=range γ:=by
  rw [Loop.range_eq_image,ofPath,image_eq_range]
  apply congrArg
  ext t
  by_cases ht1:t.val=1
  · have:t=⟨1,right_mem_Icc.mpr zero_le_one⟩:=Subtype.ext ht1
    rw [this]
    norm_cast
    simp only [fract,floor_one,Path.extend_zero,Int.cast_one,sub_self]
    exact γ.target.symm
  · change (t:ℝ)≠ 1 at ht1
    have:fract ↑t=t.val:=by
      rw [fract_eq_iff]
      refine ⟨t.2.1,t.2.2.lt_of_ne ht1,⟨0,?_⟩⟩
      rw [Int.cast_zero,sub_self]
    simp only [this,γ.extend_apply t.2]
lemma _root_.Continuous.ofPath (x:X→ Y) (t:X→ ℝ) (γ: ∀ i,Path (x i) (x i))
    (hγ:Continuous ↿γ) (ht:Continuous t):Continuous fun i ↦ ofPath (γ i) (t i):=by
  change Continuous fun i ↦ (fun s ↦ (γ s).extend) i (fract (t i))
  refine ContinuousOn.comp_fract ?_ ht ?_
  · have:Continuous (fun x:X × ℝ ↦ (x.1,projIcc 0 1 zero_le_one x.2)):=
      continuous_id.prodMap continuous_projIcc
    exact (hγ.comp this).continuousOn
  · simp only [Icc.mk_zero,zero_le_one,Path.target,Path.extend_apply,imp_true_iff,
      Path.source,right_mem_Icc,left_mem_Icc,Icc.mk_one]
lemma ofPath_continuous_family {x:Y} (γ:X→ Path x x) (h:Continuous ↿γ):
    Continuous ↿fun s ↦ ofPath <| γ s:=
  Continuous.ofPath _ _ (fun i:X × ℝ ↦ γ i.1) (h.comp <| continuous_fst.prodMap continuous_id)
    continuous_snd
public def roundTrip {x y:X} (γ:Path x y):Loop X:=
  ofPath (γ.trans γ.symm)
lemma roundTrip_range {x y:X} {γ:Path x y}:range (roundTrip γ)=range γ:=by
  simp [roundTrip,range_ofPath,Path.trans_range,Path.symm_range]
lemma roundTrip_based_at {x y:X} {γ:Path x y}:roundTrip γ 0=x:=by
  simp [roundTrip,ofPath,fract_zero]
lemma roundTrip_eq {x y x' y':X} {γ:Path x y} {γ':Path x' y'} (h: ∀ s,γ s=γ' s):
    roundTrip γ=roundTrip γ':=by
  obtain rfl:x=x':=γ.source.symm.trans ((h 0).trans γ'.source)
  obtain rfl:y=y':=γ.target.symm.trans ((h 1).trans γ'.target)
  obtain rfl:γ=γ':=by ext; apply h
  rfl
public noncomputable def roundTripFamily {x y:X} (γ:Path x y):ℝ→ Loop X:=
  have key: ∀ {t},x=γ.extend (min 0 t):=(γ.extend_of_le_zero <| min_le_left _ _).symm
  fun t ↦ roundTrip ((γ.truncate 0 t).cast key rfl)
lemma roundTripFamily_continuous {x y:X} {γ:Path x y}:Continuous ↿(roundTripFamily γ):=
  ofPath_continuous_family _
    (Path.trans_continuous_family _ (γ.truncate_const_continuous_family 0) _ <|
      Path.symm_continuous_family _ <|
        (by continuity))
lemma roundTripFamily_based_at {x y:X} {γ:Path x y}: ∀ t,(roundTripFamily γ) t 0=x:=
  fun _ ↦ roundTrip_based_at
lemma roundTripFamily_zero {x y:X} {γ:Path x y}:
    (roundTripFamily γ) 0=ofPath (Path.refl x):=by
  simp only [roundTripFamily,roundTrip,Path.truncate_zero_zero,ofPath]
  congr with t
  simp [← Path.cast_symm,← Path.cast_trans]
lemma roundTripFamily_one {x y:X} {γ:Path x y}:(roundTripFamily γ) 1=roundTrip γ:=by
  simp only [roundTripFamily,roundTrip,Path.truncate_zero_one,ofPath]
  rfl
section Average
public noncomputable def average (γ:Loop F):F:=
  ∫ x in (0:ℝ)..1,γ x
@[simp]
lemma zero_average:average (0:Loop F)=0:=
  intervalIntegral.integral_zero
lemma isConst_iff_forall_avg [CompleteSpace F] {γ:Loop F}:
    γ.IsConst↔ ∀ t,γ t=γ.average:=by
  constructor <;> intro h
  · intro t
    have:γ=Loop.const (γ t):=Loop.ext (funext fun s=>
      h s t)
    rw [this]
    simp [average,const_apply,intervalIntegral.integral_const,one_smul,sub_zero]
  · exact isConst_of_eq h
@[simp]
lemma average_const [CompleteSpace F] {f:F}:(const f).average=f:=by simp [Loop.average]
open MeasureTheory
@[simp]
lemma zlM {γ₁ γ₂:Loop F} (hγ₁:IntervalIntegrable γ₁ volume 0 1)
    (hγ₂:IntervalIntegrable γ₂ volume 0 1):(γ₁ + γ₂).average=γ₁.average + γ₂.average:=by
  change ∫ x in (0:ℝ)..1,(γ₁.toFun x + γ₂.toFun x)=_
  rw [intervalIntegral.integral_add hγ₁ hγ₂]; rfl
@[simp]
lemma average_smul {γ:Loop F} {c:ℝ}:(c • γ).average=c • γ.average:=by
  simp [Loop.average,intervalIntegral.integral_smul]
lemma isConst_iff_const_avg [CompleteSpace F] {γ:Loop F}:γ.IsConst↔γ=const γ.average:=by
  rw [Loop.isConst_iff_forall_avg,Loop.ext_iff,funext_iff]; rfl
omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
lemma isConst_of_not_mem_support {γ:X→ Loop F} {x:X} (hx:x ∉ support γ):
    (γ x).IsConst:=by
  by_contra H
  exact hx (subset_closure H)
lemma continuous_average {E:Type*} [TopologicalSpace E]
    {γ:E→ Loop F} (hγ_cont:Continuous ↿γ):
    Continuous fun x ↦ (γ x).average:=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by apply hγ_cont) _ _
public def normalize (γ:Loop F):Loop F where
  toFun t:=γ t - γ.average
  per' t:=by simp [γ.per]
@[simp]
lemma normalize_apply (γ:Loop F) (t:ℝ):Loop.normalize γ t=γ t - γ.average:=
  rfl
@[simp]
lemma normalize_of_isConst [CompleteSpace F] {γ:Loop F} (h:γ.IsConst):γ.normalize=0:=by
  apply Loop.ext; funext t
  simp [isConst_iff_forall_avg.mp h]
end Average
end Loop
section C1
variable (π:E→ ℝ) (N:ℝ) (γ:E→ Loop F) (hγ:IsCompact (Loop.support γ))
public def Loop.diff (γ:E→ Loop F) (e:E):Loop (E→L[ℝ] F) where
  toFun t:=partialFDerivFst ℝ (fun e t ↦ γ e t) e t
  per' t:=by simp only [partialFDerivFst,Loop.per]
@[simp]
lemma Loop.diff_apply (γ:E→ Loop F) (e:E) (t:ℝ):
    Loop.diff γ e t=partialFDerivFst ℝ (fun e t ↦ γ e t) e t:=
  rfl
lemma Loop.continuous_diff {γ:E→ Loop F} (h:ContDiff ℝ 1 ↿γ):Continuous ↿(Loop.diff γ):=
  ContDiff.continuous_partial_fst (h:_)
lemma ContDiff.partial_loop {γ:E→ Loop F} {n:ℕ∞} (hγ_diff:ContDiff ℝ n ↿γ):
    ∀ t,ContDiff ℝ n fun e ↦ γ e t:=fun t=>hγ_diff.comp (contDiff_id.prodMk contDiff_const)
variable [FiniteDimensional ℝ F]
lemma Loop.support_diff {γ:E→ Loop F}:Loop.support (Loop.diff γ) ⊆ Loop.support γ:=by
  intro x hx
  refine mem_closure_iff_nhds.mpr fun U hU=> ?_
  by_contra hempty
  have hsub: ∀ y∈ U,(γ y).IsConst:=fun y hy=>by
    by_contra hnc; exact hempty ⟨y,hy,hnc⟩
  obtain ⟨V,hVU,hVop,hxV⟩:=mem_nhds_iff.mp hU
  obtain ⟨y,hyV,hnd⟩:=mem_closure_iff_nhds.mp hx V (hVop.mem_nhds hxV)
  apply hnd
  have Hy: ∀ t,(fun z ↦ γ z t)=ᶠ[𝓝 y] fun z ↦ (γ z).average:=
    fun t ↦ Filter.mem_of_superset (hVop.mem_nhds hyV)
      (fun z hz ↦ Loop.isConst_iff_forall_avg.mp (hsub z (hVU hz)) t)
  have hconst: ∀ t:ℝ,Loop.diff γ y t=fderiv ℝ (fun z:E ↦ (γ z).average) y:=
    fun t ↦ (Hy t).fderiv_eq
  intro t s
  simp only [hconst]
variable [FiniteDimensional ℝ E]
lemma Loop.average_diff {γ:E→ Loop F} (hγ_diff:ContDiff ℝ 1 ↿γ) (e:E):
    (Loop.diff γ e).average=fderiv ℝ (fun e ↦ (γ e).average) e:=by
  change ContDiff ℝ 1 ↿fun (e:E) (t:ℝ) ↦ γ e t at hγ_diff
  simp only [Loop.average,hγ_diff.fderiv_parametric_integral]
  rfl
lemma ContDiff.loop_average {γ:E→ Loop F} {n:ℕ∞} (hγ_diff:ContDiff ℝ n ↿γ):
    ContDiff ℝ n fun e ↦ (γ e).average:=contDiff_parametric_integral_of_contDiff hγ_diff 0 1
lemma Loop.diff_normalize {γ:E→ Loop F} (hγ_diff:ContDiff ℝ 1 ↿γ) (e:E):
    (Loop.diff γ e).normalize=Loop.diff (fun e ↦ (γ e).normalize) e:=by
  apply Loop.ext; funext t; ext x
  simp only [Loop.diff_apply,Loop.normalize_apply,partialFDerivFst]
  rw [fderiv_fun_sub ((hγ_diff.partial_loop t).differentiable (by simp)).differentiableAt,
    Loop.average_diff hγ_diff]
  exact (hγ_diff.loop_average.differentiable (by simp)).differentiableAt
variable {γ}
lemma contDiff_average {n:ℕ∞} (hγ_diff:ContDiff ℝ n ↿γ):ContDiff ℝ n fun x ↦ (γ x).average:=contDiff_parametric_integral_of_contDiff hγ_diff 0 1
lemma contDiff_sub_average {n:ℕ∞} (hγ_diff:ContDiff ℝ n ↿γ):
    ContDiff ℝ n ↿fun (x:E) (t:ℝ) ↦ (γ x) t - (γ x).average:=hγ_diff.sub ((contDiff_average hγ_diff).comp contDiff_fst)
end C1
end
section
open Set Function Filter TopologicalSpace Int
open scoped Topology
section OnePeriodic
variable {α:Type*}
public def ℤSubℝ:AddSubgroup ℝ:=AddMonoidHom.range (Int.castAddHom ℝ)
public abbrev transOne:Setoid ℝ:=QuotientAddGroup.leftRel ℤSubℝ
public def OnePeriodic (f:ℝ→ α):Prop:=Periodic f 1
lemma OnePeriodic.add_nat {f:ℝ→ α} (h:OnePeriodic f) (k:ℕ) (x:ℝ):f (x + k)=f x:=by
  simpa using h.nat_mul k x
lemma OnePeriodic.add_int {f:ℝ→ α} (h:OnePeriodic f) (k:ℤ) (x:ℝ):f (x + k)=f x:=by
  simpa using h.int_mul k x
public def 𝕊₁:=
  Quotient transOne
public instance:TopologicalSpace 𝕊₁:=inferInstanceAs (TopologicalSpace (Quotient transOne))
public instance:Inhabited 𝕊₁:=⟨Quotient.mk transOne 0⟩
lemma transOne_rel_iff {a b:ℝ}:transOne.r a b↔ ∃ k:ℤ,b=a + k:=by
  refine QuotientAddGroup.leftRel_apply.trans (exists_congr fun k ↦ ?_)
  rw [coe_castAddHom,eq_neg_add_iff_add_eq,eq_comm]
section
local instance:Setoid ℝ:=transOne
public def proj𝕊₁:ℝ→ 𝕊₁:=
  Quotient.mk'
@[simp]
lemma proj𝕊₁_add_int (t:ℝ) (k:ℤ):proj𝕊₁ (t + k)=proj𝕊₁ t:=
  (Quotient.sound (transOne_rel_iff.mpr ⟨k,rfl⟩)).symm
public def 𝕊₁.repr (x:𝕊₁):ℝ:=
  let t:=Quotient.out x
  fract t
lemma 𝕊₁.repr_mem (x:𝕊₁):x.repr∈ (Ico 0 1:Set ℝ):=
  ⟨fract_nonneg _,fract_lt_one _⟩
lemma 𝕊₁.proj_repr (x:𝕊₁):proj𝕊₁ x.repr=x:=by
  symm
  conv_lhs=>rw [← Quotient.out_eq x]
  rw [← fract_add_floor (Quotient.out x)]
  apply proj𝕊₁_add_int
lemma image_proj𝕊₁_Ico:proj𝕊₁ '' Ico 0 1=univ:=by
  rw [eq_univ_iff_forall]
  exact fun x ↦ ⟨x.repr,x.repr_mem,x.proj_repr⟩
lemma image_proj𝕊₁_Icc:proj𝕊₁ '' Icc 0 1=univ:=
  eq_univ_of_subset (image_mono Ico_subset_Icc_self) image_proj𝕊₁_Ico
lemma isOpenQuotientMap_proj𝕊₁:IsOpenQuotientMap proj𝕊₁:=QuotientAddGroup.isOpenQuotientMap_mk
lemma continuous_proj𝕊₁:Continuous proj𝕊₁:=isOpenQuotientMap_proj𝕊₁.continuous
lemma isOpenMap_proj𝕊₁:IsOpenMap proj𝕊₁:=isOpenQuotientMap_proj𝕊₁.isOpenMap
lemma quotientMap_id_proj𝕊₁ {X:Type*} [TopologicalSpace X]:
    Topology.IsQuotientMap fun p:X × ℝ ↦ (p.1,proj𝕊₁ p.2):=
  (IsOpenMap.id.prodMap isOpenMap_proj𝕊₁).isQuotientMap (continuous_id.prodMap continuous_proj𝕊₁)
    (surjective_id.prodMap Quotient.exists_rep)
public def OnePeriodic.lift {f:ℝ→ α} (h:OnePeriodic f):𝕊₁→ α:=
  Quotient.lift f (by intro a b hab; rcases transOne_rel_iff.mp hab with ⟨k,rfl⟩; rw [h.add_int])
end
public instance:CompactSpace 𝕊₁:=
  ⟨by rw [← image_proj𝕊₁_Icc]; exact isCompact_Icc.image continuous_proj𝕊₁⟩
lemma isClosed_int:IsClosed (range ((↑):ℤ→ ℝ)):=
  Int.isClosedEmbedding_coe_real.isClosed_range
public instance:T2Space 𝕊₁:=by
  rw [t2Space_iff_of_isOpenQuotientMap isOpenQuotientMap_proj𝕊₁]
  have:{q:ℝ × ℝ | proj𝕊₁ q.fst=proj𝕊₁ q.snd}={q:ℝ × ℝ | ∃ k:ℤ,q.2=q.1 + k}:=by
    ext ⟨a,b⟩
    exact Quotient.eq''.trans transOne_rel_iff
  have:{q:ℝ × ℝ | proj𝕊₁ q.fst=proj𝕊₁ q.snd}=
      (fun q:ℝ × ℝ ↦ q.2 - q.1) ⁻¹' (range <| ((↑):ℤ→ ℝ)):=by
    rw [this]
    ext ⟨a,b⟩
    refine exists_congr fun k ↦ ?_
    conv_rhs=>rw [eq_comm,sub_eq_iff_eq_add']
  rw [this]
  exact IsClosed.preimage (continuous_snd.sub continuous_fst) isClosed_int
variable {X E:Type*} [TopologicalSpace X] [NormedAddCommGroup E]
lemma Continuous.bounded_on_compact_of_onePeriodic {f:X→ ℝ→ E} (cont:Continuous ↿f)
    (hper: ∀ x,OnePeriodic (f x)) {K:Set X} (hK:IsCompact K):
    ∃ C,∀ x∈ K,∀ t,‖f x t‖ ≤ C:=by
  let F:X × 𝕊₁→ E:=fun p:X × 𝕊₁ ↦ (hper p.1).lift p.2
  have Fcont:Continuous F:=by
    have qm:Topology.IsQuotientMap fun p:X × ℝ ↦ (p.1,proj𝕊₁ p.2):=quotientMap_id_proj𝕊₁
    have: ↿f=F ∘ fun p:X × ℝ ↦ (p.1,proj𝕊₁ p.2):=by ext p; rfl
    rwa [this,← qm.continuous_iff] at cont
  obtain ⟨C,hC⟩:=
    (hK.prod isCompact_univ).bddAbove_image (continuous_norm.comp Fcont).continuousOn
  exact ⟨C,fun x x_in t ↦ hC ⟨(x,proj𝕊₁ t),⟨x_in,mem_univ _⟩,rfl⟩⟩
lemma Continuous.bounded_of_onePeriodic_of_compact {f:X→ ℝ→ E} (cont:Continuous ↿f)
    (hper: ∀ x,OnePeriodic (f x)) {K:Set X} (hK:IsCompact K)
    (hfK: ∀ x ∉ K,f x=0): ∃ C,∀ x t,‖f x t‖ ≤ C:=by
  obtain ⟨C,hC⟩:=cont.bounded_on_compact_of_onePeriodic hper hK
  refine ⟨max C 0,fun x t ↦ ?_⟩
  by_cases hx:x∈ K
  · exact le_max_of_le_left (hC x hx t)
  · simp [hfK,hx]
end OnePeriodic
end
section
variable (X:Type*) [TopologicalSpace X]
namespace Borelize
scoped instance instMeasurableSpaceBorelize:MeasurableSpace X:=borel X
end Borelize
lemma borelSpace_borel:@BorelSpace X _ (borel X):=
  letI:=borel X; ⟨rfl⟩
namespace Borelize
scoped instance instBorelSpaceBorelize:@BorelSpace X _ (borel X):=borelSpace_borel X
end Borelize
end
section
open Set Function Filter MeasureTheory ContinuousLinearMap
open scoped Topology unitInterval
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G:Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {H:Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  {π:E→L[ℝ] ℝ} (N:ℝ) (γ:E→ Loop F)
open scoped Borelize
public def corrugation (π:E→L[ℝ] ℝ) (N:ℝ) (γ:E→ Loop F):E→ F:=fun x ↦
  (1 / N) • ∫ t in (0)..N * π x,γ x t - (γ x).average
lemma per_corrugation (γ:Loop F) (hγ: ∀ s t,IntervalIntegrable γ volume s t):
    OnePeriodic fun s ↦ ∫ t in (0)..s,γ t - γ.average:=by
  have int_avg: ∀ s t,IntervalIntegrable (fun _:ℝ ↦ γ.average) volume s t:=fun s t ↦
    intervalIntegrable_const
  intro s
  have int₁:IntervalIntegrable (fun t ↦ γ t - γ.average) volume 0 s:=(hγ _ _).sub (int_avg _ _)
  have int₂:IntervalIntegrable (fun t ↦ γ t - γ.average) volume s (s + 1):=
    (hγ _ _).sub (int_avg _ _)
  have int₃:IntervalIntegrable γ volume s (s + 1):=hγ _ _
  have int₄:IntervalIntegrable (fun _ ↦ γ.average) volume s (s + 1):=int_avg _ _
  dsimp only
  rw [← intervalIntegral.integral_add_adjacent_intervals int₁ int₂,
    intervalIntegral.integral_sub int₃ int₄,γ.periodic.intervalIntegral_add_eq s 0,zero_add,
    Loop.average]
  simp only [add_zero,add_tsub_cancel_left,intervalIntegral.integral_const,one_smul,sub_self]
@[simp]
lemma corrugation_const {x:E} (h:(γ x).IsConst):corrugation π N γ x=0:=by
  unfold corrugation
  rw [Loop.isConst_iff_const_avg] at h
  rw [h]
  simp only [intervalIntegral.integral_const,Loop.const_apply,Loop.average_const,
    smul_zero,sub_self]
variable (π)
lemma corrugation.support:support (corrugation π N γ) ⊆ Loop.support γ:=fun x x_in ↦ by
  apply subset_closure
  intro h
  apply x_in
  simp [h]
lemma corrugation_eq_zero (x) (H:x ∉ Loop.support γ):corrugation π N γ x=0:=
  notMem_support.mp fun hx ↦ H (corrugation.support π N γ hx)
open intervalIntegral in
lemma corrugation.c0_small_on
    {γ:ℝ→ E→ Loop F} {K:Set E} (hK:IsCompact K) (h_le: ∀ x,∀ t≤ 0,γ t x=γ 0 x)
    (h_ge: ∀ x,∀ t≥ 1,γ t x=γ 1 x) (hγ_cont:Continuous ↿γ) {ε:ℝ} (ε_pos:0 < ε):
    ∀ᶠ N in atTop,∀ x∈ K,∀ (t),‖corrugation π N (γ t) x‖ < ε:=by
  set φ:=fun (q:ℝ × E) t ↦ ∫ t in (0)..t,(γ q.1 q.2) t - (γ q.1 q.2).average
  have cont':Continuous ↿φ:=by
    refine continuous_parametric_intervalIntegral_of_continuous ?_ continuous_snd
    refine (hγ_cont.comp₃ continuous_fst.fst.fst continuous_fst.fst.snd continuous_snd).sub ?_
    refine Loop.continuous_average ?_
    exact hγ_cont.comp₃ continuous_fst.fst.fst.fst continuous_fst.fst.fst.snd continuous_snd
  have hper: ∀ q,OnePeriodic (φ q):=fun _ ↦ per_corrugation _ fun _ _ ↦
    (hγ_cont.comp₃ continuous_const continuous_const continuous_id).intervalIntegrable _ _
  rcases cont'.bounded_on_compact_of_onePeriodic hper ((isCompact_Icc:IsCompact I).prod hK)
    with ⟨C,hC⟩
  · apply (const_mul_one_div_lt ε_pos C).mono
    intro N hN x hx t
    rw [corrugation,norm_smul,mul_comm]
    apply (mul_le_mul_of_nonneg_right _ (norm_nonneg <| 1 / N)).trans_lt hN
    obtain (ht | ht):=le_or_gt t 0
    · rw [h_le x t ht]
      apply hC (0,x)
      simp [hx]
    · obtain (ht' | ht'):=le_or_gt 1 t
      · rw [h_ge x t ht']
        apply hC (1,x)
        simp [hx]
      · exact hC (t,x) (mk_mem_prod ⟨ht.le,ht'.le⟩ hx) _
variable {γ}
lemma corrugation.contDiff' {n:ℕ∞} {γ:G→ E→ Loop F} (hγ_diff:ContDiff ℝ n ↿γ) {x:H→ E}
    (hx:ContDiff ℝ n x) {g:H→ G} (hg:ContDiff ℝ n g):ContDiff ℝ n fun h ↦ corrugation π N (γ <| g h) <| x h:=by
  apply ContDiff.const_smul
  apply contDiff_parametric_primitive_of_contDiff
  · apply ContDiff.sub
    · exact hγ_diff.comp₃ hg.fst' hx.fst' contDiff_snd
    · apply contDiff_average
      exact hγ_diff.comp₃ hg.fst'.fst' hx.fst'.fst' contDiff_snd
  · exact contDiff_const.mul (π.contDiff.comp hx)
lemma corrugation.contDiff [FiniteDimensional ℝ E] {n:ℕ∞} (hγ_diff:ContDiff ℝ n ↿γ):ContDiff ℝ n (corrugation π N γ):=
  (contDiff_parametric_primitive_of_contDiff (contDiff_sub_average hγ_diff)
    (π.contDiff.const_smul N) 0).const_smul _
public def corrugation.remainder (π:E→ ℝ) (N:ℝ) (γ:E→ Loop F):E→ E→L[ℝ] F:=fun x ↦
  (1 / N) • ∫ t in (0)..N * π x,partialFDerivFst ℝ (fun x t ↦ (γ x).normalize t) x t
variable [FiniteDimensional ℝ E]
lemma remainder_eq (N:ℝ) {γ:E→ Loop F} (h:ContDiff ℝ 1 ↿γ):
    corrugation.remainder π N γ=fun x ↦ (1 / N) • ∫ t in (0)..N * π x,(Loop.diff γ x).normalize t:=by
  simp_rw [Loop.diff_normalize h]; rfl
lemma remainder_eq_corrugation (N:ℝ) {γ:E→ Loop F} (h:ContDiff ℝ 1 ↿γ):
    corrugation.remainder π N γ=corrugation π N fun x ↦ Loop.diff γ x:=
  remainder_eq _ _ h
@[simp]
lemma remainder_eq_zero (N:ℝ) {γ:E→ Loop F} (h:ContDiff ℝ 1 ↿γ) {x:E} (hx:x ∉ Loop.support γ):
    corrugation.remainder π N γ x=0:=by
  have hx':x ∉ Loop.support (Loop.diff γ):=fun h ↦ hx <| Loop.support_diff h
  simp [remainder_eq π N h,Loop.normalize_of_isConst (Loop.isConst_of_not_mem_support hx')]
lemma corrugation.fderiv_eq {N:ℝ} (hN:N≠ 0) (hγ_diff:ContDiff ℝ 1 ↿γ):
    fderiv ℝ (corrugation π N γ)=fun x:E ↦ (ContinuousLinearMap.comp (ContinuousLinearMap.toSpanSingleton ℝ (γ x (N * π x) - (γ x).average)) π) + corrugation.remainder π N γ x:=by
  ext1 x₀
  have hπ_diff:ContDiff ℝ 1 π:=π.contDiff
  have diff:=contDiff_sub_average hγ_diff
  have key:=(hasFDerivAt_parametric_primitive_of_contDiff' diff (hπ_diff.const_smul N) x₀ 0).2
  erw [fderiv_const_smul key.differentiableAt,key.fderiv,smul_add,add_comm]
  congr 1
  rw [fderiv_fun_const_smul (hπ_diff.differentiable (by simp)).differentiableAt N,π.fderiv]
  simp only [smul_smul,inv_mul_cancel₀ hN,one_div,smul_eq_mul,one_smul,
    ContinuousLinearMap.comp_smul]
lemma corrugation.fderiv_apply (hN:N≠ 0) (hγ_diff:ContDiff ℝ 1 ↿γ) (x v:E):
    fderiv ℝ (corrugation π N γ) x v=π v • (γ x (N * π x) - (γ x).average) + corrugation.remainder π N γ x v:=by
  simp only [corrugation.fderiv_eq _ hN hγ_diff,toSpanSingleton_apply,add_apply,
    ContinuousLinearMap.comp_apply]
lemma fderiv_corrugated_map (hN:N≠ 0) (hγ_diff:ContDiff ℝ 1 ↿γ) {f:E→ F} (hf:ContDiff ℝ 1 f)
    (p:DualPair E) {x} (hfγ:(γ x).average=fderiv ℝ f x p.v):
    fderiv ℝ (f + corrugation p.π N γ) x=
      p.update (fderiv ℝ f x) (γ x (N * p.π x)) + corrugation.remainder p.π N γ x:=by
  ext v
  erw [fderiv_add (hf.differentiable (by simp)).differentiableAt
      ((corrugation.contDiff _ N hγ_diff).differentiable (by simp)).differentiableAt]
  simp_rw [add_apply,corrugation.fderiv_apply _ N hN hγ_diff,hfγ,
    DualPair.update,add_apply,p.π.comp_toSpanSingleton_apply,add_assoc]
open scoped ContDiff
lemma Remainder.smooth {γ:G→ E→ Loop F} (hγ_diff:ContDiff ℝ ∞ ↿γ) {x:H→ E} (hx:ContDiff ℝ ∞ x)
    {g:H→ G} (hg:ContDiff ℝ ∞ g):ContDiff ℝ ∞ fun h ↦ corrugation.remainder π N (γ <| g h) <| x h:=by
  apply ContDiff.const_smul
  apply contDiff_parametric_primitive_of_contDiff
  · let ψ:E→ H × ℝ→ F:=fun x q ↦ (γ (g q.1) x).normalize q.2
    change  ContDiff ℝ ∞ fun q:H × ℝ ↦ partialFDerivFst ℝ ψ (x q.1) (q.1,q.2)
    refine (ContDiff.contDiff_top_partial_fst ?_).comp₂ hx.fst' (contDiff_fst.prodMk contDiff_snd)
    apply ContDiff.sub
    · apply hγ_diff.comp₃ hg.fst'.snd' contDiff_fst contDiff_snd.snd
    · apply contDiff_average
      exact hγ_diff.comp₃ hg.fst'.snd'.fst' contDiff_fst.fst' contDiff_snd
  · exact contDiff_const.mul (π.contDiff.comp hx)
lemma remainder_c0_small_on {K:Set E} (hK:IsCompact K) (hγ_diff:ContDiff ℝ 1 ↿γ) {ε:ℝ}
    (ε_pos:0 < ε): ∀ᶠ N in atTop,∀ x∈ K,‖corrugation.remainder π N γ x‖ < ε:=by
  simp_rw [fun N ↦ remainder_eq π N hγ_diff]
  let g:ℝ→ E→ Loop (E→L[ℝ] F):=fun _ ↦ Loop.diff γ
  have g_le: ∀ (x) (t:ℝ),t≤ 0→ g t x=g 0 x:=fun _ _ _ ↦ rfl
  have g_ge: ∀ (x) (t:ℝ),t≥ 1→ g t x=g 1 x:=fun _ _ _ ↦ rfl
  have g_cont:Continuous ↿g:=(Loop.continuous_diff hγ_diff).snd'
  apply (corrugation.c0_small_on _ hK g_le g_ge g_cont ε_pos).mono
  intro N H x x_in
  exact H x x_in 0
end
section
open scoped Topology Filter ContDiff
open Function
section
universe u₁ u₂ u₃ u₄ u₅
open ContinuousLinearMap
variable {𝕜:Type u₁} [NontriviallyNormedField 𝕜]
  {M₁:Type u₂} [NormedAddCommGroup M₁] [NormedSpace 𝕜 M₁]
  {M₂:Type u₃} [NormedAddCommGroup M₂] [NormedSpace 𝕜 M₂]
  {M₃:Type u₄} [NormedAddCommGroup M₃] [NormedSpace 𝕜 M₃]
  {M₄:Type u₅} [NormedAddCommGroup M₄] [NormedSpace 𝕜 M₄]
public def ContinuousLinearMap.blocks (A:M₁→L[𝕜] M₃) (B:M₂→L[𝕜] M₃) (C:M₁→L[𝕜] M₄)
    (D:M₂→L[𝕜] M₄):M₁ × M₂→L[𝕜] M₃ × M₄:=
  (A.coprod B).prod (C.coprod D)
public def ContinuousLinearEquiv.lowerTriangular (A:M₁ ≃L[𝕜] M₃) (C:M₁→L[𝕜] M₄) (D:M₂ ≃L[𝕜] M₄):
    (M₁ × M₂) ≃L[𝕜] M₃ × M₄:=
  ContinuousLinearEquiv.equivOfInverse (((A:M₁→L[𝕜] M₃).comp (fst 𝕜 M₁ M₂)).prod (C.coprod D))
    (((A.symm:M₃→L[𝕜] M₁).comp (fst 𝕜 M₃ M₄)).prod
      ((-((D.symm:M₄→L[𝕜] M₂).comp C).comp (A.symm:M₃→L[𝕜] M₁)).coprod D.symm))
    (fun ⟨x,y⟩ ↦ by simp)
    fun ⟨x,y⟩ ↦ by simp
lemma ContinuousLinearEquiv.continuous_lowerTriangular {X:Type*} [TopologicalSpace X]
    {A:X→ M₁ ≃L[𝕜] M₃} {C:X→ M₁→L[𝕜] M₄} {D:X→ M₂ ≃L[𝕜] M₄}
    (hA:Continuous fun x ↦ (A x:M₁→L[𝕜] M₃)) (hC:Continuous C)
    (hD:Continuous fun x ↦ (D x:M₂→L[𝕜] M₄)):
    Continuous fun x ↦ ((A x).lowerTriangular (C x) (D x):M₁ × M₂→L[𝕜] M₃ × M₄):=
  (hA.compL continuous_const).prodL (hC.coprodL hD)
end
section
variable (𝕜:Type*) [NontriviallyNormedField 𝕜] {E:Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {F:Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {G:Type*}
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] {n:WithTop ℕ∞}
public def StrictDifferentiableAt (f:E→ F) (x):=
  ∃ φ:E→L[𝕜] F,HasStrictFDerivAt f φ x
public def StrictDifferentiable (f:E→ F):=
  ∀ x,StrictDifferentiableAt 𝕜 f x
variable {𝕜}
lemma StrictDifferentiableAt.differentiableAt {f:E→ F} {x:E}
    (h:StrictDifferentiableAt 𝕜 f x):DifferentiableAt 𝕜 f x:=
  Exists.elim h fun φ hφ ↦ ⟨φ,hφ.hasFDerivAt⟩
lemma DifferentiableAt.hasFDerivAt_coprod_partial {f:E→ F→ G} {x:E} {y:F}
    (hf:DifferentiableAt 𝕜 (uncurry f) (x,y)):
    HasFDerivAt (uncurry f)
      ((partialFDerivFst 𝕜 f x y).coprod (partialFDerivSnd 𝕜 f x y)) (x,y):=by
  rcases hf with ⟨θ,hθ⟩
  rwa [fderiv_partial_fst hθ,fderiv_partial_snd hθ,θ.coprod_comp_inl_inr]
lemma DifferentiableAt.hasFDerivAt_coprod {f:E→ F→ G} {x:E} {y:F}
    (hf:DifferentiableAt 𝕜 (uncurry f) (x,y)) {φ:E→L[𝕜] G} {ψ:F→L[𝕜] G}
    (hφ:HasFDerivAt (fun p ↦ f p y) φ x) (hψ:HasFDerivAt (f x) ψ y):
    HasFDerivAt (uncurry f) (φ.coprod ψ) (x,y):=by
  rw [hφ.unique hf.hasFDerivAt_partial_fst,hψ.unique hf.hasFDerivAt_partial_snd]
  exact hf.hasFDerivAt_coprod_partial
variable [CompleteSpace E]
lemma Homeomorph.contDiffAt_symm (f:Homeomorph E F) {f₀':E ≃L[𝕜] F} {a:F}
    (hf':HasFDerivAt f (f₀':E→L[𝕜] F) (f.symm a)) (hf:ContDiffAt 𝕜 n f (f.symm a)):
    ContDiffAt 𝕜 n f.symm a:=
  f.toOpenPartialHomeomorph.contDiffAt_symm trivial hf' hf
lemma Equiv.continuous_symm_of_contDiff (φ:E ≃ F) {Dφ:E→ E ≃L[𝕜] F}
    (hφ: ∀ x,HasStrictFDerivAt φ (Dφ x:E→L[𝕜] F) x):Continuous φ.symm:=by
  rw [continuous_iff_continuousAt]
  intro x
  let y:=φ.symm x
  let g:=(hφ y).localInverse φ (Dφ y) y
  rw [← φ.apply_symm_apply x]
  have ev_eq:g=ᶠ[𝓝 (φ y)] φ.symm:=by
    apply (hφ y).eventually_right_inverse.mono
    rintro x (hx:φ (g x)=x)
    exact (Equiv.eq_symm_apply φ).mpr hx
  apply ContinuousAt.congr _ ev_eq
  apply (hφ y).localInverse_continuousAt
public def Equiv.toHomeomorphOfContDiff (φ:E ≃ F) {Dφ:E→ E ≃L[𝕜] F}
    (hφ: ∀ x,HasStrictFDerivAt φ (Dφ x:E→L[𝕜] F) x):E ≃ₜ F:=
  { φ with
    continuous_toFun:=Differentiable.continuous fun x ↦ (hφ x).differentiableAt
    continuous_invFun:=φ.continuous_symm_of_contDiff hφ }
end
section
variable {𝕜:Type*} [RCLike 𝕜] {E:Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F:Type*}
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {G:Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {n:WithTop ℕ∞}
lemma contDiff_parametric_symm [CompleteSpace E] [CompleteSpace F] {f:E→ F ≃ G}
    {f':E→ F→ F ≃L[𝕜] G} (hf:ContDiff 𝕜 ∞ fun p:E × F ↦ f p.1 p.2)
    (hf': ∀ x y,partialFDerivSnd 𝕜 (fun x y ↦ f x y) x y=f' x y):
    ContDiff 𝕜 ∞ fun p:E × G ↦ (f p.1).symm p.2:=by
  let φ₀:E × F ≃ E × G:=
    { toFun:=fun p:E × F ↦ (p.1,f p.1 p.2)
      invFun:=fun p:E × G ↦ (p.1,(f p.1).symm p.2)
      left_inv:=fun x ↦ by simp
      right_inv:=fun x ↦ by simp }
  let ff x y:=f x y
  have hff:ContDiff 𝕜 ∞ (uncurry ff):=hf
  let d₁f:=partialFDerivFst 𝕜 ff
  let Dφ:E × F→ (E × F) ≃L[𝕜] E × G:=fun x ↦
    (ContinuousLinearEquiv.refl 𝕜 E).lowerTriangular (d₁f x.1 x.2) (f' x.1 x.2)
  let Dφ':E × F→ E × F→L[𝕜] E × G:=fun x ↦ Dφ x
  have hderiv: ∀ x:E × F,HasStrictFDerivAt φ₀ (Dφ' x) x:=fun p ↦ by
    apply hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
    · filter_upwards
      rintro ⟨x,y⟩
      apply HasFDerivAt.prodMk
      · simp only [ContinuousLinearEquiv.coe_refl,ContinuousLinearMap.id_comp,hasFDerivAt_fst]
      have diff:Differentiable 𝕜 (uncurry fun x y ↦ f x y):=hf.differentiable (by simp)
      rw [show (fun x:E × F ↦ (f x.fst) x.snd)=uncurry fun x y ↦ f x y by ext; rfl]
      apply DifferentiableAt.hasFDerivAt_coprod
      · exact hf.differentiable (by simp) _
      · exact diff.differentiableAt.hasFDerivAt_partial_fst
      · rw [← hf' x y]
        exact diff.differentiableAt.hasFDerivAt_partial_snd
    · apply Continuous.continuousAt (ContinuousLinearEquiv.continuous_lowerTriangular ..)
      · exact continuous_const
      · exact hff.contDiff_top_partial_fst.continuous
      · simp_rw [← hf']
        exact hff.contDiff_top_partial_snd.continuous
  let φ:=φ₀.toHomeomorphOfContDiff hderiv
  exact contDiff_snd.comp (φ.contDiff_symm (fun x ↦ (hderiv x).hasFDerivAt)
    (contDiff_fst.prodMk hf))
end
section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
lemma contDiff_parametric_symm_of_deriv_pos {f:E→ ℝ→ ℝ} (hf:ContDiff ℝ ∞ ↿f)
    (hderiv: ∀ x t,0 < partialDerivSnd f x t) (hsurj: ∀ x,Surjective <| f x):
    ContDiff ℝ ∞ fun p:E × ℝ ↦
      (StrictMono.orderIsoOfSurjective (f p.1) (strictMono_of_deriv_pos <| hderiv p.1)
            (hsurj p.1)).symm p.2:=by
  have hmono:=fun x ↦ strictMono_of_deriv_pos (hderiv x)
  let F x:=(StrictMono.orderIsoOfSurjective (f x) (hmono x) <| hsurj x).toEquiv
  change ContDiff ℝ ∞ fun p:E × ℝ ↦ (F p.1).symm p.snd
  refine contDiff_parametric_symm hf (f':= ?_) ?_
  · exact fun x t ↦
      ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv (f x) t) <| ne_of_gt (hderiv x t))
  · intro x t
    suffices partialFDerivSnd ℝ f x t 1=partialDerivSnd f x t by
      ext
      simpa
    apply partialFDerivSnd_one
end
section
variable (𝕜:Type*) [NontriviallyNormedField 𝕜]
lemma contDiff_toSpanSingleton (E:Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E]:
    ContDiff 𝕜 ω (ContinuousLinearMap.toSpanSingleton 𝕜:E→ 𝕜→L[𝕜] E):=
  (ContinuousLinearMap.lsmul 𝕜 𝕜:𝕜→L[𝕜] E→L[𝕜] E).flip.contDiff
end
section
variable {𝕜:Type*} [RCLike 𝕜]
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
lemma Submodule.orthogonalProjection_singleton' {v:E}:
    (𝕜 ∙ v).subtypeL.comp (orthogonalProjectionOnto (𝕜 ∙ v))=
      (1 / (‖v‖ :𝕜) ^ 2) • .toSpanSingleton 𝕜 v ∘L InnerProductSpace.toDual 𝕜 E v:=by
  ext w
  simp [ContinuousLinearMap.toSpanSingleton_apply,starProjection_singleton,← mul_smul,
    div_eq_inv_mul]
end
section
open Submodule
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
lemma contDiffAt_orthogonalProjection_singleton {v₀:E} (hv₀:v₀≠ 0):
    ContDiffAt ℝ ω (fun v:E ↦ (ℝ ∙ v).subtypeL.comp (orthogonalProjectionOnto (ℝ ∙ v))) v₀:=by
  suffices ContDiffAt ℝ ω
    (fun v:E ↦ (1 / ‖v‖ ^ 2) • .toSpanSingleton ℝ v ∘L InnerProductSpace.toDual ℝ E v) v₀ by
    refine this.congr_of_eventuallyEq ?_
    filter_upwards with v
    rw [orthogonalProjection_singleton',RCLike.ofReal_real_eq_id,_root_.id_def]
  refine ContDiffAt.fun_smul ?_ ?_
  · exact contDiffAt_const.div (contDiff_norm_sq ℝ).contDiffAt
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hv₀))
  · exact ((contDiff_toSpanSingleton ℝ E).clm_comp
      (InnerProductSpace.toDual ℝ E).contDiff).contDiffAt
end
section Arithmetic
variable {𝕜:Type*} [NontriviallyNormedField 𝕜] {E:Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {𝔸:Type*} [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸] {n:WithTop ℕ∞}
  {f:E→ 𝔸} {s:Set E} {x:E}
lemma ContDiffWithinAt.mul_const (hf:ContDiffWithinAt 𝕜 n f s x) {c:𝔸}:
    ContDiffWithinAt 𝕜 n (fun x:E ↦ f x * c) s x:=
  hf.mul contDiffWithinAt_const
lemma ContDiffAt.mul_const (hf:ContDiffAt 𝕜 n f x) {c:𝔸}:
    ContDiffAt 𝕜 n (fun x:E ↦ f x * c) x:=
  hf.mul contDiffAt_const
lemma ContDiffOn.mul_const (hf:ContDiffOn 𝕜 n f s) {c:𝔸}:
    ContDiffOn 𝕜 n (fun x:E ↦ f x * c) s:=
  hf.mul contDiffOn_const
lemma ContDiff.mul_const (hf:ContDiff 𝕜 n f) {c:𝔸}:ContDiff 𝕜 n fun x:E ↦ f x * c:=
  hf.mul contDiff_const
end Arithmetic
section
variable {𝕜:Type*} [NontriviallyNormedField 𝕜] {E:Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {F:Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
lemma contDiffWithinAt_finsum {ι:Type*} {f:ι→ E→ F}
    (lf:LocallyFinite fun i ↦ support <| f i) {n:WithTop ℕ∞} {s:Set E} {x₀:E}
    (h: ∀ i,ContDiffWithinAt 𝕜 n (f i) s x₀):ContDiffWithinAt 𝕜 n (fun x ↦ ∑ᶠ i,f i x) s x₀:=
  let ⟨_I,hI⟩:=finsum_eventually_eq_sum lf x₀
  ContDiffWithinAt.congr_of_eventuallyEq (ContDiffWithinAt.sum fun i _ ↦ h i)
    (eventually_nhdsWithin_of_eventually_nhds hI) hI.self_of_nhds
lemma contDiffAt_finsum {ι:Type*} {f:ι→ E→ F} (lf:LocallyFinite fun i ↦ support <| f i)
    {n:WithTop ℕ∞} {x₀:E} (h: ∀ i,ContDiffAt 𝕜 n (f i) x₀):
    ContDiffAt 𝕜 n (fun x ↦ ∑ᶠ i,f i x) x₀:=
  contDiffWithinAt_finsum lf h
end
end
section
open Set Function MeasureTheory.MeasureSpace ContinuousLinearMap
open scoped Topology Filter Convolution ContDiff
variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
section
public def bump (n:ℕ):ContDiffBump (0:ℝ) where
  rIn:=1 / (n + 3)
  rOut:=1 / (n + 2)
  rIn_pos:=by positivity
  rIn_lt_rOut:=by
    apply one_div_lt_one_div_of_lt
    · exact_mod_cast Nat.succ_pos _
    · exact_mod_cast lt_add_one (n + 2)
lemma support_bump (n:ℕ):support (bump n)=Ioo (-((1:ℝ) / (n + 2))) (1 / (n + 2)):=by
  rw [(bump n).support_eq,Real.ball_eq_Ioo,zero_sub,zero_add,bump]
lemma support_bump_subset (n:ℕ):support (bump n) ⊆ Ioc (-(1 / 2)) (1 / 2):=by
  have ineg:1 / (n + 2:ℝ)≤ 1 / 2:=by apply one_div_le_one_div_of_le <;> norm_num
  rw [support_bump n]
  exact Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc (neg_le_neg ineg) ineg)
lemma support_shifted_normed_bump_subset (n:ℕ) (t:ℝ):
    (support fun x ↦ (bump n).normed volume (x - t)) ⊆ Ioc (t - 1 / 2) (t + 1 / 2):=by
  change support ((bump n).normed volume ∘ (· - t)) ⊆ _
  rw [Function.support_comp_eq_preimage,(bump n).support_normed_eq,← (bump n).support_eq]
  refine (preimage_mono (support_bump_subset n)).trans ?_
  simp [sub_eq_add_neg,add_comm]
end
section
variable {M:Type*} [AddCommMonoid M]
public def periodize (f:ℝ→ M) (t:ℝ):M:=
  ∑ᶠ n:ℤ,f (t + n)
lemma periodic_periodize (f:ℝ→ M):Periodic (periodize f) 1:=by
  intro t
  unfold periodize
  have:(fun n:ℤ ↦ f (t + 1 + ↑n))=fun n ↦ f (t + (n + 1:ℤ)):=by
    ext n; simp_rw [Int.cast_add,Int.cast_one,add_assoc,add_comm]
  simp_rw [this]
  let e:=Equiv.addRight (1:ℤ)
  let F:ℤ→ M:=fun n ↦ f (t + n)
  change ∑ᶠ n:ℤ,F (e n)= ∑ᶠ n:ℤ,f (t + ↑n)
  apply finsum_comp_equiv
lemma periodize_nonneg {f:ℝ→ ℝ} (h: ∀ t,0≤ f t) (t:ℝ):0≤ periodize f t:=by
  unfold periodize
  obtain (H | H):=(support fun i:ℤ ↦ f (t + i)).finite_or_infinite
  · rw [finsum_eq_sum _ H]
    exact Finset.sum_nonneg fun i _ ↦ h _
  · rwa [finsum_of_infinite_support]
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma ContDiff.periodize {f:ℝ→ E} {n:ℕ∞} (h:ContDiff ℝ n f) (h':HasCompactSupport f):
    ContDiff ℝ n (periodize f):=by
  refine contDiff_iff_contDiffAt.mpr fun x ↦ contDiffAt_finsum ?_ ?_
  · intro y
    set N:=Ioo (y - 1) (y + 1)
    refine ⟨N,(nhds_basis_Ioo_pos y).mem_of_mem zero_lt_one,?_⟩
    let e:=fun i:ℤ ↦ Equiv.addRight (i:ℝ)
    change {i:ℤ | ((support fun x:ℝ ↦ f (e i x)) ∩ N).Nonempty}.Finite
    have hsupp: ∀ i:ℤ,(support fun x:ℝ ↦ f (e i x))=e i ⁻¹' support f:=fun _ ↦ rfl
    have hsupp': ∀ i,(e i ⁻¹' support f ∩ N).Nonempty↔(support f ∩ e i '' N).Nonempty:=by
      intro i
      conv_lhs=>rw [← (e i).preimage_image N,← preimage_inter]
      rw [(e i).surjective.nonempty_preimage]
    simp_rw [hsupp,hsupp',inter_comm (support f)]
    refine (ProperlyDiscontinuousVAdd.finite_disjoint_inter_image
      (isCompact_Icc:IsCompact <| Icc (y - 1) (y + 1)) h').subset ?_
    intro i hi
    rw [mem_ofPred_eq]
    apply Nonempty.mono _ hi
    gcongr
    · rw [show (e i:ℝ→ ℝ)=VAdd.vadd i by ext x; exact add_comm x i]
      exact image_mono Ioo_subset_Icc_self
    exact subset_tsupport f
  · fun_prop
lemma periodize_comp_sub (f:ℝ→ M) (x t:ℝ):
    periodize (fun x' ↦ f (x' - t)) x=periodize f (x - t):=by
  simp_rw [periodize,sub_add_eq_add_sub]
lemma periodize_smul_periodic (f:ℝ→ ℝ) {g:ℝ→ E} (hg:Periodic g 1) (t:ℝ):
    periodize f t • g t=periodize (fun x ↦ f x • g x) t:=by
  dsimp only [periodize]
  rw [finsum_smul]
  congr 1
  ext n
  rw [OnePeriodic.add_int hg]
open MeasureTheory
lemma integral_periodize (f:ℝ→ E) {a:ℝ} (hf:support f ⊆ Ioc a (a + 1)):
    ∫ t in a..a + 1,periodize f t= ∫ t in a..a + 1,f t:=by
  apply intervalIntegral.integral_congr_ae
  have: ∀ᵐ x:ℝ,x∈ uIoc a (a + 1)→ x∈ Ioo a (a + 1):=by
    rw [uIoc_of_le (le_add_of_nonneg_right (zero_le_one:(0:ℝ)≤ 1))]
    have: ∀ᵐ x:ℝ,x≠ a + 1:=by simp [ae_iff]
    apply this.mono
    rintro x (x_ne:x≠ a + 1) ⟨hx,hx'⟩
    exact ⟨hx,x_ne.le_iff_lt.mp hx'⟩
  apply this.mono
  intro t ht ht'
  specialize ht ht'
  dsimp only [periodize]
  have:(support fun n:ℤ ↦ f (t + n)) ⊆ ({0}:Finset ℤ):=fun n hn ↦ by
    suffices n=0 by simpa
    replace hn:t + n∈ Ioc a (a + 1):=hf (mem_support.mpr hn)
    cases ht
    cases hn
    have: -(1:ℝ) < n:=by linarith
    have: -1 < n:=mod_cast this
    have:(n:ℝ) < 1:=by linarith
    norm_cast at this
    linarith
  simp [finsum_eq_sum_of_support_subset _ this]
lemma intervalIntegral_periodize_smul (f:ℝ→ ℝ) (γ:Loop E) {a b c d:ℝ} (h:b≤ a + 1)
    (h2:d=c + 1) (hf:support f ⊆ Ioc a b):
    ∫ t in c..d,periodize f t • γ t= ∫ t,f t • γ t:=by
  rw [h2]
  have:(support fun t ↦ f t • γ t) ⊆ Ioc a (a + 1):=by
    erw [support_smul]
    exact (inter_subset_left.trans hf).trans (Ioc_subset_Ioc_right h)
  rw [← intervalIntegral.integral_eq_integral_of_support_subset this]
  simp_rw [periodize_smul_periodic _ γ.periodic,
    Function.Periodic.intervalIntegral_add_eq (periodic_periodize fun x:ℝ ↦ f x • γ x) c a]
  exact integral_periodize _ this
end
section DeltaApprox
public def approxDirac (n:ℕ):ℝ→ ℝ:=
  periodize <| (bump n).normed volume
lemma periodic_approxDirac (n:ℕ):Periodic (approxDirac n) 1:=periodic_periodize _
lemma approxDirac_nonneg (n:ℕ) (t:ℝ):0≤ approxDirac n t:=
  periodize_nonneg (bump n).nonneg_normed t
lemma contDiff_approxDirac (n:ℕ):ContDiff ℝ ∞ (approxDirac n):=
  (bump n).contDiff_normed.periodize (bump n).hasCompactSupport_normed
lemma approxDirac_integral_eq_one (n:ℕ) {a b:ℝ} (h:b=a + 1):
    ∫ s in a..b,approxDirac n s=1:=by
  have supp:support ((bump n).normed volume) ⊆ Ioc (-(1 / 2)) (-(1 / 2) + 1):=by
    rw [show -(1 / 2:ℝ) + 1=1 / 2 by norm_num,
      show support ((bump n).normed volume)=_ from (bump n).support_normed_eq,
      Real.ball_zero_eq_Ioo,show (bump n).rOut=1 / (n + 2:ℝ) from rfl]
    have key:1 / (n + 2:ℝ)≤ 1 / 2:=by
      apply one_div_le_one_div_of_le
      · norm_num
      norm_cast
      norm_num
    exact (Ioo_subset_Ioo (neg_le_neg key) key).trans Ioo_subset_Ioc_self
  rw [approxDirac,h,
    Function.Periodic.intervalIntegral_add_eq (periodic_periodize _) a (-(1 / 2:ℝ)),
    integral_periodize _ supp,intervalIntegral.integral_eq_integral_of_support_subset supp]
  exact (bump n).integral_normed
end DeltaApprox
section VersionOfDeltaMollifierUsingN
public def deltaMollifier (n:ℕ) (t:ℝ):ℝ→ ℝ:=fun x ↦
  n / (n + 1) * approxDirac n (x - t) + 1 / (n + 1)
variable {n:ℕ} {t:ℝ}
lemma deltaMollifier_periodic:Periodic (deltaMollifier n t) 1:=fun x ↦ by
  simp_rw [deltaMollifier,← sub_add_eq_add_sub,periodic_approxDirac n (x - t)]
lemma deltaMollifier_pos (s:ℝ):0 < deltaMollifier n t s:=by
  have:=approxDirac_nonneg n (s - t)
  exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
lemma contDiff_deltaMollifier:ContDiff ℝ ∞ (deltaMollifier n t):=
  (contDiff_const.mul ((contDiff_approxDirac n).comp (contDiff_id.sub contDiff_const))).add contDiff_const
open intervalIntegral
@[simp]
lemma deltaMollifier_integral_eq_one: ∫ s in (0)..1,deltaMollifier n t s=1:=by
  simp_rw [deltaMollifier]
  rw [integral_comp_sub_right (fun x ↦ (n:ℝ) / (n + 1) * approxDirac n x + 1 / (n + 1)) t,
    integral_add,integral_const_mul,integral_const,zero_sub,sub_neg_eq_add,sub_add_cancel,
    one_smul,approxDirac_integral_eq_one,mul_one,← add_div,div_self]
  · exact n.cast_add_one_pos.ne'
  · rw [sub_eq_add_neg,add_comm]
  · exact ((contDiff_approxDirac n).continuous.intervalIntegrable _ _).const_mul _
  · exact intervalIntegrable_const
public def Loop.mollify (γ:Loop F) (n:ℕ) (t:ℝ):F:=
  ∫ s in (0)..1,deltaMollifier n t s • γ s
lemma Loop.mollify_eq_convolution (γ:Loop F) (hγ:Continuous γ) (t:ℝ):
    γ.mollify n t=
      ((n:ℝ) / (n + 1)) • ((bump n).normed volume ⋆[lsmul ℝ ℝ]γ) t +
        ((1:ℝ) / (n + 1)) • ∫ t in (0)..1,γ t:=by
  simp_rw [Loop.mollify,deltaMollifier,add_smul,mul_smul]
  rw [integral_add]
  on_goal 1=>
    simp_rw [integral_smul,approxDirac,← periodize_comp_sub]
    rw [intervalIntegral_periodize_smul _ γ _ _ (support_shifted_normed_bump_subset n t)]
  · simp_rw [MeasureTheory.convolution_eq_swap,← neg_sub t,(bump n).normed_neg,lsmul_apply]
  · linarith
  · rw [zero_add]
  · exact (continuous_const.smul
      (((contDiff_approxDirac n).continuous.comp (by fun_prop)).smul hγ)).intervalIntegrable _ _
  · apply Continuous.intervalIntegrable (by fun_prop)
end VersionOfDeltaMollifierUsingN
end
section
lemma exists_by_induction {α:Type*} {P:ℕ→ α→ Prop} (h₀: ∃ a,P 0 a)
    (ih: ∀ n a,P n a→ ∃ a',P (n + 1) a'): ∃ f:ℕ→ α,∀ n,P n (f n):=by
  choose f₀ hf₀ using h₀
  choose! F hF using ih
  exact ⟨fun n ↦ Nat.recOn n f₀ F,fun n ↦ Nat.rec hf₀ (fun n ih ↦ hF n _ ih) n⟩
lemma exists_by_induction' {α:Type*} (P:ℕ→ α→ Prop) (Q:ℕ→ α→ α→ Prop)
    (h₀: ∃ a,P 0 a) (ih: ∀ n a,P n a→ ∃ a',P (n + 1) a'∧Q n a a'):
    ∃ f:ℕ→ α,∀ n,P n (f n)∧Q n (f n) (f <| n + 1):=by
  choose f₀ hf₀ using h₀
  choose! F hF hF' using ih
  have key: ∀ n,P n (Nat.recOn n f₀ F):=fun n ↦ Nat.rec hf₀ (fun n ih ↦ hF n _ ih) n
  exact ⟨fun n ↦ Nat.recOn n f₀ F,fun n ↦ ⟨key n,hF' n _ (key n)⟩⟩
end
section
open Fin Set
public def IndexType (n:ℕ):Type:=
  Nat.casesOn n ℕ fun k ↦ Fin <| k + 1
open Fin.NatCast in
public def IndexType.fromNat: ∀ {N:ℕ},ℕ→ IndexType N
  | 0=>id
  | N + 1=>(Nat.cast:ℕ→ Fin (N + 1))
public def IndexType.toNat: ∀ {N},IndexType N→ ℕ
  | 0=>id
  | _ + 1=>Fin.val
@[simp]
lemma indexType_zero:IndexType 0=ℕ:=
  rfl
@[simp]
lemma indexType_succ (n:ℕ):IndexType (n + 1)=Fin (n + 1):=
  rfl
@[simp]
lemma indexType_of_zero_lt {n:ℕ} (h:0 < n):IndexType n=Fin n:=by
  rw [← Nat.succ_pred_eq_of_pos h,indexType_succ]
public instance: ∀ n,LinearOrder (IndexType n)
  | 0=>inferInstanceAs (LinearOrder ℕ)
  | (N + 1)=>inferInstanceAs (LinearOrder (Fin (N + 1)))
public instance: ∀ n,LocallyFiniteOrder (IndexType n)
  | 0=>inferInstanceAs (LocallyFiniteOrder ℕ)
  | (N + 1)=>inferInstanceAs (LocallyFiniteOrder (Fin (N + 1)))
public instance: ∀ n,OrderBot (IndexType n)
  | 0=>inferInstanceAs (OrderBot ℕ)
  | (N + 1)=>inferInstanceAs (OrderBot (Fin (N + 1)))
public instance: ∀ n,Zero (IndexType n)
  | 0=>inferInstanceAs (Zero ℕ)
  | (N + 1)=>inferInstanceAs (Zero (Fin (N + 1)))
public instance: ∀ n,SuccOrder (IndexType n)
  | 0=>inferInstanceAs (SuccOrder ℕ)
  | (N + 1)=>inferInstanceAs (SuccOrder (Fin (N + 1)))
lemma Set.countable_iff_exists_nonempty_indexType_equiv {α:Type*} {s:Set α}
    (hne:s.Nonempty):s.Countable↔ ∃ n,Nonempty (IndexType n ≃ s):=by
  obtain (h | h):=s.finite_or_infinite
  · refine ⟨fun _ ↦ ⟨h.toFinset.card,?_⟩,fun _ ↦ h.countable⟩
    have:0 < h.toFinset.card:=by
      rw [Finset.card_pos]
      exact (Set.Finite.toFinset_nonempty h).mpr hne
    simp only [this,indexType_of_zero_lt]
    have e₁:=Fintype.equivFin h.toFinset
    rw [Fintype.card_coe,h.coeSort_toFinset] at e₁
    exact ⟨e₁.symm⟩
  · refine ⟨fun hh ↦ ⟨0,?_⟩,?_⟩
    · simp only [indexType_zero]
      obtain ⟨_i⟩:=Set.countable_infinite_iff_nonempty_denumerable.mp ⟨hh,h⟩
      exact ⟨(Denumerable.eqv s).symm⟩
    · rintro ⟨n,⟨fn⟩⟩
      have hn:n=0:=by
        by_contra hn
        replace hn:0 < n:=Nat.pos_iff_ne_zero.mpr hn
        simp only [hn,indexType_of_zero_lt] at fn
        exact h (Finite.intro fn.symm)
      simp only [hn,indexType_zero] at fn
      exact Set.countable_iff_exists_injective.mpr ⟨fn.symm,fn.symm.injective⟩
variable {n:ℕ}
lemma IndexType.not_lt_zero (j:IndexType n): ¬j < 0:=
  Nat.casesOn n Nat.not_lt_zero (fun _ ↦ Fin.not_lt_zero) j
lemma IndexType.zero_le (i:IndexType n):0≤ i:=by cases n with | zero=>exact Nat.zero_le i | succ k=>exact Fin.zero_le i
public def IndexType.succ {N:ℕ}:IndexType N→ IndexType N:=Order.succ
lemma IndexType.succ_castSuccEmb (i:Fin n):
    @IndexType.succ (n + 1) i.castSucc=i.succ:=
  (Fin.orderSucc_apply _).trans (lastCases_castSucc i)
lemma IndexType.succ_eq (i:IndexType n):i.succ=i↔IsMax i:=
  Order.succ_eq_iff_isMax
lemma IndexType.lt_succ (i:IndexType n) (h: ¬IsMax i):i < i.succ:=
  Order.lt_succ_of_not_isMax h
lemma IndexType.le_max {i:IndexType n} (h:IsMax i) (j):j≤ i:=
  h.isTop j
nonrec theorem IndexType.le_of_lt_succ (i:IndexType n) {j:IndexType n}
    (h:i < j.succ):i≤ j:=
  Order.le_of_lt_succ h
lemma IndexType.exists_castSucc_eq (i:IndexType (n + 1)) (hi: ¬IsMax i):
    ∃ i':Fin n,i'.castSucc=i:=by
  revert hi
  refine Fin.lastCases ?_ (fun i _ ↦ ⟨_,rfl⟩) i
  intro hi; apply hi.elim; intro i _; exact le_last i
lemma IndexType.toNat_succ (i:IndexType n) (hi: ¬IsMax i):
    i.succ.toNat=i.toNat + 1:=by
  cases n; · rfl
  rcases i.exists_castSucc_eq hi with ⟨i,rfl⟩
  rw [IndexType.succ_castSuccEmb]
  exact val_succ i
lemma IndexType.not_isMax (n:IndexType 0): ¬IsMax n:=
  not_isMax_of_lt <| Nat.lt_succ_self n
lemma IndexType.induction_from {P:IndexType n→ Prop} {i₀:IndexType n} (h₀:P i₀)
    (ih: ∀ i≥ i₀,¬IsMax i→ P i→ P i.succ): ∀ i≥ i₀,P i:=by
  cases n
  · intro i h
    induction h with
    | refl=>exact h₀
    | step hi₀i hi=>exact ih _ hi₀i (IndexType.not_isMax _) hi
  intro i
  refine Fin.induction ?_ ?_ i
  · intro hi; exact (hi.le.antisymm (Fin.zero_le _)) ▸ h₀
  · intro i hi hi₀i
    rcases hi₀i.le.eq_or_lt with (rfl | hi₀i)
    · exact h₀
    rw [← IndexType.succ_castSuccEmb]
    refine ih _ ?_ ?_ ?_
    · exact Fin.le_castSucc_iff.mpr hi₀i
    · exact not_isMax_of_lt castSucc_lt_succ
    · apply hi; exact Fin.le_castSucc_iff.mpr hi₀i
lemma IndexType.induction {P:IndexType n→ Prop} (h₀:P 0)
    (ih: ∀ i,¬IsMax i→ P i→ P i.succ): ∀ i,P i:=fun i ↦
  IndexType.induction_from h₀ (fun i _ ↦ ih i) i i.zero_le
lemma IndexType.exists_by_induction {α:Type*} (P:IndexType n→ α→ Prop)
    (Q:IndexType n→ α→ α→ Prop) (h₀: ∃ a,P 0 a)
    (ih: ∀ n a,P n a→ ¬IsMax n→ ∃ a',P n.succ a'∧Q n a a'):
    ∃ f:IndexType n→ α,∀ n,P n (f n)∧(¬IsMax n→ Q n (f n) (f n.succ)):=by
  revert P Q h₀ ih
  cases n with
  | zero=>
    intro P Q h₀ ih
    rcases exists_by_induction' P Q h₀ (fun n a hn ↦ ih n a hn (not_isMax n)) with ⟨f,hf⟩
    exact ⟨f,fun n ↦ ⟨(hf n).1,fun _ ↦ (hf n).2⟩⟩
  | succ N=>
    intro P Q h₀ ih
    choose f₀ hf₀ using h₀
    choose! F hF hF' using ih
    let G:=fun i:Fin N ↦ F i.castSucc
    let f:Fin (N + 1)→ α:=fun i ↦ Fin.induction f₀ G i
    have key: ∀ i,P i (f i):=by
      refine fun i ↦ Fin.induction hf₀ ?_ i
      intro i hi
      simp_rw [f,induction_succ,← IndexType.succ_castSuccEmb]
      exact hF _ _ hi (not_isMax_of_lt castSucc_lt_succ)
    refine ⟨f,fun i ↦ ⟨key i,fun hi ↦ ?_⟩⟩
    convert hF' _ _ (key i) hi
    rcases i.exists_castSucc_eq hi with ⟨i,rfl⟩
    simp_rw [IndexType.succ_castSuccEmb,f,induction_succ]
    rfl
end
section
open Set Filter Function
open scoped Topology unitInterval
section inductive_construction
lemma LocallyFinite.exists_forall_eventually_of_indexType {α X:Type*} [TopologicalSpace X]
    {N:ℕ} {f:IndexType N→ X→ α} {V:IndexType N→ Set X} (hV:LocallyFinite V)
    (h: ∀ n:IndexType N,¬IsMax n→ ∀ x ∉ (V n.succ),f n.succ x=f n x):
    ∃ F:X→ α,∀ x:X,∀ᶠ n in Filter.atTop,f n=ᶠ[𝓝 x] F:=by
  choose U hUx hU using hV
  choose i₀ hi₀ using fun x ↦ (hU x).bddAbove
  have key: ∀ {x} {n},n≥ i₀ x→ ∀ {y},y∈ U x→ f n y=f (i₀ x) y:=fun {x} ↦ by
    refine @IndexType.induction_from N (fun i ↦ ∀ {y},y∈ U x→ f i y=f (i₀ x) y) _ ?_ ?_
    · exact fun _ ↦ rfl
    · intro i hi h'i ih y hy
      rw [h i h'i,ih hy]
      intro h'y
      replace hi₀:=mem_upperBounds.mp (hi₀ x) i.succ ⟨y,h'y,hy⟩
      exact lt_irrefl _ (((i.lt_succ h'i).trans_le hi₀).trans_le hi)
  refine ⟨fun x ↦ f (i₀ x) x,fun x ↦ ?_⟩
  refine (eventually_ge_atTop (i₀ x)).mono fun n hn ↦ ?_
  refine mem_of_superset (hUx x) fun y hy ↦ ?_
  calc
    f n y=f (i₀ x) y:=key hn hy
    _=f (max (i₀ x) (i₀ y)) y:=(key (le_max_left ..) hy).symm
    _=f (i₀ y) y:=key (le_max_right ..) (mem_of_mem_nhds <| hUx y)
lemma inductive_construction {X Y:Type*} [TopologicalSpace X] {N:ℕ} {U:IndexType N→ Set X}
    (P₀: ∀ x:X,Germ (𝓝 x) Y→ Prop) (P₁: ∀ _i:IndexType N,∀ x:X,Germ (𝓝 x) Y→ Prop)
    (P₂:IndexType N→ (X→ Y)→ Prop) (U_fin:LocallyFinite U)
    (init: ∃ f:X→ Y,(∀ x,P₀ x f)∧P₂ 0 f)
    (ind: ∀ (i:IndexType N) (f:X→ Y),(∀ x,P₀ x f)→ P₂ i f→ (∀ j < i,∀ x,P₁ j x f)→
      ∃ f':X→ Y,(∀ x,P₀ x f')∧(¬IsMax i→ P₂ i.succ f')∧(∀ j≤ i,∀ x,P₁ j x f')∧
        ∀ x ∉ U i,f' x=f x):
    ∃ f:X→ Y,(∀ x,P₀ x f)∧ ∀ j,∀ x,P₁ j x f:=by
  let P:IndexType N→ (X→ Y)→ Prop:=fun n f ↦
    (∀ x,P₀ x f)∧(¬IsMax n→ P₂ n.succ f)∧ ∀ j≤ n,∀ x,P₁ j x f
  let Q:IndexType N→ (X→ Y)→ (X→ Y)→ Prop:=fun n f f' ↦ ∀ x ∉ (U n.succ),f' x=f x
  obtain ⟨f,hf⟩: ∃ f:IndexType N→ X→ Y,∀ n,P n (f n)∧(¬IsMax n→ Q n (f n) (f n.succ)):=by
    apply IndexType.exists_by_induction
    · rcases init with ⟨f₀,h₀f₀,h₁f₀⟩
      rcases ind 0 f₀ h₀f₀ h₁f₀ (by simp [IndexType.not_lt_zero]) with ⟨f',h₀f',h₂f',h₁f',-⟩
      exact ⟨f',h₀f',h₂f',h₁f'⟩
    · rintro n f ⟨h₀f,h₂f,h₁f⟩ hn
      rcases ind _ f h₀f (h₂f hn) fun j hj ↦ h₁f _ <| j.le_of_lt_succ hj with
        ⟨f',h₀f',h₂f',h₁f',hf'⟩
      exact ⟨f',⟨h₀f',h₂f',h₁f'⟩,hf'⟩
  dsimp only [P] at hf
  simp only [forall_and] at hf
  rcases hf with ⟨⟨h₀f,-,h₁f⟩,hfU⟩
  rcases U_fin.exists_forall_eventually_of_indexType hfU with ⟨F,hF⟩
  refine ⟨F,fun x ↦ ?_,fun j ↦ ?_⟩
  · rcases(hF x).exists with ⟨n₀,hn₀⟩
    simp only [Germ.coe_eq.mpr hn₀.symm,h₀f n₀ x]
  · intro x
    rcases((hF x).and <| eventually_ge_atTop j).exists with ⟨n₀,hn₀,hn₀'⟩
    convert (h₁f _ _ hn₀' x) using 1
    exact Germ.coe_eq.mpr hn₀.symm
lemma inductive_construction_of_loc' {X Y:Type*} [EMetricSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] (P₀ P₀' P₁: ∀ x:X,Germ (𝓝 x) Y→ Prop) {f₀:X→ Y}
    (hP₀f₀: ∀ x,P₀ x f₀∧P₀' x f₀)
    (loc: ∀ x,∃ f:X→ Y,(∀ x,P₀ x f)∧ ∀ᶠ x' in 𝓝 x,P₁ x' f)
    (ind: ∀ {U₁ U₂ K₁ K₂:Set X} {f₁ f₂:X→ Y},IsOpen U₁→ IsOpen U₂→
      IsCompact K₁→ IsCompact K₂→ K₁ ⊆ U₁→ K₂ ⊆ U₂→
      (∀ x,P₀ x f₁∧P₀' x f₁)→ (∀ x,P₀ x f₂)→ (∀ x∈ U₁,P₁ x f₁)→ (∀ x∈ U₂,P₁ x f₂)→
      ∃ f:X→ Y,(∀ x,P₀ x f∧P₀' x f)∧
        (∀ᶠ x in 𝓝ˢ (K₁ ∪ K₂),P₁ x f)∧ ∀ᶠ x in 𝓝ˢ (K₁ ∪ U₂ᶜ),f x=f₁ x):
    ∃ f:X→ Y,∀ x,P₀ x f∧P₀' x f∧P₁ x f:=by
  let P:Set X→ Prop:=fun U ↦ ∃ f:X→ Y,(∀ x,P₀ x f)∧ ∀ x∈ U,P₁ x f
  have hP₁:Antitone P:=by
    rintro U V hUV ⟨f,h,h'⟩
    exact ⟨f,h,fun x hx ↦ h' x (hUV hx)⟩
  have hP₂:P ∅ :=⟨f₀,fun x ↦ (hP₀f₀ x).1,fun x h ↦ h.elim⟩
  have hP₃: ∀ x:X,x∈ (univ:Set X)→ ∃ V∈ 𝓝 x,P V:=fun x _ ↦ by
    rcases loc x with ⟨f,h₀f,h₁f⟩
    exact ⟨{y:X | P₁ y f},h₁f,f,h₀f,fun _ hy ↦ hy⟩
  rcases exists_locallyFinite_subcover_of_locally isClosed_univ hP₁ hP₂ hP₃ with
    ⟨K,U:IndexType 0→ Set X,K_cpct,U_op,hU,hKU,U_loc,hK⟩
  have ind': ∀ (i:IndexType 0) (f:X→ Y),(∀ x,P₀ x f∧P₀' x f)→
      (∀ j < i,∀ x,RestrictGermPredicate P₁ (K j) x ↑f)→
      ∃ f':X→ Y,(∀ x:X,P₀ x ↑f'∧P₀' x ↑f')∧
        (∀ j≤ i,∀ x,RestrictGermPredicate P₁ (K j) x f')∧ ∀ x,x ∉ U i→ f' x=f x:=by
    simp_rw [forall_restrictGermPredicate_iff]
    rintro (i:ℕ) f h₀f h₁f
    replace h₁f: ∀ᶠ x in 𝓝ˢ (⋃ j < i,K j),P₁ x f:=eventually_nhdsSet_iUnion₂.mpr h₁f
    have cpct:IsCompact (⋃ j < i,K j):=
      (finite_lt_nat i).isCompact_biUnion fun j _ ↦ K_cpct j
    rcases hU i with ⟨f',h₀f',h₁f'⟩
    rcases mem_nhdsSet_iff_exists.mp h₁f with ⟨V,V_op,hKV,h₁V⟩
    rcases ind V_op (U_op i) cpct (K_cpct i) hKV (hKU i) h₀f h₀f' h₁V h₁f' with
      ⟨F,h₀F,h₁F,hF⟩
    rw [← biUnion_le] at h₁F
    exact ⟨F,h₀F,eventually_nhdsSet_iUnion₂.mp h₁F,fun x hx ↦ hF.self_of_nhdsSet x (Or.inr hx)⟩
  have:=
    inductive_construction (fun x φ ↦ P₀ x φ∧P₀' x φ)
      (fun j:IndexType 0 ↦ RestrictGermPredicate P₁ (K j)) (fun _ _ ↦ True) U_loc ⟨f₀,hP₀f₀,trivial⟩
  simp only [IndexType.not_isMax,not_false_iff,forall_true_left,true_and] at this
  rcases this ind' with ⟨f,h,h'⟩
  refine ⟨f,fun x ↦ ⟨(h x).1,(h x).2,?_⟩⟩
  rcases mem_iUnion.mp (hK trivial:x∈ ⋃ j,K j) with ⟨j,hj⟩
  exact (h' j x hj).self_of_nhds
lemma inductive_construction_of_loc {X Y:Type*} [EMetricSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] (P₀ P₀' P₁: ∀ x:X,Germ (𝓝 x) Y→ Prop) {f₀:X→ Y}
    (hP₀f₀: ∀ x,P₀ x f₀∧P₀' x f₀)
    (loc: ∀ x,∃ f:X→ Y,(∀ x,P₀ x f)∧ ∀ᶠ x' in 𝓝 x,P₁ x' f)
    (ind: ∀ {U₁ U₂ K₁ K₂:Set X} {f₁ f₂:X→ Y},IsOpen U₁→ IsOpen U₂→
      IsCompact K₁→ IsCompact K₂→ K₁ ⊆ U₁→ K₂ ⊆ U₂→
      (∀ x,P₀ x f₁∧P₀' x f₁)→ (∀ x,P₀ x f₂)→ (∀ x∈ U₁,P₁ x f₁)→ (∀ x∈ U₂,P₁ x f₂)→
      ∃ f:X→ Y,(∀ x,P₀ x f∧P₀' x f)∧
        (∀ᶠ x in 𝓝ˢ (K₁ ∪ K₂),P₁ x f)∧ ∀ᶠ x in 𝓝ˢ (K₁ ∪ U₂ᶜ),f x=f₁ x):
    ∃ f:X→ Y,∀ x,P₀ x f∧P₀' x f∧P₁ x f:=by
  apply inductive_construction_of_loc' P₀ P₀' P₁ hP₀f₀ loc
  intro U₁ U₂ K₁ K₂ f₁ f₂ hU₁ hU₂ hK₁ hK₂
  solve_by_elim
lemma set_juggling {X:Type*} [TopologicalSpace X] [NormalSpace X] [T2Space X]
    {K:Set X} (hK:IsClosed K) {U₁ U₂ K₁ K₂:Set X} (U₁_op:IsOpen U₁)
    (U₂_op:IsOpen U₂) (K₁_cpct:IsCompact K₁) (K₂_cpct:IsCompact K₂) (hK₁U₁:K₁ ⊆ U₁)
    (hK₂U₂:K₂ ⊆ U₂) (U:Set X) (U_op:IsOpen U) (hKU:K ⊆ U):
    ∃ K₁' K₂' U₁' U₂',
      IsOpen U₁'∧IsOpen U₂'∧IsCompact K₁'∧IsCompact K₂'∧K₁ ⊆ K₁'∧K₁' ⊆ U₁'∧K₂' ⊆ U₂'∧
      K₁' ∪ K₂'=K₁ ∪ K₂∧K ⊆ U₂'ᶜ∧U₁' ⊆ U ∪ U₁∧U₂' ⊆ U₂:=by
  obtain ⟨U',U'_op,hKU',hU'U⟩: ∃ U':Set X,IsOpen U'∧K ⊆ U'∧closure U' ⊆ U:=
    normal_exists_closure_subset hK U_op hKU
  refine ⟨K₁ ∪ closure (K₂ ∩ U'),K₂ \ U',U₁ ∪ U,U₂ \ K,
    U₁_op.union U_op,U₂_op.sdiff hK,?_,K₂_cpct.diff U'_op,subset_union_left,
    ?_,by gcongr,?_,by grind,?_,sdiff_subset⟩
  · exact K₁_cpct.union (K₂_cpct.closure_of_subset inter_subset_left)
  · gcongr; grw [← hU'U]
    gcongr
    exact inter_subset_right
  · rw [union_assoc]
    congr
    apply subset_antisymm
    · exact union_subset (K₂_cpct.isClosed.closure_subset_iff.mpr inter_subset_left) sdiff_subset
    · calc K₂=K₂ ∩ U' ∪ K₂ \ U':=(inter_union_sdiff K₂ U').symm
        _     ⊆ closure (K₂ ∩ U') ∪ K₂ \ U':=union_subset_union_left (K₂ \ U') subset_closure
  · rw [union_comm]
lemma relative_inductive_construction_of_loc {X Y:Type*} [EMetricSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X] (P₀ P₁: ∀ x:X,Germ (𝓝 x) Y→ Prop)
    {K:Set X} (hK:IsClosed K) {f₀:X→ Y} (hP₀f₀: ∀ x,P₀ x f₀) (hP₁f₀: ∀ᶠ x in 𝓝ˢ (K),P₁ x f₀)
    (loc: ∀ x,∃ f:X→ Y,(∀ x,P₀ x f)∧ ∀ᶠ x' in 𝓝 x,P₁ x' f)
    (ind: ∀ {U₁ U₂ K₁ K₂:Set X} {f₁ f₂:X→ Y},
      IsOpen U₁→ IsOpen U₂→ IsCompact K₁→ IsCompact K₂→ K₁ ⊆ U₁→ K₂ ⊆ U₂→
      (∀ x,P₀ x f₁)→ (∀ x,P₀ x f₂)→ (∀ x∈ U₁,P₁ x f₁)→ (∀ x∈ U₂,P₁ x f₂)→
      ∃ f:X→ Y,(∀ x,P₀ x f)∧(∀ᶠ x in 𝓝ˢ (K₁ ∪ K₂),P₁ x f)∧ ∀ᶠ x in 𝓝ˢ (K₁ ∪ U₂ᶜ),f x=f₁ x):
    ∃ f:X→ Y,(∀ x,P₀ x f∧P₁ x f)∧ ∀ᶠ x in 𝓝ˢ (K),f x=f₀ x:=by
  let P₀': ∀ x:X,Germ (𝓝 x) Y→ Prop:=RestrictGermPredicate (fun x φ ↦ φ.value=f₀ x) K
  have hf₀: ∀ x,P₀ x f₀∧P₀' x f₀:=fun x ↦
    ⟨hP₀f₀ x,fun _ ↦ Eventually.of_forall fun x' ↦ rfl⟩
  have ind': ∀ {U₁ U₂ K₁ K₂:Set X} {f₁ f₂:X→ Y},
      IsOpen U₁→ IsOpen U₂→ IsCompact K₁→ IsCompact K₂→ K₁ ⊆ U₁→ K₂ ⊆ U₂→
      (∀ x,P₀ x f₁∧P₀' x f₁)→ (∀ x,P₀ x f₂)→ (∀ x∈ U₁,P₁ x f₁)→ (∀ x∈ U₂,P₁ x f₂)→
      ∃ f:X→ Y,(∀ x,P₀ x f∧P₀' x f)∧
        (∀ᶠ x in 𝓝ˢ (K₁ ∪ K₂),P₁ x f)∧ ∀ᶠ x in 𝓝ˢ (K₁ ∪ U₂ᶜ),f x=f₁ x:=by
    intro U₁ U₂ K₁ K₂ f₁ f₂ U₁_op U₂_op K₁_cpct K₂_cpct hK₁U₁ hK₂U₂ hf₁ hf₂ hf₁U₁ hf₂U₂
    obtain ⟨h₀f₁,h₀'f₁⟩:=forall_and.mp hf₁
    rw [forall_restrictGermPredicate_iff] at h₀'f₁
    rcases(hasBasis_nhdsSet K).mem_iff.mp (hP₁f₀.germ_congr_set h₀'f₁) with ⟨U,
      ⟨U_op,hKU⟩,hU: ∀ {x},x∈ U→ P₁ x f₁⟩
    obtain ⟨K₁',K₂',U₁',U₂',U₁'_op,U₂'_op,K₁'_cpct,K₂'_cpct,hK₁K₁',hK₁'U₁',hK₂'U₂',
        hK₁'K₂',hKU₂',hU₁'U,hU₂'U₂⟩: ∃ (K₁' K₂' U₁' U₂':Set X),
        IsOpen U₁'∧IsOpen U₂'∧IsCompact K₁'∧IsCompact K₂'∧
        K₁ ⊆ K₁'∧K₁' ⊆ U₁'∧K₂' ⊆ U₂'∧K₁' ∪ K₂'=K₁ ∪ K₂∧K ⊆ U₂'ᶜ∧
        U₁' ⊆ U ∪ U₁∧U₂' ⊆ U₂:=by
      apply set_juggling <;> assumption
    have hU₁'P₁: ∀ x∈ U₁',P₁ x ↑f₁:=
      fun x hx ↦ (hU₁'U hx).casesOn (fun h _ ↦ hU h) (fun h _ ↦ hf₁U₁ x h) (hU₁'U hx)
    rcases ind U₁'_op U₂'_op K₁'_cpct K₂'_cpct hK₁'U₁' hK₂'U₂' h₀f₁ hf₂ hU₁'P₁
      (fun x hx ↦ hf₂U₂ x (hU₂'U₂ hx)) with ⟨f,h₀f,hf,h'f⟩
    refine ⟨f,fun x ↦ ⟨h₀f x,restrictGermPredicate_congr (hf₁ x).2 ?_⟩,?_,?_⟩
    · exact h'f.filter_mono (nhdsSet_mono <| subset_union_of_subset_right hKU₂' K₁')
    · rwa [hK₁'K₂'] at hf
    · apply h'f.filter_mono; gcongr
  rcases inductive_construction_of_loc P₀ P₀' P₁ hf₀ loc ind' with ⟨f,hf⟩
  simp only [forall_and,forall_restrictGermPredicate_iff,P₀'] at hf ⊢
  exact ⟨f,⟨hf.1,hf.2.2⟩,hf.2.1⟩
end inductive_construction
section Htpy
private noncomputable def T:ℕ→ ℝ:=fun n ↦ Nat.rec 0 (fun k x ↦ x + 1 / (2:ℝ) ^ (k + 1)) n
private theorem T_eq (n:ℕ):T n=1 - (1 / 2:ℝ) ^ n:=by
  unfold T
  induction n with
  | zero=>simp
  | succ n ihn=>
    simp_rw [ihn,pow_succ',one_div,inv_pow]
    field_simp
    ring
private theorem T_lt (n:ℕ):T n < 1:=by
  rw [T_eq]
  have:(0:ℝ) < (1 / 2:ℝ) ^ n:=by positivity
  linarith
private theorem T_lt_succ (n:ℕ):T n < T (n + 1):=
  lt_add_of_le_of_pos le_rfl (one_div_pos.mpr (pow_pos zero_lt_two _))
private theorem T_le_succ (n:ℕ):T n≤ T (n + 1):=
  (T_lt_succ n).le
private theorem T_succ_sub (n:ℕ):T (n + 1) - T n=1 / (2:ℝ) ^ (n + 1):=
  add_sub_cancel_left ..
private theorem mul_T_succ_sub (n:ℕ):(2:ℝ) ^ (n + 1) * (T (n + 1) - T n)=1:=by
  rw [T_succ_sub]
  field_simp
private theorem T_one:T 1=1 / 2:=by simp [T]
private theorem T_pos {n:ℕ} (hn:n≠ 0):0 < T n:=by
  rw [T_eq,sub_pos]
  apply pow_lt_one₀ <;> first | assumption | norm_num
private theorem T_nonneg (n:ℕ):0≤ T n:=by
  rw [T_eq,sub_nonneg]
  apply pow_le_one₀ <;> norm_num
private theorem not_T_succ_le (n:ℕ): ¬T (n + 1)≤ 0:=
  (T_pos n.succ_ne_zero).not_ge
lemma inductive_htpy_construction' {X Y:Type*} [TopologicalSpace X] {N:ℕ}
    {U K:IndexType N→ Set X} (P₀ P₁: ∀ x:X,Germ (𝓝 x) Y→ Prop)
    (P₂: ∀ p:ℝ × X,Germ (𝓝 p) Y→ Prop)
    (hP₂: ∀ (a b) (p:ℝ × X) (f:ℝ × X→ Y),P₂ (a * p.1 + b,p.2) f→
      P₂ p fun p:ℝ × X ↦ f (a * p.1 + b,p.2))
    (U_fin:LocallyFinite U) (K_cover:(⋃ i,K i)=univ) {f₀:X→ Y} (init: ∀ x,P₀ x f₀)
    (init': ∀ p,P₂ p fun p:ℝ × X ↦ f₀ p.2)
    (ind: ∀ (i:IndexType N) (f:X→ Y),(∀ x,P₀ x f)→ (∀ᶠ x in 𝓝ˢ (⋃ j < i,K j),P₁ x f)→
      ∃ F:ℝ→ X→ Y,(∀ t,∀ x,P₀ x <| F t)∧(∀ᶠ x in 𝓝ˢ (⋃ j≤ i,K j),P₁ x <| F 1)∧
        (∀ p,P₂ p ↿F)∧(∀ t,∀ x ∉ (U i),F t x=f x)∧
          (∀ᶠ t in 𝓝ˢ (Iic 0),F t=f)∧ ∀ᶠ t in 𝓝ˢ (Ici 1),F t=F 1):
    ∃ F:ℝ→ X→ Y,F 0=f₀∧(∀ t x,P₀ x (F t))∧(∀ x,P₁ x (F 1))∧ ∀ p,P₂ p ↿F:=by
  let PP₀: ∀ p:ℝ × X,Germ (𝓝 p) Y→ Prop:=fun p φ ↦
    P₀ p.2 φ.sliceRight∧(p.1=0→ φ.value=f₀ p.2)∧P₂ p φ
  let PP₁:IndexType N→ ∀ p:ℝ × X,Germ (𝓝 p) Y→ Prop:=fun i p φ ↦
    p.1=1→ RestrictGermPredicate P₁ (K i) p.2 φ.sliceRight
  let PP₂:IndexType N→ (ℝ × X→ Y)→ Prop:=fun i f ↦
    ∀ x,∀ t≥ T i.toNat,f (t,x)=f (T i.toNat,x)
  have hPP₀: ∀ p:ℝ × X,PP₀ p fun p:ℝ × X ↦ f₀ p.2:=fun (t,x) ↦
    ⟨init x,fun _ ↦ rfl,init' _⟩
  have ind': ∀ (i) (f:ℝ × X→ Y),(∀ p,PP₀ p f)→ PP₂ i f→ (∀ j < i,∀ p,PP₁ j p f)→
      ∃ f':ℝ × X→ Y,(∀ p,PP₀ p f')∧(¬IsMax i→ PP₂ i.succ f')∧
        (∀ j≤ i,∀ p,PP₁ j p f')∧ ∀ p ∉ Ici (T i.toNat) ×ˢ U i,f' p=f p:=by
    rintro i F h₀F h₂F h₁F
    replace h₁F: ∀ᶠ x:X in 𝓝ˢ (⋃ j < i,K j),P₁ x fun x ↦ F (T i.toNat,x):=by
      rw [eventually_nhdsSet_iUnion₂]
      intro j hj
      have: ∀ x:X,RestrictGermPredicate P₁ (K j) x fun x' ↦ F (1,x'):=fun x ↦
        h₁F j hj (1,x) rfl
      apply (forall_restrictGermPredicate_iff.mp this).germ_congr_set
      filter_upwards with x
      rw [h₂F _ _ (T_lt _).le]
    rcases ind i (fun x ↦ F (T i.toNat,x)) (fun x ↦ (h₀F (_,x)).1) h₁F with
        ⟨F',h₀F',h₁F',h₂F',hUF',hpast_F',hfutur_F'⟩
    clear ind
    let F'':ℝ × X→ Y:=fun p:ℝ × X ↦
      if p.1≤ T i.toNat then F p else F' ((2:ℝ) ^ (i.toNat + 1) * (p.1 - T i.toNat)) p.2
    have loc₁: ∀ p:ℝ × X,p.1≤ T i.toNat→ (F'':Germ (𝓝 p) Y)=F:=by
      dsimp only [PP₂] at h₂F
      rintro ⟨t,x⟩ (ht:t≤ _)
      rcases eq_or_lt_of_le ht with (rfl | ht)
      · apply Quotient.sound
        replace hpast_F': ↿F'=ᶠ[𝓝 (0,x)] fun q:ℝ × X ↦ F (T i.toNat,q.2):=by
          have:𝓝 (0:ℝ)≤ 𝓝ˢ (Iic 0):=nhds_le_nhdsSet self_mem_Iic
          apply mem_of_superset (prod_mem_nhds (hpast_F'.filter_mono this) univ_mem)
          rintro ⟨t',x'⟩ ⟨ht',-⟩
          exact (congr_fun ht' x':_)
        have lim:Tendsto (fun x:ℝ × X ↦ ((2:ℝ) ^ (i.toNat + 1) * (x.1 - T i.toNat),x.2))
            (𝓝 (T i.toNat,x)) (𝓝 (0,x)):=by
          rw [nhds_prod_eq,nhds_prod_eq]
          have limt:Tendsto (fun t ↦ (2:ℝ) ^ (i.toNat + 1) * (t - T i.toNat))
              (𝓝 (T i.toNat)) (𝓝 0):=
            Continuous.tendsto' (by fun_prop) _ _ (by simp)
          exact limt.prodMap tendsto_id
        filter_upwards [hpast_F'.comp_tendsto lim]
        dsimp [F'']
        rintro ⟨t,x⟩ h'
        split_ifs with h
        · rfl
        · push Not at h
          change (↿F') ((2:ℝ) ^ (i.toNat + 1) * (t - T i.toNat),x)=_
          rw [h',h₂F x t h.le]
      · have hp: ∀ᶠ p:ℝ × X in 𝓝 (t,x),p.1≤ T i.toNat:=
          continuousAt_fst (p:=(t,x)) (Iic_mem_nhds ht)
        apply Quotient.sound
        exact hp.mono fun p hp ↦ if_pos hp
    have loc₂: ∀ p:ℝ × X,p.1 > T i.toNat→
        (F'':Germ (𝓝 p) Y)=fun p:ℝ × X ↦
          F' ((2:ℝ) ^ (i.toNat + 1) * (p.1 - T i.toNat)) p.2:=fun (t,x) ht ↦ by
      apply Quotient.sound
      have hp: ∀ᶠ p:ℝ × X in 𝓝 (t,x),¬p.1≤ T i.toNat:=by
        apply mem_of_superset (prod_mem_nhds (Ioi_mem_nhds ht) univ_mem)
        rintro ⟨t',x'⟩ ⟨ht',-⟩
        simpa using ht'
      exact hp.mono fun q hq ↦ if_neg hq
    refine ⟨F'',?_,?_,?_,?_⟩
    · intro p
      by_cases! ht:p.1≤ T i.toNat
      · rw [loc₁ _ ht]
        apply h₀F
      · obtain ⟨t,x⟩:=p
        rw [loc₂ _ ht]
        refine ⟨h₀F' ((2:ℝ) ^ (i.toNat + 1) * (t - T i.toNat)) x,?_,?_⟩
        · rintro (rfl:t=0)
          exact (lt_irrefl _ ((T_nonneg i.toNat).trans_lt ht)).elim
        · simpa only [mul_sub,neg_mul]
            using! hP₂ ((2:ℝ) ^ (i.toNat + 1)) (-(2:ℝ) ^ (i.toNat + 1) * T i.toNat)
              (t,x) (↿F') (h₂F' _)
    · intro hi x t ht
      rw [i.toNat_succ hi] at ht ⊢
      have h₂t: ¬t≤ T i.toNat:=((T_lt_succ i.toNat).trans_le ht).not_ge
      dsimp only [F'']
      rw [if_neg h₂t,if_neg]
      · rw [hfutur_F'.self_of_nhdsSet,mul_T_succ_sub]
        conv=>
          rw [mem_Ici]
          congr
          rw [← mul_T_succ_sub i.toNat]
        gcongr
      · push Not
        apply T_lt_succ
    · rintro j hj ⟨t,x⟩ (rfl:t=1)
      replace h₁F':=eventually_nhdsSet_iUnion₂.mp h₁F' j hj
      rw [loc₂ (1,x) (T_lt i.toNat)]
      revert x
      change ∀ x:X,RestrictGermPredicate P₁ (K j) x fun x':X ↦
          F' ((2:ℝ) ^ (i.toNat + 1) * (1 - T i.toNat)) x'
      rw [forall_restrictGermPredicate_iff]
      apply h₁F'.germ_congr_set
      filter_upwards
      apply congr_fun (hfutur_F'.self_of_nhdsSet ..)
      rw [mem_Ici]
      conv=>congr; skip; rw [← mul_T_succ_sub i.toNat]
      gcongr
      exact (T_lt _).le
    · rintro ⟨t,x⟩ htx
      simp only [prodMk_mem_set_prod_eq,mem_Ici,not_and_or,not_le] at htx
      obtain (ht | hx):=htx
      · change (↑F'':Germ (𝓝 (t,x)) Y).value=(↑F:Germ (𝓝 (t,x)) Y).value
        rw [loc₁ (t,x) ht.le]
      · dsimp only [F'']
        split_ifs with ht
        · rfl
        · rw [hUF' _ x hx]
          push Not at ht
          rw [h₂F x _ ht.le]
  rcases inductive_construction PP₀ PP₁ PP₂ (U_fin.prod_left fun i ↦ Ici (T i.toNat))
      ⟨fun p ↦ f₀ p.2,hPP₀,fun x t _ ↦ rfl⟩ ind' with
    ⟨F,hF,h'F⟩
  clear ind ind' hPP₀
  refine ⟨curry F,?_,?_,?_,?_⟩
  · exact funext fun x ↦ (hF (0,x)).2.1 rfl
  · exact fun t x ↦ (hF (t,x)).1
  · intro x
    obtain ⟨j,hj⟩: ∃ j,x∈ K j:=by simpa using (by simp [K_cover]:x∈ ⋃ j,K j)
    exact (h'F j (1,x) rfl hj).self_of_nhds
  · exact fun p ↦ (hF p).2.2
lemma inductive_htpy_construction {X Y:Type*}
    [EMetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
    (P₀ P₁: ∀ x:X,Germ (𝓝 x) Y→ Prop)
    (P₂: ∀ p:ℝ × X,Germ (𝓝 p) Y→ Prop)
    (hP₂: ∀ (a b) (p:ℝ × X) (f:ℝ × X→ Y),P₂ (a * p.1 + b,p.2) f→
      P₂ p fun p:ℝ × X ↦ f (a * p.1 + b,p.2))
    (hP₂': ∀ t x (f:X→ Y),P₀ x f→ P₂ (t,x) fun p:ℝ × X ↦ f p.2)
    {f₀:X→ Y} (init: ∀ x,P₀ x f₀)
    (ind: ∀ x,∃ V∈ 𝓝 x,∀ K₁ ⊆ V,∀ K₀ ⊆ interior K₁,IsCompact K₀→ IsCompact K₁→
      ∀ (C:Set X) (f:X→ Y),IsClosed C→ (∀ x,P₀ x f)→
      (∀ᶠ x in 𝓝ˢ (C),P₁ x f)→ ∃ F:ℝ→ X→ Y,(∀ t,∀ x,P₀ x <| F t)
        ∧(∀ᶠ x in 𝓝ˢ (C ∪ K₀),P₁ x <| F 1)∧
      (∀ p,P₂ p ↿F)∧(∀ t,∀ x ∉ K₁,F t x=f x)∧
      (∀ᶠ t in 𝓝ˢ (Iic 0),F t=f)∧ ∀ᶠ t in 𝓝ˢ (Ici 1),F t=F 1):
    ∃ F:ℝ→ X→ Y,F 0=f₀∧(∀ t x,P₀ x (F t))∧(∀ x,P₁ x (F 1))∧ ∀ p,P₂ p ↿F:=by
  let P (V:Set X):Prop:=  ∀ K₁ ⊆ V,∀ K₀ ⊆ interior K₁,IsCompact K₀→ IsCompact K₁→
      ∀ (C:Set X) (f:X→ Y),IsClosed C→ (∀ x,P₀ x f)→
      (∀ᶠ x in 𝓝ˢ (C),P₁ x f)→ ∃ F:ℝ→ X→ Y,(∀ t,∀ x,P₀ x <| F t)
        ∧(∀ᶠ x in 𝓝ˢ (C ∪ K₀),P₁ x <| F 1)∧
      (∀ p,P₂ p ↿F)∧(∀ t,∀ x ∉ K₁,F t x=f x)∧
      (∀ᶠ t in 𝓝ˢ (Iic 0),F t=f)∧ ∀ᶠ t in 𝓝ˢ (Ici 1),F t=F 1
  have P_anti:Antitone P:=fun U V UV hV K₁ K₁U ↦ hV K₁ (K₁U.trans UV)
  have P_empty:P ∅ :=by
    intro K₁ K₁V K₀ K₀K₁ _ _ C f _ hf hf'
    have K₀_eq:K₀= ∅ :=subset_empty_iff.mp <| K₀K₁.trans interior_subset |>.trans K₁V
    use fun _ x ↦ f x
    simp [hf,hf',K₀_eq]
    tauto
  rcases exists_locallyFinite_subcover_of_locally isClosed_univ P_anti P_empty
    (by simpa only [mem_univ,forall_true_left] using ind) with
    ⟨K:IndexType 0→ Set X,W:IndexType 0→ Set X,K_cpct,W_op,hW,K_subW,W_fin,K_cover⟩
  apply inductive_htpy_construction' P₀ P₁ P₂ hP₂ W_fin (univ_subset_iff.mp K_cover) init
    (fun ⟨t,x⟩ ↦  hP₂' t x f₀ (init x))
  intro i f hf₀ hf₁
  obtain ⟨K₁,K₁_cpct,KiK₁,K₁W⟩: ∃ K₁,IsCompact K₁∧K i ⊆ interior K₁∧K₁ ⊆ W i:=
    exists_compact_between (K_cpct i) (W_op i) (K_subW i)
  rcases hW i K₁ K₁W (K i) KiK₁ (K_cpct i) K₁_cpct (⋃ j < i,K j) f
    ((finite_lt_nat i).isClosed_biUnion fun j _ ↦ (K_cpct j).isClosed) hf₀ hf₁
    with ⟨F,hF₀,hF₁,hF₂,hFK₁,ht⟩
  refine ⟨F,hF₀,?_,hF₂,?_,ht⟩
  · apply hF₁.filter_mono
    gcongr
    rw [biUnion_le]
  · exact fun t x hx ↦ hFK₁ t x (notMem_subset K₁W hx)
end Htpy
end
section
open Function Set
section
variable {𝕜 𝕜' E E₂ E':Type*} [Semiring 𝕜] [PartialOrder 𝕜]
  [AddCommMonoid E] [Module 𝕜 E] [AddCommMonoid E₂] [Module 𝕜 E₂] [AddCommMonoid E']
  [Semiring 𝕜'] [PartialOrder 𝕜'] [IsOrderedRing 𝕜'] [Module 𝕜' E'] (σ:𝕜→+*o 𝕜')
public def reallyConvexHull (𝕜:Type*) {E:Type*}
    [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E]
    (s:Set E):Set E:=
  {e | ∃ w:E→ 𝕜,0≤ w∧support w ⊆ s∧ ∑ᶠ x,w x=1∧e= ∑ᶠ x,w x • x}
lemma finsum.exists_ne_zero_of_sum_ne_zero {β α:Type*} {s:Finset α} {f:α→ β}
    [AddCommMonoid β]: ∑ᶠ x∈ s,f x≠ 0→ ∃ a∈ s,f a≠ 0:=by
  rw [finsum_mem_finset_eq_sum]
  exact Finset.exists_ne_zero_of_sum_ne_zero
lemma finite_of_finprod_ne_one {M:Type*} {ι:Sort _} [CommMonoid M] {f:ι→ M}
    (h: ∏ᶠ i,f i≠ 1):(mulSupport f).Finite:=by
  classical
  rw [finprod_def] at h
  contrapose h
  rw [dif_neg (by exact h)]
lemma finite_of_finsum_ne_zero {M:Type*} {ι:Sort _} [AddCommMonoid M] {f:ι→ M}
    (h: ∑ᶠ i,f i≠ 0):(support f).Finite:=by
  classical
  rw [finsum_def] at h; by_contra hinf; exact h (dif_neg hinf)
lemma support_finite_of_finsum_eq_of_neZero {M:Type*} {ι:Sort _} [AddCommMonoid M]
    {f:ι→ M} {x:M} [NeZero x] (h: ∑ᶠ i,f i=x):(support f).Finite:=by
  apply finite_of_finsum_ne_zero
  rw [h]
  apply NeZero.ne
lemma sum_mem_reallyConvexHull [IsOrderedRing 𝕜]
    {s:Set E} {ι:Type*} {t:Finset ι} {w:ι→ 𝕜} {z:ι→ E}
    (h₀: ∀ i∈ t,0≤ w i) (h₁: ∑ i∈ t,w i=1) (hz: ∀ i∈ t,z i∈ s):
    ∑ i∈ t,w i • z i∈ reallyConvexHull 𝕜 s:=by
  classical
  refine ⟨fun e ↦ ∑ᶠ i∈ t.filter fun j ↦ z j=e,w i,?_,?_,?_,?_⟩
  · rw [Pi.le_def]
    exact fun e ↦ finsum_nonneg fun i ↦ finsum_nonneg fun hi ↦ h₀ _ (Finset.mem_of_mem_filter i hi)
  · intro e he
    rw [mem_support] at he
    obtain ⟨a,h,ha⟩:=finsum.exists_ne_zero_of_sum_ne_zero he
    rw [Finset.mem_filter] at h
    rcases h with ⟨h,rfl⟩
    exact hz a h
  · simp_rw [← h₁,finsum_mem_finset_eq_sum,finsum_sum_filter z ..]
  · simp_rw [finsum_mem_finset_eq_sum,Finset.sum_smul]
    rw [← finsum_sum_filter z]
    congr with x
    rw [Finset.sum_congr rfl]
    intro y hy
    rw [Finset.mem_filter] at hy
    rw [hy.2]
lemma reallyConvexHull_mono:Monotone (reallyConvexHull 𝕜:Set E→ Set E):=by
  rintro s t h _ ⟨w,w_pos,supp_w,sum_w,rfl⟩
  exact ⟨w,w_pos,supp_w.trans h,sum_w,rfl⟩
public def ReallyConvex (𝕜:Type*) {E:Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] (s:Set E):Prop:=
  s= ∅ ∨ ∀ w:E→ 𝕜,0≤ w→ support w ⊆ s→ ∑ᶠ x,w x=1→ ∑ᶠ x,w x • x∈ s
variable {s:Set E}
@[simp]
lemma reallyConvex_empty:ReallyConvex 𝕜 (∅ :Set E):=Or.inl rfl
@[simp]
lemma reallyConvex_univ:ReallyConvex 𝕜 (univ:Set E):=Or.inr fun _ _ _ _ ↦ mem_univ _
lemma Nontrivial.reallyConvex_iff [Nontrivial 𝕜]:
    ReallyConvex 𝕜 s↔ ∀ w:E→ 𝕜,0≤ w→ support w ⊆ s→ ∑ᶠ x,w x=1→ ∑ᶠ x,w x • x∈ s:=by
  rw [ReallyConvex,or_iff_right_iff_imp]
  rintro rfl w hw h2w h3w
  obtain rfl:w=0:=by ext; simp at h2w; simp [h2w]
  simp at h3w
lemma Subsingleton.reallyConvex [Subsingleton 𝕜]:ReallyConvex 𝕜 s:=by
  rcases eq_empty_or_nonempty s with (rfl | ⟨z,hz⟩)
  · exact reallyConvex_empty
  · refine Or.inr fun w _ _ _ ↦ ?_
    convert hz
    have:=Module.subsingleton 𝕜 E
    exact Subsingleton.elim ..
lemma reallyConvex_iff_hull [Nontrivial 𝕜]:ReallyConvex 𝕜 s↔reallyConvexHull 𝕜 s ⊆ s:=by
  rw [Nontrivial.reallyConvex_iff]
  constructor
  · rintro h _ ⟨w,w_pos,supp_w,sum_w,rfl⟩
    exact h w w_pos supp_w sum_w
  · rintro h w w_pos supp_w sum_w
    exact h ⟨w,w_pos,supp_w,sum_w,rfl⟩
lemma ReallyConvex.sum_mem [Nontrivial 𝕜] [IsOrderedRing 𝕜]
    (hs:ReallyConvex 𝕜 s) {ι:Type*} {t:Finset ι} {w:ι→ 𝕜} {z:ι→ E}
    (h₀: ∀ i∈ t,0≤ w i) (h₁: ∑ i∈ t,w i=1) (hz: ∀ i∈ t,z i∈ s):
    ∑ i∈ t,w i • z i∈ s:=
  reallyConvex_iff_hull.mp hs (sum_mem_reallyConvexHull h₀ h₁ hz)
lemma ReallyConvex.finsum_mem [Nontrivial 𝕜] [IsOrderedRing 𝕜]
    (hs:ReallyConvex 𝕜 s) {ι:Type*} {w:ι→ 𝕜} {z:ι→ E}
    (h₀: ∀ i,0≤ w i) (h₁: ∑ᶠ i,w i=1) (hz: ∀ i∈ support w,z i∈ s):
    ∑ᶠ i,w i • z i∈ s:=by
  rw [finsum_eq_sum_of_support_subset_of_finite _ _ (hasFiniteSupport_of_finsum_eq_one h₁)]
  swap; · exact support_smul_subset_left w z
  apply hs.sum_mem fun i _ ↦ h₀ i
  · rw [← finsum_eq_sum,h₁]
  · intro i hi; exact hz i ((Set.Finite.mem_toFinset _).mp hi)
lemma ReallyConvex.add_mem [IsOrderedRing 𝕜] (hs:ReallyConvex 𝕜 s) {w₁ w₂:𝕜} {z₁ z₂:E}
    (hw₁:0≤ w₁) (hw₂:0≤ w₂) (hw:w₁ + w₂=1) (hz₁:z₁∈ s) (hz₂:z₂∈ s):
    w₁ • z₁ + w₂ • z₂∈ s:=by
  cases subsingleton_or_nontrivial 𝕜
  · have:=Module.subsingleton 𝕜 E
    rwa [Subsingleton.mem_iff_nonempty] at hz₁ ⊢
  suffices ∑ b:Bool,cond b w₁ w₂ • cond b z₁ z₂∈ s by simpa using this
  apply hs.sum_mem <;> simp [*]
lemma ReallyConvex.inter {t:Set E} (hs:ReallyConvex 𝕜 s) (ht:ReallyConvex 𝕜 t):
    ReallyConvex 𝕜 (s ∩ t):=by
  rcases hs with (rfl | hs); · simp
  rcases ht with (rfl | ht); · simp
  refine Or.inr fun w w_pos supp_w sum_w ↦ ?_
  cases Set.subset_inter_iff.mp supp_w
  constructor
  · apply hs <;> assumption
  · apply ht <;> assumption
lemma ReallyConvex.preimageₛₗ (f:E→ₛₗ[σ.toRingHom] E') {s:Set E'} (hs:ReallyConvex 𝕜' s):
    ReallyConvex 𝕜 (f ⁻¹' s):=by
  cases subsingleton_or_nontrivial 𝕜'
  · have:Subsingleton E':=Module.subsingleton 𝕜' E'
    refine Subsingleton.set_cases ?_ ?_ s
    · simp_rw [preimage_empty,reallyConvex_empty]
    · simp_rw [preimage_univ,reallyConvex_univ]
  · refine Or.inr fun w hw h2w h3w ↦ ?_
    have h4w:(support w).Finite:=hasFiniteSupport_of_finsum_eq_one h3w
    have:(support fun x ↦ w x • x).Finite:=h4w.subset (support_smul_subset_left w id)
    simp_rw [mem_preimage,map_finsum f this,map_smulₛₗ f]
    apply hs.finsum_mem
    · intro i; rw [← map_zero σ]; apply σ.monotone'; apply hw
    · rw [← map_finsum _ h4w,h3w,map_one]
    · intro i hi; apply h2w; rw [mem_support] at hi ⊢; contrapose! hi; rw [hi,map_zero]
lemma ReallyConvex.preimage [IsOrderedRing 𝕜]
    (f:E→ₗ[𝕜] E₂) {s:Set E₂} (hs:ReallyConvex 𝕜 s):
    ReallyConvex 𝕜 (f ⁻¹' s):=
  ReallyConvex.preimageₛₗ (OrderRingHom.id 𝕜) f hs
end
section
variable (𝕜:Type*) {E:Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E]
lemma reallyConvex_iff_convex {s:Set E}:ReallyConvex 𝕜 s↔Convex 𝕜 s:=by
  refine ⟨fun h ↦ ?_,fun h ↦ ?_⟩
  · intro x hx y hy v w hv hw hvw; apply ReallyConvex.add_mem <;> assumption
  · exact Or.inr fun w hw h2w h3w ↦ h.finsum_mem hw h3w fun i hi ↦ h2w <| mem_support.mpr hi
end
end
section
open Filter Set
open scoped Manifold Topology ContDiff
section
variable {𝕜:Type*} [NontriviallyNormedField 𝕜]
  {E:Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {E':Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H:Type*} [TopologicalSpace H] {I:ModelWithCorners 𝕜 E H}
  {H':Type*} [TopologicalSpace H'] {I':ModelWithCorners 𝕜 E' H'}
  {N:Type*} [TopologicalSpace N] [ChartedSpace H N]
  {E'':Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] {H'':Type*} [TopologicalSpace H'']
  {I'':ModelWithCorners 𝕜 E'' H''} {N':Type*} [TopologicalSpace N'] [ChartedSpace H'' N']
  {G:Type*} [CommMonoid G] [TopologicalSpace G] [ChartedSpace H' G] [ContMDiffMul I' ∞ G]
lemma SmoothMap.coe_prod {ι:Type*} (f:ι→ C^∞⟮I,N; I',G⟯) (s:Finset ι):
    ⇑(∏ i∈ s,f i)= ∏ i∈ s,⇑(f i):=
  map_prod (ContMDiffMap.coeFnMonoidHom:C^∞⟮I,N; I',G⟯ →* N→ G) f s
lemma SmoothMap.coe_sum {ι:Type*} {G:Type*} [AddCommMonoid G] [TopologicalSpace G]
    [ChartedSpace H' G] [ContMDiffAdd I' ∞ G] (f:ι→ C^∞⟮I,N; I',G⟯) (s:Finset ι):
    ⇑(∑ i∈ s,f i)= ∑ i∈ s,⇑(f i):=by
  induction s using Finset.cons_induction with
  | empty=>rfl
  | cons a s ha ih=>rw [Finset.sum_cons,Finset.sum_cons,← ih]; rfl
end
section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {E':Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H:Type*} [TopologicalSpace H] (I:ModelWithCorners ℝ E H)
  {H':Type*} [TopologicalSpace H'] {I':ModelWithCorners ℝ E' H'}
  {N:Type*} [TopologicalSpace N] [ChartedSpace H N]
  {E'':Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'':Type*} [TopologicalSpace H''] {I'':ModelWithCorners ℝ E'' H''}
  {N':Type*} [TopologicalSpace N'] [ChartedSpace H'' N']
  (F:Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (G:Type*) [AddCommGroup G] [Module ℝ G]
public def RingHom.germOfContMDiffMap (x:N):C^∞⟮I,N; 𝓘(ℝ),ℝ⟯ →+* Germ (𝓝 x) ℝ:=
  RingHom.comp (Germ.coeRingHom _) ContMDiffMap.coeFnRingHom
public def smoothGerm (x:N):Subring (Germ (𝓝 x) ℝ):=
  (RingHom.germOfContMDiffMap I x).range
public instance (x:N):Coe C^∞⟮I,N; 𝓘(ℝ),ℝ⟯ (smoothGerm I x):=
  ⟨fun f ↦ ⟨(f:N→ ℝ),⟨f,rfl⟩⟩⟩
@[simp]
lemma smoothGerm.coe_coe (f:C^∞⟮I,N; 𝓘(ℝ),ℝ⟯) (x:N):
    ((f:smoothGerm I x):(𝓝 x).Germ ℝ)=(f:(𝓝 x).Germ ℝ):=
  rfl
@[simp]
lemma smoothGerm.coe_sum {ι} (f:ι→ C^∞⟮I,N; 𝓘(ℝ),ℝ⟯) (s:Finset ι) (x:N):
    ((∑ i∈ s,f i:C^∞⟮I,N; 𝓘(ℝ),ℝ⟯):smoothGerm I x)= ∑ i∈ s,(f i:smoothGerm I x):=
  map_sum (RingHom.rangeRestrict (RingHom.germOfContMDiffMap I x)) f s
@[simp]
lemma smoothGerm.coe_eq_coe (f g:C^∞⟮I,N; 𝓘(ℝ),ℝ⟯) {x:N} (h: ∀ᶠ y in 𝓝 x,f y=g y):
    (f:smoothGerm I x)=(g:smoothGerm I x):=by
  ext
  apply Quotient.sound
  exact h
example (x:N):Module (smoothGerm I x) (Germ (𝓝 x) G):=by infer_instance
example (x:N):Module (Germ (𝓝 x) ℝ) (Germ (𝓝 x) F):=by infer_instance
end
section
variable {ι:Type*}
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H:Type*}
  [TopologicalSpace H] {I:ModelWithCorners ℝ E H} {M:Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {G:Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {HG:Type*} [TopologicalSpace HG]
  (IG:ModelWithCorners ℝ G HG) {N:Type*} [TopologicalSpace N] [ChartedSpace HG N]
  [IsManifold IG ∞ N]
public def smoothGerm.valueOrderRingHom (x:N):smoothGerm IG x→+*o ℝ:=
  Filter.Germ.valueOrderRingHom.comp <| Subring.orderedSubtype _
public def smoothGerm.valueRingHom (x:N):smoothGerm IG x→+* ℝ:=
  Filter.Germ.valueRingHom.comp <| Subring.subtype _
omit [IsManifold IG ∞ N] in
lemma smoothGerm.valueOrderRingHom_toRingHom (x:N):
    (smoothGerm.valueOrderRingHom IG x).toRingHom=smoothGerm.valueRingHom IG x:=
  rfl
namespace Filter.Germ
public def valueₛₗ {F} [AddCommMonoid F] [Module ℝ F] (x:N):
    Germ (𝓝 x) F→ₛₗ[smoothGerm.valueRingHom IG x] F:=
  { Filter.Germ.valueAddHom with
    toFun:=Filter.Germ.value
    map_smul':=fun φ ψ ↦ (φ:Germ (𝓝 x) ℝ).value_smul ψ }
variable (I)
protected def ContMDiffAt' {x:M} (φ:Germ (𝓝 x) N) (n:WithTop ℕ∞):Prop:=
  Quotient.liftOn' φ (fun f ↦ CMDiffAt n f x) fun f g h ↦
    propext <| by
      constructor
      all_goals refine fun H ↦ H.congr_of_eventuallyEq ?_
      exacts [h.symm,h]
protected nonrec def ContMDiffAt {x:M} (φ:Germ (𝓝 x) F) (n:WithTop ℕ∞):Prop:=
  φ.ContMDiffAt' I 𝓘(ℝ,F) n
public nonrec def mfderiv {x:M} (φ:Germ (𝓝 x) N):
    TangentSpace% x→L[ℝ] TangentSpace% φ.value:=
  @Quotient.hrecOn _ (germSetoid (𝓝 x) N)
    (fun φ:Germ (𝓝 x) N ↦ TangentSpace% x→L[ℝ] TangentSpace% φ.value) φ
    (fun f ↦ mfderiv% f x) fun _f _g hfg ↦ heq_of_eq (EventuallyEq.mfderiv_eq hfg:_)
variable {I}
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
lemma _root_.smoothGerm.contMDiffAt {x:M} (φ:smoothGerm I x) {n:ℕ∞}:
    (φ:Germ (𝓝 x) ℝ).ContMDiffAt I n:=by
  rcases φ with ⟨_,g,rfl⟩
  apply g.contMDiff.of_le (mod_cast le_top)
protected nonrec theorem ContMDiffAt.add {x:M} {φ ψ:Germ (𝓝 x) F} {n:ℕ∞}:
    φ.ContMDiffAt I n→ ψ.ContMDiffAt I n→ (φ + ψ).ContMDiffAt I n:=
  Germ.inductionOn φ fun _f hf ↦ Germ.inductionOn ψ fun _g hg ↦ hf.add hg
protected nonrec theorem ContMDiffAt.smul {x:M} {φ:Germ (𝓝 x) ℝ} {ψ:Germ (𝓝 x) F}
    {n:ℕ∞}:φ.ContMDiffAt I n→ ψ.ContMDiffAt I n→ (φ • ψ).ContMDiffAt I n:=
  Germ.inductionOn φ fun _f hf ↦ Germ.inductionOn ψ fun _g hg ↦ hf.smul hg
lemma ContMDiffAt.sum {x:M} {ι} {s:Finset ι} {n:ℕ∞} {f:ι→ Germ (𝓝 x) F}
    (h: ∀ i∈ s,(f i).ContMDiffAt I n):(∑ i∈ s,f i).ContMDiffAt I n:=by
  classical
  induction s using Finset.induction_on with
  | empty=>rw [Finset.sum_empty]; exact contMDiffAt_const
  | insert φ s hφs hs=>
  simp only [Finset.mem_insert,forall_eq_or_imp] at h
  rw [Finset.sum_insert hφs]
  exact h.1.add (hs h.2)
end Filter.Germ
end
section
variable {E₁ E₂ F H₁ M₁ H₂ M₂:Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H₁] (I₁:ModelWithCorners ℝ E₁ H₁)
  [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  [SigmaCompactSpace M₁] [T2Space M₁]
  [TopologicalSpace H₂] (I₂:ModelWithCorners ℝ E₂ H₂)
  [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
open scoped Filter
open Function
namespace Filter.Germ
public def ContMDiffAtProd {x:M₁} (φ:Germ (𝓝 x) (M₂→ F)) (n:ℕ∞):Prop:=
  Quotient.liftOn' φ (fun f ↦ ∀ y:M₂,ContMDiffAt (I₁.prod I₂) 𝓘(ℝ,F) n (uncurry f) (x,y))
    fun f g h ↦ propext <| by
        change {x' | f x'=g x'}∈ 𝓝 x at h
        constructor
        all_goals
          refine fun H y ↦ (H y).congr_of_eventuallyEq ?_
          clear H
          replace h:{x' | f x'=g x'} ×ˢ (univ:Set M₂)∈ 𝓝 x ×ˢ 𝓝 y:=prod_mem_prod h univ_mem
          rw [← nhds_prod_eq] at h
          apply mem_of_superset h
          rintro ⟨x',y'⟩ ⟨hx':f x'=g x',-⟩
          simp only [mem_ofPred_eq,uncurry_apply_pair]
          apply congr_fun
        exacts [hx'.symm,hx']
variable {I₁ I₂}
omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] [IsManifold I₁ ∞ M₁]
  [SigmaCompactSpace M₁] [T2Space M₁] [IsManifold I₂ ∞ M₂]
lemma ContMDiffAtProd.add {x:M₁} {φ ψ:Germ (𝓝 x) <| M₂→ F} {n:ℕ∞}:
    φ.ContMDiffAtProd I₁ I₂ n→ ψ.ContMDiffAtProd I₁ I₂ n→ (φ + ψ).ContMDiffAtProd I₁ I₂ n:=
  Germ.inductionOn φ fun _f hf ↦ Germ.inductionOn ψ fun _g hg y ↦ (hf y).add (hg y)
lemma ContMDiffAtProd.smul {x:M₁} {φ:Germ (𝓝 x) <| M₂→ ℝ}
    {ψ:Germ (𝓝 x) <| M₂→ F} {n:ℕ∞}:
    φ.ContMDiffAtProd I₁ I₂ n→ ψ.ContMDiffAtProd I₁ I₂ n→ (φ • ψ).ContMDiffAtProd I₁ I₂ n:=
  Germ.inductionOn φ fun _f hf ↦ Germ.inductionOn ψ fun _g hg y ↦ (hf y).smul (hg y)
lemma ContMDiffAt.smul_prod {x:M₁} {φ:Germ (𝓝 x) ℝ} {ψ:Germ (𝓝 x) (M₂→ F)}
    {n:ℕ∞}:φ.ContMDiffAt I₁ n→ ψ.ContMDiffAtProd I₁ I₂ n→ (φ • ψ).ContMDiffAtProd I₁ I₂ n:=
  Germ.inductionOn φ fun _f hf ↦ Germ.inductionOn ψ fun _g hg y ↦
    .smul (.comp _ hf contMDiffAt_fst) (hg y)
lemma ContMDiffAtProd.sum {x:M₁} {ι} {s:Finset ι} {n:ℕ∞}
    {f:ι→ Germ (𝓝 x) (M₂→ F)} (h: ∀ i∈ s,(f i).ContMDiffAtProd I₁ I₂ n):
    (∑ i∈ s,f i).ContMDiffAtProd I₁ I₂ n:=by
  classical
  induction s using Finset.induction_on with
  | empty=>
    rw [Finset.sum_empty]; intro y
    exact contMDiffAt_const (x:=(x,y)) (c:=(0:F))
  | insert φ s hφs hs=>
  simp only [Finset.mem_insert,forall_eq_or_imp] at h
  rw [Finset.sum_insert hφs]
  exact h.1.add (hs h.2)
end Filter.Germ
end
end
section
open scoped Topology
open Set Function Filter
variable {ι:Type*}
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H:Type*} [TopologicalSpace H] {I:ModelWithCorners ℝ E H}
  {M:Type*} [TopologicalSpace M] [ChartedSpace H M]
section
variable {F:Type*} [AddCommGroup F] [Module ℝ F]
namespace SmoothPartitionOfUnity
variable {s:Set M} (ρ:SmoothPartitionOfUnity ι I M s) {x:M}
lemma sum_germ (hx:x∈ interior s:=by simp):
    ∑ i∈ ρ.fintsupport x,(ρ i:smoothGerm I x)=1:=by
  have: ∀ᶠ y in 𝓝 x,y∈ interior s:=isOpen_interior.eventually_mem hx
  have: ∀ᶠ y in 𝓝 x,(⇑(∑ i∈ ρ.fintsupport x,ρ i)) y=1:=by
    filter_upwards [ρ.eventually_finsupport_subset x,this] with y hy hy'
    rw [SmoothMap.coe_sum,Finset.sum_apply]
    apply ρ.toPartitionOfUnity.sum_finsupport' (interior_subset hy') hy
  rw [← smoothGerm.coe_sum]
  exact smoothGerm.coe_eq_coe _ _ 1 this
public def combine (ρ:SmoothPartitionOfUnity ι I M s) (φ:ι→ M→ F) (x:M):F:=
  ∑ᶠ i,ρ i x • φ i x
lemma germ_combine_mem (φ:ι→ M→ F) (hx:x∈ interior s:=by simp):
    (ρ.combine φ:Germ (𝓝 x) F)∈
      reallyConvexHull (smoothGerm I x) ((fun i ↦ (φ i:Germ (𝓝 x) F)) '' ρ.fintsupport x):=by
  change x∈ interior s at hx
  have:(ρ.combine φ:Germ (𝓝 x) F)=
      ∑ i∈ ρ.fintsupport x,(ρ i:smoothGerm I x) • (φ i:Germ (𝓝 x) F):=by
    suffices (ρ.combine φ:Germ (𝓝 x) F)=
        ↑(∑ i∈ ρ.fintsupport x,((ρ i:M→ ℝ) • φ i:M→ F)) by
      rw [this,Germ.coe_sum]; rfl
    rw [Germ.coe_eq]
    filter_upwards [ρ.eventually_finsupport_subset x] with x' hx'
    simp_rw [SmoothPartitionOfUnity.combine,Finset.sum_apply,Pi.smul_apply']
    rw [finsum_eq_sum_of_support_subset]
    refine Subset.trans ?_ (Finset.coe_subset.mpr hx')
    rw [SmoothPartitionOfUnity.finsupport,PartitionOfUnity.finsupport,Finite.coe_toFinset]
    apply support_smul_subset_left
  rw [this]
  refine sum_mem_reallyConvexHull ?_ (ρ.sum_germ hx) (fun i hi ↦ mem_image_of_mem _ hi)
  · intro i _
    filter_upwards using fun a ↦ ρ.nonneg i a
end SmoothPartitionOfUnity
end
end
section
open scoped Topology Manifold ContDiff
open Set Function Filter
section
variable {ι:Type*}
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H:Type*}
  [TopologicalSpace H] {I:ModelWithCorners ℝ E H} {M:Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
section
variable {F:Type*} [AddCommGroup F] [Module ℝ F]
lemma exists_of_convex {P:(Σ x:M,Germ (𝓝 x) F)→ Prop}
    (hP: ∀ x:M,ReallyConvex (smoothGerm I x) {φ | P ⟨x,φ⟩})
    (hP': ∀ x:M,∃ f:M→ F,∀ᶠ x' in 𝓝 x,P ⟨x',f⟩): ∃ f:M→ F,∀ x,P ⟨x,f⟩:=by
  replace hP': ∀ x:M,∃ f:M→ F,∃ U∈ 𝓝 x,∀ x'∈ U,P ⟨x',f⟩:=by
    intro x
    rcases hP' x with ⟨f,hf⟩
    exact ⟨f,{x' | P ⟨x',↑f⟩},hf,fun _ ↦ id⟩
  choose φ U hU hφ using hP'
  rcases SmoothBumpCovering.exists_isSubordinate I isClosed_univ fun x _ ↦ hU x with ⟨ι,b,hb⟩
  let ρ:=b.toSmoothPartitionOfUnity
  refine ⟨fun x:M ↦ ∑ᶠ i,ρ i x • φ (b.c i) x,fun x₀ ↦ ?_⟩
  let g:ι→ Germ (𝓝 x₀) F:=fun i ↦ φ (b.c i)
  have:
    (fun x:M ↦ ∑ᶠ i,ρ i x • φ (b.c i) x:Germ (𝓝 x₀) F)∈
      reallyConvexHull (smoothGerm I x₀) (g '' ρ.fintsupport x₀):=
    ρ.germ_combine_mem fun i x ↦ φ (b.c i) x
  simp_rw [reallyConvex_iff_hull] at hP
  apply hP x₀; clear hP
  have H:g '' (ρ.fintsupport x₀) ⊆ {φ:(𝓝 x₀).Germ F | P ⟨x₀,φ⟩}:=by
    rintro _ ⟨i,hi,rfl⟩
    exact hφ _ _ (hb.toSmoothPartitionOfUnity  i <| (ρ.mem_fintsupport_iff _ i).mp hi)
  exact reallyConvexHull_mono H this
end
variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {G:Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {HG:Type*} [TopologicalSpace HG]
  (IG:ModelWithCorners ℝ G HG) {N:Type*} [TopologicalSpace N] [ChartedSpace HG N]
  [IsManifold IG ∞ N]
variable (I)
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M] in
lemma reallyConvex_contMDiffAt (x:M) (n:ℕ∞):
    ReallyConvex (smoothGerm I x) {φ:Germ (𝓝 x) F | φ.ContMDiffAt I n}:=by
  classical
  rw [Nontrivial.reallyConvex_iff]
  rintro w _w_pos w_supp w_sum
  have:(support w).Finite:=hasFiniteSupport_of_finsum_eq_one w_sum
  set fin_supp:=this.toFinset with H
  have:(support fun i:(𝓝 x).Germ F ↦ w i • i) ⊆ fin_supp:=by
    rw [Set.Finite.coe_toFinset]
    exact support_smul_subset_left w id
  rw [finsum_eq_sum_of_support_subset _ this]
  apply Filter.Germ.ContMDiffAt.sum fun φ hφ ↦ (smoothGerm.contMDiffAt _).smul (w_supp ?_)
  simpa [H] using hφ
lemma exists_contMDiff_of_convex {P:M→ F→ Prop} (hP: ∀ x,Convex ℝ {y | P x y}) {n:ℕ∞}
    (hP': ∀ x:M,∃ U∈ 𝓝 x,∃ f:M→ F,CMDiff[U] n f∧ ∀ x∈ U,P x (f x)):
    ∃ f:M→ F,CMDiff n f∧ ∀ x,P x (f x):=by
  let PP:(Σ x:M,Germ (𝓝 x) F)→ Prop:=fun p ↦ p.2.ContMDiffAt I n∧P p.1 p.2.value
  have hPP: ∀ x:M,ReallyConvex (smoothGerm I x) {φ | PP ⟨x,φ⟩}:=fun x ↦ by
    apply ReallyConvex.inter
    · apply reallyConvex_contMDiffAt
    let v:Germ (𝓝 x) F→ₛₗ[smoothGerm.valueRingHom I x] F:=Filter.Germ.valueₛₗ I x
    change ReallyConvex (smoothGerm I x) (v ⁻¹' {y | P x y})
    dsimp only [← smoothGerm.valueOrderRingHom_toRingHom] at v
    apply ReallyConvex.preimageₛₗ
    rw [reallyConvex_iff_convex]
    apply hP
  have hPP': ∀ x,∃ f:M→ F,∀ᶠ x' in 𝓝 x,PP ⟨x',f⟩:=fun x ↦ by
    rcases hP' x with ⟨U,U_in,f,hf,hf'⟩
    use f
    filter_upwards [eventually_mem_nhds_iff.mpr U_in] with y hy
    exact ⟨hf.contMDiffAt hy,hf' y (mem_of_mem_nhds hy)⟩
  rcases exists_of_convex hPP hPP' with ⟨f,hf⟩
  exact ⟨f,fun x ↦ (hf x).1,fun x ↦ (hf x).2⟩
lemma exists_contDiff_of_convex {P:E→ F→ Prop} (hP: ∀ x,Convex ℝ {y | P x y}) {n:ℕ∞}
    (hP': ∀ x:E,∃ U∈ 𝓝 x,∃ f:E→ F,ContDiffOn ℝ n f U∧ ∀ x∈ U,P x (f x)):
    ∃ f:E→ F,ContDiff ℝ n f∧ ∀ x,P x (f x):=by
  simp_rw [← contMDiff_iff_contDiff]
  simp_rw [← contMDiffOn_iff_contDiffOn] at hP' ⊢
  exact exists_contMDiff_of_convex _ hP hP'
end
section
variable {E₁ E₂ F:Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {H₁ M₁ H₂ M₂:Type*}
  [TopologicalSpace H₁] (I₁:ModelWithCorners ℝ E₁ H₁)
  [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  [TopologicalSpace H₂] (I₂:ModelWithCorners ℝ E₂ H₂)
  [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
  [IsManifold I₁ ∞ M₁] [IsManifold I₂ ∞ M₂] in
lemma reallyConvex_contMDiffAtProd {x:M₁} (n:ℕ∞):
    ReallyConvex (smoothGerm I₁ x) {φ:Germ (𝓝 x) (M₂→ F) | φ.ContMDiffAtProd I₁ I₂ n}:=by
  classical
  rw [Nontrivial.reallyConvex_iff]
  rintro w _w_pos w_supp w_sum
  set fin_supp:=(hasFiniteSupport_of_finsum_eq_one w_sum).toFinset with H
  have:(support fun i:(𝓝 x).Germ (M₂→ F) ↦ w i • i) ⊆ fin_supp:=by
    rw [show (fin_supp:Set _)=support w from (hasFiniteSupport_of_finsum_eq_one w_sum).coe_toFinset]
    exact support_smul_subset_left w id
  rw [finsum_eq_sum_of_support_subset _ this]
  apply Filter.Germ.ContMDiffAtProd.sum
  refine fun φ hφ ↦ (smoothGerm.contMDiffAt _).smul_prod (w_supp ?_)
  exact (Set.Finite.mem_toFinset _).mp hφ
omit [FiniteDimensional ℝ E₂] [IsManifold I₂ ∞ M₂] in
lemma exists_contMDiff_of_convex₂ {P:M₁→ (M₂→ F)→ Prop} [SigmaCompactSpace M₁] [T2Space M₁]
    (hP: ∀ x,Convex ℝ {f | P x f}) {n:ℕ∞}
    (hP': ∀ x:M₁,∃ U∈ 𝓝 x,∃ f:M₁→ M₂→ F,
      CMDiff[U ×ˢ (univ:Set M₂)] n (uncurry f)∧ ∀ y∈ U,P y (f y)):
    ∃ f:M₁→ M₂→ F,CMDiff n (uncurry f)∧ ∀ x,P x (f x):=by
  let PP:(Σ x:M₁,Germ (𝓝 x) (M₂→ F))→ Prop:=fun p ↦
    p.2.ContMDiffAtProd I₁ I₂ n∧P p.1 p.2.value
  have hPP: ∀ x:M₁,ReallyConvex (smoothGerm I₁ x) {φ | PP ⟨x,φ⟩}:=fun x ↦ by
    apply ReallyConvex.inter
    · apply reallyConvex_contMDiffAtProd
    let v:Germ (𝓝 x) (M₂→ F)→ₛₗ[smoothGerm.valueRingHom I₁ x] M₂→ F:=Filter.Germ.valueₛₗ I₁ x
    change ReallyConvex (smoothGerm I₁ x) (v ⁻¹' {y | P x y})
    dsimp only [← smoothGerm.valueOrderRingHom_toRingHom] at v
    apply ReallyConvex.preimageₛₗ
    rw [reallyConvex_iff_convex]
    apply hP
  have hPP': ∀ x,∃ f:M₁→ M₂→ F,∀ᶠ x' in 𝓝 x,PP ⟨x',f⟩:=fun x ↦ by
    rcases hP' x with ⟨U,U_in,f,hf,hf'⟩
    use f
    filter_upwards [eventually_mem_nhds_iff.mpr U_in] with y hy
    exact ⟨fun z ↦ hf.contMDiffAt (prod_mem_nhds hy univ_mem),hf' y (mem_of_mem_nhds hy)⟩
  rcases exists_of_convex hPP hPP' with ⟨f,hf⟩
  exact ⟨f,fun ⟨x,y⟩ ↦ (hf x).1 y,fun x ↦ (hf x).2⟩
omit [FiniteDimensional ℝ E₂] in
lemma exists_contDiff_of_convex₂ {P:E₁→ (E₂→ F)→ Prop} (hP: ∀ x,Convex ℝ {f | P x f})
    {n:ℕ∞}
    (hP': ∀ x:E₁,∃ U∈ 𝓝 x,∃ f:E₁→ E₂→ F,
      ContDiffOn ℝ n (uncurry f) (U ×ˢ (univ:Set E₂))∧ ∀ y∈ U,P y (f y)):
    ∃ f:E₁→ E₂→ F,ContDiff ℝ n (uncurry f)∧ ∀ x,P x (f x):=by
  simp_rw [← contMDiffOn_iff_contDiffOn,modelWithCornersSelf_prod] at hP'
  simp_rw [← contMDiff_iff_contDiff,modelWithCornersSelf_prod]
  rw [← chartedSpaceSelf_prod] at hP' ⊢
  exact exists_contMDiff_of_convex₂ 𝓘(ℝ,E₁) 𝓘(ℝ,E₂) hP hP'
end
section
variable {ι:Type*}
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H:Type*}
  [TopologicalSpace H] {I:ModelWithCorners ℝ E H} {M:Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
open TopologicalSpace
example {f:E→ ℝ} (h: ∀ x:E,∃ U∈ 𝓝 x,∃ ε:ℝ,∀ x'∈ U,0 < ε∧ε≤ f x'):
    ∃ f':E→ ℝ,ContDiff ℝ ∞ f'∧ ∀ x,0 < f' x∧f' x≤ f x:=by
  let P:E→ ℝ→ Prop:=fun x t ↦ 0 < t∧t≤ f x
  have hP: ∀ x,Convex ℝ {y | P x y}:=fun x ↦ convex_Ioc _ _
  apply exists_contDiff_of_convex hP
  intro x
  rcases h x with ⟨U,U_in,ε,hU⟩
  exact ⟨U,U_in,fun _ ↦ ε,contDiffOn_const,hU⟩
variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma convex_setOf_imp_eq (P:Prop) (y:F):Convex ℝ {x:F | P→ x=y}:=by
  by_cases hP:P <;> simp [hP,convex_singleton,convex_univ]
lemma exists_smooth_and_eqOn {n:ℕ∞} {f:E→ F} {ε:E→ ℝ} (hf:Continuous f)
    (hε:Continuous ε) (h2ε: ∀ x,0 < ε x) {s:Set E} (hs:IsClosed s)
    (hfs: ∃ U∈ 𝓝ˢ s,ContDiffOn ℝ n f U):
    ∃ f':E→ F,ContDiff ℝ n f'∧(∀ x,dist (f' x) (f x) < ε x)∧EqOn f' f s:=by
  have h0: ∀ x,dist (f x) (f x) < ε x:=fun x ↦ by simp_rw [dist_self,h2ε]
  let P:E→ F→ Prop:=fun x t ↦ dist t (f x) < ε x∧(x∈ s→ t=f x)
  have hP: ∀ x,Convex ℝ {y | P x y}:=fun x ↦
    (convex_ball (f x) (ε x)).inter (convex_setOf_imp_eq _ _)
  obtain ⟨f',hf',hPf'⟩: ∃ f':E→ F,ContDiff ℝ n f'∧  ∀ x,P x (f' x):=by
    apply exists_contDiff_of_convex hP
    intro x
    obtain ⟨U,hU,hfU⟩:=hfs
    by_cases hx:x∈ s
    · refine ⟨U,mem_nhdsSet_iff_forall.mp hU x hx,?_⟩
      exact ⟨f,hfU,fun y _ ↦ ⟨h0 y,fun _ ↦ rfl⟩⟩
    · have:IsOpen {y:E | dist (f x) (f y) < ε y}:=isOpen_lt (continuous_const.dist hf) hε
      exact ⟨_,(this.sdiff hs).mem_nhds ⟨h0 x,hx⟩,fun _ ↦ f x,contDiffOn_const,fun y hy ↦
        ⟨hy.1,fun h2y ↦ (hy.2 h2y).elim⟩⟩
  exact ⟨f',hf',fun x ↦ (hPf' x).1,fun x ↦ (hPf' x).2⟩
end
end
section
open Set Function
open scoped Affine Matrix ContDiff
section BarycentricDet
variable (ι R k P:Type*) {M:Type*} [Ring R] [AddCommGroup M] [Module R M] [AffineSpace M P]
public def affineBases:Set (ι→ P):=
  {v | AffineIndependent R v∧affineSpan R (range v)= ⊤}
lemma affineBases_findim [Fintype ι] [Field k] [Module k M] [FiniteDimensional k M]
    (h:Fintype.card ι=Module.finrank k M + 1):
    affineBases ι k P={v | AffineIndependent k v}:=by
  ext v
  simp only [affineBases,mem_ofPred_eq,and_iff_left_iff_imp]
  exact fun h_ind ↦ h_ind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr h
lemma mem_affineBases_iff [Fintype ι] [DecidableEq ι] [Nontrivial R] (b:AffineBasis ι R P)
    (v:ι→ P):v∈ affineBases ι R P↔IsUnit (b.toMatrix v):=
  (b.isUnit_toMatrix_iff v).symm
public def evalBarycentricCoords [DecidablePred (· ∈ affineBases ι R P)] (p:P) (v:ι→ P):ι→ R:=
  if h:v∈ affineBases ι R P then ((AffineBasis.mk v h.1 h.2).coords p:ι→ R) else 0
@[simp]
lemma evalBarycentricCoords_apply_of_mem_bases [DecidablePred (· ∈ affineBases ι R P)] (p:P)
    {v:ι→ P} (h:v∈ affineBases ι R P):
    evalBarycentricCoords ι R P p v=(AffineBasis.mk v h.1 h.2).coords p:=
  dif_pos h
@[simp]
lemma evalBarycentricCoords_apply_of_not_mem_bases [DecidablePred (· ∈ affineBases ι R P)] (p:P)
    {v:ι→ P} (h:v ∉ affineBases ι R P):evalBarycentricCoords ι R P p v=0:=
  dif_neg h
variable {ι R P}
lemma evalBarycentricCoords_eq_det [Fintype ι] [DecidableEq ι] (S:Type*) [Field S] [Module S M]
    [∀ v,Decidable (v∈ affineBases ι S P)] (b:AffineBasis ι S P) (p:P) (v:ι→ P):
    evalBarycentricCoords ι S P p v=
      (b.toMatrix v).det⁻¹ • (b.toMatrix v)ᵀ.cramer (b.coords p):=by
  ext i
  by_cases h:v∈ affineBases ι S P
  · simp only [evalBarycentricCoords,h,dif_pos,smul_eq_mul,Pi.smul_apply,
      AffineBasis.coords_apply]
    erw [← b.det_smul_coords_eq_cramer_coords ⟨v,h.1,h.2⟩ p]
    simp only [Pi.smul_apply,AffineBasis.coords_apply,smul_eq_mul]
    have hu:=b.isUnit_toMatrix ⟨v,h.1,h.2⟩
    rw [Matrix.isUnit_iff_isUnit_det] at hu
    erw [← mul_assoc,← Ring.inverse_eq_inv,Ring.inverse_mul_cancel _ hu,one_mul]
  · simp only [evalBarycentricCoords,h,smul_eq_mul,Pi.zero_apply,inv_eq_zero,
      dif_neg,not_false_iff,zero_eq_mul,Pi.smul_apply]
    left
    rwa [mem_affineBases_iff ι S P b v,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,
      Classical.not_not] at h
end BarycentricDet
namespace Matrix
variable (ι k:Type*) [Fintype ι] [DecidableEq ι] [NontriviallyNormedField k]
local instance (priority:=1000) matrixNACG:NormedAddCommGroup (Matrix ι ι k):=Matrix.normedAddCommGroup
local instance (priority:=1000) matrixNS:NormedSpace k (Matrix ι ι k):=Matrix.normedSpace
lemma smooth_det (m:WithTop ℕ∞):ContDiff k m (det:Matrix ι ι k→ k):=by
  suffices ∀ n:ℕ,ContDiff k m (det:Matrix (Fin n) (Fin n) k→ k) by
    have h:(det:Matrix ι ι k→ k)=det ∘ reindex (Fintype.equivFin ι) (Fintype.equivFin ι):=
  by ext; simp
    rw [h]
    apply (this (Fintype.card ι)).comp
    exact contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ contDiff_apply_apply _ _ _ _
  intro n
  induction n with
  | zero=>
    rw [coe_det_isEmpty]
    exact contDiff_const
  | succ n ih=>
  change ContDiff k m fun A:Matrix (Fin n.succ) (Fin n.succ) k ↦ A.det
  simp_rw [det_succ_column_zero]
  apply ContDiff.sum fun l _ ↦ ?_
  apply ContDiff.mul
  · refine contDiff_const.mul ?_
    apply contDiff_apply_apply
  · apply ih.comp
    refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ ?_
    simp only [submatrix_apply]
    apply contDiff_apply_apply
end Matrix
section smooth_barycentric
variable (ι 𝕜 F:Type*)
variable [Fintype ι] [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable [NormedAddCommGroup F] [NormedSpace 𝕜 F]
lemma smooth_barycentric [DecidablePred (· ∈ affineBases ι 𝕜 F)] [FiniteDimensional 𝕜 F]
    (h:Fintype.card ι=Module.finrank 𝕜 F + 1) {n:WithTop ℕ∞}:
    ContDiffOn 𝕜 n (uncurry (evalBarycentricCoords ι 𝕜 F)) (@univ F ×ˢ affineBases ι 𝕜 F):=by
  classical
  obtain ⟨b⟩:Nonempty (AffineBasis ι 𝕜 F):=AffineBasis.exists_affineBasis_of_finiteDimensional h
  simp_rw [uncurry_def,contDiffOn_pi,evalBarycentricCoords_eq_det 𝕜 b]
  intro i
  change ContDiffOn 𝕜 n
    (fun x:F × (ι→ F)  ↦
      (Matrix.det (AffineBasis.toMatrix b x.snd))⁻¹ •
        (Matrix.cramer (AffineBasis.toMatrix b x.snd)ᵀ:(ι→ 𝕜)→ ι→ 𝕜)
          ((AffineBasis.coords b:F→ ι→ 𝕜) x.1) i)
    (univ ×ˢ affineBases ι 𝕜 F)
  simp only [Matrix.cramer_transpose_apply]
  letI:NormedAddCommGroup (Matrix ι ι 𝕜):=Matrix.normedAddCommGroup
  letI:NormedSpace 𝕜 (Matrix ι ι 𝕜):=Matrix.normedSpace
  have hcont:ContDiff 𝕜 n fun x:ι→ F ↦ b.toMatrix x:=
    contDiff_pi.mpr fun j ↦ contDiff_pi.mpr fun j' ↦
      ((smooth_barycentric_coord b j').of_le le_top).comp (contDiff_apply 𝕜 F j)
  have h_snd:ContDiff 𝕜 n fun x:F × (ι→ F) ↦ b.toMatrix x.snd:=hcont.comp contDiff_snd
  apply ContDiffOn.mul
  · apply ((Matrix.smooth_det ι 𝕜 n).comp h_snd).contDiffOn.inv
    rintro ⟨p,v⟩ hpv
    have hv:IsUnit (b.toMatrix v):=by simpa [mem_affineBases_iff ι 𝕜 F b v] using hpv
    rw [← isUnit_iff_ne_zero,comp_apply,← Matrix.isUnit_iff_isUnit_det]
    exact hv
  · refine ((Matrix.smooth_det ι 𝕜 n).comp ?_).contDiffOn
    refine contDiff_pi.mpr fun j ↦ contDiff_pi.mpr fun j' ↦ ?_
    simp only [Matrix.updateRow_apply]
    simp only [AffineBasis.toMatrix_apply,AffineBasis.coords_apply]
    by_cases hij:j=i
    · simp only [hij,ite_true]
      exact (smooth_barycentric_coord b j').fst'.of_le le_top
    · simp only [hij,ite_false]
      exact ((smooth_barycentric_coord b j').of_le le_top).comp (contDiff_pi.mp contDiff_snd j)
end smooth_barycentric
end
section
open Set Function
open scoped Topology unitInterval
variable {X X' Y Z:Type*} [TopologicalSpace X]
  [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Z]
namespace Path
variable {x:X} {γ γ':Path x x}
@[simp]
lemma extend_div_self (γ:Path x x) (t:ℝ):γ.extend (t / t)=x:=by
  by_cases h:t=0 <;> simp [h]
public def strans (γ γ':Path x x) (t₀:I):Path x x where
  toFun t:=if t≤ t₀ then γ.extend (t / t₀) else γ'.extend ((t - t₀) / (1 - t₀))
  continuous_toFun:=by
    refine Continuous.if_le ?_ ?_ continuous_id continuous_const ?_
    · continuity
    · continuity
    · simp only [extend_div_self,Icc.mk_zero,zero_le_one,zero_div,forall_eq,
        extend_apply,Path.source,left_mem_Icc,sub_self]
  source':=by simp
  target':=by
    simp +contextual only [unitInterval.le_one'.ge_iff_eq.trans eq_comm,
      extend_div_self,Icc.coe_one,imp_true_iff,ite_eq_right_iff]
lemma strans_def {x:X} {t₀ t:I} (γ γ':Path x x):
    γ.strans γ' t₀ t=
      if h:t≤ t₀ then γ ⟨t / t₀,unitInterval.div_mem t.2.1 t₀.2.1 h⟩
      else γ' ⟨(t - t₀) / (1 - t₀),
        unitInterval.div_mem (sub_nonneg.mpr <| le_of_not_ge h) (sub_nonneg.mpr t₀.2.2)
          (sub_le_sub_right t.2.2 t₀)⟩:=by
  split_ifs with h <;> simp [strans,h,← extend_apply]
@[simp]
lemma strans_of_ge {t t₀:I} (h:t₀≤ t):
    γ.strans γ' t₀ t=γ'.extend ((t - t₀) / (1 - t₀)):=by
  simp only [Path.coe_mk_mk,Path.strans,ite_eq_right_iff]
  intro h2; obtain rfl:=le_antisymm h h2; simp
@[simp]
lemma strans_zero (γ γ':Path x x):γ.strans γ' 0=γ':=by
  ext t
  simp +contextual only [strans_of_ge unitInterval.nonneg',Icc.coe_zero,div_one,
    extend_extends',sub_zero]
@[simp]
lemma strans_one {x:X} (γ γ':Path x x):γ.strans γ' 1=γ:=by
  ext t
  simp only [strans,unitInterval.le_one',Path.coe_mk_mk,if_pos,div_one,extend_extends',
    Icc.coe_one]
lemma strans_self {x:X} (γ γ':Path x x) (t₀:I):γ.strans γ' t₀ t₀=x:=by
  simp only [strans,Path.coe_mk_mk,extend_div_self,if_pos,le_rfl]
@[simp]
lemma refl_strans_refl {x:X} {t₀:I}:(refl x).strans (refl x) t₀=refl x:=by
  ext s
  simp [strans]
lemma subset_range_strans_left {x:X} {γ γ':Path x x} {t₀:I} (h:t₀≠ 0):
    range γ ⊆ range (γ.strans γ' t₀):=by
  rintro _ ⟨t,rfl⟩
  use t * t₀
  simp [strans,unitInterval.mul_le_right,unitInterval.coe_ne_zero.mpr h]
lemma subset_range_strans_right {x:X} {γ γ':Path x x} {t₀:I} (h:t₀≠ 1):
    range γ' ⊆ range (γ.strans γ' t₀):=by
  rintro _ ⟨t,rfl⟩
  have:=mul_nonneg t.2.1 (sub_nonneg.mpr t₀.2.2)
  let t':I:=⟨t₀ + t * (1 - t₀),add_nonneg t₀.2.1 this,by
      rw [add_comm,← le_sub_iff_add_le]
      exact (mul_le_mul_of_nonneg_right t.2.2 <| sub_nonneg.mpr t₀.2.2).trans_eq (one_mul _)⟩
  have h2:t₀≤ t':=le_add_of_nonneg_right this
  have h3:=sub_ne_zero.mpr (unitInterval.coe_ne_one.mpr h).symm
  use t'
  simp [h2,h3,t']
lemma range_strans_subset {x:X} {γ γ':Path x x} {t₀:I}:
    range (γ.strans γ' t₀) ⊆ range γ ∪ range γ':=by
  rintro _ ⟨t,rfl⟩
  by_cases h:t≤ t₀
  · rw [strans_def,dif_pos h]; exact Or.inl (mem_range_self _)
  · rw [strans_def,dif_neg h]; exact Or.inr (mem_range_self _)
lemma Continuous.path_strans {X Y:Type*} [UniformSpace X]
    [LocallyCompactSpace X] [UniformSpace Y] {f:X→ Y} {t:X→ I} {s:X→ I}
    {γ γ': ∀ x,Path (f x) (f x)} (hγ:Continuous ↿γ) (hγ':Continuous ↿γ')
    (hγ0: ∀ ⦃x s⦄,t x=0→ γ x s=f x) (hγ'1: ∀ ⦃x s⦄,t x=1→ γ' x s=f x)
    (ht:Continuous t) (hs:Continuous s):
    Continuous fun x ↦ strans (γ x) (γ' x) (t x) (s x):=by
  have hγ0: ∀ {x₀},t x₀=0→
      TendstoUniformly (fun x ↦ γ x) (fun _ ↦ f x₀) (𝓝 x₀):=fun h₀ ↦ by
    convert Continuous.tendstoUniformly (fun x ↦ γ x) hγ _; rw [hγ0 h₀]
  have hγ'1: ∀ {x₀},t x₀=1→
      TendstoUniformly (fun x ↦ γ' x) (fun _ ↦ f x₀) (𝓝 x₀):=fun h₀ ↦ by
    convert Continuous.tendstoUniformly (fun x ↦ γ' x) hγ' _; rw [hγ'1 h₀]
  refine Continuous.if_le ?_ ?_ hs ht ?_
  · rw [continuous_iff_continuousAt]
    intro x
    refine (continuous_subtype_val.comp hs).continuousAt.comp_div_cases (fun x s ↦ (γ x).extend s)
      (continuous_subtype_val.comp ht).continuousAt ?_ ?_
    · intro _
      refine ContinuousAt.pathExtend _ ?_ continuousAt_snd
      exact hγ.continuousAt.comp (continuousAt_fst.fst.prodMk continuousAt_snd)
    · intro h
      have ht:t x=0:=Subtype.ext h
      apply Filter.Tendsto.pathExtend
      rw [(projIcc_surjective _).filter_map_top,extend_zero]
      exact tendsto_prod_top_iff.mpr (hγ0 ht)
  · rw [continuous_iff_continuousAt]
    intro x
    refine (continuous_subtype_val.comp hs).sub (continuous_subtype_val.comp ht)
      |>.continuousAt.comp_div_cases (fun x s ↦ (γ' x).extend s)
      (continuous_const.sub <| continuous_subtype_val.comp ht).continuousAt ?_ ?_
    · intro _
      refine ContinuousAt.pathExtend _ ?_ continuousAt_snd
      exact hγ'.continuousAt.comp (continuousAt_fst.fst.prodMk continuousAt_snd)
    · intro h
      have ht:t x=1:=Subtype.ext (sub_eq_zero.mp h).symm
      apply Filter.Tendsto.pathExtend
      rw [(projIcc_surjective _).filter_map_top,extend_zero]
      exact tendsto_prod_top_iff.mpr (hγ'1 ht)
  · rintro x h; rw [h,sub_self,zero_div,extend_div_self,extend_zero]
end Path
end
section
open Set Function Module Int Prod Path Filter
open scoped Topology unitInterval ContDiff
namespace IsPathConnected
variable {X:Type*} [TopologicalSpace X] {F:Set X}
public noncomputable def somePath (hF:IsPathConnected F) {x y:X} (hx:x∈ F) (hy:y∈ F):
    Path x y:=
  (hF.joinedIn x hx y hy).somePath
lemma somePath_mem (hF:IsPathConnected F) {x y:X} (hx:x∈ F) (hy:y∈ F) (t:I):
    hF.somePath hx hy t∈ F:=
  JoinedIn.somePath_mem _ t
lemma range_somePath_subset (hF:IsPathConnected F) {x y:X} (hx:x∈ F) (hy:y∈ F):
    range (hF.somePath hx hy) ⊆ F:=by rintro _ ⟨t,rfl⟩; apply somePath_mem
open Fin.NatCast in
public noncomputable def pathThrough (hF:IsPathConnected F) {m:ℕ} {p:Fin (m + 1)→ X}
    (hp: ∀ i,p i∈ F): ∀ n:ℕ,Path (p 0) (p n)
  | 0=>Path.refl (p 0)
  | n + 1=>(pathThrough hF hp n).trans <| hF.somePath (hp _) (hp _)
lemma range_pathThrough_subset (hF:IsPathConnected F) {m:ℕ} {p:Fin (m + 1)→ X}
    (hp: ∀ i,p i∈ F): ∀ {n:ℕ},range (hF.pathThrough hp n) ⊆ F
  | 0=>by simp [pathThrough,hp]
  | n + 1=>by simpa [pathThrough,Path.trans_range,hp,range_somePath_subset]
    using range_pathThrough_subset hF hp (n:=n)
open Fin.NatCast in
lemma mem_range_pathThrough' (hF:IsPathConnected F) {m:ℕ} {p:Fin (m + 1)→ X}
    (hp: ∀ i,p i∈ F) {i n:ℕ} (h:i≤ n):p i∈ range (hF.pathThrough hp n):=by
  induction h with
  | refl=>exact ⟨1,by simp⟩
  | step _ ih=>simp only [pathThrough,Path.trans_range,mem_union,ih,true_or]
lemma mem_range_pathThrough (hF:IsPathConnected F) {m:ℕ} {p:Fin (m + 1)→ X}
    (hp: ∀ i,p i∈ F) {i:Fin (m + 1)}:p i∈ range (hF.pathThrough hp m):=by
  convert hF.mem_range_pathThrough' hp (Nat.le_of_lt_succ i.2); simp [Fin.cast_val_eq_self]
end IsPathConnected
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F:Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F]
public def SmoothAt' (f:E→ F) (x:E):Prop:=
  ∃ s∈ 𝓝 x,ContDiffOn ℝ ∞ f s
section SurroundingPoints
public structure SurroundingPts (f:F) (p:(Fin (finrank ℝ F + 1))→ F) (w:(Fin (finrank ℝ F + 1))→ ℝ):Prop where
  indep:AffineIndependent ℝ p
  w_pos: ∀ i,0 < w i
  w_sum: ∑ i,w i=1
  avg: ∑ i,w i • p i=f
lemma SurroundingPts.tot [FiniteDimensional ℝ F] {f:F} {p:(Fin (finrank ℝ F + 1))→ F} {w:(Fin (finrank ℝ F + 1))→ ℝ}
    (h:SurroundingPts f p w):affineSpan ℝ (range p)= ⊤ :=
  h.indep.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (Fintype.card_fin _)
lemma SurroundingPts.mem_affineBases [FiniteDimensional ℝ F] {f:F} {p:(Fin (finrank ℝ F + 1))→ F} {w:(Fin (finrank ℝ F + 1))→ ℝ}
    (h:SurroundingPts f p w):p∈ affineBases (Fin (finrank ℝ F + 1)) ℝ F:=
  ⟨h.indep,h.tot⟩
lemma SurroundingPts.coord_eq_w [FiniteDimensional ℝ F] {f:F} {p:(Fin (finrank ℝ F + 1))→ F} {w:(Fin (finrank ℝ F + 1))→ ℝ}
    (h:SurroundingPts f p w):(⟨p,h.indep,h.tot⟩:AffineBasis (Fin (finrank ℝ F + 1)) ℝ F).coords f=w:=by
  let b:AffineBasis (Fin (finrank ℝ F + 1)) ℝ F:=⟨p,h.indep,h.tot⟩
  change b.coords f=w
  ext i
  rw [← h.avg,← Finset.univ.affineCombination_eq_linear_combination _ w h.w_sum,
    AffineBasis.coords_apply]
  exact AffineBasis.coord_apply_combination_of_mem _ (Finset.mem_univ i) h.w_sum
public def Surrounded (f:F) (s:Set F):Prop:=
  ∃ p w,SurroundingPts f p w∧ ∀ i,p i∈ s
lemma surrounded_iff_mem_interior_convexHull_aff_basis [FiniteDimensional ℝ F] {f:F}
    {s:Set F}:
    Surrounded f s↔
      ∃ b,b ⊆ s∧AffineIndependent ℝ ((↑):b→ F)∧affineSpan ℝ b= ⊤ ∧
        f∈ interior (convexHull ℝ b):=by
  constructor
  · rintro ⟨p,w,⟨⟨indep,w_pos,w_sum,rfl⟩,h_mem⟩⟩
    have h_tot:affineSpan ℝ (range p)= ⊤ :=
      indep.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (Fintype.card_fin _)
    refine ⟨range p,range_subset_iff.mpr h_mem,indep.range,h_tot,?_⟩
    let basis:AffineBasis (Fin (finrank ℝ F + 1)) ℝ F:=⟨p,indep,h_tot⟩
    erw [basis.interior_convexHull]
    intro i
    erw [← Finset.affineCombination_eq_linear_combination _ _ _ w_sum,
      basis.coord_apply_combination_of_mem (Finset.mem_univ i) w_sum]
    exact w_pos i
  · rintro ⟨b,h₀,h₁,h₂,h₃⟩
    have:Fintype b:=(finite_set_of_fin_dim_affineIndependent ℝ h₁).fintype
    have hb:Fintype.card b=finrank ℝ F + 1:=by
      rw [← h₁.affineSpan_eq_top_iff_card_eq_finrank_add_one,Subtype.range_coe_subtype,
        ofPred_mem_eq,h₂]
    let p:=((↑):_→ F) ∘ (Fintype.equivFinOfCardEq hb).symm
    have hp:b=range p:=by
      ext x
      exact ⟨by intro h; use Fintype.equivFinOfCardEq hb ⟨x,h⟩; simp [p],by
        rintro ⟨y,rfl⟩; apply Subtype.coe_prop⟩
    rw [hp] at h₀ h₂ h₃
    replace h₁:AffineIndependent ℝ p:=
      h₁.comp_embedding (Fintype.equivFinOfCardEq hb).symm.toEmbedding
    let basis:AffineBasis (Fin (finrank ℝ F + 1)) ℝ F:=⟨_,h₁,h₂⟩
    erw [basis.interior_convexHull,mem_ofPred_eq] at h₃
    refine ⟨p,fun i ↦ basis.coord i f,⟨h₁,h₃,?_,?_⟩,fun i ↦ h₀ (mem_range_self i)⟩
    · exact basis.sum_coord_apply_eq_one f
    · erw [← Finset.univ.affineCombination_eq_linear_combination p _
        (basis.sum_coord_apply_eq_one f),basis.affineCombination_coord_eq_self]
lemma surrounded_of_convexHull [FiniteDimensional ℝ F] {f:F} {s:Set F} (hs:IsOpen s)
    (hsf:f∈ convexHull ℝ s):Surrounded f s:=by
  rw [surrounded_iff_mem_interior_convexHull_aff_basis]
  obtain ⟨t,hts,hai,hf⟩:
    ∃ t:Finset F,
      (t:Set F) ⊆ s∧AffineIndependent ℝ ((↑):t→ F)∧f∈ convexHull ℝ (t:Set F):=by
    simp_rw [← exists_prop,← mem_iUnion,← convexHull_eq_union]
    exact hsf
  have htne:(t:Set F).Nonempty:=convexHull_nonempty_iff.mp ⟨f,hf⟩
  obtain ⟨b,hb₁,hb₂,hb₃,hb₄⟩:=hs.exists_between_affineIndependent_span_eq_top hts htne hai
  have hb₀:b.Finite:=finite_set_of_fin_dim_affineIndependent ℝ hb₃
  obtain ⟨c,hc⟩:=interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr hb₄
  rw [← hs.interior_eq] at hb₂
  obtain ⟨ε,hε,hcs⟩:=
    (eventually_homothety_image_subset_of_finite_subset_interior ℝ c hb₀ hb₂).exists_gt
  have hbε:=Convex.subset_interior_image_homothety_of_one_lt (convex_convexHull ℝ _) hc ε hε
  rw [AffineMap.image_convexHull] at hbε
  let t:Units ℝ:=Units.mk0 ε (by linarith)
  refine ⟨AffineMap.homothety c (t:ℝ) '' b,hcs,?_,?_,hbε (convexHull_mono hb₁ hf)⟩
  · have he:=(AffineEquiv.homothetyUnitsMulHom c t).affineIndependent_iff.mpr hb₃
    let eqv:=(Equiv.Set.image (AffineEquiv.homothetyUnitsMulHom c t) b (AffineEquiv.homothetyUnitsMulHom c t).injective).symm
    have hcomp:(Subtype.val:(AffineMap.homothety c (t:ℝ) '' b)→ F)=
        ((AffineEquiv.homothetyUnitsMulHom c t) ∘ (Subtype.val:b→ F)) ∘ eqv:=by
      funext ⟨y,hy⟩; exact ((Equiv.Set.image (AffineEquiv.homothetyUnitsMulHom c t) b (AffineEquiv.homothetyUnitsMulHom c t).injective).apply_symm_apply ⟨y,hy⟩ |> congrArg Subtype.val).symm
    rw [hcomp]
    exact he.comp_embedding eqv.toEmbedding
  · exact (AffineEquiv.homothetyUnitsMulHom c t).span_eq_top_iff.mp hb₄
lemma smooth_surrounding [FiniteDimensional ℝ F] {x:F} {p:(Fin (finrank ℝ F + 1))→ F} {w:(Fin (finrank ℝ F + 1))→ ℝ}
    (h:SurroundingPts x p w):
    ∃ W:F→ ((Fin (finrank ℝ F + 1))→ F)→ (Fin (finrank ℝ F + 1))→ ℝ,∀ᶠ yq:F × ((Fin (finrank ℝ F + 1))→ F) in 𝓝 (x,p),
      SmoothAt' (uncurry W) yq∧(∀ i,0 < W yq.1 yq.2 i)∧ ∑ i,W yq.1 yq.2 i=1∧
        ∑ i,W yq.1 yq.2 i • yq.2 i=yq.1:=by
  classical
  use evalBarycentricCoords (Fin (finrank ℝ F + 1)) ℝ F
  let V:Set ((Fin (finrank ℝ F + 1))→ ℝ):=Set.pi Set.univ fun _ ↦ Ioi (0:ℝ)
  let W':F × ((Fin (finrank ℝ F + 1))→ F)→ (Fin (finrank ℝ F + 1))→ ℝ:=uncurry (evalBarycentricCoords (Fin (finrank ℝ F + 1)) ℝ F)
  let A:Set (F × ((Fin (finrank ℝ F + 1))→ F)):=univ ×ˢ affineBases (Fin (finrank ℝ F + 1)) ℝ F
  let U:Set (F × ((Fin (finrank ℝ F + 1))→ F)):=A ∩ W' ⁻¹' V
  have hι:Fintype.card (Fin (finrank ℝ F + 1))=finrank ℝ F + 1:=Fintype.card_fin _
  have hp:p∈ affineBases (Fin (finrank ℝ F + 1)) ℝ F:=h.mem_affineBases
  have hV:IsOpen V:=isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioi
  have hW':ContinuousOn W' A:=(smooth_barycentric (Fin (finrank ℝ F + 1)) ℝ F hι (n:=0)).continuousOn
  have hxp:W' (x,p)∈ V:=by simp [W',V,hp,h.coord_eq_w,h.w_pos]
  have hA:IsOpen A:=by
    simp only [A,affineBases_findim (Fin (finrank ℝ F + 1)) ℝ F hι]
    exact isOpen_univ.prod isOpen_setOfPred_affineIndependent
  have hU₂:IsOpen U:=hW'.isOpen_inter_preimage hA hV
  have hU₃:U∈ 𝓝 (x,p):=
    mem_nhds_iff.mpr ⟨U,le_refl U,hU₂,Set.mem_inter (by simp [hp,A]) (mem_preimage.mpr hxp)⟩
  apply eventually_of_mem hU₃
  rintro ⟨y,q⟩ hyq
  have hq:q∈ affineBases (Fin (finrank ℝ F + 1)) ℝ F:=by simpa [A] using inter_subset_left hyq
  have hyq':(y,q)∈ W' ⁻¹' V:=inter_subset_right hyq
  refine ⟨⟨U,mem_nhds_iff.mpr ⟨U,le_refl U,hU₂,hyq⟩,
    ((smooth_barycentric (Fin (finrank ℝ F + 1)) ℝ F hι).mono inter_subset_left).of_le le_top⟩,?_,?_,?_⟩
  · simpa [V] using! hyq'
  · simp [hq]
  · simp only [hq,evalBarycentricCoords_apply_of_mem_bases,AffineBasis.coords_apply]
    exact AffineBasis.linear_combination_coord_eq_self _ y
lemma smooth_surroundingPts [FiniteDimensional ℝ F] {x:F} {p:(Fin (finrank ℝ F + 1))→ F} {w:(Fin (finrank ℝ F + 1))→ ℝ}
    (h:SurroundingPts x p w):
    ∃ W:F→ ((Fin (finrank ℝ F + 1))→ F)→ (Fin (finrank ℝ F + 1))→ ℝ,
      ∀ᶠ yq:F × ((Fin (finrank ℝ F + 1))→ F) in 𝓝 (x,p),
        SmoothAt' (uncurry W) yq∧SurroundingPts yq.1 yq.2 (W yq.1 yq.2):=by
  refine Exists.imp (fun W hW ↦ ?_) (smooth_surrounding h)
  rw [nhds_prod_eq] at hW ⊢
  have:=(IsOpen.eventually_mem isOpen_setOfPred_affineIndependent h.indep).prod_inr (𝓝 x)
  filter_upwards [hW,this]; rintro ⟨y,q⟩ ⟨hW,h2W,h3W,hq⟩ h2q
  exact ⟨hW,h2q,h2W,h3W,hq⟩
lemma surroundingPts_evalBarycentricCoords_iff (q:F) (v:(Fin (finrank ℝ F + 1))→ F)
    [DecidablePred (· ∈ affineBases (Fin (finrank ℝ F + 1)) ℝ F)]:
    SurroundingPts q v (evalBarycentricCoords (Fin (finrank ℝ F + 1)) ℝ F q v)↔
      ∀ i,0 < evalBarycentricCoords (Fin (finrank ℝ F + 1)) ℝ F q v i:=by
  refine ⟨fun h ↦ h.w_pos,fun h ↦ ?_⟩
  have hv:v∈ affineBases (Fin (finrank ℝ F + 1)) ℝ F:=by
    by_contra contra
    simpa [evalBarycentricCoords_apply_of_not_mem_bases (Fin (finrank ℝ F + 1)) ℝ F q contra] using h 0
  have hv': ∑ i,evalBarycentricCoords (Fin (finrank ℝ F + 1)) ℝ F q v i=1:=by
    simp [evalBarycentricCoords_apply_of_mem_bases (Fin (finrank ℝ F + 1)) ℝ F q hv]
  refine ⟨hv.1,h,hv',?_⟩
  simp_rw [← Finset.univ.affineCombination_eq_linear_combination v _ hv',
    evalBarycentricCoords_apply_of_mem_bases (Fin (finrank ℝ F + 1)) ℝ F q hv]
  convert! AffineBasis.affineCombination_coord_eq_self _ q
  rfl
end SurroundingPoints
section SurroundingPointsLimits
variable {X Y:Type*} [FiniteDimensional ℝ F]
lemma eventually_surroundingPts_of_tendsto_of_tendsto {l:Filter X} {m:Filter Y} {v:(Fin (finrank ℝ F + 1))→ F}
    {q:F} {p:(Fin (finrank ℝ F + 1))→ X→ F} {f:Y→ F} (hq: ∃ w,SurroundingPts q v w)
    (hp: ∀ i,Tendsto (p i) l (𝓝 (v i))) (hf:Tendsto f m (𝓝 q)):
    ∀ᶠ z:X × Y in l ×ˢ m,∃ w,SurroundingPts (f z.2) (fun i ↦ p i z.1) w:=by
  classical
  obtain ⟨w,hw⟩:=hq
  let V:Set ((Fin (finrank ℝ F + 1))→ ℝ):=Set.pi Set.univ fun _ ↦ Ioi (0:ℝ)
  let W':F × ((Fin (finrank ℝ F + 1))→ F)→ (Fin (finrank ℝ F + 1))→ ℝ:=uncurry (evalBarycentricCoords (Fin (finrank ℝ F + 1)) ℝ F)
  let A:Set (F × ((Fin (finrank ℝ F + 1))→ F)):=(univ:Set F) ×ˢ affineBases (Fin (finrank ℝ F + 1)) ℝ F
  let S:Set (F × ((Fin (finrank ℝ F + 1))→ F)):=W' ⁻¹' V
  have hι:Fintype.card (Fin (finrank ℝ F + 1))=finrank ℝ F + 1:=Fintype.card_fin _
  have hq':v∈ affineBases (Fin (finrank ℝ F + 1)) ℝ F:=hw.mem_affineBases
  have hqv:(q,v)∈ A:=by simp [A,hq']
  have hxp:W' (q,v)∈ V:=by simp [W',V,hq',hw.coord_eq_w,hw.w_pos]
  have hV':V∈ 𝓝 (W' (q,v)):=(isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioi).mem_nhds hxp
  have hA:IsOpen A:=by
    simp only [A,affineBases_findim (Fin (finrank ℝ F + 1)) ℝ F hι]
    exact isOpen_univ.prod isOpen_setOfPred_affineIndependent
  have hW':ContinuousAt W' (q,v):=
    (smooth_barycentric (Fin (finrank ℝ F + 1)) ℝ F hι (n:=0)).continuousOn.continuousAt
      (mem_nhds_iff.mpr ⟨A,Subset.rfl,hA,hqv⟩)
  have hS:S∈ 𝓝 (q,v):=hW'.preimage_mem_nhds hV'
  obtain ⟨n₁,hn₁,n₂,hn₂,hS'⟩:=mem_nhds_prod_iff.mp hS
  have hn₁':=tendsto_def.mp hf _ hn₁
  have hn₂':=tendsto_def.mp (tendsto_pi_nhds.mpr hp) _ hn₂
  have come_on:(swap p ⁻¹' n₂) ×ˢ (f ⁻¹' n₁)∈ l  ×ˢ m:=
    mem_prod_iff.mpr ⟨_,hn₂',_,hn₁',Subset.rfl⟩
  filter_upwards [come_on]
  rintro ⟨y₂,y₁⟩ ⟨hy₂:swap p y₂∈ n₂,hy₁:f y₁∈ n₁⟩
  refine ⟨W' (f y₁,swap p y₂),
    (surroundingPts_evalBarycentricCoords_iff (f y₁) (swap p y₂)).mpr fun i ↦ ?_⟩
  change W' (f y₁,swap p y₂) i∈ Ioi (0:ℝ)
  suffices (f y₁,swap p y₂)∈ S from this i (mem_univ _)
  apply hS'
  simp [hy₁,hy₂]
lemma eventually_surroundingPts_of_tendsto_of_tendsto' {v:(Fin (finrank ℝ F + 1))→ F} {q:F} {p:(Fin (finrank ℝ F + 1))→ X→ F}
    {l:Filter X} {f:X→ F} (hq: ∃ w,SurroundingPts q v w)
    (hp: ∀ i,Tendsto (p i) l (𝓝 (v i))) (hf:Tendsto f l (𝓝 q)):
    ∀ᶠ y in l,∃ w,SurroundingPts (f y) (fun i ↦ p i y) w:=by
  have:=eventually_surroundingPts_of_tendsto_of_tendsto hq hp hf
  simp_rw [eventually_iff_exists_mem,mem_prod_iff] at this
  obtain ⟨nnn,⟨n₁,hn₁,n₂,hn₂,hh⟩,h⟩:=this
  rw [eventually_iff_exists_mem]
  exact ⟨n₁ ∩ n₂,inter_mem hn₁ hn₂,fun y hy ↦ h (y,y) (by apply hh; simpa using hy)⟩
end SurroundingPointsLimits
namespace Loop
variable {γ γ':Loop F} {x y:F} {t:ℝ}
public def Surrounds (γ:Loop F) (x:F):Prop:=
  ∃ t w:Fin (finrank ℝ F + 1)→ ℝ,SurroundingPts x (γ ∘ t) w
lemma surrounds_iff_range_subset_range:
    γ.Surrounds x↔
      ∃ (p:Fin (finrank ℝ F + 1)→ F) (w:Fin (finrank ℝ F + 1)→ ℝ),SurroundingPts x p w∧range p ⊆ range γ:=by
  constructor
  · exact fun ⟨t,w,h⟩ ↦ ⟨γ ∘ t,w,h,range_comp_subset_range _ _⟩
  · rintro ⟨p,w,h₀,h₁⟩
    rw [range_subset_iff] at h₁
    choose t ht using h₁
    have hpt:γ ∘ t=p:=funext ht
    exact ⟨t,w,hpt.symm ▸ h₀⟩
lemma affineEquiv_surrounds_iff (e:F ≃ᵃ[ℝ] F):
    γ.Surrounds x↔(γ.transform e).Surrounds (e x):=by
  suffices ∀ (γ:Loop F) (x) (e:F ≃ᵃ[ℝ] F),γ.Surrounds x→ (γ.transform e).Surrounds (e x) by
    refine ⟨this γ x e,fun h ↦ ?_⟩
    specialize this (γ.transform e) (e x) e.symm h
    rw [AffineEquiv.symm_apply_apply] at this
    convert this
    apply Loop.ext; funext u
    simp [Loop.transform]
  rintro γ x e ⟨t,w,indep,w_pos,w_sum,rfl⟩
  refine ⟨t,w,⟨e.affineIndependent_iff.mpr indep,w_pos,w_sum,?_⟩⟩
  simp only [← Finset.affineCombination_eq_linear_combination _ _ _ w_sum]
  erw [Finset.map_affineCombination _ (γ ∘ t) _ w_sum (e:F→ᵃ[ℝ] F)]
  congr
omit [NormedSpace ℝ F] in
@[simp]
lemma zero_vadd:(0:F) +ᵥ γ=γ:=by
  apply Loop.ext; funext t
  simp [Loop.vadd_apply]
lemma vadd_surrounds:γ.Surrounds x↔(y +ᵥ γ).Surrounds (y + x):=by
  rw [add_comm]
  convert! affineEquiv_surrounds_iff (AffineEquiv.vaddConst ℝ y) using 2
  apply Loop.ext; funext u
  simp [Loop.vadd_apply,Loop.transform,add_comm y]
lemma Surrounds.vadd (h:γ.Surrounds x):(y +ᵥ γ).Surrounds (y + x):=
  vadd_surrounds.mp h
lemma Surrounds.vadd0 (h:γ.Surrounds 0):(y +ᵥ γ).Surrounds y:=by
  convert h.vadd
  rw [add_zero]
lemma Surrounds.smul0 (h:γ.Surrounds 0) (ht:t≠ 0):(t • γ).Surrounds 0:=by
  rw [affineEquiv_surrounds_iff (AffineEquiv.homothetyUnitsMulHom (0:F) (Units.mk0 t ht)⁻¹),
    AffineEquiv.coe_homothetyUnitsMulHom_apply,AffineMap.homothety_apply_same]
  convert h
  apply Loop.ext; funext u
  simp [Loop.smul_apply,Loop.transform,AffineMap.homothety_apply,smul_smul,inv_mul_cancel₀ ht]
lemma Surrounds.mono (h:γ.Surrounds x) (h2:range γ ⊆ range γ'):γ'.Surrounds x:=by
  revert h; simp_rw [Loop.surrounds_iff_range_subset_range]
  refine Exists.imp fun t ↦ ?_
  refine Exists.imp fun w ↦ ?_
  exact And.imp_right fun h3 ↦ Subset.trans h3 h2
protected theorem Surrounds.reparam (h:γ.Surrounds x) {φ:EquivariantMap} (hφ:Continuous φ):
    (γ.reparam φ).Surrounds x:=by
  refine h.mono ?_
  convert! subset_of_eq (range_comp γ φ).symm
  rw [(φ.surjective hφ).range_eq,image_univ]
lemma Surrounds.eventually_surrounds [FiniteDimensional ℝ F] (h:γ.Surrounds x):
    ∃ ε > 0,
      ∀ (γ':Loop F) (y:F),(∀ z,dist (γ' z) (γ z) < ε)→ dist y x < ε→ γ'.Surrounds y:=by
  obtain ⟨t,w,h⟩:=h
  obtain ⟨W,hW⟩:=smooth_surroundingPts h
  obtain ⟨ε,hε,h⟩:=Metric.eventually_nhds_iff.mp hW
  refine ⟨ε,hε,fun γ' y hγ' hy ↦ ⟨t,W y (γ' ∘ t),?_⟩⟩
  refine (@h ⟨y,γ' ∘ t⟩ ?_).2
  simp_rw [Prod.dist_eq,max_lt_iff,dist_pi_lt_iff hε]
  exact ⟨hy,fun b ↦ hγ' (t b)⟩
end Loop
section surroundingLoop
variable {O:Set F} {b:F} {p:Fin (finrank ℝ F + 1)→ F} (O_conn:IsPathConnected O)
  (hp: ∀ i,p i∈ O) (hb:b∈ O)
public def surroundingLoop:ℝ→ Loop F:=
  Loop.roundTripFamily <| (O_conn.somePath hb (hp 0)).trans <| O_conn.pathThrough hp (finrank ℝ F)
variable {O_conn hp hb}
lemma continuous_surroundingLoop:Continuous ↿(surroundingLoop O_conn hp hb):=Loop.roundTripFamily_continuous
@[simp]
lemma surroundingLoop_zero_right (t:ℝ):surroundingLoop O_conn hp hb t 0=b:=
  Loop.roundTripFamily_based_at t
@[simp]
lemma surroundingLoop_zero_left (s:ℝ):surroundingLoop O_conn hp hb 0 s=b:=by
  simp only [surroundingLoop,Loop.roundTripFamily_zero]; rfl
lemma surroundingLoop_mem (t s:ℝ):surroundingLoop O_conn hp hb t s∈ O:=by
  revert s
  rw [← range_subset_iff]
  simp only [surroundingLoop,Loop.roundTripFamily,Loop.roundTrip_range,
    cast_coe]
  refine Subset.trans (truncate_range _) ?_
  simp only [trans_range,union_subset_iff,O_conn.range_somePath_subset,
    O_conn.range_pathThrough_subset,true_and]
lemma surroundingLoop_surrounds {f:F} {w:Fin (finrank ℝ F + 1)→ ℝ} (h:SurroundingPts f p w):
    (surroundingLoop O_conn hp hb 1).Surrounds f:=by
  rw [Loop.surrounds_iff_range_subset_range]
  refine ⟨p,w,h,?_⟩
  simp only [surroundingLoop,Loop.roundTripFamily_one,Loop.roundTrip_range,trans_range,
    range_subset_iff,mem_union,O_conn.mem_range_pathThrough,or_true,forall_true_iff]
lemma surroundingLoop_projI (t:ℝ):
    surroundingLoop O_conn hp hb (projI t)=surroundingLoop O_conn hp hb t:=
  Loop.roundTrip_eq fun s ↦ by simp_rw [Path.cast_coe,truncate_projI_right]
lemma surroundingLoop_of_le_zero (s:ℝ) {t:ℝ} (ht:t≤ 0):
    surroundingLoop O_conn hp hb t s=b:=by
  rw [← surroundingLoop_projI,projI_eq_zero.mpr ht,surroundingLoop_zero_left]
lemma surroundingLoop_of_ge_one (s:ℝ) {t:ℝ} (ht:1≤ t):
    surroundingLoop O_conn hp hb t s=surroundingLoop O_conn hp hb 1 s:=by
  rw [← surroundingLoop_projI t,projI_eq_one.mpr ht]
lemma surrounding_loop_of_convexHull [FiniteDimensional ℝ F] {f b:F} {O:Set F}
    (O_op:IsOpen O) (O_conn:IsConnected O) (hsf:f∈ convexHull ℝ O) (hb:b∈ O):
    ∃ γ:ℝ→ Loop F,
      Continuous ↿γ∧
        (∀ t,γ t 0=b)∧
          (∀ s,γ 0 s=b)∧
            (∀ s t,γ (projI t) s=γ t s)∧(∀ t s,γ t s∈ O)∧(γ 1).Surrounds f:=by
  rcases surrounded_of_convexHull O_op hsf with ⟨p,w,h,hp⟩
  rw [O_op.isConnected_iff_isPathConnected] at O_conn
  exact ⟨surroundingLoop O_conn hp hb,continuous_surroundingLoop,surroundingLoop_zero_right,
    surroundingLoop_zero_left,fun s t ↦ by rw [surroundingLoop_projI],surroundingLoop_mem,
    surroundingLoop_surrounds h⟩
end surroundingLoop
public structure SurroundingFamily (g b:E→ F) (γ:E→ ℝ→ Loop F) (U:Set E):Prop where
  protected base: ∀ (x:E) (t:ℝ),γ x t 0=b x
  protected t₀: ∀ (x:E) (s:ℝ),γ x 0 s=b x
  protected projI: ∀ (x:E) (t:ℝ) (s:ℝ),γ x (projI t) s=γ x t s
  protected surrounds: ∀ x∈ U,(γ x 1).Surrounds <| g x
  protected cont:Continuous ↿γ
public structure SurroundingFamilyIn (g b:E→ F) (γ:E→ ℝ→ Loop F) (U:Set E)
    (Ω:Set <| E × F):Prop extends SurroundingFamily g b γ U where
  val_in': ∀ x∈ U,∀ t∈ I,∀ s∈ I,(x,γ x t s)∈ Ω
namespace SurroundingFamily
variable {g b:E→ F} {γ:E→ ℝ→ Loop F} {U:Set E}
omit [NormedSpace ℝ E]
protected theorem one (h:SurroundingFamily g b γ U) (x:E) (t:ℝ):γ x t 1=b x:=by
  rw [Loop.one,h.base]
protected theorem t_le_zero (h:SurroundingFamily g b γ U) (x:E) (s:ℝ) {t:ℝ} (ht:t≤ 0):
    γ x t s=γ x 0 s:=by rw [← h.projI,projI_eq_zero.mpr ht]
protected theorem t_le_zero_eq_b (h:SurroundingFamily g b γ U) (x:E) (s:ℝ) {t:ℝ}
    (ht:t≤ 0):γ x t s=b x:=by rw [h.t_le_zero x s ht,h.t₀]
protected theorem t_ge_one (h:SurroundingFamily g b γ U) (x:E) (s:ℝ) {t:ℝ} (ht:1≤ t):
    γ x t s=γ x 1 s:=by rw [← h.projI,projI_eq_one.mpr ht]
protected theorem mono (h:SurroundingFamily g b γ U) {V:Set E} (hVU:V ⊆ U):
    SurroundingFamily g b γ V:=
  ⟨h.base,h.t₀,h.projI,fun x hx ↦ h.surrounds x (hVU hx),h.cont⟩
variable [NormedSpace ℝ E] in
protected theorem surrounds_of_close_univ [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hg:Continuous g) (h:SurroundingFamily g b γ univ):
    ∃ ε:E→ ℝ,
      (∀ x,0 < ε x)∧
        Continuous ε∧
          ∀ (x) (γ':Loop F),(∀ z,dist (γ' z) (γ x 1 z) < ε x)→ γ'.Surrounds (g x):=by
  let P:E→ ℝ→ Prop:=fun x t ↦
    0 < t∧ ∀ γ':Loop F,(∀ z,dist (γ' z) (γ x 1 z) < t)→ γ'.Surrounds (g x)
  have hP: ∀ x,Convex ℝ {t | P x t}:=by
    intro x
    rw [convex_iff_ordConnected]
    constructor
    rintro ε₁ hε₁ ε₂ hε₂ ε₃ ⟨hε₁₃,hε₃₂⟩
    exact ⟨hε₁.1.trans_le hε₁₃,fun γ hγ ↦ hε₂.2 γ fun z ↦ (hγ z).trans_le hε₃₂⟩
  rsuffices ⟨ε,hε,hPε⟩: ∃ ε:E→ ℝ,ContDiff ℝ 0 ε∧ ∀ x,P x (ε x)
  · exact ⟨ε,fun x ↦ (hPε x).1,contDiff_zero.mp hε,fun x ↦ (hPε x).2⟩
  refine exists_contDiff_of_convex hP fun x ↦ ?_
  obtain ⟨ε,hε,h2⟩:=(h.surrounds x (mem_univ _)).eventually_surrounds
  have h3:{y:E | dist (g y) (g x) < ε}∈ 𝓝 x:=
    (Metric.isOpen_ball.preimage hg).mem_nhds
      (by simp_rw [mem_preimage,Metric.mem_ball,dist_self,hε.lt])
  have h4:{y:E | ∀ z,dist (γ y 1 z) (γ x 1 z) < ε / 2}∈ 𝓝 x:=by
    refine IsOpen.mem_nhds ?_ fun z ↦ by simp_rw [dist_self,half_pos hε]
    have hc:Continuous ↿fun y s ↦ dist (γ y 1 s) (γ x 1 s):=
      (h.cont.comp₃ continuous_fst continuous_const continuous_snd).dist
        (h.cont.comp₃ continuous_const continuous_const continuous_snd)
    have:IsOpen {y:E | sSup ((fun z ↦ dist (γ y 1 z) (γ x 1 z)) '' I) < ε / 2}:=
      isOpen_lt (isCompact_Icc.continuous_sSup hc) continuous_const
    have hc: ∀ y,Continuous fun s ↦ dist (γ y 1 s) (γ x 1 s):=fun y ↦
      hc.comp₂ continuous_const continuous_id
    simp_rw [isCompact_Icc.sSup_lt_iff_of_continuous (nonempty_Icc.mpr zero_le_one)
        (hc _).continuousOn] at this
    convert this using 1
    ext y
    refine ⟨fun h z _ ↦ h z,fun h z ↦ ?_⟩
    rw [← (γ y 1).fract_eq,← (γ x 1).fract_eq]
    exact h _ (unitInterval.fract_mem _)
  refine ⟨_,inter_mem h4 h3,fun _ ↦ ε / 2,contDiffOn_const,fun y hy ↦
      ⟨half_pos hε,fun γ' hγ' ↦ h2 _ _ (fun z ↦ ?_) hy.2⟩⟩
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add (hγ' z) (hy.1 z)).trans_le (add_halves ε).le)
protected def path (h:SurroundingFamily g b γ U) (x:E) (t:ℝ):Path (b x) (b x) where
  toFun s:=γ x t s
  continuous_toFun:=
    (h.cont.comp₃ continuous_const continuous_const continuous_id).comp continuous_subtype_val
  source':=h.base x t
  target':=h.one x t
@[simp] theorem path_apply (h:SurroundingFamily g b γ U) (x:E) (t:ℝ) (s:unitInterval):h.path x t s=γ x t s:=rfl
lemma continuous_path {X:Type*} [TopologicalSpace X] (h:SurroundingFamily g b γ U)
    {t:X→ ℝ} {f:X→ E} {s:X→ I} (hf:Continuous f) (ht:Continuous t)
    (hs:Continuous s):Continuous fun x ↦ h.path (f x) (t x) (s x):=
  h.cont.comp₃ hf ht hs.subtype_val
@[simp]
lemma path_extend_fract (h:SurroundingFamily g b γ U) (t s:ℝ) (x:E):
    (h.path x t).extend (fract s)=γ x t s:=by
  rw [extend_apply _ (unitInterval.fract_mem s),← Loop.fract_eq]; rfl
@[simp]
lemma range_path (h:SurroundingFamily g b γ U) (x:E) (t:ℝ):
    range (h.path x t)=range (γ x t):=by
  simp only [Loop.range_eq_image,SurroundingFamily.path,Path.coe_mk_mk]
  erw [range_comp]
  simp only [Subtype.range_coe]
@[simp]
lemma path_t₀ (h:SurroundingFamily g b γ U) (x:E):h.path x 0= .refl (b x):=by
  ext t
  exact h.t₀ x t
end SurroundingFamily
variable {g b:E→ F} {U K C:Set E} {Ω:Set (E × F)}
namespace SurroundingFamilyIn
variable {γ:E→ ℝ→ Loop F}
omit [NormedSpace ℝ E]
lemma to_sf (h:SurroundingFamilyIn g b γ U Ω):SurroundingFamily g b γ U:=
  h.toSurroundingFamily
lemma val_in (h:SurroundingFamilyIn g b γ U Ω) {x:E} (hx:x∈ U) {t:ℝ} {s:ℝ}:
    (x,γ x t s)∈ Ω:=by
  rw [← Loop.fract_eq,← h.projI]
  exact h.val_in' x hx (projI t) projI_mem_Icc (fract s) (unitInterval.fract_mem s)
protected theorem mono (h:SurroundingFamilyIn g b γ U Ω) {V:Set E} (hVU:V ⊆ U):
    SurroundingFamilyIn g b γ V Ω:=
  ⟨h.to_sf.mono hVU,fun x hx ↦ h.val_in' x (hVU hx)⟩
protected theorem reparam (h:SurroundingFamilyIn g b γ U Ω):
    SurroundingFamilyIn g b (fun x t ↦ (γ x (linearReparam t)).reparam linearReparam) U Ω:=by
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro x t; rw [Loop.reparam_apply,linearReparam_zero,h.base]
  · intro x s; rw [Loop.reparam_apply,linearReparam_zero,h.t₀]
  · intro x t s; simp_rw [Loop.reparam_apply,linearReparam_projI,h.projI]
  · intro x hx; rw [linearReparam_one]
    exact (h.surrounds x hx).reparam continuous_linearReparam
  · exact h.cont.comp₃ continuous_fst continuous_linearReparam.fst'.snd'
      continuous_linearReparam.snd'.snd'
  · exact fun x hx t _ s _ ↦ h.val_in hx
end SurroundingFamilyIn
section local_loops
variable {x₀:E} (hΩ_conn:IsPathConnected (Prod.mk x₀ ⁻¹' Ω)) (hb_in:(x₀,b x₀)∈ Ω)
  {p:Fin (finrank ℝ F + 1)→ F} (hp: ∀ i,p i∈ Prod.mk x₀ ⁻¹' Ω)
omit [NormedSpace ℝ E]
lemma local_loops [FiniteDimensional ℝ F] {x₀:E} (hΩ_op: ∃ U∈ 𝓝 x₀,IsOpen (Ω ∩ fst ⁻¹' U))
    (hg:ContinuousAt g x₀) (hb:Continuous b)
    (hconv:g x₀∈ convexHull ℝ (connectedComponentIn (Prod.mk x₀ ⁻¹' Ω) <| b x₀)):
    ∃ γ:E→ ℝ→ Loop F,∃ U∈ 𝓝 x₀,SurroundingFamilyIn g b γ U Ω:=by
  have hΩ_op_x₀:IsOpen (connectedComponentIn (Prod.mk x₀ ⁻¹' Ω) <| b x₀):=
    (isOpen_slice_of_isOpen_over hΩ_op).connectedComponentIn
  have b_in:b x₀∈ Prod.mk x₀ ⁻¹' Ω:=
    connectedComponentIn_nonempty_iff.mp (convexHull_nonempty_iff.mp ⟨g x₀,hconv⟩)
  have hΩ_conn:IsConnected (connectedComponentIn (Prod.mk x₀ ⁻¹' Ω) <| b x₀):=
    isConnected_connectedComponentIn_iff.mpr b_in
  have hb_in:b x₀∈ (connectedComponentIn (Prod.mk x₀ ⁻¹' Ω) <| b x₀):=
    mem_connectedComponentIn b_in
  rcases surrounding_loop_of_convexHull hΩ_op_x₀ hΩ_conn hconv hb_in with
    ⟨γ,h1γ,h2γ,h3γ,h4γ,h5γ,h6γ⟩
  have h5γ: ∀ t s:ℝ,γ t s∈ mk x₀ ⁻¹' Ω:=fun t s ↦ connectedComponentIn_subset _ _ (h5γ t s)
  let δ:E→ ℝ→ Loop F:=fun x t ↦ (b x - b x₀) +ᵥ γ t
  have hδ:Continuous ↿δ:=by
    dsimp only [δ,HasUncurry.uncurry,Loop.vadd_apply]
    exact ((hb.comp continuous_fst).sub continuous_const).add (h1γ.comp continuous_snd)
  have hδx₀: ∀ t s,δ x₀ t s=γ t s:=by
    intro t s
    simp only [δ,zero_add,Loop.vadd_apply,sub_self]
  have hδs0: ∀ x t,δ x t 0=b x:=by intro x t; simp [δ,h2γ]
  have hδt0: ∀ x s,δ x 0 s=b x:=by intro x s; simp [δ,h3γ]
  have hδt1: ∀ x t s,δ x (projI t) s=δ x t s:=by intro x t s; simp [δ,h4γ]
  have hδΩ: ∀ᶠ x in 𝓝 x₀,∀ t∈ I,∀ s∈ I,(x,δ x t s)∈ Ω:=by
    rcases hΩ_op with ⟨U,hUx₀,hU⟩
    have: ∀ᶠ x:E in 𝓝 x₀,∀ ts:ℝ × ℝ,ts∈ I ×ˢ I→ (x,δ x ts.1 ts.2)∈ Ω:=by
      apply (isCompact_Icc.prod isCompact_Icc).eventually_forall_mem
      · fun_prop
      · rintro ⟨t,s⟩ _
        rw [hδx₀]
        change Ω∈ 𝓝 (x₀,γ t s)
        exact mem_nhds_iff.mpr
          ⟨_,inter_subset_left,hU,⟨h5γ t s,show x₀∈ U from mem_of_mem_nhds hUx₀⟩⟩
    refine this.mono ?_; intro x h t ht s hs; exact h (t,s) ⟨ht,hs⟩
  have hδsurr: ∀ᶠ x in 𝓝 x₀,(δ x 1).Surrounds (g x):=by
    rcases h6γ with ⟨p,w,h⟩
    obtain ⟨W,hW⟩:=smooth_surroundingPts h
    let c:E→ F × (Fin (finrank ℝ F + 1)→ F):=fun x ↦ (g x,δ x 1 ∘ p)
    have hc:ContinuousAt c x₀:=hg.prodMk (continuousAt_pi.mpr fun i=>(hδ.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).continuousAt)
    have hcx₀:c x₀=(g x₀,γ 1 ∘ p):=by
      simp [c,δ]
    rw [← hcx₀] at hW
    filter_upwards [hc.tendsto.eventually hW]
    rintro x ⟨_,hx⟩
    exact ⟨_,_,hx⟩
  exact ⟨δ,_,hδΩ.and hδsurr,⟨⟨hδs0,hδt0,hδt1,fun x ↦ And.right,hδ⟩,fun x ↦ And.left⟩⟩
lemma local_loops_open [FiniteDimensional ℝ F] {x₀:E}
    (hΩ_op: ∃ U∈ 𝓝 x₀,IsOpen (Ω ∩ fst ⁻¹' U)) (hg:ContinuousAt g x₀) (hb:Continuous b)
    (hconv:g x₀∈ convexHull ℝ (connectedComponentIn (Prod.mk x₀ ⁻¹' Ω) <| b x₀)):
    ∃ (γ:E→ ℝ→ Loop F) (U:Set E),IsOpen U∧x₀∈ U∧SurroundingFamilyIn g b γ U Ω:=by
  obtain ⟨γ,U,hU,hγ⟩:=local_loops hΩ_op hg hb hconv
  obtain ⟨V,hVU,hV,hx₀V⟩:=mem_nhds_iff.mp hU
  exact ⟨γ,V,hV,hx₀V,hγ.mono hVU⟩
end local_loops
public def ρ (t:ℝ):ℝ:=
  projI <| 2 * (1 - t)
lemma continuous_ρ:Continuous ρ:=continuous_projI.comp (continuous_const.mul (continuous_const.sub continuous_id))
@[simp]
lemma ρ_eq_one {x:ℝ}:ρ x=1↔x≤ 1 / 2:=by
  rw [ρ,projI_eq_one]
  constructor <;> intros <;> linarith
@[simp]
lemma ρ_eq_one_of_le {x:ℝ} (h:x≤ 1 / 2):ρ x=1:=
  ρ_eq_one.mpr h
@[simp]
lemma ρ_eq_one_of_nonpos {x:ℝ} (h:x≤ 0):ρ x=1:=
  ρ_eq_one_of_le <| h.trans <| by norm_num
@[simp]
lemma ρ_eq_zero {x:ℝ}:ρ x=0↔1≤ x:=by
  rw [ρ,projI_eq_zero]
  constructor <;> intros <;> linarith
@[simp]
lemma ρ_eq_zero_of_le {x:ℝ} (h:1≤ x):ρ x=0:=
  ρ_eq_zero.mpr h
lemma ρ_mem_I {x:ℝ}:ρ x∈ I:=
  projI_mem_Icc
section satisfied_or_refund
variable {γ₀ γ₁:E→ ℝ→ Loop F}
variable (h₀:SurroundingFamily g b γ₀ U) (h₁:SurroundingFamily g b γ₁ U)
public def sfHomotopy (τ:ℝ) (x:E) (t:ℝ):=
  Loop.ofPath <|
    (h₀.path x <| ρ τ * projI t).strans (h₁.path x <| ρ (1 - τ) * projI t) <|
      projIcc 0 1 zero_le_one (1 - τ)
variable {h₀ h₁}
omit [NormedSpace ℝ E]
@[simp]
lemma sfHomotopy_zero:sfHomotopy h₀ h₁ 0=γ₀:=by
  funext x t; apply Loop.ext; funext s
  simp only [sfHomotopy,one_mul,ρ_eq_one_of_nonpos le_rfl,SurroundingFamily.path_extend_fract,
             sub_zero,Loop.ofPath_apply,Icc.mk_one,projIcc_right,Path.strans_one,h₀.projI]
@[simp]
lemma sfHomotopy_one:sfHomotopy h₀ h₁ 1=γ₁:=by
  funext x t; apply Loop.ext; funext s
  simp only [sfHomotopy,Path.strans_zero,Icc.mk_zero,one_mul,ρ_eq_one_of_nonpos le_rfl,
    SurroundingFamily.path_extend_fract,projIcc_left,Loop.ofPath_apply,sub_self,h₁.projI]
lemma Continuous.sfHomotopy {X:Type*} [UniformSpace X]
    [LocallyCompactSpace X] {τ t s:X→ ℝ} {f:X→ E} (hτ:Continuous τ) (hf:Continuous f)
    (ht:Continuous t) (hs:Continuous s):
    Continuous fun x ↦ sfHomotopy h₀ h₁ (τ x) (f x) (t x) (s x):=by
  refine Continuous.ofPath _ _ _ ?_ hs
  refine Continuous.path_strans (X:=X × I) (γ:=fun p=>h₀.path (f p.1) (ρ (τ p.1) * projI (t p.1)))
    (γ':=fun p=>h₁.path (f p.1) (ρ (1 - τ p.1) * projI (t p.1)))
    (t:=fun p=>projIcc 0 1 zero_le_one (1 - τ p.1)) (s:=Prod.snd) ?_ ?_ ?_ ?_
    (continuous_projIcc.comp (continuous_const.sub (hτ.comp continuous_fst))) continuous_snd
  · exact h₀.continuous_path (hf.comp (continuous_fst.comp continuous_fst)) ((continuous_ρ.comp (hτ.comp (continuous_fst.comp continuous_fst))).mul (continuous_projI.comp (ht.comp (continuous_fst.comp continuous_fst)))) continuous_snd
  · exact h₁.continuous_path (hf.comp (continuous_fst.comp continuous_fst)) ((continuous_ρ.comp ((continuous_const (y:=(1:ℝ))).sub (hτ.comp (continuous_fst.comp continuous_fst)))).mul (continuous_projI.comp (ht.comp (continuous_fst.comp continuous_fst)))) continuous_snd
  · intro x s hs; simp only [projIcc_eq_zero,sub_nonpos] at hs
    simp only [hs,h₀.t₀,MulZeroClass.zero_mul,SurroundingFamily.path_apply,ρ_eq_zero_of_le]
  · intro x s hs; simp only [projIcc_eq_one] at hs
    simp only [hs,h₁.t₀,MulZeroClass.zero_mul,SurroundingFamily.path_apply,ρ_eq_zero_of_le]
lemma continuous_sfHomotopy [NormedSpace ℝ E] [FiniteDimensional ℝ E]:
    Continuous ↿(sfHomotopy h₀ h₁):=
  Continuous.sfHomotopy (h₀:=h₀) (h₁:=h₁) continuous_fst continuous_snd.fst continuous_snd.snd.fst continuous_snd.snd.snd
lemma surroundingFamily_sfHomotopy [NormedSpace ℝ E] [FiniteDimensional ℝ E] (τ:ℝ):
    SurroundingFamily g b (sfHomotopy h₀ h₁ τ) U:=by
  constructor
  · intro x t;
    simp only [sfHomotopy,Icc.mk_zero,zero_le_one,extend_apply,Path.source,Loop.ofPath_apply,
      left_mem_Icc,fract_zero]
  · intro x s
    simp [sfHomotopy]
  · intro x t s; simp only [sfHomotopy,projI_projI]
  · intro x hx; obtain (h | h):=le_total τ (1 / 2)
    · have:τ < 1:=h.trans_lt (by norm_num)
      refine (h₀.surrounds x hx).mono ?_
      simp only [mul_one,Loop.range_ofPath,sfHomotopy,projI_one]
      exact Subset.trans (by simp only [SurroundingFamily.range_path,ρ_eq_one_of_le h]; rfl)
        (subset_range_strans_left <| by simp [this])
    · have:0 < τ:=lt_of_lt_of_le (by norm_num) h
      have h:1 - τ≤ 1 / 2:=by linarith
      refine (h₁.surrounds x hx).mono ?_
      simp only [mul_one,Loop.range_ofPath,sfHomotopy,projI_one]
      exact Subset.trans (by simp only [SurroundingFamily.range_path,ρ_eq_one_of_le h]; rfl)
        (subset_range_strans_right <| by simp [this])
  · exact Continuous.sfHomotopy (h₀:=h₀) (h₁:=h₁) continuous_const continuous_fst continuous_snd.fst continuous_snd.snd
lemma sfHomotopy_in' {ι:Type*} (h₀:SurroundingFamily g b γ₀ U) (h₁:SurroundingFamily g b γ₁ U)
    (τ:ι→ ℝ) (x:ι→ E) (i:ι) {V:Set E} (hx:x i∈ V) {t:ℝ} (ht:t∈ I) {s:ℝ}
    (h_in₀: ∀ i,x i∈ V→ ∀ t∈ I,∀ (s:ℝ),τ i≠ 1→ (x i,γ₀ (x i) t s)∈ Ω)
    (h_in₁: ∀ i,x i∈ V→ ∀ t∈ I,∀ (s:ℝ),τ i≠ 0→ (x i,γ₁ (x i) t s)∈ Ω):
    (x i,sfHomotopy h₀ h₁ (τ i) (x i) t s)∈ Ω:=by
  by_cases hτ0:τ i=0
  · simp only [hτ0,sfHomotopy_zero]; exact h_in₀ i hx t ht s (by norm_num [hτ0])
  by_cases hτ1:τ i=1
  · simp only [hτ1,sfHomotopy_one]; exact h_in₁ i hx t ht s (by norm_num [hτ1])
  generalize hy:sfHomotopy h₀ h₁ (τ i) (x i) t s=y
  have h2y:y∈ range (sfHomotopy h₀ h₁ (τ i) (x i) t):=by rw [← hy]; exact mem_range_self _
  rw [sfHomotopy,Loop.range_ofPath,projI_eq_self.mpr ht] at h2y
  replace h2y:=range_strans_subset h2y
  rcases h2y with (⟨s',rfl⟩ | ⟨s',rfl⟩)
  · exact h_in₀ _ hx _ (unitInterval.mul_mem ρ_mem_I ht) _ hτ1
  · exact h_in₁ _ hx _ (unitInterval.mul_mem ρ_mem_I ht) _ hτ0
lemma sfHomotopy_in (h₀:SurroundingFamilyIn g b γ₀ U Ω) (h₁:SurroundingFamilyIn g b γ₁ U Ω)
    (τ:ℝ) ⦃x:E⦄ (hx:x∈ U) {t:ℝ} (ht:t∈ I) {s:ℝ}:
    (x,sfHomotopy h₀.to_sf h₁.to_sf τ x t s)∈ Ω:=
  sfHomotopy_in' h₀.to_sf h₁.to_sf (fun _ ↦ τ) (fun _ ↦ x) () hx ht
    (fun _i hx _t _ _s _ ↦ h₀.val_in hx) fun _i hx _t _ _s _ ↦ h₁.val_in hx
lemma surroundingFamilyIn_sfHomotopy [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (h₀:SurroundingFamilyIn g b γ₀ U Ω) (h₁:SurroundingFamilyIn g b γ₁ U Ω) (τ:ℝ):
    SurroundingFamilyIn g b (sfHomotopy h₀.to_sf h₁.to_sf τ) U Ω:=
  ⟨surroundingFamily_sfHomotopy _,fun _x hx _t ht _s _hs ↦ sfHomotopy_in h₀ h₁ _ hx ht⟩
lemma satisfied_or_refund [NormedSpace ℝ E] [FiniteDimensional ℝ E] {γ₀ γ₁:E→ ℝ→ Loop F}
    (h₀:SurroundingFamilyIn g b γ₀ U Ω) (h₁:SurroundingFamilyIn g b γ₁ U Ω):
    ∃ γ:ℝ→ E→ ℝ→ Loop F,
      (∀ τ,SurroundingFamilyIn g b (γ τ) U Ω)∧γ 0=γ₀∧γ 1=γ₁∧Continuous ↿γ:=
  ⟨sfHomotopy h₀.to_sf h₁.to_sf,surroundingFamilyIn_sfHomotopy h₀ h₁,sfHomotopy_zero,
    sfHomotopy_one,continuous_sfHomotopy⟩
end satisfied_or_refund
section extend_loops
variable [FiniteDimensional ℝ E]
lemma extend_loops {U₀ U₁ K₀ K₁:Set E} (hU₀:IsOpen U₀) (hU₁:IsOpen U₁) (hK₀:IsClosed K₀)
    (hK₁:IsClosed K₁) (hKU₀:K₀ ⊆ U₀) (hKU₁:K₁ ⊆ U₁) {γ₀ γ₁:E→ ℝ→ Loop F}
    (h₀:SurroundingFamilyIn g b γ₀ U₀ Ω) (h₁:SurroundingFamilyIn g b γ₁ U₁ Ω):
    ∃ U∈ 𝓝ˢ (K₀ ∪ K₁),
      ∃ γ:E→ ℝ→ Loop F,
        SurroundingFamilyIn g b γ U Ω∧
          (∀ᶠ x in 𝓝ˢ K₀,γ x=γ₀ x)∧ ∀ᶠ x in 𝓝ˢ (U₁ᶜ),γ x=γ₀ x:=by
  obtain ⟨V₀,hV₀,hKV₀,hVU₀⟩:=normal_exists_closure_subset hK₀ hU₀ hKU₀
  let L₁:=K₁ \ U₀
  have hL₁:IsClosed L₁:=hK₁.sdiff hU₀
  have hV₀L₁:Disjoint (closure V₀) L₁:=disjoint_sdiff_self_right.mono hVU₀ Subset.rfl
  obtain ⟨V₂,hV₂,hLV₂,h2V₂⟩:=
    normal_exists_closure_subset hL₁ (isClosed_closure.isOpen_compl.inter hU₁)
      (subset_inter (subset_compl_iff_disjoint_left.mpr hV₀L₁) <| sdiff_subset.trans hKU₁)
  obtain ⟨V₁,hV₁,hLV₁,hV₁₂⟩:=normal_exists_closure_subset hL₁ hV₂ hLV₂
  rw [subset_inter_iff,subset_compl_iff_disjoint_left] at h2V₂
  rcases h2V₂ with ⟨hV₀₂,hV₂U₁⟩
  have hVU₁:V₁ ⊆ U₁:=subset_closure.trans (hV₁₂.trans <| subset_closure.trans hV₂U₁)
  have hdisj:Disjoint (closure V₀ ∪ V₂ᶜ) (closure V₁):=by
    refine Disjoint.union_left (hV₀₂.mono_right (hV₁₂.trans subset_closure)) ?_
    rw [← subset_compl_iff_disjoint_left,compl_compl]; exact hV₁₂
  refine ⟨V₀ ∪ U₁ ∩ U₀ ∪ V₁,((hV₀.union <| hU₁.inter hU₀).union hV₁).mem_nhdsSet.mpr ?_,?_⟩
  · refine union_subset (hKV₀.trans <| subset_union_left.trans <| subset_union_left) ?_
    rw [← inter_union_sdiff K₁];
    exact union_subset_union ((inter_subset_inter_left _ hKU₁).trans <| subset_union_right) hLV₁
  obtain ⟨ρ,h0ρ,h1ρ,-⟩:=
    exists_continuous_zero_one_of_isClosed (isClosed_closure.union hV₂.isClosed_compl)
      isClosed_closure hdisj
  let h₀':SurroundingFamilyIn g b γ₀ (U₁ ∩ U₀) Ω:=h₀.mono inter_subset_right
  let h₁':SurroundingFamilyIn g b γ₁ (U₁ ∩ U₀) Ω:=h₁.mono inter_subset_left
  let γ:=sfHomotopy h₀'.to_sf h₁'.to_sf
  have hγ: ∀ τ,SurroundingFamilyIn g b (γ τ) (U₁ ∩ U₀) Ω:=surroundingFamilyIn_sfHomotopy h₀' h₁'
  have heq1: ∀ x∈ closure V₀ ∪ V₂ᶜ,γ (ρ x) x=γ₀ x:=by
    intro x hx
    simp_rw [γ,h0ρ hx,Pi.zero_apply,sfHomotopy_zero]
  have heq2: ∀ x∈ V₀,γ (ρ x) x=γ₀ x:=fun x hx ↦
    heq1 x (subset_closure.trans subset_union_left hx)
  refine ⟨fun x t ↦ γ (ρ x) x t,?_,?_,?_⟩
  · refine ⟨⟨fun x ↦ (hγ <| ρ x).base x,fun x ↦ (hγ <| ρ x).t₀ x,fun x ↦ (hγ <| ρ x).projI x,
      ?_,?_⟩,?_⟩
    · rintro x ((hx | hx) | hx)
      · simp_rw [heq2 x hx,h₀.surrounds x (hVU₀ <| subset_closure hx)]
      · simp_rw [γ]
        exact (hγ <| ρ x).surrounds x hx
      · simp_rw [γ,h1ρ (subset_closure hx),Pi.one_apply,sfHomotopy_one,h₁.surrounds x (hVU₁ hx)]
    · exact Continuous.sfHomotopy (h₀:=h₀'.to_sf) (h₁:=h₁'.to_sf) (ρ.continuous.comp continuous_fst) continuous_fst continuous_snd.fst continuous_snd.snd
    · intro x hx t ht s _; refine sfHomotopy_in' _ _ _ id _ hx ht ?_ ?_
      · intro x hx t _ht s hρx; refine h₀.val_in ?_; rcases hx with ((hx | ⟨-,hx⟩) | hx)
        · exact (subset_closure.trans hVU₀) hx
        · exact hx
        · exact (hρx <| h1ρ <| subset_closure hx).elim
      · intro x hx t _ht s hρx; refine h₁.val_in ?_; rcases hx with ((hx | ⟨hx,-⟩) | hx)
        · exact (hρx <| h0ρ <| subset_closure.trans subset_union_left hx).elim
        · exact hx
        · exact hVU₁ hx
  · exact eventually_of_mem (hV₀.mem_nhdsSet.mpr hKV₀) heq2
  · exact eventually_of_mem
      (isClosed_closure.isOpen_compl.mem_nhdsSet.mpr <| compl_subset_compl.mpr hV₂U₁)
      fun x hx ↦ heq1 x <| mem_union_right _ <| compl_subset_compl.mpr subset_closure hx
end extend_loops
public def ContinuousGerm {x:E} (φ:Germ (𝓝 x) (ℝ→ Loop F)):Prop:=
  Quotient.liftOn' φ
    (fun γ ↦ ∀ t s:ℝ,ContinuousAt (fun p:E × ℝ × ℝ ↦ γ p.1 p.2.1 p.2.2) (x,t,s))
    (by
      rintro γ γ' (h:{x | γ x=γ' x}∈ 𝓝 x)
      ext
      refine forall_congr' fun t ↦ forall_congr' fun s ↦ continuousAt_congr ?_
      rw [nhds_prod_eq]
      apply mem_of_superset (Filter.prod_mem_prod h univ_mem)
      rintro ⟨x',p⟩ ⟨hx':γ x'=γ' x',-⟩
      simp only [mem_ofPred_eq,hx'])
variable (g b Ω)
omit [NormedSpace ℝ E]
public structure LoopFamilyGerm (x:E) (φ:Germ (𝓝 x) (ℝ→ Loop F)):Prop where
  base: ∀ t,φ.value t 0=b x
  t₀: ∀ s,φ.value 0 s=b x
  projI: ∀ (t:ℝ) (s:ℝ),φ.value (projI t) s=φ.value t s
  cont:ContinuousGerm φ
public structure SurroundingFamilyGerm (x:E) (φ:Germ (𝓝 x) (ℝ→ Loop F)):Prop where
  Surrounds:(φ.value 1).Surrounds <| g x
  val_in': ∀ t∈ I,∀ s∈ I,(x,φ.value t s)∈ Ω
variable {g b Ω}
lemma surroundingFamilyIn_iff_germ {γ:E→ ℝ→ Loop F}:
    SurroundingFamilyIn g b γ C Ω↔
      (∀ x,LoopFamilyGerm b x γ)∧ ∀ x∈ C,SurroundingFamilyGerm g Ω x γ:=by
  constructor
  · rintro ⟨⟨base,t₀,projI,family_surrounds,family_cont⟩,H⟩
    exact ⟨fun x ↦ ⟨base x,t₀ x,projI x,fun t s ↦ family_cont.continuousAt⟩,fun x x_in ↦
      ⟨family_surrounds x x_in,H x x_in⟩⟩
  · rintro ⟨h,h'⟩
    refine ⟨⟨fun x ↦ (h x).base,fun x ↦ (h x).t₀,fun x ↦ (h x).projI,
        fun x hx ↦ (h' x hx).Surrounds,?_⟩,
      fun x hx ↦ (h' x hx).val_in'⟩
    apply continuous_iff_continuousAt.mpr
    rintro ⟨x,t,s⟩
    apply (h x).cont
variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [SecondCountableTopology E]
lemma exists_surrounding_loops (hK:IsClosed K) (hΩ_op:IsOpen Ω) (hg: ∀ x,ContinuousAt g x)
    (hb:Continuous b)
    (hconv: ∀ x,g x∈ convexHull ℝ (connectedComponentIn (Prod.mk x ⁻¹' Ω) <| b x))
    {γ₀:E→ ℝ→ Loop F} (hγ₀_surr: ∃ V∈ 𝓝ˢ K,SurroundingFamilyIn g b γ₀ V Ω):
    ∃ γ:E→ ℝ→ Loop F,SurroundingFamilyIn g b γ univ Ω∧ ∀ᶠ x in 𝓝ˢ K,γ x=γ₀ x:=by
  rcases hγ₀_surr with ⟨V,V_in,hV⟩
  obtain ⟨hV,h'V⟩:=surroundingFamilyIn_iff_germ.mp hV
  simp only [surroundingFamilyIn_iff_germ,mem_univ,forall_true_left,← forall_and]
  apply
    relative_inductive_construction_of_loc (LoopFamilyGerm b) (SurroundingFamilyGerm g Ω) hK hV
      (mem_of_superset V_in h'V)
  · intro x
    rcases local_loops ⟨univ,univ_mem,by simp only [preimage_univ,inter_univ,hΩ_op]⟩ (hg x) hb
        (hconv x) with
      ⟨γ,U,U_in,H⟩
    obtain ⟨H,H'⟩:=surroundingFamilyIn_iff_germ.mp H
    exact ⟨γ,H,mem_of_superset U_in H'⟩
  · intro U₁ U₂ K₁ K₂ γ₁ γ₂ hU₁ hU₂ hK₁ hK₂ hKU₁ hKU₂ hγ₁ hγ₂ h'γ₁ h'γ₂
    rcases extend_loops hU₁ hU₂ hK₁.isClosed hK₂.isClosed hKU₁ hKU₂
      (surroundingFamilyIn_iff_germ.mpr ⟨hγ₁,h'γ₁⟩)
      (surroundingFamilyIn_iff_germ.mpr ⟨hγ₂,h'γ₂⟩) with ⟨U,U_in,γ,H,H''⟩
    rcases surroundingFamilyIn_iff_germ.mp H with ⟨H,H'⟩
    exact ⟨γ,H,mem_of_superset U_in H',Eventually.union_nhdsSet.mpr H''⟩
end
section
open Set Function MeasureTheory Module intervalIntegral Filter
open scoped Topology Manifold ContDiff
variable {E F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
section MetricSpace
variable [MetricSpace E] [FiniteDimensional ℝ F]
lemma Loop.tendsto_mollify_apply (γ:E→ Loop F) (h:Continuous ↿γ) (x:E) (t:ℝ):
    Tendsto (fun z:E × ℕ ↦ (γ z.1).mollify z.2 t) (𝓝 x ×ˢ atTop) (𝓝 (γ x t)):=by
  have hγ: ∀ x,Continuous (γ x):=fun x ↦ h.comp <| Continuous.prodMk_right _
  simp_rw [Loop.mollify_eq_convolution _ (hγ _)]
  rw [← add_zero (γ x t)]
  refine Tendsto.add ?_ ?_
  · rw [← one_smul ℝ (γ x t)]
    refine ((tendsto_natCast_div_add_atTop 1).comp tendsto_snd).smul ?_
    refine ContDiffBump.convolution_tendsto_right ?_ ?_ ?_ tendsto_const_nhds
    · simp_rw [bump]; norm_cast
      exact
        ((tendsto_add_atTop_iff_nat 2).2 (tendsto_const_div_atTop_nhds_zero_nat 1)).comp tendsto_snd
    · filter_upwards with x using (hγ _).aestronglyMeasurable
    · have:=h.tendsto (x,t)
      rw [nhds_prod_eq] at this
      exact this.comp ((tendsto_fst.comp tendsto_fst).prodMk tendsto_snd)
  · have:Continuous fun z ↦ intervalIntegral (γ z) 0 1 volume:=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (by apply h)
        continuous_const
    rw [← zero_smul ℝ (_:F)]
    exact (tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_snd).smul
      ((this.tendsto x).comp tendsto_fst)
end MetricSpace
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
public structure SmoothSurroundingFamily (g:E→ F) where
  smooth_surrounded:ContDiff ℝ ∞ g
  toFun:E→ Loop F
  smooth:ContDiff ℝ ∞ ↿toFun
  Surrounds: ∀ x,(toFun x).Surrounds <| g x
namespace SmoothSurroundingFamily
variable {g:E→ F} (γ:SmoothSurroundingFamily g) (x y:E)
public instance:CoeFun (SmoothSurroundingFamily g) fun _ ↦ E→ Loop F:=
  ⟨toFun⟩
protected theorem continuous:Continuous (γ x):=by
  apply Continuous.uncurry_left x γ.smooth.continuous
public def surroundingParametersAt:(Fin (finrank ℝ F + 1))→ ℝ:=
  Classical.choose (γ.Surrounds x)
public def surroundingPointsAt:(Fin (finrank ℝ F + 1))→ F:=
  γ x ∘ γ.surroundingParametersAt x
public def surroundingWeightsAt:(Fin (finrank ℝ F + 1))→ ℝ:=
  Classical.choose (Classical.choose_spec (γ.Surrounds x))
lemma surroundPtsPointsWeightsAt:
    SurroundingPts (g x) (γ.surroundingPointsAt x) (γ.surroundingWeightsAt x):=
  Classical.choose_spec _
public def approxSurroundingPointsAt (n:ℕ) (i:(Fin (finrank ℝ F + 1))):F:=
  (γ y).mollify n (γ.surroundingParametersAt x i)
variable [FiniteDimensional ℝ E] [CompleteSpace F] in
lemma approxSurroundingPointsAt_smooth (n:ℕ):
    ContDiff ℝ ∞ fun y ↦ γ.approxSurroundingPointsAt x y n:=by
  refine contDiff_pi.mpr fun i ↦ ?_
  suffices ContDiff ℝ ∞ fun y ↦ ∫ s in (0:ℝ)..1,deltaMollifier n (γ.surroundingParametersAt x i) s • γ y s
    by simpa [approxSurroundingPointsAt,Loop.mollify]
  apply contDiff_parametric_integral_of_contDiff
  exact ContDiff.smul contDiff_deltaMollifier.snd' γ.smooth
variable [FiniteDimensional ℝ F]
lemma eventually_exists_surroundingPts_approxSurroundingPointsAt:
    ∀ᶠ z:E × ℕ in 𝓝 x ×ˢ atTop,
      ∃ w,SurroundingPts (g z.1) (γ.approxSurroundingPointsAt x z.1 z.2) w:=by
  let a:(Fin (finrank ℝ F + 1))→ E × ℕ→ F:=fun i z ↦ γ.approxSurroundingPointsAt x z.1 z.2 i
  suffices ∀ i,Tendsto (a i) (𝓝 x ×ˢ atTop) (𝓝 (γ.surroundingPointsAt x i)) by
    have hg:Tendsto (fun z:E × ℕ ↦ g z.fst) (𝓝 x ×ˢ atTop) (𝓝 (g x)):=
      Tendsto.comp γ.smooth_surrounded.continuous.continuousAt tendsto_fst
    exact eventually_surroundingPts_of_tendsto_of_tendsto'
      ⟨_,γ.surroundPtsPointsWeightsAt x⟩ this hg
  intro i
  let t:=γ.surroundingParametersAt x i
  change Tendsto (fun z:E × ℕ ↦ (γ z.1).mollify z.2 t) (𝓝 x ×ˢ atTop) (𝓝 (γ x t))
  exact Loop.tendsto_mollify_apply γ γ.smooth.continuous x t
public def localCenteringDensity [DecidablePred (· ∈ affineBases (Fin (finrank ℝ F + 1)) ℝ F)]:E→ ℝ→ ℝ:=fun y ↦ by
  choose n hn₁ _ using
    Filter.eventually_iff_exists_mem.mp
      (γ.eventually_exists_surroundingPts_approxSurroundingPointsAt x)
  choose u _u v hv _huv using mem_prod_iff.mp hn₁
  choose m _hmv using mem_atTop_sets.mp hv
  exact ∑ i,evalBarycentricCoords (Fin (finrank ℝ F + 1)) ℝ F (g y) (γ.approxSurroundingPointsAt x y m) i •
      deltaMollifier m (γ.surroundingParametersAt x i)
public def localCenteringDensityMp:ℕ:=by
  choose n hn₁ _hn₂ using
    Filter.eventually_iff_exists_mem.mp
      (γ.eventually_exists_surroundingPts_approxSurroundingPointsAt x)
  choose u _hu v hv _huv using mem_prod_iff.mp hn₁
  choose m _hmv using mem_atTop_sets.mp hv
  exact m
lemma localCenteringDensity_spec [DecidablePred (· ∈ affineBases (Fin (finrank ℝ F + 1)) ℝ F)]:
    γ.localCenteringDensity x y=
      ∑ i,
        evalBarycentricCoords (Fin (finrank ℝ F + 1)) ℝ F (g y)
            (γ.approxSurroundingPointsAt x y (γ.localCenteringDensityMp x)) i •
          deltaMollifier (γ.localCenteringDensityMp x) (γ.surroundingParametersAt x i):=
  rfl
public def localCenteringDensityNhd:Set E:=by
  choose n hn₁ _hn₂ using
    Filter.eventually_iff_exists_mem.mp
      (γ.eventually_exists_surroundingPts_approxSurroundingPointsAt x)
  choose u _hu v _hv _huv using mem_prod_iff.mp hn₁
  exact interior u
lemma localCenteringDensityNhd_isOpen:IsOpen <| γ.localCenteringDensityNhd x:=
  isOpen_interior
lemma localCenteringDensityNhd_self_mem:x∈ γ.localCenteringDensityNhd x:=by
  let h:=
    Filter.eventually_iff_exists_mem.mp
      (γ.eventually_exists_surroundingPts_approxSurroundingPointsAt x)
  exact mem_interior_iff_mem_nhds.mpr
    (Classical.choose_spec <| mem_prod_iff.mp (Classical.choose_spec h).1).1
lemma localCenteringDensityNhd_covers:univ ⊆ ⋃ x,γ.localCenteringDensityNhd x:=fun x _ ↦
  mem_iUnion.mpr ⟨x,γ.localCenteringDensityNhd_self_mem x⟩
lemma approxSurroundingPointsAt_of_localCenteringDensityNhd
    (hy:y∈ γ.localCenteringDensityNhd x):
    ∃ w,SurroundingPts (g y)
      (γ.approxSurroundingPointsAt x y (γ.localCenteringDensityMp x)) w:=by
  let h:=
    Filter.eventually_iff_exists_mem.mp
      (γ.eventually_exists_surroundingPts_approxSurroundingPointsAt x)
  let nn:=Classical.choose h
  let hnn:=mem_prod_iff.mp (Classical.choose_spec h).1
  let n:=Classical.choose hnn
  let hn:=Classical.choose_spec hnn
  change y∈ interior n at hy
  let v:=Classical.choose hn.2
  let hv:v∈ atTop:=(Classical.choose_spec hn.2).1
  let m:=Classical.choose (mem_atTop_sets.mp hv)
  let hm:=Classical.choose_spec (mem_atTop_sets.mp hv)
  change ∃ w,SurroundingPts (g y) (γ.approxSurroundingPointsAt x y m) w
  suffices (y,m)∈ nn from (Classical.choose_spec h).2 _ this
  apply (Classical.choose_spec hn.2).2
  change y∈ n∧m∈ v
  exact ⟨interior_subset hy,hm _ (le_refl _)⟩
lemma approxSurroundingPointsAt_mem_affineBases (hy:y∈ γ.localCenteringDensityNhd x):
    γ.approxSurroundingPointsAt x y (γ.localCenteringDensityMp x)∈ affineBases (Fin (finrank ℝ F + 1)) ℝ F:=
  (Classical.choose_spec
      (γ.approxSurroundingPointsAt_of_localCenteringDensityNhd x y hy)).mem_affineBases
section DecidablePred
variable [DecidablePred (· ∈ affineBases (Fin (finrank ℝ F + 1)) ℝ F)]
@[simp]
lemma localCenteringDensity_pos (hy:y∈ γ.localCenteringDensityNhd x) (t:ℝ):
    0 < γ.localCenteringDensity x y t:=by
  simp only [γ.localCenteringDensity_spec x,Fintype.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine Finset.sum_pos (fun i _ ↦ mul_pos ?_ (deltaMollifier_pos _)) Finset.univ_nonempty
  obtain ⟨w,hw⟩:=γ.approxSurroundingPointsAt_of_localCenteringDensityNhd x y hy
  convert! hw.w_pos i
  rw [← hw.coord_eq_w]
  simp [evalBarycentricCoords,γ.approxSurroundingPointsAt_mem_affineBases x y hy]
lemma localCenteringDensity_periodic:Periodic (γ.localCenteringDensity x y) 1:=
  Finset.univ.periodic_sum fun _ _ ↦ Periodic.smul deltaMollifier_periodic _
variable [FiniteDimensional ℝ E] in
lemma contDiffOn_localCenteringDensity:
    ContDiffOn ℝ ∞ ↿(γ.localCenteringDensity x)
      <| γ.localCenteringDensityNhd x ×ˢ (univ:Set ℝ):=by
  let h₀ (yt:E × ℝ) (_:yt∈ γ.localCenteringDensityNhd x ×ˢ (univ:Set ℝ)):=
    congr_fun (γ.localCenteringDensity_spec x yt.fst) yt.snd
  refine ContDiffOn.congr ?_ h₀
  simp only [Fintype.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine ContDiffOn.sum fun i _ ↦ ContDiffOn.mul ?_ (ContDiff.contDiffOn ?_)
  · let w:F × ((Fin (finrank ℝ F + 1))→ F)→ ℝ:=fun z ↦ evalBarycentricCoords (Fin (finrank ℝ F + 1)) ℝ F z.1 z.2 i
    let z:E→ F × ((Fin (finrank ℝ F + 1))→ F):=
      (Prod.map g fun y ↦ γ.approxSurroundingPointsAt x y (γ.localCenteringDensityMp x)) ∘
        fun x ↦ (x,x)
    change ContDiffOn ℝ ∞ ((w ∘ z) ∘ Prod.fst) (γ.localCenteringDensityNhd x ×ˢ (univ:Set ℝ))
    rw [prod_univ]
    refine ContDiffOn.comp ?_ contDiff_fst.contDiffOn Subset.rfl
    have h₁:=smooth_barycentric (Fin (finrank ℝ F + 1)) ℝ F (Fintype.card_fin _) (n:= ∞)
    have h₂:ContDiff ℝ ∞ (eval i:((Fin (finrank ℝ F + 1))→ ℝ)→ ℝ):=contDiff_apply _ _ i
    refine (h₂.comp_contDiffOn h₁).comp ?_ ?_
    · have h₃:=(diag_preimage_prod_self (γ.localCenteringDensityNhd x)).symm.subset
      refine ContDiffOn.comp ?_ (contDiff_id.prodMk contDiff_id).contDiffOn h₃
      refine γ.smooth_surrounded.contDiffOn.prodMap (ContDiff.contDiffOn ?_)
      exact γ.approxSurroundingPointsAt_smooth x _
    · intro y hy
      simp [z,γ.approxSurroundingPointsAt_mem_affineBases x y hy]
  · exact contDiff_deltaMollifier.comp contDiff_snd
variable [FiniteDimensional ℝ E] in
lemma localCenteringDensity_continuous (hy:y∈ γ.localCenteringDensityNhd x):
    Continuous fun t ↦ γ.localCenteringDensity x y t:=by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  have hyt:γ.localCenteringDensityNhd x ×ˢ univ∈ 𝓝 (y,t):=
    mem_nhds_prod_iff'.mpr
      ⟨γ.localCenteringDensityNhd x,univ,γ.localCenteringDensityNhd_isOpen x,hy,
        isOpen_univ,mem_univ t,rfl.subset⟩
  have:=γ.contDiffOn_localCenteringDensity x |>.continuousOn.continuousAt hyt
  fun_prop
@[simp]
lemma localCenteringDensity_integral_eq_one (hy:y∈ γ.localCenteringDensityNhd x):
    ∫ s in (0:ℝ)..1,γ.localCenteringDensity x y s=1:=by
  let n:=γ.localCenteringDensityMp x
  simp only [γ.localCenteringDensity_spec x,Fintype.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [intervalIntegral.integral_finsetSum]
  · have h:γ.approxSurroundingPointsAt x y n∈ affineBases (Fin (finrank ℝ F + 1)) ℝ F:=
      γ.approxSurroundingPointsAt_mem_affineBases x y hy
    simp_rw [← smul_eq_mul,intervalIntegral.integral_smul,deltaMollifier_integral_eq_one,
      smul_eq_mul,mul_one]
    rw [evalBarycentricCoords_apply_of_mem_bases (Fin (finrank ℝ F + 1)) ℝ F (g y) h]
    simp_rw [AffineBasis.coords_apply,AffineBasis.sum_coord_apply_eq_one]
  · exact fun i hi ↦ Continuous.intervalIntegrable (continuous_const.mul (contDiff_deltaMollifier.continuous)) 0 1
@[simp]
lemma localCenteringDensity_average (hy:y∈ γ.localCenteringDensityNhd x):
    ∫ s in (0:ℝ)..1,γ.localCenteringDensity x y s • γ y s=g y:=by
  let n:=γ.localCenteringDensityMp x
  simp only [γ.localCenteringDensity_spec x,Fintype.sum_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_smul]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [mul_smul,intervalIntegral.integral_smul]
    change ∑ i,_ • γ.approxSurroundingPointsAt x y n i=_
    have h:γ.approxSurroundingPointsAt x y n∈ affineBases (Fin (finrank ℝ F + 1)) ℝ F:=
      γ.approxSurroundingPointsAt_mem_affineBases x y hy
    erw [evalBarycentricCoords_apply_of_mem_bases (Fin (finrank ℝ F + 1)) ℝ F (g y) h]
    simp only [AffineBasis.coords_apply]
    exact AffineBasis.linear_combination_coord_eq_self ..
  · simp_rw [mul_smul]
    refine fun i hi ↦ ((Continuous.smul ?_ (γ.continuous y)).const_smul _).intervalIntegrable 0 1
    exact contDiff_deltaMollifier.continuous
end DecidablePred
public structure IsCenteringDensity (x:E) (f:ℝ→ ℝ):Prop where
  Pos: ∀ t,0 < f t
  Periodic:Periodic f 1
  integral_one: ∫ s in (0:ℝ)..1,f s=1
  average: ∫ s in (0:ℝ)..1,f s • γ x s=g x
  Continuous:Continuous f
omit [FiniteDimensional ℝ F] in
lemma isCenteringDensity_convex (x:E):Convex ℝ { f | γ.IsCenteringDensity x f }:=by
  classical
  rintro f ⟨hf₁,hf₂,hf₃,hf₄,hf₅⟩ k ⟨hk₁,hk₂,hk₃,hk₄,hk₅⟩ a b ha hb hab
  have hf₆:IntervalIntegrable f volume 0 1:=by
    apply intervalIntegrable_of_integral_ne_zero
    rw [hf₃]; exact one_ne_zero
  have hf₇:IntervalIntegrable (f • (γ x:ℝ→ F)) volume 0 1:=
    (hf₅.smul (γ.continuous x)).intervalIntegrable 0 1
  have hk₆:IntervalIntegrable k volume 0 1:=by
    apply intervalIntegrable_of_integral_ne_zero
    rw [hk₃]; exact one_ne_zero
  have hk₇:IntervalIntegrable (k • (γ x:ℝ→ F)) volume 0 1:=
    (hk₅.smul (γ.continuous x)).intervalIntegrable 0 1
  exact {
    Pos:=fun t ↦ convex_Ioi (0:ℝ) (hf₁ t) (hk₁ t) ha hb hab
    Periodic:=(hf₂.smul a).add (hk₂.smul b)
    integral_one:=by
      simp_rw [Pi.add_apply]
      rw [intervalIntegral.integral_add (hf₆.smul a) (hk₆.smul b)]
      simp [hf₃,hk₃,hab]
    average:=by
      simp_rw [Pi.add_apply,Pi.smul_apply,add_smul,smul_assoc]
      erw [intervalIntegral.integral_add (hf₇.smul a) (hk₇.smul b)]
      simp [intervalIntegral.integral_smul,← add_smul,hf₄,hk₄,hab]
    Continuous:=Continuous.add (hf₅.const_smul a) (hk₅.const_smul b) }
variable [FiniteDimensional ℝ E]
lemma exists_smooth_isCenteringDensity (x:E):
    ∃ U∈ 𝓝 x,
      ∃ f:E→ ℝ→ ℝ,
        ContDiffOn ℝ ∞ (uncurry f) (U ×ˢ (univ:Set ℝ))∧
          ∀ y∈ U,γ.IsCenteringDensity y (f y):=by
  classical
  exact ⟨γ.localCenteringDensityNhd x,
    mem_nhds_iff.mpr
      ⟨_,Subset.rfl,γ.localCenteringDensityNhd_isOpen x,γ.localCenteringDensityNhd_self_mem x⟩,
    γ.localCenteringDensity x,γ.contDiffOn_localCenteringDensity x,fun y hy ↦
    ⟨γ.localCenteringDensity_pos x y hy,γ.localCenteringDensity_periodic x y,
      γ.localCenteringDensity_integral_eq_one x y hy,γ.localCenteringDensity_average x y hy,
      γ.localCenteringDensity_continuous x y hy⟩⟩
public def centeringDensity:E→ ℝ→ ℝ:=
  Classical.choose
    (exists_contDiff_of_convex₂ γ.isCenteringDensity_convex γ.exists_smooth_isCenteringDensity)
lemma centeringDensity_smooth:ContDiff ℝ ∞ <| uncurry fun x t ↦ γ.centeringDensity x t:=
  (Classical.choose_spec <|
      exists_contDiff_of_convex₂ γ.isCenteringDensity_convex γ.exists_smooth_isCenteringDensity).1
lemma isCenteringDensityCenteringDensity (x:E):
    γ.IsCenteringDensity x (γ.centeringDensity x):=
  (Classical.choose_spec <|
        exists_contDiff_of_convex₂ γ.isCenteringDensity_convex γ.exists_smooth_isCenteringDensity).2
    x
@[simp]
lemma centeringDensity_pos (t:ℝ):0 < γ.centeringDensity x t:=
  (γ.isCenteringDensityCenteringDensity x).Pos t
lemma centeringDensity_periodic:Periodic (γ.centeringDensity x) 1:=
  (γ.isCenteringDensityCenteringDensity x).Periodic
@[simp]
lemma centeringDensity_integral_eq_one: ∫ s in (0)..1,γ.centeringDensity x s=1:=
  (γ.isCenteringDensityCenteringDensity x).integral_one
@[simp]
lemma centeringDensity_average: ∫ s in (0)..1,γ.centeringDensity x s • γ x s=g x:=
  (γ.isCenteringDensityCenteringDensity x).average
lemma centeringDensity_continuous:Continuous (γ.centeringDensity x):=
  (γ.centeringDensity_smooth.continuous).uncurry_left x
lemma centeringDensity_intervalIntegrable (t₁ t₂:ℝ):
    IntervalIntegrable (γ.centeringDensity x) volume t₁ t₂:=
  (γ.centeringDensity_continuous x).intervalIntegrable t₁ t₂
@[simp]
lemma integral_add_one_centeringDensity (t:ℝ):
    ∫ s in (0)..t + 1,γ.centeringDensity x s=(∫ s in (0)..t,γ.centeringDensity x s) + 1:=by
  have h₁:=γ.centeringDensity_intervalIntegrable x 0 t
  have h₂:=γ.centeringDensity_intervalIntegrable x t (t + 1)
  simp [← integral_add_adjacent_intervals h₁ h₂,
    (γ.centeringDensity_periodic x).intervalIntegral_add_eq t 0]
lemma deriv_integral_centeringDensity_pos (t:ℝ):
    0 < deriv (fun t ↦ ∫ s in (0)..t,γ.centeringDensity x s) t:=by
  rw [intervalIntegral.deriv_integral_right (γ.centeringDensity_intervalIntegrable _ _ _)
      ((γ.centeringDensity_continuous x).stronglyMeasurableAtFilter volume (𝓝 t))
      (centeringDensity_continuous γ x).continuousAt]
  exact centeringDensity_pos γ x t
lemma strictMono_integral_centeringDensity:
    StrictMono fun t ↦ ∫ s in (0)..t,γ.centeringDensity x s:=
  strictMono_of_deriv_pos (γ.deriv_integral_centeringDensity_pos x)
lemma surjective_integral_centeringDensity:
    Surjective fun t ↦ ∫ s in (0)..t,γ.centeringDensity x s:=
  haveI:Continuous fun t ↦ ∫ s in (0)..t,γ.centeringDensity x s:=
    continuous_primitive (γ.centeringDensity_intervalIntegrable x) 0
  EquivariantMap.surjective
    ⟨fun t ↦ ∫ s in (0)..t,γ.centeringDensity x s,γ.integral_add_one_centeringDensity x⟩ this
public def zel:E→ EquivariantEquiv:=fun x ↦
  ({ toFun:=fun t ↦ ∫ s in (0)..t,γ.centeringDensity x s
     invFun:=
       (StrictMono.orderIsoOfSurjective _ (γ.strictMono_integral_centeringDensity x)
           (γ.surjective_integral_centeringDensity x)).symm
     left_inv:=StrictMono.orderIsoOfSurjective_symm_apply_self _ _ _
     right_inv:=fun t ↦ StrictMono.orderIsoOfSurjective_self_symm_apply _
       (γ.strictMono_integral_centeringDensity x) _ t
     map_zero':=integral_same
     eqv':=γ.integral_add_one_centeringDensity x }:EquivariantEquiv).symm
lemma hasDerivAt_reparametrize_symm (s:ℝ):
    HasDerivAt (γ.zel x).symm (γ.centeringDensity x s) s:=
  integral_hasDerivAt_right (γ.centeringDensity_intervalIntegrable x 0 s)
    ((γ.centeringDensity_continuous x).stronglyMeasurableAtFilter _ _)
    (γ.centeringDensity_continuous x).continuousAt
lemma reparametrize_smooth:ContDiff ℝ ∞ <| uncurry fun (x:E) (t:ℝ) ↦ γ.zel x t:=by
  let f:E→ ℝ→ ℝ:=fun x t ↦ ∫ s in (0)..t,γ.centeringDensity x s
  change ContDiff ℝ ∞ fun p:E × ℝ ↦ (StrictMono.orderIsoOfSurjective (f p.1) _ _).symm p.2
  apply contDiff_parametric_symm_of_deriv_pos
  · exact contDiff_parametric_primitive_of_contDiff'' γ.centeringDensity_smooth 0
  · exact fun x ↦ deriv_integral_centeringDensity_pos γ x
  · exact fun x ↦ surjective_integral_centeringDensity γ x
@[simp]
lemma reparametrize_average:
    ((γ x).reparam <| (γ.zel x).equivariantMap).average=g x:=by
  change ∫ s:ℝ in (0)..1,γ x (γ.zel x s)=g x
  have h₁:
    ∀ s,s∈ uIcc 0 (1:ℝ)→ HasDerivAt (γ.zel x).symm (γ.centeringDensity x s) s:=
    fun s _ ↦ γ.hasDerivAt_reparametrize_symm x s
  have h₂:ContinuousOn (fun s ↦ γ.centeringDensity x s) (uIcc 0 1):=
    (γ.centeringDensity_continuous x).continuousOn
  have h₃:Continuous fun s ↦ γ x (γ.zel x s):=
    (γ.continuous x).comp (γ.reparametrize_smooth.continuous.uncurry_left x)
  rw [← (γ.zel x).symm.map_zero,← (γ.zel x).symm.map_one,
    ← integral_deriv_smul_comp h₁ h₂ h₃]
  simp only [comp_apply,EquivariantEquiv.apply_symm_apply,centeringDensity_average]
end SmoothSurroundingFamily
end
section
open Set Filter
open scoped Manifold Topology ContDiff
lemma exists_contDiff_one_nhds_of_interior {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s t:Set E} (hs:IsClosed s) (hd:s ⊆ interior t):
    ∃ f:E→ ℝ,ContDiff ℝ ∞ f∧(∀ᶠ x in 𝓝ˢ s,f x=1)∧(∀ x ∉ t,f x=0)∧
      ∀ x,f x∈ Icc (0:ℝ) 1:=
  let ⟨f,hfs,hft,hf01⟩:=exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ,E) hs hd
  ⟨f,f.contMDiff.contDiff,hfs,hft,hf01⟩
end
section
open Set Function Int Metric Filter Real MeasureTheory
open scoped  MeasureTheory.Measure Topology unitInterval ContDiff
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F:Type*} [NormedAddCommGroup F]
  {g b:E→ F} {Ω:Set (E × F)} {U K C:Set E}
variable [NormedSpace ℝ F] [FiniteDimensional ℝ F]
lemma exist_loops_aux1 (hK:IsCompact K) (hΩ_op:IsOpen Ω) (hb:ContDiff ℝ ∞ b)
    (hgK: ∀ᶠ x in 𝓝ˢ (K),g x=b x)
    (hconv: ∀ x,g x∈ convexHull ℝ (connectedComponentIn (Prod.mk x ⁻¹' Ω) <| b x)):
    ∃ γ:E→ ℝ→ Loop F,
      ∃ V∈ 𝓝ˢ K,
        ∃ ε > 0,
          SurroundingFamilyIn g b γ V Ω∧
            (∀ x∈ V,ball (x,b x) (ε + ε) ⊆ Ω)∧ ∀ x∈ V,∀ (t s),dist (γ x t s) (b x) < ε:=by
  have b_in: ∀ x,(x,b x)∈ Ω:=fun x ↦
    (connectedComponentIn_nonempty_iff.mp (convexHull_nonempty_iff.mp ⟨g x,hconv x⟩):_)
  obtain
    ⟨γ₀,hγ₀_cont,hγ₀,h2γ₀,h3γ₀,-,hγ₀_surr⟩:=
      surrounding_loop_of_convexHull
      isOpen_univ isConnected_univ (by rw [convexHull_univ]; exact mem_univ 0) (mem_univ (0:F))
  obtain ⟨ε₀,hε₀,V,hV,hεΩ⟩:=
    hK.exists_thickening_image_subset hΩ_op
      (fun x hx ↦ (continuous_id.prodMk hb.continuous).continuousAt) fun x _ ↦ b_in x
  let range_γ₀:=(fun i:ℝ × ℝ ↦ ‖γ₀ i.1 i.2‖) '' I ×ˢ I
  have h4γ₀:BddAbove range_γ₀:=
    (isCompact_Icc.prod isCompact_Icc).bddAbove_image (hγ₀_cont.norm.continuousOn)
  have h0:0 < 1 + sSup range_γ₀:=
    add_pos_of_pos_of_nonneg zero_lt_one
      (le_csSup_of_le h4γ₀
          (mem_image_of_mem _ <| mk_mem_prod unitInterval.zero_mem unitInterval.zero_mem) <|
        norm_nonneg _)
  generalize h0ε₁:ε₀ / 2=ε₁
  have hε₁:0 < ε₁:=h0ε₁ ▸ div_pos hε₀ two_pos
  let ε:=ε₁ / (1 + sSup range_γ₀)
  have hε:0 < ε:=div_pos hε₁ h0
  have h2ε: ∀ t s:ℝ,‖ε • γ₀ t s‖ < ε₁:=by
    intro t s
    simp only [ε,norm_smul,Real.norm_eq_abs,abs_eq_self.mpr hε.le,mul_comm_div]
    refine lt_of_lt_of_le ?_ (mul_one _).le
    rw [mul_lt_mul_iff_right₀ hε₁,div_lt_one h0]
    refine (zero_add _).symm.le.trans_lt (add_lt_add_of_lt_of_le zero_lt_one (le_csSup h4γ₀ ?_))
    rw [← Loop.fract_eq,← h3γ₀]
    exact mem_image_of_mem _ (mk_mem_prod projI_mem_Icc <| unitInterval.fract_mem _)
  let γ₁:E→ ℝ→ Loop F:=fun x t ↦ (γ₀ t).transform fun y ↦ b x + ε • y
  refine ⟨γ₁,?_⟩
  have hbV: ∀ᶠ x in 𝓝ˢ (K),x∈ V:=hV
  have h1: ∀ x∈ V,∀ (_t _s:ℝ),ball (x,b x) (ε₁ + ε₁) ⊆ Ω:=by
    intro x hx _t _s
    simp only [← h0ε₁,add_halves]
    exact (ball_subset_thickening (mem_image_of_mem _ hx) _).trans hεΩ
  refine ⟨_,hgK.and hbV,ε₁,hε₁,⟨⟨by intro x t; simp [γ₁,Loop.transform,hγ₀],by intro x s; simp [γ₁,Loop.transform,h2γ₀],
    ?_,?_,?_⟩,?_⟩,?_,?_⟩
  · intro x t s; simp [γ₁,Loop.transform,h3γ₀]
  · rintro x ⟨hx,-⟩; simp_rw [γ₁,hx]; change ((b x) +ᵥ (ε • γ₀ 1)).Surrounds (b x)
    exact (hγ₀_surr.smul0 hε.ne').vadd0
  · exact hb.continuous.fst'.add (continuous_const.smul <| hγ₀_cont.snd')
  · rintro x ⟨-,hx⟩ t _ht s _hs
    have:‖ε • γ₀ t s‖ < ε₀:=(h2ε t s).trans (h0ε₁ ▸ half_lt_self hε₀)
    exact h1 x hx t s (by simpa [γ₁,Loop.transform,← h0ε₁])
  · intro x hx
    rw [← h0ε₁,add_halves]
    exact (ball_subset_thickening (mem_image_of_mem _ hx.2) _).trans hεΩ
  · rintro x ⟨-,-⟩ t s
    simp [γ₁,Loop.transform,h2ε]
lemma exist_loops_aux2 [FiniteDimensional ℝ E] (hK:IsCompact K) (hΩ_op:IsOpen Ω) (hg:ContDiff ℝ ∞ g)
    (hb:ContDiff ℝ ∞ b) (hgK: ∀ᶠ x in 𝓝ˢ (K),g x=b x)
    (hconv: ∀ x,g x∈ convexHull ℝ (connectedComponentIn (Prod.mk x ⁻¹' Ω) <| b x)):
    ∃ γ:E→ ℝ→ Loop F,
      SurroundingFamilyIn g b γ univ Ω∧
        ContDiff ℝ ∞ ↿γ∧ ∀ᶠ x in 𝓝ˢ (K),∀ t s,closedBall (x,b x) (dist (γ x t s) (b x)) ⊆ Ω:=by
  obtain ⟨γ₁,V,hV,ε₀,hε₀,hγ₁,hΩ,h2γ₁⟩:=exist_loops_aux1 hK hΩ_op hb hgK hconv
  obtain ⟨γ₂,hγ₂,hγ₂₁⟩:=
    exists_surrounding_loops hK.isClosed hΩ_op (fun x ↦ hg.continuous.continuousAt) hb.continuous
      (fun x ↦ hconv x) ⟨V,hV,hγ₁⟩
  let γ₃:E→ ℝ→ Loop F:=fun x t ↦ (γ₂ x (linearReparam t)).reparam linearReparam
  have hγ₃:SurroundingFamilyIn g b γ₃ univ Ω:=hγ₂.reparam
  obtain ⟨ε₁,hε₁,hcε₁,hγε₁⟩:=hγ₃.to_sf.surrounds_of_close_univ hg.continuous
  classical
  let f:E→ ℝ × ℝ→ ℝ:=fun x y ↦ if Ωᶜ.Nonempty then infDist (x,γ₃ x y.1 y.2) (Ωᶜ) else 1
  have hI:IsCompact (I ×ˢ I):=isCompact_Icc.prod isCompact_Icc
  have h1f:Continuous ↿f:=(continuous_fst.prodMk hγ₃.cont).infDist.if_const _ continuous_const
  have h3f {x y}:0 < f x y:=by
    by_cases hΩ:Ωᶜ.Nonempty
    · simp_rw [f,if_pos hΩ,← hΩ_op.isClosed_compl.notMem_iff_infDist_pos hΩ,
        notMem_compl_iff,hγ₃.val_in (mem_univ _)]
    · simp_rw [f,if_neg hΩ,zero_lt_one]
  let ε₂:E→ ℝ:=fun x ↦ min (min ε₀ (ε₁ x)) (sInf (f x '' I ×ˢ I))
  have hcε₂:Continuous ε₂:=by
    have:=hI.continuous_sInf h1f; unfold ε₂; fun_prop
  have hε₂: ∀ {x},0 < ε₂ x:=fun {x} ↦
    lt_min (lt_min hε₀ (hε₁ x))
      ((hI.lt_sInf_iff_of_continuous
          ((nonempty_Icc.mpr zero_le_one).prod (nonempty_Icc.mpr zero_le_one)) (by fun_prop) _).mpr
        fun x _ ↦ h3f)
  let γ₄:= ↿γ₃
  have h0γ₄: ∀ x t s,γ₄ (x,t,s)=γ₃ x t s:=fun x t s ↦ rfl
  let C₁:Set ℝ:=Iic (5⁻¹:ℝ) ∪ Ici (4 / 5)
  have h0C₁:(0:ℝ)∈ C₁:=Or.inl (by rw [mem_Iic]; norm_num1)
  have h2C₁: ∀ (s:ℝ) (hs:fract s=0),fract ⁻¹' C₁∈ 𝓝 s:=by
    refine fun s hs ↦ fract_preimage_mem_nhds ?_ fun _ ↦ ?_
    · exact hs ▸ mem_of_superset (Iic_mem_nhds <| by norm_num) subset_union_left
    · exact mem_of_superset (Ici_mem_nhds <| by norm_num) subset_union_right
  let C:Set (E × ℝ × ℝ):=(fun x ↦ x.2.1) ⁻¹' Iic (5⁻¹:ℝ) ∪ (fun x ↦ fract x.2.2) ⁻¹' C₁
  have hC:IsClosed C:=by
    refine (isClosed_Iic.preimage continuous_snd.fst).union ?_
    refine ((isClosed_Iic.union isClosed_Ici).preimage_fract ?_).preimage continuous_snd.snd
    exact fun _ ↦ Or.inl (show (0:ℝ)≤ 5⁻¹ by norm_num)
  let U₁:Set ℝ:=Iio (4⁻¹:ℝ) ∪ Ioi (3 / 4)
  let U:Set (E × ℝ × ℝ):=(fun x ↦ x.2.1) ⁻¹' Iio (4⁻¹:ℝ) ∪ (fun x ↦ fract x.2.2) ⁻¹' U₁
  have hUC:U∈ 𝓝ˢ C:=by
    have hU:IsOpen U:=by
      refine (isOpen_Iio.preimage continuous_snd.fst).union ?_
      refine ((isOpen_Iio.union isOpen_Ioi).preimage_fract ?_).preimage continuous_snd.snd
      exact fun _ ↦ Or.inr (show (3 / 4:ℝ) < 1 by norm_num)
    apply hU.mem_nhdsSet.mpr
    refine (union_subset_union fun (x:E × ℝ × ℝ)
      (hx:x.2.1≤ 5⁻¹) ↦ lt_of_le_of_lt hx (by norm_num)) ?_
    refine union_subset_union (fun (x:E × ℝ × ℝ)
      (hx:fract x.2.2≤ 5⁻¹) ↦ lt_of_le_of_lt hx (by norm_num)) ?_
    exact fun x hx ↦ lt_of_lt_of_le (by norm_num:(3 / 4:ℝ) < 4 / 5) hx
  have h2γ₄:EqOn γ₄ (fun x ↦ b x.1) U:=by
    rintro ⟨x,t,s⟩ hxts
    simp_rw [h0γ₄,γ₃,Loop.reparam_apply]
    obtain (ht | hs):=hxts
    · exact hγ₂.to_sf.t_le_zero_eq_b x (linearReparam s) (linearReparam_nonpos (le_of_lt ht))
    · rw [← Loop.fract_eq,fract_linearReparam_eq_zero,hγ₂.base]
      exact Or.imp le_of_lt le_of_lt hs
  have h3γ₄:ContDiffOn ℝ ∞ γ₄ U:=hb.fst'.contDiffOn.congr h2γ₄
  obtain ⟨γ₅,hγ₅,hγ₅₄,hγ₅C⟩:=
    exists_smooth_and_eqOn hγ₃.cont hcε₂.fst' (fun x ↦ hε₂) hC ⟨U,hUC,h3γ₄⟩
  let γ:E→ ℝ→ Loop F:=fun x t ↦
    ⟨fun s ↦ γ₅ (x,smoothTransition t,fract s),fun s ↦ by rw [fract_add_one s]⟩
  have hγ:ContDiff ℝ ∞ ↿γ:=by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨x,t,s⟩; by_cases hs:fract s=0
    · have:(fun x ↦ γ x.1 x.2.1 x.2.2)=ᶠ[𝓝 (x,t,s)] fun x ↦ b x.1:=by
        have:
          (fun x:E × ℝ × ℝ ↦ (x.1,smoothTransition x.2.1,fract x.2.2)) ⁻¹' C∈ 𝓝 (x,t,s):=by
          simp_rw [C,preimage_union,preimage_preimage,fract_fract]
          refine mem_of_superset ?_ subset_union_right
          refine continuousAt_id.snd'.snd'.preimage_mem_nhds (h2C₁ s hs)
        filter_upwards [this] with x hx
        exact (hγ₅C hx).trans
          (h2γ₄ <| (subset_interior_iff_mem_nhdsSet.mpr hUC).trans interior_subset hx)
      exact hb.fst'.contDiffAt.congr_of_eventuallyEq this
    · exact (hγ₅.comp₃ contDiff_fst smoothTransition.contDiff.fst'.snd' <|
          contDiff_snd.snd'.sub contDiff_const).contDiffAt.congr_of_eventuallyEq
        ((EventuallyEq.rfl.prodMk <| EventuallyEq.rfl.prodMk <|
              (fract_eventuallyEq hs).comp_tendsto continuousAt_id.snd'.snd').fun_comp ↿γ₅)
  refine ⟨γ,⟨⟨?_,?_,?_,?_,hγ.continuous⟩,?_⟩,hγ,?_⟩
  · intro x t
    simp_rw [γ,fract_zero]
    rw [hγ₅C]
    · exact hγ₃.base x _
    · exact Or.inr (by rw [mem_preimage,fract_zero]; exact h0C₁)
  · intro x s
    simp_rw [γ,smoothTransition.zero_of_nonpos le_rfl]
    rw [hγ₅C]
    · exact hγ₃.t₀ x (fract s)
    · exact Or.inl (show (0:ℝ)≤ 5⁻¹ by norm_num)
  · intro x t s
    simp_rw [γ,smoothTransition_projI]
  · rintro x -
    refine hγε₁ _ _ fun s ↦ ?_
    simp_rw [← (γ₃ x 1).fract_eq s,γ,smoothTransition.one_of_one_le le_rfl]
    exact (hγ₅₄ (x,1,fract s)).trans_le ((min_le_left _ _).trans <| min_le_right _ _)
  · rintro x - t - s -; rw [← notMem_compl_iff]
    by_cases hΩ:Ωᶜ.Nonempty; swap
    · rw [not_nonempty_iff_eq_empty] at hΩ; rw [hΩ]; apply notMem_empty
    refine notMem_of_dist_lt_infDist (x:= ?_) ?_
    · exact (x,γ₃ x (smoothTransition t) (fract s))
    · rw [dist_comm,dist_prod_same_left]
      refine (hγ₅₄ (x,_,fract s)).trans_le ((min_le_right _ _).trans <| csInf_le ?_ ?_)
      · exact (isCompact_Icc.prod isCompact_Icc).bddBelow_image (by fun_prop)
      · rw [← hγ₃.projI]
        simp_rw [f,if_pos hΩ]
        apply mem_image_of_mem _ (mk_mem_prod projI_mem_Icc (unitInterval.fract_mem s))
  · refine eventually_of_mem (Filter.inter_mem hV hγ₂₁) fun x hx t s ↦ ?_
    refine (closedBall_subset_ball ?_).trans (hΩ x hx.1)
    refine (dist_triangle ..).trans_lt (add_lt_add_of_le_of_lt
      ((hγ₅₄ (x,_,fract s)).le.trans <| (min_le_left _ _).trans <| min_le_left ..) ?_)
    simp_rw [γ₃,HasUncurry.uncurry,Loop.reparam_apply,show γ₂ x=γ₁ x from hx.2]
    exact h2γ₁ x hx.1 ..
variable (g b Ω U K)
public structure NiceLoop (γ:ℝ→ E→ Loop F):Prop where
  t_le_zero: ∀ x,∀ t≤ 0,γ t x=γ 0 x
  t_ge_one: ∀ x,∀ t≥ 1,γ t x=γ 1 x
  t_zero: ∀ x s,γ 0 x s=b x
  s_zero: ∀ x t,γ t x 0=b x
  avg: ∀ x,(γ 1 x).average=g x
  mem_Ω: ∀ x t s,(x,γ t x s)∈ Ω
  smooth:ContDiff ℝ ∞ ↿γ
  rel_K: ∀ᶠ x in 𝓝ˢ K,∀ t s,γ t x s=b x
variable {g b Ω U K}
lemma exist_loops [FiniteDimensional ℝ E] (hK:IsCompact K) (hΩ_op:IsOpen Ω) (hg:ContDiff ℝ ∞ g)
    (hb:ContDiff ℝ ∞ b) (hgK: ∀ᶠ x in 𝓝ˢ (K),g x=b x)
    (hconv: ∀ x,g x∈ convexHull ℝ (connectedComponentIn (Prod.mk x ⁻¹' Ω) <| b x)):
    ∃ γ:ℝ→ E→ Loop F,NiceLoop g b Ω K γ:=by
  obtain ⟨γ₁,hγ₁,hsγ₁,h2γ₁⟩:=exist_loops_aux2 hK hΩ_op hg hb hgK hconv
  let γ₂:SmoothSurroundingFamily g:=
    ⟨hg,fun x ↦ γ₁ x 1,hsγ₁.comp₃ contDiff_fst contDiff_const contDiff_snd,fun x ↦
      hγ₁.surrounds x (mem_univ _)⟩
  classical
  let γ₃:ℝ→ E→ Loop F:=fun t x ↦ (γ₁ x t).reparam <| (γ₂.zel x).equivariantMap
  have hγ₃:ContDiff ℝ ∞ ↿γ₃:=hsγ₁.comp₃ contDiff_snd.fst contDiff_fst γ₂.reparametrize_smooth.snd'
  obtain ⟨χ,hχ,h1χ,h0χ,h2χ⟩:=
    exists_contDiff_one_nhds_of_interior hK.isClosed
      (subset_interior_iff_mem_nhdsSet.mpr <| hgK.and h2γ₁)
  simp_rw [← or_iff_not_imp_left] at h0χ
  let γ:ℝ→ E→ Loop F:=fun t x ↦ χ x • Loop.const (b x) + (1 - χ x) • γ₃ t x
  have h1γ: ∀ x,∀ t≤ 0,γ t x=γ 0 x:=by
    intro x t ht; apply Loop.ext; funext s
    simp [γ,γ₃,hγ₁.to_sf.t_le_zero _ _ ht,Loop.add_apply,Loop.smul_apply,Loop.const_apply,Loop.reparam_apply]
  have h2γ: ∀ x,∀ t≥ 1,γ t x=γ 1 x:=by
    intro x t ht; apply Loop.ext; funext s
    simp [γ,γ₃,hγ₁.to_sf.t_ge_one _ _ ht,Loop.add_apply,Loop.smul_apply,Loop.const_apply,Loop.reparam_apply]
  refine ⟨γ,h1γ,h2γ,?_,?_,?_,?_,?_,?_⟩
  · intro x t
    simp [γ,γ₃,hγ₁.t₀,Loop.add_apply,Loop.smul_apply,Loop.const_apply,Loop.reparam_apply]
  · intro x t
    simp only [γ,γ₃,Loop.add_apply,Loop.smul_apply,Loop.const_apply,Loop.reparam_apply]
    change χ x • b x + (1 - χ x) • (γ₁ x t).toFun ((γ₂.zel x).toEquiv 0)=b x
    rw [show (γ₂.zel x).toEquiv 0=0 from (γ₂.zel x).map_zero,hγ₁.base,← add_smul,add_sub_cancel,one_smul]
  · intro x
    have h1:IntervalIntegrable (χ x • Loop.const (b x):Loop F) volume 0 1:=by
      change IntervalIntegrable (fun _ ↦ χ x • b x) volume (0:ℝ) (1:ℝ)
      exact intervalIntegrable_const
    have h2:IntervalIntegrable ((1 - χ x) • γ₃ 1 x:Loop F) volume 0 1:=
      ((hγ₃.comp₃ contDiff_const contDiff_const contDiff_id).continuous.intervalIntegrable ..).smul
        _
    have h3:(γ₃ 1 x).average=g x:=γ₂.reparametrize_average x
    simp only [h1,h2,Loop.zlM,Loop.average_smul,Loop.average_const,h3,γ,γ₃]
    rcases h0χ x with (⟨hx,-⟩ | hx)
    · rw [hx,smul_add_one_sub_smul]
    · simp [hx]
  · intro x t s
    have: ∀ (P:F→ Prop) (t),(∀ t∈ I,P (γ t x s))→ P (γ t x s):=by
      intro P t hP
      rcases le_total 0 t with (h1t | h1t)
      · rcases le_total t 1 with (h2t | h2t)
        · exact hP t ⟨h1t,h2t⟩
        · rw [h2γ x t h2t]; exact hP 1 ⟨zero_le_one,le_rfl⟩
      · rw [h1γ x t h1t]; exact hP 0 ⟨le_rfl,zero_le_one⟩
    refine this (fun y ↦ (x,y)∈ Ω) t fun t _ht ↦ ?_
    rcases h0χ x with (⟨_hx,h2x⟩ | hx)
    · refine h2x t (γ₂.zel x s) ?_
      simp only [mem_closedBall,dist_prod_same_left,γ,γ₃,Loop.add_apply,Loop.smul_apply,Loop.const_apply,Loop.reparam_apply]
      rw [dist_eq_norm,dist_eq_norm]
      change ‖χ x • b x + (1 - χ x) • (γ₁ x t) ((γ₂.zel x).toFun s) - b x‖ ≤ ‖(γ₁ x t) ((γ₂.zel x).toFun s) - b x‖
      rw [show χ x • b x + (1 - χ x) • (γ₁ x t) ((γ₂.zel x).toFun s) - b x=(1 - χ x) • ((γ₁ x t) ((γ₂.zel x).toFun s) - b x) by module,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr (h2χ x).2)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [(h2χ x).1])
    · simp only [hx,zero_smul,sub_zero,one_smul,zero_add,γ]
      exact hγ₁.val_in (mem_univ _)
  · exact (hχ.fst'.snd'.smul hb.fst'.snd').add ((contDiff_const.sub hχ.fst'.snd').smul hγ₃)
  · exact h1χ.mono fun x (hx:χ x=1) ↦ by simp [γ,hx]
end
section
open scoped unitInterval Filter Topology ContDiff
open Filter Set RelLoc
open LinearMap (ker)
variable (E:Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G:Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
public structure Landscape where
  (C K₀ K₁:Set E)
  hC:IsClosed C
  hK₀:IsCompact K₀
  hK₁:IsCompact K₁
  h₀₁:K₀ ⊆ interior K₁
section ImproveStep
public structure StepLandscape extends Landscape E where
  E':Submodule ℝ E
  p:DualPair E
  hEp:E'≤ p.π.ker
variable {E}
variable (R:RelLoc E F)
namespace StepLandscape
public structure Accepts (L:StepLandscape E) (𝓕:JetSec E F):Prop where
  h_op:IsOpen R
  hK₀: ∀ᶠ x in 𝓝ˢ (L.K₀),𝓕.IsPartHolonomicAt L.E' x
  hShort: ∀ x,𝓕.IsShortAt R L.p x
  hC: ∀ᶠ x in 𝓝ˢ (L.C),𝓕.IsHolonomicAt x
public def Ω (L:StepLandscape E) (𝓕:JetSec E F):Set (E × F):=
  {p | p.2∈ 𝓕.sliceAt R L.p p.1}
public def π (L:StepLandscape E):E→L[ℝ] ℝ:=
  L.p.π
public def v (L:StepLandscape E):E:=
  L.p.v
public def K (L:StepLandscape E):Set E:=
  L.K₁ ∩ L.C
public def b (L:StepLandscape E) (𝓕:JetSec E F):E→ F:=fun x ↦ 𝓕.φ x L.v
public def g (L:StepLandscape E) (𝓕:JetSec E F):E→ F:=fun x ↦ fderiv ℝ 𝓕.f x L.v
lemma isCompact_K (L:StepLandscape E):IsCompact L.K:=
  L.hK₁.inter_right L.hC
variable {R}
lemma Accepts.open [FiniteDimensional ℝ E] {L:StepLandscape E} {𝓕:JetSec E F}
    (h:L.Accepts R 𝓕):IsOpen (L.Ω R 𝓕):=by
  set ψ:E × F→ OneJet E F:=fun p ↦ (p.1,𝓕.f p.1,L.p.update (𝓕.φ p.1) p.2)
  change IsOpen {p:E × F | ψ p∈ R}
  apply IsOpen.preimage _ h.h_op
  apply continuous_fst.prodMk (𝓕.f_diff.continuous.fst'.prodMk _)
  exact L.p.continuous_update 𝓕.φ_diff.continuous.fst' continuous_snd
lemma smooth_b (L:StepLandscape E) (𝓕:JetSec E F):ContDiff ℝ ∞ (L.b 𝓕):=
  (ContinuousLinearMap.apply ℝ F L.v).contDiff.comp 𝓕.φ_diff
lemma smooth_g (L:StepLandscape E) (𝓕:JetSec E F):ContDiff ℝ ∞ (L.g 𝓕):=
  (ContinuousLinearMap.apply ℝ F L.v).contDiff.comp (contDiff_infty_iff_fderiv.mp 𝓕.f_diff).2
lemma Accepts.rel {L:StepLandscape E} {𝓕:JetSec E F} (h:L.Accepts R 𝓕):
    ∀ᶠ x:E in 𝓝ˢ (L.K),(L.g 𝓕) x=(L.b 𝓕) x:=by
  apply (h.hC.filter_mono <| monotone_nhdsSet inter_subset_right).mono
  intro x hx
  dsimp [JetSec.IsHolonomicAt] at hx
  dsimp [StepLandscape.g,StepLandscape.b]
  rw [hx]
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
open scoped Borelize
variable (L:StepLandscape E) {𝓕:FormalSol R} (h:L.Accepts R 𝓕)
public def loop (L:StepLandscape E) {𝓕:FormalSol R} (h:L.Accepts R 𝓕):ℝ→ E→ Loop F:=
  Classical.choose <|
    (exist_loops L.isCompact_K h.open (L.smooth_g 𝓕) (L.smooth_b 𝓕):) h.rel h.hShort
lemma nice (L:StepLandscape E) {𝓕:FormalSol R} (h:L.Accepts R 𝓕):
    NiceLoop (L.g ↑𝓕) (L.b ↑𝓕) (Ω R L 𝓕) L.K (L.loop h):=
  Classical.choose_spec <|
    (exist_loops L.isCompact_K h.open (L.smooth_g 𝓕) (L.smooth_b 𝓕):) h.rel h.hShort
lemma update_zero (L:StepLandscape E) {𝓕:FormalSol R} (h:L.Accepts R 𝓕) (x:E) (s:ℝ):
    L.p.update (𝓕.φ x) ((L.loop h 0 x) s)=𝓕.φ x:=by
  rw [(L.nice h).t_zero x s]
  exact L.p.update_self _
lemma loop_smooth (L:StepLandscape E) {𝓕:FormalSol R} (h:L.Accepts R 𝓕):ContDiff ℝ ∞ ↿(L.loop h):=
  (L.nice h).smooth
lemma loop_smooth' (L:StepLandscape E) {𝓕:FormalSol R} (h:L.Accepts R 𝓕) {t:G→ ℝ}
    (ht:ContDiff ℝ ∞ t) {s:G→ ℝ} (hs:ContDiff ℝ ∞ s) {x:G→ E} (hx:ContDiff ℝ ∞ x):
    ContDiff ℝ ∞ fun g ↦ L.loop h (t g) (x g) (s g):=
  (L.loop_smooth h).comp (ht.prodMk <| hx.prodMk hs)
lemma loop_C1 (L:StepLandscape E) {𝓕:FormalSol R} (h:L.Accepts R 𝓕):
    ∀ t,ContDiff ℝ 1 ↿(L.loop h t):=fun _ ↦
  (L.loop_smooth' h contDiff_const contDiff_snd contDiff_fst).of_le (mod_cast le_top)
variable (L:StepLandscape E)
public def ρ (L:StepLandscape E):E→ ℝ:=
  (exists_contDiff_one_nhds_of_interior L.hK₀.isClosed L.h₀₁).choose
lemma ρ_smooth (L:StepLandscape E):ContDiff ℝ ∞ L.ρ:=
  (exists_contDiff_one_nhds_of_interior L.hK₀.isClosed L.h₀₁).choose_spec.1
lemma ρ_mem (L:StepLandscape E) (x:E):L.ρ x∈ I:=
  (exists_contDiff_one_nhds_of_interior L.hK₀.isClosed L.h₀₁).choose_spec.2.2.2 x
lemma ρ_le (L:StepLandscape E) (x:E): |L.ρ x| ≤ 1:=by
  obtain ⟨h,h'⟩:=L.ρ_mem x
  rw [abs_le]
  exact ⟨by linarith,h'⟩
lemma hρ₀ (L:StepLandscape E): ∀ᶠ x in 𝓝ˢ (L.K₀),L.ρ x=1:=
  (exists_contDiff_one_nhds_of_interior L.hK₀.isClosed L.h₀₁).choose_spec.2.1
lemma hρ_compl_K₁ (L:StepLandscape E) {x:E}:x ∉ L.K₁→ L.ρ x=0:=
  (exists_contDiff_one_nhds_of_interior L.hK₀.isClosed L.h₀₁).choose_spec.2.2.1 x
public def improveStep {𝓕:FormalSol R} (h:L.Accepts R 𝓕) (N:ℝ):HtpyJetSec E F where
  f t x:=𝓕.f x + (smoothStep t * L.ρ x) • corrugation L.π N (L.loop h t) x
  f_diff:=
    𝓕.f_diff.snd'.add <|
      (smoothStep.smooth.fst'.mul L.ρ_smooth.snd').smul <|
        corrugation.contDiff' _ N (L.loop_smooth h) contDiff_snd contDiff_fst
  φ t x:=
    L.p.update (𝓕.φ x) (L.loop h (smoothStep t * L.ρ x) x <| N * L.π x) +
      (smoothStep t * L.ρ x) • corrugation.remainder L.p.π N (L.loop h 1) x
  φ_diff:=by
    apply ContDiff.add
    · apply L.p.smooth_update
      · exact 𝓕.φ_diff.snd'
      apply L.loop_smooth'
      · exact smoothStep.smooth.fst'.mul L.ρ_smooth.snd'
      · apply contDiff_const.mul L.π.contDiff.snd'
      · exact contDiff_snd
    · apply ContDiff.fun_smul
      · exact smoothStep.smooth.fst'.mul L.ρ_smooth.snd'
      · exact Remainder.smooth _ _ (L.loop_smooth h) contDiff_snd contDiff_const
variable {L}
variable {𝓕:FormalSol R} (h:L.Accepts R 𝓕) (N:ℝ)
@[simp]
lemma improveStep_apply (t:ℝ) (x:E):
    L.improveStep h N t x=
      (𝓕.f x + (smoothStep t * L.ρ x) • corrugation L.π N (L.loop h t) x,
        L.p.update (𝓕.φ x) (L.loop h (smoothStep t * L.ρ x) x <| N * L.π x) +
          (smoothStep t * L.ρ x) • corrugation.remainder L.p.π N (L.loop h 1) x):=
  rfl
@[simp]
lemma improveStep_apply_f (t:ℝ) (x:E):
    (L.improveStep h N t).f x=𝓕.f x + (smoothStep t * L.ρ x) • corrugation L.π N (L.loop h t) x:=
  rfl
@[simp]
lemma improveStep_apply_φ (t:ℝ) (x:E):
    (L.improveStep h N t).φ x=
      L.p.update (𝓕.φ x) (L.loop h (smoothStep t * L.ρ x) x <| N * L.π x) +
        (smoothStep t * L.ρ x) • corrugation.remainder L.p.π N (L.loop h 1) x:=
  rfl
variable {h N} in
lemma improveStep_of_support {t:ℝ} {x:E} (H: ∀ t,x ∉ Loop.support (L.loop h t)):
    L.improveStep h N t x=𝓕 x:=by
  have: ∀ t s,L.loop h t x s=𝓕.φ x L.v:=by
    intro t s
    rw [Loop.isConst_of_not_mem_support (H t) s 0]
    apply (L.nice h).s_zero x t
  rw [improveStep_apply (L:=L) h,corrugation_eq_zero _ _ _ _ (H t),
    remainder_eq_zero _ _ (L.loop_C1 h 1) (H 1)]
  simp only [smul_zero,add_zero,this]
  erw [L.p.update_self]
  rfl
lemma improveStep_rel_t_eq_0:L.improveStep h N 0=𝓕:=by
  apply JetSec.ext <;> funext x
  · simp [improveStep_apply_f h]
  · rw [improveStep_apply_φ h]
    simp only [MulZeroClass.zero_mul,smoothStep.zero,zero_smul,
      add_zero]
    erw [L.update_zero h]
lemma improveStep_rel_compl_K₁ {x} (hx:x ∉ L.K₁) (t):L.improveStep h N t x=𝓕 x:=by
  rw [improveStep_apply h,L.hρ_compl_K₁ hx]
  simp only [MulZeroClass.mul_zero,zero_smul,add_zero]
  erw [L.update_zero h]
  rfl
lemma improveStep_rel_K: ∀ᶠ x in 𝓝ˢ (L.K),∀ t,L.improveStep h N t x=𝓕 x:=by
  have: ∀ᶠ x in 𝓝ˢ (L.K),∀ t,x ∉ Loop.support (L.loop h t):=by
    apply (L.nice h).rel_K.eventually_nhdsSet.mono
    intro x hx t
    apply Loop.not_mem_support
    apply hx.mono
    intro y hy
    exact Loop.isConst_of_eq (hy t)
  apply this.mono
  intro x hx t
  exact improveStep_of_support hx
lemma improveStep_rel_C: ∀ᶠ x in 𝓝ˢ (L.C),∀ t,L.improveStep h N t x=𝓕 x:=by
  apply Eventually.filter_mono (L.hK₁.isClosed.nhdsSet_le_sup' L.C)
  rw [eventually_sup]
  constructor
  · apply improveStep_rel_K
  · rw [eventually_principal]
    exact fun x ↦ improveStep_rel_compl_K₁ h N
lemma bu_lt {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (t:ℝ) (x:E) {v:F} {ε:ℝ}
    (hv:‖v‖ < ε):‖(smoothStep t * L.ρ x) • v‖ < ε:=
  calc
    ‖(smoothStep t * L.ρ x) • v‖ = |smoothStep t| * |L.ρ x| * ‖v‖ :=by
      rw [norm_smul,Real.norm_eq_abs,abs_mul]
    _≤ ‖v‖ :=by
      apply mul_le_of_le_one_left (norm_nonneg _)
      exact mul_le_one₀ (smoothStep.abs_le t) (abs_nonneg _) (L.ρ_le x)
    _ < ε:=hv
lemma improveStep_c0_close {ε:ℝ} (ε_pos:0 < ε):
    ∀ᶠ N in atTop,∀ x t,‖(L.improveStep h N t).f x - 𝓕.f x‖ ≤ ε:=by
  set γ:=L.loop h
  have γ_cont:Continuous ↿fun t x ↦ γ t x:=(L.nice h).smooth.continuous
  have γ_C1:ContDiff ℝ 1 ↿(γ 1):=((L.nice h).smooth.comp (contDiff_prodMk_right 1)).of_le
    (mod_cast le_top)
  apply
    ((corrugation.c0_small_on _ L.hK₁ (L.nice h).t_le_zero (L.nice h).t_ge_one γ_cont ε_pos).and <|
        remainder_c0_small_on L.π L.hK₁ γ_C1 ε_pos).mono
  · rintro N ⟨H,_⟩ x t
    by_cases hx:x∈ L.K₁
    · rw [improveStep_apply_f h]
      suffices ‖(smoothStep t * L.ρ x) • corrugation L.π N (L.loop h t) x‖ ≤ ε by simpa
      exact (bu_lt _ _ <| H _ hx t).le
    · rw [show (L.improveStep h N t).f x=𝓕.f x from
          congr_arg Prod.fst (improveStep_rel_compl_K₁ h N hx t)]
      simp [ε_pos.le]
lemma improveStep_part_hol {N:ℝ} (hN:N≠ 0):
    ∀ᶠ x in 𝓝ˢ (L.K₀),(L.improveStep h N 1).IsPartHolonomicAt (L.p.spanV ⊔ L.E') x:=by
  have γ_C1:ContDiff ℝ 1 ↿(L.loop h 1):=((L.nice h).smooth.comp (contDiff_prodMk_right 1)).of_le
    (mod_cast le_top)
  let 𝓕':JetSec E F:=
    { f:=fun x ↦ 𝓕.f x + corrugation L.π N (L.loop h 1) x
      f_diff:=𝓕.f_diff.add (corrugation.contDiff' _ _ (L.loop_smooth h) contDiff_id
        contDiff_const)
      φ:=fun x ↦
        L.p.update (𝓕.φ x) (L.loop h 1 x <| N * L.π x) +
          corrugation.remainder L.p.π N (L.loop h 1) x
      φ_diff:=by
        apply ContDiff.add
        · apply L.p.smooth_update
          · apply 𝓕.φ_diff
          apply L.loop_smooth'
          · apply contDiff_const
          · apply contDiff_const.mul L.π.contDiff
          · exact contDiff_id
        exact Remainder.smooth _ _ (L.loop_smooth h) contDiff_id contDiff_const }
  have H: ∀ᶠ x in 𝓝ˢ (L.K₀),L.improveStep h N 1 x=𝓕' x:=by
    apply L.hρ₀.mono
    intro x hx
    simp [𝓕',improveStep_apply h,hx]
  have fderiv_𝓕':=fun x ↦
    fderiv_corrugated_map N hN γ_C1 (𝓕.f_diff.of_le (mod_cast le_top)) L.p ((L.nice h).avg x)
  rw [eventually_congr (H.isPartHolonomicAt_congr (L.p.spanV ⊔ L.E'))]
  apply h.hK₀.mono
  intro x hx
  apply JetSec.IsPartHolonomicAt.sup
  · intro u hu
    rcases Submodule.mem_span_singleton.mp hu with ⟨l,rfl⟩
    rw [(fderiv ℝ 𝓕'.f x).map_smul,(𝓕'.φ x).map_smul]
    apply congr_arg
    erw [fderiv_𝓕',add_apply,L.p.update_v,add_apply,L.p.update_v]
    rfl
  · intro u hu
    have hu_ker:=L.hEp hu
    erw [fderiv_𝓕',add_apply,L.p.update_ker_pi _ _ hu_ker,
      add_apply,L.p.update_ker_pi _ _ hu_ker,hx u hu]
lemma improveStep_formalSol: ∀ᶠ N in atTop,∀ t,(L.improveStep h N t).IsFormalSol R:=by
  set γ:=L.loop h
  have γ_cont:Continuous ↿fun t x ↦ γ t x:=(L.nice h).smooth.continuous
  have γ_C1:ContDiff ℝ 1 ↿(γ 1):=((L.nice h).smooth.comp (contDiff_prodMk_right 1)).of_le
    (mod_cast le_top)
  set K:=
    (fun p:E × ℝ × ℝ ↦ (p.1,𝓕.f p.1,L.p.update (𝓕.φ p.1) (L.loop h p.2.1 p.1 p.2.2))) ''
      L.K₁ ×ˢ I ×ˢ I
  have K_cpt:IsCompact K:=by
    refine (L.hK₁.prod (isCompact_Icc.prod isCompact_Icc)).image ?_
    refine continuous_fst.prodMk (𝓕.f_diff.continuous.fst'.prodMk ?_)
    apply L.p.continuous_update 𝓕.φ_diff.continuous.fst'
    change Continuous (↿(L.loop h) ∘ fun g:E × ℝ × ℝ ↦ (g.snd.fst,g.fst,g.snd.snd))
    exact (L.loop_smooth h).continuous.comp₃ continuous_snd.fst continuous_fst continuous_snd.snd
  have K_sub:K ⊆ R:=by
    rintro _ ⟨⟨x,t,s⟩,_,rfl⟩
    exact (L.nice h).mem_Ω x t s
  obtain ⟨ε,ε_pos,hε⟩: ∃ ε,0 < ε∧Metric.thickening ε K ⊆ R:=
    K_cpt.exists_thickening_subset_open h.h_op K_sub
  apply
    ((corrugation.c0_small_on _ L.hK₁ (L.nice h).t_le_zero (L.nice h).t_ge_one γ_cont ε_pos).and <|
        remainder_c0_small_on L.π L.hK₁ γ_C1 ε_pos).mono
  · rintro N ⟨H,H'⟩ t x
    by_cases hxK₁:x∈ L.K₁
    · apply hε
      rw [Metric.mem_thickening_iff]
      refine ⟨(x,𝓕.f x,L.p.update (𝓕.φ x) <| L.loop h (smoothStep t * L.ρ x) x <| N * L.π x),
        ?_,?_⟩
      · exact ⟨⟨x,smoothStep t * L.ρ x,Int.fract (N * L.π x)⟩,
          ⟨hxK₁,unitInterval.mul_mem (smoothStep.mem t) (L.ρ_mem x),unitInterval.fract_mem _⟩,
          by simp only [Loop.fract_eq]⟩
      · simp only [improveStep_apply_f,improveStep_apply_φ]
        rw [Prod.dist_eq,max_lt_iff,Prod.dist_eq,max_lt_iff]
        refine ⟨by simpa using ε_pos,?_,?_⟩ <;> dsimp only <;> rw [dist_self_add_left]
        · exact bu_lt _ _ <| H _ hxK₁ _
        · apply bu_lt _ _ <| H' _ hxK₁
    · rw [show ((L.improveStep h N) t).f x=𝓕.f x from
          congr_arg Prod.fst <| improveStep_rel_compl_K₁ h N hxK₁ t,
        show ((L.improveStep h N) t).φ x=𝓕.φ x from
          congr_arg Prod.snd <| improveStep_rel_compl_K₁ h N hxK₁ t]
      exact 𝓕.is_sol _
end StepLandscape
end ImproveStep
section Improve
open Submodule StepLandscape
variable {E}
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {R:RelLoc E F} (h_op:IsOpen R)
  (h_ample:R.IsAmple)
variable (L:Landscape E)
variable {ε:ℝ} (ε_pos:0 < ε)
include ε_pos h_op h_ample in
lemma RelLoc.FormalSol.improve (𝓕:FormalSol R) (h_hol: ∀ᶠ x in 𝓝ˢ (L.C),𝓕.IsHolonomicAt x):
    ∃ H:HtpyJetSec E F,
      (∀ᶠ t in 𝓝ˢ (Iic 0),H t=𝓕)∧
        (∀ᶠ t in 𝓝ˢ (Ici 1),H t=H 1)∧
          (∀ᶠ x in 𝓝ˢ (L.C),∀ t,H t x=𝓕 x)∧
            (∀ x ∉ L.K₁,∀ t,H t x=𝓕 x)∧
              (∀ x t,‖(H t).f x - 𝓕.f x‖ ≤ ε)∧
                (∀ t,(H t).IsFormalSol R)∧ ∀ᶠ x in 𝓝ˢ (L.K₀),(H 1).IsHolonomicAt x:=by
  let n:=Module.finrank ℝ E
  let e:=Module.finBasis ℝ E
  let E':=e.flag
  suffices
    ∀ k:Fin (n + 1),
      ∀ δ > (0:ℝ),
        ∃ H:HtpyJetSec E F,
          (∀ᶠ t in 𝓝ˢ (Iic 0),H t=𝓕)∧
            (∀ᶠ t in 𝓝ˢ (Ici 1),H t=H 1)∧
              (∀ᶠ x in 𝓝ˢ (L.C),∀ t,H t x=𝓕 x)∧
                (∀ x ∉ L.K₁,∀ t,H t x=𝓕 x)∧
                  (∀ x t,‖(H t).f x - 𝓕.f x‖ ≤ δ)∧
                    (∀ t,(H t).IsFormalSol R)∧ ∀ᶠ x in 𝓝ˢ (L.K₀),(H 1).IsPartHolonomicAt (E' k) x by
    simpa only [show E' (Fin.last n)= ⊤ from e.flag_last,JetSec.isPartHolonomicAt_top] using
      this (Fin.last n) ε ε_pos
  intro k
  induction k using Fin.induction with
  | zero=>
    intro δ δ_pos
    use 𝓕.toJetSec.constHtpy
    simp [show E' 0= ⊥ from e.flag_zero,le_of_lt δ_pos]
  | succ k HH=>
    rintro δ δ_pos
    rcases HH (δ / 2) (half_pos δ_pos) with ⟨H,hH₀,_,hHC,hHK₁,hHc0,hH_sol,hH_hol⟩; clear HH
    let S:StepLandscape E:=
      { L with
        E':=E' k.castSucc
        p:=e.dualPair k
        hEp:=by simpa only [E',Module.Basis.dualPair] using! e.flag_le_ker_dual k }
    set H₁:FormalSol R:=(hH_sol 1).formalSol
    have h_span:E' k.succ=S.p.spanV ⊔ S.E':=e.flag_succ k
    have acc:S.Accepts R H₁:=
      { h_op
        hK₀:=hH_hol.mono (fun x hx ↦ hx)
        hShort:=fun x ↦ h_ample.isShortAt H₁ S.p x
        hC:=by
          apply h_hol.congr (FormalSol.isHolonomicAt_congr _ _ _)
          apply hHC.mono (fun x h ↦ (h 1).symm) }
    have hH₁_rel_C: ∀ᶠ x:E in 𝓝ˢ (S.C),H₁ x=𝓕 x:=hHC.mono (fun x hx ↦ hx _)
    have hH₁_K₁: ∀ x ∉ (L.K₁),H₁ x=𝓕 x:=by
      intro x hx
      apply hHK₁ x hx
    obtain ⟨N,⟨hN_close,hN_sol⟩,hNneq⟩:=
      (((improveStep_c0_close acc <| half_pos δ_pos).and (improveStep_formalSol acc)).and <|
          eventually_ne_atTop (0:ℝ)).exists
    have glue:H 1=S.improveStep acc N 0:=by
      rw [improveStep_rel_t_eq_0]
      rfl
    refine ⟨H.comp (S.improveStep acc N) glue,?_,?_,?_,?_,?_,?_,?_⟩
    · apply (H.comp_le_0 _ _).mono
      · intro t ht
        rw [ht]
        exact hH₀.self_of_nhdsSet 0 self_mem_Iic
    · apply (H.comp_ge_1 _ _).mono
      · intro t ht
        rw [ht,H.comp_1]
    ·
      apply (hHC.and <| hH₁_rel_C.and <| improveStep_rel_C acc N).mono
      rintro x ⟨hx,hx',hx''⟩ t
      by_cases ht:t≤ 1 / 2
      · simp only [ht,hx,HtpyJetSec.comp_of_le]
      · simp only [ht,hx',hx'',HtpyJetSec.comp_of_not_le,not_false_iff]
    ·
      intro x hx t
      by_cases ht:t≤ 1 / 2
      · simp only [ht,hx,hHK₁,HtpyJetSec.comp_of_le,not_false_iff]
      · simp only [ht,hx,hH₁_K₁,improveStep_rel_compl_K₁,HtpyJetSec.comp_of_not_le,
          not_false_iff,S]
    ·
      intro x t
      by_cases ht:t≤ 1 / 2
      · apply le_trans _ (half_le_self <| le_of_lt δ_pos)
        simp only [ht,hHc0,HtpyJetSec.comp_of_le]
      · simp only [ht,HtpyJetSec.comp_of_not_le,not_false_iff]
        rw [← add_halves δ]
        exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans <| add_le_add (hN_close _ _)
          (hHc0 _ _)
    ·
      intro t
      by_cases ht:t≤ 1 / 2
      · simp only [ht,hH_sol,HtpyJetSec.comp_of_le]
      · simp only [ht,hN_sol,HtpyJetSec.comp_of_not_le,not_false_iff]
    ·
      rw [h_span,HtpyJetSec.comp_1]
      apply improveStep_part_hol acc hNneq
include ε_pos h_op h_ample in
lemma RelLoc.FormalSol.improve_htpy' (𝓕:FormalSol R)
    (h_hol: ∀ᶠ x in 𝓝ˢ (L.C),𝓕.IsHolonomicAt x):
    ∃ H:HtpyFormalSol R,
      (∀ᶠ t in 𝓝ˢ (Iic 0),H t=𝓕)∧
        (∀ᶠ t in 𝓝ˢ (Ici 1),H t=H 1)∧
          (∀ᶠ x in 𝓝ˢ (L.C),∀ t,H t x=𝓕 x)∧
            (∀ x ∉ L.K₁,∀ t,H t x=𝓕 x)∧
              (∀ x t,‖(H t).f x - 𝓕.f x‖ < ε)∧ ∀ᶠ x in 𝓝ˢ (L.K₀),(H 1).IsHolonomicAt x:=by
  rcases 𝓕.improve h_op h_ample L (half_pos ε_pos) h_hol with ⟨H,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
  exact
    ⟨{ H with is_sol:=h₆ },h₁,h₂,h₃,h₄,fun x t ↦ (h₅ x t).trans_lt (half_lt_self ε_pos),h₇⟩
end Improve
end
section
open Module Submodule
variable {𝕜:Type*} [Field 𝕜] {E:Type*} [AddCommGroup E] [Module 𝕜 E] {E':Type*}
  [AddCommGroup E'] [Module 𝕜 E']
lemma one_lt_rank_of_rank_lt_rank [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 E'] {π:E→ₗ[𝕜] 𝕜}
    (hπ:LinearMap.ker π≠ ⊤) (h:finrank 𝕜 E < finrank 𝕜 E') (φ:E→ₗ[𝕜] E'):
    1 < Module.rank 𝕜 (E' ⧸ Submodule.map φ (LinearMap.ker π)):=by
  suffices 2≤ finrank 𝕜 (E' ⧸ (LinearMap.ker π).map φ) by
    rw [← finrank_eq_rank]
    exact_mod_cast this
  apply le_of_add_le_add_right
  rw [Submodule.finrank_quotient_add_finrank ((LinearMap.ker π).map φ)]
  have:=calc finrank 𝕜 ((LinearMap.ker π).map φ)
      _≤ finrank 𝕜 (LinearMap.ker π):=finrank_map_le φ (LinearMap.ker π)
      _ < finrank 𝕜 E:=Submodule.finrank_lt hπ
  linarith
end
end
namespace OAI
section
section
open Set Filter
open scoped ContDiff Topology
namespace SR.FS.HPrincipleBridge
public abbrev Plane:=Fin 2→ ℝ
public abbrev Vec:=EuclideanSpace ℝ (Fin 3)
public def localizedImmersionRel (K:Set Plane):RelLoc Plane Vec:=
  {q | q.1 ∉ K ∨ Function.Injective q.2.2}
lemma localizedImmersionRel_open {K:Set Plane} (hK:IsClosed K):
    IsOpen (localizedImmersionRel K):=
  (hK.isOpen_compl.preimage continuous_fst).union
    (ContinuousLinearMap.isOpen_injective.preimage continuous_snd.snd)
lemma localizedImmersionRel_ample (K:Set Plane):
    (localizedImmersionRel K).IsAmple:=by
  apply RelLoc.isAmple_iff.mpr
  intro q p hq
  by_cases hx:q.1∈ K
  · have hi:Function.Injective q.2.2:=hq.resolve_left (not_not.mpr hx)
    have hs:(localizedImmersionRel K).slice p q=
        ((p.π.ker).map q.2.2.toLinearMap:Set Vec)ᶜ:=by
      ext w
      simp only [RelLoc.mem_slice,localizedImmersionRel,mem_ofPred_eq,hx,not_true_eq_false,
        false_or,Set.mem_compl_iff,p.injective_update_iff hi]
      rfl
    rw [hs]
    apply AmpleSet.of_one_lt_codim
    exact one_lt_rank_of_rank_lt_rank p.ker_pi_ne_top (by simp [Plane,Vec]) q.2.2.toLinearMap
  · apply RelLoc.ample_slice_of_forall
    intro w
    exact Or.inl hx
end SR.FS.HPrincipleBridge
namespace SR.FS.HPrincipleBridge
lemma realize_relative_frame {f:Plane→ Vec} {A:Plane→ Plane→L[ℝ] Vec}
    (hf:ContDiff ℝ ∞ f) (hA:ContDiff ℝ ∞ A)
    (L:Landscape Plane) (hcover:L.K₀ ∪ L.C=Set.univ)
    (hAI: ∀ x∈ L.K₁,Function.Injective (A x))
    (hhol: ∀ᶠ x in 𝓝ˢ L.C,fderiv ℝ f x=A x)
    {ε:ℝ} (hε:0 < ε):
    ∃ g:Plane→ Vec,ContDiff ℝ ∞ g∧
      tsupport (g-f) ⊆ L.K₁∧(∀ x,‖g x-f x‖ < ε)∧
      (∀ x∈ L.K₁,Function.Injective (fderiv ℝ g x))∧
      ∀ x∈ L.C,g=ᶠ[𝓝 x] f:=by
  let S:(localizedImmersionRel L.K₁).FormalSol:=
    { f:=f,f_diff:=hf,φ:=A,φ_diff:=hA,
      is_sol:=fun x=>by
        by_cases hx:x∈ L.K₁
        · exact Or.inr (hAI x hx)
        · exact Or.inl hx }
  have hShol: ∀ᶠ x in 𝓝ˢ L.C,S.IsHolonomicAt x:=hhol
  obtain ⟨H,_hzero,_hone,hC,hout,hclose,hend⟩:=
    RelLoc.FormalSol.improve_htpy' (localizedImmersionRel_open L.hK₁.isClosed)
      (localizedImmersionRel_ample L.K₁) L hε S hShol
  let g:=(H 1).f
  have hg:ContDiff ℝ ∞ g:=(H 1).f_diff
  have houtside: ∀ x ∉ L.K₁,g x=f x:=by
    intro x hx
    exact congrArg Prod.fst (hout x hx 1)
  have hCgerm: ∀ x∈ L.C,g=ᶠ[𝓝 x] f:=by
    intro x hx
    have he: ∀ᶠ y in 𝓝 x,∀ t,H t y=S y:=
      hC.filter_mono (nhds_le_nhdsSet hx)
    filter_upwards [he] with y hy
    exact congrArg Prod.fst (hy 1)
  refine ⟨g,hg,?_,fun x=>hclose x 1,?_,hCgerm⟩
  · apply closure_minimal _ L.hK₁.isClosed
    intro x hx
    by_contra hn
    exact hx (sub_eq_zero.mpr (houtside x hn))
  · intro x hx
    have hsol:Function.Injective ((H 1).φ x):=
      (H.is_sol 1 x).resolve_left (not_not.mpr hx)
    by_cases hx0:x∈ L.K₀
    · have hh:=hend.self_of_nhdsSet x hx0
      change fderiv ℝ g x=(H 1).φ x at hh
      rwa [hh]
    · have hxC:x∈ L.C:=by
        have hxU:x∈ L.K₀ ∪ L.C:=hcover.symm ▸ Set.mem_univ x
        exact hxU.resolve_left hx0
      rw [(hCgerm x hxC).fderiv_eq,hhol.self_of_nhdsSet x hxC]
      exact hAI x hx
end SR.FS.HPrincipleBridge
end
end
section
section
open Set Filter
open scoped ContDiff Topology
namespace SR.FS.HPrincipleBridge
lemma supported_formal_immersion {f:Plane→ Vec} {A:Plane→ Plane→L[ℝ] Vec}
    (hf:ContDiff ℝ ∞ f) (hA:ContDiff ℝ ∞ A)
    {K₀ K₁:Set Plane} (hK₀:IsCompact K₀) (hK₁:IsCompact K₁)
    (h01:K₀ ⊆ interior K₁)
    (hs:tsupport (A-fderiv ℝ f) ⊆ interior K₀)
    (hAI: ∀ x∈ K₁,Function.Injective (A x)):
    ∃ g:Plane→ Vec,ContDiff ℝ ∞ g∧tsupport (g-f) ⊆ K₁∧
      (∀ x∈ K₁,Function.Injective (fderiv ℝ g x))∧
      (∀ x ∉ interior K₀,g=ᶠ[𝓝 x] f)∧
      ∀ x ∉ K₁,Function.Injective (fderiv ℝ g x)↔
        Function.Injective (fderiv ℝ f x):=by
  let L:Landscape Plane:=
    { C:=(interior K₀)ᶜ,K₀:=K₀,K₁:=K₁,
      hC:=isOpen_interior.isClosed_compl,hK₀:=hK₀,hK₁:=hK₁,h₀₁:=h01 }
  have hcover:L.K₀ ∪ L.C=univ:=by
    ext x
    simp only [L,mem_union,mem_compl_iff,mem_univ,iff_true]
    by_cases hx:x∈ K₀
    · exact Or.inl hx
    · exact Or.inr (fun h=>hx (interior_subset h))
  have hhol: ∀ᶠ x in 𝓝ˢ L.C,fderiv ℝ f x=A x:=by
    have hC:L.C ⊆ (tsupport (A-fderiv ℝ f))ᶜ:=by
      intro x hx hxs
      exact hx (hs hxs)
    have hN:(tsupport (A-fderiv ℝ f))ᶜ∈ 𝓝ˢ L.C:=
      (isClosed_tsupport _).isOpen_compl.mem_nhdsSet.mpr hC
    filter_upwards [hN] with x hx
    have hz:(A-fderiv ℝ f) x=0:=image_eq_zero_of_notMem_tsupport hx
    exact (sub_eq_zero.mp hz).symm
  obtain ⟨g,hg,hsupp,_hclose,hgI,hgC⟩:=
    realize_relative_frame hf hA L hcover hAI hhol (by norm_num:(0:ℝ)<1)
  refine ⟨g,hg,hsupp,hgI,hgC,?_⟩
  intro x hx
  have hxC:x ∉ interior K₀:=by
    intro hi
    exact hx (interior_subset (h01 (interior_subset hi)))
  rw [(hgC x hxC).fderiv_eq]
end SR.FS.HPrincipleBridge
end
end
section
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [T2Space M]
lemma surface_formal_immersion (c:OpenPartialHomeomorph M Base)
    (hcs:ContMDiffOn pM 𝓘(ℝ,Base) ∞ c c.source)
    (hci:ContMDiffOn 𝓘(ℝ,Base) pM ∞ c.symm c.target)
    {f:M→ PT 3} (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    {φ:Base→ PT 3} (hφ:ContDiff ℝ ∞ φ)
    {O:Set Base} (hO:IsOpen O) (hOt:O ⊆ c.target)
    (hmatch:EqOn φ (f ∘ c.symm) O)
    {A:Base→ Base→L[ℝ] PT 3} (hA:ContDiff ℝ ∞ A)
    {K₀ K₁:Set Base} (hK₀:IsCompact K₀) (hK₁:IsCompact K₁)
    (h01:K₀ ⊆ interior K₁) (hK₁O:K₁ ⊆ O)
    (hs:tsupport (A-fderiv ℝ φ) ⊆ interior K₀)
    (hAI: ∀ x∈ K₁,Function.Injective (A x)):
    ∃ g:M→ PT 3,ContMDiff pM 𝓘(ℝ,PT 3) ∞ g∧
      (∀ x ∉ c.symm '' K₁,g=ᶠ[𝓝 x] f)∧
      ∀ x,Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) g x)↔
        x∈ c.symm '' K₁ ∨
          Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f x):=by
  obtain ⟨F,hF,hsF,hFI,_hgC,_hreg⟩:=
    HPrincipleBridge.supported_formal_immersion hφ hA hK₀ hK₁ h01 hs hAI
  let Q:=F-φ
  have hQ:ContDiff ℝ ∞ Q:=hF.sub hφ
  have hcQ:HasCompactSupport Q:=hK₁.of_isClosed_subset (isClosed_tsupport Q) hsF
  have hsQ:tsupport Q ⊆ O:=hsF.trans hK₁O
  let g:=f+zlR c Q
  have hg:ContMDiff pM 𝓘(ℝ,PT 3) ∞ g:=
    hf.add (zUx c hcs hQ hcQ (hsQ.trans hOt))
  have hout: ∀ x ∉ c.symm '' K₁,g=ᶠ[𝓝 x] f:=by
    intro x hx
    have hn:x ∉ tsupport (zlR c Q):=by
      intro hh
      obtain ⟨z,hz,he⟩:=zJW c hcQ (hsQ.trans hOt) hh
      exact hx ⟨z,hsF hz,he⟩
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with y hy
    change f y+zlR c Q y=f y
    simp only [Pi.zero_apply] at hy
    rw [hy,add_zero]
  have hmatchG:EqOn F (g ∘ c.symm) O:=by
    intro x hx
    have hxt:=hOt hx
    change F x=f (c.symm x)+zlR c Q (c.symm x)
    rw [zDu c Q (c.map_target hxt),c.right_inv hxt]
    have he:=hmatch hx
    change φ x=f (c.symm x) at he
    change F x=f (c.symm x)+(F x-φ x)
    rw [←he]
    abel
  refine ⟨g,hg,hout,?_⟩
  intro x
  by_cases hx:x∈ c.symm '' K₁
  · obtain ⟨z,hz,rfl⟩:=hx
    have hI:=(ztM c hcs hci hg hO hOt hmatchG
      (hK₁O hz)).mp (hFI z hz)
    exact iff_of_true hI (Or.inl ⟨z,hz,rfl⟩)
  · rw [(hout x hx).mfderiv_eq]
    exact (or_iff_right hx).symm
end SR.FS
end
end

end OAI

section R3CrosscapWithFacts
variable [Fact OAI.SR.FS.R3Prop_ConnArc]
variable [Fact OAI.SR.FS.R3Prop_Strip]
variable [Fact OAI.SR.FS.R3Prop_FormalPair]

section
namespace OAI.SR.FS
open Set Filter Manifold
open scoped ContDiff Topology
open JP (Base)
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M] [T2Space M]
lemma Zwa [CompactSpace M] {f:M→ PT 3}
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (hfin:{p | ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)}.Finite)
    (hreg: ∀ x y,x≠ y→ f x=f y→ Function.Surjective (zcX f x y))
    (hsimple: ∀ p,¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)→
      ∀ q,f q=f p→ q=p)
    (hrep: ∀ p,¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)→
      ∃ (q:M) (φ:Base→ PT 3) (b:Bool) (t:ℝ),
        p∈ (chart q).source∧ContDiff ℝ ∞ φ∧
        f=ᶠ[𝓝 p] (zci φ (chart q p)) ∘ chart q∧
        zbn φ b (chart q p,t)=0∧
        Function.Bijective (fderiv ℝ (zbn φ b) (chart q p,t)))
    (p:M) (hp: ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)) :
    ∃ q:M,q≠ p∧ ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f q)∧
      Nonempty (zkm f p q) := by
  have _hcut : OAI.SR.FS.R3Prop_ConnArc := @Fact.out OAI.SR.FS.R3Prop_ConnArc _
  exact _hcut hf hfin hreg hsimple hrep p hp
end OAI.SR.FS
end

section
namespace OAI.SR.FS
open Set Filter Manifold
open scoped ContDiff Topology
open JP (Base)
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M] [T2Space M] [SigmaCompactSpace M] {f:M→ PT 3} {p q:M}
lemma Zwb (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (A:zkm f p q) :
    Nonempty (zfQ A) := by
  have _hcut : OAI.SR.FS.R3Prop_Strip := @Fact.out OAI.SR.FS.R3Prop_Strip _
  exact _hcut hf A
end OAI.SR.FS
end

section
namespace OAI.SR.FS
open Set Filter Manifold
open scoped ContDiff Topology
open JP (Base)
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold pM ∞ M] {f:M→ PT 3} {p q:M} {A:zkm f p q}
lemma zfQ.Zzk (S:zfQ A)
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f) :
    ∃ (V:Set Base) (B:Base→ Base→L[ℝ] PT 3) (K:Set Base),
      IsOpen V∧V ⊆ S.domain∧
      (∀ t∈ Icc A.arc.start A.arc.finish,zaJ t∈ V)∧
      ContDiff ℝ ∞ B∧IsCompact K∧K ⊆ V∧tsupport (B-fderiv ℝ S.model) ⊆ K∧
      (∀ x∈ V,Function.Injective (B x))∧
      ∀ x∈ V,Function.Injective (fderiv ℝ S.model x)↔
        x≠ zaJ A.arc.start∧x≠ zaJ A.arc.finish := by
  have _hcut : OAI.SR.FS.R3Prop_FormalPair := @Fact.out OAI.SR.FS.R3Prop_FormalPair _
  exact _hcut S hf
end OAI.SR.FS
end


namespace OAI
section
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open JP (Base)
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [SigmaCompactSpace M]
lemma cancel_crosscap_pair {f:M→ PT 3}
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    {p q:M} (A:zkm f p q):
    ∃ g:M→ PT 3,ContMDiff pM 𝓘(ℝ,PT 3) ∞ g∧
      (∀ x,Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) g x)↔
        x=p ∨ x=q ∨ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f x))∧
      ∀ x,¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f x)→
        x≠ p→ x≠ q→ g=ᶠ[𝓝 x] f:=by
  obtain ⟨S⟩:=Zwb hf A
  obtain ⟨V,B,K,hV,hVD,hAV,hB,hK,hKV,hBs,hBI,hregV⟩:=S.Zzk hf
  let Z:=zaJ '' Icc A.arc.start A.arc.finish
  have hZ:IsCompact Z:=isCompact_Icc.image zaJ.continuous
  have hZV:Z ⊆ V:=by rintro x ⟨t,ht,rfl⟩; exact hAV t ht
  obtain ⟨U₀,hU₀,hKU₀,hK₀,hK₀V⟩:=
    zax.zjM (hK.union hZ) hV (union_subset hKV hZV)
  obtain ⟨U₁,hU₁,hK₀U₁,hK₁,hK₁V⟩:=zax.zjM hK₀ hV hK₀V
  have hU₀i:U₀ ⊆ interior (closure U₀):=hU₀.subset_interior_iff.mpr subset_closure
  have hU₁i:U₁ ⊆ interior (closure U₁):=hU₁.subset_interior_iff.mpr subset_closure
  have h01:closure U₀ ⊆ interior (closure U₁):=hK₀U₁.trans hU₁i
  have hsup:tsupport (B-fderiv ℝ S.model) ⊆ interior (closure U₀):=
    hBs.trans ((subset_union_left.trans hKU₀).trans hU₀i)
  obtain ⟨g,hg,hout,hIg⟩:=surface_formal_immersion S.chart S.chart_smooth S.inverse_smooth hf
    S.model_smooth S.domain_open S.domain_target S.model_eq hB hK₀ hK₁ h01
    (hK₁V.trans hVD) hsup (fun x hx=>hBI x (hK₁V hx))
  have hrec: ∀ t∈ Icc A.arc.start A.arc.finish,
      S.chart.symm (zaJ t)=A.arc.curve t:=by
    intro t ht
    rw [zdN,←(S.axis t ht).2,S.chart.left_inv (S.axis t ht).1]
  have hzK:Z ⊆ closure U₁:=
    ((subset_union_right.trans hKU₀).trans subset_closure).trans (h01.trans interior_subset)
  have hpimage:p∈ S.chart.symm '' closure U₁:=by
    refine ⟨zaJ A.arc.start,hzK ⟨A.arc.start,left_mem_Icc.mpr A.arc.start_lt_finish.le,rfl⟩,?_⟩
    rw [hrec _ (left_mem_Icc.mpr A.arc.start_lt_finish.le),A.source]
  have hqimage:q∈ S.chart.symm '' closure U₁:=by
    refine ⟨zaJ A.arc.finish,hzK ⟨A.arc.finish,right_mem_Icc.mpr A.arc.start_lt_finish.le,rfl⟩,?_⟩
    rw [hrec _ (right_mem_Icc.mpr A.arc.start_lt_finish.le),A.target]
  have hbad: ∀ x∈ S.chart.symm '' closure U₁,
      ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f x)→ x=p ∨ x=q:=by
    rintro x ⟨z,hz,rfl⟩ hx
    have hzV:=hK₁V hz
    have hn: ¬ Function.Injective (fderiv ℝ S.model z):=by
      intro hi
      exact hx ((ztM S.chart S.chart_smooth S.inverse_smooth hf
        S.domain_open S.domain_target S.model_eq (hVD hzV)).mp hi)
    have he:z=zaJ A.arc.start ∨ z=zaJ A.arc.finish:=by
      have hh: ¬ (z≠ zaJ A.arc.start∧z≠ zaJ A.arc.finish):=
        fun hh=>hn ((hregV z hzV).mpr hh)
      simpa only [not_and_or,not_not] using hh
    rcases he with rfl | rfl
    · left
      rw [hrec _ (left_mem_Icc.mpr A.arc.start_lt_finish.le),A.source]
    · right
      rw [hrec _ (right_mem_Icc.mpr A.arc.start_lt_finish.le),A.target]
  refine ⟨g,hg,?_,?_⟩
  · intro x
    rw [hIg x]
    constructor
    · rintro (hx | hx)
      · by_cases hr:Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f x)
        · exact Or.inr (Or.inr hr)
        · rcases hbad x hx hr with he | he
          · exact Or.inl he
          · exact Or.inr (Or.inl he)
      · exact Or.inr (Or.inr hx)
    · rintro (rfl | rfl | hx)
      · exact Or.inl hpimage
      · exact Or.inl hqimage
      · exact Or.inr hx
  · intro x hx hxp hxq
    apply hout x
    intro hi
    exact (hbad x hi hx).elim hxp hxq
end SR.FS
end
end
section
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open JP (Base)
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
lemma clean_finite_quadratic_map {f:M→ PT 3}
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (hfin:{p | ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)}.Finite)
    (hrep:QuadraticCrosscapGerms f):
    ∃ g:M→ PT 3,ContMDiff pM 𝓘(ℝ,PT 3) ∞ g∧
      (∀ p,Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) g p)↔
        Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p))∧
      (∀ x y,x≠ y→ g x=g y→ Function.Surjective (zcX g x y))∧
      (∀ p,¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) g p)→
        ∀ q,g q=g p→ q=p)∧QuadraticCrosscapGerms g:=by
  classical
  let S:={p | ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)}
  let:Fintype S:=hfin.fintype
  obtain ⟨A,hA,hdis,hAreg⟩:=Zda hfin hrep
  let U:S→ Set M:=fun i=>interior (A i)
  have hIf: ∀ x,x ∉ ⋃ i:S,U i→
      Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f x):=by
    intro x hx
    by_contra hbad
    exact hx (mem_iUnion.mpr ⟨⟨x,hbad⟩,(hA ⟨x,hbad⟩).2⟩)
  obtain ⟨g,hg,hfg,_,hI,hreg⟩:=Zev hf A U
    (fun i=>(hA i).1.isClosed) hdis (fun _=>isOpen_interior)
    (fun _=>interior_subset) hIf S hfin hAreg zero_lt_one
  refine ⟨g,hg,hI,?_,?_,?_⟩
  · intro x y hxy heq
    exact ((zmW.mp (hreg x y hxy)) heq).2.2
  · intro p hp q heq
    by_contra hqp
    have hpf:p∈ S:=(hI p).not.mp hp
    exact ((zmW.mp (hreg q p hqp)) heq).2.1 hpf
  · intro p hp
    have hpf:p∈ S:=by exact (hI p).not.mp hp
    obtain ⟨q,φ,b,t,hpq,hφ,he,hz,hr⟩:=hrep p hpf
    obtain ⟨a,ha⟩:=hfg ⟨p,hpf⟩
    have hpa:p∈ A ⟨p,hpf⟩:=interior_subset (hA ⟨p,hpf⟩).2
    have htrans:g=ᶠ[𝓝 p] (fun x=>f x+a):=ha.filter_mono (nhds_le_nhdsSet hpa)
    refine ⟨q,(fun x=>φ x+a),b,t,hpq,hφ.add contDiff_const,?_,?_,?_⟩
    · rw [zIC]
      filter_upwards [htrans,he] with x hx hex
      change g x=zci φ (chart q p) (chart q x)+a
      rw [hx,hex]
      rfl
    · rwa [zxU]
    · rwa [zxU]
end SR.FS
end
end
section
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR.FS
open JP (Base)
variable {M:Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M] [T2Space M]
lemma cancel_finite_quadratic_pair {f:M→ PT 3}
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (hfin:{p | ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)}.Finite)
    (hrep:QuadraticCrosscapGerms f) (p:M)
    (hp: ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)):
    ∃ g:M→ PT 3,ContMDiff pM 𝓘(ℝ,PT 3) ∞ g∧
      {x | ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) g x)} ⊂
        {x | ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f x)}∧
      QuadraticCrosscapGerms g:=by
  classical
  obtain ⟨F,hF,hI,hreg,hsimple,hrepF⟩:=clean_finite_quadratic_map hf hfin hrep
  have hfinF:{x | ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) F x)}.Finite:=
    hfin.subset (fun x hx=>(hI x).not.mp hx)
  have hpF:=(hI p).not.mpr hp
  obtain ⟨q,_hqp,_hqF,⟨A⟩⟩:=Zwa hF hfinF hreg hsimple hrepF p hpF
  obtain ⟨g,hg,hIg,hgerm⟩:=cancel_crosscap_pair hF A
  have hsub:{x | ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) g x)} ⊆
      {x | ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f x)}:=by
    intro x hx
    apply (hI x).not.mp
    intro hFx
    exact hx ((hIg x).mpr (Or.inr (Or.inr hFx)))
  have hpG:Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) g p):=
    (hIg p).mpr (Or.inl rfl)
  refine ⟨g,hg,Set.ssubset_iff_subset_ne.mpr ⟨hsub,?_⟩,?_⟩
  · intro he
    have hpin:p∈ {x | ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) g x)}:=by
      rw [he]
      exact hp
    exact hpin hpG
  · intro x hx
    have hFx: ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) F x):=by
      intro hi
      exact hx ((hIg x).mpr (Or.inr (Or.inr hi)))
    have hxp:x≠ p:=fun he=>hx ((hIg x).mpr (Or.inl he))
    have hxq:x≠ q:=fun he=>hx ((hIg x).mpr (Or.inr (Or.inl he)))
    obtain ⟨c,φ,b,t,hxc,hφ,he,hz,hR⟩:=hrepF x hFx
    exact ⟨c,φ,b,t,hxc,hφ,(hgerm x hFx hxp hxq).trans he,hz,hR⟩
lemma remove_finite_quadratic_crosscaps {f:M→ PT 3}
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (hfin:{p | ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)}.Finite)
    (hrep:QuadraticCrosscapGerms f):
    ∃ g:M→ PT 3,ContMDiff pM 𝓘(ℝ,PT 3) ∞ g∧
      ∀ x,Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) g x):=by
  classical
  have h: ∀ n:ℕ,∀ f:M→ PT 3,
      ContMDiff pM 𝓘(ℝ,PT 3) ∞ f→
      {p | ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)}.Finite→
      QuadraticCrosscapGerms f→
      {p | ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f p)}.ncard=n→
      ∃ g:M→ PT 3,ContMDiff pM 𝓘(ℝ,PT 3) ∞ g∧
        ∀ x,Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) g x):=by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih=>
      intro f hf hfin hrep hn
      by_cases he:{x | ¬ Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f x)}= ∅
      · refine ⟨f,hf,?_⟩
        intro x
        by_contra hx
        have:x∈ (∅ :Set M):=by
          rw [←he]
          exact hx
        exact this.elim
      · obtain ⟨p,hp⟩:=Set.nonempty_iff_ne_empty.mpr he
        obtain ⟨g,hg,hsub,hrepG⟩:=cancel_finite_quadratic_pair hf hfin hrep p hp
        have hfinG:=hfin.subset hsub.subset
        have hlt:=Set.ncard_lt_ncard hsub hfin
        rw [hn] at hlt
        exact ih _ hlt g hg hfinG hrepG rfl
  exact h _ f hf hfin hrep rfl
end SR.FS
end
end
end OAI
end R3CrosscapWithFacts
end

section
open Bundle Manifold
open scoped ContDiff
open OMA.S_mo_78026 (Plane Space I₂ I₄)

theorem OMA.solution : OMA.R_mo_78026_R3_H1_R1.H4 := by
  intro hxmap harc hstrp hfp M _ _ _ _ _ _
  haveI : Fact OAI.SR.FS.R3Prop_ConnArc := ⟨harc⟩
  haveI : Fact OAI.SR.FS.R3Prop_Strip := ⟨hstrp⟩
  haveI : Fact OAI.SR.FS.R3Prop_FormalPair := ⟨hfp⟩
  obtain ⟨f, hf, hfin, hrep⟩ := hxmap (M := M)
  exact OAI.SR.FS.remove_finite_quadratic_crosscaps hf hfin hrep

end
