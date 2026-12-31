import OMAReductions.R_arxiv_2603_15098_R2_H4_R1_H1_R1
/-
根据 OpenAI 的 openai/math (0364b3e06d1c3b91010358658966a9ae79491f15) 中
OAI/Analysis/CircleDomains 的证明移植，合并模块，重新组织引理并适配 v4.33.1。
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
-/
noncomputable section Work
open Set Function Filter MeasureTheory
open scoped Topology
namespace OMA.S_arxiv_2603_15098
section Group
open scoped ENNReal NNReal
variable (A Z : Type) [MeasurableSpace A] [StandardBorelSpace A]
  [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
def c6 (σ : Measure Z) (K : A → FiniteMeasure Z) : ℝ≥0∞ :=
  ⨅ (h : Z → ℝ≥0∞) (_ : Measurable h)
    (_ : ∀ a, 1 ≤ ∫⁻ z, h z ∂(K a : Measure Z)), ∫⁻ z, h z ^ 2 ∂σ
def mw (A Z : Type) [MeasurableSpace A] [StandardBorelSpace A]
    [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z] : Prop :=
  ∀ (K : A → FiniteMeasure Z), Measurable K →
  ∀ (σ : Measure Z), IsFiniteMeasure σ →
  ∀ (c : ℝ≥0), 0 < c → (c : ℝ≥0∞) < c6 A Z σ K →
  ∃ (η : ProbabilityMeasure (FiniteMeasure Z)) (q : Z → ℝ≥0∞),
    Measurable q ∧
    (∀ᵐ v ∂(η : Measure (FiniteMeasure Z)), v ∈ range K) ∧
    (∀ E, MeasurableSet E →
      (∫⁻ v, (v : Measure Z) E ∂(η : Measure (FiniteMeasure Z))) = σ.withDensity q E) ∧
    (∫⁻ z, q z ^ 2 ∂σ) ≤ (c : ℝ≥0∞)⁻¹
end Group
section Group
open scoped BoundedContinuousFunction ENNReal NNReal
variable {Z : Type} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
lemma avA {S : Set (FiniteMeasure Z)}
    (hS : IsCompact S) (hne : S.Nonempty) (hz : (0 : FiniteMeasure Z) ∉ S) :
    ∃ m : ℝ≥0, 0 < m ∧ ∀ v ∈ S, m ≤ v.mass := by
  obtain ⟨v,hv,lv⟩ := hS.exists_isMinOn hne FiniteMeasure.continuous_mass.continuousOn
  refine ⟨v.mass,?_,lv⟩
  exact pos_iff_ne_zero.mpr ((FiniteMeasure.mass_nonzero_iff v).mpr (fun he => hz (he ▸ hv)))
def ks (S : Set (FiniteMeasure Z)) :
    (Z →ᵇ ℝ) →ₗ[ℝ] C(S,ℝ) where
  toFun f := ⟨fun v => ∫ z, f z ∂(v.val : Measure Z),
    (FiniteMeasure.continuous_integral_boundedContinuousFunction f).comp continuous_subtype_val⟩
  map_add' f g := by
    ext v
    exact integral_add (f.integrable (μ := (v.val : Measure Z)))
      (g.integrable (μ := (v.val : Measure Z)))
  map_smul' r f := by
    ext v
    exact integral_smul r f
lemma avr (S : Set (FiniteMeasure Z)) (r : ℝ) (v : S) :
    ks S (BoundedContinuousFunction.const Z r) v =
      r * (v.val.mass : ℝ) := by
  simp [ks,integral_const,measureReal_def,
    ← FiniteMeasure.ennreal_mass,mul_comm]
lemma aBl {S : Set (FiniteMeasure Z)}
    (hS : IsCompact S) (hne : S.Nonempty) (hz : (0 : FiniteMeasure Z) ∉ S)
    [CompactSpace S] (u : C(S,ℝ)) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ v : S,
      u v ≤ ks S (BoundedContinuousFunction.const Z r) v := by
  obtain ⟨m,hm,ik⟩ := avA hS hne hz
  have hm' : 0 < (m : ℝ) := hm
  refine ⟨‖u‖ / m,div_nonneg (norm_nonneg _) hm'.le,?_⟩
  intro v
  rw [avr]
  have hv : (m : ℝ) ≤ v.val.mass := ik v.val v.property
  calc
    u v ≤ ‖u‖ := u.apply_le_norm v
    _ = (‖u‖ / m) * m := (div_mul_cancel₀ _ hm'.ne').symm
    _ ≤ (‖u‖ / m) * (v.val.mass : ℝ) :=
      mul_le_mul_of_nonneg_left hv (div_nonneg (norm_nonneg _) hm'.le)
end Group
section Group
open scoped CompactlySupported BoundedContinuousFunction ENNReal
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {Z : Type} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  (σ : Measure Z) [IsFiniteMeasure σ] (S : Set (FiniteMeasure Z))
private def WY (u : C_c(S,ℝ)) : Set ℝ :=
  {r | ∃ f : Z →ᵇ ℝ, (∀ v : S, u v ≤ ks S f v) ∧
    ‖BoundedContinuousFunction.toLp 2 σ ℝ f‖ = r}
def lq (u : C_c(S,ℝ)) : ℝ := sInf (WY σ S u)
private lemma a3j (u : C_c(S,ℝ)) : BddBelow (WY σ S u) :=
  ⟨0,fun _ ⟨_,_,he⟩ => he ▸ norm_nonneg _⟩
end Group
section Group
open scoped CompactlySupported BoundedContinuousFunction ENNReal
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {Z : Type} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  (σ : Measure Z) [IsFiniteMeasure σ] (S : Set (FiniteMeasure Z))
variable {S}
private lemma In (hS : IsCompact S) (hne : S.Nonempty)
    (hz : (0 : FiniteMeasure Z) ∉ S) [CompactSpace S] (u : C_c(S,ℝ)) :
    (WY σ S u).Nonempty := by
  obtain ⟨r,_,hr⟩ := aBl hS hne hz u.toContinuousMap
  exact ⟨_,BoundedContinuousFunction.const Z r,hr,rfl⟩
lemma abM (hS : IsCompact S) (hne : S.Nonempty)
    (hz : (0 : FiniteMeasure Z) ∉ S) [CompactSpace S] (u : C_c(S,ℝ)) :
    0 ≤ lq σ S u :=
  le_csInf (In σ hS hne hz u)
    (fun _ ⟨_,_,he⟩ => he ▸ norm_nonneg _)
lemma a1z (hS : IsCompact S) (hne : S.Nonempty)
    (hz : (0 : FiniteMeasure Z) ∉ S) [CompactSpace S]
    (u : C_c(S,ℝ)) {a : ℝ}
    (ha : ∀ f : Z →ᵇ ℝ, (∀ v : S, u v ≤ ks S f v) →
      a ≤ ‖BoundedContinuousFunction.toLp 2 σ ℝ f‖) :
    a ≤ lq σ S u := by
  apply le_csInf (In σ hS hne hz u)
  rintro _ ⟨f,hf,rfl⟩
  exact ha f hf
lemma Kq (u : C_c(S,ℝ)) (f : Z →ᵇ ℝ)
    (hf : ∀ v : S, u v ≤ ks S f v) :
    lq σ S u ≤ ‖BoundedContinuousFunction.toLp 2 σ ℝ f‖ :=
  csInf_le (a3j σ S u) ⟨f,hf,rfl⟩
lemma avp (hS : IsCompact S) (hne : S.Nonempty)
    (hz : (0 : FiniteMeasure Z) ∉ S) [CompactSpace S]
    (u : C_c(S,ℝ)) (hu : ∀ v, u v ≤ 0) : lq σ S u = 0 := by
  apply le_antisymm _ (abM σ hS hne hz u)
  have hb := Kq σ u (0 : Z →ᵇ ℝ)
    (fun v => by simpa using hu v)
  simpa using hb
lemma abN (hS : IsCompact S) (hne : S.Nonempty)
    (hz : (0 : FiniteMeasure Z) ∉ S) [CompactSpace S]
    (r : ℝ) (hr : 0 < r) (u : C_c(S,ℝ)) :
    lq σ S (r • u) ≤ r * lq σ S u := by
  have hdiv : lq σ S (r • u) / r ≤
      lq σ S u := by
    apply le_csInf (In σ hS hne hz u)
    rintro _ ⟨f,hf,rfl⟩
    apply (div_le_iff₀ hr).mpr
    have hb := Kq σ (r • u) (r • f) (fun v => by
      simpa using mul_le_mul_of_nonneg_left (hf v) hr.le)
    simpa only [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hr,smul_eq_mul,mul_comm] using hb
  have hb := (div_le_iff₀ hr).mp hdiv
  simpa only [mul_comm] using hb
lemma avq (hS : IsCompact S) (hne : S.Nonempty)
    (hz : (0 : FiniteMeasure Z) ∉ S) [CompactSpace S]
    (r : ℝ) (hr : 0 < r) (u : C_c(S,ℝ)) :
    lq σ S (r • u) = r * lq σ S u := by
  apply le_antisymm (abN σ hS hne hz r hr u)
  have hb := abN σ hS hne hz r⁻¹ (inv_pos.mpr hr) (r • u)
  rw [inv_smul_smul₀ hr.ne'] at hb
  have hc := mul_le_mul_of_nonneg_left hb hr.le
  simpa only [← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul] using hc
lemma avn (hS : IsCompact S) (hne : S.Nonempty)
    (hz : (0 : FiniteMeasure Z) ∉ S) [CompactSpace S] (u v : C_c(S,ℝ)) :
    lq σ S (u+v) ≤
      lq σ S u + lq σ S v := by
  have hb (f g : Z →ᵇ ℝ)
      (hf : ∀ a : S, u a ≤ ks S f a)
      (hg : ∀ a : S, v a ≤ ks S g a) :
      lq σ S (u+v) ≤
        ‖BoundedContinuousFunction.toLp 2 σ ℝ f‖ + ‖BoundedContinuousFunction.toLp 2 σ ℝ g‖ := by
    have hfg := Kq σ (u+v) (f+g) (fun a => by
      simpa using add_le_add (hf a) (hg a))
    have hn := norm_add_le (BoundedContinuousFunction.toLp 2 σ ℝ f)
      (BoundedContinuousFunction.toLp 2 σ ℝ g)
    exact hfg.trans (by simpa only [map_add] using hn)
  have hu (f : Z →ᵇ ℝ) (hf : ∀ a : S, u a ≤ ks S f a) :
      lq σ S (u+v) - ‖BoundedContinuousFunction.toLp 2 σ ℝ f‖ ≤
        lq σ S v := by
    apply le_csInf (In σ hS hne hz v)
    rintro _ ⟨g,hg,rfl⟩
    linarith [hb f g hf hg]
  have hv : lq σ S (u+v) - lq σ S v ≤
      lq σ S u := by
    apply le_csInf (In σ hS hne hz u)
    rintro _ ⟨f,hf,rfl⟩
    linarith [hu f hf]
  linarith
end Group
section Group
open scoped CompactlySupported
lemma aED
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ)
    (h1 : Λ ⟨1,HasCompactSupport.of_compactSpace (1 : C(X,ℝ))⟩ = 1) :
    ∃ P : ProbabilityMeasure X, ∀ f : C_c(X,ℝ), ∫ x, f x ∂(P : Measure X) = Λ f := by
  let μ := RealRMK.rieszMeasure Λ
  have hm : μ univ = 1 := by
    apply (ENNReal.toReal_eq_one_iff _).mp
    have hi := RealRMK.integral_rieszMeasure Λ
      (⟨1,HasCompactSupport.of_compactSpace (1 : C(X,ℝ))⟩ : C_c(X,ℝ))
    rw [h1] at hi
    change (∫ _x : X, (1 : ℝ) ∂μ) = 1 at hi
    simpa only [integral_const, smul_eq_mul, mul_one, measureReal_def] using hi
  let : IsProbabilityMeasure μ := ⟨hm⟩
  exact ⟨⟨μ,inferInstance⟩,RealRMK.integral_rieszMeasure Λ⟩
lemma aEE
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [m : MeasurableSpace X] (hm : m ≤ borel X)
    (Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ)
    (h1 : Λ ⟨1,HasCompactSupport.of_compactSpace (1 : C(X,ℝ))⟩ = 1) :
    ∃ P : ProbabilityMeasure X, ∀ f : C_c(X,ℝ), Measurable f →
      (∫ x, f x ∂(P : Measure X)) = Λ f := by
  have hex : ∃ μ : @Measure X (borel X), μ univ = 1 ∧
      ∀ f : C_c(X,ℝ), (∫ x, f x ∂μ) = Λ f := by
    let : MeasurableSpace X := borel X
    let : BorelSpace X := ⟨rfl⟩
    obtain ⟨P,hP⟩ := aED Λ h1
    exact ⟨(P : Measure X),measure_univ,hP⟩
  obtain ⟨μ,hμ,hint⟩ := hex
  let ν : Measure X := μ.trim hm
  have hn : ν univ = 1 := by
    change μ.trim hm univ = 1
    rw [trim_measurableSet_eq hm MeasurableSet.univ]
    exact hμ
  let : IsProbabilityMeasure ν := ⟨hn⟩
  refine ⟨⟨ν,inferInstance⟩,?_⟩
  intro f hf
  change (∫ x, f x ∂μ.trim hm) = Λ f
  rw [← integral_trim hm hf.stronglyMeasurable]
  exact hint f
lemma aBt
    {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (p : C_c(X, ℝ) → ℝ)
    (phom : ∀ c : ℝ, 0 < c → ∀ f, p (c • f) = c * p f)
    (padd : ∀ f g, p (f+g) ≤ p f + p g)
    (pneg : ∀ f, (∀ x, 0 ≤ f x) → p (-f) = 0)
    (c : ℝ)
    (pconst : ∀ r : ℝ, r*c ≤ p
      (r • (⟨1,HasCompactSupport.of_compactSpace (1 : C(X,ℝ))⟩ : C_c(X,ℝ)))) :
    ∃ Λ : C_c(X,ℝ) →ₚ[ℝ] ℝ,
      Λ ⟨1,HasCompactSupport.of_compactSpace (1 : C(X,ℝ))⟩ = c ∧
      ∀ f, Λ f ≤ p f := by
  classical
  let oneX : C_c(X,ℝ) := ⟨1,HasCompactSupport.of_compactSpace (1 : C(X,ℝ))⟩
  let V : Submodule ℝ C_c(X,ℝ) := Submodule.span ℝ {oneX}
  let x₀ : X := Classical.choice inferInstance
  let ev : C_c(X,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => f x₀
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let l : V →ₗ[ℝ] ℝ := c • (ev.comp V.subtype)
  have hl (f : V) : l f ≤ p f := by
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp f.property
    change c * ev f.val ≤ p f.val
    rw [← hr]
    simpa [ev,oneX,mul_comm] using pconst r
  obtain ⟨L,hL,hLp⟩ := exists_extension_of_le_sublinear
    (⟨V,l⟩ : C_c(X,ℝ) →ₗ.[ℝ] ℝ) p phom padd hl
  have a0 (f : C_c(X,ℝ)) (hf : 0 ≤ f) : 0 ≤ L f := by
    have hn := hLp (-f)
    rw [pneg f (fun x => hf x),map_neg] at hn
    linarith
  refine ⟨PositiveLinearMap.mk₀ L a0,?_,hLp⟩
  have he := hL (⟨oneX,Submodule.mem_span_singleton_self oneX⟩ : V)
  change L oneX = c
  simpa [l,ev,oneX] using he
end Group
section Group
open scoped ENNReal
variable {A B Z : Type} [MeasurableSpace Z]
lemma wC (σ : Measure Z) (K : A → FiniteMeasure Z)
    {h : Z → ℝ≥0∞} (hh : Measurable h)
    (ha : ∀ a, 1 ≤ ∫⁻ z, h z ∂(K a : Measure Z)) :
    c6 A Z σ K ≤ ∫⁻ z, h z ^ 2 ∂σ :=
  iInf_le_of_le h (iInf_le_of_le hh (iInf_le_of_le ha le_rfl))
lemma adx (σ : Measure Z) (K : A → FiniteMeasure Z)
    {ε : ℝ≥0∞} (hε : c6 A Z σ K < ε) :
    ∃ h : Z → ℝ≥0∞, Measurable h ∧
      (∀ a, 1 ≤ ∫⁻ z, h z ∂(K a : Measure Z)) ∧ (∫⁻ z, h z ^ 2 ∂σ) < ε := by
  simpa only [c6,iInf_lt_iff,exists_prop] using hε
lemma Xt (σ : Measure Z) (K : A → FiniteMeasure Z) :
    c6 A Z σ K = 0 ↔
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ h : Z → ℝ≥0∞, Measurable h ∧
        (∀ a, 1 ≤ ∫⁻ z, h z ∂(K a : Measure Z)) ∧ (∫⁻ z, h z ^ 2 ∂σ) < ε := by
  constructor
  · intro hm ε hε
    exact adx σ K (hm ▸ hε)
  · intro he
    by_contra hm
    obtain ⟨h,hh,ha,bh⟩ := he (c6 A Z σ K) (pos_iff_ne_zero.mpr hm)
    exact (not_lt_of_ge (wC σ K hh ha)) bh
lemma DN (σ : Measure Z)
    (K : A → FiniteMeasure Z) (L : B → FiniteMeasure Z) (hKL : range K ⊆ range L) :
    c6 A Z σ K ≤ c6 B Z σ L := by
  apply le_iInf
  intro h
  apply le_iInf
  intro hh
  apply le_iInf
  intro ha
  apply wC σ K hh
  intro a
  obtain ⟨b,hb⟩ := hKL (mem_range_self a)
  simpa only [hb] using ha b
lemma Xs (σ : Measure Z)
    (K : A → FiniteMeasure Z) (L : B → FiniteMeasure Z) (hKL : range K = range L) :
    c6 A Z σ K = c6 B Z σ L :=
  le_antisymm (DN σ K L hKL.subset)
    (DN σ L K hKL.symm.subset)
lemma alz
    (σ : Measure Z) (K : A → FiniteMeasure Z) {N : Set Z}
    (hN : MeasurableSet N) (VT : σ N = 0) (hK : ∀ a, (K a : Measure Z) N ≠ 0) :
    c6 A Z σ K = 0 := by
  let h : Z → ℝ≥0∞ := N.indicator (fun _ => ∞)
  have hh : Measurable h := measurable_const.indicator hN
  have ha (a : A) : 1 ≤ ∫⁻ z, h z ∂(K a : Measure Z) := by
    rw [lintegral_indicator hN]
    simp [lintegral_const, hK a]
  have he : ∫⁻ z, h z ^ 2 ∂σ = 0 := by
    have hp : (fun z => h z ^ 2) = h := by
      funext z
      by_cases hz : z ∈ N <;> simp [h,hz]
    rw [hp,lintegral_indicator hN]
    simp [lintegral_const,VT]
  exact le_antisymm (he ▸ wC σ K hh ha) bot_le
end Group
section Group
open scoped BoundedContinuousFunction ENNReal
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {Z : Type} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (σ : Measure Z) [IsFiniteMeasure σ]
lemma ate (f : Z →ᵇ ℝ) :
    (∫ z, f z ^ 2 ∂σ) = ‖BoundedContinuousFunction.toLp 2 σ ℝ f‖ ^ 2 := by
  let F : Lp ℝ 2 σ := BoundedContinuousFunction.toLp 2 σ ℝ f
  have he : F =ᵐ[σ] f := BoundedContinuousFunction.coeFn_toLp 2 σ ℝ f
  calc
    (∫ z, f z ^ 2 ∂σ) = ∫ z, (F z)^2 ∂σ := by
      apply integral_congr_ae
      filter_upwards [he] with z hz
      rw [hz]
    _ = inner ℝ F F := by
      rw [L2.inner_def]
      simp only [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
    _ = ‖F‖^2 := real_inner_self_eq_norm_sq _
lemma a45 {A : Type}
    (K : A → FiniteMeasure Z) (f : Z →ᵇ ℝ)
    (ha : ∀ a, 1 ≤ ∫ z, f z ∂(K a : Measure Z)) :
    c6 A Z σ K ≤
      ENNReal.ofReal (‖BoundedContinuousFunction.toLp 2 σ ℝ f‖ ^ 2) := by
  let h : Z → ℝ≥0∞ := fun z => ENNReal.ofReal |f z|
  have hh : Measurable h := by
    simpa only [Real.norm_eq_abs] using f.continuous.norm.measurable.ennreal_ofReal
  have hb (a : A) : 1 ≤ ∫⁻ z, h z ∂(K a : Measure Z) := by
    have hfi : Integrable f (K a : Measure Z) := f.integrable (μ := (K a : Measure Z))
    have hn : Integrable (fun z => |f z|) (K a : Measure Z) := by
      simpa only [Real.norm_eq_abs] using hfi.norm
    have hi : 1 ≤ ∫ z, |f z| ∂(K a : Measure Z) :=
      (ha a).trans (integral_mono hfi hn (fun z => le_abs_self (f z)))
    rw [← ofReal_integral_eq_lintegral_ofReal hn (Eventually.of_forall (fun z => abs_nonneg (f z)))]
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hi
  have he : (∫⁻ z, h z ^ 2 ∂σ) =
      ENNReal.ofReal (‖BoundedContinuousFunction.toLp 2 σ ℝ f‖ ^ 2) := by
    have hsq : (fun z => h z^2) = fun z => ENNReal.ofReal (f z^2) := by
      funext z
      simp only [h,← ENNReal.ofReal_pow (abs_nonneg _) 2,sq_abs]
    rw [hsq,← ofReal_integral_eq_lintegral_ofReal]
    · rw [ate σ f]
    · convert (postTransparency := .instances) (f*f).integrable (μ := σ) using 1
      ext z
      simp only [pow_two,BoundedContinuousFunction.mul_apply]
    · exact Eventually.of_forall (fun z => sq_nonneg (f z))
  exact he ▸ wC σ K hh hb
end Group
section Group
open TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction
lemma a4Q
    {X Z : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] [HasOuterApproxClosed Z]
    {F : X → FiniteMeasure Z} (hF : Continuous F) :
    Measurable (fun x => (F x : Measure Z)) := by
  apply Measurable.measure_of_isPiSystem
    (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed
  · intro S hS
    apply measurable_of_tendsto_metrizable
      (fun n => ((FiniteMeasure.continuous_lintegral_boundedContinuousFunction
        (hS.apprSeq n)).comp hF).measurable)
    apply tendsto_pi_nhds.mpr
    intro x
    exact HasOuterApproxClosed.tendsto_lintegral_apprSeq hS (F x : Measure Z)
  · simpa only [← FiniteMeasure.ennreal_mass,Function.comp_def] using
      (ENNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp hF)).measurable
lemma abS
    {Z : Type} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [HasOuterApproxClosed Z] (S : Set (FiniteMeasure Z)) :
    (inferInstance : MeasurableSpace S) ≤ borel S := by
  have h : @Measurable S (Measure Z) (borel S) inferInstance
      (fun v => (v.val : Measure Z)) := by
    let : MeasurableSpace S := borel S
    let : BorelSpace S := ⟨rfl⟩
    exact a4Q continuous_subtype_val
  change ((inferInstance : MeasurableSpace (Measure Z)).comap
    (fun v : FiniteMeasure Z => (v : Measure Z))).comap
      (fun v : S => v.val) ≤ borel S
  simpa only [MeasurableSpace.comap_comp,Function.comp_def] using h.comap_le
lemma Nv
    {Z : Type} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (f : Z →ᵇ ℝ) : Measurable (fun v : FiniteMeasure Z => ∫ z, f z ∂(v : Measure Z)) := by
  have hv : Measurable (fun v : FiniteMeasure Z => (v : Measure Z)) := measurable_subtype_coe
  have hp := ((Measure.measurable_lintegral f.nnrealPart.measurable_coe_ennreal_comp).comp
    hv).ennreal_toReal
  have hn := ((Measure.measurable_lintegral (-f).nnrealPart.measurable_coe_ennreal_comp).comp
    hv).ennreal_toReal
  convert (postTransparency := .instances) hp.sub hn using 1
  funext v
  rw [BoundedContinuousFunction.integral_eq_integral_nnrealPart_sub]
  simp only [Pi.sub_apply,Function.comp_def]
  rw [BoundedContinuousFunction.toReal_lintegral_coe_eq_integral,
    BoundedContinuousFunction.toReal_lintegral_coe_eq_integral]
end Group
section Group
open scoped CompactlySupported BoundedContinuousFunction ENNReal
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {Z : Type} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (σ : Measure Z) [IsFiniteMeasure σ] {S : Set (FiniteMeasure Z)}
lemma avo
    (hS : IsCompact S) (hne : S.Nonempty) (hz : (0 : FiniteMeasure Z) ∉ S)
    [CompactSpace S] (c : ℝ) (hc : 0 < c)
    (eY : ENNReal.ofReal (c^2) < c6 S Z σ (fun v => v.val))
    (r : ℝ) : r*c ≤ lq σ S
      (r • (⟨1,HasCompactSupport.of_compactSpace (1 : C(S,ℝ))⟩ : C_c(S,ℝ))) := by
  by_cases hr : r ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hr hc.le).trans
      (abM σ hS hne hz _)
  have hr : 0 < r := lt_of_not_ge hr
  apply a1z σ hS hne hz
  intro f hf
  let g : Z →ᵇ ℝ := r⁻¹ • f
  have ha (v : S) : 1 ≤ ∫ z, g z ∂(v.val : Measure Z) := by
    have hv : r ≤ ∫ z, f z ∂(v.val : Measure Z) := by
      simpa [ks] using hf v
    have hb := mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hr.le)
    simpa [g,BoundedContinuousFunction.smul_apply,integral_const_mul,
      inv_mul_cancel₀ hr.ne'] using hb
  have hb := a45 σ (fun v : S => v.val) g ha
  have hsq : c^2 < ‖BoundedContinuousFunction.toLp 2 σ ℝ g‖^2 :=
    (ENNReal.ofReal_lt_ofReal_iff'.mp (eY.trans_le hb)).1
  have kM : c < ‖BoundedContinuousFunction.toLp 2 σ ℝ g‖ := by
    nlinarith [norm_nonneg (BoundedContinuousFunction.toLp 2 σ ℝ g)]
  have bu : ‖BoundedContinuousFunction.toLp 2 σ ℝ g‖ =
      r⁻¹ * ‖BoundedContinuousFunction.toLp 2 σ ℝ f‖ := by
    simp only [g,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
  rw [bu] at kM
  have hmul := mul_lt_mul_of_pos_left kM hr
  have aQZ : r*c < ‖BoundedContinuousFunction.toLp 2 σ ℝ f‖ := by
    simpa only [← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul] using hmul
  exact aQZ.le
lemma aBn
    (hS : IsCompact S) (hne : S.Nonempty) (hz : (0 : FiniteMeasure Z) ∉ S)
    [CompactSpace S] (c : ℝ) (hc : 0 < c)
    (eY : ENNReal.ofReal (c^2) < c6 S Z σ (fun v => v.val)) :
    ∃ Λ : C_c(S,ℝ) →ₚ[ℝ] ℝ,
      Λ ⟨1,HasCompactSupport.of_compactSpace (1 : C(S,ℝ))⟩ = c ∧
      ∀ u, Λ u ≤ lq σ S u := by
  let : Nonempty S := hne.to_subtype
  apply aBt
    (lq σ S)
  · exact fun r hr u => avq σ hS hne hz r hr u
  · exact avn σ hS hne hz
  · intro u hu
    exact avp σ hS hne hz (-u) (fun v => by
      simpa using neg_nonpos.mpr (hu v))
  · exact avo σ hS hne hz c hc eY
lemma adN [PolishSpace Z]
    (hS : IsCompact S) (hne : S.Nonempty) (hz : (0 : FiniteMeasure Z) ∉ S)
    [CompactSpace S] (c : ℝ) (hc : 0 < c)
    (eY : ENNReal.ofReal (c^2) < c6 S Z σ (fun v => v.val)) :
    ∃ P : ProbabilityMeasure S, ∀ f : Z →ᵇ ℝ,
      c * (∫ v : S, (∫ z, f z ∂(v.val : Measure Z)) ∂(P : Measure S)) ≤
        ‖BoundedContinuousFunction.toLp 2 σ ℝ f‖ := by
  obtain ⟨Λ,aVZ,hΛ⟩ := aBn σ hS hne hz c hc eY
  let L : C_c(S,ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ (c⁻¹ • Λ.toLinearMap)
    (fun u hu => mul_nonneg (inv_nonneg.mpr hc.le) (Λ.map_nonneg hu))
  have hL1 : L ⟨1,HasCompactSupport.of_compactSpace (1 : C(S,ℝ))⟩ = 1 := by
    change c⁻¹ * Λ _ = 1
    rw [aVZ,inv_mul_cancel₀ hc.ne']
  obtain ⟨P,hP⟩ := aEE
    (abS S) L hL1
  refine ⟨P,?_⟩
  intro f
  let u : C_c(S,ℝ) := ⟨ks S f,
    HasCompactSupport.of_compactSpace (ks S f)⟩
  have hi : c * (∫ v : S, u v ∂(P : Measure S)) = Λ u := by
    rw [hP u ((Nv f).comp measurable_subtype_coe)]
    change c * (c⁻¹ * Λ u) = Λ u
    rw [← mul_assoc,mul_inv_cancel₀ hc.ne',one_mul]
  have hb := (hΛ u).trans (Kq σ u f (fun _ => le_rfl))
  rw [← hi] at hb
  exact hb
end Group
section Group
open TopologicalSpace Topology
open scoped NNReal BoundedContinuousFunction
set_option maxHeartbeats 480000 in
lemma Q2
    (Z : Type) [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] :
    ∃ e : FiniteMeasure Z → (ℕ → ℝ≥0), Continuous e ∧ Measurable e ∧ Injective e := by
  let : MetricSpace Z := metrizableSpaceMetric Z
  obtain ⟨f,hf⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := Z)
  have hfm : MeasurableEmbedding f := hf.continuous.measurableEmbedding hf.injective
  let X := ℕ → unitInterval
  let : SeparableSpace (X →ᵇ ℝ≥0) :=
    (ContinuousMap.isometryEquivBoundedOfCompact X ℝ≥0).surjective.denseRange.separableSpace
      (ContinuousMap.isometryEquivBoundedOfCompact X ℝ≥0).continuous
  obtain ⟨b,hb⟩ := exists_dense_seq (X →ᵇ ℝ≥0)
  let e : FiniteMeasure Z → (ℕ → ℝ≥0) :=
    fun v n => (v.map f).testAgainstNN (b n)
  have hec : Continuous e := continuous_pi (fun n =>
    (FiniteMeasure.continuous_testAgainstNN_eval (b n)).comp
      (FiniteMeasure.continuous_map hf.continuous))
  have hem : Measurable e := by
    apply measurable_pi_iff.mpr
    intro n
    have hm : Measurable (fun v : FiniteMeasure Z =>
        (v.map f : Measure X)) :=
      (Measure.measurable_map f hfm.measurable).comp measurable_subtype_coe
    exact (Measure.measurable_lintegral
      ((ENNReal.continuous_coe.comp (b n).continuous).measurable)).ennreal_toNNReal.comp hm
  refine ⟨e,hec,hem,?_⟩
  intro v w heq
  have hm : v.map f = w.map f := by
    apply FiniteMeasure.injective_toWeakDualBCNN
    apply DFunLike.ext
    intro g
    exact hb.induction_on g
      (isClosed_eq (v.map f).testAgainstNN_lipschitz.continuous
        (w.map f).testAgainstNN_lipschitz.continuous)
      (fun n => congrFun heq n)
  apply FiniteMeasure.toMeasure_injective
  exact hfm.map_injective (congrArg FiniteMeasure.toMeasure hm)
lemma P3
    {Z : Type} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {S : Set (FiniteMeasure Z)}
    (hS : IsCompact S) : MeasurableSet S := by
  obtain ⟨e,hec,hem,hei⟩ := Q2 Z
  have au : IsClosed (e '' S) := (hS.image hec).isClosed
  convert (postTransparency := .instances) hem au.measurableSet using 1
  exact (preimage_image_eq S hei).symm
lemma abR
    {Z : Type} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {S : Set (FiniteMeasure Z)}
    (hS : IsCompact S) : BorelSpace S := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  obtain ⟨e,hec,hem,hei⟩ := Q2 Z
  have he : IsClosedEmbedding (fun v : S => e v.val) :=
    (hec.comp continuous_subtype_val).isClosedEmbedding (hei.comp Subtype.val_injective)
  have hm : Measurable (fun v : S => e v.val) := hem.comp measurable_subtype_coe
  refine ⟨le_antisymm (abS S) ?_⟩
  rw [he.isEmbedding.eq_induced,borel_comap,← BorelSpace.measurable_eq]
  exact hm.comap_le
lemma P4
    {Z : Type} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {S : Set (FiniteMeasure Z)}
    (hS : IsCompact S) : PolishSpace S := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  obtain ⟨e,hec,_,hei⟩ := Q2 Z
  have he : IsClosedEmbedding (fun v : S => e v.val) :=
    (hec.comp continuous_subtype_val).isClosedEmbedding (hei.comp Subtype.val_injective)
  exact he.polishSpace
end Group
section Group
open scoped ENNReal
lemma a0g
    {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [HasOuterApproxClosed X] {F : Set X} (hF : IsClosed F) :
    IsClosed {P : ProbabilityMeasure X | ∀ᵐ x ∂(P : Measure X), x ∈ F} := by
  have hsc : UpperSemicontinuous (fun P : ProbabilityMeasure X => (P : Measure X) F) :=
    upperSemicontinuous_iff_limsup_le.mpr (fun P =>
      ProbabilityMeasure.limsup_measure_closed_le_of_tendsto tendsto_id hF)
  have he : {P : ProbabilityMeasure X | ∀ᵐ x ∂(P : Measure X), x ∈ F} =
      {P : ProbabilityMeasure X | (1 : ℝ≥0∞) ≤ (P : Measure X) F} := by
    ext P
    change (∀ᵐ x ∂(P : Measure X), x ∈ F) ↔ (1 : ℝ≥0∞) ≤ (P : Measure X) F
    constructor
    · intro h
      have heq : F =ᵐ[(P : Measure X)] univ := h.mono (fun x hx => propext ⟨fun _ => mem_univ x, fun _ => hx⟩)
      rw [measure_congr heq,measure_univ]
    · intro h
      have hm : (P : Measure X) F = 1 := le_antisymm ((measure_mono (subset_univ F)).trans_eq measure_univ) h
      have hc : (P : Measure X) Fᶜ = 0 := by
        rw [measure_compl hF.measurableSet (measure_ne_top _ _),hm,measure_univ,tsub_self]
      apply ae_iff.mpr
      change (P : Measure X) Fᶜ = 0
      exact hc
  rw [he]
  exact hsc.isClosed_preimage 1
lemma bbh
    {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [HasOuterApproxClosed X] {P : ℕ → ProbabilityMeasure X} {Q : ProbabilityMeasure X}
    (br : Tendsto P atTop (𝓝 Q)) {F : Set X} (hF : IsClosed F)
    (gJ : ∀ᶠ n in atTop, ∀ᵐ x ∂(P n : Measure X), x ∈ F) :
    ∀ᵐ x ∂(Q : Measure X), x ∈ F :=
  (a0g hF).mem_of_tendsto br gJ
end Group
section Group
open TopologicalSpace
open scoped ENNReal BoundedContinuousFunction
set_option maxHeartbeats 480000 in
lemma aDI
    {Z : Type} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (σ : Measure Z) [IsFiniteMeasure σ]
    (T : ℕ → Set (FiniteMeasure Z)) (hT : ∀ n, IsCompact (T n))
    (hne : ∀ n, (T n).Nonempty) (cV : Antitone T)
    (hz : (0 : FiniteMeasure Z) ∉ T 0) {c : ℝ} (hc : 0 < c)
    (hm : ∀ n, ENNReal.ofReal (c^2) < c6 (T n) Z σ (fun v => v.val)) :
    ∃ P : ProbabilityMeasure (T 0),
      (∀ᵐ v ∂(P : Measure (T 0)), v.val ∈ ⋂ n, T n) ∧
      ∀ f : Z →ᵇ ℝ,
        c * (∫ v : T 0, (∫ z, f z ∂(v.val : Measure Z)) ∂(P : Measure (T 0))) ≤
          ‖BoundedContinuousFunction.toLp 2 σ ℝ f‖ := by
  classical
  let : CompactSpace (T 0) := isCompact_iff_compactSpace.mp (hT 0)
  let : BorelSpace (T 0) := abR (hT 0)
  let : PolishSpace (T 0) := P4 (hT 0)
  let : PolishSpace (ProbabilityMeasure (T 0)) := Ks (T 0)
  have hex (n : ℕ) : ∃ P : ProbabilityMeasure (T n), ∀ f : Z →ᵇ ℝ,
      c * (∫ v : T n, (∫ z, f z ∂(v.val : Measure Z)) ∂(P : Measure (T n))) ≤
        ‖BoundedContinuousFunction.toLp 2 σ ℝ f‖ := by
    let : CompactSpace (T n) := isCompact_iff_compactSpace.mp (hT n)
    exact adN σ (hT n) (hne n)
      (fun h => hz (cV (Nat.zero_le n) h)) c hc (hm n)
  choose P hP using hex
  let j (n : ℕ) : T n → T 0 := fun v => ⟨v.val,cV (Nat.zero_le n) v.property⟩
  have hjm (n : ℕ) : Measurable (j n) := by
    exact (show Measurable (fun v : T n => v.val) from measurable_subtype_coe).subtype_mk
  let Q (n : ℕ) : ProbabilityMeasure (T 0) := (P n).map (hjm n).aemeasurable
  obtain ⟨L,ρ,hρ,br⟩ := SeqCompactSpace.tendsto_subseq Q
  refine ⟨L,?_,?_⟩
  · have hs (n : ℕ) : ∀ᵐ v ∂(L : Measure (T 0)), v.val ∈ T n := by
      have hF : IsClosed {v : T 0 | v.val ∈ T n} :=
        (hT n).isClosed.preimage continuous_subtype_val
      apply bbh br hF
      filter_upwards [hρ.tendsto_atTop.eventually (eventually_ge_atTop n)] with k hk
      change ∀ᵐ v ∂(P (ρ k) : Measure (T (ρ k))).map (j (ρ k)), v.val ∈ T n
      apply (ae_map_iff (hjm (ρ k)).aemeasurable hF.measurableSet).mpr
      exact Eventually.of_forall (fun v => cV hk v.property)
    filter_upwards [ae_all_iff.mpr hs] with v hv
    exact mem_iInter.mpr hv
  · intro f
    have ht : Tendsto (fun k => ∫ v : T 0, ks (T 0) f v
        ∂(Q (ρ k) : Measure (T 0))) atTop
        (𝓝 (∫ v : T 0, ks (T 0) f v ∂(L : Measure (T 0)))) :=
      (ProbabilityMeasure.continuous_integral_continuousMap
        (ks (T 0) f)).continuousAt.tendsto.comp br
    apply le_of_tendsto (ht.const_mul c)
    apply Eventually.of_forall
    intro k
    change c * (∫ v : T 0, ks (T 0) f v
      ∂(P (ρ k) : Measure (T (ρ k))).map (j (ρ k))) ≤ _
    rw [integral_map (hjm (ρ k)).aemeasurable
      (ks (T 0) f).continuous.measurable.aestronglyMeasurable]
    exact hP (ρ k) f
end Group
section Group
open scoped BoundedContinuousFunction ENNReal
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
set_option maxHeartbeats 480000 in
lemma adv
    {Z : Type} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (σ : Measure Z) [IsFiniteMeasure σ]
    (F : (Z →ᵇ ℝ) →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ f, F f ≤ C * ‖BoundedContinuousFunction.toLp 2 σ ℝ f‖) :
    ∃ g : Lp ℝ 2 σ, ‖g‖ ≤ C ∧
      ∀ f : Z →ᵇ ℝ, (∫ z, g z * f z ∂σ) = F f := by
  let Q : (Z →ᵇ ℝ) →ₗ[ℝ] Lp ℝ 2 σ :=
    (BoundedContinuousFunction.toLp 2 σ ℝ).toLinearMap
  have hbound (f : Z →ᵇ ℝ) : ‖F f‖ ≤ C * ‖Q f‖ := by
    rw [Real.norm_eq_abs,abs_le]
    refine ⟨?_,hF f⟩
    have hn := hF (-f)
    change -(C * ‖BoundedContinuousFunction.toLp 2 σ ℝ f‖) ≤ F f
    simpa only [map_neg,norm_neg,neg_neg] using neg_le_neg hn
  have hk : Q.ker ≤ F.ker := by
    intro f hf
    change Q f = 0 at hf
    change F f = 0
    have hn := hbound f
    rw [hf,norm_zero,mul_zero] at hn
    exact norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
  let L : Q.range →ₗ[ℝ] ℝ :=
    ((Q.ker).liftQ F hk).comp Q.quotKerEquivRange.symm.toLinearMap
  have hL (f : Z →ᵇ ℝ) : L ⟨Q f,LinearMap.mem_range_self Q f⟩ = F f := by
    simp [L]
  have hLb (v : Q.range) : ‖L v‖ ≤ C * ‖v‖ := by
    obtain ⟨f,hf⟩ := v.property
    have hv : v = ⟨Q f,LinearMap.mem_range_self Q f⟩ := Subtype.ext hf.symm
    rw [hv,hL]
    exact hbound f
  let Lc : Q.range →L[ℝ] ℝ := L.mkContinuous C hLb
  obtain ⟨G,hG,hGn⟩ := exists_extension_norm_eq Q.range Lc
  let g : Lp ℝ 2 σ := (InnerProductSpace.toDual ℝ (Lp ℝ 2 σ)).symm G
  refine ⟨g,?_,?_⟩
  · have bu : ‖Lc‖ ≤ C := Lc.opNorm_le_bound hC hLb
    calc
      ‖g‖ = ‖G‖ := (InnerProductSpace.toDual ℝ (Lp ℝ 2 σ)).symm.norm_map G
      _ = ‖Lc‖ := hGn
      _ ≤ C := bu
  · intro f
    have hq : Q f =ᵐ[σ] f := BoundedContinuousFunction.coeFn_toLp 2 σ ℝ f
    calc
      (∫ z, g z * f z ∂σ) = inner ℝ g (Q f) := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hq] with z hz
        simp only [Real.inner_apply,hz]
      _ = G (Q f) := InnerProductSpace.toDual_symm_apply
      _ = Lc ⟨Q f,LinearMap.mem_range_self Q f⟩ := hG ⟨Q f,LinearMap.mem_range_self Q f⟩
      _ = F f := hL f
end Group
section Group
open scoped CompactlySupported BoundedContinuousFunction ENNReal
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
lemma aBk
    {Z : Type} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (σ : Measure Z) [IsFiniteMeasure σ] {S : Set (FiniteMeasure Z)}
    (hS : IsCompact S) (hne : S.Nonempty) (hz : (0 : FiniteMeasure Z) ∉ S)
    [CompactSpace S] (c : ℝ) (hc : 0 < c)
    (eY : ENNReal.ofReal (c^2) < c6 S Z σ (fun v => v.val)) :
    ∃ (P : ProbabilityMeasure S) (g : Lp ℝ 2 σ), ‖g‖ ≤ c⁻¹ ∧
      ∀ f : Z →ᵇ ℝ,
        (∫ v : S, (∫ z, f z ∂(v.val : Measure Z)) ∂(P : Measure S)) =
          ∫ z, g z * f z ∂σ := by
  obtain ⟨P,hP⟩ := adN σ hS hne hz c hc eY
  have hI (f : Z →ᵇ ℝ) : Integrable
      (fun v : S => ks S f v) (P : Measure S) := by
    apply (integrable_const ‖ks S f‖).mono'
      ((Nv f).comp measurable_subtype_coe).aestronglyMeasurable
    exact Eventually.of_forall (fun v => (ks S f).norm_coe_le_norm v)
  let F : (Z →ᵇ ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ v : S, ks S f v ∂(P : Measure S)
      map_add' := by
        intro f g
        simp only [map_add,ContinuousMap.add_apply]
        exact integral_add (hI f) (hI g)
      map_smul' := by
        intro r f
        simp only [map_smul,ContinuousMap.smul_apply,smul_eq_mul]
        exact integral_const_mul r _ }
  have hF (f : Z →ᵇ ℝ) : F f ≤ c⁻¹ * ‖BoundedContinuousFunction.toLp 2 σ ℝ f‖ := by
    have hb := mul_le_mul_of_nonneg_left (hP f) (inv_nonneg.mpr hc.le)
    change (∫ v : S, (∫ z, f z ∂(v.val : Measure Z)) ∂(P : Measure S)) ≤ _
    simpa only [← mul_assoc,inv_mul_cancel₀ hc.ne',one_mul] using hb
  obtain ⟨g,hg,ni⟩ := adv σ F
    (inv_nonneg.mpr hc.le) hF
  exact ⟨P,g,hg,fun f => (ni f).symm⟩
end Group
section Group
open scoped BoundedContinuousFunction ENNReal
variable {Z : Type} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {S : Set (FiniteMeasure Z)}
def rA (P : ProbabilityMeasure S) : Measure Z :=
  (P : Measure S).bind (fun v => (v.val : Measure Z))
omit [TopologicalSpace Z] [BorelSpace Z] in
lemma alf :
    Measurable (fun v : S => (v.val : Measure Z)) :=
  measurable_subtype_coe.comp measurable_subtype_coe
omit [TopologicalSpace Z] [BorelSpace Z] in
lemma abJ (P : ProbabilityMeasure S)
    {E : Set Z} (hE : MeasurableSet E) :
    rA P E = ∫⁻ v : S, (v.val : Measure Z) E ∂(P : Measure S) :=
  Measure.bind_apply hE alf.aemeasurable
lemma avl (hS : IsCompact S) (P : ProbabilityMeasure S) :
    IsFiniteMeasure (rA P) := by
  obtain ⟨C,hC⟩ := (hS.image FiniteMeasure.continuous_mass).bddAbove
  have hb : rA P univ ≤ (C : ℝ≥0∞) := by
    rw [abJ P MeasurableSet.univ]
    calc
      (∫⁻ v : S, (v.val : Measure Z) univ ∂(P : Measure S)) ≤
          ∫⁻ _v : S, (C : ℝ≥0∞) ∂(P : Measure S) := by
        apply lintegral_mono
        intro v
        change (v.val : Measure Z) univ ≤ (C : ℝ≥0∞)
        rw [← FiniteMeasure.ennreal_mass]
        exact_mod_cast hC (mem_image_of_mem FiniteMeasure.mass v.property)
      _ = C := by simp
  exact ⟨hb.trans_lt ENNReal.coe_lt_top⟩
omit [TopologicalSpace Z] [BorelSpace Z] in
lemma abL (P : ProbabilityMeasure S)
    {f : Z → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂rA P) =
      ∫⁻ v : S, (∫⁻ z, f z ∂(v.val : Measure Z)) ∂(P : Measure S) :=
  Measure.lintegral_bind alf.aemeasurable hf.aemeasurable
lemma avm [CompactSpace S]
    (P : ProbabilityMeasure S) (f : Z →ᵇ ℝ) (hf : ∀ z, 0 ≤ f z) :
    (∫ z, f z ∂rA P) =
      ∫ v : S, (∫ z, f z ∂(v.val : Measure Z)) ∂(P : Measure S) := by
  have hi (v : S) : 0 ≤ ∫ z, f z ∂(v.val : Measure Z) := integral_nonneg hf
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf)
      f.continuous.measurable.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hi)
      ((Nv f).comp measurable_subtype_coe).aestronglyMeasurable]
  apply congrArg ENNReal.toReal
  rw [abL P f.continuous.measurable.ennreal_ofReal]
  apply lintegral_congr_ae
  exact Eventually.of_forall fun v =>
    (ofReal_integral_eq_lintegral_ofReal (f.integrable (μ := (v.val : Measure Z))) (Eventually.of_forall hf)).symm
end Group
section Group
open scoped BoundedContinuousFunction ENNReal
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
lemma atf
    {Z : Type} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (σ : Measure Z) [IsFiniteMeasure σ] (f : Z →ᵇ ℝ) :
    BoundedContinuousFunction.toLp 2 σ ℝ f⁺ =
      Lp.posPart (BoundedContinuousFunction.toLp 2 σ ℝ f) := by
  apply Lp.ext
  filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 σ ℝ f⁺,
    BoundedContinuousFunction.coeFn_toLp 2 σ ℝ f,
    Lp.coeFn_posPart (BoundedContinuousFunction.toLp 2 σ ℝ f)] with z hp hf hq
  rw [hp,hq,hf]
  rfl
set_option maxHeartbeats 480000 in
lemma aqL
    {Z : Type} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [NormalSpace Z] [SecondCountableTopology Z]
    (σ : Measure Z) [IsFiniteMeasure σ] [σ.WeaklyRegular]
    (g : Lp ℝ 2 σ)
    (hg : ∀ f : Z →ᵇ ℝ, (∀ z, 0 ≤ f z) → 0 ≤ ∫ z, g z * f z ∂σ) :
    ∀ᵐ z ∂σ, 0 ≤ g z := by
  have a0 (v : Lp ℝ 2 σ) : 0 ≤ inner ℝ g (Lp.posPart v) := by
    refine (BoundedContinuousFunction.toLp_denseRange ℝ σ ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).induction_on v ?_ ?_
    · exact isClosed_le continuous_const (continuous_const.inner Lp.continuous_posPart)
    · intro f
      rw [← atf σ f, L2.inner_def]
      have heq : (∫ z, inner ℝ (g z)
          (BoundedContinuousFunction.toLp 2 σ ℝ f⁺ z) ∂σ) =
          ∫ z, g z * (f⁺) z ∂σ := by
        apply integral_congr_ae
        filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 σ ℝ f⁺] with z hz
        simp only [hz,Real.inner_apply]
      rw [heq]
      apply hg
      intro z
      change 0 ≤ max (f z) 0
      exact le_max_right _ _
  let n : Lp ℝ 2 σ := Lp.negPart g
  have hn : inner ℝ g n = - inner ℝ n n := by
    rw [L2.inner_def,L2.inner_def,← integral_neg]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_negPart_eq_max g] with z hz
    change n z = max (-g z) 0 at hz
    simp only [Real.inner_apply]
    rcases le_total 0 (g z) with h | h
    · rw [max_eq_right (neg_nonpos.mpr h)] at hz
      rw [hz]
      ring
    · rw [max_eq_left (neg_nonneg.mpr h)] at hz
      rw [hz]
      ring
  have hz : n = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    have hp : 0 ≤ inner ℝ g n := a0 (-g)
    have hnn : 0 ≤ inner ℝ n n := real_inner_self_nonneg
    linarith
  filter_upwards [Lp.coeFn_negPart_eq_max g, Lp.coeFn_zero ℝ 2 σ] with z hn hzero
  change n z = max (-g z) 0 at hn
  rw [hz,hzero] at hn
  have h := le_max_left (-g z) 0
  rw [← hn] at h
  change -g z ≤ 0 at h
  linarith
end Group
section Group
open scoped BoundedContinuousFunction ENNReal NNReal
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
lemma ZW
    {Z : Type} [MeasurableSpace Z] (σ : Measure Z)
    (g : Lp ℝ 2 σ) (hg : ∀ᵐ z ∂σ, 0 ≤ g z) :
    (∫⁻ z, (ENNReal.ofReal (g z))^2 ∂σ) = ENNReal.ofReal (‖g‖^2) := by
  calc
    (∫⁻ z, (ENNReal.ofReal (g z))^2 ∂σ) =
        ∫⁻ z, ENNReal.ofReal ((g z)^2) ∂σ := by
      apply lintegral_congr_ae
      filter_upwards [hg] with z hz
      exact (ENNReal.ofReal_pow hz 2).symm
    _ = ENNReal.ofReal (∫ z, (g z)^2 ∂σ) :=
      (ofReal_integral_eq_lintegral_ofReal (Lp.memLp g).integrable_sq
        (Eventually.of_forall (fun z => sq_nonneg (g z)))).symm
    _ = ENNReal.ofReal (‖g‖^2) := by
      congr 1
      rw [← real_inner_self_eq_norm_sq g, L2.inner_def]
      apply integral_congr_ae
      exact Eventually.of_forall (fun z => by simp [pow_two])
set_option maxHeartbeats 480000 in
lemma abK
    {Z : Type} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (σ : Measure Z) [IsFiniteMeasure σ] {S : Set (FiniteMeasure Z)}
    (hS : IsCompact S) [CompactSpace S] (P : ProbabilityMeasure S)
    (g : Lp ℝ 2 σ)
    (ni : ∀ f : Z →ᵇ ℝ,
      (∫ v : S, (∫ z, f z ∂(v.val : Measure Z)) ∂(P : Measure S)) =
        ∫ z, g z * f z ∂σ) :
    (∀ᵐ z ∂σ, 0 ≤ g z) ∧
      rA P = σ.withDensity (fun z => ENNReal.ofReal (g z)) := by
  have hg : ∀ᵐ z ∂σ, 0 ≤ g z := by
    apply aqL σ g
    intro f hf
    rw [← ni f]
    exact integral_nonneg (fun v => integral_nonneg hf)
  refine ⟨hg,?_⟩
  let : IsFiniteMeasure (rA P) := avl hS P
  have hgi : Integrable g σ := (Lp.memLp g).integrable (by norm_num)
  let : IsFiniteMeasure (σ.withDensity (fun z => ENNReal.ofReal (g z))) :=
    isFiniteMeasure_withDensity ((lintegral_ofReal_ne_top_iff_integrable
      (Lp.aestronglyMeasurable g) hg).mpr hgi)
  apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
  intro f
  apply (ENNReal.toReal_eq_toReal_iff'
    (BoundedContinuousFunction.lintegral_lt_top_of_nnreal (rA P) f).ne
    (BoundedContinuousFunction.lintegral_lt_top_of_nnreal
      (σ.withDensity (fun z => ENNReal.ofReal (g z))) f).ne).mp
  rw [BoundedContinuousFunction.toReal_lintegral_coe_eq_integral,
    BoundedContinuousFunction.toReal_lintegral_coe_eq_integral]
  let fR : Z →ᵇ ℝ := ⟨⟨fun z => (f z : ℝ), NNReal.continuous_coe.comp f.continuous⟩,
    f.map_bounded'⟩
  change (∫ z, fR z ∂rA P) =
    ∫ z, fR z ∂σ.withDensity (fun z => ENNReal.ofReal (g z))
  rw [avm P fR (fun z => (f z).coe_nonneg), ni fR,
    integral_withDensity_eq_integral_toReal_smul (Lp.stronglyMeasurable g).measurable.ennreal_ofReal
      (Eventually.of_forall (fun z => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [hg] with z hz
  simp only [ENNReal.toReal_ofReal hz,smul_eq_mul]
lemma aBm
    {Z : Type} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (σ : Measure Z) [IsFiniteMeasure σ] {S : Set (FiniteMeasure Z)}
    (hS : IsCompact S) (hne : S.Nonempty) (hz : (0 : FiniteMeasure Z) ∉ S)
    [CompactSpace S] (c : ℝ) (hc : 0 < c)
    (eY : ENNReal.ofReal (c^2) < c6 S Z σ (fun v => v.val)) :
    ∃ (P : ProbabilityMeasure S) (q : Z → ℝ≥0∞), Measurable q ∧
      rA P = σ.withDensity q ∧
      (∫⁻ z, q z^2 ∂σ) ≤ ENNReal.ofReal (c⁻¹^2) := by
  obtain ⟨P,g,hgn,ni⟩ := aBk σ hS hne hz c hc eY
  obtain ⟨hg,f8⟩ := abK σ hS P g ni
  refine ⟨P,fun z => ENNReal.ofReal (g z), (Lp.stronglyMeasurable g).measurable.ennreal_ofReal,
    f8,?_⟩
  rw [ZW σ g hg]
  apply ENNReal.ofReal_le_ofReal
  exact pow_le_pow_left₀ (norm_nonneg g) hgn 2
end Group
section Group
open scoped BoundedContinuousFunction ENNReal
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
set_option maxHeartbeats 480000 in
lemma avJ
    {Z : Type} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (σ : Measure Z) [IsFiniteMeasure σ] {S : Set (FiniteMeasure Z)}
    (hS : IsCompact S) [CompactSpace S] (P : ProbabilityMeasure S)
    {c : ℝ} (hc : 0 < c)
    (iq : ∀ f : Z →ᵇ ℝ,
      c * (∫ v : S, (∫ z, f z ∂(v.val : Measure Z)) ∂(P : Measure S)) ≤
        ‖BoundedContinuousFunction.toLp 2 σ ℝ f‖) :
    ∃ q : Z → ℝ≥0∞, Measurable q ∧ rA P = σ.withDensity q ∧
      (∫⁻ z, q z^2 ∂σ) ≤ ENNReal.ofReal (c⁻¹^2) := by
  have hI (f : Z →ᵇ ℝ) : Integrable
      (fun v : S => ks S f v) (P : Measure S) := by
    apply (integrable_const ‖ks S f‖).mono'
      ((Nv f).comp measurable_subtype_coe).aestronglyMeasurable
    exact Eventually.of_forall (fun v => (ks S f).norm_coe_le_norm v)
  let F : (Z →ᵇ ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ v : S, ks S f v ∂(P : Measure S)
      map_add' := by
        intro f g
        simp only [map_add,ContinuousMap.add_apply]
        exact integral_add (hI f) (hI g)
      map_smul' := by
        intro r f
        simp only [map_smul,ContinuousMap.smul_apply,smul_eq_mul]
        exact integral_const_mul r _ }
  have hF (f : Z →ᵇ ℝ) : F f ≤ c⁻¹ * ‖BoundedContinuousFunction.toLp 2 σ ℝ f‖ := by
    have hb := mul_le_mul_of_nonneg_left (iq f) (inv_nonneg.mpr hc.le)
    change (∫ v : S, (∫ z, f z ∂(v.val : Measure Z)) ∂(P : Measure S)) ≤ _
    simpa only [← mul_assoc,inv_mul_cancel₀ hc.ne',one_mul] using hb
  obtain ⟨g,hg,ni⟩ := adv σ F
    (inv_nonneg.mpr hc.le) hF
  obtain ⟨hg0,f8⟩ := abK σ hS P g (fun f => (ni f).symm)
  refine ⟨fun z => ENNReal.ofReal (g z), (Lp.stronglyMeasurable g).measurable.ennreal_ofReal,
    f8,?_⟩
  rw [ZW σ g hg0]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg g) hg 2)
end Group
section Group
open scoped ENNReal NNReal
set_option maxHeartbeats 480000 in
lemma a5b
    {A Z : Type} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (σ : Measure Z) (K : A → FiniteMeasure Z) {S : Set (FiniteMeasure Z)}
    (P : ProbabilityMeasure S) (gJ : ∀ᵐ v ∂(P : Measure S), v.val ∈ range K)
    {q : Z → ℝ≥0∞} (hq : Measurable q)
    (f8 : rA P = σ.withDensity q)
    {c : ℝ≥0} (hc : 0 < c) (he : (∫⁻ z, q z^2 ∂σ) ≤ (c : ℝ≥0∞)⁻¹) :
    (c : ℝ≥0∞) ≤ c6 A Z σ K := by
  apply le_iInf
  intro h
  apply le_iInf
  intro hh
  apply le_iInf
  intro ha
  have ee : (1 : ℝ≥0∞) ≤ ∫⁻ z, q z * h z ∂σ := by
    have hp : (1 : ℝ≥0∞) ≤ ∫⁻ v : S, (∫⁻ z, h z ∂(v.val : Measure Z)) ∂(P : Measure S) := by
      calc
        (1 : ℝ≥0∞) = ∫⁻ _v : S, 1 ∂(P : Measure S) := by simp
        _ ≤ _ := by
          apply lintegral_mono_ae
          filter_upwards [gJ] with v hv
          obtain ⟨a,aMg⟩ := hv
          simpa only [← aMg] using ha a
    rw [← abL P hh,f8,
      lintegral_withDensity_eq_lintegral_mul _ hq hh] at hp
    exact hp
  have vA : (2 : ℝ).HolderConjugate 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq σ vA hq.aemeasurable hh.aemeasurable
  have nS : (1 : ℝ≥0∞) ≤ (∫⁻ z, q z^2 ∂σ)^(1/2 : ℝ) *
      (∫⁻ z, h z^2 ∂σ)^(1/2 : ℝ) := by
    exact ee.trans (by simpa only [Pi.mul_apply,ENNReal.rpow_two] using hcs)
  have rU (x : ℝ≥0∞) : (x^(1/2 : ℝ))^2 = x := by
    rw [← ENNReal.rpow_two,← ENNReal.rpow_mul]
    norm_num
  have Az := pow_le_pow_left' nS 2
  simp only [one_pow,mul_pow,rU] at Az
  have hbound : (1 : ℝ≥0∞) ≤ (c : ℝ≥0∞)⁻¹ * ∫⁻ z, h z^2 ∂σ :=
    Az.trans (mul_le_mul_left he _)
  have hc0 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  calc
    (c : ℝ≥0∞) = c*1 := (mul_one _).symm
    _ ≤ c * ((c : ℝ≥0∞)⁻¹ * ∫⁻ z, h z^2 ∂σ) := mul_le_mul_right hbound _
    _ = _ := by rw [← mul_assoc,ENNReal.mul_inv_cancel hc0 ENNReal.coe_ne_top,one_mul]
end Group
section Group
open scoped ENNReal NNReal BoundedContinuousFunction
lemma avD
    {Z : Type} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (σ : Measure Z) [IsFiniteMeasure σ]
    (T : ℕ → Set (FiniteMeasure Z)) (hT : ∀ n, IsCompact (T n))
    (hne : ∀ n, (T n).Nonempty) (cV : Antitone T)
    (hz : (0 : FiniteMeasure Z) ∉ T 0) {c : ℝ≥0} (hc : 0 < c)
    (hm : ∀ n, (c : ℝ≥0∞) < c6 (T n) Z σ (fun v => v.val)) :
    (c : ℝ≥0∞) ≤ c6 (⋂ n, T n) Z σ (fun v => v.val) := by
  let : CompactSpace (T 0) := isCompact_iff_compactSpace.mp (hT 0)
  have hcr : (0 : ℝ) < c := hc
  have hsq : Real.sqrt (c : ℝ)^2 = c := Real.sq_sqrt c.coe_nonneg
  obtain ⟨P,hPs,hPt⟩ := aDI σ T hT hne cV hz
    (Real.sqrt_pos.mpr hcr) (by simpa only [hsq,ENNReal.ofReal_coe_nnreal] using hm)
  obtain ⟨q,hq,f8,he⟩ := avJ σ (hT 0) P
    (Real.sqrt_pos.mpr hcr) hPt
  have he' : (∫⁻ z, q z^2 ∂σ) ≤ (c : ℝ≥0∞)⁻¹ := by
    convert (postTransparency := .instances) he using 1
    rw [inv_pow,hsq,ENNReal.ofReal_inv_of_pos hcr,ENNReal.ofReal_coe_nnreal]
  apply a5b σ (fun v : (⋂ n, T n) => v.val) P _ hq f8 hc he'
  filter_upwards [hPs] with v hv
  exact ⟨⟨v.val,hv⟩,rfl⟩
end Group
section Group
open scoped ENNReal
lemma a5e
    {A Z ι : Type} [MeasurableSpace Z] [Countable ι]
    (σ : Measure Z) (K : A → FiniteMeasure Z) (S : ι → Set A)
    (ay : ∀ a, ∃ i, a ∈ S i)
    (hz : ∀ i, c6 (S i) Z σ (fun a => K a.val) = 0) :
    c6 A Z σ K = 0 := by
  classical
  apply (Xt σ K).mpr
  intro ε hε
  obtain ⟨b,hb,SM⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ι
  have hex (i : ι) := (Xt σ (fun a : S i => K a.val)).mp
    (hz i) (b i) (hb i)
  choose g hgm hga hge using hex
  let h : Z → ℝ≥0∞ := fun z => (∑' i, g i z ^ 2) ^ (1/2 : ℝ)
  have hh : Measurable h := (Measurable.tsum (fun i => (hgm i).pow_const 2)).pow_const (1/2 : ℝ)
  have hsq (z : Z) : h z ^ 2 = ∑' i, g i z ^ 2 := by
    dsimp only [h]
    rw [← ENNReal.rpow_two,← ENNReal.rpow_mul]
    norm_num
  have ea (i : ι) (z : Z) : g i z ≤ h z := by
    have he : (g i z ^ 2) ^ (1/2 : ℝ) = g i z := by
      rw [← ENNReal.rpow_two,← ENNReal.rpow_mul]
      norm_num
    rw [← he]
    exact ENNReal.rpow_le_rpow (ENNReal.le_tsum (f := fun j => g j z ^ 2) i) (by norm_num)
  refine ⟨h,hh,?_,?_⟩
  · intro a
    obtain ⟨i,hai⟩ := ay a
    exact (hga i ⟨a,hai⟩).trans (lintegral_mono (ea i))
  · simp_rw [hsq]
    rw [lintegral_tsum (fun i => ((hgm i).pow_const 2).aemeasurable)]
    exact (ENNReal.tsum_le_tsum (fun i => (hge i).le)).trans_lt SM
set_option maxHeartbeats 480000 in
lemma alx
    {A Z : Type} [MeasurableSpace Z] (σ : Measure Z) (K : A → FiniteMeasure Z)
    (S : Set A) (hS : c6 S Z σ (fun a => K a.val) = 0)
    {h : Z → ℝ≥0∞} (hh : Measurable h)
    (ha : ∀ a, a ∉ S → 1 ≤ ∫⁻ z, h z ∂(K a : Measure Z)) :
    c6 A Z σ K ≤ ∫⁻ z, h z ^ 2 ∂σ := by
  have nS : (c6 A Z σ K) ^ (1/2 : ℝ) ≤
      (∫⁻ z, h z ^ 2 ∂σ) ^ (1/2 : ℝ) := by
    apply ENNReal.le_of_forall_pos_le_add
    intro δ hδ _
    have VC : (0 : ℝ≥0∞) < (δ : ℝ≥0∞)^2 := by positivity
    obtain ⟨g,hg,hga,hge⟩ := (Xt σ
      (fun a : S => K a.val)).mp hS _ VC
    have hsum : ∀ a, 1 ≤ ∫⁻ z, h z + g z ∂(K a : Measure Z) := by
      intro a
      by_cases has : a ∈ S
      · exact (hga ⟨a,has⟩).trans (lintegral_mono (fun _ => le_add_self))
      · exact (ha a has).trans (lintegral_mono (fun _ => le_self_add))
    have bu := ENNReal.lintegral_Lp_add_le (μ := σ) hh.aemeasurable hg.aemeasurable
      (p := (2 : ℝ)) (by norm_num)
    have aPE : (∫⁻ z, g z ^ 2 ∂σ) ^ (1/2 : ℝ) ≤ δ := by
      have hle := ENNReal.rpow_le_rpow hge.le (by norm_num : (0 : ℝ) ≤ 1/2)
      simpa only [← ENNReal.rpow_two,← ENNReal.rpow_mul,
        show (2 : ℝ)*(1/2)=1 by norm_num,ENNReal.rpow_one] using hle
    calc
      (c6 A Z σ K) ^ (1/2 : ℝ) ≤
          (∫⁻ z, (h z+g z)^2 ∂σ) ^ (1/2 : ℝ) :=
        ENNReal.rpow_le_rpow (wC σ K (hh.add hg) hsum)
          (by norm_num)
      _ ≤ (∫⁻ z, h z ^ 2 ∂σ) ^ (1/2 : ℝ) +
          (∫⁻ z, g z ^ 2 ∂σ) ^ (1/2 : ℝ) := by
        simpa only [Pi.add_apply,ENNReal.rpow_two] using bu
      _ ≤ (∫⁻ z, h z ^ 2 ∂σ) ^ (1/2 : ℝ) + δ := add_le_add_right aPE _
  exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 1/2)).mp nS
lemma a5c
    {A Z : Type} [MeasurableSpace Z] (σ : Measure Z) (K : A → FiniteMeasure Z)
    (S : Set A) (hS : c6 S Z σ (fun a => K a.val) = 0) :
    c6 A Z σ K =
      c6 (Sᶜ : Set A) Z σ (fun a => K a.val) := by
  apply le_antisymm
  · apply le_iInf
    intro h
    apply le_iInf
    intro hh
    apply le_iInf
    intro ha
    exact alx σ K S hS hh
      (fun a has => ha ⟨a,has⟩)
  · apply DN
    rintro v ⟨a,rfl⟩
    exact mem_range_self a.val
end Group
section Group
open scoped ENNReal NNReal
variable {A Z : Type} [MeasurableSpace Z]
lemma a5g
    (σ : Measure Z) (K : A → FiniteMeasure Z) {g : Z → ℝ≥0∞}
    (hg : Measurable g) (hE : (∫⁻ z, g z ^ 2 ∂σ) ≠ ∞)
    (hK : ∀ a, ∫⁻ z, g z ∂(K a : Measure Z) = ∞) :
    c6 A Z σ K = 0 := by
  by_contra hm
  obtain ⟨δ,hδ,bh⟩ := ENNReal.exists_nnreal_pos_mul_lt hE hm
  let c : ℝ≥0 := min δ 1
  have hc : 0 < c := lt_min hδ zero_lt_one
  have hc2 : c ^ 2 ≤ δ := by
    have hc1 : c ≤ 1 := min_le_right _ _
    have aNO : c ≤ δ := min_le_left _ _
    calc
      c ^ 2 = c*c := pow_two c
      _ ≤ c := mul_le_of_le_one_right (show (0 : ℝ≥0) ≤ c from zero_le) hc1
      _ ≤ δ := aNO
  have hc0 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  let h : Z → ℝ≥0∞ := fun z => c * g z
  have hh : Measurable h := measurable_const.mul hg
  have ha (a : A) : 1 ≤ ∫⁻ z, h z ∂(K a : Measure Z) := by
    rw [lintegral_const_mul _ hg,hK a,ENNReal.mul_top hc0]
    exact le_top
  have he : ∫⁻ z, h z ^ 2 ∂σ = (c : ℝ≥0∞)^2 * ∫⁻ z, g z ^ 2 ∂σ := by
    simp only [h,mul_pow]
    exact lintegral_const_mul _ (hg.pow_const 2)
  have hb := wC σ K hh ha
  rw [he] at hb
  have aM2 : (c : ℝ≥0∞)^2 ≤ δ := by exact_mod_cast hc2
  exact (not_lt_of_ge (hb.trans (mul_le_mul_left aM2 _))) bh
end Group
section Group
open scoped ENNReal
theorem a1j {X : Type} [MeasurableSpace X] {μ : Measure X}
    (g : ℕ → X → ℝ)
    (hg : ∀ n, MemLp (g n) 2 μ)
    (hs : Summable (fun n => (eLpNorm (g n) 2 μ).toReal)) :
    MemLp (fun z => ∑' n, g n z) 2 μ ∧
      (eLpNorm (fun z => ∑' n, g n z) 2 μ).toReal ≤
        ∑' n, (eLpNorm (g n) 2 μ).toReal := by
  let F : ℕ → Lp ℝ 2 μ := fun n => (hg n).toLp (g n)
  have bu : Summable (fun n => ‖F n‖) := by
    simpa only [F, Lp.norm_toLp] using hs
  have aH : (∑' n, ‖F n‖ₑ) ≠ (⊤ : ℝ≥0∞) := by
    have hh := hs.tsum_ofReal_lt_top
    have he (n : ℕ) : ENNReal.ofReal (eLpNorm (g n) 2 μ).toReal = eLpNorm (g n) 2 μ :=
      ENNReal.ofReal_toReal (hg n).2.ne_top
    simp_rw [he] at hh
    simpa only [F, Lp.enorm_toLp] using hh.ne
  have ra : ∀ᵐ z ∂μ, ∀ n, F n z = g n z :=
    ae_all_iff.mpr (fun n => (hg n).coeFn_toLp)
  have hae : (⇑(∑' n, F n) : X → ℝ) =ᵐ[μ] (fun z => ∑' n, g n z) := by
    filter_upwards [Lp.coeFn_tsum aH, ra] with z hz hv
    rw [hz]
    exact tsum_congr hv
  refine ⟨(Lp.memLp (∑' n, F n)).ae_eq hae, ?_⟩
  rw [← eLpNorm_congr_ae hae, ← Lp.norm_def]
  simpa only [F, Lp.norm_toLp] using norm_tsum_le_tsum_norm bu
set_option maxHeartbeats 480000 in
theorem aAv {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ} {g : X → ℝ} (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (br : Tendsto (fun n => eLpNorm (fun x => f n x-g x) 2 μ) atTop (𝓝 0)) :
    ∃ (σ : ℕ → ℕ) (P : X → ℝ), Tendsto σ atTop atTop ∧ Measurable P ∧
      (∀ x, 0 ≤ P x) ∧ MemLp P 2 μ ∧ (∀ᵐ x ∂μ, ∀ n, |f (σ n) x| ≤ P x) := by
  let δ := fun n : ℕ => (1/2:ℝ)^n
  have hδ (n : ℕ) : 0 < δ n := pow_pos (by norm_num) n
  have MD : Summable δ := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have ht : Tendsto (fun n => (eLpNorm (fun x => f n x-g x) 2 μ).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal (by simp : (0:ℝ≥0∞) ≠ ∞)).tendsto.comp br
  have z7 (n : ℕ) : ∃ k, n ≤ k ∧ (eLpNorm (fun x => f k x-g x) 2 μ).toReal ≤ δ n := by
    obtain ⟨k,hk,hke⟩ := ((eventually_ge_atTop n).and (ht.eventually (gt_mem_nhds (hδ n)))).exists
    exact ⟨k,hk,hke.le⟩
  choose σ hσ hb using z7
  have aXt : Tendsto σ atTop atTop := tendsto_atTop_mono hσ tendsto_id
  let e := fun n x => f (σ n) x-g x
  have he (n : ℕ) : MemLp (e n) 2 μ := (hf _).sub hg
  have hes : Summable (fun n => (eLpNorm (e n) 2 μ).toReal) :=
    MD.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) hb
  have hef : (∑' n, eLpNorm (e n) 2 μ) ≠ ∞ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (ENNReal.tsum_le_tsum (fun n => ?_)) MD.tsum_ofReal_lt_top
    rw [← ENNReal.ofReal_toReal (he n).2.ne_top]
    exact ENNReal.ofReal_le_ofReal (hb n)
  have aS4 := summable_norm_of_tsum_eLpNorm_ne_top (by norm_num : (1:ℝ≥0∞) ≤ 2) (fun n => (he n).1) hef
  have hn : Summable (fun n => (eLpNorm (fun x => ‖e n x‖) 2 μ).toReal) := by
    simpa only [eLpNorm_norm] using hes
  have hsum := (a1j (fun n x => ‖e n x‖) (fun n => (he n).norm) hn).1
  let Q := fun x => ‖g x‖+∑' n, ‖e n x‖
  have hQ : MemLp Q 2 μ := hg.norm.add hsum
  have hQ0 (x : X) : 0 ≤ Q x := add_nonneg (norm_nonneg _) (tsum_nonneg (fun _ => norm_nonneg _))
  let P := fun x => max (hQ.aestronglyMeasurable.mk Q x) 0
  have hPQ : P =ᵐ[μ] Q := by
    filter_upwards [hQ.aestronglyMeasurable.ae_eq_mk] with x hx
    change max (hQ.aestronglyMeasurable.mk Q x) 0 = Q x
    rw [← hx,max_eq_left (hQ0 x)]
  refine ⟨σ,P,aXt,hQ.aestronglyMeasurable.stronglyMeasurable_mk.measurable.max measurable_const,
    (fun _ => le_max_right _ _),hQ.ae_eq hPQ.symm,?_⟩
  filter_upwards [hPQ,aS4] with x hx hxs
  intro n
  rw [hx]
  have heq : f (σ n) x = g x+e n x := by dsimp only [e]; ring
  calc
    _ = ‖f (σ n) x‖ := Real.norm_eq_abs _ |>.symm
    _ ≤ ‖g x‖+‖e n x‖ := by rw [heq]; exact norm_add_le _ _
    _ ≤ Q x := by
      dsimp only [Q]
      exact add_le_add_right (hxs.le_tsum n (fun _ _ => norm_nonneg _)) _
lemma aAu {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ} {g : X → ℝ} (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (br : Tendsto (fun n => eLpNorm (fun x => f n x-g x) 2 μ) atTop (𝓝 0)) :
    ∃ (ρ : ℕ → ℕ) (P : X → ℝ), Tendsto ρ atTop atTop ∧ Measurable P ∧
      (∀ x, 0 ≤ P x) ∧ MemLp P 2 μ ∧
      (∀ᵐ x ∂μ, (∀ n, |f (ρ n) x| ≤ P x) ∧
        Tendsto (fun n => f (ρ n) x) atTop (𝓝 (g x))) := by
  obtain ⟨σ, P, hσ, hP, hP0, hPL, ea⟩ := aAv hf hg br
  have s5 : TendstoInMeasure μ (fun n => f (σ n)) atTop g :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (fun n => (hf (σ n)).1) hg.1 (br.comp hσ)
  obtain ⟨τ, hτ, sU⟩ := s5.exists_seq_tendsto_ae
  refine ⟨σ ∘ τ, P, hσ.comp hτ.tendsto_atTop, hP, hP0, hPL, ?_⟩
  filter_upwards [ea, sU] with x hxd hxc
  exact ⟨fun n => hxd (τ n), hxc⟩
lemma a5f
    {A Z : Type} [MeasurableSpace Z] (σ : Measure Z) (K : A → FiniteMeasure Z)
    (S T : Set A) (ay : ∀ a, a ∈ S ∨ a ∈ T)
    (hS : c6 S Z σ (fun a => K a.val) = 0)
    (hT : c6 T Z σ (fun a => K a.val) = 0) :
    c6 A Z σ K = 0 := by
  apply a5e σ K
    (fun b : Bool => if b then T else S)
  · intro a
    rcases ay a with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  · intro b
    cases b
    · exact hS
    · exact hT
set_option maxHeartbeats 480000 in
lemma a47
    {A Z : Type} [MeasurableSpace Z] (σ : Measure Z) (K : A → FiniteMeasure Z)
    (f : ℕ → Z → ℝ) (g P : Z → ℝ)
    (hf : ∀ n, Measurable (f n)) (hf0 : ∀ n z, 0 ≤ f n z)
    (hg : Measurable g) (hg0 : ∀ z, 0 ≤ g z)
    (hP : Measurable P) (hP0 : ∀ z, 0 ≤ P z) (hPL : MemLp P 2 σ)
    (br : ∀ᵐ z ∂σ, (∀ n, |f n z| ≤ P z) ∧
      Tendsto (fun n => f n z) atTop (𝓝 (g z)))
    (ha : ∀ a, ∀ᶠ n in atTop, 1 ≤ ∫⁻ z, ENNReal.ofReal (f n z) ∂(K a : Measure Z)) :
    c6 A Z σ K ≤ ∫⁻ z, ENNReal.ofReal (g z)^2 ∂σ := by
  classical
  obtain ⟨N,aI,hNm,hN0⟩ := exists_measurable_superset_of_null
    (show σ {z | ¬ ((∀ n, |f n z| ≤ P z) ∧
      Tendsto (fun n => f n z) atTop (𝓝 (g z)))} = 0 from br)
  let S : Set A := {a | (K a : Measure Z) N ≠ 0 ∨
    (∫⁻ z, ENNReal.ofReal (P z) ∂(K a : Measure Z)) = ∞}
  have hS : c6 S Z σ (fun a => K a.val) = 0 := by
    apply a5f σ (fun a : S => K a.val)
      {a | (K a.val : Measure Z) N ≠ 0}
      {a | (∫⁻ z, ENNReal.ofReal (P z) ∂(K a.val : Measure Z)) = ∞}
    · intro a
      exact a.property
    · exact alz σ _ hNm hN0
        (fun a => a.property)
    · apply a5g σ _ hP.ennreal_ofReal
      · have he : (∫⁻ z, ENNReal.ofReal (P z)^2 ∂σ) =
            ENNReal.ofReal (∫ z, P z^2 ∂σ) := by
          rw [ofReal_integral_eq_lintegral_ofReal hPL.integrable_sq
            (Eventually.of_forall (fun z => sq_nonneg (P z)))]
          apply lintegral_congr
          intro z
          exact (ENNReal.ofReal_pow (hP0 z) 2).symm
        rw [he]
        exact ENNReal.ofReal_ne_top
      · exact fun a => a.property
  apply alx σ K S hS hg.ennreal_ofReal
  intro a has
  have cj : (K a : Measure Z) N = 0 ∧
      (∫⁻ z, ENNReal.ofReal (P z) ∂(K a : Measure Z)) ≠ ∞ := by
    simpa only [S,mem_ofPred_eq,not_or,not_not] using has
  have MG : ∀ᵐ z ∂(K a : Measure Z), (∀ n, |f n z| ≤ P z) ∧
      Tendsto (fun n => f n z) atTop (𝓝 (g z)) := by
    have hN : ∀ᵐ z ∂(K a : Measure Z), z ∉ N :=
      (by simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using cj.1)
    filter_upwards [hN] with z hz
    exact of_not_not (fun hn => hz (aI hn))
  have hPi : Integrable P (K a : Measure Z) :=
    (lintegral_ofReal_ne_top_iff_integrable hP.aestronglyMeasurable
      (Eventually.of_forall hP0)).mp cj.2
  have hfi (n : ℕ) : Integrable (f n) (K a : Measure Z) := by
    apply hPi.mono' (hf n).aestronglyMeasurable
    filter_upwards [MG] with z hz
    simpa only [Real.norm_eq_abs] using hz.1 n
  have sU : Tendsto (fun n => ∫ z, f n z ∂(K a : Measure Z)) atTop
      (𝓝 (∫ z, g z ∂(K a : Measure Z))) := by
    apply tendsto_integral_of_dominated_convergence P (fun n => (hf n).aestronglyMeasurable)
      hPi
    · intro n
      filter_upwards [MG] with z hz
      simpa only [Real.norm_eq_abs] using hz.1 n
    · exact MG.mono (fun z hz => hz.2)
  have hgi : Integrable g (K a : Measure Z) := by
    apply hPi.mono' hg.aestronglyMeasurable
    filter_upwards [MG] with z hz
    rw [Real.norm_eq_abs]
    exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hz.2)
      (Eventually.of_forall (fun n => hz.1 n))
  have gH : (1 : ℝ) ≤ ∫ z, g z ∂(K a : Measure Z) := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds sU
    filter_upwards [ha a] with n hn
    rw [← ofReal_integral_eq_lintegral_ofReal (hfi n)
      (Eventually.of_forall (hf0 n))] at hn
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
    simpa only [ENNReal.toReal_one,ENNReal.toReal_ofReal (integral_nonneg (hf0 n))] using h
  rw [← ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hg0)]
  simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal gH
end Group
section Group
open scoped ENNReal
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
def JQ {A Z : Type} [MeasurableSpace Z]
    (σ : Measure Z) (K : A → FiniteMeasure Z) : Set (Lp ℝ 2 σ) :=
  {v | ∃ f : Z → ℝ, ∃ hf : MemLp f 2 σ, Measurable f ∧ (∀ z, 0 ≤ f z) ∧
    (∀ a, 1 ≤ ∫⁻ z, ENNReal.ofReal (f z) ∂(K a : Measure Z)) ∧ hf.toLp f = v}
set_option maxHeartbeats 480000 in
lemma aq6 {A Z : Type} [MeasurableSpace Z]
    (σ : Measure Z) (K : A → FiniteMeasure Z) : Convex ℝ (JQ σ K) := by
  intro v hv w hw a b ha hb hab
  obtain ⟨f,hf,hfm,hf0,hfa,rfl⟩ := hv
  obtain ⟨g,hg,hgm,hg0,hga,rfl⟩ := hw
  let h : Z → ℝ := fun z => a*f z+b*g z
  have hL : MemLp h 2 σ := (hf.const_mul a).add (hg.const_mul b)
  refine ⟨h,hL,measurable_const.mul hfm |>.add (measurable_const.mul hgm),
    fun z => add_nonneg (mul_nonneg ha (hf0 z)) (mul_nonneg hb (hg0 z)),?_,?_⟩
  · intro i
    have he : (fun z => ENNReal.ofReal (h z)) = fun z =>
        ENNReal.ofReal a * ENNReal.ofReal (f z) +
          ENNReal.ofReal b * ENNReal.ofReal (g z) := by
      funext z
      dsimp only [h]
      rw [ENNReal.ofReal_add (mul_nonneg ha (hf0 z)) (mul_nonneg hb (hg0 z)),
        ENNReal.ofReal_mul ha,ENNReal.ofReal_mul hb]
    rw [he]
    have rH := lintegral_add_left (μ := (K i : Measure Z))
      (f := fun z => ENNReal.ofReal a * ENNReal.ofReal (f z))
      (g := fun z => ENNReal.ofReal b * ENNReal.ofReal (g z))
      (measurable_const.mul hfm.ennreal_ofReal)
    rw [rH,lintegral_const_mul _ hfm.ennreal_ofReal,
      lintegral_const_mul _ hgm.ennreal_ofReal]
    calc
      (1 : ℝ≥0∞) = ENNReal.ofReal a + ENNReal.ofReal b := by
        rw [← ENNReal.ofReal_add ha hb,hab,ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal a * ∫⁻ z, ENNReal.ofReal (f z) ∂(K i : Measure Z) +
          ENNReal.ofReal b * ∫⁻ z, ENNReal.ofReal (g z) ∂(K i : Measure Z) := by
        simpa only [mul_one] using add_le_add
          (mul_le_mul_right (hfa i) (ENNReal.ofReal a))
          (mul_le_mul_right (hga i) (ENNReal.ofReal b))
  · apply Lp.ext
    filter_upwards [hL.coeFn_toLp,hf.coeFn_toLp,hg.coeFn_toLp,
      Lp.coeFn_add (a • hf.toLp f) (b • hg.toLp g),
      Lp.coeFn_smul a (hf.toLp f),Lp.coeFn_smul b (hg.toLp g)] with z hz hfz hgz aMe haz hbz
    rw [hz,aMe]
    simp only [Pi.add_apply]
    rw [haz,hbz]
    simp only [Pi.smul_apply,smul_eq_mul,hfz,hgz]
    rfl
end Group
section Group
open Metric
lemma a5v
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {u : ℕ → E} {v : E} {S : Set E} (hS : Convex ℝ S)
    (hu : ∀ᶠ n in atTop, u n ∈ S)
    (hw : ∀ w : E, Tendsto (fun n => inner ℝ (u n) w) atTop (𝓝 (inner ℝ v w))) :
    v ∈ closure S := by
  by_contra hv
  obtain ⟨L,c,hL,hLv⟩ := geometric_hahn_banach_closed_point hS.closure isClosed_closure hv
  let w : E := (InnerProductSpace.toDual ℝ E).symm L
  have he (x : E) : inner ℝ x w = L x := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  have hl : Tendsto (fun n => L (u n)) atTop (𝓝 (L v)) := by
    simpa only [he] using hw w
  have aUf : L v ≤ c := le_of_tendsto hl (hu.mono (fun n hn => (hL _ (subset_closure hn)).le))
  exact (not_lt_of_ge aUf) hLv
lemma aGj
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {u : ℕ → E} {v : E} (S : ℕ → Set E) (hS : ∀ n, Convex ℝ (S n))
    (hu : ∀ n, ∀ᶠ k in atTop, u k ∈ S n)
    (hw : ∀ w : E, Tendsto (fun n => inner ℝ (u n) w) atTop (𝓝 (inner ℝ v w))) :
    ∃ a : ℕ → E, (∀ n, a n ∈ S n) ∧ Tendsto a atTop (𝓝 v) := by
  have hex (n : ℕ) : ∃ x ∈ S n, dist x v < 1 / ((n : ℝ)+1) := by
    have hc := a5v (hS n) (hu n) hw
    simpa only [dist_comm] using Metric.mem_closure_iff.mp hc
      (1 / ((n : ℝ)+1)) (by positivity)
  choose a ha hd using hex
  refine ⟨a,ha,?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun n => dist_nonneg) (fun n => (hd n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat
end Group
section Group
open scoped ENNReal
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
set_option maxHeartbeats 480000 in
lemma a49
    {A Z : Type} [MeasurableSpace Z] (σ : Measure Z) (K : A → FiniteMeasure Z)
    (f : ℕ → Z → ℝ) (g : Z → ℝ)
    (hf : ∀ n, Measurable (f n)) (hf0 : ∀ n z, 0 ≤ f n z)
    (hfL : ∀ n, MemLp (f n) 2 σ) (hg : Measurable g) (hgL : MemLp g 2 σ)
    (br : Tendsto (fun n => eLpNorm (fun z => f n z-g z) 2 σ) atTop (𝓝 0))
    (ha : ∀ a, ∀ᶠ n in atTop, 1 ≤ ∫⁻ z, ENNReal.ofReal (f n z) ∂(K a : Measure Z)) :
    c6 A Z σ K ≤ ENNReal.ofReal (‖hgL.toLp g‖^2) := by
  obtain ⟨ρ,P,hρ,hP,hP0,hPL,aO⟩ := aAu hfL hgL br
  have hp : ∀ᵐ z ∂σ, (∀ n, |f (ρ n) z| ≤ P z) ∧
      Tendsto (fun n => f (ρ n) z) atTop (𝓝 (max (g z) 0)) := by
    filter_upwards [aO] with z hz
    refine ⟨hz.1,?_⟩
    have h := hz.2.max (tendsto_const_nhds (x := (0 : ℝ)))
    convert (postTransparency := .instances) h using 1
    funext n
    exact (max_eq_left (hf0 (ρ n) z)).symm
  have eY := a47 σ K
    (fun n => f (ρ n)) (fun z => max (g z) 0) P
    (fun n => hf (ρ n)) (fun n => hf0 (ρ n)) (hg.max measurable_const)
    (fun z => le_max_right _ _) hP hP0 hPL hp (fun a => hρ.eventually (ha a))
  refine eY.trans ?_
  have heq : (∫⁻ z, ENNReal.ofReal (g z^2) ∂σ) = ENNReal.ofReal (‖hgL.toLp g‖^2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hgL.integrable_sq
      (Eventually.of_forall (fun z => sq_nonneg (g z)))]
    congr 1
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hgL.coeFn_toLp] with z hz
    simp only [hz,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  rw [← heq]
  apply lintegral_mono
  intro z
  change ENNReal.ofReal (max (g z) 0)^2 ≤ ENNReal.ofReal (g z^2)
  by_cases hz : 0 ≤ g z
  · rw [max_eq_left hz,ENNReal.ofReal_pow hz]
  · rw [max_eq_right (le_of_not_ge hz)]
    simp only [ENNReal.ofReal_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0)]
    exact bot_le
lemma a5a
    {A Z : Type} [MeasurableSpace Z] (σ : Measure Z) (K : A → FiniteMeasure Z)
    (S : ℕ → Set A) (ay : ∀ a, ∀ᶠ n in atTop, a ∈ S n)
    (u : ℕ → Lp ℝ 2 σ) (v : Lp ℝ 2 σ)
    (hu : ∀ n, ∀ᶠ k in atTop, u k ∈ JQ σ (fun a : S n => K a.val))
    (hw : ∀ w : Lp ℝ 2 σ, Tendsto (fun n => inner ℝ (u n) w) atTop (𝓝 (inner ℝ v w))) :
    c6 A Z σ K ≤ ENNReal.ofReal (‖v‖^2) := by
  obtain ⟨a,ha,hav⟩ := aGj
    (fun n => JQ σ (fun b : S n => K b.val))
    (fun n => aq6 σ _) hu hw
  choose f hf hfm hf0 hfa heq using ha
  have Tb : Tendsto (fun n => eLpNorm (fun z => f n z-v z) 2 σ) atTop (𝓝 0) := by
    have hh := hav.edist (tendsto_const_nhds (x := v))
    simp only [edist_self] at hh
    convert (postTransparency := .instances) hh using 1
    funext n
    calc
      eLpNorm (fun z => f n z-v z) 2 σ =
          edist ((hf n).toLp (f n)) ((Lp.memLp v).toLp v) :=
        (Lp.edist_toLp_toLp (f n) v (hf n) (Lp.memLp v)).symm
      _ = edist (a n) v := by rw [heq n,Lp.toLp_coeFn]
  have hb := a49 σ K f v hfm hf0 hf
    (Lp.stronglyMeasurable v).measurable (Lp.memLp v) Tb (fun b =>
      (ay b).mono (fun n hn => hfa n ⟨b,hn⟩))
  simpa only [Lp.toLp_coeFn] using hb
end Group
section Group
open Metric
theorem aCG
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (u : ℕ → E) (C : ℝ) (hu : ∀ n, ‖u n‖ ≤ C) :
    ∃ v : E, ‖v‖ ≤ C ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ w : E, Tendsto (fun n => inner ℝ (u (σ n)) w) atTop (𝓝 (inner ℝ v w)) := by
  let a : ℕ → WeakDual ℝ E := fun n => StrongDual.toWeakDual (InnerProductSpace.toDual ℝ E (u n))
  have ha (n : ℕ) : a n ∈ WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ E) C := by
    simpa only [mem_preimage, mem_closedBall, dist_zero_right, a,
      StrongDual.toStrongDual_toWeakDual, LinearIsometryEquiv.norm_map] using hu n
  obtain ⟨l, hl, σ, hσ, br⟩ :=
    (WeakDual.isSeqCompact_closedBall (𝕜 := ℝ) (E := E) 0 C).subseq_of_frequently_in
      (Frequently.of_forall ha)
  let v : E := (InnerProductSpace.toDual ℝ E).symm (WeakDual.toStrongDual l)
  refine ⟨v, ?_, σ, hσ, ?_⟩
  · have hn : ‖WeakDual.toStrongDual l‖ ≤ C := by
      simpa only [mem_preimage, mem_closedBall, dist_zero_right] using hl
    exact ((InnerProductSpace.toDual ℝ E).symm.norm_map _).trans_le hn
  · intro w
    have he := (WeakDual.eval_continuous w).continuousAt.tendsto.comp br
    have hv : inner ℝ v w = l w := InnerProductSpace.toDual_symm_apply
    simpa only [a, comp_def, StrongDual.toWeakDual_apply, InnerProductSpace.toDual_apply_apply,
      ← hv] using he
end Group
section Group
open scoped ENNReal
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
lemma a46
    {A Z : Type} [MeasurableSpace Z] (σ : Measure Z) [IsSeparable σ]
    (K : A → FiniteMeasure Z) (f : ℕ → Z → ℝ)
    (hf : ∀ n, MemLp (f n) 2 σ) (hfm : ∀ n, Measurable (f n))
    (hf0 : ∀ n z, 0 ≤ f n z) {C : ℝ}
    (bu : ∀ n, ‖(hf n).toLp (f n)‖ ≤ C)
    (ha : ∀ a, ∀ᶠ n in atTop, 1 ≤ ∫⁻ z, ENNReal.ofReal (f n z) ∂(K a : Measure Z)) :
    c6 A Z σ K ≤ ENNReal.ofReal (C^2) := by
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let : TopologicalSpace.SeparableSpace (Lp ℝ 2 σ) := inferInstance
  obtain ⟨v,hv,ρ,hρ,hw⟩ := aCG
    (fun n => (hf n).toLp (f n)) C bu
  let S : ℕ → Set A := fun n => {a | ∀ k, n ≤ k →
    1 ≤ ∫⁻ z, ENNReal.ofReal (f k z) ∂(K a : Measure Z)}
  have ay (a : A) : ∀ᶠ n in atTop, a ∈ S n := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (ha a)
    exact eventually_atTop.mpr ⟨N,fun n hn k hk => hN k (hn.trans hk)⟩
  have hu (n : ℕ) : ∀ᶠ k in atTop,
      (hf (ρ k)).toLp (f (ρ k)) ∈ JQ σ (fun a : S n => K a.val) := by
    filter_upwards [hρ.tendsto_atTop.eventually (eventually_ge_atTop n)] with k hk
    exact ⟨f (ρ k),hf (ρ k),hfm (ρ k),hf0 (ρ k),
      fun a => a.property (ρ k) hk,rfl⟩
  exact (a5a σ K S ay
    (fun k => (hf (ρ k)).toLp (f (ρ k))) v hu hw).trans
      (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg v) hv 2))
lemma a2m
    {Z : Type} [MeasurableSpace Z] (μ : Measure Z) (h : Z → ℝ≥0∞)
    (dK : μ {z | h z = ∞} = 0) :
    (∫⁻ z, ENNReal.ofReal ((h z).toReal) ∂μ) = ∫⁻ z, h z ∂μ := by
  apply lintegral_congr_ae
  have he : ∀ᵐ z ∂μ, h z ≠ ∞ := by
    simpa only [ae_iff,not_not] using dK
  exact he.mono (fun z hz => ENNReal.ofReal_toReal hz)
set_option maxHeartbeats 480000 in
lemma aGU
    {Z : Type} [MeasurableSpace Z] (σ : Measure Z)
    (h : Z → ℝ≥0∞) (hh : Measurable h) {D : ℝ} (hD : 0 ≤ D)
    (aF : (∫⁻ z, h z^2 ∂σ) ≤ ENNReal.ofReal D) :
    Measurable (fun z => (h z).toReal) ∧
      ∃ hu : MemLp (fun z => (h z).toReal) 2 σ,
        ‖hu.toLp (fun z => (h z).toReal)‖^2 ≤ D ∧
        MeasurableSet {z | h z = ∞} ∧ σ {z | h z = ∞} = 0 := by
  have hm := hh.ennreal_toReal
  have aH : ∀ᵐ z ∂σ, h z ≠ ∞ := by
    have hs := ae_lt_top (hh.pow_const 2) (aF.trans_lt ENNReal.ofReal_lt_top).ne
    filter_upwards [hs] with z hz
    intro ht
    simp only [ht,ENNReal.top_pow (by norm_num : (2:ℕ) ≠ 0),lt_self_iff_false] at hz
  have hE : (∫⁻ z, ENNReal.ofReal ((h z).toReal^2) ∂σ) ≤ ENNReal.ofReal D := by
    refine (lintegral_mono (fun z => ?_)).trans aF
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg]
    exact pow_le_pow_left' ENNReal.ofReal_toReal_le 2
  have hi : Integrable (fun z => (h z).toReal^2) σ :=
    ⟨(hm.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun z => sq_nonneg ((h z).toReal)))).mpr
        (hE.trans_lt ENNReal.ofReal_lt_top)⟩
  let hu : MemLp (fun z => (h z).toReal) 2 σ :=
    (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi
  refine ⟨hm,hu,?_,hh (measurableSet_singleton ∞),?_⟩
  · have heq : (∫ z, (h z).toReal^2 ∂σ) = ‖hu.toLp (fun z => (h z).toReal)‖^2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hu.coeFn_toLp] with z hz
      simp only [hz,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall (fun z => sq_nonneg ((h z).toReal))),heq] at hE
    exact (ENNReal.ofReal_le_ofReal_iff hD).mp hE
  · simpa only [ae_iff,not_not] using aH
lemma a48
    {A Z : Type} [MeasurableSpace Z] (σ : Measure Z) [IsSeparable σ]
    (K : A → FiniteMeasure Z) (S : ℕ → Set A) (dc : Monotone S)
    (ay : ∀ a, ∃ n, a ∈ S n) {D : ℝ} (hD : 0 ≤ D)
    (hbound : ∀ n, c6 (S n) Z σ (fun a => K a.val) < ENNReal.ofReal D) :
    c6 A Z σ K ≤ ENNReal.ofReal D := by
  choose h hh ha he using (fun n => adx σ
    (fun a : S n => K a.val) (hbound n))
  have hr (n : ℕ) := aGU σ (h n) (hh n) hD (he n).le
  choose hm hu bu hNm hN0 using hr
  let N : Set Z := ⋃ n : ℕ, {z | h n z = ∞}
  have hN : MeasurableSet N := MeasurableSet.iUnion hNm
  have VT : σ N = 0 := measure_iUnion_null hN0
  let B : Set A := {a | (K a : Measure Z) N ≠ 0}
  have hB : c6 B Z σ (fun a => K a.val) = 0 :=
    alz σ _ hN VT (fun a => a.property)
  rw [a5c σ K B hB]
  have hn (n : ℕ) : ‖(hu n).toLp (fun z => (h n z).toReal)‖ ≤ Real.sqrt D := by
    nlinarith [bu n, norm_nonneg ((hu n).toLp (fun z => (h n z).toReal)),
      Real.sqrt_nonneg D,Real.sq_sqrt hD]
  have hb := a46 σ
    (fun a : (Bᶜ : Set A) => K a.val) (fun n z => (h n z).toReal)
    hu hm (fun _ _ => ENNReal.toReal_nonneg) hn ?_
  · simpa only [Real.sq_sqrt hD] using hb
  · intro a
    obtain ⟨n,han⟩ := ay a.val
    filter_upwards [eventually_ge_atTop n] with k hk
    have aW9 : (K a.val : Measure Z) N = 0 := by
      simpa only [B,mem_compl_iff,mem_ofPred_eq,not_not] using a.property
    have aXa : (K a.val : Measure Z) {z | h k z = ∞} = 0 :=
      measure_mono_null (subset_iUnion (fun n => {z | h n z = ∞}) k) aW9
    rw [a2m _ _ aXa]
    exact ha k ⟨a.val,dc hk han⟩
lemma alw
    {A Z : Type} [MeasurableSpace Z] (σ : Measure Z) [IsSeparable σ]
    (K : A → FiniteMeasure Z) (S : ℕ → Set A) (dc : Monotone S)
    (ay : ∀ a, ∃ n, a ∈ S n) :
    c6 A Z σ K =
      ⨆ n, c6 (S n) Z σ (fun a => K a.val) := by
  apply le_antisymm
  · by_contra hnot
    have hlt : (⨆ n, c6 (S n) Z σ (fun a => K a.val)) <
        c6 A Z σ K := lt_of_not_ge hnot
    obtain ⟨d,hd,hdm⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
    have hbound (n : ℕ) : c6 (S n) Z σ (fun a => K a.val) <
        ENNReal.ofReal (d : ℝ) := by
      simpa only [ENNReal.ofReal_coe_nnreal] using (le_iSup
        (fun n => c6 (S n) Z σ (fun a => K a.val)) n).trans_lt hd
    have hb := a48 σ K S dc ay
      d.coe_nonneg hbound
    exact (not_lt_of_ge (by simpa only [ENNReal.ofReal_coe_nnreal] using hb)) hdm
  · apply iSup_le
    intro n
    apply DN
    rintro _ ⟨a,rfl⟩
    exact mem_range_self a.val
end Group
section Group
open TopologicalSpace Metric
open scoped ENNReal
lemma aeg
    {X Z : Type} [MetricSpace X] [SeparableSpace X] [Nonempty X]
    [MeasurableSpace Z] (σ : Measure Z) [IsSeparable σ] (K : X → FiniteMeasure Z)
    {C : Set X} {c : ℝ≥0∞} (hc : c < c6 C Z σ (fun x => K x.val))
    {r : ℝ} (hr : 0 < r) :
    ∃ N : ℕ, c < c6
      ((C ∩ ⋃ j ∈ (↑(Finset.range (N+1)) : Set ℕ), closedBall (denseSeq X j) r) : Set X)
      Z σ (fun x => K x.val) := by
  let S : ℕ → Set C := fun N => {x | ∃ j ≤ N, dist x.val (denseSeq X j) ≤ r}
  have hm : Monotone S := by
    intro n m hnm x hx
    obtain ⟨j,hj,hxj⟩ := hx
    exact ⟨j,hj.trans hnm,hxj⟩
  have hu : ∀ x : C, ∃ n, x ∈ S n := by
    intro x
    obtain ⟨j,hj⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq X) x.val r hr
    exact ⟨j,j,le_rfl,hj.le⟩
  rw [alw σ (fun x : C => K x.val) S hm hu] at hc
  obtain ⟨N,hN⟩ := lt_iSup_iff.mp hc
  refine ⟨N,?_⟩
  have eo : range (fun x : S N => K x.val.val) =
      range (fun x : ((C ∩ ⋃ j ∈ (↑(Finset.range (N+1)) : Set ℕ),
        closedBall (denseSeq X j) r) : Set X) => K x.val) := by
    ext v
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨j,hj,hxj⟩ := x.property
      exact ⟨⟨x.val.val,x.val.property,mem_iUnion₂.mpr
        ⟨j,by simpa only [Finset.mem_coe,Finset.mem_range] using Nat.lt_succ_of_le hj,hxj⟩⟩,hx⟩
    · rintro ⟨x,hx⟩
      obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp x.property.2
      have hjN : j ≤ N := Nat.le_of_lt_succ (by simpa only [Finset.mem_coe,Finset.mem_range] using hj)
      exact ⟨⟨⟨x.val,x.property.1⟩,j,hjN,hxj⟩,hx⟩
  exact hN.trans_eq (Xs σ _ _ eo)
end Group
section Group
open Metric
variable {X Y : Type} [MetricSpace X] [MetricSpace Y]
lemma bh5
    (C : ℕ → Set X) (cV : Antitone C) (F : ℕ → Finset X)
    (ou : ∀ n, C (n+1) ⊆ ⋃ z ∈ (↑(F n) : Set X), closedBall z (1/((n:ℝ)+1)))
    (x : ℕ → X) (hx : ∀ n, x n ∈ C n) : TotallyBounded (range x) := by
  classical
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds hε)).exists
  let E : Set X := (↑(F N) : Set X) ∪ (x '' (↑(Finset.range (N+1)) : Set ℕ))
  refine ⟨E,(F N).finite_toSet.union ((Finset.range (N+1)).finite_toSet.image x),?_⟩
  rintro y ⟨k,rfl⟩
  by_cases hk : N+1 ≤ k
  · have hm := ou N (cV hk (hx k))
    obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp hm
    apply mem_iUnion₂.mpr
    refine ⟨z,Or.inl hz,?_⟩
    exact (mem_closedBall.mp hxz).trans_lt hN
  · apply mem_iUnion₂.mpr
    refine ⟨x k,Or.inr ⟨k,by simpa only [Finset.mem_coe,Finset.mem_range] using lt_of_not_ge hk,rfl⟩,?_⟩
    simpa only [mem_ball,dist_self] using hε
lemma avB [CompleteSpace X]
    (C : ℕ → Set X) (hC : ∀ n, IsClosed (C n))
    (F : ℕ → Finset X)
    (ou : ∀ n, C (n+1) ⊆ ⋃ z ∈ (↑(F n) : Set X), closedBall z (1/((n:ℝ)+1))) :
    IsCompact (⋂ n, C n) := by
  have ht : TotallyBounded (⋂ n, C n) := by
    apply Metric.totallyBounded_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds hε)).exists
    refine ⟨F N,(F N).finite_toSet,?_⟩
    intro x hx
    obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp (ou N (mem_iInter.mp hx (N+1)))
    exact mem_iUnion₂.mpr ⟨z,hz,(mem_closedBall.mp hxz).trans_lt hN⟩
  exact ht.isCompact_of_isClosed (isClosed_iInter hC)
lemma aYh [CompleteSpace X]
    (C : ℕ → Set X) (hC : ∀ n, IsClosed (C n)) (cV : Antitone C)
    (F : ℕ → Finset X)
    (ou : ∀ n, C (n+1) ⊆ ⋃ z ∈ (↑(F n) : Set X), closedBall z (1/((n:ℝ)+1)))
    (f : X → Y) (hf : Continuous f) :
    f '' (⋂ n, C n) = ⋂ n, closure (f '' C n) := by
  classical
  apply Subset.antisymm
  · rintro y ⟨x,hx,rfl⟩
    exact mem_iInter.mpr (fun n => subset_closure (mem_image_of_mem f (mem_iInter.mp hx n)))
  · intro y hy
    have hex (n : ℕ) : ∃ x ∈ C n, dist (f x) y < 1/((n:ℝ)+1) := by
      obtain ⟨w,⟨x,hx,rfl⟩,hw⟩ := Metric.mem_closure_iff.mp (mem_iInter.mp hy n)
        (1/((n:ℝ)+1)) (by positivity)
      exact ⟨x,hx,by simpa only [dist_comm] using hw⟩
    choose x hx hd using hex
    have ht := bh5 C cV F ou x hx
    have hk : IsCompact (closure (range x)) := ht.closure.isCompact_of_isClosed isClosed_closure
    obtain ⟨z,_,ρ,hρ,br⟩ := hk.isSeqCompact (fun n => subset_closure (mem_range_self n))
    have hz (n : ℕ) : z ∈ C n := by
      apply (hC n).mem_of_tendsto br
      filter_upwards [hρ.tendsto_atTop.eventually (eventually_ge_atTop n)] with k hk
      exact cV hk (hx (ρ k))
    have hfy : Tendsto (fun n => f (x (ρ n))) atTop (𝓝 y) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      exact squeeze_zero (fun n => dist_nonneg) (fun n => (hd (ρ n)).le)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hρ.tendsto_atTop)
    have heq : f z = y := tendsto_nhds_unique (hf.continuousAt.tendsto.comp br) hfy
    exact ⟨z,mem_iInter.mpr hz,heq⟩
end Group
section Group
open TopologicalSpace Metric
open scoped ENNReal
lemma aDD
    {X Z : Type} [MetricSpace X] [SeparableSpace X] [Nonempty X]
    [MeasurableSpace Z] (σ : Measure Z) [IsSeparable σ] (K : X → FiniteMeasure Z)
    {A : Set X} (hA : IsClosed A) {c : ℝ≥0∞}
    (hc : c < c6 A Z σ (fun x => K x.val)) :
    ∃ (C : ℕ → Set X) (F : ℕ → Finset X), C 0 = A ∧ (∀ n, IsClosed (C n)) ∧
      Antitone C ∧
      (∀ n, C (n+1) ⊆ ⋃ z ∈ (↑(F n) : Set X), closedBall z (1/((n:ℝ)+1))) ∧
      ∀ n, c < c6 (C n) Z σ (fun x => K x.val) := by
  classical
  let Q := {C : Set X // IsClosed C ∧ c < c6 C Z σ (fun x => K x.val)}
  let cut (n : ℕ) (C : Q) : ℕ := Classical.choose
    (aeg σ K C.property.2 (r := 1/((n:ℝ)+1)) (by positivity))
  let U (n k : ℕ) : Set X :=
    ⋃ j ∈ (↑(Finset.range (k+1)) : Set ℕ), closedBall (denseSeq X j) (1/((n:ℝ)+1))
  have hU (n k : ℕ) : IsClosed (U n k) :=
    (Finset.range (k+1)).finite_toSet.isClosed_biUnion (fun j _ => isClosed_closedBall)
  let step (n : ℕ) (C : Q) : Q := ⟨C.val ∩ U n (cut n C),C.property.1.inter (hU n _),
    Classical.choose_spec
      (aeg σ K C.property.2 (r := 1/((n:ℝ)+1)) (by positivity))⟩
  let p : ℕ → Q := Nat.rec ⟨A,hA,hc⟩ step
  let C (n : ℕ) : Set X := (p n).val
  let F (n : ℕ) : Finset X := (Finset.range (cut n (p n)+1)).image (denseSeq X)
  have hs (n : ℕ) : C (n+1) = C n ∩ U n (cut n (p n)) := rfl
  refine ⟨C,F,rfl,fun n => (p n).property.1,?_,?_,fun n => (p n).property.2⟩
  · exact antitone_nat_of_succ_le (fun n => hs n ▸ inter_subset_left)
  · intro n x hx
    rw [hs n] at hx
    obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp hx.2
    apply mem_iUnion₂.mpr
    refine ⟨denseSeq X j,?_,hxj⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j,hj,rfl⟩)
end Group
section Group
open TopologicalSpace Metric
open scoped ENNReal NNReal
lemma Xu
    {A Z : Type} [IsEmpty A] [MeasurableSpace Z]
    (σ : Measure Z) (K : A → FiniteMeasure Z) : c6 A Z σ K = 0 := by
  apply le_antisymm _ bot_le
  have h := wC σ K
    (h := fun _ => 0) measurable_const (fun a => isEmptyElim a)
  change c6 A Z σ K ≤ 0
  simpa only [zero_pow (by norm_num : (2:ℕ) ≠ 0),lintegral_zero] using h
set_option maxHeartbeats 480000 in
lemma aBx
    {X Z : Type} [MetricSpace X] [CompleteSpace X] [SeparableSpace X] [Nonempty X]
    [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (σ : Measure Z) [IsFiniteMeasure σ] {T : Set (FiniteMeasure Z)}
    (hT : IsCompact T) (hz : (0 : FiniteMeasure Z) ∉ T)
    (f : X → T) (hf : Continuous f) {c : ℝ≥0∞}
    (hc : c < c6 X Z σ (fun x => (f x).val)) :
    ∃ S : Set (FiniteMeasure Z), IsCompact S ∧ S ⊆ range (fun x => (f x).val) ∧
      c < c6 S Z σ (fun v => v.val) := by
  classical
  let : CompactSpace T := isCompact_iff_compactSpace.mp hT
  let : PolishSpace T := P4 hT
  let : MetricSpace T := metrizableSpaceMetric T
  obtain ⟨d,hcd,hd⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hc
  have hd0 : 0 < d := by
    have hp : (0 : ℝ≥0∞) < d := (show (0 : ℝ≥0∞) ≤ c from zero_le).trans_lt hcd
    exact_mod_cast hp
  have heq : c6 (univ : Set X) Z σ (fun x => (f x.val).val) =
      c6 X Z σ (fun x => (f x).val) := by
    apply Xs
    ext v
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x.val,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨⟨x,mem_univ x⟩,rfl⟩
  obtain ⟨C,F,_,hC,cV,ou,q2⟩ := aDD σ
    (fun x => (f x).val) isClosed_univ (c := (d : ℝ≥0∞)) (heq.symm ▸ hd)
  have hne (n : ℕ) : (C n).Nonempty := by
    by_contra hn
    let : IsEmpty (C n) := ⟨fun x => hn ⟨x.val,x.property⟩⟩
    have hm := q2 n
    rw [Xu] at hm
    exact (not_lt_of_ge bot_le) hm
  let U (n : ℕ) : Set (FiniteMeasure Z) := Subtype.val '' closure (f '' C n)
  have hUc (n : ℕ) : IsCompact (U n) := isClosed_closure.isCompact.image continuous_subtype_val
  have hUn (n : ℕ) : (U n).Nonempty := by
    obtain ⟨x,hx⟩ := hne n
    exact ⟨(f x).val,⟨f x,subset_closure (mem_image_of_mem f hx),rfl⟩⟩
  have hUa : Antitone U := fun n m hnm => image_mono (closure_mono (image_mono (cV hnm)))
  have hUz : (0 : FiniteMeasure Z) ∉ U 0 := by
    rintro ⟨w,_,hw⟩
    exact hz (hw ▸ w.property)
  have hUl (n : ℕ) : (d : ℝ≥0∞) < c6 (U n) Z σ (fun v => v.val) := by
    apply (q2 n).trans_le
    apply DN
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨(f x.val).val,⟨f x.val,subset_closure (mem_image_of_mem f x.property),rfl⟩⟩,rfl⟩
  have nR := avD σ U hUc hUn hUa hUz hd0 hUl
  let S : Set (FiniteMeasure Z) := (fun x => (f x).val) '' (⋂ n, C n)
  have hSc : IsCompact S := (avB C hC F ou).image
    (continuous_subtype_val.comp hf)
  have hIS : (⋂ n, U n) ⊆ S := by
    intro v hv
    obtain ⟨w,_,hwv⟩ := mem_iInter.mp hv 0
    have hw : w ∈ ⋂ n, closure (f '' C n) := by
      apply mem_iInter.mpr
      intro n
      obtain ⟨w',hw',he⟩ := mem_iInter.mp hv n
      have heq : w' = w := Subtype.ext (he.trans hwv.symm)
      exact heq ▸ hw'
    rw [← aYh C hC cV F ou f hf] at hw
    obtain ⟨x,hx,hfx⟩ := hw
    exact ⟨x,hx,(congrArg Subtype.val hfx).trans hwv⟩
  refine ⟨S,hSc,?_ ,hcd.trans_le (nR.trans ?_)⟩
  · rintro v ⟨x,_,rfl⟩
    exact mem_range_self x
  · apply DN
    rintro _ ⟨v,rfl⟩
    exact ⟨⟨v.val,hIS v.property⟩,rfl⟩
end Group
section Group
open scoped ENNReal
lemma aEK {Z ι : Type} [MeasurableSpace Z] [Countable ι]
    (σ : Measure Z) (g : ι → Z → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) :
    ∃ h : Z → ℝ≥0∞, Measurable h ∧ (∀ i z, g i z ≤ h z) ∧
      (∫⁻ z, h z ^ 2 ∂σ) = ∑' i, ∫⁻ z, g i z ^ 2 ∂σ := by
  let h : Z → ℝ≥0∞ := fun z => (∑' i, g i z ^ 2) ^ (1/2 : ℝ)
  have hh : Measurable h :=
    (Measurable.tsum (fun i => (hg i).pow_const 2)).pow_const (1/2 : ℝ)
  have hsq (z : Z) : h z ^ 2 = ∑' i, g i z ^ 2 := by
    dsimp only [h]
    rw [← ENNReal.rpow_two,← ENNReal.rpow_mul]
    norm_num
  refine ⟨h,hh,?_,?_⟩
  · intro i z
    have he : (g i z ^ 2) ^ (1/2 : ℝ) = g i z := by
      rw [← ENNReal.rpow_two,← ENNReal.rpow_mul]
      norm_num
    rw [← he]
    exact ENNReal.rpow_le_rpow (ENNReal.le_tsum (f := fun j => g j z ^ 2) i) (by norm_num)
  · simp_rw [hsq]
    exact lintegral_tsum (fun i => ((hg i).pow_const 2).aemeasurable)
end Group
section Group
open scoped ENNReal NNReal
set_option maxHeartbeats 480000 in
lemma aBj
    {Z : Type} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (σ : Measure Z) [IsFiniteMeasure σ] {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (T : Set (FiniteMeasure Z)) (h : Z → ℝ≥0∞), IsCompact T ∧ Measurable h ∧
      (∫⁻ z, h z ^ 2 ∂σ) < ε ∧
      ∀ v : FiniteMeasure Z, v ∉ T → 1 ≤ ∫⁻ z, h z ∂(v : Measure Z) := by
  classical
  obtain ⟨b,hb,SM⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' (Option ℕ)
  obtain ⟨δ,hδ,wd⟩ := ENNReal.exists_nnreal_pos_mul_lt
    (measure_ne_top σ univ) (hb none).ne'
  let c : ℝ≥0 := min δ 1
  have hc : 0 < c := lt_min hδ zero_lt_one
  have hc2 : c ^ 2 ≤ δ := by
    have h1 : c ≤ 1 := min_le_right _ _
    have aWq : c ≤ δ := min_le_left _ _
    calc
      c ^ 2 = c*c := pow_two c
      _ ≤ c := mul_le_of_le_one_right (show (0 : ℝ≥0) ≤ c from zero_le) h1
      _ ≤ δ := aWq
  have aNL : (c : ℝ≥0∞)^2 * σ univ < b none := by
    exact (mul_le_mul_left (by exact_mod_cast hc2) _).trans_lt wd
  let w (n : ℕ) : ℝ≥0 := n+1
  have hw (n : ℕ) : 0 < w n := by simp [w]
  have he (n : ℕ) : ∃ d : ℝ≥0, 0 < d ∧
      (d : ℝ≥0∞) * (w n : ℝ≥0∞)^2 < b (some n) := by
    exact ENNReal.exists_nnreal_pos_mul_lt (by simp) (hb (some n)).ne'
  choose d hd aOk using he
  have hK (n : ℕ) : ∃ K : Set Z, IsCompact K ∧ σ Kᶜ < d n := by
    obtain ⟨K,_,hK,bh⟩ := (MeasurableSet.univ : MeasurableSet (univ : Set Z)).exists_isCompact_sdiff_lt (μ := σ) (ε := (d n : ℝ≥0∞))
      (measure_ne_top σ univ) (by exact_mod_cast (hd n).ne')
    exact ⟨K,hK,by simpa only [← compl_eq_univ_sdiff] using bh⟩
  choose K hK aKF using hK
  let g : Option ℕ → Z → ℝ≥0∞
    | none => fun _ => c
    | some n => (K n)ᶜ.indicator (fun _ => w n)
  have hgm (i : Option ℕ) : Measurable (g i) := by
    cases i with
    | none => exact measurable_const
    | some n => exact measurable_const.indicator (hK n).measurableSet.compl
  have hge (i : Option ℕ) : (∫⁻ z, g i z ^ 2 ∂σ) < b i := by
    cases i with
    | none => simpa [g,lintegral_const] using aNL
    | some n =>
      have heq : (fun z => g (some n) z ^ 2) =
          (K n)ᶜ.indicator (fun _ => (w n : ℝ≥0∞)^2) := by
        funext z
        by_cases hz : z ∈ (K n)ᶜ <;> simp [g,hz]
      rw [heq,lintegral_indicator (hK n).measurableSet.compl]
      simp only [lintegral_const,Measure.restrict_apply_univ]
      exact (mul_le_mul_right (aKF n).le _).trans_lt
        (by simpa only [mul_comm] using aOk n)
  obtain ⟨h,hh,ea,aF⟩ := aEK σ g hgm
  let T : Set (FiniteMeasure Z) :=
    {v | v.mass ≤ c⁻¹ ∧ ∀ n, v (K n)ᶜ ≤ (w n)⁻¹}
  have hu : Tendsto (fun n => (w n)⁻¹) atTop (𝓝 0) := by
    simpa [w,Function.comp_def,Nat.cast_add,Nat.cast_one] using
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).comp (tendsto_add_atTop_nat 1)
  have hTc : IsCompact T :=
    isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le c⁻¹ hu hK (Or.inl inferInstance)
  refine ⟨T,h,hTc,hh,?_,?_⟩
  · rw [aF]
    exact (ENNReal.tsum_le_tsum (fun i => (hge i).le)).trans_lt SM
  · intro v hv
    by_contra hn
    have hi : (∫⁻ z, h z ∂(v : Measure Z)) < 1 := lt_of_not_ge hn
    have hm : v.mass ≤ c⁻¹ := by
      have Gl : (∫⁻ z, g none z ∂(v : Measure Z)) ≤ 1 :=
        (show (∫⁻ z, g none z ∂(v : Measure Z)) ≤ ∫⁻ z, h z ∂(v : Measure Z)
          from lintegral_mono (ea none)).trans hi.le
      have hb : (c : ℝ≥0∞) * (v : Measure Z) univ ≤ 1 := by
        simpa only [g,lintegral_const] using Gl
      rw [← FiniteMeasure.ennreal_mass] at hb
      have hb' : c * v.mass ≤ 1 := by exact_mod_cast hb
      have he : v.mass ≤ 1 / c := (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hb')
      simpa only [one_div] using he
    have ht (n : ℕ) : v (K n)ᶜ ≤ (w n)⁻¹ := by
      have hb := (lintegral_mono (ea (some n)) (μ := (v : Measure Z))).trans hi.le
      change (∫⁻ z, (K n)ᶜ.indicator (fun _ => (w n : ℝ≥0∞)) z ∂(v : Measure Z)) ≤ 1 at hb
      rw [lintegral_indicator (hK n).measurableSet.compl,lintegral_const,
        Measure.restrict_apply_univ,← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hb
      have hb' : w n * v (K n)ᶜ ≤ 1 := by exact_mod_cast hb
      have he : v (K n)ᶜ ≤ 1 / w n := (le_div_iff₀ (hw n)).mpr (by simpa only [mul_comm] using hb')
      simpa only [one_div] using he
    exact hv ⟨hm,ht⟩
end Group
section Group
open scoped ENNReal
lemma aly {A Z : Type} [MeasurableSpace Z]
    (σ : Measure Z) (K : A → FiniteMeasure Z) :
    (c6 A Z σ K) ^ (1/2 : ℝ) =
      ⨅ (h : Z → ℝ≥0∞) (_ : Measurable h)
        (_ : ∀ a, 1 ≤ ∫⁻ z, h z ∂(K a : Measure Z)),
        (∫⁻ z, h z ^ 2 ∂σ) ^ (1/2 : ℝ) := by
  change (ENNReal.orderIsoRpow (1/2) (by norm_num))
    (⨅ (h : Z → ℝ≥0∞) (_ : Measurable h)
      (_ : ∀ a, 1 ≤ ∫⁻ z, h z ∂(K a : Measure Z)), ∫⁻ z, h z^2 ∂σ) = _
  simp only [OrderIso.map_iInf,ENNReal.orderIsoRpow_apply]
lemma a5d {A Z : Type} [MeasurableSpace Z]
    (σ : Measure Z) (K : A → FiniteMeasure Z) (S T : Set A)
    (ay : S ∪ T = univ) :
    (c6 A Z σ K) ^ (1/2 : ℝ) ≤
      (c6 S Z σ (fun a => K a.val)) ^ (1/2 : ℝ) +
      (c6 T Z σ (fun a => K a.val)) ^ (1/2 : ℝ) := by
  rw [aly σ (fun a : S => K a.val),
    aly σ (fun a : T => K a.val)]
  simp_rw [ENNReal.iInf_add,ENNReal.add_iInf]
  apply le_iInf
  intro h
  apply le_iInf
  intro hh
  apply le_iInf
  intro ha
  apply le_iInf
  intro g
  apply le_iInf
  intro hg
  apply le_iInf
  intro ga
  have hsum : ∀ a, 1 ≤ ∫⁻ z, h z+g z ∂(K a : Measure Z) := by
    intro a
    have he : a ∈ S ∪ T := ay ▸ mem_univ a
    rcases he with has | hat
    · exact (ha ⟨a,has⟩).trans (lintegral_mono (fun _ => le_self_add))
    · exact (ga ⟨a,hat⟩).trans (lintegral_mono (fun _ => le_add_self))
  apply (ENNReal.rpow_le_rpow
    (wC σ K (hh.add hg) hsum) (by norm_num)).trans
  simpa only [Pi.add_apply,ENNReal.rpow_two] using
    ENNReal.lintegral_Lp_add_le (μ := σ) hh.aemeasurable hg.aemeasurable (p := (2 : ℝ)) (by norm_num)
lemma aBo
    {A Z : Type} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (σ : Measure Z) [IsFiniteMeasure σ] (K : A → FiniteMeasure Z)
    {c : ℝ≥0∞} (hc : c < c6 A Z σ K) :
    ∃ T : Set (FiniteMeasure Z), IsCompact T ∧
      c < c6 {a | K a ∈ T} Z σ (fun a => K a.val) := by
  have hr := ENNReal.rpow_lt_rpow hc (by norm_num : (0 : ℝ) < 1/2)
  obtain ⟨δ,hδ,aWy⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hr
  have he : (0 : ℝ≥0∞) < (δ : ℝ≥0∞)^2 := by positivity
  obtain ⟨T,h,hT,hh,aF,ui⟩ := aBj σ he
  refine ⟨T,hT,?_⟩
  let S : Set A := {a | K a ∈ T}
  have aI : c6 (Sᶜ : Set A) Z σ (fun a => K a.val) < (δ : ℝ≥0∞)^2 := by
    exact (wC σ (fun a : (Sᶜ : Set A) => K a.val) hh
      (fun a => ui (K a.val) a.property)).trans_lt aF
  have aMI : (c6 (Sᶜ : Set A) Z σ (fun a => K a.val)) ^ (1/2 : ℝ) ≤ δ := by
    have hb := ENNReal.rpow_le_rpow aI.le (by norm_num : (0 : ℝ) ≤ 1/2)
    simpa only [← ENNReal.rpow_two,← ENNReal.rpow_mul,
      show (2 : ℝ)*(1/2)=1 by norm_num,ENNReal.rpow_one] using hb
  by_contra hn
  have cj : c6 S Z σ (fun a => K a.val) ≤ c := le_of_not_gt hn
  have kP := a5d σ K S Sᶜ (union_compl_self S)
  have hbound : (c6 A Z σ K) ^ (1/2 : ℝ) ≤ c ^ (1/2 : ℝ) + δ :=
    kP.trans (add_le_add (ENNReal.rpow_le_rpow cj (by norm_num)) aMI)
  exact (not_lt_of_ge hbound) aWy
end Group
section Group
open TopologicalSpace
open scoped ENNReal NNReal
set_option maxHeartbeats 480000 in
lemma aBp
    {A Z : Type} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (σ : Measure Z) [IsFiniteMeasure σ] (K : A → FiniteMeasure Z)
    (hK : ∀ a, K a ≠ 0) {c : ℝ≥0∞}
    (hc : c < c6 A Z σ K) :
    ∃ T : Set (FiniteMeasure Z), IsCompact T ∧ (0 : FiniteMeasure Z) ∉ T ∧
      c < c6 {a | K a ∈ T} Z σ (fun a => K a.val) := by
  obtain ⟨T,hT,eY⟩ := aBo σ K hc
  let B : Set A := {a | K a ∈ T}
  let S : ℕ → Set B := fun n => {a | 1/((n:ℝ)+1) ≤ ((K a.val).mass : ℝ)}
  have hm : Monotone S := by
    intro n m hnm a ha
    have aRe : (n:ℝ)+1 ≤ (m:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hnm 1
    exact (one_div_le_one_div_of_le (by positivity : 0 < (n:ℝ)+1) aRe).trans ha
  have hu : ∀ a : B, ∃ n, a ∈ S n := by
    intro a
    have ik : 0 < ((K a.val).mass : ℝ) := by
      exact_mod_cast (pos_iff_ne_zero.mpr ((FiniteMeasure.mass_nonzero_iff (K a.val)).mpr (hK a.val)))
    obtain ⟨n,hn⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds ik)).exists
    exact ⟨n,hn.le⟩
  rw [alw σ (fun a : B => K a.val) S hm hu] at eY
  obtain ⟨N,hN⟩ := lt_iSup_iff.mp eY
  let T' : Set (FiniteMeasure Z) := T ∩ {v | 1/((N:ℝ)+1) ≤ (v.mass : ℝ)}
  have hT' : IsCompact T' := hT.inter_right
    (isClosed_le continuous_const (NNReal.continuous_coe.comp FiniteMeasure.continuous_mass))
  have hz : (0 : FiniteMeasure Z) ∉ T' := by
    intro h
    have hp : 0 < 1/((N:ℝ)+1) := by positivity
    have hn : 1/((N:ℝ)+1) ≤ 0 := by simpa using h.2
    exact (not_le_of_gt hp) hn
  refine ⟨T',hT',hz,?_⟩
  have heq : range (fun a : S N => K a.val.val) =
      range (fun a : {a | K a ∈ T'} => K a.val) := by
    ext v
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨⟨a.val.val,a.val.property,a.property⟩,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨⟨⟨a.val,a.property.1⟩,a.property.2⟩,rfl⟩
  exact hN.trans_eq (Xs σ _ _ heq)
end Group
section Group
open TopologicalSpace
open scoped ENNReal
lemma aBw
    {A Z : Type} [MeasurableSpace A] [StandardBorelSpace A]
    [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (σ : Measure Z) [IsFiniteMeasure σ] (K : A → FiniteMeasure Z) (hKm : Measurable K)
    (hK : ∀ a, K a ≠ 0) {c : ℝ≥0∞}
    (hc : c < c6 A Z σ K) :
    ∃ S : Set (FiniteMeasure Z), IsCompact S ∧ S ⊆ range K ∧
      c < c6 S Z σ (fun v => v.val) := by
  classical
  obtain ⟨T,hT,hTz,eY⟩ := aBp σ K hK hc
  let B : Set A := {a | K a ∈ T}
  have hBm : MeasurableSet B := hKm (P3 hT)
  let : StandardBorelSpace B := hBm.standardBorel
  let := upgradeStandardBorel B
  let : BorelSpace T := abR hT
  let : PolishSpace T := P4 hT
  let f : B → T := fun a => ⟨K a.val,a.property⟩
  have hfm : Measurable f := (hKm.comp measurable_subtype_coe).subtype_mk
  obtain ⟨t,hle,hfc,ht⟩ := hfm.exists_continuous
  have hbe : @BorelSpace B t inferInstance := by
    constructor
    rw [eq_borel_upgradeStandardBorel B,borel_eq_borel_of_le ht _ hle]
    infer_instance
  let : TopologicalSpace B := t
  let : PolishSpace B := ht
  let : BorelSpace B := hbe
  let := upgradeIsCompletelyMetrizable B
  cases isEmpty_or_nonempty B with
  | inl hB =>
    have hz := Xu σ (fun a : B => K a.val)
    rw [hz] at eY
    exact (not_lt_of_ge bot_le eY).elim
  | inr hB =>
    obtain ⟨S,hS,hSf,hSc⟩ := aBx σ hT hTz f hfc eY
    refine ⟨S,hS,?_,hSc⟩
    rintro v hv
    obtain ⟨a,ha⟩ := hSf hv
    exact ⟨a.val,ha⟩
end Group
section Group
open scoped ENNReal NNReal
set_option maxHeartbeats 480000 in
lemma avE
    {Z : Type} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (σ : Measure Z) [IsFiniteMeasure σ] {S : Set (FiniteMeasure Z)}
    (hS : IsCompact S) (hne : S.Nonempty) (hz : (0 : FiniteMeasure Z) ∉ S)
    (c : ℝ≥0) (hc : 0 < c)
    (eY : (c : ℝ≥0∞) < c6 S Z σ (fun v => v.val)) :
    ∃ (η : ProbabilityMeasure (FiniteMeasure Z)) (q : Z → ℝ≥0∞),
      Measurable q ∧ (∀ᵐ v ∂(η : Measure (FiniteMeasure Z)), v ∈ S) ∧
      (∀ E, MeasurableSet E →
        (∫⁻ v, (v : Measure Z) E ∂(η : Measure (FiniteMeasure Z))) = σ.withDensity q E) ∧
      (∫⁻ z, q z^2 ∂σ) ≤ (c : ℝ≥0∞)⁻¹ := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hcr : (0 : ℝ) < c := hc
  have rU : 0 < Real.sqrt (c : ℝ) := Real.sqrt_pos.mpr hcr
  have hsq : (Real.sqrt (c : ℝ))^2 = c := Real.sq_sqrt c.coe_nonneg
  have hm : ENNReal.ofReal ((Real.sqrt (c : ℝ))^2) <
      c6 S Z σ (fun v => v.val) := by simpa only [hsq,ENNReal.ofReal_coe_nnreal] using eY
  obtain ⟨P,q,hq,f8,he⟩ :=
    aBm σ hS hne hz (Real.sqrt (c : ℝ)) rU hm
  have fL : Measurable (fun v : S => v.val) := measurable_subtype_coe
  let η : ProbabilityMeasure (FiniteMeasure Z) := P.map fL.aemeasurable
  refine ⟨η,q,hq,?_,?_,?_⟩
  · change ∀ᵐ v ∂(P : Measure S).map (fun v : S => v.val), v ∈ S
    apply (ae_map_iff fL.aemeasurable (P3 hS)).mpr
    exact Eventually.of_forall (fun v => v.property)
  · intro E hE
    change (∫⁻ v, (v : Measure Z) E ∂(P : Measure S).map (fun v : S => v.val)) = _
    have hev : Measurable (fun v : FiniteMeasure Z => (v : Measure Z) E) :=
      (Measure.measurable_coe hE).comp measurable_subtype_coe
    rw [lintegral_map hev fL]
    rw [← abJ P hE,f8]
  · refine he.trans_eq ?_
    rw [inv_pow,hsq,ENNReal.ofReal_inv_of_pos hcr,ENNReal.ofReal_coe_nnreal]
lemma a5h
    (A Z : Type) [MeasurableSpace A] [StandardBorelSpace A]
    [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z] :
    mw A Z := by
  classical
  intro K hK σ hσ c hc eY
  let : IsFiniteMeasure σ := hσ
  let : MeasurableSingletonClass (FiniteMeasure Z) :=
    ⟨fun v => P3 isCompact_singleton⟩
  by_cases hz : (0 : FiniteMeasure Z) ∈ range K
  · let η : ProbabilityMeasure (FiniteMeasure Z) := ⟨Measure.dirac 0,inferInstance⟩
    refine ⟨η,fun _ => 0,measurable_const,?_,?_,?_⟩
    · change ∀ᵐ v ∂Measure.dirac (0 : FiniteMeasure Z), v ∈ range K
      filter_upwards [ae_eq_dirac (fun v : FiniteMeasure Z => v)] with v hv
      rw [hv]
      exact hz
    · intro E hE
      change (∫⁻ v : FiniteMeasure Z, (v : Measure Z) E ∂Measure.dirac 0) = σ.withDensity (fun _ => 0) E
      simp
    · simp
  · have GX : ∀ a, K a ≠ 0 := by
      intro a ha
      exact hz ⟨a,ha⟩
    obtain ⟨S,hS,hSK,hSm⟩ := aBw σ K hK GX eY
    have hSn : S.Nonempty := by
      by_contra hn
      let : IsEmpty S := ⟨fun x => hn ⟨x.val,x.property⟩⟩
      rw [Xu] at hSm
      exact (not_lt_of_ge bot_le) hSm
    have hSz : (0 : FiniteMeasure Z) ∉ S := fun h => hz (hSK h)
    obtain ⟨η,q,hq,gJ,f8,he⟩ := avE σ hS hSn hSz c hc hSm
    exact ⟨η,q,hq,gJ.mono (fun v hv => hSK hv),f8,he⟩
end Group
end OMA.S_arxiv_2603_15098
end Work

open OMA.S_arxiv_2603_15098 in
theorem OMA.solution : OMA.R_arxiv_2603_15098_R2_H4_R1_H1_R1.H2 := by
  intro A Z _ _ _ _ _ _
  exact a5h A Z
