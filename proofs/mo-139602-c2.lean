import OMAStatements.S_mo_139602_c2
import Mathlib

/-!
Lean proof for mo-139602-c2: every invariant probability measure of a Markov kernel on a Polish
space has an ergodic decomposition, so ergodic measures exist, and two different invariant
measures give two different ergodic ones. The result is Dynkin's (1978) and Worm and Hille's
(2011); only this Lean proof is ours.

Route. The Markov operator is a contraction on L2 of an invariant measure (piece A), its fixed
functions are measurable for the invariant sigma-algebra (piece A), and the conditional measures
for that sigma-algebra are invariant (piece B). The mean ergodic theorem identifies the limit of
the averages with the conditional expectation on the invariant sigma-algebra (piece C). For a
countable generating family of sets, a subsequence of the averages converges almost surely; the
limit is constant on almost every conditional measure, so each conditional measure makes every
generating set independent of its own invariant sets, which forces those sets to have measure
0 or 1 (piece D). Gluing the conditional measures into a kernel gives the three parts.
-/

namespace OMA.P139602

open MeasureTheory ProbabilityTheory Filter Topology

variable {X : Type*} [mX : MeasurableSpace X]

/-- Same as the statement file. -/
def InvSet (κ : Kernel X X) (μ : Measure X) (A : Set X) : Prop :=
  MeasurableSet A ∧ ∀ᵐ x ∂μ, κ x A = A.indicator 1 x

/-- Same as the statement file. -/
def IsErgodic (κ : Kernel X X) (ν : Measure X) : Prop :=
  IsProbabilityMeasure ν ∧ κ.Invariant ν ∧ ∀ A, InvSet κ ν A → ν A = 0 ∨ ν A = 1

/-- The invariant σ-algebra of `κ` and `μ`. -/
def invSigma (κ : Kernel X X) (μ : Measure X) : MeasurableSpace X :=
  MeasurableSpace.generateFrom {A | InvSet κ μ A}

/-- The Markov operator on functions. -/
noncomputable def P (κ : Kernel X X) (f : X → ℝ) : X → ℝ := fun x => ∫ y, f y ∂κ x

/-- Ergodic averages `(1/N) Σ_{n<N} P^n f` (zero for `N = 0`). -/
noncomputable def avg (κ : Kernel X X) (N : ℕ) (f : X → ℝ) : X → ℝ :=
  fun x => (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (P κ)^[n] f x

/-- Bounded measurable real functions. -/
def BddMeas (f : X → ℝ) : Prop := Measurable f ∧ ∃ C, ∀ x, |f x| ≤ C

end OMA.P139602

-- mo-139602-c2, lane B (invariant sigma-algebra; conditional measures are invariant).
-- Paste after the shared definitions of Interfaces.lean; delete the sorried B1_sigma and
-- B2_condInvariant there. New names end in _B or _L1.

namespace OMA.P139602

open MeasureTheory ProbabilityTheory Filter Topology

variable {X : Type*} [mX : MeasurableSpace X]

section laneB

variable (κ : Kernel X X) [IsMarkovKernel κ] (μ : Measure X) [IsProbabilityMeasure μ]

lemma invSet_empty_B : InvSet κ μ ∅ :=
  ⟨MeasurableSet.empty, Filter.Eventually.of_forall fun x => by simp⟩

lemma invSet_compl_B {A : Set X} (hA : InvSet κ μ A) : InvSet κ μ Aᶜ := by
  refine ⟨hA.1.compl, ?_⟩
  filter_upwards [hA.2] with x hx
  rw [measure_compl hA.1 (measure_ne_top _ _), measure_univ, hx]
  by_cases h : x ∈ A <;> simp [h]

lemma invSet_iUnion_B {A : ℕ → Set X} (hA : ∀ i, InvSet κ μ (A i)) :
    InvSet κ μ (⋃ i, A i) := by
  refine ⟨MeasurableSet.iUnion fun i => (hA i).1, ?_⟩
  have h : ∀ᵐ x ∂μ, ∀ i, κ x (A i) = (A i).indicator 1 x := ae_all_iff.2 fun i => (hA i).2
  filter_upwards [h] with x hx
  by_cases hm : x ∈ ⋃ i, A i
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hm
    rw [Set.indicator_of_mem hm]
    apply le_antisymm prob_le_one
    calc (1 : ENNReal) = κ x (A i) := by rw [hx i, Set.indicator_of_mem hi]; rfl
      _ ≤ κ x (⋃ i, A i) := measure_mono (Set.subset_iUnion _ i)
  · rw [Set.indicator_of_notMem hm]
    apply le_antisymm _ bot_le
    calc κ x (⋃ i, A i) ≤ ∑' i, κ x (A i) := measure_iUnion_le _
      _ = 0 := by
        refine ENNReal.tsum_eq_zero.2 fun i => ?_
        rw [hx i, Set.indicator_of_notMem fun h => hm (Set.mem_iUnion.2 ⟨i, h⟩)]

theorem B1_sigma_L1 :
    invSigma κ μ ≤ mX ∧ ∀ A, MeasurableSet[invSigma κ μ] A → InvSet κ μ A := by
  have key : ∀ A, MeasurableSet[invSigma κ μ] A → InvSet κ μ A := by
    intro A hA
    induction hA with
    | basic s hs => exact hs
    | empty => exact invSet_empty_B κ μ
    | compl s _ ih => exact invSet_compl_B κ μ ih
    | iUnion f _ ih => exact invSet_iUnion_B κ μ ih
  exact ⟨fun A hA => (key A hA).1, key⟩

/-- On an invariant set, integrating `κ · A` gives the measure of `A ∩ B`. -/
lemma setLIntegral_invSet_B (hμ : κ.Invariant μ) {B A : Set X} (hB : InvSet κ μ B)
    (hA : MeasurableSet A) : ∫⁻ x in B, κ x A ∂μ = μ (A ∩ B) := by
  have h1 : ∫⁻ x in B, κ x A ∂μ = ∫⁻ x, κ x (A ∩ B) ∂μ := by
    rw [← lintegral_indicator hB.1]
    apply lintegral_congr_ae
    filter_upwards [hB.2] with x hx
    by_cases h : x ∈ B
    · rw [Set.indicator_of_mem h]
      have hc : κ x Bᶜ = 0 := by
        rw [measure_compl hB.1 (measure_ne_top _ _), measure_univ, hx, Set.indicator_of_mem h]
        simp
      apply le_antisymm
      · calc κ x A ≤ κ x (A ∩ B ∪ Bᶜ) := measure_mono fun y hy => by
              by_cases hyB : y ∈ B
              · exact Or.inl ⟨hy, hyB⟩
              · exact Or.inr hyB
          _ ≤ κ x (A ∩ B) + κ x Bᶜ := measure_union_le _ _
          _ = κ x (A ∩ B) := by rw [hc, add_zero]
      · exact measure_mono Set.inter_subset_left
    · rw [Set.indicator_of_notMem h]
      symm
      apply le_antisymm _ bot_le
      calc κ x (A ∩ B) ≤ κ x B := measure_mono Set.inter_subset_right
        _ = 0 := by rw [hx, Set.indicator_of_notMem h]
  rw [h1, ← Measure.bind_apply (hA.inter hB.1) κ.measurable.aemeasurable]
  unfold Kernel.Invariant at hμ
  rw [hμ]

end laneB

section laneB2

variable [TopologicalSpace X] [PolishSpace X] [BorelSpace X]
  (κ : Kernel X X) [IsMarkovKernel κ] (μ : Measure X) [IsProbabilityMeasure μ]

/-- Disintegration identity for the conditional kernel, in `lintegral` form. -/
lemma setLIntegral_condExpKernel_B {f : X → ENNReal} (hf : Measurable f) {B : Set X}
    (hB : MeasurableSet[invSigma κ μ] B) :
    ∫⁻ x in B, (∫⁻ y, f y ∂(condExpKernel μ (invSigma κ μ) x))
      ∂(μ.trim (B1_sigma_L1 κ μ).1) = ∫⁻ x in B, f x ∂μ := by
  have hm := (B1_sigma_L1 κ μ).1
  have hprod := compProd_trim_condExpKernel (μ := μ) hm
  have hB1 : Measurable[invSigma κ μ] (B.indicator (1 : X → ENNReal)) :=
    measurable_const.indicator hB
  have hg : Measurable[(invSigma κ μ).prod mX]
      fun p : X × X => B.indicator (1 : X → ENNReal) p.1 * f p.2 :=
    (hB1.comp measurable_fst).mul (hf.comp measurable_snd)
  have e1 := Measure.lintegral_compProd (μ := μ.trim hm)
    (κ := condExpKernel μ (invSigma κ μ)) hg
  have hd : @Measurable X (X × X) mX ((invSigma κ μ).prod mX) Function.diag :=
    (measurable_id'' hm).prodMk measurable_id
  rw [hprod, @lintegral_map X (X × X) mX ((invSigma κ μ).prod mX) μ _ _ hg hd] at e1
  simp only [Function.diag] at e1
  rw [← lintegral_indicator hB, ← lintegral_indicator (hm B hB)]
  have e2 : ∀ x, B.indicator (fun x => ∫⁻ y, f y ∂(condExpKernel μ (invSigma κ μ) x)) x =
      ∫⁻ y, B.indicator 1 x * f y ∂(condExpKernel μ (invSigma κ μ) x) := by
    intro x
    rw [lintegral_const_mul' _ _ (by by_cases h : x ∈ B <;> simp [h])]
    by_cases h : x ∈ B <;> simp [h]
  have e3 : ∀ x, B.indicator f x = B.indicator 1 x * f x := by
    intro x; by_cases h : x ∈ B <;> simp [h]
  simp_rw [e2, e3]
  exact e1.symm
/-- The rectangle values of both composition-products. -/
lemma rect_B (hμ : κ.Invariant μ) {B A : Set X} (hB : MeasurableSet[invSigma κ μ] B)
    (hA : MeasurableSet A) :
    (μ.trim (B1_sigma_L1 κ μ).1 ⊗ₘ (κ ∘ₖ condExpKernel μ (invSigma κ μ))) (B ×ˢ A)
      = μ (A ∩ B) ∧
    (μ.trim (B1_sigma_L1 κ μ).1 ⊗ₘ condExpKernel μ (invSigma κ μ)) (B ×ˢ A) = μ (A ∩ B) := by
  have hm := (B1_sigma_L1 κ μ).1
  have hBI : InvSet κ μ B := (B1_sigma_L1 κ μ).2 B hB
  constructor
  · rw [Measure.compProd_apply_prod hB hA]
    simp_rw [Kernel.comp_apply' _ _ _ hA]
    rw [setLIntegral_condExpKernel_B κ μ (κ.measurable_coe hA) hB]
    exact setLIntegral_invSet_B κ μ hμ hBI hA
  · rw [Measure.compProd_apply_prod hB hA]
    have e : ∀ x, condExpKernel μ (invSigma κ μ) x A =
        ∫⁻ y, A.indicator 1 y ∂(condExpKernel μ (invSigma κ μ) x) := fun x =>
      (lintegral_indicator_one hA).symm
    simp_rw [e]
    rw [setLIntegral_condExpKernel_B κ μ (measurable_one.indicator hA) hB,
      lintegral_indicator_one hA, Measure.restrict_apply hA]

theorem B2_condInvariant_L1 (hμ : κ.Invariant μ) :
    ∀ᵐ x ∂μ, κ.Invariant (condExpKernel μ (invSigma κ μ) x) := by
  have hm := (B1_sigma_L1 κ μ).1
  have h : μ.trim hm ⊗ₘ (κ ∘ₖ condExpKernel μ (invSigma κ μ))
      = μ.trim hm ⊗ₘ condExpKernel μ (invSigma κ μ) := by
    refine ext_of_generate_finite
      (Set.image2 (· ×ˢ ·) {s : Set X | MeasurableSet[invSigma κ μ] s} {t : Set X | MeasurableSet t})
      (@generateFrom_prod X X (invSigma κ μ) mX).symm
      (@isPiSystem_prod X X (invSigma κ μ) mX) ?_ ?_
    · rintro _ ⟨B, hB, A, hA, rfl⟩
      rw [(rect_B κ μ hμ hB hA).1, (rect_B κ μ hμ hB hA).2]
    · rw [← Set.univ_prod_univ, (rect_B κ μ hμ MeasurableSet.univ MeasurableSet.univ).1,
        (rect_B κ μ hμ MeasurableSet.univ MeasurableSet.univ).2]
  have h2 := Kernel.ae_eq_of_compProd_eq h
  filter_upwards [ae_of_ae_trim hm h2] with x hx
  unfold Kernel.Invariant
  rw [← Kernel.comp_apply, hx]

end laneB2

section laneBpieces

variable (κ : Kernel X X) [IsMarkovKernel κ] (μ : Measure X) [IsProbabilityMeasure μ]

theorem B1_sigma (hμ : κ.Invariant μ) :
    invSigma κ μ ≤ mX ∧ ∀ A, MeasurableSet[invSigma κ μ] A → InvSet κ μ A :=
  B1_sigma_L1 κ μ

theorem B2_condInvariant [TopologicalSpace X] [PolishSpace X] [BorelSpace X]
    (hμ : κ.Invariant μ) :
    ∀ᵐ x ∂μ, κ.Invariant (condExpKernel μ (invSigma κ μ) x) :=
  B2_condInvariant_L1 κ μ hμ

end laneBpieces


end OMA.P139602

namespace OMA.P139602

open MeasureTheory ProbabilityTheory Filter Topology

variable {X : Type*} [mX : MeasurableSpace X]

section pieces

variable (κ : Kernel X X) [IsMarkovKernel κ] (μ : Measure X) [IsProbabilityMeasure μ]

/-! Lane A (lane 2): the Markov operator on L² and its fixed points. -/

lemma A_ae (hμ : κ.Invariant μ) {p : X → Prop} (h : ∀ᵐ y ∂μ, p y) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂κ x, p y := by
  rw [← hμ.def] at h
  exact Measure.ae_ae_of_ae_comp h

lemma A_congr (hμ : κ.Invariant μ) {f g : X → ℝ} (hfg : f =ᵐ[μ] g) :
    P κ f =ᵐ[μ] P κ g := by
  filter_upwards [A_ae κ μ hμ hfg] with x hx
  exact integral_congr_ae hx

lemma A_int (hμ : κ.Invariant μ) {f : X → ℝ} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Integrable f (κ x) := by
  rw [← hμ.def] at hf
  exact Measure.ae_integrable_of_integrable_comp hf

lemma A_integral (hμ : κ.Invariant μ) {f : X → ℝ} (hf : Integrable f μ) :
    ∫ x, P κ f x ∂μ = ∫ x, f x ∂μ := by
  have h1 : Integrable f (κ ∘ₘ μ) := by rwa [hμ.def]
  rw [Measure.comp_eq_comp_const_apply] at h1
  have := Kernel.integral_comp h1
  rw [← Measure.comp_eq_comp_const_apply, hμ.def, Kernel.const_apply] at this
  exact this.symm

/-- Jensen for the square on a probability measure. -/
lemma A_jensen (ν : Measure X) [IsProbabilityMeasure ν] {f : X → ℝ} (hf : Integrable f ν)
    (hf2 : Integrable (fun y => f y ^ 2) ν) :
    (∫ y, f y ∂ν) ^ 2 ≤ ∫ y, f y ^ 2 ∂ν := by
  set c := ∫ y, f y ∂ν
  have h0 : 0 ≤ ∫ y, (f y - c) ^ 2 ∂ν := integral_nonneg fun y => sq_nonneg _
  have hexp : ∫ y, (f y - c) ^ 2 ∂ν = ∫ y, f y ^ 2 ∂ν - c ^ 2 := by
    have e : (fun y => (f y - c) ^ 2) = fun y => (f y ^ 2 + (-(2 * c)) * f y) + c ^ 2 := by
      funext y; ring
    rw [e, integral_add ?_ (integrable_const _),
      integral_add hf2 (hf.const_mul _), integral_const_mul, integral_const]
    · simp only [probReal_univ, smul_eq_mul]
      ring
    · exact hf2.add (hf.const_mul _)
  linarith

lemma A_sq (hμ : κ.Invariant μ) {f : X → ℝ} (hm : StronglyMeasurable f) (hL : MemLp f 2 μ) :
    MemLp (P κ f) 2 μ ∧ ∫ x, P κ f x ^ 2 ∂μ ≤ ∫ x, f x ^ 2 ∂μ := by
  have hf2 : Integrable (fun y => f y ^ 2) μ := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).1 hL
  have hf1 : Integrable f μ := hL.integrable one_le_two
  have hPm : StronglyMeasurable (P κ f) := hm.integral_kernel
  have hP2m : StronglyMeasurable (P κ (fun y => f y ^ 2)) := (hm.pow 2).integral_kernel
  have hle : ∀ᵐ x ∂μ, P κ f x ^ 2 ≤ P κ (fun y => f y ^ 2) x := by
    filter_upwards [A_int κ μ hμ hf1, A_int κ μ hμ hf2] with x h1 h2
    exact A_jensen (κ x) h1 h2
  have hPint : Integrable (P κ (fun y => f y ^ 2)) μ := by
    have h2 : Integrable (fun y => f y ^ 2) (κ ∘ₘ μ) := by rwa [hμ.def]
    refine (Measure.integrable_integral_norm_of_integrable_comp h2).congr (ae_of_all _ fun x => ?_)
    simp only [P, Real.norm_eq_abs, abs_pow, sq_abs]
  have hsq : Integrable (fun x => P κ f x ^ 2) μ := by
    refine Integrable.mono' hPint (hPm.pow 2).aestronglyMeasurable ?_
    filter_upwards [hle] with x hx
    simpa [Real.norm_eq_abs, abs_pow, sq_abs] using hx
  refine ⟨(memLp_two_iff_integrable_sq hPm.aestronglyMeasurable).2 hsq, ?_⟩
  calc ∫ x, P κ f x ^ 2 ∂μ ≤ ∫ x, P κ (fun y => f y ^ 2) x ∂μ := integral_mono_ae hsq hPint hle
    _ = ∫ x, f x ^ 2 ∂μ := A_integral κ μ hμ hf2

/-- The L² norm in terms of the integral of the square. -/
lemma A_norm {g : X → ℝ} (hg : MemLp g 2 μ) :
    (eLpNorm g 2 μ).toReal = (∫ x, g x ^ 2 ∂μ) ^ (1 / (2 : ℝ)) := by
  rw [hg.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofReal (by positivity)]
  simp [Real.norm_eq_abs, sq_abs]

theorem A1_L2 (hμ : κ.Invariant μ) :
    ∃ T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, ‖T‖ ≤ 1 ∧
      ∀ f : Lp ℝ 2 μ, (T f : X → ℝ) =ᵐ[μ] P κ (f : X → ℝ) := by
  have hS : ∀ f : Lp ℝ 2 μ, MemLp (P κ (f : X → ℝ)) 2 μ := fun f =>
    (A_sq κ μ hμ (Lp.stronglyMeasurable f) (Lp.memLp f)).1
  have hI : ∀ f : Lp ℝ 2 μ, ∀ᵐ x ∂μ, Integrable (f : X → ℝ) (κ x) := fun f =>
    A_int κ μ hμ ((Lp.memLp f).integrable one_le_two)
  let L : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun f => (hS f).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        filter_upwards [A_congr κ μ hμ (Lp.coeFn_add f g), hI f, hI g] with x hx h1 h2
        rw [hx]
        simp only [P, Pi.add_apply]
        exact integral_add h1 h2
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        filter_upwards [A_congr κ μ hμ (Lp.coeFn_smul c f)] with x hx
        rw [hx]
        simp only [P, Pi.smul_apply, smul_eq_mul]
        exact integral_const_mul c _ }
  have hb : ∀ f : Lp ℝ 2 μ, ‖L f‖ ≤ 1 * ‖f‖ := fun f => by
    have h := (A_sq κ μ hμ (Lp.stronglyMeasurable f) (Lp.memLp f)).2
    show ‖(hS f).toLp _‖ ≤ 1 * ‖f‖
    rw [Lp.norm_toLp, one_mul, Lp.norm_def, A_norm μ (hS f), A_norm μ (Lp.memLp f)]
    exact Real.rpow_le_rpow (integral_nonneg fun x => sq_nonneg _) h (by norm_num)
  refine ⟨L.mkContinuous 1 hb, LinearMap.mkContinuous_norm_le _ zero_le_one hb, fun f => ?_⟩
  exact MemLp.coeFn_toLp (hS f)

theorem A2_fixed (hμ : κ.Invariant μ) (h : X → ℝ) (hm : Measurable h) (hL : MemLp h 2 μ)
    (hfix : P κ h =ᵐ[μ] h) (q : ℝ) :
    ∃ A, InvSet κ μ A ∧ A =ᵐ[μ] {x | q < h x} := by
  have hh2 : Integrable (fun y => h y ^ 2) μ :=
    (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).1 hL
  have hh1 : Integrable h μ := hL.integrable one_le_two
  have hPint : Integrable (P κ (fun y => h y ^ 2)) μ := by
    have h2 : Integrable (fun y => h y ^ 2) (κ ∘ₘ μ) := by rwa [hμ.def]
    refine (Measure.integrable_integral_norm_of_integrable_comp h2).congr (ae_of_all _ fun x => ?_)
    simp only [P, Real.norm_eq_abs, abs_pow, sq_abs]
  set V : X → ℝ := fun x => ∫ y, (h y - h x) ^ 2 ∂κ x with hV
  have hVeq : V =ᵐ[μ] fun x => P κ (fun y => h y ^ 2) x - h x ^ 2 := by
    filter_upwards [A_int κ μ hμ hh1, A_int κ μ hμ hh2, hfix] with x h1 h2 hx
    have e : (fun y => (h y - h x) ^ 2) = fun y => (h y ^ 2 + (-(2 * h x)) * h y) + h x ^ 2 := by
      funext y; ring
    simp only [hV]
    have hx' : ∫ y, h y ∂κ x = h x := hx
    rw [e, integral_add ?_ (integrable_const _),
      integral_add h2 (h1.const_mul _), integral_const_mul, integral_const]
    · simp only [probReal_univ, smul_eq_mul, hx', P]
      ring
    · exact h2.add (h1.const_mul _)
  have hVint : Integrable V μ := (hPint.sub hh2).congr hVeq.symm
  have hV0 : ∫ x, V x ∂μ = 0 := by
    rw [integral_congr_ae hVeq, integral_sub hPint hh2, A_integral κ μ hμ hh2, sub_self]
  have hVnn : 0 ≤ᵐ[μ] V := ae_of_all _ fun x => integral_nonneg fun y => sq_nonneg _
  have hVz : V =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hVnn hVint).1 hV0
  have hgood : ∀ᵐ x ∂μ, ∀ᵐ y ∂κ x, h y = h x := by
    filter_upwards [hVz, A_int κ μ hμ hh1, A_int κ μ hμ hh2] with x hx h1 h2
    have hint : Integrable (fun y => (h y - h x) ^ 2) (κ x) := by
      have e : (fun y => (h y - h x) ^ 2) = fun y => (h y ^ 2 + (-(2 * h x)) * h y) + h x ^ 2 := by
        funext y; ring
      rw [e]
      exact (h2.add (h1.const_mul _)).add (integrable_const _)
    have := (integral_eq_zero_iff_of_nonneg (fun y => sq_nonneg (h y - h x)) hint).1 hx
    filter_upwards [this] with y hy
    have : (h y - h x) ^ 2 = 0 := hy
    nlinarith [sq_nonneg (h y - h x)]
  refine ⟨{x | q < h x}, ⟨measurableSet_lt measurable_const hm, ?_⟩, EventuallyEq.rfl⟩
  filter_upwards [hgood] with x hx
  have hs : {y | q < h y} =ᵐ[κ x] ({_y | q < h x} : Set X) :=
    eventuallyEq_set.2 (hx.mono fun y hy => by simp [hy])
  rw [measure_congr hs]
  by_cases hq : q < h x
  · simp [hq, Set.indicator]
  · simp [hq, Set.indicator]


/-! Lane C. -/


lemma C_null (hμ : κ.Invariant μ) {S : Set X} (hS : MeasurableSet S) (h0 : μ S = 0) :
    ∀ᵐ x ∂μ, κ x S = 0 := by
  have h1 : ∫⁻ x, κ x S ∂μ = 0 := by
    rw [← Measure.bind_apply hS κ.measurable.aemeasurable, hμ.def, h0]
  exact (lintegral_eq_zero_iff (κ.measurable_coe hS)).1 h1

lemma C_nullInv (hμ : κ.Invariant μ) {S : Set X} (hS : MeasurableSet S) (h0 : μ S = 0) :
    InvSet κ μ S := by
  refine ⟨hS, ?_⟩
  filter_upwards [C_null κ μ hμ hS h0, measure_eq_zero_iff_ae_notMem.1 h0] with x hx hxS
  rw [hx, Set.indicator_of_notMem hxS]

lemma C_Pcongr (hμ : κ.Invariant μ) {h₁ h₂ : X → ℝ} (h : h₁ =ᵐ[μ] h₂) :
    P κ h₁ =ᵐ[μ] P κ h₂ := by
  obtain ⟨S, hsub, hS, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  filter_upwards [C_null κ μ hμ hS h0] with x hx
  unfold P
  apply integral_congr_ae
  rw [Filter.EventuallyEq, ae_iff]
  exact measure_mono_null (fun y hy => hsub hy) hx

lemma C_integral_P (hμ : κ.Invariant μ) {G : X → ℝ} (hG : Integrable G μ) :
    ∫ x, P κ G x ∂μ = ∫ x, G x ∂μ := by
  have hG' : Integrable G (μ.bind κ) := by rwa [hμ.def]
  have hG2 : Integrable (fun p : X × X => G p.2) (μ ⊗ₘ κ) :=
    (Measure.integrable_compProd_snd_iff hG'.1).2 hG'
  unfold P
  conv_rhs => rw [← hμ.def]
  rw [← Measure.snd_compProd μ κ, Measure.snd,
    integral_map measurable_snd.aemeasurable (by rw [← Measure.snd, Measure.snd_compProd]; exact hG'.1),
    Measure.integral_compProd hG2]

lemma C_setIntegral_P (hμ : κ.Invariant μ) {B : Set X} (hB : InvSet κ μ B) {F : X → ℝ}
    (hF : Integrable F μ) : ∫ x in B, P κ F x ∂μ = ∫ x in B, F x ∂μ := by
  have key : B.indicator (P κ F) =ᵐ[μ] P κ (B.indicator F) := by
    filter_upwards [hB.2] with x hx
    by_cases hxB : x ∈ B
    · rw [Set.indicator_of_mem hxB]
      rw [Set.indicator_of_mem hxB] at hx
      have hc : κ x Bᶜ = 0 := by
        rw [measure_compl hB.1 (measure_ne_top _ _), hx]; simp
      unfold P
      apply integral_congr_ae
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hc] with y hy
      simp only [Set.mem_compl_iff, not_not] at hy
      rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hxB]
      rw [Set.indicator_of_notMem hxB] at hx
      unfold P
      symm
      apply integral_eq_zero_of_ae
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hx] with y hy
      rw [Set.indicator_of_notMem hy]; rfl
  rw [← integral_indicator hB.1, ← integral_indicator hB.1, integral_congr_ae key]
  exact C_integral_P κ μ hμ (hF.indicator hB.1)

theorem C_meanErgodic (hμ : κ.Invariant μ) (f : X → ℝ) (hf : BddMeas f) :
    Tendsto (fun N => eLpNorm (fun x => avg κ N f x - (μ[f | invSigma κ μ]) x) 2 μ)
      atTop (𝓝 0) := by
  obtain ⟨T, hT1, hTP⟩ := A1_L2 κ μ hμ
  obtain ⟨hIle, hIinv⟩ := B1_sigma κ μ hμ
  obtain ⟨C, hC⟩ := hf.2
  have hfL : MemLp f 2 μ :=
    MemLp.of_bound hf.1.aestronglyMeasurable C
      (ae_of_all _ (fun x => by simpa [Real.norm_eq_abs] using hC x))
  set F : Lp ℝ 2 μ := hfL.toLp f with hFdef
  set K : Submodule ℝ (Lp ℝ 2 μ) := T.eqLocus (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) with hKdef
  have hlim := T.tendsto_birkhoffAverage_orthogonalProjection hT1 F
  set g : Lp ℝ 2 μ := (K.orthogonalProjectionOnto F : Lp ℝ 2 μ) with hgdef
  -- the iterates
  have hiter : ∀ n : ℕ, ((T^[n] F : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ] (P κ)^[n] f := by
    intro n
    induction n with
    | zero => simpa [hFdef] using hfL.coeFn_toLp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (hTP _).trans (C_Pcongr κ μ hμ ih)
  have hsum : ∀ N : ℕ, ((birkhoffSum T id N F : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ]
      fun x => ∑ n ∈ Finset.range N, (P κ)^[n] f x := by
    intro N
    induction N with
    | zero =>
      simp only [birkhoffSum_zero, Finset.range_zero, Finset.sum_empty]
      exact Lp.coeFn_zero _ _ _
    | succ N ih =>
      rw [birkhoffSum_succ]
      filter_upwards [Lp.coeFn_add (birkhoffSum T id N F) (id (T^[N] F)), ih, hiter N]
        with x h1 h2 h3
      rw [h1, Pi.add_apply, h2, Finset.sum_range_succ]
      simp only [id_eq]
      rw [h3]
  have havg : ∀ N : ℕ, ((birkhoffAverage ℝ T id N F : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ] avg κ N f := by
    intro N
    filter_upwards [Lp.coeFn_smul ((N : ℝ)⁻¹) (birkhoffSum T id N F), hsum N] with x h1 h2
    rw [birkhoffAverage, h1, Pi.smul_apply, h2, smul_eq_mul]
    rfl
  -- g is fixed
  have hgK : g ∈ K := (K.orthogonalProjectionOnto F).2
  have hTg : T g = g := by
    have := (LinearMap.mem_eqLocus).1 hgK
    simpa using this
  -- set integrals of g
  have hint : ∀ s, MeasurableSet[invSigma κ μ] s →
      ∫ x in s, (g : X → ℝ) x ∂μ = ∫ x in s, f x ∂μ := by
    intro s hs
    have hB := hIinv s hs
    set e : Lp ℝ 2 μ := indicatorConstLp 2 hB.1 (measure_ne_top μ s) (1 : ℝ)
    have hstep : ∀ G : Lp ℝ 2 μ, inner ℝ e (T G) = inner ℝ e G := by
      intro G
      rw [L2.inner_indicatorConstLp_one, L2.inner_indicatorConstLp_one]
      rw [setIntegral_congr_ae hB.1 (ae_of_ae_restrict_of_ae_restrict_compl s
        (ae_restrict_of_ae ((hTP G).mono fun x hx _ => hx))
        (ae_restrict_of_ae ((hTP G).mono fun x hx _ => hx)))]
      exact C_setIntegral_P κ μ hμ hB ((Lp.memLp G).integrable one_le_two)
    have hit : ∀ n : ℕ, inner ℝ e (T^[n] F) = inner ℝ e F := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', hstep, ih]
    have hev : ∀ N : ℕ, 1 ≤ N → inner ℝ e (birkhoffAverage ℝ T id N F) = inner ℝ e F := by
      intro N hN
      rw [birkhoffAverage, inner_smul_right, birkhoffSum, inner_sum]
      simp only [id_eq, hit, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
      field_simp
    have hl1 : Tendsto (fun N => inner ℝ e (birkhoffAverage ℝ T id N F)) atTop
        (𝓝 (inner ℝ e g)) := tendsto_const_nhds.inner hlim
    have hl2 : Tendsto (fun N => inner ℝ e (birkhoffAverage ℝ T id N F)) atTop
        (𝓝 (inner ℝ e F)) :=
      tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨1, fun N hN => (hev N hN).symm⟩)
    have heq := tendsto_nhds_unique hl1 hl2
    rw [L2.inner_indicatorConstLp_one, L2.inner_indicatorConstLp_one] at heq
    rw [heq]
    exact setIntegral_congr_ae hB.1 (ae_of_ae_restrict_of_ae_restrict_compl s
      (ae_restrict_of_ae (hfL.coeFn_toLp.mono fun x hx _ => hx))
      (ae_restrict_of_ae (hfL.coeFn_toLp.mono fun x hx _ => hx)))
  -- g is a.e. invSigma-measurable
  have hgI : AEStronglyMeasurable[invSigma κ μ] (g : X → ℝ) μ := by
    have hgm := Lp.aestronglyMeasurable g
    set h := hgm.mk _ with hhdef
    have hmeas : Measurable h := hgm.stronglyMeasurable_mk.measurable
    have hgh : (g : X → ℝ) =ᵐ[μ] h := hgm.ae_eq_mk
    have hL : MemLp h 2 μ := (Lp.memLp g).ae_eq hgh
    have hfix : P κ h =ᵐ[μ] h := by
      have h1 := C_Pcongr κ μ hμ hgh.symm
      have h2 := hTP g
      rw [hTg] at h2
      exact h1.trans (h2.symm.trans hgh)
    choose A hA using fun q : ℚ => A2_fixed κ μ hμ h hmeas hL hfix (q : ℝ)
    set N := ⋃ q : ℚ, {x | ¬ ((x ∈ A q) = (x ∈ {y | (q : ℝ) < h y}))} with hNdef
    have hN0 : μ N = 0 := measure_iUnion_null fun q => ae_iff.1 (hA q).2
    obtain ⟨N', hNN', hN'm, hN'0⟩ := exists_measurable_superset_of_null hN0
    have hN'I : MeasurableSet[invSigma κ μ] N' :=
      MeasurableSpace.measurableSet_generateFrom (C_nullInv κ μ hμ hN'm hN'0)
    have hAI : ∀ q, MeasurableSet[invSigma κ μ] (A q) := fun q =>
      MeasurableSpace.measurableSet_generateFrom (hA q).1
    have hgood : ∀ x, x ∉ N' → ∀ q : ℚ, (x ∈ A q ↔ (q : ℝ) < h x) := by
      intro x hx q
      have : x ∉ N := fun h' => hx (hNN' h')
      simp only [hNdef, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at this
      rw [this q]
    set g' : X → ℝ := N'ᶜ.indicator h with hg'def
    have hg'meas : Measurable[invSigma κ μ] g' := by
      refine measurable_of_Ioi (mδ := invSigma κ μ) fun a => ?_
      have hset : g' ⁻¹' Set.Ioi a =
          (N'ᶜ ∩ ⋃ q : ℚ, ⋃ (_ : a < (q : ℝ)), A q) ∪ (N' ∩ {_x | a < 0}) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_union, Set.mem_inter_iff,
          Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, hg'def]
        by_cases hx : x ∈ N'
        · rw [Set.indicator_of_notMem (by simpa using hx)]
          simp [hx]
        · rw [Set.indicator_of_mem (by simpa using hx)]
          simp only [hx, not_false_eq_true, true_and, false_and, or_false]
          constructor
          · intro hax
            obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hax
            exact ⟨q, hq1, (hgood x hx q).2 hq2⟩
          · rintro ⟨q, hq1, hq2⟩
            exact hq1.trans ((hgood x hx q).1 hq2)
      rw [hset]
      refine MeasurableSet.union (hN'I.compl.inter ?_) (hN'I.inter (MeasurableSet.const _))
      exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ => hAI q
    have hg'ae : g' =ᵐ[μ] h := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN'0] with x hx
      rw [hg'def, Set.indicator_of_mem (by simpa using hx)]
    exact ⟨g', hg'meas.stronglyMeasurable, hgh.trans hg'ae.symm⟩
  -- identify the limit
  have hce : (g : X → ℝ) =ᵐ[μ] μ[f | invSigma κ μ] :=
    ae_eq_condExp_of_forall_setIntegral_eq hIle (hfL.integrable one_le_two)
      (fun s _ _ => ((Lp.memLp g).integrable one_le_two).integrableOn)
      (fun s hs _ => hint s hs) hgI
  have hnorm : ∀ N : ℕ, eLpNorm (fun x => avg κ N f x - (μ[f | invSigma κ μ]) x) 2 μ =
      ENNReal.ofReal ‖birkhoffAverage ℝ T id N F - g‖ := by
    intro N
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    apply eLpNorm_congr_ae
    filter_upwards [Lp.coeFn_sub (birkhoffAverage ℝ T id N F) g, havg N, hce] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  simp_rw [hnorm]
  rw [← ENNReal.ofReal_zero]
  exact ENNReal.tendsto_ofReal (tendsto_iff_norm_sub_tendsto_zero.1 hlim)


end pieces

end OMA.P139602

/-! Lane D. -/

namespace OMA.P139602.LaneD

open MeasureTheory ProbabilityTheory Filter Topology MeasurableSpace

section general

variable {X : Type*} [mX : MeasurableSpace X]

/-- A countable π-system of measurable sets generating the σ-algebra. -/
theorem D_piSystem [CountablyGenerated X] :
    ∃ S : Set (Set X), S.Countable ∧ IsPiSystem S ∧ mX = generateFrom S ∧
      ∀ s ∈ S, MeasurableSet s := by
  set g := countableGeneratingSet X
  refine ⟨{s | ∃ t : Set (Set X), t.Finite ∧ t ⊆ g ∧ s = ⋂₀ t}, ?_, ?_, ?_, ?_⟩
  · have hc : {t : Set (Set X) | t.Finite ∧ t ⊆ g}.Countable :=
      Set.countable_ofPred_finite_subset countable_countableGeneratingSet
    refine (hc.image (fun t => ⋂₀ t)).mono ?_
    rintro s ⟨t, ht, htg, rfl⟩
    exact ⟨t, ⟨ht, htg⟩, rfl⟩
  · rintro s ⟨t, ht, htg, rfl⟩ u ⟨v, hv, hvg, rfl⟩ _
    exact ⟨t ∪ v, ht.union hv, Set.union_subset htg hvg, (Set.sInter_union t v).symm⟩
  · apply le_antisymm
    · conv_lhs => rw [← generateFrom_countableGeneratingSet (α := X)]
      apply generateFrom_mono
      intro s hs
      exact ⟨{s}, Set.finite_singleton s, Set.singleton_subset_iff.2 hs, by simp⟩
    · apply generateFrom_le
      rintro s ⟨t, ht, htg, rfl⟩
      exact ht.measurableSet_sInter fun u hu => measurableSet_countableGeneratingSet (htg hu)
  · rintro s ⟨t, ht, htg, rfl⟩
    exact ht.measurableSet_sInter fun u hu => measurableSet_countableGeneratingSet (htg hu)

end general

section kernelLemmas

variable {X : Type*} {m mX : MeasurableSpace X} [TopologicalSpace X] [PolishSpace X]
  [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- A `μ`-almost sure property holds `condExpKernel`-almost surely for `μ`-almost every point. -/
theorem D_ae_kernel (hm : m ≤ mX) {p : X → Prop} (hp : ∀ᵐ y ∂μ, p y) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂(condExpKernel μ m x), p y := by
  set N := toMeasurable μ {y | ¬ p y}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hμN : μ N = 0 := by rw [measure_toMeasurable]; exact hp
  have hcomp := condExpKernel_comp_trim (μ := μ) hm
  have h1 : ∫⁻ x, condExpKernel μ m x N ∂(μ.trim hm) = 0 := by
    rw [← Measure.bind_apply hN (Kernel.aemeasurable _), ← hμN]
    exact congrArg (fun ν : Measure X => ν N) hcomp
  have h2 : (fun x => condExpKernel μ m x N) =ᵐ[μ.trim hm] 0 :=
    (lintegral_eq_zero_iff (Kernel.measurable_coe _ hN)).1 h1
  have h3 : ∀ᵐ x ∂μ, condExpKernel μ m x N = 0 := ae_of_ae_trim hm h2
  filter_upwards [h3] with x hx
  exact measure_mono_null (subset_toMeasurable _ _) hx

/-- For an `m`-measurable set, the conditional measure is the point mass test. -/
theorem D_kernel_set (hm : m ≤ mX) {B : Set X} (hB : MeasurableSet[m] B) :
    ∀ᵐ x ∂μ, condExpKernel μ m x B = B.indicator 1 x := by
  have h1 := condExpKernel_ae_eq_condExp (μ := μ) hm (hm B hB)
  have h2 : μ⟦B | m⟧ = B.indicator (fun _ => (1 : ℝ)) :=
    condExp_of_stronglyMeasurable hm
      ((stronglyMeasurable_const.indicator hB))
      ((integrable_const (1 : ℝ)).indicator (hm B hB))
  rw [h2] at h1
  filter_upwards [h1] with x hx
  have hfin : condExpKernel μ m x B ≠ ⊤ := measure_ne_top _ _
  by_cases hxB : x ∈ B
  · simp only [Set.indicator_of_mem hxB, Pi.one_apply] at hx ⊢
    rw [measureReal_def] at hx
    rw [← ENNReal.ofReal_toReal hfin, hx, ENNReal.ofReal_one]
  · simp only [Set.indicator_of_notMem hxB] at hx ⊢
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hx
    exact hx.resolve_right hfin

/-- An `m`-measurable real function is almost surely constant on each conditional measure. -/
theorem D_kernel_const (hm : m ≤ mX) {g : X → ℝ} (hg : StronglyMeasurable[m] g) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂(condExpKernel μ m x), g y = g x := by
  have hB : ∀ q : ℚ, MeasurableSet[m] (g ⁻¹' Set.Iic (q : ℝ)) := fun q =>
    hg.measurable measurableSet_Iic
  have h1 : ∀ᵐ x ∂μ, ∀ q : ℚ, condExpKernel μ m x (g ⁻¹' Set.Iic (q : ℝ)) =
      (g ⁻¹' Set.Iic (q : ℝ)).indicator 1 x :=
    ae_all_iff.2 fun q => D_kernel_set hm (hB q)
  filter_upwards [h1] with x hx
  have h2 : ∀ q : ℚ, ∀ᵐ y ∂(condExpKernel μ m x),
      (g y ≤ q ↔ g x ≤ q) := by
    intro q
    have hq := hx q
    by_cases hxq : g x ≤ q
    · have hmem : x ∈ g ⁻¹' Set.Iic (q : ℝ) := hxq
      rw [Set.indicator_of_mem hmem, Pi.one_apply] at hq
      have : ∀ᵐ y ∂(condExpKernel μ m x), y ∈ g ⁻¹' Set.Iic (q : ℝ) := by
        rw [ae_iff, ← prob_compl_eq_zero_iff (hm _ (hB q)) |>.mpr hq |> fun h => h]
        rfl
      filter_upwards [this] with y hy
      exact ⟨fun _ => hxq, fun _ => hy⟩
    · have hnm : x ∉ g ⁻¹' Set.Iic (q : ℝ) := hxq
      rw [Set.indicator_of_notMem hnm] at hq
      have : ∀ᵐ y ∂(condExpKernel μ m x), y ∉ g ⁻¹' Set.Iic (q : ℝ) := by
        rw [ae_iff]
        exact measure_mono_null (fun y hy => not_not.1 hy) hq
      filter_upwards [this] with y hy
      exact ⟨fun h => absurd h hy, fun h => absurd h hxq⟩
  filter_upwards [ae_all_iff.2 h2] with y hy
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    exact absurd ((hy q).1 hq1.le) (not_le.2 hq2)
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    exact absurd ((hy q).2 hq1.le) (not_le.2 hq2)

end kernelLemmas


section core

variable {X : Type*} [mX : MeasurableSpace X]

theorem D_P_meas (κ : Kernel X X) {f : X → ℝ} (hf : Measurable f) : Measurable (P κ f) :=
  (hf.stronglyMeasurable.integral_kernel (κ := κ)).measurable

theorem D_iter_meas (κ : Kernel X X) {f : X → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable ((P κ)^[n] f) := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact D_P_meas κ ih

theorem D_avg_meas (κ : Kernel X X) {f : X → ℝ} (hf : Measurable f) (N : ℕ) :
    Measurable (avg κ N f) := by
  unfold avg
  exact measurable_const.mul (Finset.measurable_sum _ fun n _ => D_iter_meas κ hf n)

theorem D_inMeasure (κ : Kernel X X) [IsMarkovKernel κ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hν : κ.Invariant ν) (f : X → ℝ) (hf : BddMeas f) :
    TendstoInMeasure ν (fun N => avg κ N f) atTop (ν[f | invSigma κ ν]) := by
  have hI := (B1_sigma κ ν hν).1
  refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
    (fun N => (D_avg_meas κ hf.1 N).aestronglyMeasurable)
    ((stronglyMeasurable_condExp.mono hI).aestronglyMeasurable) ?_
  exact C_meanErgodic κ ν hν f hf

variable [TopologicalSpace X] [PolishSpace X] [BorelSpace X]

theorem D_oneSet (κ : Kernel X X) [IsMarkovKernel κ] (μ : Measure X) [IsProbabilityMeasure μ]
    (hμ : κ.Invariant μ) {A : Set X} (hA : MeasurableSet A) :
    ∀ᵐ x ∂μ, ∀ C, InvSet κ (condExpKernel μ (invSigma κ μ) x) C →
      (condExpKernel μ (invSigma κ μ) x) (A ∩ C) =
        (condExpKernel μ (invSigma κ μ) x) A * (condExpKernel μ (invSigma κ μ) x) C := by
  have hI : invSigma κ μ ≤ mX := (B1_sigma κ μ hμ).1
  set f : X → ℝ := A.indicator 1 with hfdef
  have hf : BddMeas f := ⟨measurable_const.indicator hA, 1, fun x => by
    by_cases h : x ∈ A <;> simp [f, h]⟩
  set g := μ[f | invSigma κ μ] with hgdef
  have hg : StronglyMeasurable[invSigma κ μ] g := stronglyMeasurable_condExp
  obtain ⟨ns, hns, hconv⟩ := (D_inMeasure κ μ hμ f hf).exists_seq_tendsto_ae
  have h1 := D_ae_kernel (μ := μ) hI hconv
  have h2 := D_kernel_const (μ := μ) hI hg
  filter_upwards [h1, h2, B2_condInvariant κ μ hμ] with x hx1 hx2 hx3
  set ν := condExpKernel μ (invSigma κ μ) x with hνdef
  have hlim : ∀ᵐ y ∂ν, Tendsto (fun i => avg κ (ns i) f y) atTop (𝓝 (g x)) := by
    filter_upwards [hx1, hx2] with y hy1 hy2
    rwa [show μ[f | invSigma κ μ] y = g x from hy2] at hy1
  have hm1 : TendstoInMeasure ν (fun i => avg κ (ns i) f) atTop (fun _ => g x) :=
    tendstoInMeasure_of_tendsto_ae (fun i => (D_avg_meas κ hf.1 _).aestronglyMeasurable) hlim
  have hm2 := (D_inMeasure κ ν hx3 f hf).comp hns.tendsto_atTop
  have heq : ν[f | invSigma κ ν] =ᵐ[ν] fun _ => g x := tendstoInMeasure_ae_unique hm2 hm1
  have hIν : invSigma κ ν ≤ mX := (B1_sigma κ ν hx3).1
  have hfi : Integrable f ν := (integrable_const (1 : ℝ)).indicator hA
  have key : ∀ C, MeasurableSet[invSigma κ ν] C → ν.real (A ∩ C) = ν.real C * g x := by
    intro C hC
    have h3 := setIntegral_condExp hIν hfi hC
    rw [setIntegral_congr_ae (hIν C hC) (heq.mono fun y hy _ => hy), setIntegral_const,
      smul_eq_mul, hfdef, integral_indicator_one hA, measureReal_restrict_apply hA] at h3
    exact h3.symm
  have hA1 : ν.real A = g x := by
    have := key Set.univ MeasurableSet.univ
    simpa using this
  intro C hC
  have hCm : MeasurableSet[invSigma κ ν] C := MeasurableSpace.measurableSet_generateFrom hC
  have h4 := key C hCm
  rw [← hA1, mul_comm] at h4
  rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul] at h4
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).1 h4

theorem D_ergodic (κ : Kernel X X) [IsMarkovKernel κ] (μ : Measure X) [IsProbabilityMeasure μ]
    (hμ : κ.Invariant μ) :
    ∀ᵐ x ∂μ, IsErgodic κ (condExpKernel μ (invSigma κ μ) x) := by
  obtain ⟨S, hSc, hSpi, hSgen, hSm⟩ := D_piSystem (X := X)
  have hall : ∀ᵐ x ∂μ, ∀ A : S, ∀ C, InvSet κ (condExpKernel μ (invSigma κ μ) x) C →
      (condExpKernel μ (invSigma κ μ) x) ((A : Set X) ∩ C) =
        (condExpKernel μ (invSigma κ μ) x) A * (condExpKernel μ (invSigma κ μ) x) C := by
    have := hSc.to_subtype
    exact ae_all_iff.2 fun A => D_oneSet κ μ hμ (hSm A A.2)
  filter_upwards [hall, B2_condInvariant κ μ hμ] with x hx hinv
  set ν := condExpKernel μ (invSigma κ μ) x with hνdef
  refine ⟨inferInstance, hinv, fun C hC => ?_⟩
  have hext : ν.restrict C = ν C • ν := by
    refine ext_of_generate_finite S hSgen hSpi (fun s hs => ?_) ?_
    · rw [Measure.restrict_apply (hSm s hs), Measure.smul_apply, smul_eq_mul,
        hx ⟨s, hs⟩ C hC, mul_comm]
    · rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Measure.smul_apply,
        smul_eq_mul, measure_univ, mul_one]
  have h5 : ν C = ν C * ν C := by
    have := congrArg (fun ρ : Measure X => ρ C) hext
    simpa [Measure.restrict_apply_self] using this
  by_cases h0 : ν C = 0
  · exact Or.inl h0
  · right
    have h6 : ν C * 1 = ν C * ν C := by rw [mul_one]; exact h5
    exact ((ENNReal.mul_right_inj h0 (measure_ne_top _ _)).1 h6).symm

end core

end OMA.P139602.LaneD



namespace OMA.P139602.Assembly

open MeasureTheory ProbabilityTheory Filter Topology

theorem bind_comap_condExpKernel {X : Type*} {m mX : MeasurableSpace X} [TopologicalSpace X]
    [PolishSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (hm : m ≤ mX) :
    μ.bind (Kernel.comap (condExpKernel μ m) id (measurable_id'' hm)) = μ := by
  conv_rhs => rw [← condExpKernel_comp_trim (μ := μ) hm]
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.bind_apply hs (Kernel.aemeasurable _)]
  simp only [Kernel.comap_apply, id]
  rw [lintegral_trim hm (Kernel.measurable_coe _ hs)]

variable {X : Type*} [mX : MeasurableSpace X] [TopologicalSpace X] [PolishSpace X]
  [BorelSpace X]

theorem decomp (κ : Kernel X X) [IsMarkovKernel κ] (μ : Measure X) [IsProbabilityMeasure μ]
    (hμ : κ.Invariant μ) :
    ∃ η : Kernel X X, IsMarkovKernel η ∧ μ.bind η = μ ∧ ∀ᵐ x ∂μ, IsErgodic κ (η x) := by
  have hI : invSigma κ μ ≤ mX := (B1_sigma κ μ hμ).1
  refine ⟨Kernel.comap (condExpKernel μ (invSigma κ μ)) id (measurable_id'' hI),
    inferInstance, bind_comap_condExpKernel μ hI, ?_⟩
  filter_upwards [LaneD.D_ergodic κ μ hμ] with x hx
  simpa only [Kernel.comap_apply, id] using hx

theorem exists_ergodic (κ : Kernel X X) [IsMarkovKernel κ] (μ : Measure X)
    [IsProbabilityMeasure μ] (hμ : κ.Invariant μ) : ∃ ν, IsErgodic κ ν := by
  obtain ⟨x, hx⟩ := (LaneD.D_ergodic κ μ hμ).exists
  exact ⟨_, hx⟩

theorem eq_of_all_ergodic_eq (κ : Kernel X X) [IsMarkovKernel κ] (μ : Measure X)
    [IsProbabilityMeasure μ] (hμ : κ.Invariant μ) (ν₀ : Measure X)
    (h : ∀ ν, IsErgodic κ ν → ν = ν₀) : μ = ν₀ := by
  obtain ⟨η, -, hbind, hη⟩ := decomp κ μ hμ
  have hη' : ∀ᵐ x ∂μ, η x = ν₀ := hη.mono fun x hx => h _ hx
  rw [← hbind]
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _),
    lintegral_congr_ae (hη'.mono fun x hx => by rw [hx]), lintegral_const, measure_univ,
    mul_one]

end OMA.P139602.Assembly

theorem OMA.solution : type_of% @OMA.S_mo_139602_c2.main := by
  intro X _ _ _ _ κ _
  refine ⟨fun μ hμp hμ => ?_, fun μ₁ μ₂ h₁ h₂ hμ₁ hμ₂ hne => ?_, fun μ hμp hμ => ?_⟩
  · exact OMA.P139602.Assembly.exists_ergodic κ μ hμ
  · obtain ⟨ν₀, hν₀⟩ := OMA.P139602.Assembly.exists_ergodic κ μ₁ hμ₁
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    have hall : ∀ ν, OMA.P139602.IsErgodic κ ν → ν = ν₀ := fun ν hν => hcon ν ν₀ hν hν₀
    exact hne ((OMA.P139602.Assembly.eq_of_all_ergodic_eq κ μ₁ hμ₁ ν₀ hall).trans
      (OMA.P139602.Assembly.eq_of_all_ergodic_eq κ μ₂ hμ₂ ν₀ hall).symm)
  · exact OMA.P139602.Assembly.decomp κ μ hμ

