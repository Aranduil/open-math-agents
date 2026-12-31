import OMAReductions.R_arxiv_2603_15098_R2_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
open Metric
open scoped ENNReal
noncomputable def iu (D : Set ℂ) (f : ℂ → ℝ)
    (q : ℂ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in D ∩ {z | f z = t}, q z ∂(μH[1] : Measure ℂ)
def sB (D : Set ℂ) (f : ℂ → ℝ)
    (q : ℂ → ℝ≥0∞) : Prop :=
  AEMeasurable (iu D f q) volume ∧
    (∫⁻ t, iu D f q t) =
      ∫⁻ z in D, q z * ENNReal.ofReal ‖fderiv ℝ f z‖
def dk : Prop :=
  ∀ (D : Set ℂ), IsOpen D → ∀ (f : ℂ → ℝ), ContDiffOn ℝ 1 f D →
    ∀ (q : ℂ → ℝ≥0∞), Measurable q → sB D f q
end Group
lemma auM (A : ℂ →L[ℝ] ℝ) (B : ℂ →L[ℝ] ℂ)
    (h1 : A (B 1) = 1) (hI : A (B Complex.I) = 0) :
    ‖A‖ * |B.det| = ‖B Complex.I‖ := by
  rw [qH] at h1 hI
  let Δ := (B 1).re * (B Complex.I).im - (B Complex.I).re * (B 1).im
  have ha : A 1 * Δ = (B Complex.I).im := by
    dsimp only [Δ]
    linear_combination (B Complex.I).im * h1 - (B 1).im * hI
  have hb : A Complex.I * Δ = -(B Complex.I).re := by
    dsimp only [Δ]
    linear_combination -(B Complex.I).re * h1 + (B 1).re * hI
  have hs : (‖A‖ * |B.det|) ^ 2 = ‖B Complex.I‖ ^ 2 := by
    rw [mul_pow, sq_abs, abX, ab4,
      Complex.sq_norm, Complex.normSq_apply]
    simp only [← pow_two]
    change ((A 1)^2 + (A Complex.I)^2) * Δ^2 = (B Complex.I).re^2 + (B Complex.I).im^2
    calc
      _ = (A 1 * Δ)^2 + (A Complex.I * Δ)^2 := by ring
      _ = (B Complex.I).re^2 + (B Complex.I).im^2 := by rw [ha, hb]; ring
  exact (sq_eq_sq₀ (mul_nonneg (norm_nonneg _) (abs_nonneg _)) (norm_nonneg _)).mp hs
section Group
open Topology
open scoped NNReal
lemma a2P
    {D : Set ℝ} (hD : IsOpen D) {γ : ℝ → ℂ} {d : ℝ → ℝ →L[ℝ] ℂ}
    (hd : ∀ x ∈ D, HasStrictFDerivAt γ (d x) x) (hc : ContinuousOn d D)
    {x : ℝ} (hx : x ∈ D) {ε : ℝ} (hε : 0 < ε) :
    ∃ (U : Set ℝ) (K : ℝ≥0), IsOpen U ∧ x ∈ U ∧ U ⊆ D ∧
      LipschitzOnWith K γ U ∧ ∀ y ∈ U, (K : ℝ) ≤ ‖d y‖ + ε := by
  let K : ℝ≥0 := ⟨‖d x‖ + ε / 2, by positivity⟩
  have hK : ‖d x‖₊ < K := by
    change ‖d x‖ < ‖d x‖ + ε / 2
    linarith
  obtain ⟨V, hV, i7⟩ := (hd x hx).exists_lipschitzOnWith_of_nnnorm_lt K hK
  have hn : {y : ℝ | (K : ℝ) < ‖d y‖ + ε} ∈ 𝓝 x := by
    apply ((hc.continuousAt (hD.mem_nhds hx)).norm.add_const ε).preimage_mem_nhds
    exact Ioi_mem_nhds (by change ‖d x‖ + ε / 2 < ‖d x‖ + ε; linarith)
  obtain ⟨U, sS, hU, hxU⟩ := mem_nhds_iff.mp (inter_mem hV (inter_mem (hD.mem_nhds hx) hn))
  exact ⟨U, K, hU, hxU, fun y hy => (sS hy).2.1,
    i7.mono (fun y hy => (sS hy).1), fun y hy => (sS hy).2.2.le⟩
lemma ayx
    {D : Set ℝ} (hD : IsOpen D) (hne : D.Nonempty)
    {γ : ℝ → ℂ} {d : ℝ → ℝ →L[ℝ] ℂ}
    (hd : ∀ x ∈ D, HasStrictFDerivAt γ (d x) x) (hc : ContinuousOn d D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (A : ℕ → Set ℝ) (K : ℕ → ℝ≥0),
      (∀ n, MeasurableSet (A n)) ∧ Pairwise (Disjoint on A) ∧ (⋃ n, A n) = D ∧
      (∀ n, LipschitzOnWith (K n) γ (A n)) ∧
      ∀ n y, y ∈ A n → (K n : ℝ) ≤ ‖d y‖ + ε := by
  classical
  let : Nonempty D := hne.to_subtype
  choose U K hUo hxU hUD i7 bu using fun x : D =>
    a2P hD hd hc x.property hε
  have eE : D ⊆ ⋃ x : D, U x := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  have kM : IsLindelof D := (isLindelof_iff_lindelofSpace).mpr inferInstance
  obtain ⟨v, hv⟩ := kM.indexed_countable_subcover U hUo eE
  let A : ℕ → Set ℝ := disjointed (fun n => U (v n))
  have hAU : ∀ n, A n ⊆ U (v n) := fun n => disjointed_subset _ n
  refine ⟨A, fun n => K (v n), (fun n => MeasurableSet.disjointed (fun j => (hUo (v j)).measurableSet) n),
    disjoint_disjointed _, ?_, (fun n => (i7 (v n)).mono (hAU n)), ?_⟩
  · change (⋃ n, disjointed (fun j => U (v j)) n) = D
    rw [iUnion_disjointed]
    exact (iUnion_subset (fun n => hUD (v n))).antisymm hv
  · exact fun n y hy => bu (v n) y (hAU n hy)
lemma bcy (d : ℝ →L[ℝ] ℂ) :
    d = ContinuousLinearMap.toSpanSingleton ℝ (d 1) := by
  apply ContinuousLinearMap.ext
  intro t
  change d t = t • d 1
  simpa using d.map_smul t (1 : ℝ)
lemma alT (d : ℝ →L[ℝ] ℂ) (t : ℝ) :
    ‖d t‖ = ‖d‖ * |t| := by
  have hn := congrArg norm (bcy d)
  rw [ContinuousLinearMap.norm_toSpanSingleton] at hn
  have ht : d t = t • d 1 := by simpa using d.map_smul t (1 : ℝ)
  rw [ht, norm_smul, Real.norm_eq_abs, ← hn, mul_comm]
lemma a2O
    {D : Set ℝ} (hD : IsOpen D) {γ : ℝ → ℂ} {d : ℝ → ℝ →L[ℝ] ℂ}
    (hd : ∀ x ∈ D, HasStrictFDerivAt γ (d x) x) (hc : ContinuousOn d D)
    {x : ℝ} (hx : x ∈ D) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ U ⊆ D ∧
      (∀ y ∈ U, ‖d y‖ ≤ ‖d x‖ + δ) ∧
      ∀ a ∈ U, ∀ b ∈ U, (‖d x‖ - δ) * dist a b ≤ dist (γ a) (γ b) := by
  have hR := (hd x hx).sub (d x).hasStrictFDerivAt
  let K : ℝ≥0 := ⟨δ, hδ.le⟩
  obtain ⟨V, hV, i7⟩ := hR.exists_lipschitzOnWith_of_nnnorm_lt K (by simpa [K])
  have hn : {y : ℝ | ‖d y‖ < ‖d x‖ + δ} ∈ 𝓝 x :=
    (hc.continuousAt (hD.mem_nhds hx)).norm.preimage_mem_nhds
      (Iio_mem_nhds (by linarith))
  obtain ⟨U, sS, hUo, hxU⟩ := mem_nhds_iff.mp (inter_mem hV (inter_mem (hD.mem_nhds hx) hn))
  refine ⟨U, hUo, hxU, (fun y hy => (sS hy).2.1),
    (fun y hy => (sS hy).2.2.le), ?_⟩
  intro a ha b hb
  have hr := lipschitzOnWith_iff_norm_sub_le.mp i7 (sS ha).1 (sS hb).1
  have hre : (γ a - d x a) - (γ b - d x b) = (γ a - γ b) - d x (a - b) := by
    rw [map_sub]
    abel
  simp only [Pi.sub_apply] at hr
  rw [hre] at hr
  have ht : ‖d x (a - b)‖ ≤ ‖γ a - γ b‖ + ‖(γ a - γ b) - d x (a - b)‖ := by
    have he : d x (a - b) = (γ a - γ b) - ((γ a - γ b) - d x (a - b)) := by abel
    nth_rw 1 [he]
    exact norm_sub_le _ _
  rw [alT] at ht
  change ‖(γ a - γ b) - d x (a - b)‖ ≤ δ * ‖a - b‖ at hr
  rw [Real.norm_eq_abs] at hr
  rw [Real.dist_eq, dist_eq_norm]
  nlinarith
end Group
section Group
open Metric Bornology
open scoped ENNReal NNReal
set_option maxHeartbeats 480000 in
lemma aye
    {D : Set ℝ} (hD : IsOpen D) {γ : ℝ → ℂ} {d : ℝ → ℝ →L[ℝ] ℂ}
    (hd : ∀ x ∈ D, HasStrictFDerivAt γ (d x) x) (hc : ContinuousOn d D)
    {S : Set ℝ} (hS : MeasurableSet S) (hSD : S ⊆ D) {ε : ℝ} (hε : 0 < ε) :
    (μH[1] : Measure ℂ) (γ '' S) ≤
      (∫⁻ t in S, ENNReal.ofReal ‖d t‖) + ENNReal.ofReal ε * volume S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨A, K, hA, av, ay, i7, bu⟩ :=
    ayx hD (hne.mono hSD) hd hc hε
  have uv : (⋃ n, S ∩ A n) = S := by
    rw [← inter_iUnion, ay, inter_eq_left.mpr hSD]
  calc
    (μH[1] : Measure ℂ) (γ '' S) =
        (μH[1] : Measure ℂ) (⋃ n, γ '' (S ∩ A n)) := by rw [← image_iUnion, uv]
    _ ≤ ∑' n, (μH[1] : Measure ℂ) (γ '' (S ∩ A n)) := measure_iUnion_le _
    _ ≤ ∑' n, ∫⁻ t in S ∩ A n, ENNReal.ofReal (‖d t‖ + ε) := by
      apply ENNReal.tsum_le_tsum
      intro n
      have hbound : (μH[1] : Measure ℂ) (γ '' (S ∩ A n)) ≤
          (K n : ℝ≥0∞) * volume (S ∩ A n) := by
        simpa only [ENNReal.rpow_one, hausdorffMeasure_real] using
          ((i7 n).mono inter_subset_right).hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1)
      apply hbound.trans
      rw [← Measure.restrict_apply_univ, ← lintegral_const]
      apply setLIntegral_mono' (hS.inter (hA n))
      intro t ht
      simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal (bu n t ht.2)
    _ = ∫⁻ t in S, ENNReal.ofReal (‖d t‖ + ε) := by
      rw [← lintegral_iUnion (fun n => hS.inter (hA n))
        (fun i j hij => (av hij).mono inter_subset_right inter_subset_right), uv]
    _ = (∫⁻ t in S, ENNReal.ofReal ‖d t‖) + ENNReal.ofReal ε * volume S := by
      simp_rw [ENNReal.ofReal_add (norm_nonneg _) hε.le]
      rw [lintegral_add_right (f := fun t => ENNReal.ofReal ‖d t‖)
        (g := fun _ => ENNReal.ofReal ε) measurable_const]
      simp only [lintegral_const, Measure.restrict_apply_univ]
lemma ayd
    {D : Set ℝ} (hD : IsOpen D) {γ : ℝ → ℂ} {d : ℝ → ℝ →L[ℝ] ℂ}
    (hd : ∀ x ∈ D, HasStrictFDerivAt γ (d x) x) (hc : ContinuousOn d D)
    {S : Set ℝ} (hS : MeasurableSet S) (hb : IsBounded S) (hSD : S ⊆ D) :
    (μH[1] : Measure ℂ) (γ '' S) ≤ ∫⁻ t in S, ENNReal.ofReal ‖d t‖ := by
  have uA : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have ht := (tendsto_const_nhds (x := ∫⁻ t in S, ENNReal.ofReal ‖d t‖)).add
    (ENNReal.Tendsto.mul_const uA (Or.inr (hb.measure_lt_top (μ := volume)).ne))
  simp only [zero_mul, add_zero] at ht
  exact ge_of_tendsto' ht (fun (n : ℕ) => aye hD hd hc hS hSD (ε := 1 / (n + 1 : ℝ)) (by exact one_div_pos.mpr (by positivity)))
lemma a3g
    {γ : ℝ → ℂ} {U S : Set ℝ} (hSU : S ⊆ U) (k : ℝ≥0)
    (h : ∀ a ∈ U, ∀ b ∈ U, (k : ℝ) * dist a b ≤ dist (γ a) (γ b)) :
    (k : ℝ≥0∞) * volume S ≤ (μH[1] : Measure ℂ) (γ '' S) := by
  by_cases hk : k = 0
  · simp [hk]
  have hkR : (0 : ℝ) < k := by exact_mod_cast pos_iff_ne_zero.mpr hk
  let T : Set U := {x | (x : ℝ) ∈ S}
  let g : U → ℂ := fun x => γ x
  have hg : AntilipschitzWith k⁻¹ g := by
    apply AntilipschitzWith.of_le_mul_dist
    intro a b
    change dist (a : ℝ) (b : ℝ) ≤ (k⁻¹ : ℝ≥0) * dist (γ a) (γ b)
    rw [NNReal.coe_inv, inv_mul_eq_div, le_div_iff₀ hkR]
    simpa only [mul_comm] using h a a.property b b.property
  have hT : Subtype.val '' T = S := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hx
      exact ⟨⟨x, hSU hx⟩, hx, rfl⟩
  have s5 : (μH[1] : Measure U) T = volume S := by
    rw [← isometry_subtype_coe.hausdorffMeasure_image (Or.inl (by norm_num : (0 : ℝ) ≤ 1)), hT,
      hausdorffMeasure_real]
  have dm : g '' T = γ '' S := by
    change (γ ∘ Subtype.val) '' T = γ '' S
    rw [image_comp, hT]
  have hb := hg.le_hausdorffMeasure_image (by norm_num : (0 : ℝ) ≤ 1) T
  rw [s5, dm, ENNReal.rpow_one, ENNReal.coe_inv hk] at hb
  have hk0 : (k : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hk
  calc
    (k : ℝ≥0∞) * volume S ≤ (k : ℝ≥0∞) * ((k : ℝ≥0∞)⁻¹ * (μH[1] : Measure ℂ) (γ '' S)) :=
      mul_le_mul' le_rfl hb
    _ = (μH[1] : Measure ℂ) (γ '' S) := by
      rw [← mul_assoc, ENNReal.mul_inv_cancel hk0 ENNReal.coe_ne_top, one_mul]
set_option maxHeartbeats 480000 in
lemma ayy
    {D : Set ℝ} (hD : IsOpen D) (hne : D.Nonempty)
    {γ : ℝ → ℂ} {d : ℝ → ℝ →L[ℝ] ℂ}
    (hd : ∀ x ∈ D, HasStrictFDerivAt γ (d x) x) (hc : ContinuousOn d D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (A : ℕ → Set ℝ) (k : ℕ → ℝ≥0),
      (∀ n, MeasurableSet (A n)) ∧ Pairwise (Disjoint on A) ∧ (⋃ n, A n) = D ∧
      (∀ n a, a ∈ A n → ∀ b ∈ A n, (k n : ℝ) * dist a b ≤ dist (γ a) (γ b)) ∧
      ∀ n y, y ∈ A n → ‖d y‖ ≤ (k n : ℝ) + ε := by
  classical
  let : Nonempty D := hne.to_subtype
  choose U hUo hxU hUD bu ff using fun x : D =>
    a2O hD hd hc x.property (show 0 < ε / 2 by linarith)
  let k : D → ℝ≥0 := fun x => ⟨max (‖d x‖ - ε / 2) 0, le_max_right _ _⟩
  have aQd : ∀ x : D, ∀ a ∈ U x, ∀ b ∈ U x,
      (k x : ℝ) * dist a b ≤ dist (γ a) (γ b) := by
    intro x a ha b hb
    change max (‖d (x : ℝ)‖ - ε / 2) 0 * dist a b ≤ dist (γ a) (γ b)
    by_cases hx : 0 ≤ ‖d (x : ℝ)‖ - ε / 2
    · simpa only [max_eq_left hx] using ff x a ha b hb
    · simp only [max_eq_right (le_of_not_ge hx), zero_mul, dist_nonneg]
  have aQf : ∀ x : D, ∀ y ∈ U x, ‖d y‖ ≤ (k x : ℝ) + ε := by
    intro x y hy
    have hm := le_max_left (‖d (x : ℝ)‖ - ε / 2) 0
    have hn := bu x y hy
    change ‖d y‖ ≤ max (‖d (x : ℝ)‖ - ε / 2) 0 + ε
    linarith
  have eE : D ⊆ ⋃ x : D, U x := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  have kM : IsLindelof D := (isLindelof_iff_lindelofSpace).mpr inferInstance
  obtain ⟨v, hv⟩ := kM.indexed_countable_subcover U hUo eE
  let A : ℕ → Set ℝ := disjointed (fun n => U (v n))
  have hAU : ∀ n, A n ⊆ U (v n) := fun n => disjointed_subset _ n
  refine ⟨A, fun n => k (v n),
    (fun n => MeasurableSet.disjointed (fun j => (hUo (v j)).measurableSet) n),
    disjoint_disjointed _, ?_, ?_, ?_⟩
  · change (⋃ n, disjointed (fun j => U (v j)) n) = D
    rw [iUnion_disjointed]
    exact (iUnion_subset (fun n => hUD (v n))).antisymm hv
  · exact fun n a ha b hb => aQd (v n) a (hAU n ha) b (hAU n hb)
  · exact fun n y hy => aQf (v n) y (hAU n hy)
lemma ayc
    {D : Set ℝ} (hD : IsOpen D) {γ : ℝ → ℂ} {d : ℝ → ℝ →L[ℝ] ℂ}
    (hd : ∀ x ∈ D, HasStrictFDerivAt γ (d x) x) (hc : ContinuousOn d D)
    (hi : InjOn γ D) {S : Set ℝ} (hS : MeasurableSet S) (hSD : S ⊆ D)
    {ε : ℝ} (hε : 0 < ε) :
    (∫⁻ t in S, ENNReal.ofReal ‖d t‖) ≤
      (μH[1] : Measure ℂ) (γ '' S) + ENNReal.ofReal ε * volume S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨A, k, hA, av, ay, ff, bu⟩ :=
    ayy hD (hne.mono hSD) hd hc hε
  have uv : (⋃ n, S ∩ A n) = S := by
    rw [← inter_iUnion, ay, inter_eq_left.mpr hSD]
  have hdj : Pairwise (Disjoint on fun n => S ∩ A n) :=
    fun i j hij => (av hij).mono inter_subset_right inter_subset_right
  have dZ : ContinuousOn γ D := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have him : ∀ n, MeasurableSet (γ '' (S ∩ A n)) := fun n =>
    (hS.inter (hA n)).image_of_continuousOn_injOn
      (dZ.mono (inter_subset_left.trans hSD)) (hi.mono (inter_subset_left.trans hSD))
  have aPO : Pairwise (Disjoint on fun n => γ '' (S ∩ A n)) := fun i j hij =>
    (hdj hij).image hi (inter_subset_left.trans hSD) (inter_subset_left.trans hSD)
  calc
    (∫⁻ t in S, ENNReal.ofReal ‖d t‖) =
        ∑' n, ∫⁻ t in S ∩ A n, ENNReal.ofReal ‖d t‖ := by
      rw [← lintegral_iUnion (fun n => hS.inter (hA n)) hdj, uv]
    _ ≤ ∑' n, ((μH[1] : Measure ℂ) (γ '' (S ∩ A n)) + ENNReal.ofReal ε * volume (S ∩ A n)) := by
      apply ENNReal.tsum_le_tsum
      intro n
      have hb : (∫⁻ t in S ∩ A n, ENNReal.ofReal ‖d t‖) ≤
          ((k n : ℝ≥0∞) + ENNReal.ofReal ε) * volume (S ∩ A n) := by
        rw [← Measure.restrict_apply_univ, ← lintegral_const]
        apply setLIntegral_mono' (hS.inter (hA n))
        intro t ht
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (NNReal.coe_nonneg _) hε.le]
        exact ENNReal.ofReal_le_ofReal (bu n t ht.2)
      rw [add_mul] at hb
      exact hb.trans (add_le_add
        (a3g inter_subset_right (k n) (ff n)) le_rfl)
    _ = (∑' n, (μH[1] : Measure ℂ) (γ '' (S ∩ A n))) +
        ENNReal.ofReal ε * ∑' n, volume (S ∩ A n) := by
      rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
    _ = (μH[1] : Measure ℂ) (γ '' S) + ENNReal.ofReal ε * volume S := by
      rw [← measure_iUnion aPO him, ← measure_iUnion hdj (fun n => hS.inter (hA n)),
        ← image_iUnion, uv]
lemma ayb
    {D : Set ℝ} (hD : IsOpen D) {γ : ℝ → ℂ} {d : ℝ → ℝ →L[ℝ] ℂ}
    (hd : ∀ x ∈ D, HasStrictFDerivAt γ (d x) x) (hc : ContinuousOn d D)
    (hi : InjOn γ D) {S : Set ℝ} (hS : MeasurableSet S) (hb : IsBounded S) (hSD : S ⊆ D) :
    (∫⁻ t in S, ENNReal.ofReal ‖d t‖) ≤ (μH[1] : Measure ℂ) (γ '' S) := by
  have uA : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have ht := (tendsto_const_nhds (x := (μH[1] : Measure ℂ) (γ '' S))).add
    (ENNReal.Tendsto.mul_const uA (Or.inr (hb.measure_lt_top (μ := volume)).ne))
  simp only [zero_mul, add_zero] at ht
  exact ge_of_tendsto' ht (fun (n : ℕ) => ayc hD hd hc hi hS hSD
    (ε := 1 / (n + 1 : ℝ)) (one_div_pos.mpr (by positivity)))
lemma aya
    {D : Set ℝ} (hD : IsOpen D) {γ : ℝ → ℂ} {d : ℝ → ℝ →L[ℝ] ℂ}
    (hd : ∀ x ∈ D, HasStrictFDerivAt γ (d x) x) (hc : ContinuousOn d D)
    (hi : InjOn γ D) {S : Set ℝ} (hS : MeasurableSet S) (hb : IsBounded S) (hSD : S ⊆ D) :
    (μH[1] : Measure ℂ) (γ '' S) = ∫⁻ t in S, ENNReal.ofReal ‖d t‖ :=
  (ayd hD hd hc hS hb hSD).antisymm
    (ayb hD hd hc hi hS hb hSD)
noncomputable def B9 (S : Set ℝ) (γ : ℝ → ℂ) : ℝ → ℂ := by
  classical
  exact S.piecewise γ (fun _ => 0)
lemma ayf
    {D : Set ℝ} (hD : IsOpen D) {γ : ℝ → ℂ} {d : ℝ → ℝ →L[ℝ] ℂ}
    (hd : ∀ x ∈ D, HasStrictFDerivAt γ (d x) x) (hc : ContinuousOn d D)
    (hi : InjOn γ D) {S : Set ℝ} (hS : MeasurableSet S) (hb : IsBounded S) (hSD : S ⊆ D) :
    Measure.map (B9 S γ)
      ((volume.restrict S).withDensity (fun t => ENNReal.ofReal ‖d t‖)) =
      (μH[1] : Measure ℂ).restrict (γ '' S) := by
  classical
  let g : ℝ → ℂ := B9 S γ
  have hγ : ContinuousOn γ S := fun x hx => (hd x (hSD hx)).continuousAt.continuousWithinAt
  have hg : Measurable g := hγ.measurable_piecewise continuousOn_const hS
  apply Measure.ext
  intro B hB
  have hT : MeasurableSet (S ∩ g ⁻¹' B) := hS.inter (hg hB)
  have him : γ '' (S ∩ g ⁻¹' B) = B ∩ γ '' S := by
    ext z
    constructor
    · rintro ⟨t, ⟨ht, htB⟩, rfl⟩
      exact ⟨by simpa only [mem_preimage, g, B9, piecewise_eq_of_mem S γ (fun _ => 0) ht] using htB, ⟨t, ht, rfl⟩⟩
    · rintro ⟨hz, t, ht, rfl⟩
      refine ⟨t, ⟨ht, ?_⟩, rfl⟩
      simpa only [mem_preimage, g, B9, piecewise_eq_of_mem S γ (fun _ => 0) ht] using hz
  change Measure.map g _ B = _
  rw [Measure.map_apply hg hB, withDensity_apply _ (hg hB), Measure.restrict_restrict (hg hB),
    Measure.restrict_apply hB]
  rw [inter_comm (g ⁻¹' B) S, ← aya hD hd hc hi hT (hb.subset inter_subset_left)
    (inter_subset_left.trans hSD), him]
lemma bjy
    {D : Set ℝ} (hD : IsOpen D) {γ : ℝ → ℂ} {d : ℝ → ℝ →L[ℝ] ℂ}
    (hd : ∀ x ∈ D, HasStrictFDerivAt γ (d x) x) (hc : ContinuousOn d D)
    (hi : InjOn γ D) {S : Set ℝ} (hS : MeasurableSet S) (hb : IsBounded S) (hSD : S ⊆ D)
    {q : ℂ → ℝ≥0∞} (hq : Measurable q) :
    (∫⁻ z in γ '' S, q z ∂μH[1]) =
      ∫⁻ t in S, q (γ t) * ENNReal.ofReal ‖d t‖ := by
  classical
  let g : ℝ → ℂ := B9 S γ
  have hγ : ContinuousOn γ S := fun x hx => (hd x (hSD hx)).continuousAt.continuousWithinAt
  have hg : Measurable g := hγ.measurable_piecewise continuousOn_const hS
  have aOg : AEMeasurable (fun t => ENNReal.ofReal ‖d t‖) (volume.restrict S) :=
    (ENNReal.continuous_ofReal.comp_continuousOn (hc.mono hSD).norm).aemeasurable hS
  rw [← ayf hD hd hc hi hS hb hSD, lintegral_map hq hg,
    lintegral_withDensity_eq_lintegral_mul₀ (g := fun t => q (g t)) aOg (hq.comp hg).aemeasurable]
  apply setLIntegral_congr_fun hS
  intro t ht
  simp only [Pi.mul_apply, g, B9, piecewise_eq_of_mem S γ (fun _ => 0) ht, mul_comm]
end Group
section Group
open scoped ContDiff
set_option maxHeartbeats 480000 in
lemma aAS {D : Set ℂ} (hD : IsOpen D)
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D) {z : ℂ} (hzD : z ∈ D)
    (hz : fderiv ℝ f z ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ (ℝ × ℝ), z ∈ e.source ∧ e.source ⊆ D ∧
      (∀ w, (e w).1 = f w) ∧ ContDiffOn ℝ 1 e e.source ∧
      ContDiffOn ℝ 1 e.symm e.target := by
  let L := fderiv ℝ f z
  have hL : L ≠ 0 := hz
  have kM : (L : ℂ →ₗ[ℝ] ℝ) ≠ 0 := by
    intro h
    apply hL
    ext w
    exact congrArg (fun T : ℂ →ₗ[ℝ] ℝ => T w) h
  have ar : L.range = ⊤ := Module.Dual.range_eq_top_of_ne_zero kM
  have hd : HasStrictFDerivAt f L z :=
    (hf.contDiffAt (hD.mem_nhds hzD)).hasStrictFDerivAt (by simp)
  let p := hd.implicitFunctionDataOfComplemented f L ar
    L.ker_closedComplemented_of_finiteDimensional_range
  let k : L.ker ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq (by
    rw [afa hL, Module.finrank_self])
  let c : (ℝ × L.ker) ≃L[ℝ] (ℝ × ℝ) :=
    ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ) k
  let g : ℂ → ℝ × ℝ := c ∘ p.prodFun
  have hp : ContDiffOn ℝ 1 p.prodFun D := by
    apply hf.prodMk
    exact ((Classical.choose L.ker_closedComplemented_of_finiteDimensional_range).contDiff.comp
      (contDiff_id.sub contDiff_const)).contDiffOn
  have hg : ContDiffOn ℝ 1 g D := c.contDiff.comp_contDiffOn hp
  let d : ℂ ≃L[ℝ] (ℝ × L.ker) :=
    p.leftDeriv.equivProdOfSurjectiveOfIsCompl p.rightDeriv
      p.range_leftDeriv p.range_rightDeriv p.isCompl_ker
  have hgd : HasFDerivAt g ((d.trans c : ℂ ≃L[ℝ] (ℝ × ℝ)) : ℂ →L[ℝ] (ℝ × ℝ)) z :=
    c.hasFDerivAt.comp z p.hasStrictFDerivAt.hasFDerivAt
  have hgz := hg.contDiffAt (hD.mem_nhds hzD)
  let e₀ := hgz.toOpenPartialHomeomorph g hgd (by simp)
  have hinv : (fderiv ℝ g z).IsInvertible := by
    rw [hgd.fderiv]
    exact ContinuousLinearMap.isInvertible_equiv
  have hN : {w | w ∈ D ∧ (fderiv ℝ g w).IsInvertible} ∈ 𝓝 z := by
    apply inter_mem (hD.mem_nhds hzD)
    exact (hgz.continuousAt_fderiv (by simp)).preimage_mem_nhds
      (ContinuousLinearEquiv.isOpen.mem_nhds hinv)
  obtain ⟨U, hU, hUo, hzU⟩ := mem_nhds_iff.mp hN
  let e := e₀.restrOpen U hUo
  have he : (e : ℂ → ℝ × ℝ) = g := rfl
  have heD : e.source ⊆ D := fun w hw => (hU hw.2).1
  refine ⟨e, ⟨hgz.mem_toOpenPartialHomeomorph_source hgd (by simp), hzU⟩, heD,
    (fun _ => rfl), he ▸ hg.mono heD, ?_⟩
  intro y hy
  obtain ⟨d', hd'⟩ := (hU (e.map_target hy).2).2
  apply ContDiffAt.contDiffWithinAt
  apply e.contDiffAt_symm hy (f₀' := d')
  · rw [he, hd']
    exact (hg.contDiffAt (hD.mem_nhds (heD (e.map_target hy)))).differentiableAt (by simp) |>.hasFDerivAt
  · rw [he]
    exact hg.contDiffAt (hD.mem_nhds (heD (e.map_target hy)))
lemma aBF {D : Set ℂ} (hD : IsOpen D)
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D) {z : ℂ} (hzD : z ∈ D)
    (hz : fderiv ℝ f z ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, z ∈ e.source ∧ e.source ⊆ D ∧
      (∀ w, (e w).re = f w) ∧ ContDiffOn ℝ 1 e e.source ∧
      ContDiffOn ℝ 1 e.symm e.target := by
  obtain ⟨e, hz, heD, he, heC, hiC⟩ := aAS hD hf hzD hz
  let g := e.transHomeomorph Complex.equivRealProdCLM.symm.toHomeomorph
  refine ⟨g, hz, heD, ?_, ?_, ?_⟩
  · intro w
    exact he w
  · change ContDiffOn ℝ 1 (Complex.equivRealProdCLM.symm ∘ e) e.source
    exact Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn heC
  · change ContDiffOn ℝ 1 (e.symm ∘ Complex.equivRealProdCLM) g.target
    apply hiC.comp Complex.equivRealProdCLM.contDiff.contDiffOn
    intro y hy
    exact hy
end Group
section Group
open Metric Bornology
open scoped ENNReal ContDiff
def ic (t s : ℝ) : ℂ := (t : ℂ) + s • Complex.I
@[simp] lemma auL (t s : ℝ) : (ic t s).re = t := by
  simp [ic, Complex.real_smul]
@[simp] lemma aby (t s : ℝ) : (ic t s).im = s := by
  simp [ic, Complex.real_smul]
lemma Ko (t : ℝ) : ContDiff ℝ 1 (ic t) :=
  contDiff_const.add (ContinuousLinearMap.toSpanSingleton ℝ Complex.I).contDiff
lemma auJ (t s : ℝ) :
    HasFDerivAt (ic t) (ContinuousLinearMap.toSpanSingleton ℝ Complex.I) s := by
  simpa only [ic] using!
    (ContinuousLinearMap.toSpanSingleton ℝ Complex.I).hasFDerivAt.const_add (t : ℂ)
lemma auK (t : ℝ) : Injective (ic t) := by
  intro a b h
  simpa only [aby] using congrArg Complex.im h
lemma bjf {T : Set ℂ} (hT : IsBounded T) (t : ℝ) :
    IsBounded ((ic t) ⁻¹' T) := by
  apply (hT.isCompact_closure.image Complex.continuous_im).isBounded.subset
  intro s hs
  exact ⟨ic t s, subset_closure hs, aby t s⟩
lemma bjb
    (e : OpenPartialHomeomorph ℂ ℂ) (heI : ContDiffOn ℝ 1 e.symm e.target)
    {t s : ℝ} (hs : ic t s ∈ e.target) :
    ‖fderiv ℝ (e.symm ∘ ic t) s‖ =
      ‖fderiv ℝ e.symm (ic t s) Complex.I‖ := by
  have hd := ((heI.contDiffAt (e.open_target.mem_nhds hs)).differentiableAt (by simp)).hasFDerivAt
  rw [(hd.comp s (auJ t s)).fderiv]
  have hn := alT
    ((fderiv ℝ e.symm (ic t s)).comp (ContinuousLinearMap.toSpanSingleton ℝ Complex.I)) 1
  simpa only [abs_one, mul_one, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hn.symm
lemma bjE
    (e : OpenPartialHomeomorph ℂ ℂ) (heI : ContDiffOn ℝ 1 e.symm e.target)
    {T : Set ℂ} (hT : MeasurableSet T) (hb : IsBounded T) (hTe : T ⊆ e.target)
    (t : ℝ) {q : ℂ → ℝ≥0∞} (hq : Measurable q) :
    (∫⁻ z in (e.symm ∘ ic t) '' ((ic t) ⁻¹' T), q z ∂μH[1]) =
      ∫⁻ s in (ic t) ⁻¹' T,
        q (e.symm (ic t s)) * ENNReal.ofReal ‖fderiv ℝ e.symm (ic t s) Complex.I‖ := by
  let V := (ic t) ⁻¹' e.target
  have hV : IsOpen V := e.open_target.preimage (Ko t).continuous
  have kK : ContDiffOn ℝ 1 (e.symm ∘ ic t) V :=
    heI.comp (Ko t).contDiffOn (fun _ h => h)
  have hd : ∀ s ∈ V, HasStrictFDerivAt (e.symm ∘ ic t)
      (fderiv ℝ (e.symm ∘ ic t) s) s := fun s hs =>
    (kK.contDiffAt (hV.mem_nhds hs)).hasStrictFDerivAt (by simp)
  have hc := kK.continuousOn_fderiv_of_isOpen hV (by simp)
  have hi : InjOn (e.symm ∘ ic t) V := by
    intro a ha b hb heq
    exact auK t (e.symm.injOn ha hb heq)
  have hS : MeasurableSet ((ic t) ⁻¹' T) := hT.preimage (Ko t).continuous.measurable
  have hSV : (ic t) ⁻¹' T ⊆ V := fun _ hs => hTe hs
  rw [bjy hV hd hc hi hS (bjf hb t) hSV hq]
  apply setLIntegral_congr_fun hS
  intro s hs
  dsimp only
  rw [bjb e heI (hTe hs)]
  rfl
end Group
section Group
open scoped ContDiff
lemma a1J
    {D : Set ℂ} (hD : IsOpen D) {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D)
    (e : OpenPartialHomeomorph ℂ ℂ) (heD : e.source ⊆ D)
    (he : ∀ z, (e z).re = f z) (heI : ContDiffOn ℝ 1 e.symm e.target)
    {y : ℂ} (hy : y ∈ e.target) :
    ‖fderiv ℝ f (e.symm y)‖ * |(fderiv ℝ e.symm y).det| =
      ‖fderiv ℝ e.symm y Complex.I‖ := by
  have hA := (hf.contDiffAt (hD.mem_nhds (heD (e.map_target hy)))).differentiableAt
    (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  have hB := (heI.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt
    (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  have nc : (f ∘ e.symm) =ᶠ[𝓝 y] Complex.re := by
    filter_upwards [e.open_target.mem_nhds hy] with w hw
    change f (e.symm w) = w.re
    rw [← he, e.right_inv hw]
  have jN : (fderiv ℝ f (e.symm y)).comp (fderiv ℝ e.symm y) = Complex.reCLM :=
    ((hA.hasFDerivAt.comp y hB.hasFDerivAt).congr_of_eventuallyEq nc.symm).unique
      Complex.reCLM.hasFDerivAt
  apply auM
  · have h := congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) jN
    simpa only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.one_re] using h
  · have h := congrArg (fun L : ℂ →L[ℝ] ℝ => L Complex.I) jN
    simpa only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.I_re] using h
end Group
section Group
open Metric Bornology
open scoped ENNReal ContDiff Classical
def x4 (e : OpenPartialHomeomorph ℂ ℂ) (T : Set ℂ)
    (q : ℂ → ℝ≥0∞) : ℂ → ℝ≥0∞ :=
  T.indicator (fun y => q (e.symm y) * ENNReal.ofReal ‖fderiv ℝ e.symm y Complex.I‖)
lemma a4O (e : OpenPartialHomeomorph ℂ ℂ)
    (heI : ContDiffOn ℝ 1 e.symm e.target) {T : Set ℂ} (hT : MeasurableSet T)
    (hTe : T ⊆ e.target) {q : ℂ → ℝ≥0∞} (hq : Measurable q) :
    Measurable (x4 e T q) := by
  let E : ℂ → ℂ := T.piecewise e.symm (fun _ => 0)
  let R : ℂ → ℂ := T.piecewise (fun y => fderiv ℝ e.symm y Complex.I) (fun _ => 0)
  have hE : Measurable E := (heI.continuousOn.mono hTe).measurable_piecewise continuousOn_const hT
  have hR : Measurable R :=
    (((heI.continuousOn_fderiv_of_isOpen e.open_target (by norm_num)).clm_apply continuousOn_const).mono hTe).measurable_piecewise
      continuousOn_const hT
  have h := ((hq.comp hE).mul hR.norm.ennreal_ofReal).indicator hT
  have heq : x4 e T q =
      T.indicator (fun y => q (E y) * ENNReal.ofReal ‖R y‖) := by
    funext y
    by_cases hy : y ∈ T <;> simp [x4, E, R, hy]
  rw [heq]
  exact h
lemma aZM
    {f : ℂ → ℝ} (e : OpenPartialHomeomorph ℂ ℂ) (he : ∀ z, (e z).re = f z)
    (heI : ContDiffOn ℝ 1 e.symm e.target) {T : Set ℂ} (hT : MeasurableSet T)
    (hb : IsBounded T) (hTe : T ⊆ e.target) {q : ℂ → ℝ≥0∞} (hq : Measurable q) (t : ℝ) :
    iu (e.symm '' T) f q t =
      ∫⁻ s, x4 e T q (ic t s) := by
  have iM : (e.symm '' T) ∩ {z | f z = t} =
      (e.symm ∘ ic t) '' ((ic t) ⁻¹' T) := by
    ext z
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hfy⟩
      have hyr : y.re = t := by
        change f (e.symm y) = t at hfy
        rwa [← he, e.right_inv (hTe hy)] at hfy
      have agx : ic t y.im = y := by
        apply Complex.ext <;> simp [hyr]
      exact ⟨y.im, by rwa [mem_preimage, agx], by simp only [comp_apply, agx]⟩
    · rintro ⟨s, hs, rfl⟩
      refine ⟨⟨ic t s, hs, rfl⟩, ?_⟩
      change f (e.symm (ic t s)) = t
      rw [← he, e.right_inv (hTe hs), auL]
  rw [iu, iM, bjE e heI hT hb hTe t hq]
  rw [← lintegral_indicator (hT.preimage (Ko t).continuous.measurable)]
  apply lintegral_congr
  intro s
  by_cases hs : ic t s ∈ T <;> simp [x4, hs]
lemma aZL
    {D : Set ℂ} (hD : IsOpen D) {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D)
    (e : OpenPartialHomeomorph ℂ ℂ) (heD : e.source ⊆ D)
    (he : ∀ z, (e z).re = f z) (heI : ContDiffOn ℝ 1 e.symm e.target)
    {T : Set ℂ} (hT : MeasurableSet T) (hTe : T ⊆ e.target) (q : ℂ → ℝ≥0∞) :
    (∫⁻ z in e.symm '' T, q z * ENNReal.ofReal ‖fderiv ℝ f z‖) =
      ∫⁻ y, x4 e T q y := by
  have hd : ∀ y ∈ T, HasFDerivWithinAt e.symm (fderiv ℝ e.symm y) T y := fun y hy =>
    ((heI.contDiffAt (e.open_target.mem_nhds (hTe hy))).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hT hd (e.symm.injOn.mono hTe),
    x4, lintegral_indicator hT]
  apply setLIntegral_congr_fun hT
  intro y hy
  dsimp only
  have hj := a1J hD hf e heD he heI (hTe hy)
  calc
    ENNReal.ofReal |(fderiv ℝ e.symm y).det| *
        (q (e.symm y) * ENNReal.ofReal ‖fderiv ℝ f (e.symm y)‖) =
        q (e.symm y) * ENNReal.ofReal (‖fderiv ℝ f (e.symm y)‖ * |(fderiv ℝ e.symm y).det|) := by
      rw [ENNReal.ofReal_mul (norm_nonneg _)]
      ac_rfl
    _ = _ := by rw [hj]
lemma aZN
    {D : Set ℂ} (hD : IsOpen D) {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D)
    (e : OpenPartialHomeomorph ℂ ℂ) (heD : e.source ⊆ D)
    (he : ∀ z, (e z).re = f z) (heI : ContDiffOn ℝ 1 e.symm e.target)
    {T : Set ℂ} (hT : MeasurableSet T) (hb : IsBounded T) (hTe : T ⊆ e.target)
    {q : ℂ → ℝ≥0∞} (hq : Measurable q) :
    sB (e.symm '' T) f q := by
  let W := x4 e T q
  have hW : Measurable W := a4O e heI hT hTe hq
  let H : ℝ × ℝ → ℝ≥0∞ := fun p => W (Complex.measurableEquivRealProd.symm p)
  have hH : Measurable H := hW.comp Complex.measurableEquivRealProd.symm.measurable
  have vJ (t s : ℝ) : ic t s = Complex.measurableEquivRealProd.symm (t, s) := by
    apply Complex.ext <;> simp
  have nc : iu (e.symm '' T) f q = fun t => ∫⁻ s, H (t, s) := by
    funext t
    rw [aZM e he heI hT hb hTe hq]
    simp only [H, W, vJ]
  refine ⟨by rw [nc]; exact hH.lintegral_prod_right'.aemeasurable, ?_⟩
  rw [nc, ← lintegral_prod H hH.aemeasurable, ← Measure.volume_eq_prod]
  have hm := (Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd).lintegral_comp hW
  exact hm.trans (aZL hD hf e heD he heI hT hTe q).symm
lemma a0U {D : Set ℂ} (hD : IsOpen D)
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D) :
    IsOpen (D ∩ {z | fderiv ℝ f z ≠ 0}) :=
  (hf.continuousOn_fderiv_of_isOpen hD (by norm_num)).isOpen_inter_preimage
    hD isClosed_singleton.isOpen_compl
lemma aE3 {D : Set ℂ} (hD : IsOpen D)
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D) {x : ℂ} (hx : x ∈ D)
    (hr : fderiv ℝ f x ≠ 0) :
    ∃ U : Set ℂ, IsOpen U ∧ x ∈ U ∧ U ⊆ D ∩ {z | fderiv ℝ f z ≠ 0} ∧
      ∀ S : Set ℂ, MeasurableSet S → S ⊆ U →
        ∀ q : ℂ → ℝ≥0∞, Measurable q → sB S f q := by
  obtain ⟨e, hxe, heD, he, heC, heI⟩ := aBF hD hf hx hr
  let U := (e.source ∩ e ⁻¹' ball (e x) 1) ∩ (D ∩ {z | fderiv ℝ f z ≠ 0})
  have hU : IsOpen U :=
    (e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball).inter (a0U hD hf)
  refine ⟨U, hU, ⟨⟨hxe, mem_ball_self (by norm_num)⟩, hx, hr⟩, inter_subset_right, ?_⟩
  intro S hS hSU q hq
  have hSe : S ⊆ e.source := fun z hz => (hSU hz).1.1
  have hT : MeasurableSet (e '' S) :=
    hS.image_of_continuousOn_injOn (heC.continuousOn.mono hSe) (e.injOn.mono hSe)
  have hb : IsBounded (e '' S) := isBounded_ball.subset (by
    rintro y ⟨z, hz, rfl⟩
    exact (hSU hz).1.2)
  have hTe : e '' S ⊆ e.target := by
    rintro y ⟨z, hz, rfl⟩
    exact e.map_source (hSe hz)
  have h := aZN hD hf e heD he heI hT hb hTe hq
  have heq : e.symm '' (e '' S) = S := by
    exact e.toPartialEquiv.symm_image_image_of_subset_source hSe
  rwa [heq] at h
end Group
section Group
open scoped ENNReal Classical
lemma ak7 {D : Set ℂ} (hD : IsOpen D)
    {f : ℂ → ℝ} (hf : ContinuousOn f D) {A : Set ℂ} (hA : MeasurableSet A)
    (hAD : A ⊆ D) (t : ℝ) : MeasurableSet (A ∩ {z | f z = t}) := by
  have he : A ∩ {z | f z = t} = A ∩ (D ∩ {z | f z = t}) := by
    ext z
    constructor
    · exact fun hz => ⟨hz.1, hAD hz.1, hz.2⟩
    · exact fun hz => ⟨hz.1, hz.2.2⟩
  rw [he]
  exact hA.inter (Xg hD hf t)
lemma bjr {D : Set ℂ} (hD : IsOpen D)
    {f : ℂ → ℝ} (hf : ContinuousOn f D) (A : ℕ → Set ℂ)
    (hA : ∀ n, MeasurableSet (A n)) (hdj : Pairwise (Disjoint on A))
    (hAD : ∀ n, A n ⊆ D) (q : ℂ → ℝ≥0∞) (t : ℝ) :
    iu (⋃ n, A n) f q t = ∑' n, iu (A n) f q t := by
  simp only [iu, iUnion_inter]
  apply lintegral_iUnion (fun n => ak7 hD hf (hA n) (hAD n) t)
  exact fun i j hij => (hdj hij).mono inter_subset_left inter_subset_left
lemma bjw {D : Set ℂ} (hD : IsOpen D)
    {f : ℂ → ℝ} (hf : ContinuousOn f D) (A : ℕ → Set ℂ)
    (hA : ∀ n, MeasurableSet (A n)) (hdj : Pairwise (Disjoint on A))
    (hAD : ∀ n, A n ⊆ D) (q : ℂ → ℝ≥0∞)
    (cd : ∀ n, sB (A n) f q) :
    sB (⋃ n, A n) f q := by
  have heq : iu (⋃ n, A n) f q =
      fun t => ∑' n, iu (A n) f q t :=
    funext (bjr hD hf A hA hdj hAD q)
  refine ⟨by rw [heq]; exact AEMeasurable.tsum (fun n => (cd n).1), ?_⟩
  rw [heq, lintegral_tsum (fun n => (cd n).1)]
  calc
    (∑' n, ∫⁻ t, iu (A n) f q t) =
        ∑' n, ∫⁻ z in A n, q z * ENNReal.ofReal ‖fderiv ℝ f z‖ :=
      tsum_congr (fun n => (cd n).2)
    _ = _ := (lintegral_iUnion hA hdj (fun z => q z * ENNReal.ofReal ‖fderiv ℝ f z‖)).symm
lemma bdc {D : Set ℂ} (hD : IsOpen D)
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D)
    {q : ℂ → ℝ≥0∞} (hq : Measurable q) :
    sB (D ∩ {z | fderiv ℝ f z ≠ 0}) f q := by
  let R := D ∩ {z | fderiv ℝ f z ≠ 0}
  rcases R.eq_empty_or_nonempty with pa | hne
  · change sB R f q
    rw [pa]
    constructor
    · have he : iu ∅ f q = fun _ : ℝ => 0 := by
        funext t
        simp [iu]
      rw [he]
      exact measurable_const.aemeasurable
    · simp [iu]
  let : Nonempty R := hne.to_subtype
  choose U hU hxU hUR hco using fun x : R =>
    aE3 hD hf x.property.1 x.property.2
  have ay : R ⊆ ⋃ x : R, U x := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  have kM : IsLindelof R := isLindelof_iff_lindelofSpace.mpr inferInstance
  obtain ⟨v, hv⟩ := kM.indexed_countable_subcover U hU ay
  let A : ℕ → Set ℂ := disjointed (fun n => U (v n))
  have hAU : ∀ n, A n ⊆ U (v n) := fun n => disjointed_subset _ n
  have hA : ∀ n, MeasurableSet (A n) := fun n =>
    MeasurableSet.disjointed (fun j => (hU (v j)).measurableSet) n
  have hAD : ∀ n, A n ⊆ D := fun n => (hAU n).trans ((hUR (v n)).trans inter_subset_left)
  have cd : ∀ n, sB (A n) f q := fun n =>
    hco (v n) (A n) (hA n) (hAU n) q hq
  have heq : (⋃ n, A n) = R := by
    rw [show A = disjointed (fun n => U (v n)) by rfl, iUnion_disjointed]
    exact (iUnion_subset (fun n => hUR (v n))).antisymm hv
  have h := bjw hD hf.continuousOn A hA (disjoint_disjointed _) hAD q cd
  rwa [heq] at h
end Group
section Group
open Metric
open scoped ENNReal Classical
lemma aMz
    {X Y : Type} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y]
    (A : Set X) (f : X → Y) (r : ℕ → ℝ≥0∞) (hr : Tendsto r atTop (𝓝 0))
    (T : ℕ → ℕ → Set X) (hT : ∀ n k, ediam (T n k) ≤ r n)
    (ay : ∀ n, A ⊆ ⋃ k, T n k) (y : Y) :
    (μH[1] : Measure X) (A ∩ f ⁻¹' {y}) ≤
      liminf (fun n => ∑' k, if y ∈ closure (f '' T n k) then ediam (T n k) else 0) atTop := by
  let S (n k : ℕ) := A ∩ f ⁻¹' {y} ∩ T n k
  have hS : ∀ n k, ediam (S n k) ≤ r n := fun n k =>
    (ediam_mono inter_subset_right).trans (hT n k)
  have eE : ∀ n, A ∩ f ⁻¹' {y} ⊆ ⋃ k, S n k := by
    intro n x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp (ay n hx.1)
    exact mem_iUnion.mpr ⟨k, hx, hk⟩
  have h := Measure.hausdorffMeasure_le_liminf_tsum 1 (A ∩ f ⁻¹' {y}) r hr S
    (.of_forall hS) (.of_forall eE)
  simp only [ENNReal.rpow_one] at h
  apply h.trans
  apply liminf_le_liminf _ (by isBoundedDefault) (by isBoundedDefault)
  apply Eventually.of_forall
  intro n
  apply ENNReal.tsum_le_tsum
  intro k
  split_ifs with hy
  · exact ediam_mono inter_subset_right
  · have pa : S n k = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx, hxT⟩
      exact hy (subset_closure ⟨x, hxT, hx.2⟩)
    simp only [pa, ediam_empty]
    exact le_rfl
lemma aYa {X : Type} [EMetricSpace X] (S : Set X) :
    (⨆ _ : S.Nonempty, ediam S ^ (2 : ℝ)) = ediam S ^ (2 : ℝ) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · simp only [iSup_pos hS]
lemma aFK
    {X : Type} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : Set X) (hA : (μH[2] : Measure X) A < ∞)
    (r ε : ℝ≥0∞) (hr : 0 < r) (hε : 0 < ε) :
    ∃ T : ℕ → Set X, A ⊆ ⋃ k, T k ∧ (∀ k, ediam (T k) ≤ r) ∧
      (∑' k, ediam (T k) ^ (2 : ℕ)) < (μH[2] : Measure X) A + ε := by
  have hle : (⨅ (T : ℕ → Set X) (_ : A ⊆ ⋃ k, T k) (_ : ∀ k, ediam (T k) ≤ r),
      ∑' k, ⨆ _ : (T k).Nonempty, ediam (T k) ^ (2 : ℝ)) ≤ (μH[2] : Measure X) A := by
    rw [Measure.hausdorffMeasure_apply]
    exact le_iSup_of_le r (le_iSup_of_le hr le_rfl)
  have hlt := hle.trans_lt (ENNReal.lt_add_right hA.ne hε.ne')
  simp only [iInf_lt_iff] at hlt
  obtain ⟨T, hc, hd, bE⟩ := hlt
  refine ⟨T, hc, hd, ?_⟩
  simp_rw [aYa] at bE
  simpa only [ENNReal.rpow_two] using bE
end Group
section Group
open Metric
open scoped ENNReal NNReal Classical
set_option maxHeartbeats 480000 in
lemma aC0
    {X : Type} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : Set X) (hA : (μH[2] : Measure X) A < ∞)
    (L : ℝ≥0) (f : X → ℝ) (hf : LipschitzWith L f)
    (δ : ℝ≥0∞) (hδ : 0 < δ) :
    ∃ G : ℝ → ℝ≥0∞, Measurable G ∧
      (∀ y, (μH[1] : Measure X) (A ∩ f ⁻¹' {y}) ≤ G y) ∧
      (∫⁻ y, G y) ≤ (L : ℝ≥0∞) * ((μH[2] : Measure X) A + δ) := by
  let ε : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (1 / (n + 1 : ℝ))
  have hε : ∀ n, 0 < ε n := fun n => ENNReal.ofReal_pos.mpr (by positivity)
  have uA : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  choose T ay eT bE using fun n =>
    aFK A hA (ε n) δ (hε n) hδ
  let g : ℕ → ℝ → ℝ≥0∞ := fun n y =>
    ∑' k, if y ∈ closure (f '' T n k) then ediam (T n k) else 0
  have hgm : ∀ n, Measurable (g n) := by
    intro n
    apply Measurable.tsum
    intro k
    exact Measurable.ite isClosed_closure.measurableSet measurable_const measurable_const
  have GJ : ∀ n, (∫⁻ y, g n y) ≤ (L : ℝ≥0∞) * ((μH[2] : Measure X) A + δ) := by
    intro n
    calc
      (∫⁻ y, g n y) = ∑' k, ediam (T n k) * volume (closure (f '' T n k)) := by
        rw [show g n = fun y => ∑' k, (closure (f '' T n k)).indicator
          (fun _ => ediam (T n k)) y by rfl]
        rw [lintegral_tsum (fun k => measurable_const.indicator
          isClosed_closure.measurableSet |>.aemeasurable)]
        simp only [lintegral_indicator isClosed_closure.measurableSet, lintegral_const,
          Measure.restrict_apply_univ]
      _ ≤ ∑' k, ediam (T n k) * ((L : ℝ≥0∞) * ediam (T n k)) := by
        apply ENNReal.tsum_le_tsum
        intro k
        apply mul_le_mul' le_rfl
        exact (Real.volume_le_diam _).trans ((ediam_closure _).le.trans (hf.ediam_image_le _))
      _ = (L : ℝ≥0∞) * ∑' k, ediam (T n k) ^ (2 : ℕ) := by
        simp_rw [mul_left_comm (ediam _) (L : ℝ≥0∞), ← pow_two]
        exact ENNReal.tsum_mul_left
      _ ≤ (L : ℝ≥0∞) * ((μH[2] : Measure X) A + δ) := by
        exact mul_le_mul' le_rfl (bE n).le
  refine ⟨fun y => liminf (fun n => g n y) atTop, Measurable.liminf hgm,
    aMz A f ε uA T eT ay, ?_⟩
  apply (lintegral_liminf_le hgm).trans
  have hm : liminf (fun n => ∫⁻ y, g n y) atTop ≤
      liminf (fun _ : ℕ => (L : ℝ≥0∞) * ((μH[2] : Measure X) A + δ)) atTop :=
    liminf_le_liminf (Eventually.of_forall GJ)
  simpa only [liminf_const] using hm
lemma aCf
    {X : Type} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : Set X) (hA : (μH[2] : Measure X) A < ∞)
    (L : ℝ≥0) (f : X → ℝ) (hf : LipschitzWith L f) :
    ∃ G : ℝ → ℝ≥0∞, Measurable G ∧
      (∀ y, (μH[1] : Measure X) (A ∩ f ⁻¹' {y}) ≤ G y) ∧
      (∫⁻ y, G y) ≤ (L : ℝ≥0∞) * (μH[2] : Measure X) A := by
  let δ : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (1 / (n + 1 : ℝ))
  have hδ : ∀ n, 0 < δ n := fun n => ENNReal.ofReal_pos.mpr (by positivity)
  have rb : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ, ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  choose G hG hbound hint using fun n => aC0 A hA L f hf (δ n) (hδ n)
  refine ⟨fun y => ⨅ n, G n y, Measurable.iInf hG,
    (fun y => le_iInf (fun n => hbound n y)), ?_⟩
  have ht : Tendsto (fun n => (L : ℝ≥0∞) * ((μH[2] : Measure X) A + δ n)) atTop
      (𝓝 ((L : ℝ≥0∞) * (μH[2] : Measure X) A)) := by
    simpa only [add_zero] using
      ENNReal.Tendsto.const_mul (tendsto_const_nhds.add rb) (Or.inr ENNReal.coe_ne_top)
  apply ge_of_tendsto' ht
  intro n
  exact (lintegral_mono (fun y => iInf_le (fun k => G k y) n)).trans (hint n)
set_option maxHeartbeats 480000 in
lemma ax1
    {D : Set ℂ} (hD : IsOpen D) {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D)
    {A : Set ℂ} (hA : MeasurableSet A) (hAD : A ⊆ D)
    (Lr : (μH[2] : Measure ℂ) A < ∞)
    (qV : ∀ x ∈ A, fderiv ℝ f x = 0) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ G : ℝ → ℝ≥0∞, Measurable G ∧
      (∀ y, (μH[1] : Measure ℂ) (A ∩ f ⁻¹' {y}) ≤ G y) ∧
      (∫⁻ y, G y) ≤ (ε : ℝ≥0∞) * (μH[2] : Measure ℂ) A := by
  obtain ⟨U, L, hU, ay, hUD, i7, bu⟩ :=
    KZ hD hf (show (0 : ℝ) < ε from hε)
  let P : ℕ → Set ℂ := fun n => A ∩ disjointed U n
  have hP : ∀ n, MeasurableSet (P n) := fun n =>
    hA.inter (MeasurableSet.disjointed (fun j => (hU j).measurableSet) n)
  have hPA : ∀ n, P n ⊆ A := fun _ => inter_subset_left
  have hPU : ∀ n, P n ⊆ U n := fun n => inter_subset_right.trans (disjointed_subset U n)
  have hdj : Pairwise (Disjoint on P) := fun i j hij =>
    (disjoint_disjointed U hij).mono inter_subset_right inter_subset_right
  have agw : (⋃ n, P n) = A := by
    dsimp only [P]
    rw [← inter_iUnion, iUnion_disjointed, inter_eq_left.mpr (hAD.trans ay)]
  have hLP : ∀ n, LipschitzOnWith ε f (P n) := by
    intro n
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro a ha b hb
    have hL : (L n : ℝ) ≤ ε := by
      have h := bu n a (hPU n ha)
      simpa only [qV a (hPA n ha), norm_zero, zero_add] using h
    exact ((i7 n).dist_le_mul a (hPU n ha) b (hPU n hb)).trans
      (mul_le_mul_of_nonneg_right hL (dist_nonneg))
  choose g hg heq using fun n => (hLP n).extend_real
  have bj : ∀ n, (μH[2] : Measure ℂ) (P n) < ∞ := fun n =>
    (measure_mono (hPA n)).trans_lt Lr
  choose G hG hbound hint using fun n =>
    aCf (P n) (bj n) ε (g n) (hg n)
  have aOD : ∀ n y, P n ∩ (g n) ⁻¹' {y} = P n ∩ f ⁻¹' {y} := by
    intro n y
    ext x
    by_cases hx : x ∈ P n
    · simp only [mem_inter_iff, hx, true_and, mem_preimage, mem_singleton_iff, ← heq n hx]
    · simp only [mem_inter_iff, hx, false_and]
  refine ⟨fun y => ∑' n, G n y, Measurable.tsum hG, ?_, ?_⟩
  · intro y
    calc
      (μH[1] : Measure ℂ) (A ∩ f ⁻¹' {y}) =
          (μH[1] : Measure ℂ) (⋃ n, P n ∩ f ⁻¹' {y}) := by rw [← iUnion_inter, agw]
      _ ≤ ∑' n, (μH[1] : Measure ℂ) (P n ∩ f ⁻¹' {y}) := measure_iUnion_le _
      _ ≤ ∑' n, G n y := ENNReal.tsum_le_tsum (fun n => by rw [← aOD]; exact hbound n y)
  · rw [lintegral_tsum (fun n => (hG n).aemeasurable)]
    calc
      (∑' n, ∫⁻ y, G n y) ≤ ∑' n, (ε : ℝ≥0∞) * (μH[2] : Measure ℂ) (P n) :=
        ENNReal.tsum_le_tsum hint
      _ = (ε : ℝ≥0∞) * (μH[2] : Measure ℂ) A := by
        rw [ENNReal.tsum_mul_left, ← measure_iUnion hdj hP, agw]
lemma arI
    {D : Set ℂ} (hD : IsOpen D) {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D)
    {A : Set ℂ} (hA : MeasurableSet A) (hAD : A ⊆ D)
    (Lr : (μH[2] : Measure ℂ) A < ∞)
    (qV : ∀ x ∈ A, fderiv ℝ f x = 0) :
    ∀ᵐ y, (μH[1] : Measure ℂ) (A ∩ f ⁻¹' {y}) = 0 := by
  let ε : ℕ → ℝ≥0 := fun n => ⟨1 / (n + 1 : ℝ), by positivity⟩
  have hε : ∀ n, 0 < ε n := fun n => by change (0 : ℝ) < 1 / (n + 1 : ℝ); positivity
  choose G hG hbound hint using fun n => ax1 hD hf hA hAD Lr qV (ε n) (hε n)
  let H : ℝ → ℝ≥0∞ := fun y => ⨅ n, G n y
  have hH : Measurable H := Measurable.iInf hG
  have uA : Tendsto (fun n => (ε n : ℝ≥0∞)) atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have heq : (fun n => (ε n : ℝ≥0∞)) = fun n : ℕ => ENNReal.ofReal (1 / (n + 1 : ℝ)) := by
      funext n
      exact (ENNReal.ofReal_eq_coe_nnreal (by positivity)).symm
    rw [heq]
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using h
  have aP5 : (∫⁻ y, H y) = 0 := by
    apply le_antisymm _ bot_le
    have ht := ENNReal.Tendsto.mul_const uA (Or.inr Lr.ne)
    simp only [zero_mul] at ht
    apply ge_of_tendsto' ht
    intro n
    exact (lintegral_mono (fun y => iInf_le (fun k => G k y) n)).trans (hint n)
  filter_upwards [(lintegral_eq_zero_iff hH).mp aP5] with y hy
  apply le_antisymm _ bot_le
  change H y = 0 at hy
  exact (le_iInf (fun n => hbound n y)).trans_eq hy
end Group
section Group
open Metric Bornology
open scoped ENNReal NNReal Classical
lemma atk {A : Set ℂ} (hA : IsBounded A) :
    (μH[2] : Measure ℂ) A < ∞ := by
  have h := Complex.antilipschitz_equivRealProd.le_hausdorffMeasure_image
    (by norm_num : (0 : ℝ) ≤ 2) A
  rw [MeasureTheory.hausdorffMeasure_prod_real] at h
  apply h.trans_lt
  apply ENNReal.mul_lt_top
  · finiteness
  · exact (Complex.lipschitz_equivRealProd.isBounded_image hA).measure_lt_top
lemma ak4 {D : Set ℂ} (hD : IsOpen D)
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D) :
    MeasurableSet (D ∩ {z | fderiv ℝ f z = 0}) := by
  let g : ℂ → ℝ := D.piecewise (fun z => ‖fderiv ℝ f z‖) (fun _ => 0)
  have hc := (hf.continuousOn_fderiv_of_isOpen hD (by norm_num)).norm
  have hg : Measurable g := hc.measurable_piecewise continuousOn_const hD.measurableSet
  have heq : D ∩ {z | fderiv ℝ f z = 0} = D ∩ g ⁻¹' {0} := by
    ext z
    by_cases hz : z ∈ D <;> simp [g, hz]
  rw [heq]
  exact hD.measurableSet.inter (hg (measurableSet_singleton _))
lemma arJ {D : Set ℂ} (hD : IsOpen D)
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D) :
    ∀ᵐ y, (μH[1] : Measure ℂ) ((D ∩ {z | fderiv ℝ f z = 0}) ∩ f ⁻¹' {y}) = 0 := by
  let A : Set ℂ := D ∩ {z | fderiv ℝ f z = 0}
  have hA : MeasurableSet A := ak4 hD hf
  let S : ℕ → Set ℂ := fun n => A ∩ closedBall 0 n
  have hS : ∀ n, MeasurableSet (S n) := fun _ => hA.inter isClosed_closedBall.measurableSet
  have ay : (⋃ n, S n) = A := by
    simp only [S, ← inter_iUnion, iUnion_closedBall_nat, inter_univ]
  have hn : ∀ n, ∀ᵐ y, (μH[1] : Measure ℂ) (S n ∩ f ⁻¹' {y}) = 0 := by
    intro n
    apply arI hD hf (hS n)
    · exact inter_subset_left.trans inter_subset_left
    · exact atk (isBounded_closedBall.subset inter_subset_right)
    · exact fun z hz => hz.1.2
  filter_upwards [ae_all_iff.mpr hn] with y hy
  change (μH[1] : Measure ℂ) (A ∩ f ⁻¹' {y}) = 0
  apply le_antisymm _ bot_le
  calc
    (μH[1] : Measure ℂ) (A ∩ f ⁻¹' {y}) =
        (μH[1] : Measure ℂ) (⋃ n, S n ∩ f ⁻¹' {y}) := by rw [← iUnion_inter, ay]
    _ ≤ ∑' n, (μH[1] : Measure ℂ) (S n ∩ f ⁻¹' {y}) := measure_iUnion_le _
    _ = 0 := by simp only [hy, tsum_zero]
lemma arK {D : Set ℂ} (hD : IsOpen D)
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D) (q : ℂ → ℝ≥0∞) :
    ∀ᵐ y, (∫⁻ z in ((D ∩ {z | fderiv ℝ f z = 0}) ∩ f ⁻¹' {y}), q z ∂μH[1]) = 0 := by
  filter_upwards [arJ hD hf] with y hy
  rw [Measure.restrict_eq_zero.mpr hy]
  exact lintegral_zero_measure q
end Group
section Group
open scoped ENNReal Classical
theorem bjq : dk := by
  intro D hD f hf q hq
  let R := D ∩ {z | fderiv ℝ f z ≠ 0}
  let C := D ∩ {z | fderiv ℝ f z = 0}
  have hR : sB R f q := bdc hD hf hq
  have hCm : MeasurableSet C := ak4 hD hf
  have hCD : C ⊆ D := inter_subset_left
  have hRC : Disjoint R C := by
    apply disjoint_left.mpr
    intro z hzR hzC
    exact hzR.2 hzC.2
  have hDC : D = R ∪ C := by
    ext z
    simp only [R, C, mem_union, mem_inter_iff, mem_ofPred_eq]
    tauto
  have aJJ : ∀ᵐ t, iu C f q t = 0 :=
    arK hD hf q
  have kP (t : ℝ) : iu D f q t =
      iu R f q t + iu C f q t := by
    unfold iu
    rw [hDC, union_inter_distrib_right]
    exact lintegral_union (ak7 hD hf.continuousOn hCm hCD t)
      (hRC.mono inter_subset_left inter_subset_left)
  have heq : iu D f q =ᵐ[volume] iu R f q := by
    filter_upwards [aJJ] with t ht
    rw [kP t, ht, add_zero]
  have hCE : (∫⁻ z in C, q z * ENNReal.ofReal ‖fderiv ℝ f z‖) = 0 := by
    apply setLIntegral_eq_zero hCm
    intro z hz
    change q z * ENNReal.ofReal ‖fderiv ℝ f z‖ = 0
    have hz0 : fderiv ℝ f z = 0 := hz.2
    rw [hz0, norm_zero, ENNReal.ofReal_zero, mul_zero]
  refine ⟨hR.1.congr heq.symm, ?_⟩
  calc
    (∫⁻ t, iu D f q t) = ∫⁻ t, iu R f q t :=
      lintegral_congr_ae heq
    _ = ∫⁻ z in R, q z * ENNReal.ofReal ‖fderiv ℝ f z‖ := hR.2
    _ = ∫⁻ z in D, q z * ENNReal.ofReal ‖fderiv ℝ f z‖ := by
      conv_rhs => rw [hDC, lintegral_union hCm hRC, hCE, add_zero]
end Group
end OMA.S_arxiv_2603_15098
end Work

open OMA.S_arxiv_2603_15098 in
theorem OMA.solution : OMA.R_arxiv_2603_15098_R2_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  exact bjq
