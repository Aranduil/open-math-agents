import OMAStatements.S_arxiv_2604_16653_c2
import Mathlib


namespace OMA.TR
open MeasureTheory ProbabilityTheory Filter Topology ENNReal OMA.S_arxiv_2604_16653_c2

variable {X Y : Type} [MetricSpace X] [MeasurableSpace X] [MetricSpace Y] [MeasurableSpace Y]

/-- `π` is a coupling of `μ` and `ν`. -/
def Cpl (π : Measure (X × X)) (μ ν : Measure X) : Prop := π.map Prod.fst = μ ∧ π.map Prod.snd = ν

/-- The cost of a plan. -/
noncomputable def cost (p : ℝ) (π : Measure (X × X)) : ℝ≥0∞ := ∫⁻ z, edist z.1 z.2 ^ p ∂π

lemma Wp_le {p : ℝ} (hp : 1 ≤ p) {π : Measure (X × X)} {μ ν : Measure X} (h : Cpl π μ ν) :
    Wp p μ ν ≤ cost p π ^ (1 / p) :=
  ENNReal.rpow_le_rpow (iInf₂_le π h) (by positivity)

lemma Wp_rpow_le {p : ℝ} (hp : 1 ≤ p) {π : Measure (X × X)} {μ ν : Measure X} (h : Cpl π μ ν) :
    Wp p μ ν ^ p ≤ cost p π := by
  have h0 : (0 : ℝ) < p := by linarith
  calc Wp p μ ν ^ p ≤ (cost p π ^ (1 / p)) ^ p := ENNReal.rpow_le_rpow (Wp_le hp h) h0.le
    _ = cost p π := by rw [← ENNReal.rpow_mul, one_div_mul_cancel h0.ne', ENNReal.rpow_one]

lemma exists_cpl {p : ℝ} (hp : 1 ≤ p) {μ ν : Measure X} {e : ℝ≥0∞} (h : Wp p μ ν < e) :
    ∃ π, Cpl π μ ν ∧ cost p π < e ^ p := by
  have h0 : (0 : ℝ) < p := by linarith
  unfold Wp at h
  rw [one_div, ENNReal.rpow_inv_lt_iff h0, iInf_lt_iff] at h
  obtain ⟨π, h⟩ := h
  rw [iInf_lt_iff] at h
  obtain ⟨h1, h2⟩ := h
  exact ⟨π, h1, h2⟩

lemma Cpl.symm {π : Measure (X × X)} {μ ν : Measure X} (h : Cpl π μ ν) : Cpl (π.map Prod.swap) ν μ := by
  constructor
  · rw [Measure.map_map measurable_fst measurable_swap]; exact h.2
  · rw [Measure.map_map measurable_snd measurable_swap]; exact h.1

variable [BorelSpace X] [SecondCountableTopology X]

lemma meas_cost (p : ℝ) : Measurable (fun z : X × X => edist z.1 z.2 ^ p) :=
  (measurable_edist).pow_const p

lemma cost_swap (p : ℝ) (π : Measure (X × X)) : cost p (π.map Prod.swap) = cost p π := by
  unfold cost
  rw [lintegral_map (meas_cost p) measurable_swap]
  simp only [Prod.fst_swap, Prod.snd_swap, edist_comm]

lemma Wp_symm {p : ℝ} (hp : 1 ≤ p) (μ ν : Measure X) : Wp p μ ν = Wp p ν μ := by
  have key : ∀ μ ν : Measure X, Wp p μ ν ≤ Wp p ν μ := by
    intro μ ν
    refine le_of_forall_gt fun e he => ?_
    obtain ⟨π, h1, h2⟩ := exists_cpl hp he
    have h3 := Wp_rpow_le hp h1.symm
    rw [cost_swap] at h3
    exact (ENNReal.rpow_lt_rpow_iff (by linarith : 0 < p)).mp (h3.trans_lt h2)
  exact le_antisymm (key _ _) (key _ _)

lemma markov {p : ℝ} (hp : 1 ≤ p) (π : Measure (X × X)) {s : ℝ} (hs : 0 < s) :
    π {z | ENNReal.ofReal s ≤ edist z.1 z.2} ≤ cost p π / ENNReal.ofReal s ^ p := by
  have h0 : (0 : ℝ) < p := by linarith
  have h1 := meas_ge_le_lintegral_div (μ := π) (meas_cost p).aemeasurable (ε := ENNReal.ofReal s ^ p)
    (by simp [ENNReal.rpow_eq_zero_iff, hs, h0.not_gt]) (by finiteness)
  refine le_trans (measure_mono ?_) h1
  intro z hz
  exact ENNReal.rpow_le_rpow hz h0.le

/-- Mass of balls under a coupling. -/
lemma ball_le {p : ℝ} (hp : 1 ≤ p) {π : Measure (X × X)} {μ ν : Measure X} (h : Cpl π μ ν) (x : X) (r : ℝ)
    {s : ℝ} (hs : 0 < s) :
    μ (Metric.ball x r) ≤ ν (Metric.ball x (r + s)) + cost p π / ENNReal.ofReal s ^ p := by
  rw [← h.1, ← h.2, Measure.map_apply measurable_fst measurableSet_ball,
    Measure.map_apply measurable_snd measurableSet_ball]
  refine le_trans ?_ (add_le_add_right (markov hp π hs) _)
  refine le_trans (measure_mono ?_) (measure_union_le _ _)
  intro z hz
  by_cases h1 : ENNReal.ofReal s ≤ edist z.1 z.2
  · exact Or.inr h1
  · left
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg, not_le] at h1
    simp only [Set.mem_preimage, Metric.mem_ball] at hz ⊢
    calc dist z.2 x ≤ dist z.1 z.2 + dist z.1 x := dist_triangle_left _ _ _
      _ < r + s := by linarith

/-- The triangle inequality, by gluing two couplings. -/
lemma Wp_triangle [CompleteSpace X] {p : ℝ} (hp : 1 ≤ p) (μ ν ρ : Measure X) [IsProbabilityMeasure ν] :
    Wp p μ ρ ≤ Wp p μ ν + Wp p ν ρ := by
  have h0 : (0 : ℝ) < p := by linarith
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin => ?_
  have hε' : (ε : ℝ≥0∞) / 2 ≠ 0 := by simp [hε.ne']
  have f1 : Wp p μ ν ≠ ∞ := (lt_of_le_of_lt le_self_add hfin).ne
  have f2 : Wp p ν ρ ≠ ∞ := (lt_of_le_of_lt le_add_self hfin).ne
  obtain ⟨π₁, c1, d1⟩ := exists_cpl hp (ENNReal.lt_add_right f1 hε')
  obtain ⟨π₂, c2, d2⟩ := exists_cpl hp (ENNReal.lt_add_right f2 hε')
  have c1' := c1.symm
  set π₁' := π₁.map Prod.swap with hπ
  haveI : Nonempty X := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have : ν Set.univ = 0 := by rw [Set.eq_empty_of_isEmpty (Set.univ : Set X), measure_empty]
    simp at this
  haveI : IsProbabilityMeasure π₁' := by
    constructor
    have h2 : π₁'.map Prod.fst Set.univ = 1 := by rw [c1'.1]; simp
    rwa [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h2
  haveI : IsProbabilityMeasure π₂ := by
    constructor
    have h2 : π₂.map Prod.fst Set.univ = 1 := by rw [c2.1]; simp
    rwa [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h2
  let κ₁ := π₁'.condKernel
  let κ₂ := π₂.condKernel
  have e1 : ν ⊗ₘ κ₁ = π₁' := by rw [← c1'.1]; exact π₁'.disintegrate π₁'.condKernel
  have e2 : ν ⊗ₘ κ₂ = π₂ := by rw [← c2.1]; exact π₂.disintegrate π₂.condKernel
  let G : Measure (X × X × X) := ν ⊗ₘ (κ₁ ×ₖ κ₂)
  have g1 : G.map (fun w => (w.1, w.2.1)) = π₁' := by
    rw [← e1, show κ₁ = (κ₁ ×ₖ κ₂).map Prod.fst by
      rw [← Kernel.fst_eq, Kernel.fst_prod], Measure.compProd_map measurable_fst]
    rfl
  have g2 : G.map (fun w => (w.1, w.2.2)) = π₂ := by
    rw [← e2, show κ₂ = (κ₁ ×ₖ κ₂).map Prod.snd by
      rw [← Kernel.snd_eq, Kernel.snd_prod], Measure.compProd_map measurable_snd]
    rfl
  have c3 : Cpl (G.map (fun w => (w.2.1, w.2.2))) μ ρ := by
    constructor
    · rw [Measure.map_map measurable_fst (by fun_prop), ← c1'.2, ← g1,
        Measure.map_map measurable_snd (by fun_prop)]; rfl
    · rw [Measure.map_map measurable_snd (by fun_prop), ← c2.2, ← g2,
        Measure.map_map measurable_snd (by fun_prop)]; rfl
  refine (Wp_le hp c3).trans ?_
  have h3 : cost p (G.map (fun w => (w.2.1, w.2.2))) ^ (1 / p) ≤
      cost p π₁' ^ (1 / p) + cost p π₂ ^ (1 / p) := by
    unfold cost
    rw [← g1, ← g2, lintegral_map (meas_cost p) (by fun_prop), lintegral_map (meas_cost p) (by fun_prop),
      lintegral_map (meas_cost p) (by fun_prop)]
    refine le_trans ?_ (ENNReal.lintegral_Lp_add_le (μ := G) (f := fun w => edist w.1 w.2.1)
      (g := fun w => edist w.1 w.2.2) (by fun_prop) (by fun_prop) hp)
    refine ENNReal.rpow_le_rpow (lintegral_mono fun w => ?_) (by positivity)
    exact ENNReal.rpow_le_rpow (edist_triangle_left _ _ _) h0.le
  refine h3.trans ?_
  have h4 : ∀ {c e : ℝ≥0∞}, c < e ^ p → c ^ (1 / p) ≤ e := by
    intro c e h
    rw [one_div]
    exact (ENNReal.rpow_inv_le_iff h0).mpr h.le
  calc cost p π₁' ^ (1 / p) + cost p π₂ ^ (1 / p) ≤ (Wp p μ ν + ε / 2) + (Wp p ν ρ + ε / 2) := by
        rw [cost_swap]; exact add_le_add (h4 d1) (h4 d2)
    _ = Wp p μ ν + Wp p ν ρ + (ε / 2 + ε / 2) := by ring
    _ = _ := by rw [ENNReal.add_halves]


lemma Cpl.isProb {π : Measure (X × X)} {μ ν : Measure X} [IsProbabilityMeasure μ] (h : Cpl π μ ν) :
    IsProbabilityMeasure π := by
  constructor
  have h2 : π.map Prod.fst Set.univ = 1 := by rw [h.1]; simp
  rwa [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h2

/-- Integrals of Lipschitz functions are controlled by the Wasserstein distance. -/
lemma lip_test {p : ℝ} (hp : 1 ≤ p) {μ ν : Measure X} [IsProbabilityMeasure μ] (g : X → ℝ≥0∞) (hg : Measurable g)
    (K : NNReal) (hK : ∀ x y, g x ≤ g y + K * edist x y) {e : ℝ≥0∞} (he : Wp p μ ν < e) :
    ∫⁻ x, g x ∂μ ≤ ∫⁻ x, g x ∂ν + K * e := by
  have h0 : (0 : ℝ) < p := by linarith
  obtain ⟨π, c, d⟩ := exists_cpl hp he
  haveI := c.isProb
  have h1 : ∫⁻ z, edist z.1 z.2 ∂π ≤ e := by
    have h2 := eLpNorm'_le_eLpNorm'_of_exponent_le (μ := π) (f := fun z : X × X => edist z.1 z.2) one_pos hp
      (by exact measurable_edist.aestronglyMeasurable)
    simp only [eLpNorm', enorm_eq_self, ENNReal.rpow_one, div_one] at h2
    refine h2.trans ?_
    rw [one_div]
    exact (ENNReal.rpow_inv_le_iff h0).mpr d.le
  calc ∫⁻ x, g x ∂μ = ∫⁻ z, g z.1 ∂π := by rw [← c.1, lintegral_map hg measurable_fst]
    _ ≤ ∫⁻ z, (g z.2 + K * edist z.1 z.2) ∂π := lintegral_mono fun z => hK _ _
    _ = ∫⁻ z, g z.2 ∂π + K * ∫⁻ z, edist z.1 z.2 ∂π := by
        rw [lintegral_add_left (show Measurable (fun z : X × X => g z.2) from hg.comp measurable_snd),
          lintegral_const_mul _ measurable_edist]
    _ ≤ _ := by
        rw [← c.2, lintegral_map hg measurable_snd]
        gcongr

/-- A plan between `μ` and a perturbed image of `μ`. -/
lemma mix {p : ℝ} (hp : 1 ≤ p) (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X) (hT : Measurable T)
    (t s : ℝ≥0∞) (hts : t + s = 1) (B : Measure X) (hB : B Set.univ = s) :
    Wp p μ (t • μ.map T + B) ^ p ≤ ∫⁻ x, edist x (T x) ^ p ∂μ + ∫⁻ b, ∫⁻ x, edist x b ^ p ∂μ ∂B := by
  have h0 : (0 : ℝ) < p := by linarith
  have ht : t ≤ 1 := hts ▸ le_self_add
  haveI : IsFiniteMeasure B := ⟨by rw [hB]; exact lt_of_le_of_lt (hts ▸ le_add_self) one_lt_top⟩
  have c : Cpl (t • μ.map (fun x => (x, T x)) + μ.prod B) μ (t • μ.map T + B) := by
    constructor
    · rw [Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_map measurable_fst (by fun_prop),
        Measure.map_fst_prod, hB]
      change t • μ.map id + s • μ = μ
      rw [Measure.map_id, ← add_smul, hts, one_smul]
    · rw [Measure.map_add _ _ measurable_snd, Measure.map_smul, Measure.map_map measurable_snd (by fun_prop),
        Measure.map_snd_prod, measure_univ, one_smul]
      rfl
  refine (Wp_rpow_le hp c).trans ?_
  unfold cost
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_map (meas_cost p) (by fun_prop),
    lintegral_prod_symm' _ (meas_cost p)]
  refine add_le_add ?_ le_rfl
  calc t • ∫⁻ x, edist x (T x) ^ p ∂μ ≤ 1 • ∫⁻ x, edist x (T x) ^ p ∂μ := by
        rw [smul_eq_mul, one_smul]; exact mul_le_of_le_one_left (by simp) ht
    _ = _ := one_smul _ _

/-- The measure `∑ aᵢ δ_{xᵢ}`. -/
noncomputable def fm {ι : Type} [Fintype ι] {Z : Type} [MeasurableSpace Z] (a : ι → ℝ) (x : ι → Z) : Measure Z :=
  ∑ i, ENNReal.ofReal (a i) • Measure.dirac (x i)

section fin
variable {ι : Type} [Fintype ι]

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
lemma fm_apply (a : ι → ℝ) (x : ι → X) {s : Set X} (hs : MeasurableSet s) [DecidablePred (fun i => x i ∈ s)]
    (ha : ∀ i, 0 ≤ a i) :
    fm a x s = ENNReal.ofReal (∑ i with x i ∈ s, a i) := by
  unfold fm
  rw [Measure.finsetSum_apply, Finset.sum_filter, ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply' _ hs]
    by_cases h : x i ∈ s <;> simp [h]
  · intro i _; split_ifs; exacts [ha i, le_rfl]

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
lemma fm_prob (a : ι → ℝ) (x : ι → X) (ha : ∀ i, 0 ≤ a i) (h1 : ∑ i, a i = 1) : IsProbabilityMeasure (fm a x) := by
  classical
  constructor
  rw [fm_apply a x MeasurableSet.univ ha]; simp [h1]

lemma lint_fm {Z : Type} [MeasurableSpace Z] (a : ι → ℝ) (x : ι → Z) (g : Z → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ z, g z ∂(fm a x) = ∑ i, ENNReal.ofReal (a i) * g (x i) := by
  unfold fm
  rw [lintegral_finset_sum_measure]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ hg, smul_eq_mul]

lemma map_fm {Z W : Type} [MeasurableSpace Z] [MeasurableSpace W] (a : ι → ℝ) (x : ι → Z) (g : Z → W)
    (hg : Measurable g) : (fm a x).map g = fm a (g ∘ x) := by
  unfold fm
  rw [Measure.map_finset_sum' hg.aemeasurable]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.map_smul, Measure.map_dirac' hg]; rfl
end fin


/-- Weights: positive, rational, of sum one, with distinct subset sums. -/
structure Gen {ι : Type} [Fintype ι] (a : ι → ℝ) : Prop where
  pos : ∀ i, 0 < a i
  sum : ∑ i, a i = 1
  rat : ∀ i, ∃ q : ℚ, a i = q
  inj : Function.Injective (fun S : Finset ι => ∑ i ∈ S, a i)

section stab
variable {ι : Type} [Fintype ι]

lemma gap (a : ι → ℝ) (h : Function.Injective (fun S : Finset ι => ∑ i ∈ S, a i)) :
    ∃ g > 0, ∀ S T : Finset ι, |∑ i ∈ S, a i - ∑ i ∈ T, a i| < g → S = T := by
  classical
  let P : Finset (Finset ι × Finset ι) := Finset.univ.filter (fun q => q.1 ≠ q.2)
  by_cases hP : P.Nonempty
  · obtain ⟨q, hq, hm⟩ := P.exists_min_image (fun q => |∑ i ∈ q.1, a i - ∑ i ∈ q.2, a i|) hP
    refine ⟨|∑ i ∈ q.1, a i - ∑ i ∈ q.2, a i|, ?_, ?_⟩
    · refine abs_pos.mpr (sub_ne_zero.mpr fun he => ?_)
      exact (Finset.mem_filter.mp hq).2 (h he)
    · intro S T hST
      by_contra hne
      exact absurd (hm (S, T) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)) (not_le.mpr hST)
  · refine ⟨1, one_pos, fun S T _ => ?_⟩
    by_contra hne
    exact hP ⟨(S, T), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩

lemma sep (y : ι → X) : ∃ r > 0, ∀ i j, dist (y i) (y j) < r → y i = y j := by
  classical
  let P : Finset (ι × ι) := Finset.univ.filter (fun q => y q.1 ≠ y q.2)
  by_cases hP : P.Nonempty
  · obtain ⟨q, hq, hm⟩ := P.exists_min_image (fun q => dist (y q.1) (y q.2)) hP
    refine ⟨dist (y q.1) (y q.2), dist_pos.mpr (Finset.mem_filter.mp hq).2, ?_⟩
    intro i j hij
    by_contra hne
    exact absurd (hm (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)) (not_le.mpr hij)
  · refine ⟨1, one_pos, fun i j _ => ?_⟩
    by_contra hne
    exact hP ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩

/-- Stability: a measure close to `∑ aᵢ δ_{yᵢ}` with nearly the same weights has nearly the same points. -/
lemma stab {p : ℝ} (hp : 1 ≤ p) {a : ι → ℝ} (ha : Gen a) (y : ι → X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (b : ι → ℝ) (y' : ι → X), (∀ i, 0 ≤ b i) → (∀ i, |b i - a i| ≤ δ) →
      Wp p (fm a y) (fm b y') < ENNReal.ofReal δ → ∀ i, dist (y' i) (y i) < ε := by
  classical
  have h0 : (0 : ℝ) < p := by linarith
  obtain ⟨g, hg, hgap⟩ := gap a ha.inj
  obtain ⟨r₀, hr₀, hsep⟩ := sep y
  set r := min ε (r₀ / 2) with hr
  have hrpos : 0 < r := lt_min hε (by linarith)
  have hN : (0 : ℝ) < Fintype.card ι + 1 := by positivity
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ > 0, (Fintype.card ι + 1) * δ ≤ g / 2 ∧ (δ / (r / 2)) ^ p < g / 2 := by
    have h1 : Tendsto (fun d : ℝ => (d / (r / 2)) ^ p) (𝓝 0) (𝓝 0) := by
      have : Tendsto (fun d : ℝ => (d / (r / 2)) ^ p) (𝓝 0) (𝓝 ((0 / (r / 2)) ^ p)) :=
        ((continuous_id.div_const _).rpow_const fun _ => Or.inr h0.le).tendsto 0
      simpa [Real.zero_rpow h0.ne'] using this
    obtain ⟨d, hd, hd'⟩ := Metric.eventually_nhds_iff.mp (h1.eventually (gt_mem_nhds (by linarith : 0 < g / 2)))
    refine ⟨min (d / 2) (g / 2 / (Fintype.card ι + 1)), by positivity, ?_, ?_⟩
    · calc _ ≤ (Fintype.card ι + 1 : ℝ) * (g / 2 / (Fintype.card ι + 1)) := by gcongr; exact min_le_right _ _
        _ = g / 2 := by field_simp
    · apply hd'
      have : 0 < min (d / 2) (g / 2 / (Fintype.card ι + 1)) := by positivity
      rw [Real.dist_eq, sub_zero, abs_of_pos this]
      linarith [min_le_left (d / 2) (g / 2 / (Fintype.card ι + 1))]
  refine ⟨δ, hδ, fun b y' hb hab hW i => ?_⟩
  obtain ⟨π, c, d⟩ := exists_cpl hp hW
  set S : Finset ι := Finset.univ.filter (fun j => y j ∈ Metric.ball (y i) (r / 2)) with hS
  set S' : Finset ι := Finset.univ.filter (fun j => y j ∈ Metric.ball (y i) (r + r / 2)) with hS'
  set T : Finset ι := Finset.univ.filter (fun j => y' j ∈ Metric.ball (y i) r) with hT
  have hrr : r ≤ r₀ / 2 := min_le_right _ _
  have hSS : S' = S := by
    ext j
    simp only [hS, hS', Finset.mem_filter, Finset.mem_univ, true_and, Metric.mem_ball]
    constructor
    · intro h
      rw [hsep j i (by linarith), dist_self]; positivity
    · intro h; linarith
  have hd : cost p π / ENNReal.ofReal (r / 2) ^ p ≤ ENNReal.ofReal ((δ / (r / 2)) ^ p) := by
    rw [← ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_div_of_pos (x := δ) (half_pos hrpos),
      ENNReal.div_rpow_of_nonneg _ _ h0.le]
    exact ENNReal.div_le_div_right d.le _
  have ha0 : ∀ i, 0 ≤ a i := fun i => (ha.pos i).le
  have q1 := ball_le hp c (y i) (r / 2) (half_pos hrpos)
  have q2 := ball_le hp c.symm (y i) r (half_pos hrpos)
  rw [cost_swap] at q2
  rw [add_halves, fm_apply _ _ measurableSet_ball ha0, fm_apply _ _ measurableSet_ball hb] at q1
  rw [fm_apply _ _ measurableSet_ball ha0, fm_apply _ _ measurableSet_ball hb] at q2
  have q1' := q1.trans (add_le_add_right hd _)
  have q2' := q2.trans (add_le_add_right hd _)
  have n1 : 0 ≤ ∑ j ∈ T, b j := Finset.sum_nonneg fun j _ => hb j
  have n2 : 0 ≤ ∑ j ∈ S', a j := Finset.sum_nonneg fun j _ => ha0 j
  have n3 : 0 ≤ (δ / (r / 2)) ^ p := by positivity
  rw [← ENNReal.ofReal_add n1 n3, ENNReal.ofReal_le_ofReal_iff (by positivity)] at q1'
  rw [← ENNReal.ofReal_add n2 n3, ENNReal.ofReal_le_ofReal_iff (by positivity)] at q2'
  have q3 : |∑ j ∈ T, b j - ∑ j ∈ T, a j| ≤ Fintype.card ι * δ := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ j ∈ T, |b j - a j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ T, δ := Finset.sum_le_sum fun j _ => hab j
      _ = T.card * δ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by gcongr; exact Finset.card_le_univ T
  have hTS : T = S := by
    apply hgap
    rw [hSS] at q2'
    change ∑ j ∈ S, a j ≤ _ at q1'
    change ∑ j ∈ T, b j ≤ _ at q2'
    rw [abs_le] at q3
    rw [abs_lt]
    constructor <;> nlinarith [q3.1, q3.2]
  have hi : i ∈ T := by
    rw [hTS]; simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Metric.mem_ball_self (half_pos hrpos)
  have := (Finset.mem_filter.mp hi).2
  exact (Metric.mem_ball.mp this).trans_le (min_le_left _ _)

lemma Wp_self {p : ℝ} (hp : 1 ≤ p) (μ : Measure X) : Wp p μ μ = 0 := by
  have h0 : (0 : ℝ) < p := by linarith
  have c : Cpl (μ.map (fun x => (x, x))) μ μ := by
    constructor
    · rw [Measure.map_map measurable_fst (by fun_prop)]; exact Measure.map_id
    · rw [Measure.map_map measurable_snd (by fun_prop)]; exact Measure.map_id
  have h1 := Wp_rpow_le hp c
  unfold cost at h1
  rw [lintegral_map (meas_cost p) (by fun_prop)] at h1
  simpa [ENNReal.zero_rpow_of_pos h0, h0, h0.not_gt] using h1

/-- Generic weights determine the points. -/
lemma fm_inj {p : ℝ} (hp : 1 ≤ p) {a : ι → ℝ} (ha : Gen a) {y y' : ι → X} (h : fm a y = fm a y') : y' = y := by
  funext i
  by_contra hne
  obtain ⟨δ, hδ, h1⟩ := stab hp ha y (dist_pos.mpr hne)
  exact lt_irrefl _ (h1 a y' (fun i => (ha.pos i).le) (fun i => by simp [hδ.le])
    (by rw [← h, Wp_self hp]; simpa using hδ) i)

/-- The cost of matching points with the same index. -/
noncomputable def cst (p : ℝ) (a : ι → ℝ) (y y' : ι → X) : ℝ≥0∞ :=
  ∑ i, ENNReal.ofReal (a i) * edist (y i) (y' i) ^ p

omit [BorelSpace X] [SecondCountableTopology X] in
lemma cst_triangle {p : ℝ} (hp : 1 ≤ p) (a : ι → ℝ) (x y z : ι → X) :
    cst p a x z ^ (1 / p) ≤ cst p a x y ^ (1 / p) + cst p a y z ^ (1 / p) := by
  have h0 : (0 : ℝ) < p := by linarith
  have e : ∀ u v : ι → X, cst p a u v = ∑ i, (ENNReal.ofReal (a i) ^ (1 / p) * edist (u i) (v i)) ^ p := by
    intro u v
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ h0.le, ← ENNReal.rpow_mul, one_div_mul_cancel h0.ne', ENNReal.rpow_one]
  rw [e x z, e x y, e y z]
  refine le_trans ?_ (ENNReal.Lp_add_le Finset.univ _ _ hp)
  gcongr with i _
  rw [← mul_add]
  gcongr
  exact edist_triangle _ _ _

lemma Wp_fm_le {p : ℝ} (hp : 1 ≤ p) (a : ι → ℝ) (y y' : ι → X) : Wp p (fm a y) (fm a y') ^ p ≤ cst p a y y' := by
  have c : Cpl (fm a (fun i => (y i, y' i))) (fm a y) (fm a y') :=
    ⟨map_fm _ _ _ measurable_fst, map_fm _ _ _ measurable_snd⟩
  refine (Wp_rpow_le hp c).trans_eq ?_
  exact lint_fm _ _ _ (meas_cost p)

/-- Near a generic measure the matching of equal indices is optimal. -/
lemma local_opt {p : ℝ} (hp : 1 ≤ p) {a : ι → ℝ} (ha : Gen a) (y : ι → X) :
    ∃ δ > 0, ∀ y' : ι → X, Wp p (fm a y) (fm a y') < ENNReal.ofReal δ →
      cst p a y y' ≤ Wp p (fm a y) (fm a y') ^ p := by
  classical
  have h0 : (0 : ℝ) < p := by linarith
  obtain ⟨r₀, hr₀, hsep⟩ := sep y
  obtain ⟨δ, hδ, h1⟩ := stab hp ha y (half_pos hr₀)
  refine ⟨δ, hδ, fun y' hW => ?_⟩
  have h2 := h1 a y' (fun i => (ha.pos i).le) (fun i => by simp [hδ.le]) hW
  have ha0 : ∀ i, 0 ≤ a i := fun i => (ha.pos i).le
  -- the distance to the points `y i`
  let h : X → ℝ≥0∞ := fun v => ⨅ k, edist (y k) v ^ p
  have hh : Measurable h := Measurable.iInf fun k => (measurable_const.edist measurable_id).pow_const p
  have h3 : ∀ i, h (y' i) = edist (y i) (y' i) ^ p := by
    intro i
    refine le_antisymm (iInf_le _ i) (le_iInf fun k => ENNReal.rpow_le_rpow ?_ h0.le)
    rw [edist_dist, edist_dist]
    apply ENNReal.ofReal_le_ofReal
    by_cases hk : y k = y i
    · rw [hk]
    · have h4 : r₀ ≤ dist (y k) (y i) := not_lt.mp fun hlt => hk (hsep _ _ hlt)
      have h5 := h2 i
      have h6 := dist_triangle (y k) (y' i) (y i)
      rw [dist_comm (y i)]; linarith
  have key : ∀ π, Cpl π (fm a y) (fm a y') → cst p a y y' ≤ cost p π := by
    intro π c
    have h4 : ∀ᵐ z ∂π, z.1 ∈ Set.range y := by
      have h5 : ∀ᵐ v ∂(fm a y), v ∈ Set.range y := by
        rw [ae_iff, fm_apply _ _ (by exact (Set.finite_range y).measurableSet.compl) ha0,
          Finset.filter_false_of_mem (fun i _ hi => hi ⟨i, rfl⟩)]
        simp
      rw [← c.1] at h5
      exact ae_of_ae_map measurable_fst.aemeasurable h5
    calc cst p a y y' = ∑ i, ENNReal.ofReal (a i) * h (y' i) := Finset.sum_congr rfl fun i _ => by rw [h3]
      _ = ∫⁻ v, h v ∂(fm a y') := (lint_fm _ _ _ hh).symm
      _ = ∫⁻ z, h z.2 ∂π := by rw [← c.2, lintegral_map hh measurable_snd]
      _ ≤ cost p π := by
          refine lintegral_mono_ae (h4.mono ?_)
          rintro z ⟨k, hk⟩
          calc h z.2 ≤ edist (y k) z.2 ^ p := iInf_le _ k
            _ = _ := by rw [hk]
  rw [show Wp p (fm a y) (fm a y') ^ p = ⨅ (π : Measure (X × X)) (_ : Cpl π (fm a y) (fm a y')), cost p π by
    unfold Wp
    rw [← ENNReal.rpow_mul, one_div_mul_cancel h0.ne', ENNReal.rpow_one]; rfl]
  exact le_iInf₂ key
end stab


section curve
variable {ι : Type} [Fintype ι]

/-- A curve of measures `∑ aᵢ δ_{yᵢ(t)}` of speed at most `K` moves the points by at most `K` in total. -/
lemma curve {p : ℝ} (hp : 1 ≤ p) {a : ι → ℝ} (ha : Gen a) (y : ℝ → ι → X) (K : ℝ≥0∞) (hK : K ≠ ∞)
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Wp p (fm a (y s)) (fm a (y t)) ≤ K * ENNReal.ofReal |s - t|) :
    cst p a (y 0) (y 1) ^ (1 / p) ≤ K := by
  have h0 : (0 : ℝ) < p := by linarith
  have loc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ d > 0, ∀ s ∈ Set.Icc (0 : ℝ) 1, |t - s| < d →
      cst p a (y t) (y s) ^ (1 / p) ≤ K * ENNReal.ofReal |t - s| := by
    intro t ht
    obtain ⟨δ, hδ, h1⟩ := local_opt hp ha (y t)
    refine ⟨δ / (K.toReal + 1), by positivity, fun s hs hts => ?_⟩
    have h2 := h t ht s hs
    have h3 : K * ENNReal.ofReal |t - s| < ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_toReal hK, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_lt_ofReal_iff hδ]
      rw [lt_div_iff₀ (by positivity)] at hts
      nlinarith [abs_nonneg (t - s), ENNReal.toReal_nonneg (a := K)]
    have h4 := h1 (y s) (h2.trans_lt h3)
    refine le_trans ?_ h2
    rw [one_div]
    exact (ENNReal.rpow_inv_le_iff h0).mpr h4
  let S : Set ℝ := {t | cst p a (y 0) (y t) ^ (1 / p) ≤ K * ENNReal.ofReal t}
  have hcl : IsClosed (S ∩ Set.Icc 0 1) := by
    apply isClosed_of_closure_subset
    intro t ht
    have ht1 : t ∈ Set.Icc (0 : ℝ) 1 :=
      isClosed_Icc.closure_subset_iff.mpr Set.inter_subset_right ht
    refine ⟨?_, ht1⟩
    obtain ⟨d, hd, h1⟩ := loc t ht1
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have he : 0 < min d (ε / (2 * (K.toReal + 1))) := by positivity
    obtain ⟨s, hs, hts⟩ := Metric.mem_closure_iff.mp ht _ he
    rw [Real.dist_eq] at hts
    have h2 := h1 s hs.2 (hts.trans_le (min_le_left _ _))
    have h3 : cst p a (y s) (y t) = cst p a (y t) (y s) := by
      unfold cst; simp only [edist_comm]
    refine (cst_triangle hp a (y 0) (y s) (y t)).trans ?_
    rw [h3]
    refine (add_le_add hs.1 h2).trans ?_
    rw [← ENNReal.ofReal_toReal hK, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      show (ε : ℝ≥0∞) = ENNReal.ofReal ε by simp,
      ← ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg hs.2.1) (by positivity),
      ← ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg ht1.1) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h5 := hts.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h5
    have h6 := neg_abs_le (t - s)
    nlinarith [abs_nonneg (t - s), ENNReal.toReal_nonneg (a := K)]
  have h0S : (0 : ℝ) ∈ S := by
    change cst p a (y 0) (y 0) ^ (1 / p) ≤ _
    have : cst p a (y 0) (y 0) = 0 := by
      unfold cst; simp [ENNReal.zero_rpow_of_pos h0]
    rw [this, ENNReal.zero_rpow_of_pos (by positivity)]; simp
  have hsub := hcl.Icc_subset_of_forall_exists_gt h0S (fun t ht z hz => by
    obtain ⟨d, hd, h1⟩ := loc t ⟨ht.2.1, ht.2.2.le⟩
    have ht2 := ht.2
    have hz' : t < z := hz
    set s := min (t + d / 2) (min z 1) with hs
    have hts : t < s := by simp only [hs, lt_min_iff]; exact ⟨by linarith, hz', ht2.2⟩
    have s1 : s ≤ t + d / 2 := min_le_left _ _
    have s2 : s ≤ z := (min_le_right _ _).trans (min_le_left _ _)
    have s3 : s ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨s, ?_, hts, s2⟩
    have habs : |t - s| = s - t := by rw [abs_sub_comm, abs_of_pos (by linarith)]
    have h2 := h1 s ⟨ht2.1.trans hts.le, s3⟩ (by rw [habs]; linarith)
    refine (cst_triangle hp a (y 0) (y t) (y s)).trans ((add_le_add ht.1 h2).trans ?_)
    rw [habs, ← mul_add, ← ENNReal.ofReal_add ht2.1 (by linarith)]
    simp)
  have := hsub (Set.right_mem_Icc.mpr zero_le_one)
  simpa [S] using this

lemma regroup {κ : Type} [Fintype κ] [DecidableEq κ] {Z : Type} [MeasurableSpace Z] (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (g : ι → κ) (w : κ → Z) : fm a (w ∘ g) = fm (fun k => ∑ i with g i = k, a i) w := by
  unfold fm
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := g)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => ha i), Finset.sum_smul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Function.comp_apply, (Finset.mem_filter.mp hi).2]

omit [BorelSpace X] [SecondCountableTopology X] in
lemma fm_mom [OpensMeasurableSpace X] [SecondCountableTopology X] {p : ℝ} (hp : 1 ≤ p) (a : ι → ℝ) (x : ι → X) (h1 : ∑ i, a i = 1) :
    ∃ x₀, ∫⁻ z, edist z x₀ ^ p ∂(fm a x) < ∞ := by
  have : Nonempty ι := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    simp at h1
  obtain ⟨i₀⟩ := this
  refine ⟨x i₀, ?_⟩
  rw [lint_fm _ _ _ (by exact (measurable_id.edist measurable_const).pow_const p)]
  refine ENNReal.sum_lt_top.mpr fun i _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  exact ENNReal.rpow_lt_top_of_nonneg (by linarith) (edist_ne_top _ _)

/-- `∑ aᵢ δ_{xᵢ}` as a point of `P_p(X)`. -/
noncomputable def Q (p : ℝ) (hp : 1 ≤ p) (a : ι → ℝ) (x : ι → X) (h0 : ∀ i, 0 ≤ a i) (h1 : ∑ i, a i = 1) : Pp p X :=
  ⟨fm a x, fm_prob a x h0 h1, fm_mom hp a x h1⟩

variable [BorelSpace Y] [SecondCountableTopology Y]

omit [BorelSpace Y] [SecondCountableTopology Y] in
lemma nonsplit {p : ℝ} (hp : 1 ≤ p) {F : Pp p X → Pp p Y} (hF : NonSplitting F) {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    (hr : ∀ i, ∃ q : ℚ, a i = q) (h1 : ∑ i, a i = 1) (x : ι → X) :
    ∃ f : X → Y, (F (Q p hp a x (fun i => (ha i).le) h1)).1 = fm a (f ∘ x) := by
  classical
  have hne : Nonempty ι := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    simp at h1
  let R := Finset.univ.image x
  let e := R.equivFin
  have hxR : ∀ i, x i ∈ R := fun i => Finset.mem_image_of_mem x (Finset.mem_univ i)
  let g : ι → Fin R.card := fun i => e ⟨x i, hxR i⟩
  choose q hq using hr
  have e1 : fm a x = fm (fun k => ∑ i with g i = k, a i) (fun k => ((e.symm k : R) : X)) := by
    rw [← regroup a (fun i => (ha i).le) g]
    congr 1; funext i; simp [g]
  have pos : ∀ k, 0 < ∑ i with g i = k, q i := by
    intro k
    have : (0 : ℝ) < ((∑ i with g i = k, q i : ℚ) : ℝ) := by
      push_cast
      simp only [← hq]
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (e.symm k).2
      refine Finset.sum_pos (fun i _ => ha i) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simp only [g]
      rw [show (⟨x i, hxR i⟩ : R) = e.symm k from Subtype.ext hi, Equiv.apply_symm_apply]
    exact_mod_cast this
  have eq : fm a x = ∑ k, ENNReal.ofReal ((∑ i with g i = k, q i : ℚ) : ℝ) • Measure.dirac ((e.symm k : R) : X) := by
    rw [e1]; unfold fm
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast; simp only [hq]
  obtain ⟨y, hy⟩ := hF R.card (fun k => ∑ i with g i = k, q i) (fun k => ((e.symm k : R) : X))
    (Q p hp a x (fun i => (ha i).le) h1) pos (fun k l hkl => e.symm.injective (Subtype.ext hkl)) eq
  refine ⟨fun v => if h : v ∈ R then y (e ⟨v, h⟩) else y (g hne.some), ?_⟩
  rw [hy]
  have e2 : (fun v => if h : v ∈ R then y (e ⟨v, h⟩) else y (g hne.some)) ∘ x = y ∘ g := by
    funext i; simp only [Function.comp_apply, dif_pos (hxR i), g]
  rw [e2, regroup a (fun i => (ha i).le) g]
  unfold fm
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast; simp only [hq]

/-- The key estimate for plans with generic weights. -/
lemma key_gen {p : ℝ} (hp : 1 ≤ p) {F : Pp p X → Pp p Y} {L : NNReal} (hX : IsLengthSpace X) (hF : NonSplitting F)
    (hL : ∀ μ ν, Wp p (F μ).1 (F ν).1 ≤ L * Wp p μ.1 ν.1) {a : ι → ℝ} (ha : Gen a) (x x' : ι → X)
    (y y' : ι → Y) (hy : (F (Q p hp a x (fun i => (ha.pos i).le) ha.sum)).1 = fm a y)
    (hy' : (F (Q p hp a x' (fun i => (ha.pos i).le) ha.sum)).1 = fm a y') :
    cst p a y y' ^ (1 / p) ≤ L * cst p a x x' ^ (1 / p) := by
  have h0 : (0 : ℝ) < p := by linarith
  let N : ℝ → ℝ≥0∞ := fun ε => (∑ i, ENNReal.ofReal (a i) * ENNReal.ofReal (dist (x i) (x' i) + ε) ^ p) ^ (1 / p)
  have hN : ∀ ε, 0 < ε → cst p a y y' ^ (1 / p) ≤ L * N ε := by
    intro ε hε
    choose γ g0 g1 g2 using fun i => hX (x i) (x' i) ε hε
    choose f hf using fun t : ℝ => nonsplit hp hF ha.pos ha.rat ha.sum (fun i => γ i t)
    have k0 : (fun i => γ i 0) = x := funext g0
    have k1 : (fun i => γ i 1) = x' := funext g1
    have y0 : (f 0 ∘ fun i => γ i 0) = y := by
      apply fm_inj hp ha
      rw [← hf 0, ← hy]; congr 2; rw [k0]
    have y1 : (f 1 ∘ fun i => γ i 1) = y' := by
      apply fm_inj hp ha
      rw [← hf 1, ← hy']; congr 2; rw [k1]
    have := curve hp ha (fun t => f t ∘ fun i => γ i t) (L * N ε) ?_ ?_
    · rwa [y0, y1] at this
    · apply ENNReal.mul_ne_top ENNReal.coe_ne_top
      apply ENNReal.rpow_ne_top_of_nonneg (by positivity)
      refine (ENNReal.sum_lt_top.mpr fun i _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_).ne
      exact ENNReal.rpow_lt_top_of_nonneg h0.le ENNReal.ofReal_ne_top
    · intro s hs t ht
      rw [← hf s, ← hf t, mul_assoc]
      refine (hL _ _).trans ?_
      gcongr
      change Wp p (fm a fun i => γ i s) (fm a fun i => γ i t) ≤ _
      have h1 : Wp p (fm a fun i => γ i s) (fm a fun i => γ i t) ≤ cst p a (fun i => γ i s) (fun i => γ i t) ^ (1 / p) := by
        rw [one_div]; exact (ENNReal.le_rpow_inv_iff h0).mpr (Wp_fm_le hp a _ _)
      refine h1.trans ?_
      have h2 : N ε * ENNReal.ofReal |s - t| =
          ((∑ i, ENNReal.ofReal (a i) * ENNReal.ofReal (dist (x i) (x' i) + ε) ^ p) * ENNReal.ofReal |s - t| ^ p) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_one_div_cancel h0.ne', ENNReal.rpow_one]
      rw [h2]
      refine ENNReal.rpow_le_rpow ?_ (by positivity)
      unfold cst
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ h0.le, ← ENNReal.ofReal_mul (by positivity), edist_dist]
      gcongr
      exact g2 i s hs t ht
  have hlim : Tendsto (fun ε => L * N ε) (𝓝[>] 0) (𝓝 (L * N 0)) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.coe_ne_top)
    refine (ENNReal.continuous_rpow_const.tendsto _).comp ?_
    refine tendsto_finsetSum _ fun i _ => ?_
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.ofReal_ne_top)
    refine (ENNReal.continuous_rpow_const.tendsto _).comp ?_
    exact (ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun ε : ℝ => dist (x i) (x' i) + ε)).tendsto 0
  have h3 := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => hN ε hε)
  have h4 : N 0 = cst p a x x' ^ (1 / p) := by simp only [N, cst, add_zero, edist_dist]
  rwa [h4] at h3
end curve


section weights
variable {ι : Type} [Fintype ι]

/-- Integer weights with distinct subset sums, close to a multiple of `k`. -/
noncomputable def iw (k : ι → ℕ) (i : ι) : ℕ := 2 ^ (Fintype.card ι + 1) * k i + 2 ^ (Fintype.equivFin ι i : ℕ)

/-- The normalised weights. -/
noncomputable def wt (k : ι → ℕ) (i : ι) : ℝ := (iw k i : ℝ) / ((∑ j, iw k j : ℕ) : ℝ)

lemma iw_pos (k : ι → ℕ) (i : ι) : 0 < iw k i := by unfold iw; positivity

lemma siw_pos [Nonempty ι] (k : ι → ℕ) : 0 < ∑ j, iw k j :=
  Finset.sum_pos (fun i _ => iw_pos k i) Finset.univ_nonempty

/-- The numbering of the indices. -/
noncomputable def emb (ι : Type) [Fintype ι] : ι ↪ ℕ :=
  ⟨fun i => (Fintype.equivFin ι i : ℕ), fun _ _ h => (Fintype.equivFin ι).injective (Fin.ext h)⟩

lemma low_sum (S : Finset ι) : ∑ i ∈ S, 2 ^ (Fintype.equivFin ι i : ℕ) < 2 ^ Fintype.card ι := by
  classical
  have h := Nat.geomSum_lt (m := 2) (n := Fintype.card ι) (s := S.map (emb ι)) le_rfl (by
    intro k hk
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hk
    exact (Fintype.equivFin ι i).2)
  rw [Finset.sum_map] at h
  exact h

lemma iw_inj (k : ι → ℕ) : Function.Injective (fun S : Finset ι => ∑ i ∈ S, iw k i) := by
  classical
  intro S T h
  have e : ∀ S : Finset ι, (∑ i ∈ S, iw k i) % 2 ^ (Fintype.card ι + 1) = ∑ i ∈ S, 2 ^ (Fintype.equivFin ι i : ℕ) := by
    intro S
    unfold iw
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt ((low_sum S).trans (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)))
  have h1 : ∑ i ∈ S, 2 ^ (Fintype.equivFin ι i : ℕ) = ∑ i ∈ T, 2 ^ (Fintype.equivFin ι i : ℕ) := by
    rw [← e S, ← e T]; exact congrArg (· % _) h
  have h2 : S.map (emb ι) = T.map (emb ι) := by
    apply Finset.geomSum_injective (n := 2) le_rfl
    change ∑ i ∈ S.map (emb ι), 2 ^ i = ∑ i ∈ T.map (emb ι), 2 ^ i
    rw [Finset.sum_map, Finset.sum_map]
    exact h1
  exact Finset.map_injective (emb ι) h2

lemma wt_gen [Nonempty ι] (k : ι → ℕ) : Gen (wt k) := by
  have hs : (0 : ℝ) < ((∑ j, iw k j : ℕ) : ℝ) := by exact_mod_cast siw_pos k
  refine ⟨fun i => ?_, ?_, fun i => ⟨(iw k i : ℚ) / ((∑ j, iw k j : ℕ) : ℚ), ?_⟩, ?_⟩
  · have := iw_pos k i
    unfold wt; positivity
  · unfold wt
    rw [← Finset.sum_div, ← Nat.cast_sum, div_self hs.ne']
  · unfold wt; push_cast; rfl
  · intro S T h
    apply iw_inj k
    simp only [wt, ← Finset.sum_div] at h
    have h1 := (div_left_inj' hs.ne').mp h
    exact_mod_cast h1

/-- The share of the original weights. -/
noncomputable def tt (N n : ℕ) : ℝ := (n : ℝ) / (n + N + 1)

lemma tt_le (N n : ℕ) : tt N n ≤ 1 := by
  unfold tt; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

lemma tt_nonneg (N n : ℕ) : 0 ≤ tt N n := by unfold tt; positivity

lemma tt_lim (N : ℕ) : Tendsto (fun n => 1 - tt N n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) + (N + 1)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 := (tendsto_const_nhds (x := (N + 1 : ℝ))).div_atTop h
  refine h2.congr fun n => ?_
  unfold tt; field_simp; ring

/-- The approximating weights. -/
noncomputable def aw (m : ι → ℝ) (n : ℕ) : ι → ℝ := wt (fun i => ⌈n * m i⌉₊)

lemma aw_gen [Nonempty ι] (m : ι → ℝ) (n : ℕ) : Gen (aw m n) := wt_gen _

lemma aw_ge [Nonempty ι] {m : ι → ℝ} (h0 : ∀ i, 0 ≤ m i) (h1 : ∑ i, m i = 1) (n : ℕ) (i : ι) :
    tt (Fintype.card ι) n * m i ≤ aw m n i := by
  set N := Fintype.card ι with hN
  have hs : (0 : ℝ) < ((∑ j, iw (fun i => ⌈n * m i⌉₊) j : ℕ) : ℝ) := by exact_mod_cast siw_pos _
  have hup : ((∑ j, iw (fun i => ⌈n * m i⌉₊) j : ℕ) : ℝ) ≤ 2 ^ (N + 1) * (n + N + 1) := by
    unfold iw
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 : ((∑ i : ι, 2 ^ (Fintype.equivFin ι i : ℕ) : ℕ) : ℝ) ≤ 2 ^ (N + 1) := by
      have := (low_sum (Finset.univ : Finset ι)).le.trans (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.le_succ _))
      exact_mod_cast this
    have h3 : ((∑ i : ι, ⌈n * m i⌉₊ : ℕ) : ℝ) ≤ n + N := by
      push_cast
      calc ∑ i, (⌈n * m i⌉₊ : ℝ) ≤ ∑ i, (n * m i + 1) :=
            Finset.sum_le_sum fun i _ => (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (h0 i))).le
        _ = n + N := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, h1]; simp [hN]
    push_cast at h2 h3 ⊢
    nlinarith [show (0 : ℝ) < 2 ^ (N + 1) by positivity]
  unfold aw wt tt
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hs]
  have h4 : (2 : ℝ) ^ (N + 1) * (n * m i) ≤ (iw (fun i => ⌈n * m i⌉₊) i : ℝ) := by
    unfold iw
    push_cast
    have := Nat.le_ceil ((n : ℝ) * m i)
    have h5 : (0 : ℝ) < 2 ^ (Fintype.equivFin ι i : ℕ) := by positivity
    have h6 : (0 : ℝ) < 2 ^ (N + 1) := by positivity
    nlinarith
  have h7 : 0 ≤ (n : ℝ) * m i := mul_nonneg (Nat.cast_nonneg _) (h0 i)
  calc (n : ℝ) * m i * _ ≤ n * m i * (2 ^ (N + 1) * (n + N + 1)) := by gcongr
    _ = (2 ^ (N + 1) * (n * m i)) * (n + N + 1) := by ring
    _ ≤ _ := by gcongr

lemma aw_near [Nonempty ι] {m : ι → ℝ} (h0 : ∀ i, 0 ≤ m i) (h1 : ∑ i, m i = 1) (n : ℕ) (i : ι) :
    aw m n i - tt (Fintype.card ι) n * m i ≤ 1 - tt (Fintype.card ι) n := by
  have h2 : ∑ i, (aw m n i - tt (Fintype.card ι) n * m i) = 1 - tt (Fintype.card ι) n := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h1, mul_one, (aw_gen m n).sum]
  rw [← h2]
  exact Finset.single_le_sum (f := fun i => aw m n i - tt (Fintype.card ι) n * m i)
    (fun j _ => sub_nonneg.mpr (aw_ge h0 h1 n j)) (Finset.mem_univ i)

lemma aw_lim [Nonempty ι] {m : ι → ℝ} (h0 : ∀ i, 0 ≤ m i) (h1 : ∑ i, m i = 1) (i : ι) :
    Tendsto (fun n => aw m n i) atTop (𝓝 (m i)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (tt_lim (Fintype.card ι))
  have h2 := aw_near h0 h1 n i
  have h3 := aw_ge h0 h1 n i
  have h4 : m i ≤ 1 := h1 ▸ Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
  have h5 := tt_le (Fintype.card ι) n
  rw [Real.dist_eq, abs_le]
  constructor <;> nlinarith [h0 i]

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
lemma aw_split [Nonempty ι] {m : ι → ℝ} (h0 : ∀ i, 0 ≤ m i) (h1 : ∑ i, m i = 1) (n : ℕ) (u : ι → X) :
    fm (aw m n) u = ENNReal.ofReal (tt (Fintype.card ι) n) • fm m u +
      fm (fun i => aw m n i - tt (Fintype.card ι) n * m i) u := by
  unfold fm
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, ← ENNReal.ofReal_mul (tt_nonneg _ _), ← add_smul,
    ← ENNReal.ofReal_add (mul_nonneg (tt_nonneg _ _) (h0 i)) (sub_nonneg.mpr (aw_ge h0 h1 n i))]
  congr 2; ring

/-- General bound for a measure `t μ∘T⁻¹ + B` with `B` finitely supported. -/
lemma mix_fm {p : ℝ} (hp : 1 ≤ p) (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X) (hT : Measurable T)
    (t : ℝ) (ht0 : 0 ≤ t) (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) (hbt : ∑ i, b i = 1 - t) (u : ι → X) :
    Wp p μ (ENNReal.ofReal t • μ.map T + fm b u) ^ p ≤
      ∫⁻ x, edist x (T x) ^ p ∂μ + ENNReal.ofReal (1 - t) * ∑ i, ∫⁻ x, edist x (u i) ^ p ∂μ := by
  classical
  have h1 : 0 ≤ 1 - t := hbt ▸ Finset.sum_nonneg fun i _ => hb i
  refine (mix hp μ T hT _ (ENNReal.ofReal (1 - t)) ?_ (fm b u) ?_).trans ?_
  · rw [← ENNReal.ofReal_add ht0 h1]; simp
  · rw [fm_apply _ _ MeasurableSet.univ hb]; simp [hbt]
  · refine add_le_add le_rfl ?_
    rw [lint_fm _ _ _ (Measurable.lintegral_prod_right' (f := fun q : X × X => edist q.2 q.1 ^ p) (by fun_prop)),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    gcongr
    rw [← hbt]; exact Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ i)

lemma Wp_aw_lim [Nonempty ι] {p : ℝ} (hp : 1 ≤ p) {m : ι → ℝ} (h0 : ∀ i, 0 ≤ m i) (h1 : ∑ i, m i = 1) (u : ι → X) :
    Tendsto (fun n => Wp p (fm m u) (fm (aw m n) u)) atTop (𝓝 0) := by
  have hp0 : (0 : ℝ) < p := by linarith
  haveI := fm_prob m u h0 h1
  set C := ∑ i, ∫⁻ x, edist x (u i) ^ p ∂(fm m u) with hC
  have hCt : C ≠ ∞ := by
    refine (ENNReal.sum_lt_top.mpr fun i _ => ?_).ne
    rw [lint_fm _ _ _ (by fun_prop)]
    refine ENNReal.sum_lt_top.mpr fun j _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    exact ENNReal.rpow_lt_top_of_nonneg hp0.le (edist_ne_top _ _)
  have key : ∀ n, Wp p (fm m u) (fm (aw m n) u) ≤ (ENNReal.ofReal (1 - tt (Fintype.card ι) n) * C) ^ (1 / p) := by
    intro n
    rw [one_div]
    refine (ENNReal.le_rpow_inv_iff hp0).mpr ?_
    have h2 := mix_fm hp (fm m u) id measurable_id (tt (Fintype.card ι) n) (tt_nonneg _ _)
      (fun i => aw m n i - tt (Fintype.card ι) n * m i) (fun i => sub_nonneg.mpr (aw_ge h0 h1 n i))
      (by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h1, mul_one, (aw_gen m n).sum]) u
    rw [Measure.map_id, ← aw_split h0 h1] at h2
    simpa [ENNReal.zero_rpow_of_pos hp0] using h2
  have h3 : Tendsto (fun n => (ENNReal.ofReal (1 - tt (Fintype.card ι) n) * C) ^ (1 / p)) atTop (𝓝 0) := by
    have h4 : Tendsto (fun n => ENNReal.ofReal (1 - tt (Fintype.card ι) n) * C) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.mul_const (b := C) ((ENNReal.continuous_ofReal.tendsto 0).comp (tt_lim (Fintype.card ι)))
        (Or.inr hCt)
      simpa using this
    have h5 := (ENNReal.continuous_rpow_const (y := 1 / p)).tendsto 0 |>.comp h4
    simpa [ENNReal.zero_rpow_of_pos, hp0, Function.comp_def] using h5
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le) key
end weights


section plan
variable {κ ι ι' : Type} [Fintype κ] [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
variable [BorelSpace Y] [SecondCountableTopology Y]

omit [Fintype ι'] [DecidableEq ι'] in
/-- The values at the points of a generic measure are limits of the values for the perturbed measures. -/
lemma val_lim [Nonempty κ] {p : ℝ} (hp : 1 ≤ p) {F : Pp p X → Pp p Y} {L : NNReal}
    (hL : ∀ μ ν, Wp p (F μ).1 (F ν).1 ≤ L * Wp p μ.1 ν.1) {m : κ → ℝ} (m0 : ∀ k, 0 ≤ m k) (m1 : ∑ k, m k = 1)
    (g : κ → ι) (hg : Gen fun i => ∑ k with g k = i, m k) (x : ι → X) (y : ι → Y)
    (hy : (F (Q p hp _ x (fun i => (hg.pos i).le) hg.sum)).1 = fm (fun i => ∑ k with g k = i, m k) y)
    (f : ℕ → X → Y) (hf : ∀ n, (F (Q p hp (aw m n) (x ∘ g) (fun i => ((aw_gen m n).pos i).le) (aw_gen m n).sum)).1 =
      fm (aw m n) (f n ∘ (x ∘ g))) (i : ι) :
    Tendsto (fun n => f n (x i)) atTop (𝓝 (y i)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := stab hp hg y hε
  have h2 := Wp_aw_lim hp m0 m1 (x ∘ g)
  have h3 : Tendsto (fun n => (L : ℝ≥0∞) * Wp p (fm m (x ∘ g)) (fm (aw m n) (x ∘ g))) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := (L : ℝ≥0∞)) h2 (Or.inr ENNReal.coe_ne_top)
    simpa using this
  have h4 : ∀ᶠ n in atTop, ∀ j, |∑ k with g k = j, aw m n k - ∑ k with g k = j, m k| ≤ δ := by
    rw [eventually_all]
    intro j
    have h5 : Tendsto (fun n => ∑ k with g k = j, aw m n k) atTop (𝓝 (∑ k with g k = j, m k)) :=
      tendsto_finsetSum _ fun k _ => aw_lim m0 m1 k
    filter_upwards [Metric.tendsto_nhds.mp h5 δ hδ] with n hn
    rw [Real.dist_eq] at hn; exact hn.le
  filter_upwards [h4, h3.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ))] with n hn1 hn2
  refine h1 (fun j => ∑ k with g k = j, aw m n k) (fun j => f n (x j))
    (fun j => Finset.sum_nonneg fun k _ => ((aw_gen m n).pos k).le) hn1 ?_ i
  have e1 : fm (fun j => ∑ k with g k = j, aw m n k) (fun j => f n (x j)) = fm (aw m n) (f n ∘ (x ∘ g)) :=
    (regroup (aw m n) (fun k => ((aw_gen m n).pos k).le) g (fun j => f n (x j))).symm
  rw [e1, ← hf n, ← hy]
  refine (hL _ _).trans_lt ?_
  change (L : ℝ≥0∞) * Wp p (fm _ x) (fm _ (x ∘ g)) < _
  rw [← regroup m m0 g x]
  exact hn2

/-- The key estimate for arbitrary plans between generic measures. -/
lemma key_plan [Nonempty κ] {p : ℝ} (hp : 1 ≤ p) {F : Pp p X → Pp p Y} {L : NNReal} (hX : IsLengthSpace X)
    (hF : NonSplitting F) (hL : ∀ μ ν, Wp p (F μ).1 (F ν).1 ≤ L * Wp p μ.1 ν.1) {m : κ → ℝ} (m0 : ∀ k, 0 ≤ m k)
    (m1 : ∑ k, m k = 1) (g : κ → ι) (g' : κ → ι') (hg : Gen fun i => ∑ k with g k = i, m k)
    (hg' : Gen fun i => ∑ k with g' k = i, m k) (x : ι → X) (x' : ι' → X) (y : ι → Y) (y' : ι' → Y)
    (hy : (F (Q p hp _ x (fun i => (hg.pos i).le) hg.sum)).1 = fm (fun i => ∑ k with g k = i, m k) y)
    (hy' : (F (Q p hp _ x' (fun i => (hg'.pos i).le) hg'.sum)).1 = fm (fun i => ∑ k with g' k = i, m k) y') :
    cst p m (y ∘ g) (y' ∘ g') ^ (1 / p) ≤ L * cst p m (x ∘ g) (x' ∘ g') ^ (1 / p) := by
  have h0 : (0 : ℝ) < p := by linarith
  choose f hf using fun n => nonsplit hp hF (aw_gen m n).pos (aw_gen m n).rat (aw_gen m n).sum (x ∘ g)
  choose f' hf' using fun n => nonsplit hp hF (aw_gen m n).pos (aw_gen m n).rat (aw_gen m n).sum (x' ∘ g')
  have l1 := val_lim hp hL m0 m1 g hg x y hy f hf
  have l2 := val_lim hp hL m0 m1 g' hg' x' y' hy' f' hf'
  have k1 := fun n => key_gen hp hX hF hL (aw_gen m n) _ _ _ _ (hf n) (hf' n)
  refine le_of_tendsto_of_tendsto' (b := atTop) ?_ ?_ k1
  · refine (ENNReal.continuous_rpow_const.tendsto _).comp ?_
    refine tendsto_finsetSum _ fun k _ => ?_
    refine ENNReal.Tendsto.mul ((ENNReal.continuous_ofReal.tendsto _).comp (aw_lim m0 m1 k))
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg h0.le (edist_ne_top _ _))) ?_ (Or.inr ENNReal.ofReal_ne_top)
    exact (ENNReal.continuous_rpow_const.tendsto _).comp ((l1 (g k)).edist (l2 (g' k)))
  · refine ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.coe_ne_top)
    refine (ENNReal.continuous_rpow_const.tendsto _).comp ?_
    refine tendsto_finsetSum _ fun k _ => ?_
    refine ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto _).comp (aw_lim m0 m1 k))
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg h0.le (edist_ne_top _ _)))
end plan


section osc
variable [BorelSpace Y] [SecondCountableTopology Y]

/-- `μ = ∑ aᵢ δ_{xᵢ}` with generic weights and distinct points, and `F(μ) = ∑ aᵢ δ_{vᵢ}`. -/
structure Rep {p : ℝ} (F : Pp p X → Pp p Y) (μ : Pp p X) (ι : Type) [Fintype ι] (a : ι → ℝ) (x : ι → X)
    (v : ι → Y) : Prop where
  gen : Gen a
  inj : Function.Injective x
  eq : μ.1 = fm a x
  val : (F μ).1 = fm a v

lemma key_rep {κ ι ι' : Type} [Fintype κ] [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Nonempty κ]
    {p : ℝ} (hp : 1 ≤ p) {F : Pp p X → Pp p Y} {L : NNReal} (hX : IsLengthSpace X)
    (hF : NonSplitting F) (hL : ∀ μ ν, Wp p (F μ).1 (F ν).1 ≤ L * Wp p μ.1 ν.1) {μ μ' : Pp p X}
    {a : ι → ℝ} {x : ι → X} {v : ι → Y} {a' : ι' → ℝ} {x' : ι' → X} {v' : ι' → Y} (h : Rep F μ ι a x v)
    (h' : Rep F μ' ι' a' x' v') {m : κ → ℝ} (m0 : ∀ k, 0 ≤ m k)
    (g : κ → ι) (g' : κ → ι') (hg : ∀ i, ∑ k with g k = i, m k = a i)
    (hg' : ∀ i, ∑ k with g' k = i, m k = a' i) :
    cst p m (v ∘ g) (v' ∘ g') ≤ L ^ p * cst p m (x ∘ g) (x' ∘ g') := by
  have h0 : (0 : ℝ) < p := by linarith
  obtain rfl : (fun i => ∑ k with g k = i, m k) = a := funext hg
  obtain rfl : (fun i => ∑ k with g' k = i, m k) = a' := funext hg'
  have m1 : ∑ k, m k = 1 := by rw [← h.gen.sum, Finset.sum_fiberwise]
  have e : μ = Q p hp _ x (fun i => (h.gen.pos i).le) h.gen.sum := Subtype.ext h.eq
  have e' : μ' = Q p hp _ x' (fun i => (h'.gen.pos i).le) h'.gen.sum := Subtype.ext h'.eq
  have h1 := h.val
  have h1' := h'.val
  rw [e] at h1
  rw [e'] at h1'
  have k := key_plan hp hX hF hL m0 m1 g g' h.gen h'.gen x x' v v' h1 h1'
  have k2 := ENNReal.rpow_le_rpow k h0.le
  rwa [ENNReal.mul_rpow_of_nonneg _ _ h0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel h0.ne',
    ENNReal.rpow_one, ENNReal.rpow_one] at k2

/-- On a generic measure the values depend on the point in a Lipschitz way. -/
lemma rep_lip {ι : Type} [Fintype ι]
    {p : ℝ} (hp : 1 ≤ p) {F : Pp p X → Pp p Y} {L : NNReal} (hX : IsLengthSpace X)
    (hF : NonSplitting F) (hL : ∀ μ ν, Wp p (F μ).1 (F ν).1 ≤ L * Wp p μ.1 ν.1) {μ : Pp p X}
    {a : ι → ℝ} {x : ι → X} {v : ι → Y} (h : Rep F μ ι a x v) (i j : ι) :
    dist (v i) (v j) ≤ L * dist (x i) (x j) := by
  classical
  have h0 : (0 : ℝ) < p := by linarith
  by_cases hij : i = j
  · subst hij; simp
  let s := min (a i) (a j)
  have hs : 0 < s := lt_min (h.gen.pos i) (h.gen.pos j)
  let m : ι ⊕ Bool → ℝ := Sum.elim (fun k => a k - if k = i ∨ k = j then s else 0) (fun _ => s)
  let g : ι ⊕ Bool → ι := Sum.elim id (fun b => if b then i else j)
  let g' : ι ⊕ Bool → ι := Sum.elim id (fun b => if b then j else i)
  have m0 : ∀ k, 0 ≤ m k := by
    rintro (k | b)
    · simp only [m, Sum.elim_inl]
      split_ifs with hk
      · rcases hk with rfl | rfl
        · exact sub_nonneg.mpr (min_le_left _ _)
        · exact sub_nonneg.mpr (min_le_right _ _)
      · simpa using (h.gen.pos k).le
    · exact hs.le
  have hji : ¬ j = i := fun h => hij h.symm
  have r1 : ∀ l, ∑ k with g k = l, m k = a l := by
    intro l
    rw [Finset.sum_filter, Fintype.sum_sum_type]
    simp only [g, m, Sum.elim_inl, Sum.elim_inr, id, Fintype.sum_bool, if_true]
    rw [Finset.sum_eq_single l (by intro b _ hb; simp [hb]) (by simp)]
    by_cases h1 : l = i
    · subst h1; simp [hij, hji]
    · by_cases h2 : l = j
      · subst h2; simp [hij]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2, eq_comm]
  have r2 : ∀ l, ∑ k with g' k = l, m k = a l := by
    intro l
    rw [Finset.sum_filter, Fintype.sum_sum_type]
    simp only [g', m, Sum.elim_inl, Sum.elim_inr, id, Fintype.sum_bool, if_true]
    rw [Finset.sum_eq_single l (by intro b _ hb; simp [hb]) (by simp)]
    by_cases h1 : l = i
    · subst h1; simp [hij, hji]
    · by_cases h2 : l = j
      · subst h2; simp [hij]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2, eq_comm]
  have k := key_rep hp hX hF hL h h m0 g g' r1 r2
  unfold cst at k
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at k
  simp only [g, g', m, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, id, edist_self, ENNReal.zero_rpow_of_pos h0,
    mul_zero, Finset.sum_const_zero, zero_add, Fintype.sum_bool, if_true, edist_comm (v j), edist_comm (x j),
    Bool.false_eq_true, if_false] at k
  rw [← two_mul, ← two_mul, ← mul_assoc 2, ← mul_assoc 2, mul_left_comm] at k
  have hc : (2 : ℝ≥0∞) * ENNReal.ofReal s ≠ 0 := by simp [hs]
  have hc' : (2 : ℝ≥0∞) * ENNReal.ofReal s ≠ ∞ := by finiteness
  have k2 := (ENNReal.mul_le_mul_iff_right hc hc').mp k
  rw [← ENNReal.mul_rpow_of_nonneg _ _ h0.le, ENNReal.rpow_le_rpow_iff h0, edist_dist, edist_dist,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul L.coe_nonneg, ENNReal.ofReal_le_ofReal_iff (by positivity)] at k2
  exact k2

/-- The oscillation estimate: values of generic measures that are close, at points that are close, are close. -/
lemma rep_osc {ι ι' : Type} [Fintype ι] [Fintype ι']
    {p : ℝ} (hp : 1 ≤ p) {F : Pp p X → Pp p Y} {L : NNReal} (hX : IsLengthSpace X)
    (hF : NonSplitting F) (hL : ∀ μ ν, Wp p (F μ).1 (F ν).1 ≤ L * Wp p μ.1 ν.1) {μ μ' : Pp p X}
    {a : ι → ℝ} {x : ι → X} {v : ι → Y} {a' : ι' → ℝ} {x' : ι' → X} {v' : ι' → Y} (h : Rep F μ ι a x v)
    (h' : Rep F μ' ι' a' x' v') (i : ι) (j : ι') {π : Measure (X × X)} (c : Cpl π μ.1 μ'.1) {r η : ℝ}
    (hη : 0 < η)
    (hπ : (1 + (L : ℝ≥0∞) ^ p) * cost p π < μ.1 (Metric.ball (x i) r) * ENNReal.ofReal η ^ p) :
    dist (v i) (v' j) ≤ L * r + η + L * (η + r + dist (x i) (x' j)) := by
  classical
  have h0 : (0 : ℝ) < p := by linarith
  haveI := μ.2.1
  haveI := c.isProb
  haveI : Nonempty (ι × ι') := ⟨(i, j)⟩
  let m : ι × ι' → ℝ := fun k => (π {(x k.1, x' k.2)}).toReal
  have hm : ∀ k, ENNReal.ofReal (m k) = π {(x k.1, x' k.2)} := fun k => ENNReal.ofReal_toReal (measure_ne_top _ _)
  have m0 : ∀ k, 0 ≤ m k := fun k => ENNReal.toReal_nonneg
  have rg : ∀ {ι : Type} [Fintype ι] {a : ι → ℝ} (_ : Gen a) (x : ι → X), ∀ᵐ v ∂(fm a x), v ∈ Set.range x := by
    intro ι _ a ha x
    rw [ae_iff, fm_apply _ _ (by exact (Set.finite_range x).measurableSet.compl) (fun i => (ha.pos i).le),
      Finset.filter_false_of_mem (fun i _ hi => hi ⟨i, rfl⟩)]
    simp
  have rg1 : ∀ᵐ z ∂π, z.1 ∈ Set.range x := by
    have := rg h.gen x
    rw [← h.eq, ← c.1] at this
    exact ae_of_ae_map measurable_fst.aemeasurable this
  have rg2 : ∀ᵐ z ∂π, z.2 ∈ Set.range x' := by
    have := rg h'.gen x'
    rw [← h'.eq, ← c.2] at this
    exact ae_of_ae_map measurable_snd.aemeasurable this
  have pt : ∀ {ι : Type} [Fintype ι] {a : ι → ℝ} (_ : Gen a) (x : ι → X) (_ : Function.Injective x) (i : ι),
      fm a x {x i} = ENNReal.ofReal (a i) := by
    intro ι _ a ha x hx i
    rw [fm_apply _ _ (measurableSet_singleton _) (fun i => (ha.pos i).le)]
    congr 1
    rw [Finset.sum_eq_single_of_mem i (by simp)]
    intro l hl hne
    exact absurd (hx (Finset.mem_filter.mp hl).2) hne
  have mk1 : ∀ i, ∑ k with (Prod.fst k : ι) = i, m k = a i := by
    intro i
    have e1 : ∑ k with (Prod.fst k : ι) = i, m k = ∑ l, m (i, l) := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · simp
      · intro k _ hk; simp [hk]
    have e2 : ENNReal.ofReal (∑ l, m (i, l)) = ENNReal.ofReal (a i) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun l _ => m0 _), ← pt h.gen x h.inj i, ← h.eq, ← c.1,
        Measure.map_apply measurable_fst (measurableSet_singleton _)]
      simp only [hm]
      rw [← tsum_fintype (L := .unconditional _), ← measure_iUnion]
      · apply measure_congr
        filter_upwards [rg2] with z hz
        obtain ⟨l, hl⟩ := hz
        apply propext
        change z ∈ (⋃ l, {(x i, x' l)}) ↔ z ∈ Prod.fst ⁻¹' {x i}
        simp only [Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_preimage]
        constructor
        · rintro ⟨l, rfl⟩; rfl
        · intro h1; exact ⟨l, Prod.ext h1 hl.symm⟩
      · intro l l' hl
        simp only [Function.onFun, Set.disjoint_singleton, ne_eq, Prod.mk.injEq, true_and]
        exact fun h1 => hl (h'.inj h1)
      · intro l; exact measurableSet_singleton _
    rw [e1]
    exact (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun l _ => m0 _) (h.gen.pos i).le).mp e2
  have mk2 : ∀ j, ∑ k with (Prod.snd k : ι') = j, m k = a' j := by
    intro j
    have e1 : ∑ k with (Prod.snd k : ι') = j, m k = ∑ l, m (l, j) := by
      rw [Finset.sum_filter, Fintype.sum_prod_type_right]
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · simp
      · intro k _ hk; simp [hk]
    have e2 : ENNReal.ofReal (∑ l, m (l, j)) = ENNReal.ofReal (a' j) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun l _ => m0 _), ← pt h'.gen x' h'.inj j, ← h'.eq, ← c.2,
        Measure.map_apply measurable_snd (measurableSet_singleton _)]
      simp only [hm]
      rw [← tsum_fintype (L := .unconditional _), ← measure_iUnion]
      · apply measure_congr
        filter_upwards [rg1] with z hz
        obtain ⟨l, hl⟩ := hz
        apply propext
        change z ∈ (⋃ l, {(x l, x' j)}) ↔ z ∈ Prod.snd ⁻¹' {x' j}
        simp only [Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_preimage]
        constructor
        · rintro ⟨l, rfl⟩; rfl
        · intro h1; exact ⟨l, Prod.ext hl.symm h1⟩
      · intro l l' hl
        simp only [Function.onFun, Set.disjoint_singleton, ne_eq, Prod.mk.injEq, and_true]
        exact fun h1 => hl (h.inj h1)
      · intro l; exact measurableSet_singleton _
    rw [e1]
    exact (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun l _ => m0 _) (h'.gen.pos j).le).mp e2
  have k := key_rep hp hX hF hL h h' m0 Prod.fst Prod.snd mk1 mk2
  have hcost : cst p m (x ∘ Prod.fst) (x' ∘ Prod.snd) ≤ cost p π := by
    have hinj : Function.Injective (fun k : ι × ι' => (x k.1, x' k.2)) := fun k l hkl => by
      rw [Prod.mk.injEq] at hkl; exact Prod.ext (h.inj hkl.1) (h'.inj hkl.2)
    calc cst p m (x ∘ Prod.fst) (x' ∘ Prod.snd)
        = ∑ z ∈ Finset.univ.image (fun k : ι × ι' => (x k.1, x' k.2)), edist z.1 z.2 ^ p * π {z} := by
          rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hm, mul_comm]; rfl
      _ = ∫⁻ z in (Finset.univ.image (fun k : ι × ι' => (x k.1, x' k.2)) : Set (X × X)), edist z.1 z.2 ^ p ∂π :=
          (lintegral_finset _ _).symm
      _ ≤ _ := setLIntegral_le_lintegral _ _
  obtain ⟨k0, hk1, hk2, hk3⟩ : ∃ k : ι × ι', x k.1 ∈ Metric.ball (x i) r ∧ dist (x k.1) (x' k.2) < η ∧
      dist (v k.1) (v' k.2) < η := by
    by_contra hcon
    push Not at hcon
    refine absurd hπ (not_lt.mpr ?_)
    calc μ.1 (Metric.ball (x i) r) * ENNReal.ofReal η ^ p
        = ∑ k with x (Prod.fst k) ∈ Metric.ball (x i) r, ENNReal.ofReal (m k) * ENNReal.ofReal η ^ p := by
          rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun k _ => m0 k), h.eq,
            fm_apply _ _ measurableSet_ball (fun i => (h.gen.pos i).le)]
          congr 2
          rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun k : ι × ι' => x k.1 ∈ Metric.ball (x i) r)
            (t := Finset.univ.filter fun l => x l ∈ Metric.ball (x i) r) (g := Prod.fst)
            (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)]
          refine Finset.sum_congr rfl fun l hl => ?_
          rw [← mk1 l]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro rfl; exact ⟨(Finset.mem_filter.mp hl).2, rfl⟩
          · exact fun h => h.2
      _ ≤ ∑ k with x (Prod.fst k) ∈ Metric.ball (x i) r, ENNReal.ofReal (m k) *
            (edist (x k.1) (x' k.2) ^ p + edist (v k.1) (v' k.2) ^ p) := by
          refine Finset.sum_le_sum fun k hk => ?_
          gcongr
          by_cases h1 : dist (x k.1) (x' k.2) < η
          · refine le_trans ?_ le_add_self
            gcongr
            rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (hcon k (Finset.mem_filter.mp hk).2 h1)
          · refine le_trans ?_ le_self_add
            gcongr
            rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (not_lt.mp h1)
      _ ≤ ∑ k, ENNReal.ofReal (m k) * (edist (x k.1) (x' k.2) ^ p + edist (v k.1) (v' k.2) ^ p) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = cst p m (x ∘ Prod.fst) (x' ∘ Prod.snd) + cst p m (v ∘ Prod.fst) (v' ∘ Prod.snd) := by
          unfold cst; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_add]; rfl
      _ ≤ cst p m (x ∘ Prod.fst) (x' ∘ Prod.snd) + L ^ p * cst p m (x ∘ Prod.fst) (x' ∘ Prod.snd) := by gcongr
      _ = (1 + L ^ p) * cst p m (x ∘ Prod.fst) (x' ∘ Prod.snd) := by ring
      _ ≤ _ := by gcongr
  have q1 := rep_lip hp hX hF hL h i k0.1
  have q2 := rep_lip hp hX hF hL h' k0.2 j
  rw [Metric.mem_ball] at hk1
  have q3 : dist (x' k0.2) (x' j) ≤ η + r + dist (x i) (x' j) := by
    have t1 := dist_triangle (x' k0.2) (x k0.1) (x' j)
    have t2 := dist_triangle (x k0.1) (x i) (x' j)
    rw [dist_comm (x' k0.2) (x k0.1)] at t1
    linarith
  rw [dist_comm (x i)] at q1
  have t1 := dist_triangle4 (v i) (v k0.1) (v' k0.2) (v' j)
  have q1' := q1.trans (mul_le_mul_of_nonneg_left hk1.le L.coe_nonneg)
  have q2' := q2.trans (mul_le_mul_of_nonneg_left q3 L.coe_nonneg)
  linarith
end osc


section limit
variable [BorelSpace Y] [SecondCountableTopology Y]

/-- Values of generic measures near `(x, μ)`, `x ∈ supp μ`, have small oscillation. -/
lemma cauchy [CompleteSpace X] {p : ℝ} (hp : 1 ≤ p) {F : Pp p X → Pp p Y} {L : NNReal} (hX : IsLengthSpace X)
    (hF : NonSplitting F) (hL : ∀ μ ν, Wp p (F μ).1 (F ν).1 ≤ L * Wp p μ.1 ν.1) (μ : Pp p X) (x : X)
    (hx : x ∈ μ.1.support) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {ι ι' : Type} [Fintype ι] [Fintype ι'] {μ₀ μ₁ : Pp p X} {a : ι → ℝ} {x₀ : ι → X} {v : ι → Y}
      {a' : ι' → ℝ} {x₁ : ι' → X} {v' : ι' → Y}, Rep F μ₀ ι a x₀ v → Rep F μ₁ ι' a' x₁ v' → ∀ i j,
      dist (x₀ i) x < δ → dist (x₁ j) x < δ → Wp p μ₀.1 μ.1 < ENNReal.ofReal δ → Wp p μ₁.1 μ.1 < ENNReal.ofReal δ →
      dist (v i) (v' j) ≤ ε := by
  have h0 : (0 : ℝ) < p := by linarith
  haveI := μ.2.1
  set r := ε / (5 * (L + 1)) with hr
  have hL0 : (0 : ℝ) ≤ L := L.coe_nonneg
  have hrp : 0 < r := by positivity
  have hrε : 5 * (L + 1) * r = ε := by rw [hr]; field_simp
  set θ := μ.1 (Metric.ball x (r / 4)) with hθ
  have hθ0 : 0 < θ := (Measure.mem_support_iff_forall x).mp hx _ (Metric.ball_mem_nhds x (by positivity))
  have hθt : θ ≠ ∞ := measure_ne_top _ _
  have cz : ∀ c : ℝ, Tendsto (fun d : ℝ => ENNReal.ofReal (c * d) ^ p) (𝓝[>] 0) (𝓝 0) := by
    intro c
    have h1 : Tendsto (fun d : ℝ => ENNReal.ofReal (c * d) ^ p) (𝓝 0) (𝓝 (ENNReal.ofReal (c * 0) ^ p)) :=
      ((ENNReal.continuous_rpow_const.comp ENNReal.continuous_ofReal).comp (by fun_prop : Continuous fun d : ℝ => c * d)).tendsto 0
    rw [mul_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos h0] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have e1 : ∀ᶠ d in 𝓝[>] (0 : ℝ), ENNReal.ofReal (1 * d) ^ p / ENNReal.ofReal (r / 4) ^ p < θ / 2 := by
    have h1 := ENNReal.Tendsto.div_const (b := ENNReal.ofReal (r / 4) ^ p) (cz 1)
      (Or.inr (by simp [ENNReal.rpow_eq_zero_iff, h0.not_gt, hrp]))
    rw [ENNReal.zero_div] at h1
    exact h1.eventually (gt_mem_nhds (ENNReal.half_pos hθ0.ne'))
  have hq : 0 < θ / 2 * ENNReal.ofReal r ^ p :=
    ENNReal.mul_pos (ENNReal.half_pos hθ0.ne').ne' (by simp [ENNReal.rpow_eq_zero_iff, h0.not_gt, hrp])
  have e2 : ∀ᶠ d in 𝓝[>] (0 : ℝ), (1 + (L : ℝ≥0∞) ^ p) * ENNReal.ofReal (2 * d) ^ p < θ / 2 * ENNReal.ofReal r ^ p := by
    have h1 := ENNReal.Tendsto.const_mul (a := 1 + (L : ℝ≥0∞) ^ p) (cz 2) (Or.inr (by finiteness))
    rw [mul_zero] at h1
    exact h1.eventually (gt_mem_nhds hq)
  have e3 : ∀ᶠ d in 𝓝[>] (0 : ℝ), d < r / 2 := nhdsWithin_le_nhds (gt_mem_nhds (by positivity))
  obtain ⟨δ, ⟨⟨k1, k2⟩, k3⟩, hδ⟩ := (((e1.and e2).and e3).and self_mem_nhdsWithin).exists
  have hδ : 0 < δ := hδ
  refine ⟨δ, hδ, ?_⟩
  intro ι ι' _ _ μ₀ μ₁ a x₀ v a' x₁ v' h h' i j hi hj h1 h2
  rw [one_mul] at k1
  haveI := μ₀.2.1
  have h3 : Wp p μ₀.1 μ₁.1 < ENNReal.ofReal (2 * δ) := by
    refine (Wp_triangle hp μ₀.1 μ.1 μ₁.1).trans_lt ?_
    rw [Wp_symm hp μ.1, two_mul, ENNReal.ofReal_add hδ.le hδ.le]
    exact ENNReal.add_lt_add h1 h2
  obtain ⟨π, c, d⟩ := exists_cpl hp h3
  obtain ⟨π₀, c₀, d₀⟩ := exists_cpl hp h1
  have b1 := ball_le hp c₀.symm x (r / 4) (show 0 < r / 4 by positivity)
  rw [cost_swap] at b1
  have b2 : μ₀.1 (Metric.ball x (r / 4 + r / 4)) ≤ μ₀.1 (Metric.ball (x₀ i) r) :=
    measure_mono (Metric.ball_subset_ball' (by rw [dist_comm]; linarith))
  have b3 : θ / 2 ≤ μ₀.1 (Metric.ball (x₀ i) r) := by
    have b4 : θ ≤ μ₀.1 (Metric.ball (x₀ i) r) + θ / 2 := by
      refine b1.trans (add_le_add b2 ?_)
      exact (ENNReal.div_le_div_right d₀.le _).trans k1.le
    have b5 : θ / 2 + θ / 2 ≤ μ₀.1 (Metric.ball (x₀ i) r) + θ / 2 := by rwa [ENNReal.add_halves]
    exact (ENNReal.add_le_add_iff_right (ENNReal.div_ne_top hθt (by norm_num))).mp b5
  have o := rep_osc hp hX hF hL h h' i j c (r := r) (η := r) hrp (by
    calc (1 + (L : ℝ≥0∞) ^ p) * cost p π ≤ (1 + (L : ℝ≥0∞) ^ p) * ENNReal.ofReal (2 * δ) ^ p := by gcongr
      _ < θ / 2 * ENNReal.ofReal r ^ p := k2
      _ ≤ _ := by gcongr)
  have t1 := dist_triangle_right (x₀ i) (x₁ j) x
  have t2 : dist (x₀ i) (x₁ j) ≤ r := by linarith
  calc dist (v i) (v' j) ≤ L * r + r + L * (r + r + dist (x₀ i) (x₁ j)) := o
    _ ≤ L * r + r + L * (r + r + r) := by gcongr
    _ ≤ 5 * (L + 1) * r := by nlinarith [mul_nonneg hL0 hrp.le]
    _ = ε := hrε
end limit


section construction
variable [Nonempty X]

/-- The first `n + 1` points of a dense sequence. -/
noncomputable def S (X : Type) [MetricSpace X] [SecondCountableTopology X] [Nonempty X] (n : ℕ) : Finset X := by
  classical exact (Finset.range (n + 1)).image (TopologicalSpace.denseSeq X)

/-- The nearest of these points. -/
noncomputable def T (n : ℕ) (x : X) : X := SimpleFunc.nearestPt (TopologicalSpace.denseSeq X) n x

lemma T_mem (n : ℕ) (x : X) : T n x ∈ S X n := by
  classical
  unfold S T
  exact Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le (SimpleFunc.nearestPtInd_le _ n x)), rfl⟩

lemma T_meas (n : ℕ) : Measurable (T n : X → X) := (SimpleFunc.nearestPt _ n).measurable

lemma T_lim (x : X) : Tendsto (fun n => T n x) atTop (𝓝 x) :=
  SimpleFunc.tendsto_nearestPt (TopologicalSpace.denseRange_denseSeq X x)

/-- The base point. -/
noncomputable def z0 (X : Type) [MetricSpace X] [SecondCountableTopology X] [Nonempty X] : X :=
  TopologicalSpace.denseSeq X 0

lemma T_le (n : ℕ) (x : X) : edist x (T n x) ≤ edist x (z0 X) := by
  rw [edist_comm x, edist_comm x]
  exact SimpleFunc.edist_nearestPt_le _ x (Nat.zero_le n)

/-- The nearest point as an element of the finite set. -/
noncomputable def Tj (n : ℕ) (x : X) : S X n := ⟨T n x, T_mem n x⟩

lemma Tj_meas (n : ℕ) : Measurable (Tj n : X → S X n) := (T_meas n).subtype_mk

instance (n : ℕ) : Nonempty (S X n) := ⟨Tj n (z0 X)⟩

/-- The masses of the cells. -/
noncomputable def ms {p : ℝ} (n : ℕ) (μ : Pp p X) (s : S X n) : ℝ := (μ.1 (Tj n ⁻¹' {s})).toReal

lemma ms_nonneg {p : ℝ} (n : ℕ) (μ : Pp p X) (s : S X n) : 0 ≤ ms n μ s := ENNReal.toReal_nonneg

lemma lint_ms {p : ℝ} (n : ℕ) (μ : Pp p X) (h : S X n → ℝ≥0∞) :
    ∑ s, ENNReal.ofReal (ms n μ s) * h s = ∫⁻ x, h (Tj n x) ∂μ.1 := by
  haveI := μ.2.1
  rw [← lintegral_map (measurable_of_finite h) (Tj_meas n), lintegral_fintype]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ms, ENNReal.ofReal_toReal (measure_ne_top _ _), Measure.map_apply (Tj_meas n) (measurableSet_singleton s),
    mul_comm]

lemma ms_sum {p : ℝ} (n : ℕ) (μ : Pp p X) : ∑ s, ms n μ s = 1 := by
  haveI := μ.2.1
  have h := lint_ms n μ (fun _ => 1)
  simp only [mul_one, lintegral_one, measure_univ] at h
  rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => ms_nonneg n μ s)] at h
  simpa using h

lemma ms_fm {p : ℝ} (n : ℕ) (μ : Pp p X) : fm (ms n μ) (fun s : S X n => (s : X)) = μ.1.map (T n) := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [lint_fm _ _ _ hg, lint_ms n μ (fun s => g s), lintegral_map hg (T_meas n)]
  rfl

/-- A bound for the diameters of the first points. -/
noncomputable def CC (p : ℝ) (X : Type) [MetricSpace X] [SecondCountableTopology X] [Nonempty X] (n : ℕ) : ℝ≥0∞ :=
  ∑ s : S X n, (1 + edist (z0 X) s ^ p)

lemma exM {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    ∃ M : ℕ, ENNReal.ofReal (1 - tt (Fintype.card (S X n)) M) * (1 + CC p X n) < ENNReal.ofReal (1 / (n + 1)) := by
  have hC : 1 + CC p X n ≠ ∞ := by
    refine ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, (ENNReal.sum_lt_top.mpr fun s _ => ?_).ne⟩
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,
      ENNReal.rpow_lt_top_of_nonneg (by linarith) (edist_ne_top _ _)⟩
  have h1 := ENNReal.Tendsto.mul_const (b := 1 + CC p X n)
    ((ENNReal.continuous_ofReal.tendsto 0).comp (tt_lim (Fintype.card (S X n)))) (Or.inr hC)
  rw [ENNReal.ofReal_zero, zero_mul] at h1
  exact (h1.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity)))).exists

/-- The number of steps used for the weights. -/
noncomputable def MM (p : ℝ) (hp : 1 ≤ p) (X : Type) [MetricSpace X] [SecondCountableTopology X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] (n : ℕ) : ℕ := (exM (X := X) hp n).choose

/-- The remaining share. -/
noncomputable def rs (p : ℝ) (hp : 1 ≤ p) (X : Type) [MetricSpace X] [SecondCountableTopology X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] (n : ℕ) : ℝ := tt (Fintype.card (S X n)) (MM p hp X n)

lemma rs_spec {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    ENNReal.ofReal (1 - rs p hp X n) * (1 + CC p X n) < ENNReal.ofReal (1 / (n + 1)) := (exM (X := X) hp n).choose_spec

/-- The integer data of the approximation. -/
noncomputable def kv {p : ℝ} (hp : 1 ≤ p) (n : ℕ) (μ : Pp p X) (s : S X n) : ℕ := ⌈(MM p hp X n) * ms n μ s⌉₊

/-- The finite measure with given integer data. -/
noncomputable def Aq (p : ℝ) (hp : 1 ≤ p) (n : ℕ) (k : S X n → ℕ) : Pp p X :=
  Q p hp (wt k) (fun s => (s : X)) (fun i => ((wt_gen k).pos i).le) (wt_gen k).sum

lemma A_split {p : ℝ} (hp : 1 ≤ p) (n : ℕ) (μ : Pp p X) :
    (Aq p hp n (kv hp n μ)).1 = ENNReal.ofReal (rs p hp X n) • μ.1.map (T n) +
      fm (fun s => wt (kv hp n μ) s - rs p hp X n * ms n μ s) (fun s : S X n => (s : X)) := by
  have h := aw_split (ms_nonneg n μ) (ms_sum n μ) (MM p hp X n) (fun s : S X n => (s : X))
  rw [ms_fm] at h
  exact h

lemma rest_nonneg {p : ℝ} (hp : 1 ≤ p) (n : ℕ) (μ : Pp p X) (s : S X n) :
    0 ≤ wt (kv hp n μ) s - rs p hp X n * ms n μ s :=
  sub_nonneg.mpr (aw_ge (ms_nonneg n μ) (ms_sum n μ) (MM p hp X n) s)

lemma rest_sum {p : ℝ} (hp : 1 ≤ p) (n : ℕ) (μ : Pp p X) :
    ∑ s, (wt (kv hp n μ) s - rs p hp X n * ms n μ s) = 1 - rs p hp X n := by
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ms_sum, mul_one, (wt_gen _).sum]

lemma mom_z0 {p : ℝ} (hp : 1 ≤ p) (μ : Pp p X) : ∫⁻ x, edist x (z0 X) ^ p ∂μ.1 ≠ ∞ := by
  have h0 : (0 : ℝ) < p := by linarith
  haveI := μ.2.1
  obtain ⟨x₀, hx₀⟩ := μ.2.2
  refine ne_top_of_le_ne_top (b := 2 ^ (p - 1) * (∫⁻ x, edist x x₀ ^ p ∂μ.1 + edist x₀ (z0 X) ^ p)) ?_ ?_
  · refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))
      (ENNReal.add_ne_top.mpr ⟨hx₀.ne, ENNReal.rpow_ne_top_of_nonneg h0.le (edist_ne_top _ _)⟩)
  · have hm : Measurable fun x : X => edist x x₀ ^ p := by fun_prop
    calc ∫⁻ x, edist x (z0 X) ^ p ∂μ.1 ≤ ∫⁻ x, 2 ^ (p - 1) * (edist x x₀ ^ p + edist x₀ (z0 X) ^ p) ∂μ.1 := by
          refine lintegral_mono fun x => ?_
          refine le_trans ?_ (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp)
          exact ENNReal.rpow_le_rpow (edist_triangle _ _ _) h0.le
      _ = _ := by
          rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left hm, lintegral_const, measure_univ, mul_one]

/-- The approximations converge in the Wasserstein distance. -/
lemma A_lim {p : ℝ} (hp : 1 ≤ p) (μ : Pp p X) :
    Tendsto (fun n => Wp p μ.1 (Aq p hp n (kv hp n μ)).1) atTop (𝓝 0) := by
  have h0 : (0 : ℝ) < p := by linarith
  haveI := μ.2.1
  set I₀ := ∫⁻ x, edist x (z0 X) ^ p ∂μ.1 with hI
  have hIt : I₀ ≠ ∞ := mom_z0 hp μ
  set c : ℝ≥0∞ := 2 ^ (p - 1) with hc
  have hct : c ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)
  have b1 : ∀ n, Wp p μ.1 (Aq p hp n (kv hp n μ)).1 ^ p ≤
      ∫⁻ x, edist x (T n x) ^ p ∂μ.1 + c * (1 + I₀) * ENNReal.ofReal (1 / (n + 1)) := by
    intro n
    rw [A_split]
    refine (mix_fm hp μ.1 (T n) (T_meas n) (rs p hp X n) (tt_nonneg _ _) _ (rest_nonneg hp n μ)
      (rest_sum hp n μ) _).trans (add_le_add le_rfl ?_)
    have b2 : ∀ s : S X n, ∫⁻ x, edist x (s : X) ^ p ∂μ.1 ≤ c * (1 + I₀) * (1 + edist (z0 X) s ^ p) := by
      intro s
      have hm : Measurable fun x : X => edist x (z0 X) ^ p := by fun_prop
      calc ∫⁻ x, edist x (s : X) ^ p ∂μ.1 ≤ ∫⁻ x, c * (edist x (z0 X) ^ p + edist (z0 X) s ^ p) ∂μ.1 := by
            refine lintegral_mono fun x => ?_
            refine le_trans ?_ (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp)
            exact ENNReal.rpow_le_rpow (edist_triangle _ _ _) h0.le
        _ = c * (I₀ + edist (z0 X) s ^ p) := by
            rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left hm, lintegral_const, measure_univ, mul_one]
        _ ≤ c * ((1 + I₀) * (1 + edist (z0 X) s ^ p)) := by
            gcongr
            calc I₀ + edist (z0 X) s ^ p ≤ (I₀ + edist (z0 X) s ^ p) + (1 + I₀ * edist (z0 X) s ^ p) := le_self_add
              _ = _ := by ring
        _ = _ := by ring
    calc ENNReal.ofReal (1 - rs p hp X n) * ∑ s : S X n, ∫⁻ x, edist x (s : X) ^ p ∂μ.1
        ≤ ENNReal.ofReal (1 - rs p hp X n) * ∑ s : S X n, c * (1 + I₀) * (1 + edist (z0 X) s ^ p) := by
          gcongr with s; exact b2 s
      _ = c * (1 + I₀) * (ENNReal.ofReal (1 - rs p hp X n) * CC p X n) := by
          rw [← Finset.mul_sum]; unfold CC; ring
      _ ≤ c * (1 + I₀) * (ENNReal.ofReal (1 - rs p hp X n) * (1 + CC p X n)) := by
          gcongr; exact le_add_self
      _ ≤ _ := by gcongr; exact (rs_spec hp n).le
  have b3 : Tendsto (fun n => ∫⁻ x, edist x (T n x) ^ p ∂μ.1) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence (μ := μ.1) (F := fun n x => edist x (T n x) ^ p)
      (f := fun _ => 0) (fun x => edist x (z0 X) ^ p)
      (fun n => (measurable_id.edist (T_meas n)).pow_const p)
      (fun n => Eventually.of_forall fun x => ENNReal.rpow_le_rpow (T_le n x) h0.le) hIt
      (Eventually.of_forall fun x => by
        have h1 : Tendsto (fun n => edist x (T n x)) atTop (𝓝 (edist x x)) :=
          tendsto_const_nhds.edist (T_lim x)
        have h2 := (ENNReal.continuous_rpow_const (y := p)).tendsto _ |>.comp h1
        simpa [ENNReal.zero_rpow_of_pos h0, Function.comp_def] using h2)
    simpa using h
  have b4 : Tendsto (fun n : ℕ => c * (1 + I₀) * ENNReal.ofReal (1 / (n + 1))) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul (a := c * (1 + I₀))
      ((ENNReal.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat)
      (Or.inr (ENNReal.mul_ne_top hct (by finiteness)))
    simpa [Function.comp_def] using h1
  have b5 := b3.add b4
  rw [add_zero] at b5
  have b6 := (ENNReal.continuous_rpow_const (y := 1 / p)).tendsto 0 |>.comp b5
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at b6
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds b6 (fun _ => zero_le) fun n => ?_
  change _ ≤ (_ : ℝ≥0∞) ^ (1 / p)
  rw [one_div]
  exact (ENNReal.le_rpow_inv_iff h0).mpr (b1 n)

lemma kv_meas {p : ℝ} (hp : 1 ≤ p) (n : ℕ) : Measurable (fun μ : Pp p X => kv hp n μ) := by
  refine measurable_pi_lambda _ fun s => ?_
  refine Nat.measurable_ceil.comp (Measurable.const_mul ?_ _)
  refine ENNReal.measurable_toReal.comp ?_
  exact (Measure.measurable_coe ((Tj_meas n) (measurableSet_singleton s))).comp measurable_subtype_coe

lemma supp_fm {ι : Type} [Fintype ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i) (x : ι → X) (i : ι) :
    x i ∈ (fm a x).support := by
  classical
  rw [Measure.mem_support_iff_forall]
  intro U hU
  refine lt_of_lt_of_le ?_ (measure_mono (interior_subset : interior U ⊆ U))
  rw [fm_apply _ _ isOpen_interior.measurableSet (fun i => (ha i).le), ENNReal.ofReal_pos]
  exact Finset.sum_pos (fun i _ => ha i) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_interior_iff_mem_nhds.mpr hU⟩⟩
end construction


section first
variable [Nonempty X] [BorelSpace Y] [SecondCountableTopology Y]

/-- Values at the points of the approximating measures. -/
noncomputable def vq {p : ℝ} (hp : 1 ≤ p) {F : Pp p X → Pp p Y} (hF : NonSplitting F) (n : ℕ) (k : S X n → ℕ) (s : S X n) : Y :=
  (nonsplit hp hF (wt_gen k).pos (wt_gen k).rat (wt_gen k).sum (fun s : S X n => (s : X))).choose s

lemma vq_rep {p : ℝ} (hp : 1 ≤ p) {F : Pp p X → Pp p Y} (hF : NonSplitting F) (n : ℕ) (k : S X n → ℕ) :
    Rep F (Aq p hp n k) (S X n) (wt k) (fun s => (s : X)) (vq hp hF n k) :=
  ⟨wt_gen k, Subtype.val_injective, rfl,
    (nonsplit hp hF (wt_gen k).pos (wt_gen k).rat (wt_gen k).sum (fun s : S X n => (s : X))).choose_spec⟩

/-- The approximating maps. -/
noncomputable def ap {p : ℝ} (hp : 1 ≤ p) {F : Pp p X → Pp p Y} (hF : NonSplitting F) (n : ℕ) (x : X) (μ : Pp p X) : Y :=
  vq hp hF n (kv hp n μ) (Tj n x)

lemma ap_meas {p : ℝ} (hp : 1 ≤ p) {F : Pp p X → Pp p Y} (hF : NonSplitting F) (n : ℕ) :
    Measurable (fun q : X × Pp p X => ap hp hF n q.1 q.2) := by
  have h : ∀ h : (S X n → ℕ) → S X n → Y, Measurable (fun q : X × Pp p X => h (kv hp n q.2) (Tj n q.1)) := by
    intro h
    have h1 : Measurable (fun q : (S X n → ℕ) × S X n => h q.1 q.2) := measurable_of_countable _
    have h2 : Measurable (fun q : X × Pp p X => (kv hp n q.2, Tj n q.1)) :=
      ((kv_meas hp n).comp measurable_snd).prodMk ((Tj_meas n).comp measurable_fst)
    exact h1.comp h2
  exact h (vq hp hF n)

omit [Nonempty X] [BorelSpace X] [SecondCountableTopology X] [BorelSpace Y] [SecondCountableTopology Y] in
lemma sec_meas {p : ℝ} (h : X → Pp p X → Y) (hh : Measurable (fun q : X × Pp p X => h q.1 q.2)) (μ : Pp p X) :
    Measurable (fun x => h x μ) := by
  have h2 : Measurable (fun x : X => (x, μ)) := measurable_id.prodMk measurable_const
  exact hh.comp h2

lemma ap_sec {p : ℝ} (hp : 1 ≤ p) {F : Pp p X → Pp p Y} (hF : NonSplitting F) (n : ℕ) (μ : Pp p X) :
    Measurable (fun x => ap hp hF n x μ) := sec_meas (ap hp hF n) (ap_meas hp hF n) μ

/-- The transport map. -/
noncomputable def tm [Nonempty Y] {p : ℝ} (hp : 1 ≤ p) {F : Pp p X → Pp p Y} (hF : NonSplitting F) (x : X) (μ : Pp p X) : Y :=
  limUnder atTop (fun n => ap hp hF n x μ)

lemma tm_meas [Nonempty Y] [CompleteSpace Y] {p : ℝ} (hp : 1 ≤ p) {F : Pp p X → Pp p Y} (hF : NonSplitting F) :
    Measurable (Function.uncurry (tm hp hF)) :=
  (StronglyMeasurable.limUnder (l := atTop) (f := fun n (q : X × Pp p X) => ap hp hF n q.1 q.2)
    fun n => (ap_meas hp hF n).stronglyMeasurable).measurable

variable [CompleteSpace X] [CompleteSpace Y] [Nonempty Y]
variable {p : ℝ} (hp : 1 ≤ p) {F : Pp p X → Pp p Y} {L : NNReal} (hX : IsLengthSpace X)
    (hF : NonSplitting F) (hL : ∀ μ ν, Wp p (F μ).1 (F ν).1 ≤ L * Wp p μ.1 ν.1)
include hX hL

lemma ap_near (μ : Pp p X) (x : X) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, dist (T n x) x < δ ∧ Wp p (Aq p hp n (kv hp n μ)).1 μ.1 < ENNReal.ofReal δ := by
  filter_upwards [Metric.tendsto_nhds.mp (T_lim x) δ hδ,
    (A_lim hp μ).eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ))] with n h1 h2
  exact ⟨h1, by rwa [Wp_symm hp]⟩

lemma tm_lim (μ : Pp p X) (x : X) (hx : x ∈ μ.1.support) :
    Tendsto (fun n => ap hp hF n x μ) atTop (𝓝 (tm hp hF x μ)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := cauchy hp hX hF hL μ x hx (half_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ap_near hp hX hL μ x hδ)
  refine ⟨N, fun m hm n hn => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  exact h (vq_rep hp hF m _) (vq_rep hp hF n _) (Tj m x) (Tj n x) (hN m hm).1 (hN n hn).1 (hN m hm).2 (hN n hn).2

lemma tm_near (μ : Pp p X) (x : X) (hx : x ∈ μ.1.support) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {ι : Type} [Fintype ι] {μ₀ : Pp p X} {a : ι → ℝ} {x₀ : ι → X} {v : ι → Y},
      Rep F μ₀ ι a x₀ v → ∀ i, dist (x₀ i) x < δ → Wp p μ₀.1 μ.1 < ENNReal.ofReal δ →
      dist (v i) (tm hp hF x μ) ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := cauchy hp hX hF hL μ x hx hε
  refine ⟨δ, hδ, fun hr i h1 h2 => ?_⟩
  refine le_of_tendsto (tendsto_const_nhds.dist (tm_lim hp hX hF hL μ x hx)) ?_
  filter_upwards [ap_near hp hX hL μ x hδ] with n hn
  exact h hr (vq_rep hp hF n _) i (Tj n x) h1 hn.1 h2 hn.2

lemma tm_cont : JointlyContinuous (tm hp hF) := by
  intro x μ x' μ' hx hx' h1 h2
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := tm_near hp hX hF hL μ' x' hx' (show 0 < ε / 4 by positivity)
  filter_upwards [Metric.tendsto_nhds.mp h1 (δ / 2) (by positivity),
    h2.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (show 0 < δ / 2 by positivity)))] with n h3 h4
  have h5 := Metric.tendsto_nhds.mp (tm_lim hp hX hF hL (μ n) (x n) (hx n)) (ε / 4) (by positivity)
  obtain ⟨m, h6, h7, h8⟩ := (h5.and (ap_near hp hX hL (μ n) (x n) (show 0 < δ / 2 by positivity))).exists
  haveI := (μ n).2.1
  have h9 := h (vq_rep hp hF m (kv hp m (μ n))) (Tj m (x n))
    (by have := dist_triangle (T m (x n)) (x n) x'; change dist (T m (x n)) x' < δ; linarith)
    (by
      refine (Wp_triangle hp _ (μ n).1 _).trans_lt ?_
      rw [← add_halves δ, ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.add_lt_add h8 h4)
  change dist (ap hp hF m (x n) (μ n)) _ ≤ _ at h9
  have h10 := dist_triangle_left (tm hp hF (x n) (μ n)) (tm hp hF x' μ') (ap hp hF m (x n) (μ n))
  linarith

lemma tm_lip (μ : Pp p X) : LipschitzOnWith L (fun x => tm hp hF x μ) μ.1.support := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  refine le_of_tendsto_of_tendsto' ((tm_lim hp hX hF hL μ x hx).dist (tm_lim hp hX hF hL μ y hy))
    ((((T_lim x).dist (T_lim y))).const_mul (L : ℝ)) fun n => ?_
  exact rep_lip hp hX hF hL (vq_rep hp hF n (kv hp n μ)) (Tj n x) (Tj n y)

lemma tm_uniq (g : X → Pp p X → Y) (hg : IsTransport F g) (hgc : JointlyContinuous g) (μ : Pp p X) (x : X)
    (hx : x ∈ μ.1.support) : g x μ = tm hp hF x μ := by
  have h1 : ∀ n, g (T n x) (Aq p hp n (kv hp n μ)) = ap hp hF n x μ := by
    intro n
    have r := vq_rep hp hF n (kv hp n μ)
    have h2 := (hg (Aq p hp n (kv hp n μ))).2
    rw [r.val, r.eq, map_fm _ _ _ (hg _).1] at h2
    exact congrFun (fm_inj hp r.gen h2) (Tj n x)
  have h3 := hgc (fun n => T n x) (fun n => Aq p hp n (kv hp n μ)) x μ
    (fun n => supp_fm (wt_gen _).pos (fun s : S X n => (s : X)) (Tj n x)) hx (T_lim x)
    ((A_lim hp μ).congr fun n => Wp_symm hp _ _)
  simp only [h1] at h3
  exact tendsto_nhds_unique h3 (tm_lim hp hX hF hL μ x hx)

/-- Test functions: the integral against `F(μ)` is the integral against the image of `μ`. -/
lemma tm_test (μ : Pp p X) (G : Y → ℝ≥0∞) (hG : Continuous G) (hG1 : ∀ y, G y ≤ 1) (K : NNReal)
    (hK : ∀ x y, G x ≤ G y + K * edist x y) :
    ∫⁻ y, G y ∂(F μ).1 = ∫⁻ x, G (tm hp hF x μ) ∂μ.1 := by
  haveI := μ.2.1
  haveI := (F μ).2.1
  set I : ℕ → ℝ≥0∞ := fun n => ∫⁻ x, G (ap hp hF n x μ) ∂μ.1 with hI
  have hrs0 : ∀ n, 0 ≤ rs p hp X n := fun n => tt_nonneg _ _
  have hrs1 : ∀ n, rs p hp X n ≤ 1 := fun n => tt_le _ _
  have i1 : Tendsto I atTop (𝓝 (∫⁻ x, G (tm hp hF x μ) ∂μ.1)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => 1)
      (fun n => hG.measurable.comp (ap_sec hp hF n μ))
      (fun n => Eventually.of_forall fun x => hG1 _) (by simp) ?_
    have h1 : ∀ᵐ x ∂μ.1, x ∈ μ.1.support := Measure.support_mem_ae
    filter_upwards [h1] with x hx
    exact (hG.tendsto _).comp (tm_lim hp hX hF hL μ x hx)
  let E : ℕ → ℝ≥0∞ := fun n => ∫⁻ y, G y ∂(F (Aq p hp n (kv hp n μ))).1
  have e1 : ∀ n, E n = ENNReal.ofReal (rs p hp X n) * I n +
      ∑ s, ENNReal.ofReal (wt (kv hp n μ) s - rs p hp X n * ms n μ s) * G (vq hp hF n (kv hp n μ) s) := by
    intro n
    simp only [E, I]
    rw [(vq_rep hp hF n _).val, lint_fm _ _ _ hG.measurable]
    change _ = _ * ∫⁻ x, (fun s => G (vq hp hF n (kv hp n μ) s)) (Tj n x) ∂μ.1 + _
    rw [← lint_ms n μ (fun s => G (vq hp hF n (kv hp n μ) s)), Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (hrs0 n), ← add_mul,
      ← ENNReal.ofReal_add (mul_nonneg (hrs0 n) (ms_nonneg n μ s)) (rest_nonneg hp n μ s)]
    congr 2; ring
  have e2 : ∀ n, E n ≤ I n + ENNReal.ofReal (1 - rs p hp X n) := by
    intro n
    rw [e1]
    refine add_le_add ?_ ?_
    · refine mul_le_of_le_one_left (by simp) (ENNReal.ofReal_le_one.mpr (hrs1 n))
    · calc _ ≤ ∑ s, ENNReal.ofReal (wt (kv hp n μ) s - rs p hp X n * ms n μ s) * 1 := by
            gcongr with s; exact hG1 _
        _ = _ := by
            simp only [mul_one]
            rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => rest_nonneg hp n μ s), rest_sum]
  have e3 : ∀ n, ENNReal.ofReal (rs p hp X n) * I n ≤ E n := fun n => by rw [e1]; exact le_self_add
  have r1 : Tendsto (fun n => ENNReal.ofReal (1 - rs p hp X n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / (n + 1))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) fun n => ?_
    refine le_trans ?_ (rs_spec (X := X) hp n).le
    exact le_mul_of_one_le_right (by simp) le_self_add
  have r2 : Tendsto (fun n => ENNReal.ofReal (rs p hp X n)) atTop (𝓝 1) := by
    have h1 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) r1 (Or.inl ENNReal.one_ne_top)
    rw [tsub_zero] at h1
    refine h1.congr fun n => ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith [hrs1 n])]
    congr 1; ring
  let e : ℕ → ℝ≥0∞ := fun n => L * Wp p μ.1 (Aq p hp n (kv hp n μ)).1 + ENNReal.ofReal (1 / (n + 1))
  have he : Tendsto (fun n => (K : ℝ≥0∞) * e n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / (n + 1))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := (ENNReal.Tendsto.const_mul (a := (L : ℝ≥0∞)) (A_lim hp μ) (Or.inr ENNReal.coe_ne_top)).add h1
    have h3 := ENNReal.Tendsto.const_mul (a := (K : ℝ≥0∞)) h2 (Or.inr ENNReal.coe_ne_top)
    rw [add_zero, mul_zero, mul_zero] at h3
    exact h3
  have hW : ∀ᶠ n in atTop, Wp p (F μ).1 (F (Aq p hp n (kv hp n μ))).1 < e n := by
    filter_upwards [(A_lim hp μ).eventually (gt_mem_nhds one_pos)] with n hn
    refine (hL _ _).trans_lt (ENNReal.lt_add_right ?_ ?_)
    · exact ENNReal.mul_ne_top ENNReal.coe_ne_top (hn.trans ENNReal.one_lt_top).ne
    · exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have f1 : ∀ᶠ n in atTop, ∫⁻ y, G y ∂(F μ).1 ≤ I n + ENNReal.ofReal (1 - rs p hp X n) + K * e n := by
    filter_upwards [hW] with n hn
    exact (lip_test hp G hG.measurable K hK hn).trans (add_le_add (e2 n) le_rfl)
  have f2 : ∀ᶠ n in atTop, ENNReal.ofReal (rs p hp X n) * I n ≤ ∫⁻ y, G y ∂(F μ).1 + K * e n := by
    filter_upwards [hW] with n hn
    haveI := (F (Aq p hp n (kv hp n μ))).2.1
    rw [Wp_symm hp] at hn
    exact (e3 n).trans (lip_test hp G hG.measurable K hK hn)
  apply le_antisymm
  · have h1 := (i1.add r1).add he
    rw [add_zero, add_zero] at h1
    exact ge_of_tendsto h1 f1
  · have h1 := ENNReal.Tendsto.mul r2 (Or.inl one_ne_zero) i1 (Or.inr ENNReal.one_ne_top)
    rw [one_mul] at h1
    have h2 := (tendsto_const_nhds (x := ∫⁻ y, G y ∂(F μ).1)).add he
    rw [add_zero] at h2
    exact le_of_tendsto_of_tendsto h1 h2 f2

lemma tm_transport : IsTransport F (tm hp hF) := by
  intro μ
  haveI := μ.2.1
  haveI := (F μ).2.1
  have hm : Measurable (fun x => tm hp hF x μ) := sec_meas (tm hp hF) (tm_meas hp hF) μ
  haveI : IsProbabilityMeasure (μ.1.map fun x => tm hp hF x μ) := Measure.isProbabilityMeasure_map hm.aemeasurable
  refine ⟨hm, ?_⟩
  have key : ∀ C : Set Y, IsClosed C → (F μ).1 C = (μ.1.map fun x => tm hp hF x μ) C := by
    intro C hC
    have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => by positivity
    have l1 := tendsto_lintegral_thickenedIndicator_of_isClosed (F μ).1 hC hpos tendsto_one_div_add_atTop_nhds_zero_nat
    have l2 := tendsto_lintegral_thickenedIndicator_of_isClosed (μ.1.map fun x => tm hp hF x μ) hC hpos
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_nhds_unique l1 (l2.congr fun n => ?_)
    have hc : Continuous fun y => (thickenedIndicator (hpos n) C y : ℝ≥0∞) :=
      ENNReal.continuous_coe.comp (thickenedIndicator (hpos n) C).continuous
    rw [lintegral_map hc.measurable hm]
    refine (tm_test hp hX hF hL μ _ hc (fun y => ?_) (1 / ((n : ℝ) + 1)).toNNReal⁻¹ fun x y => ?_).symm
    · exact_mod_cast thickenedIndicator_le_one (hpos n) C y
    · have h1 := (lipschitzWith_thickenedIndicator (hpos n) C) x y
      have h2 : thickenedIndicator (hpos n) C x ≤ thickenedIndicator (hpos n) C y +
          nndist (thickenedIndicator (hpos n) C x) (thickenedIndicator (hpos n) C y) := by
        rw [← NNReal.coe_le_coe]
        push_cast
        have := le_abs_self ((thickenedIndicator (hpos n) C x : ℝ) - thickenedIndicator (hpos n) C y)
        rw [NNReal.dist_eq]; linarith
      calc (thickenedIndicator (hpos n) C x : ℝ≥0∞) ≤ _ := ENNReal.coe_le_coe.mpr h2
        _ = _ := by rw [ENNReal.coe_add, ← edist_nndist]
        _ ≤ _ := add_le_add le_rfl h1
  refine ext_of_generate_finite _ (borel_eq_generateFrom_isClosed (α := Y) ▸ BorelSpace.measurable_eq)
    isPiSystem_isClosed (fun C hC => key C hC) (by rw [measure_univ, measure_univ])
end first


section sel
variable {Ω Z : Type} [MeasurableSpace Ω] [MetricSpace Z] [MeasurableSpace Z]

/-- Successive small balls, given by a list of indices. -/
def BL (d : ℕ → Z) : List ℕ → Set Z
  | [] => Set.univ
  | i :: l => BL d l ∩ Metric.closedBall (d i) ((1 / 2) ^ l.length)

lemma BL_closed (d : ℕ → Z) : ∀ l, IsClosed (BL d l)
  | [] => isClosed_univ
  | _ :: l => (BL_closed d l).inter Metric.isClosed_closedBall

/-- The sequence visits the set of the list infinitely often. -/
def Gd (h : ℕ → Ω → Z) (d : ℕ → Z) (l : List ℕ) (ω : Ω) : Prop := ∃ᶠ n in atTop, h n ω ∈ BL d l

lemma Gd_meas [BorelSpace Z] {h : ℕ → Ω → Z} (hh : ∀ n, Measurable (h n)) (d : ℕ → Z) (l : List ℕ) :
    MeasurableSet {ω | Gd h d l ω} := by
  have h1 : {ω | Gd h d l ω} = ⋂ N : ℕ, ⋃ n : ℕ, ⋃ _ : N ≤ n, h n ⁻¹' BL d l := by
    ext ω
    simp only [Gd, frequently_atTop, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_preimage, exists_prop]
  rw [h1]
  exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
    hh n (BL_closed d l).measurableSet

lemma Gd_step {h : ℕ → Ω → Z} {d : ℕ → Z} (hd : DenseRange d) {ω : Ω} {K : Set Z} (hK : IsCompact K)
    (hhK : ∀ n, h n ω ∈ K) {l : List ℕ} (hl : Gd h d l ω) : ∃ i, Gd h d (i :: l) ω := by
  have hr : (0 : ℝ) < (1 / 2) ^ l.length := by positivity
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun i => Metric.ball (d i) ((1 / 2) ^ l.length))
    (fun i => Metric.isOpen_ball) (fun z _ => by
      obtain ⟨i, hi⟩ := hd.exists_dist_lt z hr
      exact Set.mem_iUnion.mpr ⟨i, hi⟩)
  by_contra hn
  push Not at hn
  have h1 : ∀ i ∈ t, ∀ᶠ n in atTop, h n ω ∉ BL d (i :: l) := fun i _ => not_frequently.mp (hn i)
  obtain ⟨n, h2, h3⟩ := (hl.and_eventually ((Finset.eventually_all t).mpr h1)).exists
  obtain ⟨i, hi, h4⟩ := Set.mem_iUnion₂.mp (ht (hhK n))
  exact h3 i hi ⟨h2, Metric.ball_subset_closedBall h4⟩

open Classical in
/-- The least index of a next ball. -/
noncomputable def nx (h : ℕ → Ω → Z) (d : ℕ → Z) (l : List ℕ) (ω : Ω) : ℕ :=
  if e : ∃ i, Gd h d (i :: l) ω then Nat.find e else 0

lemma nx_meas [BorelSpace Z] {h : ℕ → Ω → Z} (hh : ∀ n, Measurable (h n)) (d : ℕ → Z) (l : List ℕ) :
    Measurable (nx h d l) := by
  classical
  have ex : ∀ ω, ∃ i, Gd h d (i :: l) ω ∨ ¬ ∃ j, Gd h d (j :: l) ω := by
    intro ω
    by_cases e : ∃ i, Gd h d (i :: l) ω
    · obtain ⟨i, hi⟩ := e; exact ⟨i, Or.inl hi⟩
    · exact ⟨0, Or.inr e⟩
  have h1 : nx h d l = fun ω => Nat.find (ex ω) := by
    funext ω
    unfold nx
    split_ifs with e
    · exact Nat.find_congr' (fun {n} => by simp [e])
    · symm; rw [Nat.find_eq_zero]; exact Or.inr e
  rw [h1]
  refine measurable_find ex fun k => ?_
  have h2 : MeasurableSet {ω | ∃ j, Gd h d (j :: l) ω} := by
    rw [Set.setOf_exists]; exact MeasurableSet.iUnion fun j => Gd_meas hh d _
  exact (Gd_meas hh d (k :: l)).union h2.compl

/-- The lists of chosen indices. -/
noncomputable def LL (h : ℕ → Ω → Z) (d : ℕ → Z) : ℕ → Ω → List ℕ
  | 0, _ => []
  | k + 1, ω => nx h d (LL h d k ω) ω :: LL h d k ω

lemma LL_len (h : ℕ → Ω → Z) (d : ℕ → Z) (ω : Ω) : ∀ k, (LL h d k ω).length = k
  | 0 => rfl
  | k + 1 => by rw [LL, List.length_cons, LL_len h d ω k]

lemma nxL_meas [BorelSpace Z] {h : ℕ → Ω → Z} (hh : ∀ n, Measurable (h n)) (d : ℕ → Z) (k : ℕ) :
    Measurable (fun ω => nx h d (LL h d k ω) ω) := by
  letI : MeasurableSpace (List ℕ) := ⊤
  haveI : MeasurableSingletonClass (List ℕ) := ⟨fun _ => trivial⟩
  have key : ∀ {W : Type} [MeasurableSpace W] (Φ : List ℕ → Ω → W), (∀ l, Measurable (Φ l)) →
      ∀ {g : Ω → List ℕ}, Measurable g → Measurable fun ω => Φ (g ω) ω := by
    intro W _ Φ hΦ g hg
    have h1 : Measurable (fun q : List ℕ × Ω => Φ q.1 q.2) := measurable_from_prod_countable_right hΦ
    exact h1.comp (hg.prodMk measurable_id)
  have h2 : ∀ k, Measurable (LL h d k) := by
    intro k
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
      refine key (fun l ω => nx h d l ω :: l) (fun l => ?_) ih
      exact (measurable_of_countable (fun n : ℕ => n :: l)).comp (nx_meas hh d l)
  exact key (fun l ω => nx h d l ω) (fun l => nx_meas hh d l) (h2 k)

/-- A measurable choice of a cluster point. -/
lemma sel [SecondCountableTopology Z] [BorelSpace Z] [Nonempty Z] {h : ℕ → Ω → Z} (hh : ∀ n, Measurable (h n))
    (hK : ∀ ω, ∃ K : Set Z, IsCompact K ∧ ∀ n, h n ω ∈ K) :
    ∃ z : Ω → Z, Measurable z ∧ ∀ ω, ∀ U ∈ 𝓝 (z ω), ∃ᶠ n in atTop, h n ω ∈ U := by
  set d := TopologicalSpace.denseSeq Z with hd
  have hdd : DenseRange d := TopologicalSpace.denseRange_denseSeq Z
  have key : ∀ ω, ∃ z, Tendsto (fun k => d (nx h d (LL h d k ω) ω)) atTop (𝓝 z) ∧
      ∀ U ∈ 𝓝 z, ∃ᶠ n in atTop, h n ω ∈ U := by
    intro ω
    obtain ⟨K, hKc, hKh⟩ := hK ω
    have g1 : ∀ k, Gd h d (LL h d k ω) ω := by
      intro k
      induction k with
      | zero => exact Frequently.of_forall fun n => trivial
      | succ k ih =>
        classical
        have e := Gd_step hdd hKc hKh ih
        have e2 : nx h d (LL h d k ω) ω = Nat.find e := by
          unfold nx; rw [dif_pos e]
        change Gd h d (nx h d (LL h d k ω) ω :: LL h d k ω) ω
        rw [e2]; exact Nat.find_spec e
    obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun k => K ∩ BL d (LL h d k ω)) (fun k => Set.inter_subset_inter_right _ Set.inter_subset_left)
      (fun k => by obtain ⟨n, hn⟩ := (g1 k).exists; exact ⟨_, hKh n, hn⟩)
      (hKc.inter_right (BL_closed d _)) (fun k => hKc.isClosed.inter (BL_closed d _))
    have z1 : ∀ k, dist z (d (nx h d (LL h d k ω) ω)) ≤ (1 / 2) ^ k := by
      intro k
      have h1 := (Set.mem_iInter.mp hz (k + 1)).2.2
      rwa [LL_len, Metric.mem_closedBall] at h1
    have hp0 : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    refine ⟨z, ?_, ?_⟩
    · rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg) (fun k => by rw [dist_comm]; exact z1 k) hp0
    · intro U hU
      obtain ⟨ε, hε, hU⟩ := Metric.mem_nhds_iff.mp hU
      obtain ⟨k, hk⟩ := (hp0.eventually (gt_mem_nhds (half_pos hε))).exists
      refine (g1 (k + 1)).mono fun n hn => hU ?_
      have h1 := hn.2
      rw [LL_len, Metric.mem_closedBall] at h1
      have h2 := dist_triangle_right (h n ω) z (d (nx h d (LL h d k ω) ω))
      have h3 := z1 k
      rw [Metric.mem_ball]; linarith
  choose z hz1 hz2 using key
  refine ⟨z, ?_, hz2⟩
  refine measurable_of_tendsto_metrizable (f := fun k ω => d (nx h d (LL h d k ω) ω)) (fun k => ?_)
    (tendsto_pi_nhds.mpr hz1)
  exact (measurable_of_countable d).comp (nxL_meas hh d k)
end sel

section unif
/-- The distribution function of an atomless law on the line is uniformly distributed. -/
lemma unif (ρ : Measure ℝ) [IsProbabilityMeasure ρ] [NullSingletonClass ρ] :
    ρ.map (fun x => Set.projIcc (0 : ℝ) 1 zero_le_one (ρ.real (Set.Iic x))) = (volume : Measure unitInterval) := by
  have hm : Measurable (fun x : ℝ => ρ.real (Set.Iic x)) :=
    Monotone.measurable fun a b hab => measureReal_mono (Set.Iic_subset_Iic.mpr hab)
  have hP : Measurable (fun x => Set.projIcc (0 : ℝ) 1 zero_le_one (ρ.real (Set.Iic x))) :=
    continuous_projIcc.measurable.comp hm
  haveI : IsProbabilityMeasure (ρ.map (fun x => Set.projIcc (0 : ℝ) 1 zero_le_one (ρ.real (Set.Iic x)))) :=
    Measure.isProbabilityMeasure_map hP.aemeasurable
  have hc : Continuous (fun x : ℝ => ρ.real (Set.Iic x)) := by
    have h1 : (fun x : ℝ => ρ.real (Set.Iic x)) = fun x => cdf ρ x := by funext x; rw [cdf_eq_real]
    rw [h1, continuous_iff_continuousAt]
    intro x
    rw [(cdf ρ).mono.continuousAt_iff_leftLim_eq_rightLim, StieltjesFunction.rightLim_eq]
    have h2 := (cdf ρ).measure_singleton x
    rw [measure_cdf, measure_singleton] at h2
    have h3 := ENNReal.ofReal_eq_zero.mp h2.symm
    exact le_antisymm ((cdf ρ).mono.leftLim_le le_rfl) (by linarith)
  have iv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ a, ρ.real (Set.Iic a) = t := by
    intro t ht
    have e1 : Tendsto (fun x : ℝ => ρ.real (Set.Iic x)) atBot (𝓝 0) := by
      refine (tendsto_cdf_atBot ρ).congr fun x => cdf_eq_real ρ x
    have e2 : Tendsto (fun x : ℝ => ρ.real (Set.Iic x)) atTop (𝓝 1) := by
      refine (tendsto_cdf_atTop ρ).congr fun x => cdf_eq_real ρ x
    obtain ⟨a, ha⟩ := (e1.eventually (gt_mem_nhds ht.1)).exists
    obtain ⟨b, hb⟩ := (e2.eventually (lt_mem_nhds ht.2)).exists
    exact mem_range_of_exists_le_of_exists_ge hc ⟨a, ha.le⟩ ⟨b, hb.le⟩
  have lo : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ≤ ρ.real {x | ρ.real (Set.Iic x) ≤ t} := by
    intro t ht
    obtain ⟨a, ha⟩ := iv t ht
    rw [← ha]
    exact measureReal_mono fun x hx => measureReal_mono (Set.Iic_subset_Iic.mpr hx)
  have up : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ρ.real {x | ρ.real (Set.Iic x) < t} ≤ t := by
    intro t ht
    obtain ⟨a, ha⟩ := iv t ht
    conv_rhs => rw [← ha]
    refine measureReal_mono fun x hx => ?_
    by_contra hn
    have : ρ.real (Set.Iic a) ≤ ρ.real (Set.Iic x) := measureReal_mono (Set.Iic_subset_Iic.mpr (not_le.mp hn).le)
    rw [ha] at this
    exact absurd hx (not_lt.mpr this)
  have all : ∀ t ∈ Set.Icc (0 : ℝ) 1, ρ.real {x | ρ.real (Set.Iic x) ≤ t} = t := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · have : {x | ρ.real (Set.Iic x) ≤ t} = Set.univ := Set.eq_univ_of_forall fun x => by
        rw [h1]; exact measureReal_le_one
      rw [this, h1]; simp
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun s hs => ?_) ?_
    · rcases le_or_gt 1 s with h2 | h2
      · exact measureReal_le_one.trans h2
      · refine le_trans (measureReal_mono fun x hx => ?_) (up s ⟨ht.1.trans_lt hs, h2⟩)
        exact lt_of_le_of_lt hx hs
    · rcases eq_or_lt_of_le ht.1 with h2 | h2
      · rw [← h2]; exact measureReal_nonneg
      · exact lo t ⟨h2, h1⟩
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply hP measurableSet_Iic]
  have e : (fun x => Set.projIcc (0 : ℝ) 1 zero_le_one (ρ.real (Set.Iic x))) ⁻¹' Set.Iic t =
      {x | ρ.real (Set.Iic x) ≤ t} := by
    ext x
    rw [Set.mem_preimage, Set.mem_Iic, Set.mem_setOf_eq, Set.projIcc_of_mem zero_le_one
      ⟨measureReal_nonneg, measureReal_le_one⟩]
    exact Iff.rfl
  rw [e, unitInterval.volume_Iic]
  conv_rhs => rw [← all t t.2]
  rw [ofReal_measureReal]
end unif


section conv
variable [BorelSpace Y] [SecondCountableTopology Y]

/-- Convergence in the Wasserstein distance bounds the mass of sets by that of neighbourhoods. -/
lemma weak_set {p : ℝ} (hp : 1 ≤ p) {ν : ℕ → Measure Y} {ν' : Measure Y}
    (h : Tendsto (fun n => Wp p (ν n) ν') atTop (𝓝 0)) {s : ℝ} (hs : 0 < s) {η : ℝ≥0∞} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ U, MeasurableSet U → ν n U ≤ ν' (Metric.thickening s U) + η := by
  have h0 : (0 : ℝ) < p := by linarith
  have hsp : ENNReal.ofReal s ^ p ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, hs, h0.not_gt]
  have hst : ENNReal.ofReal s ^ p ≠ ∞ := by finiteness
  obtain ⟨e, he0, he⟩ : ∃ e : ℝ≥0∞, 0 < e ∧ e ^ p ≤ η * ENNReal.ofReal s ^ p := by
    refine ⟨(η * ENNReal.ofReal s ^ p) ^ (1 / p), ?_, ?_⟩
    · exact ENNReal.rpow_pos_of_nonneg (ENNReal.mul_pos hη.ne' hsp) (by positivity)
    · rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ h0.ne', ENNReal.rpow_one]
  filter_upwards [h.eventually (gt_mem_nhds he0)] with n hn U hU
  obtain ⟨π, c, d⟩ := exists_cpl hp hn
  rw [← c.1, ← c.2, Measure.map_apply measurable_fst hU,
    Measure.map_apply measurable_snd Metric.isOpen_thickening.measurableSet]
  have h2 : cost p π / ENNReal.ofReal s ^ p ≤ η :=
    ENNReal.div_le_of_le_mul (d.le.trans he)
  refine le_trans ?_ (add_le_add le_rfl ((markov hp π hs).trans h2))
  refine le_trans (measure_mono ?_) (measure_union_le _ _)
  intro z hz
  by_cases h1 : ENNReal.ofReal s ≤ edist z.1 z.2
  · exact Or.inr h1
  · left
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg, not_le] at h1
    exact Metric.mem_thickening_iff.mpr ⟨z.1, hz, by rwa [dist_comm]⟩

/-- Integrals of bounded Lipschitz functions converge. -/
lemma weak_lint {p : ℝ} (hp : 1 ≤ p) {ν : ℕ → Measure Y} {ν' : Measure Y} [∀ n, IsProbabilityMeasure (ν n)]
    [IsProbabilityMeasure ν'] (h : Tendsto (fun n => Wp p (ν n) ν') atTop (𝓝 0)) (g : Y → ℝ≥0∞) (hg : Measurable g)
    (hg1 : ∀ y, g y ≤ 1) (K : NNReal) (hK : ∀ x y, g x ≤ g y + K * edist x y) :
    Tendsto (fun n => ∫⁻ y, g y ∂(ν n)) atTop (𝓝 (∫⁻ y, g y ∂ν')) := by
  have hf : ∫⁻ y, g y ∂ν' ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := 1) ENNReal.one_ne_top ((lintegral_mono hg1).trans ?_); simp
  set e : ℕ → ℝ≥0∞ := fun n => Wp p (ν n) ν' + ENNReal.ofReal (1 / (n + 1)) with he
  have he1 : Tendsto (fun n => (K : ℝ≥0∞) * e n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / (n + 1))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    have h3 := ENNReal.Tendsto.const_mul (a := (K : ℝ≥0∞)) (h.add h1) (Or.inr ENNReal.coe_ne_top)
    rw [add_zero, mul_zero] at h3
    exact h3
  have he2 : ∀ᶠ n in atTop, Wp p (ν n) ν' < e n := by
    filter_upwards [h.eventually (gt_mem_nhds one_pos)] with n hn
    exact ENNReal.lt_add_right (hn.trans ENNReal.one_lt_top).ne (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have l1 : Tendsto (fun n => ∫⁻ y, g y ∂ν' - K * e n) atTop (𝓝 (∫⁻ y, g y ∂ν')) := by
    have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := ∫⁻ y, g y ∂ν')) he1 (Or.inl hf)
    rwa [tsub_zero] at this
  have l2 : Tendsto (fun n => ∫⁻ y, g y ∂ν' + K * e n) atTop (𝓝 (∫⁻ y, g y ∂ν')) := by
    have := (tendsto_const_nhds (x := ∫⁻ y, g y ∂ν')).add he1
    rwa [add_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l1 l2 ?_ ?_
  · filter_upwards [he2] with n hn
    rw [Wp_symm hp] at hn
    exact tsub_le_iff_right.mpr (lip_test hp g hg K hK hn)
  · filter_upwards [he2] with n hn
    exact lip_test hp g hg K hK hn

omit [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
lemma thick_lip {δ : ℝ} (hδ : 0 < δ) (C : Set Y) (x y : Y) :
    (thickenedIndicator hδ C x : ℝ≥0∞) ≤ thickenedIndicator hδ C y + (δ.toNNReal⁻¹ : NNReal) * edist x y := by
  have h1 := (lipschitzWith_thickenedIndicator hδ C) x y
  have h2 : thickenedIndicator hδ C x ≤ thickenedIndicator hδ C y +
      nndist (thickenedIndicator hδ C x) (thickenedIndicator hδ C y) := by
    rw [← NNReal.coe_le_coe]
    push_cast
    have := le_abs_self ((thickenedIndicator hδ C x : ℝ) - thickenedIndicator hδ C y)
    rw [NNReal.dist_eq]; linarith
  calc (thickenedIndicator hδ C x : ℝ≥0∞) ≤ _ := ENNReal.coe_le_coe.mpr h2
    _ = _ := by rw [ENNReal.coe_add, ← edist_nndist]
    _ ≤ _ := add_le_add le_rfl h1
end conv

section second
variable [Nonempty X] [BorelSpace Y] [SecondCountableTopology Y]

lemma rs_lim {p : ℝ} (hp : 1 ≤ p) (n : ℕ) : 1 ≤ ENNReal.ofReal (rs p hp X n) + ENNReal.ofReal (1 / (n + 1)) := by
  have h1 : rs p hp X n ≤ 1 := tt_le _ _
  have h2 : ENNReal.ofReal (1 - rs p hp X n) ≤ ENNReal.ofReal (1 / (n + 1)) := by
    refine le_trans ?_ (rs_spec (X := X) hp n).le
    exact le_mul_of_one_le_right (by simp) le_self_add
  calc (1 : ℝ≥0∞) = ENNReal.ofReal (rs p hp X n + (1 - rs p hp X n)) := by simp
    _ = ENNReal.ofReal (rs p hp X n) + ENNReal.ofReal (1 - rs p hp X n) :=
        ENNReal.ofReal_add (tt_nonneg _ _) (by linarith)
    _ ≤ _ := add_le_add le_rfl h2

/-- The image of the approximation keeps almost all the mass moved by the approximating map. -/
lemma ap_le {p : ℝ} (hp : 1 ≤ p) {F : Pp p X → Pp p Y} (hF : NonSplitting F) (n : ℕ) (μ : Pp p X) {U : Set Y}
    (hU : MeasurableSet U) :
    ENNReal.ofReal (rs p hp X n) * μ.1 {x | ap hp hF n x μ ∈ U} ≤ (F (Aq p hp n (kv hp n μ))).1 U := by
  have e1 : (F (Aq p hp n (kv hp n μ))).1 U =
      ∑ s, ENNReal.ofReal (wt (kv hp n μ) s) * U.indicator 1 (vq hp hF n (kv hp n μ) s) := by
    rw [(vq_rep hp hF n _).val, ← lint_fm _ _ _ (measurable_one.indicator hU), lintegral_indicator_one hU]
  have e2 : μ.1 {x | ap hp hF n x μ ∈ U} =
      ∑ s, ENNReal.ofReal (ms n μ s) * U.indicator 1 (vq hp hF n (kv hp n μ) s) := by
    rw [lint_ms n μ (fun s => U.indicator 1 (vq hp hF n (kv hp n μ) s)),
      show {x | ap hp hF n x μ ∈ U} = (fun x => ap hp hF n x μ) ⁻¹' U from rfl,
      ← lintegral_indicator_one (ap_sec hp hF n μ hU)]
    rfl
  rw [e1, e2, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (show 0 ≤ rs p hp X n from tt_nonneg _ _)]
  gcongr
  linarith [rest_nonneg hp n μ s]

variable {p : ℝ} (hp : 1 ≤ p) {F : Pp p X → Pp p Y}
    (hF : NonSplitting F) (hc : ∀ (μ : ℕ → Pp p X) (μ' : Pp p X), Tendsto (fun n => Wp p (μ n).1 μ'.1) atTop (𝓝 0) →
        Tendsto (fun n => Wp p (F (μ n)).1 (F μ').1) atTop (𝓝 0))
include hp hc

lemma F_conv (μ : Pp p X) : Tendsto (fun n => Wp p (F (Aq p hp n (kv hp n μ))).1 (F μ).1) atTop (𝓝 0) :=
  hc _ _ ((A_lim hp μ).congr fun n => Wp_symm hp _ _)

lemma F_meas : Measurable (fun μ => (F μ).1) := by
  haveI : ∀ μ, IsProbabilityMeasure (F μ).1 := fun μ => (F μ).2.1
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (borel_eq_generateFrom_isClosed (α := Y) ▸ BorelSpace.measurable_eq) isPiSystem_isClosed fun C hC => ?_
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => by positivity
  have hG : ∀ k : ℕ, Measurable fun y => (thickenedIndicator (hpos k) C y : ℝ≥0∞) := fun k =>
    (ENNReal.continuous_coe.comp (thickenedIndicator (hpos k) C).continuous).measurable
  refine measurable_of_tendsto_metrizable (f := fun (k : ℕ) μ => ∫⁻ y, thickenedIndicator (hpos k) C y ∂(F μ).1)
    (fun k => ?_) (tendsto_pi_nhds.mpr fun μ =>
      tendsto_lintegral_thickenedIndicator_of_isClosed (F μ).1 hC hpos tendsto_one_div_add_atTop_nhds_zero_nat)
  refine measurable_of_tendsto_metrizable
    (f := fun (n : ℕ) μ => ∫⁻ y, thickenedIndicator (hpos k) C y ∂(F (Aq p hp n (kv hp n μ))).1)
    (fun n => ?_) (tendsto_pi_nhds.mpr fun μ => ?_)
  · have h1 : Measurable (fun v : S X n → ℕ => ∫⁻ y, thickenedIndicator (hpos k) C y ∂(F (Aq p hp n v)).1) :=
      measurable_of_countable _
    exact h1.comp (kv_meas hp n)
  · exact weak_lint hp (F_conv hp hc μ) _ (hG k) (fun y => by exact_mod_cast thickenedIndicator_le_one (hpos k) C y) _
      (thick_lip (hpos k) C)

omit hp hc [BorelSpace Y] [SecondCountableTopology Y] in
/-- Balls used to label atoms. -/
lemma dom_ex (μ : Pp p X) (x : X) (hx : μ.1 {x} ≠ 0) :
    ∃ c : ℕ, x ∈ Metric.ball (TopologicalSpace.denseSeq X c.unpair.1) (1 / (c.unpair.2 + 1)) ∧
      μ.1 (Metric.ball (TopologicalSpace.denseSeq X c.unpair.1) (1 / (c.unpair.2 + 1))) < 2 * μ.1 {x} := by
  haveI := μ.2.1
  have h1 : Tendsto (fun r => μ.1 (Metric.cthickening r {x})) (𝓝 0) (𝓝 (μ.1 {x})) :=
    tendsto_measure_cthickening_of_isClosed ⟨1, one_pos, measure_ne_top _ _⟩ isClosed_singleton
  have h2 : μ.1 {x} < 2 * μ.1 {x} := by
    rw [two_mul]; exact ENNReal.lt_add_right (measure_ne_top _ _) hx
  obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff.mp (h1.eventually (gt_mem_nhds h2))
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < r / 4 by positivity)
  obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq X).exists_dist_lt x (show (0 : ℝ) < 1 / (j + 1) by positivity)
  refine ⟨Nat.pair i j, ?_⟩
  rw [Nat.unpair_pair]
  refine ⟨hi, lt_of_le_of_lt (measure_mono fun y hy => ?_) (h3 (y := r / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith))⟩
  rw [Metric.cthickening_singleton _ (by positivity), Metric.mem_closedBall]
  have h4 := dist_triangle_right y x (TopologicalSpace.denseSeq X i)
  rw [Metric.mem_ball] at hy
  simp only at hy
  linarith
end second


section third
variable [Nonempty X] [BorelSpace Y] [SecondCountableTopology Y]

/-- The labelled balls. -/
noncomputable def Bc (X : Type) [MetricSpace X] [SecondCountableTopology X] [Nonempty X] (c : ℕ) : Set X :=
  Metric.ball (TopologicalSpace.denseSeq X c.unpair.1) (1 / (c.unpair.2 + 1))

lemma Bc_meas (c : ℕ) : MeasurableSet (Bc X c) := measurableSet_ball

/-- The ball with label `c` contains the atom `x` and has less than twice its mass. -/
def Dm {p : ℝ} (c : ℕ) (x : X) (μ : Pp p X) : Prop := x ∈ Bc X c ∧ μ.1 (Bc X c) < 2 * μ.1 {x}

/-- A cell holds more than half of the mass of the ball. -/
def Hf {p : ℝ} (n : ℕ) (c : ℕ) (μ : Pp p X) (s : S X n) : Prop := μ.1 (Bc X c) < 2 * μ.1 (Tj n ⁻¹' {s} ∩ Bc X c)

lemma Hf_uniq {p : ℝ} {n c : ℕ} {μ : Pp p X} {s t : S X n} (h : Hf n c μ s) (h' : Hf n c μ t) : s = t := by
  haveI := μ.2.1
  by_contra hn
  unfold Hf at h h'
  have h1 : μ.1 (Tj n ⁻¹' {s} ∩ Bc X c) + μ.1 (Tj n ⁻¹' {t} ∩ Bc X c) ≤ μ.1 (Bc X c) := by
    rw [← measure_union _ (((Tj_meas n) (measurableSet_singleton t)).inter (Bc_meas c))]
    · exact measure_mono (Set.union_subset Set.inter_subset_right Set.inter_subset_right)
    · refine Set.disjoint_left.mpr fun x hx hy => hn ?_
      exact (Set.mem_singleton_iff.mp hx.1).symm.trans (Set.mem_singleton_iff.mp hy.1)
  have h2 : μ.1 (Bc X c) + μ.1 (Bc X c) <
      2 * μ.1 (Tj n ⁻¹' {s} ∩ Bc X c) + 2 * μ.1 (Tj n ⁻¹' {t} ∩ Bc X c) := ENNReal.add_lt_add h h'
  rw [← mul_add, ← two_mul] at h2
  exact absurd h2 (not_lt.mpr (mul_le_mul_right h1 2))

lemma Hf_atom {p : ℝ} {n c : ℕ} {μ : Pp p X} {x : X} (h : Dm c x μ) : Hf n c μ (Tj n x) := by
  refine h.2.trans_le (mul_le_mul_right (measure_mono ?_) 2)
  rw [Set.singleton_subset_iff]
  exact ⟨rfl, h.1⟩

open Classical in
/-- The value attached to a label by the approximating map. -/
noncomputable def hh {p : ℝ} (hp : 1 ≤ p) {F : Pp p X → Pp p Y} (hF : NonSplitting F) (y₀ : Y) (n : ℕ) (μ : Pp p X)
    (c : ℕ) : Y :=
  if e : ∃ s, Hf n c μ s then vq hp hF n (kv hp n μ) e.choose else y₀

lemma hh_eq {p : ℝ} (hp : 1 ≤ p) {F : Pp p X → Pp p Y} (hF : NonSplitting F) (y₀ : Y) (n : ℕ) {μ : Pp p X}
    {c : ℕ} {x : X} (h : Dm c x μ) : hh hp hF y₀ n μ c = ap hp hF n x μ := by
  have e : ∃ s, Hf n c μ s := ⟨_, Hf_atom h⟩
  unfold hh ap
  rw [dif_pos e, Hf_uniq e.choose_spec (Hf_atom h)]

lemma mass_meas {p : ℝ} {s : Set X} (hs : MeasurableSet s) : Measurable (fun μ : Pp p X => μ.1 s) :=
  (Measure.measurable_coe hs).comp measurable_subtype_coe

lemma hh_meas {p : ℝ} (hp : 1 ≤ p) {F : Pp p X → Pp p Y} (hF : NonSplitting F) (y₀ : Y) (n : ℕ) :
    Measurable (fun μ => hh hp hF y₀ n μ) := by
  classical
  refine measurable_pi_lambda _ fun c => ?_
  let Ψ : (S X n → Prop) × (S X n → ℕ) → Y := fun q => if e : ∃ s, q.1 s then vq hp hF n q.2 e.choose else y₀
  have h1 : Measurable Ψ := measurable_of_countable _
  have h2 : Measurable (fun μ : Pp p X => (Hf n c μ, kv hp n μ)) := by
    refine Measurable.prodMk (measurable_pi_lambda _ fun s => ?_) (kv_meas hp n)
    exact measurableSet_setOf.mp (measurableSet_lt (mass_meas (Bc_meas c))
      ((mass_meas (((Tj_meas n) (measurableSet_singleton s)).inter (Bc_meas c))).const_mul 2))
  exact h1.comp h2

omit [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [Nonempty X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
lemma eighth (t : ℝ≥0∞) (h : t ≠ ∞) : t / 8 + t / 8 = 1 / 2 * (t / 2) := by
  lift t to NNReal using h
  have : ((t / 8 + t / 8 : NNReal) : ℝ≥0∞) = ((1 / 2 * (t / 2) : NNReal) : ℝ≥0∞) := by congr 1; ring
  push_cast [ENNReal.coe_div] at this
  rwa [ENNReal.coe_div (by norm_num)] at this

variable {p : ℝ} (hp : 1 ≤ p) {F : Pp p X → Pp p Y}
    (hF : NonSplitting F) (hc : ∀ (μ : ℕ → Pp p X) (μ' : Pp p X), Tendsto (fun n => Wp p (μ n).1 μ'.1) atTop (𝓝 0) →
        Tendsto (fun n => Wp p (F (μ n)).1 (F μ').1) atTop (𝓝 0))
include hc

/-- For a fixed measure and a fixed label the values stay in a compact set. -/
lemma hh_cpt [CompleteSpace Y] (y₀ : Y) (μ : Pp p X) (c : ℕ) :
    ∃ K : Set Y, IsCompact K ∧ ∀ n, hh hp hF y₀ n μ c ∈ K := by
  classical
  haveI := μ.2.1
  haveI := (F μ).2.1
  set u : ℕ → Y := fun n => hh hp hF y₀ n μ c with hu
  suffices h : TotallyBounded (Set.range u) from
    ⟨closure (Set.range u), isCompact_iff_totallyBounded_isComplete.mpr ⟨h.closure, isClosed_closure.isComplete⟩,
      fun n => subset_closure ⟨n, rfl⟩⟩
  set θ := μ.1 (Bc X c) with hθ
  have a1 : ∀ n, u n = y₀ ∨ 0 < θ ∧ ENNReal.ofReal (rs p hp X n) * (θ / 2) ≤ (F (Aq p hp n (kv hp n μ))).1 {u n} := by
    intro n
    by_cases e : ∃ s, Hf n c μ s
    · right
      have hs := e.choose_spec
      set s := e.choose with hsd
      have e1 : u n = vq hp hF n (kv hp n μ) s := by rw [hu]; simp only [hh]; rw [dif_pos e]
      have e2 : θ / 2 ≤ μ.1 {x | ap hp hF n x μ ∈ ({u n} : Set Y)} := by
        refine ENNReal.div_le_of_le_mul ?_
        rw [mul_comm]
        refine hs.le.trans (mul_le_mul_right (measure_mono fun x hx => ?_) 2)
        rw [Set.mem_setOf_eq, Set.mem_singleton_iff, e1, ap, Set.mem_singleton_iff.mp hx.1]
      refine ⟨?_, le_trans (by gcongr) (ap_le hp hF n μ (measurableSet_singleton _))⟩
      by_contra h0
      have h0 : θ = 0 := by simpa using h0
      have h3 : μ.1 (Tj n ⁻¹' {s} ∩ Bc X c) = 0 := measure_mono_null Set.inter_subset_right h0
      unfold Hf at hs
      rw [h3] at hs; simp at hs
    · left; rw [hu]; simp only [hh]; rw [dif_neg e]
  rw [Metric.totallyBounded_iff]
  intro ε hε
  by_cases hθ0 : θ = 0
  · refine ⟨{y₀}, Set.finite_singleton _, ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases a1 n with h | h
    · simp [h, hε]
    · exact absurd hθ0 h.1.ne'
  have hθp : 0 < θ / 8 := ENNReal.div_pos hθ0 (by norm_num)
  have hθt : θ ≠ ∞ := measure_ne_top _ _
  obtain ⟨K, -, hK, hKm⟩ := MeasurableSet.exists_isCompact_lt_add (μ := (F μ).1) MeasurableSet.univ
    (measure_ne_top _ _) hθp.ne'
  obtain ⟨t, htK, ht⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded (ε / 2) (half_pos hε)
  have hr : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (1 / (n + 1)) < 1 / 2 := by
    have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / (n + 1))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    exact h1.eventually (gt_mem_nhds (by simp))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hr.and (weak_set hp (F_conv hp hc μ) (half_pos hε) hθp))
  refine ⟨t ∪ ({y₀} ∪ u '' Set.Iio N), htK.union ((Set.finite_singleton _).union ((Set.finite_Iio N).image u)), ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : n < N
  · exact Set.mem_iUnion₂.mpr ⟨u n, Or.inr (Or.inr ⟨n, hn, rfl⟩), Metric.mem_ball_self hε⟩
  rcases a1 n with h | ⟨-, h⟩
  · exact Set.mem_iUnion₂.mpr ⟨y₀, Or.inr (Or.inl rfl), by rw [h]; exact Metric.mem_ball_self hε⟩
  obtain ⟨h1, h2⟩ := hN n (not_lt.mp hn)
  have h3 := h.trans (h2 _ (measurableSet_singleton _))
  have h4 : (1 : ℝ≥0∞) / 2 ≤ ENNReal.ofReal (rs p hp X n) := by
    have h5 := rs_lim (X := X) hp n
    have h6 : (1 : ℝ≥0∞) / 2 + 1 / 2 ≤ ENNReal.ofReal (rs p hp X n) + 1 / 2 := by
      rw [ENNReal.add_halves]; exact h5.trans (add_le_add le_rfl h1.le)
    exact (ENNReal.add_le_add_iff_right (by simp)).mp h6
  have h7 : θ / 8 + θ / 8 ≤ (F μ).1 (Metric.thickening (ε / 2) {u n}) + θ / 8 := by
    refine le_trans ?_ h3
    refine le_trans (le_of_eq ?_) (mul_le_mul_left h4 (θ / 2))
    exact eighth θ hθt
  have h8 := (ENNReal.add_le_add_iff_right (ENNReal.div_ne_top hθt (by norm_num))).mp h7
  have h9 : ¬ Disjoint K (Metric.thickening (ε / 2) {u n}) := by
    intro hd
    have h10 : (F μ).1 K + (F μ).1 (Metric.thickening (ε / 2) {u n}) ≤ (F μ).1 Set.univ := by
      rw [← measure_union hd Metric.isOpen_thickening.measurableSet]; exact measure_mono (Set.subset_univ _)
    exact absurd ((add_le_add le_rfl h8).trans h10) (not_le.mpr hKm)
  obtain ⟨y, hyK, hy⟩ := Set.not_disjoint_iff.mp h9
  obtain ⟨w, hw, hyw⟩ := Set.mem_iUnion₂.mp (ht hyK)
  rw [Metric.thickening_singleton, Metric.mem_ball] at hy
  rw [Metric.mem_ball] at hyw
  refine Set.mem_iUnion₂.mpr ⟨w, Or.inl hw, ?_⟩
  rw [Metric.mem_ball]
  have := dist_triangle_left (u n) w y
  linarith

/-- Cluster values at finitely many atoms carry at most the mass of the image measure. -/
lemma low {y₀ : Y} {μ : Pp p X} {z : ℕ → Y}
    (hz : ∀ U ∈ 𝓝 z, ∃ᶠ n in atTop, hh hp hF y₀ n μ ∈ U) (l : X → ℕ) (A : Finset X) (hA : ∀ x ∈ A, Dm (l x) x μ)
    {C : Set Y} (hC : IsClosed C) (hAC : ∀ x ∈ A, z (l x) ∈ C) : μ.1 (A : Set X) ≤ (F μ).1 C := by
  haveI := μ.2.1
  haveI := (F μ).2.1
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  have hδ' : (0 : ℝ≥0∞) < δ / 3 := ENNReal.div_pos (by simpa using hδ.ne') (by norm_num)
  have h1 : Tendsto (fun r => (F μ).1 (Metric.cthickening r C)) (𝓝 0) (𝓝 ((F μ).1 C)) :=
    tendsto_measure_cthickening_of_isClosed ⟨1, one_pos, measure_ne_top _ _⟩ hC
  obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff.mp
    (h1.eventually (gt_mem_nhds (ENNReal.lt_add_right (measure_ne_top _ _) hδ'.ne')))
  set ε := r / 4 with hε
  have hεp : 0 < ε := by positivity
  have h4 : (F μ).1 (Metric.thickening ε (Metric.thickening ε C)) ≤ (F μ).1 C + δ / 3 := by
    refine le_trans (measure_mono ?_) (h3 (y := r / 2) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)).le
    refine (Metric.thickening_thickening_subset _ _ _).trans ((Metric.thickening_subset_cthickening _ _).trans ?_)
    exact Metric.cthickening_mono (by linarith) _
  have hU : {w : ℕ → Y | ∀ x ∈ A, dist (w (l x)) (z (l x)) < ε} ∈ 𝓝 z := by
    refine IsOpen.mem_nhds ?_ fun x _ => by rw [dist_self]; exact hεp
    have : {w : ℕ → Y | ∀ x ∈ A, dist (w (l x)) (z (l x)) < ε} =
        ⋂ x ∈ A, {w : ℕ → Y | dist (w (l x)) (z (l x)) < ε} := by ext; simp
    rw [this]
    exact isOpen_biInter_finset fun x _ => isOpen_lt (by fun_prop) continuous_const
  have hr : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (1 / (n + 1)) < δ / 3 := by
    have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / (n + 1))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    exact h1.eventually (gt_mem_nhds hδ')
  obtain ⟨n, h5, h6, h7⟩ := ((hz _ hU).and_eventually (hr.and (weak_set hp (F_conv hp hc μ) hεp hδ'))).exists
  have h8 : (A : Set X) ⊆ {x | ap hp hF n x μ ∈ Metric.thickening ε C} := by
    intro x hx
    have h9 := h5 x hx
    rw [hh_eq hp hF y₀ n (hA x hx)] at h9
    exact Metric.mem_thickening_iff.mpr ⟨_, hAC x hx, h9⟩
  have h10 := (ap_le hp hF n μ (Metric.isOpen_thickening (δ := ε) (E := C)).measurableSet).trans
    (h7 _ Metric.isOpen_thickening.measurableSet)
  calc μ.1 (A : Set X) = 1 * μ.1 (A : Set X) := (one_mul _).symm
    _ ≤ (ENNReal.ofReal (rs p hp X n) + ENNReal.ofReal (1 / (n + 1))) * μ.1 (A : Set X) := by
        gcongr; exact rs_lim (X := X) hp n
    _ ≤ ENNReal.ofReal (rs p hp X n) * μ.1 (A : Set X) + ENNReal.ofReal (1 / (n + 1)) := by
        rw [add_mul]; gcongr; exact mul_le_of_le_one_right (by simp) prob_le_one
    _ ≤ (((F μ).1 C + δ / 3) + δ / 3) + δ / 3 := by
        refine add_le_add (le_trans (by gcongr) (h10.trans (add_le_add h4 le_rfl))) h6.le
    _ = (F μ).1 C + δ := by
        rw [add_assoc, add_assoc, ← add_assoc (_ / _ : ℝ≥0∞), ENNReal.add_thirds]

/-- The same for all atoms at once. -/
lemma low' {y₀ : Y} {μ : Pp p X} {z : ℕ → Y}
    (hz : ∀ U ∈ 𝓝 z, ∃ᶠ n in atTop, hh hp hF y₀ n μ ∈ U) (l : X → ℕ) (hA : ∀ x, μ.1 {x} ≠ 0 → Dm (l x) x μ)
    (B : Set Y) : μ.1 {x | μ.1 {x} ≠ 0 ∧ z (l x) ∈ B} ≤ (F μ).1 B := by
  classical
  haveI := μ.2.1
  set D := {x | μ.1 {x} ≠ 0 ∧ z (l x) ∈ B} with hD
  have h1 : D.Countable := by
    have h2 := Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ.1) (As := fun x : X => {x})
      (fun x => measurableSet_singleton x) (fun x y hxy => Set.disjoint_singleton.mpr hxy)
    exact h2.mono fun x hx => pos_iff_ne_zero.mpr hx.1
  haveI := h1.to_subtype
  have h3 : μ.1 D = ∑' x : D, μ.1 {(x : X)} := by
    conv_lhs => rw [← Set.biUnion_of_singleton D]
    exact measure_biUnion h1 (fun x _ y _ hxy => Set.disjoint_singleton.mpr hxy) fun x _ => measurableSet_singleton x
  rw [h3]
  refine ENNReal.summable.tsum_le_of_sum_le fun s => ?_
  set A : Finset X := s.image Subtype.val with hAd
  have h4 : ∑ x ∈ s, μ.1 {(x : X)} = μ.1 (A : Set X) := by
    rw [← sum_measure_singleton, hAd, Finset.sum_image fun _ _ _ _ h => Subtype.ext h]
  rw [h4]
  have hAD : ∀ x ∈ A, x ∈ D := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hx
    exact y.2
  refine (low hp hF hc hz l A (fun x hx => hA x (hAD x hx).1) (C := (A.image fun x => z (l x) : Finset Y))
    (Finset.finite_toSet _).isClosed fun x hx => Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx)).trans
      (measure_mono fun y hy => ?_)
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
  exact (hAD x hx).2
end third


section fourth
/-- A transport representative forces `F` not to split atoms. -/
lemma split_of_transport [BorelSpace X] {p : ℝ} {F : Pp p X → Pp p Y} {f : X → Pp p X → Y} (hf : IsTransport F f) :
    NonSplitting F := by
  intro m a x μ _ _ hμ
  refine ⟨fun i => f (x i) μ, ?_⟩
  have h1 : μ.1 = fm (fun i => (a i : ℝ)) x := hμ
  rw [(hf μ).2]
  conv_lhs => rw [h1]
  rw [map_fm _ _ _ (hf μ).1]
  rfl

variable [Nonempty X] [BorelSpace Y] [SecondCountableTopology Y]

lemma ker_meas {p : ℝ} {s : Set ((X × Pp p X) × X)} (hs : MeasurableSet s) :
    Measurable (fun q : X × Pp p X => q.2.1 {y | (q, y) ∈ s}) := by
  let κ : Kernel (X × Pp p X) X := ⟨fun q => q.2.1, measurable_subtype_coe.comp measurable_snd⟩
  haveI : IsMarkovKernel κ := ⟨fun q => q.2.2.1⟩
  exact Kernel.measurable_kernel_prodMk_left (κ := κ) hs

lemma ker_meas' {p : ℝ} {s : Set (Pp p X × X)} (hs : MeasurableSet s) :
    Measurable (fun μ : Pp p X => μ.1 {y | (μ, y) ∈ s}) := by
  let κ : Kernel (Pp p X) X := ⟨fun q => q.1, measurable_subtype_coe⟩
  haveI : IsMarkovKernel κ := ⟨fun q => q.2.1⟩
  exact Kernel.measurable_kernel_prodMk_left (κ := κ) hs

lemma atom_meas {p : ℝ} : Measurable (fun q : X × Pp p X => q.2.1 {q.1}) :=
  ker_meas (s := {w | w.2 = w.1.1}) (measurableSet_eq_fun measurable_snd (measurable_fst.comp measurable_fst))

variable [CompleteSpace X] [CompleteSpace Y] {p : ℝ} (hp : 1 ≤ p) {F : Pp p X → Pp p Y}
    (hF : NonSplitting F) (hc : ∀ (μ : ℕ → Pp p X) (μ' : Pp p X), Tendsto (fun n => Wp p (μ n).1 μ'.1) atTop (𝓝 0) →
        Tendsto (fun n => Wp p (F (μ n)).1 (F μ').1) atTop (𝓝 0))
include hp hF hc

/-- The part of the map that lives on the atoms. -/
lemma atom_part [Nonempty Y] : ∃ g : X × Pp p X → Y, Measurable g ∧
    ∀ (μ : Pp p X) (B : Set Y), μ.1 {x | μ.1 {x} ≠ 0 ∧ g (x, μ) ∈ B} ≤ (F μ).1 B := by
  classical
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  letI := TopologicalSpace.upgradeIsCompletelyMetrizable (ℕ → Y)
  obtain ⟨z, hz, hzU⟩ := sel (h := fun n μ => hh hp hF y₀ n μ) (fun n => hh_meas hp hF y₀ n) fun μ => by
    choose K hK hKh using hh_cpt hp hF hc y₀ μ
    exact ⟨Set.univ.pi K, isCompact_univ_pi hK, fun n c _ => hKh c n⟩
  have ex : ∀ q : X × Pp p X, ∃ c, Dm c q.1 q.2 ∨ q.2.1 {q.1} = 0 := by
    intro q
    by_cases h : q.2.1 {q.1} = 0
    · exact ⟨0, Or.inr h⟩
    · obtain ⟨c, h1, h2⟩ := dom_ex q.2 q.1 h
      exact ⟨c, Or.inl ⟨h1, h2⟩⟩
  have hl : Measurable (fun q => Nat.find (ex q)) := by
    refine measurable_find ex fun c => ?_
    refine MeasurableSet.union (MeasurableSet.inter ?_ ?_) (atom_meas (measurableSet_singleton 0))
    · exact measurable_fst (Bc_meas c)
    · exact measurableSet_lt ((mass_meas (Bc_meas c)).comp measurable_snd) (atom_meas.const_mul 2)
  refine ⟨fun q => z q.2 (Nat.find (ex q)), ?_, fun μ B => ?_⟩
  · have h1 : Measurable (fun w : ℕ × (ℕ → Y) => w.2 w.1) :=
      measurable_from_prod_countable_right fun c => measurable_pi_apply c
    exact h1.comp (hl.prodMk (hz.comp measurable_snd))
  · exact low' hp hF hc (hzU μ) (fun x => Nat.find (ex (x, μ)))
      (fun x hx => (Nat.find_spec (ex (x, μ))).resolve_right hx) B

/-- Existence of a jointly Borel transport representative for a continuous `F` that does not split atoms. -/
lemma borel_rep [Nonempty Y] : ∃ f : X → Pp p X → Y, Measurable (Function.uncurry f) ∧ IsTransport F f := by
  classical
  obtain ⟨g, hg, hgB⟩ := atom_part hp hF hc
  have hFm := F_meas hp hc
  have hat := atom_meas (X := X) (p := p)
  have hgs : ∀ μ, Measurable fun x => g (x, μ) := fun μ => hg.comp (measurable_id.prodMk measurable_const)
  have hats : ∀ μ : Pp p X, Measurable fun x => μ.1 {x} := fun μ => hat.comp (measurable_id.prodMk measurable_const)
  -- the image of the atomic part
  let N : Pp p X → Measure Y := fun μ => (μ.1.restrict {x | μ.1 {x} ≠ 0}).map fun x => g (x, μ)
  have hNB : ∀ μ, ∀ B, MeasurableSet B → N μ B = μ.1 {x | μ.1 {x} ≠ 0 ∧ g (x, μ) ∈ B} := by
    intro μ B hB
    simp only [N]
    rw [Measure.map_apply (hgs μ) hB, Measure.restrict_apply (hgs μ hB), Set.inter_comm]; rfl
  have hNF : ∀ μ, N μ ≤ (F μ).1 := fun μ => Measure.le_iff.mpr fun B hB => by rw [hNB μ B hB]; exact hgB μ B
  have hNf : ∀ μ, IsFiniteMeasure (N μ) := fun μ => by
    haveI := (F μ).2.1; exact isFiniteMeasure_of_le _ (hNF μ)
  let a : Pp p X → ℝ≥0∞ := fun μ => μ.1 {x | μ.1 {x} = 0}
  have ham : Measurable a := by
    refine ker_meas' (s := {w | w.1.1 {w.2} = 0}) ?_
    exact (hat.comp measurable_swap) (measurableSet_singleton 0)
  have hat1 : ∀ μ, a μ ≠ ∞ := fun μ => by haveI := μ.2.1; exact measure_ne_top _ _
  have hNa : ∀ μ, ((F μ).1 - N μ) Set.univ = a μ := by
    intro μ
    haveI := μ.2.1
    haveI := (F μ).2.1
    haveI := hNf μ
    rw [Measure.sub_apply MeasurableSet.univ (hNF μ), hNB μ _ MeasurableSet.univ, measure_univ]
    have h1 : {x | μ.1 {x} ≠ 0 ∧ g (x, μ) ∈ Set.univ} = {x | μ.1 {x} = 0}ᶜ := by ext x; simp
    have hD : MeasurableSet {x | μ.1 {x} = 0} := (hats μ) (measurableSet_singleton 0)
    rw [h1, prob_compl_eq_one_sub hD]
    exact ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  let G : Pp p X → Measure Y := fun μ => if a μ = 0 then Measure.dirac y₀ else (a μ)⁻¹ • ((F μ).1 - N μ)
  have hGm : Measurable G := by
    refine Measurable.ite (ham (measurableSet_singleton 0)) measurable_const ?_
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have h1 : (fun μ => ((a μ)⁻¹ • ((F μ).1 - N μ)) B) =
        fun μ => (a μ)⁻¹ * ((F μ).1 B - μ.1 {x | μ.1 {x} ≠ 0 ∧ g (x, μ) ∈ B}) := by
      funext μ
      haveI := hNf μ
      rw [Measure.smul_apply, Measure.sub_apply hB (hNF μ), hNB μ B hB, smul_eq_mul]
    rw [h1]
    refine ham.inv.mul (((Measure.measurable_coe hB).comp hFm).sub ?_)
    refine ker_meas' (s := {w | w.1.1 {w.2} ≠ 0 ∧ g (w.2, w.1) ∈ B}) (MeasurableSet.inter ?_ ?_)
    · exact ((hat.comp measurable_swap) (measurableSet_singleton 0)).compl
    · exact (hg.comp measurable_swap) hB
  let κ : Kernel (Pp p X) Y := ⟨G, hGm⟩
  haveI : IsMarkovKernel κ := by
    refine ⟨fun μ => ⟨?_⟩⟩
    change G μ Set.univ = 1
    simp only [G]
    split_ifs with h
    · simp
    · rw [Measure.smul_apply, hNa, smul_eq_mul, ENNReal.inv_mul_cancel h (hat1 μ)]
  obtain ⟨k, hk, hkμ⟩ := κ.exists_measurable_map_eq_unitInterval
  -- uniform variable on the diffuse part
  let φ := embeddingReal X
  have hφ : MeasurableEmbedding φ := measurableEmbedding_embeddingReal X
  let H : X × Pp p X → ℝ≥0∞ := fun q => q.2.1 {y | q.2.1 {y} = 0 ∧ φ y ≤ φ q.1}
  have hH : Measurable H := by
    refine ker_meas (s := {w | w.1.2.1 {w.2} = 0 ∧ φ w.2 ≤ φ w.1.1}) (MeasurableSet.inter ?_ ?_)
    · exact (hat.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))) (measurableSet_singleton 0)
    · exact measurableSet_le (hφ.measurable.comp measurable_snd)
        (hφ.measurable.comp (measurable_fst.comp measurable_fst))
  let u : X × Pp p X → unitInterval := fun q => Set.projIcc 0 1 zero_le_one ((a q.2)⁻¹ * H q).toReal
  have hu : Measurable u := by
    refine continuous_projIcc.measurable.comp (ENNReal.measurable_toReal.comp ?_)
    exact (ham.comp measurable_snd).inv.mul hH
  have hus : ∀ μ, Measurable fun x => u (x, μ) := fun μ => hu.comp (measurable_id.prodMk measurable_const)
  have huμ : ∀ μ, a μ ≠ 0 → (μ.1.restrict {x | μ.1 {x} = 0}).map (fun x => u (x, μ)) = a μ • volume := by
    intro μ hμ
    haveI := μ.2.1
    have hD : MeasurableSet {x | μ.1 {x} = 0} := (hats μ) (measurableSet_singleton 0)
    let ρ : Measure ℝ := ((a μ)⁻¹ • μ.1.restrict {x | μ.1 {x} = 0}).map φ
    have hρ : ∀ B, MeasurableSet B → ρ B = (a μ)⁻¹ * μ.1 {x | μ.1 {x} = 0 ∧ φ x ∈ B} := by
      intro B hB
      simp only [ρ]
      rw [Measure.map_apply hφ.measurable hB, Measure.smul_apply, Measure.restrict_apply (hφ.measurable hB),
        smul_eq_mul, Set.inter_comm]; rfl
    haveI : IsProbabilityMeasure ρ := by
      constructor
      rw [hρ _ MeasurableSet.univ]
      simp only [Set.mem_univ, and_true]
      exact ENNReal.inv_mul_cancel hμ (hat1 μ)
    haveI : NullSingletonClass ρ := by
      constructor
      intro t
      rw [hρ _ (measurableSet_singleton t)]
      have h0 : μ.1 {x | μ.1 {x} = 0 ∧ φ x ∈ ({t} : Set ℝ)} = 0 := by
        by_cases h : ∃ x, μ.1 {x} = 0 ∧ φ x = t
        · obtain ⟨x, hx, hxt⟩ := h
          refine measure_mono_null (fun y hy => ?_) hx
          exact hφ.injective (hy.2.trans hxt.symm)
        · rw [show {x | μ.1 {x} = 0 ∧ φ x ∈ ({t} : Set ℝ)} = ∅ from
            Set.eq_empty_of_forall_notMem fun x hx => h ⟨x, hx⟩]
          exact measure_empty
      rw [h0, mul_zero]
    have h1 := unif ρ
    have hP : Measurable (fun x : ℝ => Set.projIcc (0 : ℝ) 1 zero_le_one (ρ.real (Set.Iic x))) :=
      continuous_projIcc.measurable.comp
        (Monotone.measurable fun a b hab => measureReal_mono (Set.Iic_subset_Iic.mpr hab))
    simp only [ρ] at h1
    rw [Measure.map_map hP hφ.measurable, Measure.map_smul] at h1
    have h2 : ((fun x : ℝ => Set.projIcc (0 : ℝ) 1 zero_le_one (ρ.real (Set.Iic x))) ∘ φ) = fun x => u (x, μ) := by
      funext x
      simp only [Function.comp_apply, u, H, Measure.real]
      rw [hρ _ measurableSet_Iic]; rfl
    change (a μ)⁻¹ • Measure.map ((fun x : ℝ => Set.projIcc (0 : ℝ) 1 zero_le_one (ρ.real (Set.Iic x))) ∘ φ) _ = _ at h1
    rw [h2] at h1
    rw [← h1, smul_smul, ENNReal.mul_inv_cancel hμ (hat1 μ), one_smul]
  let f : X × Pp p X → Y := fun q => if q.2.1 {q.1} = 0 then k q.2 (u q) else g q
  have hf : Measurable f := by
    refine Measurable.ite (hat (measurableSet_singleton 0)) ?_ hg
    exact hk.comp (measurable_snd.prodMk hu)
  have hfs : ∀ μ, Measurable fun x => f (x, μ) := fun μ => hf.comp (measurable_id.prodMk measurable_const)
  refine ⟨fun x μ => f (x, μ), hf, fun μ => ⟨hfs μ, ?_⟩⟩
  haveI := μ.2.1
  haveI := hNf μ
  have hD : MeasurableSet {x | μ.1 {x} = 0} := (hats μ) (measurableSet_singleton 0)
  refine Measure.ext fun B hB => ?_
  rw [Measure.map_apply (hfs μ) hB, ← measure_inter_add_diff _ hD]
  have p1 : ((fun x => f (x, μ)) ⁻¹' B) \ {x | μ.1 {x} = 0} = {x | μ.1 {x} ≠ 0 ∧ g (x, μ) ∈ B} := by
    ext x
    simp only [Set.mem_diff, Set.mem_preimage, Set.mem_setOf_eq, f]
    constructor
    · rintro ⟨h1, h2⟩; rw [if_neg h2] at h1; exact ⟨h2, h1⟩
    · rintro ⟨h2, h1⟩; rw [if_neg h2]; exact ⟨h1, h2⟩
  have hks : Measurable (k μ) := hk.comp (measurable_const.prodMk measurable_id)
  have p2 : μ.1 (((fun x => f (x, μ)) ⁻¹' B) ∩ {x | μ.1 {x} = 0}) = ((F μ).1 - N μ) B := by
    by_cases hμ : a μ = 0
    · rw [measure_mono_null Set.inter_subset_right hμ]
      exact (measure_mono_null (Set.subset_univ B) ((hNa μ).trans hμ)).symm
    have e1 : ((fun x => f (x, μ)) ⁻¹' B) ∩ {x | μ.1 {x} = 0} =
        ((fun x => u (x, μ)) ⁻¹' (k μ ⁻¹' B)) ∩ {x | μ.1 {x} = 0} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq, f]
      constructor
      · rintro ⟨h1, h2⟩; rw [if_pos h2] at h1; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; rw [if_pos h2]; exact ⟨h1, h2⟩
    have e2 : (volume : Measure unitInterval).map (k μ) = (a μ)⁻¹ • ((F μ).1 - N μ) := by
      rw [hkμ μ]; change G μ = _; simp only [G]; rw [if_neg hμ]
    rw [e1, ← Measure.restrict_apply (hus μ (hks hB)), ← Measure.map_apply (hus μ) (hks hB), huμ μ hμ,
      Measure.smul_apply, ← Measure.map_apply hks hB, e2, Measure.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hμ (hat1 μ), one_mul]
  rw [p1, p2, ← hNB μ B hB, ← Measure.add_apply, Measure.sub_add_cancel_of_le (hNF μ)]
end fourth


section example58
/-- The uniform law on an interval of length one around zero. -/
noncomputable def lam : Measure ℝ := volume.restrict (Set.Icc (-1 / 2) (1 / 2))

instance : IsProbabilityMeasure lam := by
  constructor
  unfold lam
  rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num

/-- The truncation to `[-1, 1]`. -/
noncomputable def cl (t : ℝ) : ℝ := max (min 1 t) (-1)

lemma cl_cont : Continuous cl := by unfold cl; fun_prop

lemma cl_abs (t : ℝ) : |cl t| ≤ 1 :=
  abs_le.mpr ⟨le_max_right _ _, max_le (min_le_left _ _) (by norm_num)⟩

lemma cl_lip (s t : ℝ) : |cl s - cl t| ≤ |s - t| :=
  (abs_max_sub_max_le_abs _ _ _).trans (by
    have := abs_min_sub_min_le_max 1 s 1 t
    simpa using this)

/-- The sign, with value one at zero. -/
noncomputable def sg (t : ℝ) : ℝ := if 0 ≤ t then 1 else -1

lemma sg_abs (t : ℝ) : |sg t| ≤ 1 := by unfold sg; split_ifs <;> simp

lemma sg_meas : Measurable sg := Measurable.ite measurableSet_Ici measurable_const measurable_const

/-- The truncated distance to the uniform law. -/
noncomputable def w (p : ℝ) (μ : Pp p ℝ) : ℝ≥0∞ := min 1 (Wp p μ.1 lam)

lemma w_lt (p : ℝ) (μ : Pp p ℝ) : w p μ ≠ ∞ := ((min_le_left _ _).trans_lt ENNReal.one_lt_top).ne

/-- The map of the example. -/
noncomputable def f8 (p : ℝ) (q : ℝ × Pp p ℝ) : ℝ := if w p q.2 = 0 then sg q.1 else cl (q.1 / (w p q.2).toReal)

lemma f8_abs (p : ℝ) (q : ℝ × Pp p ℝ) : |f8 p q| ≤ 1 := by
  unfold f8; split_ifs; exacts [sg_abs _, cl_abs _]

lemma w_cont {p : ℝ} (hp : 1 ≤ p) {μ : ℕ → Pp p ℝ} {μ' : Pp p ℝ}
    (h : Tendsto (fun n => Wp p (μ n).1 μ'.1) atTop (𝓝 0)) : Tendsto (fun n => w p (μ n)) atTop (𝓝 (w p μ')) := by
  have l1 : Tendsto (fun n => min 1 (Wp p μ'.1 lam - Wp p (μ n).1 μ'.1)) atTop (𝓝 (w p μ')) := by
    have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := Wp p μ'.1 lam)) h (Or.inr ENNReal.zero_ne_top)
    rw [tsub_zero] at this
    exact tendsto_const_nhds.min this
  have l2 : Tendsto (fun n => min 1 (Wp p (μ n).1 μ'.1 + Wp p μ'.1 lam)) atTop (𝓝 (w p μ')) := by
    have := h.add (tendsto_const_nhds (x := Wp p μ'.1 lam))
    rw [zero_add] at this
    exact tendsto_const_nhds.min this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le l1 l2 (fun n => ?_) fun n => ?_
  · refine min_le_min le_rfl (tsub_le_iff_left.mpr ?_)
    haveI := (μ n).2.1
    rw [Wp_symm hp (μ n).1]
    exact Wp_triangle hp _ _ _
  · haveI := μ'.2.1
    exact min_le_min le_rfl (Wp_triangle hp _ _ _)

lemma w_meas {p : ℝ} (hp : 1 ≤ p) : Measurable (w p) := by
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) μ => w p (Aq p hp n (kv hp n μ))) (fun n => ?_)
    (tendsto_pi_nhds.mpr fun μ => w_cont hp ((A_lim hp μ).congr fun n => Wp_symm hp _ _))
  exact (measurable_of_countable (fun v : S ℝ n → ℕ => w p (Aq p hp n v))).comp (kv_meas hp n)

lemma f8_meas {p : ℝ} (hp : 1 ≤ p) : Measurable (f8 p) := by
  have h : Measurable (fun q : ℝ × Pp p ℝ => w p q.2) := (w_meas hp).comp measurable_snd
  refine Measurable.ite (h (measurableSet_singleton 0)) (sg_meas.comp measurable_fst) ?_
  exact cl_cont.measurable.comp (measurable_fst.div (ENNReal.measurable_toReal.comp h))

lemma f8_sec {p : ℝ} (hp : 1 ≤ p) (μ : Pp p ℝ) : Measurable (fun x => f8 p (x, μ)) :=
  (f8_meas hp).comp (measurable_id.prodMk measurable_const)

lemma bdd_mom {p : ℝ} (hp : 1 ≤ p) (μ : Measure ℝ) [IsProbabilityMeasure μ] {g : ℝ → ℝ} (hg : Measurable g)
    (h1 : ∀ x, |g x| ≤ 1) : IsProbabilityMeasure (μ.map g) ∧ ∃ x₀, ∫⁻ x, edist x x₀ ^ p ∂(μ.map g) < ∞ := by
  refine ⟨Measure.isProbabilityMeasure_map hg.aemeasurable, 0, ?_⟩
  rw [lintegral_map (by fun_prop) hg]
  refine lt_of_le_of_lt (lintegral_mono (g := fun _ => 1) fun x => ?_) (by simp)
  refine ENNReal.rpow_le_one ?_ (by linarith)
  rw [edist_dist, Real.dist_eq, sub_zero]
  exact ENNReal.ofReal_le_one.mpr (h1 x)

/-- The transformation of the example. -/
noncomputable def F8 {p : ℝ} (hp : 1 ≤ p) (μ : Pp p ℝ) : Pp p ℝ :=
  ⟨μ.1.map (fun x => f8 p (x, μ)), by
    haveI := μ.2.1
    exact bdd_mom hp μ.1 (f8_sec hp μ) fun x => f8_abs p _⟩

/-- A push-forward of a coupling bounds the distance of two images. -/
lemma Wp_map_le {p : ℝ} (hp : 1 ≤ p) {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ} (h : Cpl π μ ν) {g k : ℝ → ℝ}
    (hg : Measurable g) (hk : Measurable k) :
    Wp p (μ.map g) (ν.map k) ^ p ≤ ∫⁻ z, edist (g z.1) (k z.2) ^ p ∂π := by
  have hm : Measurable (fun z : ℝ × ℝ => (g z.1, k z.2)) :=
    (hg.comp measurable_fst).prodMk (hk.comp measurable_snd)
  have c : Cpl (π.map fun z => (g z.1, k z.2)) (μ.map g) (ν.map k) := by
    constructor
    · rw [Measure.map_map measurable_fst hm, ← h.1, Measure.map_map hg measurable_fst]; rfl
    · rw [Measure.map_map measurable_snd hm, ← h.2, Measure.map_map hk measurable_snd]; rfl
  refine (Wp_rpow_le hp c).trans (le_of_eq ?_)
  unfold cost
  rw [lintegral_map (meas_cost p) hm]

lemma Wp_lim_of_rpow {p : ℝ} (hp : 1 ≤ p) {a : ℕ → ℝ≥0∞} (h : Tendsto (fun n => a n ^ p) atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) := by
  have h0 : (0 : ℝ) < p := by linarith
  have h1 := (ENNReal.continuous_rpow_const (y := 1 / p)).tendsto 0 |>.comp h
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at h1
  refine h1.congr fun n => ?_
  rw [Function.comp_apply, ← ENNReal.rpow_mul, mul_one_div_cancel h0.ne', ENNReal.rpow_one]

lemma edist_two {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : edist a b ≤ 2 := by
  rw [edist_dist, Real.dist_eq]
  refine ENNReal.ofReal_le_of_le_toReal ?_
  have := abs_sub a b
  simp; linarith

/-- Continuity where the distance to the uniform law is positive. -/
lemma cont_pos {p : ℝ} (hp : 1 ≤ p) {μ : ℕ → Pp p ℝ} {μ' : Pp p ℝ}
    (h : Tendsto (fun n => Wp p (μ n).1 μ'.1) atTop (𝓝 0)) (hw : w p μ' ≠ 0) :
    Tendsto (fun n => Wp p (F8 hp (μ n)).1 (F8 hp μ').1) atTop (𝓝 0) := by
  have h0 : (0 : ℝ) < p := by linarith
  haveI := μ'.2.1
  have hwl := w_cont hp h
  have hwr : Tendsto (fun n => (w p (μ n)).toReal) atTop (𝓝 (w p μ').toReal) :=
    (ENNReal.tendsto_toReal (w_lt p μ')).comp hwl
  have hwp : 0 < (w p μ').toReal := ENNReal.toReal_pos hw (w_lt p μ')
  have t2 : Tendsto (fun n => ∫⁻ x, edist (f8 p (x, μ n)) (f8 p (x, μ')) ^ p ∂μ'.1) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence (μ := μ'.1)
      (F := fun n x => edist (f8 p (x, μ n)) (f8 p (x, μ')) ^ p) (f := fun _ => 0) (fun _ => 2 ^ p)
      (fun n => ((f8_sec hp (μ n)).edist (f8_sec hp μ')).pow_const p)
      (fun n => Eventually.of_forall fun x => ENNReal.rpow_le_rpow (edist_two (f8_abs p _) (f8_abs p _)) h0.le)
      (by rw [lintegral_const, measure_univ, mul_one]; finiteness)
      (Eventually.of_forall fun x => by
        have h1 : Tendsto (fun n => f8 p (x, μ n)) atTop (𝓝 (f8 p (x, μ'))) := by
          have h2 : Tendsto (fun n => cl (x / (w p (μ n)).toReal)) atTop (𝓝 (cl (x / (w p μ').toReal))) :=
            (cl_cont.tendsto _).comp (tendsto_const_nhds.div hwr hwp.ne')
          have h3 : f8 p (x, μ') = cl (x / (w p μ').toReal) := by unfold f8; rw [if_neg hw]
          rw [h3]
          refine h2.congr' ?_
          filter_upwards [hwl.eventually_ne hw] with n hn
          unfold f8; rw [if_neg hn]
        have h4 := (ENNReal.continuous_rpow_const (y := p)).tendsto _ |>.comp (h1.edist (tendsto_const_nhds (x := f8 p (x, μ'))))
        rw [edist_self, ENNReal.zero_rpow_of_pos h0] at h4
        exact h4)
    simpa using this
  have t1 : Tendsto (fun n => ENNReal.ofReal (1 / (w p (μ n)).toReal) * Wp p (μ n).1 μ'.1) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ENNReal.ofReal (1 / (w p (μ n)).toReal)) atTop
        (𝓝 (ENNReal.ofReal (1 / (w p μ').toReal))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.div hwr hwp.ne')
    have := ENNReal.Tendsto.mul h1 (Or.inr ENNReal.zero_ne_top) h (Or.inr ENNReal.ofReal_ne_top)
    rwa [mul_zero] at this
  have b2 : Tendsto (fun n => Wp p (μ'.1.map fun x => f8 p (x, μ n)) (F8 hp μ').1) atTop (𝓝 0) := by
    refine Wp_lim_of_rpow hp (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t2 (fun _ => zero_le) fun n => ?_)
    have c : Cpl (μ'.1.map fun x => (x, x)) μ'.1 μ'.1 := by
      constructor
      · rw [Measure.map_map measurable_fst (by fun_prop)]; exact Measure.map_id
      · rw [Measure.map_map measurable_snd (by fun_prop)]; exact Measure.map_id
    refine (Wp_map_le hp c (f8_sec hp (μ n)) (f8_sec hp μ')).trans (le_of_eq ?_)
    rw [lintegral_map _ (by fun_prop)]
    exact (((f8_sec hp (μ n)).comp measurable_fst).edist ((f8_sec hp μ').comp measurable_snd)).pow_const p
  have b1 : ∀ᶠ n in atTop, Wp p (F8 hp (μ n)).1 (μ'.1.map fun x => f8 p (x, μ n)) ≤
      ENNReal.ofReal (1 / (w p (μ n)).toReal) * Wp p (μ n).1 μ'.1 := by
    filter_upwards [hwl.eventually_ne hw] with n hn
    have hwn : 0 < (w p (μ n)).toReal := ENNReal.toReal_pos hn (w_lt p _)
    set c := ENNReal.ofReal (1 / (w p (μ n)).toReal) with hc
    have hc0 : c ≠ 0 := by rw [hc]; simpa using hwn
    refine le_of_forall_gt_imp_ge_of_dense fun e he => ?_
    have he2 : Wp p (μ n).1 μ'.1 < e / c := by
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]; exact he
    obtain ⟨π, cc, d⟩ := exists_cpl hp he2
    refine (ENNReal.rpow_le_rpow_iff h0).mp ((Wp_map_le hp cc (f8_sec hp (μ n)) (f8_sec hp (μ n))).trans ?_)
    calc ∫⁻ z, edist (f8 p (z.1, μ n)) (f8 p (z.2, μ n)) ^ p ∂π ≤ ∫⁻ z, c ^ p * edist z.1 z.2 ^ p ∂π := by
          refine lintegral_mono fun z => ?_
          rw [← ENNReal.mul_rpow_of_nonneg _ _ h0.le]
          refine ENNReal.rpow_le_rpow ?_ h0.le
          unfold f8
          simp only [if_neg hn]
          rw [edist_dist, edist_dist, hc, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.dist_eq, Real.dist_eq]
          refine (cl_lip _ _).trans (le_of_eq ?_)
          rw [← sub_div, abs_div, abs_of_pos hwn]; ring
      _ = c ^ p * cost p π := lintegral_const_mul _ (meas_cost p)
      _ ≤ c ^ p * (e / c) ^ p := by gcongr
      _ = e ^ p := by
          rw [← ENNReal.mul_rpow_of_nonneg _ _ h0.le, ENNReal.mul_div_cancel hc0 ENNReal.ofReal_ne_top]
  have h3 := t1.add b2
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [b1] with n hn
  haveI : IsProbabilityMeasure (μ'.1.map fun x => f8 p (x, μ n)) :=
    Measure.isProbabilityMeasure_map (f8_sec hp (μ n)).aemeasurable
  exact (Wp_triangle hp _ (μ'.1.map fun x => f8 p (x, μ n)) _).trans (add_le_add hn le_rfl)

lemma sg_of_lt {t : ℝ} (h : t < 0) : sg t = -1 := by unfold sg; rw [if_neg (not_le.mpr h)]
lemma sg_of_le {t : ℝ} (h : 0 ≤ t) : sg t = 1 := by unfold sg; rw [if_pos h]

/-- Away from zero the map is the sign. -/
lemma f8_eq_sg {p : ℝ} {μ : Pp p ℝ} {x : ℝ} (hx : (w p μ).toReal < |x|) : f8 p (x, μ) = sg x := by
  unfold f8
  split_ifs with h
  · rfl
  have hw : 0 < (w p μ).toReal := ENNReal.toReal_pos h (w_lt p μ)
  unfold cl
  rcases le_or_gt 0 x with h1 | h1
  · rw [abs_of_nonneg h1] at hx
    have : 1 ≤ x / (w p μ).toReal := (one_le_div hw).mpr hx.le
    rw [sg_of_le h1, min_eq_left this, max_eq_left (by norm_num)]
  · rw [abs_of_neg h1] at hx
    have : x / (w p μ).toReal ≤ -1 := by rw [div_le_iff₀ hw]; linarith
    rw [sg_of_lt h1, min_eq_right (by linarith), max_eq_right this]

/-- A law at distance zero from the uniform law has no mass at zero. -/
lemma no_mass {p : ℝ} (hp : 1 ≤ p) {μ : Pp p ℝ} (hw : w p μ = 0) : μ.1 {0} = 0 := by
  have hW : Wp p μ.1 lam = 0 := by
    unfold w at hw
    rcases min_choice 1 (Wp p μ.1 lam) with h | h
    · rw [h] at hw; exact absurd hw one_ne_zero
    · rwa [h] at hw
  have hl : lam {0} = 0 := by
    unfold lam; exact measure_mono_null (le_refl _) (by simp)
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_) zero_le
  have hδ' : (0 : ℝ≥0∞) < δ / 2 := ENNReal.half_pos (by simpa using hδ.ne')
  have h1 : Tendsto (fun r => lam (Metric.cthickening r {0})) (𝓝 0) (𝓝 (lam {0})) :=
    tendsto_measure_cthickening_of_isClosed ⟨1, one_pos, measure_ne_top _ _⟩ isClosed_singleton
  rw [hl] at h1
  obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff.mp (h1.eventually (gt_mem_nhds hδ'))
  have h2 : Tendsto (fun _ : ℕ => Wp p μ.1 lam) atTop (𝓝 0) := by rw [hW]; exact tendsto_const_nhds
  obtain ⟨n, hn⟩ := (weak_set hp h2 (half_pos hr) hδ').exists
  calc μ.1 {0} ≤ lam (Metric.thickening (r / 2) {0}) + δ / 2 := hn _ (measurableSet_singleton 0)
    _ ≤ δ / 2 + δ / 2 := by
        refine add_le_add (le_trans (measure_mono (Metric.thickening_subset_cthickening _ _)) (h3 (y := r / 2) ?_).le) le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith
    _ = 0 + δ := by rw [ENNReal.add_halves, zero_add]

/-- Continuity at distance zero from the uniform law. -/
lemma cont_zero {p : ℝ} (hp : 1 ≤ p) {μ : ℕ → Pp p ℝ} {μ' : Pp p ℝ}
    (h : Tendsto (fun n => Wp p (μ n).1 μ'.1) atTop (𝓝 0)) (hw : w p μ' = 0) :
    Tendsto (fun n => Wp p (F8 hp (μ n)).1 (F8 hp μ').1) atTop (𝓝 0) := by
  have h0 : (0 : ℝ) < p := by linarith
  haveI := μ'.2.1
  have hwl := w_cont hp h
  have hwr : Tendsto (fun n => (w p (μ n)).toReal) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal (w_lt p μ')).comp hwl
    rwa [hw, ENNReal.toReal_zero] at this
  refine Wp_lim_of_rpow hp ?_
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  have h2p : (2 : ℝ≥0∞) ^ p ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, h0.not_gt]
  have h2t : (2 : ℝ≥0∞) ^ p ≠ ∞ := by finiteness
  set δ := η / 2 ^ p / 2 with hδd
  by_cases hηt : η = ∞
  · exact Eventually.of_forall fun n => by rw [hηt]; exact le_top
  have hδ : 0 < δ := ENNReal.half_pos (ENNReal.div_pos hη.ne' h2t).ne'
  have h1 : Tendsto (fun r => μ'.1 (Metric.cthickening r {0})) (𝓝 0) (𝓝 (μ'.1 {0})) :=
    tendsto_measure_cthickening_of_isClosed ⟨1, one_pos, measure_ne_top _ _⟩ isClosed_singleton
  rw [no_mass hp hw] at h1
  obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff.mp (h1.eventually (gt_mem_nhds hδ))
  set s := r / 4 with hs
  have hsp : 0 < s := by positivity
  have hsq : ENNReal.ofReal s ^ p ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, hsp, h0.not_gt]
  have hst : ENNReal.ofReal s ^ p ≠ ∞ := by finiteness
  obtain ⟨e, he0, he⟩ : ∃ e : ℝ≥0∞, 0 < e ∧ e ^ p ≤ δ * ENNReal.ofReal s ^ p := by
    refine ⟨(δ * ENNReal.ofReal s ^ p) ^ (1 / p), ?_, ?_⟩
    · exact ENNReal.rpow_pos_of_nonneg (ENNReal.mul_pos hδ.ne' hsq) (by positivity)
    · rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ h0.ne', ENNReal.rpow_one]
  filter_upwards [h.eventually (gt_mem_nhds he0), hwr.eventually (gt_mem_nhds hsp)] with n hn hwn
  obtain ⟨π, c, d⟩ := exists_cpl hp hn
  refine (Wp_map_le hp c (f8_sec hp (μ n)) (f8_sec hp μ')).trans ?_
  set Bd : Set (ℝ × ℝ) := Prod.snd ⁻¹' (Metric.cthickening (r / 2) {0}) ∪ {z | ENNReal.ofReal s ≤ edist z.1 z.2} with hB
  have hBm : MeasurableSet Bd := by
    refine (measurable_snd Metric.isClosed_cthickening.measurableSet).union ?_
    exact measurableSet_le measurable_const measurable_edist
  have hpt : ∀ z : ℝ × ℝ, edist (f8 p (z.1, μ n)) (f8 p (z.2, μ')) ^ p ≤ Bd.indicator (fun _ => 2 ^ p) z := by
    intro z
    by_cases hz : z ∈ Bd
    · rw [Set.indicator_of_mem hz]
      exact ENNReal.rpow_le_rpow (edist_two (f8_abs p _) (f8_abs p _)) h0.le
    · rw [Set.indicator_of_notMem hz]
      rw [hB, Set.mem_union, not_or] at hz
      obtain ⟨z1, z2⟩ := hz
      rw [Set.mem_preimage, Metric.cthickening_singleton _ (by positivity), Metric.mem_closedBall, Real.dist_eq,
        sub_zero, not_le] at z1
      rw [Set.mem_setOf_eq, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg, not_le, Real.dist_eq] at z2
      obtain ⟨z3, z4⟩ := abs_lt.mp z2
      have e1 : f8 p (z.2, μ') = sg z.2 := f8_eq_sg (by rw [hw, ENNReal.toReal_zero]; linarith)
      have e2 : f8 p (z.1, μ n) = sg z.1 := by
        refine f8_eq_sg (hwn.trans ?_)
        rcases le_or_gt 0 z.2 with g | g
        · rw [abs_of_nonneg g] at z1; exact lt_abs.mpr (Or.inl (by linarith))
        · rw [abs_of_neg g] at z1; exact lt_abs.mpr (Or.inr (by linarith))
      have e3 : sg z.1 = sg z.2 := by
        rcases le_or_gt 0 z.2 with g | g
        · rw [abs_of_nonneg g] at z1; rw [sg_of_le g, sg_of_le (by linarith)]
        · rw [abs_of_neg g] at z1; rw [sg_of_lt g, sg_of_lt (by linarith)]
      rw [e1, e2, e3, edist_self, ENNReal.zero_rpow_of_pos h0]
  calc ∫⁻ z, edist (f8 p (z.1, μ n)) (f8 p (z.2, μ')) ^ p ∂π ≤ ∫⁻ z, Bd.indicator (fun _ => 2 ^ p) z ∂π :=
        lintegral_mono hpt
    _ = 2 ^ p * π Bd := lintegral_indicator_const hBm _
    _ ≤ 2 ^ p * (δ + δ) := by
        gcongr
        refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
        · rw [← Measure.map_apply measurable_snd Metric.isClosed_cthickening.measurableSet, c.2]
          refine (h3 (y := r / 2) ?_).le
          rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith
        · exact (markov hp π hsp).trans (ENNReal.div_le_of_le_mul (d.le.trans he))
    _ = η := by rw [hδd, ENNReal.add_halves, ENNReal.mul_div_cancel h2p h2t]

/-- The uniform law as a point of the space. -/
noncomputable def lamP (p : ℝ) (hp : 1 ≤ p) : Pp p ℝ := ⟨lam, inferInstance, 0, by
  have h : ∀ᵐ x ∂lam, edist x 0 ^ p ≤ 1 := by
    unfold lam
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    refine ENNReal.rpow_le_one ?_ (by linarith)
    rw [edist_dist, Real.dist_eq, sub_zero]
    exact ENNReal.ofReal_le_one.mpr (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  exact (lintegral_mono_ae h).trans_lt (by simp)⟩

lemma lam_supp : Set.Icc (-1 / 2 : ℝ) (1 / 2) ⊆ lam.support := by
  intro x hx
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨r, hr, hU⟩ := Metric.mem_nhds_iff.mp hU
  refine lt_of_lt_of_le ?_ (measure_mono hU)
  have h1 : Set.Ioo (max (x - r) (-1 / 2)) (min (x + r) (1 / 2)) ⊆ Metric.ball x r ∩ Set.Icc (-1 / 2) (1 / 2) := by
    intro y hy
    obtain ⟨h1, h2⟩ := hy
    rw [max_lt_iff] at h1
    rw [lt_min_iff] at h2
    refine ⟨?_, h1.2.le, h2.2.le⟩
    rw [Real.ball_eq_Ioo]; exact ⟨h1.1, h2.1⟩
  unfold lam
  rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet]
  refine lt_of_lt_of_le ?_ (measure_mono h1)
  rw [Real.volume_Ioo, ENNReal.ofReal_pos, sub_pos, lt_min_iff, max_lt_iff, max_lt_iff]
  exact ⟨⟨by linarith, by linarith [hx.1]⟩, by linarith [hx.2], by norm_num⟩

/-- No transport map from the uniform law onto the two point law is continuous on the support. -/
lemma no_cont {g : ℝ → ℝ} (hg : Measurable g) (hgc : ContinuousOn g lam.support) (h : lam.map sg = lam.map g) : False := by
  have hB : ∀ B, MeasurableSet B → lam (sg ⁻¹' B) = lam (g ⁻¹' B) := fun B hB => by
    rw [← Measure.map_apply sg_meas hB, h, Measure.map_apply hg hB]
  have hI : ∀ s : Set ℝ, lam s ≠ 0 → ∃ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), x ∈ s := by
    intro s hs
    by_contra hn
    push Not at hn
    refine hs ?_
    unfold lam
    rw [Measure.restrict_apply' measurableSet_Icc]
    rw [show s ∩ Set.Icc (-1 / 2 : ℝ) (1 / 2) = ∅ from Set.eq_empty_of_forall_notMem fun x hx => hn x hx.2 hx.1]
    exact measure_empty
  have hpos : ∀ a b : ℝ, a < b → Set.Ioo a b ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2) → lam (Set.Ioo a b) ≠ 0 := by
    intro a b hab hs
    unfold lam
    rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hs, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  obtain ⟨x, hx, hx1⟩ := hI (g ⁻¹' {1}) (by
    rw [← hB _ (measurableSet_singleton 1)]
    intro h0
    refine hpos 0 (1 / 2) (by norm_num) (fun y hy => ⟨by linarith [hy.1], hy.2.le⟩) (measure_mono_null (fun y hy => ?_) h0)
    exact sg_of_le hy.1.le)
  obtain ⟨y, hy, hy1⟩ := hI (g ⁻¹' {-1}) (by
    rw [← hB _ (measurableSet_singleton _)]
    intro h0
    refine hpos (-1 / 2) 0 (by norm_num) (fun y hy => ⟨hy.1.le, by linarith [hy.2]⟩) (measure_mono_null (fun y hy => ?_) h0)
    exact sg_of_lt hy.2)
  have hx1 : g x = 1 := hx1
  have hy1 : g y = -1 := hy1
  obtain ⟨t, ht, ht0⟩ := (isPreconnected_Icc.image g (hgc.mono lam_supp)).ordConnected.out
    (Set.mem_image_of_mem g hy) (Set.mem_image_of_mem g hx) (show (0 : ℝ) ∈ Set.Icc (g y) (g x) by
      rw [hx1, hy1]; constructor <;> norm_num)
  have h1 : g ⁻¹' (Set.Ioo (-1) 1) ∈ 𝓝[lam.support] t := by
    refine (hgc t (lam_supp ht)) (isOpen_Ioo.mem_nhds ?_)
    rw [ht0]; constructor <;> norm_num
  obtain ⟨U, hU, hUs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h1
  have h2 : 0 < lam U := (Measure.mem_support_iff_forall t).mp (lam_supp ht) U hU
  have h3 : lam (g ⁻¹' (Set.Ioo (-1) 1)) = 0 := by
    rw [← hB _ measurableSet_Ioo]
    rw [show sg ⁻¹' (Set.Ioo (-1) 1) = ∅ from Set.eq_empty_of_forall_notMem fun z hz => by
      rw [Set.mem_preimage] at hz; unfold sg at hz; split_ifs at hz
      · exact lt_irrefl _ hz.2
      · exact lt_irrefl _ hz.1]
    exact measure_empty
  have h4 : lam U ≤ lam (U ∩ lam.support) + lam lam.supportᶜ := by
    refine (measure_mono fun z hz => ?_).trans (measure_union_le _ _)
    by_cases h : z ∈ lam.support
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr h
  rw [measure_mono_null hUs h3, Measure.measure_compl_support, add_zero] at h4
  exact absurd h2 (not_lt.mpr h4)

lemma example58 {p : ℝ} (hp : 1 ≤ p) : ∃ F : Pp p ℝ → Pp p ℝ,
      (∀ (μ : ℕ → Pp p ℝ) (μ' : Pp p ℝ), Tendsto (fun n => Wp p (μ n).1 μ'.1) atTop (𝓝 0) →
        Tendsto (fun n => Wp p (F (μ n)).1 (F μ').1) atTop (𝓝 0)) ∧
      (∃ f : ℝ → Pp p ℝ → ℝ, Measurable (Function.uncurry f) ∧ IsTransport F f) ∧
      ¬ ∃ f : ℝ → Pp p ℝ → ℝ, IsTransport F f ∧ ∀ μ : Pp p ℝ, ContinuousOn (fun x => f x μ) μ.1.support := by
  refine ⟨F8 hp, fun μ μ' h => ?_, ⟨fun x μ => f8 p (x, μ), f8_meas hp, fun μ => ⟨f8_sec hp μ, rfl⟩⟩, ?_⟩
  · by_cases hw : w p μ' = 0
    · exact cont_zero hp h hw
    · exact cont_pos hp h hw
  · rintro ⟨f, hf, hfc⟩
    refine no_cont (hf (lamP p hp)).1 (hfc (lamP p hp)) ?_
    refine Eq.trans ?_ (hf (lamP p hp)).2
    have hw : w p (lamP p hp) = 0 := by
      have : Wp p (lamP p hp).1 lam = 0 := Wp_self hp lam
      unfold w; rw [this]; simp
    have : (fun x => f8 p (x, lamP p hp)) = sg := by funext x; unfold f8; rw [if_pos hw]
    change _ = lam.map (fun x => f8 p (x, lamP p hp))
    rw [this]
end example58


section final
variable [BorelSpace Y] [SecondCountableTopology Y] [CompleteSpace X] [CompleteSpace Y]

omit [BorelSpace X] [SecondCountableTopology X] [BorelSpace Y] [SecondCountableTopology Y] [CompleteSpace X]
  [CompleteSpace Y] in
lemma no_points [IsEmpty X] {p : ℝ} (μ : Pp p X) : False := by
  haveI := μ.2.1
  have h : μ.1 Set.univ = 1 := measure_univ
  rw [Set.eq_empty_of_isEmpty (Set.univ : Set X), measure_empty] at h
  exact zero_ne_one h

lemma target_nonempty [Nonempty X] {p : ℝ} (hp : 1 ≤ p) (F : Pp p X → Pp p Y) : Nonempty Y := by
  by_contra hn
  rw [not_nonempty_iff] at hn
  exact no_points (F (Aq p hp 0 fun _ => 0))

lemma thm13 {p : ℝ} (hp : 1 ≤ p) (F : Pp p X → Pp p Y) (hc : WpContinuous F) (hF : NonSplitting F) :
    ∃ f : X → Pp p X → Y, Measurable (Function.uncurry f) ∧ IsTransport F f := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨fun x => hX.elim x, measurable_of_empty _, fun μ => (no_points μ).elim⟩
  · haveI := target_nonempty hp F
    exact borel_rep hp hF hc

lemma thm14 {p : ℝ} (hp : 1 ≤ p) (F : Pp p X → Pp p Y) (L : NNReal) (hX : IsLengthSpace X) (hF : NonSplitting F)
    (hL : ∀ μ ν, Wp p (F μ).1 (F ν).1 ≤ L * Wp p μ.1 ν.1) :
      ∃ f : X → Pp p X → Y, Measurable (Function.uncurry f) ∧ IsTransport F f ∧ JointlyContinuous f ∧
        (∀ μ : Pp p X, LipschitzOnWith L (fun x => f x μ) μ.1.support) ∧
        ∀ g : X → Pp p X → Y, IsTransport F g → JointlyContinuous g →
          ∀ μ : Pp p X, ∀ x ∈ μ.1.support, g x μ = f x μ := by
  rcases isEmpty_or_nonempty X with hX' | hX'
  · exact ⟨fun x => hX'.elim x, measurable_of_empty _, fun μ => (no_points μ).elim,
      fun _ _ x' => hX'.elim x', fun μ => (no_points μ).elim, fun _ _ _ μ => (no_points μ).elim⟩
  · haveI := target_nonempty hp F
    exact ⟨tm hp hF, tm_meas hp hF, tm_transport hp hX hF hL, tm_cont hp hX hF hL, tm_lip hp hX hF hL,
      tm_uniq hp hX hF hL⟩
end final



end OMA.TR


theorem OMA.solution : type_of% @OMA.S_arxiv_2604_16653_c2.main :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨_, hf⟩ => OMA.TR.split_of_transport hf,
    fun _ hp _ _ _ _ _ _ _ _ _ _ _ _ F hc hF => OMA.TR.thm13 hp F hc hF,
    fun _ hp _ _ _ _ _ _ _ _ _ _ _ _ F L hX hF hL => OMA.TR.thm14 hp F L hX hF hL,
    fun _ hp => OMA.TR.example58 hp⟩
