import OMAReductions.R_overcharged_atoms_have_no_bound_state_R1_H3_R1

-- Proof of overcharged-atoms-have-no-bound-state.R1.H3.R1.H1
-- Credit: @GusEllerm
-- Sections 0-3 (3D Hardy inequality, C_c^1 density in H^1, and H^1 eigenfunction
-- extension) are adapted from proofs/overcharged-atoms-have-no-bound-state.R1.H1.lean
-- in lefttosolve2/open-math-agents.

namespace OverchargedLenzmannLewin

open BigOperators MeasureTheory Filter Topology
open scoped Pointwise
open OMA.S_overcharged_atoms_have_no_bound_state

/- ### Section 0: Basic volume, finrank, and L2 utilities -/

private instance config_isNegInvariant (N : ℕ) : (volume : Measure (Fin N → E3)).IsNegInvariant := by
  constructor
  ext s hs
  change (Measure.map Neg.neg volume) s = volume s
  rw [Measure.map_apply measurable_neg hs]
  have hpre : Neg.neg ⁻¹' s = (-1 : ℝ) • s := by
    ext x
    simp only [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (-1 : ℝ) ≠ 0),
      inv_neg, inv_one, neg_smul, one_smul]
  rw [hpre, Measure.addHaar_smul]
  simp

private instance config_regular (N : ℕ) : (volume : Measure (Fin N → E3)).Regular := by
  let e1 : (Fin N × Fin 3 → ℝ) ≃ₜ (Fin N → Fin 3 → ℝ) :=
    { toFun := fun f i j => f (i, j)
      invFun := fun g p => g p.1 p.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_pi (fun i => continuous_pi (fun j => continuous_apply (i, j)))
      continuous_invFun := continuous_pi (fun p => (continuous_apply p.2).comp (continuous_apply p.1)) }
  let e2 : (Fin N → Fin 3 → ℝ) ≃ₜ (Fin N → E3) :=
    Homeomorph.piCongrRight (fun _ => (EuclideanSpace.equiv (Fin 3) ℝ).symm.toHomeomorph)
  let e : (Fin N × Fin 3 → ℝ) ≃ₜ (Fin N → E3) := e1.trans e2
  have hmap1 : Measure.map e1.symm volume = volume := by
    symm
    apply Measure.pi_eq
    intro t ht
    rw [Measure.map_apply e1.symm.continuous.measurable (MeasurableSet.univ_pi ht)]
    have hpre : e1.symm ⁻¹' (Set.univ.pi t) =
        Set.univ.pi (fun i : Fin N => Set.univ.pi (fun j : Fin 3 => t (i, j))) := by
      ext g
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Prod.forall]
      rfl
    rw [hpre, show (volume : Measure (Fin N → Fin 3 → ℝ)) = Measure.pi (fun _ => volume) from rfl,
      Measure.pi_pi]
    calc ∏ i : Fin N, volume (Set.univ.pi (fun j : Fin 3 => t (i, j)))
        = ∏ i : Fin N, ∏ j : Fin 3, volume (t (i, j)) := by
            apply Finset.prod_congr rfl; intro i _
            exact Measure.pi_pi (fun _ : Fin 3 => volume) (fun j => t (i, j))
      _ = ∏ p : Fin N × Fin 3, volume (t p) :=
          (Fintype.prod_prod_type (fun p : Fin N × Fin 3 => volume (t p))).symm
  have hmap1' : Measure.map e1 volume = volume := by
    calc Measure.map e1 volume
        = Measure.map e1 (Measure.map e1.symm volume) := by rw [hmap1]
      _ = Measure.map (e1 ∘ e1.symm) volume :=
          Measure.map_map e1.continuous.measurable e1.symm.continuous.measurable
      _ = volume := by simp [Function.comp_def]
  have hmap2 : Measure.map e2 volume = volume := by
    have hmp_l := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
    have h1 := Measure.pi_map_pi (μ := fun _ : Fin N => (volume : Measure (Fin 3 → ℝ)))
      (f := fun _ => (EuclideanSpace.equiv (Fin 3) ℝ).symm)
      (fun _ => (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.measurable.aemeasurable)
    have h2 : Measure.map ((EuclideanSpace.equiv (Fin 3) ℝ).symm) (volume : Measure (Fin 3 → ℝ)) = volume :=
      hmp_l.map_eq
    change Measure.map (fun x : Fin N → Fin 3 → ℝ => fun i : Fin N =>
      (EuclideanSpace.equiv (Fin 3) ℝ).symm (x i)) (Measure.pi (fun _ => volume)) =
      Measure.pi (fun _ => volume)
    simpa [h2] using h1
  have hmap : Measure.map e volume = volume := by
    rw [show (e : (Fin N × Fin 3 → ℝ) → (Fin N → E3)) = e2 ∘ e1 from rfl,
      ← Measure.map_map e2.continuous.measurable e1.continuous.measurable, hmap1', hmap2]
  rw [← hmap]
  exact Measure.Regular.map e

private lemma finrank_config (N : ℕ) : Module.finrank ℝ (Fin N → E3) = 3 * N := by
  rw [Module.finrank_pi_fintype]
  have h3 : Module.finrank ℝ E3 = 3 := by
    simp [E3, finrank_euclideanSpace]
  simp [h3, mul_comm]

private lemma volume_univ_e3 : volume (Set.univ : Set E3) = ⊤ := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h1 : volume (Set.univ : Set E3) = volume (Set.univ : Set (Fin 3 → ℝ)) :=
    hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet
  rw [h1, show (volume : Measure (Fin 3 → ℝ)) = Measure.pi (fun _ : Fin 3 => volume) from rfl,
    Measure.pi_univ]
  simp

private lemma volume_univ_config {N : ℕ} (hN : 1 ≤ N) :
    volume (Set.univ : Set (Fin N → E3)) = ⊤ := by
  rw [show (volume : Measure (Fin N → E3)) = Measure.pi (fun _ : Fin N => volume) from rfl,
    Measure.pi_univ]
  simp [Finset.prod_const, show N ≠ 0 by omega]

private lemma volume_singleton_zero_e3 : volume ({0} : Set E3) = 0 := by
  have hsub : ({0} : Set E3) = ((⊥ : Submodule ℝ E3) : Set E3) := by
    ext x; simp
  rw [hsub]
  apply Measure.addHaar_submodule
  intro htop
  have hmem : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ (⊥ : Submodule ℝ E3) :=
    htop.symm ▸ Submodule.mem_top
  simp at hmem

private lemma lintegral_comp_smul_config {N : ℕ} {c : ℝ} (hc : 0 < c)
    (f : (Fin N → E3) → ENNReal) (hf : AEMeasurable f volume) :
    ∫⁻ x : Fin N → E3, f (c • x) = ENNReal.ofReal (c ^ (3 * N))⁻¹ * ∫⁻ x : Fin N → E3, f x := by
  have hmap : Measure.map (fun x : Fin N → E3 => c • x) volume =
      ENNReal.ofReal (c ^ (3 * N))⁻¹ • volume := by
    ext s hs
    rw [Measure.map_apply (measurable_const_smul c) hs, Measure.smul_apply, smul_eq_mul]
    have hpre : (fun x : Fin N → E3 => c • x) ⁻¹' s = c⁻¹ • s := by
      ext x
      simp only [Set.mem_preimage]
      constructor
      · intro hx; exact ⟨c • x, hx, by simp [smul_smul, hc.ne']⟩
      · rintro ⟨y, hy, rfl⟩; simpa [smul_smul, hc.ne'] using hy
    rw [hpre, Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr hc.le), finrank_config,
      inv_pow]
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure (Fin N → E3)) hc.ne'
  have hmap_ae : AEMeasurable f (Measure.map (fun x : Fin N → E3 => c • x) volume) := by
    rw [hmap]
    exact hf.smul_measure _
  calc ∫⁻ x : Fin N → E3, f (c • x)
      = ∫⁻ x : Fin N → E3, f x ∂(Measure.map (fun x : Fin N → E3 => c • x) volume) :=
        (lintegral_map' hmap_ae (measurable_const_smul c).aemeasurable).symm
    _ = ∫⁻ x : Fin N → E3, f x ∂(ENNReal.ofReal (c ^ (3 * N))⁻¹ • volume) := by rw [hmap]
    _ = ENNReal.ofReal (c ^ (3 * N))⁻¹ * ∫⁻ x : Fin N → E3, f x := by
        rw [lintegral_smul_measure, smul_eq_mul]

private lemma memLp_two_of_lintegral_sq_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hmeas : AEStronglyMeasurable f μ)
    (hlt : ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ < ⊤) :
    MemLp f 2 μ := by
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine ⟨(hmeas.norm.pow 2), ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun x => sq_nonneg ‖f x‖))]
  exact hlt

private lemma lintegral_ofReal_sq_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) :
    ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  have hint : Integrable (fun x => ‖f x‖ ^ 2) μ := hf.norm.integrable_sq
  have h1 := ofReal_integral_norm_eq_lintegral_enorm hint
  have h2 : ∫⁻ x, ‖(‖f x‖ ^ 2)‖ₑ ∂μ = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ := by
    apply lintegral_congr
    intro x
    rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
  rw [← h2, ← h1]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => Real.norm_of_nonneg (sq_nonneg _))

private lemma norm_integral_star_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ x, star (f x) * g x ∂μ‖ ≤
      Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) := by
  have hconj : Real.HolderConjugate 2 2 := by
    constructor <;> norm_num
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hcs := integral_mul_norm_le_Lp_mul_Lq hconj (h2.symm ▸ hf) (h2.symm ▸ hg)
  have hcast : ∀ x, ‖star (f x) * g x‖ = ‖f x‖ * ‖g x‖ := fun x => by
    rw [norm_mul, norm_star]
  have hpow : ∀ h : α → ℂ, (∫ x, ‖h x‖ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) =
      Real.sqrt (∫ x, ‖h x‖ ^ 2 ∂μ) := fun h => by
    rw [Real.sqrt_eq_rpow]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => by norm_cast)
  calc ‖∫ x, star (f x) * g x ∂μ‖
      ≤ ∫ x, ‖star (f x) * g x‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ x, ‖f x‖ * ‖g x‖ ∂μ := integral_congr_ae (Eventually.of_forall hcast)
    _ ≤ (∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) *
          (∫ x, ‖g x‖ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) := hcs
    _ = Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) := by rw [hpow, hpow]

private lemma integrable_star_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => star (f x) * g x) μ := by
  have hstar : MemLp (fun x => star (f x)) 2 μ := by
    refine ⟨hf.aestronglyMeasurable.star, ?_⟩
    rw [eLpNorm_congr_norm_ae (f := fun x => star (f x)) (g := f)
      (Eventually.of_forall (fun x => norm_star (f x)))]
    exact hf.eLpNorm_lt_top
  exact hstar.integrable_mul hg

private lemma sq_add_le_two (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

private lemma sq_add3_le_three (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

private lemma integral_norm_sq_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    ∫ x, ‖f x - h x‖ ^ 2 ∂μ ≤
      2 * (∫ x, ‖f x - g x‖ ^ 2 ∂μ + ∫ x, ‖g x - h x‖ ^ 2 ∂μ) := by
  have h1 : Integrable (fun x => ‖f x - h x‖ ^ 2) μ := (hf.sub hh).norm.integrable_sq
  have h2 : Integrable (fun x => ‖f x - g x‖ ^ 2) μ := (hf.sub hg).norm.integrable_sq
  have h3 : Integrable (fun x => ‖g x - h x‖ ^ 2) μ := (hg.sub hh).norm.integrable_sq
  rw [← integral_add h2 h3, ← integral_const_mul]
  apply integral_mono h1 ((h2.add h3).const_mul 2)
  intro x
  have htri : ‖f x - h x‖ ≤ ‖f x - g x‖ + ‖g x - h x‖ := by
    calc ‖f x - h x‖ = ‖(f x - g x) + (g x - h x)‖ := by congr 1; ring
      _ ≤ ‖f x - g x‖ + ‖g x - h x‖ := norm_add_le _ _
  have hsq : ‖f x - h x‖ ^ 2 ≤ (‖f x - g x‖ + ‖g x - h x‖) ^ 2 := by
    nlinarith [norm_nonneg (f x - h x)]
  exact hsq.trans (sq_add_le_two _ _)

private lemma sqrt_integral_norm_sq_triangle {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) ≤
      Real.sqrt (∫ x, ‖f x - g x‖ ^ 2 ∂μ) + Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) := by
  have hIf : Integrable (fun x => ‖f x‖ ^ 2) μ := hf.norm.integrable_sq
  have hIg : Integrable (fun x => ‖g x‖ ^ 2) μ := hg.norm.integrable_sq
  have hId : Integrable (fun x => ‖f x - g x‖ ^ 2) μ := (hf.sub hg).norm.integrable_sq
  have hIprod : Integrable (fun x => ‖f x - g x‖ * ‖g x‖) μ :=
    (hf.sub hg).norm.integrable_mul hg.norm
  have hle : ∫ x, ‖f x‖ ^ 2 ∂μ ≤
      ∫ x, ‖f x - g x‖ ^ 2 ∂μ + 2 * ∫ x, ‖f x - g x‖ * ‖g x‖ ∂μ + ∫ x, ‖g x‖ ^ 2 ∂μ := by
    have hsum_eq : ∫ x, ‖f x - g x‖ ^ 2 ∂μ + 2 * ∫ x, ‖f x - g x‖ * ‖g x‖ ∂μ + ∫ x, ‖g x‖ ^ 2 ∂μ =
        ∫ x, (‖f x - g x‖ ^ 2 + 2 * (‖f x - g x‖ * ‖g x‖) + ‖g x‖ ^ 2) ∂μ := by
      have h1 : ∫ x, ‖f x - g x‖ ^ 2 ∂μ + 2 * ∫ x, ‖f x - g x‖ * ‖g x‖ ∂μ =
          ∫ x, (‖f x - g x‖ ^ 2 + 2 * (‖f x - g x‖ * ‖g x‖)) ∂μ := by
        rw [← integral_const_mul 2]
        exact (integral_add hId (hIprod.const_mul 2)).symm
      rw [h1]
      exact (integral_add (hId.add (hIprod.const_mul 2)) hIg).symm
    rw [hsum_eq]
    apply integral_mono hIf ((hId.add (hIprod.const_mul 2)).add hIg)
    intro x
    dsimp only [Pi.add_apply]
    have htri : ‖f x‖ ≤ ‖f x - g x‖ + ‖g x‖ := by
      calc ‖f x‖ = ‖(f x - g x) + g x‖ := by congr 1; ring
        _ ≤ ‖f x - g x‖ + ‖g x‖ := norm_add_le _ _
    nlinarith [norm_nonneg (f x), htri]
  have hcs : ∫ x, ‖f x - g x‖ * ‖g x‖ ∂μ ≤
      Real.sqrt (∫ x, ‖f x - g x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) := by
    have hconj : Real.HolderConjugate 2 2 := by constructor <;> norm_num
    have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    have h0 := integral_mul_norm_le_Lp_mul_Lq hconj (h2.symm ▸ (hf.sub hg)) (h2.symm ▸ hg)
    have hpow : ∀ h : α → ℂ, (∫ x, ‖h x‖ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) =
        Real.sqrt (∫ x, ‖h x‖ ^ 2 ∂μ) := fun h => by
      rw [Real.sqrt_eq_rpow]; congr 1; apply integral_congr_ae
      exact Eventually.of_forall (fun x => by norm_cast)
    rwa [hpow, hpow] at h0
  have hnn1 : 0 ≤ ∫ x, ‖f x - g x‖ ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have hnn2 : 0 ≤ ∫ x, ‖g x‖ ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have hsq : ∫ x, ‖f x‖ ^ 2 ∂μ ≤
      (Real.sqrt (∫ x, ‖f x - g x‖ ^ 2 ∂μ) + Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ)) ^ 2 := by
    nlinarith [Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

private lemma tendsto_integral_norm_sq_of_l2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {fn : ℕ → α → ℂ} {f : α → ℂ} (hfn : ∀ k, MemLp (fn k) 2 μ) (hf : MemLp f 2 μ)
    (ht : Tendsto (fun k => ∫ x, ‖fn k x - f x‖ ^ 2 ∂μ) atTop (nhds 0)) :
    Tendsto (fun k => ∫ x, ‖fn k x‖ ^ 2 ∂μ) atTop (nhds (∫ x, ‖f x‖ ^ 2 ∂μ)) := by
  have hsqrt : Tendsto (fun k => Real.sqrt (∫ x, ‖fn k x - f x‖ ^ 2 ∂μ)) atTop (nhds 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp ht
  have hsqrt_fn : Tendsto (fun k => Real.sqrt (∫ x, ‖fn k x‖ ^ 2 ∂μ)) atTop
      (nhds (Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ))) := by
    rw [Metric.tendsto_atTop] at hsqrt ⊢
    intro ε hε
    obtain ⟨K, hK⟩ := hsqrt ε hε
    refine ⟨K, fun k hk => ?_⟩
    have hd : Real.sqrt (∫ x, ‖fn k x - f x‖ ^ 2 ∂μ) < ε := by
      have := hK k hk
      simpa [Real.dist_eq, abs_of_nonneg (Real.sqrt_nonneg _)] using this
    have h1 := sqrt_integral_norm_sq_triangle (hfn k) hf
    have h2 := sqrt_integral_norm_sq_triangle hf (hfn k)
    have hsym : ∫ x, ‖f x - fn k x‖ ^ 2 ∂μ = ∫ x, ‖fn k x - f x‖ ^ 2 ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => by dsimp; rw [norm_sub_rev])
    rw [hsym] at h2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hsq := (continuous_pow 2).continuousAt.tendsto.comp hsqrt_fn
  simpa [Function.comp_def, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))] using hsq

private lemma tendsto_integral_star_mul_left {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {fn : ℕ → α → ℂ} {f g : α → ℂ} (hfn : ∀ k, MemLp (fn k) 2 μ) (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) (ht : Tendsto (fun k => ∫ x, ‖fn k x - f x‖ ^ 2 ∂μ) atTop (nhds 0)) :
    Tendsto (fun k => ∫ x, star (fn k x) * g x ∂μ) atTop (nhds (∫ x, star (f x) * g x ∂μ)) := by
  have hsqrt : Tendsto (fun k => Real.sqrt (∫ x, ‖fn k x - f x‖ ^ 2 ∂μ) *
      Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun k => Real.sqrt (∫ x, ‖fn k x - f x‖ ^ 2 ∂μ)) atTop (nhds 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp ht
    simpa using h1.mul_const (Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ))
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hsqrt)
  rw [← integral_sub (integrable_star_mul (hfn k) hg) (integrable_star_mul hf hg)]
  have heq : (fun x => star (fn k x) * g x - star (f x) * g x) =
      (fun x => star ((fn k - f) x) * g x) := by
    ext x; simp [sub_mul]
  rw [heq]
  exact norm_integral_star_mul_le ((hfn k).sub hf) hg

private lemma tendsto_integral_star_mul_both {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {fn gn : ℕ → α → ℂ} {f g : α → ℂ}
    (hfn : ∀ k, MemLp (fn k) 2 μ) (hf : MemLp f 2 μ)
    (hgn : ∀ k, MemLp (gn k) 2 μ) (hg : MemLp g 2 μ)
    (htf : Tendsto (fun k => ∫ x, ‖fn k x - f x‖ ^ 2 ∂μ) atTop (nhds 0))
    (htg : Tendsto (fun k => ∫ x, ‖gn k x - g x‖ ^ 2 ∂μ) atTop (nhds 0)) :
    Tendsto (fun k => ∫ x, star (fn k x) * gn k x ∂μ) atTop
      (nhds (∫ x, star (f x) * g x ∂μ)) := by
  have hfn_norm : Tendsto (fun k => Real.sqrt (∫ x, ‖fn k x‖ ^ 2 ∂μ)) atTop
      (nhds (Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ))) :=
    (Real.continuous_sqrt.tendsto _).comp (tendsto_integral_norm_sq_of_l2 hfn hf htf)
  have hbd : Tendsto (fun k => Real.sqrt (∫ x, ‖fn k x‖ ^ 2 ∂μ) *
      Real.sqrt (∫ x, ‖gn k x - g x‖ ^ 2 ∂μ) +
      Real.sqrt (∫ x, ‖fn k x - f x‖ ^ 2 ∂μ) *
      Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ)) atTop (nhds 0) := by
    have hg_sq : Tendsto (fun k => Real.sqrt (∫ x, ‖gn k x - g x‖ ^ 2 ∂μ)) atTop (nhds 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp htg
    have hf_sq : Tendsto (fun k => Real.sqrt (∫ x, ‖fn k x - f x‖ ^ 2 ∂μ)) atTop (nhds 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp htf
    simpa using (hfn_norm.mul hg_sq).add (hf_sq.mul_const _)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hbd)
  rw [← integral_sub (integrable_star_mul (hfn k) (hgn k)) (integrable_star_mul hf hg)]
  have hsplit : (fun x => star (fn k x) * gn k x - star (f x) * g x) =
      (fun x => star (fn k x) * (gn k - g) x + star ((fn k - f) x) * g x) := by
    ext x; simp [mul_sub, sub_mul]
  have hadd_eq : ∫ x, (star (fn k x) * (gn k - g) x + star ((fn k - f) x) * g x) ∂μ =
      ∫ x, star (fn k x) * (gn k - g) x ∂μ + ∫ x, star ((fn k - f) x) * g x ∂μ :=
    integral_add (integrable_star_mul (hfn k) ((hgn k).sub hg))
      (integrable_star_mul ((hfn k).sub hf) hg)
  rw [hsplit, hadd_eq]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_integral_star_mul_le (hfn k) ((hgn k).sub hg))
      (norm_integral_star_mul_le ((hfn k).sub hf) hg))

private lemma integral_norm_sq_pos_of_not_ae_zero {N : ℕ} {f : (Fin N → E3) → ℂ}
    (hmem : MemLp f 2) (hne : ¬ f =ᵐ[volume] 0) :
    0 < ∫ x : Fin N → E3, ‖f x‖ ^ 2 := by
  have hint : Integrable (fun x : Fin N → E3 => ‖f x‖ ^ 2) := hmem.norm.integrable_sq
  have hnn : 0 ≤ᵐ[volume] fun x : Fin N → E3 => ‖f x‖ ^ 2 :=
    Eventually.of_forall (fun _ => sq_nonneg _)
  have hge : 0 ≤ ∫ x : Fin N → E3, ‖f x‖ ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
  rcases eq_or_lt_of_le hge with h0 | hpos
  · exfalso
    have hae0 : (fun x : Fin N → E3 => ‖f x‖ ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp h0.symm
    apply hne
    filter_upwards [hae0] with x hx
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
  · exact hpos

/- ### Section 1: 3D Hardy inequality for C_c^1(E3, C) and slices -/

private lemma integral_fderiv_single_eq_zero {h : E3 → ℝ}
    (hh : ContDiff ℝ 1 h) (hsupp : HasCompactSupport h) (a : Fin 3) :
    ∫ x : E3, fderiv ℝ h x (EuclideanSpace.single a 1) = 0 := by
  let ea : E3 := EuclideanSpace.single a 1
  have hdf_cont : Continuous (fun x : E3 => fderiv ℝ h x ea) :=
    ((hh.fderiv_right (m := 0) (by norm_num)).continuous).clm_apply continuous_const
  have hdf_supp : HasCompactSupport (fun x : E3 => fderiv ℝ h x ea) := hsupp.fderiv_apply ℝ ea
  have hdf_int : Integrable (fun x : E3 => fderiv ℝ h x ea) volume :=
    hdf_cont.integrable_of_hasCompactSupport hdf_supp
  let e1 : (Fin 3 → ℝ) ≃ᵐ E3 := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  have hmp1 : MeasurePreserving e1 volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm e1.symm
  let e2 : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) a
  have hmp2 : MeasurePreserving e2 volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) a
  let e : ℝ × (Fin 2 → ℝ) ≃ᵐ E3 := e2.symm.trans e1
  have hmp : MeasurePreserving e volume volume := hmp1.comp (hmp2.symm e2)
  have hpull : ∫ x : E3, fderiv ℝ h x ea =
      ∫ p : ℝ × (Fin 2 → ℝ), fderiv ℝ h (e p) ea := (hmp.integral_comp' (g := fun x => fderiv ℝ h x ea)).symm
  rw [hpull]
  have hint_p : Integrable (fun p : ℝ × (Fin 2 → ℝ) => fderiv ℝ h (e p) ea) (volume.prod volume) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr hdf_int
  change ∫ p : ℝ × (Fin 2 → ℝ), fderiv ℝ h (e p) ea ∂(volume.prod volume) = 0
  rw [integral_prod_symm _ hint_p]
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_ball (0 : E3)
  have hR_pos : 0 < max R 1 := by positivity
  let R' : ℝ := max R 1
  have hzero_out : ∀ x : E3, R' ≤ ‖x‖ → h x = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hb : dist x 0 < R := Metric.mem_ball.mp (hR hmem)
    rw [dist_zero_right] at hb
    have : R ≤ R' := le_max_left R 1
    linarith
  have hd_zero_out : ∀ x : E3, R' ≤ ‖x‖ → fderiv ℝ h x ea = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport (f := fun z => fderiv ℝ h z ea)
    intro hmem
    have hmem' : x ∈ tsupport h := tsupport_fderiv_apply_subset ℝ ea hmem
    have hb : dist x 0 < R := Metric.mem_ball.mp (hR hmem')
    rw [dist_zero_right] at hb
    have : R ≤ R' := le_max_left R 1
    linarith
  have hinner : ∀ y : Fin 2 → ℝ, ∫ t : ℝ, fderiv ℝ h (e (t, y)) ea = 0 := by
    intro y
    let γ : ℝ → E3 := fun t => e (t, y)
    have hγ_eq : ∀ t : ℝ, γ t = γ 0 + t • ea := by
      intro t
      ext b
      change (a.insertNth (α := fun _ : Fin 3 => ℝ) t y) b =
        (a.insertNth (α := fun _ : Fin 3 => ℝ) 0 y) b + t * (EuclideanSpace.single a 1) b
      by_cases hb : b = a
      · subst hb; simp [Fin.insertNth_apply_same]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hb
        simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne]
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ ea t := by
      intro t
      have heq : γ = fun s => γ 0 + s • ea := funext hγ_eq
      rw [heq]
      have h1 : HasDerivAt (fun s : ℝ => s • ea) ((1 : ℝ) • ea) t :=
        (hasDerivAt_id t).smul_const ea
      simpa using h1.const_add (γ 0)
    have hcomp_deriv : ∀ t : ℝ, HasDerivAt (fun s => h (γ s)) (fderiv ℝ h (γ t) ea) t := by
      intro t
      exact (hh.differentiable (by norm_num) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have hnorm_ge : ∀ t : ℝ, |t| ≤ ‖γ t‖ := by
      intro t
      have hcoord : (γ t) a = t := by
        change (a.insertNth (α := fun _ : Fin 3 => ℝ) t y) a = t
        simp [Fin.insertNth_apply_same]
      calc |t| = Real.sqrt (((γ t) a) ^ 2) := by rw [hcoord, Real.sqrt_sq_eq_abs]
        _ ≤ Real.sqrt (∑ b : Fin 3, ((γ t) b) ^ 2) :=
            Real.sqrt_le_sqrt (Finset.single_le_sum (fun b _ => sq_nonneg ((γ t) b)) (Finset.mem_univ a))
        _ = ‖γ t‖ := by simp [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
    have hsupp_t : ∀ t : ℝ, t ∉ Set.Ioc (-R') R' → fderiv ℝ h (γ t) ea = 0 := by
      intro t ht
      apply hd_zero_out
      have hge : R' ≤ |t| := by
        simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
        rcases ht with h1 | h2
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      exact hge.trans (hnorm_ge t)
    have hcont_t : Continuous (fun t : ℝ => fderiv ℝ h (γ t) ea) :=
      hdf_cont.comp (by
        have heq : γ = fun s => γ 0 + s • ea := funext hγ_eq
        rw [heq]; fun_prop)
    have h1 := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := (volume : Measure ℝ)) hsupp_t
    rw [← h1, ← intervalIntegral.integral_of_le (by linarith : -R' ≤ R'),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hcomp_deriv t)
        (hcont_t.intervalIntegrable _ _)]
    have hpos_z : h (γ R') = 0 := hzero_out _ (by
      have := hnorm_ge R'; rwa [abs_of_pos hR_pos] at this)
    have hneg_z : h (γ (-R')) = 0 := hzero_out _ (by
      have := hnorm_ge (-R'); rwa [abs_neg, abs_of_pos hR_pos] at this)
    rw [hpos_z, hneg_z, sub_self]
  calc ∫ y : Fin 2 → ℝ, ∫ t : ℝ, fderiv ℝ h (e (t, y)) ea
      = ∫ y : Fin 2 → ℝ, ∫ t : ℝ, fderiv ℝ h (e (t, y)) ea := rfl
    _ = ∫ _y : Fin 2 → ℝ, (0 : ℝ) := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun y => hinner y)
    _ = 0 := by simp

private lemma hardy_3d_eps {f : E3 → ℂ} (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ x : E3, ‖f x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ≤
      4 * ∑ a : Fin 3, ∫ x : E3, ‖fderiv ℝ f x (EuclideanSpace.single a 1)‖ ^ 2 := by
  let r2 : E3 → ℝ := fun x => ‖x‖ ^ 2 + ε ^ 2
  have hr2_pos : ∀ x : E3, 0 < r2 x := fun x => by dsimp [r2]; positivity
  have hr2_cd : ContDiff ℝ 1 r2 := by
    have hnorm : r2 = fun x : E3 => (∑ b : Fin 3, (x b) ^ 2) + ε ^ 2 := by
      ext x; simp [r2, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [hnorm]
    exact (ContDiff.sum (fun b _ => ((EuclideanSpace.proj (𝕜 := ℝ) b).contDiff).pow 2)).add contDiff_const
  let w : Fin 3 → E3 → ℝ := fun a x => x a / r2 x
  have hw_cd : ∀ a : Fin 3, ContDiff ℝ 1 (w a) := fun a =>
    (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.div hr2_cd (fun x => (hr2_pos x).ne')
  have hw_deriv : ∀ (a : Fin 3) (x : E3),
      fderiv ℝ (w a) x (EuclideanSpace.single a 1) = (r2 x - 2 * (x a) ^ 2) / (r2 x) ^ 2 := by
    intro a x
    let ea : E3 := EuclideanSpace.single a 1
    have hγ : HasDerivAt (fun t : ℝ => x + t • ea) ea 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t • ea) ((1 : ℝ) • ea) 0 :=
        (hasDerivAt_id (0 : ℝ)).smul_const ea
      simpa using h1.const_add x
    have h1 : HasDerivAt (fun t : ℝ => w a (x + t • ea)) (fderiv ℝ (w a) x ea) 0 := by
      have hdf := ((hw_cd a).differentiable (by norm_num) (x + (0 : ℝ) • ea)).hasFDerivAt
      have hcomp := hdf.comp_hasDerivAt 0 hγ
      convert hcomp using 1
      all_goals first | rfl | (rw [zero_smul, add_zero])
    have heq : (fun t : ℝ => w a (x + t • ea)) =
        (fun t : ℝ => (x a + t) / (r2 x + 2 * x a * t + t ^ 2)) := by
      ext t
      have hxa : (x + t • ea) a = x a + t := by simp [ea]
      have hsum : r2 (x + t • ea) = r2 x + 2 * x a * t + t ^ 2 := by
        have hdiff : ∑ b : Fin 3, ((x + t • ea) b) ^ 2 - ∑ b : Fin 3, (x b) ^ 2 =
            2 * x a * t + t ^ 2 := by
          rw [← Finset.sum_sub_distrib]
          have hterm : ∀ b : Fin 3, (x.ofLp b + t * ea.ofLp b) ^ 2 - (x.ofLp b) ^ 2 =
              if b = a then 2 * x.ofLp a * t + t ^ 2 else 0 := by
            intro b
            by_cases hb : b = a
            · subst hb; simp [ea]; ring
            · simp [ea, hb]
          change ∑ b : Fin 3, ((x.ofLp b + t * ea.ofLp b) ^ 2 - (x.ofLp b) ^ 2) = _
          simp [hterm]
        simp only [r2, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] at hdiff ⊢
        linarith
      simp [w, hxa, hsum]
    have hnum : HasDerivAt (fun t : ℝ => x a + t) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add (x a)
    have hden : HasDerivAt (fun t : ℝ => r2 x + 2 * x a * t + t ^ 2) (2 * x a) 0 := by
      have hd1 : HasDerivAt (fun t : ℝ => 2 * x a * t) (2 * x a) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * x a)
      have hd2 : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ))
      have hd12 := (hd1.const_add (r2 x)).add hd2
      rwa [add_zero] at hd12
    have h2 : HasDerivAt (fun t : ℝ => (x a + t) / (r2 x + 2 * x a * t + t ^ 2))
        ((1 * r2 x - x a * (2 * x a)) / (r2 x) ^ 2) 0 := by
      have hdiv := hnum.div hden (by simpa using (hr2_pos x).ne')
      simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        one_mul] at hdiv
      convert hdiv using 1
      all_goals first | rfl | ring
    rw [heq] at h1
    have huniq := h1.unique h2
    rw [huniq]
    ring
  let g : E3 → ℝ := fun x => ‖f x‖ ^ 2
  have hg_eq : g = fun x => (f x).re ^ 2 + (f x).im ^ 2 := by
    ext x
    dsimp [g]
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hg_cd : ContDiff ℝ 1 g := by
    rw [hg_eq]
    have hre : ContDiff ℝ 1 (fun x => (f x).re) := Complex.reCLM.contDiff.comp hf
    have him : ContDiff ℝ 1 (fun x => (f x).im) := Complex.imCLM.contDiff.comp hf
    exact (hre.pow 2).add (him.pow 2)
  have hg_supp : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact hsupp.isCompact
    intro x hx
    rw [Function.mem_support] at hx
    apply subset_tsupport
    intro h0
    apply hx
    simp [g, h0]
  have hg_deriv_bound : ∀ (a : Fin 3) (x : E3),
      |fderiv ℝ g x (EuclideanSpace.single a 1)| ≤
        2 * ‖f x‖ * ‖fderiv ℝ f x (EuclideanSpace.single a 1)‖ := by
    intro a x
    let ea : E3 := EuclideanSpace.single a 1
    let df : ℂ := fderiv ℝ f x ea
    have hre_d : HasFDerivAt (fun z => (f z).re) (Complex.reCLM.comp (fderiv ℝ f x)) x :=
      Complex.reCLM.hasFDerivAt.comp x (hf.differentiable (by norm_num) x).hasFDerivAt
    have him_d : HasFDerivAt (fun z => (f z).im) (Complex.imCLM.comp (fderiv ℝ f x)) x :=
      Complex.imCLM.hasFDerivAt.comp x (hf.differentiable (by norm_num) x).hasFDerivAt
    have hg_d := (hre_d.pow 2).add (him_d.pow 2)
    have hval : fderiv ℝ g x ea = 2 * ((f x).re * df.re + (f x).im * df.im) := by
      have hfd := hg_d.fderiv
      change fderiv ℝ ((fun x => (f x).re ^ 2) + fun x => (f x).im ^ 2) x = _ at hfd
      have hgeq : g = (fun x => (f x).re ^ 2) + fun x => (f x).im ^ 2 := hg_eq
      rw [hgeq, hfd]
      simp [df]
      ring
    rw [hval, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hcs : ((f x).re * df.re + (f x).im * df.im) ^ 2 ≤ (‖f x‖ * ‖df‖) ^ 2 := by
      simp only [mul_pow, Complex.sq_norm, Complex.normSq_apply]
      nlinarith [sq_nonneg ((f x).re * df.im - (f x).im * df.re)]
    have hcs' : |(f x).re * df.re + (f x).im * df.im| ≤ ‖f x‖ * ‖df‖ := by
      nlinarith [abs_nonneg ((f x).re * df.re + (f x).im * df.im), norm_nonneg (f x),
        norm_nonneg df, mul_nonneg (norm_nonneg (f x)) (norm_nonneg df),
        sq_abs ((f x).re * df.re + (f x).im * df.im)]
    linarith
  have hibp : ∀ a : Fin 3,
      ∫ x : E3, g x * fderiv ℝ (w a) x (EuclideanSpace.single a 1) =
        -∫ x : E3, fderiv ℝ g x (EuclideanSpace.single a 1) * w a x := by
    intro a
    let ea : E3 := EuclideanSpace.single a 1
    have hprod_cd : ContDiff ℝ 1 (fun x => g x * w a x) := hg_cd.mul (hw_cd a)
    have hprod_supp : HasCompactSupport (fun x => g x * w a x) := hg_supp.mul_right
    have hz := integral_fderiv_single_eq_zero hprod_cd hprod_supp a
    have hprod_rule : ∀ x : E3, fderiv ℝ (fun z => g z * w a z) x ea =
        g x * fderiv ℝ (w a) x ea + fderiv ℝ g x ea * w a x := by
      intro x
      have hd := (hg_cd.differentiable (by norm_num) x).hasFDerivAt.mul
        ((hw_cd a).differentiable (by norm_num) x).hasFDerivAt
      change fderiv ℝ (g * w a) x ea = _
      rw [hd.fderiv]
      simp [mul_comm, add_comm]
    have hI1 : Integrable (fun x : E3 => g x * fderiv ℝ (w a) x ea) volume :=
      (hg_cd.continuous.mul (((hw_cd a).fderiv_right (m := 0) (by norm_num)).continuous.clm_apply
        continuous_const)).integrable_of_hasCompactSupport hg_supp.mul_right
    have hI2 : Integrable (fun x : E3 => fderiv ℝ g x ea * w a x) volume :=
      ((((hg_cd.fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const).mul
        (hw_cd a).continuous)).integrable_of_hasCompactSupport (hg_supp.fderiv_apply ℝ ea).mul_right
    have hsum : (∫ x : E3, g x * fderiv ℝ (w a) x ea) + (∫ x : E3, fderiv ℝ g x ea * w a x) = 0 := by
      rw [← integral_add hI1 hI2]
      convert hz using 1
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => (hprod_rule x).symm)
    linarith
  have hI_int : Integrable (fun x : E3 => g x / r2 x) volume :=
    (hg_cd.continuous.div hr2_cd.continuous (fun x => (hr2_pos x).ne')).integrable_of_hasCompactSupport
      (by
        apply HasCompactSupport.of_support_subset_isCompact hg_supp.isCompact
        intro x hx; rw [Function.mem_support] at hx
        exact subset_tsupport g (by intro h0; simp [h0] at hx))
  have hJ_int : ∀ a : Fin 3, Integrable (fun x : E3 => ‖fderiv ℝ f x (EuclideanSpace.single a 1)‖ ^ 2) volume :=
    fun a => ((((hf.fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const).norm.pow 2)).integrable_of_hasCompactSupport
      (by
        apply HasCompactSupport.of_support_subset_isCompact (hsupp.fderiv_apply ℝ (EuclideanSpace.single a 1)).isCompact
        intro x hx; rw [Function.mem_support] at hx
        exact subset_tsupport _ (by intro h0; simp [h0] at hx))
  have hsum_int1 : ∀ a : Fin 3, Integrable (fun x : E3 => g x * fderiv ℝ (w a) x (EuclideanSpace.single a 1)) volume :=
    fun a => (hg_cd.continuous.mul (((hw_cd a).fderiv_right (m := 0) (by norm_num)).continuous.clm_apply
      continuous_const)).integrable_of_hasCompactSupport hg_supp.mul_right
  have hsum_int2 : ∀ a : Fin 3, Integrable (fun x : E3 => -(fderiv ℝ g x (EuclideanSpace.single a 1) * w a x)) volume :=
    fun a => ((((hg_cd.fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const).mul
      (hw_cd a).continuous)).neg.integrable_of_hasCompactSupport
      ((hg_supp.fderiv_apply ℝ (EuclideanSpace.single a 1)).mul_right).neg
  have hlow : ∫ x : E3, g x / r2 x ≤
      ∑ a : Fin 3, ∫ x : E3, g x * fderiv ℝ (w a) x (EuclideanSpace.single a 1) := by
    rw [← integral_finsetSum Finset.univ (fun a _ => hsum_int1 a)]
    apply integral_mono hI_int (integrable_finsetSum Finset.univ (fun a _ => hsum_int1 a))
    intro x
    dsimp only
    have hnorm_eq : ∑ a : Fin 3, (x a) ^ 2 = ‖x‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    have hcalc : ∑ a : Fin 3, g x * fderiv ℝ (w a) x (EuclideanSpace.single a 1) =
        g x * (‖x‖ ^ 2 + 3 * ε ^ 2) / (r2 x) ^ 2 := by
      simp_rw [hw_deriv, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hnorm_eq]
      simp only [r2]
      ring
    rw [hcalc]
    have hrp := hr2_pos x
    rw [div_le_div_iff₀ hrp (pow_pos hrp 2)]
    dsimp [g, r2]
    nlinarith [sq_nonneg ‖f x‖, sq_nonneg ε,
      mul_nonneg (sq_nonneg ‖f x‖) (show 0 ≤ ‖x‖ ^ 2 + ε ^ 2 by positivity),
      mul_nonneg (sq_nonneg ‖f x‖) (sq_nonneg ε)]
  have hup : ∑ a : Fin 3, ∫ x : E3, -(fderiv ℝ g x (EuclideanSpace.single a 1) * w a x) ≤
      (1 / 2 : ℝ) * (∫ x : E3, g x / r2 x) +
        2 * ∑ a : Fin 3, ∫ x : E3, ‖fderiv ℝ f x (EuclideanSpace.single a 1)‖ ^ 2 := by
    rw [← integral_finsetSum Finset.univ (fun a _ => hsum_int2 a),
      ← integral_finsetSum Finset.univ (fun a _ => hJ_int a),
      ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hI_int.const_mul (1 / 2)) ((integrable_finsetSum Finset.univ (fun a _ => hJ_int a)).const_mul 2)]
    apply integral_mono (integrable_finsetSum Finset.univ (fun a _ => hsum_int2 a))
      ((hI_int.const_mul (1 / 2)).add ((integrable_finsetSum Finset.univ (fun a _ => hJ_int a)).const_mul 2))
    intro x
    have hterm : ∀ a : Fin 3,
        -(fderiv ℝ g x (EuclideanSpace.single a 1) * w a x) ≤
          (1 / 2 : ℝ) * g x * ((x a) ^ 2 / (r2 x) ^ 2) +
            2 * ‖fderiv ℝ f x (EuclideanSpace.single a 1)‖ ^ 2 := by
      intro a
      have h1 := neg_le_abs (fderiv ℝ g x (EuclideanSpace.single a 1) * w a x)
      rw [abs_mul] at h1
      have hwabs : |w a x| = |x a| / r2 x := by
        simp [w, abs_div, abs_of_pos (hr2_pos x)]
      have h2 := mul_le_mul_of_nonneg_right (hg_deriv_bound a x) (abs_nonneg (w a x))
      rw [hwabs] at h1 h2
      let A : ℝ := ‖f x‖ * |x a| / r2 x
      let B : ℝ := ‖fderiv ℝ f x (EuclideanSpace.single a 1)‖
      have h3 : 2 * ‖f x‖ * B * (|x a| / r2 x) = 2 * A * B := by dsimp [A]; ring
      have h4 : 2 * A * B ≤ (1 / 2 : ℝ) * A ^ 2 + 2 * B ^ 2 := by
        nlinarith [sq_nonneg (A - 2 * B)]
      have h5 : A ^ 2 = g x * ((x a) ^ 2 / (r2 x) ^ 2) := by
        dsimp [A, g]; rw [div_pow, mul_pow, sq_abs]; ring
      rw [h5, ← mul_assoc] at h4
      linarith
    have hsum_le := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => hterm a)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum] at hsum_le
    have hnorm_eq : ∑ a : Fin 3, (x a) ^ 2 = ‖x‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [hnorm_eq] at hsum_le
    have hfrac : ‖x‖ ^ 2 / (r2 x) ^ 2 ≤ 1 / r2 x := by
      have hrp := hr2_pos x
      rw [div_le_div_iff₀ (pow_pos hrp 2) hrp]
      dsimp [r2]
      nlinarith [sq_nonneg ‖x‖, sq_nonneg ε]
    have hg_nn : 0 ≤ (1 / 2 : ℝ) * g x := by dsimp [g]; positivity
    have hmul := mul_le_mul_of_nonneg_left hfrac hg_nn
    have hrew : (1 / 2 : ℝ) * g x * (1 / r2 x) = (1 / 2 : ℝ) * (g x / r2 x) := by ring
    dsimp only [Pi.add_apply]
    linarith
  have heq_ibp : ∑ a : Fin 3, ∫ x : E3, g x * fderiv ℝ (w a) x (EuclideanSpace.single a 1) =
      ∑ a : Fin 3, ∫ x : E3, -(fderiv ℝ g x (EuclideanSpace.single a 1) * w a x) := by
    apply Finset.sum_congr rfl
    intro a _
    rw [integral_neg, hibp a]
  change ∫ x : E3, g x / r2 x ≤ _
  linarith

private lemma hardy_3d_cc1 {f : E3 → ℂ} (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f) :
    ∫⁻ x : E3, ENNReal.ofReal (‖f x‖ ^ 2 / ‖x‖ ^ 2) ≤
      ENNReal.ofReal (4 * ∑ a : Fin 3, ∫ x : E3, ‖fderiv ℝ f x (EuclideanSpace.single a 1)‖ ^ 2) := by
  let fn : ℕ → E3 → ENNReal := fun k x =>
    ENNReal.ofReal (‖f x‖ ^ 2 / (‖x‖ ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2))
  have hmeas : ∀ k, Measurable (fn k) := fun k => by
    apply ENNReal.measurable_ofReal.comp
    exact ((hf.continuous.norm.pow 2).div
      ((continuous_norm.pow 2).add continuous_const)
      (fun x => (add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖) (pow_pos (one_div_pos.mpr (by positivity)) 2)).ne')).measurable
  have hmono : Monotone fn := by
    intro k₁ k₂ hk x
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_left (sq_nonneg _)
      (add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖) (pow_pos (one_div_pos.mpr (by positivity)) 2))
    have hle : (1 / ((k₂ : ℝ) + 1)) ^ 2 ≤ (1 / ((k₁ : ℝ) + 1)) ^ 2 := by
      have h1 : (0 : ℝ) < (k₁ : ℝ) + 1 := by positivity
      have h2 : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hk 1
      have h3 : 1 / ((k₂ : ℝ) + 1) ≤ 1 / ((k₁ : ℝ) + 1) :=
        one_div_le_one_div_of_le h1 h2
      exact pow_le_pow_left₀ (by positivity) h3 2
    linarith
  have hae : (fun x : E3 => ENNReal.ofReal (‖f x‖ ^ 2 / ‖x‖ ^ 2)) =ᵐ[volume]
      (fun x : E3 => ⨆ k : ℕ, fn k x) := by
    have hne0 : ∀ᵐ x : E3 ∂volume, x ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [hne0] with x hx
    have hxpos : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
    have hle : ∀ k : ℕ, fn k x ≤ ENNReal.ofReal (‖f x‖ ^ 2 / ‖x‖ ^ 2) := fun k =>
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (sq_nonneg _) hxpos
        (by linarith [sq_nonneg (1 / ((k : ℝ) + 1))]))
    have htend : Tendsto (fun k : ℕ => fn k x) atTop (nhds (ENNReal.ofReal (‖f x‖ ^ 2 / ‖x‖ ^ 2))) := by
      apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      have h0 : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1)) ^ 2) atTop (nhds 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
      have hden : Tendsto (fun k : ℕ => ‖x‖ ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2) atTop (nhds (‖x‖ ^ 2)) := by
        simpa using tendsto_const_nhds.add h0
      exact tendsto_const_nhds.div hden hxpos.ne'
    exact le_antisymm
      (le_of_tendsto' htend (fun k => le_iSup (fun k => fn k x) k))
      (iSup_le hle)
  rw [lintegral_congr_ae hae, lintegral_iSup hmeas hmono]
  apply iSup_le
  intro k
  have hε : 0 < (1 / ((k : ℝ) + 1)) := by positivity
  have hbd := hardy_3d_eps hf hsupp hε
  have hint : Integrable (fun x : E3 => ‖f x‖ ^ 2 / (‖x‖ ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2)) volume :=
    ((hf.continuous.norm.pow 2).div ((continuous_norm.pow 2).add continuous_const)
      (fun x => (add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)).ne')).integrable_of_hasCompactSupport
      (by
        apply HasCompactSupport.of_support_subset_isCompact hsupp.isCompact
        intro x hx; rw [Function.mem_support] at hx
        exact subset_tsupport f (by intro h0; simp [h0] at hx))
  have hof : ∫⁻ x : E3, fn k x =
      ENNReal.ofReal (∫ x : E3, ‖f x‖ ^ 2 / (‖x‖ ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall (fun x => by positivity))]
  rw [hof]
  exact ENNReal.ofReal_le_ofReal hbd

private lemma hardy_slice_cc1 {N : ℕ} {φ : (Fin N → E3) → ℂ}
    (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ)
    (i : Fin N) (c : ({k : Fin N // k ≠ i} → E3) → E3)
    (hc_meas : Measurable c) :
    ∫⁻ x : Fin N → E3,
        ENNReal.ofReal (‖φ x‖ ^ 2 / ‖x i - c (fun k => x k.val)‖ ^ 2) ≤
      ENNReal.ofReal (4 * ∑ a : Fin 3, ∫ x : Fin N → E3, ‖fderiv ℝ φ x (dir i a)‖ ^ 2) := by
  let eqSub : (Fin N → E3) ≃ᵐ (({k : Fin N // k = i} → E3) × ({k : Fin N // k ≠ i} → E3)) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => E3) (fun k => k = i)
  let eqOne : E3 ≃ᵐ ({k : Fin N // k = i} → E3) := by
    letI : Unique {k : Fin N // k = i} :=
      { default := ⟨i, rfl⟩, uniq := fun k => Subtype.ext k.property }
    exact (MeasurableEquiv.funUnique {k : Fin N // k = i} E3).symm
  have hmp_one : MeasurePreserving eqOne volume volume := by
    let : Unique {k : Fin N // k = i} :=
      { default := ⟨i, rfl⟩, uniq := fun k => Subtype.ext k.property }
    exact (volume_preserving_funUnique {k : Fin N // k = i} E3).symm
      (MeasurableEquiv.funUnique {k : Fin N // k = i} E3)
  let ev : (E3 × ({k : Fin N // k ≠ i} → E3)) ≃ᵐ (Fin N → E3) :=
    (MeasurableEquiv.prodCongr eqOne (MeasurableEquiv.refl ({k : Fin N // k ≠ i} → E3))).trans eqSub.symm
  have hmp_ev : MeasurePreserving ev (volume.prod volume) volume := by
    have hmp_sub := (volume_preserving_piEquivPiSubtypeProd (fun _ : Fin N => E3) (fun k => k = i)).symm eqSub
    have hmp_prod : MeasurePreserving (Prod.map eqOne id) (volume.prod volume) (volume.prod volume) :=
      hmp_one.prod (MeasurePreserving.id (volume : Measure ({k : Fin N // k ≠ i} → E3)))
    have hvol_eq : @Measure.pi {k : Fin N // k = i} (fun _ => E3) (Fintype.subtypeEq i) (fun _ => inferInstance) (fun _ => volume) =
        @Measure.pi {k : Fin N // k = i} (fun _ => E3) (Subtype.fintype (fun k => k = i)) (fun _ => inferInstance) (fun _ => volume) :=
      congrArg (fun ft : Fintype {k : Fin N // k = i} => @Measure.pi {k : Fin N // k = i} (fun _ => E3) ft (fun _ => inferInstance) (fun _ => volume)) (Subsingleton.elim _ _)
    have hmp_sub' : MeasurePreserving eqSub.symm (volume.prod volume) volume := by
      refine ⟨eqSub.symm.measurable, ?_⟩
      show Measure.map (⇑eqSub.symm) ((@Measure.pi {k : Fin N // k = i} (fun _ => E3) (Fintype.subtypeEq i) (fun _ => inferInstance) (fun _ => volume)).prod volume) = volume
      rw [hvol_eq]
      exact hmp_sub.map_eq
    exact hmp_sub'.comp hmp_prod
  have hev_i : ∀ z y, ev (z, y) i = z := fun z y => by
    simp [ev, eqSub, eqOne, MeasurableEquiv.piEquivPiSubtypeProd]
    rfl
  have hev_ne : ∀ z y (k : {k : Fin N // k ≠ i}), ev (z, y) k.val = y k := fun z y k => by
    simp [ev, eqSub, eqOne, MeasurableEquiv.piEquivPiSubtypeProd, k.property]
    rfl
  have hev_add : ∀ z y (v : E3), ev (z + v, y) = ev (z, y) + Pi.single i v := by
    intro z y v
    funext k
    by_cases hk : k = i
    · subst hk; simp [hev_i, Pi.single_eq_same]
    · simp [hev_ne z y ⟨k, hk⟩, hev_ne (z + v) y ⟨k, hk⟩, Pi.single_eq_of_ne hk]
  have hmeas_lhs : Measurable (fun x : Fin N → E3 =>
      ENNReal.ofReal (‖φ x‖ ^ 2 / ‖x i - c (fun k => x k.val)‖ ^ 2)) := by
    apply ENNReal.measurable_ofReal.comp
    refine ((hφ.continuous.norm.pow 2).measurable).div ?_
    exact (((continuous_apply i).measurable.sub
      (hc_meas.comp (measurable_pi_lambda _ (fun k => measurable_pi_apply k.val)))).norm).pow_const 2
  have hpull_l : ∫⁻ x : Fin N → E3,
        ENNReal.ofReal (‖φ x‖ ^ 2 / ‖x i - c (fun k => x k.val)‖ ^ 2) =
      ∫⁻ y : {k : Fin N // k ≠ i} → E3, ∫⁻ z : E3,
        ENNReal.ofReal (‖φ (ev (z, y))‖ ^ 2 / ‖z - c y‖ ^ 2) := by
    rw [← hmp_ev.lintegral_comp hmeas_lhs]
    change ∫⁻ p : E3 × ({k : Fin N // k ≠ i} → E3),
        (fun x => ENNReal.ofReal (‖φ x‖ ^ 2 / ‖x i - c (fun k => x k.val)‖ ^ 2)) (ev p) ∂(volume.prod volume) = _
    rw [lintegral_prod
      (fun p : E3 × ({k : Fin N // k ≠ i} → E3) =>
        ENNReal.ofReal (‖φ (ev p)‖ ^ 2 / ‖(ev p) i - c (fun k => (ev p) k.val)‖ ^ 2))
      (hmeas_lhs.comp hmp_ev.measurable).aemeasurable,
      lintegral_lintegral_swap
        (f := fun z y => ENNReal.ofReal (‖φ (ev (z, y))‖ ^ 2 / ‖(ev (z, y)) i - c (fun k => (ev (z, y)) k.val)‖ ^ 2))
        (hmeas_lhs.comp hmp_ev.measurable).aemeasurable]
    apply lintegral_congr; intro y
    apply lintegral_congr; intro z
    simp [hev_i, hev_ne]
  have hslice_bd : ∀ y : {k : Fin N // k ≠ i} → E3,
      ∫⁻ z : E3, ENNReal.ofReal (‖φ (ev (z, y))‖ ^ 2 / ‖z - c y‖ ^ 2) ≤
        ENNReal.ofReal 4 * ∑ a : Fin 3,
          ∫⁻ z : E3, ENNReal.ofReal (‖fderiv ℝ φ (ev (z, y)) (dir i a)‖ ^ 2) := by
    intro y
    let fy : E3 → ℂ := fun w => φ (ev (w + c y, y))
    have haff : ContDiff ℝ 1 (fun w : E3 => ev (w + c y, y)) := by
      have heq : (fun w : E3 => ev (w + c y, y)) =
          (fun w : E3 => ev (c y, y) + (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin N => E3) i) w) := by
        ext w k
        by_cases hk : k = i
        · subst hk; simp [hev_i, add_comm]
        · simp [hev_ne _ _ ⟨k, hk⟩, Pi.single_eq_of_ne hk]
      rw [heq]
      exact contDiff_const.add (ContinuousLinearMap.contDiff _)
    have hfy_cd : ContDiff ℝ 1 fy := hφ.comp haff
    have hfy_supp : HasCompactSupport fy := by
      obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_ball (0 : Fin N → E3)
      apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (max R 0 + ‖c y‖))
      intro w hw
      rw [Function.mem_support] at hw
      have hmem : ev (w + c y, y) ∈ tsupport φ := subset_tsupport φ hw
      have hdist : ‖ev (w + c y, y)‖ < R := by simpa [dist_zero_right] using Metric.mem_ball.mp (hR hmem)
      have hnorm : ‖w + c y‖ ≤ ‖ev (w + c y, y)‖ := by
        simpa [hev_i] using norm_le_pi_norm (ev (w + c y, y)) i
      have htri : ‖w‖ ≤ ‖w + c y‖ + ‖c y‖ := by
        calc ‖w‖ = ‖(w + c y) - c y‖ := by congr 1; abel
          _ ≤ ‖w + c y‖ + ‖c y‖ := norm_sub_le _ _
      simp only [Metric.mem_closedBall, dist_zero_right]
      linarith [le_max_left R 0]
    have hfy_deriv : ∀ (a : Fin 3) (w : E3),
        fderiv ℝ fy w (EuclideanSpace.single a 1) =
          fderiv ℝ φ (ev (w + c y, y)) (dir i a) := by
      intro a w
      have hlin : HasFDerivAt (fun u : E3 => ev (u + c y, y))
          (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin N => E3) i) w := by
        have heq : (fun u : E3 => ev (u + c y, y)) =
            (fun u : E3 => ev (c y, y) +
              (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin N => E3) i) u) := by
          ext u k
          by_cases hk : k = i
          · subst hk; simp [hev_i, add_comm]
          · simp [hev_ne _ _ ⟨k, hk⟩, Pi.single_eq_of_ne hk]
        rw [heq]
        simpa using (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin N => E3) i).hasFDerivAt.const_add (ev (c y, y))
      have hd := (hφ.differentiable (by norm_num) (ev (w + c y, y))).hasFDerivAt.comp w hlin
      change fderiv ℝ (φ ∘ fun u => ev (u + c y, y)) w _ = _
      rw [hd.fderiv]
      simp [dir, ContinuousLinearMap.single_apply]
    have hh3 := hardy_3d_cc1 hfy_cd hfy_supp
    have hshift_l : ∫⁻ z : E3, ENNReal.ofReal (‖φ (ev (z, y))‖ ^ 2 / ‖z - c y‖ ^ 2) =
        ∫⁻ w : E3, ENNReal.ofReal (‖fy w‖ ^ 2 / ‖w‖ ^ 2) := by
      rw [← lintegral_add_right_eq_self (μ := volume)
        (fun z : E3 => ENNReal.ofReal (‖φ (ev (z, y))‖ ^ 2 / ‖z - c y‖ ^ 2)) (c y)]
      apply lintegral_congr; intro w; simp [fy]
    have hshift_r : ∀ a : Fin 3,
        ∫⁻ w : E3, ENNReal.ofReal (‖fderiv ℝ fy w (EuclideanSpace.single a 1)‖ ^ 2) =
        ∫⁻ z : E3, ENNReal.ofReal (‖fderiv ℝ φ (ev (z, y)) (dir i a)‖ ^ 2) := by
      intro a
      simp_rw [hfy_deriv]
      exact lintegral_add_right_eq_self
        (fun z : E3 => ENNReal.ofReal (‖fderiv ℝ φ (ev (z, y)) (dir i a)‖ ^ 2)) (c y)
    rw [hshift_l]
    refine hh3.trans_eq ?_
    have hJ_int : ∀ a : Fin 3,
        Integrable (fun w : E3 => ‖fderiv ℝ fy w (EuclideanSpace.single a 1)‖ ^ 2) volume :=
      fun a => ((((hfy_cd.fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const).norm.pow 2)).integrable_of_hasCompactSupport
        (by
          apply HasCompactSupport.of_support_subset_isCompact (hfy_supp.fderiv_apply ℝ _).isCompact
          intro w hw; rw [Function.mem_support] at hw
          exact subset_tsupport (fun x => fderiv ℝ fy x (EuclideanSpace.single a 1))
            (by intro h0; simp [h0] at hw))
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
      ENNReal.ofReal_sum_of_nonneg (fun a _ => integral_nonneg (fun _ => sq_nonneg _))]
    congr 1
    apply Finset.sum_congr rfl; intro a _
    rw [ofReal_integral_eq_lintegral_ofReal (hJ_int a) (Eventually.of_forall (fun _ => sq_nonneg _)),
      hshift_r a]
  rw [hpull_l]
  calc ∫⁻ y, ∫⁻ z, ENNReal.ofReal (‖φ (ev (z, y))‖ ^ 2 / ‖z - c y‖ ^ 2)
      ≤ ∫⁻ y, ENNReal.ofReal 4 * ∑ a : Fin 3,
          ∫⁻ z, ENNReal.ofReal (‖fderiv ℝ φ (ev (z, y)) (dir i a)‖ ^ 2) :=
        lintegral_mono hslice_bd
    _ = ENNReal.ofReal 4 * ∑ a : Fin 3, ∫⁻ y, ∫⁻ z,
          ENNReal.ofReal (‖fderiv ℝ φ (ev (z, y)) (dir i a)‖ ^ 2) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum]
        intro a _
        have hma : Measurable (fun x : Fin N → E3 => ENNReal.ofReal (‖fderiv ℝ φ x (dir i a)‖ ^ 2)) :=
          ENNReal.measurable_ofReal.comp
            ((((hφ.fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const).norm.pow 2).measurable)
        exact ((hma.comp hmp_ev.measurable).comp measurable_swap).lintegral_prod_right'
    _ = ENNReal.ofReal (4 * ∑ a : Fin 3, ∫ x : Fin N → E3, ‖fderiv ℝ φ x (dir i a)‖ ^ 2) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
          ENNReal.ofReal_sum_of_nonneg (fun a _ => integral_nonneg (fun _ => sq_nonneg _))]
        congr 1
        apply Finset.sum_congr rfl; intro a _
        have hma : Measurable (fun x : Fin N → E3 => ENNReal.ofReal (‖fderiv ℝ φ x (dir i a)‖ ^ 2)) :=
          ENNReal.measurable_ofReal.comp
            ((((hφ.fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const).norm.pow 2).measurable)
        have hpull_r : ∫⁻ y, ∫⁻ z, ENNReal.ofReal (‖fderiv ℝ φ (ev (z, y)) (dir i a)‖ ^ 2) =
            ∫⁻ x : Fin N → E3, ENNReal.ofReal (‖fderiv ℝ φ x (dir i a)‖ ^ 2) := by
          rw [← lintegral_lintegral_swap
            (f := fun z y => ENNReal.ofReal (‖fderiv ℝ φ (ev (z, y)) (dir i a)‖ ^ 2))
            (hma.comp hmp_ev.measurable).aemeasurable,
            ← lintegral_prod
              (fun p : E3 × ({k : Fin N // k ≠ i} → E3) => ENNReal.ofReal (‖fderiv ℝ φ (ev p) (dir i a)‖ ^ 2))
              (hma.comp hmp_ev.measurable).aemeasurable,
            hmp_ev.lintegral_comp hma]
        have hia : Integrable (fun x : Fin N → E3 => ‖fderiv ℝ φ x (dir i a)‖ ^ 2) volume :=
          ((((hφ.fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const).norm.pow 2)).integrable_of_hasCompactSupport
            (by
              apply HasCompactSupport.of_support_subset_isCompact (hsupp.fderiv_apply ℝ (dir i a)).isCompact
              intro x hx; rw [Function.mem_support] at hx
              exact subset_tsupport (fun x => fderiv ℝ φ x (dir i a)) (by intro h0; simp [h0] at hx))
        rw [hpull_r, ofReal_integral_eq_lintegral_ofReal hia (Eventually.of_forall (fun _ => sq_nonneg _))]

/- ### Section 2: Translation continuity, mollification, and C_c^1 density in H^1 -/

private lemma tendsto_l2_sub_right {N : ℕ} {f : (Fin N → E3) → ℂ} (hf : MemLp f 2) :
    Tendsto (fun y : Fin N → E3 => ∫ x : Fin N → E3, ‖f (x - y) - f x‖ ^ 2) (nhds 0) (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hη_pos : 0 < Real.sqrt (ε / 12) := Real.sqrt_pos.mpr (by positivity)
  have heps_ne : ENNReal.ofReal (Real.sqrt (ε / 12)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hη_pos).ne'
  obtain ⟨g, hgsupp, hglp, hgcont, hgmem⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ENNReal) ≠ ⊤) heps_ne
  have hfg_sq : ∫ x : Fin N → E3, ‖f x - g x‖ ^ 2 ≤ ε / 12 := by
    have heq := eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ENNReal) ≠ 0)
      (by norm_num : (2 : ENNReal) ≠ ⊤) (f := f - g) (μ := volume)
    rw [ENNReal.toReal_ofNat] at heq
    have h1 := hglp
    rw [heq] at h1
    have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul, show (1 : ℝ) / 2 * 2 = 1 by norm_num, ENNReal.rpow_one] at h2
    have hof_sq : ENNReal.ofReal (Real.sqrt (ε / 12)) ^ (2 : ℝ) = ENNReal.ofReal (ε / 12) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    have hlhs : ∫⁻ x, ‖(f - g) x‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (∫ x, ‖f x - g x‖ ^ 2) := by
      change ∫⁻ x, ‖(f - g) x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∫ x, ‖(f - g) x‖ ^ 2)
      rw [← lintegral_ofReal_sq_eq (hf.sub hgmem)]
      apply lintegral_congr; intro x
      simp only [Pi.sub_apply]
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [hlhs, hof_sq] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2
  obtain ⟨R, hR⟩ := hgsupp.isCompact.isBounded.subset_ball (0 : Fin N → E3)
  let K : Set (Fin N → E3) := Metric.closedBall 0 (max R 0 + 1)
  have hK_fin : volume K < ⊤ := (isCompact_closedBall _ _).measure_lt_top
  let volK : ℝ := (volume K).toReal
  have hguc : UniformContinuous g := hgsupp.uniformContinuous_of_continuous hgcont
  have hδg_pos : 0 < Real.sqrt (ε / (6 * (volK + 1))) := Real.sqrt_pos.mpr (by positivity)
  rw [Metric.uniformContinuous_iff] at hguc
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hguc (Real.sqrt (ε / (6 * (volK + 1)))) hδg_pos
  refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 (lt_min hδ₀_pos zero_lt_one)) ?_
  intro y hy
  have hy_lt : ‖y‖ < min δ₀ 1 := by simpa [dist_zero_right] using Metric.mem_ball.mp hy
  have hy_δ : ‖y‖ < δ₀ := lt_of_lt_of_le hy_lt (min_le_left _ _)
  have hy_1 : ‖y‖ < 1 := lt_of_lt_of_le hy_lt (min_le_right _ _)
  have hshift_f : MemLp (fun x : Fin N → E3 => f (x - y)) 2 :=
    hf.comp_measurePreserving (measurePreserving_sub_right volume y)
  have hshift_g : MemLp (fun x : Fin N → E3 => g (x - y)) 2 :=
    hgmem.comp_measurePreserving (measurePreserving_sub_right volume y)
  have hIfg : Integrable (fun x => ‖f x - g x‖ ^ 2) volume := (hf.sub hgmem).norm.integrable_sq
  have hIsfg : Integrable (fun x => ‖f (x - y) - g (x - y)‖ ^ 2) volume :=
    (hshift_f.sub hshift_g).norm.integrable_sq
  have hIg : Integrable (fun x => ‖g (x - y) - g x‖ ^ 2) volume :=
    (hshift_g.sub hgmem).norm.integrable_sq
  have hbd_pt : ∀ x, ‖f (x - y) - f x‖ ^ 2 ≤
      3 * (‖f (x - y) - g (x - y)‖ ^ 2 + ‖g (x - y) - g x‖ ^ 2 + ‖g x - f x‖ ^ 2) := by
    intro x
    have htri : ‖f (x - y) - f x‖ ≤
        ‖f (x - y) - g (x - y)‖ + ‖g (x - y) - g x‖ + ‖g x - f x‖ := by
      calc ‖f (x - y) - f x‖
          = ‖(f (x - y) - g (x - y)) + (g (x - y) - g x) + (g x - f x)‖ := by congr 1; ring
        _ ≤ ‖(f (x - y) - g (x - y)) + (g (x - y) - g x)‖ + ‖g x - f x‖ := norm_add_le _ _
        _ ≤ ‖f (x - y) - g (x - y)‖ + ‖g (x - y) - g x‖ + ‖g x - f x‖ := by
            linarith [norm_add_le (f (x - y) - g (x - y)) (g (x - y) - g x)]
    have hsq : ‖f (x - y) - f x‖ ^ 2 ≤
        (‖f (x - y) - g (x - y)‖ + ‖g (x - y) - g x‖ + ‖g x - f x‖) ^ 2 := by
      nlinarith [norm_nonneg (f (x - y) - f x)]
    exact hsq.trans (sq_add3_le_three _ _ _)
  have hIg_le : ∫ x, ‖g (x - y) - g x‖ ^ 2 ≤ ε / (6 * (volK + 1)) * volK := by
    have hpt : ∀ x, ‖g (x - y) - g x‖ ^ 2 ≤
        K.indicator (fun _ => ε / (6 * (volK + 1))) x := by
      intro x
      by_cases hxK : x ∈ K
      · rw [Set.indicator_of_mem hxK]
        have hd : dist (x - y) x < δ₀ := by simpa [dist_eq_norm] using hy_δ
        have hlt := hδ₀ hd
        rw [dist_eq_norm] at hlt
        nlinarith [norm_nonneg (g (x - y) - g x), Real.sq_sqrt (show 0 ≤ ε / (6 * (volK + 1)) by positivity)]
      · rw [Set.indicator_of_notMem hxK]
        have hxgt : max R 0 + 1 < ‖x‖ := by
          simpa [K, Metric.mem_closedBall, dist_zero_right] using hxK
        have hg1 : g x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => by
          have : ‖x‖ < R := by simpa [dist_zero_right] using Metric.mem_ball.mp (hR hm)
          linarith [le_max_left R 0])
        have hg2 : g (x - y) = 0 := image_eq_zero_of_notMem_tsupport (fun hm => by
          have : ‖x - y‖ < R := by simpa [dist_zero_right] using Metric.mem_ball.mp (hR hm)
          have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
            calc ‖x‖ = ‖(x - y) + y‖ := by congr 1; abel
              _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
          linarith [le_max_left R 0])
        simp [hg1, hg2]
    have hIK : Integrable (K.indicator (fun _ : Fin N → E3 => ε / (6 * (volK + 1)))) volume :=
      (integrableOn_const (hs := hK_fin.ne)).integrable_indicator measurableSet_closedBall
    calc ∫ x, ‖g (x - y) - g x‖ ^ 2
        ≤ ∫ x, K.indicator (fun _ => ε / (6 * (volK + 1))) x := integral_mono hIg hIK hpt
      _ = volK * (ε / (6 * (volK + 1))) := by
          rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]
          simp [K, volK, Measure.real]
      _ = ε / (6 * (volK + 1)) * volK := mul_comm _ _
  have hshift_eq : ∫ x, ‖f (x - y) - g (x - y)‖ ^ 2 = ∫ x, ‖f x - g x‖ ^ 2 :=
    integral_sub_right_eq_self (fun x => ‖f x - g x‖ ^ 2) y
  have hsym_eq : ∫ x, ‖g x - f x‖ ^ 2 = ∫ x, ‖f x - g x‖ ^ 2 :=
    integral_congr_ae (Eventually.of_forall (fun x => by dsimp only; rw [norm_sub_rev]))
  have htot : ∫ x, ‖f (x - y) - f x‖ ^ 2 ≤
      3 * ((∫ x, ‖f (x - y) - g (x - y)‖ ^ 2) + (∫ x, ‖g (x - y) - g x‖ ^ 2) + (∫ x, ‖g x - f x‖ ^ 2)) := by
    have hsum_eq : 3 * ((∫ x, ‖f (x - y) - g (x - y)‖ ^ 2) + (∫ x, ‖g (x - y) - g x‖ ^ 2) + (∫ x, ‖g x - f x‖ ^ 2)) =
        ∫ x, 3 * (‖f (x - y) - g (x - y)‖ ^ 2 + ‖g (x - y) - g x‖ ^ 2 + ‖g x - f x‖ ^ 2) := by
      have h1 : (∫ x, ‖f (x - y) - g (x - y)‖ ^ 2) + (∫ x, ‖g (x - y) - g x‖ ^ 2) =
          ∫ x, (‖f (x - y) - g (x - y)‖ ^ 2 + ‖g (x - y) - g x‖ ^ 2) :=
        (integral_add hIsfg hIg).symm
      have h2 : (∫ x, (‖f (x - y) - g (x - y)‖ ^ 2 + ‖g (x - y) - g x‖ ^ 2)) + (∫ x, ‖g x - f x‖ ^ 2) =
          ∫ x, (‖f (x - y) - g (x - y)‖ ^ 2 + ‖g (x - y) - g x‖ ^ 2 + ‖g x - f x‖ ^ 2) :=
        (integral_add (hIsfg.add hIg) (hgmem.sub hf).norm.integrable_sq).symm
      rw [h1, h2, ← integral_const_mul]
    rw [hsum_eq]
    exact integral_mono ((hshift_f.sub hf).norm.integrable_sq)
      (((hIsfg.add hIg).add (hgmem.sub hf).norm.integrable_sq).const_mul 3) hbd_pt
  rw [hshift_eq, hsym_eq] at htot
  have hfrac_lt : ε / (6 * (volK + 1)) * volK < ε / 6 := by
    have hvk_nn : 0 ≤ volK := ENNReal.toReal_nonneg
    have hpos : 0 < volK + 1 := by linarith
    have heq_f : ε / (6 * (volK + 1)) * volK = (ε / 6) * (volK / (volK + 1)) := by
      field_simp [hpos.ne']
    rw [heq_f]
    have hlt1 : volK / (volK + 1) < 1 := (div_lt_one hpos).mpr (by linarith)
    nlinarith
  have hnn : 0 ≤ ∫ x, ‖f (x - y) - f x‖ ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
  change dist (∫ x, ‖f (x - y) - f x‖ ^ 2) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

private noncomputable def moll {N : ℕ} (δ : ℝ) (hδ : 0 < δ) : (Fin N → E3) → ℝ :=
  (⟨δ / 2, δ, by linarith, by linarith⟩ : ContDiffBump (0 : Fin N → E3)).normed volume

private lemma moll_props {N : ℕ} (δ : ℝ) (hδ : 0 < δ) :
    ContDiff ℝ 1 (moll (N := N) δ hδ) ∧
    HasCompactSupport (moll (N := N) δ hδ) ∧
    (∀ y, 0 ≤ moll (N := N) δ hδ y) ∧
    (∫ y : Fin N → E3, moll δ hδ y = 1) ∧
    (∀ y, δ ≤ ‖y‖ → moll (N := N) δ hδ y = 0) := by
  let b : ContDiffBump (0 : Fin N → E3) := ⟨δ / 2, δ, by linarith, by linarith⟩
  refine ⟨b.contDiff_normed (n := 1), b.hasCompactSupport_normed, b.nonneg_normed,
    b.integral_normed, ?_⟩
  intro y hy
  by_contra hne
  have hmem : y ∈ Function.support (b.normed volume) := hne
  rw [b.support_normed_eq] at hmem
  have : ‖y‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hmem
  linarith

private noncomputable def conv {N : ℕ} (δ : ℝ) (hδ : 0 < δ)
    (u : (Fin N → E3) → ℂ) (x : Fin N → E3) : ℂ :=
  ∫ y : Fin N → E3, (moll δ hδ y : ℂ) * u (x - y)

private lemma conv_eq_swap {N : ℕ} (δ : ℝ) (hδ : 0 < δ) (u : (Fin N → E3) → ℂ) (x : Fin N → E3) :
    conv δ hδ u x = ∫ z : Fin N → E3, (moll δ hδ (x - z) : ℂ) * u z := by
  unfold conv
  have := integral_sub_left_eq_self (fun z : Fin N → E3 => (moll δ hδ (x - z) : ℂ) * u z) volume x
  simpa using this

private lemma continuous_smulRight_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Continuous (fun p : (E →L[ℝ] ℝ) × ℂ => p.1.smulRight p.2) := by
  have hb : IsBoundedBilinearMap ℝ (fun p : (E →L[ℝ] ℝ) × ℂ => p.1.smulRight p.2) :=
    { add_left := fun f g c => by ext v; simp [add_smul]
      smul_left := fun r f c => by ext v; simp; ring
      add_right := fun f c d => by ext v; simp [smul_add]
      smul_right := fun r f c => by ext v; simp; ring
      bound := ⟨1, zero_lt_one, fun f c => by
        rw [one_mul]
        apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
        intro v
        simp only [ContinuousLinearMap.smulRight_apply, norm_smul]
        calc ‖f v‖ * ‖c‖ ≤ (‖f‖ * ‖v‖) * ‖c‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm f v) (norm_nonneg c)
          _ = ‖f‖ * ‖c‖ * ‖v‖ := by ring⟩ }
  exact hb.continuous

private lemma conv_contDiff_and_fderiv {N : ℕ} (δ : ℝ) (hδ : 0 < δ)
    {u : (Fin N → E3) → ℂ} (hu : MemLp u 2) :
    ContDiff ℝ 1 (conv δ hδ u) ∧
    ∀ x v, fderiv ℝ (conv δ hδ u) x v =
      ∫ z : Fin N → E3, (fderiv ℝ (moll δ hδ) (x - z) v : ℂ) * u z := by
  obtain ⟨hcd, hsupp, hnn, hint1, hzero⟩ := moll_props (N := N) δ hδ
  have hfd_cont : Continuous (fderiv ℝ (moll (N := N) δ hδ)) :=
    (hcd.fderiv_right (m := 0) (by norm_num)).continuous
  have hfd_supp : HasCompactSupport (fderiv ℝ (moll (N := N) δ hδ)) := hsupp.fderiv ℝ
  obtain ⟨B, hB⟩ := hfd_supp.exists_bound_of_continuous hfd_cont
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hcd.continuous
  let mkL : (Fin N → E3) → (Fin N → E3) → (Fin N → E3) →L[ℝ] ℂ := fun x z =>
    (fderiv ℝ (moll δ hδ) (x - z)).smulRight (u z)
  have hmkL_apply : ∀ x z v, mkL x z v = (fderiv ℝ (moll δ hδ) (x - z) v : ℂ) * u z := by
    intro x z v; simp [mkL, Complex.real_smul]
  have hmkL_norm : ∀ x z, ‖mkL x z‖ ≤ ‖fderiv ℝ (moll δ hδ) (x - z)‖ * ‖u z‖ := by
    intro x z
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [hmkL_apply, norm_mul, Complex.norm_real]
    calc ‖fderiv ℝ (moll δ hδ) (x - z) v‖ * ‖u z‖
        ≤ (‖fderiv ℝ (moll δ hδ) (x - z)‖ * ‖v‖) * ‖u z‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg _)
      _ = ‖fderiv ℝ (moll δ hδ) (x - z)‖ * ‖u z‖ * ‖v‖ := by ring
  have hball_int : ∀ (x₀ : Fin N → E3) (r : ℝ),
      Integrable ((Metric.closedBall x₀ r).indicator (fun z => ‖u z‖)) volume := by
    intro x₀ r
    have hK_meas : MeasurableSet (Metric.closedBall x₀ r) := measurableSet_closedBall
    have hK_fin : volume (Metric.closedBall x₀ r) < ⊤ := (isCompact_closedBall _ _).measure_lt_top
    have h1 : MemLp ((Metric.closedBall x₀ r).indicator (fun _ : Fin N → E3 => (1 : ℝ))) 2 volume := by
      have : Fact (volume (Metric.closedBall x₀ r) < ⊤) := ⟨hK_fin⟩
      exact memLp_indicator_const 2 hK_meas (1 : ℝ) (Or.inr hK_fin.ne)
    have hmul := h1.integrable_mul hu.norm
    convert hmul using 1
    ext z; by_cases hz : z ∈ Metric.closedBall x₀ r <;> simp [hz]
  have hmkL_aem : ∀ x : Fin N → E3, AEStronglyMeasurable (mkL x) volume := by
    intro x
    have h1 : Continuous (fun z : Fin N → E3 => fderiv ℝ (moll δ hδ) (x - z)) :=
      hfd_cont.comp (continuous_const.sub continuous_id)
    have hsm : StronglyMeasurable (fun z : Fin N → E3 =>
        (fderiv ℝ (moll δ hδ) (x - z)).smulRight (hu.aestronglyMeasurable.mk u z)) :=
      (continuous_smulRight_clm (E := Fin N → E3)).comp_stronglyMeasurable
        (h1.stronglyMeasurable.prodMk hu.aestronglyMeasurable.stronglyMeasurable_mk)
    refine hsm.aestronglyMeasurable.congr ?_
    filter_upwards [hu.aestronglyMeasurable.ae_eq_mk.symm] with z hz
    simp [mkL, hz]
  have hhas : ∀ x₀ : Fin N → E3,
      HasFDerivAt (conv δ hδ u) (∫ z : Fin N → E3, mkL x₀ z) x₀ := by
    intro x₀
    have heq : conv δ hδ u = fun x => ∫ z : Fin N → E3, (moll δ hδ (x - z) : ℂ) * u z :=
      funext (conv_eq_swap δ hδ u)
    rw [heq]
    let K : Set (Fin N → E3) := Metric.closedBall x₀ (δ + 1)
    let bound : (Fin N → E3) → ℝ := fun z => max B 0 * K.indicator (fun z => ‖u z‖) z
    have hbound_int : Integrable bound volume := (hball_int x₀ (δ + 1)).const_mul (max B 0)
    have hF_meas : ∀ x : Fin N → E3,
        AEStronglyMeasurable (fun z => (moll δ hδ (x - z) : ℂ) * u z) volume :=
      fun x => ((Complex.continuous_ofReal.comp (hcd.continuous.comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable).mul hu.aestronglyMeasurable
    have hF_int : Integrable (fun z => (moll δ hδ (x₀ - z) : ℂ) * u z) volume := by
      refine ((hball_int x₀ (δ + 1)).const_mul (max C 0)).mono' (hF_meas x₀)
        (Eventually.of_forall (fun z => ?_))
      by_cases hz : z ∈ K
      · rw [Set.indicator_of_mem hz, norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_right ((hC _).trans (le_max_left _ _)) (norm_nonneg _)
      · have hgt : δ < ‖x₀ - z‖ := by
          have h1 : δ + 1 < ‖z - x₀‖ := by simpa [K, Metric.mem_closedBall, dist_eq_norm] using hz
          rw [norm_sub_rev] at h1; linarith
        simp [hzero _ hgt.le]
        exact mul_nonneg (le_max_right C 0) (Set.indicator_nonneg (fun _ _ => norm_nonneg _) _)
    have hF'_meas : AEStronglyMeasurable (mkL x₀) volume := hmkL_aem x₀
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Metric.ball x₀ 1) (bound := bound)
      (Metric.ball_mem_nhds x₀ zero_lt_one) (Eventually.of_forall hF_meas) hF_int hF'_meas
    · refine Eventually.of_forall (fun z x hx => ?_)
      have hxz : ‖x - x₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hx
      by_cases hz : z ∈ K
      · dsimp [bound]; rw [Set.indicator_of_mem hz]
        exact (hmkL_norm x z).trans
          (mul_le_mul_of_nonneg_right ((hB _).trans (le_max_left _ _)) (norm_nonneg _))
      · have hgt : δ < ‖x - z‖ := by
          have h1 : δ + 1 < ‖z - x₀‖ := by simpa [K, Metric.mem_closedBall, dist_eq_norm] using hz
          have htri : ‖z - x₀‖ ≤ ‖x - z‖ + ‖x - x₀‖ := by
            calc ‖z - x₀‖ = ‖(z - x) + (x - x₀)‖ := by congr 1; abel
              _ ≤ ‖z - x‖ + ‖x - x₀‖ := norm_add_le _ _
              _ = ‖x - z‖ + ‖x - x₀‖ := by rw [norm_sub_rev]
          linarith
        have hfd0 : fderiv ℝ (moll δ hδ) (x - z) = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hmem
          have hmem' : x - z ∈ tsupport (moll δ hδ) := tsupport_fderiv_subset ℝ hmem
          let b : ContDiffBump (0 : Fin N → E3) := ⟨δ / 2, δ, by linarith, by linarith⟩
          have : x - z ∈ Metric.closedBall (0 : Fin N → E3) δ := by
            rwa [moll, b.tsupport_normed_eq] at hmem'
          have : ‖x - z‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using this
          linarith
        simp [bound, mkL, hfd0]
        exact mul_nonneg (le_max_right B 0) (Set.indicator_nonneg (fun _ _ => norm_nonneg _) _)
    · exact hbound_int
    · refine Eventually.of_forall (fun z x _ => ?_)
      have hsub : HasFDerivAt (fun y : Fin N → E3 => y - z) (ContinuousLinearMap.id ℝ (Fin N → E3)) x :=
        (hasFDerivAt_id (𝕜 := ℝ) x).sub_const z
      have hd1 : HasFDerivAt (fun y : Fin N → E3 => moll δ hδ (y - z)) (fderiv ℝ (moll δ hδ) (x - z)) x := by
        have h := (hcd.differentiable (by norm_num) (x - z)).hasFDerivAt.comp x hsub
        rwa [ContinuousLinearMap.comp_id] at h
      have hd2 := hd1.smul_const (u z)
      convert hd2 using 1
      ext y; simp [Complex.real_smul]
  have hL_cont : Continuous (fun x => ∫ z : Fin N → E3, mkL x z) := by
    rw [continuous_iff_continuousAt]
    intro x₀
    let K : Set (Fin N → E3) := Metric.closedBall x₀ (δ + 1)
    let bound : (Fin N → E3) → ℝ := fun z => max B 0 * K.indicator (fun z => ‖u z‖) z
    have hbound_int : Integrable bound volume := (hball_int x₀ (δ + 1)).const_mul (max B 0)
    have hcont_ball : ContinuousOn (fun x => ∫ z : Fin N → E3, mkL x z) (Metric.ball x₀ 1) := by
      have : Continuous (fun x : Metric.ball x₀ 1 => ∫ z : Fin N → E3, mkL x.val z) := by
        apply continuous_of_dominated (bound := bound)
        · intro x
          exact hmkL_aem x.val
        · intro x
          refine Eventually.of_forall (fun z => ?_)
          have hxz : ‖x.val - x₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp x.property
          by_cases hz : z ∈ K
          · dsimp [bound]; rw [Set.indicator_of_mem hz]
            exact (hmkL_norm x.val z).trans
              (mul_le_mul_of_nonneg_right ((hB _).trans (le_max_left _ _)) (norm_nonneg _))
          · have hgt : δ < ‖x.val - z‖ := by
              have h1 : δ + 1 < ‖z - x₀‖ := by simpa [K, Metric.mem_closedBall, dist_eq_norm] using hz
              have htri : ‖z - x₀‖ ≤ ‖x.val - z‖ + ‖x.val - x₀‖ := by
                calc ‖z - x₀‖ = ‖(z - x.val) + (x.val - x₀)‖ := by congr 1; abel
                  _ ≤ ‖z - x.val‖ + ‖x.val - x₀‖ := norm_add_le _ _
                  _ = ‖x.val - z‖ + ‖x.val - x₀‖ := by rw [norm_sub_rev]
              linarith
            have hfd0 : fderiv ℝ (moll δ hδ) (x.val - z) = 0 := by
              apply image_eq_zero_of_notMem_tsupport
              intro hmem
              have hmem' : x.val - z ∈ tsupport (moll δ hδ) := tsupport_fderiv_subset ℝ hmem
              let b : ContDiffBump (0 : Fin N → E3) := ⟨δ / 2, δ, by linarith, by linarith⟩
              have : x.val - z ∈ Metric.closedBall (0 : Fin N → E3) δ := by
                rwa [moll, b.tsupport_normed_eq] at hmem'
              have : ‖x.val - z‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using this
              linarith
            simp [bound, mkL, hfd0]
            exact mul_nonneg (le_max_right B 0) (Set.indicator_nonneg (fun _ _ => norm_nonneg _) _)
        · exact hbound_int
        · refine Eventually.of_forall (fun z => ?_)
          have h1 : Continuous (fun x : Metric.ball x₀ 1 => fderiv ℝ (moll δ hδ) (x.val - z)) :=
            hfd_cont.comp (continuous_subtype_val.sub continuous_const)
          exact continuous_smulRight_clm.comp (h1.prodMk continuous_const)
      exact continuousOn_iff_continuous_domRestrict.mpr this
    exact hcont_ball.continuousAt (Metric.ball_mem_nhds x₀ zero_lt_one)
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨fun x => (hhas x).differentiableAt, ?_⟩, ?_⟩
  · simpa [funext fun x => (hhas x).fderiv] using hL_cont
  · intro x v
    rw [(hhas x).fderiv]
    have hint_L : Integrable (mkL x) volume := by
      have hm : AEStronglyMeasurable (mkL x) volume := hmkL_aem x
      refine ((hball_int x δ).const_mul (max B 0)).mono' hm (Eventually.of_forall (fun z => ?_))
      by_cases hz : z ∈ Metric.closedBall x δ
      · rw [Set.indicator_of_mem hz]
        exact (hmkL_norm x z).trans
          (mul_le_mul_of_nonneg_right ((hB _).trans (le_max_left _ _)) (norm_nonneg _))
      · have hgt : δ < ‖x - z‖ := by
          have h1 : δ < ‖z - x‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
          rwa [norm_sub_rev] at h1
        have hfd0 : fderiv ℝ (moll δ hδ) (x - z) = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hmem
          have hmem' : x - z ∈ tsupport (moll δ hδ) := tsupport_fderiv_subset ℝ hmem
          let b : ContDiffBump (0 : Fin N → E3) := ⟨δ / 2, δ, by linarith, by linarith⟩
          have : x - z ∈ Metric.closedBall (0 : Fin N → E3) δ := by
            rwa [moll, b.tsupport_normed_eq] at hmem'
          have : ‖x - z‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using this
          linarith
        simp [mkL, hfd0]
        exact mul_nonneg (le_max_right B 0) (Set.indicator_nonneg (fun _ _ => norm_nonneg _) _)
    rw [ContinuousLinearMap.integral_apply hint_L v]
    apply integral_congr_ae
    exact Eventually.of_forall (fun z => hmkL_apply x z v)

private lemma conv_fderiv_eq_conv_weakGrad {N : ℕ} (δ : ℝ) (hδ : 0 < δ)
    {u : (Fin N → E3) → ℂ} {h : Fin N → Fin 3 → (Fin N → E3) → ℂ}
    (hu : MemLp u 2)
    (hwg : ∀ φ : (Fin N → E3) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∀ i a,
      ∫ x, u x * (fderiv ℝ φ x (dir i a) : ℂ) = -∫ x, h i a x * (φ x : ℂ))
    (x : Fin N → E3) (i : Fin N) (a : Fin 3) :
    fderiv ℝ (conv δ hδ u) x (dir i a) = conv δ hδ (h i a) x := by
  obtain ⟨hcd, hsupp, _, _, _⟩ := moll_props (N := N) δ hδ
  rw [(conv_contDiff_and_fderiv δ hδ hu).2 x (dir i a), conv_eq_swap]
  let φ : (Fin N → E3) → ℝ := fun z => moll δ hδ (x - z)
  have hφ_cd : ContDiff ℝ 1 φ := hcd.comp (contDiff_const.sub contDiff_id)
  have hφ_supp : HasCompactSupport φ := by
    let b : ContDiffBump (0 : Fin N → E3) := ⟨δ / 2, δ, by linarith, by linarith⟩
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x δ)
    intro z hz
    rw [Function.mem_support] at hz
    have hm : x - z ∈ tsupport (moll δ hδ) := subset_tsupport _ hz
    have : x - z ∈ Metric.closedBall (0 : Fin N → E3) δ := by
      rwa [moll, b.tsupport_normed_eq] at hm
    simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using this
  have hφ_fd : ∀ z, fderiv ℝ φ z (dir i a) = -fderiv ℝ (moll δ hδ) (x - z) (dir i a) := by
    intro z
    have hsub : HasFDerivAt (fun w : Fin N → E3 => x - w) (-ContinuousLinearMap.id ℝ (Fin N → E3)) z := by
      simpa using (hasFDerivAt_id (𝕜 := ℝ) z).const_sub x
    have hd := (hcd.differentiable (by norm_num) (x - z)).hasFDerivAt.comp z hsub
    change fderiv ℝ (moll δ hδ ∘ fun w => x - w) z (dir i a) = _
    rw [hd.fderiv]
    simp
  have h := hwg φ hφ_cd hφ_supp i a
  have h1 : ∫ z, (fderiv ℝ (moll δ hδ) (x - z) (dir i a) : ℂ) * u z =
      -∫ z, u z * (fderiv ℝ φ z (dir i a) : ℂ) := by
    rw [← integral_neg]
    apply integral_congr_ae
    exact Eventually.of_forall (fun z => by dsimp only; rw [hφ_fd z]; push_cast; ring)
  rw [h1, h, neg_neg]
  apply integral_congr_ae
  exact Eventually.of_forall (fun z => by simp [φ, mul_comm])

private lemma conv_l2_bound {N : ℕ} (δ : ℝ) (hδ : 0 < δ)
    {u : (Fin N → E3) → ℂ} (hu : MemLp u 2) :
    MemLp (conv δ hδ u) 2 ∧ ∫ x : Fin N → E3, ‖conv δ hδ u x‖ ^ 2 ≤ ∫ x : Fin N → E3, ‖u x‖ ^ 2 := by
  obtain ⟨hcd, hsupp, hnn, hint1, hzero⟩ := moll_props (N := N) δ hδ
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hcd.continuous
  let u' := hu.aestronglyMeasurable.mk u
  have hu'_sm : StronglyMeasurable u' := hu.aestronglyMeasurable.stronglyMeasurable_mk
  have hu'_ae : u =ᵐ[volume] u' := hu.aestronglyMeasurable.ae_eq_mk
  have hu'_mem : MemLp u' 2 := hu.ae_eq hu'_ae
  have hconv_eq : ∀ x, conv δ hδ u x = conv δ hδ u' x := by
    intro x
    apply integral_congr_ae
    have hqmp := Measure.measurePreserving_sub_left volume x
    filter_upwards [hqmp.quasiMeasurePreserving.ae_eq_comp hu'_ae] with y hy
    dsimp only [Function.comp_def] at hy
    rw [hy]
  have hpt : ∀ x, ENNReal.ofReal (‖conv δ hδ u' x‖ ^ 2) ≤
      ∫⁻ y, ENNReal.ofReal (moll δ hδ y * ‖u' (x - y)‖ ^ 2) := by
    intro x
    have hsqrt_m : MemLp (fun y : Fin N → E3 => Real.sqrt (moll δ hδ y)) 2 volume := by
      rw [memLp_two_iff_integrable_sq_norm (hcd.continuous.sqrt.aestronglyMeasurable)]
      have hint_m : Integrable (moll (N := N) δ hδ) volume :=
        hcd.continuous.integrable_of_hasCompactSupport hsupp
      refine hint_m.congr (Eventually.of_forall (fun y => ?_))
      dsimp only
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hnn y)]
    have hshift_u : MemLp (fun y => u' (x - y)) 2 volume :=
      hu'_mem.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
    have hconj : Real.HolderConjugate 2 2 := by constructor <;> norm_num
    have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    have hcs_r : MemLp (fun y : Fin N → E3 => Real.sqrt (moll δ hδ y) * ‖u' (x - y)‖) 2 volume := by
      have hmr : AEStronglyMeasurable (fun y : Fin N → E3 => Real.sqrt (moll δ hδ y) * ‖u' (x - y)‖) volume :=
        hsqrt_m.aestronglyMeasurable.mul hshift_u.norm.aestronglyMeasurable
      rw [memLp_two_iff_integrable_sq_norm hmr]
      have hsm_le : ∀ y, ‖Real.sqrt (moll δ hδ y) * ‖u' (x - y)‖‖ ^ 2 ≤
          max C 0 * ‖u' (x - y)‖ ^ 2 := by
        intro y
        rw [Real.norm_of_nonneg (by positivity), mul_pow, Real.sq_sqrt (hnn y)]
        exact mul_le_mul_of_nonneg_right ((le_trans (le_abs_self _) (hC y)).trans (le_max_left _ _)) (sq_nonneg _)
      exact (hshift_u.norm.integrable_sq.const_mul (max C 0)).mono' (hmr.norm.pow 2)
        (Eventually.of_forall (fun y => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsm_le y))
    have hsqrt_m' : MemLp (fun y : Fin N → E3 => Real.sqrt (moll δ hδ y)) (ENNReal.ofReal 2) volume := by
      simpa [h2] using hsqrt_m
    have hcs_r' : MemLp (fun y : Fin N → E3 => Real.sqrt (moll δ hδ y) * ‖u' (x - y)‖) (ENNReal.ofReal 2) volume := by
      simpa [h2] using hcs_r
    have hcs := integral_mul_norm_le_Lp_mul_Lq hconj hsqrt_m' hcs_r'
    have hsq_le : ‖conv δ hδ u' x‖ ^ 2 ≤ ∫ y, moll δ hδ y * ‖u' (x - y)‖ ^ 2 := by
      have h1 : ‖conv δ hδ u' x‖ ≤ ∫ y, moll δ hδ y * ‖u' (x - y)‖ := by
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        apply integral_congr_ae
        exact Eventually.of_forall (fun y => by
          dsimp only
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnn y)])
      have h2' : ∫ y, moll δ hδ y * ‖u' (x - y)‖ =
          ∫ y, ‖Real.sqrt (moll δ hδ y)‖ * ‖Real.sqrt (moll δ hδ y) * ‖u' (x - y)‖‖ := by
        apply integral_congr_ae
        refine Eventually.of_forall (fun y => ?_)
        dsimp only
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by positivity),
          ← mul_assoc, Real.mul_self_sqrt (hnn y)]
      have hl : (∫ y : Fin N → E3, ‖Real.sqrt (moll δ hδ y)‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) = 1 := by
        have heq : ∫ y : Fin N → E3, ‖Real.sqrt (moll δ hδ y)‖ ^ (2 : ℝ) = ∫ y : Fin N → E3, moll δ hδ y := by
          apply integral_congr_ae; refine Eventually.of_forall (fun y => ?_)
          dsimp only
          rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; norm_cast; exact Real.sq_sqrt (hnn y)
        rw [heq, hint1, Real.one_rpow]
      have hr : (∫ y, ‖Real.sqrt (moll δ hδ y) * ‖u' (x - y)‖‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) =
          Real.sqrt (∫ y, moll δ hδ y * ‖u' (x - y)‖ ^ 2) := by
        rw [Real.sqrt_eq_rpow]; congr 1
        apply integral_congr_ae; refine Eventually.of_forall (fun y => ?_)
        dsimp only
        rw [Real.norm_of_nonneg (by positivity)]; norm_cast
        rw [mul_pow, Real.sq_sqrt (hnn y)]
      rw [h2'] at h1
      rw [hl, one_mul, hr] at hcs
      have hle := h1.trans hcs
      nlinarith [norm_nonneg (conv δ hδ u' x),
        Real.sq_sqrt (integral_nonneg (μ := volume) (fun y : Fin N → E3 => mul_nonneg (hnn y) (sq_nonneg ‖u' (x - y)‖)))]
    have hint_y : Integrable (fun y => moll δ hδ y * ‖u' (x - y)‖ ^ 2) volume :=
      (hshift_u.norm.integrable_sq.const_mul (max C 0)).mono'
        (hcd.continuous.aestronglyMeasurable.mul hshift_u.norm.integrable_sq.aestronglyMeasurable)
        (Eventually.of_forall (fun y => by
          rw [Real.norm_of_nonneg (mul_nonneg (hnn y) (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_right ((le_trans (le_abs_self _) (hC y)).trans (le_max_left _ _)) (sq_nonneg _)))
    calc ENNReal.ofReal (‖conv δ hδ u' x‖ ^ 2)
        ≤ ENNReal.ofReal (∫ y, moll δ hδ y * ‖u' (x - y)‖ ^ 2) := ENNReal.ofReal_le_ofReal hsq_le
      _ = ∫⁻ y, ENNReal.ofReal (moll δ hδ y * ‖u' (x - y)‖ ^ 2) :=
          ofReal_integral_eq_lintegral_ofReal hint_y
            (Eventually.of_forall (fun y => mul_nonneg (hnn y) (sq_nonneg _)))
  have hmeas_xy : Measurable (fun p : (Fin N → E3) × (Fin N → E3) =>
      ENNReal.ofReal (moll δ hδ p.2 * ‖u' (p.1 - p.2)‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      ((hcd.continuous.measurable.comp measurable_snd).mul
        ((hu'_sm.measurable.comp (measurable_fst.sub measurable_snd)).norm.pow_const 2))
  have hlin_le : ∫⁻ x, ENNReal.ofReal (‖conv δ hδ u x‖ ^ 2) ≤
      ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2) := by
    calc ∫⁻ x, ENNReal.ofReal (‖conv δ hδ u x‖ ^ 2)
        = ∫⁻ x, ENNReal.ofReal (‖conv δ hδ u' x‖ ^ 2) := by
          apply lintegral_congr; intro x; rw [hconv_eq]
      _ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (moll δ hδ y * ‖u' (x - y)‖ ^ 2) := lintegral_mono hpt
      _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (moll δ hδ y * ‖u' (x - y)‖ ^ 2) :=
          lintegral_lintegral_swap hmeas_xy.aemeasurable
      _ = ∫⁻ y, ENNReal.ofReal (moll δ hδ y) * ∫⁻ x, ENNReal.ofReal (‖u' x‖ ^ 2) := by
          apply lintegral_congr; intro y
          simp_rw [ENNReal.ofReal_mul (hnn y)]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (‖u' x‖ ^ 2)) y]
      _ = (∫⁻ y, ENNReal.ofReal (moll δ hδ y)) * ∫⁻ x, ENNReal.ofReal (‖u' x‖ ^ 2) :=
          lintegral_mul_const _ (ENNReal.measurable_ofReal.comp hcd.continuous.measurable)
      _ = ∫⁻ x, ENNReal.ofReal (‖u' x‖ ^ 2) := by
          rw [← ofReal_integral_eq_lintegral_ofReal
            (hcd.continuous.integrable_of_hasCompactSupport hsupp) (Eventually.of_forall hnn),
            hint1, ENNReal.ofReal_one, one_mul]
      _ = ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2) := by
          apply lintegral_congr_ae
          filter_upwards [hu'_ae] with x hx; rw [hx]
  have hmem : MemLp (conv δ hδ u) 2 :=
    memLp_two_of_lintegral_sq_lt_top
      (conv_contDiff_and_fderiv δ hδ hu).1.continuous.aestronglyMeasurable
      (lt_of_le_of_lt hlin_le (by rw [lintegral_ofReal_sq_eq hu]; exact ENNReal.ofReal_lt_top))
  refine ⟨hmem, ?_⟩
  rw [lintegral_ofReal_sq_eq hmem, lintegral_ofReal_sq_eq hu] at hlin_le
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg (fun _ => sq_nonneg _))).mp hlin_le

private lemma tendsto_conv_l2 {N : ℕ} {u : (Fin N → E3) → ℂ} (hu : MemLp u 2) :
    Tendsto (fun k : ℕ => ∫ x : Fin N → E3,
      ‖conv (1 / ((k : ℝ) + 1)) (by positivity) u x - u x‖ ^ 2) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htr := Metric.tendsto_nhds.mp (tendsto_l2_sub_right hu) (ε / 2) (by linarith)
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp htr
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / r)
  refine ⟨K, fun k hk => ?_⟩
  let δ : ℝ := 1 / ((k : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < r := by
    dsimp [δ]
    have h1 : 1 / r < (k : ℝ) + 1 := by
      have : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have h2 : 0 < (k : ℝ) + 1 := by positivity
    exact (div_lt_iff₀ h2).mpr (by
      have := (div_lt_iff₀ hr_pos).mp h1
      linarith)
  obtain ⟨hcd, hsupp, hnn, hint1, hzero⟩ := moll_props (N := N) δ hδ_pos
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hcd.continuous
  let u' := hu.aestronglyMeasurable.mk u
  have hu'_sm : StronglyMeasurable u' := hu.aestronglyMeasurable.stronglyMeasurable_mk
  have hu'_ae : u =ᵐ[volume] u' := hu.aestronglyMeasurable.ae_eq_mk
  have hu'_mem : MemLp u' 2 := hu.ae_eq hu'_ae
  have hdiff_eq : ∀ᵐ x ∂volume, conv δ hδ_pos u x - u x =
      ∫ y : Fin N → E3, (moll δ hδ_pos y : ℂ) * (u' (x - y) - u' x) := by
    filter_upwards [hu'_ae] with x hx
    have hconv_eq : conv δ hδ_pos u x = conv δ hδ_pos u' x := by
      apply integral_congr_ae
      filter_upwards [(Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp hu'_ae] with y hy
      dsimp only [Function.comp_def] at hy
      rw [hy]
    rw [hconv_eq, hx]
    have h1 : ∫ y : Fin N → E3, (moll δ hδ_pos y : ℂ) * u' x = u' x := by
      rw [integral_mul_const]
      have : ∫ y : Fin N → E3, (moll δ hδ_pos y : ℂ) = ((∫ y : Fin N → E3, moll δ hδ_pos y : ℝ) : ℂ) :=
        integral_ofReal
      rw [this, hint1, Complex.ofReal_one, one_mul]
    have hI1 : Integrable (fun y => (moll δ hδ_pos y : ℂ) * u' (x - y)) volume := by
      have hsh := hu'_mem.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
      have hm_mem : MemLp (fun y : Fin N → E3 => (moll δ hδ_pos y : ℂ)) 2 volume := by
        have hmc : AEStronglyMeasurable (fun y : Fin N → E3 => (moll δ hδ_pos y : ℂ)) volume :=
          (Complex.continuous_ofReal.comp hcd.continuous).aestronglyMeasurable
        rw [memLp_two_iff_integrable_sq_norm hmc]
        exact ((Complex.continuous_ofReal.comp hcd.continuous).norm.pow 2).integrable_of_hasCompactSupport
          (μ := volume)
          (by
            apply HasCompactSupport.of_support_subset_isCompact hsupp.isCompact
            intro y hy; rw [Function.mem_support] at hy
            exact subset_tsupport (moll δ hδ_pos) (by intro h0; simp [h0] at hy))
      exact hm_mem.integrable_mul hsh
    have hI2 : Integrable (fun y => (moll δ hδ_pos y : ℂ) * u' x) volume :=
      (Complex.continuous_ofReal.comp hcd.continuous).integrable_of_hasCompactSupport
        (hsupp.comp_left Complex.ofReal_zero) |>.mul_const (u' x)
    conv_lhs => rw [← h1, conv, ← integral_sub hI1 hI2]
    apply integral_congr_ae
    exact Eventually.of_forall (fun y => by ring)
  have hpt : ∀ᵐ x ∂volume, ENNReal.ofReal (‖conv δ hδ_pos u x - u x‖ ^ 2) ≤
      ∫⁻ y, ENNReal.ofReal (moll δ hδ_pos y * ‖u' (x - y) - u' x‖ ^ 2) := by
    filter_upwards [hdiff_eq] with x hx
    rw [hx]
    have hsh := hu'_mem.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
    have hsqrt_m : MemLp (fun y : Fin N → E3 => Real.sqrt (moll δ hδ_pos y)) 2 volume := by
      rw [memLp_two_iff_integrable_sq_norm (hcd.continuous.sqrt.aestronglyMeasurable)]
      have hint_m : Integrable (moll (N := N) δ hδ_pos) volume :=
        hcd.continuous.integrable_of_hasCompactSupport hsupp
      exact hint_m.congr (Eventually.of_forall (fun y => by
        dsimp only
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hnn y)]))
    have hcs_r : MemLp (fun y => Real.sqrt (moll δ hδ_pos y) * ‖u' (x - y) - u' x‖) 2 volume := by
      have hm_r : AEStronglyMeasurable (fun y => Real.sqrt (moll δ hδ_pos y) * ‖u' (x - y) - u' x‖) volume :=
        hsqrt_m.aestronglyMeasurable.mul (hsh.aestronglyMeasurable.sub aestronglyMeasurable_const).norm
      rw [memLp_two_iff_integrable_sq_norm hm_r]
      have hdom : Integrable (fun y => 2 * (moll δ hδ_pos y * ‖u' (x - y)‖ ^ 2 + moll δ hδ_pos y * ‖u' x‖ ^ 2)) volume := by
        refine (Integrable.add ?_ ?_).const_mul 2
        · exact (hsh.norm.integrable_sq.const_mul (max C 0)).mono'
            (hcd.continuous.aestronglyMeasurable.mul hsh.norm.integrable_sq.aestronglyMeasurable)
            (Eventually.of_forall (fun y => by
              rw [Real.norm_of_nonneg (mul_nonneg (hnn y) (sq_nonneg _))]
              exact mul_le_mul_of_nonneg_right ((le_trans (le_abs_self _) (hC y)).trans (le_max_left _ _)) (sq_nonneg _)))
        · exact (hcd.continuous.integrable_of_hasCompactSupport hsupp).mul_const (‖u' x‖ ^ 2)
      refine hdom.mono' (hm_r.norm.pow 2) (Eventually.of_forall (fun y => ?_))
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity),
        mul_pow, Real.sq_sqrt (hnn y)]
      have htri : ‖u' (x - y) - u' x‖ ^ 2 ≤ 2 * (‖u' (x - y)‖ ^ 2 + ‖u' x‖ ^ 2) :=
        (by nlinarith [norm_sub_le (u' (x - y)) (u' x), norm_nonneg (u' (x - y) - u' x)] :
          ‖u' (x - y) - u' x‖ ^ 2 ≤ (‖u' (x - y)‖ + ‖u' x‖) ^ 2).trans (sq_add_le_two _ _)
      nlinarith [hnn y]
    have hint_y : Integrable (fun y => moll δ hδ_pos y * ‖u' (x - y) - u' x‖ ^ 2) volume := by
      convert hcs_r.norm.integrable_sq using 1
      ext y; rw [Real.norm_of_nonneg (by positivity), mul_pow, Real.sq_sqrt (hnn y)]
    have hconj : Real.HolderConjugate 2 2 := by constructor <;> norm_num
    have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    have hsqrt_m' : MemLp (fun y : Fin N → E3 => Real.sqrt (moll δ hδ_pos y)) (ENNReal.ofReal 2) volume := by
      simpa [h2] using hsqrt_m
    have hcs_r' : MemLp (fun y : Fin N → E3 => Real.sqrt (moll δ hδ_pos y) * ‖u' (x - y) - u' x‖) (ENNReal.ofReal 2) volume := by
      simpa [h2] using hcs_r
    have hcs := integral_mul_norm_le_Lp_mul_Lq hconj hsqrt_m' hcs_r'
    have hsq_le : ‖∫ y, (moll δ hδ_pos y : ℂ) * (u' (x - y) - u' x)‖ ^ 2 ≤
        ∫ y, moll δ hδ_pos y * ‖u' (x - y) - u' x‖ ^ 2 := by
      have h1 : ‖∫ y, (moll δ hδ_pos y : ℂ) * (u' (x - y) - u' x)‖ ≤
          ∫ y, moll δ hδ_pos y * ‖u' (x - y) - u' x‖ := by
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        apply integral_congr_ae; exact Eventually.of_forall (fun y => by
          dsimp only
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnn y)])
      have h2' : ∫ y, moll δ hδ_pos y * ‖u' (x - y) - u' x‖ =
          ∫ y, ‖Real.sqrt (moll δ hδ_pos y)‖ * ‖Real.sqrt (moll δ hδ_pos y) * ‖u' (x - y) - u' x‖‖ := by
        apply integral_congr_ae; refine Eventually.of_forall (fun y => ?_)
        dsimp only
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by positivity),
          ← mul_assoc, Real.mul_self_sqrt (hnn y)]
      have hl : (∫ y : Fin N → E3, ‖Real.sqrt (moll δ hδ_pos y)‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) = 1 := by
        have heq : ∫ y : Fin N → E3, ‖Real.sqrt (moll δ hδ_pos y)‖ ^ (2 : ℝ) = ∫ y : Fin N → E3, moll δ hδ_pos y := by
          apply integral_congr_ae; refine Eventually.of_forall (fun y => ?_)
          dsimp only
          rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; norm_cast; exact Real.sq_sqrt (hnn y)
        rw [heq, hint1, Real.one_rpow]
      have hr' : (∫ y, ‖Real.sqrt (moll δ hδ_pos y) * ‖u' (x - y) - u' x‖‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) =
          Real.sqrt (∫ y, moll δ hδ_pos y * ‖u' (x - y) - u' x‖ ^ 2) := by
        rw [Real.sqrt_eq_rpow]; congr 1
        apply integral_congr_ae; refine Eventually.of_forall (fun y => ?_)
        dsimp only
        rw [Real.norm_of_nonneg (by positivity)]; norm_cast
        rw [mul_pow, Real.sq_sqrt (hnn y)]
      rw [h2'] at h1; rw [hl, one_mul, hr'] at hcs
      have hle := h1.trans hcs
      nlinarith [norm_nonneg (∫ y, (moll δ hδ_pos y : ℂ) * (u' (x - y) - u' x)),
        Real.sq_sqrt (integral_nonneg (μ := volume) (fun y : Fin N → E3 => mul_nonneg (hnn y) (sq_nonneg ‖u' (x - y) - u' x‖)))]
    calc ENNReal.ofReal (‖∫ y, (moll δ hδ_pos y : ℂ) * (u' (x - y) - u' x)‖ ^ 2)
        ≤ ENNReal.ofReal (∫ y, moll δ hδ_pos y * ‖u' (x - y) - u' x‖ ^ 2) :=
          ENNReal.ofReal_le_ofReal hsq_le
      _ = ∫⁻ y, ENNReal.ofReal (moll δ hδ_pos y * ‖u' (x - y) - u' x‖ ^ 2) :=
          ofReal_integral_eq_lintegral_ofReal hint_y
            (Eventually.of_forall (fun y => mul_nonneg (hnn y) (sq_nonneg _)))
  have hmeas_xy : Measurable (fun p : (Fin N → E3) × (Fin N → E3) =>
      ENNReal.ofReal (moll δ hδ_pos p.2 * ‖u' (p.1 - p.2) - u' p.1‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      ((hcd.continuous.measurable.comp measurable_snd).mul
        (((hu'_sm.measurable.comp (measurable_fst.sub measurable_snd)).sub
          (hu'_sm.measurable.comp measurable_fst)).norm.pow_const 2))
  have hlin_le : ∫⁻ x, ENNReal.ofReal (‖conv δ hδ_pos u x - u x‖ ^ 2) ≤ ENNReal.ofReal (ε / 2) := by
    calc ∫⁻ x, ENNReal.ofReal (‖conv δ hδ_pos u x - u x‖ ^ 2)
        ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (moll δ hδ_pos y * ‖u' (x - y) - u' x‖ ^ 2) :=
          lintegral_mono_ae hpt
      _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (moll δ hδ_pos y * ‖u' (x - y) - u' x‖ ^ 2) :=
          lintegral_lintegral_swap hmeas_xy.aemeasurable
      _ = ∫⁻ y, ENNReal.ofReal (moll δ hδ_pos y) * ∫⁻ x, ENNReal.ofReal (‖u (x - y) - u x‖ ^ 2) := by
          apply lintegral_congr; intro y
          simp_rw [ENNReal.ofReal_mul (hnn y)]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1; apply lintegral_congr_ae
          filter_upwards [(measurePreserving_sub_right volume y).quasiMeasurePreserving.ae_eq_comp hu'_ae,
            hu'_ae] with x hx1 hx2
          rw [show u (x - y) = u' (x - y) from hx1, hx2]
      _ ≤ ∫⁻ y, ENNReal.ofReal (moll δ hδ_pos y) * ENNReal.ofReal (ε / 2) := by
          apply lintegral_mono; intro y
          by_cases hy : δ ≤ ‖y‖
          · simp [hzero y hy]
          · apply mul_le_mul_of_nonneg_left _ bot_le
            have hmem_b : y ∈ Metric.ball (0 : Fin N → E3) r := by
              rw [Metric.mem_ball, dist_zero_right]; linarith
            have hd := hr hmem_b
            have hsh := hu.comp_measurePreserving (measurePreserving_sub_right volume y)
            change ∫⁻ x, ENNReal.ofReal (‖((u ∘ fun x => x - y) - u) x‖ ^ 2) ≤ _
            rw [lintegral_ofReal_sq_eq (hsh.sub hu)]
            apply ENNReal.ofReal_le_ofReal
            have : ∫ x, ‖u (x - y) - u x‖ ^ 2 < ε / 2 := by
              have hnn : 0 ≤ ∫ x, ‖u (x - y) - u x‖ ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
              change dist (∫ x, ‖u (x - y) - u x‖ ^ 2) 0 < ε / 2 at hd
              rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd
              exact hd
            exact this.le
      _ = (∫⁻ y, ENNReal.ofReal (moll δ hδ_pos y)) * ENNReal.ofReal (ε / 2) :=
          lintegral_mul_const _ (ENNReal.measurable_ofReal.comp hcd.continuous.measurable)
      _ = ENNReal.ofReal (ε / 2) := by
          rw [← ofReal_integral_eq_lintegral_ofReal
            (hcd.continuous.integrable_of_hasCompactSupport hsupp) (Eventually.of_forall hnn),
            hint1, ENNReal.ofReal_one, one_mul]
  have hle : ∫ x, ‖conv δ hδ_pos u x - u x‖ ^ 2 ≤ ε / 2 := by
    change ∫⁻ x, ENNReal.ofReal (‖(conv δ hδ_pos u - u) x‖ ^ 2) ≤ _ at hlin_le
    rw [lintegral_ofReal_sq_eq ((conv_l2_bound δ hδ_pos hu).1.sub hu)] at hlin_le
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlin_le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
  linarith

private lemma conv_hasCompactSupport {N : ℕ} (δ : ℝ) (hδ : 0 < δ)
    {u : (Fin N → E3) → ℂ} {R : ℝ} (hzero : ∀ z, R ≤ ‖z‖ → u z = 0) :
    HasCompactSupport (conv δ hδ u) := by
  obtain ⟨_, _, _, _, hmzero⟩ := moll_props (N := N) δ hδ
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin N → E3) (max R 0 + δ))
  intro x hx
  rw [Function.mem_support] at hx
  by_contra hxout
  have hgt : max R 0 + δ < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hxout
  apply hx
  unfold conv
  apply integral_eq_zero_of_ae
  refine Eventually.of_forall (fun y => ?_)
  by_cases hy : δ ≤ ‖y‖
  · simp [hmzero y hy]
  · have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
      calc ‖x‖ = ‖(x - y) + y‖ := by congr 1; abel
        _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
    have hge : R ≤ ‖x - y‖ := by linarith [le_max_left R 0]
    simp [hzero (x - y) hge]

private lemma cc1_approx_h1 {N : ℕ} {u : (Fin N → E3) → ℂ}
    {h : Fin N → Fin 3 → (Fin N → E3) → ℂ}
    (hu : MemLp u 2) (hh : ∀ i a, MemLp (h i a) 2)
    (hwg : ∀ φ : (Fin N → E3) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∀ i a,
      ∫ x, u x * (fderiv ℝ φ x (dir i a) : ℂ) = -∫ x, h i a x * (φ x : ℂ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : (Fin N → E3) → ℂ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧
      (∫ x, ‖φ x - u x‖ ^ 2) < ε ∧
      (∀ i a, (∫ x, ‖fderiv ℝ φ x (dir i a) - h i a x‖ ^ 2) < ε) := by
  let b : ContDiffBump (0 : Fin N → E3) := ⟨1, 2, by norm_num, by norm_num⟩
  have hb_cd : ContDiff ℝ 1 (fun x : Fin N → E3 => b x) := b.contDiff (n := 1)
  have hb_supp : HasCompactSupport (fun x : Fin N → E3 => b x) := b.hasCompactSupport
  obtain ⟨Mfd, hMfd⟩ := (hb_supp.fderiv ℝ).exists_bound_of_continuous
    (hb_cd.fderiv_right (m := 0) (by norm_num)).continuous
  let χ : ℕ → (Fin N → E3) → ℝ := fun k x => b (((k : ℝ) + 1)⁻¹ • x)
  have hχ_cd : ∀ k, ContDiff ℝ 1 (χ k) := fun k =>
    hb_cd.comp (contDiff_id.const_smul ((k : ℝ) + 1)⁻¹)
  have hχ_supp : ∀ k, HasCompactSupport (χ k) := fun k => by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin N → E3) (2 * ((k : ℝ) + 1)))
    intro x hx; rw [Function.mem_support] at hx
    by_contra hout
    have hgt : 2 * ((k : ℝ) + 1) < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hout
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hdist : 2 ≤ dist (((k : ℝ) + 1)⁻¹ • x) 0 := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
      have := (le_div_iff₀ hpos).mpr (by linarith : 2 * ((k : ℝ) + 1) ≤ ‖x‖)
      simpa [div_eq_inv_mul] using this
    exact hx (b.zero_of_le_dist hdist)
  have hχ_zero : ∀ (k : ℕ) (x : Fin N → E3), 2 * ((k : ℝ) + 1) ≤ ‖x‖ → χ k x = 0 := fun k x hx => by
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    apply b.zero_of_le_dist
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    have := (le_div_iff₀ hpos).mpr hx
    simpa [div_eq_inv_mul] using this
  have hχ_one : ∀ (k : ℕ) (x : Fin N → E3), ‖x‖ ≤ (k : ℝ) + 1 → χ k x = 1 := fun k x hx => by
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    apply b.one_of_mem_closedBall
    simp only [Metric.mem_closedBall, dist_zero_right, norm_smul]
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    have := (div_le_one hpos).mpr hx
    simpa [div_eq_inv_mul] using this
  have hχ_fd_bd : ∀ k x i a,
      ‖fderiv ℝ (χ k) x (dir i a)‖ ≤ max Mfd 0 / ((k : ℝ) + 1) := by
    intro k x i a
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hfd : fderiv ℝ (χ k) x = ((k : ℝ) + 1)⁻¹ • fderiv ℝ (fun y => b y) (((k : ℝ) + 1)⁻¹ • x) :=
      fderiv_comp_smul (f := fun y => b y) ((k : ℝ) + 1)⁻¹
    rw [hfd]
    simp only [smul_apply, smul_eq_mul, norm_mul,
      Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    have hdn : ‖dir i a‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      by_cases hj : j = i
      · subst hj; simp [dir, Pi.single_eq_same]
      · simp [dir, Pi.single_eq_of_ne hj]
    calc ((k : ℝ) + 1)⁻¹ * ‖fderiv ℝ (fun y => b y) (((k : ℝ) + 1)⁻¹ • x) (dir i a)‖
        ≤ ((k : ℝ) + 1)⁻¹ * (‖fderiv ℝ (fun y => b y) (((k : ℝ) + 1)⁻¹ • x)‖ * ‖dir i a‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (inv_nonneg.mpr hpos.le)
      _ ≤ ((k : ℝ) + 1)⁻¹ * (max Mfd 0 * 1) := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hpos.le)
          exact mul_le_mul ((hMfd _).trans (le_max_left _ _)) hdn (norm_nonneg _) (le_max_right _ _)
      _ = max Mfd 0 / ((k : ℝ) + 1) := by ring
  let uR : ℕ → (Fin N → E3) → ℂ := fun k x => (χ k x : ℂ) * u x
  let hR : ℕ → Fin N → Fin 3 → (Fin N → E3) → ℂ := fun k i a x =>
    (χ k x : ℂ) * h i a x + (fderiv ℝ (χ k) x (dir i a) : ℂ) * u x
  have hχ_mem_mul : ∀ (k : ℕ) {f : (Fin N → E3) → ℂ}, MemLp f 2 → MemLp (fun x => (χ k x : ℂ) * f x) 2 := by
    intro k f hf
    have hmf : AEStronglyMeasurable (fun x => (χ k x : ℂ) * f x) volume :=
      (Complex.continuous_ofReal.comp (hχ_cd k).continuous).aestronglyMeasurable.mul
        hf.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hmf]
    exact hf.norm.integrable_sq.mono' (hmf.norm.pow 2)
      (Eventually.of_forall (fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real,
          Real.norm_of_nonneg b.nonneg, mul_pow]
        have hle1 : (b (((k : ℝ) + 1)⁻¹ • x)) ^ 2 ≤ 1 := by
          nlinarith [b.nonneg (x := ((k : ℝ) + 1)⁻¹ • x), b.le_one (x := ((k : ℝ) + 1)⁻¹ • x)]
        nlinarith [sq_nonneg ‖f x‖]))
  have huR_mem : ∀ k, MemLp (uR k) 2 := fun k => hχ_mem_mul k hu
  have hhR_mem : ∀ k i a, MemLp (hR k i a) 2 := fun k i a => by
    apply (hχ_mem_mul k (hh i a)).add
    have hmd : AEStronglyMeasurable (fun x => (fderiv ℝ (χ k) x (dir i a) : ℂ) * u x) volume :=
      (Complex.continuous_ofReal.comp (((hχ_cd k).fderiv_right (m := 0) (by norm_num)).continuous.clm_apply
        continuous_const)).aestronglyMeasurable.mul hu.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hmd]
    refine (hu.norm.integrable_sq.const_mul ((max Mfd 0 / ((k : ℝ) + 1)) ^ 2)).mono'
      (hmd.norm.pow 2)
      (Eventually.of_forall (fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real, mul_pow]
        have h1 := hχ_fd_bd k x i a
        exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (fderiv ℝ (χ k) x (dir i a))]) (sq_nonneg _)))
  have huR_wg : ∀ k (φ : (Fin N → E3) → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ → ∀ i a,
      ∫ x, uR k x * (fderiv ℝ φ x (dir i a) : ℂ) = -∫ x, hR k i a x * (φ x : ℂ) := by
    intro k φ hφ hφs i a
    have hprod_cd : ContDiff ℝ 1 (fun x => χ k x * φ x) := (hχ_cd k).mul hφ
    have hprod_s : HasCompactSupport (fun x => χ k x * φ x) := (hχ_supp k).mul_right
    have h_eq := hwg (fun x => χ k x * φ x) hprod_cd hprod_s i a
    have hpr : ∀ x, fderiv ℝ (fun y => χ k y * φ y) x (dir i a) =
        χ k x * fderiv ℝ φ x (dir i a) + fderiv ℝ (χ k) x (dir i a) * φ x := fun x => by
      have hd := ((hχ_cd k).differentiable (by norm_num) x).hasFDerivAt.mul
        (hφ.differentiable (by norm_num) x).hasFDerivAt
      change fderiv ℝ (χ k * φ) x (dir i a) = _
      rw [hd.fderiv]; simp [mul_comm]
    have hI1 : Integrable (fun x => uR k x * (fderiv ℝ φ x (dir i a) : ℂ)) volume := by
      have hfm : MemLp (fun x => (fderiv ℝ φ x (dir i a) : ℂ)) 2 volume := by
        have hmc : AEStronglyMeasurable (fun x => (fderiv ℝ φ x (dir i a) : ℂ)) volume :=
          (Complex.continuous_ofReal.comp ((hφ.fderiv_right (m := 0) (by norm_num)).continuous.clm_apply
            continuous_const)).aestronglyMeasurable
        rw [memLp_two_iff_integrable_sq_norm hmc]
        have hcont : Continuous (fun x : Fin N → E3 => ‖fderiv ℝ φ x (dir i a)‖ ^ 2) :=
          ((hφ.fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const).norm.pow 2
        have hcs : HasCompactSupport (fun x : Fin N → E3 => ‖fderiv ℝ φ x (dir i a)‖ ^ 2) := by
          apply HasCompactSupport.of_support_subset_isCompact (hφs.fderiv_apply ℝ (dir i a)).isCompact
          intro x hx; rw [Function.mem_support] at hx
          exact subset_tsupport (fun z : Fin N → E3 => fderiv ℝ φ z (dir i a))
            (fun h0 => by dsimp only at h0; simp [h0] at hx)
        simpa [Complex.norm_real] using hcont.integrable_of_hasCompactSupport hcs
      exact (huR_mem k).integrable_mul hfm
    have hI2 : Integrable (fun x => (fderiv ℝ (χ k) x (dir i a) : ℂ) * u x * (φ x : ℂ)) volume := by
      have hfm : MemLp (fun x => (φ x : ℂ)) 2 volume := by
        have hmc : AEStronglyMeasurable (fun x => (φ x : ℂ)) volume :=
          (Complex.continuous_ofReal.comp hφ.continuous).aestronglyMeasurable
        rw [memLp_two_iff_integrable_sq_norm hmc]
        exact ((Complex.continuous_ofReal.comp hφ.continuous).norm.pow 2).integrable_of_hasCompactSupport
          (μ := volume)
          (by
            apply HasCompactSupport.of_support_subset_isCompact hφs.isCompact
            intro x hx; rw [Function.mem_support] at hx
            exact subset_tsupport φ (fun h0 => by simp [h0] at hx))
      have hu2 : MemLp (fun x => (fderiv ℝ (χ k) x (dir i a) : ℂ) * u x) 2 volume := by
        have hmd : AEStronglyMeasurable (fun x => (fderiv ℝ (χ k) x (dir i a) : ℂ) * u x) volume :=
          (Complex.continuous_ofReal.comp (((hχ_cd k).fderiv_right (m := 0) (by norm_num)).continuous.clm_apply
            continuous_const)).aestronglyMeasurable.mul hu.aestronglyMeasurable
        rw [memLp_two_iff_integrable_sq_norm hmd]
        exact (hu.norm.integrable_sq.const_mul ((max Mfd 0 / ((k : ℝ) + 1)) ^ 2)).mono' (hmd.norm.pow 2)
          (Eventually.of_forall (fun x => by
            rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real, mul_pow]
            have h1 := hχ_fd_bd k x i a
            exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (fderiv ℝ (χ k) x (dir i a))]) (sq_nonneg _)))
      exact hu2.integrable_mul hfm
    have hI3 : Integrable (fun x => (χ k x : ℂ) * h i a x * (φ x : ℂ)) volume := by
      have hfm : MemLp (fun x => (φ x : ℂ)) 2 volume := by
        have hmc : AEStronglyMeasurable (fun x => (φ x : ℂ)) volume :=
          (Complex.continuous_ofReal.comp hφ.continuous).aestronglyMeasurable
        rw [memLp_two_iff_integrable_sq_norm hmc]
        exact ((Complex.continuous_ofReal.comp hφ.continuous).norm.pow 2).integrable_of_hasCompactSupport
          (μ := volume)
          (by
            apply HasCompactSupport.of_support_subset_isCompact hφs.isCompact
            intro x hx; rw [Function.mem_support] at hx
            exact subset_tsupport φ (fun h0 => by simp [h0] at hx))
      exact (hχ_mem_mul k (hh i a)).integrable_mul hfm
    have heq_l : ∫ x, u x * (fderiv ℝ (fun y => χ k y * φ y) x (dir i a) : ℂ) =
        (∫ x, uR k x * (fderiv ℝ φ x (dir i a) : ℂ)) +
        (∫ x, (fderiv ℝ (χ k) x (dir i a) : ℂ) * u x * (φ x : ℂ)) := by
      rw [← integral_add hI1 hI2]
      apply integral_congr_ae; refine Eventually.of_forall (fun x => ?_)
      dsimp only
      rw [hpr]; push_cast; dsimp [uR]; ring
    have heq_r : ∫ x, hR k i a x * (φ x : ℂ) =
        (∫ x, (χ k x : ℂ) * h i a x * (φ x : ℂ)) +
        (∫ x, (fderiv ℝ (χ k) x (dir i a) : ℂ) * u x * (φ x : ℂ)) := by
      rw [← integral_add hI3 hI2]
      apply integral_congr_ae; refine Eventually.of_forall (fun x => ?_)
      dsimp [hR]; ring
    rw [heq_l] at h_eq
    rw [heq_r]
    have h' : ∫ x, h i a x * ((χ k x * φ x : ℝ) : ℂ) =
        ∫ x, (χ k x : ℂ) * h i a x * (φ x : ℂ) := by
      apply integral_congr_ae; refine Eventually.of_forall (fun x => by push_cast; ring)
    rw [h'] at h_eq
    linear_combination h_eq
  have ht_χ : ∀ {f : (Fin N → E3) → ℂ}, MemLp f 2 →
      Tendsto (fun k : ℕ => ∫ x, ‖(χ k x : ℂ) * f x - f x‖ ^ 2) atTop (nhds 0) := by
    intro f hf
    have ht := tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ ^ 2)
      (fun k => ((hχ_mem_mul k hf).sub hf).norm.integrable_sq.aestronglyMeasurable)
      hf.norm.integrable_sq
      (fun k => Eventually.of_forall (fun x => by
        dsimp only [Pi.sub_apply]
        rw [Real.norm_of_nonneg (sq_nonneg _),
          show (χ k x : ℂ) * f x - f x = ((χ k x - 1 : ℝ) : ℂ) * f x by push_cast; ring,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        have h1 : (χ k x - 1) ^ 2 ≤ 1 := by
          nlinarith [b.nonneg (x := ((k : ℝ) + 1)⁻¹ • x), b.le_one (x := ((k : ℝ) + 1)⁻¹ • x)]
        nlinarith [sq_nonneg ‖f x‖]))
      (Eventually.of_forall (fun x => by
        obtain ⟨K, hK⟩ := exists_nat_gt ‖x‖
        refine tendsto_atTop_of_eventually_const (i₀ := K) (fun k hk => ?_)
        have hle : ‖x‖ ≤ (k : ℝ) + 1 := by
          have : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
        change ‖(χ k x : ℂ) * f x - f x‖ ^ 2 = 0
        rw [hχ_one k x hle]; simp))
    simpa using ht
  have ht_uR : Tendsto (fun k => ∫ x, ‖uR k x - u x‖ ^ 2) atTop (nhds 0) := ht_χ hu
  have ht_hR : ∀ i a, Tendsto (fun k => ∫ x, ‖hR k i a x - h i a x‖ ^ 2) atTop (nhds 0) := by
    intro i a
    have hbd_t : Tendsto (fun k : ℕ =>
        2 * ((∫ x, ‖(χ k x : ℂ) * h i a x - h i a x‖ ^ 2) +
          (max Mfd 0 / ((k : ℝ) + 1)) ^ 2 * ∫ x, ‖u x‖ ^ 2)) atTop (nhds 0) := by
      have h1 := ht_χ (hh i a)
      have h2 : Tendsto (fun k : ℕ => (max Mfd 0 / ((k : ℝ) + 1)) ^ 2) atTop (nhds 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (max Mfd 0)
        simpa [div_eq_mul_inv] using this.pow 2
      simpa using (h1.add (h2.mul_const (∫ x, ‖u x‖ ^ 2))).const_mul 2
    refine squeeze_zero (fun k => integral_nonneg (fun _ => sq_nonneg _)) (fun k => ?_) hbd_t
    have hI1 : Integrable (fun x => ‖(χ k x : ℂ) * h i a x - h i a x‖ ^ 2) volume :=
      ((hχ_mem_mul k (hh i a)).sub (hh i a)).norm.integrable_sq
    have hI2 : Integrable (fun x => (max Mfd 0 / ((k : ℝ) + 1)) ^ 2 * ‖u x‖ ^ 2) volume :=
      hu.norm.integrable_sq.const_mul ((max Mfd 0 / ((k : ℝ) + 1)) ^ 2)
    have hsum_eq : 2 * ((∫ x, ‖(χ k x : ℂ) * h i a x - h i a x‖ ^ 2) +
          (max Mfd 0 / ((k : ℝ) + 1)) ^ 2 * ∫ x, ‖u x‖ ^ 2) =
        ∫ x, 2 * (‖(χ k x : ℂ) * h i a x - h i a x‖ ^ 2 +
          (max Mfd 0 / ((k : ℝ) + 1)) ^ 2 * ‖u x‖ ^ 2) := by
      have hadd := (integral_add hI1 hI2).symm
      rw [← integral_const_mul ((max Mfd 0 / ((k : ℝ) + 1)) ^ 2), hadd, ← integral_const_mul 2]
    rw [hsum_eq]
    apply integral_mono ((hhR_mem k i a).sub (hh i a)).norm.integrable_sq
      ((hI1.add hI2).const_mul 2)
    intro x
    dsimp only [Pi.add_apply, Pi.sub_apply]
    have htri : ‖hR k i a x - h i a x‖ ≤
        ‖(χ k x : ℂ) * h i a x - h i a x‖ + ‖(fderiv ℝ (χ k) x (dir i a) : ℂ) * u x‖ := by
      calc ‖hR k i a x - h i a x‖
          = ‖((χ k x : ℂ) * h i a x - h i a x) + (fderiv ℝ (χ k) x (dir i a) : ℂ) * u x‖ := by
            congr 1; dsimp [hR]; ring
        _ ≤ _ := norm_add_le _ _
    have hsq : ‖hR k i a x - h i a x‖ ^ 2 ≤
        2 * (‖(χ k x : ℂ) * h i a x - h i a x‖ ^ 2 +
          ‖(fderiv ℝ (χ k) x (dir i a) : ℂ) * u x‖ ^ 2) :=
      (by nlinarith [norm_nonneg (hR k i a x - h i a x)] : ‖hR k i a x - h i a x‖ ^ 2 ≤ _).trans
        (sq_add_le_two _ _)
    have hfd_sq : ‖(fderiv ℝ (χ k) x (dir i a) : ℂ) * u x‖ ^ 2 ≤
        (max Mfd 0 / ((k : ℝ) + 1)) ^ 2 * ‖u x‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, mul_pow]
      have h1 := hχ_fd_bd k x i a
      exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (fderiv ℝ (χ k) x (dir i a))]) (sq_nonneg _)
    linarith
  have hev_u : ∀ᶠ k in atTop, ∫ x, ‖uR k x - u x‖ ^ 2 < ε / 4 :=
    (Metric.tendsto_atTop.mp ht_uR (ε / 4) (by linarith)) |> fun ⟨K, hK⟩ =>
      Filter.eventually_atTop.mpr ⟨K, fun k hk => by
        have hd := hK k hk
        have hnn : 0 ≤ ∫ x, ‖uR k x - u x‖ ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd; exact hd⟩
  have hev_h : ∀ᶠ k in atTop, ∀ i a, ∫ x, ‖hR k i a x - h i a x‖ ^ 2 < ε / 4 := by
    rw [eventually_all]; intro i; rw [eventually_all]; intro a
    exact (Metric.tendsto_atTop.mp (ht_hR i a) (ε / 4) (by linarith)) |> fun ⟨K, hK⟩ =>
      Filter.eventually_atTop.mpr ⟨K, fun k hk => by
        have hd := hK k hk
        have hnn : 0 ≤ ∫ x, ‖hR k i a x - h i a x‖ ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd; exact hd⟩
  obtain ⟨K, hKu, hKh⟩ := (hev_u.and hev_h).exists
  have hm_u : ∀ᶠ m : ℕ in atTop,
      ∫ x, ‖conv (1 / ((m : ℝ) + 1)) (by positivity) (uR K) x - uR K x‖ ^ 2 < ε / 4 :=
    (Metric.tendsto_atTop.mp (tendsto_conv_l2 (huR_mem K)) (ε / 4) (by linarith)) |> fun ⟨M, hM⟩ =>
      Filter.eventually_atTop.mpr ⟨M, fun m hm => by
        have hd := hM m hm
        have hnn : 0 ≤ ∫ x, ‖conv (1 / ((m : ℝ) + 1)) (by positivity) (uR K) x - uR K x‖ ^ 2 :=
          integral_nonneg (fun _ => sq_nonneg _)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd; exact hd⟩
  have hm_h : ∀ᶠ m : ℕ in atTop, ∀ i a,
      ∫ x, ‖conv (1 / ((m : ℝ) + 1)) (by positivity) (hR K i a) x - hR K i a x‖ ^ 2 < ε / 4 := by
    rw [eventually_all]; intro i; rw [eventually_all]; intro a
    exact (Metric.tendsto_atTop.mp (tendsto_conv_l2 (hhR_mem K i a)) (ε / 4) (by linarith)) |> fun ⟨M, hM⟩ =>
      Filter.eventually_atTop.mpr ⟨M, fun m hm => by
        have hd := hM m hm
        have hnn : 0 ≤ ∫ x, ‖conv (1 / ((m : ℝ) + 1)) (by positivity) (hR K i a) x - hR K i a x‖ ^ 2 :=
          integral_nonneg (fun _ => sq_nonneg _)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd; exact hd⟩
  obtain ⟨M, hMu, hMh⟩ := (hm_u.and hm_h).exists
  let δ : ℝ := 1 / ((M : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  let φ : (Fin N → E3) → ℂ := conv δ hδ (uR K)
  refine ⟨φ, (conv_contDiff_and_fderiv δ hδ (huR_mem K)).1,
    conv_hasCompactSupport δ hδ (R := 2 * ((K : ℝ) + 1)) (fun z hz => by simp [uR, hχ_zero K z hz]), ?_, ?_⟩
  · have htri := integral_norm_sq_sub_le (conv_l2_bound δ hδ (huR_mem K)).1 (huR_mem K) hu
    linarith
  · intro i a
    have hfdeq : ∀ x, fderiv ℝ φ x (dir i a) = conv δ hδ (hR K i a) x :=
      fun x => conv_fderiv_eq_conv_weakGrad δ hδ (huR_mem K) (huR_wg K) x i a
    simp_rw [hfdeq]
    have htri := integral_norm_sq_sub_le (conv_l2_bound δ hδ (hhR_mem K i a)).1 (hhR_mem K i a) (hh i a)
    linarith [hKh i a, hMh i a]

/- ### Section 3: Hardy for H^1, V * psi in L2, and extension of eigenfunction equation -/

private lemma hardy_slice_h1 {N : ℕ} {u : (Fin N → E3) → ℂ}
    {h : Fin N → Fin 3 → (Fin N → E3) → ℂ}
    (hu : MemLp u 2) (hh : ∀ i a, MemLp (h i a) 2)
    (hwg : ∀ φ : (Fin N → E3) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∀ i a,
      ∫ x, u x * (fderiv ℝ φ x (dir i a) : ℂ) = -∫ x, h i a x * (φ x : ℂ))
    (i : Fin N) (c : (Fin N → E3) → E3) (_hc_eq : ∀ x, c x = 0 ∨ ∃ j, j ≠ i ∧ c x = x j)
    (hc_sub : ∃ c' : ({k : Fin N // k ≠ i} → E3) → E3, Measurable c' ∧ ∀ x, c x = c' (fun k => x k.val)) :
    ∫⁻ x : Fin N → E3, ENNReal.ofReal (‖u x‖ ^ 2 / ‖x i - c x‖ ^ 2) ≤
      ENNReal.ofReal (4 * ∑ a : Fin 3, ∫ x : Fin N → E3, ‖h i a x‖ ^ 2) := by
  obtain ⟨c', hc'_meas, hc'_eq⟩ := hc_sub
  have hex : ∀ k : ℕ, ∃ φ : (Fin N → E3) → ℂ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧
      (∫ x, ‖φ x - u x‖ ^ 2) < 1 / ((k : ℝ) + 1) ∧
      (∀ i' a, (∫ x, ‖fderiv ℝ φ x (dir i' a) - h i' a x‖ ^ 2) < 1 / ((k : ℝ) + 1)) :=
    fun k => cc1_approx_h1 hu hh hwg (by positivity)
  choose φ hφcd hφsupp hφu hφh using hex
  have hφ_mem : ∀ k, MemLp (φ k) 2 := fun k =>
    (memLp_two_iff_integrable_sq_norm (hφcd k).continuous.aestronglyMeasurable).mpr
      ((hφcd k).continuous.norm.pow 2 |>.integrable_of_hasCompactSupport
        (by
          apply HasCompactSupport.of_support_subset_isCompact (hφsupp k).isCompact
          intro x hx; rw [Function.mem_support] at hx
          exact subset_tsupport (φ k) (by intro h0; simp [h0] at hx)))
  have hφd_mem : ∀ k a, MemLp (fun x => fderiv ℝ (φ k) x (dir i a)) 2 := fun k a =>
    (memLp_two_iff_integrable_sq_norm
      (((hφcd k).fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const).aestronglyMeasurable).mpr
      ((((hφcd k).fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const).norm.pow 2
        |>.integrable_of_hasCompactSupport
        (by
          apply HasCompactSupport.of_support_subset_isCompact ((hφsupp k).fderiv_apply ℝ (dir i a)).isCompact
          intro x hx; rw [Function.mem_support] at hx
          exact subset_tsupport (fun x => fderiv ℝ (φ k) x (dir i a)) (by intro h0; simp [h0] at hx)))
  have ht_eLp : Tendsto (fun k => eLpNorm (φ k - u) 2 volume) atTop (nhds 0) := by
    have ht0 : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1)) ^ ((2 : ℝ)⁻¹)) atTop (nhds 0) := by
      have h1 : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (nhds 0) := by
        simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)] using
        (ENNReal.continuous_rpow_const (y := (2 : ℝ)⁻¹)).continuousAt.tendsto.comp h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht0
      (fun _ => bot_le) (fun k => ?_)
    have heq := eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ENNReal) ≠ 0)
      (by norm_num : (2 : ENNReal) ≠ ⊤) (f := φ k - u) (μ := volume)
    rw [ENNReal.toReal_ofNat] at heq
    rw [heq, ← one_div]
    apply ENNReal.rpow_le_rpow _ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hlhs : ∫⁻ x, ‖(φ k - u) x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∫ x, ‖φ k x - u x‖ ^ 2) := by
      change ∫⁻ x, ‖(φ k - u) x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∫ x, ‖(φ k - u) x‖ ^ 2)
      rw [← lintegral_ofReal_sq_eq ((hφ_mem k).sub hu)]
      apply lintegral_congr; intro x
      simp only [Pi.sub_apply]
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    change ∫⁻ x, ‖(φ k - u) x‖ₑ ^ (2 : ℝ) ≤ _
    rw [hlhs]
    exact ENNReal.ofReal_le_ofReal (hφu k).le
  have htm : TendstoInMeasure volume φ atTop u :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ENNReal) ≠ 0)
      (fun k => (hφ_mem k).aestronglyMeasurable) hu.aestronglyMeasurable ht_eLp
  obtain ⟨ns, hns, hns_ae⟩ := htm.exists_seq_tendsto_ae
  let F : ℕ → (Fin N → E3) → ENNReal := fun k x =>
    ENNReal.ofReal (‖φ (ns k) x‖ ^ 2 / ‖x i - c' (fun l => x l.val)‖ ^ 2)
  have hF_meas : ∀ k, Measurable (F k) := fun k => by
    apply ENNReal.measurable_ofReal.comp
    exact ((hφcd (ns k)).continuous.norm.pow 2).measurable.div
      (((continuous_apply i).measurable.sub
        (hc'_meas.comp (measurable_pi_lambda _ (fun l => measurable_pi_apply l.val)))).norm.pow_const 2)
  have hae_lim : (fun x : Fin N → E3 => ENNReal.ofReal (‖u x‖ ^ 2 / ‖x i - c x‖ ^ 2)) =ᵐ[volume]
      (fun x => liminf (fun k => F k x) atTop) := by
    filter_upwards [hns_ae] with x hx
    have hft : Tendsto (fun k => F k x) atTop
        (nhds (ENNReal.ofReal (‖u x‖ ^ 2 / ‖x i - c x‖ ^ 2))) := by
      rw [hc'_eq x]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (((hx.norm.pow 2).div_const _))
    exact hft.liminf_eq.symm
  have ht_grad : ∀ a : Fin 3,
      Tendsto (fun k => ∫ x : Fin N → E3, ‖fderiv ℝ (φ (ns k)) x (dir i a)‖ ^ 2) atTop
        (nhds (∫ x : Fin N → E3, ‖h i a x‖ ^ 2)) := by
    intro a
    refine tendsto_integral_norm_sq_of_l2 (fun k => hφd_mem (ns k) a) (hh i a) ?_
    refine squeeze_zero (fun k => integral_nonneg (fun _ => sq_nonneg _))
      (fun k => (hφh (ns k) i a).le) ?_
    exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hns.tendsto_atTop
  have ht_rhs : Tendsto (fun k => ENNReal.ofReal (4 * ∑ a : Fin 3,
      ∫ x : Fin N → E3, ‖fderiv ℝ (φ (ns k)) x (dir i a)‖ ^ 2)) atTop
      (nhds (ENNReal.ofReal (4 * ∑ a : Fin 3, ∫ x : Fin N → E3, ‖h i a x‖ ^ 2))) := by
    apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    apply Tendsto.const_mul
    exact tendsto_finsetSum _ (fun a _ => ht_grad a)
  calc ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2 / ‖x i - c x‖ ^ 2)
      = ∫⁻ x, liminf (fun k => F k x) atTop := lintegral_congr_ae hae_lim
    _ ≤ liminf (fun k => ∫⁻ x, F k x) atTop := lintegral_liminf_le hF_meas
    _ ≤ liminf (fun k => ENNReal.ofReal (4 * ∑ a : Fin 3,
          ∫ x, ‖fderiv ℝ (φ (ns k)) x (dir i a)‖ ^ 2)) atTop := by
        apply liminf_le_liminf
        · exact Eventually.of_forall (fun k => hardy_slice_cc1 (hφcd (ns k)) (hφsupp (ns k)) i c' hc'_meas)
        · exact isBoundedUnder_of ⟨0, fun _ => bot_le⟩
        · exact ht_rhs.isCoboundedUnder_ge
    _ = ENNReal.ofReal (4 * ∑ a : Fin 3, ∫ x, ‖h i a x‖ ^ 2) := ht_rhs.liminf_eq

private lemma memLp_potential_mul {N : ℕ} (Z : ℝ) {u : (Fin N → E3) → ℂ}
    {h : Fin N → Fin 3 → (Fin N → E3) → ℂ}
    (hu : MemLp u 2) (hh : ∀ i a, MemLp (h i a) 2)
    (hwg : ∀ φ : (Fin N → E3) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∀ i a,
      ∫ x, u x * (fderiv ℝ φ x (dir i a) : ℂ) = -∫ x, h i a x * (φ x : ℂ)) :
    MemLp (fun x : Fin N → E3 => (potential Z x : ℂ) * u x) 2 := by
  have h1 : ∀ i : Fin N, MemLp (fun x : Fin N → E3 => (-(Z / ‖x i‖) : ℂ) * u x) 2 := by
    intro i
    have hbd := hardy_slice_h1 hu hh hwg i (fun _ => 0)
      (fun _ => Or.inl rfl) ⟨fun _ => 0, measurable_const, fun _ => rfl⟩
    have hm : AEStronglyMeasurable (fun x : Fin N → E3 => (-(Z / ‖x i‖) : ℂ) * u x) volume := by
      have hm1 : Measurable (fun x : Fin N → E3 => ((-(Z / ‖x i‖) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp
          ((measurable_const.div (continuous_apply i : Continuous (fun x : Fin N → E3 => x i)).norm.measurable).neg)
      convert hm1.aestronglyMeasurable.mul hu.aestronglyMeasurable using 1
      ext x; push_cast; rfl
    apply memLp_two_of_lintegral_sq_lt_top hm
    have hrew : (fun x : Fin N → E3 => ENNReal.ofReal (‖(-(Z / ‖x i‖) : ℂ) * u x‖ ^ 2)) =
        (fun x => ENNReal.ofReal (Z ^ 2) * ENNReal.ofReal (‖u x‖ ^ 2 / ‖x i - 0‖ ^ 2)) := by
      ext x
      rw [← ENNReal.ofReal_mul (sq_nonneg Z)]
      congr 1
      rw [norm_mul, norm_neg, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg _), mul_pow, div_pow, sq_abs, sub_zero]
      ring
    rw [hrew, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt hbd ENNReal.ofReal_lt_top)
  have h2 : ∀ i j : Fin N, i < j →
      MemLp (fun x : Fin N → E3 => ((1 / dist (x i) (x j) : ℝ) : ℂ) * u x) 2 := by
    intro i j hij
    have hbd := hardy_slice_h1 hu hh hwg i (fun x => x j)
      (fun x => Or.inr ⟨j, hij.ne', rfl⟩)
      ⟨fun y : {k : Fin N // k ≠ i} → E3 => y ⟨j, hij.ne'⟩,
        measurable_pi_apply (⟨j, hij.ne'⟩ : {k : Fin N // k ≠ i}), fun _ => rfl⟩
    have hm : AEStronglyMeasurable (fun x : Fin N → E3 => ((1 / dist (x i) (x j) : ℝ) : ℂ) * u x) volume :=
      (Complex.continuous_ofReal.measurable.comp
        (measurable_const.div ((continuous_apply i).dist (continuous_apply j)).measurable)).aestronglyMeasurable.mul
        hu.aestronglyMeasurable
    apply memLp_two_of_lintegral_sq_lt_top hm
    have hrew : (fun x : Fin N → E3 => ENNReal.ofReal (‖((1 / dist (x i) (x j) : ℝ) : ℂ) * u x‖ ^ 2)) =
        (fun x => ENNReal.ofReal (‖u x‖ ^ 2 / ‖x i - x j‖ ^ 2)) := by
      ext x; congr 1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_one,
        abs_of_nonneg dist_nonneg, dist_eq_norm, mul_pow, div_pow, one_pow]
      ring
    rw [hrew]
    exact lt_of_le_of_lt hbd ENNReal.ofReal_lt_top
  have hrew : (fun x : Fin N → E3 => (potential Z x : ℂ) * u x) =
      (fun x => (∑ i : Fin N, (-(Z / ‖x i‖) : ℂ) * u x) +
        ∑ i : Fin N, ∑ j : Fin N,
          if i < j then ((1 / dist (x i) (x j) : ℝ) : ℂ) * u x else 0) := by
    ext x
    unfold potential
    push_cast
    rw [add_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _
    split_ifs <;> simp
  rw [hrew]
  refine (memLp_finsetSum Finset.univ (fun i _ => h1 i)).add ?_
  refine memLp_finsetSum Finset.univ (fun i _ => memLp_finsetSum Finset.univ (fun j _ => ?_))
  split_ifs with hij
  · exact h2 i j hij
  · exact MemLp.zero

private lemma eigen_ext_h1 {N : ℕ} {Z E : ℝ}
    {ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ}
    {g : (Fin N → Fin 2) → Fin N → Fin 3 → (Fin N → E3) → ℂ}
    (hψ_mem : ∀ s, MemLp (ψ s) 2) (hg_mem : ∀ s i a, MemLp (g s i a) 2)
    (hψ_wg : IsWeakGrad ψ g)
    (heq : ∀ φ : (Fin N → Fin 2) → (Fin N → E3) → ℂ,
      (∀ s, ContDiff ℝ 1 (φ s) ∧ HasCompactSupport (φ s)) →
        (1 / 2 : ℂ) * (∑ s, ∑ i, ∑ a, ∫ x, star (fderiv ℝ (φ s) x (dir i a)) * g s i a x) +
          (∑ s, ∫ x, (potential Z x : ℂ) * star (φ s x) * ψ s x) =
        (E : ℂ) * ∑ s, ∫ x, star (φ s x) * ψ s x)
    {φ : (Fin N → Fin 2) → (Fin N → E3) → ℂ}
    {h : (Fin N → Fin 2) → Fin N → Fin 3 → (Fin N → E3) → ℂ}
    (hφ_mem : ∀ s, MemLp (φ s) 2) (hh_mem : ∀ s i a, MemLp (h s i a) 2)
    (hφ_wg : IsWeakGrad φ h) :
    (1 / 2 : ℂ) * (∑ s, ∑ i, ∑ a, ∫ x, star (h s i a x) * g s i a x) +
        (∑ s, ∫ x, (potential Z x : ℂ) * star (φ s x) * ψ s x) =
      (E : ℂ) * ∑ s, ∫ x, star (φ s x) * ψ s x := by
  have hV_mem : ∀ s, MemLp (fun x => (potential Z x : ℂ) * ψ s x) 2 := fun s =>
    memLp_potential_mul Z (hψ_mem s) (hg_mem s)
      (fun η hη hηs i a => hψ_wg η hη hηs s i a)
  have hex : ∀ (k : ℕ) (s : Fin N → Fin 2), ∃ η : (Fin N → E3) → ℂ,
      ContDiff ℝ 1 η ∧ HasCompactSupport η ∧
      (∫ x, ‖η x - φ s x‖ ^ 2) < 1 / ((k : ℝ) + 1) ∧
      (∀ i a, (∫ x, ‖fderiv ℝ η x (dir i a) - h s i a x‖ ^ 2) < 1 / ((k : ℝ) + 1)) :=
    fun k s => cc1_approx_h1 (hφ_mem s) (hh_mem s)
      (fun η hη hηs i a => hφ_wg η hη hηs s i a) (by positivity)
  choose φk hcd hsupp hφk_err hh_err using hex
  have hφk_mem : ∀ k s, MemLp (φk k s) 2 := fun k s =>
    (memLp_two_iff_integrable_sq_norm (hcd k s).continuous.aestronglyMeasurable).mpr
      (((hcd k s).continuous.norm.pow 2).integrable_of_hasCompactSupport
        (by
          apply HasCompactSupport.of_support_subset_isCompact (hsupp k s).isCompact
          intro x hx; rw [Function.mem_support] at hx
          exact subset_tsupport (φk k s) (by intro h0; simp [h0] at hx)))
  have hd_mem : ∀ k s i a, MemLp (fun x => fderiv ℝ (φk k s) x (dir i a)) 2 := fun k s i a =>
    (memLp_two_iff_integrable_sq_norm
      (((hcd k s).fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const).aestronglyMeasurable).mpr
      ((((hcd k s).fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const).norm.pow 2
        |>.integrable_of_hasCompactSupport
        (by
          apply HasCompactSupport.of_support_subset_isCompact ((hsupp k s).fderiv_apply ℝ (dir i a)).isCompact
          intro x hx; rw [Function.mem_support] at hx
          exact subset_tsupport (fun x => fderiv ℝ (φk k s) x (dir i a)) (by intro h0; simp [h0] at hx)))
  have ht_φ : ∀ s, Tendsto (fun k => ∫ x, ‖φk k s x - φ s x‖ ^ 2) atTop (nhds 0) := fun s =>
    squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun k => (hφk_err k s).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have ht_h : ∀ s i a,
      Tendsto (fun k => ∫ x, ‖fderiv ℝ (φk k s) x (dir i a) - h s i a x‖ ^ 2) atTop (nhds 0) :=
    fun s i a =>
      squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun k => (hh_err k s i a).le)
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have ht_lhs : Tendsto (fun k =>
      (1 / 2 : ℂ) * (∑ s, ∑ i, ∑ a, ∫ x, star (fderiv ℝ (φk k s) x (dir i a)) * g s i a x) +
        (∑ s, ∫ x, (potential Z x : ℂ) * star (φk k s x) * ψ s x)) atTop
      (nhds ((1 / 2 : ℂ) * (∑ s, ∑ i, ∑ a, ∫ x, star (h s i a x) * g s i a x) +
        (∑ s, ∫ x, (potential Z x : ℂ) * star (φ s x) * ψ s x))) := by
    apply Tendsto.add
    · apply Tendsto.const_mul
      refine tendsto_finsetSum _ (fun s _ => tendsto_finsetSum _ (fun i _ =>
        tendsto_finsetSum _ (fun a _ => ?_)))
      exact tendsto_integral_star_mul_left (fun k => hd_mem k s i a) (hh_mem s i a)
        (hg_mem s i a) (ht_h s i a)
    · refine tendsto_finsetSum _ (fun s _ => ?_)
      have hrew : ∀ (u : (Fin N → E3) → ℂ) x,
          (potential Z x : ℂ) * star (u x) * ψ s x = star (u x) * ((potential Z x : ℂ) * ψ s x) :=
        fun u x => by ring
      simp_rw [hrew]
      exact tendsto_integral_star_mul_left (fun k => hφk_mem k s) (hφ_mem s) (hV_mem s) (ht_φ s)
  have ht_rhs : Tendsto (fun k => (E : ℂ) * ∑ s, ∫ x, star (φk k s x) * ψ s x) atTop
      (nhds ((E : ℂ) * ∑ s, ∫ x, star (φ s x) * ψ s x)) := by
    apply Tendsto.const_mul
    exact tendsto_finsetSum _ (fun s _ =>
      tendsto_integral_star_mul_left (fun k => hφk_mem k s) (hφ_mem s) (hψ_mem s) (ht_φ s))
  have hconst : ∀ k,
      (1 / 2 : ℂ) * (∑ s, ∑ i, ∑ a, ∫ x, star (fderiv ℝ (φk k s) x (dir i a)) * g s i a x) +
        (∑ s, ∫ x, (potential Z x : ℂ) * star (φk k s x) * ψ s x) =
      (E : ℂ) * ∑ s, ∫ x, star (φk k s x) * ψ s x :=
    fun k => heq (φk k) (fun s => ⟨hcd k s, hsupp k s⟩)
  exact tendsto_nhds_unique ht_lhs (ht_rhs.congr (fun k => (hconst k).symm))


/- Section 4A: Smooth radial diffeomorphism phi1(y) = (1 + t * h(y)) • y -/

private noncomputable def wFn (ε : ℝ) (y : E3) : ℝ :=
  Real.sqrt (‖y‖ ^ 2 + ε ^ 2)

private noncomputable def hFn (R ε : ℝ) (y : E3) : ℝ :=
  R * wFn ε y / (R + wFn ε y)

private noncomputable def vFn (R ε : ℝ) (y : E3) : E3 :=
  hFn R ε y • y

private noncomputable def phi1 (R ε t : ℝ) (y : E3) : E3 :=
  y + t • vFn R ε y

private noncomputable def alpha1 (R ε t : ℝ) (y : E3) : ℝ :=
  1 + t * hFn R ε y

private noncomputable def hGradCoeff (R ε : ℝ) (y : E3) : ℝ :=
  R ^ 2 / ((R + wFn ε y) ^ 2 * wFn ε y)

private noncomputable def hGrad2Coeff (R ε : ℝ) (y : E3) : ℝ :=
  -(R ^ 2 * (3 * wFn ε y + R)) / ((R + wFn ε y) ^ 3 * wFn ε y ^ 3)

private noncomputable def beta1 (R ε t : ℝ) (y : E3) : ℝ :=
  t * hGradCoeff R ε y

private noncomputable def dphi1 (R ε t : ℝ) (y : E3) : E3 →L[ℝ] E3 :=
  alpha1 R ε t y • ContinuousLinearMap.id ℝ E3 +
    beta1 R ε t y • (innerSL ℝ y).smulRight y

private noncomputable def dvFn (R ε : ℝ) (y : E3) : E3 →L[ℝ] E3 :=
  hFn R ε y • ContinuousLinearMap.id ℝ E3 +
    hGradCoeff R ε y • (innerSL ℝ y).smulRight y

private noncomputable def jac1 (R ε t : ℝ) (y : E3) : ℝ :=
  alpha1 R ε t y ^ 2 * (alpha1 R ε t y + beta1 R ε t y * ‖y‖ ^ 2)

private noncomputable def jacGradCoeff (R ε t : ℝ) (y : E3) : ℝ :=
  2 * alpha1 R ε t y * (alpha1 R ε t y + beta1 R ε t y * ‖y‖ ^ 2) * hGradCoeff R ε y +
    alpha1 R ε t y ^ 2 * (3 * hGradCoeff R ε y + hGrad2Coeff R ε y * ‖y‖ ^ 2)

private noncomputable def divVGradCoeff (R ε : ℝ) (y : E3) : ℝ :=
  5 * hGradCoeff R ε y + hGrad2Coeff R ε y * ‖y‖ ^ 2

private noncomputable def dphi1Inv (R ε t : ℝ) (y : E3) : E3 →L[ℝ] E3 :=
  (alpha1 R ε t y)⁻¹ • ContinuousLinearMap.id ℝ E3 -
    (beta1 R ε t y / (alpha1 R ε t y * (alpha1 R ε t y + beta1 R ε t y * ‖y‖ ^ 2))) •
      (innerSL ℝ y).smulRight y

private noncomputable def matM (R ε t : ℝ) (y : E3) (a b : Fin 3) : ℝ :=
  (if a = b then alpha1 R ε t y else 0) + beta1 R ε t y * (y a * y b)

private noncomputable def matMInv (R ε t : ℝ) (y : E3) (a b : Fin 3) : ℝ :=
  (if a = b then (alpha1 R ε t y)⁻¹ else 0) -
    (beta1 R ε t y / (alpha1 R ε t y * (alpha1 R ε t y + beta1 R ε t y * ‖y‖ ^ 2))) * (y a * y b)

private noncomputable def matDv (R ε : ℝ) (y : E3) (a b : Fin 3) : ℝ :=
  (if a = b then hFn R ε y else 0) + hGradCoeff R ε y * (y a * y b)

private lemma abs_coord_le_norm (y : E3) (a : Fin 3) : |y a| ≤ ‖y‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y a

private lemma wFn_ge_eps {ε : ℝ} (hε : 0 < ε) (y : E3) : ε ≤ wFn ε y := by
  unfold wFn
  calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε.le).symm
    _ ≤ Real.sqrt (‖y‖ ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖y‖])

private lemma wFn_pos {ε : ℝ} (hε : 0 < ε) (y : E3) : 0 < wFn ε y :=
  lt_of_lt_of_le hε (wFn_ge_eps hε y)

private lemma wFn_sq {ε : ℝ} (y : E3) : wFn ε y ^ 2 = ‖y‖ ^ 2 + ε ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma norm_le_wFn (ε : ℝ) (y : E3) : ‖y‖ ≤ wFn ε y := by
  unfold wFn
  calc ‖y‖ = Real.sqrt (‖y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg y)).symm
    _ ≤ Real.sqrt (‖y‖ ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])

private lemma wFn_le_norm_add_eps {ε : ℝ} (hε : 0 < ε) (y : E3) : wFn ε y ≤ ‖y‖ + ε := by
  have h1 : wFn ε y ^ 2 ≤ (‖y‖ + ε) ^ 2 := by
    rw [wFn_sq]
    nlinarith [norm_nonneg y]
  exact le_of_sq_le_sq h1 (by positivity)

private lemma hFn_pos {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (y : E3) : 0 < hFn R ε y := by
  unfold hFn
  have hw := wFn_pos hε y
  positivity

private lemma hFn_lt_R {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (y : E3) : hFn R ε y < R := by
  unfold hFn
  have hw := wFn_pos hε y
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

private lemma hFn_le_wFn {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (y : E3) : hFn R ε y ≤ wFn ε y := by
  unfold hFn
  have hw := wFn_pos hε y
  rw [div_le_iff₀ (by linarith)]
  nlinarith

private lemma hGradCoeff_nonneg (R : ℝ) {ε : ℝ} (hε : 0 < ε) (y : E3) : 0 ≤ hGradCoeff R ε y := by
  unfold hGradCoeff
  have hw := wFn_pos hε y
  positivity

private lemma hGradCoeff_mul_norm_le_one {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (y : E3) :
    hGradCoeff R ε y * ‖y‖ ≤ 1 := by
  unfold hGradCoeff
  have hw := wFn_pos hε y
  have hnw := norm_le_wFn ε y
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h1 : R ^ 2 * ‖y‖ ≤ R ^ 2 * wFn ε y := by gcongr
  have h2 : R ^ 2 * wFn ε y ≤ (R + wFn ε y) ^ 2 * wFn ε y := by
    have hR2 : R ^ 2 ≤ (R + wFn ε y) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right hR2 hw.le
  linarith

private lemma hGradCoeff_mul_norm_sq_le {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (y : E3) :
    hGradCoeff R ε y * ‖y‖ ^ 2 ≤ R / 4 := by
  unfold hGradCoeff
  have hw := wFn_pos hε y
  have hnw : ‖y‖ ^ 2 ≤ wFn ε y ^ 2 := by rw [wFn_sq]; nlinarith [sq_nonneg ε]
  have h1 : R ^ 2 / ((R + wFn ε y) ^ 2 * wFn ε y) * ‖y‖ ^ 2 ≤
      R ^ 2 * wFn ε y / (R + wFn ε y) ^ 2 := by
    have hpos : 0 < (R + wFn ε y) ^ 2 * wFn ε y := by positivity
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hpos (by positivity)]
    have hmul : R ^ 2 * ‖y‖ ^ 2 * (R + wFn ε y) ^ 2 ≤ R ^ 2 * wFn ε y ^ 2 * (R + wFn ε y) ^ 2 := by
      gcongr
    linarith
  refine h1.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg (R - wFn ε y)]

private lemma abs_hGrad2Coeff_mul_norm_cube_le {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (y : E3) :
    |hGrad2Coeff R ε y| * ‖y‖ ^ 3 ≤ 3 := by
  unfold hGrad2Coeff
  have hw := wFn_pos hε y
  have hnw := norm_le_wFn ε y
  have hnum_pos : 0 ≤ R ^ 2 * (3 * wFn ε y + R) := by positivity
  have hden_pos : 0 < (R + wFn ε y) ^ 3 * wFn ε y ^ 3 := by positivity
  rw [abs_div, abs_neg, abs_of_nonneg hnum_pos, abs_of_pos hden_pos, div_mul_eq_mul_div,
    div_le_iff₀ hden_pos]
  have hny3 : ‖y‖ ^ 3 ≤ wFn ε y ^ 3 := pow_le_pow_left₀ (norm_nonneg y) hnw 3
  have h1 : R ^ 2 * (3 * wFn ε y + R) * ‖y‖ ^ 3 ≤ R ^ 2 * (3 * wFn ε y + R) * wFn ε y ^ 3 :=
    mul_le_mul_of_nonneg_left hny3 hnum_pos
  have h2 : R ^ 2 * (3 * wFn ε y + R) ≤ 3 * (R + wFn ε y) ^ 3 := by
    have : 3 * (R + wFn ε y) ^ 3 - R ^ 2 * (3 * wFn ε y + R) =
        2 * R ^ 3 + 6 * R ^ 2 * wFn ε y + 9 * R * wFn ε y ^ 2 + 3 * wFn ε y ^ 3 := by ring
    nlinarith [pow_nonneg hR.le 2, pow_nonneg hw.le 2, pow_nonneg hR.le 3, pow_nonneg hw.le 3]
  have h3 : R ^ 2 * (3 * wFn ε y + R) * wFn ε y ^ 3 ≤ 3 * (R + wFn ε y) ^ 3 * wFn ε y ^ 3 :=
    mul_le_mul_of_nonneg_right h2 (pow_nonneg hw.le 3)
  linarith

private lemma hasFDerivAt_norm_sq_e3 (y : E3) :
    HasFDerivAt (fun z : E3 => ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ y) y := by
  have h := (hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)
  have hfun : (fun z : E3 => inner ℝ (id z) (id z)) = (fun z : E3 => ‖z‖ ^ 2) := by
    ext z; exact real_inner_self_eq_norm_sq z
  rw [hfun] at h
  have hEq : fderivInnerCLM ℝ (id y, id y) ∘SL
      ((ContinuousLinearMap.id ℝ E3).prod (ContinuousLinearMap.id ℝ E3)) =
      (2 : ℝ) • innerSL ℝ y := by
    apply ContinuousLinearMap.ext; intro u
    simp [innerSL_apply_apply, real_inner_comm]
    ring
  rwa [hEq] at h

private lemma wFn_hasFDerivAt {ε : ℝ} (hε : 0 < ε) (y : E3) :
    HasFDerivAt (wFn ε) ((wFn ε y)⁻¹ • innerSL ℝ y) y := by
  have h1 : HasFDerivAt (fun z : E3 => ‖z‖ ^ 2 + ε ^ 2) ((2 : ℝ) • innerSL ℝ y) y :=
    (hasFDerivAt_norm_sq_e3 y).add_const (ε ^ 2)
  have hne : ‖y‖ ^ 2 + ε ^ 2 ≠ 0 := by positivity
  have h2 := h1.sqrt hne
  have hEq : (1 / (2 * Real.sqrt (‖y‖ ^ 2 + ε ^ 2))) • ((2 : ℝ) • innerSL ℝ y) =
      (wFn ε y)⁻¹ • innerSL ℝ y := by
    apply ContinuousLinearMap.ext; intro u
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, wFn]
    have hsq : Real.sqrt (‖y‖ ^ 2 + ε ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    field_simp [hsq]
  rw [hEq] at h2
  exact h2

private lemma hFn_hasFDerivAt {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (y : E3) :
    HasFDerivAt (hFn R ε) (hGradCoeff R ε y • innerSL ℝ y) y := by
  have hw := wFn_hasFDerivAt hε y
  have hwpos := wFn_pos hε y
  have hnum : HasFDerivAt (fun z => R * wFn ε z) (R • ((wFn ε y)⁻¹ • innerSL ℝ y)) y :=
    hw.const_mul R
  have hden : HasFDerivAt (fun z => R + wFn ε z) ((wFn ε y)⁻¹ • innerSL ℝ y) y :=
    hw.const_add R
  have hRne : R + wFn ε y ≠ 0 := by linarith
  have hinv := (hasDerivAt_inv hRne).comp_hasFDerivAt y hden
  have hdiv := hnum.mul hinv
  have hfun : ((fun z => R * wFn ε z) * (fun y => y⁻¹) ∘ fun z => R + wFn ε z) = hFn R ε := by
    ext z; simp [hFn, div_eq_mul_inv]
  rw [hfun] at hdiv
  have hEq : (R * wFn ε y) • (-((R + wFn ε y) ^ 2)⁻¹ • ((wFn ε y)⁻¹ • innerSL ℝ y)) +
      ((fun y => y⁻¹) ∘ fun z => R + wFn ε z) y • (R • ((wFn ε y)⁻¹ • innerSL ℝ y)) =
      hGradCoeff R ε y • innerSL ℝ y := by
    apply ContinuousLinearMap.ext; intro u
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, Function.comp_apply, innerSL_apply_apply, hGradCoeff]
    have hwne : wFn ε y ≠ 0 := hwpos.ne'
    field_simp [hwne, hRne]
    ring
  rwa [hEq] at hdiv

private lemma hGradCoeff_hasFDerivAt {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (y : E3) :
    HasFDerivAt (hGradCoeff R ε) (hGrad2Coeff R ε y • innerSL ℝ y) y := by
  have hw := wFn_hasFDerivAt hε y
  have hwpos := wFn_pos hε y
  have hRne : R + wFn ε y ≠ 0 := by linarith
  have hwne : wFn ε y ≠ 0 := hwpos.ne'
  have hden1 : HasFDerivAt (fun z => (R + wFn ε z) ^ 2)
      ((2 * (R + wFn ε y)) • ((wFn ε y)⁻¹ • innerSL ℝ y)) y := by
    have h := (hw.const_add R).pow 2
    have hEq : (2 • (R + wFn ε y) ^ (2 - 1)) • ((wFn ε y)⁻¹ • innerSL ℝ y) =
        (2 * (R + wFn ε y)) • ((wFn ε y)⁻¹ • innerSL ℝ y) := by
      apply ContinuousLinearMap.ext; intro u
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, innerSL_apply_apply]
      ring
    rwa [hEq] at h
  have hden : HasFDerivAt (fun z => (R + wFn ε z) ^ 2 * wFn ε z) _ y :=
    hden1.mul hw
  have hden_ne : (R + wFn ε y) ^ 2 * wFn ε y ≠ 0 := by positivity
  have hinv := ((hasDerivAt_inv hden_ne).comp_hasFDerivAt y hden).const_mul (R ^ 2)
  have hfun : (fun y => R ^ 2 * ((fun y => y⁻¹) ∘ fun z => (R + wFn ε z) ^ 2 * wFn ε z) y) =
      hGradCoeff R ε := by
    ext z; simp [hGradCoeff, div_eq_mul_inv]
  rw [hfun] at hinv
  have hEq : R ^ 2 • (-(((R + wFn ε y) ^ 2 * wFn ε y) ^ 2)⁻¹ •
      ((R + wFn ε y) ^ 2 • ((wFn ε y)⁻¹ • innerSL ℝ y) +
        wFn ε y • ((2 * (R + wFn ε y)) • ((wFn ε y)⁻¹ • innerSL ℝ y)))) =
      hGrad2Coeff R ε y • innerSL ℝ y := by
    apply ContinuousLinearMap.ext; intro u
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, innerSL_apply_apply, hGrad2Coeff]
    field_simp [hwne, hRne]
    ring
  rwa [hEq] at hinv

private lemma jac1_hasFDerivAt {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε) (y : E3) :
    HasFDerivAt (jac1 R ε t) ((t * jacGradCoeff R ε t y) • innerSL ℝ y) y := by
  have hh := hFn_hasFDerivAt hR hε y
  have hhg := hGradCoeff_hasFDerivAt hR hε y
  have hns := hasFDerivAt_norm_sq_e3 y
  have ha : HasFDerivAt (alpha1 R ε t) ((t * hGradCoeff R ε y) • innerSL ℝ y) y := by
    have h := (hh.const_mul t).const_add 1
    have hEq : t • (hGradCoeff R ε y • innerSL ℝ y) = (t * hGradCoeff R ε y) • innerSL ℝ y := by
      apply ContinuousLinearMap.ext; intro u
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
      ring
    rw [hEq] at h
    exact h
  have hb : HasFDerivAt (beta1 R ε t) ((t * hGrad2Coeff R ε y) • innerSL ℝ y) y := by
    have h := hhg.const_mul t
    have hEq : t • (hGrad2Coeff R ε y • innerSL ℝ y) = (t * hGrad2Coeff R ε y) • innerSL ℝ y := by
      apply ContinuousLinearMap.ext; intro u
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
      ring
    rw [hEq] at h
    exact h
  have ha2 : HasFDerivAt (fun z => alpha1 R ε t z ^ 2) _ y := ha.pow 2
  have hbn : HasFDerivAt (fun z => beta1 R ε t z * ‖z‖ ^ 2) _ y := hb.mul hns
  have hab : HasFDerivAt (fun z => alpha1 R ε t z + beta1 R ε t z * ‖z‖ ^ 2) _ y := ha.add hbn
  have hj := ha2.mul hab
  have hEq : alpha1 R ε t y ^ 2 • ((t * hGradCoeff R ε y) • innerSL ℝ y +
        (beta1 R ε t y • ((2 : ℝ) • innerSL ℝ y) + ‖y‖ ^ 2 • ((t * hGrad2Coeff R ε y) • innerSL ℝ y))) +
      (alpha1 R ε t y + beta1 R ε t y * ‖y‖ ^ 2) • ((2 • alpha1 R ε t y ^ (2 - 1)) • ((t * hGradCoeff R ε y) • innerSL ℝ y)) =
      (t * jacGradCoeff R ε t y) • innerSL ℝ y := by
    apply ContinuousLinearMap.ext; intro u
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, nsmul_eq_mul, innerSL_apply_apply, jacGradCoeff, beta1]
    ring
  rw [hEq] at hj
  exact hj

private lemma vFn_hasFDerivAt {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (y : E3) :
    HasFDerivAt (vFn R ε) (dvFn R ε y) y := by
  have h1 := (hFn_hasFDerivAt hR hε y).smul (hasFDerivAt_id y)
  have hEq : hFn R ε y • ContinuousLinearMap.id ℝ E3 +
      (hGradCoeff R ε y • innerSL ℝ y).smulRight (id y) = dvFn R ε y := by
    apply ContinuousLinearMap.ext; intro u
    simp [dvFn, innerSL_apply_apply, smul_smul]
  rw [hEq] at h1
  exact h1

private lemma phi1_hasFDerivAt {R ε : ℝ} (t : ℝ) (hR : 0 < R) (hε : 0 < ε) (y : E3) :
    HasFDerivAt (phi1 R ε t) (dphi1 R ε t y) y := by
  have h1 := (hasFDerivAt_id y).add ((vFn_hasFDerivAt hR hε y).const_smul t)
  have hEq : ContinuousLinearMap.id ℝ E3 + t • dvFn R ε y = dphi1 R ε t y := by
    apply ContinuousLinearMap.ext; intro u
    simp only [dphi1, dvFn, alpha1, beta1, add_apply,
      FunLike.coe_smul, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, Pi.smul_apply, innerSL_apply_apply]
    module
  rw [hEq] at h1
  exact h1

private lemma dvFn_opNorm_le {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (y : E3) :
    ‖dvFn R ε y‖ ≤ 2 * R := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  simp only [dvFn, add_apply, FunLike.coe_smul,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    Pi.smul_apply, innerSL_apply_apply]
  have h1 : ‖hFn R ε y • u‖ ≤ R * ‖u‖ := by
    rw [norm_smul, Real.norm_of_nonneg (hFn_pos hR hε y).le]
    exact mul_le_mul_of_nonneg_right (hFn_lt_R hR hε y).le (norm_nonneg u)
  have h2 : ‖(hGradCoeff R ε y * inner ℝ y u) • y‖ ≤ (R / 4) * ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (hGradCoeff_nonneg R hε y)]
    have hcs : |inner ℝ y u| ≤ ‖y‖ * ‖u‖ := abs_real_inner_le_norm y u
    have hmul : hGradCoeff R ε y * |inner ℝ y u| * ‖y‖ ≤
        (hGradCoeff R ε y * ‖y‖ ^ 2) * ‖u‖ := by
      have hc := hGradCoeff_nonneg R hε y
      have hny := norm_nonneg y
      calc hGradCoeff R ε y * |inner ℝ y u| * ‖y‖
          ≤ hGradCoeff R ε y * (‖y‖ * ‖u‖) * ‖y‖ := by gcongr
        _ = (hGradCoeff R ε y * ‖y‖ ^ 2) * ‖u‖ := by ring
    have hbd := hGradCoeff_mul_norm_sq_le hR hε y
    nlinarith [norm_nonneg u]
  calc ‖hFn R ε y • u + hGradCoeff R ε y • (inner ℝ y u • y)‖
      = ‖hFn R ε y • u + (hGradCoeff R ε y * inner ℝ y u) • y‖ := by
        rw [smul_smul]
    _ ≤ ‖hFn R ε y • u‖ + ‖(hGradCoeff R ε y * inner ℝ y u) • y‖ := norm_add_le _ _
    _ ≤ R * ‖u‖ + (R / 4) * ‖u‖ := add_le_add h1 h2
    _ ≤ 2 * R * ‖u‖ := by nlinarith [norm_nonneg u]

private lemma vFn_lipschitz {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (y₁ y₂ : E3) :
    ‖vFn R ε y₁ - vFn R ε y₂‖ ≤ 2 * R * ‖y₁ - y₂‖ := by
  have hdiff : ∀ y ∈ (Set.univ : Set E3), DifferentiableAt ℝ (vFn R ε) y :=
    fun y _ => (vFn_hasFDerivAt hR hε y).differentiableAt
  have hbd : ∀ y ∈ (Set.univ : Set E3), ‖fderiv ℝ (vFn R ε) y‖ ≤ 2 * R := by
    intro y _
    rw [(vFn_hasFDerivAt hR hε y).fderiv]
    exact dvFn_opNorm_le hR hε y
  exact Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbd convex_univ
    (Set.mem_univ y₂) (Set.mem_univ y₁)

private lemma alpha1_bounds {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε) (ht : |t| ≤ 1 / (8 * R)) (y : E3) :
    7 / 8 ≤ alpha1 R ε t y ∧ alpha1 R ε t y ≤ 9 / 8 := by
  unfold alpha1
  have hh0 := (hFn_pos hR hε y).le
  have hhR := (hFn_lt_R hR hε y).le
  have habs : |t * hFn R ε y| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_nonneg hh0]
    calc |t| * hFn R ε y ≤ (1 / (8 * R)) * R := mul_le_mul ht hhR hh0 (by positivity)
      _ = 1 / 8 := by field_simp [hR.ne']
  rw [abs_le] at habs
  constructor <;> linarith

private lemma alpha1_add_beta1_bounds {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (ht : |t| ≤ 1 / (8 * R)) (y : E3) :
    27 / 32 ≤ alpha1 R ε t y + beta1 R ε t y * ‖y‖ ^ 2 ∧
      alpha1 R ε t y + beta1 R ε t y * ‖y‖ ^ 2 ≤ 37 / 32 := by
  have ha := alpha1_bounds hR hε ht y
  have hb0 : 0 ≤ hGradCoeff R ε y * ‖y‖ ^ 2 := mul_nonneg (hGradCoeff_nonneg R hε y) (sq_nonneg _)
  have hbR := hGradCoeff_mul_norm_sq_le hR hε y
  have habs : |beta1 R ε t y * ‖y‖ ^ 2| ≤ 1 / 32 := by
    unfold beta1
    rw [mul_assoc, abs_mul, abs_of_nonneg hb0]
    calc |t| * (hGradCoeff R ε y * ‖y‖ ^ 2) ≤ (1 / (8 * R)) * (R / 4) :=
          mul_le_mul ht hbR hb0 (by positivity)
      _ = 1 / 32 := by field_simp [hR.ne']; ring
  rw [abs_le] at habs
  constructor <;> linarith

private lemma jac1_bounds {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε) (ht : |t| ≤ 1 / (8 * R)) (y : E3) :
    1 / 2 ≤ jac1 R ε t y ∧ jac1 R ε t y ≤ 2 := by
  unfold jac1
  have ha := alpha1_bounds hR hε ht y
  have hb := alpha1_add_beta1_bounds hR hε ht y
  constructor <;> nlinarith

private lemma dphi1_det {R ε t : ℝ} (y : E3) :
    (dphi1 R ε t y).det = jac1 R ε t y := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  change LinearMap.det (dphi1 R ε t y : E3 →ₗ[ℝ] E3) = jac1 R ε t y
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  have hentry : ∀ i j : Fin 3,
      LinearMap.toMatrix b b (dphi1 R ε t y : E3 →ₗ[ℝ] E3) i j =
        (if i = j then alpha1 R ε t y else 0) + beta1 R ε t y * (y i * y j) := by
    intro i j
    rw [LinearMap.toMatrix_apply]
    simp only [b, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr,
      ContinuousLinearMap.coe_coe, dphi1, add_apply,
      FunLike.coe_smul, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, Pi.smul_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hin : inner ℝ y (EuclideanSpace.single j (1 : ℝ)) = y j := by
      rw [EuclideanSpace.inner_single_right, one_mul]
      simp
    have hsing : (EuclideanSpace.single j (1 : ℝ) : E3) i = if i = j then 1 else 0 := by
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    rw [hin, hsing]
    split_ifs <;> ring
  simp only [hentry]
  have hnorm : ‖y‖ ^ 2 = y 0 * y 0 + y 1 * y 1 + y 2 * y 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  unfold jac1
  rw [hnorm]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false]
  ring

private lemma dphi1_comp_inv {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε) (ht : |t| ≤ 1 / (8 * R)) (y : E3) :
    (dphi1 R ε t y).comp (dphi1Inv R ε t y) = ContinuousLinearMap.id ℝ E3 ∧
    (dphi1Inv R ε t y).comp (dphi1 R ε t y) = ContinuousLinearMap.id ℝ E3 := by
  have ha := alpha1_bounds hR hε ht y
  have hb := alpha1_add_beta1_bounds hR hε ht y
  have ha0 : alpha1 R ε t y ≠ 0 := by linarith
  have hab0 : alpha1 R ε t y + beta1 R ε t y * ‖y‖ ^ 2 ≠ 0 := by linarith
  set a := alpha1 R ε t y
  set b := beta1 R ε t y
  set c := b / (a * (a + b * ‖y‖ ^ 2))
  have hc1 : a * a⁻¹ = 1 := mul_inv_cancel₀ ha0
  have hc2 : a⁻¹ * a = 1 := inv_mul_cancel₀ ha0
  have hc3 : -a * c + b * a⁻¹ - b * c * ‖y‖ ^ 2 = 0 := by
    dsimp only [c]; field_simp [ha0, hab0]; ring
  have hc4 : a⁻¹ * b - c * a - c * b * ‖y‖ ^ 2 = 0 := by
    dsimp only [c]; field_simp [ha0, hab0]; ring
  constructor
  · apply ContinuousLinearMap.ext; intro u
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      dphi1, dphi1Inv, add_apply, sub_apply, FunLike.coe_smul,
      ContinuousLinearMap.smulRight_apply, Pi.smul_apply, innerSL_apply_apply,
      inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    change a • (a⁻¹ • u - c • (inner ℝ y u • y)) +
      b • ((a⁻¹ * inner ℝ y u - c * (inner ℝ y u * ‖y‖ ^ 2)) • y) = u
    have hcoeff : (-a * c + b * a⁻¹ - b * c * ‖y‖ ^ 2) * inner ℝ y u = 0 := by
      rw [hc3, zero_mul]
    calc a • (a⁻¹ • u - c • (inner ℝ y u • y)) +
          b • ((a⁻¹ * inner ℝ y u - c * (inner ℝ y u * ‖y‖ ^ 2)) • y)
        = (a * a⁻¹) • u + ((-a * c + b * a⁻¹ - b * c * ‖y‖ ^ 2) * inner ℝ y u) • y := by module
      _ = u := by rw [hc1, hcoeff, one_smul, zero_smul, add_zero]
  · apply ContinuousLinearMap.ext; intro u
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      dphi1, dphi1Inv, add_apply, sub_apply, FunLike.coe_smul,
      ContinuousLinearMap.smulRight_apply, Pi.smul_apply, innerSL_apply_apply,
      inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    change a⁻¹ • (a • u + b • (inner ℝ y u • y)) -
      c • ((a * inner ℝ y u + b * (inner ℝ y u * ‖y‖ ^ 2)) • y) = u
    have hcoeff : (a⁻¹ * b - c * a - c * b * ‖y‖ ^ 2) * inner ℝ y u = 0 := by
      rw [hc4, zero_mul]
    calc a⁻¹ • (a • u + b • (inner ℝ y u • y)) -
          c • ((a * inner ℝ y u + b * (inner ℝ y u * ‖y‖ ^ 2)) • y)
        = (a⁻¹ * a) • u + ((a⁻¹ * b - c * a - c * b * ‖y‖ ^ 2) * inner ℝ y u) • y := by module
      _ = u := by rw [hc2, hcoeff, one_smul, zero_smul, add_zero]

private lemma dphi1_apply_single {R ε t : ℝ} (y : E3) (a : Fin 3) :
    dphi1 R ε t y (EuclideanSpace.single a (1 : ℝ)) =
      ∑ b : Fin 3, matM R ε t y a b • EuclideanSpace.single b (1 : ℝ) := by
  ext c
  rw [Fin.sum_univ_three]
  simp only [dphi1, matM, add_apply, FunLike.coe_smul,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    Pi.smul_apply, innerSL_apply_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hin : inner ℝ y (EuclideanSpace.single a (1 : ℝ)) = y a := by
    rw [EuclideanSpace.inner_single_right, one_mul]; simp
  rw [hin]
  fin_cases a <;> fin_cases c <;> simp

private lemma dphi1Inv_apply_single {R ε t : ℝ} (y : E3) (a : Fin 3) :
    dphi1Inv R ε t y (EuclideanSpace.single a (1 : ℝ)) =
      ∑ b : Fin 3, matMInv R ε t y a b • EuclideanSpace.single b (1 : ℝ) := by
  ext c
  rw [Fin.sum_univ_three]
  simp only [dphi1Inv, matMInv, sub_apply, FunLike.coe_smul,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    Pi.smul_apply, innerSL_apply_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul]
  have hin : inner ℝ y (EuclideanSpace.single a (1 : ℝ)) = y a := by
    rw [EuclideanSpace.inner_single_right, one_mul]; simp
  rw [hin]
  fin_cases a <;> fin_cases c <;> simp

private lemma phi1_bilip {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε) (ht : |t| ≤ 1 / (8 * R)) (y₁ y₂ : E3) :
    (3 / 4) * ‖y₁ - y₂‖ ≤ ‖phi1 R ε t y₁ - phi1 R ε t y₂‖ ∧
    ‖phi1 R ε t y₁ - phi1 R ε t y₂‖ ≤ (5 / 4) * ‖y₁ - y₂‖ := by
  have hv : ‖t • (vFn R ε y₁ - vFn R ε y₂)‖ ≤ (1 / 4) * ‖y₁ - y₂‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have h1 := vFn_lipschitz hR hε y₁ y₂
    have h2 : |t| * (2 * R * ‖y₁ - y₂‖) ≤ (1 / (8 * R)) * (2 * R * ‖y₁ - y₂‖) :=
      mul_le_mul_of_nonneg_right ht (by positivity)
    have h3 : (1 / (8 * R)) * (2 * R * ‖y₁ - y₂‖) = (1 / 4) * ‖y₁ - y₂‖ := by
      field_simp [hR.ne']; ring
    nlinarith [abs_nonneg t]
  have hdiff : phi1 R ε t y₁ - phi1 R ε t y₂ = (y₁ - y₂) + t • (vFn R ε y₁ - vFn R ε y₂) := by
    unfold phi1; module
  rw [hdiff]
  constructor
  · have htri : ‖y₁ - y₂‖ ≤ ‖(y₁ - y₂) + t • (vFn R ε y₁ - vFn R ε y₂)‖ +
        ‖t • (vFn R ε y₁ - vFn R ε y₂)‖ := by
      have := norm_sub_le ((y₁ - y₂) + t • (vFn R ε y₁ - vFn R ε y₂)) (t • (vFn R ε y₁ - vFn R ε y₂))
      simpa using this
    linarith
  · exact (norm_add_le _ _).trans (by linarith)

private lemma phi1_bijective {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε) (ht : |t| ≤ 1 / (8 * R)) :
    Function.Bijective (phi1 R ε t) := by
  constructor
  · intro y₁ y₂ heq
    have h := (phi1_bilip hR hε ht y₁ y₂).1
    rw [heq, sub_self, norm_zero] at h
    have h0 : ‖y₁ - y₂‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  · intro z
    let g : E3 → E3 := fun y => z - t • vFn R ε y
    have hcontr : ContractingWith (1 / 4 : NNReal) g := by
      refine ⟨by norm_num, ?_⟩
      apply LipschitzWith.of_dist_le_mul
      intro y₁ y₂
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : g y₁ - g y₂ = -(t • (vFn R ε y₁ - vFn R ε y₂)) := by
        dsimp only [g]; module
      rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs]
      have h1 := vFn_lipschitz hR hε y₁ y₂
      have h2 : |t| * (2 * R * ‖y₁ - y₂‖) ≤ (1 / (8 * R)) * (2 * R * ‖y₁ - y₂‖) :=
        mul_le_mul_of_nonneg_right ht (by positivity)
      have h3 : (1 / (8 * R)) * (2 * R * ‖y₁ - y₂‖) = ((1 / 4 : NNReal) : ℝ) * ‖y₁ - y₂‖ := by
        push_cast; field_simp [hR.ne']; ring
      nlinarith [abs_nonneg t]
    obtain ⟨y, hy, _, _⟩ := hcontr.exists_fixedPoint 0 (edist_ne_top _ _)
    refine ⟨y, ?_⟩
    have hy' : z - t • vFn R ε y = y := hy
    unfold phi1
    calc y + t • vFn R ε y = (z - t • vFn R ε y) + t • vFn R ε y := by rw [hy']
      _ = z := sub_add_cancel z _

private noncomputable def phi1Inv (R ε t : ℝ) : E3 → E3 :=
  Function.invFun (phi1 R ε t)

private lemma phi1_phi1Inv {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε) (ht : |t| ≤ 1 / (8 * R)) (z : E3) :
    phi1 R ε t (phi1Inv R ε t z) = z :=
  Function.invFun_eq ((phi1_bijective hR hε ht).surjective z)

private lemma phi1Inv_phi1 {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε) (ht : |t| ≤ 1 / (8 * R)) (y : E3) :
    phi1Inv R ε t (phi1 R ε t y) = y :=
  Function.leftInverse_invFun (phi1_bijective hR hε ht).injective y

private lemma phi1Inv_bilip {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε) (ht : |t| ≤ 1 / (8 * R)) (z₁ z₂ : E3) :
    (4 / 5) * ‖z₁ - z₂‖ ≤ ‖phi1Inv R ε t z₁ - phi1Inv R ε t z₂‖ ∧
    ‖phi1Inv R ε t z₁ - phi1Inv R ε t z₂‖ ≤ (4 / 3) * ‖z₁ - z₂‖ := by
  have h := phi1_bilip hR hε ht (phi1Inv R ε t z₁) (phi1Inv R ε t z₂)
  rw [phi1_phi1Inv hR hε ht z₁, phi1_phi1Inv hR hε ht z₂] at h
  constructor <;> linarith

private lemma phi1Inv_continuous {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε) (ht : |t| ≤ 1 / (8 * R)) :
    Continuous (phi1Inv R ε t) := by
  refine (LipschitzWith.of_dist_le_mul (K := (4 / 3 : NNReal)) (fun z₁ z₂ => ?_)).continuous
  rw [dist_eq_norm, dist_eq_norm]
  simpa using (phi1Inv_bilip hR hε ht z₁ z₂).2

private lemma phi1Inv_hasFDerivAt {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε) (ht : |t| ≤ 1 / (8 * R)) (z : E3) :
    HasFDerivAt (phi1Inv R ε t) (dphi1Inv R ε t (phi1Inv R ε t z)) z := by
  set y := phi1Inv R ε t z
  have hyz : phi1 R ε t y = z := phi1_phi1Inv hR hε ht z
  have hfd := phi1_hasFDerivAt t hR hε y
  have hcomp := (dphi1_comp_inv hR hε ht y).2
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hfd ⊢
  have hcont : Tendsto (fun h : E3 => phi1Inv R ε t (z + h) - y) (nhds 0) (nhds 0) := by
    have h1 := ((phi1Inv_continuous hR hε ht).continuousAt (x := z)).tendsto
    have h2 : Tendsto (fun h : E3 => z + h) (nhds (0 : E3)) (nhds z) := by
      simpa using (tendsto_const_nhds (x := z)).add (tendsto_id (x := nhds (0 : E3)))
    simpa [y] using (h1.comp h2).sub_const y
  have hlo1 : (fun h : E3 => phi1 R ε t (y + (phi1Inv R ε t (z + h) - y)) - phi1 R ε t y -
      dphi1 R ε t y (phi1Inv R ε t (z + h) - y)) =o[nhds 0]
      (fun h : E3 => phi1Inv R ε t (z + h) - y) :=
    hfd.comp_tendsto hcont
  have hbo : (fun h : E3 => phi1Inv R ε t (z + h) - y) =O[nhds 0] (fun h : E3 => h) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨4 / 3, Eventually.of_forall (fun h => ?_)⟩
    have hb := (phi1Inv_bilip hR hε ht (z + h) z).2
    simpa [y, add_sub_cancel_left] using hb
  have hlo2 : (fun h : E3 => h - dphi1 R ε t y (phi1Inv R ε t (z + h) - y)) =o[nhds 0]
      (fun h : E3 => h) := by
    have := hlo1.trans_isBigO hbo
    refine this.congr' (Eventually.of_forall (fun h => ?_)) (Eventually.of_forall (fun _ => rfl))
    dsimp only
    rw [add_sub_cancel, phi1_phi1Inv hR hε ht (z + h), hyz, add_sub_cancel_left]
  have hlo3 := ((dphi1Inv R ε t y).isBigO_comp _ _).trans_isLittleO hlo2
  have hlo4 := hlo3.neg_left
  refine hlo4.congr' (Eventually.of_forall (fun h => ?_)) (Eventually.of_forall (fun _ => rfl))
  dsimp only
  have hmul : dphi1Inv R ε t y (dphi1 R ε t y (phi1Inv R ε t (z + h) - y)) =
      phi1Inv R ε t (z + h) - y := by
    have := congrArg (fun f : E3 →L[ℝ] E3 => f (phi1Inv R ε t (z + h) - y)) hcomp
    simpa [ContinuousLinearMap.comp_apply] using this
  rw [map_sub, hmul]
  change -(dphi1Inv R ε t y h - (phi1Inv R ε t (z + h) - phi1Inv R ε t z)) =
    phi1Inv R ε t (z + h) - phi1Inv R ε t z - dphi1Inv R ε t y h
  abel

private lemma phi1_integral_cov {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε) (ht : |t| ≤ 1 / (8 * R))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E3 → F) :
    ∫ y : E3, f y = ∫ x : E3, jac1 R ε t x • f (phi1 R ε t x) := by
  have hbij := phi1_bijective hR hε ht
  have himg : phi1 R ε t '' Set.univ = Set.univ := Set.image_univ.trans hbij.surjective.range_eq
  have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
    MeasurableSet.univ (fun x _ => (phi1_hasFDerivAt t hR hε x).hasFDerivWithinAt)
    hbij.injective.injOn f
  rw [himg, setIntegral_univ, setIntegral_univ] at hcov
  rw [hcov]
  congr 1
  ext x
  rw [dphi1_det, abs_of_pos (by linarith [(jac1_bounds hR hε ht x).1])]

private lemma phi1_lintegral_cov {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε) (ht : |t| ≤ 1 / (8 * R))
    (f : E3 → ENNReal) :
    ∫⁻ y : E3, f y = ∫⁻ x : E3, ENNReal.ofReal (jac1 R ε t x) * f (phi1 R ε t x) := by
  have hbij := phi1_bijective hR hε ht
  have himg : phi1 R ε t '' Set.univ = Set.univ := Set.image_univ.trans hbij.surjective.range_eq
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    MeasurableSet.univ (fun x _ => (phi1_hasFDerivAt t hR hε x).hasFDerivWithinAt)
    hbij.injective.injOn f
  rw [himg, setLIntegral_univ, setLIntegral_univ] at hcov
  rw [hcov]
  congr 1
  ext x
  rw [dphi1_det, abs_of_pos (by linarith [(jac1_bounds hR hε ht x).1])]

/- N-particle product diffeomorphism PhiN and Jacobian JN -/

private noncomputable def PhiN {N : ℕ} (R ε t : ℝ) (x : Fin N → E3) : Fin N → E3 :=
  fun i => phi1 R ε t (x i)

private noncomputable def PhiNInv {N : ℕ} (R ε t : ℝ) (y : Fin N → E3) : Fin N → E3 :=
  fun i => phi1Inv R ε t (y i)

private noncomputable def JN {N : ℕ} (R ε t : ℝ) (x : Fin N → E3) : ℝ :=
  ∏ i : Fin N, jac1 R ε t (x i)

private lemma PhiN_PhiNInv {N : ℕ} {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε) (ht : |t| ≤ 1 / (8 * R))
    (y : Fin N → E3) : PhiN R ε t (PhiNInv R ε t y) = y := by
  ext i a; exact congrArg (fun z : E3 => z a) (phi1_phi1Inv hR hε ht (y i))

private lemma PhiNInv_PhiN {N : ℕ} {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε) (ht : |t| ≤ 1 / (8 * R))
    (x : Fin N → E3) : PhiNInv R ε t (PhiN R ε t x) = x := by
  ext i a; exact congrArg (fun z : E3 => z a) (phi1Inv_phi1 hR hε ht (x i))

private lemma JN_bounds {N : ℕ} {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε) (ht : |t| ≤ 1 / (8 * R))
    (x : Fin N → E3) : (1 / 2 : ℝ) ^ N ≤ JN R ε t x ∧ JN R ε t x ≤ 2 ^ N := by
  unfold JN
  constructor
  · calc (1 / 2 : ℝ) ^ N = ∏ _i : Fin N, (1 / 2 : ℝ) := by simp
      _ ≤ ∏ i : Fin N, jac1 R ε t (x i) :=
          Finset.prod_le_prod (fun _ _ => by norm_num) (fun i _ => (jac1_bounds hR hε ht (x i)).1)
  · calc ∏ i : Fin N, jac1 R ε t (x i) ≤ ∏ _i : Fin N, (2 : ℝ) :=
          Finset.prod_le_prod (fun i _ => by linarith [(jac1_bounds hR hε ht (x i)).1])
            (fun i _ => (jac1_bounds hR hε ht (x i)).2)
      _ = 2 ^ N := by simp

private lemma JN_pos {N : ℕ} {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε) (ht : |t| ≤ 1 / (8 * R))
    (x : Fin N → E3) : 0 < JN R ε t x :=
  lt_of_lt_of_le (by positivity) (JN_bounds hR hε ht x).1

private lemma phi1_measurable {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε) : Measurable (phi1 R ε t) :=
  (Continuous.measurable (continuous_iff_continuousAt.mpr fun y =>
    (phi1_hasFDerivAt t hR hε y).continuousAt))

private lemma PhiN_continuous {N : ℕ} {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    Continuous (PhiN (N := N) R ε t) :=
  continuous_pi fun i =>
    (continuous_iff_continuousAt.mpr fun y => (phi1_hasFDerivAt t hR hε y).continuousAt).comp
      (continuous_apply i)

private lemma PhiNInv_continuous {N : ℕ} {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε) (ht : |t| ≤ 1 / (8 * R)) :
    Continuous (PhiNInv (N := N) R ε t) :=
  continuous_pi fun i => (phi1Inv_continuous hR hε ht).comp (continuous_apply i)

private lemma jac1_continuous {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε) : Continuous (jac1 R ε t) :=
  continuous_iff_continuousAt.mpr fun y => (jac1_hasFDerivAt hR hε y).continuousAt

private lemma JN_continuous {N : ℕ} {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    Continuous (JN (N := N) R ε t) :=
  continuous_finsetProd Finset.univ fun i _ =>
    (jac1_continuous hR hε).comp (continuous_apply i)

private lemma coord_update_integral_cov {N : ℕ} {R ε t : ℝ}
    (hR : 0 < R) (hε : 0 < ε) (ht : |t| ≤ 1 / (8 * R))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (i : Fin N) (f : (Fin N → E3) → F) :
    ∫ x : Fin N → E3, f x =
      ∫ x : Fin N → E3, jac1 R ε t (x i) • f (Function.update x i (phi1 R ε t (x i))) := by
  let eqSub : (Fin N → E3) ≃ᵐ (({k : Fin N // k = i} → E3) × ({k : Fin N // k ≠ i} → E3)) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => E3) (fun k => k = i)
  let eqOne : E3 ≃ᵐ ({k : Fin N // k = i} → E3) := by
    letI : Unique {k : Fin N // k = i} :=
      { default := ⟨i, rfl⟩, uniq := fun k => Subtype.ext k.property }
    exact (MeasurableEquiv.funUnique {k : Fin N // k = i} E3).symm
  have hmp_one : MeasurePreserving eqOne volume volume := by
    let : Unique {k : Fin N // k = i} :=
      { default := ⟨i, rfl⟩, uniq := fun k => Subtype.ext k.property }
    exact (volume_preserving_funUnique {k : Fin N // k = i} E3).symm
      (MeasurableEquiv.funUnique {k : Fin N // k = i} E3)
  let ev : (E3 × ({k : Fin N // k ≠ i} → E3)) ≃ᵐ (Fin N → E3) :=
    (MeasurableEquiv.prodCongr eqOne (MeasurableEquiv.refl ({k : Fin N // k ≠ i} → E3))).trans eqSub.symm
  have hmp_ev : MeasurePreserving ev (volume.prod volume) volume := by
    have hmp_sub := (volume_preserving_piEquivPiSubtypeProd (fun _ : Fin N => E3) (fun k => k = i)).symm eqSub
    have hmp_prod : MeasurePreserving (Prod.map eqOne id) (volume.prod volume) (volume.prod volume) :=
      hmp_one.prod (MeasurePreserving.id (volume : Measure ({k : Fin N // k ≠ i} → E3)))
    have hvol_eq : @Measure.pi {k : Fin N // k = i} (fun _ => E3) (Fintype.subtypeEq i) (fun _ => inferInstance) (fun _ => volume) =
        @Measure.pi {k : Fin N // k = i} (fun _ => E3) (Subtype.fintype (fun k => k = i)) (fun _ => inferInstance) (fun _ => volume) :=
      congrArg (fun ft : Fintype {k : Fin N // k = i} => @Measure.pi {k : Fin N // k = i} (fun _ => E3) ft (fun _ => inferInstance) (fun _ => volume)) (Subsingleton.elim _ _)
    have hmp_sub' : MeasurePreserving eqSub.symm (volume.prod volume) volume := by
      refine ⟨eqSub.symm.measurable, ?_⟩
      show Measure.map (⇑eqSub.symm) ((@Measure.pi {k : Fin N // k = i} (fun _ => E3) (Fintype.subtypeEq i) (fun _ => inferInstance) (fun _ => volume)).prod volume) = volume
      rw [hvol_eq]
      exact hmp_sub.map_eq
    exact hmp_sub'.comp hmp_prod
  have hev_apply : ∀ (v : E3) (r : {k : Fin N // k ≠ i} → E3), ev (v, r) i = v := fun v r => by
    simp [ev, eqSub, eqOne, MeasurableEquiv.piEquivPiSubtypeProd]; rfl
  have hev_ne : ∀ (v : E3) (r : {k : Fin N // k ≠ i} → E3) (k : {k : Fin N // k ≠ i}),
      ev (v, r) k.val = r k := fun v r k => by
    simp [ev, eqSub, eqOne, MeasurableEquiv.piEquivPiSubtypeProd, k.property]; rfl
  have hev_upd : ∀ (v v' : E3) (r : {k : Fin N // k ≠ i} → E3),
      Function.update (ev (v, r)) i v' = ev (v', r) := by
    intro v v' r
    funext k
    by_cases hki : k = i
    · subst hki; simp [hev_apply]
    · rw [Function.update_of_ne hki, hev_ne v r ⟨k, hki⟩, hev_ne v' r ⟨k, hki⟩]
  have hstep : ∀ g : (Fin N → E3) → F,
      ∫ x, g x = ∫ p : E3 × ({k : Fin N // k ≠ i} → E3), g (ev p) ∂(volume.prod volume) := fun g =>
    (hmp_ev.integral_comp' g).symm
  rw [hstep f, hstep (fun x => jac1 R ε t (x i) • f (Function.update x i (phi1 R ε t (x i))))]
  have hsimp : (fun p : E3 × ({k : Fin N // k ≠ i} → E3) =>
      jac1 R ε t (ev p i) • f (Function.update (ev p) i (phi1 R ε t (ev p i)))) =
      (fun p => jac1 R ε t p.1 • f (ev (phi1 R ε t p.1, p.2))) := by
    ext ⟨v, r⟩; rw [hev_apply, hev_upd]
  rw [hsimp]
  have hbi : Integrable (fun p : E3 × ({k : Fin N // k ≠ i} → E3) => f (ev p))
      (volume.prod volume) ↔
      Integrable (fun p : E3 × ({k : Fin N // k ≠ i} → E3) =>
        jac1 R ε t p.1 • f (ev (phi1 R ε t p.1, p.2)))
        (volume.prod volume) := by
    have hmeas_iff : AEStronglyMeasurable (fun p : E3 × ({k : Fin N // k ≠ i} → E3) => f (ev p))
          (volume.prod volume) ↔
        AEStronglyMeasurable (fun p : E3 × ({k : Fin N // k ≠ i} → E3) =>
          jac1 R ε t p.1 • f (ev (phi1 R ε t p.1, p.2))) (volume.prod volume) := by
      let ψ : E3 × ({k : Fin N // k ≠ i} → E3) ≃ᵐ E3 × ({k : Fin N // k ≠ i} → E3) :=
        { toFun := fun p => (phi1 R ε t p.1, p.2)
          invFun := fun p => (phi1Inv R ε t p.1, p.2)
          left_inv := fun ⟨v, r⟩ => by simp [phi1Inv_phi1 hR hε ht]
          right_inv := fun ⟨v, r⟩ => by simp [phi1_phi1Inv hR hε ht]
          measurable_toFun := ((phi1_measurable hR hε).comp measurable_fst).prodMk measurable_snd
          measurable_invFun := ((phi1Inv_continuous hR hε ht).measurable.comp measurable_fst).prodMk measurable_snd }
      have hnull : ∀ s : Set (E3 × ({k : Fin N // k ≠ i} → E3)), MeasurableSet s →
          ((volume.prod volume) (ψ ⁻¹' s) = 0 ↔ (volume.prod volume) s = 0) := by
        intro s hs
        let ind : (E3 × ({k : Fin N // k ≠ i} → E3)) → ENNReal := s.indicator (fun _ => (1 : ENNReal))
        have hind_meas : Measurable ind := measurable_const.indicator hs
        have hlint : ∫⁻ p : E3 × ({k : Fin N // k ≠ i} → E3), ind p ∂(volume.prod volume) =
            ∫⁻ p : E3 × ({k : Fin N // k ≠ i} → E3),
              ENNReal.ofReal (jac1 R ε t p.1) * ind (ψ p) ∂(volume.prod volume) := by
          have hm2 : Measurable (fun p : E3 × ({k : Fin N // k ≠ i} → E3) =>
              ENNReal.ofReal (jac1 R ε t p.1) * ind (ψ p)) :=
            (ENNReal.measurable_ofReal.comp ((jac1_continuous hR hε).measurable.comp measurable_fst)).mul
              (hind_meas.comp ψ.measurable)
          rw [MeasureTheory.lintegral_prod_symm' _ hind_meas,
            MeasureTheory.lintegral_prod_symm' _ hm2]
          congr 1; ext r
          exact phi1_lintegral_cov hR hε ht (fun v => ind (v, r))
        have hls : (volume.prod volume) s = ∫⁻ p, ind p ∂(volume.prod volume) := by
          dsimp only [ind]; rw [lintegral_indicator hs]; simp
        have hpre : (volume.prod volume) (ψ ⁻¹' s) = ∫⁻ p, ind (ψ p) ∂(volume.prod volume) := by
          have h1 : (fun p => ind (ψ p)) = (ψ ⁻¹' s).indicator (fun _ => (1 : ENNReal)) := by
            ext p; dsimp only [ind]; by_cases hp : ψ p ∈ s <;> simp [hp]
          rw [h1, lintegral_indicator (ψ.measurable hs)]; simp
        rw [hls, hpre, hlint]
        constructor
        · intro h0
          have hae : (fun p => ind (ψ p)) =ᵐ[volume.prod volume] 0 :=
            (lintegral_eq_zero_iff (hind_meas.comp ψ.measurable)).mp h0
          refine (lintegral_eq_zero_iff
            ((ENNReal.measurable_ofReal.comp ((jac1_continuous hR hε).measurable.comp measurable_fst)).mul
              (hind_meas.comp ψ.measurable))).mpr ?_
          filter_upwards [hae] with p hp
          change ENNReal.ofReal (jac1 R ε t p.1) * ind (ψ p) = 0
          rw [show ind (ψ p) = 0 from hp, mul_zero]
        · intro h0
          have hae : (fun p => ENNReal.ofReal (jac1 R ε t p.1) * ind (ψ p)) =ᵐ[volume.prod volume] 0 :=
            (lintegral_eq_zero_iff
              ((ENNReal.measurable_ofReal.comp ((jac1_continuous hR hε).measurable.comp measurable_fst)).mul
                (hind_meas.comp ψ.measurable))).mp h0
          refine (lintegral_eq_zero_iff (hind_meas.comp ψ.measurable)).mpr ?_
          filter_upwards [hae] with p hp
          have hjpos : ENNReal.ofReal (jac1 R ε t p.1) ≠ 0 := by
            rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith [(jac1_bounds hR hε ht p.1).1]
          exact (mul_eq_zero.mp hp).resolve_left hjpos
      have hqm_to : Measure.QuasiMeasurePreserving ψ (volume.prod volume) (volume.prod volume) :=
        ⟨ψ.measurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => by
          rw [Measure.map_apply ψ.measurable hs]
          exact (hnull s hs).mpr h0⟩
      have hqm_inv : Measure.QuasiMeasurePreserving ψ.symm (volume.prod volume) (volume.prod volume) :=
        ⟨ψ.symm.measurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => by
          rw [Measure.map_apply ψ.symm.measurable hs]
          have hpre : ψ ⁻¹' (ψ.symm ⁻¹' s) = s := by ext p; simp
          rw [← hpre] at h0
          exact (hnull (ψ.symm ⁻¹' s) (ψ.symm.measurable hs)).mp h0⟩
      have hj_meas : AEStronglyMeasurable (fun p : E3 × ({k : Fin N // k ≠ i} → E3) => jac1 R ε t p.1)
          (volume.prod volume) :=
        ((jac1_continuous hR hε).measurable.comp measurable_fst).aestronglyMeasurable
      have hjinv_meas : AEStronglyMeasurable (fun p : E3 × ({k : Fin N // k ≠ i} → E3) => (jac1 R ε t p.1)⁻¹)
          (volume.prod volume) :=
        (((jac1_continuous hR hε).measurable.comp measurable_fst).inv).aestronglyMeasurable
      constructor
      · intro hf
        exact hj_meas.smul (hf.comp_quasiMeasurePreserving hqm_to)
      · intro hgf
        have hcomp : AEStronglyMeasurable
            (fun p : E3 × ({k : Fin N // k ≠ i} → E3) => f (ev (phi1 R ε t p.1, p.2)))
            (volume.prod volume) := by
          have h1 := hjinv_meas.smul hgf
          refine h1.congr (Eventually.of_forall fun p => ?_)
          change (jac1 R ε t p.1)⁻¹ • (jac1 R ε t p.1 • f (ev (phi1 R ε t p.1, p.2))) = _
          have hj0 : jac1 R ε t p.1 ≠ 0 := by linarith [(jac1_bounds hR hε ht p.1).1]
          rw [smul_smul, inv_mul_cancel₀ hj0, one_smul]
        have h2 := hcomp.comp_quasiMeasurePreserving hqm_inv
        refine h2.congr (Eventually.of_forall fun ⟨v, r⟩ => ?_)
        simp [ψ, phi1_phi1Inv hR hε ht]
    have hlint_eq : ∀ hf : AEStronglyMeasurable (fun p : E3 × ({k : Fin N // k ≠ i} → E3) => f (ev p))
        (volume.prod volume),
        ∫⁻ p, ‖f (ev p)‖ₑ ∂(volume.prod volume) =
          ∫⁻ p, ‖jac1 R ε t p.1 • f (ev (phi1 R ε t p.1, p.2))‖ₑ ∂(volume.prod volume) := by
      intro hf
      have hgf := hmeas_iff.mp hf
      rw [MeasureTheory.lintegral_prod_symm _ hf.enorm,
        MeasureTheory.lintegral_prod_symm _ hgf.enorm]
      congr 1; ext r
      rw [phi1_lintegral_cov hR hε ht (fun v => ‖f (ev (v, r))‖ₑ)]
      congr 1; ext v
      rw [enorm_smul, Real.enorm_eq_ofReal (by linarith [(jac1_bounds hR hε ht v).1])]
    constructor
    · intro h1
      refine ⟨hmeas_iff.mp h1.1, ?_⟩
      rw [HasFiniteIntegral, ← hlint_eq h1.1]
      exact h1.2
    · intro h2
      have hf := hmeas_iff.mpr h2.1
      refine ⟨hf, ?_⟩
      rw [HasFiniteIntegral, hlint_eq hf]
      exact h2.2
  by_cases hInt : Integrable (fun p : E3 × ({k : Fin N // k ≠ i} → E3) => f (ev p))
      (volume.prod volume)
  · have hInt2 := hbi.mp hInt
    rw [MeasureTheory.integral_prod_symm _ hInt, MeasureTheory.integral_prod_symm _ hInt2]
    congr 1; ext r
    exact phi1_integral_cov hR hε ht (fun v => f (ev (v, r)))
  · have hInt2 : ¬Integrable (fun p : E3 × ({k : Fin N // k ≠ i} → E3) =>
        jac1 R ε t p.1 • f (ev (phi1 R ε t p.1, p.2)))
        (volume.prod volume) := fun h => hInt (hbi.mpr h)
    rw [integral_undef hInt, integral_undef hInt2]

private lemma phiN_integral_cov {N : ℕ} {R ε t : ℝ}
    (hR : 0 < R) (hε : 0 < ε) (ht : |t| ≤ 1 / (8 * R))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : (Fin N → E3) → F) :
    ∫ y : Fin N → E3, f y = ∫ x : Fin N → E3, JN R ε t x • f (PhiN R ε t x) := by
  have hstep : ∀ (k : ℕ) (hk : k ≤ N),
      ∫ y : Fin N → E3, f y =
        ∫ x : Fin N → E3,
          (∏ i : Fin N, if i.val < k then jac1 R ε t (x i) else 1) •
            f (fun i => if i.val < k then phi1 R ε t (x i) else x i) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      rw [ih (Nat.le_of_succ_le hk)]
      let idx : Fin N := ⟨k, hk⟩
      rw [coord_update_integral_cov hR hε ht idx]
      congr 1; ext x
      rw [smul_smul]
      congr 1
      · have hprod : jac1 R ε t (x idx) *
            (∏ i : Fin N, if i.val < k then jac1 R ε t (Function.update x idx (phi1 R ε t (x idx)) i) else 1) =
            ∏ i : Fin N, if i.val < k + 1 then jac1 R ε t (x i) else 1 := by
          conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx)]
          have hidx_val : (if idx.val < k + 1 then jac1 R ε t (x idx) else 1) = jac1 R ε t (x idx) := by
            simp [idx]
          rw [hidx_val]
          congr 1
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx)]
          have hidx0 : (if idx.val < k then jac1 R ε t (Function.update x idx (phi1 R ε t (x idx)) idx) else 1) = 1 := by
            simp [idx]
          rw [hidx0, one_mul]
          refine Finset.prod_congr rfl fun i hi => ?_
          have hne : i ≠ idx := (Finset.mem_erase.mp hi).1
          have hval_ne : i.val ≠ k := fun h => hne (Fin.ext h)
          rw [Function.update_of_ne hne]
          have hiff : i.val < k ↔ i.val < k + 1 := by omega
          simp [hiff]
        exact hprod
      · congr 1; ext i a
        by_cases hne : i = idx
        · subst hne; simp [idx]
        · have hval_ne : i.val ≠ k := fun h => hne (Fin.ext h)
          rw [Function.update_of_ne hne]
          have hiff : i.val < k ↔ i.val < k + 1 := by omega
          simp [hiff]
  have hN := hstep N (le_refl N)
  simp only [Fin.is_lt, ite_true] at hN
  exact hN

private lemma phiN_integral_cov_inv {N : ℕ} {R ε t : ℝ}
    (hR : 0 < R) (hε : 0 < ε) (ht : |t| ≤ 1 / (8 * R))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (g : (Fin N → E3) → F) :
    ∫ y : Fin N → E3, (JN R ε t (PhiNInv R ε t y))⁻¹ • g (PhiNInv R ε t y) =
      ∫ x : Fin N → E3, g x := by
  rw [phiN_integral_cov hR hε ht (fun y => (JN R ε t (PhiNInv R ε t y))⁻¹ • g (PhiNInv R ε t y))]
  congr 1; ext x
  rw [PhiNInv_PhiN hR hε ht, smul_smul, mul_inv_cancel₀ (JN_pos hR hε ht x).ne', one_smul]

private lemma coord_update_lintegral_cov {N : ℕ} {R ε t : ℝ}
    (hR : 0 < R) (hε : 0 < ε) (ht : |t| ≤ 1 / (8 * R))
    (i : Fin N) {f : (Fin N → E3) → ENNReal} (hf : Measurable f) :
    ∫⁻ x : Fin N → E3, f x =
      ∫⁻ x : Fin N → E3,
        ENNReal.ofReal (jac1 R ε t (x i)) * f (Function.update x i (phi1 R ε t (x i))) := by
  let eqSub : (Fin N → E3) ≃ᵐ (({k : Fin N // k = i} → E3) × ({k : Fin N // k ≠ i} → E3)) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => E3) (fun k => k = i)
  let eqOne : E3 ≃ᵐ ({k : Fin N // k = i} → E3) := by
    letI : Unique {k : Fin N // k = i} :=
      { default := ⟨i, rfl⟩, uniq := fun k => Subtype.ext k.property }
    exact (MeasurableEquiv.funUnique {k : Fin N // k = i} E3).symm
  have hmp_one : MeasurePreserving eqOne volume volume := by
    let : Unique {k : Fin N // k = i} :=
      { default := ⟨i, rfl⟩, uniq := fun k => Subtype.ext k.property }
    exact (volume_preserving_funUnique {k : Fin N // k = i} E3).symm
      (MeasurableEquiv.funUnique {k : Fin N // k = i} E3)
  let ev : (E3 × ({k : Fin N // k ≠ i} → E3)) ≃ᵐ (Fin N → E3) :=
    (MeasurableEquiv.prodCongr eqOne (MeasurableEquiv.refl ({k : Fin N // k ≠ i} → E3))).trans eqSub.symm
  have hmp_ev : MeasurePreserving ev (volume.prod volume) volume := by
    have hmp_sub := (volume_preserving_piEquivPiSubtypeProd (fun _ : Fin N => E3) (fun k => k = i)).symm eqSub
    have hmp_prod : MeasurePreserving (Prod.map eqOne id) (volume.prod volume) (volume.prod volume) :=
      hmp_one.prod (MeasurePreserving.id (volume : Measure ({k : Fin N // k ≠ i} → E3)))
    have hvol_eq : @Measure.pi {k : Fin N // k = i} (fun _ => E3) (Fintype.subtypeEq i) (fun _ => inferInstance) (fun _ => volume) =
        @Measure.pi {k : Fin N // k = i} (fun _ => E3) (Subtype.fintype (fun k => k = i)) (fun _ => inferInstance) (fun _ => volume) :=
      congrArg (fun ft : Fintype {k : Fin N // k = i} => @Measure.pi {k : Fin N // k = i} (fun _ => E3) ft (fun _ => inferInstance) (fun _ => volume)) (Subsingleton.elim _ _)
    have hmp_sub' : MeasurePreserving eqSub.symm (volume.prod volume) volume := by
      refine ⟨eqSub.symm.measurable, ?_⟩
      show Measure.map (⇑eqSub.symm) ((@Measure.pi {k : Fin N // k = i} (fun _ => E3) (Fintype.subtypeEq i) (fun _ => inferInstance) (fun _ => volume)).prod volume) = volume
      rw [hvol_eq]
      exact hmp_sub.map_eq
    exact hmp_sub'.comp hmp_prod
  have hev_apply : ∀ (v : E3) (r : {k : Fin N // k ≠ i} → E3), ev (v, r) i = v := fun v r => by
    simp [ev, eqSub, eqOne, MeasurableEquiv.piEquivPiSubtypeProd]; rfl
  have hev_ne : ∀ (v : E3) (r : {k : Fin N // k ≠ i} → E3) (k : {k : Fin N // k ≠ i}),
      ev (v, r) k.val = r k := fun v r k => by
    simp [ev, eqSub, eqOne, MeasurableEquiv.piEquivPiSubtypeProd, k.property]; rfl
  have hev_upd : ∀ (v v' : E3) (r : {k : Fin N // k ≠ i} → E3),
      Function.update (ev (v, r)) i v' = ev (v', r) := by
    intro v v' r
    funext k
    by_cases hki : k = i
    · subst hki; simp [hev_apply]
    · rw [Function.update_of_ne hki, hev_ne v r ⟨k, hki⟩, hev_ne v' r ⟨k, hki⟩]
  have hm_rhs : Measurable (fun x : Fin N → E3 =>
      ENNReal.ofReal (jac1 R ε t (x i)) * f (Function.update x i (phi1 R ε t (x i)))) := by
    refine (ENNReal.measurable_ofReal.comp ((jac1_continuous hR hε).measurable.comp (measurable_pi_apply i))).mul ?_
    refine hf.comp (measurable_pi_lambda _ fun k => ?_)
    by_cases hki : k = i
    · subst hki
      simp only [Function.update_self]
      exact (phi1_measurable hR hε).comp (measurable_pi_apply k)
    · simp only [Function.update_of_ne hki]
      exact measurable_pi_apply k
  rw [← hmp_ev.lintegral_comp hf, ← hmp_ev.lintegral_comp hm_rhs]
  have hsimp : (fun p : E3 × ({k : Fin N // k ≠ i} → E3) =>
      ENNReal.ofReal (jac1 R ε t (ev p i)) * f (Function.update (ev p) i (phi1 R ε t (ev p i)))) =
      (fun p => ENNReal.ofReal (jac1 R ε t p.1) * f (ev (phi1 R ε t p.1, p.2))) := by
    ext ⟨v, r⟩; rw [hev_apply, hev_upd]
  rw [hsimp]
  have hm1 : Measurable (fun p : E3 × ({k : Fin N // k ≠ i} → E3) => f (ev p)) :=
    hf.comp ev.measurable
  have hm2 : Measurable (fun p : E3 × ({k : Fin N // k ≠ i} → E3) =>
      ENNReal.ofReal (jac1 R ε t p.1) * f (ev (phi1 R ε t p.1, p.2))) :=
    (ENNReal.measurable_ofReal.comp ((jac1_continuous hR hε).measurable.comp measurable_fst)).mul
      (hf.comp (ev.measurable.comp (((phi1_measurable hR hε).comp measurable_fst).prodMk measurable_snd)))
  rw [MeasureTheory.lintegral_prod_symm' _ hm1, MeasureTheory.lintegral_prod_symm' _ hm2]
  congr 1; ext r
  exact phi1_lintegral_cov hR hε ht (fun v => f (ev (v, r)))

private lemma phiN_lintegral_cov {N : ℕ} {R ε t : ℝ}
    (hR : 0 < R) (hε : 0 < ε) (ht : |t| ≤ 1 / (8 * R))
    {f : (Fin N → E3) → ENNReal} (hf : Measurable f) :
    ∫⁻ y : Fin N → E3, f y = ∫⁻ x : Fin N → E3, ENNReal.ofReal (JN R ε t x) * f (PhiN R ε t x) := by
  have hstep : ∀ (k : ℕ) (hk : k ≤ N),
      ∫⁻ y : Fin N → E3, f y =
        ∫⁻ x : Fin N → E3,
          ENNReal.ofReal (∏ i : Fin N, if i.val < k then jac1 R ε t (x i) else 1) *
            f (fun i => if i.val < k then phi1 R ε t (x i) else x i) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [ih (Nat.le_of_succ_le hk)]
      let idx : Fin N := ⟨k, hk⟩
      have hm : Measurable (fun x : Fin N → E3 =>
          ENNReal.ofReal (∏ i : Fin N, if i.val < k then jac1 R ε t (x i) else 1) *
            f (fun i => if i.val < k then phi1 R ε t (x i) else x i)) := by
        refine (ENNReal.measurable_ofReal.comp (Finset.measurable_prod Finset.univ fun i _ => ?_)).mul ?_
        · by_cases hi : i.val < k
          · simp only [hi, ite_true]; exact (jac1_continuous hR hε).measurable.comp (measurable_pi_apply i)
          · simp only [hi, ite_false]; exact measurable_const
        · refine hf.comp (measurable_pi_lambda _ fun i => ?_)
          by_cases hi : i.val < k
          · simp only [hi, ite_true]; exact (phi1_measurable hR hε).comp (measurable_pi_apply i)
          · simp only [hi, ite_false]; exact measurable_pi_apply i
      rw [coord_update_lintegral_cov hR hε ht idx hm]
      congr 1; ext x
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith [(jac1_bounds hR hε ht (x idx)).1])]
      congr 1
      · congr 1
        conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx)]
        have hidx_val : (if idx.val < k + 1 then jac1 R ε t (x idx) else 1) = jac1 R ε t (x idx) := by
          simp [idx]
        rw [hidx_val]
        congr 1
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx)]
        have hidx0 : (if idx.val < k then jac1 R ε t (Function.update x idx (phi1 R ε t (x idx)) idx) else 1) = 1 := by
          simp [idx]
        rw [hidx0, one_mul]
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ idx := (Finset.mem_erase.mp hi).1
        have hval_ne : i.val ≠ k := fun h => hne (Fin.ext h)
        rw [Function.update_of_ne hne]
        have hiff : i.val < k ↔ i.val < k + 1 := by omega
        simp [hiff]
      · congr 1; ext i a
        by_cases hne : i = idx
        · subst hne; simp [idx]
        · have hval_ne : i.val ≠ k := fun h => hne (Fin.ext h)
          rw [Function.update_of_ne hne]
          have hiff : i.val < k ↔ i.val < k + 1 := by omega
          simp [hiff]
  have hN := hstep N (le_refl N)
  simp only [Fin.is_lt, ite_true] at hN
  exact hN

private lemma PhiN_quasiMeasurePreserving {N : ℕ} {R ε t : ℝ}
    (hR : 0 < R) (hε : 0 < ε) (ht : |t| ≤ 1 / (8 * R)) :
    Measure.QuasiMeasurePreserving (PhiN (N := N) R ε t) volume volume := by
  refine ⟨(PhiN_continuous hR hε).measurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [Measure.map_apply (PhiN_continuous hR hε).measurable hs]
  let ind : (Fin N → E3) → ENNReal := s.indicator (fun _ => (1 : ENNReal))
  have hlint := phiN_lintegral_cov hR hε ht (f := ind) (measurable_const.indicator hs)
  have hs0 : ∫⁻ y : Fin N → E3, ind y = 0 := by
    dsimp only [ind]; rw [lintegral_indicator hs]; simp [h0]
  rw [hs0] at hlint
  have hae : (fun x : Fin N → E3 => ENNReal.ofReal (JN R ε t x) * ind (PhiN R ε t x)) =ᵐ[volume] 0 :=
    (lintegral_eq_zero_iff ((ENNReal.measurable_ofReal.comp (JN_continuous hR hε).measurable).mul
      ((measurable_const.indicator hs).comp (PhiN_continuous hR hε).measurable))).mp hlint.symm
  have hae2 : (fun x : Fin N → E3 => ind (PhiN R ε t x)) =ᵐ[volume] 0 := by
    filter_upwards [hae] with x hx
    have hjpos : ENNReal.ofReal (JN R ε t x) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith [JN_pos hR hε ht x]
    exact (mul_eq_zero.mp hx).resolve_left hjpos
  have hpre : volume (PhiN R ε t ⁻¹' s) = ∫⁻ x : Fin N → E3, ind (PhiN R ε t x) := by
    have h1 : (fun x : Fin N → E3 => ind (PhiN R ε t x)) =
        (PhiN R ε t ⁻¹' s).indicator (fun _ => (1 : ENNReal)) := by
      ext x; dsimp only [ind]; by_cases hx : PhiN R ε t x ∈ s <;> simp [hx]
    rw [h1, lintegral_indicator ((PhiN_continuous hR hε).measurable hs)]; simp
  rw [hpre]
  exact (lintegral_eq_zero_iff ((measurable_const.indicator hs).comp (PhiN_continuous hR hε).measurable)).mpr hae2

private lemma PhiNInv_quasiMeasurePreserving {N : ℕ} {R ε t : ℝ}
    (hR : 0 < R) (hε : 0 < ε) (ht : |t| ≤ 1 / (8 * R)) :
    Measure.QuasiMeasurePreserving (PhiNInv (N := N) R ε t) volume volume := by
  refine ⟨(PhiNInv_continuous hR hε ht).measurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [Measure.map_apply (PhiNInv_continuous hR hε ht).measurable hs]
  let tSet : Set (Fin N → E3) := PhiNInv R ε t ⁻¹' s
  have htSet : MeasurableSet tSet := (PhiNInv_continuous hR hε ht).measurable hs
  let ind : (Fin N → E3) → ENNReal := tSet.indicator (fun _ => (1 : ENNReal))
  have hlint := phiN_lintegral_cov hR hε ht (f := ind) (measurable_const.indicator htSet)
  have hrew : (fun x : Fin N → E3 => ind (PhiN R ε t x)) = s.indicator (fun _ => (1 : ENNReal)) := by
    ext x
    dsimp only [ind, tSet]
    by_cases hx : x ∈ s <;> simp [Set.indicator, hx, PhiNInv_PhiN hR hε ht]
  have hae : (fun x : Fin N → E3 => s.indicator (fun _ => (1 : ENNReal)) x) =ᵐ[volume] 0 := by
    refine (lintegral_eq_zero_iff (measurable_const.indicator hs)).mp ?_
    rw [lintegral_indicator hs]; simp [h0]
  have hrhs0 : ∫⁻ x : Fin N → E3, ENNReal.ofReal (JN R ε t x) * ind (PhiN R ε t x) = 0 := by
    refine (lintegral_eq_zero_iff ((ENNReal.measurable_ofReal.comp (JN_continuous hR hε).measurable).mul
      ((measurable_const.indicator htSet).comp (PhiN_continuous hR hε).measurable))).mpr ?_
    filter_upwards [hae] with x hx
    change ENNReal.ofReal (JN R ε t x) * ind (PhiN R ε t x) = 0
    rw [show ind (PhiN R ε t x) = s.indicator (fun _ => (1 : ENNReal)) x from congrFun hrew x,
      show s.indicator (fun _ => (1 : ENNReal)) x = 0 from hx, mul_zero]
  have hlhs : volume tSet = ∫⁻ y : Fin N → E3, ind y := by
    dsimp only [ind]; rw [lintegral_indicator htSet]; simp
  rw [show PhiNInv R ε t ⁻¹' s = tSet from rfl, hlhs, hlint, hrhs0]

private lemma phiN_lintegral_cov_ae {N : ℕ} {R ε t : ℝ}
    (hR : 0 < R) (hε : 0 < ε) (ht : |t| ≤ 1 / (8 * R))
    {f : (Fin N → E3) → ENNReal} (hf : AEMeasurable f volume) :
    ∫⁻ y : Fin N → E3, f y = ∫⁻ x : Fin N → E3, ENNReal.ofReal (JN R ε t x) * f (PhiN R ε t x) := by
  have hmk := hf.ae_eq_mk
  have hmk_comp : (fun x => f (PhiN R ε t x)) =ᵐ[volume] (fun x => hf.mk f (PhiN R ε t x)) :=
    (PhiN_quasiMeasurePreserving hR hε ht).ae_eq_comp hmk
  calc ∫⁻ y : Fin N → E3, f y = ∫⁻ y : Fin N → E3, hf.mk f y := lintegral_congr_ae hmk
    _ = ∫⁻ x : Fin N → E3, ENNReal.ofReal (JN R ε t x) * hf.mk f (PhiN R ε t x) :=
        phiN_lintegral_cov hR hε ht hf.measurable_mk
    _ = ∫⁻ x : Fin N → E3, ENNReal.ofReal (JN R ε t x) * f (PhiN R ε t x) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hmk_comp] with x hx; rw [hx]

/- Uniform convergence estimates as t → 0 -/

private lemma matM_sub_matMInv_div_bound {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (ht : |t| ≤ 1 / (8 * R)) (ht0 : t ≠ 0) (y : E3) (a b : Fin 3) :
    |(matM R ε t y a b - matMInv R ε t y a b) / (2 * t) - matDv R ε y a b| ≤ 8 * R ^ 2 * |t| := by
  have ha := alpha1_bounds hR hε ht y
  have hab := alpha1_add_beta1_bounds hR hε ht y
  have ha0 : alpha1 R ε t y ≠ 0 := by linarith
  have hab0 : alpha1 R ε t y + beta1 R ε t y * ‖y‖ ^ 2 ≠ 0 := by linarith
  have hh0 := (hFn_pos hR hε y).le
  have hhR := (hFn_lt_R hR hε y).le
  have hgc0 := hGradCoeff_nonneg R hε y
  have hgcR := hGradCoeff_mul_norm_sq_le hR hε y
  have hyab : |y a * y b| ≤ ‖y‖ ^ 2 := by
    rw [abs_mul]
    have h1 := abs_coord_le_norm y a
    have h2 := abs_coord_le_norm y b
    nlinarith [abs_nonneg (y a), abs_nonneg (y b), norm_nonneg y]
  have hterm1 : |((alpha1 R ε t y - (alpha1 R ε t y)⁻¹) / (2 * t) - hFn R ε y)| ≤ R ^ 2 * |t| := by
    have heq : (alpha1 R ε t y - (alpha1 R ε t y)⁻¹) / (2 * t) - hFn R ε y =
        -(t * hFn R ε y ^ 2) / (2 * alpha1 R ε t y) := by
      have ha1 : alpha1 R ε t y - 1 = t * hFn R ε y := by unfold alpha1; ring
      field_simp [ha0, ht0]
      nlinarith [ha1]
    rw [heq, abs_div, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg (hFn R ε y)),
      abs_of_pos (by linarith : 0 < 2 * alpha1 R ε t y)]
    rw [div_le_iff₀ (by linarith : 0 < 2 * alpha1 R ε t y)]
    have hsq : hFn R ε y ^ 2 ≤ R ^ 2 := by nlinarith
    have hmul : |t| * hFn R ε y ^ 2 ≤ |t| * R ^ 2 := mul_le_mul_of_nonneg_left hsq (abs_nonneg t)
    have hmul2 : R ^ 2 * |t| * (2 * alpha1 R ε t y) ≥ R ^ 2 * |t| * (7 / 4) := by
      have h74 : 7 / 4 ≤ 2 * alpha1 R ε t y := by linarith
      exact mul_le_mul_of_nonneg_left h74 (by positivity)
    have hnn : 0 ≤ R ^ 2 * |t| := by positivity
    linarith [mul_comm |t| (R ^ 2)]
  have hterm2 : |((beta1 R ε t y + beta1 R ε t y /
      (alpha1 R ε t y * (alpha1 R ε t y + beta1 R ε t y * ‖y‖ ^ 2))) / (2 * t) -
      hGradCoeff R ε y) * (y a * y b)| ≤ 4 * R ^ 2 * |t| := by
    set p := alpha1 R ε t y * (alpha1 R ε t y + beta1 R ε t y * ‖y‖ ^ 2)
    have hp_pos : 1 / 2 ≤ p := by nlinarith
    have hp_ne : p ≠ 0 := by linarith
    have heq : ((beta1 R ε t y + beta1 R ε t y / p) / (2 * t) - hGradCoeff R ε y) * (y a * y b) =
        (hGradCoeff R ε y * (y a * y b)) * ((1 - p) / (2 * p)) := by
      unfold beta1
      field_simp [ht0, hp_ne]
      ring
    rw [heq, abs_mul, abs_mul, abs_of_nonneg hgc0, abs_div, abs_of_pos (by linarith : 0 < 2 * p)]
    have hp_diff : |1 - p| ≤ 4 * R * |t| := by
      have hp_eq : 1 - p = -t * (2 * hFn R ε y + hGradCoeff R ε y * ‖y‖ ^ 2 +
          t * hFn R ε y * (hFn R ε y + hGradCoeff R ε y * ‖y‖ ^ 2)) := by
        dsimp only [p, alpha1, beta1]; ring
      rw [hp_eq, abs_mul, abs_neg]
      have hmid : |2 * hFn R ε y + hGradCoeff R ε y * ‖y‖ ^ 2 +
          t * hFn R ε y * (hFn R ε y + hGradCoeff R ε y * ‖y‖ ^ 2)| ≤ 4 * R := by
        have hth : |t * hFn R ε y| ≤ 1 / 8 := by
          rw [abs_mul, abs_of_nonneg hh0]
          calc |t| * hFn R ε y ≤ (1 / (8 * R)) * R := mul_le_mul ht hhR hh0 (by positivity)
            _ = 1 / 8 := by field_simp [hR.ne']
        have hsum_nn : 0 ≤ hFn R ε y + hGradCoeff R ε y * ‖y‖ ^ 2 := by
          have : 0 ≤ hGradCoeff R ε y * ‖y‖ ^ 2 := mul_nonneg hgc0 (sq_nonneg _)
          linarith
        have hprod : |t * hFn R ε y * (hFn R ε y + hGradCoeff R ε y * ‖y‖ ^ 2)| ≤ R / 4 := by
          rw [abs_mul, abs_of_nonneg hsum_nn]
          have hsum_le : hFn R ε y + hGradCoeff R ε y * ‖y‖ ^ 2 ≤ 5 * R / 4 := by linarith
          calc |t * hFn R ε y| * (hFn R ε y + hGradCoeff R ε y * ‖y‖ ^ 2)
              ≤ (1 / 8) * (5 * R / 4) := mul_le_mul hth hsum_le hsum_nn (by norm_num)
            _ ≤ R / 4 := by linarith
        rw [abs_le] at hprod ⊢
        have : 0 ≤ hGradCoeff R ε y * ‖y‖ ^ 2 := mul_nonneg hgc0 (sq_nonneg _)
        constructor <;> linarith
      calc |t| * |2 * hFn R ε y + hGradCoeff R ε y * ‖y‖ ^ 2 +
              t * hFn R ε y * (hFn R ε y + hGradCoeff R ε y * ‖y‖ ^ 2)|
          ≤ |t| * (4 * R) := mul_le_mul_of_nonneg_left hmid (abs_nonneg t)
        _ = 4 * R * |t| := by ring
    have hcoeff_bd : hGradCoeff R ε y * |y a * y b| ≤ R / 4 := by
      calc hGradCoeff R ε y * |y a * y b| ≤ hGradCoeff R ε y * ‖y‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hyab hgc0
        _ ≤ R / 4 := hgcR
    have hfrac : |1 - p| / (2 * p) ≤ 4 * R * |t| := by
      rw [div_le_iff₀ (by linarith : 0 < 2 * p)]
      have h2p : 1 ≤ 2 * p := by linarith
      have : 4 * R * |t| * 1 ≤ 4 * R * |t| * (2 * p) :=
        mul_le_mul_of_nonneg_left h2p (by positivity)
      linarith
    calc hGradCoeff R ε y * |y a * y b| * (|1 - p| / (2 * p))
        ≤ (R / 4) * (4 * R * |t|) := mul_le_mul hcoeff_bd hfrac (by positivity) (by positivity)
      _ = R ^ 2 * |t| := by ring
      _ ≤ 4 * R ^ 2 * |t| := by
        have : 0 ≤ R ^ 2 * |t| := by positivity
        linarith
  have hsplit : (matM R ε t y a b - matMInv R ε t y a b) / (2 * t) - matDv R ε y a b =
      (if a = b then (alpha1 R ε t y - (alpha1 R ε t y)⁻¹) / (2 * t) - hFn R ε y else 0) +
      ((beta1 R ε t y + beta1 R ε t y /
        (alpha1 R ε t y * (alpha1 R ε t y + beta1 R ε t y * ‖y‖ ^ 2))) / (2 * t) -
        hGradCoeff R ε y) * (y a * y b) := by
    unfold matM matMInv matDv
    split_ifs <;> ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  have h1 : |if a = b then (alpha1 R ε t y - (alpha1 R ε t y)⁻¹) / (2 * t) - hFn R ε y else 0| ≤
      R ^ 2 * |t| := by
    split_ifs
    · exact hterm1
    · simp; positivity
  have : 0 ≤ R ^ 2 * |t| := by positivity
  linarith

private lemma jacGrad_div_jac1_sub_divV_bound {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (ht : |t| ≤ 1 / (8 * R)) (y : E3) (a : Fin 3) :
    |(jacGradCoeff R ε t y / jac1 R ε t y - divVGradCoeff R ε y) * y a| ≤ 200 * R * |t| := by
  have ha := alpha1_bounds hR hε ht y
  have hab := alpha1_add_beta1_bounds hR hε ht y
  have hj := jac1_bounds hR hε ht y
  have hj0 : jac1 R ε t y ≠ 0 := by linarith
  have hh0 := (hFn_pos hR hε y).le
  have hhR := (hFn_lt_R hR hε y).le
  have hgc0 := hGradCoeff_nonneg R hε y
  have hgc1 := hGradCoeff_mul_norm_le_one hR hε y
  have hgcR := hGradCoeff_mul_norm_sq_le hR hε y
  have hgc2 := abs_hGrad2Coeff_mul_norm_cube_le hR hε y
  have hya := abs_coord_le_norm y a
  have hA : |hGradCoeff R ε y * y a| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hgc0]
    exact (mul_le_mul_of_nonneg_left hya hgc0).trans hgc1
  have hB : |hGrad2Coeff R ε y * ‖y‖ ^ 2 * y a| ≤ 3 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖y‖)]
    have : |hGrad2Coeff R ε y| * ‖y‖ ^ 2 * |y a| ≤ |hGrad2Coeff R ε y| * ‖y‖ ^ 3 := by
      have h1 : ‖y‖ ^ 2 * |y a| ≤ ‖y‖ ^ 3 := by
        calc ‖y‖ ^ 2 * |y a| ≤ ‖y‖ ^ 2 * ‖y‖ := mul_le_mul_of_nonneg_left hya (sq_nonneg _)
          _ = ‖y‖ ^ 3 := by ring
      nlinarith [abs_nonneg (hGrad2Coeff R ε y)]
    exact this.trans hgc2
  have hd_a : |alpha1 R ε t y - 1| ≤ R * |t| := by
    unfold alpha1
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hh0]
    nlinarith [abs_nonneg t]
  have hd_b : |beta1 R ε t y * ‖y‖ ^ 2| ≤ R * |t| := by
    unfold beta1
    rw [mul_assoc, abs_mul, abs_of_nonneg (mul_nonneg hgc0 (sq_nonneg _))]
    nlinarith [abs_nonneg t]
  have hd_j : |jac1 R ε t y - 1| ≤ 6 * R * |t| := by
    have heq : jac1 R ε t y - 1 =
        (alpha1 R ε t y - 1) * (alpha1 R ε t y ^ 2 + alpha1 R ε t y + 1) +
        alpha1 R ε t y ^ 2 * (beta1 R ε t y * ‖y‖ ^ 2) := by
      unfold jac1; ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (alpha1 R ε t y))]
    have h1 : |alpha1 R ε t y ^ 2 + alpha1 R ε t y + 1| ≤ 4 := by
      rw [abs_of_pos (by nlinarith : 0 < alpha1 R ε t y ^ 2 + alpha1 R ε t y + 1)]; nlinarith
    have h2 : alpha1 R ε t y ^ 2 ≤ 2 := by nlinarith
    have h3 : |alpha1 R ε t y - 1| * |alpha1 R ε t y ^ 2 + alpha1 R ε t y + 1| ≤ R * |t| * 4 :=
      mul_le_mul hd_a h1 (abs_nonneg _) (by positivity)
    have h4 : alpha1 R ε t y ^ 2 * |beta1 R ε t y * ‖y‖ ^ 2| ≤ 2 * (R * |t|) :=
      mul_le_mul h2 hd_b (abs_nonneg _) (by norm_num)
    linarith
  have hnum_eq : (jacGradCoeff R ε t y - divVGradCoeff R ε y * jac1 R ε t y) * y a =
      (2 * alpha1 R ε t y * (alpha1 R ε t y + beta1 R ε t y * ‖y‖ ^ 2) +
        3 * alpha1 R ε t y ^ 2 - 5 * jac1 R ε t y) * (hGradCoeff R ε y * y a) +
      (alpha1 R ε t y ^ 2 - jac1 R ε t y) * (hGrad2Coeff R ε y * ‖y‖ ^ 2 * y a) := by
    unfold jacGradCoeff divVGradCoeff; ring
  have hrew : (jacGradCoeff R ε t y / jac1 R ε t y - divVGradCoeff R ε y) * y a =
      ((jacGradCoeff R ε t y - divVGradCoeff R ε y * jac1 R ε t y) * y a) / jac1 R ε t y := by
    field_simp [hj0]
  rw [hrew, abs_div, abs_of_pos (by linarith : 0 < jac1 R ε t y), hnum_eq]
  rw [div_le_iff₀ (by linarith : 0 < jac1 R ε t y)]
  have hc1 : |alpha1 R ε t y ^ 2 - 1| ≤ 3 * R * |t| := by
    have : alpha1 R ε t y ^ 2 - 1 = (alpha1 R ε t y - 1) * (alpha1 R ε t y + 1) := by ring
    rw [this, abs_mul, abs_of_pos (by linarith : 0 < alpha1 R ε t y + 1)]
    have : |alpha1 R ε t y - 1| * (alpha1 R ε t y + 1) ≤ (R * |t|) * 3 :=
      mul_le_mul hd_a (by linarith) (by linarith) (by positivity)
    linarith
  have hc2 : |alpha1 R ε t y * (alpha1 R ε t y + beta1 R ε t y * ‖y‖ ^ 2) - 1| ≤ 5 * R * |t| := by
    have : alpha1 R ε t y * (alpha1 R ε t y + beta1 R ε t y * ‖y‖ ^ 2) - 1 =
        (alpha1 R ε t y ^ 2 - 1) + alpha1 R ε t y * (beta1 R ε t y * ‖y‖ ^ 2) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by linarith : 0 < alpha1 R ε t y)]
    have : alpha1 R ε t y * |beta1 R ε t y * ‖y‖ ^ 2| ≤ 2 * (R * |t|) :=
      mul_le_mul (by linarith) hd_b (abs_nonneg _) (by norm_num)
    linarith
  have hcoef1 : |2 * alpha1 R ε t y * (alpha1 R ε t y + beta1 R ε t y * ‖y‖ ^ 2) +
      3 * alpha1 R ε t y ^ 2 - 5 * jac1 R ε t y| ≤ 49 * R * |t| := by
    have : 2 * alpha1 R ε t y * (alpha1 R ε t y + beta1 R ε t y * ‖y‖ ^ 2) +
        3 * alpha1 R ε t y ^ 2 - 5 * jac1 R ε t y =
        2 * (alpha1 R ε t y * (alpha1 R ε t y + beta1 R ε t y * ‖y‖ ^ 2) - 1) +
        3 * (alpha1 R ε t y ^ 2 - 1) - 5 * (jac1 R ε t y - 1) := by ring
    rw [this]
    have htr1 := abs_sub (2 * (alpha1 R ε t y * (alpha1 R ε t y + beta1 R ε t y * ‖y‖ ^ 2) - 1) +
        3 * (alpha1 R ε t y ^ 2 - 1)) (5 * (jac1 R ε t y - 1))
    have htr2 := abs_add_le (2 * (alpha1 R ε t y * (alpha1 R ε t y + beta1 R ε t y * ‖y‖ ^ 2) - 1))
        (3 * (alpha1 R ε t y ^ 2 - 1))
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (by norm_num : (0 : ℝ) < 5)] at htr1 htr2
    linarith
  have hcoef2 : |alpha1 R ε t y ^ 2 - jac1 R ε t y| ≤ 9 * R * |t| := by
    have : alpha1 R ε t y ^ 2 - jac1 R ε t y = (alpha1 R ε t y ^ 2 - 1) - (jac1 R ε t y - 1) := by ring
    rw [this]
    exact (abs_sub _ _).trans (by linarith)
  have htot : |(2 * alpha1 R ε t y * (alpha1 R ε t y + beta1 R ε t y * ‖y‖ ^ 2) +
      3 * alpha1 R ε t y ^ 2 - 5 * jac1 R ε t y) * (hGradCoeff R ε y * y a) +
      (alpha1 R ε t y ^ 2 - jac1 R ε t y) * (hGrad2Coeff R ε y * ‖y‖ ^ 2 * y a)| ≤
      76 * R * |t| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul _ (hGradCoeff R ε y * y a), abs_mul _ (hGrad2Coeff R ε y * ‖y‖ ^ 2 * y a)]
    have hp1 : |2 * alpha1 R ε t y * (alpha1 R ε t y + beta1 R ε t y * ‖y‖ ^ 2) +
        3 * alpha1 R ε t y ^ 2 - 5 * jac1 R ε t y| * |hGradCoeff R ε y * y a| ≤
        49 * R * |t| * 1 := mul_le_mul hcoef1 hA (abs_nonneg _) (by positivity)
    have hp2 : |alpha1 R ε t y ^ 2 - jac1 R ε t y| * |hGrad2Coeff R ε y * ‖y‖ ^ 2 * y a| ≤
        9 * R * |t| * 3 := mul_le_mul hcoef2 hB (abs_nonneg _) (by positivity)
    linarith
  have h200 : 76 * R * |t| ≤ 200 * R * |t| * jac1 R ε t y := by
    have h1 : 200 * R * |t| * (1 / 2) ≤ 200 * R * |t| * jac1 R ε t y :=
      mul_le_mul_of_nonneg_left hj.1 (by positivity)
    have h2 : 0 ≤ R * |t| := by positivity
    linarith
  exact htot.trans h200

private lemma divVGradCoeff_mul_bound {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (y : E3) (a : Fin 3) :
    |divVGradCoeff R ε y * y a| ≤ 8 := by
  have hya := abs_coord_le_norm y a
  have h1 : |hGradCoeff R ε y * y a| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (hGradCoeff_nonneg R hε y)]
    exact (mul_le_mul_of_nonneg_left hya (hGradCoeff_nonneg R hε y)).trans
      (hGradCoeff_mul_norm_le_one hR hε y)
  have h2 : |hGrad2Coeff R ε y * ‖y‖ ^ 2 * y a| ≤ 3 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖y‖), mul_assoc]
    have hpow : ‖y‖ ^ 2 * |y a| ≤ ‖y‖ ^ 3 := by
      calc ‖y‖ ^ 2 * |y a| ≤ ‖y‖ ^ 2 * ‖y‖ := mul_le_mul_of_nonneg_left hya (sq_nonneg _)
        _ = ‖y‖ ^ 3 := by ring
    exact (mul_le_mul_of_nonneg_left hpow (abs_nonneg _)).trans
      (abs_hGrad2Coeff_mul_norm_cube_le hR hε y)
  have heq : divVGradCoeff R ε y * y a =
      5 * (hGradCoeff R ε y * y a) + hGrad2Coeff R ε y * ‖y‖ ^ 2 * y a := by
    unfold divVGradCoeff; ring
  rw [heq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
  linarith

private lemma matMInv_sub_id_bound {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (ht : |t| ≤ 1 / (8 * R)) (y : E3) (a b : Fin 3) :
    |matMInv R ε t y a b - (if a = b then 1 else 0)| ≤ 2 * R * |t| := by
  have ha := alpha1_bounds hR hε ht y
  have hab := alpha1_add_beta1_bounds hR hε ht y
  have ha0 : alpha1 R ε t y ≠ 0 := by linarith
  have hh0 := (hFn_pos hR hε y).le
  have hhR := (hFn_lt_R hR hε y).le
  have hgc0 := hGradCoeff_nonneg R hε y
  have hgcR := hGradCoeff_mul_norm_sq_le hR hε y
  have hyab : |y a * y b| ≤ ‖y‖ ^ 2 := by
    rw [abs_mul]
    have h1 := abs_coord_le_norm y a
    have h2 := abs_coord_le_norm y b
    nlinarith [abs_nonneg (y a), abs_nonneg (y b), norm_nonneg y]
  have h1 : |(alpha1 R ε t y)⁻¹ - 1| ≤ (8 / 7) * R * |t| := by
    have heq : (alpha1 R ε t y)⁻¹ - 1 = -(t * hFn R ε y) / alpha1 R ε t y := by
      have ha1 : alpha1 R ε t y - 1 = t * hFn R ε y := by unfold alpha1; ring
      field_simp [ha0]
      linarith
    rw [heq, abs_div, abs_neg, abs_mul, abs_of_nonneg hh0,
      abs_of_pos (by linarith : 0 < alpha1 R ε t y)]
    rw [div_le_iff₀ (by linarith : 0 < alpha1 R ε t y)]
    have h1' : |t| * hFn R ε y ≤ |t| * R := mul_le_mul_of_nonneg_left hhR (abs_nonneg t)
    have h2' : (8 / 7) * R * |t| * (7 / 8) ≤ (8 / 7) * R * |t| * alpha1 R ε t y :=
      mul_le_mul_of_nonneg_left ha.1 (by positivity)
    linarith
  have h2 : |(beta1 R ε t y / (alpha1 R ε t y * (alpha1 R ε t y + beta1 R ε t y * ‖y‖ ^ 2))) *
      (y a * y b)| ≤ (1 / 2) * R * |t| := by
    set p := alpha1 R ε t y * (alpha1 R ε t y + beta1 R ε t y * ‖y‖ ^ 2)
    have hp_pos : 1 / 2 ≤ p := by nlinarith
    have hp_gt : 0 < p := by linarith
    unfold beta1
    rw [abs_mul, abs_div, abs_mul, abs_of_nonneg hgc0, abs_of_pos hp_gt]
    rw [div_mul_eq_mul_div, div_le_iff₀ hp_gt]
    have hprod : |t| * hGradCoeff R ε y * |y a * y b| ≤ |t| * (R / 4) := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
      exact (mul_le_mul_of_nonneg_left hyab hgc0).trans hgcR
    have h2' : (1 / 2) * R * |t| * (1 / 2) ≤ (1 / 2) * R * |t| * p :=
      mul_le_mul_of_nonneg_left hp_pos (by positivity)
    linarith
  have hsplit : matMInv R ε t y a b - (if a = b then 1 else 0) =
      (if a = b then (alpha1 R ε t y)⁻¹ - 1 else 0) -
      (beta1 R ε t y / (alpha1 R ε t y * (alpha1 R ε t y + beta1 R ε t y * ‖y‖ ^ 2))) * (y a * y b) := by
    unfold matMInv; split_ifs <;> ring
  rw [hsplit]
  refine (abs_sub _ _).trans ?_
  have h1' : |if a = b then (alpha1 R ε t y)⁻¹ - 1 else 0| ≤ (8 / 7) * R * |t| := by
    split_ifs
    · exact h1
    · simp; positivity
  nlinarith [abs_nonneg t]


private noncomputable def BFn (R ε : ℝ) (y : E3) : ℝ :=
  hFn R ε y / wFn ε y ^ 2 + hGradCoeff R ε y

private noncomputable def BGradCoeff (R ε : ℝ) (y : E3) : ℝ :=
  -(R * (2 * R ^ 2 + 6 * R * wFn ε y + 2 * wFn ε y ^ 2)) / ((R + wFn ε y) ^ 3 * wFn ε y ^ 3)

private noncomputable def divVGrad2Coeff (R ε : ℝ) (y : E3) : ℝ :=
  R ^ 2 * ((6 * wFn ε y ^ 2 + 8 * R * wFn ε y + 3 * ε ^ 2) * (R + wFn ε y) * wFn ε y -
    3 * (2 * wFn ε y ^ 3 + 4 * R * wFn ε y ^ 2 + 3 * ε ^ 2 * wFn ε y + R * ε ^ 2) *
      (2 * wFn ε y + R)) / ((R + wFn ε y) ^ 4 * wFn ε y ^ 5)

private noncomputable def FFn (R ε : ℝ) (y : E3) : ℝ :=
  BFn R ε y - divVGradCoeff R ε y / 4

private noncomputable def FGradCoeff (R ε : ℝ) (y : E3) : ℝ :=
  BGradCoeff R ε y - divVGrad2Coeff R ε y / 4

private noncomputable def QFn (R ε : ℝ) (y : E3) : ℝ :=
  3 * FFn R ε y + ‖y‖ ^ 2 * FGradCoeff R ε y - BFn R ε y


private lemma BFn_eq_rational {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (y : E3) :
    BFn R ε y = R * (2 * R + wFn ε y) / ((R + wFn ε y) ^ 2 * wFn ε y) := by
  unfold BFn hFn hGradCoeff
  have hw := (wFn_pos hε y).ne'
  have hRw : R + wFn ε y ≠ 0 := by linarith [wFn_pos hε y]
  field_simp [hw, hRw]
  ring

private lemma divVGradCoeff_eq_rational {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (y : E3) :
    divVGradCoeff R ε y =
      R ^ 2 * (2 * wFn ε y ^ 3 + 4 * R * wFn ε y ^ 2 + 3 * ε ^ 2 * wFn ε y + R * ε ^ 2) /
        ((R + wFn ε y) ^ 3 * wFn ε y ^ 3) := by
  unfold divVGradCoeff hGradCoeff hGrad2Coeff
  have hw := (wFn_pos hε y).ne'
  have hRw : R + wFn ε y ≠ 0 := by linarith [wFn_pos hε y]
  have hny : ‖y‖ ^ 2 = wFn ε y ^ 2 - ε ^ 2 := by linarith [wFn_sq (ε := ε) y]
  rw [hny]
  field_simp [hw, hRw]
  ring

private lemma QFn_nonneg {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (y : E3) :
    0 ≤ QFn R ε y := by
  set w := wFn ε y
  have hw_pos : 0 < w := wFn_pos hε y
  have hw_ge : ε ≤ w := wFn_ge_eps hε y
  set d := w - ε
  have hd : 0 ≤ d := sub_nonneg.mpr hw_ge
  have hw_eq : w = d + ε := by dsimp only [d]; ring
  have hny : ‖y‖ ^ 2 = d ^ 2 + 2 * d * ε := by
    have := wFn_sq (ε := ε) y
    change w ^ 2 = ‖y‖ ^ 2 + ε ^ 2 at this
    rw [hw_eq] at this
    linarith
  have hden_pos : 0 < 4 * (R + w) ^ 4 * w ^ 5 := by positivity
  suffices hnum : 0 ≤ 4 * (R + w) ^ 4 * w ^ 5 * QFn R ε y by
    by_contra hlt
    push Not at hlt
    have : 4 * (R + w) ^ 4 * w ^ 5 * QFn R ε y < 0 := mul_neg_of_pos_of_neg hden_pos hlt
    linarith
  have hident : 4 * (R + w) ^ 4 * w ^ 5 * QFn R ε y =
      8 * R * ε ^ 2 * d ^ 5 + 40 * R * ε ^ 3 * d ^ 4 + 80 * R * ε ^ 4 * d ^ 3 +
      80 * R * ε ^ 5 * d ^ 2 + 40 * R * ε ^ 6 * d + 8 * R * ε ^ 7 +
      32 * R ^ 2 * ε ^ 2 * d ^ 4 + 128 * R ^ 2 * ε ^ 3 * d ^ 3 + 177 * R ^ 2 * ε ^ 4 * d ^ 2 +
      98 * R ^ 2 * ε ^ 5 * d + 17 * R ^ 2 * ε ^ 6 +
      6 * R ^ 3 * d ^ 5 + 30 * R ^ 3 * ε * d ^ 4 + 76 * R ^ 3 * ε ^ 2 * d ^ 3 +
      108 * R ^ 3 * ε ^ 3 * d ^ 2 + 66 * R ^ 3 * ε ^ 4 * d + 10 * R ^ 3 * ε ^ 5 +
      4 * R ^ 4 * ε ^ 2 * d ^ 2 + 8 * R ^ 4 * ε ^ 3 * d + R ^ 4 * ε ^ 4 := by
    unfold QFn FFn FGradCoeff BGradCoeff divVGrad2Coeff
    rw [BFn_eq_rational hR hε y, divVGradCoeff_eq_rational hR hε y]
    change 4 * (R + w) ^ 4 * w ^ 5 *
      (3 * (R * (2 * R + w) / ((R + w) ^ 2 * w) -
          R ^ 2 * (2 * w ^ 3 + 4 * R * w ^ 2 + 3 * ε ^ 2 * w + R * ε ^ 2) / ((R + w) ^ 3 * w ^ 3) / 4) +
        ‖y‖ ^ 2 * (-(R * (2 * R ^ 2 + 6 * R * w + 2 * w ^ 2)) / ((R + w) ^ 3 * w ^ 3) -
          R ^ 2 * ((6 * w ^ 2 + 8 * R * w + 3 * ε ^ 2) * (R + w) * w -
            3 * (2 * w ^ 3 + 4 * R * w ^ 2 + 3 * ε ^ 2 * w + R * ε ^ 2) * (2 * w + R)) /
            ((R + w) ^ 4 * w ^ 5) / 4) -
        R * (2 * R + w) / ((R + w) ^ 2 * w)) = _
    have hRw : R + w ≠ 0 := by linarith
    have hwn : w ≠ 0 := hw_pos.ne'
    field_simp [hRw, hwn]
    rw [hny, hw_eq]
    ring
  rw [hident]
  positivity

private lemma BFn_hasFDerivAt {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (y : E3) :
    HasFDerivAt (BFn R ε) (BGradCoeff R ε y • innerSL ℝ y) y := by
  have hw := wFn_hasFDerivAt hε y
  have hwpos := wFn_pos hε y
  have hRne : R + wFn ε y ≠ 0 := by linarith
  have hwne : wFn ε y ≠ 0 := hwpos.ne'
  have hnum : HasFDerivAt (fun z => R * (2 * R + wFn ε z))
      (R • ((wFn ε y)⁻¹ • innerSL ℝ y)) y := (hw.const_add (2 * R)).const_mul R
  have hden1 : HasFDerivAt (fun z => (R + wFn ε z) ^ 2)
      ((2 * (R + wFn ε y)) • ((wFn ε y)⁻¹ • innerSL ℝ y)) y := by
    have h := (hw.const_add R).pow 2
    have hEq : (2 • (R + wFn ε y) ^ (2 - 1)) • ((wFn ε y)⁻¹ • innerSL ℝ y) =
        (2 * (R + wFn ε y)) • ((wFn ε y)⁻¹ • innerSL ℝ y) := by
      apply ContinuousLinearMap.ext; intro u
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, innerSL_apply_apply]
      ring
    rwa [hEq] at h
  have hden := hden1.mul hw
  have hden_ne : (R + wFn ε y) ^ 2 * wFn ε y ≠ 0 := by positivity
  have hinv := (hasDerivAt_inv hden_ne).comp_hasFDerivAt y hden
  have hprod := hnum.mul hinv
  have hfun : ((fun z => R * (2 * R + wFn ε z)) *
      (fun t => t⁻¹) ∘ ((fun z => (R + wFn ε z) ^ 2) * wFn ε)) = BFn R ε := by
    ext z
    simp only [Pi.mul_apply, Function.comp_apply]
    rw [BFn_eq_rational hR hε z, div_eq_mul_inv]
  rw [hfun] at hprod
  have hEq : (R * (2 * R + wFn ε y)) • (-(((R + wFn ε y) ^ 2 * wFn ε y) ^ 2)⁻¹ •
        ((R + wFn ε y) ^ 2 • ((wFn ε y)⁻¹ • innerSL ℝ y) +
          wFn ε y • ((2 * (R + wFn ε y)) • ((wFn ε y)⁻¹ • innerSL ℝ y)))) +
      ((fun t => t⁻¹) ∘ ((fun z => (R + wFn ε z) ^ 2) * wFn ε)) y •
        (R • ((wFn ε y)⁻¹ • innerSL ℝ y)) =
      BGradCoeff R ε y • innerSL ℝ y := by
    apply ContinuousLinearMap.ext; intro u
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      Pi.mul_apply, innerSL_apply_apply, BGradCoeff]
    field_simp [hwne, hRne]
    ring
  rwa [hEq] at hprod

private lemma divVGradCoeff_hasFDerivAt {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (y : E3) :
    HasFDerivAt (divVGradCoeff R ε) (divVGrad2Coeff R ε y • innerSL ℝ y) y := by
  have hw := wFn_hasFDerivAt hε y
  have hwpos := wFn_pos hε y
  have hRne : R + wFn ε y ≠ 0 := by linarith
  have hwne : wFn ε y ≠ 0 := hwpos.ne'
  have hnum : HasFDerivAt
      (fun z => R ^ 2 * (2 * wFn ε z ^ 3 + 4 * R * wFn ε z ^ 2 + 3 * ε ^ 2 * wFn ε z + R * ε ^ 2))
      ((R ^ 2 * (6 * wFn ε y ^ 2 + 8 * R * wFn ε y + 3 * ε ^ 2)) • ((wFn ε y)⁻¹ • innerSL ℝ y)) y := by
    have h1 := (((hw.pow 3).const_mul 2).add ((hw.pow 2).const_mul (4 * R))).add
      ((hw.const_mul (3 * ε ^ 2)).add_const (R * ε ^ 2))
    have h2 := h1.const_mul (R ^ 2)
    have h2' : HasFDerivAt
        (fun z => R ^ 2 * (2 * wFn ε z ^ 3 + 4 * R * wFn ε z ^ 2 + 3 * ε ^ 2 * wFn ε z + R * ε ^ 2))
        (R ^ 2 • (((2 : ℝ) • ((3 • wFn ε y ^ (3 - 1)) • ((wFn ε y)⁻¹ • innerSL ℝ y)) +
          (4 * R) • ((2 • wFn ε y ^ (2 - 1)) • ((wFn ε y)⁻¹ • innerSL ℝ y))) +
          (3 * ε ^ 2) • ((wFn ε y)⁻¹ • innerSL ℝ y))) y := by
      refine h2.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      change R ^ 2 * (2 * wFn ε z ^ 3 + 4 * R * wFn ε z ^ 2 + 3 * ε ^ 2 * wFn ε z + R * ε ^ 2) =
        R ^ 2 * (2 * wFn ε z ^ 3 + 4 * R * wFn ε z ^ 2 + (3 * ε ^ 2 * wFn ε z + R * ε ^ 2))
      ring
    have hEq : R ^ 2 • (((2 : ℝ) • ((3 • wFn ε y ^ (3 - 1)) • ((wFn ε y)⁻¹ • innerSL ℝ y)) +
          (4 * R) • ((2 • wFn ε y ^ (2 - 1)) • ((wFn ε y)⁻¹ • innerSL ℝ y))) +
          (3 * ε ^ 2) • ((wFn ε y)⁻¹ • innerSL ℝ y)) =
        (R ^ 2 * (6 * wFn ε y ^ 2 + 8 * R * wFn ε y + 3 * ε ^ 2)) • ((wFn ε y)⁻¹ • innerSL ℝ y) := by
      apply ContinuousLinearMap.ext; intro u
      simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul,
        innerSL_apply_apply]
      ring
    rwa [hEq] at h2'
  have hden : HasFDerivAt (fun z => (R + wFn ε z) ^ 3 * wFn ε z ^ 3)
      ((3 * (R + wFn ε y) ^ 2 * wFn ε y ^ 2 * (2 * wFn ε y + R)) • ((wFn ε y)⁻¹ • innerSL ℝ y)) y := by
    have h := ((hw.const_add R).pow 3).mul (hw.pow 3)
    have hfun : ((fun z => (R + wFn ε z) ^ 3) * fun z => wFn ε z ^ 3) =
        (fun z => (R + wFn ε z) ^ 3 * wFn ε z ^ 3) := by ext z; rfl
    rw [hfun] at h
    have hEq : (R + wFn ε y) ^ 3 • ((3 • wFn ε y ^ (3 - 1)) • ((wFn ε y)⁻¹ • innerSL ℝ y)) +
        wFn ε y ^ 3 • ((3 • (R + wFn ε y) ^ (3 - 1)) • ((wFn ε y)⁻¹ • innerSL ℝ y)) =
        (3 * (R + wFn ε y) ^ 2 * wFn ε y ^ 2 * (2 * wFn ε y + R)) • ((wFn ε y)⁻¹ • innerSL ℝ y) := by
      apply ContinuousLinearMap.ext; intro u
      simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul,
        innerSL_apply_apply]
      ring
    rwa [hEq] at h
  have hden_ne : (R + wFn ε y) ^ 3 * wFn ε y ^ 3 ≠ 0 := by positivity
  have hinv := (hasDerivAt_inv hden_ne).comp_hasFDerivAt y hden
  have hprod := hnum.mul hinv
  have hfun : ((fun z => R ^ 2 * (2 * wFn ε z ^ 3 + 4 * R * wFn ε z ^ 2 + 3 * ε ^ 2 * wFn ε z + R * ε ^ 2)) *
      (fun t => t⁻¹) ∘ fun z => (R + wFn ε z) ^ 3 * wFn ε z ^ 3) = divVGradCoeff R ε := by
    ext z
    simp only [Pi.mul_apply, Function.comp_apply]
    rw [divVGradCoeff_eq_rational hR hε z, div_eq_mul_inv]
  rw [hfun] at hprod
  have hEq : (R ^ 2 * (2 * wFn ε y ^ 3 + 4 * R * wFn ε y ^ 2 + 3 * ε ^ 2 * wFn ε y + R * ε ^ 2)) •
        (-(((R + wFn ε y) ^ 3 * wFn ε y ^ 3) ^ 2)⁻¹ •
          ((3 * (R + wFn ε y) ^ 2 * wFn ε y ^ 2 * (2 * wFn ε y + R)) • ((wFn ε y)⁻¹ • innerSL ℝ y))) +
      ((fun t => t⁻¹) ∘ fun z => (R + wFn ε z) ^ 3 * wFn ε z ^ 3) y •
        ((R ^ 2 * (6 * wFn ε y ^ 2 + 8 * R * wFn ε y + 3 * ε ^ 2)) • ((wFn ε y)⁻¹ • innerSL ℝ y)) =
      divVGrad2Coeff R ε y • innerSL ℝ y := by
    apply ContinuousLinearMap.ext; intro u
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      innerSL_apply_apply, divVGrad2Coeff]
    field_simp [hwne, hRne]
    ring
  rwa [hEq] at hprod

private lemma FFn_hasFDerivAt {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (y : E3) :
    HasFDerivAt (FFn R ε) (FGradCoeff R ε y • innerSL ℝ y) y := by
  have h1 := (BFn_hasFDerivAt hR hε y).sub ((divVGradCoeff_hasFDerivAt hR hε y).const_mul (1 / 4 : ℝ))
  have hfun : (BFn R ε - fun z => (1 / 4 : ℝ) * divVGradCoeff R ε z) = FFn R ε := by
    ext z; simp [FFn]; ring
  rw [hfun] at h1
  have hEq : BGradCoeff R ε y • innerSL ℝ y - (1 / 4 : ℝ) • (divVGrad2Coeff R ε y • innerSL ℝ y) =
      FGradCoeff R ε y • innerSL ℝ y := by
    apply ContinuousLinearMap.ext; intro u
    simp only [sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply,
      FGradCoeff]
    ring
  rwa [hEq] at h1


/- Section 4D: Exact kinetic positivity K_{R,ε}(u) ≥ 0 on C_c^1(E3), C_c^1(Fin N → E3), and H^1 -/

private lemma wFn_continuous {ε : ℝ} (hε : 0 < ε) : Continuous (wFn ε) :=
  continuous_iff_continuousAt.mpr fun y => (wFn_hasFDerivAt hε y).continuousAt

private lemma hFn_continuous {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) : Continuous (hFn R ε) :=
  continuous_iff_continuousAt.mpr fun y => (hFn_hasFDerivAt hR hε y).continuousAt

private lemma hGradCoeff_continuous {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) : Continuous (hGradCoeff R ε) :=
  continuous_iff_continuousAt.mpr fun y => (hGradCoeff_hasFDerivAt hR hε y).continuousAt

private lemma hGrad2Coeff_continuous {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) : Continuous (hGrad2Coeff R ε) := by
  unfold hGrad2Coeff
  have hw := wFn_continuous hε
  refine ((continuous_const.mul ((continuous_const.mul hw).add continuous_const)).neg).div
    (((continuous_const.add hw).pow 3).mul (hw.pow 3)) fun y => ?_
  have hwpos := wFn_pos hε y; positivity

private lemma divVGradCoeff_continuous {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) : Continuous (divVGradCoeff R ε) :=
  continuous_iff_continuousAt.mpr fun y => (divVGradCoeff_hasFDerivAt hR hε y).continuousAt

private lemma BFn_continuous {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) : Continuous (BFn R ε) :=
  continuous_iff_continuousAt.mpr fun y => (BFn_hasFDerivAt hR hε y).continuousAt

private lemma BGradCoeff_continuous {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) : Continuous (BGradCoeff R ε) := by
  unfold BGradCoeff
  have hw := wFn_continuous hε
  refine ((continuous_const.mul ((continuous_const.add (continuous_const.mul hw)).add
    (continuous_const.mul (hw.pow 2)))).neg).div
    (((continuous_const.add hw).pow 3).mul (hw.pow 3)) fun y => ?_
  have hwpos := wFn_pos hε y; positivity

private lemma divVGrad2Coeff_continuous {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) : Continuous (divVGrad2Coeff R ε) := by
  unfold divVGrad2Coeff
  have hw := wFn_continuous hε
  have h1 : Continuous (fun y : E3 => (6 * wFn ε y ^ 2 + 8 * R * wFn ε y + 3 * ε ^ 2) * (R + wFn ε y) * wFn ε y) :=
    ((((continuous_const.mul (hw.pow 2)).add (continuous_const.mul hw)).add continuous_const).mul
      (continuous_const.add hw)).mul hw
  have h2 : Continuous (fun y : E3 =>
      3 * (2 * wFn ε y ^ 3 + 4 * R * wFn ε y ^ 2 + 3 * ε ^ 2 * wFn ε y + R * ε ^ 2) * (2 * wFn ε y + R)) :=
    (continuous_const.mul
      ((((continuous_const.mul (hw.pow 3)).add (continuous_const.mul (hw.pow 2))).add
        (continuous_const.mul hw)).add continuous_const)).mul
      ((continuous_const.mul hw).add continuous_const)
  refine (continuous_const.mul (h1.sub h2)).div (((continuous_const.add hw).pow 4).mul (hw.pow 5)) fun y => ?_
  have hwpos := wFn_pos hε y; positivity

private lemma FFn_contDiff {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) : ContDiff ℝ 1 (FFn R ε) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun y => (FFn_hasFDerivAt hR hε y).differentiableAt, ?_⟩
  have hfd : fderiv ℝ (FFn R ε) = fun y => FGradCoeff R ε y • innerSL ℝ y := by
    ext y u
    rw [(FFn_hasFDerivAt hR hε y).fderiv]
  rw [hfd]
  have hFG_cont : Continuous (FGradCoeff R ε) :=
    (BGradCoeff_continuous hR hε).sub ((divVGrad2Coeff_continuous hR hε).div_const 4)
  exact hFG_cont.smul (innerSL ℝ).continuous

private lemma matDv_sum_eq {R ε : ℝ} (y : E3) (g : Fin 3 → ℂ) :
    (∑ a : Fin 3, ∑ b : Fin 3, matDv R ε y a b * (star (g b) * g a).re) =
      hFn R ε y * (∑ a : Fin 3, ‖g a‖ ^ 2) +
        hGradCoeff R ε y * ‖∑ a : Fin 3, ((y a : ℝ) : ℂ) * g a‖ ^ 2 := by
  have h1 : ∀ a b : Fin 3,
      matDv R ε y a b * (star (g b) * g a).re =
        (if a = b then hFn R ε y * ‖g a‖ ^ 2 else 0) +
          hGradCoeff R ε y * (star (((y b : ℝ) : ℂ) * g b) * (((y a : ℝ) : ℂ) * g a)).re := by
    intro a b
    unfold matDv
    rw [add_mul]
    congr 1
    · split_ifs with hab
      · subst hab
        have hst : (star (g a) * g a).re = ‖g a‖ ^ 2 := by
          rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sq_norm,
            Complex.normSq_apply]
          ring
        rw [hst]
      · simp
    · have hst : (star (((y b : ℝ) : ℂ) * g b) * (((y a : ℝ) : ℂ) * g a)).re =
          (y a * y b) * (star (g b) * g a).re := by
        simp only [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
        ring
      rw [hst]
      ring
  simp_rw [h1, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [hba.symm]
    · intro h; exact absurd (Finset.mem_univ a) h
  · simp_rw [← Finset.mul_sum]
    congr 1
    have hnorm : ‖∑ a : Fin 3, ((y a : ℝ) : ℂ) * g a‖ ^ 2 =
        (star (∑ b : Fin 3, ((y b : ℝ) : ℂ) * g b) * (∑ a : Fin 3, ((y a : ℝ) : ℂ) * g a)).re := by
      rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sq_norm,
        Complex.normSq_apply]
      ring
    rw [hnorm, star_sum, Finset.sum_mul, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp_rw [Finset.mul_sum, Complex.re_sum]

private lemma cauchy_schwarz_e3_complex (y : E3) (g : Fin 3 → ℂ) :
    ‖∑ a : Fin 3, ((y a : ℝ) : ℂ) * g a‖ ^ 2 ≤ ‖y‖ ^ 2 * ∑ a : Fin 3, ‖g a‖ ^ 2 := by
  have htri : ‖∑ a : Fin 3, ((y a : ℝ) : ℂ) * g a‖ ≤ ∑ a : Fin 3, |y a| * ‖g a‖ := by
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun a _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hsq : ‖∑ a : Fin 3, ((y a : ℝ) : ℂ) * g a‖ ^ 2 ≤ (∑ a : Fin 3, |y a| * ‖g a‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  refine hsq.trans ?_
  rw [Fin.sum_univ_three, Fin.sum_univ_three, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (|y 0| * ‖g 1‖ - |y 1| * ‖g 0‖),
    sq_nonneg (|y 0| * ‖g 2‖ - |y 2| * ‖g 0‖),
    sq_nonneg (|y 1| * ‖g 2‖ - |y 2| * ‖g 1‖),
    sq_abs (y 0), sq_abs (y 1), sq_abs (y 2)]

private lemma kinetic_3d_nonneg_cc1 {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    {φ : E3 → ℂ} (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ) :
    0 ≤ ∫ y : E3,
      ((∑ a : Fin 3, ∑ b : Fin 3,
          matDv R ε y a b * (star (fderiv ℝ φ y (EuclideanSpace.single b 1)) *
            fderiv ℝ φ y (EuclideanSpace.single a 1)).re) +
        (1 / 2 : ℝ) * ∑ a : Fin 3,
          (divVGradCoeff R ε y * y a) *
            (star (φ y) * fderiv ℝ φ y (EuclideanSpace.single a 1)).re) := by
  let g : E3 → Fin 3 → ℂ := fun y a => fderiv ℝ φ y (EuclideanSpace.single a 1)
  have hg_cont : ∀ a : Fin 3, Continuous (fun y : E3 => g y a) := fun a =>
    ((hφ.fderiv_right (m := 0) (by norm_num)).continuous).clm_apply continuous_const
  have hnorm_cd : ContDiff ℝ 1 (fun y : E3 => ‖φ y‖ ^ 2) := by
    have hrew : (fun y : E3 => ‖φ y‖ ^ 2) = fun y => (φ y).re ^ 2 + (φ y).im ^ 2 := by
      ext y; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hrew]
    exact ((Complex.reCLM.contDiff.comp hφ).pow 2).add ((Complex.imCLM.contDiff.comp hφ).pow 2)
  have hnorm_fd : ∀ (y : E3) (a : Fin 3),
      fderiv ℝ (fun z : E3 => ‖φ z‖ ^ 2) y (EuclideanSpace.single a 1) =
        2 * (star (φ y) * g y a).re := by
    intro y a
    have hrew : (fun z : E3 => ‖φ z‖ ^ 2) = fun z => (φ z).re ^ 2 + (φ z).im ^ 2 := by
      ext z; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hφd : HasFDerivAt φ (fderiv ℝ φ y) y := (hφ.differentiable (by norm_num) y).hasFDerivAt
    have hre := (Complex.reCLM.hasFDerivAt.comp y hφd).pow 2
    have him := (Complex.imCLM.hasFDerivAt.comp y hφd).pow 2
    have htot : HasFDerivAt (fun z : E3 => ‖φ z‖ ^ 2)
        ((2 • (Complex.reCLM (φ y)) ^ (2 - 1)) • (Complex.reCLM.comp (fderiv ℝ φ y)) +
          (2 • (Complex.imCLM (φ y)) ^ (2 - 1)) • (Complex.imCLM.comp (fderiv ℝ φ y))) y :=
      (hre.add him).congr_of_eventuallyEq (Eventually.of_forall fun z => by
        dsimp only [Pi.add_apply, Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]
        rw [Complex.sq_norm, Complex.normSq_apply]; ring)
    rw [htot.fderiv]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, nsmul_eq_mul, smul_eq_mul,
      Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, g]
    ring
  have hFF_cd : ContDiff ℝ 1 (FFn R ε) := FFn_contDiff hR hε
  let ψ : Fin 3 → E3 → ℝ := fun a y => FFn R ε y * y a * ‖φ y‖ ^ 2
  have hψ_cd : ∀ a : Fin 3, ContDiff ℝ 1 (ψ a) := fun a =>
    (hFF_cd.mul (EuclideanSpace.proj a).contDiff).mul hnorm_cd
  have hψ_supp : ∀ a : Fin 3, HasCompactSupport (ψ a) := fun a => by
    apply HasCompactSupport.of_support_subset_isCompact hsupp.isCompact
    intro y hy
    rw [Function.mem_support] at hy
    exact subset_tsupport φ fun h0 => hy (by simp [ψ, h0])
  have hibp : ∀ a : Fin 3, ∫ y : E3, fderiv ℝ (ψ a) y (EuclideanSpace.single a 1) = 0 := fun a =>
    integral_fderiv_single_eq_zero (hψ_cd a) (hψ_supp a) a
  have hψ_fd : ∀ (a : Fin 3) (y : E3),
      fderiv ℝ (ψ a) y (EuclideanSpace.single a 1) =
        (FGradCoeff R ε y * y a ^ 2 + FFn R ε y) * ‖φ y‖ ^ 2 +
          2 * FFn R ε y * y a * (star (φ y) * g y a).re := by
    intro a y
    have h1 := FFn_hasFDerivAt hR hε y
    have h2 : HasFDerivAt (fun z : E3 => z a) (EuclideanSpace.proj a : E3 →L[ℝ] ℝ) y :=
      (EuclideanSpace.proj a : E3 →L[ℝ] ℝ).hasFDerivAt
    have h3 : HasFDerivAt (fun z : E3 => ‖φ z‖ ^ 2) (fderiv ℝ (fun z : E3 => ‖φ z‖ ^ 2) y) y :=
      (hnorm_cd.differentiable (by norm_num) y).hasFDerivAt
    have h12 := h1.mul h2
    have h123 := h12.mul h3
    change HasFDerivAt (ψ a) _ y at h123
    rw [h123.fderiv]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
      innerSL_apply_apply, EuclideanSpace.proj, PiLp.proj_apply, hnorm_fd]
    have hin : inner ℝ y (EuclideanSpace.single a (1 : ℝ)) = y a := by
      rw [EuclideanSpace.inner_single_right, one_mul]; simp
    have hsing : (EuclideanSpace.single a (1 : ℝ) : E3).ofLp a = 1 := by simp
    rw [hin, hsing]
    ring
  have hψ_int : ∀ a : Fin 3, Integrable (fun y : E3 => fderiv ℝ (ψ a) y (EuclideanSpace.single a 1)) volume := fun a =>
    (((hψ_cd a).fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const).integrable_of_hasCompactSupport
      ((hψ_supp a).fderiv_apply ℝ (EuclideanSpace.single a 1))
  have hsum_zero : ∫ y : E3, (∑ a : Fin 3, fderiv ℝ (ψ a) y (EuclideanSpace.single a 1)) = 0 := by
    rw [integral_finsetSum Finset.univ (fun a _ => hψ_int a)]
    simp [hibp]
  have hsum_eq : ∀ y : E3,
      (∑ a : Fin 3, fderiv ℝ (ψ a) y (EuclideanSpace.single a 1)) =
        (3 * FFn R ε y + ‖y‖ ^ 2 * FGradCoeff R ε y) * ‖φ y‖ ^ 2 +
          2 * FFn R ε y * ∑ a : Fin 3, y a * (star (φ y) * g y a).re := by
    intro y
    simp_rw [hψ_fd, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_add_distrib]
    have hny : ∑ a : Fin 3, y a ^ 2 = ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Real.norm_eq_abs, sq_abs]
    have h3 : (∑ _a : Fin 3, FFn R ε y) = 3 * FFn R ε y := by simp
    have hfg : ∑ a : Fin 3, FGradCoeff R ε y * y a ^ 2 = ‖y‖ ^ 2 * FGradCoeff R ε y := by
      rw [← Finset.mul_sum, hny]; ring
    have hlin : ∑ a : Fin 3, 2 * FFn R ε y * y a * (star (φ y) * g y a).re =
        2 * FFn R ε y * ∑ a : Fin 3, y a * (star (φ y) * g y a).re := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [h3, hfg, hlin]
    ring
  have hpt : ∀ y : E3,
      QFn R ε y * ‖φ y‖ ^ 2 - (∑ a : Fin 3, fderiv ℝ (ψ a) y (EuclideanSpace.single a 1)) ≤
        (∑ a : Fin 3, ∑ b : Fin 3, matDv R ε y a b * (star (g y b) * g y a).re) +
          (1 / 2 : ℝ) * ∑ a : Fin 3, (divVGradCoeff R ε y * y a) * (star (φ y) * g y a).re := by
    intro y
    rw [matDv_sum_eq, hsum_eq]
    set S : ℂ := ∑ a : Fin 3, ((y a : ℝ) : ℂ) * g y a
    have hreS : (star (φ y) * S).re = ∑ a : Fin 3, y a * (star (φ y) * g y a).re := by
      dsimp only [S]
      rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have : star (φ y) * (((y a : ℝ) : ℂ) * g y a) = ((y a : ℝ) : ℂ) * (star (φ y) * g y a) := by ring
      rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hdivS : ∑ a : Fin 3, (divVGradCoeff R ε y * y a) * (star (φ y) * g y a).re =
        divVGradCoeff R ε y * (star (φ y) * S).re := by
      rw [hreS, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hdivS, ← hreS]
    have hw_pos : 0 < wFn ε y := wFn_pos hε y
    have hnw_sq : ‖y‖ ^ 2 ≤ wFn ε y ^ 2 := by rw [wFn_sq]; nlinarith [sq_nonneg ε]
    have hcs : ‖S‖ ^ 2 ≤ wFn ε y ^ 2 * ∑ a : Fin 3, ‖g y a‖ ^ 2 := by
      refine (cauchy_schwarz_e3_complex y (g y)).trans ?_
      exact mul_le_mul_of_nonneg_right hnw_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hB_pos : 0 ≤ BFn R ε y := by
      rw [BFn_eq_rational hR hε y]; positivity
    have hgrad_lb : BFn R ε y * ‖S‖ ^ 2 ≤
        hFn R ε y * ∑ a : Fin 3, ‖g y a‖ ^ 2 + hGradCoeff R ε y * ‖S‖ ^ 2 := by
      unfold BFn
      rw [add_mul]
      have h1 : hFn R ε y / wFn ε y ^ 2 * ‖S‖ ^ 2 ≤ hFn R ε y * ∑ a : Fin 3, ‖g y a‖ ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hw_pos 2)]
        have : hFn R ε y * ‖S‖ ^ 2 ≤ hFn R ε y * (wFn ε y ^ 2 * ∑ a : Fin 3, ‖g y a‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (hFn_pos hR hε y).le
        linarith
      linarith
    have hsq_comp : 0 ≤ BFn R ε y * (‖S‖ ^ 2 + 2 * (star (φ y) * S).re + ‖φ y‖ ^ 2) := by
      have hnorm_add : ‖S + φ y‖ ^ 2 = ‖S‖ ^ 2 + 2 * (star (φ y) * S).re + ‖φ y‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
          Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply,
          Complex.add_re, Complex.add_im, Complex.star_def, Complex.mul_re,
          Complex.conj_re, Complex.conj_im]
        ring
      rw [← hnorm_add]
      exact mul_nonneg hB_pos (sq_nonneg _)
    have hident : QFn R ε y * ‖φ y‖ ^ 2 -
        ((3 * FFn R ε y + ‖y‖ ^ 2 * FGradCoeff R ε y) * ‖φ y‖ ^ 2 + 2 * FFn R ε y * (star (φ y) * S).re) =
        -(2 * BFn R ε y * (star (φ y) * S).re + BFn R ε y * ‖φ y‖ ^ 2) +
          (1 / 2 : ℝ) * (divVGradCoeff R ε y * (star (φ y) * S).re) := by
      unfold QFn FFn; ring
    rw [hident]
    linarith
  have hQ_cont : Continuous (QFn R ε) := by
    unfold QFn FGradCoeff
    exact ((continuous_const.mul hFF_cd.continuous).add
      ((continuous_norm.pow 2).mul ((BGradCoeff_continuous hR hε).sub ((divVGrad2Coeff_continuous hR hε).div_const 4)))).sub
      (BFn_continuous hR hε)
  have hQφ_int : Integrable (fun y : E3 => QFn R ε y * ‖φ y‖ ^ 2) volume := by
    refine (hQ_cont.mul (hφ.continuous.norm.pow 2)).integrable_of_hasCompactSupport ?_
    apply HasCompactSupport.of_support_subset_isCompact hsupp.isCompact
    intro y hy; rw [Function.mem_support] at hy
    exact subset_tsupport φ fun h0 => hy (by simp [h0])
  have hlhs_int : Integrable (fun y : E3 =>
      QFn R ε y * ‖φ y‖ ^ 2 - ∑ a : Fin 3, fderiv ℝ (ψ a) y (EuclideanSpace.single a 1)) volume :=
    hQφ_int.sub (integrable_finsetSum Finset.univ fun a _ => hψ_int a)
  have hrhs_int : Integrable (fun y : E3 =>
      (∑ a : Fin 3, ∑ b : Fin 3, matDv R ε y a b * (star (g y b) * g y a).re) +
        (1 / 2 : ℝ) * ∑ a : Fin 3, (divVGradCoeff R ε y * y a) * (star (φ y) * g y a).re) volume := by
    have hmat_cont : ∀ a b : Fin 3, Continuous (fun y : E3 => matDv R ε y a b) := fun a b => by
      unfold matDv
      have h1 : Continuous (fun y : E3 => if a = b then hFn R ε y else 0) := by
        split_ifs
        · exact hFn_continuous hR hε
        · exact continuous_const
      exact h1.add ((hGradCoeff_continuous hR hε).mul ((EuclideanSpace.proj a).continuous.mul (EuclideanSpace.proj b).continuous))
    have hdv_cont : Continuous (divVGradCoeff R ε) := divVGradCoeff_continuous hR hε
    have hcont_rhs : Continuous (fun y : E3 =>
        (∑ a : Fin 3, ∑ b : Fin 3, matDv R ε y a b * (star (g y b) * g y a).re) +
          (1 / 2 : ℝ) * ∑ a : Fin 3, (divVGradCoeff R ε y * y a) * (star (φ y) * g y a).re) := by
      refine (continuous_finsetSum Finset.univ fun a _ =>
        continuous_finsetSum Finset.univ fun b _ =>
          (hmat_cont a b).mul (Complex.continuous_re.comp
            ((Complex.continuous_conj.comp (hg_cont b)).mul (hg_cont a)))).add ?_
      exact continuous_const.mul (continuous_finsetSum Finset.univ fun a _ =>
        (hdv_cont.mul (EuclideanSpace.proj a).continuous).mul
          (Complex.continuous_re.comp ((Complex.continuous_conj.comp hφ.continuous).mul (hg_cont a))))
    refine hcont_rhs.integrable_of_hasCompactSupport ?_
    apply HasCompactSupport.of_support_subset_isCompact hsupp.isCompact
    intro y hy
    rw [Function.mem_support] at hy
    by_contra hnot
    have hφ0 : φ y = 0 := image_eq_zero_of_notMem_tsupport hnot
    have hg0 : ∀ a : Fin 3, g y a = 0 := fun a => by
      have hfd0 : fderiv ℝ φ y = 0 := by
        have hopen : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
        have hev : φ =ᶠ[nhds y] (fun _ => (0 : ℂ)) := Filter.mem_of_superset (hopen.mem_nhds hnot)
          (fun z hz => image_eq_zero_of_notMem_tsupport hz)
        rw [hev.fderiv_eq, fderiv_const_apply]
      simp [g, hfd0]
    exact hy (by simp [hφ0, hg0])
  have hQ_nn : 0 ≤ ∫ y : E3, QFn R ε y * ‖φ y‖ ^ 2 :=
    integral_nonneg fun y => mul_nonneg (QFn_nonneg hR hε y) (sq_nonneg _)
  have hint_le := integral_mono hlhs_int hrhs_int hpt
  rw [integral_sub hQφ_int (integrable_finsetSum Finset.univ fun a _ => hψ_int a), hsum_zero, sub_zero] at hint_le
  exact hQ_nn.trans hint_le

private lemma kinetic_N_nonneg_cc1 {N : ℕ} {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    {φ : (Fin N → E3) → ℂ} (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ) (i : Fin N) :
    0 ≤ ∫ x : Fin N → E3,
      ((∑ a : Fin 3, ∑ b : Fin 3,
          matDv R ε (x i) a b * (star (fderiv ℝ φ x (dir i b)) * fderiv ℝ φ x (dir i a)).re) +
        (1 / 2 : ℝ) * ∑ a : Fin 3,
          (divVGradCoeff R ε (x i) * (x i) a) * (star (φ x) * fderiv ℝ φ x (dir i a)).re) := by
  let eqSub : (Fin N → E3) ≃ᵐ (({k : Fin N // k = i} → E3) × ({k : Fin N // k ≠ i} → E3)) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => E3) (fun k => k = i)
  let eqOne : E3 ≃ᵐ ({k : Fin N // k = i} → E3) := by
    letI : Unique {k : Fin N // k = i} :=
      { default := ⟨i, rfl⟩, uniq := fun k => Subtype.ext k.property }
    exact (MeasurableEquiv.funUnique {k : Fin N // k = i} E3).symm
  have hmp_one : MeasurePreserving eqOne volume volume := by
    let : Unique {k : Fin N // k = i} :=
      { default := ⟨i, rfl⟩, uniq := fun k => Subtype.ext k.property }
    exact (volume_preserving_funUnique {k : Fin N // k = i} E3).symm
      (MeasurableEquiv.funUnique {k : Fin N // k = i} E3)
  let ev : (E3 × ({k : Fin N // k ≠ i} → E3)) ≃ᵐ (Fin N → E3) :=
    (MeasurableEquiv.prodCongr eqOne (MeasurableEquiv.refl ({k : Fin N // k ≠ i} → E3))).trans eqSub.symm
  have hmp_ev : MeasurePreserving ev (volume.prod volume) volume := by
    have hmp_sub := (volume_preserving_piEquivPiSubtypeProd (fun _ : Fin N => E3) (fun k => k = i)).symm eqSub
    have hmp_prod : MeasurePreserving (Prod.map eqOne id) (volume.prod volume) (volume.prod volume) :=
      hmp_one.prod (MeasurePreserving.id (volume : Measure ({k : Fin N // k ≠ i} → E3)))
    have hvol_eq : @Measure.pi {k : Fin N // k = i} (fun _ => E3) (Fintype.subtypeEq i) (fun _ => inferInstance) (fun _ => volume) =
        @Measure.pi {k : Fin N // k = i} (fun _ => E3) (Subtype.fintype (fun k => k = i)) (fun _ => inferInstance) (fun _ => volume) :=
      congrArg (fun ft : Fintype {k : Fin N // k = i} => @Measure.pi {k : Fin N // k = i} (fun _ => E3) ft (fun _ => inferInstance) (fun _ => volume)) (Subsingleton.elim _ _)
    have hmp_sub' : MeasurePreserving eqSub.symm (volume.prod volume) volume := by
      refine ⟨eqSub.symm.measurable, ?_⟩
      show Measure.map (⇑eqSub.symm) ((@Measure.pi {k : Fin N // k = i} (fun _ => E3) (Fintype.subtypeEq i) (fun _ => inferInstance) (fun _ => volume)).prod volume) = volume
      rw [hvol_eq]
      exact hmp_sub.map_eq
    exact hmp_sub'.comp hmp_prod
  have hev_i : ∀ z y, ev (z, y) i = z := fun z y => by
    simp [ev, eqSub, eqOne, MeasurableEquiv.piEquivPiSubtypeProd]; rfl
  have hev_ne : ∀ z y (k : {k : Fin N // k ≠ i}), ev (z, y) k.val = y k := fun z y k => by
    simp [ev, eqSub, eqOne, MeasurableEquiv.piEquivPiSubtypeProd, k.property]; rfl
  have hev_add : ∀ z y (v : E3), ev (z + v, y) = ev (z, y) + Pi.single i v := by
    intro z y v
    funext k
    by_cases hk : k = i
    · subst hk; simp [hev_i, Pi.single_eq_same]
    · simp [hev_ne z y ⟨k, hk⟩, hev_ne (z + v) y ⟨k, hk⟩, Pi.single_eq_of_ne hk]
  have hslice_cd : ∀ y : {k : Fin N // k ≠ i} → E3, ContDiff ℝ 1 (fun z : E3 => φ (ev (z, y))) := by
    intro y
    have haff : (fun z : E3 => ev (z, y)) = fun z => ev (0, y) + Pi.single i z := by
      funext z; simpa using hev_add 0 y z
    rw [show (fun z : E3 => φ (ev (z, y))) = fun z => φ (ev (0, y) + Pi.single i z) by
      ext z; rw [congrFun haff z]]
    exact hφ.comp (contDiff_const.add (ContinuousLinearMap.single ℝ (fun _ : Fin N => E3) i).contDiff)
  have hslice_supp : ∀ y : {k : Fin N // k ≠ i} → E3, HasCompactSupport (fun z : E3 => φ (ev (z, y))) := by
    intro y
    obtain ⟨M, hM⟩ := hsupp.isCompact.isBounded.subset_ball (0 : Fin N → E3)
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (max M 0))
    intro z hz
    rw [Function.mem_support] at hz
    have hmem : ev (z, y) ∈ Metric.ball (0 : Fin N → E3) M := hM (subset_tsupport φ hz)
    have hlt : ‖ev (z, y)‖ < M := by simpa [Metric.mem_ball, dist_zero_right] using hmem
    have hzi : ‖z‖ ≤ ‖ev (z, y)‖ := by
      calc ‖z‖ = ‖ev (z, y) i‖ := by rw [hev_i]
        _ ≤ ‖ev (z, y)‖ := norm_le_pi_norm (ev (z, y)) i
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact hzi.trans (lt_of_lt_of_le hlt (le_max_left M 0)).le
  have hslice_fd : ∀ (y : {k : Fin N // k ≠ i} → E3) (z : E3) (a : Fin 3),
      fderiv ℝ (fun v : E3 => φ (ev (v, y))) z (EuclideanSpace.single a 1) =
        fderiv ℝ φ (ev (z, y)) (dir i a) := by
    intro y z a
    have haff : (fun v : E3 => ev (v, y)) = fun v => ev (0, y) + Pi.single i v := by
      funext v; simpa using hev_add 0 y v
    have hfd_in : HasFDerivAt (fun v : E3 => ev (v, y))
        (ContinuousLinearMap.single ℝ (fun _ : Fin N => E3) i) z := by
      rw [haff]
      have h1 := (ContinuousLinearMap.single ℝ (fun _ : Fin N => E3) i).hasFDerivAt (x := z)
      simpa using h1.const_add (ev (0, y))
    have hfd_φ := (hφ.differentiable (by norm_num) (ev (z, y))).hasFDerivAt
    have hcomp := hfd_φ.comp z hfd_in
    change HasFDerivAt (fun v : E3 => φ (ev (v, y))) _ z at hcomp
    rw [hcomp.fderiv]
    simp [ContinuousLinearMap.comp_apply, dir]
  let F : (Fin N → E3) → ℝ := fun x =>
    (∑ a : Fin 3, ∑ b : Fin 3,
      matDv R ε (x i) a b * (star (fderiv ℝ φ x (dir i b)) * fderiv ℝ φ x (dir i a)).re) +
      (1 / 2 : ℝ) * ∑ a : Fin 3,
        (divVGradCoeff R ε (x i) * (x i) a) * (star (φ x) * fderiv ℝ φ x (dir i a)).re
  have hF_int : Integrable F volume := by
    have hmat_cont : ∀ a b : Fin 3, Continuous (fun y : E3 => matDv R ε y a b) := fun a b => by
      unfold matDv
      have h1 : Continuous (fun y : E3 => if a = b then hFn R ε y else 0) := by
        split_ifs
        · exact hFn_continuous hR hε
        · exact continuous_const
      exact h1.add ((hGradCoeff_continuous hR hε).mul ((EuclideanSpace.proj a).continuous.mul (EuclideanSpace.proj b).continuous))
    have hdv_cont : Continuous (divVGradCoeff R ε) := divVGradCoeff_continuous hR hε
    have hg_cont : ∀ a : Fin 3, Continuous (fun x : Fin N → E3 => fderiv ℝ φ x (dir i a)) := fun a =>
      ((hφ.fderiv_right (m := 0) (by norm_num)).continuous).clm_apply continuous_const
    have hF_cont : Continuous F := by
      refine (continuous_finsetSum Finset.univ fun a _ =>
        continuous_finsetSum Finset.univ fun b _ =>
          ((hmat_cont a b).comp (continuous_apply i)).mul
            (Complex.continuous_re.comp ((Complex.continuous_conj.comp (hg_cont b)).mul (hg_cont a)))).add ?_
      exact continuous_const.mul (continuous_finsetSum Finset.univ fun a _ =>
        ((hdv_cont.comp (continuous_apply i)).mul ((EuclideanSpace.proj a).continuous.comp (continuous_apply i))).mul
          (Complex.continuous_re.comp ((Complex.continuous_conj.comp hφ.continuous).mul (hg_cont a))))
    refine hF_cont.integrable_of_hasCompactSupport ?_
    apply HasCompactSupport.of_support_subset_isCompact hsupp.isCompact
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hnot
    have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hnot
    have hg0 : ∀ a : Fin 3, fderiv ℝ φ x (dir i a) = 0 := fun a => by
      have hopen : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
      have hev : φ =ᶠ[nhds x] (fun _ => (0 : ℂ)) := Filter.mem_of_superset (hopen.mem_nhds hnot)
        (fun z hz => image_eq_zero_of_notMem_tsupport hz)
      rw [hev.fderiv_eq, fderiv_const_apply]; rfl
    exact hx (by simp [F, hφ0, hg0])
  change 0 ≤ ∫ x : Fin N → E3, F x
  rw [← hmp_ev.integral_comp' F]
  have hF_prod : Integrable (fun p : E3 × ({k : Fin N // k ≠ i} → E3) => F (ev p)) (volume.prod volume) :=
    (hmp_ev.integrable_comp_emb ev.measurableEmbedding).mpr hF_int
  rw [MeasureTheory.integral_prod_symm _ hF_prod]
  refine integral_nonneg fun y => ?_
  have hslice_eq : (fun z : E3 => F (ev (z, y))) = fun z : E3 =>
      (∑ a : Fin 3, ∑ b : Fin 3,
        matDv R ε z a b * (star (fderiv ℝ (fun v => φ (ev (v, y))) z (EuclideanSpace.single b 1)) *
          fderiv ℝ (fun v => φ (ev (v, y))) z (EuclideanSpace.single a 1)).re) +
      (1 / 2 : ℝ) * ∑ a : Fin 3,
        (divVGradCoeff R ε z * z a) *
          (star (φ (ev (z, y))) * fderiv ℝ (fun v => φ (ev (v, y))) z (EuclideanSpace.single a 1)).re := by
    ext z
    simp only [F, hev_i, hslice_fd]
  rw [hslice_eq]
  exact kinetic_3d_nonneg_cc1 hR hε (hslice_cd y) (hslice_supp y)

private lemma matDv_bound {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (y : E3) (a b : Fin 3) :
    |matDv R ε y a b| ≤ 2 * R := by
  unfold matDv
  refine (abs_add_le _ _).trans ?_
  have h1 : |if a = b then hFn R ε y else 0| ≤ R := by
    split_ifs
    · rw [abs_of_pos (hFn_pos hR hε y)]; exact (hFn_lt_R hR hε y).le
    · simp [hR.le]
  have h2 : |hGradCoeff R ε y * (y a * y b)| ≤ R / 4 := by
    rw [abs_mul, abs_of_nonneg (hGradCoeff_nonneg R hε y), abs_mul]
    have hya := abs_coord_le_norm y a
    have hyb := abs_coord_le_norm y b
    have hyab : |y a| * |y b| ≤ ‖y‖ ^ 2 := by
      calc |y a| * |y b| ≤ ‖y‖ * ‖y‖ := mul_le_mul hya hyb (abs_nonneg _) (norm_nonneg _)
        _ = ‖y‖ ^ 2 := by ring
    exact (mul_le_mul_of_nonneg_left hyab (hGradCoeff_nonneg R hε y)).trans
      (hGradCoeff_mul_norm_sq_le hR hε y)
  linarith

private lemma kinetic_N_nonneg_h1 {N : ℕ} {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    {u : (Fin N → E3) → ℂ} {h : Fin N → Fin 3 → (Fin N → E3) → ℂ}
    (hu : MemLp u 2) (hh : ∀ i a, MemLp (h i a) 2)
    (hwg : ∀ φ : (Fin N → E3) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∀ i a,
      ∫ x, u x * (fderiv ℝ φ x (dir i a) : ℂ) = -∫ x, h i a x * (φ x : ℂ)) (i : Fin N) :
    0 ≤ (∑ a : Fin 3, ∑ b : Fin 3,
          (∫ x : Fin N → E3, ((matDv R ε (x i) a b : ℝ) : ℂ) * star (h i b x) * h i a x).re) +
        (1 / 2 : ℝ) * ∑ a : Fin 3,
          (∫ x : Fin N → E3, ((divVGradCoeff R ε (x i) * (x i) a : ℝ) : ℂ) *
            star (u x) * h i a x).re := by
  have hex : ∀ k : ℕ, ∃ φ : (Fin N → E3) → ℂ,
      ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧
      (∫ x, ‖φ x - u x‖ ^ 2) < 1 / ((k : ℝ) + 1) ∧
      (∀ j a, (∫ x, ‖fderiv ℝ φ x (dir j a) - h j a x‖ ^ 2) < 1 / ((k : ℝ) + 1)) :=
    fun k => cc1_approx_h1 hu hh hwg (by positivity)
  choose φk hcd hsupp hφ_err hh_err using hex
  have hφk_mem : ∀ k, MemLp (φk k) 2 := fun k =>
    (memLp_two_iff_integrable_sq_norm (hcd k).continuous.aestronglyMeasurable).mpr
      (((hcd k).continuous.norm.pow 2).integrable_of_hasCompactSupport
        (by
          apply HasCompactSupport.of_support_subset_isCompact (hsupp k).isCompact
          intro x hx; rw [Function.mem_support] at hx
          exact subset_tsupport (φk k) (by intro h0; simp [h0] at hx)))
  have hd_mem : ∀ k a, MemLp (fun x => fderiv ℝ (φk k) x (dir i a)) 2 := fun k a =>
    (memLp_two_iff_integrable_sq_norm
      (((hcd k).fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const).aestronglyMeasurable).mpr
      ((((hcd k).fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const).norm.pow 2
        |>.integrable_of_hasCompactSupport
        (by
          apply HasCompactSupport.of_support_subset_isCompact ((hsupp k).fderiv_apply ℝ (dir i a)).isCompact
          intro x hx; rw [Function.mem_support] at hx
          exact subset_tsupport (fun x => fderiv ℝ (φk k) x (dir i a)) (by intro h0; simp [h0] at hx)))
  have ht_φ : Tendsto (fun k => ∫ x, ‖φk k x - u x‖ ^ 2) atTop (nhds 0) :=
    squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun k => (hφ_err k).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have ht_h : ∀ a, Tendsto (fun k => ∫ x, ‖fderiv ℝ (φk k) x (dir i a) - h i a x‖ ^ 2) atTop (nhds 0) :=
    fun a => squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun k => (hh_err k i a).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hmat_cont : ∀ a b : Fin 3, Continuous (fun x : Fin N → E3 => ((matDv R ε (x i) a b : ℝ) : ℂ)) :=
    fun a b => by
      refine Complex.continuous_ofReal.comp ?_
      unfold matDv
      have h1 : Continuous (fun y : E3 => if a = b then hFn R ε y else 0) := by
        split_ifs
        · exact hFn_continuous hR hε
        · exact continuous_const
      exact (h1.add ((hGradCoeff_continuous hR hε).mul
        ((EuclideanSpace.proj a).continuous.mul (EuclideanSpace.proj b).continuous))).comp (continuous_apply i)
  have hdv_cont : ∀ a : Fin 3, Continuous (fun x : Fin N → E3 => ((divVGradCoeff R ε (x i) * (x i) a : ℝ) : ℂ)) :=
    fun a => Complex.continuous_ofReal.comp
      (((divVGradCoeff_continuous hR hε).comp (continuous_apply i)).mul
        ((EuclideanSpace.proj a).continuous.comp (continuous_apply i)))
  have hmul_mem : ∀ {c : (Fin N → E3) → ℂ} {v : (Fin N → E3) → ℂ} {M : ℝ},
      Continuous c → (∀ x, ‖c x‖ ≤ M) → 0 ≤ M → MemLp v 2 → MemLp (fun x => c x * v x) 2 := by
    intro c v M hc hM hM0 hv
    refine (memLp_two_iff_integrable_sq_norm (hc.aestronglyMeasurable.mul hv.aestronglyMeasurable)).mpr ?_
    refine Integrable.mono' (hv.norm.integrable_sq.const_mul (M ^ 2))
      ((hc.aestronglyMeasurable.mul hv.aestronglyMeasurable).norm.pow 2) (Eventually.of_forall fun x => ?_)
    change ‖‖c x * v x‖ ^ 2‖ ≤ M ^ 2 * ‖v x‖ ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hM x) 2) (sq_nonneg _)
  have hmul_tendsto : ∀ {c : (Fin N → E3) → ℂ} {vk : ℕ → (Fin N → E3) → ℂ} {v : (Fin N → E3) → ℂ} {M : ℝ},
      Continuous c → (∀ x, ‖c x‖ ≤ M) → 0 ≤ M →
      (∀ k, MemLp (vk k) 2) → MemLp v 2 →
      Tendsto (fun k => ∫ x, ‖vk k x - v x‖ ^ 2) atTop (nhds 0) →
      Tendsto (fun k => ∫ x, ‖c x * vk k x - c x * v x‖ ^ 2) atTop (nhds 0) := by
    intro c vk v M hc hM hM0 hvk hv ht
    refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun k => ?_)
      (by simpa using ht.const_mul (M ^ 2))
    rw [← integral_const_mul]
    refine integral_mono (((hmul_mem hc hM hM0 (hvk k)).sub (hmul_mem hc hM hM0 hv)).norm.integrable_sq)
      (((hvk k).sub hv).norm.integrable_sq.const_mul (M ^ 2)) (fun x => ?_)
    rw [← mul_sub, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hM x) 2) (sq_nonneg _)
  have ht_mat : ∀ a b : Fin 3,
      Tendsto (fun k => (∫ x : Fin N → E3, ((matDv R ε (x i) a b : ℝ) : ℂ) *
          star (fderiv ℝ (φk k) x (dir i b)) * fderiv ℝ (φk k) x (dir i a)).re) atTop
        (nhds (∫ x : Fin N → E3, ((matDv R ε (x i) a b : ℝ) : ℂ) * star (h i b x) * h i a x).re) := by
    intro a b
    have hbd : ∀ x : Fin N → E3, ‖((matDv R ε (x i) a b : ℝ) : ℂ)‖ ≤ 2 * R := fun x => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact matDv_bound hR hε (x i) a b
    have hrew : ∀ (w1 w2 : (Fin N → E3) → ℂ),
        (fun x => ((matDv R ε (x i) a b : ℝ) : ℂ) * star (w1 x) * w2 x) =
        (fun x => star (w1 x) * (((matDv R ε (x i) a b : ℝ) : ℂ) * w2 x)) := fun w1 w2 => by
      ext x; ring
    simp_rw [hrew]
    refine Complex.continuous_re.continuousAt.tendsto.comp ?_
    exact tendsto_integral_star_mul_both (fun k => hd_mem k b) (hh i b)
      (fun k => hmul_mem (hmat_cont a b) hbd (by positivity) (hd_mem k a))
      (hmul_mem (hmat_cont a b) hbd (by positivity) (hh i a))
      (ht_h b) (hmul_tendsto (hmat_cont a b) hbd (by positivity) (fun k => hd_mem k a) (hh i a) (ht_h a))
  have ht_dv : ∀ a : Fin 3,
      Tendsto (fun k => (∫ x : Fin N → E3, ((divVGradCoeff R ε (x i) * (x i) a : ℝ) : ℂ) *
          star (φk k x) * fderiv ℝ (φk k) x (dir i a)).re) atTop
        (nhds (∫ x : Fin N → E3, ((divVGradCoeff R ε (x i) * (x i) a : ℝ) : ℂ) *
          star (u x) * h i a x).re) := by
    intro a
    have hbd : ∀ x : Fin N → E3, ‖((divVGradCoeff R ε (x i) * (x i) a : ℝ) : ℂ)‖ ≤ 8 := fun x => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact divVGradCoeff_mul_bound hR hε (x i) a
    have hrew : ∀ (w1 w2 : (Fin N → E3) → ℂ),
        (fun x => ((divVGradCoeff R ε (x i) * (x i) a : ℝ) : ℂ) * star (w1 x) * w2 x) =
        (fun x => star (w1 x) * (((divVGradCoeff R ε (x i) * (x i) a : ℝ) : ℂ) * w2 x)) := fun w1 w2 => by
      ext x; ring
    simp_rw [hrew]
    refine Complex.continuous_re.continuousAt.tendsto.comp ?_
    exact tendsto_integral_star_mul_both hφk_mem hu
      (fun k => hmul_mem (hdv_cont a) hbd (by norm_num) (hd_mem k a))
      (hmul_mem (hdv_cont a) hbd (by norm_num) (hh i a))
      ht_φ (hmul_tendsto (hdv_cont a) hbd (by norm_num) (fun k => hd_mem k a) (hh i a) (ht_h a))
  have ht_all : Tendsto (fun k =>
      (∑ a : Fin 3, ∑ b : Fin 3,
          (∫ x : Fin N → E3, ((matDv R ε (x i) a b : ℝ) : ℂ) *
            star (fderiv ℝ (φk k) x (dir i b)) * fderiv ℝ (φk k) x (dir i a)).re) +
        (1 / 2 : ℝ) * ∑ a : Fin 3,
          (∫ x : Fin N → E3, ((divVGradCoeff R ε (x i) * (x i) a : ℝ) : ℂ) *
            star (φk k x) * fderiv ℝ (φk k) x (dir i a)).re) atTop
      (nhds ((∑ a : Fin 3, ∑ b : Fin 3,
          (∫ x : Fin N → E3, ((matDv R ε (x i) a b : ℝ) : ℂ) * star (h i b x) * h i a x).re) +
        (1 / 2 : ℝ) * ∑ a : Fin 3,
          (∫ x : Fin N → E3, ((divVGradCoeff R ε (x i) * (x i) a : ℝ) : ℂ) *
            star (u x) * h i a x).re)) :=
    (tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => ht_mat a b).add
      ((tendsto_finsetSum _ fun a _ => ht_dv a).const_mul (1 / 2 : ℝ))
  refine ge_of_tendsto ht_all (Eventually.of_forall fun k => ?_)
  have hnn := kinetic_N_nonneg_cc1 hR hε (hcd k) (hsupp k) i
  have hre_int : ∀ (f : (Fin N → E3) → ℂ), Integrable f volume →
      (∫ x, f x).re = ∫ x, (f x).re := fun f hf => by
    simpa [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm hf).symm
  have hint_mat : ∀ a b : Fin 3, Integrable (fun x : Fin N → E3 =>
      ((matDv R ε (x i) a b : ℝ) : ℂ) * star (fderiv ℝ (φk k) x (dir i b)) *
        fderiv ℝ (φk k) x (dir i a)) volume := fun a b => by
    have hbd : ∀ x : Fin N → E3, ‖((matDv R ε (x i) a b : ℝ) : ℂ)‖ ≤ 2 * R := fun x => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact matDv_bound hR hε (x i) a b
    have hrew : (fun x : Fin N → E3 => ((matDv R ε (x i) a b : ℝ) : ℂ) *
        star (fderiv ℝ (φk k) x (dir i b)) * fderiv ℝ (φk k) x (dir i a)) =
        fun x => star (fderiv ℝ (φk k) x (dir i b)) *
          (((matDv R ε (x i) a b : ℝ) : ℂ) * fderiv ℝ (φk k) x (dir i a)) := by ext x; ring
    rw [hrew]
    exact integrable_star_mul (hd_mem k b) (hmul_mem (hmat_cont a b) hbd (by positivity) (hd_mem k a))
  have hint_dv : ∀ a : Fin 3, Integrable (fun x : Fin N → E3 =>
      ((divVGradCoeff R ε (x i) * (x i) a : ℝ) : ℂ) * star (φk k x) *
        fderiv ℝ (φk k) x (dir i a)) volume := fun a => by
    have hbd : ∀ x : Fin N → E3, ‖((divVGradCoeff R ε (x i) * (x i) a : ℝ) : ℂ)‖ ≤ 8 := fun x => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact divVGradCoeff_mul_bound hR hε (x i) a
    have hrew : (fun x : Fin N → E3 => ((divVGradCoeff R ε (x i) * (x i) a : ℝ) : ℂ) *
        star (φk k x) * fderiv ℝ (φk k) x (dir i a)) =
        fun x => star (φk k x) *
          (((divVGradCoeff R ε (x i) * (x i) a : ℝ) : ℂ) * fderiv ℝ (φk k) x (dir i a)) := by ext x; ring
    rw [hrew]
    exact integrable_star_mul (hφk_mem k) (hmul_mem (hdv_cont a) hbd (by norm_num) (hd_mem k a))
  have hterm_re : ∀ (c : ℝ) (z : ℂ), ((c : ℂ) * z).re = c * z.re := fun c z => by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hterm_eq : (∑ a : Fin 3, ∑ b : Fin 3,
      (∫ x : Fin N → E3, ((matDv R ε (x i) a b : ℝ) : ℂ) *
        star (fderiv ℝ (φk k) x (dir i b)) * fderiv ℝ (φk k) x (dir i a)).re) +
      (1 / 2 : ℝ) * ∑ a : Fin 3,
        (∫ x : Fin N → E3, ((divVGradCoeff R ε (x i) * (x i) a : ℝ) : ℂ) *
          star (φk k x) * fderiv ℝ (φk k) x (dir i a)).re =
      ∫ x : Fin N → E3,
        ((∑ a : Fin 3, ∑ b : Fin 3,
            matDv R ε (x i) a b * (star (fderiv ℝ (φk k) x (dir i b)) *
              fderiv ℝ (φk k) x (dir i a)).re) +
          (1 / 2 : ℝ) * ∑ a : Fin 3,
            (divVGradCoeff R ε (x i) * (x i) a) *
              (star (φk k x) * fderiv ℝ (φk k) x (dir i a)).re) := by
    have h1 : ∀ a b : Fin 3, (∫ x : Fin N → E3, ((matDv R ε (x i) a b : ℝ) : ℂ) *
        star (fderiv ℝ (φk k) x (dir i b)) * fderiv ℝ (φk k) x (dir i a)).re =
        ∫ x : Fin N → E3, matDv R ε (x i) a b *
          (star (fderiv ℝ (φk k) x (dir i b)) * fderiv ℝ (φk k) x (dir i a)).re := fun a b => by
      rw [hre_int _ (hint_mat a b)]
      congr 1; ext x; rw [mul_assoc, hterm_re]
    have h2 : ∀ a : Fin 3, (∫ x : Fin N → E3, ((divVGradCoeff R ε (x i) * (x i) a : ℝ) : ℂ) *
        star (φk k x) * fderiv ℝ (φk k) x (dir i a)).re =
        ∫ x : Fin N → E3, (divVGradCoeff R ε (x i) * (x i) a) *
          (star (φk k x) * fderiv ℝ (φk k) x (dir i a)).re := fun a => by
      rw [hre_int _ (hint_dv a)]
      congr 1; ext x; rw [mul_assoc, hterm_re]
    simp_rw [h1, h2]
    have hint1 : ∀ a b : Fin 3, Integrable (fun x : Fin N → E3 =>
        matDv R ε (x i) a b * (star (fderiv ℝ (φk k) x (dir i b)) * fderiv ℝ (φk k) x (dir i a)).re) volume :=
      fun a b => by
        have := Complex.reCLM.integrable_comp (hint_mat a b)
        refine this.congr (Eventually.of_forall fun x => ?_)
        simp only [Complex.reCLM_apply, mul_assoc, hterm_re]
    have hint2 : ∀ a : Fin 3, Integrable (fun x : Fin N → E3 =>
        (divVGradCoeff R ε (x i) * (x i) a) * (star (φk k x) * fderiv ℝ (φk k) x (dir i a)).re) volume :=
      fun a => by
        have := Complex.reCLM.integrable_comp (hint_dv a)
        refine this.congr (Eventually.of_forall fun x => ?_)
        simp only [Complex.reCLM_apply, mul_assoc, hterm_re]
    have hsum1 : ∀ a : Fin 3,
        ∑ b : Fin 3, ∫ x, matDv R ε (x i) a b *
          (star (fderiv ℝ (φk k) x (dir i b)) * fderiv ℝ (φk k) x (dir i a)).re =
        ∫ x, ∑ b : Fin 3, matDv R ε (x i) a b *
          (star (fderiv ℝ (φk k) x (dir i b)) * fderiv ℝ (φk k) x (dir i a)).re :=
      fun a => (integral_finsetSum Finset.univ (fun b _ => hint1 a b)).symm
    simp_rw [hsum1]
    rw [← integral_finsetSum Finset.univ (fun a _ => integrable_finsetSum Finset.univ (fun b _ => hint1 a b)),
      ← integral_finsetSum Finset.univ (fun a _ => hint2 a),
      ← integral_const_mul,
      ← integral_add
        (integrable_finsetSum Finset.univ fun a _ => integrable_finsetSum Finset.univ fun b _ => hint1 a b)
        ((integrable_finsetSum Finset.univ fun a _ => hint2 a).const_mul _)]
  rw [hterm_eq]
  exact hnn

/- Section 4B: Unitary flow U_t, adjoint V_t, strong continuity in L^2, and H^1 preservation -/

private noncomputable def Ut {N : ℕ} (R ε t : ℝ) (u : (Fin N → E3) → ℂ) (x : Fin N → E3) : ℂ :=
  ((Real.sqrt (JN R ε t x) : ℝ) : ℂ) * u (PhiN R ε t x)

private noncomputable def Vt {N : ℕ} (R ε t : ℝ) (u : (Fin N → E3) → ℂ) (y : Fin N → E3) : ℂ :=
  (((Real.sqrt (JN R ε t (PhiNInv R ε t y)))⁻¹ : ℝ) : ℂ) * u (PhiNInv R ε t y)

private noncomputable def UtGrad {N : ℕ} (R ε t : ℝ) (u : (Fin N → E3) → ℂ)
    (h : Fin N → Fin 3 → (Fin N → E3) → ℂ) (i : Fin N) (a : Fin 3) (x : Fin N → E3) : ℂ :=
  (((t / 2) * (jacGradCoeff R ε t (x i) / jac1 R ε t (x i)) * (x i) a : ℝ) : ℂ) * Ut R ε t u x +
    ∑ b : Fin 3, ((matM R ε t (x i) a b : ℝ) : ℂ) * Ut R ε t (h i b) x

private noncomputable def VtGrad {N : ℕ} (R ε t : ℝ) (u : (Fin N → E3) → ℂ)
    (h : Fin N → Fin 3 → (Fin N → E3) → ℂ) (i : Fin N) (a : Fin 3) (y : Fin N → E3) : ℂ :=
  let z := PhiNInv R ε t y;
  -(((t / 2) * (∑ b : Fin 3, matMInv R ε t (z i) a b *
      (jacGradCoeff R ε t (z i) / jac1 R ε t (z i)) * (z i) b) : ℝ) : ℂ) * Vt R ε t u y +
    ∑ b : Fin 3, ((matMInv R ε t (z i) a b : ℝ) : ℂ) * Vt R ε t (h i b) y

private lemma Ut_memLp {N : ℕ} {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε) (ht : |t| ≤ 1 / (8 * R))
    {u : (Fin N → E3) → ℂ} (hu : MemLp u 2) : MemLp (Ut R ε t u) 2 := by
  have hmeas : AEStronglyMeasurable (Ut R ε t u) volume :=
    (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (JN_continuous hR hε))).aestronglyMeasurable.mul
      (hu.aestronglyMeasurable.comp_quasiMeasurePreserving (PhiN_quasiMeasurePreserving hR hε ht))
  apply memLp_two_of_lintegral_sq_lt_top hmeas
  have hrew : (fun x : Fin N → E3 => ENNReal.ofReal (‖Ut R ε t u x‖ ^ 2)) =
      fun x => ENNReal.ofReal (JN R ε t x) * ENNReal.ofReal (‖u (PhiN R ε t x)‖ ^ 2) := by
    ext x
    rw [← ENNReal.ofReal_mul (JN_pos hR hε ht x).le]
    congr 1
    unfold Ut
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (JN_pos hR hε ht x).le]
  have hmeas_u : AEMeasurable (fun y : Fin N → E3 => ENNReal.ofReal (‖u y‖ ^ 2)) volume :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hu.aestronglyMeasurable.norm.pow 2).aemeasurable
  rw [hrew, ← phiN_lintegral_cov_ae hR hε ht hmeas_u]
  rw [lintegral_ofReal_sq_eq hu]
  exact ENNReal.ofReal_lt_top

private lemma Ut_norm_sq {N : ℕ} {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε) (ht : |t| ≤ 1 / (8 * R))
    (u : (Fin N → E3) → ℂ) :
    ∫ x : Fin N → E3, ‖Ut R ε t u x‖ ^ 2 = ∫ y : Fin N → E3, ‖u y‖ ^ 2 := by
  rw [phiN_integral_cov hR hε ht (fun y => ‖u y‖ ^ 2)]
  congr 1; ext x
  unfold Ut
  rw [smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (JN_pos hR hε ht x).le]

private lemma Vt_memLp {N : ℕ} {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε) (ht : |t| ≤ 1 / (8 * R))
    {u : (Fin N → E3) → ℂ} (hu : MemLp u 2) : MemLp (Vt R ε t u) 2 := by
  have hmeas : AEStronglyMeasurable (Vt R ε t u) volume := by
    have h1 : Continuous (fun y : Fin N → E3 => (((Real.sqrt (JN R ε t (PhiNInv R ε t y)))⁻¹ : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((Real.continuous_sqrt.comp ((JN_continuous hR hε).comp (PhiNInv_continuous hR hε ht))).inv₀
          fun y => (Real.sqrt_pos.mpr (JN_pos hR hε ht _)).ne')
    exact h1.aestronglyMeasurable.mul
      (hu.aestronglyMeasurable.comp_quasiMeasurePreserving (PhiNInv_quasiMeasurePreserving hR hε ht))
  apply memLp_two_of_lintegral_sq_lt_top hmeas
  have hfa : AEMeasurable (fun y : Fin N → E3 => ENNReal.ofReal (‖Vt R ε t u y‖ ^ 2)) volume :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hmeas.norm.pow 2).aemeasurable
  rw [phiN_lintegral_cov_ae hR hε ht hfa]
  have hrew : (fun x : Fin N → E3 => ENNReal.ofReal (JN R ε t x) * ENNReal.ofReal (‖Vt R ε t u (PhiN R ε t x)‖ ^ 2)) =
      fun x => ENNReal.ofReal (‖u x‖ ^ 2) := by
    ext x
    rw [← ENNReal.ofReal_mul (JN_pos hR hε ht x).le]
    congr 1
    unfold Vt
    rw [PhiNInv_PhiN hR hε ht, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
      Real.sq_sqrt (JN_pos hR hε ht x).le, ← mul_assoc,
      mul_inv_cancel₀ (JN_pos hR hε ht x).ne', one_mul]
  rw [hrew, lintegral_ofReal_sq_eq hu]
  exact ENNReal.ofReal_lt_top

private lemma Ut_adjoint_Vt_mul {N : ℕ} {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε) (ht : |t| ≤ 1 / (8 * R))
    (W : (Fin N → E3) → ℝ) (u v : (Fin N → E3) → ℂ) :
    ∫ y : Fin N → E3, (W y : ℂ) * star (Vt R ε t u y) * v y =
      ∫ x : Fin N → E3, (W (PhiN R ε t x) : ℂ) * star (u x) * Ut R ε t v x := by
  rw [phiN_integral_cov hR hε ht (fun y => (W y : ℂ) * star (Vt R ε t u y) * v y)]
  congr 1; ext x
  unfold Vt Ut
  rw [PhiNInv_PhiN hR hε ht, Complex.real_smul, Complex.star_def, map_mul, Complex.conj_ofReal]
  have hjpos : 0 < JN R ε t x := JN_pos hR hε ht x
  have hsq_ne : Real.sqrt (JN R ε t x) ≠ 0 := (Real.sqrt_pos.mpr hjpos).ne'
  have hcal : (JN R ε t x : ℂ) * (((Real.sqrt (JN R ε t x))⁻¹ : ℝ) : ℂ) =
      ((Real.sqrt (JN R ε t x) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    calc JN R ε t x * (Real.sqrt (JN R ε t x))⁻¹
        = (Real.sqrt (JN R ε t x) * Real.sqrt (JN R ε t x)) * (Real.sqrt (JN R ε t x))⁻¹ := by
          rw [Real.mul_self_sqrt hjpos.le]
      _ = Real.sqrt (JN R ε t x) := by field_simp [hsq_ne]
  calc (JN R ε t x : ℂ) * ((W (PhiN R ε t x) : ℂ) *
        ((((Real.sqrt (JN R ε t x))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (u x)) * v (PhiN R ε t x))
      = (W (PhiN R ε t x) : ℂ) * (starRingEnd ℂ) (u x) *
          (((JN R ε t x : ℂ) * (((Real.sqrt (JN R ε t x))⁻¹ : ℝ) : ℂ)) * v (PhiN R ε t x)) := by ring
    _ = (W (PhiN R ε t x) : ℂ) * star (u x) *
          (((Real.sqrt (JN R ε t x) : ℝ) : ℂ) * v (PhiN R ε t x)) := by
      rw [hcal, Complex.star_def]

private lemma phi1_zero (R ε t : ℝ) : phi1 R ε t 0 = 0 := by
  unfold phi1 vFn; simp

private lemma PhiN_norm_ge {N : ℕ} {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε) (ht : |t| ≤ 1 / (8 * R))
    (x : Fin N → E3) : (3 / 4 : ℝ) * ‖x‖ ≤ ‖PhiN R ε t x‖ := by
  have hle : ‖x‖ ≤ (4 / 3 : ℝ) * ‖PhiN R ε t x‖ := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have h1 := (phi1_bilip hR hε ht (x i) 0).1
    rw [phi1_zero, sub_zero, sub_zero] at h1
    have h2 : ‖phi1 R ε t (x i)‖ ≤ ‖PhiN R ε t x‖ := norm_le_pi_norm (PhiN R ε t x) i
    linarith
  linarith

private lemma PhiNInv_norm_ge {N : ℕ} {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε) (ht : |t| ≤ 1 / (8 * R))
    (y : Fin N → E3) : (4 / 5 : ℝ) * ‖y‖ ≤ ‖PhiNInv R ε t y‖ := by
  have h0 : phi1Inv R ε t 0 = 0 := by
    have := phi1Inv_phi1 hR hε ht 0
    rwa [phi1_zero] at this
  have hle : ‖y‖ ≤ (5 / 4 : ℝ) * ‖PhiNInv R ε t y‖ := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have h1 := (phi1Inv_bilip hR hε ht (y i) 0).1
    rw [h0, sub_zero, sub_zero] at h1
    have h2 : ‖phi1Inv R ε t (y i)‖ ≤ ‖PhiNInv R ε t y‖ := norm_le_pi_norm (PhiNInv R ε t y) i
    linarith
  linarith

private lemma Ut_tendsto_l2 {N : ℕ} {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    {tk : ℕ → ℝ} (htk : ∀ k, |tk k| ≤ 1 / (8 * R)) (htk0 : Tendsto tk atTop (nhds 0))
    {u : (Fin N → E3) → ℂ} (hu : MemLp u 2) :
    Tendsto (fun k => ∫ x : Fin N → E3, ‖Ut R ε (tk k) u x - u x‖ ^ 2) atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hη_pos : 0 < Real.sqrt (δ / 12) := Real.sqrt_pos.mpr (by positivity)
  have heps_ne : ENNReal.ofReal (Real.sqrt (δ / 12)) ≠ 0 := (ENNReal.ofReal_pos.mpr hη_pos).ne'
  obtain ⟨g, hgsupp, hglp, hgcont, hgmem⟩ :=
    hu.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ENNReal) ≠ ⊤) heps_ne
  have hug_sq : ∫ x : Fin N → E3, ‖u x - g x‖ ^ 2 ≤ δ / 12 := by
    have heq := eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ENNReal) ≠ 0)
      (by norm_num : (2 : ENNReal) ≠ ⊤) (f := u - g) (μ := volume)
    rw [ENNReal.toReal_ofNat] at heq
    have h1 := hglp
    rw [heq] at h1
    have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul, show (1 : ℝ) / 2 * 2 = 1 by norm_num, ENNReal.rpow_one] at h2
    have hof_sq : ENNReal.ofReal (Real.sqrt (δ / 12)) ^ (2 : ℝ) = ENNReal.ofReal (δ / 12) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    have hlhs : ∫⁻ x, ‖(u - g) x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∫ x, ‖u x - g x‖ ^ 2) := by
      change ∫⁻ x, ‖(u - g) x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∫ x, ‖(u - g) x‖ ^ 2)
      rw [← lintegral_ofReal_sq_eq (hu.sub hgmem)]
      apply lintegral_congr; intro x
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [hlhs, hof_sq] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2
  obtain ⟨M, hM⟩ := hgsupp.isCompact.isBounded.subset_ball (0 : Fin N → E3)
  obtain ⟨Cg, hCg⟩ := hgsupp.exists_bound_of_continuous hgcont
  have hCg0 : 0 ≤ Cg := (norm_nonneg (g 0)).trans (hCg 0)
  let K : Set (Fin N → E3) := Metric.closedBall 0 ((4 / 3 : ℝ) * max M 0)
  have hK_meas : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  have hK_fin : volume K < ⊤ := (isCompact_closedBall _ _).measure_lt_top
  have hgt_tendsto : Tendsto (fun k => ∫ x : Fin N → E3, ‖Ut R ε (tk k) g x - g x‖ ^ 2) atTop (nhds 0) := by
    let bound : (Fin N → E3) → ℝ := K.indicator (fun _ => 2 * ((2 : ℝ) ^ N + 1) * Cg ^ 2)
    have hbound_int : Integrable bound volume :=
      (integrableOn_const (hs := hK_fin.ne) (C := 2 * ((2 : ℝ) ^ N + 1) * Cg ^ 2)).integrable_indicator hK_meas
    have h0 : ∫ _x : Fin N → E3, (0 : ℝ) = 0 := integral_zero _ _
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
    · intro k
      exact (((Ut_memLp hR hε (htk k) hgmem).sub hgmem).aestronglyMeasurable.norm.pow 2)
    · intro k
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hx : x ∈ K
      · simp only [bound, Set.indicator_of_mem hx]
        have htri : ‖Ut R ε (tk k) g x - g x‖ ≤ ‖Ut R ε (tk k) g x‖ + ‖g x‖ := norm_sub_le _ _
        have hsq : ‖Ut R ε (tk k) g x - g x‖ ^ 2 ≤ 2 * (‖Ut R ε (tk k) g x‖ ^ 2 + ‖g x‖ ^ 2) :=
          (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (sq_add_le_two _ _)
        have hUtg : ‖Ut R ε (tk k) g x‖ ^ 2 ≤ (2 : ℝ) ^ N * Cg ^ 2 := by
          unfold Ut
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
            Real.sq_sqrt (JN_pos hR hε (htk k) x).le]
          exact mul_le_mul (JN_bounds hR hε (htk k) x).2
            (pow_le_pow_left₀ (norm_nonneg _) (hCg _) 2) (sq_nonneg _) (by positivity)
        have hgx : ‖g x‖ ^ 2 ≤ Cg ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hCg x) 2
        nlinarith
      · simp only [bound, Set.indicator_of_notMem hx]
        have hgt : (4 / 3 : ℝ) * max M 0 < ‖x‖ := by
          simpa [K, Metric.mem_closedBall, dist_zero_right] using hx
        have hgx0 : g x = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hmem
          have hlt : ‖x‖ < M := by simpa [Metric.mem_ball, dist_zero_right] using hM hmem
          have : M ≤ max M 0 := le_max_left M 0
          have : 0 ≤ max M 0 := le_max_right M 0
          linarith
        have hgp0 : g (PhiN R ε (tk k) x) = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hmem
          have hlt : ‖PhiN R ε (tk k) x‖ < M := by simpa [Metric.mem_ball, dist_zero_right] using hM hmem
          have hge := PhiN_norm_ge hR hε (htk k) x
          have : M ≤ max M 0 := le_max_left M 0
          linarith
        simp [Ut, hgx0, hgp0]
    · refine Eventually.of_forall fun x => ?_
      have hPhi_t : Tendsto (fun k => PhiN R ε (tk k) x) atTop (nhds x) := by
        rw [tendsto_pi_nhds]
        intro i
        have : Tendsto (fun k => x i + tk k • vFn R ε (x i)) atTop (nhds (x i + (0 : ℝ) • vFn R ε (x i))) :=
          tendsto_const_nhds.add (htk0.smul_const (vFn R ε (x i)))
        simpa [PhiN, phi1] using this
      have hJN_t : Tendsto (fun k => JN R ε (tk k) x) atTop (nhds 1) := by
        have h1 : ∀ i : Fin N, Tendsto (fun k => jac1 R ε (tk k) (x i)) atTop (nhds 1) := fun i => by
          unfold jac1 alpha1 beta1
          have ha : Tendsto (fun k => 1 + tk k * hFn R ε (x i)) atTop (nhds (1 + 0 * hFn R ε (x i))) :=
            tendsto_const_nhds.add (htk0.mul_const _)
          have hb : Tendsto (fun k => tk k * hGradCoeff R ε (x i) * ‖x i‖ ^ 2) atTop
              (nhds (0 * hGradCoeff R ε (x i) * ‖x i‖ ^ 2)) :=
            (htk0.mul_const _).mul_const _
          simpa using (ha.pow 2).mul (ha.add hb)
        simpa [JN] using tendsto_finsetProd Finset.univ fun i _ => h1 i
      have hUt_t : Tendsto (fun k => Ut R ε (tk k) g x) atTop (nhds (g x)) := by
        have hsq : Tendsto (fun k => ((Real.sqrt (JN R ε (tk k) x) : ℝ) : ℂ)) atTop (nhds 1) := by
          have h1 : Tendsto (fun k => ((Real.sqrt (JN R ε (tk k) x) : ℝ) : ℂ)) atTop
              (nhds ((Real.sqrt 1 : ℝ) : ℂ)) :=
            Complex.continuous_ofReal.continuousAt.tendsto.comp
              (Real.continuous_sqrt.continuousAt.tendsto.comp hJN_t)
          simpa using h1
        have hg_t : Tendsto (fun k => g (PhiN R ε (tk k) x)) atTop (nhds (g x)) :=
          (hgcont.continuousAt.tendsto).comp hPhi_t
        simpa [Ut] using hsq.mul hg_t
      have hsub_t := ((hUt_t.sub (tendsto_const_nhds (x := g x))).norm).pow 2
      simpa using hsub_t
  have hev := (Metric.tendsto_nhds.mp hgt_tendsto) (δ / 6) (by positivity)
  filter_upwards [hev] with k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hk ⊢
  have hUug : ∫ x : Fin N → E3, ‖Ut R ε (tk k) u x - Ut R ε (tk k) g x‖ ^ 2 =
      ∫ x : Fin N → E3, ‖u x - g x‖ ^ 2 := by
    have hlin : ∀ x, Ut R ε (tk k) u x - Ut R ε (tk k) g x = Ut R ε (tk k) (fun z => u z - g z) x :=
      fun x => by unfold Ut; ring
    simp_rw [hlin]
    exact Ut_norm_sq hR hε (htk k) (fun z => u z - g z)
  have hpt : ∀ x : Fin N → E3, ‖Ut R ε (tk k) u x - u x‖ ^ 2 ≤
      3 * (‖Ut R ε (tk k) u x - Ut R ε (tk k) g x‖ ^ 2 +
        ‖Ut R ε (tk k) g x - g x‖ ^ 2 + ‖g x - u x‖ ^ 2) := fun x => by
    have htri : ‖Ut R ε (tk k) u x - u x‖ ≤
        ‖Ut R ε (tk k) u x - Ut R ε (tk k) g x‖ + ‖Ut R ε (tk k) g x - g x‖ + ‖g x - u x‖ := by
      calc ‖Ut R ε (tk k) u x - u x‖
          = ‖(Ut R ε (tk k) u x - Ut R ε (tk k) g x) + (Ut R ε (tk k) g x - g x) + (g x - u x)‖ := by
            congr 1; ring
        _ ≤ ‖(Ut R ε (tk k) u x - Ut R ε (tk k) g x) + (Ut R ε (tk k) g x - g x)‖ + ‖g x - u x‖ :=
            norm_add_le _ _
        _ ≤ _ := by linarith [norm_add_le (Ut R ε (tk k) u x - Ut R ε (tk k) g x) (Ut R ε (tk k) g x - g x)]
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (sq_add3_le_three _ _ _)
  have hint1 : Integrable (fun x => ‖Ut R ε (tk k) u x - Ut R ε (tk k) g x‖ ^ 2) volume :=
    ((Ut_memLp hR hε (htk k) hu).sub (Ut_memLp hR hε (htk k) hgmem)).norm.integrable_sq
  have hint2 : Integrable (fun x => ‖Ut R ε (tk k) g x - g x‖ ^ 2) volume :=
    ((Ut_memLp hR hε (htk k) hgmem).sub hgmem).norm.integrable_sq
  have hint3 : Integrable (fun x => ‖g x - u x‖ ^ 2) volume :=
    (hgmem.sub hu).norm.integrable_sq
  have hintL : Integrable (fun x => ‖Ut R ε (tk k) u x - u x‖ ^ 2) volume :=
    ((Ut_memLp hR hε (htk k) hu).sub hu).norm.integrable_sq
  have hint12 : Integrable (fun x => ‖Ut R ε (tk k) u x - Ut R ε (tk k) g x‖ ^ 2 +
      ‖Ut R ε (tk k) g x - g x‖ ^ 2) volume := hint1.add hint2
  have hint123 : Integrable (fun x => (‖Ut R ε (tk k) u x - Ut R ε (tk k) g x‖ ^ 2 +
      ‖Ut R ε (tk k) g x - g x‖ ^ 2) + ‖g x - u x‖ ^ 2) volume := hint12.add hint3
  have hle := integral_mono hintL (hint123.const_mul 3) hpt
  rw [integral_const_mul, integral_add hint12 hint3, integral_add hint1 hint2, hUug] at hle
  have hsym : ∫ x, ‖g x - u x‖ ^ 2 = ∫ x, ‖u x - g x‖ ^ 2 := by
    congr 1; ext x; rw [norm_sub_rev]
  rw [hsym] at hle
  linarith

private lemma cc1_weakGrad {N : ℕ} {ψ : (Fin N → E3) → ℂ} (hψ : ContDiff ℝ 1 ψ)
    (hψsupp : HasCompactSupport ψ) {η : (Fin N → E3) → ℝ} (hη : ContDiff ℝ 1 η)
    (hηsupp : HasCompactSupport η) (i : Fin N) (a : Fin 3) :
    ∫ x : Fin N → E3, ψ x * (fderiv ℝ η x (dir i a) : ℂ) =
      -∫ x : Fin N → E3, fderiv ℝ ψ x (dir i a) * (η x : ℂ) := by
  let eqSub : (Fin N → E3) ≃ᵐ (({k : Fin N // k = i} → E3) × ({k : Fin N // k ≠ i} → E3)) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => E3) (fun k => k = i)
  let eqOne : E3 ≃ᵐ ({k : Fin N // k = i} → E3) := by
    letI : Unique {k : Fin N // k = i} :=
      { default := ⟨i, rfl⟩, uniq := fun k => Subtype.ext k.property }
    exact (MeasurableEquiv.funUnique {k : Fin N // k = i} E3).symm
  have hmp_one : MeasurePreserving eqOne volume volume := by
    let : Unique {k : Fin N // k = i} :=
      { default := ⟨i, rfl⟩, uniq := fun k => Subtype.ext k.property }
    exact (volume_preserving_funUnique {k : Fin N // k = i} E3).symm
      (MeasurableEquiv.funUnique {k : Fin N // k = i} E3)
  let ev : (E3 × ({k : Fin N // k ≠ i} → E3)) ≃ᵐ (Fin N → E3) :=
    (MeasurableEquiv.prodCongr eqOne (MeasurableEquiv.refl ({k : Fin N // k ≠ i} → E3))).trans eqSub.symm
  have hmp_ev : MeasurePreserving ev (volume.prod volume) volume := by
    have hmp_sub := (volume_preserving_piEquivPiSubtypeProd (fun _ : Fin N => E3) (fun k => k = i)).symm eqSub
    have hmp_prod : MeasurePreserving (Prod.map eqOne id) (volume.prod volume) (volume.prod volume) :=
      hmp_one.prod (MeasurePreserving.id (volume : Measure ({k : Fin N // k ≠ i} → E3)))
    have hvol_eq : @Measure.pi {k : Fin N // k = i} (fun _ => E3) (Fintype.subtypeEq i) (fun _ => inferInstance) (fun _ => volume) =
        @Measure.pi {k : Fin N // k = i} (fun _ => E3) (Subtype.fintype (fun k => k = i)) (fun _ => inferInstance) (fun _ => volume) :=
      congrArg (fun ft : Fintype {k : Fin N // k = i} => @Measure.pi {k : Fin N // k = i} (fun _ => E3) ft (fun _ => inferInstance) (fun _ => volume)) (Subsingleton.elim _ _)
    have hmp_sub' : MeasurePreserving eqSub.symm (volume.prod volume) volume := by
      refine ⟨eqSub.symm.measurable, ?_⟩
      show Measure.map (⇑eqSub.symm) ((@Measure.pi {k : Fin N // k = i} (fun _ => E3) (Fintype.subtypeEq i) (fun _ => inferInstance) (fun _ => volume)).prod volume) = volume
      rw [hvol_eq]
      exact hmp_sub.map_eq
    exact hmp_sub'.comp hmp_prod
  have hev_i : ∀ z y, ev (z, y) i = z := fun z y => by
    simp [ev, eqSub, eqOne, MeasurableEquiv.piEquivPiSubtypeProd]; rfl
  have hev_ne : ∀ z y (k : {k : Fin N // k ≠ i}), ev (z, y) k.val = y k := fun z y k => by
    simp [ev, eqSub, eqOne, MeasurableEquiv.piEquivPiSubtypeProd, k.property]; rfl
  have hev_add : ∀ z y (v : E3), ev (z + v, y) = ev (z, y) + Pi.single i v := by
    intro z y v
    funext k
    by_cases hk : k = i
    · subst hk; simp [hev_i, Pi.single_eq_same]
    · simp [hev_ne z y ⟨k, hk⟩, hev_ne (z + v) y ⟨k, hk⟩, Pi.single_eq_of_ne hk]
  have hreal_ibp : ∀ (f : (Fin N → E3) → ℝ), ContDiff ℝ 1 f → HasCompactSupport f →
      ∫ x : Fin N → E3, fderiv ℝ f x (dir i a) = 0 := by
    intro f hf hfsupp
    have hf_int : Integrable (fun x : Fin N → E3 => fderiv ℝ f x (dir i a)) volume :=
      (((hf.fderiv_right (m := 0) (by norm_num)).continuous).clm_apply continuous_const).integrable_of_hasCompactSupport
        (hfsupp.fderiv_apply ℝ (dir i a))
    rw [← hmp_ev.integral_comp' (fun x => fderiv ℝ f x (dir i a))]
    have hf_prod : Integrable (fun p : E3 × ({k : Fin N // k ≠ i} → E3) =>
        fderiv ℝ f (ev p) (dir i a)) (volume.prod volume) :=
      (hmp_ev.integrable_comp_emb ev.measurableEmbedding).mpr hf_int
    rw [MeasureTheory.integral_prod_symm _ hf_prod]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    have haff : (fun v : E3 => ev (v, y)) = fun v => ev (0, y) + Pi.single i v := by
      funext v; simpa using hev_add 0 y v
    have hslice_cd : ContDiff ℝ 1 (fun v : E3 => f (ev (v, y))) := by
      rw [show (fun v : E3 => f (ev (v, y))) = fun v => f (ev (0, y) + Pi.single i v) by
        ext v; rw [congrFun haff v]]
      exact hf.comp (contDiff_const.add (ContinuousLinearMap.single ℝ (fun _ : Fin N => E3) i).contDiff)
    have hslice_supp : HasCompactSupport (fun v : E3 => f (ev (v, y))) := by
      obtain ⟨M, hM⟩ := hfsupp.isCompact.isBounded.subset_ball (0 : Fin N → E3)
      apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (max M 0))
      intro z hz
      rw [Function.mem_support] at hz
      have hlt : ‖ev (z, y)‖ < M := by simpa [Metric.mem_ball, dist_zero_right] using hM (subset_tsupport f hz)
      have hzi : ‖z‖ ≤ ‖ev (z, y)‖ := by
        calc ‖z‖ = ‖ev (z, y) i‖ := by rw [hev_i]
          _ ≤ ‖ev (z, y)‖ := norm_le_pi_norm (ev (z, y)) i
      simp only [Metric.mem_closedBall, dist_zero_right]
      exact hzi.trans (lt_of_lt_of_le hlt (le_max_left M 0)).le
    have hslice_fd : ∀ z : E3, fderiv ℝ (fun v : E3 => f (ev (v, y))) z (EuclideanSpace.single a 1) =
        fderiv ℝ f (ev (z, y)) (dir i a) := fun z => by
      have hfd_in : HasFDerivAt (fun v : E3 => ev (v, y))
          (ContinuousLinearMap.single ℝ (fun _ : Fin N => E3) i) z := by
        rw [haff]
        simpa using ((ContinuousLinearMap.single ℝ (fun _ : Fin N => E3) i).hasFDerivAt (x := z)).const_add (ev (0, y))
      have hcomp := (hf.differentiable (by norm_num) (ev (z, y))).hasFDerivAt.comp z hfd_in
      change HasFDerivAt (fun v : E3 => f (ev (v, y))) _ z at hcomp
      rw [hcomp.fderiv]
      simp [ContinuousLinearMap.comp_apply, dir]
    simp_rw [← hslice_fd]
    exact integral_fderiv_single_eq_zero hslice_cd hslice_supp a
  have hintL : Integrable (fun x : Fin N → E3 => ψ x * (fderiv ℝ η x (dir i a) : ℂ)) volume :=
    (hψ.continuous.mul (Complex.continuous_ofReal.comp
      (((hη.fderiv_right (m := 0) (by norm_num)).continuous).clm_apply continuous_const))).integrable_of_hasCompactSupport
      (hψsupp.mul_right)
  have hintR : Integrable (fun x : Fin N → E3 => fderiv ℝ ψ x (dir i a) * (η x : ℂ)) volume :=
    ((((hψ.fderiv_right (m := 0) (by norm_num)).continuous).clm_apply continuous_const).mul
      (Complex.continuous_ofReal.comp hη.continuous)).integrable_of_hasCompactSupport
      ((hψsupp.fderiv_apply ℝ (dir i a)).mul_right)
  have hintLR : Integrable (fun x : Fin N → E3 => ψ x * (fderiv ℝ η x (dir i a) : ℂ) +
      fderiv ℝ ψ x (dir i a) * (η x : ℂ)) volume := hintL.add hintR
  have hadd_zero : ∫ x : Fin N → E3, (ψ x * (fderiv ℝ η x (dir i a) : ℂ) +
      fderiv ℝ ψ x (dir i a) * (η x : ℂ)) = 0 := by
    apply Complex.ext
    · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hintLR]
      have hrew : (fun x : Fin N → E3 => Complex.reCLM (ψ x * (fderiv ℝ η x (dir i a) : ℂ) +
          fderiv ℝ ψ x (dir i a) * (η x : ℂ))) =
          fun x => fderiv ℝ (fun z => (ψ z).re * η z) x (dir i a) := by
        ext x
        have h1 := Complex.reCLM.hasFDerivAt.comp x (hψ.differentiable (by norm_num) x).hasFDerivAt
        have h2 := (hη.differentiable (by norm_num) x).hasFDerivAt
        have h12 : HasFDerivAt (fun z => (ψ z).re * η z)
            ((ψ x).re • fderiv ℝ η x + η x • (Complex.reCLM.comp (fderiv ℝ ψ x))) x :=
          (h1.mul h2).congr_of_eventuallyEq (Eventually.of_forall fun z => rfl)
        rw [h12.fderiv]
        simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
          Complex.reCLM_apply, smul_eq_mul, Complex.add_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hrew, Complex.zero_re]
      exact hreal_ibp _ ((Complex.reCLM.contDiff.comp hψ).mul hη)
        (HasCompactSupport.of_support_subset_isCompact hηsupp.isCompact fun x hx =>
          subset_tsupport η fun h0 => (Function.mem_support.mp hx) (by simp [h0]))
    · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hintLR]
      have hrew : (fun x : Fin N → E3 => Complex.imCLM (ψ x * (fderiv ℝ η x (dir i a) : ℂ) +
          fderiv ℝ ψ x (dir i a) * (η x : ℂ))) =
          fun x => fderiv ℝ (fun z => (ψ z).im * η z) x (dir i a) := by
        ext x
        have h1 := Complex.imCLM.hasFDerivAt.comp x (hψ.differentiable (by norm_num) x).hasFDerivAt
        have h2 := (hη.differentiable (by norm_num) x).hasFDerivAt
        have h12 : HasFDerivAt (fun z => (ψ z).im * η z)
            ((ψ x).im • fderiv ℝ η x + η x • (Complex.imCLM.comp (fderiv ℝ ψ x))) x :=
          (h1.mul h2).congr_of_eventuallyEq (Eventually.of_forall fun z => rfl)
        rw [h12.fderiv]
        simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
          Complex.imCLM_apply, smul_eq_mul, Complex.add_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hrew, Complex.zero_im]
      exact hreal_ibp _ ((Complex.imCLM.contDiff.comp hψ).mul hη)
        (HasCompactSupport.of_support_subset_isCompact hηsupp.isCompact fun x hx =>
          subset_tsupport η fun h0 => (Function.mem_support.mp hx) (by simp [h0]))
  rw [integral_add hintL hintR] at hadd_zero
  exact eq_neg_of_add_eq_zero_left hadd_zero

private lemma continuous_smulRight_e3 :
    Continuous (fun p : (E3 →L[ℝ] ℝ) × E3 => p.1.smulRight p.2) := by
  have hb : IsBoundedBilinearMap ℝ (fun p : (E3 →L[ℝ] ℝ) × E3 => p.1.smulRight p.2) :=
    { add_left := fun f g c => by apply ContinuousLinearMap.ext; intro v; simp [add_smul]
      smul_left := fun r f c => by apply ContinuousLinearMap.ext; intro v; simp [smul_smul]
      add_right := fun f c d => by apply ContinuousLinearMap.ext; intro v; simp [smul_add]
      smul_right := fun r f c => by apply ContinuousLinearMap.ext; intro v; simp [smul_smul]; ring_nf
      bound := ⟨1, zero_lt_one, fun f c => by
        rw [one_mul]
        apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
        intro v
        simp only [ContinuousLinearMap.smulRight_apply, norm_smul]
        calc ‖f v‖ * ‖c‖ ≤ (‖f‖ * ‖v‖) * ‖c‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm f v) (norm_nonneg c)
          _ = ‖f‖ * ‖c‖ * ‖v‖ := by ring⟩ }
  exact hb.continuous

private lemma phi1_contDiff {R ε : ℝ} (t : ℝ) (hR : 0 < R) (hε : 0 < ε) :
    ContDiff ℝ 1 (phi1 R ε t) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun y => (phi1_hasFDerivAt t hR hε y).differentiableAt, ?_⟩
  have hfd : fderiv ℝ (phi1 R ε t) = dphi1 R ε t := by
    ext y u; rw [(phi1_hasFDerivAt t hR hε y).fderiv]
  rw [hfd]
  have ha_cont : Continuous (alpha1 R ε t) := continuous_const.add (continuous_const.mul (hFn_continuous hR hε))
  have hb_cont : Continuous (beta1 R ε t) := continuous_const.mul (hGradCoeff_continuous hR hε)
  have hrank1 : Continuous (fun y : E3 => (innerSL ℝ y).smulRight y) :=
    continuous_smulRight_e3.comp ((innerSL ℝ).continuous.prodMk continuous_id)
  exact (ha_cont.smul continuous_const).add (hb_cont.smul hrank1)

private lemma phi1Inv_contDiff {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε) (ht : |t| ≤ 1 / (8 * R)) :
    ContDiff ℝ 1 (phi1Inv R ε t) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun z => (phi1Inv_hasFDerivAt hR hε ht z).differentiableAt, ?_⟩
  have hfd : fderiv ℝ (phi1Inv R ε t) = fun z => dphi1Inv R ε t (phi1Inv R ε t z) := by
    ext z u; rw [(phi1Inv_hasFDerivAt hR hε ht z).fderiv]
  rw [hfd]
  have hh_cont : Continuous (hFn R ε) := hFn_continuous hR hε
  have ha_cont : Continuous (alpha1 R ε t) := continuous_const.add (continuous_const.mul hh_cont)
  have hgc_cont : Continuous (hGradCoeff R ε) := hGradCoeff_continuous hR hε
  have hb_cont : Continuous (beta1 R ε t) := continuous_const.mul hgc_cont
  have hd_cont : Continuous (dphi1Inv R ε t) := by
    unfold dphi1Inv
    have ha_ne : ∀ y : E3, alpha1 R ε t y ≠ 0 := fun y => by linarith [(alpha1_bounds hR hε ht y).1]
    have hab_ne : ∀ y : E3, alpha1 R ε t y * (alpha1 R ε t y + beta1 R ε t y * ‖y‖ ^ 2) ≠ 0 := fun y => by
      have h1 := (alpha1_bounds hR hε ht y).1
      have h2 := (alpha1_add_beta1_bounds hR hε ht y).1
      positivity
    have hrank1 : Continuous (fun y : E3 => (innerSL ℝ y).smulRight y) :=
      continuous_smulRight_e3.comp ((innerSL ℝ).continuous.prodMk continuous_id)
    exact ((ha_cont.inv₀ ha_ne).smul continuous_const).sub
      ((hb_cont.div (ha_cont.mul (ha_cont.add (hb_cont.mul (continuous_norm.pow 2)))) hab_ne).smul hrank1)
  exact hd_cont.comp (phi1Inv_continuous hR hε ht)

private lemma jac1_contDiff {R ε : ℝ} (t : ℝ) (hR : 0 < R) (hε : 0 < ε) :
    ContDiff ℝ 1 (jac1 R ε t) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun y => (jac1_hasFDerivAt hR hε y).differentiableAt, ?_⟩
  have hfd : fderiv ℝ (jac1 R ε t) = fun y => (t * jacGradCoeff R ε t y) • innerSL ℝ y := by
    ext y u; rw [(jac1_hasFDerivAt hR hε y).fderiv]
  rw [hfd]
  have hh_cont : Continuous (hFn R ε) := hFn_continuous hR hε
  have ha_cont : Continuous (alpha1 R ε t) := continuous_const.add (continuous_const.mul hh_cont)
  have hgc_cont : Continuous (hGradCoeff R ε) := hGradCoeff_continuous hR hε
  have hgc2_cont : Continuous (hGrad2Coeff R ε) := hGrad2Coeff_continuous hR hε
  have hb_cont : Continuous (beta1 R ε t) := continuous_const.mul hgc_cont
  have hjg_cont : Continuous (jacGradCoeff R ε t) := by
    unfold jacGradCoeff
    exact (((continuous_const.mul ha_cont).mul (ha_cont.add (hb_cont.mul (continuous_norm.pow 2)))).mul hgc_cont).add
      ((ha_cont.pow 2).mul ((continuous_const.mul hgc_cont).add (hgc2_cont.mul (continuous_norm.pow 2))))
  exact (continuous_const.mul hjg_cont).smul (innerSL ℝ).continuous

private lemma JN_contDiff {N : ℕ} {R ε : ℝ} (t : ℝ) (hR : 0 < R) (hε : 0 < ε) :
    ContDiff ℝ 1 (JN (N := N) R ε t) := by
  unfold JN
  refine Finset.induction_on (Finset.univ : Finset (Fin N)) ?_ ?_
  · simp [contDiff_const]
  · intro a s has ih
    simp_rw [Finset.prod_insert has]
    exact ((jac1_contDiff t hR hε).comp (contDiff_apply ℝ E3 a)).mul ih

private lemma PhiN_contDiff {N : ℕ} {R ε : ℝ} (t : ℝ) (hR : 0 < R) (hε : 0 < ε) :
    ContDiff ℝ 1 (PhiN (N := N) R ε t) :=
  contDiff_pi.mpr fun i => (phi1_contDiff t hR hε).comp (contDiff_apply ℝ E3 i)

private lemma PhiNInv_contDiff {N : ℕ} {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε) (ht : |t| ≤ 1 / (8 * R)) :
    ContDiff ℝ 1 (PhiNInv (N := N) R ε t) :=
  contDiff_pi.mpr fun i => (phi1Inv_contDiff hR hε ht).comp (contDiff_apply ℝ E3 i)

private lemma JN_fderiv_dir {N : ℕ} {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε) (ht : |t| ≤ 1 / (8 * R))
    (x : Fin N → E3) (i : Fin N) (a : Fin 3) :
    fderiv ℝ (JN R ε t) x (dir i a) =
      t * (jacGradCoeff R ε t (x i) / jac1 R ε t (x i)) * (x i) a * JN R ε t x := by
  have hprod : JN R ε t = fun z => jac1 R ε t (z i) * ∏ j ∈ Finset.univ.erase i, jac1 R ε t (z j) := by
    ext z; exact (Finset.mul_prod_erase Finset.univ (fun j => jac1 R ε t (z j)) (Finset.mem_univ i)).symm
  have h1 : HasFDerivAt (fun z : Fin N → E3 => jac1 R ε t (z i))
      (((t * jacGradCoeff R ε t (x i)) • (innerSL ℝ) (x i)).comp (ContinuousLinearMap.proj i)) x := by
    simpa [Function.comp_def] using
      (jac1_hasFDerivAt (t := t) hR hε (x i)).comp x (hasFDerivAt_apply (𝕜 := ℝ) i x)
  have h2_diff : DifferentiableAt ℝ (fun z : Fin N → E3 => ∏ j ∈ Finset.univ.erase i, jac1 R ε t (z j)) x := by
    have hgen : ∀ s : Finset (Fin N),
        DifferentiableAt ℝ (fun z : Fin N → E3 => ∏ j ∈ s, jac1 R ε t (z j)) x := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp only [Finset.prod_empty]; exact differentiableAt_const 1
      | cons j s hjs ih =>
        simp only [Finset.prod_cons]
        have hj : DifferentiableAt ℝ (fun z : Fin N → E3 => jac1 R ε t (z j)) x := by
          simpa [Function.comp_def] using
            ((jac1_hasFDerivAt (t := t) hR hε (x j)).comp x (hasFDerivAt_apply (𝕜 := ℝ) j x)).differentiableAt
        exact hj.mul ih
    exact hgen (Finset.univ.erase i)
  have h2_dir : fderiv ℝ (fun z : Fin N → E3 => ∏ j ∈ Finset.univ.erase i, jac1 R ε t (z j)) x (dir i a) = 0 := by
    have hconst : (fun s : ℝ => ∏ j ∈ Finset.univ.erase i, jac1 R ε t ((x + s • dir i a) j)) =
        fun _ => ∏ j ∈ Finset.univ.erase i, jac1 R ε t (x j) := by
      ext s
      refine Finset.prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [dir, Pi.single_eq_of_ne hji]
    have hcomp : HasDerivAt (fun s : ℝ => ∏ j ∈ Finset.univ.erase i, jac1 R ε t ((x + s • dir i a) j))
        (fderiv ℝ (fun z : Fin N → E3 => ∏ j ∈ Finset.univ.erase i, jac1 R ε t (z j)) x (dir i a)) 0 := by
      have hl : HasDerivAt (fun s : ℝ => x + s • dir i a) (dir i a) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (dir i a)).const_add x
      have h2_at : HasFDerivAt (fun z : Fin N → E3 => ∏ j ∈ Finset.univ.erase i, jac1 R ε t (z j))
          (fderiv ℝ (fun z : Fin N → E3 => ∏ j ∈ Finset.univ.erase i, jac1 R ε t (z j)) x) (x + (0 : ℝ) • dir i a) := by
        simpa using h2_diff.hasFDerivAt
      exact h2_at.comp_hasDerivAt 0 hl
    rw [hconst] at hcomp
    exact hcomp.unique (hasDerivAt_const 0 _)
  have hmul : HasFDerivAt (JN R ε t)
      (jac1 R ε t (x i) • fderiv ℝ (fun z : Fin N → E3 => ∏ j ∈ Finset.univ.erase i, jac1 R ε t (z j)) x +
        (∏ j ∈ Finset.univ.erase i, jac1 R ε t (x j)) •
          (((t * jacGradCoeff R ε t (x i)) • (innerSL ℝ) (x i)).comp (ContinuousLinearMap.proj i))) x := by
    rw [hprod]
    exact h1.mul h2_diff.hasFDerivAt
  rw [hmul.fderiv]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, h2_dir, mul_zero, zero_add, innerSL_apply_apply]
  have hdir_i : dir (N := N) i a i = EuclideanSpace.single a (1 : ℝ) := by simp [dir]
  have hin : inner ℝ (x i) (EuclideanSpace.single a (1 : ℝ)) = (x i) a := by
    rw [EuclideanSpace.inner_single_right, one_mul]; simp
  rw [hdir_i, hin]
  have hfac : JN R ε t x = jac1 R ε t (x i) * ∏ j ∈ Finset.univ.erase i, jac1 R ε t (x j) :=
    (Finset.mul_prod_erase Finset.univ (fun j => jac1 R ε t (x j)) (Finset.mem_univ i)).symm
  have hjne : jac1 R ε t (x i) ≠ 0 := by linarith [(jac1_bounds hR hε ht (x i)).1]
  rw [hfac]
  field_simp [hjne]

private lemma Ut_fderiv_cc1 {N : ℕ} {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε) (ht : |t| ≤ 1 / (8 * R))
    {φ : (Fin N → E3) → ℂ} (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ) :
    ContDiff ℝ 1 (Ut R ε t φ) ∧ HasCompactSupport (Ut R ε t φ) ∧
      ∀ (i : Fin N) (a : Fin 3) (x : Fin N → E3),
        fderiv ℝ (Ut R ε t φ) x (dir i a) =
          UtGrad R ε t φ (fun j b z => fderiv ℝ φ z (dir j b)) i a x := by
  have hsq_cd : ContDiff ℝ 1 (fun x : Fin N → E3 => Real.sqrt (JN R ε t x)) :=
    (JN_contDiff t hR hε).sqrt fun x => (JN_pos hR hε ht x).ne'
  have hUt_cd : ContDiff ℝ 1 (Ut R ε t φ) :=
    (Complex.ofRealCLM.contDiff.comp hsq_cd).mul (hφ.comp (PhiN_contDiff t hR hε))
  have hUt_supp : HasCompactSupport (Ut R ε t φ) := by
    obtain ⟨M, hM⟩ := hsupp.isCompact.isBounded.subset_ball (0 : Fin N → E3)
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin N → E3) ((4 / 3 : ℝ) * max M 0))
    intro x hx
    rw [Function.mem_support] at hx
    have hφne : φ (PhiN R ε t x) ≠ 0 := fun h0 => hx (by simp [Ut, h0])
    have hlt : ‖PhiN R ε t x‖ < M := by simpa [Metric.mem_ball, dist_zero_right] using hM (subset_tsupport φ hφne)
    have hge := PhiN_norm_ge hR hε ht x
    have hMle : M ≤ max M 0 := le_max_left M 0
    simp only [Metric.mem_closedBall, dist_zero_right]
    linarith
  refine ⟨hUt_cd, hUt_supp, fun i a x => ?_⟩
  have hJN_fd := (JN_contDiff t hR hε).differentiable (by norm_num) x |>.hasFDerivAt
  have hsq_fd := hJN_fd.sqrt (JN_pos hR hε ht x).ne'
  have hsqC_fd := Complex.ofRealCLM.hasFDerivAt.comp x hsq_fd
  have hPhi_fd : HasFDerivAt (PhiN R ε t)
      (ContinuousLinearMap.pi fun j => (dphi1 R ε t (x j)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => E3) j)) x :=
    hasFDerivAt_pi.mpr fun j => (phi1_hasFDerivAt t hR hε (x j)).comp x
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => E3) j).hasFDerivAt
  have hφ_fd := (hφ.differentiable (by norm_num) (PhiN R ε t x)).hasFDerivAt.comp x hPhi_fd
  have hmul := hsqC_fd.mul hφ_fd
  change HasFDerivAt (Ut R ε t φ) _ x at hmul
  rw [hmul.fderiv]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, UtGrad, Ut]
  have hdir_img : (ContinuousLinearMap.pi fun j => (dphi1 R ε t (x j)).comp (ContinuousLinearMap.proj j)) (dir i a) =
      ∑ b : Fin 3, matM R ε t (x i) a b • dir i b := by
    ext j c
    simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply]
    rw [Finset.sum_apply, Fin.sum_univ_three]
    by_cases hji : j = i
    · subst hji
      have h1 : dir (N := N) j a j = EuclideanSpace.single a (1 : ℝ) := by simp [dir]
      rw [h1, dphi1_apply_single, Fin.sum_univ_three]
      simp [dir]
    · have h1 : dir (N := N) i a j = 0 := by simp [dir, Pi.single_eq_of_ne hji]
      rw [h1, map_zero]
      simp [dir, Pi.single_eq_of_ne hji]
  rw [hdir_img, map_sum]
  simp_rw [map_smul, Complex.real_smul]
  rw [Finset.mul_sum]
  have hterm1 : φ (PhiN R ε t x) *
      (((1 / (2 * Real.sqrt (JN R ε t x)) * fderiv ℝ (JN R ε t) x (dir i a) : ℝ) : ℂ)) =
      (((t / 2) * (jacGradCoeff R ε t (x i) / jac1 R ε t (x i)) * (x i) a : ℝ) : ℂ) *
        (((Real.sqrt (JN R ε t x) : ℝ) : ℂ) * φ (PhiN R ε t x)) := by
    rw [JN_fderiv_dir hR hε ht x i a]
    have hsq_ne : Real.sqrt (JN R ε t x) ≠ 0 := (Real.sqrt_pos.mpr (JN_pos hR hε ht x)).ne'
    have hsq_eq : 1 / (2 * Real.sqrt (JN R ε t x)) *
        (t * (jacGradCoeff R ε t (x i) / jac1 R ε t (x i)) * (x i) a * JN R ε t x) =
        ((t / 2) * (jacGradCoeff R ε t (x i) / jac1 R ε t (x i)) * (x i) a) * Real.sqrt (JN R ε t x) := by
      calc 1 / (2 * Real.sqrt (JN R ε t x)) *
            (t * (jacGradCoeff R ε t (x i) / jac1 R ε t (x i)) * (x i) a * JN R ε t x)
          = 1 / (2 * Real.sqrt (JN R ε t x)) *
            (t * (jacGradCoeff R ε t (x i) / jac1 R ε t (x i)) * (x i) a *
              (Real.sqrt (JN R ε t x) * Real.sqrt (JN R ε t x))) := by
            rw [Real.mul_self_sqrt (JN_pos hR hε ht x).le]
        _ = _ := by field_simp [hsq_ne]
    rw [hsq_eq, Complex.ofReal_mul]; ring
  have hterm2 : ∑ b : Fin 3, ((Real.sqrt (JN R ε t x) : ℝ) : ℂ) *
      ((matM R ε t (x i) a b : ℂ) * fderiv ℝ φ (PhiN R ε t x) (dir i b)) =
      ∑ b : Fin 3, ((matM R ε t (x i) a b : ℝ) : ℂ) *
        (((Real.sqrt (JN R ε t x) : ℝ) : ℂ) * fderiv ℝ φ (PhiN R ε t x) (dir i b)) :=
    Finset.sum_congr rfl fun b _ => by ring
  rw [add_comm]
  exact congrArg₂ HAdd.hAdd hterm1 hterm2

private lemma Vt_fderiv_cc1 {N : ℕ} {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε) (ht : |t| ≤ 1 / (8 * R))
    {φ : (Fin N → E3) → ℂ} (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ) :
    ContDiff ℝ 1 (Vt R ε t φ) ∧ HasCompactSupport (Vt R ε t φ) ∧
      ∀ (i : Fin N) (a : Fin 3) (y : Fin N → E3),
        fderiv ℝ (Vt R ε t φ) y (dir i a) =
          VtGrad R ε t φ (fun j b z => fderiv ℝ φ z (dir j b)) i a y := by
  have hJInv_cd : ContDiff ℝ 1 (fun y : Fin N → E3 => JN R ε t (PhiNInv R ε t y)) :=
    (JN_contDiff t hR hε).comp (PhiNInv_contDiff hR hε ht)
  have hsq_cd : ContDiff ℝ 1 (fun y : Fin N → E3 => (Real.sqrt (JN R ε t (PhiNInv R ε t y)))⁻¹) :=
    (hJInv_cd.sqrt fun y => (JN_pos hR hε ht _).ne').inv fun y =>
      (Real.sqrt_pos.mpr (JN_pos hR hε ht _)).ne'
  have hVt_cd : ContDiff ℝ 1 (Vt R ε t φ) :=
    (Complex.ofRealCLM.contDiff.comp hsq_cd).mul (hφ.comp (PhiNInv_contDiff hR hε ht))
  have hVt_supp : HasCompactSupport (Vt R ε t φ) := by
    obtain ⟨M, hM⟩ := hsupp.isCompact.isBounded.subset_ball (0 : Fin N → E3)
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin N → E3) ((5 / 4 : ℝ) * max M 0))
    intro y hy
    rw [Function.mem_support] at hy
    have hφne : φ (PhiNInv R ε t y) ≠ 0 := fun h0 => hy (by simp [Vt, h0])
    have hlt : ‖PhiNInv R ε t y‖ < M := by simpa [Metric.mem_ball, dist_zero_right] using hM (subset_tsupport φ hφne)
    have hge := PhiNInv_norm_ge hR hε ht y
    have hMle : M ≤ max M 0 := le_max_left M 0
    simp only [Metric.mem_closedBall, dist_zero_right]
    linarith
  refine ⟨hVt_cd, hVt_supp, fun i a y => ?_⟩
  set z := PhiNInv R ε t y
  have hPhiInv_fd : HasFDerivAt (PhiNInv R ε t)
      (ContinuousLinearMap.pi fun j => (dphi1Inv R ε t (z j)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => E3) j)) y :=
    hasFDerivAt_pi.mpr fun j => (phi1Inv_hasFDerivAt hR hε ht (y j)).comp y
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => E3) j).hasFDerivAt
  have hJN_fd := ((JN_contDiff t hR hε).differentiable (by norm_num) z).hasFDerivAt.comp y hPhiInv_fd
  have hsq_fd := hJN_fd.sqrt (JN_pos hR hε ht z).ne'
  have hinv_fd := (hasDerivAt_inv (Real.sqrt_pos.mpr (JN_pos hR hε ht z)).ne').comp_hasFDerivAt y hsq_fd
  have hinvC_fd := Complex.ofRealCLM.hasFDerivAt.comp y hinv_fd
  have hφ_fd := (hφ.differentiable (by norm_num) z).hasFDerivAt.comp y hPhiInv_fd
  have hmul := hinvC_fd.mul hφ_fd
  change HasFDerivAt (Vt R ε t φ) _ y at hmul
  rw [hmul.fderiv]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, VtGrad, Vt]
  have hdir_img : (ContinuousLinearMap.pi fun j => (dphi1Inv R ε t (z j)).comp (ContinuousLinearMap.proj j)) (dir i a) =
      ∑ b : Fin 3, matMInv R ε t (z i) a b • dir i b := by
    ext j c
    simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply]
    rw [Finset.sum_apply, Fin.sum_univ_three]
    by_cases hji : j = i
    · subst hji
      have h1 : dir (N := N) j a j = EuclideanSpace.single a (1 : ℝ) := by simp [dir]
      rw [h1, dphi1Inv_apply_single, Fin.sum_univ_three]
      simp [dir]
    · have h1 : dir (N := N) i a j = 0 := by simp [dir, Pi.single_eq_of_ne hji]
      rw [h1, map_zero]
      simp [dir, Pi.single_eq_of_ne hji]
  rw [hdir_img, map_sum, map_sum]
  simp_rw [map_smul, Complex.real_smul, smul_eq_mul]
  rw [Finset.mul_sum]
  have hterm1 : φ z * ((-(Real.sqrt (JN R ε t z) ^ 2)⁻¹ *
      (1 / (2 * Real.sqrt (JN R ε t z)) *
        ∑ b : Fin 3, matMInv R ε t (z i) a b * fderiv ℝ (JN R ε t) z (dir i b)) : ℝ) : ℂ) =
      -(((t / 2) * (∑ b : Fin 3, matMInv R ε t (z i) a b *
          (jacGradCoeff R ε t (z i) / jac1 R ε t (z i)) * (z i) b) : ℝ) : ℂ) *
        ((((Real.sqrt (JN R ε t z))⁻¹ : ℝ) : ℂ) * φ z) := by
    have hsum_jn : ∑ b : Fin 3, matMInv R ε t (z i) a b * fderiv ℝ (JN R ε t) z (dir i b) =
        t * JN R ε t z * ∑ b : Fin 3, matMInv R ε t (z i) a b *
          (jacGradCoeff R ε t (z i) / jac1 R ε t (z i)) * (z i) b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [JN_fderiv_dir hR hε ht z i b]; ring
    rw [hsum_jn]
    have hsq_ne : Real.sqrt (JN R ε t z) ≠ 0 := (Real.sqrt_pos.mpr (JN_pos hR hε ht z)).ne'
    have hsq2 : (Real.sqrt (JN R ε t z)) ^ 2 = JN R ε t z := Real.sq_sqrt (JN_pos hR hε ht z).le
    set S := ∑ b : Fin 3, matMInv R ε t (z i) a b *
      (jacGradCoeff R ε t (z i) / jac1 R ε t (z i)) * (z i) b
    have hreq : -(Real.sqrt (JN R ε t z) ^ 2)⁻¹ *
        (1 / (2 * Real.sqrt (JN R ε t z)) * (t * JN R ε t z * S)) =
        -((t / 2) * S) * (Real.sqrt (JN R ε t z))⁻¹ := by
      calc -(Real.sqrt (JN R ε t z) ^ 2)⁻¹ * (1 / (2 * Real.sqrt (JN R ε t z)) * (t * JN R ε t z * S))
          = -(JN R ε t z)⁻¹ * (1 / (2 * Real.sqrt (JN R ε t z)) * (t * JN R ε t z * S)) := by rw [hsq2]
        _ = -((t / 2) * S) * (Real.sqrt (JN R ε t z))⁻¹ := by
            field_simp [hsq_ne, (JN_pos hR hε ht z).ne']
    rw [hreq, Complex.ofReal_mul, Complex.ofReal_neg]; ring
  have hterm2 : ∑ b : Fin 3, ((((Real.sqrt (JN R ε t z))⁻¹ : ℝ) : ℂ) *
      ((matMInv R ε t (z i) a b : ℂ) * fderiv ℝ φ z (dir i b))) =
      ∑ b : Fin 3, ((matMInv R ε t (z i) a b : ℝ) : ℂ) *
        ((((Real.sqrt (JN R ε t z))⁻¹ : ℝ) : ℂ) * fderiv ℝ φ z (dir i b)) :=
    Finset.sum_congr rfl fun b _ => by ring
  rw [add_comm]
  exact congrArg₂ HAdd.hAdd hterm1 hterm2

private lemma matM_bound {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε) (ht : |t| ≤ 1 / (8 * R))
    (y : E3) (a b : Fin 3) : |matM R ε t y a b| ≤ 2 := by
  unfold matM
  refine (abs_add_le _ _).trans ?_
  have ha := alpha1_bounds hR hε ht y
  have h1 : |if a = b then alpha1 R ε t y else 0| ≤ 9 / 8 := by
    split_ifs
    · rw [abs_of_pos (by linarith)]; linarith
    · norm_num
  have h2 : |beta1 R ε t y * (y a * y b)| ≤ 1 / 32 := by
    unfold beta1
    rw [mul_assoc, abs_mul, abs_mul, abs_of_nonneg (hGradCoeff_nonneg R hε y), abs_mul]
    have hyab : |y a| * |y b| ≤ ‖y‖ ^ 2 := by
      calc |y a| * |y b| ≤ ‖y‖ * ‖y‖ := mul_le_mul (abs_coord_le_norm y a) (abs_coord_le_norm y b) (abs_nonneg _) (norm_nonneg _)
        _ = ‖y‖ ^ 2 := by ring
    have hgc : hGradCoeff R ε y * (|y a| * |y b|) ≤ R / 4 :=
      (mul_le_mul_of_nonneg_left hyab (hGradCoeff_nonneg R hε y)).trans (hGradCoeff_mul_norm_sq_le hR hε y)
    have hprod : |t| * (hGradCoeff R ε y * (|y a| * |y b|)) ≤ (1 / (8 * R)) * (R / 4) :=
      mul_le_mul ht hgc (by positivity [hGradCoeff_nonneg R hε y]) (by positivity)
    have heq : (1 / (8 * R)) * (R / 4) = 1 / 32 := by field_simp [hR.ne']; ring
    linarith
  linarith

private lemma matMInv_bound {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε) (ht : |t| ≤ 1 / (8 * R))
    (y : E3) (a b : Fin 3) : |matMInv R ε t y a b| ≤ 2 := by
  have h1 := matMInv_sub_id_bound hR hε ht y a b
  have h2 : |if a = b then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
  have h3 : 2 * R * |t| ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 2 * R)
    have heq : 2 * R * (1 / (8 * R)) = 1 / 4 := by field_simp [hR.ne']; ring
    linarith
  have htri := abs_add_le (matMInv R ε t y a b - (if a = b then 1 else 0)) (if a = b then 1 else 0)
  rw [sub_add_cancel] at htri
  linarith

private lemma jacGrad_div_jac1_mul_bound {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (ht : |t| ≤ 1 / (8 * R)) (y : E3) (a : Fin 3) :
    |jacGradCoeff R ε t y / jac1 R ε t y * y a| ≤ 40 := by
  have h1 := jacGrad_div_jac1_sub_divV_bound hR hε ht y a
  have h2 := divVGradCoeff_mul_bound hR hε y a
  have h3 : 200 * R * |t| ≤ 25 := by
    have := mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 200 * R)
    have heq : 200 * R * (1 / (8 * R)) = 25 := by field_simp [hR.ne']; ring
    linarith
  have heq : jacGradCoeff R ε t y / jac1 R ε t y * y a =
      (jacGradCoeff R ε t y / jac1 R ε t y - divVGradCoeff R ε y) * y a + divVGradCoeff R ε y * y a := by ring
  rw [heq]
  exact (abs_add_le _ _).trans (by linarith)

private lemma UtGrad_memLp {N : ℕ} {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε) (ht : |t| ≤ 1 / (8 * R))
    {u : (Fin N → E3) → ℂ} {h : Fin N → Fin 3 → (Fin N → E3) → ℂ}
    (hu : MemLp u 2) (hh : ∀ i a, MemLp (h i a) 2) (i : Fin N) (a : Fin 3) :
    MemLp (UtGrad R ε t u h i a) 2 := by
  have hmul : ∀ {c : (Fin N → E3) → ℝ} {v : (Fin N → E3) → ℂ} {M : ℝ},
      Continuous c → (∀ x, |c x| ≤ M) → 0 ≤ M → MemLp v 2 → MemLp (fun x => (c x : ℂ) * v x) 2 := by
    intro c v M hc hM hM0 hv
    refine (memLp_two_iff_integrable_sq_norm
      ((Complex.continuous_ofReal.comp hc).aestronglyMeasurable.mul hv.aestronglyMeasurable)).mpr ?_
    refine Integrable.mono' (hv.norm.integrable_sq.const_mul (M ^ 2))
      (((Complex.continuous_ofReal.comp hc).aestronglyMeasurable.mul hv.aestronglyMeasurable).norm.pow 2)
      (Eventually.of_forall fun x => ?_)
    change ‖‖(c x : ℂ) * v x‖ ^ 2‖ ≤ M ^ 2 * ‖v x‖ ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hM x) 2) (sq_nonneg _)
  have hh_cont : Continuous (hFn R ε) := hFn_continuous hR hε
  have ha_cont : Continuous (alpha1 R ε t) := continuous_const.add (continuous_const.mul hh_cont)
  have hgc_cont : Continuous (hGradCoeff R ε) := hGradCoeff_continuous hR hε
  have hgc2_cont : Continuous (hGrad2Coeff R ε) := hGrad2Coeff_continuous hR hε
  have hb_cont : Continuous (beta1 R ε t) := continuous_const.mul hgc_cont
  have hjg_cont : Continuous (jacGradCoeff R ε t) :=
    (((continuous_const.mul ha_cont).mul (ha_cont.add (hb_cont.mul (continuous_norm.pow 2)))).mul hgc_cont).add
      ((ha_cont.pow 2).mul ((continuous_const.mul hgc_cont).add (hgc2_cont.mul (continuous_norm.pow 2))))
  have hc1_cont : Continuous (fun x : Fin N → E3 =>
      (t / 2) * (jacGradCoeff R ε t (x i) / jac1 R ε t (x i)) * (x i) a) :=
    (continuous_const.mul ((hjg_cont.div (jac1_continuous hR hε)
      fun y => by linarith [(jac1_bounds hR hε ht y).1]).comp (continuous_apply i))).mul
      ((EuclideanSpace.proj a).continuous.comp (continuous_apply i))
  have hc1_bd : ∀ x : Fin N → E3,
      |(t / 2) * (jacGradCoeff R ε t (x i) / jac1 R ε t (x i)) * (x i) a| ≤ 20 * |t| := fun x => by
    rw [mul_assoc, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have := jacGrad_div_jac1_mul_bound hR hε ht (x i) a
    have hmul' : |t| / 2 * |jacGradCoeff R ε t (x i) / jac1 R ε t (x i) * (x i) a| ≤ |t| / 2 * 40 :=
      mul_le_mul_of_nonneg_left this (by positivity)
    linarith
  have hm1 : MemLp (fun x => (((t / 2) * (jacGradCoeff R ε t (x i) / jac1 R ε t (x i)) * (x i) a : ℝ) : ℂ) *
      Ut R ε t u x) 2 := hmul hc1_cont hc1_bd (by positivity) (Ut_memLp hR hε ht hu)
  have hm2 : ∀ b : Fin 3, MemLp (fun x => ((matM R ε t (x i) a b : ℝ) : ℂ) * Ut R ε t (h i b) x) 2 := fun b => by
    have hc_cont : Continuous (fun x : Fin N → E3 => matM R ε t (x i) a b) := by
      unfold matM
      have h1 : Continuous (fun y : E3 => if a = b then alpha1 R ε t y else 0) := by
        split_ifs
        · exact ha_cont
        · exact continuous_const
      exact (h1.add (hb_cont.mul ((EuclideanSpace.proj a).continuous.mul (EuclideanSpace.proj b).continuous))).comp
        (continuous_apply i)
    exact hmul hc_cont (fun x => matM_bound hR hε ht (x i) a b) (by norm_num) (Ut_memLp hR hε ht (hh i b))
  have hrew : UtGrad R ε t u h i a =
      (fun x => (((t / 2) * (jacGradCoeff R ε t (x i) / jac1 R ε t (x i)) * (x i) a : ℝ) : ℂ) * Ut R ε t u x) +
      ∑ b : Fin 3, fun x => ((matM R ε t (x i) a b : ℝ) : ℂ) * Ut R ε t (h i b) x := by
    ext x; simp [UtGrad, Finset.sum_apply]
  rw [hrew]
  exact hm1.add (memLp_finsetSum Finset.univ fun b _ => hm2 b)

private lemma VtGrad_memLp {N : ℕ} {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε) (ht : |t| ≤ 1 / (8 * R))
    {u : (Fin N → E3) → ℂ} {h : Fin N → Fin 3 → (Fin N → E3) → ℂ}
    (hu : MemLp u 2) (hh : ∀ i a, MemLp (h i a) 2) (i : Fin N) (a : Fin 3) :
    MemLp (VtGrad R ε t u h i a) 2 := by
  have hmul : ∀ {c : (Fin N → E3) → ℝ} {v : (Fin N → E3) → ℂ} {M : ℝ},
      Continuous c → (∀ x, |c x| ≤ M) → 0 ≤ M → MemLp v 2 → MemLp (fun x => (c x : ℂ) * v x) 2 := by
    intro c v M hc hM hM0 hv
    refine (memLp_two_iff_integrable_sq_norm
      ((Complex.continuous_ofReal.comp hc).aestronglyMeasurable.mul hv.aestronglyMeasurable)).mpr ?_
    refine Integrable.mono' (hv.norm.integrable_sq.const_mul (M ^ 2))
      (((Complex.continuous_ofReal.comp hc).aestronglyMeasurable.mul hv.aestronglyMeasurable).norm.pow 2)
      (Eventually.of_forall fun x => ?_)
    change ‖‖(c x : ℂ) * v x‖ ^ 2‖ ≤ M ^ 2 * ‖v x‖ ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hM x) 2) (sq_nonneg _)
  have hh_cont : Continuous (hFn R ε) := hFn_continuous hR hε
  have ha_cont : Continuous (alpha1 R ε t) := continuous_const.add (continuous_const.mul hh_cont)
  have hgc_cont : Continuous (hGradCoeff R ε) := hGradCoeff_continuous hR hε
  have hgc2_cont : Continuous (hGrad2Coeff R ε) := hGrad2Coeff_continuous hR hε
  have hb_cont : Continuous (beta1 R ε t) := continuous_const.mul hgc_cont
  have hjg_cont : Continuous (jacGradCoeff R ε t) :=
    (((continuous_const.mul ha_cont).mul (ha_cont.add (hb_cont.mul (continuous_norm.pow 2)))).mul hgc_cont).add
      ((ha_cont.pow 2).mul ((continuous_const.mul hgc_cont).add (hgc2_cont.mul (continuous_norm.pow 2))))
  have hmInv_cont : ∀ b : Fin 3, Continuous (fun y : E3 => matMInv R ε t y a b) := fun b => by
    unfold matMInv
    have ha_ne : ∀ y : E3, alpha1 R ε t y ≠ 0 := fun y => by linarith [(alpha1_bounds hR hε ht y).1]
    have hab_ne : ∀ y : E3, alpha1 R ε t y * (alpha1 R ε t y + beta1 R ε t y * ‖y‖ ^ 2) ≠ 0 := fun y => by
      have h1 := (alpha1_bounds hR hε ht y).1
      have h2 := (alpha1_add_beta1_bounds hR hε ht y).1
      positivity
    have h1 : Continuous (fun y : E3 => if a = b then (alpha1 R ε t y)⁻¹ else 0) := by
      split_ifs
      · exact ha_cont.inv₀ ha_ne
      · exact continuous_const
    exact h1.sub ((hb_cont.div (ha_cont.mul (ha_cont.add (hb_cont.mul (continuous_norm.pow 2)))) hab_ne).mul
      ((EuclideanSpace.proj a).continuous.mul (EuclideanSpace.proj b).continuous))
  have hzi_cont : Continuous (fun y : Fin N → E3 => PhiNInv R ε t y i) :=
    (continuous_apply i).comp (PhiNInv_continuous hR hε ht)
  have hc1_cont : Continuous (fun y : Fin N → E3 =>
      -((t / 2) * ∑ b : Fin 3, matMInv R ε t (PhiNInv R ε t y i) a b *
        (jacGradCoeff R ε t (PhiNInv R ε t y i) / jac1 R ε t (PhiNInv R ε t y i)) * (PhiNInv R ε t y i) b)) :=
    (continuous_const.mul (continuous_finsetSum Finset.univ fun b _ =>
      (((hmInv_cont b).comp hzi_cont).mul
        ((hjg_cont.div (jac1_continuous hR hε) fun z => by linarith [(jac1_bounds hR hε ht z).1]).comp hzi_cont)).mul
        ((EuclideanSpace.proj b).continuous.comp hzi_cont))).neg
  have hc1_bd : ∀ y : Fin N → E3,
      |-((t / 2) * ∑ b : Fin 3, matMInv R ε t (PhiNInv R ε t y i) a b *
        (jacGradCoeff R ε t (PhiNInv R ε t y i) / jac1 R ε t (PhiNInv R ε t y i)) * (PhiNInv R ε t y i) b)| ≤
      120 * |t| := fun y => by
    rw [abs_neg, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsum : |∑ b : Fin 3, matMInv R ε t (PhiNInv R ε t y i) a b *
        (jacGradCoeff R ε t (PhiNInv R ε t y i) / jac1 R ε t (PhiNInv R ε t y i)) * (PhiNInv R ε t y i) b| ≤ 240 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ b : Fin 3, |matMInv R ε t (PhiNInv R ε t y i) a b *
          (jacGradCoeff R ε t (PhiNInv R ε t y i) / jac1 R ε t (PhiNInv R ε t y i)) * (PhiNInv R ε t y i) b| ≤ 80 := fun b => by
        rw [mul_assoc, abs_mul]
        exact (mul_le_mul (matMInv_bound hR hε ht _ a b) (jacGrad_div_jac1_mul_bound hR hε ht _ b)
          (abs_nonneg _) (by norm_num)).trans (by norm_num)
      calc ∑ b : Fin 3, |matMInv R ε t (PhiNInv R ε t y i) a b *
              (jacGradCoeff R ε t (PhiNInv R ε t y i) / jac1 R ε t (PhiNInv R ε t y i)) * (PhiNInv R ε t y i) b|
          ≤ ∑ _b : Fin 3, (80 : ℝ) := Finset.sum_le_sum fun b _ => hterm b
        _ = 240 := by norm_num
    have hmul' : |t| / 2 * |∑ b : Fin 3, _| ≤ |t| / 2 * 240 := mul_le_mul_of_nonneg_left hsum (by positivity)
    linarith
  have hm1 : MemLp (fun y => ((-((t / 2) * ∑ b : Fin 3, matMInv R ε t (PhiNInv R ε t y i) a b *
      (jacGradCoeff R ε t (PhiNInv R ε t y i) / jac1 R ε t (PhiNInv R ε t y i)) * (PhiNInv R ε t y i) b) : ℝ) : ℂ) *
      Vt R ε t u y) 2 := hmul hc1_cont hc1_bd (by positivity) (Vt_memLp hR hε ht hu)
  have hm2 : ∀ b : Fin 3, MemLp (fun y => ((matMInv R ε t (PhiNInv R ε t y i) a b : ℝ) : ℂ) *
      Vt R ε t (h i b) y) 2 := fun b =>
    hmul ((hmInv_cont b).comp hzi_cont) (fun y => matMInv_bound hR hε ht _ a b) (by norm_num)
      (Vt_memLp hR hε ht (hh i b))
  have hrew : VtGrad R ε t u h i a =
      (fun y => ((-((t / 2) * ∑ b : Fin 3, matMInv R ε t (PhiNInv R ε t y i) a b *
        (jacGradCoeff R ε t (PhiNInv R ε t y i) / jac1 R ε t (PhiNInv R ε t y i)) * (PhiNInv R ε t y i) b) : ℝ) : ℂ) *
        Vt R ε t u y) +
      ∑ b : Fin 3, fun y => ((matMInv R ε t (PhiNInv R ε t y i) a b : ℝ) : ℂ) * Vt R ε t (h i b) y := by
    ext y
    simp only [VtGrad, Pi.add_apply, Finset.sum_apply, Complex.ofReal_neg]
  rw [hrew]
  exact hm1.add (memLp_finsetSum Finset.univ fun b _ => hm2 b)

private lemma Ut_weakGrad {N : ℕ} {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε) (ht : |t| ≤ 1 / (8 * R))
    {u : (Fin N → E3) → ℂ} {h : Fin N → Fin 3 → (Fin N → E3) → ℂ}
    (hu : MemLp u 2) (hh : ∀ i a, MemLp (h i a) 2)
    (hwg : ∀ η : (Fin N → E3) → ℝ, ContDiff ℝ 1 η → HasCompactSupport η → ∀ i a,
      ∫ x, u x * (fderiv ℝ η x (dir i a) : ℂ) = -∫ x, h i a x * (η x : ℂ))
    (η : (Fin N → E3) → ℝ) (hη : ContDiff ℝ 1 η) (hηsupp : HasCompactSupport η)
    (i : Fin N) (a : Fin 3) :
    ∫ x, Ut R ε t u x * (fderiv ℝ η x (dir i a) : ℂ) =
      -∫ x, UtGrad R ε t u h i a x * (η x : ℂ) := by
  have hex : ∀ k : ℕ, ∃ φ : (Fin N → E3) → ℂ,
      ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧
      (∫ x, ‖φ x - u x‖ ^ 2) < 1 / ((k : ℝ) + 1) ∧
      (∀ j b, (∫ x, ‖fderiv ℝ φ x (dir j b) - h j b x‖ ^ 2) < 1 / ((k : ℝ) + 1)) :=
    fun k => cc1_approx_h1 hu hh hwg (by positivity)
  choose φk hcd hsupp hφ_err hh_err using hex
  have hφk_mem : ∀ k, MemLp (φk k) 2 := fun k =>
    (memLp_two_iff_integrable_sq_norm (hcd k).continuous.aestronglyMeasurable).mpr
      (((hcd k).continuous.norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (hsupp k).isCompact fun x hx =>
          subset_tsupport (φk k) fun h0 => (Function.mem_support.mp hx) (by simp [h0])))
  have hd_mem : ∀ k j b, MemLp (fun x => fderiv ℝ (φk k) x (dir j b)) 2 := fun k j b =>
    (memLp_two_iff_integrable_sq_norm
      (((hcd k).fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const).aestronglyMeasurable).mpr
      ((((hcd k).fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const).norm.pow 2
        |>.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact ((hsupp k).fderiv_apply ℝ (dir j b)).isCompact fun x hx =>
          subset_tsupport (fun x => fderiv ℝ (φk k) x (dir j b)) fun h0 =>
            (Function.mem_support.mp hx) (by simp [h0])))
  have hη_mem : MemLp (fun x => (η x : ℂ)) 2 :=
    (memLp_two_iff_integrable_sq_norm (Complex.continuous_ofReal.comp hη.continuous).aestronglyMeasurable).mpr
      (((Complex.continuous_ofReal.comp hη.continuous).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hηsupp.isCompact fun x hx =>
          subset_tsupport η fun h0 => (Function.mem_support.mp hx) (by simp [h0])))
  have hdη_mem : MemLp (fun x => (fderiv ℝ η x (dir i a) : ℂ)) 2 :=
    (memLp_two_iff_integrable_sq_norm (Complex.continuous_ofReal.comp
      (((hη.fderiv_right (m := 0) (by norm_num)).continuous).clm_apply continuous_const)).aestronglyMeasurable).mpr
      (((Complex.continuous_ofReal.comp (((hη.fderiv_right (m := 0) (by norm_num)).continuous).clm_apply continuous_const)).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (hηsupp.fderiv_apply ℝ (dir i a)).isCompact fun x hx =>
          subset_tsupport (fun x => fderiv ℝ η x (dir i a)) fun h0 =>
            (Function.mem_support.mp hx) (by simp [h0])))
  have ht_Ut : Tendsto (fun k => ∫ x, ‖Ut R ε t (φk k) x - Ut R ε t u x‖ ^ 2) atTop (nhds 0) := by
    have hrew : ∀ k, ∫ x, ‖Ut R ε t (φk k) x - Ut R ε t u x‖ ^ 2 = ∫ x, ‖φk k x - u x‖ ^ 2 := fun k => by
      have hlin : ∀ x, Ut R ε t (φk k) x - Ut R ε t u x = Ut R ε t (fun z => φk k z - u z) x :=
        fun x => by unfold Ut; ring
      simp_rw [hlin]
      exact Ut_norm_sq hR hε ht (fun z => φk k z - u z)
    simp_rw [hrew]
    exact squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun k => (hφ_err k).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have ht_Utd : ∀ b : Fin 3,
      Tendsto (fun k => ∫ x, ‖Ut R ε t (fun z => fderiv ℝ (φk k) z (dir i b)) x -
        Ut R ε t (h i b) x‖ ^ 2) atTop (nhds 0) := fun b => by
    have hrew : ∀ k, ∫ x, ‖Ut R ε t (fun z => fderiv ℝ (φk k) z (dir i b)) x -
        Ut R ε t (h i b) x‖ ^ 2 = ∫ x, ‖fderiv ℝ (φk k) x (dir i b) - h i b x‖ ^ 2 := fun k => by
      have hlin : ∀ x, Ut R ε t (fun z => fderiv ℝ (φk k) z (dir i b)) x - Ut R ε t (h i b) x =
          Ut R ε t (fun z => fderiv ℝ (φk k) z (dir i b) - h i b z) x := fun x => by unfold Ut; ring
      simp_rw [hlin]
      exact Ut_norm_sq hR hε ht (fun z => fderiv ℝ (φk k) z (dir i b) - h i b z)
    simp_rw [hrew]
    exact squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun k => (hh_err k i b).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have ht_UtG : Tendsto (fun k => ∫ x, ‖UtGrad R ε t (φk k) (fun j b z => fderiv ℝ (φk k) z (dir j b)) i a x -
      UtGrad R ε t u h i a x‖ ^ 2) atTop (nhds 0) := by
    let C : ℝ := 4 * ((20 * |t|) ^ 2 + 4)
    have hle : ∀ k, ∫ x, ‖UtGrad R ε t (φk k) (fun j b z => fderiv ℝ (φk k) z (dir j b)) i a x -
        UtGrad R ε t u h i a x‖ ^ 2 ≤
        C * ((∫ x, ‖Ut R ε t (φk k) x - Ut R ε t u x‖ ^ 2) +
          ∑ b : Fin 3, ∫ x, ‖Ut R ε t (fun z => fderiv ℝ (φk k) z (dir i b)) x - Ut R ε t (h i b) x‖ ^ 2) := by
      intro k
      have hpt : ∀ x : Fin N → E3,
          ‖UtGrad R ε t (φk k) (fun j b z => fderiv ℝ (φk k) z (dir j b)) i a x -
            UtGrad R ε t u h i a x‖ ^ 2 ≤
          C * (‖Ut R ε t (φk k) x - Ut R ε t u x‖ ^ 2 +
            ∑ b : Fin 3, ‖Ut R ε t (fun z => fderiv ℝ (φk k) z (dir i b)) x - Ut R ε t (h i b) x‖ ^ 2) := by
        intro x
        set d0 := ‖Ut R ε t (φk k) x - Ut R ε t u x‖
        set db : Fin 3 → ℝ := fun b => ‖Ut R ε t (fun z => fderiv ℝ (φk k) z (dir i b)) x - Ut R ε t (h i b) x‖
        have hdiff : UtGrad R ε t (φk k) (fun j b z => fderiv ℝ (φk k) z (dir j b)) i a x -
            UtGrad R ε t u h i a x =
            (((t / 2) * (jacGradCoeff R ε t (x i) / jac1 R ε t (x i)) * (x i) a : ℝ) : ℂ) *
              (Ut R ε t (φk k) x - Ut R ε t u x) +
            ∑ b : Fin 3, ((matM R ε t (x i) a b : ℝ) : ℂ) *
              (Ut R ε t (fun z => fderiv ℝ (φk k) z (dir i b)) x - Ut R ε t (h i b) x) := by
          unfold UtGrad; rw [add_sub_add_comm, ← Finset.sum_sub_distrib]; simp_rw [← mul_sub]
        have htri : ‖UtGrad R ε t (φk k) (fun j b z => fderiv ℝ (φk k) z (dir j b)) i a x -
            UtGrad R ε t u h i a x‖ ≤ (20 * |t|) * d0 + ∑ b : Fin 3, 2 * db b := by
          rw [hdiff]
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hc1 : |(t / 2) * (jacGradCoeff R ε t (x i) / jac1 R ε t (x i)) * (x i) a| ≤ 20 * |t| := by
              rw [mul_assoc, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              have := jacGrad_div_jac1_mul_bound hR hε ht (x i) a
              have : |t| / 2 * |jacGradCoeff R ε t (x i) / jac1 R ε t (x i) * (x i) a| ≤ |t| / 2 * 40 :=
                mul_le_mul_of_nonneg_left this (by positivity)
              linarith
            exact mul_le_mul_of_nonneg_right hc1 (norm_nonneg _)
          · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (matM_bound hR hε ht (x i) a b) (norm_nonneg _)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        refine hsq.trans ?_
        rw [Fin.sum_univ_three, Fin.sum_univ_three]
        dsimp only [C]
        nlinarith [sq_nonneg (20 * |t| * d0 - 2 * db 0), sq_nonneg (20 * |t| * d0 - 2 * db 1),
          sq_nonneg (20 * |t| * d0 - 2 * db 2), sq_nonneg (2 * db 0 - 2 * db 1),
          sq_nonneg (2 * db 0 - 2 * db 2), sq_nonneg (2 * db 1 - 2 * db 2),
          sq_nonneg d0, sq_nonneg (db 0), sq_nonneg (db 1), sq_nonneg (db 2), sq_nonneg |t|]
      have hintL : Integrable (fun x => ‖UtGrad R ε t (φk k) (fun j b z => fderiv ℝ (φk k) z (dir j b)) i a x -
          UtGrad R ε t u h i a x‖ ^ 2) volume :=
        ((UtGrad_memLp hR hε ht (hφk_mem k) (hd_mem k) i a).sub
          (UtGrad_memLp hR hε ht hu hh i a)).norm.integrable_sq
      have hint0 : Integrable (fun x => ‖Ut R ε t (φk k) x - Ut R ε t u x‖ ^ 2) volume :=
        ((Ut_memLp hR hε ht (hφk_mem k)).sub (Ut_memLp hR hε ht hu)).norm.integrable_sq
      have hintb : ∀ b : Fin 3, Integrable (fun x =>
          ‖Ut R ε t (fun z => fderiv ℝ (φk k) z (dir i b)) x - Ut R ε t (h i b) x‖ ^ 2) volume := fun b =>
        ((Ut_memLp hR hε ht (hd_mem k i b)).sub (Ut_memLp hR hε ht (hh i b))).norm.integrable_sq
      have hintS : Integrable (fun x => ∑ b : Fin 3,
          ‖Ut R ε t (fun z => fderiv ℝ (φk k) z (dir i b)) x - Ut R ε t (h i b) x‖ ^ 2) volume :=
        integrable_finsetSum Finset.univ fun b _ => hintb b
      have hint0S : Integrable (fun x => ‖Ut R ε t (φk k) x - Ut R ε t u x‖ ^ 2 +
          ∑ b : Fin 3, ‖Ut R ε t (fun z => fderiv ℝ (φk k) z (dir i b)) x - Ut R ε t (h i b) x‖ ^ 2) volume :=
        hint0.add hintS
      have hm := integral_mono hintL (hint0S.const_mul C) hpt
      rw [integral_const_mul, integral_add hint0 hintS, integral_finsetSum Finset.univ fun b _ => hintb b] at hm
      exact hm
    refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) hle ?_
    simpa using (ht_Ut.add (tendsto_finsetSum Finset.univ fun b _ => ht_Utd b)).const_mul C
  have ht_L : Tendsto (fun k => ∫ x, Ut R ε t (φk k) x * (fderiv ℝ η x (dir i a) : ℂ)) atTop
      (nhds (∫ x, Ut R ε t u x * (fderiv ℝ η x (dir i a) : ℂ))) := by
    have hconj : ∀ v : (Fin N → E3) → ℂ, (fun x => v x * (fderiv ℝ η x (dir i a) : ℂ)) =
        fun x => star ((fderiv ℝ η x (dir i a) : ℂ)) * v x := fun v => by
      ext x; rw [Complex.star_def, Complex.conj_ofReal, mul_comm]
    have h1 := tendsto_integral_star_mul_both (fun _ => hdη_mem) hdη_mem
      (fun k => Ut_memLp hR hε ht (hφk_mem k)) (Ut_memLp hR hε ht hu)
      (by simp) ht_Ut
    simpa only [← hconj] using h1
  have ht_R : Tendsto (fun k => -∫ x, UtGrad R ε t (φk k) (fun j b z => fderiv ℝ (φk k) z (dir j b)) i a x * (η x : ℂ)) atTop
      (nhds (-∫ x, UtGrad R ε t u h i a x * (η x : ℂ))) := by
    have hconj : ∀ v : (Fin N → E3) → ℂ, (fun x => v x * (η x : ℂ)) =
        fun x => star ((η x : ℂ)) * v x := fun v => by
      ext x; rw [Complex.star_def, Complex.conj_ofReal, mul_comm]
    have h1 := tendsto_integral_star_mul_both (fun _ => hη_mem) hη_mem
      (fun k => UtGrad_memLp hR hε ht (hφk_mem k) (hd_mem k) i a) (UtGrad_memLp hR hε ht hu hh i a)
      (by simp) ht_UtG
    simpa only [← hconj] using h1.neg
  have hconst : ∀ k, ∫ x, Ut R ε t (φk k) x * (fderiv ℝ η x (dir i a) : ℂ) =
      -∫ x, UtGrad R ε t (φk k) (fun j b z => fderiv ℝ (φk k) z (dir j b)) i a x * (η x : ℂ) := fun k => by
    obtain ⟨hcd_u, hsupp_u, hfd_u⟩ := Ut_fderiv_cc1 hR hε ht (hcd k) (hsupp k)
    have hibp := cc1_weakGrad hcd_u hsupp_u hη hηsupp i a
    simpa only [hfd_u i a] using hibp
  exact tendsto_nhds_unique ht_L (ht_R.congr fun k => (hconst k).symm)

private lemma Vt_norm_sq {N : ℕ} {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε) (ht : |t| ≤ 1 / (8 * R))
    (u : (Fin N → E3) → ℂ) :
    ∫ y : Fin N → E3, ‖Vt R ε t u y‖ ^ 2 = ∫ x : Fin N → E3, ‖u x‖ ^ 2 := by
  rw [phiN_integral_cov hR hε ht (fun y => ‖Vt R ε t u y‖ ^ 2)]
  congr 1; ext x
  unfold Vt
  rw [PhiNInv_PhiN hR hε ht, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
    Real.sq_sqrt (JN_pos hR hε ht x).le, ← mul_assoc,
    mul_inv_cancel₀ (JN_pos hR hε ht x).ne', one_mul]

private lemma Vt_weakGrad {N : ℕ} {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε) (ht : |t| ≤ 1 / (8 * R))
    {u : (Fin N → E3) → ℂ} {h : Fin N → Fin 3 → (Fin N → E3) → ℂ}
    (hu : MemLp u 2) (hh : ∀ i a, MemLp (h i a) 2)
    (hwg : ∀ η : (Fin N → E3) → ℝ, ContDiff ℝ 1 η → HasCompactSupport η → ∀ i a,
      ∫ x, u x * (fderiv ℝ η x (dir i a) : ℂ) = -∫ x, h i a x * (η x : ℂ))
    (η : (Fin N → E3) → ℝ) (hη : ContDiff ℝ 1 η) (hηsupp : HasCompactSupport η)
    (i : Fin N) (a : Fin 3) :
    ∫ y, Vt R ε t u y * (fderiv ℝ η y (dir i a) : ℂ) =
      -∫ y, VtGrad R ε t u h i a y * (η y : ℂ) := by
  have hex : ∀ k : ℕ, ∃ φ : (Fin N → E3) → ℂ,
      ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧
      (∫ x, ‖φ x - u x‖ ^ 2) < 1 / ((k : ℝ) + 1) ∧
      (∀ j b, (∫ x, ‖fderiv ℝ φ x (dir j b) - h j b x‖ ^ 2) < 1 / ((k : ℝ) + 1)) :=
    fun k => cc1_approx_h1 hu hh hwg (by positivity)
  choose φk hcd hsupp hφ_err hh_err using hex
  have hφk_mem : ∀ k, MemLp (φk k) 2 := fun k =>
    (memLp_two_iff_integrable_sq_norm (hcd k).continuous.aestronglyMeasurable).mpr
      (((hcd k).continuous.norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (hsupp k).isCompact fun x hx =>
          subset_tsupport (φk k) fun h0 => (Function.mem_support.mp hx) (by simp [h0])))
  have hd_mem : ∀ k j b, MemLp (fun x => fderiv ℝ (φk k) x (dir j b)) 2 := fun k j b =>
    (memLp_two_iff_integrable_sq_norm
      (((hcd k).fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const).aestronglyMeasurable).mpr
      ((((hcd k).fderiv_right (m := 0) (by norm_num)).continuous.clm_apply continuous_const).norm.pow 2
        |>.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact ((hsupp k).fderiv_apply ℝ (dir j b)).isCompact fun x hx =>
          subset_tsupport (fun x => fderiv ℝ (φk k) x (dir j b)) fun h0 =>
            (Function.mem_support.mp hx) (by simp [h0])))
  have hη_mem : MemLp (fun x => (η x : ℂ)) 2 :=
    (memLp_two_iff_integrable_sq_norm (Complex.continuous_ofReal.comp hη.continuous).aestronglyMeasurable).mpr
      (((Complex.continuous_ofReal.comp hη.continuous).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hηsupp.isCompact fun x hx =>
          subset_tsupport η fun h0 => (Function.mem_support.mp hx) (by simp [h0])))
  have hdη_mem : MemLp (fun x => (fderiv ℝ η x (dir i a) : ℂ)) 2 :=
    (memLp_two_iff_integrable_sq_norm (Complex.continuous_ofReal.comp
      (((hη.fderiv_right (m := 0) (by norm_num)).continuous).clm_apply continuous_const)).aestronglyMeasurable).mpr
      (((Complex.continuous_ofReal.comp (((hη.fderiv_right (m := 0) (by norm_num)).continuous).clm_apply continuous_const)).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (hηsupp.fderiv_apply ℝ (dir i a)).isCompact fun x hx =>
          subset_tsupport (fun x => fderiv ℝ η x (dir i a)) fun h0 =>
            (Function.mem_support.mp hx) (by simp [h0])))
  have ht_Vt : Tendsto (fun k => ∫ y, ‖Vt R ε t (φk k) y - Vt R ε t u y‖ ^ 2) atTop (nhds 0) := by
    have hrew : ∀ k, ∫ y, ‖Vt R ε t (φk k) y - Vt R ε t u y‖ ^ 2 = ∫ x, ‖φk k x - u x‖ ^ 2 := fun k => by
      have hlin : ∀ y, Vt R ε t (φk k) y - Vt R ε t u y = Vt R ε t (fun z => φk k z - u z) y :=
        fun y => by unfold Vt; ring
      simp_rw [hlin]
      exact Vt_norm_sq hR hε ht (fun z => φk k z - u z)
    simp_rw [hrew]
    exact squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun k => (hφ_err k).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have ht_Vtd : ∀ b : Fin 3,
      Tendsto (fun k => ∫ y, ‖Vt R ε t (fun z => fderiv ℝ (φk k) z (dir i b)) y -
        Vt R ε t (h i b) y‖ ^ 2) atTop (nhds 0) := fun b => by
    have hrew : ∀ k, ∫ y, ‖Vt R ε t (fun z => fderiv ℝ (φk k) z (dir i b)) y -
        Vt R ε t (h i b) y‖ ^ 2 = ∫ x, ‖fderiv ℝ (φk k) x (dir i b) - h i b x‖ ^ 2 := fun k => by
      have hlin : ∀ y, Vt R ε t (fun z => fderiv ℝ (φk k) z (dir i b)) y - Vt R ε t (h i b) y =
          Vt R ε t (fun z => fderiv ℝ (φk k) z (dir i b) - h i b z) y := fun y => by unfold Vt; ring
      simp_rw [hlin]
      exact Vt_norm_sq hR hε ht (fun z => fderiv ℝ (φk k) z (dir i b) - h i b z)
    simp_rw [hrew]
    exact squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun k => (hh_err k i b).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have ht_VtG : Tendsto (fun k => ∫ y, ‖VtGrad R ε t (φk k) (fun j b z => fderiv ℝ (φk k) z (dir j b)) i a y -
      VtGrad R ε t u h i a y‖ ^ 2) atTop (nhds 0) := by
    let C : ℝ := 4 * ((120 * |t|) ^ 2 + 4)
    have hle : ∀ k, ∫ y, ‖VtGrad R ε t (φk k) (fun j b z => fderiv ℝ (φk k) z (dir j b)) i a y -
        VtGrad R ε t u h i a y‖ ^ 2 ≤
        C * ((∫ y, ‖Vt R ε t (φk k) y - Vt R ε t u y‖ ^ 2) +
          ∑ b : Fin 3, ∫ y, ‖Vt R ε t (fun z => fderiv ℝ (φk k) z (dir i b)) y - Vt R ε t (h i b) y‖ ^ 2) := by
      intro k
      have hpt : ∀ y : Fin N → E3,
          ‖VtGrad R ε t (φk k) (fun j b z => fderiv ℝ (φk k) z (dir j b)) i a y -
            VtGrad R ε t u h i a y‖ ^ 2 ≤
          C * (‖Vt R ε t (φk k) y - Vt R ε t u y‖ ^ 2 +
            ∑ b : Fin 3, ‖Vt R ε t (fun z => fderiv ℝ (φk k) z (dir i b)) y - Vt R ε t (h i b) y‖ ^ 2) := by
        intro y
        set z := PhiNInv R ε t y
        set d0 := ‖Vt R ε t (φk k) y - Vt R ε t u y‖
        set db : Fin 3 → ℝ := fun b => ‖Vt R ε t (fun w => fderiv ℝ (φk k) w (dir i b)) y - Vt R ε t (h i b) y‖
        have hdiff : VtGrad R ε t (φk k) (fun j b w => fderiv ℝ (φk k) w (dir j b)) i a y -
            VtGrad R ε t u h i a y =
            -(((t / 2) * ∑ b : Fin 3, matMInv R ε t (z i) a b *
              (jacGradCoeff R ε t (z i) / jac1 R ε t (z i)) * (z i) b : ℝ) : ℂ) *
              (Vt R ε t (φk k) y - Vt R ε t u y) +
            ∑ b : Fin 3, ((matMInv R ε t (z i) a b : ℝ) : ℂ) *
              (Vt R ε t (fun w => fderiv ℝ (φk k) w (dir i b)) y - Vt R ε t (h i b) y) := by
          unfold VtGrad
          rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
          simp_rw [← mul_sub]
          congr 1
        have htri : ‖VtGrad R ε t (φk k) (fun j b w => fderiv ℝ (φk k) w (dir j b)) i a y -
            VtGrad R ε t u h i a y‖ ≤ (120 * |t|) * d0 + ∑ b : Fin 3, 2 * db b := by
          rw [hdiff]
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_div,
              abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have hsum : |∑ b : Fin 3, matMInv R ε t (z i) a b *
                (jacGradCoeff R ε t (z i) / jac1 R ε t (z i)) * (z i) b| ≤ 240 := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              calc ∑ b : Fin 3, |matMInv R ε t (z i) a b * (jacGradCoeff R ε t (z i) / jac1 R ε t (z i)) * (z i) b|
                  ≤ ∑ _b : Fin 3, (80 : ℝ) := Finset.sum_le_sum fun b _ => by
                    rw [mul_assoc, abs_mul]
                    exact (mul_le_mul (matMInv_bound hR hε ht _ a b) (jacGrad_div_jac1_mul_bound hR hε ht _ b)
                      (abs_nonneg _) (by norm_num)).trans (by norm_num)
                _ = 240 := by norm_num
            have h1 : |t| / 2 * |∑ b : Fin 3, matMInv R ε t (z i) a b *
                (jacGradCoeff R ε t (z i) / jac1 R ε t (z i)) * (z i) b| ≤ 120 * |t| := by
              have := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ |t| / 2)
              linarith
            exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (matMInv_bound hR hε ht (z i) a b) (norm_nonneg _)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        refine hsq.trans ?_
        rw [Fin.sum_univ_three, Fin.sum_univ_three]
        dsimp only [C]
        nlinarith [sq_nonneg (120 * |t| * d0 - 2 * db 0), sq_nonneg (120 * |t| * d0 - 2 * db 1),
          sq_nonneg (120 * |t| * d0 - 2 * db 2), sq_nonneg (2 * db 0 - 2 * db 1),
          sq_nonneg (2 * db 0 - 2 * db 2), sq_nonneg (2 * db 1 - 2 * db 2),
          sq_nonneg d0, sq_nonneg (db 0), sq_nonneg (db 1), sq_nonneg (db 2), sq_nonneg |t|]
      have hintL : Integrable (fun y => ‖VtGrad R ε t (φk k) (fun j b z => fderiv ℝ (φk k) z (dir j b)) i a y -
          VtGrad R ε t u h i a y‖ ^ 2) volume :=
        ((VtGrad_memLp hR hε ht (hφk_mem k) (hd_mem k) i a).sub
          (VtGrad_memLp hR hε ht hu hh i a)).norm.integrable_sq
      have hint0 : Integrable (fun y => ‖Vt R ε t (φk k) y - Vt R ε t u y‖ ^ 2) volume :=
        ((Vt_memLp hR hε ht (hφk_mem k)).sub (Vt_memLp hR hε ht hu)).norm.integrable_sq
      have hintb : ∀ b : Fin 3, Integrable (fun y =>
          ‖Vt R ε t (fun w => fderiv ℝ (φk k) w (dir i b)) y - Vt R ε t (h i b) y‖ ^ 2) volume := fun b =>
        ((Vt_memLp hR hε ht (hd_mem k i b)).sub (Vt_memLp hR hε ht (hh i b))).norm.integrable_sq
      have hintS : Integrable (fun y => ∑ b : Fin 3,
          ‖Vt R ε t (fun w => fderiv ℝ (φk k) w (dir i b)) y - Vt R ε t (h i b) y‖ ^ 2) volume :=
        integrable_finsetSum Finset.univ fun b _ => hintb b
      have hint0S : Integrable (fun y => ‖Vt R ε t (φk k) y - Vt R ε t u y‖ ^ 2 +
          ∑ b : Fin 3, ‖Vt R ε t (fun w => fderiv ℝ (φk k) w (dir i b)) y - Vt R ε t (h i b) y‖ ^ 2) volume :=
        hint0.add hintS
      have hm := integral_mono hintL (hint0S.const_mul C) hpt
      rw [integral_const_mul, integral_add hint0 hintS, integral_finsetSum Finset.univ fun b _ => hintb b] at hm
      exact hm
    refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) hle ?_
    simpa using (ht_Vt.add (tendsto_finsetSum Finset.univ fun b _ => ht_Vtd b)).const_mul C
  have ht_L : Tendsto (fun k => ∫ y, Vt R ε t (φk k) y * (fderiv ℝ η y (dir i a) : ℂ)) atTop
      (nhds (∫ y, Vt R ε t u y * (fderiv ℝ η y (dir i a) : ℂ))) := by
    have hconj : ∀ v : (Fin N → E3) → ℂ, (fun y => v y * (fderiv ℝ η y (dir i a) : ℂ)) =
        fun y => star ((fderiv ℝ η y (dir i a) : ℂ)) * v y := fun v => by
      ext y; rw [Complex.star_def, Complex.conj_ofReal, mul_comm]
    have h1 := tendsto_integral_star_mul_both (fun _ => hdη_mem) hdη_mem
      (fun k => Vt_memLp hR hε ht (hφk_mem k)) (Vt_memLp hR hε ht hu)
      (by simp) ht_Vt
    simpa only [← hconj] using h1
  have ht_R : Tendsto (fun k => -∫ y, VtGrad R ε t (φk k) (fun j b w => fderiv ℝ (φk k) w (dir j b)) i a y * (η y : ℂ)) atTop
      (nhds (-∫ y, VtGrad R ε t u h i a y * (η y : ℂ))) := by
    have hconj : ∀ v : (Fin N → E3) → ℂ, (fun y => v y * (η y : ℂ)) =
        fun y => star ((η y : ℂ)) * v y := fun v => by
      ext y; rw [Complex.star_def, Complex.conj_ofReal, mul_comm]
    have h1 := tendsto_integral_star_mul_both (fun _ => hη_mem) hη_mem
      (fun k => VtGrad_memLp hR hε ht (hφk_mem k) (hd_mem k) i a) (VtGrad_memLp hR hε ht hu hh i a)
      (by simp) ht_VtG
    simpa only [← hconj] using h1.neg
  have hconst : ∀ k, ∫ y, Vt R ε t (φk k) y * (fderiv ℝ η y (dir i a) : ℂ) =
      -∫ y, VtGrad R ε t (φk k) (fun j b w => fderiv ℝ (φk k) w (dir j b)) i a y * (η y : ℂ) := fun k => by
    obtain ⟨hcd_v, hsupp_v, hfd_v⟩ := Vt_fderiv_cc1 hR hε ht (hcd k) (hsupp k)
    have hibp := cc1_weakGrad hcd_v hsupp_v hη hηsupp i a
    simpa only [hfd_v i a] using hibp
  exact tendsto_nhds_unique ht_L (ht_R.congr fun k => (hconst k).symm)
/- Section 4C: Exact commutator limit K_{R,ε}(ψ) + Repulsion_{R,ε}(ψ) - Z * Nuclear_{R,ε}(ψ) = 0 -/

private lemma nuclear_diff_eq {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (ht : |t| ≤ 1 / (8 * R)) (ht0 : t ≠ 0) (y : E3) :
    ((-(1 / ‖y‖)) - (-(1 / ‖phi1 R ε t y‖))) / t =
      -(hFn R ε y / (alpha1 R ε t y * ‖y‖)) := by
  have ha := (alpha1_bounds hR hε ht y).1
  have ha0 : alpha1 R ε t y ≠ 0 := by linarith
  have hphi_eq : phi1 R ε t y = alpha1 R ε t y • y := by
    unfold phi1 vFn alpha1; module
  have hnorm : ‖phi1 R ε t y‖ = alpha1 R ε t y * ‖y‖ := by
    rw [hphi_eq, norm_smul, Real.norm_of_nonneg (by linarith)]
  rw [hnorm]
  by_cases hy : ‖y‖ = 0
  · simp [hy]
  · have ha1 : alpha1 R ε t y - 1 = t * hFn R ε y := by unfold alpha1; ring
    field_simp [ha0, hy, ht0]
    linarith

private lemma pair_diff_bound {R ε t : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (ht : |t| ≤ 1 / (8 * R)) (ht0 : t ≠ 0) (x y : E3) :
    |(1 / ‖x - y‖ - 1 / ‖phi1 R ε t x - phi1 R ε t y‖) / t| ≤ (8 * R / 3) / ‖x - y‖ := by
  by_cases hxy : x = y
  · subst hxy; simp
  · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hbilip := (phi1_bilip hR hε ht x y).1
    have hpos' : 0 < ‖phi1 R ε t x - phi1 R ε t y‖ := by linarith
    have hdiff : |(1 / ‖x - y‖ - 1 / ‖phi1 R ε t x - phi1 R ε t y‖) / t| =
        |‖phi1 R ε t x - phi1 R ε t y‖ - ‖x - y‖| / (|t| * ‖x - y‖ * ‖phi1 R ε t x - phi1 R ε t y‖) := by
      have heq : (1 / ‖x - y‖ - 1 / ‖phi1 R ε t x - phi1 R ε t y‖) / t =
          (‖phi1 R ε t x - phi1 R ε t y‖ - ‖x - y‖) / (t * ‖x - y‖ * ‖phi1 R ε t x - phi1 R ε t y‖) := by
        field_simp [hpos.ne', hpos'.ne', ht0]
      rw [heq, abs_div, abs_mul, abs_mul, abs_of_pos hpos, abs_of_pos hpos']
    rw [hdiff]
    have htri : |‖phi1 R ε t x - phi1 R ε t y‖ - ‖x - y‖| ≤ 2 * R * |t| * ‖x - y‖ := by
      have h1 := abs_norm_sub_norm_le (phi1 R ε t x - phi1 R ε t y) (x - y)
      have hsub : (phi1 R ε t x - phi1 R ε t y) - (x - y) = t • (vFn R ε x - vFn R ε y) := by
        unfold phi1; module
      rw [hsub, norm_smul, Real.norm_eq_abs] at h1
      have hv := vFn_lipschitz hR hε x y
      have hmul := mul_le_mul_of_nonneg_left hv (abs_nonneg t)
      linarith
    have hden_pos : 0 < |t| * ‖x - y‖ * ‖phi1 R ε t x - phi1 R ε t y‖ := by positivity
    rw [div_le_div_iff₀ hden_pos hpos]
    have h1 : |‖phi1 R ε t x - phi1 R ε t y‖ - ‖x - y‖| * ‖x - y‖ ≤ 2 * R * |t| * ‖x - y‖ ^ 2 := by
      calc |‖phi1 R ε t x - phi1 R ε t y‖ - ‖x - y‖| * ‖x - y‖
          ≤ (2 * R * |t| * ‖x - y‖) * ‖x - y‖ := mul_le_mul_of_nonneg_right htri hpos.le
        _ = 2 * R * |t| * ‖x - y‖ ^ 2 := by ring
    have h2 : (8 * R / 3) * (|t| * ‖x - y‖ * ((3 / 4 : ℝ) * ‖x - y‖)) ≤
        (8 * R / 3) * (|t| * ‖x - y‖ * ‖phi1 R ε t x - phi1 R ε t y‖) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact mul_le_mul_of_nonneg_left hbilip (by positivity)
    linarith

private lemma pair_diff_tendsto {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    {tk : ℕ → ℝ} (htk : ∀ k, |tk k| ≤ 1 / (8 * R)) (htk0 : ∀ k, tk k ≠ 0)
    (htk_lim : Tendsto tk atTop (nhds 0)) (x y : E3) :
    Tendsto (fun k => (1 / ‖x - y‖ - 1 / ‖phi1 R ε (tk k) x - phi1 R ε (tk k) y‖) / tk k) atTop
      (nhds (inner ℝ (vFn R ε x - vFn R ε y) (x - y) / ‖x - y‖ ^ 3)) := by
  by_cases hxy : x = y
  · subst hxy; simp
  · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    set u := x - y
    set dv := vFn R ε x - vFn R ε y
    have hrew : ∀ k, (1 / ‖x - y‖ - 1 / ‖phi1 R ε (tk k) x - phi1 R ε (tk k) y‖) / tk k =
        (2 * inner ℝ dv u + tk k * ‖dv‖ ^ 2) /
          (‖u‖ * ‖u + tk k • dv‖ * (‖u‖ + ‖u + tk k • dv‖)) := by
      intro k
      have hphi_sub : phi1 R ε (tk k) x - phi1 R ε (tk k) y = u + tk k • dv := by
        unfold phi1; dsimp only [u, dv]; module
      have hpos' : 0 < ‖u + tk k • dv‖ := by
        rw [← hphi_sub]; linarith [(phi1_bilip hR hε (htk k) x y).1]
      change (1 / ‖u‖ - 1 / ‖phi1 R ε (tk k) x - phi1 R ε (tk k) y‖) / tk k = _
      rw [hphi_sub]
      have hsq_diff : ‖u + tk k • dv‖ ^ 2 - ‖u‖ ^ 2 = tk k * (2 * inner ℝ dv u + tk k * ‖dv‖ ^ 2) := by
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right, real_inner_comm u dv]
        rw [mul_pow, sq_abs]
        ring
      have hfac : ‖u + tk k • dv‖ ^ 2 - ‖u‖ ^ 2 = (‖u + tk k • dv‖ - ‖u‖) * (‖u‖ + ‖u + tk k • dv‖) := by ring
      have hsum_pos : 0 < ‖u‖ + ‖u + tk k • dv‖ := by linarith
      field_simp [hpos.ne', hpos'.ne', hsum_pos.ne', htk0 k]
      nlinarith [hsq_diff, hfac]
    refine Tendsto.congr (fun k => (hrew k).symm) ?_
    have hnum : Tendsto (fun k => 2 * inner ℝ dv u + tk k * ‖dv‖ ^ 2) atTop
        (nhds (2 * inner ℝ dv u + 0 * ‖dv‖ ^ 2)) :=
      tendsto_const_nhds.add (htk_lim.mul_const _)
    have hnorm_t : Tendsto (fun k => ‖u + tk k • dv‖) atTop (nhds ‖u‖) := by
      have : Tendsto (fun k => u + tk k • dv) atTop (nhds (u + (0 : ℝ) • dv)) :=
        tendsto_const_nhds.add (htk_lim.smul_const dv)
      simpa using this.norm
    have hden : Tendsto (fun k => ‖u‖ * ‖u + tk k • dv‖ * (‖u‖ + ‖u + tk k • dv‖)) atTop
        (nhds (‖u‖ * ‖u‖ * (‖u‖ + ‖u‖))) :=
      (tendsto_const_nhds.mul hnorm_t).mul (tendsto_const_nhds.add hnorm_t)
    have hdiv := hnum.div hden (by positivity : ‖u‖ * ‖u‖ * (‖u‖ + ‖u‖) ≠ 0)
    have hlim_eq : (2 * inner ℝ dv u + 0 * ‖dv‖ ^ 2) / (‖u‖ * ‖u‖ * (‖u‖ + ‖u‖)) =
        inner ℝ dv u / ‖u‖ ^ 3 := by
      field_simp [hpos.ne']; ring
    rwa [hlim_eq] at hdiv

private lemma memLp_inv_norm_mul {N : ℕ} {u : (Fin N → E3) → ℂ}
    {h : Fin N → Fin 3 → (Fin N → E3) → ℂ}
    (hu : MemLp u 2) (hh : ∀ i a, MemLp (h i a) 2)
    (hwg : ∀ φ : (Fin N → E3) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∀ i a,
      ∫ x, u x * (fderiv ℝ φ x (dir i a) : ℂ) = -∫ x, h i a x * (φ x : ℂ)) (i : Fin N) :
    MemLp (fun x : Fin N → E3 => ((1 / ‖x i‖ : ℝ) : ℂ) * u x) 2 := by
  have hbd := hardy_slice_h1 hu hh hwg i (fun _ => 0)
    (fun _ => Or.inl rfl) ⟨fun _ => 0, measurable_const, fun _ => rfl⟩
  have hm : AEStronglyMeasurable (fun x : Fin N → E3 => ((1 / ‖x i‖ : ℝ) : ℂ) * u x) volume :=
    (Complex.continuous_ofReal.measurable.comp
      (measurable_const.div (continuous_apply i : Continuous (fun x : Fin N → E3 => x i)).norm.measurable)).aestronglyMeasurable.mul
      hu.aestronglyMeasurable
  apply memLp_two_of_lintegral_sq_lt_top hm
  have hrew : (fun x : Fin N → E3 => ENNReal.ofReal (‖((1 / ‖x i‖ : ℝ) : ℂ) * u x‖ ^ 2)) =
      fun x => ENNReal.ofReal (‖u x‖ ^ 2 / ‖x i - 0‖ ^ 2) := by
    ext x; congr 1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_one,
      abs_of_nonneg (norm_nonneg _), mul_pow, div_pow, one_pow, sub_zero]
    ring
  rw [hrew]
  exact lt_of_le_of_lt hbd ENNReal.ofReal_lt_top

private lemma memLp_inv_dist_mul {N : ℕ} {u : (Fin N → E3) → ℂ}
    {h : Fin N → Fin 3 → (Fin N → E3) → ℂ}
    (hu : MemLp u 2) (hh : ∀ i a, MemLp (h i a) 2)
    (hwg : ∀ φ : (Fin N → E3) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∀ i a,
      ∫ x, u x * (fderiv ℝ φ x (dir i a) : ℂ) = -∫ x, h i a x * (φ x : ℂ))
    {i j : Fin N} (hij : i < j) :
    MemLp (fun x : Fin N → E3 => ((1 / ‖x i - x j‖ : ℝ) : ℂ) * u x) 2 := by
  have hbd := hardy_slice_h1 hu hh hwg i (fun x => x j)
    (fun x => Or.inr ⟨j, hij.ne', rfl⟩)
    ⟨fun y : {k : Fin N // k ≠ i} → E3 => y ⟨j, hij.ne'⟩,
      measurable_pi_apply (⟨j, hij.ne'⟩ : {k : Fin N // k ≠ i}), fun _ => rfl⟩
  have hm : AEStronglyMeasurable (fun x : Fin N → E3 => ((1 / ‖x i - x j‖ : ℝ) : ℂ) * u x) volume :=
    (Complex.continuous_ofReal.measurable.comp
      (measurable_const.div ((continuous_apply i).sub (continuous_apply j)).norm.measurable)).aestronglyMeasurable.mul
      hu.aestronglyMeasurable
  apply memLp_two_of_lintegral_sq_lt_top hm
  have hrew : (fun x : Fin N → E3 => ENNReal.ofReal (‖((1 / ‖x i - x j‖ : ℝ) : ℂ) * u x‖ ^ 2)) =
      fun x => ENNReal.ofReal (‖u x‖ ^ 2 / ‖x i - x j‖ ^ 2) := by
    ext x; congr 1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_one,
      abs_of_nonneg (norm_nonneg _), mul_pow, div_pow, one_pow]
    ring
  rw [hrew]
  exact lt_of_le_of_lt hbd ENNReal.ofReal_lt_top

private lemma virial_ineq_R_eps {N : ℕ} {Z E R ε : ℝ} (hZ : 0 ≤ Z) (hR : 0 < R) (hε : 0 < ε)
    {ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ}
    {g : (Fin N → Fin 2) → Fin N → Fin 3 → (Fin N → E3) → ℂ}
    (hψ_mem : ∀ s, MemLp (ψ s) 2) (hg_mem : ∀ s i a, MemLp (g s i a) 2)
    (hψ_wg : IsWeakGrad ψ g)
    (heq : ∀ φ : (Fin N → Fin 2) → (Fin N → E3) → ℂ,
      (∀ s, ContDiff ℝ 1 (φ s) ∧ HasCompactSupport (φ s)) →
        (1 / 2 : ℂ) * (∑ s, ∑ i, ∑ a, ∫ x, star (fderiv ℝ (φ s) x (dir i a)) * g s i a x) +
          (∑ s, ∫ x, (potential Z x : ℂ) * star (φ s x) * ψ s x) =
        (E : ℂ) * ∑ s, ∫ x, star (φ s x) * ψ s x) :
    (∑ s : Fin N → Fin 2, ∑ i : Fin N, ∑ j : Fin N,
      if i < j then
        ∫ x : Fin N → E3, (inner ℝ (vFn R ε (x i) - vFn R ε (x j)) (x i - x j) / ‖x i - x j‖ ^ 3) * ‖ψ s x‖ ^ 2
      else 0) ≤
    Z * ∑ s : Fin N → Fin 2, ∑ i : Fin N,
      ∫ x : Fin N → E3, (hFn R ε (x i) / ‖x i‖) * ‖ψ s x‖ ^ 2 := by
  let tk : ℕ → ℝ := fun k => 1 / (8 * R * ((k : ℝ) + 2))
  have htk_pos : ∀ k, 0 < tk k := fun k => by dsimp only [tk]; positivity
  have htk_ne : ∀ k, tk k ≠ 0 := fun k => (htk_pos k).ne'
  have htk_bd : ∀ k, |tk k| ≤ 1 / (8 * R) := fun k => by
    rw [abs_of_pos (htk_pos k)]
    dsimp only [tk]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have htk_lim : Tendsto tk atTop (nhds 0) := by
    have hrew : tk = fun k : ℕ => (1 / (8 * R)) * (1 / ((k : ℝ) + 2)) := by
      ext k; dsimp only [tk]
      have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hR.ne', hk2]
    rw [hrew]
    have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (nhds 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine this.congr fun k => ?_
      simp [Function.comp, Nat.cast_add]; ring
    simpa using h1.const_mul (1 / (8 * R))
  -- Exact finite-t commutator identity: (Re q(U_t ψ, ψ) - Re q(V_t ψ, ψ)) / t = 0
  have hcomm_zero : ∀ k,
      ((1 / 2 : ℝ) * ∑ s : Fin N → Fin 2, ∑ i : Fin N, ∑ a : Fin 3,
          ((∫ x, star (UtGrad R ε (tk k) (ψ s) (g s) i a x) * g s i a x).re -
            (∫ y, star (VtGrad R ε (tk k) (ψ s) (g s) i a y) * g s i a y).re) / tk k) +
      (∑ s : Fin N → Fin 2,
          ((∫ x, (potential Z x : ℂ) * star (Ut R ε (tk k) (ψ s) x) * ψ s x).re -
            (∫ y, (potential Z y : ℂ) * star (Vt R ε (tk k) (ψ s) y) * ψ s y).re) / tk k) = 0 := by
    intro k
    have hU_eq := eigen_ext_h1 hψ_mem hg_mem hψ_wg heq
      (fun s => Ut_memLp hR hε (htk_bd k) (hψ_mem s))
      (fun s i a => UtGrad_memLp hR hε (htk_bd k) (hψ_mem s) (hg_mem s) i a)
      (fun η hη hηs s i a => Ut_weakGrad hR hε (htk_bd k) (hψ_mem s) (hg_mem s)
        (fun φ hφ hφs j b => hψ_wg φ hφ hφs s j b) η hη hηs i a)
    have hV_eq := eigen_ext_h1 hψ_mem hg_mem hψ_wg heq
      (fun s => Vt_memLp hR hε (htk_bd k) (hψ_mem s))
      (fun s i a => VtGrad_memLp hR hε (htk_bd k) (hψ_mem s) (hg_mem s) i a)
      (fun η hη hηs s i a => Vt_weakGrad hR hε (htk_bd k) (hψ_mem s) (hg_mem s)
        (fun φ hφ hφs j b => hψ_wg φ hφ hφs s j b) η hη hηs i a)
    have hE_cancel : ((E : ℂ) * ∑ s, ∫ x, star (Ut R ε (tk k) (ψ s) x) * ψ s x).re =
        ((E : ℂ) * ∑ s, ∫ y, star (Vt R ε (tk k) (ψ s) y) * ψ s y).re := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      have hadj := Ut_adjoint_Vt_mul hR hε (htk_bd k) (fun _ => 1) (ψ s) (ψ s)
      simp only [Complex.ofReal_one, one_mul] at hadj
      rw [hadj]
      have hconj : ∫ x, star (ψ s x) * Ut R ε (tk k) (ψ s) x =
          star (∫ x, star (Ut R ε (tk k) (ψ s) x) * ψ s x) := by
        rw [Complex.star_def, ← integral_conj]
        congr 1; ext x
        simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
      rw [hconj, Complex.star_def, Complex.conj_re]
    have hre_eq := congrArg Complex.re hU_eq
    have hre_eqV := congrArg Complex.re hV_eq
    have hdiff_zero : ((1 / 2 : ℂ) * (∑ s, ∑ i, ∑ a, ∫ x, star (UtGrad R ε (tk k) (ψ s) (g s) i a x) * g s i a x) +
        (∑ s, ∫ x, (potential Z x : ℂ) * star (Ut R ε (tk k) (ψ s) x) * ψ s x)).re -
      ((1 / 2 : ℂ) * (∑ s, ∑ i, ∑ a, ∫ y, star (VtGrad R ε (tk k) (ψ s) (g s) i a y) * g s i a y) +
        (∑ s, ∫ y, (potential Z y : ℂ) * star (Vt R ε (tk k) (ψ s) y) * ψ s y)).re = 0 := by
      rw [hre_eq, hre_eqV, hE_cancel, sub_self]
    have hhalf_re : ∀ z : ℂ, ((1 / 2 : ℂ) * z).re = (1 / 2 : ℝ) * z.re := fun z => by
      have : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    simp only [Complex.add_re, hhalf_re, Complex.re_sum] at hdiff_zero
    have hdiv := congrArg (fun r : ℝ => r / tk k) hdiff_zero
    simp only [zero_div] at hdiv
    rw [← hdiv]
    have h1 : (1 / 2 : ℝ) * ∑ s : Fin N → Fin 2, ∑ i : Fin N, ∑ a : Fin 3,
        ((∫ x, star (UtGrad R ε (tk k) (ψ s) (g s) i a x) * g s i a x).re -
          (∫ y, star (VtGrad R ε (tk k) (ψ s) (g s) i a y) * g s i a y).re) / tk k =
        ((1 / 2 : ℝ) * (∑ s : Fin N → Fin 2, ∑ i : Fin N, ∑ a : Fin 3,
          (∫ x, star (UtGrad R ε (tk k) (ψ s) (g s) i a x) * g s i a x).re) -
        (1 / 2 : ℝ) * (∑ s : Fin N → Fin 2, ∑ i : Fin N, ∑ a : Fin 3,
          (∫ y, star (VtGrad R ε (tk k) (ψ s) (g s) i a y) * g s i a y).re)) / tk k := by
      simp only [← Finset.sum_sub_distrib, Finset.sum_div, ← mul_sub, mul_div_assoc]
    have h2 : ∑ s : Fin N → Fin 2,
        ((∫ x, (potential Z x : ℂ) * star (Ut R ε (tk k) (ψ s) x) * ψ s x).re -
          (∫ y, (potential Z y : ℂ) * star (Vt R ε (tk k) (ψ s) y) * ψ s y).re) / tk k =
        ((∑ s : Fin N → Fin 2, (∫ x, (potential Z x : ℂ) * star (Ut R ε (tk k) (ψ s) x) * ψ s x).re) -
        (∑ s : Fin N → Fin 2, (∫ y, (potential Z y : ℂ) * star (Vt R ε (tk k) (ψ s) y) * ψ s y).re)) / tk k := by
      simp only [← Finset.sum_sub_distrib, Finset.sum_div]
    rw [h1, h2]
    ring
  -- Helper for uniform coefficient perturbation * L2 convergence
  have hterm_lim_gen : ∀ {ck : ℕ → (Fin N → E3) → ℝ} {c : (Fin N → E3) → ℝ} {Mk : ℕ → ℝ} {M : ℝ}
      {uk : ℕ → (Fin N → E3) → ℂ} {u v : (Fin N → E3) → ℂ},
      (∀ k, Continuous (ck k)) → Continuous c →
      (∀ k x, |ck k x - c x| ≤ Mk k) → Tendsto Mk atTop (nhds 0) →
      (∀ x, |c x| ≤ M) → 0 ≤ M →
      (∀ k, MemLp (uk k) 2) → MemLp u 2 → MemLp v 2 →
      Tendsto (fun k => ∫ x, ‖uk k x - u x‖ ^ 2) atTop (nhds 0) →
      Tendsto (fun k => (∫ x, (ck k x : ℂ) * star (uk k x) * v x).re) atTop
        (nhds (∫ x, (c x : ℂ) * star (u x) * v x).re) := by
    intro ck c Mk M uk u v hck_c hc_c hdiff hMk hM hM0 huk hu hv ht_u
    have hmul_mem_c : ∀ {f : (Fin N → E3) → ℝ} {w : (Fin N → E3) → ℂ} {B : ℝ},
        Continuous f → (∀ x, |f x| ≤ B) → 0 ≤ B → MemLp w 2 → MemLp (fun x => (f x : ℂ) * w x) 2 := by
      intro f w B hf hB hB0 hw
      refine (memLp_two_iff_integrable_sq_norm
        ((Complex.continuous_ofReal.comp hf).aestronglyMeasurable.mul hw.aestronglyMeasurable)).mpr ?_
      refine Integrable.mono' (hw.norm.integrable_sq.const_mul (B ^ 2))
        (((Complex.continuous_ofReal.comp hf).aestronglyMeasurable.mul hw.aestronglyMeasurable).norm.pow 2)
        (Eventually.of_forall fun x => ?_)
      change ‖‖(f x : ℂ) * w x‖ ^ 2‖ ≤ B ^ 2 * ‖w x‖ ^ 2
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hB x) 2) (sq_nonneg _)
    have hcv_mem : MemLp (fun x => (c x : ℂ) * v x) 2 := hmul_mem_c hc_c hM hM0 hv
    have hckv_mem : ∀ k, MemLp (fun x => (ck k x : ℂ) * v x) 2 := fun k => by
      have hMk0 : 0 ≤ Mk k := (abs_nonneg _).trans (hdiff k 0)
      exact hmul_mem_c (B := Mk k + M) (hck_c k) (fun x => by
        have htri := abs_add_le (ck k x - c x) (c x)
        rw [sub_add_cancel] at htri
        linarith [hdiff k x, hM x]) (by linarith) hv
    have ht_cv : Tendsto (fun k => ∫ x, ‖(ck k x : ℂ) * v x - (c x : ℂ) * v x‖ ^ 2) atTop (nhds 0) := by
      refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun k => ?_)
        (by simpa using (hMk.pow 2).mul_const (∫ x, ‖v x‖ ^ 2))
      rw [← integral_const_mul]
      refine integral_mono (((hckv_mem k).sub hcv_mem).norm.integrable_sq)
        (hv.norm.integrable_sq.const_mul (Mk k ^ 2)) (fun x => ?_)
      rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hdiff k x) 2) (sq_nonneg _)
    have hrew : ∀ (f : (Fin N → E3) → ℝ) (w : (Fin N → E3) → ℂ),
        (fun x => (f x : ℂ) * star (w x) * v x) = fun x => star (w x) * ((f x : ℂ) * v x) :=
      fun f w => by ext x; ring
    simp_rw [hrew]
    exact Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_integral_star_mul_both huk hu hckv_mem hcv_mem ht_u ht_cv)
  -- Kinetic limit: converges to ∑ s, ∑ i, K_{R,ε}(ψ s, g s, i)
  have hkin_lim : Tendsto (fun k =>
      (1 / 2 : ℝ) * ∑ s : Fin N → Fin 2, ∑ i : Fin N, ∑ a : Fin 3,
        ((∫ x, star (UtGrad R ε (tk k) (ψ s) (g s) i a x) * g s i a x).re -
          (∫ y, star (VtGrad R ε (tk k) (ψ s) (g s) i a y) * g s i a y).re) / tk k) atTop
      (nhds (∑ s : Fin N → Fin 2, ∑ i : Fin N,
        ((∑ a : Fin 3, ∑ b : Fin 3,
            (∫ x, ((matDv R ε (x i) a b : ℝ) : ℂ) * star (g s i b x) * g s i a x).re) +
          (1 / 2 : ℝ) * ∑ a : Fin 3,
            (∫ x, ((divVGradCoeff R ε (x i) * (x i) a : ℝ) : ℂ) * star (ψ s x) * g s i a x).re))) := by
    have hmat_c : ∀ (i : Fin N) (a b : Fin 3), Continuous (fun x : Fin N → E3 => matDv R ε (x i) a b) :=
      fun i a b => by
        unfold matDv
        have h1 : Continuous (fun y : E3 => if a = b then hFn R ε y else 0) := by
          split_ifs
          · exact hFn_continuous hR hε
          · exact continuous_const
        exact (h1.add ((hGradCoeff_continuous hR hε).mul
          ((EuclideanSpace.proj a).continuous.mul (EuclideanSpace.proj b).continuous))).comp (continuous_apply i)
    have hdv_c : ∀ (i : Fin N) (a : Fin 3), Continuous (fun x : Fin N → E3 => divVGradCoeff R ε (x i) * (x i) a) :=
      fun i a => ((divVGradCoeff_continuous hR hε).comp (continuous_apply i)).mul
        ((EuclideanSpace.proj a).continuous.comp (continuous_apply i))
    have hmk_c : ∀ k (i : Fin N) (a b : Fin 3), Continuous (fun x : Fin N → E3 => matM R ε (tk k) (x i) a b) :=
      fun k i a b => by
        unfold matM
        have ha_c : Continuous (alpha1 R ε (tk k)) := continuous_const.add (continuous_const.mul (hFn_continuous hR hε))
        have hb_c : Continuous (beta1 R ε (tk k)) := continuous_const.mul (hGradCoeff_continuous hR hε)
        have h1 : Continuous (fun y : E3 => if a = b then alpha1 R ε (tk k) y else 0) := by
          split_ifs
          · exact ha_c
          · exact continuous_const
        exact (h1.add (hb_c.mul ((EuclideanSpace.proj a).continuous.mul (EuclideanSpace.proj b).continuous))).comp
          (continuous_apply i)
    have hminvk_c : ∀ k (i : Fin N) (a b : Fin 3), Continuous (fun x : Fin N → E3 => matMInv R ε (tk k) (x i) a b) :=
      fun k i a b => by
        unfold matMInv
        have ha_c : Continuous (alpha1 R ε (tk k)) := continuous_const.add (continuous_const.mul (hFn_continuous hR hε))
        have hb_c : Continuous (beta1 R ε (tk k)) := continuous_const.mul (hGradCoeff_continuous hR hε)
        have ha_ne : ∀ y : E3, alpha1 R ε (tk k) y ≠ 0 := fun y => by linarith [(alpha1_bounds hR hε (htk_bd k) y).1]
        have hab_ne : ∀ y : E3, alpha1 R ε (tk k) y * (alpha1 R ε (tk k) y + beta1 R ε (tk k) y * ‖y‖ ^ 2) ≠ 0 := fun y => by
          have h1 := (alpha1_bounds hR hε (htk_bd k) y).1
          have h2 := (alpha1_add_beta1_bounds hR hε (htk_bd k) y).1
          positivity
        have h1 : Continuous (fun y : E3 => if a = b then (alpha1 R ε (tk k) y)⁻¹ else 0) := by
          split_ifs
          · exact ha_c.inv₀ ha_ne
          · exact continuous_const
        exact (h1.sub ((hb_c.div (ha_c.mul (ha_c.add (hb_c.mul (continuous_norm.pow 2)))) hab_ne).mul
          ((EuclideanSpace.proj a).continuous.mul (EuclideanSpace.proj b).continuous))).comp (continuous_apply i)
    have hjgk_c : ∀ k (i : Fin N) (a : Fin 3), Continuous (fun x : Fin N → E3 =>
        jacGradCoeff R ε (tk k) (x i) / jac1 R ε (tk k) (x i) * (x i) a) := fun k i a => by
      have ha_c : Continuous (alpha1 R ε (tk k)) := continuous_const.add (continuous_const.mul (hFn_continuous hR hε))
      have hgc_c : Continuous (hGradCoeff R ε) := hGradCoeff_continuous hR hε
      have hgc2_c : Continuous (hGrad2Coeff R ε) := hGrad2Coeff_continuous hR hε
      have hb_c : Continuous (beta1 R ε (tk k)) := continuous_const.mul hgc_c
      have hjg : Continuous (jacGradCoeff R ε (tk k)) :=
        (((continuous_const.mul ha_c).mul (ha_c.add (hb_c.mul (continuous_norm.pow 2)))).mul hgc_c).add
          ((ha_c.pow 2).mul ((continuous_const.mul hgc_c).add (hgc2_c.mul (continuous_norm.pow 2))))
      exact ((hjg.div (jac1_continuous hR hε) fun y => by linarith [(jac1_bounds hR hε (htk_bd k) y).1]).comp
        (continuous_apply i)).mul ((EuclideanSpace.proj a).continuous.comp (continuous_apply i))
    have hsi_lim : ∀ (s : Fin N → Fin 2) (i : Fin N),
        Tendsto (fun k => (1 / 2 : ℝ) * ∑ a : Fin 3,
            ((∫ x, star (UtGrad R ε (tk k) (ψ s) (g s) i a x) * g s i a x).re -
              (∫ y, star (VtGrad R ε (tk k) (ψ s) (g s) i a y) * g s i a y).re) / tk k) atTop
          (nhds ((∑ a : Fin 3, ∑ b : Fin 3,
              (∫ x, ((matDv R ε (x i) a b : ℝ) : ℂ) * star (g s i b x) * g s i a x).re) +
            (1 / 2 : ℝ) * ∑ a : Fin 3,
              (∫ x, ((divVGradCoeff R ε (x i) * (x i) a : ℝ) : ℂ) * star (ψ s x) * g s i a x).re)) := by
      intro s i
      -- Rewrite the finite-t sum for (s, i) into clean (M - MInv)/(2t) + jacGrad/jac1 terms!
      have hdecomp : ∀ k,
          (1 / 2 : ℝ) * ∑ a : Fin 3,
            ((∫ x, star (UtGrad R ε (tk k) (ψ s) (g s) i a x) * g s i a x).re -
              (∫ y, star (VtGrad R ε (tk k) (ψ s) (g s) i a y) * g s i a y).re) / tk k =
          (∑ a : Fin 3, ∑ b : Fin 3,
            (∫ x, (((matM R ε (tk k) (x i) a b - matMInv R ε (tk k) (x i) a b) / (2 * tk k) : ℝ) : ℂ) *
              star (Ut R ε (tk k) (g s i b) x) * g s i a x).re) +
          (1 / 4 : ℝ) * ∑ a : Fin 3,
            (∫ x, ((jacGradCoeff R ε (tk k) (x i) / jac1 R ε (tk k) (x i) * (x i) a : ℝ) : ℂ) *
              star (Ut R ε (tk k) (ψ s) x) * g s i a x).re +
          (1 / 4 : ℝ) * ∑ a : Fin 3,
            (∫ x, ((∑ b : Fin 3, matMInv R ε (tk k) (x i) a b *
              (jacGradCoeff R ε (tk k) (x i) / jac1 R ε (tk k) (x i)) * (x i) b : ℝ) : ℂ) *
              star (Ut R ε (tk k) (g s i a) x) * ψ s x).re := by
        intro k
        have hmul_int : ∀ {c : (Fin N → E3) → ℝ} {w1 w2 : (Fin N → E3) → ℂ} {B : ℝ},
            Continuous c → (∀ x, |c x| ≤ B) → 0 ≤ B → MemLp w1 2 → MemLp w2 2 →
            Integrable (fun x => (c x : ℂ) * star (w1 x) * w2 x) volume := by
          intro c w1 w2 B hc hB hB0 hw1 hw2
          have hm : MemLp (fun x => (c x : ℂ) * w2 x) 2 := by
            refine (memLp_two_iff_integrable_sq_norm
              ((Complex.continuous_ofReal.comp hc).aestronglyMeasurable.mul hw2.aestronglyMeasurable)).mpr ?_
            refine Integrable.mono' (hw2.norm.integrable_sq.const_mul (B ^ 2))
              (((Complex.continuous_ofReal.comp hc).aestronglyMeasurable.mul hw2.aestronglyMeasurable).norm.pow 2)
              (Eventually.of_forall fun x => ?_)
            change ‖‖(c x : ℂ) * w2 x‖ ^ 2‖ ≤ B ^ 2 * ‖w2 x‖ ^ 2
            rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hB x) 2) (sq_nonneg _)
          have hrew : (fun x => (c x : ℂ) * star (w1 x) * w2 x) = fun x => star (w1 x) * ((c x : ℂ) * w2 x) := by
            ext x; ring
          rw [hrew]; exact integrable_star_mul hw1 hm
        have hU_split : ∀ a : Fin 3,
            (∫ x, star (UtGrad R ε (tk k) (ψ s) (g s) i a x) * g s i a x).re =
              (tk k / 2) * (∫ x, ((jacGradCoeff R ε (tk k) (x i) / jac1 R ε (tk k) (x i) * (x i) a : ℝ) : ℂ) *
                star (Ut R ε (tk k) (ψ s) x) * g s i a x).re +
              ∑ b : Fin 3, (∫ x, ((matM R ε (tk k) (x i) a b : ℝ) : ℂ) *
                star (Ut R ε (tk k) (g s i b) x) * g s i a x).re := by
          intro a
          have hpt : (fun x => star (UtGrad R ε (tk k) (ψ s) (g s) i a x) * g s i a x) =
              fun x => ((tk k / 2 : ℝ) : ℂ) * (((jacGradCoeff R ε (tk k) (x i) / jac1 R ε (tk k) (x i) * (x i) a : ℝ) : ℂ) *
                star (Ut R ε (tk k) (ψ s) x) * g s i a x) +
                ∑ b : Fin 3, ((matM R ε (tk k) (x i) a b : ℝ) : ℂ) *
                  star (Ut R ε (tk k) (g s i b) x) * g s i a x := by
            ext x
            unfold UtGrad
            simp only [star_add, star_sum, Complex.star_def, map_mul, Complex.conj_ofReal,
              add_mul, Finset.sum_mul]
            congr 1
            rw [mul_assoc (tk k / 2), Complex.ofReal_mul]; ring
          have hint1 := hmul_int (hjgk_c k i a) (fun x => jacGrad_div_jac1_mul_bound hR hε (htk_bd k) (x i) a)
            (by norm_num) (Ut_memLp hR hε (htk_bd k) (hψ_mem s)) (hg_mem s i a)
          have hint2 : ∀ b : Fin 3, Integrable (fun x => ((matM R ε (tk k) (x i) a b : ℝ) : ℂ) *
              star (Ut R ε (tk k) (g s i b) x) * g s i a x) volume := fun b =>
            hmul_int (hmk_c k i a b) (fun x => matM_bound hR hε (htk_bd k) (x i) a b)
              (by norm_num) (Ut_memLp hR hε (htk_bd k) (hg_mem s i b)) (hg_mem s i a)
          rw [hpt, integral_add (hint1.const_mul _) (integrable_finsetSum Finset.univ fun b _ => hint2 b),
            integral_const_mul, integral_finsetSum Finset.univ fun b _ => hint2 b,
            Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_sum]
          ring
        have hV_split : ∀ a : Fin 3,
            (∫ y, star (VtGrad R ε (tk k) (ψ s) (g s) i a y) * g s i a y).re =
              -(tk k / 2) * (∫ x, ((∑ b : Fin 3, matMInv R ε (tk k) (x i) a b *
                (jacGradCoeff R ε (tk k) (x i) / jac1 R ε (tk k) (x i)) * (x i) b : ℝ) : ℂ) *
                star (Ut R ε (tk k) (g s i a) x) * ψ s x).re +
              ∑ b : Fin 3, (∫ x, ((matMInv R ε (tk k) (x i) a b : ℝ) : ℂ) *
                star (Ut R ε (tk k) (g s i a) x) * g s i b x).re := by
          intro a
          have hW1_c : Continuous (fun x : Fin N → E3 =>
              ∑ b : Fin 3, matMInv R ε (tk k) (x i) a b *
                (jacGradCoeff R ε (tk k) (x i) / jac1 R ε (tk k) (x i)) * (x i) b) :=
            continuous_finsetSum Finset.univ fun b _ => by
              have hrew : (fun x : Fin N → E3 => matMInv R ε (tk k) (x i) a b *
                  (jacGradCoeff R ε (tk k) (x i) / jac1 R ε (tk k) (x i)) * (x i) b) =
                  fun x => matMInv R ε (tk k) (x i) a b *
                    (jacGradCoeff R ε (tk k) (x i) / jac1 R ε (tk k) (x i) * (x i) b) := by ext x; ring
              rw [hrew]; exact (hminvk_c k i a b).mul (hjgk_c k i b)
          have hW1_bd : ∀ x : Fin N → E3, |∑ b : Fin 3, matMInv R ε (tk k) (x i) a b *
              (jacGradCoeff R ε (tk k) (x i) / jac1 R ε (tk k) (x i)) * (x i) b| ≤ 240 := fun x => by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            calc ∑ b : Fin 3, |matMInv R ε (tk k) (x i) a b *
                    (jacGradCoeff R ε (tk k) (x i) / jac1 R ε (tk k) (x i)) * (x i) b|
                ≤ ∑ _b : Fin 3, (80 : ℝ) := Finset.sum_le_sum fun b _ => by
                  rw [mul_assoc, abs_mul]
                  exact (mul_le_mul (matMInv_bound hR hε (htk_bd k) _ a b)
                    (jacGrad_div_jac1_mul_bound hR hε (htk_bd k) _ b) (abs_nonneg _) (by norm_num)).trans (by norm_num)
              _ = 240 := by norm_num
          have hpt : (fun y => star (VtGrad R ε (tk k) (ψ s) (g s) i a y) * g s i a y) =
              fun y => ((-(tk k / 2) : ℝ) : ℂ) * (((∑ b : Fin 3, matMInv R ε (tk k) (PhiNInv R ε (tk k) y i) a b *
                (jacGradCoeff R ε (tk k) (PhiNInv R ε (tk k) y i) / jac1 R ε (tk k) (PhiNInv R ε (tk k) y i)) *
                (PhiNInv R ε (tk k) y i) b : ℝ) : ℂ) *
                star (Vt R ε (tk k) (ψ s) y) * g s i a y) +
                ∑ b : Fin 3, ((matMInv R ε (tk k) (PhiNInv R ε (tk k) y i) a b : ℝ) : ℂ) *
                  star (Vt R ε (tk k) (g s i b) y) * g s i a y := by
            ext y
            unfold VtGrad
            simp only [star_add, star_sum, Complex.star_def, map_mul, map_neg, Complex.conj_ofReal,
              add_mul, Finset.sum_mul, neg_mul]
            congr 1
            rw [Complex.ofReal_neg, Complex.ofReal_mul]; ring
          have hint1 : Integrable (fun y => ((∑ b : Fin 3, matMInv R ε (tk k) (PhiNInv R ε (tk k) y i) a b *
              (jacGradCoeff R ε (tk k) (PhiNInv R ε (tk k) y i) / jac1 R ε (tk k) (PhiNInv R ε (tk k) y i)) *
              (PhiNInv R ε (tk k) y i) b : ℝ) : ℂ) *
              star (Vt R ε (tk k) (ψ s) y) * g s i a y) volume :=
            hmul_int (hW1_c.comp (PhiNInv_continuous hR hε (htk_bd k)))
              (fun y => hW1_bd (PhiNInv R ε (tk k) y)) (by norm_num)
              (Vt_memLp hR hε (htk_bd k) (hψ_mem s)) (hg_mem s i a)
          have hint2 : ∀ b : Fin 3, Integrable (fun y =>
              ((matMInv R ε (tk k) (PhiNInv R ε (tk k) y i) a b : ℝ) : ℂ) *
                star (Vt R ε (tk k) (g s i b) y) * g s i a y) volume := fun b =>
            hmul_int ((hminvk_c k i a b).comp (PhiNInv_continuous hR hε (htk_bd k)))
              (fun y => matMInv_bound hR hε (htk_bd k) _ a b) (by norm_num)
              (Vt_memLp hR hε (htk_bd k) (hg_mem s i b)) (hg_mem s i a)
          rw [hpt, integral_add (hint1.const_mul _) (integrable_finsetSum Finset.univ fun b _ => hint2 b),
            integral_const_mul, integral_finsetSum Finset.univ fun b _ => hint2 b]
          have hadj1 : (∫ y, ((∑ b : Fin 3, matMInv R ε (tk k) (PhiNInv R ε (tk k) y i) a b *
              (jacGradCoeff R ε (tk k) (PhiNInv R ε (tk k) y i) / jac1 R ε (tk k) (PhiNInv R ε (tk k) y i)) *
              (PhiNInv R ε (tk k) y i) b : ℝ) : ℂ) * star (Vt R ε (tk k) (ψ s) y) * g s i a y).re =
              (∫ x, ((∑ b : Fin 3, matMInv R ε (tk k) (x i) a b *
                (jacGradCoeff R ε (tk k) (x i) / jac1 R ε (tk k) (x i)) * (x i) b : ℝ) : ℂ) *
                star (Ut R ε (tk k) (g s i a) x) * ψ s x).re := by
            have h1 := Ut_adjoint_Vt_mul hR hε (htk_bd k)
              (fun y => ∑ b : Fin 3, matMInv R ε (tk k) (PhiNInv R ε (tk k) y i) a b *
                (jacGradCoeff R ε (tk k) (PhiNInv R ε (tk k) y i) / jac1 R ε (tk k) (PhiNInv R ε (tk k) y i)) *
                (PhiNInv R ε (tk k) y i) b) (ψ s) (g s i a)
            simp only [PhiNInv_PhiN hR hε (htk_bd k)] at h1
            rw [h1]
            have hconj : ∫ x, ((∑ b : Fin 3, matMInv R ε (tk k) (x i) a b *
                (jacGradCoeff R ε (tk k) (x i) / jac1 R ε (tk k) (x i)) * (x i) b : ℝ) : ℂ) *
                star (ψ s x) * Ut R ε (tk k) (g s i a) x =
                star (∫ x, ((∑ b : Fin 3, matMInv R ε (tk k) (x i) a b *
                  (jacGradCoeff R ε (tk k) (x i) / jac1 R ε (tk k) (x i)) * (x i) b : ℝ) : ℂ) *
                  star (Ut R ε (tk k) (g s i a) x) * ψ s x) := by
              rw [Complex.star_def, ← integral_conj]
              congr 1; ext x
              simp only [map_mul, Complex.conj_ofReal,
                RingHomCompTriple.comp_apply, RingHom.id_apply]
              ring
            rw [hconj, Complex.star_def, Complex.conj_re]
          have hadj2 : ∀ b : Fin 3,
              (∫ y, ((matMInv R ε (tk k) (PhiNInv R ε (tk k) y i) a b : ℝ) : ℂ) *
                star (Vt R ε (tk k) (g s i b) y) * g s i a y).re =
              (∫ x, ((matMInv R ε (tk k) (x i) a b : ℝ) : ℂ) *
                star (Ut R ε (tk k) (g s i a) x) * g s i b x).re := fun b => by
            have h1 := Ut_adjoint_Vt_mul hR hε (htk_bd k)
              (fun y => matMInv R ε (tk k) (PhiNInv R ε (tk k) y i) a b) (g s i b) (g s i a)
            simp only [PhiNInv_PhiN hR hε (htk_bd k)] at h1
            rw [h1]
            have hconj : ∫ x, ((matMInv R ε (tk k) (x i) a b : ℝ) : ℂ) *
                star (g s i b x) * Ut R ε (tk k) (g s i a) x =
                star (∫ x, ((matMInv R ε (tk k) (x i) a b : ℝ) : ℂ) *
                  star (Ut R ε (tk k) (g s i a) x) * g s i b x) := by
              rw [Complex.star_def, ← integral_conj]
              congr 1; ext x
              simp only [map_mul, Complex.conj_ofReal,
                RingHomCompTriple.comp_apply, RingHom.id_apply]
              ring
            rw [hconj, Complex.star_def, Complex.conj_re]
          simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, Complex.re_sum, hadj1, hadj2]
        simp_rw [hU_split, hV_split]
        have hswap : (∑ a : Fin 3, ∑ b : Fin 3, (∫ x, ((matMInv R ε (tk k) (x i) a b : ℝ) : ℂ) *
            star (Ut R ε (tk k) (g s i a) x) * g s i b x).re) =
            ∑ a : Fin 3, ∑ b : Fin 3, (∫ x, ((matMInv R ε (tk k) (x i) a b : ℝ) : ℂ) *
              star (Ut R ε (tk k) (g s i b) x) * g s i a x).re := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          have hsymm : ∀ y : E3, matMInv R ε (tk k) y b a = matMInv R ε (tk k) y a b := fun y => by
            by_cases hab : a = b <;> simp [matMInv, hab, eq_comm, mul_comm]
          simp_rw [hsymm]
        have hcomb : ∀ a b : Fin 3,
            ((∫ x, ((matM R ε (tk k) (x i) a b : ℝ) : ℂ) * star (Ut R ε (tk k) (g s i b) x) * g s i a x).re -
              (∫ x, ((matMInv R ε (tk k) (x i) a b : ℝ) : ℂ) * star (Ut R ε (tk k) (g s i b) x) * g s i a x).re) /
                (2 * tk k) =
            (∫ x, (((matM R ε (tk k) (x i) a b - matMInv R ε (tk k) (x i) a b) / (2 * tk k) : ℝ) : ℂ) *
              star (Ut R ε (tk k) (g s i b) x) * g s i a x).re := by
          intro a b
          have hintA := hmul_int (hmk_c k i a b) (fun x => matM_bound hR hε (htk_bd k) (x i) a b)
            (by norm_num) (Ut_memLp hR hε (htk_bd k) (hg_mem s i b)) (hg_mem s i a)
          have hintB := hmul_int (hminvk_c k i a b) (fun x => matMInv_bound hR hε (htk_bd k) (x i) a b)
            (by norm_num) (Ut_memLp hR hε (htk_bd k) (hg_mem s i b)) (hg_mem s i a)
          have hsub_int := (integral_sub hintA hintB).symm
          have hrew : (fun x => (((matM R ε (tk k) (x i) a b - matMInv R ε (tk k) (x i) a b) / (2 * tk k) : ℝ) : ℂ) *
              star (Ut R ε (tk k) (g s i b) x) * g s i a x) =
              fun x => (((2 * tk k)⁻¹ : ℝ) : ℂ) *
                (((matM R ε (tk k) (x i) a b : ℝ) : ℂ) * star (Ut R ε (tk k) (g s i b) x) * g s i a x -
                  ((matMInv R ε (tk k) (x i) a b : ℝ) : ℂ) * star (Ut R ε (tk k) (g s i b) x) * g s i a x) := by
            ext x; push_cast; ring
          rw [hrew, integral_const_mul, ← hsub_int, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.sub_re]
          ring
        have htkne := htk_ne k
        have hstep1 : ∀ (A B C D : Fin 3 → ℝ),
            (1 / 2 : ℝ) * ∑ a : Fin 3, ((tk k / 2 * A a + B a) - (-(tk k / 2) * C a + D a)) / tk k =
              ((∑ a : Fin 3, B a) - (∑ a : Fin 3, D a)) / (2 * tk k) +
              (1 / 4 : ℝ) * (∑ a : Fin 3, A a) + (1 / 4 : ℝ) * (∑ a : Fin 3, C a) := by
          intro A B C D
          have hterm : ∀ a : Fin 3, (1 / 2 : ℝ) * (((tk k / 2 * A a + B a) - (-(tk k / 2) * C a + D a)) / tk k) =
              (B a - D a) / (2 * tk k) + (1 / 4 : ℝ) * A a + (1 / 4 : ℝ) * C a := fun a => by
            field_simp [htkne]; ring
          rw [Finset.mul_sum]
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
        calc (1 / 2 : ℝ) * ∑ a : Fin 3,
              ((tk k / 2 * (∫ x, ((jacGradCoeff R ε (tk k) (x i) / jac1 R ε (tk k) (x i) * (x i) a : ℝ) : ℂ) *
                  star (Ut R ε (tk k) (ψ s) x) * g s i a x).re +
                ∑ b : Fin 3, (∫ x, ((matM R ε (tk k) (x i) a b : ℝ) : ℂ) *
                  star (Ut R ε (tk k) (g s i b) x) * g s i a x).re) -
              (-(tk k / 2) * (∫ x, ((∑ b : Fin 3, matMInv R ε (tk k) (x i) a b *
                  (jacGradCoeff R ε (tk k) (x i) / jac1 R ε (tk k) (x i)) * (x i) b : ℝ) : ℂ) *
                  star (Ut R ε (tk k) (g s i a) x) * ψ s x).re +
                ∑ b : Fin 3, (∫ x, ((matMInv R ε (tk k) (x i) a b : ℝ) : ℂ) *
                  star (Ut R ε (tk k) (g s i a) x) * g s i b x).re)) / tk k
            = ((∑ a : Fin 3, ∑ b : Fin 3, (∫ x, ((matM R ε (tk k) (x i) a b : ℝ) : ℂ) *
                  star (Ut R ε (tk k) (g s i b) x) * g s i a x).re) -
                (∑ a : Fin 3, ∑ b : Fin 3, (∫ x, ((matMInv R ε (tk k) (x i) a b : ℝ) : ℂ) *
                  star (Ut R ε (tk k) (g s i a) x) * g s i b x).re)) / (2 * tk k) +
              (1 / 4 : ℝ) * ∑ a : Fin 3,
                (∫ x, ((jacGradCoeff R ε (tk k) (x i) / jac1 R ε (tk k) (x i) * (x i) a : ℝ) : ℂ) *
                  star (Ut R ε (tk k) (ψ s) x) * g s i a x).re +
              (1 / 4 : ℝ) * ∑ a : Fin 3,
                (∫ x, ((∑ b : Fin 3, matMInv R ε (tk k) (x i) a b *
                  (jacGradCoeff R ε (tk k) (x i) / jac1 R ε (tk k) (x i)) * (x i) b : ℝ) : ℂ) *
                  star (Ut R ε (tk k) (g s i a) x) * ψ s x).re := hstep1 _ _ _ _
          _ = _ := by
              rw [hswap, ← Finset.sum_sub_distrib, Finset.sum_div]
              congr 2
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [← Finset.sum_sub_distrib, Finset.sum_div]
              refine Finset.sum_congr rfl fun b _ => hcomb a b
      simp_rw [hdecomp]
      have hL1 : Tendsto (fun k => ∑ a : Fin 3, ∑ b : Fin 3,
          (∫ x, (((matM R ε (tk k) (x i) a b - matMInv R ε (tk k) (x i) a b) / (2 * tk k) : ℝ) : ℂ) *
            star (Ut R ε (tk k) (g s i b) x) * g s i a x).re) atTop
          (nhds (∑ a : Fin 3, ∑ b : Fin 3,
            (∫ x, ((matDv R ε (x i) a b : ℝ) : ℂ) * star (g s i b x) * g s i a x).re)) := by
        refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => ?_
        exact hterm_lim_gen
          (fun k => ((hmk_c k i a b).sub (hminvk_c k i a b)).div_const (2 * tk k))
          (hmat_c i a b)
          (fun k x => matM_sub_matMInv_div_bound hR hε (htk_bd k) (htk_ne k) (x i) a b)
          (by simpa using htk_lim.abs.const_mul (8 * R ^ 2))
          (fun x => matDv_bound hR hε (x i) a b) (by positivity)
          (fun k => Ut_memLp hR hε (htk_bd k) (hg_mem s i b)) (hg_mem s i b) (hg_mem s i a)
          (Ut_tendsto_l2 hR hε htk_bd htk_lim (hg_mem s i b))
      have hL2 : Tendsto (fun k => (1 / 4 : ℝ) * ∑ a : Fin 3,
          (∫ x, ((jacGradCoeff R ε (tk k) (x i) / jac1 R ε (tk k) (x i) * (x i) a : ℝ) : ℂ) *
            star (Ut R ε (tk k) (ψ s) x) * g s i a x).re) atTop
          (nhds ((1 / 4 : ℝ) * ∑ a : Fin 3,
            (∫ x, ((divVGradCoeff R ε (x i) * (x i) a : ℝ) : ℂ) * star (ψ s x) * g s i a x).re)) := by
        refine (tendsto_finsetSum _ fun a _ => ?_).const_mul (1 / 4 : ℝ)
        exact hterm_lim_gen (fun k => hjgk_c k i a) (hdv_c i a)
          (fun k x => by
            have h1 := jacGrad_div_jac1_sub_divV_bound hR hε (htk_bd k) (x i) a
            rwa [sub_mul] at h1)
          (by simpa using htk_lim.abs.const_mul (200 * R))
          (fun x => divVGradCoeff_mul_bound hR hε (x i) a) (by norm_num)
          (fun k => Ut_memLp hR hε (htk_bd k) (hψ_mem s)) (hψ_mem s) (hg_mem s i a)
          (Ut_tendsto_l2 hR hε htk_bd htk_lim (hψ_mem s))
      have hL3 : Tendsto (fun k => (1 / 4 : ℝ) * ∑ a : Fin 3,
          (∫ x, ((∑ b : Fin 3, matMInv R ε (tk k) (x i) a b *
            (jacGradCoeff R ε (tk k) (x i) / jac1 R ε (tk k) (x i)) * (x i) b : ℝ) : ℂ) *
            star (Ut R ε (tk k) (g s i a) x) * ψ s x).re) atTop
          (nhds ((1 / 4 : ℝ) * ∑ a : Fin 3,
            (∫ x, ((divVGradCoeff R ε (x i) * (x i) a : ℝ) : ℂ) * star (ψ s x) * g s i a x).re)) := by
        refine (tendsto_finsetSum _ fun a _ => ?_).const_mul (1 / 4 : ℝ)
        have hconj : (∫ x, ((divVGradCoeff R ε (x i) * (x i) a : ℝ) : ℂ) * star (g s i a x) * ψ s x).re =
            (∫ x, ((divVGradCoeff R ε (x i) * (x i) a : ℝ) : ℂ) * star (ψ s x) * g s i a x).re := by
          have hc : ∫ x, ((divVGradCoeff R ε (x i) * (x i) a : ℝ) : ℂ) * star (g s i a x) * ψ s x =
              star (∫ x, ((divVGradCoeff R ε (x i) * (x i) a : ℝ) : ℂ) * star (ψ s x) * g s i a x) := by
            rw [Complex.star_def, ← integral_conj]
            congr 1; ext x
            simp only [map_mul, Complex.conj_ofReal,
              RingHomCompTriple.comp_apply, RingHom.id_apply]
            ring
          rw [hc, Complex.star_def, Complex.conj_re]
        rw [← hconj]
        exact hterm_lim_gen (Mk := fun k => 440 * R * |tk k|)
          (fun k => continuous_finsetSum Finset.univ fun b _ => by
            have hrew : (fun x : Fin N → E3 => matMInv R ε (tk k) (x i) a b *
                (jacGradCoeff R ε (tk k) (x i) / jac1 R ε (tk k) (x i)) * (x i) b) =
                fun x => matMInv R ε (tk k) (x i) a b *
                  (jacGradCoeff R ε (tk k) (x i) / jac1 R ε (tk k) (x i) * (x i) b) := by ext x; ring
            rw [hrew]; exact (hminvk_c k i a b).mul (hjgk_c k i b))
          (hdv_c i a)
          (fun k x => by
            have hsplit : (∑ b : Fin 3, matMInv R ε (tk k) (x i) a b *
                (jacGradCoeff R ε (tk k) (x i) / jac1 R ε (tk k) (x i)) * (x i) b) -
                divVGradCoeff R ε (x i) * (x i) a =
                (∑ b : Fin 3, (matMInv R ε (tk k) (x i) a b - (if a = b then 1 else 0)) *
                  (jacGradCoeff R ε (tk k) (x i) / jac1 R ε (tk k) (x i) * (x i) b)) +
                (jacGradCoeff R ε (tk k) (x i) / jac1 R ε (tk k) (x i) - divVGradCoeff R ε (x i)) * (x i) a := by
              have h1 : (∑ b : Fin 3, (if a = b then (1 : ℝ) else 0) *
                  (jacGradCoeff R ε (tk k) (x i) / jac1 R ε (tk k) (x i) * (x i) b)) =
                  jacGradCoeff R ε (tk k) (x i) / jac1 R ε (tk k) (x i) * (x i) a := by
                rw [Finset.sum_eq_single a]
                · simp
                · intro b _ hba; simp [hba.symm]
                · intro h; exact absurd (Finset.mem_univ a) h
              simp_rw [sub_mul, Finset.sum_sub_distrib, h1]
              have h2 : ∀ b : Fin 3, matMInv R ε (tk k) (x i) a b *
                  (jacGradCoeff R ε (tk k) (x i) / jac1 R ε (tk k) (x i) * (x i) b) =
                  matMInv R ε (tk k) (x i) a b *
                  (jacGradCoeff R ε (tk k) (x i) / jac1 R ε (tk k) (x i)) * (x i) b := fun b => by ring
              simp_rw [h2]
              ring
            rw [hsplit]
            refine (abs_add_le _ _).trans ?_
            have hb1 : |∑ b : Fin 3, (matMInv R ε (tk k) (x i) a b - (if a = b then 1 else 0)) *
                (jacGradCoeff R ε (tk k) (x i) / jac1 R ε (tk k) (x i) * (x i) b)| ≤ 240 * R * |tk k| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              calc ∑ b : Fin 3, |(matMInv R ε (tk k) (x i) a b - (if a = b then 1 else 0)) *
                      (jacGradCoeff R ε (tk k) (x i) / jac1 R ε (tk k) (x i) * (x i) b)|
                  ≤ ∑ _b : Fin 3, (80 * R * |tk k|) := Finset.sum_le_sum fun b _ => by
                    rw [abs_mul]
                    have := mul_le_mul (matMInv_sub_id_bound hR hε (htk_bd k) (x i) a b)
                      (jacGrad_div_jac1_mul_bound hR hε (htk_bd k) (x i) b) (abs_nonneg _) (by positivity)
                    linarith
                _ = 240 * R * |tk k| := by simp; ring
            have hb2 := jacGrad_div_jac1_sub_divV_bound hR hε (htk_bd k) (x i) a
            linarith)
          (by simpa using htk_lim.abs.const_mul (440 * R))
          (fun x => divVGradCoeff_mul_bound hR hε (x i) a) (by norm_num)
          (fun k => Ut_memLp hR hε (htk_bd k) (hg_mem s i a)) (hg_mem s i a) (hψ_mem s)
          (Ut_tendsto_l2 hR hε htk_bd htk_lim (hg_mem s i a))
      have htot := (hL1.add hL2).add hL3
      have htarget : ((∑ a : Fin 3, ∑ b : Fin 3,
          (∫ x, ((matDv R ε (x i) a b : ℝ) : ℂ) * star (g s i b x) * g s i a x).re) +
        (1 / 4 : ℝ) * ∑ a : Fin 3,
          (∫ x, ((divVGradCoeff R ε (x i) * (x i) a : ℝ) : ℂ) * star (ψ s x) * g s i a x).re) +
        (1 / 4 : ℝ) * ∑ a : Fin 3,
          (∫ x, ((divVGradCoeff R ε (x i) * (x i) a : ℝ) : ℂ) * star (ψ s x) * g s i a x).re =
        (∑ a : Fin 3, ∑ b : Fin 3,
          (∫ x, ((matDv R ε (x i) a b : ℝ) : ℂ) * star (g s i b x) * g s i a x).re) +
        (1 / 2 : ℝ) * ∑ a : Fin 3,
          (∫ x, ((divVGradCoeff R ε (x i) * (x i) a : ℝ) : ℂ) * star (ψ s x) * g s i a x).re := by ring
      rwa [htarget] at htot
    have hrew_sum : ∀ k, (1 / 2 : ℝ) * ∑ s : Fin N → Fin 2, ∑ i : Fin N, ∑ a : Fin 3,
        ((∫ x, star (UtGrad R ε (tk k) (ψ s) (g s) i a x) * g s i a x).re -
          (∫ y, star (VtGrad R ε (tk k) (ψ s) (g s) i a y) * g s i a y).re) / tk k =
        ∑ s : Fin N → Fin 2, ∑ i : Fin N, (1 / 2 : ℝ) * ∑ a : Fin 3,
          ((∫ x, star (UtGrad R ε (tk k) (ψ s) (g s) i a x) * g s i a x).re -
            (∫ y, star (VtGrad R ε (tk k) (ψ s) (g s) i a y) * g s i a y).re) / tk k := fun k => by
      simp_rw [Finset.mul_sum]
    simp_rw [hrew_sum]
    exact tendsto_finsetSum _ fun s _ => tendsto_finsetSum _ fun i _ => hsi_lim s i
  -- Potential limit: converges to Repulsion_{R,ε} - Z * Nuclear_{R,ε}
  have hpot_lim : Tendsto (fun k => ∑ s : Fin N → Fin 2,
      ((∫ x, (potential Z x : ℂ) * star (Ut R ε (tk k) (ψ s) x) * ψ s x).re -
        (∫ y, (potential Z y : ℂ) * star (Vt R ε (tk k) (ψ s) y) * ψ s y).re) / tk k) atTop
      (nhds ((∑ s : Fin N → Fin 2, ∑ i : Fin N, ∑ j : Fin N,
        if i < j then
          ∫ x : Fin N → E3, (inner ℝ (vFn R ε (x i) - vFn R ε (x j)) (x i - x j) / ‖x i - x j‖ ^ 3) * ‖ψ s x‖ ^ 2
        else 0) -
        Z * ∑ s : Fin N → Fin 2, ∑ i : Fin N,
          ∫ x : Fin N → E3, (hFn R ε (x i) / ‖x i‖) * ‖ψ s x‖ ^ 2)) := by
    have hs_pot : ∀ s : Fin N → Fin 2,
        Tendsto (fun k => ((∫ x, (potential Z x : ℂ) * star (Ut R ε (tk k) (ψ s) x) * ψ s x).re -
            (∫ y, (potential Z y : ℂ) * star (Vt R ε (tk k) (ψ s) y) * ψ s y).re) / tk k) atTop
          (nhds ((∑ i : Fin N, ∑ j : Fin N, if i < j then
              ∫ x : Fin N → E3, (inner ℝ (vFn R ε (x i) - vFn R ε (x j)) (x i - x j) / ‖x i - x j‖ ^ 3) * ‖ψ s x‖ ^ 2
            else 0) -
            Z * ∑ i : Fin N, ∫ x : Fin N → E3, (hFn R ε (x i) / ‖x i‖) * ‖ψ s x‖ ^ 2)) := by
      intro s
      have hwg_s : ∀ φ : (Fin N → E3) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∀ i a,
          ∫ x, ψ s x * (fderiv ℝ φ x (dir i a) : ℂ) = -∫ x, g s i a x * (φ x : ℂ) :=
        fun φ hφ hφs i a => hψ_wg φ hφ hφs s i a
      have hV_mem : MemLp (fun x => (potential Z x : ℂ) * ψ s x) 2 :=
        memLp_potential_mul Z (hψ_mem s) (hg_mem s) hwg_s
      have hV_phi_mem : ∀ k, MemLp (fun x => (potential Z (PhiN R ε (tk k) x) : ℂ) * ψ s x) 2 := fun k => by
        have hV_Ut := memLp_potential_mul Z (Ut_memLp hR hε (htk_bd k) (hψ_mem s))
          (fun i a => UtGrad_memLp hR hε (htk_bd k) (hψ_mem s) (hg_mem s) i a)
          (fun η hη hηs i a => Ut_weakGrad hR hε (htk_bd k) (hψ_mem s) (hg_mem s) hwg_s η hη hηs i a)
        have hV_Vt := memLp_potential_mul Z (Vt_memLp hR hε (htk_bd k) (hψ_mem s))
          (fun i a => VtGrad_memLp hR hε (htk_bd k) (hψ_mem s) (hg_mem s) i a)
          (fun η hη hηs i a => Vt_weakGrad hR hε (htk_bd k) (hψ_mem s) (hg_mem s) hwg_s η hη hηs i a)
        have hUt_V_Vt : (fun x => (potential Z (PhiN R ε (tk k) x) : ℂ) * ψ s x) =
            Ut R ε (tk k) (fun y => (potential Z y : ℂ) * Vt R ε (tk k) (ψ s) y) := by
          ext x
          unfold Ut Vt
          dsimp only
          rw [PhiNInv_PhiN hR hε (htk_bd k)]
          have hsq_ne : Real.sqrt (JN R ε (tk k) x) ≠ 0 := (Real.sqrt_pos.mpr (JN_pos hR hε (htk_bd k) x)).ne'
          have h1 : ((Real.sqrt (JN R ε (tk k) x) : ℝ) : ℂ) * (((Real.sqrt (JN R ε (tk k) x))⁻¹ : ℝ) : ℂ) = 1 := by
            rw [← Complex.ofReal_mul, mul_inv_cancel₀ hsq_ne, Complex.ofReal_one]
          calc (potential Z (PhiN R ε (tk k) x) : ℂ) * ψ s x
              = ((Real.sqrt (JN R ε (tk k) x) : ℝ) : ℂ) * (((Real.sqrt (JN R ε (tk k) x))⁻¹ : ℝ) : ℂ) *
                  ((potential Z (PhiN R ε (tk k) x) : ℂ) * ψ s x) := by rw [h1, one_mul]
            _ = _ := by ring
        rw [hUt_V_Vt]
        exact Ut_memLp hR hε (htk_bd k) hV_Vt
      have hV_diff_eq : ∀ k,
          ((∫ x, (potential Z x : ℂ) * star (Ut R ε (tk k) (ψ s) x) * ψ s x).re -
            (∫ y, (potential Z y : ℂ) * star (Vt R ε (tk k) (ψ s) y) * ψ s y).re) / tk k =
          (∫ x, star (Ut R ε (tk k) (ψ s) x) *
            ((((potential Z x - potential Z (PhiN R ε (tk k) x)) / tk k : ℝ) : ℂ) * ψ s x)).re := by
        intro k
        have hadj := Ut_adjoint_Vt_mul hR hε (htk_bd k) (potential Z) (ψ s) (ψ s)
        have hconj : (∫ x, (potential Z (PhiN R ε (tk k) x) : ℂ) * star (ψ s x) * Ut R ε (tk k) (ψ s) x).re =
            (∫ x, (potential Z (PhiN R ε (tk k) x) : ℂ) * star (Ut R ε (tk k) (ψ s) x) * ψ s x).re := by
          have hc : ∫ x, (potential Z (PhiN R ε (tk k) x) : ℂ) * star (ψ s x) * Ut R ε (tk k) (ψ s) x =
              star (∫ x, (potential Z (PhiN R ε (tk k) x) : ℂ) * star (Ut R ε (tk k) (ψ s) x) * ψ s x) := by
            rw [Complex.star_def, ← integral_conj]
            congr 1; ext x
            simp only [map_mul, Complex.conj_ofReal,
              RingHomCompTriple.comp_apply, RingHom.id_apply]
            ring
          rw [hc, Complex.star_def, Complex.conj_re]
        rw [hadj, hconj]
        have hint1 : Integrable (fun x => (potential Z x : ℂ) * star (Ut R ε (tk k) (ψ s) x) * ψ s x) volume := by
          have : (fun x => (potential Z x : ℂ) * star (Ut R ε (tk k) (ψ s) x) * ψ s x) =
              fun x => star (Ut R ε (tk k) (ψ s) x) * ((potential Z x : ℂ) * ψ s x) := by ext x; ring
          rw [this]; exact integrable_star_mul (Ut_memLp hR hε (htk_bd k) (hψ_mem s)) hV_mem
        have hint2 : Integrable (fun x => (potential Z (PhiN R ε (tk k) x) : ℂ) * star (Ut R ε (tk k) (ψ s) x) * ψ s x) volume := by
          have : (fun x => (potential Z (PhiN R ε (tk k) x) : ℂ) * star (Ut R ε (tk k) (ψ s) x) * ψ s x) =
              fun x => star (Ut R ε (tk k) (ψ s) x) * ((potential Z (PhiN R ε (tk k) x) : ℂ) * ψ s x) := by ext x; ring
          rw [this]; exact integrable_star_mul (Ut_memLp hR hε (htk_bd k) (hψ_mem s)) (hV_phi_mem k)
        have hrew : (fun x => star (Ut R ε (tk k) (ψ s) x) *
            ((((potential Z x - potential Z (PhiN R ε (tk k) x)) / tk k : ℝ) : ℂ) * ψ s x)) =
            fun x => (((tk k)⁻¹ : ℝ) : ℂ) *
              ((potential Z x : ℂ) * star (Ut R ε (tk k) (ψ s) x) * ψ s x -
                (potential Z (PhiN R ε (tk k) x) : ℂ) * star (Ut R ε (tk k) (ψ s) x) * ψ s x) := by
          ext x; push_cast; ring
        rw [hrew, integral_const_mul, integral_sub hint1 hint2, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re]
        ring
      simp_rw [hV_diff_eq]
      let Wlim : (Fin N → E3) → ℝ := fun x =>
        (∑ i : Fin N, -(Z * (hFn R ε (x i) / ‖x i‖))) +
        ∑ i : Fin N, ∑ j : Fin N, if i < j then
          inner ℝ (vFn R ε (x i) - vFn R ε (x j)) (x i - x j) / ‖x i - x j‖ ^ 3
        else 0
      -- Majorant in L2 via Hardy inequality!
      have hdom_mem : MemLp (fun x : Fin N → E3 =>
          (∑ i : Fin N, ((2 * Z * R / ‖x i‖ : ℝ) : ℂ) * ψ s x) +
          ∑ i : Fin N, ∑ j : Fin N, if i < j then
            (((8 * R / 3) / ‖x i - x j‖ : ℝ) : ℂ) * ψ s x else 0) 2 := by
        refine (memLp_finsetSum Finset.univ fun i _ => ?_).add
          (memLp_finsetSum Finset.univ fun i _ => memLp_finsetSum Finset.univ fun j _ => ?_)
        · have hrew : (fun x : Fin N → E3 => ((2 * Z * R / ‖x i‖ : ℝ) : ℂ) * ψ s x) =
              fun x => ((2 * Z * R : ℝ) : ℂ) * (((1 / ‖x i‖ : ℝ) : ℂ) * ψ s x) := by
            ext x; push_cast; ring
          rw [hrew]; exact (memLp_inv_norm_mul (hψ_mem s) (hg_mem s) hwg_s i).const_mul _
        · split_ifs with hij
          · have hrew : (fun x : Fin N → E3 => (((8 * R / 3) / ‖x i - x j‖ : ℝ) : ℂ) * ψ s x) =
                fun x => ((8 * R / 3 : ℝ) : ℂ) * (((1 / ‖x i - x j‖ : ℝ) : ℂ) * ψ s x) := by
              ext x; push_cast; ring
            rw [hrew]; exact (memLp_inv_dist_mul (hψ_mem s) (hg_mem s) hwg_s hij).const_mul _
          · exact MemLp.zero
      let D : (Fin N → E3) → ℝ := fun x =>
        ((∑ i : Fin N, (2 * Z * R) / ‖x i‖) +
          ∑ i : Fin N, ∑ j : Fin N, if i < j then (8 * R / 3) / ‖x i - x j‖ else 0) * ‖ψ s x‖
      have hD_int : Integrable (fun x => D x ^ 2) volume := by
        have h1 : ∀ i : Fin N, Integrable (fun x : Fin N → E3 => ((2 * Z * R / ‖x i‖) * ‖ψ s x‖) ^ 2) volume := fun i => by
          have hm := (memLp_inv_norm_mul (hψ_mem s) (hg_mem s) hwg_s i).norm.integrable_sq.const_mul ((2 * Z * R) ^ 2)
          refine hm.congr (Eventually.of_forall fun x => ?_)
          dsimp only
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_one, abs_of_nonneg (norm_nonneg _)]
          ring
        have h2 : ∀ i j : Fin N, i < j →
            Integrable (fun x : Fin N → E3 => (((8 * R / 3) / ‖x i - x j‖) * ‖ψ s x‖) ^ 2) volume := fun i j hij => by
          have hm := (memLp_inv_dist_mul (hψ_mem s) (hg_mem s) hwg_s hij).norm.integrable_sq.const_mul ((8 * R / 3) ^ 2)
          refine hm.congr (Eventually.of_forall fun x => ?_)
          dsimp only
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_one, abs_of_nonneg (norm_nonneg _)]
          ring
        have hD_mem : MemLp D 2 := by
          have hD_eq : D = (fun x => ∑ i : Fin N, (2 * Z * R / ‖x i‖) * ‖ψ s x‖) +
              (fun x => ∑ i : Fin N, ∑ j : Fin N, if i < j then ((8 * R / 3) / ‖x i - x j‖) * ‖ψ s x‖ else 0) := by
            ext x; dsimp only [D]; rw [Pi.add_apply, add_mul, Finset.sum_mul, Finset.sum_mul]
            congr 1; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
          rw [hD_eq]
          have hm1 : ∀ i : Fin N, MemLp (fun x : Fin N → E3 => (2 * Z * R / ‖x i‖) * ‖ψ s x‖) 2 := fun i => by
            refine (memLp_two_iff_integrable_sq_norm ?_).mpr ?_
            · exact ((measurable_const.div (continuous_apply i : Continuous (fun x : Fin N → E3 => x i)).norm.measurable).aestronglyMeasurable.mul
                (hψ_mem s).aestronglyMeasurable.norm)
            · refine (h1 i).congr (Eventually.of_forall fun x => ?_)
              dsimp only; rw [Real.norm_of_nonneg (by positivity)]
          have hm2 : ∀ i j : Fin N, MemLp (fun x : Fin N → E3 => if i < j then ((8 * R / 3) / ‖x i - x j‖) * ‖ψ s x‖ else 0) 2 := fun i j => by
            split_ifs with hij
            · refine (memLp_two_iff_integrable_sq_norm ?_).mpr ?_
              · exact ((measurable_const.div ((continuous_apply i).sub (continuous_apply j)).norm.measurable).aestronglyMeasurable.mul
                  (hψ_mem s).aestronglyMeasurable.norm)
              · refine (h2 i j hij).congr (Eventually.of_forall fun x => ?_)
                dsimp only; rw [Real.norm_of_nonneg (by positivity)]
            · exact MemLp.zero
          have hsum1 : MemLp (fun x => ∑ i : Fin N, (2 * Z * R / ‖x i‖) * ‖ψ s x‖) 2 :=
            memLp_finsetSum Finset.univ fun i _ => hm1 i
          have hsum2 : MemLp (fun x => ∑ i : Fin N, ∑ j : Fin N, if i < j then ((8 * R / 3) / ‖x i - x j‖) * ‖ψ s x‖ else 0) 2 :=
            memLp_finsetSum Finset.univ fun i _ => memLp_finsetSum Finset.univ fun j _ => hm2 i j
          exact hsum1.add hsum2
        exact (hD_mem.norm.integrable_sq).congr (Eventually.of_forall fun x => by
          dsimp only
          rw [Real.norm_of_nonneg (by
            dsimp only [D]
            refine mul_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity))
              (norm_nonneg _))])
      have hdom_k : ∀ k x, |(potential Z x - potential Z (PhiN R ε (tk k) x)) / tk k| * ‖ψ s x‖ ≤ D x := by
        intro k x
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hsplit : (potential Z x - potential Z (PhiN R ε (tk k) x)) / tk k =
            (∑ i : Fin N, Z * ((-(1 / ‖x i‖) - -(1 / ‖phi1 R ε (tk k) (x i)‖)) / tk k)) +
            ∑ i : Fin N, ∑ j : Fin N, if i < j then
              (1 / ‖x i - x j‖ - 1 / ‖phi1 R ε (tk k) (x i) - phi1 R ε (tk k) (x j)‖) / tk k
            else 0 := by
          unfold potential PhiN
          simp only [dist_eq_norm, add_sub_add_comm, ← Finset.sum_sub_distrib, add_div, Finset.sum_div]
          congr 1
          · refine Finset.sum_congr rfl fun i _ => by ring
          · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> simp
        rw [hsplit]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [nuclear_diff_eq hR hε (htk_bd k) (htk_ne k) (x i), abs_mul, abs_of_nonneg hZ, abs_neg,
            abs_div, abs_of_pos (hFn_pos hR hε _), abs_mul,
            abs_of_pos (by linarith [(alpha1_bounds hR hε (htk_bd k) (x i)).1] : 0 < alpha1 R ε (tk k) (x i)),
            abs_of_nonneg (norm_nonneg _)]
          by_cases hxi : ‖x i‖ = 0
          · simp [hxi]
          · have hxi_pos : 0 < ‖x i‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxi)
            have ha := (alpha1_bounds hR hε (htk_bd k) (x i)).1
            have hh := (hFn_lt_R hR hε (x i)).le
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hxi_pos]
            have h1 : Z * hFn R ε (x i) * ‖x i‖ ≤ Z * R * ‖x i‖ := by gcongr
            have h2 : 2 * Z * R * (7 / 8 * ‖x i‖) ≤ 2 * Z * R * (alpha1 R ε (tk k) (x i) * ‖x i‖) := by gcongr
            nlinarith [mul_nonneg hZ hR.le]
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
          split_ifs
          · exact pair_diff_bound hR hε (htk_bd k) (htk_ne k) (x i) (x j)
          · simp
      have hWlim_pt : ∀ x, Tendsto (fun k => (potential Z x - potential Z (PhiN R ε (tk k) x)) / tk k)
          atTop (nhds (Wlim x)) := by
        intro x
        have hsplit : ∀ k, (potential Z x - potential Z (PhiN R ε (tk k) x)) / tk k =
            (∑ i : Fin N, -(Z * (hFn R ε (x i) / (alpha1 R ε (tk k) (x i) * ‖x i‖)))) +
            ∑ i : Fin N, ∑ j : Fin N, if i < j then
              (1 / ‖x i - x j‖ - 1 / ‖phi1 R ε (tk k) (x i) - phi1 R ε (tk k) (x j)‖) / tk k
            else 0 := fun k => by
          unfold potential PhiN
          simp only [dist_eq_norm, add_sub_add_comm, ← Finset.sum_sub_distrib, add_div, Finset.sum_div]
          congr 1
          · refine Finset.sum_congr rfl fun i _ => ?_
            have h := nuclear_diff_eq hR hε (htk_bd k) (htk_ne k) (x i)
            have : (-(Z / ‖x i‖) - -(Z / ‖phi1 R ε (tk k) (x i)‖)) / tk k =
                Z * ((-(1 / ‖x i‖) - -(1 / ‖phi1 R ε (tk k) (x i)‖)) / tk k) := by ring
            rw [this, h]; ring
          · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> simp
        simp_rw [hsplit]
        refine (tendsto_finsetSum _ fun i _ => ?_).add
          (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_)
        · have ha_t : Tendsto (fun k => alpha1 R ε (tk k) (x i)) atTop (nhds 1) := by
            unfold alpha1; simpa using tendsto_const_nhds.add (htk_lim.mul_const (hFn R ε (x i)))
          have hdiv_t : Tendsto (fun k => hFn R ε (x i) / (alpha1 R ε (tk k) (x i) * ‖x i‖)) atTop
              (nhds (hFn R ε (x i) / ‖x i‖)) := by
            by_cases hxi : ‖x i‖ = 0
            · simp [hxi]
            · have h1 : Tendsto (fun k => hFn R ε (x i) / (alpha1 R ε (tk k) (x i) * ‖x i‖)) atTop
                  (nhds (hFn R ε (x i) / (1 * ‖x i‖))) :=
                (tendsto_const_nhds (x := hFn R ε (x i))).div (ha_t.mul_const ‖x i‖) (by simpa using hxi)
              simpa using h1
          exact (hdiv_t.const_mul Z).neg
        · split_ifs
          · exact pair_diff_tendsto hR hε htk_bd htk_ne htk_lim (x i) (x j)
          · exact tendsto_const_nhds
      have hWlim_mem : MemLp (fun x => (Wlim x : ℂ) * ψ s x) 2 := by
        have hWlim_meas : Measurable Wlim := by
          unfold Wlim
          refine (Finset.measurable_sum Finset.univ fun i _ => ?_).add
            (Finset.measurable_sum Finset.univ fun i _ => Finset.measurable_sum Finset.univ fun j _ => ?_)
          · exact (measurable_const.mul (((hFn_continuous hR hε).measurable.comp (measurable_pi_apply i)).div
              (continuous_apply i : Continuous (fun x : Fin N → E3 => x i)).norm.measurable)).neg
          · split_ifs
            · have hv_c : Continuous (vFn R ε) := (hFn_continuous hR hε).smul continuous_id
              have hv_sub : Continuous (fun x : Fin N → E3 => vFn R ε (x i) - vFn R ε (x j)) :=
                (hv_c.comp (continuous_apply i)).sub (hv_c.comp (continuous_apply j))
              have hx_sub : Continuous (fun x : Fin N → E3 => x i - x j) :=
                (continuous_apply i).sub (continuous_apply j)
              exact (hv_sub.inner hx_sub).measurable.div (hx_sub.norm.pow 3).measurable
            · exact measurable_const
        refine (memLp_two_iff_integrable_sq_norm
          ((Complex.continuous_ofReal.measurable.comp hWlim_meas).aestronglyMeasurable.mul
            (hψ_mem s).aestronglyMeasurable)).mpr ?_
        refine Integrable.mono' hD_int
          (((Complex.continuous_ofReal.measurable.comp hWlim_meas).aestronglyMeasurable.mul
            (hψ_mem s).aestronglyMeasurable).norm.pow 2) (Eventually.of_forall fun x => ?_)
        change ‖‖(Wlim x : ℂ) * ψ s x‖ ^ 2‖ ≤ D x ^ 2
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hle_D : |Wlim x| * ‖ψ s x‖ ≤ D x :=
          le_of_tendsto ((hWlim_pt x).abs.mul_const ‖ψ s x‖) (Eventually.of_forall fun k => hdom_k k x)
        exact pow_le_pow_left₀ (by positivity) hle_D 2
      have hW_diff_mem : ∀ k, MemLp (fun x => (((potential Z x - potential Z (PhiN R ε (tk k) x)) / tk k : ℝ) : ℂ) * ψ s x) 2 := fun k => by
        have hrew : (fun x => (((potential Z x - potential Z (PhiN R ε (tk k) x)) / tk k : ℝ) : ℂ) * ψ s x) =
            fun x => (((tk k)⁻¹ : ℝ) : ℂ) * ((potential Z x : ℂ) * ψ s x - (potential Z (PhiN R ε (tk k) x) : ℂ) * ψ s x) := by
          ext x; push_cast; ring
        rw [hrew]; exact (hV_mem.sub (hV_phi_mem k)).const_mul _
      have ht_W : Tendsto (fun k => ∫ x, ‖(((potential Z x - potential Z (PhiN R ε (tk k) x)) / tk k : ℝ) : ℂ) * ψ s x -
          (Wlim x : ℂ) * ψ s x‖ ^ 2) atTop (nhds 0) := by
        have h0 : ∫ _x : Fin N → E3, (0 : ℝ) = 0 := integral_zero _ _
        rw [← h0]
        refine tendsto_integral_of_dominated_convergence (fun x => 4 * D x ^ 2)
          (fun k => ((hW_diff_mem k).sub hWlim_mem).aestronglyMeasurable.norm.pow 2)
          (hD_int.const_mul 4) (fun k => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
        · rw [Real.norm_of_nonneg (sq_nonneg _), ← sub_mul, ← Complex.ofReal_sub, norm_mul,
            Complex.norm_real, Real.norm_eq_abs]
          have hle_D : |Wlim x| * ‖ψ s x‖ ≤ D x :=
            le_of_tendsto ((hWlim_pt x).abs.mul_const ‖ψ s x‖) (Eventually.of_forall fun m => hdom_k m x)
          have htri : |(potential Z x - potential Z (PhiN R ε (tk k) x)) / tk k - Wlim x| * ‖ψ s x‖ ≤ 2 * D x := by
            have := abs_sub ((potential Z x - potential Z (PhiN R ε (tk k) x)) / tk k) (Wlim x)
            have hmul := mul_le_mul_of_nonneg_right this (norm_nonneg (ψ s x))
            linarith [hdom_k k x, hle_D]
          have hsq := pow_le_pow_left₀ (by positivity) htri 2
          linarith
        · have hsub := ((Complex.continuous_ofReal.continuousAt.tendsto.comp (hWlim_pt x)).mul_const (ψ s x)).sub
            (tendsto_const_nhds (x := (Wlim x : ℂ) * ψ s x))
          simpa using (hsub.norm).pow 2
      have ht_pair := Complex.continuous_re.continuousAt.tendsto.comp
        (tendsto_integral_star_mul_both
          (fun k => Ut_memLp hR hε (htk_bd k) (hψ_mem s)) (hψ_mem s)
          hW_diff_mem hWlim_mem (Ut_tendsto_l2 hR hε htk_bd htk_lim (hψ_mem s)) ht_W)
      have hWlim_val : (∫ x, star (ψ s x) * ((Wlim x : ℂ) * ψ s x)).re =
          (∑ i : Fin N, ∑ j : Fin N, if i < j then
              ∫ x : Fin N → E3, (inner ℝ (vFn R ε (x i) - vFn R ε (x j)) (x i - x j) / ‖x i - x j‖ ^ 3) * ‖ψ s x‖ ^ 2
            else 0) -
          Z * ∑ i : Fin N, ∫ x : Fin N → E3, (hFn R ε (x i) / ‖x i‖) * ‖ψ s x‖ ^ 2 := by
        have hint_tot : Integrable (fun x => star (ψ s x) * ((Wlim x : ℂ) * ψ s x)) volume :=
          integrable_star_mul (hψ_mem s) hWlim_mem
        rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_tot]
        have hre_pt : ∀ x, Complex.reCLM (star (ψ s x) * ((Wlim x : ℂ) * ψ s x)) = Wlim x * ‖ψ s x‖ ^ 2 := fun x => by
          simp only [Complex.reCLM_apply, Complex.star_def, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.sq_norm,
            Complex.normSq_apply]
          ring
        simp_rw [hre_pt]
        have hint_nuc : ∀ i : Fin N, Integrable (fun x : Fin N → E3 => (hFn R ε (x i) / ‖x i‖) * ‖ψ s x‖ ^ 2) volume := fun i => by
          have hm1 : MemLp (fun x : Fin N → E3 => ((1 / ‖x i‖ : ℝ) : ℂ) * ψ s x) 2 :=
            memLp_inv_norm_mul (hψ_mem s) (hg_mem s) hwg_s i
          have hint_bd : Integrable (fun x : Fin N → E3 => R * (‖((1 / ‖x i‖ : ℝ) : ℂ) * ψ s x‖ * ‖ψ s x‖)) volume :=
            ((integrable_star_mul hm1 (hψ_mem s)).norm.congr (Eventually.of_forall fun x => by
              simp)).const_mul R
          refine Integrable.mono' hint_bd ?_ (Eventually.of_forall fun x => ?_)
          · exact (((hFn_continuous hR hε).measurable.comp (measurable_pi_apply i)).div
              (continuous_apply i : Continuous (fun x : Fin N → E3 => x i)).norm.measurable).aestronglyMeasurable.mul
              ((hψ_mem s).aestronglyMeasurable.norm.pow 2)
          · rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (hFn_pos hR hε _).le (norm_nonneg _)) (sq_nonneg _)),
              norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_one, abs_of_nonneg (norm_nonneg _)]
            have hh := (hFn_lt_R hR hε (x i)).le
            by_cases hxi : ‖x i‖ = 0
            · simp [hxi]
            · have : hFn R ε (x i) / ‖x i‖ * ‖ψ s x‖ ^ 2 ≤ R / ‖x i‖ * ‖ψ s x‖ ^ 2 := by gcongr
              calc hFn R ε (x i) / ‖x i‖ * ‖ψ s x‖ ^ 2 ≤ R / ‖x i‖ * ‖ψ s x‖ ^ 2 := this
                _ = R * (1 / ‖x i‖ * ‖ψ s x‖ * ‖ψ s x‖) := by ring
        have hint_pair : ∀ i j : Fin N, Integrable (fun x : Fin N → E3 =>
            if i < j then (inner ℝ (vFn R ε (x i) - vFn R ε (x j)) (x i - x j) / ‖x i - x j‖ ^ 3) * ‖ψ s x‖ ^ 2 else 0) volume := fun i j => by
          split_ifs with hij
          · have hm1 := memLp_inv_dist_mul (hψ_mem s) (hg_mem s) hwg_s hij
            have hint_bd : Integrable (fun x : Fin N → E3 => (2 * R) * (‖((1 / ‖x i - x j‖ : ℝ) : ℂ) * ψ s x‖ * ‖ψ s x‖)) volume :=
              ((integrable_star_mul hm1 (hψ_mem s)).norm.congr (Eventually.of_forall fun x => by
                simp)).const_mul (2 * R)
            refine Integrable.mono' hint_bd ?_ (Eventually.of_forall fun x => ?_)
            · have hv_c : Continuous (vFn R ε) := (hFn_continuous hR hε).smul continuous_id
              have hv_sub : Continuous (fun x : Fin N → E3 => vFn R ε (x i) - vFn R ε (x j)) :=
                (hv_c.comp (continuous_apply i)).sub (hv_c.comp (continuous_apply j))
              have hx_sub : Continuous (fun x : Fin N → E3 => x i - x j) :=
                (continuous_apply i).sub (continuous_apply j)
              exact (((hv_sub.inner hx_sub).measurable.div (hx_sub.norm.pow 3).measurable).aestronglyMeasurable).mul
                ((hψ_mem s).aestronglyMeasurable.norm.pow 2)
            · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖ψ s x‖), norm_mul, Complex.norm_real,
                Real.norm_eq_abs, abs_div 1 ‖x i - x j‖, abs_one, abs_of_nonneg (norm_nonneg (x i - x j))]
              by_cases hxy : x i = x j
              · simp [hxy]
              · have hpos : 0 < ‖x i - x j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
                have hcs : |inner ℝ (vFn R ε (x i) - vFn R ε (x j)) (x i - x j)| ≤ 2 * R * ‖x i - x j‖ ^ 2 := by
                  have h1 := abs_real_inner_le_norm (vFn R ε (x i) - vFn R ε (x j)) (x i - x j)
                  have h2 := vFn_lipschitz hR hε (x i) (x j)
                  have h3 := mul_le_mul_of_nonneg_right h2 hpos.le
                  linarith
                rw [abs_div, abs_of_pos (pow_pos hpos 3)]
                have hle : |inner ℝ (vFn R ε (x i) - vFn R ε (x j)) (x i - x j)| / ‖x i - x j‖ ^ 3 ≤
                    (2 * R) / ‖x i - x j‖ := by
                  rw [div_le_div_iff₀ (pow_pos hpos 3) hpos]
                  calc |inner ℝ (vFn R ε (x i) - vFn R ε (x j)) (x i - x j)| * ‖x i - x j‖
                      ≤ (2 * R * ‖x i - x j‖ ^ 2) * ‖x i - x j‖ := mul_le_mul_of_nonneg_right hcs hpos.le
                    _ = 2 * R * ‖x i - x j‖ ^ 3 := by ring
                calc |inner ℝ (vFn R ε (x i) - vFn R ε (x j)) (x i - x j)| / ‖x i - x j‖ ^ 3 * ‖ψ s x‖ ^ 2
                    ≤ (2 * R) / ‖x i - x j‖ * ‖ψ s x‖ ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg _)
                  _ = 2 * R * (1 / ‖x i - x j‖ * ‖ψ s x‖ * ‖ψ s x‖) := by ring
          · exact integrable_zero _ _ _
        have hW_expand : (fun x => Wlim x * ‖ψ s x‖ ^ 2) =
            fun x => (∑ i : Fin N, -(Z * ((hFn R ε (x i) / ‖x i‖) * ‖ψ s x‖ ^ 2))) +
              ∑ i : Fin N, ∑ j : Fin N, if i < j then
                (inner ℝ (vFn R ε (x i) - vFn R ε (x j)) (x i - x j) / ‖x i - x j‖ ^ 3) * ‖ψ s x‖ ^ 2 else 0 := by
          ext x; dsimp only [Wlim]; rw [add_mul, Finset.sum_mul, Finset.sum_mul]
          congr 1
          · refine Finset.sum_congr rfl fun i _ => by ring
          · refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
        rw [hW_expand]
        have hneg_int : ∀ i : Fin N, Integrable (fun x : Fin N → E3 => -(Z * ((hFn R ε (x i) / ‖x i‖) * ‖ψ s x‖ ^ 2))) volume :=
          fun i => ((hint_nuc i).const_mul Z).neg
        have hI1 : Integrable (fun x => ∑ i : Fin N, -(Z * ((hFn R ε (x i) / ‖x i‖) * ‖ψ s x‖ ^ 2))) volume :=
          integrable_finsetSum Finset.univ fun i _ => hneg_int i
        have hI2 : Integrable (fun x => ∑ i : Fin N, ∑ j : Fin N, if i < j then
            (inner ℝ (vFn R ε (x i) - vFn R ε (x j)) (x i - x j) / ‖x i - x j‖ ^ 3) * ‖ψ s x‖ ^ 2 else 0) volume :=
          integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ => hint_pair i j
        rw [integral_add hI1 hI2,
          integral_finsetSum Finset.univ (fun i _ => hneg_int i),
          integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ fun j _ => hint_pair i j)]
        simp_rw [integral_neg, integral_const_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
        have hinner : ∀ i : Fin N,
            (∫ x, ∑ j : Fin N, if i < j then
              (inner ℝ (vFn R ε (x i) - vFn R ε (x j)) (x i - x j) / ‖x i - x j‖ ^ 3) * ‖ψ s x‖ ^ 2 else 0) =
            ∑ j : Fin N, if i < j then
              ∫ x, (inner ℝ (vFn R ε (x i) - vFn R ε (x j)) (x i - x j) / ‖x i - x j‖ ^ 3) * ‖ψ s x‖ ^ 2 else 0 := fun i => by
          rw [integral_finsetSum Finset.univ fun j _ => hint_pair i j]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
        simp_rw [hinner]
        ring
      rwa [hWlim_val] at ht_pair
    have ht_sum := tendsto_finsetSum Finset.univ fun s _ => hs_pot s
    simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum] using ht_sum
  have htot_lim := hkin_lim.add hpot_lim
  have htot_zero : (∑ s : Fin N → Fin 2, ∑ i : Fin N,
      ((∑ a : Fin 3, ∑ b : Fin 3,
          (∫ x, ((matDv R ε (x i) a b : ℝ) : ℂ) * star (g s i b x) * g s i a x).re) +
        (1 / 2 : ℝ) * ∑ a : Fin 3,
          (∫ x, ((divVGradCoeff R ε (x i) * (x i) a : ℝ) : ℂ) * star (ψ s x) * g s i a x).re)) +
    ((∑ s : Fin N → Fin 2, ∑ i : Fin N, ∑ j : Fin N,
      if i < j then
        ∫ x : Fin N → E3, (inner ℝ (vFn R ε (x i) - vFn R ε (x j)) (x i - x j) / ‖x i - x j‖ ^ 3) * ‖ψ s x‖ ^ 2
      else 0) -
      Z * ∑ s : Fin N → Fin 2, ∑ i : Fin N,
        ∫ x : Fin N → E3, (hFn R ε (x i) / ‖x i‖) * ‖ψ s x‖ ^ 2) = 0 :=
    tendsto_nhds_unique htot_lim (tendsto_const_nhds.congr fun k => (hcomm_zero k).symm)
  have hkin_nn : 0 ≤ ∑ s : Fin N → Fin 2, ∑ i : Fin N,
      ((∑ a : Fin 3, ∑ b : Fin 3,
          (∫ x, ((matDv R ε (x i) a b : ℝ) : ℂ) * star (g s i b x) * g s i a x).re) +
        (1 / 2 : ℝ) * ∑ a : Fin 3,
          (∫ x, ((divVGradCoeff R ε (x i) * (x i) a : ℝ) : ℂ) * star (ψ s x) * g s i a x).re) :=
    Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun i _ =>
      kinetic_N_nonneg_h1 hR hε (hψ_mem s) (hg_mem s) (fun φ hφ hφs j a => hψ_wg φ hφ hφs s j a) i
  linarith

/- Section 4E: Single-sequence Fatou (R_n = n + 1, ε_n = 1 / (n + 1)) → c ≤ N * Z -/

private lemma vFn_pair_nonneg {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (x y : E3) :
    0 ≤ inner ℝ (vFn R ε x - vFn R ε y) (x - y) / ‖x - y‖ ^ 3 := by
  refine div_nonneg ?_ (pow_nonneg (norm_nonneg _) 3)
  have hinner : inner ℝ (vFn R ε x - vFn R ε y) (x - y) =
      hFn R ε x * ‖x‖ ^ 2 + hFn R ε y * ‖y‖ ^ 2 - (hFn R ε x + hFn R ε y) * inner ℝ x y := by
    unfold vFn
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real, real_inner_self_eq_norm_sq, real_inner_comm y x]
    ring
  rw [hinner]
  have hcs : inner ℝ x y ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
  have hhpos : 0 < hFn R ε x + hFn R ε y := add_pos (hFn_pos hR hε x) (hFn_pos hR hε y)
  have h1 : (hFn R ε x * ‖x‖ - hFn R ε y * ‖y‖) * (‖x‖ - ‖y‖) ≤
      hFn R ε x * ‖x‖ ^ 2 + hFn R ε y * ‖y‖ ^ 2 - (hFn R ε x + hFn R ε y) * inner ℝ x y := by
    nlinarith [mul_le_mul_of_nonneg_left hcs hhpos.le]
  refine le_trans ?_ h1
  have hmono : ∀ a b : E3, ‖a‖ ≤ ‖b‖ → hFn R ε a ≤ hFn R ε b := fun a b hab => by
    unfold hFn
    have hwa := wFn_pos hε a
    have hwb := wFn_pos hε b
    have hwle : wFn ε a ≤ wFn ε b := Real.sqrt_le_sqrt (by nlinarith [norm_nonneg a, norm_nonneg b])
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have : R * wFn ε a * (R + wFn ε b) - R * wFn ε b * (R + wFn ε a) = R ^ 2 * (wFn ε a - wFn ε b) := by ring
    nlinarith [sq_pos_of_pos hR]
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · have hh := hmono x y hxy
    have hprod : hFn R ε x * ‖x‖ ≤ hFn R ε y * ‖y‖ :=
      mul_le_mul hh hxy (norm_nonneg _) (hFn_pos hR hε y).le
    nlinarith
  · have hh := hmono y x hyx
    have hprod : hFn R ε y * ‖y‖ ≤ hFn R ε x * ‖x‖ :=
      mul_le_mul hh hyx (norm_nonneg _) (hFn_pos hR hε x).le
    nlinarith

private lemma ae_injective_config {N : ℕ} :
    ∀ᵐ x : Fin N → E3 ∂volume, Function.Injective x := by
  have hpair : ∀ i j : Fin N, i ≠ j → volume {x : Fin N → E3 | x i = x j} = 0 := by
    intro i j hij
    let eqSub : (Fin N → E3) ≃ᵐ (({k : Fin N // k = i} → E3) × ({k : Fin N // k ≠ i} → E3)) :=
      MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => E3) (fun k => k = i)
    let eqOne : E3 ≃ᵐ ({k : Fin N // k = i} → E3) := by
      letI : Unique {k : Fin N // k = i} :=
        { default := ⟨i, rfl⟩, uniq := fun k => Subtype.ext k.property }
      exact (MeasurableEquiv.funUnique {k : Fin N // k = i} E3).symm
    have hmp_one : MeasurePreserving eqOne volume volume := by
      let : Unique {k : Fin N // k = i} :=
        { default := ⟨i, rfl⟩, uniq := fun k => Subtype.ext k.property }
      exact (volume_preserving_funUnique {k : Fin N // k = i} E3).symm
        (MeasurableEquiv.funUnique {k : Fin N // k = i} E3)
    let ev : (E3 × ({k : Fin N // k ≠ i} → E3)) ≃ᵐ (Fin N → E3) :=
      (MeasurableEquiv.prodCongr eqOne (MeasurableEquiv.refl ({k : Fin N // k ≠ i} → E3))).trans eqSub.symm
    have hmp_ev : MeasurePreserving ev (volume.prod volume) volume := by
      have hmp_sub := (volume_preserving_piEquivPiSubtypeProd (fun _ : Fin N => E3) (fun k => k = i)).symm eqSub
      have hmp_prod : MeasurePreserving (Prod.map eqOne id) (volume.prod volume) (volume.prod volume) :=
        hmp_one.prod (MeasurePreserving.id (volume : Measure ({k : Fin N // k ≠ i} → E3)))
      have hvol_eq : @Measure.pi {k : Fin N // k = i} (fun _ => E3) (Fintype.subtypeEq i) (fun _ => inferInstance) (fun _ => volume) =
          @Measure.pi {k : Fin N // k = i} (fun _ => E3) (Subtype.fintype (fun k => k = i)) (fun _ => inferInstance) (fun _ => volume) :=
        congrArg (fun ft : Fintype {k : Fin N // k = i} => @Measure.pi {k : Fin N // k = i} (fun _ => E3) ft (fun _ => inferInstance) (fun _ => volume)) (Subsingleton.elim _ _)
      have hmp_sub' : MeasurePreserving eqSub.symm (volume.prod volume) volume := by
        refine ⟨eqSub.symm.measurable, ?_⟩
        show Measure.map (⇑eqSub.symm) ((@Measure.pi {k : Fin N // k = i} (fun _ => E3) (Fintype.subtypeEq i) (fun _ => inferInstance) (fun _ => volume)).prod volume) = volume
        rw [hvol_eq]
        exact hmp_sub.map_eq
      exact hmp_sub'.comp hmp_prod
    have hev_i : ∀ z y, ev (z, y) i = z := fun z y => by
      simp [ev, eqSub, eqOne, MeasurableEquiv.piEquivPiSubtypeProd]; rfl
    have hev_ne : ∀ z y (k : {k : Fin N // k ≠ i}), ev (z, y) k.val = y k := fun z y k => by
      simp [ev, eqSub, eqOne, MeasurableEquiv.piEquivPiSubtypeProd, k.property]; rfl
    let s : Set (Fin N → E3) := {x | x i = x j}
    have hs : MeasurableSet s := isClosed_eq (continuous_apply i) (continuous_apply j) |>.measurableSet
    have hvol : volume s = ∫⁻ x, s.indicator (fun _ => (1 : ENNReal)) x := by
      rw [lintegral_indicator hs]; simp
    rw [hvol, ← hmp_ev.lintegral_comp (measurable_const.indicator hs)]
    have hm_ind : Measurable (fun p : E3 × ({k : Fin N // k ≠ i} → E3) =>
        s.indicator (fun _ => (1 : ENNReal)) (ev p)) := (measurable_const.indicator hs).comp ev.measurable
    rw [MeasureTheory.lintegral_prod_symm' _ hm_ind]
    refine lintegral_eq_zero_iff (by fun_prop) |>.mpr (Eventually.of_forall fun y => ?_)
    have hset : (fun z : E3 => s.indicator (fun _ => (1 : ENNReal)) (ev (z, y))) =
        ({y ⟨j, hij.symm⟩} : Set E3).indicator (fun _ => (1 : ENNReal)) := by
      ext z
      have hne : ev (z, y) j = y ⟨j, hij.symm⟩ := hev_ne z y ⟨j, hij.symm⟩
      by_cases hz : z = y ⟨j, hij.symm⟩
      · subst hz; simp [s, Set.indicator, hev_i, hne]
      · simp [s, Set.indicator, hev_i, hne, hz]
    change ∫⁻ z : E3, s.indicator (fun _ => (1 : ENNReal)) (ev (z, y)) = 0
    rw [hset, lintegral_indicator (measurableSet_singleton _)]
    simp only [lintegral_const, one_mul, Measure.restrict_apply_univ, measure_singleton]
  have hsub : {x : Fin N → E3 | ¬Function.Injective x} =
      ⋃ i : Fin N, ⋃ j ∈ (Finset.univ.erase i : Finset (Fin N)), {x : Fin N → E3 | x i = x j} := by
    ext x
    simp only [Set.mem_ofPred_eq, Function.Injective, not_forall, Set.mem_iUnion, Finset.mem_erase,
      Finset.mem_univ, and_true, exists_prop]
    constructor
    · rintro ⟨i, j, heq, hne⟩; exact ⟨i, j, Ne.symm hne, heq⟩
    · rintro ⟨i, j, hne, heq⟩; exact ⟨i, j, heq, Ne.symm hne⟩
  rw [ae_iff, hsub]
  refine measure_iUnion_null fun i => measure_iUnion_null fun j => measure_iUnion_null fun hj => ?_
  exact hpair i j (Finset.mem_erase.mp hj).1.symm

private lemma main_virial_bound
    (Z N : ℕ) (hZ : 1 ≤ Z) (hN : 1 ≤ N)
    (E : ℝ) (ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ)
    (_hE : E < 0) (hEig : IsEigenfunction (Z : ℝ) E ψ)
    (c : ℝ) (hc : ∀ x : Fin N → E3, Function.Injective x →
      c ≤ ∑ i : Fin N, ∑ j : Fin N, if i < j then
        inner ℝ (‖x i‖ • x i - ‖x j‖ • x j) (x i - x j) / ‖x i - x j‖ ^ 3
        else 0) : c ≤ N * (Z : ℝ) := by
  by_cases hc0 : c ≤ 0
  · have hNZ : (0 : ℝ) ≤ (N : ℝ) * (Z : ℝ) := by positivity
    linarith
  push Not at hc0
  rcases hEig with ⟨⟨s₀, hs₀⟩, _hanti, g, hψ_mem, hg_mem, hψ_wg, heq⟩
  have hZ_nn : (0 : ℝ) ≤ (Z : ℝ) := by positivity
  -- Positive total L^2 norm
  have hnorm_pos : 0 < ∑ s : Fin N → Fin 2, ∫ x : Fin N → E3, ‖ψ s x‖ ^ 2 := by
    have hs₀_pos : 0 < ∫ x : Fin N → E3, ‖ψ s₀ x‖ ^ 2 :=
      integral_norm_sq_pos_of_not_ae_zero (hψ_mem s₀) hs₀
    have hle : ∫ x : Fin N → E3, ‖ψ s₀ x‖ ^ 2 ≤ ∑ s : Fin N → Fin 2, ∫ x : Fin N → E3, ‖ψ s x‖ ^ 2 :=
      Finset.single_le_sum (f := fun s => ∫ x : Fin N → E3, ‖ψ s x‖ ^ 2)
        (fun s _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ s₀)
    linarith
  -- Nuclear error constant C_nuc := Z * ∑_s ∑_i ∫ (1/‖x i‖) * ‖ψ s x‖^2
  have hinv_int : ∀ (s : Fin N → Fin 2) (i : Fin N),
      Integrable (fun x : Fin N → E3 => (1 / ‖x i‖) * ‖ψ s x‖ ^ 2) volume := fun s i => by
    have hm1 := memLp_inv_norm_mul (hψ_mem s) (hg_mem s) (fun φ hφ hφs j a => hψ_wg φ hφ hφs s j a) i
    refine ((integrable_star_mul hm1 (hψ_mem s)).norm).congr (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [norm_mul, norm_star, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_one,
      abs_of_nonneg (norm_nonneg _)]
    ring
  let Cnuc : ℝ := (Z : ℝ) * ∑ s : Fin N → Fin 2, ∑ i : Fin N, ∫ x : Fin N → E3, (1 / ‖x i‖) * ‖ψ s x‖ ^ 2
  let Rn : ℕ → ℝ := fun n => (n : ℝ) + 1
  let εn : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hRn_pos : ∀ n, 0 < Rn n := fun n => by dsimp only [Rn]; positivity
  have hεn_pos : ∀ n, 0 < εn n := fun n => by dsimp only [εn]; positivity
  -- Nuclear bound for each n: Z * Nuclear_{R_n, ε_n} ≤ N * Z * ∑ ∫ ‖ψ_s‖² + ε_n * Cnuc
  have hnuc_ub : ∀ n,
      (Z : ℝ) * (∑ s : Fin N → Fin 2, ∑ i : Fin N,
        ∫ x : Fin N → E3, (hFn (Rn n) (εn n) (x i) / ‖x i‖) * ‖ψ s x‖ ^ 2) ≤
      (N : ℝ) * (Z : ℝ) * (∑ s : Fin N → Fin 2, ∫ x : Fin N → E3, ‖ψ s x‖ ^ 2) + εn n * Cnuc := by
    intro n
    have hsi : ∀ (s : Fin N → Fin 2) (i : Fin N),
        ∫ x : Fin N → E3, (hFn (Rn n) (εn n) (x i) / ‖x i‖) * ‖ψ s x‖ ^ 2 ≤
          (∫ x : Fin N → E3, ‖ψ s x‖ ^ 2) + εn n * (∫ x : Fin N → E3, (1 / ‖x i‖) * ‖ψ s x‖ ^ 2) := by
      intro s i
      have hpt : ∀ x : Fin N → E3, (hFn (Rn n) (εn n) (x i) / ‖x i‖) * ‖ψ s x‖ ^ 2 ≤
          ‖ψ s x‖ ^ 2 + εn n * ((1 / ‖x i‖) * ‖ψ s x‖ ^ 2) := fun x => by
        by_cases hxi : ‖x i‖ = 0
        · simp [hxi]
        · have hpos : 0 < ‖x i‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxi)
          have h1 : hFn (Rn n) (εn n) (x i) ≤ ‖x i‖ + εn n :=
            (hFn_le_wFn (hRn_pos n) (hεn_pos n) (x i)).trans (wFn_le_norm_add_eps (hεn_pos n) (x i))
          have h2 : hFn (Rn n) (εn n) (x i) / ‖x i‖ ≤ 1 + εn n * (1 / ‖x i‖) := by
            rw [div_le_iff₀ hpos]
            have : (1 + εn n * (1 / ‖x i‖)) * ‖x i‖ = ‖x i‖ + εn n := by field_simp [hpos.ne']
            linarith
          have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖ψ s x‖)
          linarith
      have hintL : Integrable (fun x : Fin N → E3 => (hFn (Rn n) (εn n) (x i) / ‖x i‖) * ‖ψ s x‖ ^ 2) volume := by
        refine Integrable.mono' ((hψ_mem s).norm.integrable_sq.add ((hinv_int s i).const_mul (εn n))) ?_
          (Eventually.of_forall fun x => ?_)
        · exact (((hFn_continuous (hRn_pos n) (hεn_pos n)).measurable.comp (measurable_pi_apply i)).div
            (continuous_apply i : Continuous (fun x : Fin N → E3 => x i)).norm.measurable).aestronglyMeasurable.mul
            ((hψ_mem s).aestronglyMeasurable.norm.pow 2)
        · rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (hFn_pos (hRn_pos n) (hεn_pos n) _).le (norm_nonneg _)) (sq_nonneg _))]
          exact hpt x
      have hintR : Integrable (fun x : Fin N → E3 => ‖ψ s x‖ ^ 2 + εn n * ((1 / ‖x i‖) * ‖ψ s x‖ ^ 2)) volume :=
        (hψ_mem s).norm.integrable_sq.add ((hinv_int s i).const_mul (εn n))
      have hm := integral_mono hintL hintR hpt
      rw [integral_add (hψ_mem s).norm.integrable_sq ((hinv_int s i).const_mul (εn n)),
        integral_const_mul] at hm
      exact hm
    have hsum : ∑ s : Fin N → Fin 2, ∑ i : Fin N,
        ∫ x : Fin N → E3, (hFn (Rn n) (εn n) (x i) / ‖x i‖) * ‖ψ s x‖ ^ 2 ≤
        (N : ℝ) * (∑ s : Fin N → Fin 2, ∫ x : Fin N → E3, ‖ψ s x‖ ^ 2) +
          εn n * ∑ s : Fin N → Fin 2, ∑ i : Fin N, ∫ x : Fin N → E3, (1 / ‖x i‖) * ‖ψ s x‖ ^ 2 := by
      calc ∑ s : Fin N → Fin 2, ∑ i : Fin N,
              ∫ x : Fin N → E3, (hFn (Rn n) (εn n) (x i) / ‖x i‖) * ‖ψ s x‖ ^ 2
          ≤ ∑ s : Fin N → Fin 2, ∑ i : Fin N,
              ((∫ x : Fin N → E3, ‖ψ s x‖ ^ 2) + εn n * (∫ x : Fin N → E3, (1 / ‖x i‖) * ‖ψ s x‖ ^ 2)) :=
            Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun i _ => hsi s i
        _ = (∑ s : Fin N → Fin 2, ∑ _i : Fin N, ∫ x : Fin N → E3, ‖ψ s x‖ ^ 2) +
              εn n * ∑ s : Fin N → Fin 2, ∑ i : Fin N, ∫ x : Fin N → E3, (1 / ‖x i‖) * ‖ψ s x‖ ^ 2 := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = (N : ℝ) * (∑ s : Fin N → Fin 2, ∫ x : Fin N → E3, ‖ψ s x‖ ^ 2) +
              εn n * ∑ s : Fin N → Fin 2, ∑ i : Fin N, ∫ x : Fin N → E3, (1 / ‖x i‖) * ‖ψ s x‖ ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← Finset.mul_sum]
    have hmul := mul_le_mul_of_nonneg_left hsum hZ_nn
    dsimp only [Cnuc]
    linarith
  -- Fatou on the repulsion lintegral!
  let F : ℕ → (Fin N → E3) → ENNReal := fun n x =>
    ENNReal.ofReal ((∑ i : Fin N, ∑ j : Fin N, if i < j then
      inner ℝ (vFn (Rn n) (εn n) (x i) - vFn (Rn n) (εn n) (x j)) (x i - x j) / ‖x i - x j‖ ^ 3
    else 0) * ∑ s : Fin N → Fin 2, ‖ψ s x‖ ^ 2)
  have hF_meas : ∀ n, AEMeasurable (F n) volume := fun n => by
    apply ENNReal.continuous_ofReal.measurable.comp_aemeasurable
    refine Measurable.aemeasurable ?_ |>.mul ?_
    · refine Finset.measurable_sum Finset.univ fun i _ => Finset.measurable_sum Finset.univ fun j _ => ?_
      split_ifs
      · have hv_c : Continuous (vFn (Rn n) (εn n)) := (hFn_continuous (hRn_pos n) (hεn_pos n)).smul continuous_id
        have hv_sub : Continuous (fun x : Fin N → E3 => vFn (Rn n) (εn n) (x i) - vFn (Rn n) (εn n) (x j)) :=
          (hv_c.comp (continuous_apply i)).sub (hv_c.comp (continuous_apply j))
        have hx_sub : Continuous (fun x : Fin N → E3 => x i - x j) := (continuous_apply i).sub (continuous_apply j)
        exact (hv_sub.inner hx_sub).measurable.div (hx_sub.norm.pow 3).measurable
      · exact measurable_const
    · have hsum_eq : (fun x : Fin N → E3 => ∑ s : Fin N → Fin 2, ‖ψ s x‖ ^ 2) =
          ∑ s : Fin N → Fin 2, fun x : Fin N → E3 => ‖ψ s x‖ ^ 2 := by ext x; simp
      rw [hsum_eq]
      exact Finset.aemeasurable_sum Finset.univ fun s _ =>
        ((hψ_mem s).aestronglyMeasurable.norm.pow 2).aemeasurable
  have hF_lint_le : ∀ n, ∫⁻ x : Fin N → E3, F n x ≤
      ENNReal.ofReal ((N : ℝ) * (Z : ℝ) * (∑ s : Fin N → Fin 2, ∫ x : Fin N → E3, ‖ψ s x‖ ^ 2) + εn n * Cnuc) := by
    intro n
    have hvir := virial_ineq_R_eps hZ_nn (hRn_pos n) (hεn_pos n) hψ_mem hg_mem hψ_wg heq
    have hub := hvir.trans (hnuc_ub n)
    have hpair_int : ∀ (s : Fin N → Fin 2) (i j : Fin N),
        Integrable (fun x : Fin N → E3 => if i < j then
          (inner ℝ (vFn (Rn n) (εn n) (x i) - vFn (Rn n) (εn n) (x j)) (x i - x j) / ‖x i - x j‖ ^ 3) * ‖ψ s x‖ ^ 2
        else 0) volume := fun s i j => by
      split_ifs with hij
      · have hm1 := memLp_inv_dist_mul (hψ_mem s) (hg_mem s) (fun φ hφ hφs k a => hψ_wg φ hφ hφs s k a) hij
        have hint_bd : Integrable (fun x : Fin N → E3 => (2 * Rn n) * (‖((1 / ‖x i - x j‖ : ℝ) : ℂ) * ψ s x‖ * ‖ψ s x‖)) volume :=
          ((integrable_star_mul hm1 (hψ_mem s)).norm.congr (Eventually.of_forall fun x => by
            simp)).const_mul (2 * Rn n)
        refine Integrable.mono' hint_bd ?_ (Eventually.of_forall fun x => ?_)
        · have hv_c : Continuous (vFn (Rn n) (εn n)) := (hFn_continuous (hRn_pos n) (hεn_pos n)).smul continuous_id
          have hv_sub : Continuous (fun x : Fin N → E3 => vFn (Rn n) (εn n) (x i) - vFn (Rn n) (εn n) (x j)) :=
            (hv_c.comp (continuous_apply i)).sub (hv_c.comp (continuous_apply j))
          have hx_sub : Continuous (fun x : Fin N → E3 => x i - x j) := (continuous_apply i).sub (continuous_apply j)
          exact (((hv_sub.inner hx_sub).measurable.div (hx_sub.norm.pow 3).measurable).aestronglyMeasurable).mul
            ((hψ_mem s).aestronglyMeasurable.norm.pow 2)
        · rw [Real.norm_of_nonneg (mul_nonneg (vFn_pair_nonneg (hRn_pos n) (hεn_pos n) (x i) (x j)) (sq_nonneg _)),
            norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_one, abs_of_nonneg (norm_nonneg _)]
          by_cases hxy : x i = x j
          · simp [hxy]
          · have hpos : 0 < ‖x i - x j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
            have hcs : inner ℝ (vFn (Rn n) (εn n) (x i) - vFn (Rn n) (εn n) (x j)) (x i - x j) ≤
                2 * Rn n * ‖x i - x j‖ ^ 2 := by
              have h1 := real_inner_le_norm (vFn (Rn n) (εn n) (x i) - vFn (Rn n) (εn n) (x j)) (x i - x j)
              have h2 := vFn_lipschitz (hRn_pos n) (hεn_pos n) (x i) (x j)
              nlinarith [mul_le_mul_of_nonneg_right h2 hpos.le]
            have hle : inner ℝ (vFn (Rn n) (εn n) (x i) - vFn (Rn n) (εn n) (x j)) (x i - x j) / ‖x i - x j‖ ^ 3 ≤
                (2 * Rn n) / ‖x i - x j‖ := by
              rw [div_le_div_iff₀ (pow_pos hpos 3) hpos]
              calc inner ℝ (vFn (Rn n) (εn n) (x i) - vFn (Rn n) (εn n) (x j)) (x i - x j) * ‖x i - x j‖
                  ≤ (2 * Rn n * ‖x i - x j‖ ^ 2) * ‖x i - x j‖ := mul_le_mul_of_nonneg_right hcs hpos.le
                _ = 2 * Rn n * ‖x i - x j‖ ^ 3 := by ring
            calc inner ℝ (vFn (Rn n) (εn n) (x i) - vFn (Rn n) (εn n) (x j)) (x i - x j) / ‖x i - x j‖ ^ 3 * ‖ψ s x‖ ^ 2
                ≤ (2 * Rn n) / ‖x i - x j‖ * ‖ψ s x‖ ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg _)
              _ = 2 * Rn n * (1 / ‖x i - x j‖ * ‖ψ s x‖ * ‖ψ s x‖) := by ring
      · exact integrable_zero _ _ _
    have hFn_int : Integrable (fun x : Fin N → E3 =>
        (∑ i : Fin N, ∑ j : Fin N, if i < j then
          inner ℝ (vFn (Rn n) (εn n) (x i) - vFn (Rn n) (εn n) (x j)) (x i - x j) / ‖x i - x j‖ ^ 3
        else 0) * ∑ s : Fin N → Fin 2, ‖ψ s x‖ ^ 2) volume := by
      have hrew : (fun x : Fin N → E3 =>
          (∑ i : Fin N, ∑ j : Fin N, if i < j then
            inner ℝ (vFn (Rn n) (εn n) (x i) - vFn (Rn n) (εn n) (x j)) (x i - x j) / ‖x i - x j‖ ^ 3
          else 0) * ∑ s : Fin N → Fin 2, ‖ψ s x‖ ^ 2) =
          fun x => ∑ s : Fin N → Fin 2, ∑ i : Fin N, ∑ j : Fin N, if i < j then
            (inner ℝ (vFn (Rn n) (εn n) (x i) - vFn (Rn n) (εn n) (x j)) (x i - x j) / ‖x i - x j‖ ^ 3) * ‖ψ s x‖ ^ 2
          else 0 := by
        ext x
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      rw [hrew]
      exact integrable_finsetSum Finset.univ fun s _ =>
        integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ => hpair_int s i j
    have hFn_nn : ∀ x : Fin N → E3, 0 ≤
        (∑ i : Fin N, ∑ j : Fin N, if i < j then
          inner ℝ (vFn (Rn n) (εn n) (x i) - vFn (Rn n) (εn n) (x j)) (x i - x j) / ‖x i - x j‖ ^ 3
        else 0) * ∑ s : Fin N → Fin 2, ‖ψ s x‖ ^ 2 := fun x =>
      mul_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
        split_ifs
        · exact vFn_pair_nonneg (hRn_pos n) (hεn_pos n) (x i) (x j)
        · exact le_refl 0) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hlint_eq : ∫⁻ x : Fin N → E3, F n x =
        ENNReal.ofReal (∑ s : Fin N → Fin 2, ∑ i : Fin N, ∑ j : Fin N, if i < j then
          ∫ x : Fin N → E3, (inner ℝ (vFn (Rn n) (εn n) (x i) - vFn (Rn n) (εn n) (x j)) (x i - x j) / ‖x i - x j‖ ^ 3) * ‖ψ s x‖ ^ 2
        else 0) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hFn_int (Eventually.of_forall hFn_nn)]
      congr 1
      have hrew : (fun x : Fin N → E3 =>
          (∑ i : Fin N, ∑ j : Fin N, if i < j then
            inner ℝ (vFn (Rn n) (εn n) (x i) - vFn (Rn n) (εn n) (x j)) (x i - x j) / ‖x i - x j‖ ^ 3
          else 0) * ∑ s : Fin N → Fin 2, ‖ψ s x‖ ^ 2) =
          fun x => ∑ s : Fin N → Fin 2, ∑ i : Fin N, ∑ j : Fin N, if i < j then
            (inner ℝ (vFn (Rn n) (εn n) (x i) - vFn (Rn n) (εn n) (x j)) (x i - x j) / ‖x i - x j‖ ^ 3) * ‖ψ s x‖ ^ 2
          else 0 := by
        ext x; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      rw [hrew, integral_finsetSum Finset.univ (fun s _ =>
        integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ => hpair_int s i j)]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ fun j _ => hpair_int s i j)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum Finset.univ (fun j _ => hpair_int s i j)]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    rw [hlint_eq]
    exact ENNReal.ofReal_le_ofReal hub
  -- Pointwise convergence for injective x
  have hv_lim : ∀ y : E3, Tendsto (fun n => vFn (Rn n) (εn n) y) atTop (nhds (‖y‖ • y)) := fun y => by
    have hε_lim : Tendsto εn atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hw_lim : Tendsto (fun n => wFn (εn n) y) atTop (nhds ‖y‖) := by
      unfold wFn
      have h1 : Tendsto (fun n => ‖y‖ ^ 2 + εn n ^ 2) atTop (nhds (‖y‖ ^ 2 + 0 ^ 2)) :=
        tendsto_const_nhds.add (hε_lim.pow 2)
      have h2 : Tendsto (fun n => Real.sqrt (‖y‖ ^ 2 + εn n ^ 2)) atTop (nhds (Real.sqrt (‖y‖ ^ 2 + 0 ^ 2))) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp h1
      simpa [Real.sqrt_sq (norm_nonneg y)] using h2
    have hinv_R : Tendsto (fun n => (Rn n)⁻¹) atTop (nhds 0) := by
      have : (fun n => (Rn n)⁻¹) = εn := by ext n; simp [Rn, εn]
      rw [this]; exact hε_lim
    have hh_lim : Tendsto (fun n => hFn (Rn n) (εn n) y) atTop (nhds ‖y‖) := by
      have hrew : ∀ n, hFn (Rn n) (εn n) y = wFn (εn n) y / (1 + (Rn n)⁻¹ * wFn (εn n) y) := fun n => by
        unfold hFn
        have hRne := (hRn_pos n).ne'
        have hden : Rn n + wFn (εn n) y ≠ 0 := by linarith [hRn_pos n, wFn_pos (hεn_pos n) y]
        field_simp [hRne, hden]
      simp_rw [hrew]
      have hden_t : Tendsto (fun n => 1 + (Rn n)⁻¹ * wFn (εn n) y) atTop (nhds (1 + 0 * ‖y‖)) :=
        tendsto_const_nhds.add (hinv_R.mul hw_lim)
      have hdiv_t : Tendsto (fun n => wFn (εn n) y / (1 + (Rn n)⁻¹ * wFn (εn n) y)) atTop
          (nhds (‖y‖ / (1 + 0 * ‖y‖))) := hw_lim.div hden_t (by norm_num)
      simpa using hdiv_t
    exact hh_lim.smul_const y
  have hae_le : (fun x : Fin N → E3 => ENNReal.ofReal (c * ∑ s : Fin N → Fin 2, ‖ψ s x‖ ^ 2)) ≤ᵐ[volume]
      fun x => liminf (fun n => F n x) atTop := by
    filter_upwards [ae_injective_config] with x hx
    have ht_sum : Tendsto (fun n => ∑ i : Fin N, ∑ j : Fin N, if i < j then
        inner ℝ (vFn (Rn n) (εn n) (x i) - vFn (Rn n) (εn n) (x j)) (x i - x j) / ‖x i - x j‖ ^ 3
      else 0) atTop
        (nhds (∑ i : Fin N, ∑ j : Fin N, if i < j then
          inner ℝ (‖x i‖ • x i - ‖x j‖ • x j) (x i - x j) / ‖x i - x j‖ ^ 3
        else 0)) := by
      refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
      split_ifs
      · exact (((hv_lim (x i)).sub (hv_lim (x j))).inner tendsto_const_nhds).div_const _
      · exact tendsto_const_nhds
    have ht_F : Tendsto (fun n => F n x) atTop
        (nhds (ENNReal.ofReal ((∑ i : Fin N, ∑ j : Fin N, if i < j then
          inner ℝ (‖x i‖ • x i - ‖x j‖ • x j) (x i - x j) / ‖x i - x j‖ ^ 3
        else 0) * ∑ s : Fin N → Fin 2, ‖ψ s x‖ ^ 2))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ht_sum.mul_const _)
    rw [ht_F.liminf_eq]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hc x hx) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have ht_rhs : Tendsto (fun n => ENNReal.ofReal
      ((N : ℝ) * (Z : ℝ) * (∑ s : Fin N → Fin 2, ∫ x : Fin N → E3, ‖ψ s x‖ ^ 2) + εn n * Cnuc)) atTop
      (nhds (ENNReal.ofReal ((N : ℝ) * (Z : ℝ) * (∑ s : Fin N → Fin 2, ∫ x : Fin N → E3, ‖ψ s x‖ ^ 2)))) := by
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have hε_lim : Tendsto εn atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa using tendsto_const_nhds.add (hε_lim.mul_const Cnuc)
  have hfatou : ENNReal.ofReal (c * ∑ s : Fin N → Fin 2, ∫ x : Fin N → E3, ‖ψ s x‖ ^ 2) ≤
      ENNReal.ofReal ((N : ℝ) * (Z : ℝ) * (∑ s : Fin N → Fin 2, ∫ x : Fin N → E3, ‖ψ s x‖ ^ 2)) := by
    have hlhs_eq : ENNReal.ofReal (c * ∑ s : Fin N → Fin 2, ∫ x : Fin N → E3, ‖ψ s x‖ ^ 2) =
        ∫⁻ x : Fin N → E3, ENNReal.ofReal (c * ∑ s : Fin N → Fin 2, ‖ψ s x‖ ^ 2) := by
      have hint : Integrable (fun x : Fin N → E3 => c * ∑ s : Fin N → Fin 2, ‖ψ s x‖ ^ 2) volume :=
        (integrable_finsetSum Finset.univ fun s _ => (hψ_mem s).norm.integrable_sq).const_mul c
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun x => mul_nonneg hc0.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)),
        integral_const_mul, integral_finsetSum Finset.univ fun s _ => (hψ_mem s).norm.integrable_sq]
    rw [hlhs_eq]
    calc ∫⁻ x, ENNReal.ofReal (c * ∑ s, ‖ψ s x‖ ^ 2)
        ≤ ∫⁻ x, liminf (fun n => F n x) atTop := lintegral_mono_ae hae_le
      _ ≤ liminf (fun n => ∫⁻ x, F n x) atTop := lintegral_liminf_le' hF_meas
      _ ≤ liminf (fun n => ENNReal.ofReal ((N : ℝ) * (Z : ℝ) * (∑ s, ∫ x, ‖ψ s x‖ ^ 2) + εn n * Cnuc)) atTop :=
          liminf_le_liminf (Eventually.of_forall hF_lint_le)
      _ = ENNReal.ofReal ((N : ℝ) * (Z : ℝ) * (∑ s, ∫ x, ‖ψ s x‖ ^ 2)) := ht_rhs.liminf_eq
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hfatou
  exact le_of_mul_le_mul_right hreal hnorm_pos

end OverchargedLenzmannLewin

theorem OMA.solution : OMA.R_overcharged_atoms_have_no_bound_state_R1_H3_R1.H1 :=
  OverchargedLenzmannLewin.main_virial_bound
