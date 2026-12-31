import OMAStatements.S_mo_368608_c2
import Mathlib

open MeasureTheory Set Function Topology Filter Metric

/-- For an infinite minimal system, every invariant probability measure is atomless. -/
private lemma no_atoms_of_minimal {X : Type*} [MetricSpace X] [Infinite X]
    [MeasurableSpace X] [BorelSpace X] {T : X → X}
    (hmin : ∀ x, DenseRange fun n : ℕ => T^[n] x)
    {μ : Measure X} [IsProbabilityMeasure μ] (hpres : MeasurePreserving T μ μ) :
    ∀ x : X, μ {x} = 0 := by
  intro x
  have hinj : Injective (fun n : ℕ => T^[n] x) := by
    intro a b hab
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this hab.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
    let S : Set X := (fun k : ℕ => T^[k] x) '' Set.Iio b
    have hS_fin : S.Finite := (Set.finite_lt_nat b).image _
    have hS_closed : IsClosed S := hS_fin.isClosed
    have hrange : Set.range (fun n : ℕ => T^[n] x) ⊆ S := by
      rintro _ ⟨n, rfl⟩
      have hmem : ∀ k : ℕ, T^[k] x ∈ S := by
        intro k
        induction k using Nat.strong_induction_on with
        | h k ih =>
          by_cases hk : k < b
          · exact ⟨k, hk, rfl⟩
          · have hk_eq : T^[k] x = T^[k - b + a] x := by
              calc T^[k] x = T^[k - b + b] x := by congr 1; omega
                _ = T^[k - b] (T^[b] x) := by rw [Function.iterate_add_apply]
                _ = T^[k - b] (T^[a] x) := by
                      have hab' : T^[a] x = T^[b] x := hab
                      rw [hab']
                _ = T^[k - b + a] x := by rw [← Function.iterate_add_apply]
            rw [hk_eq]
            exact ih (k - b + a) (by omega)
      exact hmem n
    have huniv : (Set.univ : Set X) ⊆ S := by
      calc Set.univ = closure (Set.range (fun n : ℕ => T^[n] x)) := (hmin x).closure_eq.symm
        _ ⊆ closure S := closure_mono hrange
        _ = S := hS_closed.closure_eq
    exact Set.infinite_univ (hS_fin.subset huniv)
  have hmono : ∀ n : ℕ, μ {x} ≤ μ {T^[n] x} := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hsub : ({T^[n] x} : Set X) ⊆ T ⁻¹' {T^[n + 1] x} := by
        intro y hy
        simp only [mem_singleton_iff] at hy
        subst hy
        simp [Function.iterate_succ_apply']
      have hmeas : MeasurableSet ({T^[n + 1] x} : Set X) := measurableSet_singleton _
      calc μ {x} ≤ μ {T^[n] x} := ih
        _ ≤ μ (T ⁻¹' {T^[n + 1] x}) := measure_mono hsub
        _ = μ {T^[n + 1] x} := hpres.measure_preimage hmeas.nullMeasurableSet
  have hpw : Pairwise (Disjoint on fun n : ℕ => ({T^[n] x} : Set X)) := by
    intro a b hab
    exact Set.disjoint_singleton.mpr (fun heq => hab (hinj heq))
  have hsum : ∑' n : ℕ, μ {T^[n] x} ≤ 1 := by
    calc ∑' n : ℕ, μ {T^[n] x}
        = μ (⋃ n : ℕ, {T^[n] x}) := (measure_iUnion hpw fun _ => measurableSet_singleton _).symm
      _ ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have hge : ∑' _ : ℕ, μ {x} ≤ ∑' n : ℕ, μ {T^[n] x} := ENNReal.tsum_le_tsum hmono
  by_contra hpos
  have htop : (∑' _ : ℕ, μ {x}) = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero hpos
  have hle : (⊤ : ENNReal) ≤ 1 := htop ▸ hge.trans hsum
  exact not_le.mpr ENNReal.one_lt_top hle

/-- Radial metric constructed from a continuous `ρ : X → [0, ∞)` with `ρ x = 0 ↔ x = p`. -/
private noncomputable def radialDist {X : Type*} [MetricSpace X]
    (ρ : X → ℝ) (x y : X) : ℝ :=
  |ρ x - ρ y| + min (dist x y) (min (ρ x) (ρ y))

private lemma radialDist_self {X : Type*} [MetricSpace X]
    {ρ : X → ℝ} (hρ_nn : ∀ x, 0 ≤ ρ x) (x : X) :
    radialDist ρ x x = 0 := by
  simp [radialDist, min_eq_left (hρ_nn x)]

private lemma radialDist_comm {X : Type*} [MetricSpace X] (ρ : X → ℝ) (x y : X) :
    radialDist ρ x y = radialDist ρ y x := by
  simp only [radialDist, abs_sub_comm, dist_comm, min_comm (ρ x) (ρ y)]

private lemma radialDist_nonneg {X : Type*} [MetricSpace X]
    {ρ : X → ℝ} (hρ_nn : ∀ x, 0 ≤ ρ x) (x y : X) :
    0 ≤ radialDist ρ x y := by
  unfold radialDist
  exact add_nonneg (abs_nonneg _) (le_min dist_nonneg (le_min (hρ_nn x) (hρ_nn y)))

private lemma radialDist_eq_zero {X : Type*} [MetricSpace X]
    {ρ : X → ℝ} {p : X} (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ0 : ∀ x, ρ x = 0 ↔ x = p)
    {x y : X} (h : radialDist ρ x y = 0) : x = y := by
  unfold radialDist at h
  have h1 : 0 ≤ |ρ x - ρ y| := abs_nonneg _
  have h2 : 0 ≤ min (dist x y) (min (ρ x) (ρ y)) :=
    le_min dist_nonneg (le_min (hρ_nn x) (hρ_nn y))
  have ha : |ρ x - ρ y| = 0 := by linarith
  have hb : min (dist x y) (min (ρ x) (ρ y)) = 0 := by linarith
  have hρeq : ρ x = ρ y := sub_eq_zero.mp (abs_eq_zero.mp ha)
  rcases min_eq_iff.mp hb with ⟨hd, _⟩ | ⟨hm, _⟩
  · exact dist_eq_zero.mp hd
  · rcases min_eq_iff.mp hm with ⟨hx, _⟩ | ⟨hy, _⟩
    · have hxp := (hρ0 x).mp hx
      have hyp := (hρ0 y).mp (hρeq.symm.trans hx)
      exact hxp.trans hyp.symm
    · have hyp := (hρ0 y).mp hy
      have hxp := (hρ0 x).mp (hρeq.trans hy)
      exact hxp.trans hyp.symm

private lemma radialDist_triangle {X : Type*} [MetricSpace X]
    {ρ : X → ℝ} (hρ_nn : ∀ x, 0 ≤ ρ x) (x y z : X) :
    radialDist ρ x z ≤ radialDist ρ x y + radialDist ρ y z := by
  unfold radialDist
  set a := min (dist x y) (min (ρ x) (ρ y))
  set b := min (dist y z) (min (ρ y) (ρ z))
  have ha_nn : 0 ≤ a := le_min dist_nonneg (le_min (hρ_nn x) (hρ_nn y))
  have hb_nn : 0 ≤ b := le_min dist_nonneg (le_min (hρ_nn y) (hρ_nn z))
  have habs_tri : |ρ x - ρ z| ≤ |ρ x - ρ y| + |ρ y - ρ z| := abs_sub_le _ _ _
  have hmax_eq : |ρ x - ρ z| + min (ρ x) (ρ z) = max (ρ x) (ρ z) := by
    cases le_total (ρ x) (ρ z) with
    | inl h => rw [abs_of_nonpos (by linarith), min_eq_left h, max_eq_right h]; ring
    | inr h => rw [abs_of_nonneg (by linarith), min_eq_right h, max_eq_left h]; ring
  have hcase_a : min (ρ x) (ρ y) ≤ a →
      max (ρ x) (ρ z) ≤ |ρ x - ρ y| + |ρ y - ρ z| + a + b := by
    intro ha
    have h1 : ρ x ≤ |ρ x - ρ y| + a := by
      cases le_total (ρ x) (ρ y) with
      | inl h => linarith [abs_nonneg (ρ x - ρ y), min_eq_left h]
      | inr h => rw [abs_of_nonneg (by linarith)]; linarith [min_eq_right h]
    have h2 : ρ z ≤ |ρ y - ρ z| + ρ y := by
      linarith [le_abs_self (ρ z - ρ y), abs_sub_comm (ρ y) (ρ z)]
    have h3 : ρ y ≤ |ρ x - ρ y| + a := by
      cases le_total (ρ x) (ρ y) with
      | inl h => rw [abs_of_nonpos (by linarith)]; linarith [min_eq_left h]
      | inr h => linarith [abs_nonneg (ρ x - ρ y), min_eq_right h]
    exact max_le (by linarith [abs_nonneg (ρ y - ρ z)]) (by linarith)
  have hcase_b : min (ρ y) (ρ z) ≤ b →
      max (ρ x) (ρ z) ≤ |ρ x - ρ y| + |ρ y - ρ z| + a + b := by
    intro hb
    have h1 : ρ z ≤ |ρ y - ρ z| + b := by
      cases le_total (ρ y) (ρ z) with
      | inl h => rw [abs_of_nonpos (by linarith)]; linarith [min_eq_left h]
      | inr h => linarith [abs_nonneg (ρ y - ρ z), min_eq_right h]
    have h2 : ρ x ≤ |ρ x - ρ y| + ρ y := by linarith [le_abs_self (ρ x - ρ y)]
    have h3 : ρ y ≤ |ρ y - ρ z| + b := by
      cases le_total (ρ y) (ρ z) with
      | inl h => linarith [abs_nonneg (ρ y - ρ z), min_eq_left h]
      | inr h => rw [abs_of_nonneg (by linarith)]; linarith [min_eq_right h]
    exact max_le (by linarith) (by linarith [abs_nonneg (ρ x - ρ y)])
  by_cases ha : dist x y ≤ min (ρ x) (ρ y)
  · by_cases hb : dist y z ≤ min (ρ y) (ρ z)
    · have hda : a = dist x y := min_eq_left ha
      have hdb : b = dist y z := min_eq_left hb
      have hm : min (dist x z) (min (ρ x) (ρ z)) ≤ dist x y + dist y z :=
        (min_le_left _ _).trans (dist_triangle x y z)
      linarith
    · have hle := hcase_b (min_eq_right (le_of_not_ge hb)).ge
      have hm : |ρ x - ρ z| + min (dist x z) (min (ρ x) (ρ z)) ≤ max (ρ x) (ρ z) := by
        linarith [min_le_right (dist x z) (min (ρ x) (ρ z))]
      linarith
  · have hle := hcase_a (min_eq_right (le_of_not_ge ha)).ge
    have hm : |ρ x - ρ z| + min (dist x z) (min (ρ x) (ρ z)) ≤ max (ρ x) (ρ z) := by
      linarith [min_le_right (dist x z) (min (ρ x) (ρ z))]
    linarith

private lemma radialDist_center {X : Type*} [MetricSpace X]
    {ρ : X → ℝ} {p : X} (hρ_nn : ∀ x, 0 ≤ ρ x) (hρp : ρ p = 0) (x : X) :
    radialDist ρ p x = ρ x := by
  unfold radialDist
  rw [hρp, zero_sub, abs_neg, abs_of_nonneg (hρ_nn x), min_eq_left (hρ_nn x),
    min_eq_right dist_nonneg, add_zero]

private noncomputable def radialMetricSpace {X : Type*} [m : MetricSpace X] [CompactSpace X]
    {ρ : X → ℝ} {p : X} (hρ_cont : Continuous ρ) (hρ_nn : ∀ x, 0 ≤ ρ x)
    (hρ0 : ∀ x, ρ x = 0 ↔ x = p) : MetricSpace X :=
  MetricSpace.ofDistTopology (radialDist ρ) (radialDist_self hρ_nn) (radialDist_comm ρ)
    (radialDist_triangle hρ_nn)
    (by
      intro s
      constructor
      · intro hs x hx
        by_cases hxp : x = p
        · subst hxp
          have hcomp : IsCompact sᶜ := hs.isClosed_compl.isCompact
          by_cases hne : sᶜ.Nonempty
          · obtain ⟨y₀, hy₀, hmin⟩ := hcomp.exists_isMinOn hne hρ_cont.continuousOn
            have hpos : 0 < ρ y₀ := lt_of_le_of_ne (hρ_nn y₀) (fun h =>
              hy₀ ((hρ0 y₀).mp h.symm ▸ hx))
            refine ⟨ρ y₀, hpos, fun y hy => ?_⟩
            rw [radialDist_center hρ_nn ((hρ0 x).mpr rfl)] at hy
            by_contra hys
            exact not_le.mpr hy (hmin hys)
          · refine ⟨1, by norm_num, fun y _ => ?_⟩
            by_contra hys
            exact hne ⟨y, hys⟩
        · have hρx_pos : 0 < ρ x := lt_of_le_of_ne (hρ_nn x) (fun h => hxp ((hρ0 x).mp h.symm))
          obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hs x hx
          let ε : ℝ := min δ (ρ x / 2)
          refine ⟨ε, lt_min hδ_pos (by linarith), fun y hy => ?_⟩
          have h1 : |ρ x - ρ y| < ρ x / 2 :=
            lt_of_le_of_lt (le_add_of_nonneg_right
              (le_min dist_nonneg (le_min (hρ_nn x) (hρ_nn y))))
              (lt_of_lt_of_le hy (min_le_right _ _))
          have hρy_gt : ρ x / 2 < ρ y := by linarith [(abs_lt.mp h1).2]
          have h2 : min (dist x y) (min (ρ x) (ρ y)) < ε :=
            lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg _)) hy
          have hlt_min : ε ≤ min (ρ x) (ρ y) :=
            le_min (by linarith [min_le_right δ (ρ x / 2)])
              (by linarith [min_le_right δ (ρ x / 2)])
          have hdy : dist x y < ε := by
            rcases min_lt_iff.mp h2 with h | h
            · exact h
            · exact absurd h (not_lt.mpr hlt_min)
          exact hball (by rw [mem_ball, dist_comm]; exact lt_of_lt_of_le hdy (min_le_left _ _))
      · intro h
        rw [Metric.isOpen_iff]
        intro x hx
        obtain ⟨ε, hε_pos, hsub⟩ := h x hx
        have hcont_at : ContinuousAt (radialDist ρ x) x :=
          (continuous_const.sub hρ_cont).abs.continuousAt.add
            ((continuous_const.dist continuous_id).min
              (continuous_const.min hρ_cont)).continuousAt
        have hmem : {y | radialDist ρ x y < ε} ∈ 𝓝 x := by
          have : radialDist ρ x x < ε := by rw [radialDist_self hρ_nn]; exact hε_pos
          exact hcont_at.preimage_mem_nhds (isOpen_Iio.mem_nhds this)
        obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hmem
        exact ⟨δ, hδ_pos, fun y hy => hsub y (hball hy)⟩)
    (fun _ _ h => radialDist_eq_zero hρ_nn hρ0 h)

private lemma radialMetricSpace_dist {X : Type*} [m : MetricSpace X] [CompactSpace X]
    {ρ : X → ℝ} {p : X} (hρ_cont : Continuous ρ) (hρ_nn : ∀ x, 0 ≤ ρ x)
    (hρ0 : ∀ x, ρ x = 0 ↔ x = p) (x y : X) :
    @dist X (radialMetricSpace hρ_cont hρ_nn hρ0).toPseudoMetricSpace.toDist x y =
      radialDist ρ x y :=
  rfl

/-- Fubini/Tonelli: for a finite measure `ν` and measurable `f, g_i`, there exists
`c ∈ [0, τ]^M` such that `f a + ∑ c_i g_i a ≠ 0` `ν`-a.e. on `{a | ∃ i, g_i a ≠ 0}`. -/
private lemma exists_good_coeffs {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsFiniteMeasure ν] {M : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (f : α → ℝ) (g : Fin M → α → ℝ) (hf : Measurable f) (hg : ∀ i, Measurable (g i)) :
    ∃ c : Fin M → ℝ, (∀ i, c i ∈ Set.Icc 0 τ) ∧
      ν {a | f a + ∑ i, c i * g i a = 0 ∧ ∃ i, g i a ≠ 0} = 0 := by
  let lamτ : Measure ℝ := volume.restrict (Set.Icc 0 τ)
  haveI : IsFiniteMeasure lamτ :=
    ⟨by change (volume.restrict (Set.Icc 0 τ)) Set.univ < ⊤; simp [Real.volume_Icc]⟩
  let μc : Measure (Fin M → ℝ) := Measure.pi (fun _ : Fin M => lamτ)
  haveI : IsFiniteMeasure μc := by infer_instance
  let E : Set ((Fin M → ℝ) × α) := {p | f p.2 + ∑ i, p.1 i * g i p.2 = 0 ∧ ∃ i, g i p.2 ≠ 0}
  have hE_meas : MeasurableSet E := by
    have h1 : Measurable (fun p : (Fin M → ℝ) × α => f p.2 + ∑ i, p.1 i * g i p.2) :=
      (hf.comp measurable_snd).add (Finset.measurable_sum _ fun i _ =>
        ((measurable_pi_apply i).comp measurable_fst).mul ((hg i).comp measurable_snd))
    have h2 : MeasurableSet {p : (Fin M → ℝ) × α | ∃ i, g i p.2 ≠ 0} := by
      have : {p : (Fin M → ℝ) × α | ∃ i, g i p.2 ≠ 0} = ⋃ i : Fin M, {p | g i p.2 ≠ 0} := by
        ext p; simp
      rw [this]
      exact MeasurableSet.iUnion fun i => ((hg i).comp measurable_snd) (measurableSet_singleton 0).compl
    exact (h1 (measurableSet_singleton 0)).inter h2
  have hslice_zero : ∀ a : α, μc {c | (c, a) ∈ E} = 0 := by
    intro a
    by_cases hne : ∃ i, g i a ≠ 0
    · obtain ⟨i₀, hi₀⟩ := hne
      cases M with
      | zero => exact Fin.elim0 i₀
      | succ m =>
        have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => lamτ) i₀
        let S : Set (ℝ × (Fin m → ℝ)) :=
          {q | f a + (q.1 * g i₀ a + ∑ j : Fin m, q.2 j * g (i₀.succAbove j) a) = 0}
        have hS_meas : MeasurableSet S := by
          have hm : Measurable (fun q : ℝ × (Fin m → ℝ) =>
              f a + (q.1 * g i₀ a + ∑ j : Fin m, q.2 j * g (i₀.succAbove j) a)) :=
            measurable_const.add ((measurable_fst.mul measurable_const).add
              (Finset.measurable_sum _ fun j _ =>
                ((measurable_pi_apply j).comp measurable_snd).mul measurable_const))
          exact hm (measurableSet_singleton 0)
        have hpre : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i₀) ⁻¹' S =
            {c | (c, a) ∈ E} := by
          ext c
          simp only [mem_preimage, mem_setOf_eq, S, E, MeasurableEquiv.piFinSuccAbove_apply,
            Fin.sum_univ_succAbove _ i₀]
          constructor
          · intro h; exact ⟨h, i₀, hi₀⟩
          · intro h; exact h.1
        rw [← hpre, hmp.measure_preimage hS_meas.nullMeasurableSet]
        rw [Measure.prod_apply_symm hS_meas]
        have hinner : ∀ c' : Fin m → ℝ, lamτ ((fun t => (t, c')) ⁻¹' S) = 0 := by
          intro c'
          have hsub : ((fun t => (t, c')) ⁻¹' S) ⊆
              {-(f a + ∑ j : Fin m, c' j * g (i₀.succAbove j) a) / g i₀ a} := by
            intro t ht
            simp only [mem_preimage, S, mem_setOf_eq] at ht
            simp only [mem_singleton_iff]
            field_simp [hi₀]
            linarith
          exact measure_mono_null hsub
            (nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans (by simp)))
        exact (lintegral_congr hinner).trans lintegral_zero
    · have hemp : {c : Fin M → ℝ | (c, a) ∈ E} = ∅ := by
        ext c; simp [E, hne]
      simp [hemp]
  have hlint : ∫⁻ c, ν {a | (c, a) ∈ E} ∂μc = 0 := by
    calc ∫⁻ c, ν {a | (c, a) ∈ E} ∂μc
        = (μc.prod ν) E := (Measure.prod_apply hE_meas).symm
      _ = ∫⁻ a, μc {c | (c, a) ∈ E} ∂ν := Measure.prod_apply_symm hE_meas
      _ = ∫⁻ _, 0 ∂ν := by simp [hslice_zero]
      _ = 0 := by simp
  have hae : ∀ᵐ c ∂μc, ν {a | (c, a) ∈ E} = 0 :=
    (lintegral_eq_zero_iff (measurable_measure_prodMk_left hE_meas)).mp hlint
  have hsupp : ∀ᵐ c ∂μc, ∀ i, c i ∈ Set.Icc 0 τ := by
    let Q : Set (Fin M → ℝ) := Set.univ.pi fun _ => Set.Icc 0 τ
    have hQ_meas : MeasurableSet Q := MeasurableSet.univ_pi fun _ => measurableSet_Icc
    have hQ_eq : μc Q = μc Set.univ := by
      dsimp [μc, Q]
      rw [Measure.pi_pi, Measure.pi_univ]
      refine Finset.prod_congr rfl fun _ _ => ?_
      simp [lamτ, Measure.restrict_apply measurableSet_Icc]
    have hQc_zero : μc Qᶜ = 0 := by
      rw [measure_compl hQ_meas (measure_ne_top μc _), hQ_eq, tsub_self]
    have haeQ : ∀ᵐ c ∂μc, c ∈ Q := by
      rwa [ae_iff, show {c | c ∉ Q} = Qᶜ from rfl]
    exact haeQ.mono fun c hc i => hc i (mem_univ i)
  have hcomb : ∀ᵐ c ∂μc, (∀ i, c i ∈ Set.Icc 0 τ) ∧ ν {a | (c, a) ∈ E} = 0 :=
    hsupp.and hae
  have hμc_ne : μc ≠ 0 := by
    intro h0
    have h1 : μc Set.univ = ∏ _ : Fin M, lamτ Set.univ := by
      simp [μc, Measure.pi_univ]
    rw [h0, Measure.coe_zero, Pi.zero_apply] at h1
    have h2 : lamτ Set.univ = ENNReal.ofReal τ := by
      simp [lamτ, Real.volume_Icc]
    rw [h2] at h1
    have hpos : (0 : ENNReal) < ENNReal.ofReal τ := ENNReal.ofReal_pos.mpr hτ
    have hne0 : (∏ _ : Fin M, ENNReal.ofReal τ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ => hpos.ne'
    exact hne0 h1.symm
  have : NeZero μc := ⟨hμc_ne⟩
  exact hcomb.exists

theorem OMA.solution : type_of% @OMA.S_mo_368608_c2.main := by
  intro X m hcomp hne hmeas hborel T hTcont hmin μ hprob hpres _huniq
  obtain ⟨p⟩ := hne
  by_cases hfin : Finite X
  · have : Fintype X := Fintype.ofFinite X
    have : DiscreteTopology X := inferInstance
    refine ⟨p, m, rfl, fun r _ => ?_⟩
    have hf_empty : frontier (ball p r) = ∅ := by
      rw [frontier_eq_closure_inter_closure, (isClosed_discrete _).closure_eq,
        (isClosed_discrete _).closure_eq, Set.inter_compl_self]
    rw [hf_empty, measure_empty]
  · haveI : Infinite X := not_finite_iff_infinite.mp hfin
    have hno_atom : ∀ x : X, μ {x} = 0 := no_atoms_of_minimal hmin hpres
    have heval_cont : ∀ z : X, Continuous (fun h : C(X, ℝ) => h z) :=
      fun z => Metric.continuous_iff.mpr fun h ε hε =>
        ⟨ε, hε, fun h' hh' => by
          have hle : |h' z - h z| ≤ ‖h' - h‖ := by
            simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (h' - h) z
          rw [Real.dist_eq]
          rw [dist_eq_norm] at hh'
          linarith⟩
    let H : Set C(X, ℝ) := {h | h p = 0 ∧ ∀ x : X, |h x| ≤ dist p x / 2}
    have hH_closed : IsClosed H := by
      have h1 : IsClosed {h : C(X, ℝ) | h p = 0} :=
        isClosed_eq (heval_cont p) continuous_const
      have h2 : IsClosed {h : C(X, ℝ) | ∀ x : X, |h x| ≤ dist p x / 2} := by
        have : {h : C(X, ℝ) | ∀ x : X, |h x| ≤ dist p x / 2} =
            ⋂ x : X, {h : C(X, ℝ) | |h x| ≤ dist p x / 2} := by ext h; simp
        rw [this]
        exact isClosed_iInter fun x =>
          isClosed_le (heval_cont x).abs continuous_const
      exact h1.inter h2
    have hH_nonempty : H.Nonempty := ⟨0, by simp [H]; intro x; positivity⟩
    have : CompleteSpace H := hH_closed.completeSpace_coe
    let K : ℕ → Set X := fun n => {x : X | (1 : ℝ) / (n + 1 : ℝ) ≤ dist p x}
    have hK_closed : ∀ n, IsClosed (K n) := fun n =>
      isClosed_le continuous_const (continuous_const.dist continuous_id)
    have hK_compact : ∀ n, IsCompact (K n) := fun n => (hK_closed n).isCompact
    let U : ℕ × ℕ → Set H := fun nk =>
      {h | ∀ r : ℝ, μ {x ∈ K nk.1 | dist p x + h.1 x = r} < ENNReal.ofReal (1 / (nk.2 + 1 : ℝ))}
    have hU_open : ∀ nk : ℕ × ℕ, IsOpen (U nk) := by
      intro ⟨n, k⟩
      let ε : ℝ := 1 / (k + 1 : ℝ)
      have hε_pos : 0 < ε := by positivity
      rw [← isClosed_compl_iff, ← isSeqClosed_iff_isClosed]
      intro hseq hlim hmem hconv
      have hr_ex : ∀ j, ∃ r : ℝ,
          ENNReal.ofReal ε ≤ μ {x ∈ K n | dist p x + (hseq j).1 x = r} := by
        intro j
        have hj := hmem j
        simp only [mem_compl_iff, U, mem_setOf_eq, not_forall, not_lt] at hj
        exact hj
      choose rseq hrseq using hr_ex
      obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
        (continuous_const.dist continuous_id : Continuous (fun x : X => dist p x)).continuousOn
      have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM p (mem_univ p))
      have hr_bdd : ∀ j, rseq j ∈ Set.Icc (0 : ℝ) (2 * M + 1) := by
        intro j
        by_contra hnot
        have hemp : {x ∈ K n | dist p x + (hseq j).1 x = rseq j} = ∅ := by
          ext x
          simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
          intro _ heq
          have hb : |dist p x| ≤ M := by simpa [Real.norm_eq_abs] using hM x (mem_univ x)
          have hdx : dist p x ≤ M := by linarith [(abs_le.mp hb).2]
          have hhx : |(hseq j).1 x| ≤ dist p x / 2 := (hseq j).2.2 x
          have hlb : 0 ≤ dist p x + (hseq j).1 x := by linarith [(abs_le.mp hhx).1, dist_nonneg (x := p) (y := x)]
          have hub : dist p x + (hseq j).1 x ≤ 2 * M + 1 := by linarith [(abs_le.mp hhx).2]
          exact hnot ⟨by linarith, by linarith⟩
        have hge := hrseq j
        rw [hemp, measure_empty] at hge
        exact not_le.mpr (ENNReal.ofReal_pos.mpr hε_pos) hge
      obtain ⟨r, hrIcc, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hr_bdd
      let A : ℕ → Set X := fun j => {x ∈ K n | dist p x + (hseq (φ j)).1 x = rseq (φ j)}
      let B : ℕ → Set X := fun m => ⋃ j ≥ m, A j
      have hA_meas : ∀ j, MeasurableSet (A j) := fun j =>
        ((hK_closed n).inter (isClosed_eq
          ((continuous_const.dist continuous_id).add (hseq (φ j)).1.continuous)
          continuous_const)).measurableSet
      have hB_meas : ∀ m, MeasurableSet (B m) := fun m =>
        MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hA_meas j
      have hB_anti : Antitone B := by
        intro m₁ m₂ hm x hx
        simp only [B, mem_iUnion] at hx ⊢
        obtain ⟨j, hj, hxj⟩ := hx
        exact ⟨j, hm.trans hj, hxj⟩
      have hB_sub : (⋂ m, B m) ⊆ {x ∈ K n | dist p x + hlim.1 x = r} := by
        intro x hx
        simp only [mem_iInter, B, mem_iUnion] at hx
        have hxK : x ∈ K n := by
          obtain ⟨j, _, hj⟩ := hx 0
          exact hj.1
        refine ⟨hxK, ?_⟩
        have hconv_val : Tendsto (fun j => dist p x + (hseq (φ j)).1 x) atTop
            (𝓝 (dist p x + hlim.1 x)) := by
          have h1 : Tendsto (fun j => (hseq (φ j)).1) atTop (𝓝 hlim.1) :=
            (continuous_subtype_val.continuousAt.tendsto.comp hconv).comp hφ_mono.tendsto_atTop
          have h2 : Tendsto (fun j => (hseq (φ j)).1 x) atTop (𝓝 (hlim.1 x)) :=
            (heval_cont x).continuousAt.tendsto.comp h1
          exact tendsto_const_nhds.add h2
        have hfreq : ∃ᶠ j in atTop, dist p x + (hseq (φ j)).1 x = rseq (φ j) := by
          rw [Filter.frequently_atTop]
          intro m
          obtain ⟨j, hj, hxj⟩ := hx m
          exact ⟨j, hj, hxj.2⟩
        have hzero : ∃ᶠ j in atTop,
            (dist p x + (hseq (φ j)).1 x) - rseq (φ j) = 0 :=
          hfreq.mono fun j hj => sub_eq_zero.mpr hj
        have htend0 : Tendsto (fun j => (dist p x + (hseq (φ j)).1 x) - rseq (φ j)) atTop
            (𝓝 ((dist p x + hlim.1 x) - r)) := hconv_val.sub hφ_lim
        by_contra hne_eq
        have hpos_d : 0 < |(dist p x + hlim.1 x) - r| := abs_pos.mpr (sub_ne_zero.mpr hne_eq)
        have hev : ∀ᶠ j in atTop,
            (dist p x + (hseq (φ j)).1 x) - rseq (φ j) ≠ 0 := by
          filter_upwards [htend0.eventually (isOpen_compl_singleton.mem_nhds
            (sub_ne_zero.mpr hne_eq))] with j hj
          exact hj
        exact (hzero.and_eventually hev).exists.elim fun _ ⟨h1, h2⟩ => h2 h1
      have hge_B : ∀ m, ENNReal.ofReal ε ≤ μ (B m) := fun m =>
        (hrseq (φ m)).trans (measure_mono fun x hx => mem_biUnion (show m ≤ m from le_rfl) hx)
      have hge_lim : ENNReal.ofReal ε ≤ μ {x ∈ K n | dist p x + hlim.1 x = r} := by
        calc ENNReal.ofReal ε
            ≤ ⨅ m, μ (B m) := le_iInf hge_B
          _ = μ (⋂ m, B m) :=
              (hB_anti.measure_iInter (fun m => (hB_meas m).nullMeasurableSet)
                ⟨0, measure_ne_top μ _⟩).symm
          _ ≤ μ {x ∈ K n | dist p x + hlim.1 x = r} := measure_mono hB_sub
      simp only [mem_compl_iff, U, mem_setOf_eq, not_forall, not_lt]
      exact ⟨r, hge_lim⟩
    have hU_dense : ∀ nk : ℕ × ℕ, Dense (U nk) := by
      intro ⟨n, k⟩
      let ε : ℝ := 1 / (k + 1 : ℝ)
      have hε_pos : 0 < ε := by positivity
      rw [Metric.dense_iff]
      intro h η hη_pos
      by_cases hKne : (K n).Nonempty
      · let s : ℝ := min (1 / 2) (η / (4 * (‖h.1‖ + 1)))
        have hs_pos : 0 < s := lt_min (by norm_num) (by positivity)
        have hs_lt1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        let h' : C(X, ℝ) := (1 - s) • h.1
        have hdist_h' : dist h' h.1 < η / 2 := by
          rw [dist_eq_norm]
          have : h' - h.1 = (-s) • h.1 := by dsimp [h']; ext x; simp; ring
          rw [this, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hs_pos]
          have h1 : s * ‖h.1‖ ≤ (η / (4 * (‖h.1‖ + 1))) * (‖h.1‖ + 1) :=
            mul_le_mul (min_le_right _ _) (by linarith) (norm_nonneg _) (by positivity)
          have hden : ‖h.1‖ + 1 ≠ 0 := by positivity
          have h2 : (η / (4 * (‖h.1‖ + 1))) * (‖h.1‖ + 1) = η / 4 := by
            field_simp [hden]
          linarith
        let δ₁ : ℝ := min (η / 4) (s / (4 * (n + 1 : ℝ)))
        have hδ₁_pos : 0 < δ₁ := lt_min (by positivity) (by positivity)
        have hsmall_ball : ∀ q ∈ K n, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / (2 * (n + 1 : ℝ)) ∧
            μ (ball q δ) < ENNReal.ofReal ε := by
          intro q _
          let Bq : ℕ → Set X := fun j => ball q (1 / (j + 1 : ℝ))
          have hBq_anti : Antitone Bq := by
            intro j₁ j₂ hj x hx
            simp only [Bq, mem_ball] at hx ⊢
            have hle : (1 : ℝ) / (j₂ + 1 : ℝ) ≤ 1 / (j₁ + 1 : ℝ) := by
              gcongr
            linarith
          have hBq_inter : (⋂ j, Bq j) = {q} := by
            ext x
            simp only [mem_iInter, Bq, mem_ball, mem_singleton_iff]
            constructor
            · intro hx
              have h0 : dist x q ≤ 0 := by
                by_contra hgt
                push_neg at hgt
                obtain ⟨j, hj⟩ := exists_nat_one_div_lt hgt
                linarith [hx j]
              exact dist_eq_zero.mp (le_antisymm h0 dist_nonneg)
            · rintro rfl j
              simp; positivity
          have hiInf : (⨅ j, μ (Bq j)) = 0 := by
            rw [← hBq_anti.measure_iInter (fun j => isOpen_ball.measurableSet.nullMeasurableSet)
              ⟨0, measure_ne_top μ _⟩, hBq_inter, hno_atom q]
          have hlt_top : (⨅ j, μ (Bq j)) < ENNReal.ofReal ε := by
            rw [hiInf]; exact ENNReal.ofReal_pos.mpr hε_pos
          obtain ⟨j, hj⟩ := iInf_lt_iff.mp hlt_top
          let j' := max j (2 * (n + 1))
          refine ⟨1 / (j' + 1 : ℝ), by positivity, ?_, ?_⟩
          · have : (2 * (n + 1) : ℝ) ≤ (j' + 1 : ℝ) := by
              have : 2 * (n + 1) ≤ j' := le_max_right _ _
              exact_mod_cast Nat.le_succ_of_le this
            exact one_div_le_one_div_of_le (by positivity) this
          · have hsub : ball q (1 / (j' + 1 : ℝ)) ⊆ Bq j := by
              intro x hx
              simp only [Bq, mem_ball] at hx ⊢
              have : (j : ℝ) ≤ (j' : ℝ) := by exact_mod_cast le_max_left j (2 * (n + 1))
              have hle : (1 : ℝ) / (j' + 1 : ℝ) ≤ 1 / (j + 1 : ℝ) := by gcongr
              linarith
            exact lt_of_le_of_lt (measure_mono hsub) hj
        choose δfn hδ_pos hδ_le hδ_meas using hsmall_ball
        have hcover : K n ⊆ ⋃ q : K n, ball q.1 (δfn q.1 q.2 / 3) := by
          intro x hx
          exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (by linarith [hδ_pos x hx])⟩
        obtain ⟨u, hu⟩ := (hK_compact n).elim_finite_subcover
          (fun q : K n => ball q.1 (δfn q.1 q.2 / 3))
          (fun _ => isOpen_ball) hcover
        have hune : u.Nonempty := by
          by_contra hem
          rw [Finset.not_nonempty_iff_eq_empty] at hem
          subst hem
          rcases hKne with ⟨x, hx⟩
          have := hu hx
          simp at this
        let M := u.card
        let e : Fin M ≃ u := u.equivFin.symm
        let qpt : Fin M → K n := fun i => (e i).1
        let ψ : Fin M → C(X, ℝ) := fun i =>
          ⟨fun x => max 0 (δfn (qpt i).1 (qpt i).2 - dist x (qpt i).1),
            continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))⟩
        let τ : ℝ := δ₁ / ((M : ℝ) + 1)
        have hτ_pos : 0 < τ := by positivity
        let fpair : X × X → ℝ := fun z =>
          (dist p z.1 + h' z.1) - (dist p z.2 + h' z.2)
        let gpair : Fin M → X × X → ℝ := fun i z => ψ i z.1 - ψ i z.2
        have hf_meas : Measurable fpair :=
          (((continuous_const.dist continuous_id).add h'.continuous).comp continuous_fst |>.sub
            (((continuous_const.dist continuous_id).add h'.continuous).comp continuous_snd)).measurable
        have hg_meas : ∀ i, Measurable (gpair i) := fun i =>
          (((ψ i).continuous.comp continuous_fst).sub ((ψ i).continuous.comp continuous_snd)).measurable
        let ν : Measure (X × X) := (μ.restrict (K n)).prod (μ.restrict (K n))
        haveI : IsFiniteMeasure ν := by infer_instance
        obtain ⟨c, hc_mem, hc_zero⟩ := exists_good_coeffs ν hτ_pos fpair gpair hf_meas hg_meas
        let pert : C(X, ℝ) := ∑ i : Fin M, c i • ψ i
        let hnew_c : C(X, ℝ) := h' + pert
        have hpert_nn : ∀ x, 0 ≤ pert x := by
          intro x
          simp only [pert, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
          exact Finset.sum_nonneg fun i _ => mul_nonneg (hc_mem i).1 (le_max_left _ _)
        have hpert_le : ∀ x, pert x ≤ δ₁ := by
          intro x
          simp only [pert, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
          calc ∑ i : Fin M, c i * ψ i x
              ≤ ∑ _ : Fin M, τ * 1 := by
                  refine Finset.sum_le_sum fun i _ => mul_le_mul (hc_mem i).2 ?_ (le_max_left _ _) hτ_pos.le
                  apply max_le (by norm_num)
                  have h1 := hδ_le (qpt i).1 (qpt i).2
                  have h2 : (1 : ℝ) / (2 * (n + 1 : ℝ)) ≤ 1 :=
                    div_le_one_of_le₀ (by linarith) (by positivity)
                  linarith [dist_nonneg (x := x) (y := (qpt i).1)]
            _ = (M : ℝ) * τ := by simp
            _ ≤ ((M : ℝ) + 1) * τ := by nlinarith
            _ = δ₁ := by dsimp [τ]; field_simp
        have hnew_H : hnew_c ∈ H := by
          refine ⟨?_, ?_⟩
          · have hpert_p : pert p = 0 := by
              simp only [pert, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
              refine Finset.sum_eq_zero fun i _ => ?_
              have hq_ge : (1 : ℝ) / (n + 1 : ℝ) ≤ dist p (qpt i).1 := (qpt i).2
              have hδi_le : δfn (qpt i).1 (qpt i).2 ≤ 1 / (2 * (n + 1 : ℝ)) :=
                hδ_le (qpt i).1 (qpt i).2
              have hψp : ψ i p = 0 := by
                dsimp [ψ]
                exact max_eq_left (by
                  have : (1 : ℝ) / (2 * (n + 1 : ℝ)) ≤ 1 / (n + 1 : ℝ) :=
                    one_div_le_one_div_of_le (by positivity) (by linarith)
                  linarith)
              rw [hψp, mul_zero]
            simp [hnew_c, h', h.2.1, hpert_p]
          · intro x
            by_cases hpx : pert x = 0
            · simp only [hnew_c, ContinuousMap.add_apply, hpx, add_zero, h',
                ContinuousMap.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by linarith : 0 < 1 - s)]
              nlinarith [h.2.2 x, dist_nonneg (x := p) (y := x)]
            · have hpos_sum : ∃ i : Fin M, 0 < ψ i x := by
                by_contra hno
                push_neg at hno
                apply hpx
                simp only [pert, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
                refine Finset.sum_eq_zero fun i _ => ?_
                have : ψ i x = 0 := le_antisymm (hno i) (le_max_left _ _)
                rw [this, mul_zero]
              obtain ⟨i, hi⟩ := hpos_sum
              have hdi : dist x (qpt i).1 < δfn (qpt i).1 (qpt i).2 := by
                dsimp [ψ] at hi
                have := lt_max_iff.mp hi
                rcases this with h0 | h1
                · exact absurd h0 (lt_irrefl 0)
                · linarith
              have hq_ge : (1 : ℝ) / (n + 1 : ℝ) ≤ dist p (qpt i).1 := (qpt i).2
              have hδi_le : δfn (qpt i).1 (qpt i).2 ≤ 1 / (2 * (n + 1 : ℝ)) :=
                hδ_le (qpt i).1 (qpt i).2
              have hpx_gt : (1 : ℝ) / (2 * (n + 1 : ℝ)) ≤ dist p x := by
                have htri : dist p (qpt i).1 ≤ dist p x + dist x (qpt i).1 := dist_triangle _ _ _
                have hhalf : (1 : ℝ) / (n + 1 : ℝ) - 1 / (2 * (n + 1 : ℝ)) = 1 / (2 * (n + 1 : ℝ)) := by
                  field_simp; ring
                linarith
              have hδ₁_le : δ₁ ≤ s / (4 * (n + 1 : ℝ)) := min_le_right _ _
              have hslack : pert x ≤ s * dist p x / 2 := by
                calc pert x ≤ δ₁ := hpert_le x
                  _ ≤ s / (4 * (n + 1 : ℝ)) := hδ₁_le
                  _ = s * (1 / (2 * (n + 1 : ℝ))) / 2 := by field_simp; ring
                  _ ≤ s * dist p x / 2 := by nlinarith
              have h1 : |h' x| ≤ (1 - s) * dist p x / 2 := by
                simp only [h', ContinuousMap.smul_apply, smul_eq_mul, abs_mul,
                  abs_of_pos (by linarith : 0 < 1 - s)]
                nlinarith [h.2.2 x]
              calc |h' x + pert x| ≤ |h' x| + |pert x| := abs_add_le _ _
                _ = |h' x| + pert x := by rw [abs_of_nonneg (hpert_nn x)]
                _ ≤ (1 - s) * dist p x / 2 + s * dist p x / 2 := add_le_add h1 hslack
                _ = dist p x / 2 := by ring
        let hnew : H := ⟨hnew_c, hnew_H⟩
        have hdist_new : dist hnew h < η := by
          change dist hnew_c h.1 < η
          have hdp : dist hnew_c h' ≤ δ₁ := by
            rw [dist_eq_norm, show hnew_c - h' = pert by dsimp [hnew_c]; abel]
            rw [ContinuousMap.norm_le _ hδ₁_pos.le]
            intro x
            rw [Real.norm_eq_abs, abs_of_nonneg (hpert_nn x)]
            exact hpert_le x
          calc dist hnew_c h.1 ≤ dist hnew_c h' + dist h' h.1 := dist_triangle _ _ _
            _ < δ₁ + η / 2 := by linarith
            _ ≤ η / 4 + η / 2 := by linarith [min_le_left (η / 4) (s / (4 * (n + 1 : ℝ)))]
            _ < η := by linarith
        have hnew_U : hnew ∈ U (n, k) := by
          intro r
          let S : Set X := {x ∈ K n | dist p x + hnew.1 x = r}
          have hS_sub : S ⊆ K n := fun _ hx => hx.1
          have hS_meas : MeasurableSet S :=
            ((hK_closed n).inter (isClosed_eq
              ((continuous_const.dist continuous_id).add hnew.1.continuous)
              continuous_const)).measurableSet
          by_contra hge
          push_neg at hge
          have hS_pos : 0 < μ S := lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hε_pos) hge
          have hprod_sub : (S ×ˢ S) ∩ {z | ∃ i, ψ i z.1 ≠ ψ i z.2} ⊆
              {z | fpair z + ∑ i, c i * gpair i z = 0 ∧ ∃ i, gpair i z ≠ 0} := by
            intro z ⟨⟨hx, hy⟩, hi⟩
            refine ⟨?_, let ⟨i, hi⟩ := hi; ⟨i, sub_ne_zero.mpr hi⟩⟩
            have heq_xy : (dist p z.1 + hnew.1 z.1) - (dist p z.2 + hnew.1 z.2) = 0 := by
              rw [hx.2, hy.2, sub_self]
            have hexp : fpair z + ∑ i, c i * gpair i z =
                (dist p z.1 + hnew.1 z.1) - (dist p z.2 + hnew.1 z.2) := by
              simp only [fpair, gpair, hnew, hnew_c, pert, ContinuousMap.add_apply,
                ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
                mul_sub, Finset.sum_sub_distrib]
              ring
            rw [hexp, heq_xy]
          have hbad_zero : ν ((S ×ˢ S) ∩ {z | ∃ i, ψ i z.1 ≠ ψ i z.2}) = 0 :=
            measure_mono_null hprod_sub hc_zero
          have hdiff_meas : MeasurableSet {z : X × X | ∃ i, ψ i z.1 ≠ ψ i z.2} := by
            have : {z : X × X | ∃ i, ψ i z.1 ≠ ψ i z.2} =
                ⋃ i : Fin M, {z | ψ i z.1 ≠ ψ i z.2} := by ext z; simp
            rw [this]
            exact MeasurableSet.iUnion fun i => by
              have hm : Measurable (fun z : X × X => ψ i z.1 - ψ i z.2) :=
                ((ψ i).continuous.comp continuous_fst).sub
                  ((ψ i).continuous.comp continuous_snd) |>.measurable
              convert hm (measurableSet_singleton 0).compl using 1
              ext z; simp [sub_eq_zero]
          have hν_zero : (μ.restrict S).prod (μ.restrict S) {z | ∃ i, ψ i z.1 ≠ ψ i z.2} = 0 := by
            have h1 : (μ.restrict S).prod (μ.restrict S) = ν.restrict (S ×ˢ S) := by
              change (μ.restrict S).prod (μ.restrict S) =
                ((μ.restrict (K n)).prod (μ.restrict (K n))).restrict (S ×ˢ S)
              rw [← Measure.prod_restrict, Measure.restrict_restrict hS_meas,
                Set.inter_eq_left.mpr hS_sub]
            rw [h1, Measure.restrict_apply hdiff_meas, Set.inter_comm]
            exact hbad_zero
          rw [Measure.prod_apply hdiff_meas] at hν_zero
          have hae_x : ∀ᵐ x ∂(μ.restrict S),
              (μ.restrict S) {y | ∃ i, ψ i x ≠ ψ i y} = 0 :=
            (lintegral_eq_zero_iff (measurable_measure_prodMk_left hdiff_meas)).mp hν_zero
          have hS_ne_zero : μ.restrict S ≠ 0 := by
            intro h0
            have h1 := congr_arg (fun mm : Measure X => mm Set.univ) h0
            simp only [Measure.restrict_apply_univ, Measure.coe_zero, Pi.zero_apply] at h1
            exact hS_pos.ne' h1
          have : NeZero (μ.restrict S) := ⟨hS_ne_zero⟩
          have hmemS : ∀ᵐ x ∂(μ.restrict S), x ∈ S := ae_restrict_mem hS_meas
          obtain ⟨x₀, hx₀S, hx₀_zero⟩ := (hmemS.and hae_x).exists
          have hx₀_cov := hu hx₀S.1
          simp only [mem_iUnion] at hx₀_cov
          obtain ⟨q, hqu, hx₀_ball⟩ := hx₀_cov
          let i₀ : Fin M := e.symm ⟨q, hqu⟩
          have hq_eq : qpt i₀ = q := by simp [qpt, i₀]
          have hψ_pos : 0 < ψ i₀ x₀ := by
            dsimp [ψ]
            rw [hq_eq]
            rw [mem_ball] at hx₀_ball
            exact lt_max_of_lt_right (by linarith [hδ_pos q.1 q.2])
          have hsub_ball : S \ ball q.1 (δfn q.1 q.2) ⊆ {y | ∃ i, ψ i x₀ ≠ ψ i y} := by
            intro y ⟨_, hynot⟩
            refine ⟨i₀, fun heq => hynot ?_⟩
            rw [mem_ball]
            rw [heq] at hψ_pos
            dsimp [ψ] at hψ_pos
            rw [hq_eq] at hψ_pos
            have h1 : 0 < δfn q.1 q.2 - dist y q.1 := by
              rcases lt_max_iff.mp hψ_pos with h0 | h1
              · exact absurd h0 (lt_irrefl 0)
              · exact h1
            linarith
          have hμ_diff : μ (S \ ball q.1 (δfn q.1 q.2)) = 0 := by
            have h1 : (μ.restrict S) (S \ ball q.1 (δfn q.1 q.2)) = 0 :=
              measure_mono_null hsub_ball hx₀_zero
            rw [Measure.restrict_apply (hS_meas.diff isOpen_ball.measurableSet),
              Set.inter_eq_left.mpr Set.diff_subset] at h1
            exact h1
          have hμ_le : μ S ≤ μ (ball q.1 (δfn q.1 q.2)) := by
            calc μ S ≤ μ (ball q.1 (δfn q.1 q.2) ∪ (S \ ball q.1 (δfn q.1 q.2))) :=
                  measure_mono fun y hy => by
                    by_cases hb : y ∈ ball q.1 (δfn q.1 q.2)
                    · exact Or.inl hb
                    · exact Or.inr ⟨hy, hb⟩
              _ ≤ μ (ball q.1 (δfn q.1 q.2)) + μ (S \ ball q.1 (δfn q.1 q.2)) :=
                  measure_union_le _ _
              _ = μ (ball q.1 (δfn q.1 q.2)) := by rw [hμ_diff, add_zero]
          exact not_le.mpr (lt_of_le_of_lt hμ_le (hδ_meas q.1 q.2)) hge
        exact ⟨hnew, hdist_new, hnew_U⟩
      · refine ⟨h, mem_ball_self hη_pos, fun r => ?_⟩
        have hemp : {x ∈ K n | dist p x + h.1 x = r} = ∅ := by
          ext x; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
          intro hx; exact absurd ⟨x, hx⟩ hKne
        rw [hemp, measure_empty]
        exact ENNReal.ofReal_pos.mpr hε_pos
    have hdense_all : Dense (⋂ nk : ℕ × ℕ, U nk) :=
      dense_iInter_of_isOpen hU_open hU_dense
    haveI : Nonempty H := hH_nonempty.to_subtype
    obtain ⟨hstar, hhstar⟩ := hdense_all.nonempty
    let ρ : X → ℝ := fun x => dist p x + hstar.1 x
    have hρ_cont : Continuous ρ := (continuous_const.dist continuous_id).add hstar.1.continuous
    have hρ_nn : ∀ x, 0 ≤ ρ x := fun x => by
      have := (abs_le.mp (hstar.2.2 x)).1
      linarith [dist_nonneg (x := p) (y := x)]
    have hρ0 : ∀ x, ρ x = 0 ↔ x = p := by
      intro x
      constructor
      · intro h0
        have := (abs_le.mp (hstar.2.2 x)).1
        have hdx : dist p x = 0 := le_antisymm (by linarith) dist_nonneg
        exact (dist_eq_zero.mp hdx).symm
      · rintro rfl; simp [ρ, hstar.2.1]
    have hlevel_zero : ∀ r : ℝ, 0 < r → μ {x : X | ρ x = r} = 0 := by
      intro r hr
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (by linarith : 0 < 2 * r / 3)
      have hsubK : {x : X | ρ x = r} ⊆ {x ∈ K n | dist p x + hstar.1 x = r} := by
        intro x hx
        refine ⟨?_, hx⟩
        have hb := (abs_le.mp (hstar.2.2 x)).2
        have hdx : 2 * r / 3 ≤ dist p x := by dsimp [ρ] at hx; linarith
        exact hn.le.trans hdx
      have hle_all : ∀ k : ℕ, μ {x : X | ρ x = r} ≤ ENNReal.ofReal (1 / (k + 1 : ℝ)) := by
        intro k
        have hmem := mem_iInter.mp hhstar (n, k) r
        exact (measure_mono hsubK).trans hmem.le
      refine le_antisymm ?_ zero_le
      have htend : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / (k + 1 : ℝ))) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
      exact ge_of_tendsto' htend hle_all
    let d : MetricSpace X := radialMetricSpace hρ_cont hρ_nn hρ0
    have hd_dist : ∀ x y : X, @dist X d.toPseudoMetricSpace.toDist x y = @radialDist X m ρ x y :=
      @radialMetricSpace_dist X m hcomp ρ p hρ_cont hρ_nn hρ0
    refine ⟨p, d, rfl, fun r hr => ?_⟩
    have hsub_level : @frontier X m.toUniformSpace.toTopologicalSpace
        (@Metric.ball X d.toPseudoMetricSpace p r) ⊆ {x : X | ρ x = r} := by
      intro x hx
      have hopen : @IsOpen X m.toUniformSpace.toTopologicalSpace
          (@Metric.ball X d.toPseudoMetricSpace p r) := by
        change @IsOpen X d.toUniformSpace.toTopologicalSpace
          (@Metric.ball X d.toPseudoMetricSpace p r)
        exact @Metric.isOpen_ball X d.toPseudoMetricSpace p r
      have hnot : x ∉ @Metric.ball X d.toPseudoMetricSpace p r := by
        intro hin
        have hmem_int : x ∈ @interior X m.toUniformSpace.toTopologicalSpace
            (@Metric.ball X d.toPseudoMetricSpace p r) := by
          rw [hopen.interior_eq]
          exact hin
        exact hx.2 hmem_int
      have hge : r ≤ ρ x := by
        have hnotlt : ¬ @dist X d.toPseudoMetricSpace.toDist p x < r := by
          intro hlt
          apply hnot
          change @dist X d.toPseudoMetricSpace.toDist x p < r
          rw [d.dist_comm]
          exact hlt
        rw [hd_dist, @radialDist_center X m ρ p hρ_nn ((hρ0 p).mpr rfl) x] at hnotlt
        linarith
      have hcl : x ∈ @closure X m.toUniformSpace.toTopologicalSpace {y : X | ρ y ≤ r} := by
        refine @closure_mono X m.toUniformSpace.toTopologicalSpace _ _ (fun y hy => ?_) x hx.1
        have hlt : @dist X d.toPseudoMetricSpace.toDist p y < r := by
          have hy' : @dist X d.toPseudoMetricSpace.toDist y p < r := hy
          rw [d.dist_comm] at hy'
          exact hy'
        rw [hd_dist, @radialDist_center X m ρ p hρ_nn ((hρ0 p).mpr rfl) y] at hlt
        exact hlt.le
      have hclosed : @IsClosed X m.toUniformSpace.toTopologicalSpace {y : X | ρ y ≤ r} :=
        isClosed_le hρ_cont continuous_const
      rw [hclosed.closure_eq] at hcl
      exact le_antisymm hcl hge
    exact measure_mono_null hsub_level (hlevel_zero r hr)
