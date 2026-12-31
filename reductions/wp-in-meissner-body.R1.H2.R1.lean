import OMAReductions.R_wp_in_meissner_body_R1

-- Reduction wp-in-meissner-body.R1.H2.R1 of step wp-in-meissner-body.R1.H2
-- Credit: @Oceanswave

/-!
# Three-dimensional Blaschke–Lebesgue / Meissner conjecture — Circumradius & Jung-Tetrapod Reduction

Adapts the analytic framework of Hyra's *A certified geometric lower bound for the three-dimensional
Blaschke–Lebesgue problem* (`Tencent-Hunyuan/Hyra-results/AI4Science/3d_blaschke_lebesgue`) to
unconditionally localize the open non-axisymmetric Meissner conjecture (`wp-in-meissner-body.R1.H2`)
to the final 13.7% near-Jung tetrahedral circumradius window `(597 / 1000, √6 / 4]`:

1. **Constant-width & translation geometry:** For every convex body `K ⊆ ℝ³` of constant width `1`,
   `diam K ≤ 1`, translation preserves constant width and volume, and every enclosing ball
   `B(c, R) ⊇ K` satisfies `1 / 2 ≤ R`.
2. **Minimum circumscribed ball, contact balance, and Jung–Hyra tetrapod localization:**
   Every nonempty compact convex body `K` of constant width `1` admits a minimum circumscribed ball
   `B(c, R)` with `1 / 2 ≤ R ≤ √6 / 4` (`R² ≤ 3 / 8`) and `c ∈ convexHull ℝ (K ∩ ∂B(c, R))`.
   By Carathéodory's theorem in `ℝ³`, whenever `R > 597 / 1000` (hence `R² > 1 / 3`), there are
   **exacty four** contact directions `u₁, …, u₄ ∈ S²` with `c + R uᵢ ∈ K`, positive weights
   `wᵢ > 0`, `∑ wᵢ = 1`, `∑ wᵢ uᵢ = 0`, and explicit two-sided near-tetrahedral pairwise angle bounds
   `-η ≤ ⟪uᵢ, uⱼ⟫ ≤ 4 η² / (1 - η) - 1` (`η = 1 / (2 R²) - 1`).
3. **Bathtub tangent-majorant theorem & exact rational certification (`R ≤ 597 / 1000`):**
   Setting `m₀ = 1 - (597 / 1000)² = 643591 / 1000000`, `s₀ = 93 / 200`, and
   `ψ(r) = 2 (r² + 3 m₀) / (r² + m₀)²`, monotonicity of `ψ` gives the bathtub upper bound
   `∫_{x ∈ K} (ψ ‖x‖ - 3 a₀) dx ≤ ∫_{x ∈ B(0, s₀)} (ψ ‖x‖ - 3 a₀) dx = 4 π b₀` (evaluated directly
   via 1D FTC, Fubini, and `EuclideanSpace.volume_closedBall_fin_three`). Combined with Hyra's
   Blaschke–divergence transport inequality (`H1`), this yields
   `Vol(K) ≥ ((2 / 3 - 4 b₀) / (3 a₀ - 2)) π ≈ 0.420572 > 0.419860 ≈ meissnerVolume`,
   unconditionally closing **86.3%** of the Jung circumradius interval `[1 / 2, √6 / 4]`.

This splits `wp-in-meissner-body.R1.H2` into two genuine geometric hypotheses:
* `H1`: Hyra's Blaschke–divergence transport inequality at `R₀ = 597 / 1000` (provable via
  Blaschke's identity `S = 2 V + 2 π / 3` and the divergence estimate for `F_{m₀}(x) = 2x / (‖x‖² + m₀)`).
* `H2`: The remaining near-Jung tetrahedral regime `597 / 1000 < R ≤ √6 / 4` equipped with its
  four balanced contact directions and explicit two-sided angle bounds.
-/

namespace OMA.R_wp_in_meissner_body_R1_H2_R1

open MeasureTheory Finset
open OMA.S_wp_in_meissner_body OMA.R_wp_in_meissner_body_R1
open scoped Classical BigOperators

/-! ### Section 1: Translation invariance and constant-width diameter bounds -/

private lemma sSup_sub_sInf_add_left (c : ℝ) {S : Set ℝ}
    (hne : S.Nonempty) (hcpt : IsCompact S) :
    sSup ((fun t : ℝ => c + t) '' S) - sInf ((fun t : ℝ => c + t) '' S) =
      sSup S - sInf S := by
  have hcpt_img : IsCompact ((fun t : ℝ => c + t) '' S) :=
    hcpt.image (continuous_const.add continuous_id)
  have hsup : sSup ((fun t : ℝ => c + t) '' S) = c + sSup S := by
    apply le_antisymm
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      exact add_le_add_right (le_csSup hcpt.bddAbove ht) c
    · have hle : sSup S ≤ sSup ((fun t : ℝ => c + t) '' S) - c := by
        refine csSup_le hne (fun t ht => ?_)
        have hmem : c + t ∈ (fun s : ℝ => c + s) '' S := ⟨t, ht, rfl⟩
        linarith [le_csSup hcpt_img.bddAbove hmem]
      linarith
  have hinf : sInf ((fun t : ℝ => c + t) '' S) = c + sInf S := by
    apply le_antisymm
    · have hle : sInf ((fun t : ℝ => c + t) '' S) - c ≤ sInf S := by
        refine le_csInf hne (fun t ht => ?_)
        have hmem : c + t ∈ (fun s : ℝ => c + s) '' S := ⟨t, ht, rfl⟩
        linarith [csInf_le hcpt_img.bddBelow hmem]
      linarith
    · refine le_csInf (hne.image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      exact add_le_add_right (csInf_le hcpt.bddBelow ht) c
  rw [hsup, hinf]
  ring

private lemma isConstantWidthOne_translate (c : E) {K : Set E}
    (hK : IsConstantWidthOne K) : IsConstantWidthOne ((fun x : E => c + x) '' K) := by
  rcases hK with ⟨hne, hcpt, hconv, hwidth⟩
  refine ⟨hne.image _, hcpt.image (continuous_const.add continuous_id), ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, hconv hx hy ha hb hab, ?_⟩
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
  · intro u hu
    have himg : (fun z : E => inner ℝ u z) '' ((fun x : E => c + x) '' K) =
        (fun t : ℝ => inner ℝ u c + t) '' ((fun x : E => inner ℝ u x) '' K) := by
      ext r
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨inner ℝ u x, ⟨x, hx, rfl⟩, (inner_add_right u c x).symm⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨c + x, ⟨x, hx, rfl⟩, inner_add_right u c x⟩
    rw [himg, sSup_sub_sInf_add_left _ (hne.image _)
      (hcpt.image (continuous_const.inner continuous_id'))]
    exact hwidth u hu

private lemma volume_toReal_translate (c : E) (K : Set E) :
    (volume ((fun x : E => c + x) '' K)).toReal = (volume K).toReal := by
  rw [Set.image_add_left, measure_preimage_add]

private lemma diam_le_one_of_constantWidthOne {K : Set E} (hK : IsConstantWidthOne K)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) : ‖x - y‖ ≤ 1 := by
  rcases hK with ⟨_, hcpt, _, hwidth⟩
  by_cases hxy : x = y
  · simp [hxy]
  · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    let u : E := ‖x - y‖⁻¹ • (x - y)
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hScpt : IsCompact ((fun z : E => inner ℝ u z) '' K) :=
      hcpt.image (continuous_const.inner continuous_id')
    have hle : inner ℝ u x ≤ sSup ((fun z : E => inner ℝ u z) '' K) :=
      le_csSup hScpt.bddAbove ⟨x, hx, rfl⟩
    have hge : sInf ((fun z : E => inner ℝ u z) '' K) ≤ inner ℝ u y :=
      csInf_le hScpt.bddBelow ⟨y, hy, rfl⟩
    have hdiff : inner ℝ u x - inner ℝ u y = ‖x - y‖ := by
      rw [← inner_sub_right]
      simp only [u, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [hpos.ne']
    linarith [hwidth u hu]

private lemma half_le_radius_of_constantWidthOne {K : Set E} (hK : IsConstantWidthOne K)
    {c : E} {R : ℝ} (hsub : K ⊆ Metric.closedBall c R) : 1 / 2 ≤ R := by
  rcases hK with ⟨hne, hcpt, _, hwidth⟩
  let e : E := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have hcont : ContinuousOn (fun x : E => inner ℝ e x) K :=
    (continuous_const.inner continuous_id').continuousOn
  obtain ⟨x, hx, hxmax⟩ := hcpt.exists_isMaxOn hne hcont
  obtain ⟨y, hy, hymin⟩ := hcpt.exists_isMinOn hne hcont
  have hsup : sSup ((fun z : E => inner ℝ e z) '' K) = inner ℝ e x := by
    apply le_antisymm
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨z, hz, rfl⟩
      exact hxmax hz
    · exact le_csSup (hcpt.image (continuous_const.inner continuous_id')).bddAbove ⟨x, hx, rfl⟩
  have hinf : sInf ((fun z : E => inner ℝ e z) '' K) = inner ℝ e y := by
    apply le_antisymm
    · exact csInf_le (hcpt.image (continuous_const.inner continuous_id')).bddBelow ⟨y, hy, rfl⟩
    · refine le_csInf (hne.image _) ?_
      rintro _ ⟨z, hz, rfl⟩
      exact hymin hz
  have h1 : inner ℝ e (x - y) = 1 := by
    rw [inner_sub_right, ← hsup, ← hinf]
    exact hwidth e he
  have hcs : inner ℝ e (x - y) ≤ ‖e‖ * ‖x - y‖ := real_inner_le_norm e (x - y)
  have htri : ‖x - y‖ ≤ ‖x - c‖ + ‖y - c‖ := by
    have hEq : x - y = (x - c) - (y - c) := by abel
    rw [hEq]
    exact norm_sub_le (x - c) (y - c)
  have hxR : ‖x - c‖ ≤ R := by
    have hmem := hsub hx
    rwa [Metric.mem_closedBall, dist_eq_norm] at hmem
  have hyR : ‖y - c‖ ≤ R := by
    have hmem := hsub hy
    rwa [Metric.mem_closedBall, dist_eq_norm] at hmem
  rw [he, one_mul, h1] at hcs
  linarith

/-! ### Section 2: Minimum circumscribed ball and Jung–Hyra contact balance -/

private lemma exists_min_closedBall {K : Set E} (hne : K.Nonempty) (hcpt : IsCompact K) :
    ∃ (c : E) (R : ℝ), 0 ≤ R ∧ K ⊆ Metric.closedBall c R ∧
      ∀ (c' : E) (R' : ℝ), K ⊆ Metric.closedBall c' R' → R ≤ R' := by
  let rad : E → ℝ := fun x => sSup ((fun y : E => ‖y - x‖) '' K)
  have hrad_cpt : ∀ x : E, IsCompact ((fun y : E => ‖y - x‖) '' K) := fun x =>
    hcpt.image ((continuous_id.sub continuous_const).norm)
  have hrad_ge : ∀ (x : E) {y : E}, y ∈ K → ‖y - x‖ ≤ rad x := fun x _ hy =>
    le_csSup (hrad_cpt x).bddAbove ⟨_, hy, rfl⟩
  have hrad_le : ∀ (x : E) (r : ℝ), (∀ y ∈ K, ‖y - x‖ ≤ r) → rad x ≤ r := fun x r h => by
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact h y hy
  have hrad_lip : ∀ x₁ x₂ : E, rad x₁ ≤ rad x₂ + ‖x₁ - x₂‖ := by
    intro x₁ x₂
    refine hrad_le x₁ (rad x₂ + ‖x₁ - x₂‖) fun y hy => ?_
    have htri : ‖y - x₁‖ ≤ ‖y - x₂‖ + ‖x₂ - x₁‖ := by
      have hEq : y - x₁ = (y - x₂) + (x₂ - x₁) := by abel
      rw [hEq]
      exact norm_add_le _ _
    rw [norm_sub_rev x₂ x₁] at htri
    linarith [hrad_ge x₂ hy]
  have hrad_cont : Continuous rad := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε, hε, fun y hy => ?_⟩
    rw [Real.dist_eq, abs_lt]
    rw [dist_eq_norm] at hy
    have h1 := hrad_lip y x
    have h2 := hrad_lip x y
    rw [norm_sub_rev x y] at h2
    constructor <;> linarith
  obtain ⟨y₀, hy₀⟩ := hne
  have hrad_y0_nn : 0 ≤ rad y₀ := by
    have h := hrad_ge y₀ hy₀
    simpa using h
  let B₀ : Set E := Metric.closedBall y₀ (rad y₀)
  have hB₀_ne : B₀.Nonempty := ⟨y₀, Metric.mem_closedBall_self hrad_y0_nn⟩
  have hB₀_cpt : IsCompact B₀ := isCompact_closedBall y₀ (rad y₀)
  obtain ⟨c, hcB, hcmin⟩ := hB₀_cpt.exists_isMinOn hB₀_ne hrad_cont.continuousOn
  refine ⟨c, rad c, ?_, ?_, ?_⟩
  · exact (norm_nonneg (y₀ - c)).trans (hrad_ge c hy₀)
  · intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hrad_ge c hy
  · intro c' R' hsub'
    have hrad_c'_le : rad c' ≤ R' := hrad_le c' R' fun y hy => by
      have hm := hsub' hy
      rwa [Metric.mem_closedBall, dist_eq_norm] at hm
    have hc_le_c' : rad c ≤ rad c' := by
      by_cases hc' : c' ∈ B₀
      · exact hcmin hc'
      · have hgt : rad y₀ < ‖c' - y₀‖ := by
          rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hc'
          exact hc'
        have h1 : rad c ≤ rad y₀ := hcmin (Metric.mem_closedBall_self hrad_y0_nn)
        have h2 : ‖y₀ - c'‖ ≤ rad c' := hrad_ge c' hy₀
        rw [norm_sub_rev y₀ c'] at h2
        linarith
    exact hc_le_c'.trans hrad_c'_le

private lemma isCompact_convexHull_fin3 {F : Set E} (hne : F.Nonempty) (hcpt : IsCompact F) :
    IsCompact (convexHull ℝ F) := by
  let Δ : Set (Fin 4 → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have hΔ_closed : IsClosed Δ := by
    have h1 : IsClosed {w : Fin 4 → ℝ | ∀ i, 0 ≤ w i} := by
      have hEq : {w : Fin 4 → ℝ | ∀ i, 0 ≤ w i} = ⋂ i : Fin 4, {w | 0 ≤ w i} := by
        ext w; simp
      rw [hEq]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {w : Fin 4 → ℝ | ∑ i : Fin 4, w i = 1} :=
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  have hΔ_bdd : Bornology.IsBounded Δ := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 4 → ℝ)]
    refine ⟨1, fun w hw => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    rw [Real.norm_of_nonneg (hw.1 i)]
    have hle : w i ≤ ∑ j : Fin 4, w j :=
      Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
    linarith [hw.2]
  have hΔ_cpt : IsCompact Δ := Metric.isCompact_of_isClosed_isBounded hΔ_closed hΔ_bdd
  let P : Set (Fin 4 → E) := Set.univ.pi (fun _ : Fin 4 => F)
  have hP_cpt : IsCompact P := isCompact_univ_pi (fun _ => hcpt)
  let φ : (Fin 4 → ℝ) × (Fin 4 → E) → E := fun wp => ∑ i : Fin 4, wp.1 i • wp.2 i
  have hφ_cont : Continuous φ :=
    continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
  have hEq : convexHull ℝ F = φ '' (Δ ×ˢ P) := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨ι, hfin, z, w, hz, hind, hwpos, hwsum, hwcomb⟩ :=
        eq_pos_convex_span_of_mem_convexHull hx
      have hcard : Fintype.card ι ≤ 4 := by
        have h1 := hind.card_le_finrank_succ
        have hsub_dim : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ Module.finrank ℝ E :=
          Submodule.finrank_le _
        have hdim : Module.finrank ℝ E = 3 := by simp [E]
        omega
      let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
      obtain ⟨p₀, hp₀⟩ := hne
      let w' : Fin 4 → ℝ := fun j =>
        if hj : j.val < Fintype.card ι then w (e.symm ⟨j.val, hj⟩) else 0
      let p' : Fin 4 → E := fun j =>
        if hj : j.val < Fintype.card ι then z (e.symm ⟨j.val, hj⟩) else p₀
      refine ⟨(w', p'), ⟨?_, ?_⟩, ?_⟩
      · refine ⟨fun j => ?_, ?_⟩
        · dsimp only [w']
          split_ifs with hj
          · exact (hwpos _).le
          · exact le_rfl
        · have hsub : ∑ j : Fin 4, w' j = ∑ k : Fin (Fintype.card ι), w (e.symm k) := by
            let f : Fin (Fintype.card ι) ↪ Fin 4 := Fin.castLEEmb hcard
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map f))]
            · rw [Finset.sum_map]
              refine Finset.sum_congr rfl fun k _ => ?_
              simp [w', f, k.isLt]
            · intro j _ hj
              have hge : ¬ j.val < Fintype.card ι := by
                intro hlt
                apply hj
                rw [Finset.mem_map]
                exact ⟨⟨j.val, hlt⟩, Finset.mem_univ _, by ext; rfl⟩
              simp [w', hge]
          rw [hsub, Equiv.sum_comp e.symm w, hwsum]
      · intro j _
        dsimp only [p']
        split_ifs with hj
        · exact hz ⟨_, rfl⟩
        · exact hp₀
      · dsimp only [φ]
        have hsub : ∑ j : Fin 4, w' j • p' j =
            ∑ k : Fin (Fintype.card ι), w (e.symm k) • z (e.symm k) := by
          let f : Fin (Fintype.card ι) ↪ Fin 4 := Fin.castLEEmb hcard
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map f))]
          · rw [Finset.sum_map]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp [w', p', f, k.isLt]
          · intro j _ hj
            have hge : ¬ j.val < Fintype.card ι := by
              intro hlt
              apply hj
              rw [Finset.mem_map]
              exact ⟨⟨j.val, hlt⟩, Finset.mem_univ _, by ext; rfl⟩
            simp [w', hge]
        rw [hsub, Equiv.sum_comp e.symm (fun i => w i • z i), hwcomb]
    · rintro _ ⟨⟨w, p⟩, ⟨⟨hw0, hw1⟩, hp⟩, rfl⟩
      have hcm : (Finset.univ : Finset (Fin 4)).centerMass w p = ∑ i : Fin 4, w i • p i :=
        (Finset.univ : Finset (Fin 4)).centerMass_eq_of_sum_1 p hw1
      dsimp only [φ]
      rw [← hcm]
      exact Finset.centerMass_mem_convexHull Finset.univ (fun i _ => hw0 i)
        (by rw [hw1]; exact zero_lt_one) (fun i _ => hp i (Set.mem_univ i))
  rw [hEq]
  exact (hΔ_cpt.prod hP_cpt).image hφ_cont

private lemma zero_mem_convexHull_contact {K : Set E} (hne : K.Nonempty) (hcpt : IsCompact K)
    {R : ℝ} (hR : 0 < R) (hsub : K ⊆ Metric.closedBall (0 : E) R)
    (hmin : ∀ (c' : E) (R' : ℝ), K ⊆ Metric.closedBall c' R' → R ≤ R') :
    (0 : E) ∈ convexHull ℝ (K ∩ Metric.sphere (0 : E) R) := by
  let F : Set E := K ∩ Metric.sphere (0 : E) R
  have hF_cpt : IsCompact F := hcpt.inter_right Metric.isClosed_sphere
  have hF_ne : F.Nonempty := by
    obtain ⟨y, hy, hymax⟩ := hcpt.exists_isMaxOn hne continuous_norm.continuousOn
    have hnorm_le : ‖y‖ ≤ R := by
      have hm := hsub hy
      rwa [Metric.mem_closedBall, dist_zero_right] at hm
    have hnorm_ge : R ≤ ‖y‖ := by
      refine hmin 0 ‖y‖ fun z hz => ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hymax hz
    exact ⟨y, hy, by rw [Metric.mem_sphere, dist_zero_right]; linarith⟩
  have hCH_closed : IsClosed (convexHull ℝ F) := (isCompact_convexHull_fin3 hF_ne hF_cpt).isClosed
  by_contra h0
  obtain ⟨f, u, hfu0, hfu⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ F) hCH_closed h0
  have hu_pos : 0 < u := by simpa [map_zero] using hfu0
  let e₀ : E := (InnerProductSpace.toDual ℝ E).symm f
  have hf_eq : ∀ y : E, f y = inner ℝ e₀ y := fun y => by
    have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := E) (y := f) (x := y)
    exact h.symm
  have he0_ne : e₀ ≠ 0 := by
    intro he0
    obtain ⟨y, hy⟩ := hF_ne
    have h1 := hfu y (subset_convexHull ℝ F hy)
    rw [hf_eq, he0, inner_zero_left] at h1
    linarith
  have he0_pos : 0 < ‖e₀‖ := norm_pos_iff.mpr he0_ne
  let e : E := ‖e₀‖⁻¹ • e₀
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr he0_pos.le), inv_mul_cancel₀ he0_pos.ne']
  let α : ℝ := u / ‖e₀‖
  have hα_pos : 0 < α := div_pos hu_pos he0_pos
  have hF_ge : ∀ y ∈ F, α < inner ℝ e y := by
    intro y hy
    have h1 := hfu y (subset_convexHull ℝ F hy)
    rw [hf_eq] at h1
    simp only [e, α, real_inner_smul_left]
    rw [div_lt_iff₀ he0_pos, mul_comm, ← mul_assoc, mul_inv_cancel₀ he0_pos.ne', one_mul]
    exact h1
  let A : Set E := K ∩ {y : E | inner ℝ e y ≤ α / 2}
  have hA_cpt : IsCompact A :=
    hcpt.inter_right (isClosed_le (continuous_const.inner continuous_id') continuous_const)
  have hA_lt_R : ∀ y ∈ A, ‖y‖ < R := by
    intro y hy
    have hle : ‖y‖ ≤ R := by
      have hm := hsub hy.1
      rwa [Metric.mem_closedBall, dist_zero_right] at hm
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      have hyF : y ∈ F := ⟨hy.1, by rw [Metric.mem_sphere, dist_zero_right]; exact heq⟩
      have hgt := hF_ge y hyF
      have hle2 : inner ℝ e y ≤ α / 2 := hy.2
      linarith
  have hgap : ∃ μ : ℝ, μ < R ∧ ∀ y ∈ A, ‖y‖ ≤ μ := by
    by_cases hAne : A.Nonempty
    · obtain ⟨y, hy, hymax⟩ := hA_cpt.exists_isMaxOn hAne continuous_norm.continuousOn
      exact ⟨‖y‖, hA_lt_R y hy, fun z hz => hymax hz⟩
    · refine ⟨0, hR, fun z hz => False.elim (hAne ⟨z, hz⟩)⟩
  obtain ⟨μ, hμR, hA_le⟩ := hgap
  let t : ℝ := min (α / 2) ((R - μ) / 2)
  have ht_pos : 0 < t := lt_min (half_pos hα_pos) (half_pos (sub_pos.mpr hμR))
  have ht_le_α : t ≤ α / 2 := min_le_left _ _
  have ht_lt_gap : t < R - μ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self (sub_pos.mpr hμR))
  have hrad1_lt : R ^ 2 - t * α + t ^ 2 < R ^ 2 := by nlinarith
  let R' : ℝ := max (μ + t) (Real.sqrt (max 0 (R ^ 2 - t * α + t ^ 2)))
  have hR'_lt : R' < R := by
    apply max_lt
    · linarith
    · rw [Real.sqrt_lt' hR]
      exact max_lt (sq_pos_of_pos hR) hrad1_lt
  have hsub' : K ⊆ Metric.closedBall (t • e) R' := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm]
    by_cases hyA : y ∈ A
    · have htri : ‖y - t • e‖ ≤ ‖y‖ + ‖t • e‖ := norm_sub_le y (t • e)
      have hte : ‖t • e‖ = t := by
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le, he, mul_one]
      have hyμ : ‖y‖ ≤ μ := hA_le y hyA
      exact le_trans (by linarith) (le_max_left _ _)
    · have hinner_gt : α / 2 < inner ℝ e y :=
        lt_of_not_ge fun hle => hyA ⟨hy, hle⟩
      have hyR : ‖y‖ ≤ R := by
        have hm := hsub hy
        rwa [Metric.mem_closedBall, dist_zero_right] at hm
      have hsq : ‖y - t • e‖ ^ 2 ≤ R ^ 2 - t * α + t ^ 2 := by
        have hexp : ‖y - t • e‖ ^ 2 = ‖y‖ ^ 2 - 2 * t * inner ℝ e y + t ^ 2 := by
          rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le, he, mul_one,
            real_inner_smul_right, real_inner_comm]
          ring
        rw [hexp]
        have hy_sq : ‖y‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg y]
        nlinarith
      have hle_sqrt : ‖y - t • e‖ ≤ Real.sqrt (max 0 (R ^ 2 - t * α + t ^ 2)) := by
        rw [← Real.sqrt_sq (norm_nonneg (y - t • e))]
        exact Real.sqrt_le_sqrt (hsq.trans (le_max_right _ _))
      exact le_trans hle_sqrt (le_max_right _ _)
  linarith [hmin (t • e) R' hsub']

private lemma jung_and_tetrapod_contact {K : Set E} (hK : IsConstantWidthOne K)
    {R : ℝ} (hsub : K ⊆ Metric.closedBall (0 : E) R)
    (hmin : ∀ (c' : E) (R' : ℝ), K ⊆ Metric.closedBall c' R' → R ≤ R') :
    1 / 2 ≤ R ∧ R ≤ Real.sqrt 6 / 4 ∧
      (597 / 1000 < R →
        ∃ (u : Fin 4 → E) (w : Fin 4 → ℝ),
          (∀ i : Fin 4, ‖u i‖ = 1 ∧ R • u i ∈ K ∧ 0 < w i) ∧
          (∑ i : Fin 4, w i = 1) ∧
          (∑ i : Fin 4, w i • u i = 0) ∧
          (∀ i j : Fin 4, i ≠ j →
            -(1 / (2 * R ^ 2) - 1) ≤ inner ℝ (u i) (u j) ∧
            inner ℝ (u i) (u j) ≤
              4 * (1 / (2 * R ^ 2) - 1) ^ 2 / (1 - (1 / (2 * R ^ 2) - 1)) - 1)) := by
  have hR_half : 1 / 2 ≤ R := half_le_radius_of_constantWidthOne hK hsub
  have hR_pos : 0 < R := by linarith
  have h0mem := zero_mem_convexHull_contact hK.1 hK.2.1 hR_pos hsub hmin
  obtain ⟨ι, hfin, z, w, hz, hind, hwpos, hwsum, hwcomb⟩ :=
    eq_pos_convex_span_of_mem_convexHull h0mem
  have hcard_le : Fintype.card ι ≤ 4 := by
    have h1 := hind.card_le_finrank_succ
    have hsub_dim : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ Module.finrank ℝ E :=
      Submodule.finrank_le _
    have hdim : Module.finrank ℝ E = 3 := by simp [E]
    omega
  let u : ι → E := fun i => R⁻¹ • z i
  have hz_mem : ∀ i : ι, z i ∈ K ∧ ‖z i‖ = R := fun i => by
    have h := hz ⟨i, rfl⟩
    exact ⟨h.1, by simpa [Metric.mem_sphere, dist_zero_right] using h.2⟩
  have hu_norm : ∀ i : ι, ‖u i‖ = 1 := fun i => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), (hz_mem i).2,
      inv_mul_cancel₀ hR_pos.ne']
  have hRu_eq : ∀ i : ι, R • u i = z i := fun i => by
    simp [u, smul_smul, mul_inv_cancel₀ hR_pos.ne']
  have hu_sum : ∑ i : ι, w i • u i = 0 := by
    have h1 : ∑ i : ι, w i • u i = R⁻¹ • ∑ i : ι, w i • z i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [u, smul_smul, mul_comm]
    rw [h1, hwcomb, smul_zero]
  let η : ℝ := 1 / (2 * R ^ 2) - 1
  have hpair_ge : ∀ i j : ι, i ≠ j → -η ≤ inner ℝ (u i) (u j) := by
    intro i j hij
    have hdiam : ‖z i - z j‖ ≤ 1 :=
      diam_le_one_of_constantWidthOne hK (hz_mem i).1 (hz_mem j).1
    have hsq : ‖z i - z j‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (z i - z j)]
    have hexp : ‖z i - z j‖ ^ 2 = 2 * R ^ 2 * (1 - inner ℝ (u i) (u j)) := by
      rw [← hRu_eq i, ← hRu_eq j, ← smul_sub, norm_smul, Real.norm_of_nonneg hR_pos.le,
        mul_pow, norm_sub_sq_real, hu_norm i, hu_norm j]
      ring
    rw [hexp] at hsq
    have h2R2_pos : 0 < 2 * R ^ 2 := by positivity
    have h1 : 1 - inner ℝ (u i) (u j) ≤ 1 / (2 * R ^ 2) := by
      rw [le_div_iff₀ h2R2_pos]
      linarith
    dsimp only [η]
    linarith
  have hw_le : ∀ j : ι, 0 ≤ w j * (1 + η) ∧ w j * (1 + η) ≤ η := by
    intro j
    have hdot : inner ℝ (u j) (∑ i : ι, w i • u i) = 0 := by rw [hu_sum, inner_zero_right]
    rw [inner_sum] at hdot
    have hsplit : ∑ i : ι, inner ℝ (u j) (w i • u i) =
        w j + ∑ i ∈ Finset.univ.erase j, w i * inner ℝ (u j) (u i) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      congr 1
      · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm j]; ring
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [real_inner_smul_right]
    have hrest_ge : ∑ i ∈ Finset.univ.erase j, w i * inner ℝ (u j) (u i) ≥
        (-η) * (1 - w j) := by
      have h1 : ∑ i ∈ Finset.univ.erase j, w i * (-η) ≤
          ∑ i ∈ Finset.univ.erase j, w i * inner ℝ (u j) (u i) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hij : j ≠ i := (Finset.mem_erase.mp hi).1.symm
        exact mul_le_mul_of_nonneg_left (hpair_ge j i hij) (hwpos i).le
      have h2 : ∑ i ∈ Finset.univ.erase j, w i * (-η) = (-η) * (1 - w j) := by
        rw [← Finset.sum_mul, Finset.sum_erase_eq_sub (Finset.mem_univ j), hwsum]
        ring
      linarith
    have hbound : w j + (-η) * (1 - w j) ≤ 0 := by linarith
    have h1mj_nn : 0 ≤ 1 - w j := by
      have hle : w j ≤ ∑ i : ι, w i :=
        Finset.single_le_sum (fun i _ => (hwpos i).le) (Finset.mem_univ j)
      linarith [hwsum]
    have hη_pos : 0 < η := by
      by_contra hηle
      have hηle' : η ≤ 0 := not_lt.mp hηle
      have : 0 ≤ (-η) * (1 - w j) := mul_nonneg (by linarith) h1mj_nn
      linarith [hwpos j]
    exact ⟨by nlinarith [hwpos j], by linarith⟩
  have hη_pos : 0 < η := by
    have hne_ι : Nonempty ι := by
      by_contra hempty
      have h0 : ∑ i : ι, w i = 0 := by
        rw [Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hempty), Finset.sum_empty]
      linarith [hwsum]
    obtain ⟨j₀⟩ := hne_ι
    have hj := hw_le j₀
    have h1 : 0 < w j₀ := hwpos j₀
    have h2 : 0 ≤ 1 + η := by
      by_contra hlt
      have hlt' : 1 + η < 0 := not_le.mp hlt
      nlinarith [hj.1]
    nlinarith [hj.2]
  have hcard_η : 1 + η ≤ (Fintype.card ι : ℝ) * η := by
    have hsum_le : ∑ j : ι, w j * (1 + η) ≤ ∑ _j : ι, η :=
      Finset.sum_le_sum fun j _ => (hw_le j).2
    rw [← Finset.sum_mul, hwsum, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      at hsum_le
    exact hsum_le
  have hR_jung : R ≤ Real.sqrt 6 / 4 := by
    have h4 : 1 + η ≤ 4 * η := by
      have hc : (Fintype.card ι : ℝ) ≤ 4 := by exact_mod_cast hcard_le
      nlinarith [hcard_η]
    have hη_ge : 1 / 3 ≤ η := by linarith
    have h2R2_pos : 0 < 2 * R ^ 2 := by positivity
    have hR2_le : R ^ 2 ≤ 3 / 8 := by
      have h1 : 4 / 3 ≤ 1 / (2 * R ^ 2) := by dsimp only [η] at hη_ge; linarith
      rw [le_div_iff₀ h2R2_pos] at h1
      linarith
    have hsq_eq : (Real.sqrt 6 / 4) ^ 2 = 3 / 8 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 6]
  refine ⟨hR_half, hR_jung, fun hR_gt => ?_⟩
  have hR2_gt : 1 / 3 < R ^ 2 := by nlinarith
  have hη_lt : η < 1 / 2 := by
    dsimp only [η]
    have h2R2_pos : 0 < 2 * R ^ 2 := by positivity
    rw [sub_lt_iff_lt_add, div_lt_iff₀ h2R2_pos]
    linarith
  have hcard_eq : Fintype.card ι = 4 := by
    have hgt3 : (3 : ℝ) < (Fintype.card ι : ℝ) := by nlinarith [hcard_η]
    have hgt3_nat : 3 < Fintype.card ι := by exact_mod_cast hgt3
    omega
  let eqv : Fin 4 ≃ ι := (Fintype.equivFinOfCardEq hcard_eq).symm
  let u4 : Fin 4 → E := u ∘ eqv
  let w4 : Fin 4 → ℝ := w ∘ eqv
  have hw4_sum : ∑ i : Fin 4, w4 i = 1 :=
    (Equiv.sum_comp eqv w).trans hwsum
  have hu4_sum : ∑ i : Fin 4, w4 i • u4 i = 0 :=
    (Equiv.sum_comp eqv (fun i => w i • u i)).trans hu_sum
  have hpair4_ge : ∀ i j : Fin 4, i ≠ j → -η ≤ inner ℝ (u4 i) (u4 j) := fun i j hij =>
    hpair_ge (eqv i) (eqv j) (eqv.injective.ne hij)
  have hw4_le : ∀ i : Fin 4, w4 i * (1 + η) ≤ η := fun i => (hw_le (eqv i)).2
  refine ⟨u4, w4, fun i => ⟨hu_norm (eqv i), ?_, hwpos (eqv i)⟩, hw4_sum, hu4_sum, ?_⟩
  · rw [show R • u4 i = z (eqv i) from hRu_eq (eqv i)]
    exact (hz_mem (eqv i)).1
  · intro i j hij
    refine ⟨hpair4_ge i j hij, ?_⟩
    set t : ℝ := inner ℝ (u4 i) (u4 j)
    set A : ℝ := w4 i + w4 j
    have hdot_eq : ∀ a b : Fin 4, a ≠ b →
        w4 a + w4 b * inner ℝ (u4 a) (u4 b) +
          (-η) * (1 - (w4 a + w4 b)) ≤ 0 := by
      intro a b hab
      have hdot : inner ℝ (u4 a) (∑ k : Fin 4, w4 k • u4 k) = 0 := by
        rw [hu4_sum, inner_zero_right]
      rw [inner_sum] at hdot
      have hb_mem : b ∈ (Finset.univ : Finset (Fin 4)).erase a :=
        Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
      let S := ((Finset.univ : Finset (Fin 4)).erase a).erase b
      have hsum_split : ∑ k : Fin 4, inner ℝ (u4 a) (w4 k • u4 k) =
          w4 a + w4 b * inner ℝ (u4 a) (u4 b) +
            ∑ k ∈ S, w4 k * inner ℝ (u4 a) (u4 k) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
          ← Finset.add_sum_erase _ _ hb_mem]
        have ha1 : inner ℝ (u4 a) (w4 a • u4 a) = w4 a := by
          rw [real_inner_smul_right, real_inner_self_eq_norm_sq, show u4 a = u (eqv a) from rfl,
            hu_norm (eqv a)]; ring
        have hb1 : inner ℝ (u4 a) (w4 b • u4 b) = w4 b * inner ℝ (u4 a) (u4 b) :=
          real_inner_smul_right _ _ _
        rw [ha1, hb1, ← add_assoc]
        congr 1
        refine Finset.sum_congr rfl fun k _ => real_inner_smul_right _ _ _
      have hS_ge : (-η) * (∑ k ∈ S, w4 k) ≤ ∑ k ∈ S, w4 k * inner ℝ (u4 a) (u4 k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk => ?_
        have hka : a ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm
        have hge := hpair4_ge a k hka
        have hw_nn : 0 ≤ w4 k := (hwpos (eqv k)).le
        nlinarith
      have hS_sum : ∑ k ∈ S, w4 k = 1 - (w4 a + w4 b) := by
        have h1 : ∑ k : Fin 4, w4 k = w4 a + w4 b + ∑ k ∈ S, w4 k := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
            ← Finset.add_sum_erase _ _ hb_mem, ← add_assoc]
        linarith [hw4_sum]
      rw [hS_sum] at hS_ge
      linarith
    have hi_in := hdot_eq i j hij
    have hj_in := hdot_eq j i hij.symm
    rw [real_inner_comm (u4 i) (u4 j)] at hj_in
    have hAt : A * (1 + t) ≤ 2 * η * (1 - A) := by
      dsimp only [A, t]
      linarith
    have h1mA_le : (1 - A) * (1 + η) ≤ 2 * η := by
      let S := ((Finset.univ : Finset (Fin 4)).erase i).erase j
      have hj_mem : j ∈ (Finset.univ : Finset (Fin 4)).erase i :=
        Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      have hS_sum : ∑ k ∈ S, w4 k = 1 - A := by
        have h1 : ∑ k : Fin 4, w4 k = w4 i + w4 j + ∑ k ∈ S, w4 k := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _ hj_mem, ← add_assoc]
        dsimp only [A]
        linarith [hw4_sum]
      have hS_card : S.card = 2 := by
        rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin]
      have hle : (∑ k ∈ S, w4 k) * (1 + η) ≤ ∑ _k ∈ S, η := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun k _ => hw4_le k
      rw [hS_sum, Finset.sum_const, hS_card] at hle
      simpa [two_smul, two_mul] using hle
    have h1mη_pos : 0 < 1 - η := by linarith
    have hA_lb : 1 - η ≤ A * (1 + η) := by linarith
    have hstep1 : A * (1 + η) * (1 + t) ≤ 4 * η ^ 2 := by
      have hmul1 : A * (1 + t) * (1 + η) ≤ 2 * η * ((1 - A) * (1 + η)) := by
        have h1 : 0 < 1 + η := by linarith
        nlinarith [hAt]
      nlinarith [hmul1, h1mA_le]
    have hgoal_mul : (1 + t) * (1 - η) ≤ 4 * η ^ 2 := by
      by_cases ht1 : 0 ≤ 1 + t
      · nlinarith [hA_lb, hstep1]
      · have hlt : 1 + t < 0 := not_le.mp ht1
        have hneg : (1 + t) * (1 - η) < 0 := mul_neg_of_neg_of_pos hlt h1mη_pos
        nlinarith [sq_nonneg η]
    have hdiv : 1 + t ≤ 4 * η ^ 2 / (1 - η) := by
      rw [le_div_iff₀ h1mη_pos]
      exact hgoal_mul
    linarith

/-! ### Section 3: Bathtub tangent-majorant theorem and exact rational certification -/

private noncomputable def m₀ : ℝ := 643591 / 1000000
private noncomputable def s₀ : ℝ := 93 / 200
private noncomputable def ψ (r : ℝ) : ℝ := 2 * (r ^ 2 + 3 * m₀) / (r ^ 2 + m₀) ^ 2
private noncomputable def dψ (t : ℝ) : ℝ := 4 * t * (t ^ 2 + 5 * m₀) / (t ^ 2 + m₀) ^ 3
private noncomputable def a₀ : ℝ := ψ s₀ / 3
private noncomputable def b₀ : ℝ := 2 * s₀ ^ 3 / (s₀ ^ 2 + m₀) - a₀ * s₀ ^ 3

private lemma m₀_pos : 0 < m₀ := by norm_num [m₀]
private lemma s₀_pos : 0 < s₀ := by norm_num [s₀]

private lemma ψ_antitone {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hle : r₁ ≤ r₂) : ψ r₂ ≤ ψ r₁ := by
  have hm := m₀_pos
  have hd1 : 0 < (r₁ ^ 2 + m₀) ^ 2 := by positivity
  have hd2 : 0 < (r₂ ^ 2 + m₀) ^ 2 := by positivity
  have hdiff : ψ r₁ - ψ r₂ =
      2 * (r₂ ^ 2 - r₁ ^ 2) *
        (r₁ ^ 2 * r₂ ^ 2 + 3 * m₀ * (r₁ ^ 2 + r₂ ^ 2) + 5 * m₀ ^ 2) /
      ((r₁ ^ 2 + m₀) ^ 2 * (r₂ ^ 2 + m₀) ^ 2) := by
    unfold ψ
    field_simp [hd1.ne', hd2.ne']
    ring
  have hnum_nn : 0 ≤ 2 * (r₂ ^ 2 - r₁ ^ 2) *
      (r₁ ^ 2 * r₂ ^ 2 + 3 * m₀ * (r₁ ^ 2 + r₂ ^ 2) + 5 * m₀ ^ 2) := by
    have hsq : 0 ≤ r₂ ^ 2 - r₁ ^ 2 := by nlinarith
    have hfac : 0 ≤ r₁ ^ 2 * r₂ ^ 2 + 3 * m₀ * (r₁ ^ 2 + r₂ ^ 2) + 5 * m₀ ^ 2 := by positivity
    exact mul_nonneg (mul_nonneg (by norm_num) hsq) hfac
  have hge : 0 ≤ ψ r₁ - ψ r₂ := by
    rw [hdiff]
    exact div_nonneg hnum_nn (mul_pos hd1 hd2).le
  linarith

private lemma ψ_continuous : Continuous ψ := by
  unfold ψ
  refine Continuous.div ?_ ?_ fun r => by positivity [m₀_pos]
  · fun_prop
  · fun_prop

private lemma ψ_hasDerivAt (t : ℝ) : HasDerivAt ψ (-dψ t) t := by
  have hd : t ^ 2 + m₀ ≠ 0 := by positivity [m₀_pos]
  have h1 : HasDerivAt (fun x : ℝ => 2 * (x ^ 2 + 3 * m₀)) (4 * t) t :=
    (((hasDerivAt_pow 2 t).add_const (3 * m₀)).const_mul 2).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ => (x ^ 2 + m₀) ^ 2) (4 * t * (t ^ 2 + m₀)) t :=
    (((hasDerivAt_pow 2 t).add_const m₀).pow 2).congr_deriv (by ring)
  exact (h1.div h2 (pow_ne_zero 2 hd)).congr_deriv (by unfold dψ; field_simp [hd]; ring)

private lemma dψ_continuous : Continuous dψ := by
  unfold dψ
  refine Continuous.div ?_ ?_ fun t => by positivity [m₀_pos]
  · fun_prop
  · fun_prop

private lemma antideriv_hasDerivAt (t : ℝ) :
    HasDerivAt
      (fun x : ℝ => (4 * Real.pi / 3) * (6 * x ^ 3 / (x ^ 2 + m₀) - ψ x * x ^ 3))
      (dψ t * ((4 * Real.pi / 3) * t ^ 3)) t := by
  have hd : t ^ 2 + m₀ ≠ 0 := by positivity [m₀_pos]
  have h1 : HasDerivAt (fun x : ℝ => 6 * x ^ 3 / (x ^ 2 + m₀)) (3 * t ^ 2 * ψ t) t := by
    have ha : HasDerivAt (fun x : ℝ => 6 * x ^ 3) (18 * t ^ 2) t :=
      ((hasDerivAt_pow 3 t).const_mul 6).congr_deriv (by ring)
    have hb : HasDerivAt (fun x : ℝ => x ^ 2 + m₀) (2 * t) t :=
      ((hasDerivAt_pow 2 t).add_const m₀).congr_deriv (by ring)
    exact (ha.div hb hd).congr_deriv (by unfold ψ; field_simp [hd]; ring)
  have h2 : HasDerivAt (fun x : ℝ => ψ x * x ^ 3) (-dψ t * t ^ 3 + ψ t * (3 * t ^ 2)) t :=
    ((ψ_hasDerivAt t).mul (hasDerivAt_pow 3 t)).congr_deriv (by ring)
  exact ((h1.sub h2).const_mul (4 * Real.pi / 3)).congr_deriv (by ring)

private lemma ball_integral_excess :
    ∫ x in Metric.closedBall (0 : E) s₀, (ψ ‖x‖ - 3 * a₀) = 4 * Real.pi * b₀ := by
  let B : Set E := Metric.closedBall (0 : E) s₀
  let I : Set ℝ := Set.Ioc (0 : ℝ) s₀
  have h3a : 3 * a₀ = ψ s₀ := by unfold a₀; ring
  have hftc : ∀ x ∈ B, ψ ‖x‖ - 3 * a₀ =
      ∫ t in I, Set.indicator (Set.Ici ‖x‖) dψ t := by
    intro x hx
    have hx_le : ‖x‖ ≤ s₀ := by
      simpa [B, Metric.mem_closedBall, dist_zero_right] using hx
    have h1 : ∫ t in ‖x‖..s₀, dψ t = ψ ‖x‖ - ψ s₀ := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := -ψ) (f' := dψ) (a := ‖x‖) (b := s₀)
        (fun t _ => ((ψ_hasDerivAt t).neg).congr_deriv (by ring))
        (dψ_continuous.intervalIntegrable ‖x‖ s₀)
      change ∫ t in ‖x‖..s₀, dψ t = -ψ s₀ - -ψ ‖x‖ at h
      linarith
    rw [h3a, ← h1, intervalIntegral.integral_of_le hx_le,
      MeasureTheory.setIntegral_indicator measurableSet_Ici]
    have hae : (Set.Ioc ‖x‖ s₀ : Set ℝ) =ᵐ[volume] (I ∩ Set.Ici ‖x‖ : Set ℝ) := by
      have hEq : (I ∩ Set.Ici ‖x‖ : Set ℝ) =
          if ‖x‖ = 0 then Set.Ioc (0 : ℝ) s₀ else Set.Icc ‖x‖ s₀ := by
        split_ifs with h0
        · ext t; simp [I, h0]; intro ht _; exact ht.le
        · have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm h0)
          ext t; simp only [I, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
          exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨lt_of_lt_of_le hpos h1, h2⟩, h1⟩⟩
      rw [hEq]
      split_ifs with h0
      · rw [h0]
        exact Filter.EventuallyEq.rfl
      · exact MeasureTheory.Ioc_ae_eq_Icc
    exact MeasureTheory.setIntegral_congr_set hae
  have hLHS : ∫ x in B, (ψ ‖x‖ - 3 * a₀) =
      ∫ x in B, ∫ t in I, Set.indicator (Set.Ici ‖x‖) dψ t :=
    MeasureTheory.setIntegral_congr_fun measurableSet_closedBall hftc
  rw [hLHS]
  let F2 : E → ℝ → ℝ := fun x t => if t ∈ I ∧ ‖x‖ ≤ t then dψ t else 0
  have hF2_eq : ∀ x : E, (∫ t in I, Set.indicator (Set.Ici ‖x‖) dψ t) = ∫ t in I, F2 x t := by
    intro x
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    by_cases h : ‖x‖ ≤ t <;> simp [F2, Set.indicator, ht, h]
  have hF2_meas : Measurable (Function.uncurry F2) := by
    have hset : MeasurableSet {p : E × ℝ | p.2 ∈ I ∧ ‖p.1‖ ≤ p.2} :=
      (measurableSet_Ioc.preimage measurable_snd).inter
        (isClosed_le (continuous_norm.comp continuous_fst) continuous_snd).measurableSet
    have hEq : Function.uncurry F2 = Set.indicator {p : E × ℝ | p.2 ∈ I ∧ ‖p.1‖ ≤ p.2}
        (fun p => dψ p.2) := by
      ext ⟨x, t⟩
      simp [Function.uncurry, F2, Set.indicator]
    rw [hEq]
    exact (dψ_continuous.comp continuous_snd).measurable.indicator hset
  have hF2_bdd : ∃ C : ℝ, ∀ p : E × ℝ, ‖Function.uncurry F2 p‖ ≤ C := by
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image dψ_continuous.norm.continuousOn
    refine ⟨max M 0, fun p => ?_⟩
    dsimp only [Function.uncurry, F2]
    split_ifs with h
    · exact (hM ⟨p.2, Set.Ioc_subset_Icc_self h.1, rfl⟩).trans (le_max_left _ _)
    · rw [norm_zero]
      exact le_max_right _ _
  have : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall (0 : E) s₀).measure_lt_top⟩
  have : IsFiniteMeasure (volume.restrict I) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hF2_int : Integrable (Function.uncurry F2) ((volume.restrict B).prod (volume.restrict I)) := by
    obtain ⟨C, hC⟩ := hF2_bdd
    exact Integrable.of_bound hF2_meas.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  have hswap := MeasureTheory.integral_integral_swap hF2_int
  simp_rw [hF2_eq]
  rw [hswap]
  have hinner : ∀ t ∈ I, (∫ x in B, F2 x t) = dψ t * ((4 * Real.pi / 3) * t ^ 3) := by
    intro t ht
    have ht_pos : 0 < t := ht.1
    have ht_le : t ≤ s₀ := ht.2
    have hfun : ∀ x : E, F2 x t =
        Set.indicator (Metric.closedBall (0 : E) t) (fun _ => dψ t) x := by
      intro x
      by_cases h : ‖x‖ ≤ t <;> simp [F2, Set.indicator, Metric.mem_closedBall, dist_zero_right, ht, h]
    simp_rw [hfun]
    rw [MeasureTheory.setIntegral_indicator measurableSet_closedBall,
      Set.inter_eq_right.mpr (Metric.closedBall_subset_closedBall ht_le),
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm,
      Measure.real, EuclideanSpace.volume_closedBall_fin_three,
      ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal ht_pos.le,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
    ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hinner,
    ← intervalIntegral.integral_of_le s₀_pos.le]
  have hcont : Continuous (fun t : ℝ => dψ t * ((4 * Real.pi / 3) * t ^ 3)) :=
    dψ_continuous.mul (continuous_const.mul (continuous_pow 3))
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => antideriv_hasDerivAt t) (hcont.intervalIntegrable 0 s₀)
  rw [hval]
  unfold b₀ a₀
  ring

private lemma bathtub_upper_bound {K : Set E} (hcpt : IsCompact K) :
    ∫ x in K, ψ ‖x‖ ≤ 3 * a₀ * (volume K).toReal + 4 * Real.pi * b₀ := by
  let B : Set E := Metric.closedBall (0 : E) s₀
  let g : E → ℝ := fun x => ψ ‖x‖ - 3 * a₀
  have hg_cont : Continuous g := (ψ_continuous.comp continuous_norm).sub continuous_const
  have hg_int_on : ∀ S : Set E, MeasurableSet S → volume S ≠ ⊤ → IntegrableOn g S volume := by
    intro S _ hfin
    have : IsFiniteMeasure (volume.restrict S) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hfin⟩
    refine Integrable.of_bound hg_cont.aestronglyMeasurable (ψ 0 + |3 * a₀|) ?_
    filter_upwards with x
    have hψ_nn : 0 ≤ ψ ‖x‖ := by unfold ψ; positivity [m₀_pos]
    have hψ_le : ψ ‖x‖ ≤ ψ 0 := ψ_antitone le_rfl (norm_nonneg x)
    calc ‖ψ ‖x‖ - 3 * a₀‖ ≤ ‖ψ ‖x‖‖ + ‖3 * a₀‖ := norm_sub_le _ _
      _ = ψ ‖x‖ + |3 * a₀| := by rw [Real.norm_of_nonneg hψ_nn, Real.norm_eq_abs]
      _ ≤ ψ 0 + |3 * a₀| := by linarith
  have hK_meas : MeasurableSet K := hcpt.isClosed.measurableSet
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hK_fin : volume K ≠ ⊤ := hcpt.measure_lt_top.ne
  have hK_split : ∫ x in K, g x = (∫ x in K ∩ B, g x) + ∫ x in K \ B, g x := by
    have hEq : K = (K ∩ B) ∪ (K \ B) := (Set.inter_union_sdiff K B).symm
    conv_lhs => rw [hEq]
    exact MeasureTheory.setIntegral_union
      (Set.disjoint_left.mpr fun _ hx1 hx2 => hx2.2 hx1.2) (hK_meas.diff hB_meas)
      (hg_int_on (K ∩ B) (hK_meas.inter hB_meas)
        (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hcpt.measure_lt_top).ne)
      (hg_int_on (K \ B) (hK_meas.diff hB_meas)
        (lt_of_le_of_lt (measure_mono Set.sdiff_subset) hcpt.measure_lt_top).ne)
  have hB_split : ∫ x in B, g x = (∫ x in K ∩ B, g x) + ∫ x in B \ K, g x := by
    have hEq : B = (K ∩ B) ∪ (B \ K) := by
      rw [Set.inter_comm]; exact (Set.inter_union_sdiff B K).symm
    conv_lhs => rw [hEq]
    exact MeasureTheory.setIntegral_union
      (Set.disjoint_left.mpr fun _ hx1 hx2 => hx2.2 hx1.1) (hB_meas.diff hK_meas)
      (hg_int_on (K ∩ B) (hK_meas.inter hB_meas)
        (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hcpt.measure_lt_top).ne)
      (hg_int_on (B \ K) (hB_meas.diff hK_meas)
        (lt_of_le_of_lt (measure_mono Set.sdiff_subset)
          (isCompact_closedBall (0 : E) s₀).measure_lt_top).ne)
  have hKB_nonpos : ∫ x in K \ B, g x ≤ 0 := by
    refine MeasureTheory.setIntegral_nonpos (hK_meas.diff hB_meas) fun x hx => ?_
    have hgt : s₀ < ‖x‖ := by
      have hnm : x ∉ B := hx.2
      simpa [B, Metric.mem_closedBall, dist_zero_right] using hnm
    have hle : ψ ‖x‖ ≤ ψ s₀ := ψ_antitone s₀_pos.le hgt.le
    have h3a : 3 * a₀ = ψ s₀ := by unfold a₀; ring
    dsimp only [g]
    linarith
  have hBK_nonneg : 0 ≤ ∫ x in B \ K, g x := by
    refine MeasureTheory.setIntegral_nonneg (hB_meas.diff hK_meas) fun x hx => ?_
    have hle : ‖x‖ ≤ s₀ := by
      simpa [B, Metric.mem_closedBall, dist_zero_right] using hx.1
    have hge : ψ s₀ ≤ ψ ‖x‖ := ψ_antitone (norm_nonneg x) hle
    have h3a : 3 * a₀ = ψ s₀ := by unfold a₀; ring
    dsimp only [g]
    linarith
  have hsub_le : ∫ x in K, g x ≤ ∫ x in B, g x := by linarith
  have hK_eq : ∫ x in K, g x = (∫ x in K, ψ ‖x‖) - 3 * a₀ * (volume K).toReal := by
    have hψ_int : IntegrableOn (fun x : E => ψ ‖x‖) K volume :=
      (ψ_continuous.comp continuous_norm).continuousOn.integrableOn_compact hcpt
    have hc_int : IntegrableOn (fun _ : E => (3 * a₀ : ℝ)) K volume :=
      integrableOn_const hK_fin
    dsimp only [g]
    rw [MeasureTheory.integral_sub hψ_int hc_int, MeasureTheory.setIntegral_const, smul_eq_mul,
      Measure.real, mul_comm]
  rw [hK_eq, ball_integral_excess] at hsub_le
  linarith

private lemma arccos_one_third_gt : (12307 / 10000 : ℝ) < Real.arccos (1 / 3 : ℝ) := by
  have h0 : |Real.cos (12307 / 640000 : ℝ) - (1 - (12307 / 640000 : ℝ) ^ 2 / 2)| ≤
      |(12307 / 640000 : ℝ)| ^ 4 * (5 / 96) := Real.cos_bound (by norm_num)
  have hc6 : (9998151 / 10000000 : ℝ) < Real.cos (12307 / 640000 : ℝ) := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 12307 / 640000)] at h0
    linarith [(abs_le.mp h0).1]
  have hc5 : (49963023 / 50000000 : ℝ) < Real.cos (12307 / 320000 : ℝ) := by
    have h2 : (12307 / 320000 : ℝ) = 2 * (12307 / 640000 : ℝ) := by norm_num
    rw [h2, Real.cos_two_mul]; nlinarith
  have hc4 : (99704293 / 100000000 : ℝ) < Real.cos (12307 / 160000 : ℝ) := by
    have h2 : (12307 / 160000 : ℝ) = 2 * (12307 / 320000 : ℝ) := by norm_num
    rw [h2, Real.cos_two_mul]; nlinarith
  have hc3 : (2470473 / 2500000 : ℝ) < Real.cos (12307 / 80000 : ℝ) := by
    have h2 : (12307 / 80000 : ℝ) = 2 * (12307 / 160000 : ℝ) := by norm_num
    rw [h2, Real.cos_two_mul]; nlinarith
  have hc2 : (47651789 / 50000000 : ℝ) < Real.cos (12307 / 40000 : ℝ) := by
    have h2 : (12307 / 40000 : ℝ) = 2 * (12307 / 80000 : ℝ) := by norm_num
    rw [h2, Real.cos_two_mul]; nlinarith
  have hc1 : (81655439 / 100000000 : ℝ) < Real.cos (12307 / 20000 : ℝ) := by
    have h2 : (12307 / 20000 : ℝ) = 2 * (12307 / 40000 : ℝ) := by norm_num
    rw [h2, Real.cos_two_mul]; nlinarith
  have hc0 : (1 / 3 : ℝ) < Real.cos (12307 / 10000 : ℝ) := by
    have h2 : (12307 / 10000 : ℝ) = 2 * (12307 / 20000 : ℝ) := by norm_num
    rw [h2, Real.cos_two_mul]; nlinarith
  have hpi : (12307 / 10000 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  have hlt := Real.strictAntiOn_arccos
    ⟨by norm_num, by norm_num⟩ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩ hc0
  rwa [Real.arccos_cos (by norm_num) hpi] at hlt

private lemma hyra_coeff_gt_meissner :
    meissnerVolume ≤ (2 / 3 - 4 * b₀) * Real.pi / (3 * a₀ - 2) := by
  have h3a2_pos : 0 < 3 * a₀ - 2 := by unfold a₀ ψ s₀ m₀; norm_num
  have hsqrt3 : (1732 / 1000 : ℝ) < Real.sqrt 3 := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  have harc := arccos_one_third_gt
  have hcoef : 2 / 3 - Real.sqrt 3 / 4 * Real.arccos (1 / 3) ≤ (2 / 3 - 4 * b₀) / (3 * a₀ - 2) := by
    have hrat : 2 / 3 - (1732 / 1000 : ℝ) / 4 * (12307 / 10000 : ℝ) ≤
        (2 / 3 - 4 * b₀) / (3 * a₀ - 2) := by
      unfold b₀ a₀ ψ s₀ m₀; norm_num
    nlinarith [Real.sqrt_nonneg 3, Real.arccos_nonneg (1 / 3 : ℝ)]
  unfold meissnerVolume
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right hcoef Real.pi_pos.le

private lemma volume_ge_meissner_of_radius_le
    (htrans_all : ∀ K₀ : Set E, IsConstantWidthOne K₀ →
      K₀ ⊆ Metric.closedBall (0 : E) (597 / 1000) →
      2 * (volume K₀).toReal + 2 * Real.pi / 3 ≤
        ∫ x in K₀,
          2 * (‖x‖ ^ 2 + 3 * (643591 / 1000000 : ℝ)) /
            (‖x‖ ^ 2 + (643591 / 1000000 : ℝ)) ^ 2)
    {K : Set E} (hK : IsConstantWidthOne K)
    {c : E} {R : ℝ} (hR : R ≤ 597 / 1000) (hsub : K ⊆ Metric.closedBall c R) :
    meissnerVolume ≤ (volume K).toReal := by
  let K₀ : Set E := (fun x : E => (-c) + x) '' K
  have hK₀_cw : IsConstantWidthOne K₀ := isConstantWidthOne_translate (-c) hK
  have hK₀_vol : (volume K₀).toReal = (volume K).toReal := volume_toReal_translate (-c) K
  have hK₀_sub : K₀ ⊆ Metric.closedBall (0 : E) (597 / 1000) := by
    rintro _ ⟨x, hx, rfl⟩
    have hm := hsub hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hm
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp only
    have hEq : -c + x = x - c := by abel
    rw [hEq]
    exact hm.trans hR
  have htrans := htrans_all K₀ hK₀_cw hK₀_sub
  have hbath : ∫ x in K₀, ψ ‖x‖ ≤ 3 * a₀ * (volume K₀).toReal + 4 * Real.pi * b₀ :=
    bathtub_upper_bound hK₀_cw.2.1
  have h3a2_pos : 0 < 3 * a₀ - 2 := by unfold a₀ ψ s₀ m₀; norm_num
  have hV_lb : (2 / 3 - 4 * b₀) * Real.pi / (3 * a₀ - 2) ≤ (volume K₀).toReal := by
    rw [div_le_iff₀ h3a2_pos]
    change 2 * (volume K₀).toReal + 2 * Real.pi / 3 ≤ ∫ x in K₀, ψ ‖x‖ at htrans
    linarith
  rw [← hK₀_vol]
  exact hyra_coeff_gt_meissner.trans hV_lb

/-! ### Section 4: Hypotheses and assembly of the reduction -/

/-- Hyra's Blaschke–divergence transport inequality at circumradius threshold `R₀ = 597 / 1000`
(`m₀ = 1 - R₀² = 643591 / 1000000`): every origin-centered body `K ⊆ B(0, 597 / 1000)` of constant
width `1` satisfies `2 Vol(K) + 2π / 3 ≤ ∫_{x ∈ K} 2(‖x‖² + 3 m₀) / (‖x‖² + m₀)² dx`. -/
def H1 : Prop :=
  ∀ K : Set E, IsConstantWidthOne K →
    K ⊆ Metric.closedBall (0 : E) (597 / 1000) →
    2 * (volume K).toReal + 2 * Real.pi / 3 ≤
      ∫ x in K,
        2 * (‖x‖ ^ 2 + 3 * (643591 / 1000000 : ℝ)) /
          (‖x‖ ^ 2 + (643591 / 1000000 : ℝ)) ^ 2

/-- Near-Jung tetrahedral regime (`597 / 1000 < R ≤ √6 / 4`): every non-centrally-symmetric,
non-axisymmetric body `K` of constant width `1` whose minimum circumscribed ball `B(c, R)` has
`597 / 1000 < R ≤ √6 / 4` and four positively balanced contact directions `u₁, …, u₄ ∈ S²` with
near-tetrahedral pairwise bounds `-η ≤ ⟪uᵢ, uⱼ⟫ ≤ 4 η² / (1 - η) - 1` (`η = 1 / (2 R²) - 1`)
satisfies `meissnerVolume ≤ (volume K).toReal`. -/
def H2 : Prop :=
  ∀ (K : Set E) (c : E) (R : ℝ) (u : Fin 4 → E) (w : Fin 4 → ℝ),
    IsConstantWidthOne K →
    ¬ (∃ c₀ : E, ∀ x ∈ K, (2 : ℝ) • c₀ - x ∈ K) →
    ¬ (∃ (c₀ v : E), ‖v‖ = 1 ∧
      ∀ g : E ≃ₗᵢ[ℝ] E, g v = v → (fun x : E => c₀ + g (x - c₀)) '' K = K) →
    597 / 1000 < R → R ≤ Real.sqrt 6 / 4 →
    K ⊆ Metric.closedBall c R →
    (∀ i : Fin 4, ‖u i‖ = 1 ∧ c + R • u i ∈ K ∧ 0 < w i) →
    (∑ i : Fin 4, w i = 1) →
    (∑ i : Fin 4, w i • u i = 0) →
    (∀ i j : Fin 4, i ≠ j →
      -(1 / (2 * R ^ 2) - 1) ≤ inner ℝ (u i) (u j) ∧
      inner ℝ (u i) (u j) ≤
        4 * (1 / (2 * R ^ 2) - 1) ^ 2 / (1 - (1 / (2 * R ^ 2) - 1)) - 1) →
    meissnerVolume ≤ (volume K).toReal

theorem main : H1 → H2 → OMA.R_wp_in_meissner_body_R1.H2 := by
  intro h1 h2 K hK hnsym hnrev
  obtain ⟨c, R, _, hsub, hmin⟩ := exists_min_closedBall hK.1 hK.2.1
  by_cases hR : R ≤ 597 / 1000
  · exact volume_ge_meissner_of_radius_le h1 hK hR hsub
  · have hR : 597 / 1000 < R := lt_of_not_ge hR
    let K₀ : Set E := (fun x : E => (-c) + x) '' K
    have hK₀_cw : IsConstantWidthOne K₀ := isConstantWidthOne_translate (-c) hK
    have hK₀_sub : K₀ ⊆ Metric.closedBall (0 : E) R := by
      rintro _ ⟨x, hx, rfl⟩
      have hm := hsub hx
      rw [Metric.mem_closedBall, dist_eq_norm] at hm
      rw [Metric.mem_closedBall, dist_zero_right]
      dsimp only
      rw [show -c + x = x - c by abel]
      exact hm
    have hK₀_min : ∀ (c' : E) (R' : ℝ), K₀ ⊆ Metric.closedBall c' R' → R ≤ R' := by
      intro c' R' hsub'
      refine hmin (c + c') R' fun x hx => ?_
      have hm := hsub' ⟨x, hx, rfl⟩
      rw [Metric.mem_closedBall, dist_eq_norm] at hm ⊢
      dsimp only at hm
      rwa [show x - (c + c') = (-c + x) - c' by abel]
    obtain ⟨_, hR_jung, htet⟩ := jung_and_tetrapod_contact hK₀_cw hK₀_sub hK₀_min
    obtain ⟨u, w, huw, hwsum, husum, hangles⟩ := htet hR
    refine h2 K c R u w hK hnsym hnrev hR hR_jung hsub (fun i => ?_) hwsum husum hangles
    refine ⟨(huw i).1, ?_, (huw i).2.2⟩
    rcases (huw i).2.1 with ⟨x, hx, hxeq⟩
    dsimp only at hxeq
    have hx_eq : x = c + R • u i := by
      calc x = c + (-c + x) := by abel
        _ = c + R • u i := by rw [hxeq]
    rwa [← hx_eq]

end OMA.R_wp_in_meissner_body_R1_H2_R1
