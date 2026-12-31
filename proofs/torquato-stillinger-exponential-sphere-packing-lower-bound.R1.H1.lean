import OMAReductions.R_torquato_stillinger_exponential_sphere_packing_lower_bound_R1
import Mathlib

/-!
Proof of `OMA.R_torquato_stillinger_exponential_sphere_packing_lower_bound_R1.H1`:
for every dimension `d >= 1`, a maximal unit ball packing `X` (obtained by Zorn's
lemma) covers `ℝ^d` by balls of radius `2`, so for every `R > 0`,
`volume (B(0, R)) <= 2^d * volume ((U_{x in X} B(x, 1)) ∩ B(0, R + 3))`.
Dividing by `volume (B(0, R + 3))` and letting `R -> infinity` proves
`2^(-d) <= packingDensity X`.
-/


open OMA.S_torquato_stillinger_exponential_sphere_packing_lower_bound
open MeasureTheory Filter Topology Set
open scoped ENNReal

private lemma exists_maximal_packing (d : ℕ) :
    ∃ X : Set (EuclideanSpace ℝ (Fin d)),
      IsUnitBallPacking X ∧
      ∀ y : EuclideanSpace ℝ (Fin d), ∃ x ∈ X, dist y x < 2 := by
  let S : Set (Set (EuclideanSpace ℝ (Fin d))) := {X | IsUnitBallPacking X}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch
    refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
    intro x hx y hy hxy
    rcases Set.mem_sUnion.mp hx with ⟨s₁, hs₁, hxs₁⟩
    rcases Set.mem_sUnion.mp hy with ⟨s₂, hs₂, hys₂⟩
    rcases hch.total hs₁ hs₂ with h12 | h21
    · exact hc hs₂ (h12 hxs₁) hys₂ hxy
    · exact hc hs₁ hxs₁ (h21 hys₂) hxy
  obtain ⟨X, hXS, hmax⟩ := zorn_subset S hchain
  refine ⟨X, hXS, fun y => ?_⟩
  by_contra hfar
  push_neg at hfar
  have hpack : IsUnitBallPacking (insert y X) := by
    intro a ha b hb hab
    rcases Set.mem_insert_iff.mp ha with rfl | ha' <;>
    rcases Set.mem_insert_iff.mp hb with rfl | hb'
    · exact absurd rfl hab
    · exact hfar b hb'
    · rw [dist_comm]; exact hfar a ha'
    · exact hXS ha' hb' hab
  have hsub : X ⊆ insert y X := Set.subset_insert y X
  have hyX : y ∈ X := hmax hpack hsub (Set.mem_insert y X)
  have h0 := hfar y hyX
  rw [dist_self] at h0
  linarith

private lemma packing_inter_ball_finite {d : ℕ} [Nonempty (Fin d)] {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : IsUnitBallPacking X) (R : ℝ) :
    (X ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R).Finite := by
  let A := X ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R
  by_contra hinf
  have hpos : (0 : ℝ≥0∞) < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    Metric.measure_ball_pos volume 0 one_pos
  have hfin_big : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (max R 0 + 1)) < ⊤ :=
    measure_ball_lt_top
  have hfin_unit : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ⊤ :=
    (measure_ball_lt_top).ne
  have hreal_pos : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal :=
    ENNReal.toReal_pos hpos.ne' hfin_unit
  let N : ℕ := Nat.floor ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (max R 0 + 1))).toReal /
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal) + 1
  obtain ⟨F, hFA, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf N
  have hdisj : Set.PairwiseDisjoint (F : Set (EuclideanSpace ℝ (Fin d)))
      (fun x => Metric.ball x 1) := by
    intro x hx y hy hxy
    rw [Function.onFun, Set.disjoint_left]
    intro z hzx hzy
    have h2 : 2 ≤ dist x y := hX (hFA hx).1 (hFA hy).1 hxy
    have h1 : dist x y ≤ dist x z + dist z y := dist_triangle x z y
    rw [Metric.mem_ball] at hzx hzy
    rw [dist_comm] at hzx
    linarith
  have hsub_big : (⋃ x ∈ F, Metric.ball x 1) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (max R 0 + 1) := by
    intro z hz
    rcases Set.mem_iUnion₂.mp hz with ⟨x, hxF, hzx⟩
    have hxR : dist x 0 < R := (hFA hxF).2
    rw [Metric.mem_ball] at hzx ⊢
    calc
      dist z 0 ≤ dist z x + dist x 0 := dist_triangle z x 0
      _ < 1 + R := add_lt_add hzx hxR
      _ ≤ max R 0 + 1 := by linarith [le_max_left R 0]
  have hmeas_union : volume (⋃ x ∈ F, Metric.ball x 1) =
      (F.card : ℝ≥0∞) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [measure_biUnion_finset hdisj (fun _ _ => Metric.isOpen_ball.measurableSet)]
    have htr : ∀ x : EuclideanSpace ℝ (Fin d),
        volume (Metric.ball x 1) = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      intro x
      rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_ball]
    simp_rw [htr, Finset.sum_const, nsmul_eq_mul]
  have hle : (N : ℝ≥0∞) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (max R 0 + 1)) := by
    rw [← hFcard, ← hmeas_union]
    exact measure_mono hsub_big
  have hle_real : (N : ℝ) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal ≤
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (max R 0 + 1))).toReal := by
    have h1 := ENNReal.toReal_mono hfin_big.ne hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h1
  have hdiv : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (max R 0 + 1))).toReal /
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal < (N : ℝ) := by
    dsimp only [N]
    exact_mod_cast Nat.lt_floor_add_one _
  have hmul_lt := (div_lt_iff₀ hreal_pos).mp hdiv
  linarith

theorem OMA.solution :
    OMA.R_torquato_stillinger_exponential_sphere_packing_lower_bound_R1.H1 := by
  intro d hd
  classical
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨X, hX, hcov⟩ := exists_maximal_packing d
  refine ⟨X, hX, ?_⟩
  have hbound : ∀ R : ℝ, 4 ≤ R →
      ENNReal.ofReal (((R - 3) / R) ^ d * (2 : ℝ) ^ (-(d : ℝ))) ≤ coveredFraction X R := by
    intro R hR
    let R0 := R - 3
    have hR0_pos : 0 < R0 := by linarith
    have hR_pos : 0 < R := by linarith
    have hfin := packing_inter_ball_finite hX (R0 + 2)
    let F : Finset (EuclideanSpace ℝ (Fin d)) := hfin.toFinset
    have hball_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R0 ⊆ ⋃ x ∈ F, Metric.ball x 2 := by
      intro y hy
      obtain ⟨x, hxX, hxy⟩ := hcov y
      have hx_ball : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R0 + 2) := by
        rw [Metric.mem_ball] at hy ⊢
        calc
          dist x 0 ≤ dist x y + dist y 0 := dist_triangle x y 0
          _ < 2 + R0 := add_lt_add (by rwa [dist_comm]) hy
          _ = R0 + 2 := by ring
      exact Set.mem_iUnion₂.mpr ⟨x, hfin.mem_toFinset.mpr ⟨hxX, hx_ball⟩, hxy⟩
    have hdisj : Set.PairwiseDisjoint (F : Set (EuclideanSpace ℝ (Fin d)))
        (fun x => Metric.ball x 1) := by
      intro x hx y hy hxy
      rw [Function.onFun, Set.disjoint_left]
      intro z hzx hzy
      have h2 : 2 ≤ dist x y := hX (hfin.mem_toFinset.mp hx).1 (hfin.mem_toFinset.mp hy).1 hxy
      have h1 : dist x y ≤ dist x z + dist z y := dist_triangle x z y
      rw [Metric.mem_ball] at hzx hzy
      rw [dist_comm] at hzx
      linarith
    have hunion_sub : (⋃ x ∈ F, Metric.ball x 1) ⊆
        (⋃ x ∈ X, Metric.ball x 1) ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R := by
      intro z hz
      rcases Set.mem_iUnion₂.mp hz with ⟨x, hxF, hzx⟩
      have hx := hfin.mem_toFinset.mp hxF
      refine ⟨Set.mem_iUnion₂.mpr ⟨x, hx.1, hzx⟩, ?_⟩
      rw [Metric.mem_ball] at hzx ⊢
      have hxR : dist x 0 < R0 + 2 := hx.2
      calc
        dist z 0 ≤ dist z x + dist x 0 := dist_triangle z x 0
        _ < 1 + (R0 + 2) := add_lt_add hzx hxR
        _ = R := by dsimp only [R0]; ring
    have hvol2 : ∀ x : EuclideanSpace ℝ (Fin d),
        volume (Metric.ball x 2) =
          ENNReal.ofReal ((2 : ℝ) ^ d) * volume (Metric.ball x 1) := by
      intro x
      rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_ball]
      simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
    have hstep1 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R0) ≤
        ENNReal.ofReal ((2 : ℝ) ^ d) *
          volume ((⋃ x ∈ X, Metric.ball x 1) ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) := by
      calc
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R0)
            ≤ volume (⋃ x ∈ F, Metric.ball x 2) := measure_mono hball_sub
        _ ≤ ∑ x ∈ F, volume (Metric.ball x 2) := measure_biUnion_finset_le _ _
        _ = ∑ x ∈ F, ENNReal.ofReal ((2 : ℝ) ^ d) * volume (Metric.ball x 1) := by
            simp_rw [hvol2]
        _ = ENNReal.ofReal ((2 : ℝ) ^ d) * ∑ x ∈ F, volume (Metric.ball x 1) := by
            rw [← Finset.mul_sum]
        _ = ENNReal.ofReal ((2 : ℝ) ^ d) * volume (⋃ x ∈ F, Metric.ball x 1) := by
            rw [measure_biUnion_finset hdisj (fun _ _ => Metric.isOpen_ball.measurableSet)]
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ d) *
            volume ((⋃ x ∈ X, Metric.ball x 1) ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :=
            mul_le_mul_right (measure_mono hunion_sub) _
    have hvol_ratio : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R0) =
        ENNReal.ofReal ((R0 / R) ^ d) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) := by
      rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_ball]
      simp only [Fintype.card_fin]
      rw [← mul_assoc, ENNReal.ofReal_pow (div_nonneg hR0_pos.le hR_pos.le), ← mul_pow,
        ← ENNReal.ofReal_mul (div_nonneg hR0_pos.le hR_pos.le), div_mul_cancel₀ _ hR_pos.ne']
    unfold coveredFraction
    have hvolR_pos : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) ≠ 0 :=
      (Metric.measure_ball_pos volume 0 hR_pos).ne'
    have hvolR_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) ≠ ⊤ :=
      (measure_ball_lt_top).ne
    rw [ENNReal.le_div_iff_mul_le (Or.inl hvolR_pos) (Or.inl hvolR_top)]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    have h2inv : ENNReal.ofReal ((2 : ℝ) ^ d) * ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℝ))) = 1 := by
      rw [← ENNReal.ofReal_mul h2pos.le, ← Real.rpow_natCast (2 : ℝ) d,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
    have hmul_eq : ENNReal.ofReal ((R0 / R) ^ d * (2 : ℝ) ^ (-(d : ℝ))) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) =
        ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℝ))) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R0) := by
      rw [ENNReal.ofReal_mul (pow_nonneg (div_nonneg hR0_pos.le hR_pos.le) _),
        mul_comm (ENNReal.ofReal ((R0 / R) ^ d)), mul_assoc, ← hvol_ratio]
    rw [hmul_eq]
    calc
      ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℝ))) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R0)
          ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℝ))) *
            (ENNReal.ofReal ((2 : ℝ) ^ d) *
              volume ((⋃ x ∈ X, Metric.ball x 1) ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)) :=
            mul_le_mul_right hstep1 _
      _ = (ENNReal.ofReal ((2 : ℝ) ^ d) * ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℝ)))) *
            volume ((⋃ x ∈ X, Metric.ball x 1) ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) := by
            rw [← mul_assoc, mul_comm (ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℝ))))]
      _ = volume ((⋃ x ∈ X, Metric.ball x 1) ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) := by
            rw [h2inv, one_mul]
  -- Pass to limsup as R -> atTop
  have htend : Tendsto (fun R : ℝ => ENNReal.ofReal (((R - 3) / R) ^ d * (2 : ℝ) ^ (-(d : ℝ))))
      atTop (𝓝 (ENNReal.ofReal ((2 : ℝ) ^ (-(d : ℝ))))) := by
    have h1 : Tendsto (fun R : ℝ => (R - 3) / R) atTop (𝓝 1) := by
      have hsub : ∀ᶠ R : ℝ in atTop, (R - 3) / R = 1 - 3 / R := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        field_simp [hR.ne']
      refine Tendsto.congr' (hsub.mono fun _ h => h.symm) ?_
      have h0 : Tendsto (fun R : ℝ => (3 : ℝ) / R) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa using tendsto_const_nhds.sub h0
    have h2 : Tendsto (fun R : ℝ => ((R - 3) / R) ^ d * (2 : ℝ) ^ (-(d : ℝ)))
        atTop (𝓝 ((2 : ℝ) ^ (-(d : ℝ)))) := by
      simpa using (h1.pow d).mul_const ((2 : ℝ) ^ (-(d : ℝ)))
    exact (ENNReal.continuous_ofReal.tendsto _).comp h2
  unfold packingDensity
  rw [← htend.limsup_eq]
  refine limsup_le_limsup ?_ (isCoboundedUnder_le_of_le atTop fun _ => bot_le)
    (isBoundedUnder_of ⟨1, fun R => by unfold coveredFraction; exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact measure_mono Set.inter_subset_right)⟩)
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with R hR
  exact hbound R hR

