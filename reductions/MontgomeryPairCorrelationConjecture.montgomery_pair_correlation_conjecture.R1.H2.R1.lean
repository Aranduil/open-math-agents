import OMAReductions.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1

-- Credit: @Oceanswave

/-!
# Reduction R1 of `MontgomeryPairCorrelationConjecture.montgomery_pair_correlation_conjecture.R1.H2`

Reduces the two-parameter super-unit rational bulk regime (`1 ≤ q₁ < q₂`, `q₁, q₂ : ℚ`) of
Montgomery's Pair Correlation Conjecture to:
* `H1`: disjoint-slice superadditivity `count(T, a, r) + count(T, b, b) ≤ count(T, a, b)` for
  `1 < T`, `a ≤ r < b`;
* `H2`: the one-parameter anchored bulk limit `count(T, 1, q)` for rational `1 < q`.

From `H1` and `H2`, squeezing `count(T, q₁, q₁)` between `[1, r]` and `[1, q₁]` as `r ↑ q₁` shows
that every rational diagonal point-mass at `q₁ > 1` vanishes asymptotically, and inclusion-exclusion
then recovers all two-parameter rational intervals `[q₁, q₂]` with `1 ≤ q₁ < q₂`.
-/

namespace OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1_H2_R1

open OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1
  (zetaPairCorrelationCount_inclusion_exclusion guePairKernel_intervalIntegrable gueIntegral_le_sub)

/-- Disjoint-slice superadditivity of `zetaPairCorrelationCount`: for `1 < T` and `a ≤ r < b`,
the disjoint slices `[a, r]` and `{b}` jointly count at most `[a, b]`. -/
def H1 : Prop :=
  ∀ (T a r b : ℝ), 1 < T → a ≤ r → r < b →
    MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T a r +
        MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T b b ≤
      MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T a b

/-- One-parameter anchored super-unit rational bulk limit (`1 < q`, `q : ℚ`) of Montgomery's
Pair Correlation Conjecture under `RiemannHypothesis`. -/
def H2 : Prop :=
  RiemannHypothesis →
    ∀ (q : ℚ), 1 < q →
      Filter.Tendsto
        (fun T : ℝ ↦
          (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T 1 (q : ℝ) : ℝ) /
            ((T / (2 * Real.pi)) * Real.log T))
        Filter.atTop
        (nhds (∫ u in (1 : ℝ)..(q : ℝ), MontgomeryPairCorrelationConjecture.guePairKernel u))

theorem main :
    H1 → H2 →
      OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1.H2 := by
  intro h1 h2 hRH q₁ q₂ hq₁_ge1 hq₁₂
  by_cases hq₁_eq : q₁ = 1
  · subst hq₁_eq
    simpa only [Rat.cast_one] using h2 hRH q₂ hq₁₂
  · have hq₁_gt1 : (1 : ℚ) < q₁ := lt_of_le_of_ne hq₁_ge1 (Ne.symm hq₁_eq)
    have hq₁_r : (1 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁_gt1
    have hpt :
        Filter.Tendsto
          (fun T : ℝ ↦
            (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T (q₁ : ℝ) (q₁ : ℝ) : ℝ) /
              ((T / (2 * Real.pi)) * Real.log T))
          Filter.atTop
          (nhds 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hlt_q1 : max (1 : ℝ) ((q₁ : ℝ) - ε / 3) < (q₁ : ℝ) :=
        max_lt hq₁_r (by linarith)
      obtain ⟨r, hr_gt, hr_lt⟩ := exists_rat_btwn hlt_q1
      have hr_gt1 : (1 : ℚ) < r := by
        exact_mod_cast (lt_of_le_of_lt (le_max_left (1 : ℝ) ((q₁ : ℝ) - ε / 3)) hr_gt)
      have hr_gt1_r : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr_gt1
      have hr_close : (q₁ : ℝ) - (r : ℝ) < ε / 3 := by
        have h := lt_of_le_of_lt (le_max_right (1 : ℝ) ((q₁ : ℝ) - ε / 3)) hr_gt
        linarith
      have ht_q1 := h2 hRH q₁ hq₁_gt1
      have ht_r := h2 hRH r hr_gt1
      rw [Metric.tendsto_nhds] at ht_q1 ht_r
      have hev_q1 := ht_q1 (ε / 3) (by positivity)
      have hev_r := ht_r (ε / 3) (by positivity)
      have hev_T : ∀ᶠ T : ℝ in Filter.atTop, (2 : ℝ) ≤ T := Filter.Ici_mem_atTop 2
      refine ((hev_q1.and hev_r).and hev_T).mono (fun T ⟨⟨hd_q1, hd_r⟩, hT2⟩ ↦ ?_)
      have hT1 : 1 < T := by linarith
      have hlog_pos : 0 < Real.log T := Real.log_pos hT1
      have hden_pos : 0 < (T / (2 * Real.pi)) * Real.log T := by
        have hpi : 0 < 2 * Real.pi := by positivity
        positivity
      have hsup_r :
          (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T 1 (r : ℝ) : ℝ) +
              (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T
                (q₁ : ℝ) (q₁ : ℝ) : ℝ) ≤
            (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T 1 (q₁ : ℝ) : ℝ) := by
        exact_mod_cast h1 T 1 (r : ℝ) (q₁ : ℝ) hT1 hr_gt1_r.le hr_lt
      have hrat_nonneg :
          0 ≤ (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T
                (q₁ : ℝ) (q₁ : ℝ) : ℝ) /
              ((T / (2 * Real.pi)) * Real.log T) :=
        div_nonneg (Nat.cast_nonneg _) hden_pos.le
      have hsub_le :
          (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T
                (q₁ : ℝ) (q₁ : ℝ) : ℝ) /
              ((T / (2 * Real.pi)) * Real.log T) ≤
            (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T 1 (q₁ : ℝ) : ℝ) /
                ((T / (2 * Real.pi)) * Real.log T) -
              (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T 1 (r : ℝ) : ℝ) /
                ((T / (2 * Real.pi)) * Real.log T) := by
        rw [← sub_div]
        exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
      have hint_split :
          (∫ u in (1 : ℝ)..(r : ℝ), MontgomeryPairCorrelationConjecture.guePairKernel u) +
              (∫ u in (r : ℝ)..(q₁ : ℝ), MontgomeryPairCorrelationConjecture.guePairKernel u) =
            ∫ u in (1 : ℝ)..(q₁ : ℝ), MontgomeryPairCorrelationConjecture.guePairKernel u :=
        intervalIntegral.integral_add_adjacent_intervals
          (guePairKernel_intervalIntegrable 1 (r : ℝ))
          (guePairKernel_intervalIntegrable (r : ℝ) (q₁ : ℝ))
      have hint_le :
          (∫ u in (r : ℝ)..(q₁ : ℝ), MontgomeryPairCorrelationConjecture.guePairKernel u) ≤
            (q₁ : ℝ) - (r : ℝ) :=
        gueIntegral_le_sub hr_lt.le
      rw [Real.dist_eq] at hd_q1 hd_r ⊢
      have h1_hi := (abs_lt.mp hd_q1).2
      have hr_lo := (abs_lt.mp hd_r).1
      rw [sub_zero, abs_of_nonneg hrat_nonneg]
      linarith
    have ht_q2 := h2 hRH q₂ (hq₁_gt1.trans hq₁₂)
    have ht_q1 := h2 hRH q₁ hq₁_gt1
    have ht_comb := (ht_q2.add hpt).sub ht_q1
    have hint_eq :
        ((∫ u in (1 : ℝ)..(q₂ : ℝ), MontgomeryPairCorrelationConjecture.guePairKernel u) + 0) -
            (∫ u in (1 : ℝ)..(q₁ : ℝ), MontgomeryPairCorrelationConjecture.guePairKernel u) =
          ∫ u in (q₁ : ℝ)..(q₂ : ℝ), MontgomeryPairCorrelationConjecture.guePairKernel u := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (guePairKernel_intervalIntegrable 1 (q₁ : ℝ))
        (guePairKernel_intervalIntegrable (q₁ : ℝ) (q₂ : ℝ))
      linarith
    rw [hint_eq] at ht_comb
    refine ht_comb.congr' ?_
    refine Filter.eventuallyEq_of_mem (Filter.Ici_mem_atTop (2 : ℝ)) (fun T hT2 ↦ ?_)
    have hT1 : 1 < T := lt_of_lt_of_le one_lt_two (Set.mem_Ici.mp hT2)
    have hq₁₂_r : (q₁ : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hq₁₂.le
    have hie := zetaPairCorrelationCount_inclusion_exclusion hT1 hq₁_r.le hq₁₂_r
    have hie_real :
        (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T 1 (q₂ : ℝ) : ℝ) +
            (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T
              (q₁ : ℝ) (q₁ : ℝ) : ℝ) =
          (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T 1 (q₁ : ℝ) : ℝ) +
            (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T
              (q₁ : ℝ) (q₂ : ℝ) : ℝ) := by
      exact_mod_cast hie
    have hnum :
        (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T (q₁ : ℝ) (q₂ : ℝ) : ℝ) =
          (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T 1 (q₂ : ℝ) : ℝ) +
            (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T
              (q₁ : ℝ) (q₁ : ℝ) : ℝ) -
            (MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount T 1 (q₁ : ℝ) : ℝ) := by
      linarith
    rw [hnum]
    ring

end OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1_H2_R1
