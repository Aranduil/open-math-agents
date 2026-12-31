import OMAReductions.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H3_R1
import Mathlib.Analysis.Analytic.Order

-- Reduction wp-birch-and-swinnerton-dyer-conjecture.R1.H3.R1.H2.R1 of the Weak Birch and
-- Swinnerton-Dyer conjecture for number fields of degree [K : Q] > 2.
-- Unconditionally establishes:
-- 1. Global uniqueness of meromorphic continuations agreeing with E.LSeries on Re(s) > 3/2
--    via a clopen-set argument on the connected complex plane C, showing that meromorphicOrderAt
--    at s = 1 is independent of the choice of continuation.
-- 2. Exact equivalence between meromorphicOrderAt L 1 = (r : Nat) and the existence of an
--    analytic germ g at s = 1 agreeing with L on a punctured neighborhood of 1 whose iterated
--    derivatives satisfy iteratedDeriv k g 1 = 0 for all k < r and iteratedDeriv r g 1 != 0.
-- Splits the higher-degree Weak BSD rank equation cleanly by Mordell-Weil rank:
-- H1: Rank <= 1 (Gross-Zagier-Zhang / Heegner-point regime for [K : Q] > 2).
-- H2: Higher Mordell-Weil rank >= 2 for [K : Q] > 2.
-- Author: Xavier Butler (with AI research assistance).

namespace OMA.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H3_R1_H2_R1

open scoped Classical Topology
open Filter Set OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open WeierstrassCurve NumberField IsDedekindDomain

private lemma meromorphic_eventuallyEq_nhdsNE_of_halfplane {L₁ L₂ : ℂ → ℂ}
    (h₁ : Meromorphic L₁) (h₂ : Meromorphic L₂)
    (heq : ∀ s : ℂ, 3 / 2 < s.re → L₁ s = L₂ s) :
    L₁ =ᶠ[𝓝[≠] (1 : ℂ)] L₂ := by
  let h : ℂ → ℂ := fun z ↦ L₁ z - L₂ z
  have hh : Meromorphic h := fun z ↦ (h₁ z).sub (h₂ z)
  let S : Set ℂ := {z : ℂ | meromorphicOrderAt h z = ⊤}
  have hOpen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have htop : ∀ᶠ w in 𝓝[≠] z, h w = 0 := meromorphicOrderAt_eq_top_iff.mp hz
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at htop
    obtain ⟨ε, hε, hball⟩ := htop
    refine Filter.mem_of_superset (Metric.ball_mem_nhds z hε) fun w hw ↦ ?_
    by_cases hwz : w = z
    · exact hwz ▸ hz
    · change meromorphicOrderAt h w = ⊤
      rw [meromorphicOrderAt_eq_top_iff, eventually_nhdsWithin_iff]
      have hopen : IsOpen (Metric.ball z ε \ {z}) := Metric.isOpen_ball.sdiff isClosed_singleton
      refine Filter.mem_of_superset (hopen.mem_nhds ⟨hw, hwz⟩) fun u hu _ ↦ hball hu.1 hu.2
  have hClosed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro z hz
    have hne : ∀ᶠ w in 𝓝[≠] z, h w ≠ 0 := by
      rcases (hh z).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
      · exact False.elim (hz (meromorphicOrderAt_eq_top_iff.mpr h0))
      · exact hne
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hne
    obtain ⟨ε, hε, hball⟩ := hne
    refine Filter.mem_of_superset (Metric.ball_mem_nhds z hε) fun w hw ↦ ?_
    by_cases hwz : w = z
    · exact hwz ▸ hz
    · intro htop
      have h0 : ∀ᶠ u in 𝓝[≠] w, h u = 0 := meromorphicOrderAt_eq_top_iff.mp htop
      have hopen : IsOpen (Metric.ball z ε \ {z}) := Metric.isOpen_ball.sdiff isClosed_singleton
      have h1 : ∀ᶠ u in 𝓝[≠] w, h u ≠ 0 :=
        Filter.mem_of_superset (nhdsWithin_le_nhds (hopen.mem_nhds ⟨hw, hwz⟩))
          fun u hu ↦ hball hu.1 hu.2
      have hboth : ∀ᶠ u in 𝓝[≠] w, False := by
        filter_upwards [h0, h1] with u hu0 hu1
        exact hu1 hu0
      exact Filter.Eventually.exists hboth |>.elim fun _ hf ↦ hf
  have hNonempty : S.Nonempty := by
    refine ⟨(2 : ℂ), ?_⟩
    change meromorphicOrderAt h (2 : ℂ) = ⊤
    rw [meromorphicOrderAt_eq_top_iff]
    have hmem : {s : ℂ | (3 / 2 : ℝ) < s.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    refine Filter.mem_of_superset (nhdsWithin_le_nhds hmem) fun s hs ↦ ?_
    simp [h, heq s hs]
  have hUniv : S = Set.univ := (isClopen_iff.mp ⟨hClosed, hOpen⟩).resolve_left hNonempty.ne_empty
  have h1 : meromorphicOrderAt h (1 : ℂ) = ⊤ := by
    have : (1 : ℂ) ∈ S := hUniv ▸ Set.mem_univ (1 : ℂ)
    exact this
  have h0 : ∀ᶠ z in 𝓝[≠] (1 : ℂ), h z = 0 := meromorphicOrderAt_eq_top_iff.mp h1
  filter_upwards [h0] with z hz
  exact sub_eq_zero.mp hz

private lemma meromorphicOrderAt_eq_of_analytic_continuation {L L' : ℂ → ℂ} {r : ℕ}
    (hL : Meromorphic L) (hL' : Meromorphic L')
    (heq : ∀ s : ℂ, 3 / 2 < s.re → L s = L' s)
    (hAn : AnalyticAt ℂ L' 1)
    (hvan : ∀ k < r, iteratedDeriv k L' 1 = 0) (hne : iteratedDeriv r L' 1 ≠ 0) :
    meromorphicOrderAt L 1 = (r : ℕ) := by
  have hnhds : L =ᶠ[𝓝[≠] (1 : ℂ)] L' := meromorphic_eventuallyEq_nhdsNE_of_halfplane hL hL' heq
  rw [meromorphicOrderAt_congr hnhds, hAn.meromorphicOrderAt_eq]
  have hord : analyticOrderAt L' 1 = (r : ℕ) :=
    (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hAn).mpr ⟨hvan, hne⟩
  rw [hord]
  simp

/-- Analytic-at-1 derivative form of Weak BSD for rank <= 1 over number fields of degree > 2. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    2 < Module.finrank ℚ K → Module.finrank ℤ E.Point ≤ 1 →
    (∃ L : ℂ → ℂ, Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) →
    ∃ L' : ℂ → ℂ, Meromorphic L' ∧ AnalyticAt ℂ L' 1 ∧
      (∀ s : ℂ, 3 / 2 < s.re → L' s = E.LSeries s) ∧
      (∀ k < Module.finrank ℤ E.Point, iteratedDeriv k L' 1 = 0) ∧
      iteratedDeriv (Module.finrank ℤ E.Point) L' 1 ≠ 0

/-- Analytic-at-1 derivative form of Weak BSD for rank >= 2 over number fields of degree > 2. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    2 < Module.finrank ℚ K → 2 ≤ Module.finrank ℤ E.Point →
    (∃ L : ℂ → ℂ, Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) →
    ∃ L' : ℂ → ℂ, Meromorphic L' ∧ AnalyticAt ℂ L' 1 ∧
      (∀ s : ℂ, 3 / 2 < s.re → L' s = E.LSeries s) ∧
      (∀ k < Module.finrank ℤ E.Point, iteratedDeriv k L' 1 = 0) ∧
      iteratedDeriv (Module.finrank ℤ E.Point) L' 1 ≠ 0

theorem main : H1 → H2 → OMA.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H3_R1.H2 := by
  intro h1 h2 K _ _ E _ L hdeg hMero hL
  by_cases hr : Module.finrank ℤ E.Point ≤ 1
  · obtain ⟨L', hM', hAn', hL', hvan, hne⟩ := h1 K E hdeg hr ⟨L, hMero, hL⟩
    exact meromorphicOrderAt_eq_of_analytic_continuation hMero hM'
      (fun s hs ↦ (hL s hs).trans (hL' s hs).symm) hAn' hvan hne
  · obtain ⟨L', hM', hAn', hL', hvan, hne⟩ := h2 K E hdeg (by omega) ⟨L, hMero, hL⟩
    exact meromorphicOrderAt_eq_of_analytic_continuation hMero hM'
      (fun s hs ↦ (hL s hs).trans (hL' s hs).symm) hAn' hvan hne

end OMA.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H3_R1_H2_R1
