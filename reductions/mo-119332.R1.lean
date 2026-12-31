import OMAStatements.S_mo_119332
import Mathlib

/-!
# Finite tests for an extension to a sphere with closed geodesics

Source: https://mathoverflow.net/questions/119332 (the two-dimensional question).
The geometric input behind H3 is Gromoll and Grove, On metrics on S²
all of whose geodesics are closed (1981). H3 is a separate hypothesis.
-/

open scoped ContDiff
open OMA.S_mo_119332

namespace OMA.R_mo_119332_R1

/-- The open construction problem. K is compact for pointwise convergence
in the initial data and compact-open convergence along each trajectory.
Only the trajectories with unit tangent initial data for the chosen metric
are prescribed. A test consists of a label, a rational time and a precision.
Return times may depend on the label, but must agree across its tests. -/
def H1 : Prop := ∀ g : MetricField 2, MetricNear g (disk 2) → NoConjugatePoints g →
    StrictlyConvexBoundary g →
    ∃ (A B : ℝ) (K : Set (E 3 × E 3 → C(ℝ, E 3))), 0 < A ∧ A ≤ B ∧ IsCompact K ∧
      (∀ F ∈ K, ∃ h : MetricField 3, MetricNear h (sphere 2) ∧ EmbedsIsometrically g h ∧
        ∀ x ∈ sphere 2, ∀ v : E 3, inner ℝ x v = 0 → h x v v = 1 →
          let c := F (x, v)
          ContDiff ℝ ∞ c ∧ c 0 = x ∧ deriv c 0 = v ∧
          ∀ t : ℝ, c t ∈ sphere 2 ∧ h (c t) (deriv c t) (deriv c t) = 1 ∧
            ∀ w, inner ℝ (c t) w = 0 → EL h c t w = 0) ∧
      ∀ s : Finset ((E 3 × E 3) × ℚ × ℕ), ∃ F ∈ K, ∃ R : E 3 × E 3 → Set.Icc A B,
        ∀ i ∈ s, dist (F i.1 ((i.2.1 : ℝ) + R i.1)) (F i.1 i.2.1) ≤ 1 / ((i.2.2 : ℝ) + 1)

/-- Compactness upgrades simultaneous finite tests to exact, possibly
different, periods for all the trajectories of one family. -/
def H2 : Prop := ∀ (A B : ℝ) (K : Set (E 3 × E 3 → C(ℝ, E 3))), IsCompact K →
    (∀ s : Finset ((E 3 × E 3) × ℚ × ℕ), ∃ F ∈ K, ∃ R : E 3 × E 3 → Set.Icc A B,
      ∀ i ∈ s, dist (F i.1 ((i.2.1 : ℝ) + R i.1)) (F i.1 i.2.1) ≤ 1 / ((i.2.2 : ℝ) + 1)) →
    ∃ F ∈ K, ∀ z : E 3 × E 3, ∃ L ∈ Set.Icc A B, Function.Periodic (F z) L

/-- The closed-geodesic theorem for the ambient formulation on S².
No disk, common period or simplicity hypothesis is involved here. -/
def H3 : Prop := ∀ h : MetricField 3, MetricNear h (sphere 2) →
    (∀ x ∈ sphere 2, ∀ v : E 3, inner ℝ x v = 0 → h x v v = 1 →
      ∃ c : ℝ → E 3, ContDiff ℝ ∞ c ∧ c 0 = x ∧ deriv c 0 = v ∧
        (∀ t : ℝ, c t ∈ sphere 2 ∧ h (c t) (deriv c t) (deriv c t) = 1 ∧
          ∀ w, inner ℝ (c t) w = 0 → EL h c t w = 0) ∧
        ∃ L : ℝ, 0 < L ∧ Function.Periodic c L) → Zoll h

/-- Compactness is needed simultaneously in the trajectories and the return
times. We do not assume any continuity of the assignment of periods. -/
theorem H2_holds : H2 := by
  intro A B K hk htests
  let Z := E 3 × E 3
  let X := (Z → C(ℝ, E 3)) × (Z → Set.Icc A B)
  let test (i : Z × ℚ × ℕ) : Set X :=
    {p | dist (p.1 i.1 ((i.2.1 : ℝ) + p.2 i.1)) (p.1 i.1 i.2.1) ≤ 1 / ((i.2.2 : ℝ) + 1)}
  have hclosed (i : Z × ℚ × ℕ) : IsClosed (test i) := by
    have hc : Continuous fun p : X => p.1 i.1 := (continuous_apply i.1).comp continuous_fst
    have hr : Continuous fun p : X => (p.2 i.1 : ℝ) :=
      continuous_subtype_val.comp ((continuous_apply i.1).comp continuous_snd)
    exact isClosed_le ((hc.eval (continuous_const.add hr)).dist (hc.eval continuous_const))
      continuous_const
  have hcompact : IsCompact (K ×ˢ (Set.univ : Set (Z → Set.Icc A B))) :=
    hk.prod isCompact_univ
  have hfin (s : Finset (Z × ℚ × ℕ)) :
      ((K ×ˢ (Set.univ : Set (Z → Set.Icc A B))) ∩ ⋂ i ∈ s, test i).Nonempty := by
    obtain ⟨F, hF, R, hR⟩ := htests s
    refine ⟨(F, R), ⟨hF, Set.mem_univ _⟩, ?_⟩
    exact Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hi => hR i hi
  obtain ⟨⟨F, R⟩, ⟨hF, _⟩, hall⟩ := hcompact.inter_iInter_nonempty test hclosed hfin
  refine ⟨F, hF, fun z => ⟨R z, (R z).property, ?_⟩⟩
  have hrat (t : ℚ) : F z ((t : ℝ) + R z) = F z t := by
    apply dist_eq_zero.mp
    by_contra hn
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_of_le_of_ne dist_nonneg (Ne.symm hn))
    exact (not_le.mpr hk) (Set.mem_iInter.mp hall (z, t, k))
  have hfun : (fun t : ℝ => F z (t + R z)) = ⇑(F z) := by
    apply (Rat.denseRange_cast (𝕜 := ℝ)).equalizer
      ((F z).continuous.comp (continuous_id.add continuous_const)) (F z).continuous
    exact funext hrat
  exact fun t => congrFun hfun t

/-- Any actual extension supplies the compact family, with a singleton
parameter set. Thus compactness in H1 introduces no extra constraint. -/
theorem necessary (h : ExtensionQuestion 2) : H1 := by
  classical
  intro g hg hj hc
  obtain ⟨m, ⟨hm, L, hL, hf⟩, he⟩ := h g hg hj hc
  have hcurve (z : E 3 × E 3) : ∃ c : C(ℝ, E 3), Function.Periodic c L ∧
      (z.1 ∈ sphere 2 → inner ℝ z.1 z.2 = 0 → m z.1 z.2 z.2 = 1 →
        ContDiff ℝ ∞ c ∧ c 0 = z.1 ∧ deriv c 0 = z.2 ∧
          ∀ t : ℝ, c t ∈ sphere 2 ∧ m (c t) (deriv c t) (deriv c t) = 1 ∧
            ∀ w, inner ℝ (c t) w = 0 → EL m c t w = 0) := by
    by_cases hz : z.1 ∈ sphere 2 ∧ inner ℝ z.1 z.2 = 0 ∧ m z.1 z.2 z.2 = 1
    · obtain ⟨c, hs, hx, hv, hel, hp, _⟩ := hf z.1 hz.1 z.2 hz.2.1 hz.2.2
      exact ⟨⟨c, hs.continuous⟩, hp, fun _ _ _ => ⟨hs, hx, hv, hel⟩⟩
    · exact ⟨ContinuousMap.const ℝ 0, fun _ => rfl,
        fun hx hv hu => (hz ⟨hx, hv, hu⟩).elim⟩
  choose F hF hgeom using hcurve
  refine ⟨L, L, {F}, hL, le_rfl, isCompact_singleton, ?_, ?_⟩
  · intro F' hF'
    obtain rfl := Set.mem_singleton_iff.mp hF'
    exact ⟨m, hm, he, fun x hx v hv hu => hgeom (x, v) hx hv hu⟩
  · intro s
    refine ⟨F, Set.mem_singleton _, fun _ => ⟨L, le_rfl, le_rfl⟩, ?_⟩
    intro i _
    change dist (F i.1 ((i.2.1 : ℝ) + L)) (F i.1 i.2.1) ≤ _
    rw [hF i.1 _, dist_self]
    positivity

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_119332.main := by
  intro h1 h2 h3 g hg hj hc
  obtain ⟨A, B, K, hA, _, hk, hgeom, htests⟩ := h1 g hg hj hc
  obtain ⟨F, hF, hperiod⟩ := h2 A B K hk htests
  obtain ⟨h, hm, he, hflow⟩ := hgeom F hF
  refine ⟨h, h3 h hm ?_, he⟩
  intro x hx v hv hu
  obtain ⟨hs, h0, hd, hel⟩ := hflow x hx v hv hu
  obtain ⟨L, hL, hp⟩ := hperiod (x, v)
  exact ⟨F (x, v), hs, h0, hd, hel, L, hA.trans_le hL.1, hp⟩

end OMA.R_mo_119332_R1
