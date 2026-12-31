import OMAReductions.R_mo_318788_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Standalone draft proof of OMA.R_mo_318788_R1_H2_R1_H1_R1_H1_R1.H4 (PR #403265).
-- Pending desk registration of PR #403265, this file duplicates Cn, LocalZeros, and H4 verbatim
-- from statements/mo-318788.lean and scratch/red_mo-318788.lean.
-- Proof strategy (100% elementary, no Oka/Cartan/Noetherianity):
--   1. Cover G_loc by countably many open polydiscs where both Z_X = {Psi = 0} and G_loc = {F = 0}.
--   2. On a polydisc with uncountable bad locus S', stratify S' by minimal iterated derivative
--      order (a, b) of a nonzero coordinate psi of Psi. Apply the holomorphic inverse function
--      theorem to (pd1^{a-1} pd2^b psi, z2) to straighten the curve to {u1 = 0}. Factor out u1^m
--      from a nonzero coordinate of Psi and shrink around a condensation point to obtain
--      Z_X = {u1 = 0} locally.
--   3. Factor out u1^{k_j} from each nonzero coordinate F_j of F, keeping nonempty J so
--      f_j(u2, w) := F_hat_j(0, u2, w) is not identically zero.
--   4. Remove countably many u2 where f_{j0}(u2, .) = 0 identically. Stratify the remaining
--      uncountable T'' by order k >= 1 and shear c in Fin (k+1) so t |-> f_{j0}(u2, w0 + t(1, c))
--      has exact order k at 0. Pick a condensation point (u2', w10, w20) of the sheared locus.
--   5. Apply 1D argument principle + Newton identities (Weierstrass preparation) and Cauchy
--      Weierstrass division to F_hat_{j0}^c and F_hat_j^c in w1 with parameter x = (u1, u2, w2).
--   6. Consider the Sylvester resultant rho_lam(u1, u2, w2) = Res_{w1}(P, sum_{j in J} lam^j R_j).
--      For uncountably many u2, rho_lam(0, u2, .) has an accumulation point of zeros, hence
--      vanishes identically on A4 by the 1D identity principle; by the 1D identity principle in u2,
--      rho_lam(0, u2, w2) = 0 on A2 x A4 for all lam. By polynomial hyperplane avoidance, every
--      (u2, w2) in A2 x A4 has a lift w1 in A3 with (0, u2, tau_c(w1, w2)) in G.
--   7. If rho_lam is not identically zero on A1 x A2 x A4, factor out u1^m; the quotient vanishes
--      on G cap {u1 != 0}, hence on all of G by density, hence on A2 x A4 at u1 = 0, contradiction.
--   8. Therefore rho_lam = 0 everywhere on A1 x A2 x A4 for all lam. Picking u1 != 0 and two
--      distinct w2, w2' in A4 yields two distinct points in the fiber over (u1, u2'),
--      contradicting the subsingleton hypothesis.


namespace OMA.Draft_mo_318788_H4

open OMA.S_mo_318788 Set Filter Topology Metric Complex
open scoped ContDiff Real Polynomial

/-! ### Section 1: Topology, condensation points, and 1D zero sets -/

private theorem exists_condensation_point {α : Type*} [TopologicalSpace α]
    [SecondCountableTopology α] {S : Set α} (hS : ¬ S.Countable) :
    ∃ x ∈ S, ∀ U ∈ 𝓝 x, ¬ (S ∩ U).Countable := by
  by_contra h
  push Not at h
  let ℬ := TopologicalSpace.countableBasis α
  have hsub : S ⊆ ⋃ (B ∈ {B ∈ ℬ | (S ∩ B).Countable}), S ∩ B := by
    intro x hx
    obtain ⟨U, hU, hcnt⟩ := h x hx
    obtain ⟨B, hBℬ, hxB, hBU⟩ := (TopologicalSpace.isBasis_countableBasis α).mem_nhds_iff.mp hU
    exact mem_iUnion₂.mpr ⟨B, ⟨hBℬ, hcnt.mono (inter_subset_inter_right S hBU)⟩, hx, hxB⟩
  have hℬcnt : {B ∈ ℬ | (S ∩ B).Countable}.Countable :=
    (TopologicalSpace.countable_countableBasis α).mono (fun _ hB => hB.1)
  exact hS ((hℬcnt.biUnion (fun _ hB => hB.2)).mono hsub)

private theorem exists_accPt_of_uncountable {α : Type*} [TopologicalSpace α]
    [SecondCountableTopology α] [T1Space α] {S : Set α} (hS : ¬ S.Countable) :
    ∃ x ∈ S, AccPt x (𝓟 S) := by
  obtain ⟨x, hx, hcond⟩ := exists_condensation_point hS
  refine ⟨x, hx, accPt_iff_nhds.mpr ?_⟩
  intro U hU
  have hdiff : ¬ ((S ∩ U) \ {x}).Countable := fun hc =>
    hcond U hU ((hc.union (countable_singleton x)).mono (fun y hy => by
      by_cases h : y = x
      · exact Or.inr h
      · exact Or.inl ⟨hy, h⟩))
  have hne : ((S ∩ U) \ {x}).Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty] at he
    exact hdiff (he ▸ countable_empty)
  obtain ⟨y, ⟨hyS, hyU⟩, hyx⟩ := hne
  exact ⟨y, ⟨hyU, hyS⟩, hyx⟩

private theorem not_accPt_of_subsingleton {α : Type*} [TopologicalSpace α] [T1Space α]
    {S : Set α} (hS : S.Subsingleton) (x : α) : ¬ AccPt x (𝓟 S) := by
  rw [accPt_iff_nhds]
  push Not
  rcases hS.eq_empty_or_singleton with rfl | ⟨y, rfl⟩
  · exact ⟨univ, univ_mem, fun z hz => by simp at hz⟩
  · by_cases hxy : x = y
    · exact ⟨univ, univ_mem, fun z hz => by rw [show z = y from hz.2, hxy]⟩
    · refine ⟨{y}ᶜ, isClosed_singleton.isOpen_compl.mem_nhds hxy, fun z hz => False.elim (hz.1 hz.2)⟩

private theorem countable_of_isolated_points {α : Type*} [TopologicalSpace α]
    [SecondCountableTopology α] {S : Set α}
    (hiso : ∀ x ∈ S, ∃ U ∈ 𝓝 x, ∀ y ∈ S ∩ U, y = x) : S.Countable := by
  let ℬ := TopologicalSpace.countableBasis α
  have hsub : S ⊆ ⋃ (B ∈ {B ∈ ℬ | (S ∩ B).Subsingleton}), S ∩ B := by
    intro x hx
    obtain ⟨U, hU, huniq⟩ := hiso x hx
    obtain ⟨B, hBℬ, hxB, hBU⟩ := (TopologicalSpace.isBasis_countableBasis α).mem_nhds_iff.mp hU
    refine mem_iUnion₂.mpr ⟨B, ⟨hBℬ, ?_⟩, hx, hxB⟩
    intro y₁ hy₁ y₂ hy₂
    exact (huniq y₁ ⟨hy₁.1, hBU hy₁.2⟩).trans (huniq y₂ ⟨hy₂.1, hBU hy₂.2⟩).symm
  have hℬcnt : {B ∈ ℬ | (S ∩ B).Subsingleton}.Countable :=
    (TopologicalSpace.countable_countableBasis α).mono (fun _ hB => hB.1)
  exact (hℬcnt.biUnion (fun _ hB => hB.2.countable)).mono hsub

private theorem countable_zero_set_1d {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hconn : IsPreconnected U) (hf : DifferentiableOn ℂ f U)
    (hne : ∃ z ∈ U, f z ≠ 0) : {z ∈ U | f z = 0}.Countable := by
  have hana : AnalyticOnNhd ℂ f U := hf.analyticOnNhd hU
  refine countable_of_isolated_points fun z ⟨hzU, _⟩ => ?_
  have hfreq : ¬ ∃ᶠ w in 𝓝[≠] z, f w = 0 := by
    intro hfr
    have hall := hana.eqOn_zero_of_preconnected_of_frequently_eq_zero hconn hzU hfr
    obtain ⟨w, hwU, hwne⟩ := hne
    exact hwne (hall hwU)
  rw [Filter.not_frequently] at hfreq
  rw [eventually_nhdsWithin_iff] at hfreq
  refine ⟨{w | w ≠ z → f w ≠ 0}, hfreq, ?_⟩
  intro y ⟨⟨_, hy0⟩, hy⟩
  by_contra hyz
  exact hy hyz hy0

private theorem eqOn_zero_1d_of_uncountable {U : Set ℂ} {f : ℂ → ℂ} {T : Set ℂ}
    (hU : IsOpen U) (hconn : IsPreconnected U) (hf : DifferentiableOn ℂ f U)
    (hTU : T ⊆ U) (hT : ¬ T.Countable) (hzero : ∀ z ∈ T, f z = 0) :
    ∀ z ∈ U, f z = 0 := by
  obtain ⟨z₀, hz₀T, hacc⟩ := exists_accPt_of_uncountable hT
  have hfr : ∃ᶠ w in 𝓝[≠] z₀, f w = 0 := by
    rw [accPt_iff_frequently_nhdsNE] at hacc
    exact hacc.mono (fun w hw => hzero w hw)
  exact (hf.analyticOnNhd hU).eqOn_zero_of_preconnected_of_frequently_eq_zero hconn (hTU hz₀T) hfr

private theorem eqOn_zero_1d_of_accPt {U : Set ℂ} {f : ℂ → ℂ} {S : Set ℂ} {z₀ : ℂ}
    (hU : IsOpen U) (hconn : IsPreconnected U) (hf : DifferentiableOn ℂ f U)
    (hz₀ : z₀ ∈ U) (hacc : AccPt z₀ (𝓟 S)) (hzero : ∀ z ∈ S, f z = 0) :
    ∀ z ∈ U, f z = 0 := by
  rw [accPt_iff_frequently_nhdsNE] at hacc
  exact (hf.analyticOnNhd hU).eqOn_zero_of_preconnected_of_frequently_eq_zero
    hconn hz₀ (hacc.mono (fun w hw => hzero w hw))

/-! ### Section 2: MultiHolo (continuous + holomorphic along every complex line) -/

private def MultiHolo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : Set E) (f : E → ℂ) : Prop :=
  ContinuousOn f U ∧
  ∀ x ∈ U, ∀ v : E, DifferentiableAt ℂ (fun t : ℂ => f (x + t • v)) 0

section MultiHoloAPI

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

private theorem MultiHolo.of_contDiffOn {U : Set E} {f : E → ℂ}
    (hU : IsOpen U) (hf : ContDiffOn ℂ ω f U) : MultiHolo U f := by
  refine ⟨hf.continuousOn, fun x hx v => ?_⟩
  have h1 : HasFDerivAt f (fderiv ℂ f x) (x + (0 : ℂ) • v) := by
    simpa using (hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx) |>.hasFDerivAt
  have h2 : HasDerivAt (fun t : ℂ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x
  exact (h1.comp_hasDerivAt 0 h2).differentiableAt

private theorem MultiHolo.mono {U V : Set E} {f : E → ℂ}
    (hf : MultiHolo U f) (hVU : V ⊆ U) : MultiHolo V f :=
  ⟨hf.1.mono hVU, fun x hx v => hf.2 x (hVU hx) v⟩

private theorem MultiHolo.congr {U : Set E} {f g : E → ℂ}
    (hf : MultiHolo U f) (hU : IsOpen U) (hfg : EqOn f g U) : MultiHolo U g := by
  refine ⟨hf.1.congr hfg.symm, fun x hx v => ?_⟩
  refine (hf.2 x hx v).congr_of_eventuallyEq ?_
  have hc : Continuous (fun t : ℂ => x + t • v) := by fun_prop
  have hmem : (fun t : ℂ => x + t • v) ⁻¹' U ∈ 𝓝 (0 : ℂ) :=
    hc.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hx)
  filter_upwards [hmem] with t ht
  exact (hfg ht).symm

private theorem MultiHolo.of_local {U : Set E} {f : E → ℂ}
    (h : ∀ x ∈ U, ∃ V, IsOpen V ∧ x ∈ V ∧ MultiHolo V f) : MultiHolo U f := by
  refine ⟨fun x hx => ?_, fun x hx v => ?_⟩
  · obtain ⟨V, hVo, hxV, hVf⟩ := h x hx
    exact (hVf.1.continuousAt (hVo.mem_nhds hxV)).continuousWithinAt
  · obtain ⟨V, _, hxV, hVf⟩ := h x hx
    exact hVf.2 x hxV v

private theorem MultiHolo.const (U : Set E) (c : ℂ) : MultiHolo U (fun _ => c) :=
  ⟨continuousOn_const, fun _ _ _ => differentiableAt_const c⟩

private theorem MultiHolo.clm (U : Set E) (L : E →L[ℂ] ℂ) : MultiHolo U L :=
  ⟨L.continuous.continuousOn, fun x _ v => by
    have : (fun t : ℂ => L (x + t • v)) = fun t => L x + t * L v := by
      ext t; simp [map_add, map_smul, smul_eq_mul]
    rw [this]; fun_prop⟩

private theorem MultiHolo.add {U : Set E} {f g : E → ℂ}
    (hf : MultiHolo U f) (hg : MultiHolo U g) : MultiHolo U (fun x => f x + g x) :=
  ⟨hf.1.add hg.1, fun x hx v => (hf.2 x hx v).add (hg.2 x hx v)⟩

private theorem MultiHolo.sub {U : Set E} {f g : E → ℂ}
    (hf : MultiHolo U f) (hg : MultiHolo U g) : MultiHolo U (fun x => f x - g x) :=
  ⟨hf.1.sub hg.1, fun x hx v => (hf.2 x hx v).sub (hg.2 x hx v)⟩

private theorem MultiHolo.neg {U : Set E} {f : E → ℂ}
    (hf : MultiHolo U f) : MultiHolo U (fun x => -f x) :=
  ⟨hf.1.neg, fun x hx v => (hf.2 x hx v).neg⟩

private theorem MultiHolo.mul {U : Set E} {f g : E → ℂ}
    (hf : MultiHolo U f) (hg : MultiHolo U g) : MultiHolo U (fun x => f x * g x) :=
  ⟨hf.1.mul hg.1, fun x hx v => (hf.2 x hx v).mul (hg.2 x hx v)⟩

private theorem MultiHolo.pow {U : Set E} {f : E → ℂ}
    (hf : MultiHolo U f) (n : ℕ) : MultiHolo U (fun x => f x ^ n) :=
  ⟨hf.1.pow n, fun x hx v => (hf.2 x hx v).pow n⟩

private theorem MultiHolo.inv {U : Set E} {f : E → ℂ}
    (hf : MultiHolo U f) (hne : ∀ x ∈ U, f x ≠ 0) : MultiHolo U (fun x => (f x)⁻¹) :=
  ⟨hf.1.inv₀ hne, fun x hx v => (hf.2 x hx v).inv (by simpa using hne x hx)⟩

private theorem MultiHolo.div {U : Set E} {f g : E → ℂ}
    (hf : MultiHolo U f) (hg : MultiHolo U g) (hne : ∀ x ∈ U, g x ≠ 0) :
    MultiHolo U (fun x => f x / g x) :=
  ⟨hf.1.div hg.1 hne, fun x hx v => (hf.2 x hx v).div (hg.2 x hx v) (by simpa using hne x hx)⟩

private theorem MultiHolo.sum {ι : Type*} {s : Finset ι} {U : Set E} {f : ι → E → ℂ}
    (hf : ∀ i ∈ s, MultiHolo U (f i)) : MultiHolo U (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MultiHolo.const U 0
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    convert h1.add h2 using 1
    ext x; exact Finset.sum_insert ha

private theorem MultiHolo.prod {ι : Type*} {s : Finset ι} {U : Set E} {f : ι → E → ℂ}
    (hf : ∀ i ∈ s, MultiHolo U (f i)) : MultiHolo U (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MultiHolo.const U 1
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    convert h1.mul h2 using 1
    ext x; exact Finset.prod_insert ha

private theorem MultiHolo.det {n : ℕ} {U : Set E} {M : E → Matrix (Fin n) (Fin n) ℂ}
    (hM : ∀ i j, MultiHolo U (fun x => M x i j)) :
    MultiHolo U (fun x => (M x).det) := by
  have heq : (fun x => (M x).det) = fun x =>
      ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin n, M x (σ i) i := by
    ext x
    simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact MultiHolo.sum fun σ _ => (MultiHolo.const U _).mul (MultiHolo.prod fun i _ => hM (σ i) i)

private theorem MultiHolo.comp_affine {U : Set E} {V : Set F} {f : E → ℂ}
    (hf : MultiHolo U f) (a : E) (L : F →L[ℂ] E) (hmap : MapsTo (fun y => a + L y) V U) :
    MultiHolo V (fun y => f (a + L y)) := by
  refine ⟨hf.1.comp (continuous_const.add L.continuous).continuousOn hmap, fun y hy v => ?_⟩
  have h1 := hf.2 (a + L y) (hmap hy) (L v)
  have heq : (fun t : ℂ => f (a + L (y + t • v))) =
      fun t : ℂ => f ((a + L y) + t • L v) := by
    ext t; simp [map_add, map_smul, add_assoc]
  rw [heq]; exact h1

private theorem MultiHolo.differentiableAt_line {U : Set E} {f : E → ℂ}
    (hf : MultiHolo U f) {x v : E} {t : ℂ} (ht : x + t • v ∈ U) :
    DifferentiableAt ℂ (fun s : ℂ => f (x + s • v)) t := by
  have h1 := hf.2 (x + t • v) ht v
  have h2 : DifferentiableAt ℂ (fun s : ℂ => s - t) t := differentiableAt_id.sub_const t
  have hc := DifferentiableAt.comp (f := fun s : ℂ => s - t)
    (g := fun u : ℂ => f ((x + t • v) + u • v)) t (by simpa using h1) h2
  have heq : (fun s : ℂ => f ((x + t • v) + (s - t) • v)) =
      fun s : ℂ => f (x + s • v) := by
    ext s; congr 1; rw [add_assoc, ← add_smul]; simp
  exact heq ▸ hc

private theorem MultiHolo.differentiableOn_line {U : Set E} {f : E → ℂ}
    (hf : MultiHolo U f) {x v : E} {S : Set ℂ} (hS : ∀ t ∈ S, x + t • v ∈ U) :
    DifferentiableOn ℂ (fun s : ℂ => f (x + s • v)) S :=
  fun t ht => (hf.differentiableAt_line (hS t ht)).differentiableWithinAt

private theorem MultiHolo.circleIntegral_param [ProperSpace E] {W : Set E} {c : ℂ} {ρ : ℝ}
    {g : E → ℂ → ℂ}
    (hW : IsOpen W) (hρ : 0 < ρ)
    (hcont : ContinuousOn (Function.uncurry g) (W ×ˢ sphere c ρ))
    (hholo : ∀ z ∈ sphere c ρ, MultiHolo W (fun x => g x z)) :
    MultiHolo W (fun x => ∮ z in C(c, ρ), g x z) := by
  have hcircle_mem : ∀ θ : ℝ, circleMap c ρ θ ∈ sphere c ρ :=
    fun θ => circleMap_mem_sphere c hρ.le θ
  constructor
  · -- Continuity via dominated convergence on [0, 2π]
    intro x₀ hx₀
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hW x₀ hx₀
    have hcb : closedBall x₀ (δ / 2) ⊆ W :=
      (closedBall_subset_ball (by linarith)).trans hball
    have hcomp : IsCompact (closedBall x₀ (δ / 2) ×ˢ sphere c ρ) :=
      (isCompact_closedBall x₀ (δ / 2)).prod (isCompact_sphere c ρ)
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn (hcont.mono (prod_mono hcb Subset.rfl))
    have hc_at : ContinuousAt (fun x =>
        ∫ θ in (0 : ℝ)..(2 * π), deriv (circleMap c ρ) θ • g x (circleMap c ρ θ)) x₀ := by
      refine intervalIntegral.continuousAt_of_dominated_interval
        (bound := fun _ => ρ * max M 0) ?_ ?_ ?_ ?_
      · filter_upwards [closedBall_mem_nhds x₀ (by linarith : 0 < δ / 2)] with x hx
        have h1 : Continuous (fun θ : ℝ => deriv (circleMap c ρ) θ) := by
          simp only [deriv_circleMap]; fun_prop
        have h2 : Continuous (fun θ : ℝ => g x (circleMap c ρ θ)) :=
          hcont.comp_continuous (continuous_const.prodMk (continuous_circleMap c ρ))
            (fun θ => ⟨hcb hx, hcircle_mem θ⟩)
        exact (h1.smul h2).aestronglyMeasurable
      · filter_upwards [closedBall_mem_nhds x₀ (by linarith : 0 < δ / 2)] with x hx
        refine Eventually.of_forall fun θ _ => ?_
        rw [norm_smul, deriv_circleMap, norm_mul, norm_circleMap_zero, norm_I, mul_one,
          abs_of_pos hρ]
        have := hM (x, circleMap c ρ θ) ⟨hx, hcircle_mem θ⟩
        exact mul_le_mul_of_nonneg_left (this.trans (le_max_left M 0)) hρ.le
      · exact intervalIntegrable_const
      · refine Eventually.of_forall fun θ _ => ?_
        have h1 : ContinuousAt (fun x => g x (circleMap c ρ θ)) x₀ :=
          (hholo _ (hcircle_mem θ)).1.continuousAt (hW.mem_nhds hx₀)
        exact (continuousAt_const (y := deriv (circleMap c ρ) θ)).smul h1
    simpa [circleIntegral] using hc_at.continuousWithinAt
  · -- Holomorphicity along every complex line via dominated differentiation under the integral
    intro x₀ hx₀ v
    have hline_cont : Continuous (fun t : ℂ => x₀ + t • v) := by fun_prop
    have hpre : IsOpen ((fun t : ℂ => x₀ + t • v) ⁻¹' W) := hW.preimage hline_cont
    obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp hpre 0 (by simpa using hx₀)
    let δ : ℝ := ε / 4
    have hδ : 0 < δ := by positivity
    have h2δ : ∀ t ∈ closedBall (0 : ℂ) (2 * δ), x₀ + t • v ∈ W := fun t ht =>
      hεsub (mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp ht) (by dsimp [δ]; linarith)))
    have hcomp : IsCompact (closedBall (0 : ℂ) (2 * δ) ×ˢ sphere c ρ) :=
      (isCompact_closedBall (0 : ℂ) (2 * δ)).prod (isCompact_sphere c ρ)
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn
      ((hcont.comp (hline_cont.prodMap continuous_id).continuousOn
        (fun p hp => ⟨h2δ p.1 hp.1, hp.2⟩)))
    let M₀ : ℝ := max M 0
    have hM₀ : 0 ≤ M₀ := le_max_right M 0
    let F_int : ℂ → ℝ → ℂ := fun t θ =>
      deriv (circleMap c ρ) θ • g (x₀ + t • v) (circleMap c ρ θ)
    let F'_int : ℂ → ℝ → ℂ := fun t θ =>
      deriv (circleMap c ρ) θ • deriv (fun s : ℂ => g (x₀ + s • v) (circleMap c ρ θ)) t
    have hF_meas : ∀ᶠ t in 𝓝 (0 : ℂ),
        MeasureTheory.AEStronglyMeasurable (F_int t)
          (MeasureTheory.volume.restrict (uIoc (0 : ℝ) (2 * π))) := by
      filter_upwards [closedBall_mem_nhds (0 : ℂ) (by positivity : 0 < 2 * δ)] with t ht
      have h1 : Continuous (fun θ : ℝ => deriv (circleMap c ρ) θ) := by
        simp only [deriv_circleMap]; fun_prop
      have h2 : Continuous (fun θ : ℝ => g (x₀ + t • v) (circleMap c ρ θ)) :=
        hcont.comp_continuous (continuous_const.prodMk (continuous_circleMap c ρ))
          (fun θ => ⟨h2δ t ht, hcircle_mem θ⟩)
      exact (h1.smul h2).aestronglyMeasurable
    have hF_int : IntervalIntegrable (F_int 0) MeasureTheory.volume 0 (2 * π) := by
      have h1 : Continuous (fun θ : ℝ => deriv (circleMap c ρ) θ) := by
        simp only [deriv_circleMap]; fun_prop
      have h2 : Continuous (fun θ : ℝ => g (x₀ + (0 : ℂ) • v) (circleMap c ρ θ)) :=
        hcont.comp_continuous (continuous_const.prodMk (continuous_circleMap c ρ))
          (fun θ => ⟨by simpa using hx₀, hcircle_mem θ⟩)
      exact (h1.smul h2).intervalIntegrable 0 (2 * π)
    have hF'_meas : MeasureTheory.AEStronglyMeasurable (F'_int 0)
        (MeasureTheory.volume.restrict (uIoc (0 : ℝ) (2 * π))) := by
      classical
      let seq : ℕ → ℝ → ℂ := fun n θ =>
        if ((n + 1 : ℂ)⁻¹) ∈ closedBall (0 : ℂ) (2 * δ) then
          deriv (circleMap c ρ) θ •
            (((n + 1 : ℂ)) * (g (x₀ + ((n + 1 : ℂ)⁻¹) • v) (circleMap c ρ θ) -
              g x₀ (circleMap c ρ θ)))
        else 0
      have htend : Tendsto (fun n : ℕ => ((n + 1 : ℂ)⁻¹)) atTop (𝓝[≠] (0 : ℂ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n => inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)⟩
        have hr : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
        have hco := Complex.continuous_ofReal.continuousAt.tendsto.comp hr
        refine hco.congr fun n => ?_
        simp
      refine aestronglyMeasurable_of_tendsto_ae atTop (f := seq) (fun n => ?_) ?_
      · by_cases hn : ((n + 1 : ℂ)⁻¹) ∈ closedBall (0 : ℂ) (2 * δ)
        · have h1 : Continuous (fun θ : ℝ => deriv (circleMap c ρ) θ) := by
            simp only [deriv_circleMap]; fun_prop
          have h2 : Continuous (fun θ : ℝ => g (x₀ + ((n + 1 : ℂ)⁻¹) • v) (circleMap c ρ θ)) :=
            hcont.comp_continuous (continuous_const.prodMk (continuous_circleMap c ρ))
              (fun θ => ⟨h2δ _ hn, hcircle_mem θ⟩)
          have h3 : Continuous (fun θ : ℝ => g x₀ (circleMap c ρ θ)) :=
            hcont.comp_continuous (continuous_const.prodMk (continuous_circleMap c ρ))
              (fun θ => ⟨hx₀, hcircle_mem θ⟩)
          have hseq_eq : seq n = fun θ => deriv (circleMap c ρ) θ •
              (((n + 1 : ℂ)) * (g (x₀ + ((n + 1 : ℂ)⁻¹) • v) (circleMap c ρ θ) -
                g x₀ (circleMap c ρ θ))) := funext fun θ => if_pos hn
          rw [hseq_eq]
          exact (h1.smul (continuous_const.mul (h2.sub h3))).aestronglyMeasurable
        · have hseq_eq : seq n = fun _ => (0 : ℂ) := funext fun θ => if_neg hn
          rw [hseq_eq]
          exact continuous_const.aestronglyMeasurable
      · have hev_cb : ∀ᶠ n : ℕ in atTop, ((n + 1 : ℂ)⁻¹) ∈ closedBall (0 : ℂ) (2 * δ) :=
          (htend.mono_right nhdsWithin_le_nhds).eventually (closedBall_mem_nhds 0 (mul_pos two_pos hδ))
        refine Eventually.of_forall fun θ => ?_
        have hd : HasDerivAt (fun s : ℂ => g (x₀ + s • v) (circleMap c ρ θ))
            (deriv (fun s : ℂ => g (x₀ + s • v) (circleMap c ρ θ)) 0) 0 :=
          ((hholo _ (hcircle_mem θ)).differentiableAt_line (by simpa using hx₀)).hasDerivAt
        have hlim := (hd.tendsto_slope_zero.comp htend).const_smul (deriv (circleMap c ρ) θ)
        refine hlim.congr' ?_
        filter_upwards [hev_cb] with n hn
        simp only [seq, if_pos hn, zero_add, zero_smul, add_zero, smul_eq_mul]
        dsimp only [Function.comp_apply]
        rw [inv_inv]
    have h_deriv : ∀ᵐ θ ∂(MeasureTheory.volume.restrict (uIoc (0 : ℝ) (2 * π))),
        ∀ t ∈ ball (0 : ℂ) δ, HasDerivAt (fun s => F_int s θ) (F'_int t θ) t := by
      refine Eventually.of_forall fun θ t ht => ?_
      have htW : x₀ + t • v ∈ W := h2δ t (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall ht))
      exact (((hholo _ (hcircle_mem θ)).differentiableAt_line htW).hasDerivAt).const_smul
        (deriv (circleMap c ρ) θ)
    have h_bound : ∀ᵐ θ ∂(MeasureTheory.volume.restrict (uIoc (0 : ℝ) (2 * π))),
        ∀ t ∈ ball (0 : ℂ) δ, ‖F'_int t θ‖ ≤ ρ * (M₀ / δ) := by
      refine Eventually.of_forall fun θ t ht => ?_
      dsimp only [F'_int]
      rw [norm_smul, deriv_circleMap, norm_mul, norm_circleMap_zero, norm_I, mul_one,
        abs_of_pos hρ]
      refine mul_le_mul_of_nonneg_left ?_ hρ.le
      have hsub : closedBall t δ ⊆ closedBall (0 : ℂ) (2 * δ) := fun s hs => by
        rw [mem_closedBall, dist_zero_right]
        calc ‖s‖ = ‖(s - t) + t‖ := by ring_nf
          _ ≤ ‖s - t‖ + ‖t‖ := norm_add_le _ _
          _ ≤ δ + δ := add_le_add (by simpa [dist_eq_norm] using mem_closedBall.mp hs)
              (le_of_lt (by simpa [dist_zero_right] using mem_ball.mp ht))
          _ = 2 * δ := by ring
      have hdiff_cl : DiffContOnCl ℂ (fun s : ℂ => g (x₀ + s • v) (circleMap c ρ θ)) (ball t δ) :=
        ((hholo _ (hcircle_mem θ)).differentiableOn_line
          (fun s hs => h2δ s (hsub (closure_ball_subset_closedBall hs)))).diffContOnCl
      exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ hdiff_cl fun s hs =>
        (hM (s, circleMap c ρ θ) ⟨hsub (sphere_subset_closedBall hs), hcircle_mem θ⟩).trans
          (le_max_left M 0)
    have h_bound' : ∀ᵐ θ, θ ∈ uIoc (0 : ℝ) (2 * π) → ∀ t ∈ ball (0 : ℂ) δ, ‖F'_int t θ‖ ≤ ρ * (M₀ / δ) :=
      (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mp h_bound
    have h_deriv' : ∀ᵐ θ, θ ∈ uIoc (0 : ℝ) (2 * π) → ∀ t ∈ ball (0 : ℂ) δ, HasDerivAt (fun s => F_int s θ) (F'_int t θ) t :=
      (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mp h_deriv
    have hd := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (ball_mem_nhds (0 : ℂ) hδ) hF_meas hF_int hF'_meas h_bound' intervalIntegrable_const h_deriv').2
    simpa [circleIntegral, F_int] using hd.differentiableAt

private theorem cauchy_coeff_eq_circleIntegral {U : Set ℂ} {h : ℂ → ℂ} {c : ℂ} {ρ : ℝ}
    (_hU : IsOpen U) (hρ : 0 < ρ) (hcb : closedBall c ρ ⊆ U)
    (hh : DifferentiableOn ℂ h U) (k : ℕ) :
    (2 * π * I)⁻¹ * (∮ z in C(c, ρ), h z / (z - c) ^ (k + 1)) =
      (k.factorial : ℂ)⁻¹ * iteratedDeriv k h c := by
  have hdc : DiffContOnCl ℂ h (ball c ρ) :=
    (hh.mono (closure_ball_subset_closedBall.trans hcb)).diffContOnCl
  have hci := hdc.circleIntegral_one_div_sub_center_pow_smul hρ k
  have heq : (∮ z in C(c, ρ), (1 / (z - c) ^ (k + 1)) • h z) =
      ∮ z in C(c, ρ), h z / (z - c) ^ (k + 1) := by
    refine circleIntegral.integral_congr hρ.le fun z _ => ?_
    simp [div_eq_inv_mul]
  rw [heq] at hci
  rw [hci, smul_eq_mul, div_eq_mul_inv]
  field_simp [two_pi_I_ne_zero]

private theorem MultiHolo.deriv_dir [ProperSpace E] {U : Set E} {f : E → ℂ}
    (hU : IsOpen U) (hf : MultiHolo U f) (v : E) :
    MultiHolo U (fun x => deriv (fun t : ℂ => f (x + t • v)) 0) := by
  refine MultiHolo.of_local fun x₀ hx₀ => ?_
  have hcont_add : Continuous (fun p : E × ℂ => p.1 + p.2 • v) := by fun_prop
  obtain ⟨W, V, hWo, hVo, hx₀W, h0V, hsub⟩ :=
    isOpen_prod_iff.mp (hU.preimage hcont_add) x₀ 0 (by simpa using hx₀)
  obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.mp hVo 0 h0V
  let ρ : ℝ := r / 2
  have hρ : 0 < ρ := by positivity
  have hcb_sub : ∀ x ∈ W, ∀ z ∈ closedBall (0 : ℂ) ρ, x + z • v ∈ U := fun x hx z hz => by
    have hρr : ρ < r := by change r / 2 < r; linarith
    have hz' : z ∈ ball (0 : ℂ) r := mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hz) hρr)
    exact hsub (show (x, z) ∈ W ×ˢ V from ⟨hx, hrb hz'⟩)
  have hparam : MultiHolo W (fun x => (2 * π * I)⁻¹ * ∮ z in C(0, ρ), f (x + z • v) / z ^ 2) := by
    refine (MultiHolo.const W _).mul (MultiHolo.circleIntegral_param hWo hρ ?_ ?_)
    · refine (hf.1.comp hcont_add.continuousOn (fun p hp =>
        hcb_sub p.1 hp.1 p.2 (sphere_subset_closedBall hp.2))).div
        (continuous_snd.pow 2).continuousOn fun p hp => ?_
      have hne : p.2 ≠ 0 := by
        intro he
        have hn : ‖p.2‖ = ρ := by simpa [mem_sphere_zero_iff_norm] using hp.2
        rw [he, norm_zero] at hn; linarith
      exact pow_ne_zero 2 hne
    · intro z hz
      have hz0 : z ≠ 0 := by
        intro he; rw [he, mem_sphere_zero_iff_norm, norm_zero] at hz; linarith
      have h1 : MultiHolo W (fun x => f (x + z • v)) :=
        (hf.comp_affine (z • v) (ContinuousLinearMap.id ℂ E) (V := W) (fun x hx => by
          change z • v + x ∈ U
          rw [add_comm]; exact hcb_sub x hx z (sphere_subset_closedBall hz))).congr hWo
          (fun x _ => by simp [add_comm])
      exact h1.div (MultiHolo.const W (z ^ 2)) (fun _ _ => pow_ne_zero 2 hz0)
  refine ⟨W, hWo, hx₀W, hparam.congr hWo fun x hx => ?_⟩
  have hdd : DifferentiableOn ℂ (fun t : ℂ => f (x + t • v)) (ball (0 : ℂ) r) :=
    hf.differentiableOn_line (fun t ht => hsub (show (x, t) ∈ W ×ˢ V from ⟨hx, hrb ht⟩))
  have hcb : closedBall (0 : ℂ) ρ ⊆ ball (0 : ℂ) r := closedBall_subset_ball (by
    change r / 2 < r; linarith)
  have hci := cauchy_coeff_eq_circleIntegral isOpen_ball hρ hcb hdd 1
  simpa using hci

private theorem circleIntegrable_finsetSum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    {c : ℂ} {ρ : ℝ} (hf : ∀ i ∈ s, CircleIntegrable (f i) c ρ) :
    CircleIntegrable (fun z => ∑ i ∈ s, f i z) c ρ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [CircleIntegrable, IntervalIntegrable]
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hadd : CircleIntegrable (fun z => f a z + ∑ i ∈ s, f i z) c ρ := h1.add h2
    simpa only [Finset.sum_insert ha] using hadd

private theorem circleIntegral_finsetSum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    {c : ℂ} {ρ : ℝ} (hf : ∀ i ∈ s, CircleIntegrable (f i) c ρ) :
    (∮ z in C(c, ρ), ∑ i ∈ s, f i z) = ∑ i ∈ s, ∮ z in C(c, ρ), f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [circleIntegral]
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 : ∀ i ∈ s, CircleIntegrable (f i) c ρ := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_ci : CircleIntegrable (fun z => ∑ i ∈ s, f i z) c ρ := circleIntegrable_finsetSum s f h2
    simp_rw [Finset.sum_insert ha]
    rw [circleIntegral.integral_add h1 hsum_ci, ih h2]

private theorem MultiHolo.factor_first_var [ProperSpace E] {Ω : Set E} {r : ℝ} {H : ℂ × E → ℂ}
    (hΩ : IsOpen Ω) (hr : 0 < r) (hH : MultiHolo (ball (0 : ℂ) r ×ˢ Ω) H)
    (hne : ∃ u ∈ ball (0 : ℂ) r, ∃ x ∈ Ω, H (u, x) ≠ 0) :
    ∃ (m : ℕ) (H' : ℂ × E → ℂ),
      MultiHolo (ball (0 : ℂ) r ×ˢ Ω) H' ∧
      (∀ u ∈ ball (0 : ℂ) r, ∀ x ∈ Ω, H (u, x) = u ^ m * H' (u, x)) ∧
      ∃ x ∈ Ω, H' (0, x) ≠ 0 := by
  let coeff : ℕ → E → ℂ := fun k x => (k.factorial : ℂ)⁻¹ * iteratedDeriv k (fun u => H (u, x)) 0
  have hex : ∃ k : ℕ, ∃ x ∈ Ω, coeff k x ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨u₀, hu₀, x₀, hx₀, hne₀⟩ := hne
    have hdiff : DifferentiableOn ℂ (fun u => H (u, x₀)) (ball (0 : ℂ) r) := by
      have h1 := hH.differentiableOn_line (x := ((0 : ℂ), x₀)) (v := ((1 : ℂ), (0 : E))) (S := ball (0 : ℂ) r)
        (fun t ht => by simp only [Prod.mk_add_mk, zero_add, Prod.smul_mk, smul_eq_mul, mul_one,
          smul_zero, add_zero]; exact ⟨ht, hx₀⟩)
      simpa using h1
    have hana : AnalyticAt ℂ (fun u => H (u, x₀)) 0 :=
      (hdiff.analyticOnNhd isOpen_ball) 0 (mem_ball_self hr)
    obtain ⟨p, rp, hp⟩ := hana
    have hp0 : p = 0 := by
      refine FormalMultilinearSeries.ext fun k => ContinuousMultilinearMap.ext fun v => ?_
      have hk := hp.factorial_smul 1 k
      rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul] at hk
      have hc0 := hall k x₀ hx₀
      simp only [coeff, mul_eq_zero, inv_eq_zero] at hc0
      have hiter0 : iteratedDeriv k (fun u => H (u, x₀)) 0 = 0 :=
        hc0.resolve_left (by exact_mod_cast Nat.factorial_ne_zero k)
      rw [hiter0, ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_zero] at hk
      have hp1 : p k (fun _ => 1) = 0 := hk.resolve_left (by exact_mod_cast Nat.factorial_ne_zero k)
      have hv : v = fun i => v i • (1 : ℂ) := by ext i; simp
      rw [hv, (p k).map_smul_univ, hp1, smul_zero]; rfl
    have hev : ∀ᶠ u in 𝓝 (0 : ℂ), H (u, x₀) = 0 :=
      (show HasFPowerSeriesAt (fun u => H (u, x₀)) p 0 from ⟨rp, hp⟩).locally_zero_iff.mpr hp0
    have hfr : ∃ᶠ u in 𝓝[≠] (0 : ℂ), H (u, x₀) = 0 :=
      (hev.filter_mono nhdsWithin_le_nhds).frequently
    exact hne₀ ((hdiff.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self hr) hfr hu₀)
  classical
  let m := Nat.find hex
  have hm_spec : ∃ x ∈ Ω, coeff m x ≠ 0 := Nat.find_spec hex
  have hm_min : ∀ k < m, ∀ x ∈ Ω, coeff k x = 0 := fun k hk x hx => by
    by_contra hne_k; exact Nat.find_min hex hk ⟨x, hx, hne_k⟩
  let H' : ℂ × E → ℂ := fun p => if p.1 = 0 then coeff m p.2 else H p / p.1 ^ m
  refine ⟨m, H', ?_, ?_, ?_⟩
  · -- Show MultiHolo (ball 0 r ×ˢ Ω) H' locally
    refine MultiHolo.of_local fun ⟨u₀, x₀⟩ ⟨hu₀, hx₀⟩ => ?_
    by_cases hu : u₀ = 0
    · subst hu
      let ρ : ℝ := r / 2
      have hρ : 0 < ρ := by positivity
      have hcb : closedBall (0 : ℂ) ρ ⊆ ball (0 : ℂ) r := closedBall_subset_ball (by dsimp [ρ]; linarith)
      let G : (ℂ × E) → ℂ → ℂ := fun p ζ => H (ζ, p.2) / (ζ ^ m * (ζ - p.1))
      have hparam : MultiHolo (ball (0 : ℂ) ρ ×ˢ Ω) (fun p => (2 * π * I)⁻¹ * ∮ ζ in C(0, ρ), G p ζ) := by
        refine (MultiHolo.const _ _).mul
          (MultiHolo.circleIntegral_param (isOpen_ball.prod hΩ) hρ ?_ ?_)
        · have hnum : ContinuousOn (fun q : (ℂ × E) × ℂ => H (q.2, q.1.2))
              ((ball (0 : ℂ) ρ ×ˢ Ω) ×ˢ sphere 0 ρ) :=
            hH.1.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)).continuousOn
              (fun q hq => ⟨hcb (sphere_subset_closedBall hq.2), hq.1.2⟩)
          have hden : ContinuousOn (fun q : (ℂ × E) × ℂ => q.2 ^ m * (q.2 - q.1.1))
              ((ball (0 : ℂ) ρ ×ˢ Ω) ×ˢ sphere 0 ρ) :=
            ((continuous_snd.pow m).mul (continuous_snd.sub (continuous_fst.comp continuous_fst))).continuousOn
          refine hnum.div hden fun q hq => mul_ne_zero ?_ ?_
          · exact pow_ne_zero m (by
              intro he
              have hmem := hq.2; rw [he, mem_sphere_zero_iff_norm, norm_zero] at hmem; linarith)
          · apply sub_ne_zero.mpr
            intro he
            have h1 : ‖q.2‖ = ρ := by simpa [mem_sphere_zero_iff_norm] using hq.2
            have h2 : ‖q.1.1‖ < ρ := by simpa [mem_ball_zero_iff] using hq.1.1
            rw [he] at h1; linarith
        · intro ζ hζ
          have hζnorm : ‖ζ‖ = ρ := by simpa [mem_sphere_zero_iff_norm] using hζ
          have hζ0 : ζ ≠ 0 := by intro he; rw [he, norm_zero] at hζnorm; linarith
          have hnum : MultiHolo (ball (0 : ℂ) ρ ×ˢ Ω) (fun p => H (ζ, p.2)) := by
            have h1 := hH.comp_affine (ζ, (0 : E))
              ((ContinuousLinearMap.inr ℂ ℂ E).comp (ContinuousLinearMap.snd ℂ ℂ E))
              (U := ball (0 : ℂ) r ×ˢ Ω) (V := ball (0 : ℂ) ρ ×ˢ Ω)
              (fun p hp => by
                change ((ζ, (0 : E)) + ((0 : ℂ), p.2)) ∈ ball (0 : ℂ) r ×ˢ Ω
                simp only [Prod.mk_add_mk, add_zero, zero_add]
                exact ⟨hcb (sphere_subset_closedBall hζ), hp.2⟩)
            simpa using h1
          have hden : MultiHolo (ball (0 : ℂ) ρ ×ˢ Ω) (fun p => ζ ^ m * (ζ - p.1)) :=
            (MultiHolo.const _ (ζ ^ m)).mul
              ((MultiHolo.const _ ζ).sub (MultiHolo.clm _ (ContinuousLinearMap.fst ℂ ℂ E)))
          refine hnum.div hden fun p hp => mul_ne_zero (pow_ne_zero m hζ0) ?_
          apply sub_ne_zero.mpr; intro he
          have h2 : ‖p.1‖ < ρ := by simpa [mem_ball_zero_iff] using hp.1
          rw [he] at hζnorm; linarith
      refine ⟨ball (0 : ℂ) ρ ×ˢ Ω, isOpen_ball.prod hΩ, ⟨mem_ball_self hρ, hx₀⟩,
        hparam.congr (isOpen_ball.prod hΩ) fun ⟨u, x⟩ ⟨huρ, hx⟩ => ?_⟩
      have hdiff_x : DifferentiableOn ℂ (fun ζ => H (ζ, x)) (ball (0 : ℂ) r) := by
        have h1 := hH.differentiableOn_line (x := ((0 : ℂ), x)) (v := ((1 : ℂ), (0 : E))) (S := ball (0 : ℂ) r)
          (fun t ht => by
            simp only [Prod.mk_add_mk, zero_add, Prod.smul_mk, smul_eq_mul, mul_one,
              smul_zero, add_zero]
            exact ⟨ht, hx⟩)
        simpa using h1
      by_cases hu0 : u = 0
      · subst hu0
        have hc := cauchy_coeff_eq_circleIntegral isOpen_ball hρ hcb hdiff_x m
        have heq_int : (∮ ζ in C(0, ρ), G (0, x) ζ) =
            ∮ ζ in C(0, ρ), H (ζ, x) / (ζ - 0) ^ (m + 1) := by
          refine circleIntegral.integral_congr hρ.le fun ζ _ => ?_
          simp [G, pow_succ]
        dsimp only [H']
        simp only [↓reduceIte]
        rw [heq_int, hc]
      · -- u != 0: fraction decomp u^m / (ζ^m (ζ - u)) = 1/(ζ - u) - sum_{k < m} u^k / ζ^{k+1}
        have hpf : ∀ ζ ∈ sphere (0 : ℂ) ρ,
            u ^ m * G (u, x) ζ =
              (ζ - u)⁻¹ * H (ζ, x) - ∑ k ∈ Finset.range m, u ^ k * (H (ζ, x) / ζ ^ (k + 1)) := by
          intro ζ hζ
          have hζnorm : ‖ζ‖ = ρ := by simpa [mem_sphere_zero_iff_norm] using hζ
          have hζ0 : ζ ≠ 0 := by intro he; rw [he, norm_zero] at hζnorm; linarith
          have hζu : ζ - u ≠ 0 := sub_ne_zero.mpr fun he => by
            have h2 : ‖u‖ < ρ := by simpa [mem_ball_zero_iff] using huρ
            rw [he] at hζnorm; linarith
          have hgeom : (ζ - u) * ∑ k ∈ Finset.range m, u ^ k * ζ ^ (m - 1 - k) = ζ ^ m - u ^ m := by
            clear hζ hζnorm hζ0 hζu hparam hdiff_x
            induction m with
            | zero => simp
            | succ n ih =>
              rw [Finset.sum_range_succ, mul_add]
              have hterm : ∑ k ∈ Finset.range n, u ^ k * ζ ^ (n + 1 - 1 - k) =
                  ζ * ∑ k ∈ Finset.range n, u ^ k * ζ ^ (n - 1 - k) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k hk => ?_
                have hkn : k < n := Finset.mem_range.mp hk
                have : n + 1 - 1 - k = (n - 1 - k) + 1 := by omega
                rw [this, pow_succ]; ring
              rw [hterm]
              calc (ζ - u) * (ζ * ∑ k ∈ Finset.range n, u ^ k * ζ ^ (n - 1 - k)) +
                    (ζ - u) * (u ^ n * ζ ^ (n + 1 - 1 - n))
                  = ζ * ((ζ - u) * ∑ k ∈ Finset.range n, u ^ k * ζ ^ (n - 1 - k)) +
                    (ζ - u) * u ^ n := by simp; ring
                _ = ζ * (ζ ^ n - u ^ n) + (ζ - u) * u ^ n := by rw [ih]
                _ = ζ ^ (n + 1) - u ^ (n + 1) := by ring
          have hsum_eq : ∑ k ∈ Finset.range m, u ^ k * (H (ζ, x) / ζ ^ (k + 1)) =
              (H (ζ, x) / ζ ^ m) * ∑ k ∈ Finset.range m, u ^ k * ζ ^ (m - 1 - k) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hkm : k < m := Finset.mem_range.mp hk
            have hexp : m = (k + 1) + (m - 1 - k) := by omega
            have hpow_z : ζ ^ m = ζ ^ (k + 1) * ζ ^ (m - 1 - k) := by conv_lhs => rw [hexp, pow_add]
            field_simp [hζ0]
            rw [hpow_z]; ring
          rw [hsum_eq]
          dsimp only [G]
          field_simp [hζ0, hζu]
          linear_combination H (ζ, x) * hgeom
        have hcont_s : ContinuousOn (fun ζ => H (ζ, x)) (sphere (0 : ℂ) ρ) :=
          hdiff_x.continuousOn.mono (sphere_subset_closedBall.trans hcb)
        have hint_sub : CircleIntegrable (fun ζ => (ζ - u)⁻¹ * H (ζ, x)) 0 ρ :=
          (((continuous_id.sub continuous_const).continuousOn.inv₀ (fun ζ hζ =>
            sub_ne_zero.mpr fun he => by
              have h1 : ‖ζ‖ = ρ := by simpa [mem_sphere_zero_iff_norm] using hζ
              have h2 : ‖u‖ < ρ := by simpa [mem_ball_zero_iff] using huρ
              dsimp at he; rw [he] at h1; linarith)).mul hcont_s).circleIntegrable hρ.le
        have hint_k : ∀ k ∈ Finset.range m,
            CircleIntegrable (fun ζ => u ^ k * (H (ζ, x) / ζ ^ (k + 1))) 0 ρ := fun k _ =>
          (continuousOn_const.mul (hcont_s.div (continuous_id.pow (k + 1)).continuousOn
            (fun ζ hζ => pow_ne_zero (k + 1) (by
              intro he; dsimp at he; rw [he, mem_sphere_zero_iff_norm, norm_zero] at hζ; linarith)))).circleIntegrable hρ.le
        have hmul_int : u ^ m * ((2 * π * I)⁻¹ * ∮ ζ in C(0, ρ), G (u, x) ζ) = H (u, x) := by
          rw [mul_left_comm, ← circleIntegral.integral_const_mul]
          rw [circleIntegral.integral_congr hρ.le hpf]
          have hfin_int : (∮ ζ in C(0, ρ), ∑ k ∈ Finset.range m, u ^ k * (H (ζ, x) / ζ ^ (k + 1))) =
              ∑ k ∈ Finset.range m, ∮ ζ in C(0, ρ), u ^ k * (H (ζ, x) / ζ ^ (k + 1)) :=
            circleIntegral_finsetSum (Finset.range m) _ hint_k
          have hci_sum : CircleIntegrable (fun ζ => ∑ k ∈ Finset.range m, u ^ k * (H (ζ, x) / ζ ^ (k + 1))) 0 ρ :=
            circleIntegrable_finsetSum (Finset.range m) _ hint_k
          rw [circleIntegral.integral_sub hint_sub hci_sum, hfin_int]
          have hsum0 : ∑ k ∈ Finset.range m, (∮ ζ in C(0, ρ), u ^ k * (H (ζ, x) / ζ ^ (k + 1))) = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            rw [circleIntegral.integral_const_mul]
            have hc := cauchy_coeff_eq_circleIntegral isOpen_ball hρ hcb hdiff_x k
            have hc0 := hm_min k (Finset.mem_range.mp hk) x hx
            change (k.factorial : ℂ)⁻¹ * iteratedDeriv k (fun u => H (u, x)) 0 = 0 at hc0
            rw [← hc] at hc0
            have hiz : ∮ ζ in C(0, ρ), H (ζ, x) / ζ ^ (k + 1) = 0 := by
              have hmul := congr_arg ((2 * π * I) * ·) hc0
              simp only [mul_zero, ← mul_assoc, mul_inv_cancel₀ two_pi_I_ne_zero, one_mul, sub_zero] at hmul
              exact hmul
            rw [hiz, mul_zero]
          rw [hsum0, sub_zero]
          have hdc : DiffContOnCl ℂ (fun ζ => H (ζ, x)) (ball (0 : ℂ) ρ) :=
            (hdiff_x.mono (closure_ball_subset_closedBall.trans hcb)).diffContOnCl
          have hcif := hdc.two_pi_i_inv_smul_circleIntegral_sub_inv_smul huρ
          simpa [smul_eq_mul] using hcif
        dsimp only [H']
        simp only [hu0, ↓reduceIte]
        exact eq_div_of_mul_eq (pow_ne_zero m hu0) (by rw [mul_comm]; exact hmul_int)
    · -- u₀ != 0
      let V := (ball (0 : ℂ) r \ {0}) ×ˢ Ω
      have hVo : IsOpen V := (isOpen_ball.sdiff isClosed_singleton).prod hΩ
      have hV_holo : MultiHolo V (fun p => H p / p.1 ^ m) :=
        (hH.mono (prod_mono sdiff_subset Subset.rfl)).div
          ((MultiHolo.clm V (ContinuousLinearMap.fst ℂ ℂ E)).pow m)
          (fun p hp => pow_ne_zero m hp.1.2)
      exact ⟨V, hVo, ⟨⟨hu₀, hu⟩, hx₀⟩, hV_holo.congr hVo fun p hp => by
        dsimp only [H']
        rw [if_neg (by simpa using hp.1.2)]⟩
  · -- Factorization identity
    intro u _ x hx
    dsimp only [H']
    split_ifs with hu
    · subst hu
      cases hm : m with
      | zero => simp [coeff]
      | succ n =>
        have hc0 := hm_min 0 (hm ▸ Nat.zero_lt_succ n) x hx
        simp only [coeff, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
          iteratedDeriv_zero] at hc0
        simp [pow_succ, hc0]
    · exact (mul_div_cancel₀ _ (pow_ne_zero m hu)).symm
  · obtain ⟨x, hx, hne'⟩ := hm_spec
    exact ⟨x, hx, by simpa [H'] using hne'⟩

end MultiHoloAPI

/-! ### Section 3: 1D Argument principle and Newton identities -/

private theorem exists_factor_zeros_closedBall {U : Set ℂ} {h : ℂ → ℂ} {c : ℂ} {ρ : ℝ}
    (hU : IsOpen U) (hρ : 0 < ρ) (hcb : closedBall c ρ ⊆ U)
    (hh : DifferentiableOn ℂ h U) (hsph : ∀ z ∈ sphere c ρ, h z ≠ 0) :
    ∃ (Z : Finset ℂ) (μ : ℂ → ℕ) (V : Set ℂ) (q : ℂ → ℂ),
      IsOpen V ∧ closedBall c ρ ⊆ V ∧ V ⊆ U ∧
      (∀ w ∈ Z, w ∈ ball c ρ ∧ 0 < μ w) ∧
      (∀ w ∈ ball c ρ, h w = 0 ↔ w ∈ Z) ∧
      DifferentiableOn ℂ q V ∧
      (∀ w ∈ closedBall c ρ, q w ≠ 0) ∧
      (∀ w ∈ V, h w = q w * ∏ z ∈ Z, (w - z) ^ μ z) := by
  obtain ⟨δ, hδ, hδsub⟩ := (isCompact_closedBall c ρ).exists_thickening_subset_open hU hcb
  let V := ball c (ρ + δ)
  have hVo : IsOpen V := isOpen_ball
  have hVconn : IsPreconnected V := (convex_ball c (ρ + δ)).isPreconnected
  have hcbV : closedBall c ρ ⊆ V := closedBall_subset_ball (by linarith)
  have hV_mem_U : V ⊆ U := fun z hz => by
    apply hδsub
    rw [mem_thickening_iff]
    by_cases hzc : dist z c ≤ ρ
    · exact ⟨z, mem_closedBall.mpr hzc, by simpa using hδ⟩
    · push Not at hzc
      let t : ℝ := ρ / dist z c
      let w : ℂ := c + (t : ℂ) * (z - c)
      refine ⟨w, ?_, ?_⟩
      · rw [mem_closedBall, dist_eq_norm]
        simp only [w, add_sub_cancel_left, norm_mul, norm_real, Real.norm_eq_abs, ← dist_eq_norm]
        rw [abs_of_pos (div_pos hρ (by linarith : 0 < dist z c))]
        rw [div_mul_cancel₀ _ (by linarith : dist z c ≠ 0)]
      · rw [dist_eq_norm]
        have heq : z - w = ((1 - t : ℝ) : ℂ) * (z - c) := by
          simp only [w, ofReal_sub, ofReal_one]; ring
        rw [heq, norm_mul, norm_real, Real.norm_eq_abs, ← dist_eq_norm]
        have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one (by linarith)).mpr hzc.le)
        rw [abs_of_nonneg h1t, sub_mul, one_mul, div_mul_cancel₀ _ (by linarith)]
        linarith [mem_ball.mp hz]
  have hhV : DifferentiableOn ℂ h V := hh.mono hV_mem_U
  have hne_V : ∃ z ∈ V, h z ≠ 0 :=
    ⟨c + (ρ : ℂ), hcbV (by simp [mem_closedBall, dist_eq_norm, abs_of_pos hρ]),
      hsph _ (by simp [abs_of_pos hρ])⟩
  have hZ_fin : ({w ∈ closedBall c ρ | h w = 0}).Finite := by
    have hcl : IsClosed {w ∈ closedBall c ρ | h w = 0} :=
      (hh.continuousOn.mono hcb).preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton
    exact ((isCompact_closedBall c ρ).of_isClosed_subset hcl (fun _ hw => hw.1)).finite
      (isDiscrete_iff_forall_mem_exists_isOpen.mpr fun w ⟨hwcb, _⟩ => by
        have hana : AnalyticOnNhd ℂ h V := hhV.analyticOnNhd hVo
        have hfr : ¬ ∃ᶠ y in 𝓝[≠] w, h y = 0 := fun hf => by
          have hz := hana.eqOn_zero_of_preconnected_of_frequently_eq_zero hVconn (hcbV hwcb) hf
          obtain ⟨z₀, hz₀V, hz₀ne⟩ := hne_V
          exact hz₀ne (hz hz₀V)
        rw [Filter.not_frequently, eventually_nhdsWithin_iff] at hfr
        obtain ⟨O, hOsub, hOo, hwO⟩ := _root_.mem_nhds_iff.mp hfr
        refine ⟨O, hOo, ?_⟩
        ext y; simp only [mem_inter_iff, mem_singleton_iff]
        constructor
        · rintro ⟨hyO, _, hy0⟩; by_contra hyw; exact hOsub hyO hyw hy0
        · rintro rfl; exact ⟨hwO, hwcb, by assumption⟩)
  classical
  let Z : Finset ℂ := hZ_fin.toFinset
  have hZ_mem : ∀ w, w ∈ Z ↔ w ∈ closedBall c ρ ∧ h w = 0 := fun w => hZ_fin.mem_toFinset
  have hZ_ball : ∀ w ∈ Z, w ∈ ball c ρ := fun w hw => by
    obtain ⟨hwcb, hw0⟩ := (hZ_mem w).mp hw
    rcases lt_or_eq_of_le (mem_closedBall.mp hwcb) with hlt | heq
    · exact mem_ball.mpr hlt
    · exact absurd hw0 (hsph w (mem_sphere.mpr heq))
  have hdiv : ∀ (S : Finset ℂ) (g : ℂ → ℂ),
      DifferentiableOn ℂ g V →
      (∀ z ∈ S, z ∈ ball c ρ) →
      (∀ w ∈ closedBall c ρ, g w = 0 ↔ w ∈ S) →
      ∃ (μ : ℂ → ℕ) (q : ℂ → ℂ),
        (∀ z ∈ S, 0 < μ z) ∧ DifferentiableOn ℂ q V ∧
        (∀ w ∈ closedBall c ρ, q w ≠ 0) ∧
        (∀ w ∈ V, g w = q w * ∏ z ∈ S, (w - z) ^ μ z) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro g hg _ hiff
      refine ⟨fun _ => 0, g, by simp, hg, fun w hwcb hw0 => ?_, fun w _ => by simp⟩
      exact absurd ((hiff w hwcb).mp hw0) (Finset.notMem_empty w)
    | @insert a S ha ih =>
      intro g hg hS hiff
      have ha_ball : a ∈ ball c ρ := hS a (Finset.mem_insert_self a S)
      have ha_V : a ∈ V := hcbV (ball_subset_closedBall ha_ball)
      have ha0 : g a = 0 := (hiff a (ball_subset_closedBall ha_ball)).mpr (Finset.mem_insert_self a S)
      have hne_g : ∃ w ∈ V, g w ≠ 0 := by
        refine ⟨c + (ρ : ℂ), hcbV (by simp [mem_closedBall, dist_eq_norm, abs_of_pos hρ]), ?_⟩
        intro h0
        have hmem := (hiff _ (by simp [mem_closedBall, dist_eq_norm, abs_of_pos hρ])).mp h0
        have hlt := mem_ball.mp (hS _ hmem)
        simp [dist_eq_norm, abs_of_pos hρ] at hlt
      obtain ⟨p, hp⟩ := (hg.analyticOnNhd hVo) a ha_V
      have hpne : p ≠ 0 := by
        intro hp0
        have hev : ∀ᶠ y in 𝓝[≠] a, g y = 0 :=
          (hp.locally_zero_iff.mpr hp0).filter_mono nhdsWithin_le_nhds
        have hzero := (hg.analyticOnNhd hVo).eqOn_zero_of_preconnected_of_frequently_eq_zero hVconn ha_V hev.frequently
        obtain ⟨w, hwV, hwne⟩ := hne_g
        exact hwne (hzero hwV)
      let k := p.order
      let g₁ : ℂ → ℂ := (fun f => dslope f a)^[k] g
      have hg₁_eq : ∀ w : ℂ, g w = (w - a) ^ k * g₁ w := fun w =>
        hp.eq_pow_order_mul_iterate_dslope w
      have hg₁_ne_a : g₁ a ≠ 0 := hp.iterate_dslope_fslope_ne_zero hpne
      have hk_pos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt h0)
        have := hg₁_eq a
        simp [hk0] at this
        exact hg₁_ne_a (this.symm.trans ha0)
      have hg₁_diff : DifferentiableOn ℂ g₁ V := by
        intro w hw
        by_cases hwa : w = a
        · subst hwa
          exact (hp.has_fpower_series_iterate_dslope_fslope k).analyticAt.differentiableAt.differentiableWithinAt
        · have heq : g₁ =ᶠ[𝓝 w] fun z => g z / (z - a) ^ k := by
            filter_upwards [isOpen_compl_singleton.mem_nhds hwa] with z hz
            exact eq_div_of_mul_eq (pow_ne_zero k (sub_ne_zero.mpr hz))
              (by rw [mul_comm]; exact (hg₁_eq z).symm)
          have hd : DifferentiableAt ℂ (fun z => g z / (z - a) ^ k) w :=
            (hg.differentiableAt (hVo.mem_nhds hw)).div
              ((differentiableAt_id.sub_const a).pow k) (pow_ne_zero k (sub_ne_zero.mpr hwa))
          exact (hd.congr_of_eventuallyEq heq).differentiableWithinAt
      have hg₁_iff : ∀ w ∈ closedBall c ρ, g₁ w = 0 ↔ w ∈ S := by
        intro w hw
        by_cases hwa : w = a
        · subst hwa; simp [hg₁_ne_a, ha]
        · have hpow : (w - a) ^ k ≠ 0 := pow_ne_zero k (sub_ne_zero.mpr hwa)
          have h1 : g w = 0 ↔ g₁ w = 0 := by rw [hg₁_eq w, mul_eq_zero]; simp [hpow]
          rw [← h1, hiff w hw, Finset.mem_insert]; simp [hwa]
      obtain ⟨μ', q, hμ', hqdiff, hqne, hqeq⟩ :=
        ih g₁ hg₁_diff (fun z hz => hS z (Finset.mem_insert_of_mem hz)) hg₁_iff
      refine ⟨Function.update μ' a k, q, ?_, hqdiff, hqne, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzs
        · simpa using hk_pos
        · have hza : z ≠ a := fun he => ha (he ▸ hzs)
          simpa [hza] using hμ' z hzs
      · intro w hw
        rw [hg₁_eq w, hqeq w hw, Finset.prod_insert ha]
        have hprod : ∏ z ∈ S, (w - z) ^ Function.update μ' a k z = ∏ z ∈ S, (w - z) ^ μ' z :=
          Finset.prod_congr rfl fun z hzs => by
            have hza : z ≠ a := fun he => ha (he ▸ hzs)
            simp [hza]
        rw [hprod]; simp; ring
  obtain ⟨μ, q, hμ, hqdiff, hqne, hqeq⟩ :=
    hdiv Z h hhV hZ_ball (fun w hw => ⟨fun h0 => (hZ_mem w).mpr ⟨hw, h0⟩, fun hwZ => ((hZ_mem w).mp hwZ).2⟩)
  exact ⟨Z, μ, V, q, hVo, hcbV, hV_mem_U, fun w hw => ⟨hZ_ball w hw, hμ w hw⟩,
    fun w hw => ((hZ_mem w).trans ⟨fun h => h.2, fun h => ⟨ball_subset_closedBall hw, h⟩⟩).symm,
    hqdiff, hqne, hqeq⟩

private theorem deriv_mul_prod_div {q : ℂ → ℂ} {Z : Finset ℂ} {μ : ℂ → ℕ} {z : ℂ}
    (hq : DifferentiableAt ℂ q z) (hqne : q z ≠ 0) (hz : ∀ w ∈ Z, z ≠ w) :
    deriv (fun x => q x * ∏ w ∈ Z, (x - w) ^ μ w) z / (q z * ∏ w ∈ Z, (z - w) ^ μ w) =
      deriv q z / q z + ∑ w ∈ Z, (μ w : ℂ) / (z - w) := by
  classical
  induction Z using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hza : z ≠ a := hz a (Finset.mem_insert_self a S)
    have hza' : z - a ≠ 0 := sub_ne_zero.mpr hza
    have hS : ∀ w ∈ S, z ≠ w := fun w hw => hz w (Finset.mem_insert_of_mem hw)
    have hprod_eq : (fun x => q x * ∏ w ∈ insert a S, (x - w) ^ μ w) =
        fun x => (x - a) ^ μ a * (q x * ∏ w ∈ S, (x - w) ^ μ w) := by
      ext x; rw [Finset.prod_insert ha]; ring
    have hd1 : HasDerivAt (fun x => (x - a) ^ μ a) ((μ a : ℂ) * (z - a) ^ (μ a - 1)) z := by
      have hind : ∀ n : ℕ, HasDerivAt (fun x : ℂ => (x - a) ^ n) ((n : ℂ) * (z - a) ^ (n - 1)) z := by
        intro n
        induction n with
        | zero =>
          simpa using (hasDerivAt_const z (1 : ℂ))
        | succ n ihn =>
          have hmul := ihn.mul ((hasDerivAt_id z).sub_const a)
          have hfn : (fun x : ℂ => (x - a) ^ (n + 1)) = fun x => (x - a) ^ n * (x - a) :=
            funext fun x => pow_succ _ _
          rw [hfn]
          have hval : (n : ℂ) * (z - a) ^ (n - 1) * (id z - a) + (z - a) ^ n * 1 =
              ((n + 1 : ℕ) : ℂ) * (z - a) ^ n := by
            cases n with
            | zero => simp
            | succ k => simp only [id, Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]; ring
          exact (hmul.congr_of_eventuallyEq (Eventually.of_forall fun x => by
            simp only [Pi.mul_apply, id, ← pow_succ])).congr_deriv hval
      exact hind (μ a)
    have hd2 : HasDerivAt (fun x => q x * ∏ w ∈ S, (x - w) ^ μ w)
        (deriv (fun x => q x * ∏ w ∈ S, (x - w) ^ μ w) z) z := by
      refine DifferentiableAt.hasDerivAt (hq.mul ?_)
      have hprod_d : ∀ (T : Finset ℂ), DifferentiableAt ℂ (fun x : ℂ => ∏ w ∈ T, (x - w) ^ μ w) z := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp [differentiableAt_const]
        | @insert b T hb ihT =>
          have : (fun x : ℂ => ∏ w ∈ insert b T, (x - w) ^ μ w) =
              fun x => (x - b) ^ μ b * ∏ w ∈ T, (x - w) ^ μ w := by
            ext x; exact Finset.prod_insert hb
          rw [this]
          exact ((differentiableAt_id.sub_const b).pow (μ b)).mul ihT
      exact hprod_d S
    have hprod_ne : q z * ∏ w ∈ S, (z - w) ^ μ w ≠ 0 :=
      mul_ne_zero hqne (Finset.prod_ne_zero_iff.mpr fun w hw => pow_ne_zero _ (sub_ne_zero.mpr (hS w hw)))
    have hpow_ne : (z - a) ^ μ a ≠ 0 := pow_ne_zero _ hza'
    have hmul_d : deriv (fun x => (x - a) ^ μ a * (q x * ∏ w ∈ S, (x - w) ^ μ w)) z =
        (μ a : ℂ) * (z - a) ^ (μ a - 1) * (q z * ∏ w ∈ S, (z - w) ^ μ w) +
          (z - a) ^ μ a * deriv (fun x => q x * ∏ w ∈ S, (x - w) ^ μ w) z :=
      (hd1.mul hd2).deriv
    rw [hprod_eq, hmul_d, Finset.sum_insert ha, Finset.prod_insert ha]
    have hterm : ((μ a : ℂ) * (z - a) ^ (μ a - 1)) / (z - a) ^ μ a = (μ a : ℂ) / (z - a) := by
      cases hμa : μ a with
      | zero => simp
      | succ n => simp [pow_succ]; field_simp [hza']
    rw [show (q z * ((z - a) ^ μ a * ∏ w ∈ S, (z - w) ^ μ w)) =
        (z - a) ^ μ a * (q z * ∏ w ∈ S, (z - w) ^ μ w) by ring]
    calc ((μ a : ℂ) * (z - a) ^ (μ a - 1) * (q z * ∏ w ∈ S, (z - w) ^ μ w) +
            (z - a) ^ μ a * deriv (fun x => q x * ∏ w ∈ S, (x - w) ^ μ w) z) /
            ((z - a) ^ μ a * (q z * ∏ w ∈ S, (z - w) ^ μ w))
        = ((μ a : ℂ) * (z - a) ^ (μ a - 1)) / (z - a) ^ μ a +
          deriv (fun x => q x * ∏ w ∈ S, (x - w) ^ μ w) z / (q z * ∏ w ∈ S, (z - w) ^ μ w) := by
          rw [add_div, mul_div_mul_right _ _ hprod_ne, mul_div_mul_left _ _ hpow_ne]
      _ = (μ a : ℂ) / (z - a) + (deriv q z / q z + ∑ w ∈ S, (μ w : ℂ) / (z - w)) := by
          rw [hterm, ih hS]
      _ = deriv q z / q z + ((μ a : ℂ) / (z - a) + ∑ w ∈ S, (μ w : ℂ) / (z - w)) := by ring

private theorem argument_principle_power_sum {V : Set ℂ} {h q : ℂ → ℂ} {Z : Finset ℂ}
    {μ : ℂ → ℕ} {c : ℂ} {ρ : ℝ}
    (hV : IsOpen V) (hρ : 0 < ρ) (hcbV : closedBall c ρ ⊆ V)
    (hZ : ∀ w ∈ Z, w ∈ ball c ρ)
    (hqd : DifferentiableOn ℂ q V)
    (hqne : ∀ w ∈ closedBall c ρ, q w ≠ 0)
    (hfac : ∀ w ∈ V, h w = q w * ∏ z ∈ Z, (w - z) ^ μ z)
    (k : ℕ) :
    (2 * π * I)⁻¹ * (∮ z in C(c, ρ), (z - c) ^ k * (deriv h z / h z)) =
      ∑ w ∈ Z, (μ w : ℂ) * (w - c) ^ k := by
  have hcongr : ∀ z ∈ sphere c ρ,
      (z - c) ^ k * (deriv h z / h z) =
        (z - c) ^ k * (deriv q z / q z) + ∑ w ∈ Z, (μ w : ℂ) * ((z - w)⁻¹ * (z - c) ^ k) := by
    intro z hz
    have hzcb : z ∈ closedBall c ρ := sphere_subset_closedBall hz
    have hzV : z ∈ V := hcbV hzcb
    have hev : h =ᶠ[𝓝 z] fun x => q x * ∏ w ∈ Z, (x - w) ^ μ w := by
      filter_upwards [hV.mem_nhds hzV] with x hx
      exact hfac x hx
    have hzw : ∀ w ∈ Z, z ≠ w := fun w hw he => by
      have h1 : dist z c = ρ := mem_sphere.mp hz
      have h2 : dist w c < ρ := mem_ball.mp (hZ w hw)
      rw [he] at h1; linarith
    rw [hev.deriv_eq, hfac z hzV,
      deriv_mul_prod_div (hqd.differentiableAt (hV.mem_nhds hzV)) (hqne z hzcb) hzw,
      mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun w _ => by ring
  rw [circleIntegral.integral_congr hρ.le hcongr]
  have hq_open_ne : IsOpen (V ∩ q ⁻¹' ({0}ᶜ)) :=
    hqd.continuousOn.isOpen_inter_preimage hV isClosed_singleton.isOpen_compl
  have hcb_ne : closedBall c ρ ⊆ V ∩ q ⁻¹' ({0}ᶜ) := fun z hz => ⟨hcbV hz, hqne z hz⟩
  have hterm0_diff : DifferentiableOn ℂ (fun z => (z - c) ^ k * (deriv q z / q z)) (V ∩ q ⁻¹' ({0}ᶜ)) :=
    ((differentiableOn_id.sub_const c).pow k).mul
      (((hqd.mono inter_subset_left).analyticOnNhd hq_open_ne).deriv.differentiableOn.div
        (hqd.mono inter_subset_left) (fun z hz => hz.2))
  have hint0 : CircleIntegrable (fun z => (z - c) ^ k * (deriv q z / q z)) c ρ :=
    (hterm0_diff.continuousOn.mono (sphere_subset_closedBall.trans hcb_ne)).circleIntegrable hρ.le
  have hint_w : ∀ w ∈ Z, CircleIntegrable (fun z => (μ w : ℂ) * ((z - w)⁻¹ * (z - c) ^ k)) c ρ :=
    fun w hw => (continuousOn_const.mul
      (((continuous_id.sub continuous_const).continuousOn.inv₀ fun z hz =>
        sub_ne_zero.mpr fun he => by
          have h1 : dist z c = ρ := mem_sphere.mp hz
          have h2 : dist w c < ρ := mem_ball.mp (hZ w hw)
          dsimp at he; rw [he] at h1; linarith).mul
        ((continuous_id.sub continuous_const).pow k).continuousOn)).circleIntegrable hρ.le
  have hci_sum_w : CircleIntegrable (fun z => ∑ w ∈ Z, (μ w : ℂ) * ((z - w)⁻¹ * (z - c) ^ k)) c ρ :=
    circleIntegrable_finsetSum Z _ hint_w
  rw [circleIntegral.integral_add hint0 hci_sum_w]
  have hz0 : ∮ z in C(c, ρ), (z - c) ^ k * (deriv q z / q z) = 0 :=
    ((hterm0_diff.mono (closure_ball_subset_closedBall.trans hcb_ne)).diffContOnCl).circleIntegral_eq_zero hρ.le
  have hfin_int : (∮ z in C(c, ρ), ∑ w ∈ Z, (μ w : ℂ) * ((z - w)⁻¹ * (z - c) ^ k)) =
      ∑ w ∈ Z, ∮ z in C(c, ρ), (μ w : ℂ) * ((z - w)⁻¹ * (z - c) ^ k) :=
    circleIntegral_finsetSum Z _ hint_w
  rw [hz0, zero_add, hfin_int, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [circleIntegral.integral_const_mul, mul_left_comm]
  congr 1
  have hpow_dc : DiffContOnCl ℂ (fun z : ℂ => (z - c) ^ k) (ball c ρ) :=
    ((differentiable_id.sub_const c).pow k).diffContOnCl
  simpa [smul_eq_mul] using hpow_dc.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (hZ w hw)

private noncomputable def newtonCoeff (p : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | m + 1 => -((m + 1 : ℂ)⁻¹) * ∑ j : Fin (m + 1), newtonCoeff p j.val * p (m + 1 - j.val)
termination_by m => m

private theorem newton_poly_eq_prod {S : Multiset ℂ} {d : ℕ} (hd : S.card = d) :
    let p : ℕ → ℂ := fun k => (S.map (· ^ k)).sum
    (S.map (fun r => Polynomial.X - Polynomial.C r)).prod =
      ∑ m ∈ Finset.range (d + 1), Polynomial.C (newtonCoeff p m) * Polynomial.X ^ (d - m) := by
  intro p
  obtain ⟨r, hr⟩ : ∃ r : Fin d → ℂ, (Finset.univ.val.map r) = S := by
    obtain ⟨L, hL⟩ := Quotient.exists_rep S
    have hlen : L.length = d := by rw [← hd, ← hL]; rfl
    refine ⟨fun i => L.get (i.cast hlen.symm), ?_⟩
    rw [← hL]
    have hl : List.ofFn (fun i : Fin d => L.get (i.cast hlen.symm)) = L :=
      List.ext_getElem (by simp [hlen]) (fun i h1 h2 => by simp)
    simpa [Fin.univ_val_map] using congr_arg Multiset.ofList hl
  have hp_eq : ∀ k : ℕ, MvPolynomial.eval r (MvPolynomial.psum (Fin d) ℂ k) = p k := fun k => by
    simp only [p, ← hr, MvPolynomial.psum, map_sum, map_pow, MvPolynomial.eval_X,
      Fin.univ_val_map, List.map_ofFn, Function.comp_def, Multiset.map_coe, Multiset.sum_coe]
    change ∑ i : Fin d, r i ^ k = (List.ofFn (fun i : Fin d => r i ^ k)).sum
    exact (Fin.sum_ofFn _).symm
  have hc_eq : ∀ m : ℕ, newtonCoeff p m = (-1 : ℂ) ^ m * MvPolynomial.eval r (MvPolynomial.esymm (Fin d) ℂ m) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      cases m with
      | zero => simp [newtonCoeff, MvPolynomial.esymm_zero]
      | succ n =>
        have hnewt := congr_arg (MvPolynomial.eval r) (MvPolynomial.mul_esymm_eq_sum (Fin d) ℂ (n + 1))
        simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, hp_eq] at hnewt
        push_cast at hnewt
        have hmul : ((n : ℂ) + 1) * ((-1 : ℂ) ^ (n + 1) * MvPolynomial.eval r (MvPolynomial.esymm (Fin d) ℂ (n + 1))) =
            - ∑ a ∈ Finset.HasAntidiagonal.antidiagonal (n + 1) with a.1 < n + 1,
                ((-1 : ℂ) ^ a.1 * MvPolynomial.eval r (MvPolynomial.esymm (Fin d) ℂ a.1)) * p a.2 := by
          have : (-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ (n + 1 + 1) = -1 := by
            rw [← pow_add, show n + 1 + (n + 1 + 1) = 2 * (n + 1) + 1 by omega, pow_succ, pow_mul]
            norm_num
          calc ((n : ℂ) + 1) * ((-1 : ℂ) ^ (n + 1) * MvPolynomial.eval r (MvPolynomial.esymm (Fin d) ℂ (n + 1)))
              = (-1 : ℂ) ^ (n + 1) * (((n : ℂ) + 1) * MvPolynomial.eval r (MvPolynomial.esymm (Fin d) ℂ (n + 1))) := by ring
            _ = (-1 : ℂ) ^ (n + 1) * ((-1 : ℂ) ^ (n + 1 + 1) *
                  ∑ a ∈ Finset.HasAntidiagonal.antidiagonal (n + 1) with a.1 < n + 1,
                    (-1 : ℂ) ^ a.1 * MvPolynomial.eval r (MvPolynomial.esymm (Fin d) ℂ a.1) * p a.2) := by
                rw [hnewt]
            _ = ((-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ (n + 1 + 1)) * _ := by ring
            _ = - _ := by rw [this, neg_one_mul]
        have hsum_eq : ∑ j : Fin (n + 1), newtonCoeff p j.val * p (n + 1 - j.val) =
            ∑ a ∈ Finset.HasAntidiagonal.antidiagonal (n + 1) with a.1 < n + 1,
              ((-1 : ℂ) ^ a.1 * MvPolynomial.eval r (MvPolynomial.esymm (Fin d) ℂ a.1)) * p a.2 := by
          refine Finset.sum_nbij (fun j : Fin (n + 1) => (j.val, n + 1 - j.val)) ?_ ?_ ?_ ?_
          · intro j _
            simp only [Finset.mem_filter]
            have hj := j.isLt
            exact ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_sub_cancel' hj.le), hj⟩
          · intro j₁ _ j₂ _ he; exact Fin.ext (congr_arg Prod.fst he)
          · intro ⟨a, b⟩ hab
            simp only [Finset.mem_coe, Finset.mem_filter] at hab
            exact ⟨⟨a, hab.2⟩, Finset.mem_univ _, Prod.ext rfl
              (Nat.eq_sub_of_add_eq' (Finset.HasAntidiagonal.mem_antidiagonal.mp hab.1)).symm⟩
          · intro j _; rw [ih j.val j.isLt]
        have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        rw [newtonCoeff, hsum_eq]
        field_simp [hn1]
        rw [← mul_assoc] at hmul
        rw [hmul]
  have hprod_esymm : ∀ (s : Finset (Fin d)),
      ∏ i ∈ s, (Polynomial.X - Polynomial.C (r i)) =
        ∑ m ∈ Finset.range (s.card + 1),
          Polynomial.C ((-1 : ℂ) ^ m * ∑ t ∈ s.powersetCard m, ∏ i ∈ t, r i) *
            Polynomial.X ^ (s.card - m) := by
    intro s
    have h1 : ∏ i ∈ s, (Polynomial.X - Polynomial.C (r i)) =
        ∏ i ∈ s, (Polynomial.C (-r i) + Polynomial.X) := by
      refine Finset.prod_congr rfl fun i _ => by simp [sub_eq_add_neg, add_comm]
    rw [h1, Finset.prod_add]
    have hterm : ∀ t ∈ s.powerset,
        (∏ i ∈ t, Polynomial.C (-r i)) * (∏ i ∈ s \ t, Polynomial.X) =
          Polynomial.C ((-1 : ℂ) ^ t.card * ∏ i ∈ t, r i) * Polynomial.X ^ (s.card - t.card) := by
      intro t ht
      rw [← map_prod, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.mem_powerset.mp ht)]
      have hneg : ∏ i ∈ t, (-r i) = (-1 : ℂ) ^ t.card * ∏ i ∈ t, r i := by
        simp [Finset.prod_neg]
      rw [hneg]
    rw [Finset.sum_congr rfl hterm]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (s.card + 1))
      (fun t ht => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp ht))))]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, map_pow, map_neg, map_one, map_sum, Finset.mul_sum, Finset.sum_mul]
    have hfilt : {t ∈ s.powerset | t.card = m} = s.powersetCard m := by
      ext t; simp [Finset.mem_powersetCard]
    rw [hfilt]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [(Finset.mem_powersetCard.mp ht).2, map_mul, map_pow, map_neg, map_one]
  rw [← hr, Multiset.map_map]
  change ∏ i : Fin d, (Polynomial.X - Polynomial.C (r i)) = _
  rw [hprod_esymm Finset.univ, Finset.card_fin]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hc_eq m]
  congr 2
  simp [MvPolynomial.esymm, map_sum, map_prod]

/-! ### Section 4: Weierstrass preparation, division, and Sylvester resultant -/

private theorem resultant_eq_zero_iff_exists_common_root {d : ℕ} (hd : 0 < d)
    {P Q : ℂ[X]} (hP : P.Monic) (hPd : P.natDegree = d) (hQd : Q.natDegree ≤ d - 1) :
    P.resultant Q d (d - 1) = 0 ↔ ∃ r : ℂ, P.eval r = 0 ∧ Q.eval r = 0 := by
  constructor
  · intro hres
    by_contra hno
    push Not at hno
    have hcop : IsCoprime P Q := by
      have hsplits : P.Splits := IsAlgClosed.splits P
      rw [hsplits.eq_prod_roots_of_monic hP]
      have hprod_cop : ∀ (S : Multiset ℂ), (∀ r ∈ S, Q.eval r ≠ 0) →
          IsCoprime (S.map (fun r => Polynomial.X - Polynomial.C r)).prod Q := by
        intro S
        induction S using Multiset.induction_on with
        | empty => intro _; simp [isCoprime_one_left]
        | cons r S ihS =>
          intro hS
          rw [Multiset.map_cons, Multiset.prod_cons]
          have hQr : Q.eval r ≠ 0 := hS r (Multiset.mem_cons_self r S)
          have hlin : IsCoprime (Polynomial.X - Polynomial.C r) Q := by
            let q₁ : ℂ[X] := (Polynomial.C (Q.eval r) - Q) /ₘ (Polynomial.X - Polynomial.C r)
            have hmul : (Polynomial.X - Polynomial.C r) * q₁ = Polynomial.C (Q.eval r) - Q :=
              Polynomial.mul_divByMonic_eq_iff_isRoot.mpr (by simp [Polynomial.IsRoot.def])
            refine ⟨Polynomial.C ((Q.eval r)⁻¹) * q₁, Polynomial.C ((Q.eval r)⁻¹), ?_⟩
            calc Polynomial.C ((Q.eval r)⁻¹) * q₁ * (Polynomial.X - Polynomial.C r) +
                  Polynomial.C ((Q.eval r)⁻¹) * Q
                = Polynomial.C ((Q.eval r)⁻¹) * ((Polynomial.X - Polynomial.C r) * q₁ + Q) := by ring
              _ = Polynomial.C ((Q.eval r)⁻¹) * (Polynomial.C (Q.eval r) - Q + Q) := by rw [hmul]
              _ = Polynomial.C ((Q.eval r)⁻¹ * Q.eval r) := by rw [sub_add_cancel, ← map_mul]
              _ = 1 := by rw [inv_mul_cancel₀ hQr, map_one]
          exact hlin.mul_left (ihS fun t ht => hS t (Multiset.mem_cons_of_mem ht))
      exact hprod_cop P.roots (fun r hr => hno r (Polynomial.isRoot_of_mem_roots hr))
    -- Show sylvesterMap is injective, contradicting det = 0
    have hdet : (P.sylvester Q d (d - 1)).det = 0 := hres
    obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let b₁ := ((Polynomial.degreeLT.basis ℂ d).prod (Polynomial.degreeLT.basis ℂ (d - 1))).reindex finSumFinEquiv
    let b₂ := Polynomial.degreeLT.basis ℂ (d + (d - 1))
    let pq := b₁.equivFun.symm v
    have hpq_ne : pq ≠ 0 := fun h => hv0 (by
      have := congr_arg b₁.equivFun h
      rw [map_zero] at this
      exact (b₁.equivFun.apply_symm_apply v).symm.trans this)
    have hmap_eq : Polynomial.sylvesterMap P Q hPd.le hQd pq = 0 := by
      apply b₂.equivFun.injective
      rw [map_zero]
      have hmat := Polynomial.toMatrix_sylvesterMap' P Q hPd.le hQd
      have hmulv := congr_arg (fun M => M.mulVec v) hmat
      rw [hMv] at hmulv
      have hrepr : b₂.repr (Polynomial.sylvesterMap P Q hPd.le hQd pq) =
          (LinearMap.toMatrix b₁ b₂ (Polynomial.sylvesterMap P Q hPd.le hQd)).mulVec (b₁.repr pq) :=
        (LinearMap.toMatrix_mulVec_repr b₁ b₂ _ pq).symm
      have hbv : (b₁.repr pq : Fin (d + (d - 1)) → ℂ) = v := by
        change b₁.equivFun (b₁.equivFun.symm v) = v
        exact b₁.equivFun.apply_symm_apply v
      rw [hbv] at hrepr
      change (b₂.repr (Polynomial.sylvesterMap P Q hPd.le hQd pq) : Fin (d + (d - 1)) → ℂ) = 0
      rw [hrepr]; exact hmulv
    have heq : P * pq.2.1 + Q * pq.1.1 = 0 := congr_arg Subtype.val hmap_eq
    have hdvd : P ∣ Q * pq.1.1 := ⟨-pq.2.1, by linear_combination heq⟩
    have hdvd_p : P ∣ pq.1.1 := hcop.dvd_of_dvd_mul_left hdvd
    have hp_zero : pq.1.1 = 0 := by
      by_contra hne
      have hle : P.natDegree ≤ pq.1.1.natDegree := Polynomial.natDegree_le_of_dvd hdvd_p hne
      have hlt : pq.1.1.degree < (d : WithBot ℕ) := Polynomial.mem_degreeLT.mp pq.1.2
      rw [Polynomial.degree_eq_natDegree hne] at hlt
      have : pq.1.1.natDegree < d := WithBot.coe_lt_coe.mp hlt
      omega
    have hq_zero : pq.2.1 = 0 := by
      rw [hp_zero, mul_zero, add_zero] at heq
      exact (mul_eq_zero.mp heq).resolve_left hP.ne_zero
    exact hpq_ne (Prod.ext (Subtype.ext hp_zero) (Subtype.ext hq_zero))
  · rintro ⟨r, hPr, hQr⟩
    have hcomp := Polynomial.sylveserMap_comp_adjSylvester P Q hPd.le hQd
    have h1_mem : (1 : ℂ[X]) ∈ Polynomial.degreeLT ℂ (d + (d - 1)) := by
      rw [Polynomial.mem_degreeLT, Polynomial.degree_one]
      have : 0 < d + (d - 1) := Nat.add_pos_left hd (d - 1)
      exact WithBot.coe_lt_coe.mpr this
    have heval := congr_arg (fun f => (f ⟨1, h1_mem⟩).1.eval r) hcomp
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
      SetLike.val_smul, Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_one, mul_one] at heval
    change (P * ((P.adjSylvester Q ⟨1, h1_mem⟩).2.1) + Q * ((P.adjSylvester Q ⟨1, h1_mem⟩).1.1)).eval r =
      P.resultant Q d (d - 1) at heval
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, hPr, hQr,
      zero_mul, zero_mul, add_zero] at heval
    exact heval.symm

private theorem exists_common_root_of_forall_resultant_lc_eq_zero {d s : ℕ} (hd : 0 < d)
    {P : ℂ[X]} (hP : P.Monic) (hPd : P.natDegree = d)
    {J : Finset (Fin s)} {R : Fin s → ℂ[X]} (hRd : ∀ j ∈ J, (R j).natDegree ≤ d - 1)
    (hres : ∀ lam : ℂ, P.resultant (∑ j ∈ J, Polynomial.C (lam ^ j.val) * R j) d (d - 1) = 0) :
    ∃ r : ℂ, P.eval r = 0 ∧ ∀ j ∈ J, (R j).eval r = 0 := by
  by_contra hno
  push Not at hno
  let bad : Finset ℂ := P.roots.toFinset.biUnion fun r =>
    (∑ j ∈ J, Polynomial.C ((R j).eval r) * Polynomial.X ^ j.val).roots.toFinset
  obtain ⟨lam, hlam⟩ := Infinite.exists_notMem_finset bad
  have hQdeg : (∑ j ∈ J, Polynomial.C (lam ^ j.val) * R j).natDegree ≤ d - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le J _ fun j hj => ?_
    exact (Polynomial.natDegree_C_mul_le _ _).trans (hRd j hj)
  obtain ⟨r, hPr, hQr⟩ := (resultant_eq_zero_iff_exists_common_root hd hP hPd hQdeg).mp (hres lam)
  obtain ⟨j₀, hj₀, hRj₀⟩ := hno r hPr
  let q_r : ℂ[X] := ∑ j ∈ J, Polynomial.C ((R j).eval r) * Polynomial.X ^ j.val
  have hq_ne : q_r ≠ 0 := by
    intro h0
    have hc := congr_arg (fun f : ℂ[X] => f.coeff j₀.val) h0
    simp only [q_r, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single j₀] at hc
    · simp at hc; exact hRj₀ hc
    · intro j _ hne; simp [show j₀.val ≠ j.val from fun h => hne (Fin.ext h.symm)]
    · intro h; exact absurd hj₀ h
  have hq_eval : q_r.eval lam = 0 := by
    have : q_r.eval lam = (∑ j ∈ J, Polynomial.C (lam ^ j.val) * R j).eval r := by
      simp only [q_r, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [this, hQr]
  apply hlam
  refine Finset.mem_biUnion.mpr ⟨r, ?_, ?_⟩
  · exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP.ne_zero).mpr hPr)
  · exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr hq_eval)

private theorem weierstrass_prep_and_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ProperSpace E]
    {W : Set E} {U : Set ℂ} {f : E × ℂ → ℂ} {x₀ : E} {c : ℂ} {ρ : ℝ} {d : ℕ}
    (hW : IsOpen W) (hWconn : IsPreconnected W) (hx₀ : x₀ ∈ W)
    (hU : IsOpen U) (hρ : 0 < ρ) (hcb : closedBall c ρ ⊆ U)
    (hf : MultiHolo (W ×ˢ U) f)
    (hsph : ∀ x ∈ W, ∀ z ∈ sphere c ρ, f (x, z) ≠ 0)
    (_hd : 0 < d)
    (hcount : (2 * π * I)⁻¹ *
      (∮ z in C(c, ρ), deriv (fun w => f (x₀, w)) z / f (x₀, z)) = (d : ℂ)) :
    ∃ (a : Fin d → E → ℂ),
      (∀ i, MultiHolo W (a i)) ∧
      let P : E → ℂ[X] := fun x => Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (a i x) * Polynomial.X ^ i.val
      (∀ x ∈ W, (P x).Monic ∧ (P x).natDegree = d) ∧
      (∀ x ∈ W, ∀ z : ℂ, (P x).eval (z - c) = 0 → z ∈ ball c ρ) ∧
      (∀ x ∈ W, ∀ z ∈ ball c ρ, f (x, z) = 0 ↔ (P x).eval (z - c) = 0) ∧
      (∀ (g : E × ℂ → ℂ), MultiHolo (W ×ˢ U) g →
        ∃ (b : Fin d → E → ℂ), (∀ i, MultiHolo W (b i)) ∧
          ∀ x ∈ W, ∀ z ∈ ball c ρ, (P x).eval (z - c) = 0 →
            g (x, z) = (∑ i : Fin d, Polynomial.C (b i x) * Polynomial.X ^ i.val).eval (z - c)) := by
  -- Power sums p k x = (2πi)⁻¹ ∮ (z - c)^k * (f_z / f) dz
  have hfz : MultiHolo (W ×ˢ U) (fun p => deriv (fun w => f (p.1, w)) p.2) := by
    have h1 := hf.deriv_dir (hW.prod hU) (0, 1)
    refine h1.congr (hW.prod hU) fun p _ => ?_
    change deriv (fun t : ℂ => f (p + t • (0, 1))) 0 = deriv (fun w => f (p.1, w)) p.2
    have heq : (fun t : ℂ => f (p + t • (0, 1))) = fun t : ℂ => f (p.1, p.2 + t) := by
      ext t; congr 1; ext <;> simp
    rw [heq]
    simpa using deriv_comp_const_add (fun w => f (p.1, w)) p.2 0
  let p : ℕ → E → ℂ := fun k x =>
    (2 * π * I)⁻¹ * (∮ z in C(c, ρ), (z - c) ^ k * (deriv (fun w => f (x, w)) z / f (x, z)))
  have hp_holo : ∀ k, MultiHolo W (p k) := fun k => by
    refine (MultiHolo.const W _).mul (MultiHolo.circleIntegral_param hW hρ ?_ ?_)
    · refine ((continuous_snd.sub continuous_const).pow k).continuousOn.mul
        ((hfz.1.mono (prod_mono Subset.rfl (sphere_subset_closedBall.trans hcb))).div
          (hf.1.mono (prod_mono Subset.rfl (sphere_subset_closedBall.trans hcb)))
          (fun q hq => hsph q.1 hq.1 q.2 hq.2))
    · intro z hz
      have hzU : z ∈ U := hcb (sphere_subset_closedBall hz)
      have hf_z : MultiHolo W (fun x => f (x, z)) := by
        simpa using hf.comp_affine (0, z) (ContinuousLinearMap.inl ℂ E ℂ)
          (V := W) (fun x hx => by simpa using ⟨hx, hzU⟩)
      have hfz_z : MultiHolo W (fun x => deriv (fun w => f (x, w)) z) := by
        simpa using hfz.comp_affine (0, z) (ContinuousLinearMap.inl ℂ E ℂ)
          (V := W) (fun x hx => by simpa using ⟨hx, hzU⟩)
      exact (MultiHolo.const W ((z - c) ^ k)).mul (hfz_z.div hf_z (fun x hx => hsph x hx z hz))
  -- For each x ∈ W, compute the root multiset S x of f(x, .) in ball c ρ
  have hfac_x : ∀ x ∈ W, ∃ (S : Multiset ℂ),
      (∀ z ∈ S, z ∈ ball c ρ) ∧
      (∀ z ∈ ball c ρ, f (x, z) = 0 ↔ z ∈ S) ∧
      (∀ k : ℕ, p k x = ((S.map (fun z => (z - c) ^ k)).sum)) := by
    intro x hx
    have hhx : DifferentiableOn ℂ (fun w => f (x, w)) U := by
      simpa using hf.differentiableOn_line (x := (x, 0)) (v := (0, 1)) (S := U)
        (fun t ht => by simpa using ⟨hx, ht⟩)
    obtain ⟨Z, μ, V, q, hVo, hcbV, _, hZ, hiff, hqd, hqne, hqfac⟩ :=
      exists_factor_zeros_closedBall hU hρ hcb hhx (hsph x hx)
    let S : Multiset ℂ := Z.val.bind fun w => Multiset.replicate (μ w) w
    refine ⟨S, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨w, hwZ, hzw⟩ := Multiset.mem_bind.mp hz
      rw [Multiset.eq_of_mem_replicate hzw]
      exact (hZ w hwZ).1
    · intro z hz
      rw [hiff z hz]
      simp only [S, Multiset.mem_bind, Multiset.mem_replicate, ne_eq]
      constructor
      · intro hw; exact ⟨z, hw, (hZ z hw).2.ne', rfl⟩
      · rintro ⟨w, hwZ, _, rfl⟩; exact hwZ
    · intro k
      have harg := argument_principle_power_sum hVo hρ hcbV (fun w hw => (hZ w hw).1)
        hqd hqne hqfac k
      have hsum_eq : (S.map (fun z => (z - c) ^ k)).sum = ∑ w ∈ Z, (μ w : ℂ) * (w - c) ^ k := by
        simp [S, Multiset.map_bind, Multiset.sum_bind, Multiset.map_replicate,
          Multiset.sum_replicate, nsmul_eq_mul]
      rw [hsum_eq]; exact harg
  -- p 0 x is continuous and ℕ-valued on connected W, hence constant = d
  have hp0_eq : ∀ x ∈ W, p 0 x = (d : ℂ) := by
    have hnat : ∀ x ∈ W, ∃ n : ℕ, p 0 x = (n : ℂ) := by
      intro x hx
      obtain ⟨S, _, _, hpk⟩ := hfac_x x hx
      refine ⟨S.card, ?_⟩
      simpa using hpk 0
    intro x hx
    have hrange : ∀ y ∈ W, p 0 y = p 0 x₀ := by
      intro y hy
      by_contra hne
      let T : Set ℂ := Set.range (fun n : ℕ => (n : ℂ))
      have hdisc : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → 1 ≤ ‖a - b‖ := by
        rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne'
        have : m ≠ n := fun h => hne' (by subst h; rfl)
        have h1 : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
          have : (1 : ℤ) ≤ |(m : ℤ) - (n : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast this))
          exact_mod_cast this
        simpa [← ofReal_natCast, ← ofReal_sub, norm_real, Real.norm_eq_abs] using h1
      have hopen : IsOpen {z ∈ W | p 0 z = p 0 x₀} := by
        have hpre : IsOpen (W ∩ (p 0) ⁻¹' ball (p 0 x₀) (1 / 2)) :=
          (hp_holo 0).1.isOpen_inter_preimage hW isOpen_ball
        convert hpre using 1
        ext z; constructor
        · rintro ⟨hzW, hzeq⟩; exact ⟨hzW, by simp [hzeq]⟩
        · rintro ⟨hzW, hzb⟩
          refine ⟨hzW, ?_⟩
          by_contra hne'
          obtain ⟨m, hm⟩ := hnat z hzW
          obtain ⟨n, hn⟩ := hnat x₀ hx₀
          have h1 := hdisc (m : ℂ) ⟨m, rfl⟩ (n : ℂ) ⟨n, rfl⟩ (by rwa [← hm, ← hn])
          rw [← hm, ← hn] at h1
          have h2 : ‖p 0 z - p 0 x₀‖ < 1 / 2 := by simpa [mem_ball, dist_eq_norm] using hzb
          linarith
      have hopen_c : IsOpen {z ∈ W | p 0 z ≠ p 0 x₀} :=
        (hp_holo 0).1.isOpen_inter_preimage hW isClosed_singleton.isOpen_compl
      obtain ⟨w, _, hw1, hw2⟩ := hWconn {z ∈ W | p 0 z = p 0 x₀} {z ∈ W | p 0 z ≠ p 0 x₀}
        hopen hopen_c (fun z hz => by by_cases h : p 0 z = p 0 x₀ <;> [exact Or.inl ⟨hz, h⟩; exact Or.inr ⟨hz, h⟩])
        ⟨x₀, hx₀, hx₀, rfl⟩ ⟨y, hy, hy, hne⟩
      exact hw2.2 hw1.2
    rw [hrange x hx]
    simpa [p] using hcount
  -- Newton coefficients c_coeff m x
  let c_coeff : ℕ → E → ℂ := fun m x => newtonCoeff (fun k => p k x) m
  have hc_holo : ∀ m : ℕ, MultiHolo W (c_coeff m) := fun m => by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      cases m with
      | zero =>
        have heq : c_coeff 0 = fun _ => (1 : ℂ) := by ext x; simp [c_coeff, newtonCoeff]
        rw [heq]
        exact MultiHolo.const W 1
      | succ n =>
        have heq : c_coeff (n + 1) = fun x =>
            -((n + 1 : ℂ)⁻¹) * ∑ j : Fin (n + 1), c_coeff j.val x * p (n + 1 - j.val) x := by
          ext x; simp [c_coeff, newtonCoeff]
        rw [heq]
        exact (MultiHolo.const W _).mul
          (MultiHolo.sum fun j _ => (ih j.val j.isLt).mul (hp_holo (n + 1 - j.val)))
  let a : Fin d → E → ℂ := fun i x => c_coeff (d - i.val) x
  have hP_eq : ∀ x ∈ W, ∃ S : Multiset ℂ,
      (∀ z ∈ S, z ∈ ball c ρ) ∧ (∀ z ∈ ball c ρ, f (x, z) = 0 ↔ z ∈ S) ∧
      (Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (a i x) * Polynomial.X ^ i.val) =
        (S.map (fun z => Polynomial.X - Polynomial.C (z - c))).prod := by
    intro x hx
    obtain ⟨S, hSb, hSiff, hSp⟩ := hfac_x x hx
    have hScard : S.card = d := by
      have h0 := hSp 0
      rw [hp0_eq x hx] at h0
      simp at h0
      exact_mod_cast h0.symm
    let S' := S.map (fun z => z - c)
    have hS'card : S'.card = d := by simp [S', hScard]
    have hnewt := newton_poly_eq_prod hS'card
    have hc_match : ∀ m : ℕ, newtonCoeff (fun k => (S'.map (· ^ k)).sum) m = c_coeff m x := by
      intro m
      have hfun : (fun k => (S'.map (· ^ k)).sum) = (fun k => p k x) := by
        ext k; rw [hSp k]; simp [S', Multiset.map_map]
      simp [c_coeff, hfun]
    refine ⟨S, hSb, hSiff, ?_⟩
    have hprod_eq : (S.map (fun z => Polynomial.X - Polynomial.C (z - c))).prod =
        (S'.map (fun r => Polynomial.X - Polynomial.C r)).prod := by
      simp [S', Multiset.map_map]
    rw [hprod_eq, hnewt, Finset.sum_range_succ']
    simp only [Nat.sub_zero, hc_match, c_coeff, newtonCoeff, map_one, one_mul]
    rw [add_comm]
    congr 1
    refine Finset.sum_nbij (fun i : Fin d => d - 1 - i.val) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_range.mpr (by have := i.isLt; omega)
    · intro i₁ _ i₂ _ he
      have h1 := i₁.isLt; have h2 := i₂.isLt
      dsimp only at he
      exact Fin.ext (by omega)
    · intro k hk
      have hkd : k < d := Finset.mem_range.mp hk
      exact ⟨⟨d - 1 - k, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro i _
      have hi := i.isLt
      dsimp only [a]
      have e1 : d - 1 - i.val + 1 = d - i.val := by omega
      have e2 : d - (d - 1 - i.val + 1) = i.val := by omega
      rw [e2]
      conv_lhs => rw [← e1]
      simp [c_coeff, newtonCoeff]
  have hP_roots_mem : ∀ x ∈ W, ∀ z : ℂ,
      (Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (a i x) * Polynomial.X ^ i.val).eval (z - c) = 0 →
      z ∈ ball c ρ := by
    intro x hx z hz
    obtain ⟨S, hSb, _, hPe⟩ := hP_eq x hx
    rw [hPe, Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff] at hz
    simp only [Function.comp_def, Multiset.mem_map, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hz
    obtain ⟨w, hwS, hwz⟩ := hz
    have : z = w := by linear_combination hwz
    rw [this]; exact hSb w hwS
  refine ⟨a, fun i => hc_holo (d - i.val), ?_, hP_roots_mem, ?_, ?_⟩
  · -- Monic and natDegree = d
    intro x _
    have hdeg_sum : (∑ i : Fin d, Polynomial.C (a i x) * Polynomial.X ^ i.val).degree < (d : WithBot ℕ) := by
      have hgen : ∀ (T : Finset (Fin d)),
          (∑ i ∈ T, Polynomial.C (a i x) * Polynomial.X ^ i.val).degree < (d : WithBot ℕ) := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | @insert i T hi ih =>
          rw [Finset.sum_insert hi]
          exact (Polynomial.degree_add_le _ _).trans_lt (max_lt
            ((Polynomial.degree_C_mul_X_pow_le i.val (a i x)).trans_lt (WithBot.coe_lt_coe.mpr i.isLt)) ih)
      exact hgen Finset.univ
    have hmonic : (Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (a i x) * Polynomial.X ^ i.val).Monic :=
      Polynomial.monic_X_pow_add hdeg_sum
    have hdeg_eq : (Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (a i x) * Polynomial.X ^ i.val).degree = (d : WithBot ℕ) := by
      rw [Polynomial.degree_add_eq_left_of_degree_lt (by simpa [Polynomial.degree_X_pow] using hdeg_sum),
        Polynomial.degree_X_pow]
    exact ⟨hmonic, Polynomial.natDegree_eq_of_degree_eq_some hdeg_eq⟩
  · -- f (x, z) = 0 ↔ P x (z - c) = 0 for z ∈ ball c ρ
    intro x hx z hz
    obtain ⟨S, _, hSiff, hPe⟩ := hP_eq x hx
    dsimp only
    rw [hSiff z hz, hPe, Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff]
    simp only [Function.comp_def, Multiset.mem_map, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
    constructor
    · intro h; exact ⟨z, h, rfl⟩
    · rintro ⟨w, hw, he⟩
      exact (show z = w by linear_combination he) ▸ hw
  · -- Weierstrass division via Cauchy integral formula
    intro g hg
    let P : E → ℂ[X] := fun x =>
      Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (a i x) * Polynomial.X ^ i.val
    let α : ℕ → E → ℂ := fun m x =>
      if h : m < d then a ⟨m, h⟩ x else if m = d then 1 else 0
    have hα_holo : ∀ m, MultiHolo W (α m) := fun m => by
      dsimp only [α]; split_ifs with h1 h2
      · exact hc_holo (d - m)
      · exact MultiHolo.const W 1
      · exact MultiHolo.const W 0
    have hP_ne_sph : ∀ x ∈ W, ∀ ζ ∈ sphere c ρ, (P x).eval (ζ - c) ≠ 0 := by
      intro x hx ζ hζ h0
      have h1 : dist ζ c < ρ := mem_ball.mp (hP_roots_mem x hx ζ h0)
      have h2 : dist ζ c = ρ := mem_sphere.mp hζ
      linarith
    let b : Fin d → E → ℂ := fun i x =>
      ∑ m ∈ Finset.Ico (i.val + 1) (d + 1), α m x *
        ((2 * π * I)⁻¹ * ∮ ζ in C(c, ρ), g (x, ζ) * (ζ - c) ^ (m - 1 - i.val) / (P x).eval (ζ - c))
    have hP_eval_holo : MultiHolo (W ×ˢ U) (fun q => (P q.1).eval (q.2 - c)) := by
      have heq : (fun q : E × ℂ => (P q.1).eval (q.2 - c)) = fun q =>
          (q.2 - c) ^ d + ∑ i : Fin d, a i q.1 * (q.2 - c) ^ i.val := by
        ext q; simp [P, Polynomial.eval_finsetSum]
      rw [heq]
      have hsub : MultiHolo (W ×ˢ U) (fun q => q.2 - c) :=
        (MultiHolo.clm _ (ContinuousLinearMap.snd ℂ E ℂ)).sub (MultiHolo.const _ c)
      refine (hsub.pow d).add (MultiHolo.sum fun i _ => ?_)
      have ha_comp : MultiHolo (W ×ˢ U) (fun q : E × ℂ => a i q.1) := by
        simpa using (hc_holo (d - i.val)).comp_affine 0 (ContinuousLinearMap.fst ℂ E ℂ)
          (V := W ×ˢ U) (fun q hq => by simpa using hq.1)
      exact ha_comp.mul (hsub.pow i.val)
    refine ⟨b, fun i => MultiHolo.sum fun m _ => (hα_holo m).mul ?_, ?_⟩
    · refine (MultiHolo.const W _).mul (MultiHolo.circleIntegral_param hW hρ ?_ ?_)
      · exact ((hg.1.mono (prod_mono Subset.rfl (sphere_subset_closedBall.trans hcb))).mul
          ((continuous_snd.sub continuous_const).pow _).continuousOn).div
          (hP_eval_holo.1.mono (prod_mono Subset.rfl (sphere_subset_closedBall.trans hcb)))
          (fun q hq => hP_ne_sph q.1 hq.1 q.2 hq.2)
      · intro ζ hζ
        have hζU : ζ ∈ U := hcb (sphere_subset_closedBall hζ)
        have hgζ : MultiHolo W (fun x => g (x, ζ)) := by
          simpa using hg.comp_affine (0, ζ) (ContinuousLinearMap.inl ℂ E ℂ)
            (V := W) (fun x hx => by simpa using ⟨hx, hζU⟩)
        have hPζ : MultiHolo W (fun x => (P x).eval (ζ - c)) := by
          simpa using hP_eval_holo.comp_affine (0, ζ) (ContinuousLinearMap.inl ℂ E ℂ)
            (V := W) (fun x hx => by simpa using ⟨hx, hζU⟩)
        exact (hgζ.mul (MultiHolo.const W _)).div hPζ (fun x hx => hP_ne_sph x hx ζ hζ)
    · intro x hx z hz hPz
      have hPz_expand : ∀ w : ℂ, (P x).eval (w - c) =
          ∑ m ∈ Finset.range (d + 1), α m x * (w - c) ^ m := by
        intro w
        rw [Finset.sum_range_succ]
        simp only [P, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          α, lt_self_iff_false, dite_false, ite_true, one_mul]
        rw [add_comm]; congr 1
        refine Finset.sum_nbij Fin.val (fun i _ => Finset.mem_range.mpr i.isLt)
          (fun _ _ _ _ h => Fin.ext h)
          (fun m hm => ⟨⟨m, Finset.mem_range.mp hm⟩, Finset.mem_univ _, rfl⟩)
          (fun i _ => by simp [i.isLt])
      have halg : ∀ ζ ∈ sphere c ρ,
          ∑ i : Fin d, (∑ m ∈ Finset.Ico (i.val + 1) (d + 1),
            α m x * (g (x, ζ) * (ζ - c) ^ (m - 1 - i.val) / (P x).eval (ζ - c))) * (z - c) ^ i.val =
          (ζ - z)⁻¹ * g (x, ζ) := by
        intro ζ hζ
        have hPζ0 : (P x).eval (ζ - c) ≠ 0 := hP_ne_sph x hx ζ hζ
        have hζz : ζ - z ≠ 0 := sub_ne_zero.mpr fun he => by
          have h1 : dist ζ c = ρ := mem_sphere.mp hζ
          have h2 : dist z c < ρ := mem_ball.mp hz
          rw [he] at h1; linarith
        have hswap :
            ∑ i : Fin d, (∑ m ∈ Finset.Ico (i.val + 1) (d + 1),
              α m x * (g (x, ζ) * (ζ - c) ^ (m - 1 - i.val) / (P x).eval (ζ - c))) * (z - c) ^ i.val =
            (g (x, ζ) / (P x).eval (ζ - c)) *
              ∑ m ∈ Finset.range (d + 1), α m x *
                ∑ i ∈ Finset.range m, (ζ - c) ^ (m - 1 - i) * (z - c) ^ i := by
          rw [Finset.mul_sum]
          simp_rw [Finset.sum_mul, mul_assoc]
          have : ∑ i : Fin d, ∑ m ∈ Finset.Ico (i.val + 1) (d + 1),
              α m x * (g (x, ζ) / (P x).eval (ζ - c) * ((ζ - c) ^ (m - 1 - i.val) * (z - c) ^ i.val)) =
              ∑ i ∈ Finset.range d, ∑ m ∈ Finset.range (d + 1),
                if i < m then α m x * (g (x, ζ) / (P x).eval (ζ - c) * ((ζ - c) ^ (m - 1 - i) * (z - c) ^ i)) else 0 := by
            have hfin_eq : ∑ i : Fin d, ∑ m ∈ Finset.Ico (i.val + 1) (d + 1),
                α m x * (g (x, ζ) / (P x).eval (ζ - c) * ((ζ - c) ^ (m - 1 - i.val) * (z - c) ^ i.val)) =
                ∑ i ∈ Finset.range d, ∑ m ∈ Finset.Ico (i + 1) (d + 1),
                  α m x * (g (x, ζ) / (P x).eval (ζ - c) * ((ζ - c) ^ (m - 1 - i) * (z - c) ^ i)) :=
              Finset.sum_nbij Fin.val (fun i _ => Finset.mem_range.mpr i.isLt)
                (fun _ _ _ _ h => Fin.ext h)
                (fun i hi => ⟨⟨i, Finset.mem_range.mp hi⟩, Finset.mem_univ _, rfl⟩)
                (fun _ _ => rfl)
            rw [hfin_eq]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hi' : i < d := Finset.mem_range.mp hi
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext m; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
          have hrearr : ∀ (i : Fin d) (m : ℕ),
              α m x * (g (x, ζ) * (ζ - c) ^ (m - 1 - i.val) / (P x).eval (ζ - c) * (z - c) ^ i.val) =
              α m x * (g (x, ζ) / (P x).eval (ζ - c) * ((ζ - c) ^ (m - 1 - i.val) * (z - c) ^ i.val)) :=
            fun _ _ => by ring
          simp_rw [hrearr]
          rw [this, Finset.sum_comm]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hmd : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          rw [← Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
          have hfilt : {i ∈ Finset.range d | i < m} = Finset.range m := by
            ext i; simp [Finset.mem_filter, Finset.mem_range]; omega
          rw [hfilt]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hswap]
        have hdiff_pow : (ζ - z) * ∑ m ∈ Finset.range (d + 1), α m x *
            ∑ i ∈ Finset.range m, (ζ - c) ^ (m - 1 - i) * (z - c) ^ i =
            (P x).eval (ζ - c) - (P x).eval (z - c) := by
          rw [hPz_expand ζ, hPz_expand z, ← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          clear hm
          rw [← mul_sub, mul_left_comm]
          congr 1
          have h1 : (ζ - c) - (z - c) = ζ - z := by ring
          rw [← h1]
          clear h1 hswap hPz_expand hPζ0 hζz
          induction m with
          | zero => simp
          | succ n ih =>
            rw [Finset.sum_range_succ, mul_add]
            have hterm : ∑ i ∈ Finset.range n, (ζ - c) ^ (n + 1 - 1 - i) * (z - c) ^ i =
                (ζ - c) * ∑ i ∈ Finset.range n, (ζ - c) ^ (n - 1 - i) * (z - c) ^ i := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_
              have : n + 1 - 1 - i = (n - 1 - i) + 1 := by have := Finset.mem_range.mp hi; omega
              rw [this, pow_succ]; ring
            rw [hterm]
            calc ((ζ - c) - (z - c)) * ((ζ - c) * ∑ i ∈ Finset.range n, (ζ - c) ^ (n - 1 - i) * (z - c) ^ i) +
                  ((ζ - c) - (z - c)) * ((ζ - c) ^ (n + 1 - 1 - n) * (z - c) ^ n)
                = (ζ - c) * (((ζ - c) - (z - c)) * ∑ i ∈ Finset.range n, (ζ - c) ^ (n - 1 - i) * (z - c) ^ i) +
                  ((ζ - c) - (z - c)) * (z - c) ^ n := by
                  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]; ring
              _ = (ζ - c) * ((ζ - c) ^ n - (z - c) ^ n) + ((ζ - c) - (z - c)) * (z - c) ^ n := by rw [ih]
              _ = (ζ - c) ^ (n + 1) - (z - c) ^ (n + 1) := by ring
        rw [hPz, sub_zero] at hdiff_pow
        field_simp [hPζ0, hζz]
        rw [mul_assoc, mul_comm _ (ζ - z), hdiff_pow]
      have hint_b : ∀ (i : Fin d) (m : ℕ),
          CircleIntegrable (fun ζ => α m x * (g (x, ζ) * (ζ - c) ^ (m - 1 - i.val) / (P x).eval (ζ - c))) c ρ :=
        fun i m => (continuousOn_const.mul
          (((hg.1.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun ζ hζ => ⟨hx, hcb (sphere_subset_closedBall hζ)⟩)).mul
            ((continuous_id.sub continuous_const).pow _).continuousOn).div
            (hP_eval_holo.1.comp (continuous_const.prodMk continuous_id).continuousOn
              (fun ζ hζ => ⟨hx, hcb (sphere_subset_closedBall hζ)⟩))
            (fun ζ hζ => hP_ne_sph x hx ζ hζ))).circleIntegrable hρ.le
      have hrhs : (∑ i : Fin d, Polynomial.C (b i x) * Polynomial.X ^ i.val).eval (z - c) =
          (2 * π * I)⁻¹ * (∮ ζ in C(c, ρ), (ζ - z)⁻¹ * g (x, ζ)) := by
        simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, b]
        rw [← circleIntegral.integral_congr hρ.le halg]
        have hint_i : ∀ i ∈ (Finset.univ : Finset (Fin d)),
            CircleIntegrable (fun ζ => (∑ m ∈ Finset.Ico (i.val + 1) (d + 1),
              α m x * (g (x, ζ) * (ζ - c) ^ (m - 1 - i.val) / (P x).eval (ζ - c))) * (z - c) ^ i.val) c ρ :=
          fun i _ => (circleIntegrable_finsetSum _ _ fun m _ => hint_b i m).mul_continuousOn continuousOn_const
        have hsum_int : (∮ ζ in C(c, ρ), ∑ i : Fin d, (∑ m ∈ Finset.Ico (i.val + 1) (d + 1),
              α m x * (g (x, ζ) * (ζ - c) ^ (m - 1 - i.val) / (P x).eval (ζ - c))) * (z - c) ^ i.val) =
            ∑ i : Fin d, ∮ ζ in C(c, ρ), (∑ m ∈ Finset.Ico (i.val + 1) (d + 1),
              α m x * (g (x, ζ) * (ζ - c) ^ (m - 1 - i.val) / (P x).eval (ζ - c))) * (z - c) ^ i.val :=
          circleIntegral_finsetSum Finset.univ _ hint_i
        rw [hsum_int, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsum_m : (∮ ζ in C(c, ρ), ∑ m ∈ Finset.Ico (i.val + 1) (d + 1),
              α m x * (g (x, ζ) * (ζ - c) ^ (m - 1 - i.val) / (P x).eval (ζ - c))) =
            ∑ m ∈ Finset.Ico (i.val + 1) (d + 1), ∮ ζ in C(c, ρ),
              α m x * (g (x, ζ) * (ζ - c) ^ (m - 1 - i.val) / (P x).eval (ζ - c)) :=
          circleIntegral_finsetSum _ _ (fun m _ => hint_b i m)
        have hmul_c : (∮ ζ in C(c, ρ), (∑ m ∈ Finset.Ico (i.val + 1) (d + 1),
              α m x * (g (x, ζ) * (ζ - c) ^ (m - 1 - i.val) / (P x).eval (ζ - c))) * (z - c) ^ i.val) =
            (∮ ζ in C(c, ρ), ∑ m ∈ Finset.Ico (i.val + 1) (d + 1),
              α m x * (g (x, ζ) * (ζ - c) ^ (m - 1 - i.val) / (P x).eval (ζ - c))) * (z - c) ^ i.val := by
          simp_rw [mul_comm _ ((z - c) ^ i.val)]
          rw [circleIntegral.integral_const_mul, mul_comm]
        rw [hmul_c, hsum_m]
        simp_rw [circleIntegral.integral_const_mul]
        rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [hrhs]
      have hd_g : DifferentiableOn ℂ (fun ζ => g (x, ζ)) (closedBall c ρ) := by
        have h1 := hg.differentiableOn_line (x := (x, 0)) (v := (0, 1)) (S := closedBall c ρ)
          (fun t ht => by simpa using ⟨hx, hcb ht⟩)
        simpa using h1
      have hdc : DiffContOnCl ℂ (fun ζ => g (x, ζ)) (ball c ρ) :=
        (hd_g.mono closure_ball_subset_closedBall).diffContOnCl
      simpa [smul_eq_mul] using hdc.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hz |>.symm

/-! ### Section 5: Partial derivatives in ℂ × ℂ and the flat case h4_flat -/

private noncomputable def pd1 (f : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  fderiv ℂ f p (1, 0)

private noncomputable def pd2 (f : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  fderiv ℂ f p (0, 1)

private theorem contDiffOn_pd1 {U : Set (ℂ × ℂ)} {f : ℂ × ℂ → ℂ}
    (hU : IsOpen U) (hf : ContDiffOn ℂ ω f U) : ContDiffOn ℂ ω (pd1 f) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

private theorem contDiffOn_pd2 {U : Set (ℂ × ℂ)} {f : ℂ × ℂ → ℂ}
    (hU : IsOpen U) (hf : ContDiffOn ℂ ω f U) : ContDiffOn ℂ ω (pd2 f) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

private theorem contDiffOn_iter_pd {U : Set (ℂ × ℂ)} {f : ℂ × ℂ → ℂ}
    (hU : IsOpen U) (hf : ContDiffOn ℂ ω f U) (a b : ℕ) :
    ContDiffOn ℂ ω (pd1^[a] (pd2^[b] f)) U := by
  induction a with
  | zero =>
    induction b with
    | zero => simpa using hf
    | succ b ih => simpa [Function.iterate_succ_apply'] using contDiffOn_pd2 hU ih
  | succ a ih => simpa [Function.iterate_succ_apply'] using contDiffOn_pd1 hU ih

private theorem pd1_pd2_comm_on {U : Set (ℂ × ℂ)} {f : ℂ × ℂ → ℂ}
    (hU : IsOpen U) (hf : ContDiffOn ℂ ω f U) {p : ℂ × ℂ} (hp : p ∈ U) :
    pd1 (pd2 f) p = pd2 (pd1 f) p := by
  have hca : ContDiffAt ℂ ω f p := hf.contDiffAt (hU.mem_nhds hp)
  have hsym := hca.isSymmSndFDerivAt_of_omega
  have hd : DifferentiableAt ℂ (fderiv ℂ f) p :=
    (hca.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ω)).differentiableAt (by simp)
  have h1 : pd1 (pd2 f) p = fderiv ℂ (fderiv ℂ f) p (1, 0) (0, 1) := by
    have hclm : HasFDerivAt (pd2 f) _ p := hd.hasFDerivAt.clm_apply (hasFDerivAt_const ((0, 1) : ℂ × ℂ) p)
    simpa [pd1] using congr_fun (congr_arg DFunLike.coe hclm.fderiv) (1, 0)
  have h2 : pd2 (pd1 f) p = fderiv ℂ (fderiv ℂ f) p (0, 1) (1, 0) := by
    have hclm : HasFDerivAt (pd1 f) _ p := hd.hasFDerivAt.clm_apply (hasFDerivAt_const ((1, 0) : ℂ × ℂ) p)
    simpa [pd2] using congr_fun (congr_arg DFunLike.coe hclm.fderiv) (0, 1)
  rw [h1, h2]
  exact hsym (1, 0) (0, 1)

private theorem pd1_pd2_comm_iter {U : Set (ℂ × ℂ)} {f : ℂ × ℂ → ℂ}
    (hU : IsOpen U) (hf : ContDiffOn ℂ ω f U) (m : ℕ) :
    EqOn (pd2^[m] (pd1 f)) (pd1 (pd2^[m] f)) U := by
  induction m with
  | zero => intro p _; rfl
  | succ m ih =>
    intro p hp
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hev : pd2^[m] (pd1 f) =ᶠ[𝓝 p] pd1 (pd2^[m] f) := by
      filter_upwards [hU.mem_nhds hp] with q hq
      exact ih hq
    rw [show pd2 (pd2^[m] (pd1 f)) p = pd2 (pd1 (pd2^[m] f)) p by
      simp only [pd2, hev.fderiv_eq]]
    exact (pd1_pd2_comm_on hU (contDiffOn_iter_pd hU hf 0 m) hp).symm

private theorem pd_comm_iter {U : Set (ℂ × ℂ)} {f : ℂ × ℂ → ℂ}
    (hU : IsOpen U) (hf : ContDiffOn ℂ ω f U) (a b : ℕ) :
    EqOn (pd2 (pd1^[a] (pd2^[b] f))) (pd1^[a] (pd2^[b + 1] f)) U := by
  induction a with
  | zero => intro p _; simp [Function.iterate_succ_apply']
  | succ a ih =>
    intro p hp
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hev : pd2 (pd1^[a] (pd2^[b] f)) =ᶠ[𝓝 p] pd1^[a] (pd2^[b + 1] f) := by
      filter_upwards [hU.mem_nhds hp] with q hq
      exact ih hq
    rw [← pd1_pd2_comm_on hU (contDiffOn_iter_pd hU hf a b) hp]
    simp only [pd1, hev.fderiv_eq]

private theorem exists_min_pd_order {U : Set (ℂ × ℂ)} {f : ℂ × ℂ → ℂ}
    (hU : IsOpen U) (hconn : IsPreconnected U) (hf : ContDiffOn ℂ ω f U)
    (hne : ∃ p ∈ U, f p ≠ 0) {p₀ : ℂ × ℂ} (hp₀ : p₀ ∈ U) (hf0 : f p₀ = 0) :
    ∃ a b : ℕ, 0 < a + b ∧ pd1^[a] (pd2^[b] f) p₀ ≠ 0 ∧
      ∀ a' b' : ℕ, a' + b' < a + b → pd1^[a'] (pd2^[b'] f) p₀ = 0 := by
  have hex : ∃ k : ℕ, ∃ a b : ℕ, a + b = k ∧ pd1^[a] (pd2^[b] f) p₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hall' : ∀ a b : ℕ, pd1^[a] (pd2^[b] f) p₀ = 0 := fun a b => hall (a + b) a b rfl
    have hbasis : ∀ (n : ℕ) (g : ℂ × ℂ → ℂ), ContDiffOn ℂ ω g U →
        ∀ (w : Fin n → ℂ × ℂ), (∀ i, w i = (1, 0) ∨ w i = (0, 1)) →
        ∃ a b : ℕ, a + b = n ∧ EqOn (fun p => iteratedFDeriv ℂ n g p w) (pd1^[a] (pd2^[b] g)) U := by
      intro n
      induction n with
      | zero =>
        intro g _ w _
        exact ⟨0, 0, rfl, fun p _ => by simp⟩
      | succ m ih =>
        intro g hg w hw
        obtain ⟨a, b, hab, heq_tail⟩ := ih g hg (Fin.tail w) (fun i => hw i.succ)
        have hstep : ∀ p ∈ U,
            iteratedFDeriv ℂ (m + 1) g p w = fderiv ℂ (fun q => iteratedFDeriv ℂ m g q (Fin.tail w)) p (w 0) := by
          intro p hp
          have hd : DifferentiableAt ℂ (iteratedFDeriv ℂ m g) p :=
            (((hg.contDiffAt (hU.mem_nhds hp)).iteratedFDeriv_right (by simp : (1 : WithTop ℕ∞) + m ≤ ω))).differentiableAt (by simp)
          let evCLM : ContinuousMultilinearMap ℂ (fun _ : Fin m => ℂ × ℂ) ℂ →L[ℂ] ℂ :=
            ContinuousMultilinearMap.apply ℂ (fun _ : Fin m => ℂ × ℂ) ℂ (Fin.tail w)
          have h1 := (evCLM.hasFDerivAt.comp p hd.hasFDerivAt).fderiv
          rw [iteratedFDeriv_succ_apply_left]
          have hfe := congr_fun (congr_arg DFunLike.coe h1.symm) (w 0)
          exact hfe
        rcases hw 0 with h0 | h0
        · refine ⟨a + 1, b, by omega, fun p hp => ?_⟩
          have hev : (fun q => iteratedFDeriv ℂ m g q (Fin.tail w)) =ᶠ[𝓝 p] pd1^[a] (pd2^[b] g) := by
            filter_upwards [hU.mem_nhds hp] with q hq; exact heq_tail hq
          change iteratedFDeriv ℂ (m + 1) g p w = _
          rw [hstep p hp, h0, hev.fderiv_eq, Function.iterate_succ_apply']; rfl
        · refine ⟨a, b + 1, by omega, fun p hp => ?_⟩
          have hev : (fun q => iteratedFDeriv ℂ m g q (Fin.tail w)) =ᶠ[𝓝 p] pd1^[a] (pd2^[b] g) := by
            filter_upwards [hU.mem_nhds hp] with q hq; exact heq_tail hq
          change iteratedFDeriv ℂ (m + 1) g p w = _
          rw [hstep p hp, h0, hev.fderiv_eq]
          exact pd_comm_iter hU hg a b hp
    have hiter_zero : ∀ (n : ℕ) (w : Fin n → ℂ × ℂ), iteratedFDeriv ℂ n f p₀ w = 0 := by
      intro n w
      let L := iteratedFDeriv ℂ n f p₀
      have hvanish : ∀ (m : ℕ) (u : Fin n → ℂ × ℂ),
          (∀ i : Fin n, i.val ≥ m → u i = (1, 0) ∨ u i = (0, 1)) → L u = 0 := by
        intro m
        induction m with
        | zero =>
          intro u hu
          obtain ⟨a, b, _, heq⟩ := hbasis n f hf u (fun i => hu i (Nat.zero_le _))
          exact (heq hp₀).trans (hall' a b)
        | succ m ihm =>
          intro u hu
          by_cases hmn : m < n
          · let idx : Fin n := ⟨m, hmn⟩
            have hdecomp : u idx = (u idx).1 • (1, 0) + (u idx).2 • (0, 1) := by ext <;> simp
            have h1 := L.map_update_add u idx ((u idx).1 • (1, 0)) ((u idx).2 • (0, 1))
            rw [← hdecomp, Function.update_eq_self] at h1
            rw [h1, L.map_update_smul, L.map_update_smul]
            rw [ihm (Function.update u idx (1, 0)) (fun i hi => by
                  by_cases h : i = idx
                  · subst h; left; simp
                  · rw [Function.update_of_ne h]; exact hu i (by
                      have : i.val ≠ m := fun he => h (Fin.ext he); omega)),
                ihm (Function.update u idx (0, 1)) (fun i hi => by
                  by_cases h : i = idx
                  · subst h; right; simp
                  · rw [Function.update_of_ne h]; exact hu i (by
                      have : i.val ≠ m := fun he => h (Fin.ext he); omega))]
            simp
          · exact ihm u (fun i hi => hu i (by omega))
      exact hvanish n w (fun i hi => absurd hi (not_le_of_gt i.isLt))
    have hana : AnalyticOnNhd ℂ f U := fun z hz => (hf.contDiffAt (hU.mem_nhds hz)).analyticAt
    obtain ⟨p, rp, hp⟩ := hana p₀ hp₀
    have hev : ∀ᶠ z in 𝓝 p₀, f z = 0 := by
      have hball : ∀ᶠ y in 𝓝 (0 : ℂ × ℂ), HasSum (fun n => p n (fun _ => y)) (f (p₀ + y)) :=
        hp.eventually_hasSum
      have hmem : ∀ᶠ z in 𝓝 p₀, HasSum (fun n => p n (fun _ => z - p₀)) (f z) := by
        have hc : ContinuousAt (fun z : ℂ × ℂ => z - p₀) p₀ := by fun_prop
        have ht : Tendsto (fun z : ℂ × ℂ => z - p₀) (𝓝 p₀) (𝓝 0) := by
          simpa using hc.tendsto
        simpa using ht.eventually hball
      filter_upwards [hmem] with z hz
      have hterms : ∀ n : ℕ, p n (fun _ => z - p₀) = 0 := fun n => by
        have hfac := hp.factorial_smul (z - p₀) n
        rw [hiter_zero n (fun _ => z - p₀), ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_zero] at hfac
        exact hfac.resolve_left (by exact_mod_cast Nat.factorial_ne_zero n)
      simp_rw [hterms] at hz
      exact hz.unique hasSum_zero
    have hzero := hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hp₀ hev
    obtain ⟨q, hqU, hqne⟩ := hne
    exact hqne (hzero hqU)
  classical
  let k := Nat.find hex
  obtain ⟨a, b, hab, hne_ab⟩ := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt h0)
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    exact hne_ab (by simpa [ha0, hb0] using hf0)
  exact ⟨a, b, hab ▸ hk_pos, hne_ab, fun a' b' hlt => by
    by_contra hne'
    exact Nat.find_min hex (hab ▸ hlt) ⟨a', b', rfl, hne'⟩⟩

private theorem exists_shear_order {U : Set (ℂ × ℂ)} {f : ℂ × ℂ → ℂ}
    (hU : IsOpen U) (hconn : IsPreconnected U) (hf : ContDiffOn ℂ ω f U)
    (hne : ∃ p ∈ U, f p ≠ 0) {p₀ : ℂ × ℂ} (hp₀ : p₀ ∈ U) (hf0 : f p₀ = 0) :
    ∃ (k : ℕ) (c : ℕ), 0 < k ∧ c ≤ k ∧
      (∀ m < k, iteratedDeriv m (fun t : ℂ => f (p₀.1 + t, p₀.2 + (c : ℂ) * t)) 0 = 0) ∧
      iteratedDeriv k (fun t : ℂ => f (p₀.1 + t, p₀.2 + (c : ℂ) * t)) 0 ≠ 0 := by
  obtain ⟨a, b, hpos, hne_ab, hmin⟩ := exists_min_pd_order hU hconn hf hne hp₀ hf0
  let k := a + b
  have hiter_formula : ∀ (m : ℕ) (g : ℂ × ℂ → ℂ) (c : ℂ), ContDiffOn ℂ ω g U →
      ∀ t : ℂ, (p₀.1 + t, p₀.2 + c * t) ∈ U →
      iteratedDeriv m (fun s : ℂ => g (p₀.1 + s, p₀.2 + c * s)) t =
        ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) * c ^ j *
          pd1^[m - j] (pd2^[j] g) (p₀.1 + t, p₀.2 + c * t) := by
    intro m
    induction m with
    | zero => intro g c _ t _; simp
    | succ m ih =>
      intro g c hg t ht
      have hev : (iteratedDeriv m (fun s : ℂ => g (p₀.1 + s, p₀.2 + c * s))) =ᶠ[𝓝 t]
          fun s : ℂ => ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) * c ^ j *
            pd1^[m - j] (pd2^[j] g) (p₀.1 + s, p₀.2 + c * s) := by
        have hcont : Continuous (fun s : ℂ => (p₀.1 + s, p₀.2 + c * s)) := by fun_prop
        filter_upwards [hcont.continuousAt.preimage_mem_nhds (hU.mem_nhds ht)] with s hs
        exact ih g c hg s hs
      rw [iteratedDeriv_succ, hev.deriv_eq]
      have hderiv_line : ∀ (h : ℂ × ℂ → ℂ), ContDiffOn ℂ ω h U →
          HasDerivAt (fun s : ℂ => h (p₀.1 + s, p₀.2 + c * s))
            (pd1 h (p₀.1 + t, p₀.2 + c * t) + c * pd2 h (p₀.1 + t, p₀.2 + c * t)) t := by
        intro h hh
        have h1 : HasFDerivAt h (fderiv ℂ h (p₀.1 + t, p₀.2 + c * t)) (p₀.1 + t, p₀.2 + c * t) :=
          ((hh.differentiableOn (by simp)).differentiableAt (hU.mem_nhds ht)).hasFDerivAt
        have h2 : HasDerivAt (fun s : ℂ => (p₀.1 + s, p₀.2 + c * s)) ((1, c) : ℂ × ℂ) t := by
          have ha := (hasDerivAt_id t).const_add p₀.1
          have hb := ((hasDerivAt_id t).const_mul c).const_add p₀.2
          simpa using ha.prodMk hb
        have hcomp := h1.comp_hasDerivAt t h2
        have hlin : fderiv ℂ h (p₀.1 + t, p₀.2 + c * t) ((1, c) : ℂ × ℂ) =
            pd1 h (p₀.1 + t, p₀.2 + c * t) + c * pd2 h (p₀.1 + t, p₀.2 + c * t) := by
          have hv : ((1, c) : ℂ × ℂ) = (1, 0) + c • (0, 1) := by ext <;> simp
          rw [hv, map_add, map_smul]; simp [pd1, pd2, smul_eq_mul]
        exact hlin ▸ hcomp
      have hsum_d : HasDerivAt
          (fun s : ℂ => ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) * c ^ j *
            pd1^[m - j] (pd2^[j] g) (p₀.1 + s, p₀.2 + c * s))
          (∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) * c ^ j *
            (pd1^[m - j + 1] (pd2^[j] g) (p₀.1 + t, p₀.2 + c * t) +
              c * pd1^[m - j] (pd2^[j + 1] g) (p₀.1 + t, p₀.2 + c * t))) t := by
        simpa [Finset.sum_fn] using (HasDerivAt.sum (u := Finset.range (m + 1)) fun j _ => by
          have hd := hderiv_line _ (contDiffOn_iter_pd hU hg (m - j) j)
          rw [pd_comm_iter hU hg (m - j) j ht] at hd
          rw [← Function.iterate_succ_apply' pd1 (m - j) (pd2^[j] g)] at hd
          exact hd.const_mul ((m.choose j : ℂ) * c ^ j))
      rw [hsum_d.deriv]
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib]
      let term : ℕ → ℂ := fun j => c ^ j * pd1^[m + 1 - j] (pd2^[j] g) (p₀.1 + t, p₀.2 + c * t)
      have hA : ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) * c ^ j *
            pd1^[m - j + 1] (pd2^[j] g) (p₀.1 + t, p₀.2 + c * t) =
          ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) * term j :=
        Finset.sum_congr rfl fun j hj => by
          have : m - j + 1 = m + 1 - j := by have := Finset.mem_range.mp hj; omega
          simp [term, this, mul_assoc]
      have hB : ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) * c ^ j *
            (c * pd1^[m - j] (pd2^[j + 1] g) (p₀.1 + t, p₀.2 + c * t)) =
          ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) * term (j + 1) :=
        Finset.sum_congr rfl fun j _ => by
          simp [term, pow_succ, mul_assoc]
      have hR : ∑ j ∈ Finset.range (m + 1 + 1), ((m + 1).choose j : ℂ) * c ^ j *
            pd1^[m + 1 - j] (pd2^[j] g) (p₀.1 + t, p₀.2 + c * t) =
          ∑ j ∈ Finset.range (m + 1 + 1), ((m + 1).choose j : ℂ) * term j :=
        Finset.sum_congr rfl fun j _ => by simp [term, mul_assoc]
      rw [hA, hB, hR, Finset.sum_range_succ' (fun j => (m.choose j : ℂ) * term j),
        Finset.sum_range_succ (fun j => (m.choose j : ℂ) * term (j + 1)),
        Finset.sum_range_succ' (fun j => ((m + 1).choose j : ℂ) * term j),
        Finset.sum_range_succ (fun j => ((m + 1).choose (j + 1) : ℂ) * term (j + 1))]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul]
      rw [show (∑ x ∈ Finset.range m, ((m.choose (x + 1) : ℂ) * term (x + 1))) + term 0 +
            ((∑ x ∈ Finset.range m, ((m.choose x : ℂ) * term (x + 1))) + term (m + 1)) =
          (∑ x ∈ Finset.range m, (((m.choose x : ℂ) + (m.choose (x + 1) : ℂ)) * term (x + 1))) +
            term (m + 1) + term 0 by
        simp_rw [add_mul]; rw [Finset.sum_add_distrib]; ring]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show ((m + 1).choose (j + 1) : ℂ) = (m.choose j : ℂ) + (m.choose (j + 1) : ℂ) by
        exact_mod_cast Nat.choose_succ_succ m j]
  let Q : ℂ[X] := ∑ j ∈ Finset.range (k + 1),
    Polynomial.C ((k.choose j : ℂ) * pd1^[k - j] (pd2^[j] f) p₀) * Polynomial.X ^ j
  have hQne : Q ≠ 0 := by
    intro h0
    have hc := congr_arg (fun q : ℂ[X] => q.coeff b) h0
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single b] at hc
    · simp only [ite_true, show k - b = a by omega] at hc
      have hcb : (k.choose b : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (by omega : b ≤ k)).ne'
      exact hne_ab ((mul_eq_zero.mp hc).resolve_left hcb)
    · intro j _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hQdeg : Q.natDegree ≤ k := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by
      have := Finset.mem_range.mp hj; omega)
  have hex_c : ∃ c : Fin (k + 1), Q.eval (c.val : ℂ) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hcard : (Finset.univ.image (fun c : Fin (k + 1) => (c.val : ℂ))).card ≤ Q.roots.toFinset.card := by
      refine Finset.card_le_card fun z hz => ?_
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hz
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQne).mpr (hall c))
    have hleft : (Finset.univ.image (fun c : Fin (k + 1) => (c.val : ℂ))).card = k + 1 := by
      rw [Finset.card_image_of_injective _ (fun c₁ c₂ h => Fin.ext (by exact_mod_cast h)), Finset.card_fin]
    have hright : Q.roots.toFinset.card ≤ k :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' Q).trans hQdeg)
    omega
  obtain ⟨c, hc⟩ := hex_c
  refine ⟨k, c.val, hpos, by omega, ?_, ?_⟩
  · intro m hm
    rw [hiter_formula m f (c.val : ℂ) hf 0 (by simpa using hp₀)]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [add_zero, mul_zero]
    rw [hmin (m - j) j (by omega)]; simp
  · rw [hiter_formula k f (c.val : ℂ) hf 0 (by simpa using hp₀)]
    simp only [add_zero, mul_zero]
    have hev : Q.eval (c.val : ℂ) =
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * (c.val : ℂ) ^ j * pd1^[k - j] (pd2^[j] f) p₀ := by
      simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      refine Finset.sum_congr rfl fun j _ => by ring
    rwa [← hev]

private theorem h4_flat
    {c₂ c₃ c₄ : ℂ} {r₁ r₂ r₃ r₄ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃) (hr₄ : 0 < r₄)
    {s : ℕ} {F : (ℂ × ℂ) × (ℂ × ℂ) → Cn s}
    (hF : ContDiffOn ℂ ω F ((ball (0 : ℂ) r₁ ×ˢ ball c₂ r₂) ×ˢ (ball c₃ r₃ ×ˢ ball c₄ r₄)))
    (hG_dense : ∀ p ∈ (ball (0 : ℂ) r₁ ×ˢ ball c₂ r₂) ×ˢ (ball c₃ r₃ ×ˢ ball c₄ r₄),
      F p = 0 → p ∈ closure {q ∈ (ball (0 : ℂ) r₁ ×ˢ ball c₂ r₂) ×ˢ (ball c₃ r₃ ×ˢ ball c₄ r₄) |
        q.1.1 ≠ 0 ∧ F q = 0})
    (hsub : ∀ u ∈ ball (0 : ℂ) r₁ ×ˢ ball c₂ r₂, u.1 ≠ 0 →
      ({w ∈ ball c₃ r₃ ×ˢ ball c₄ r₄ | F (u, w) = 0}).Subsingleton) :
    {u₂ ∈ ball c₂ r₂ | ∃ w ∈ ball c₃ r₃ ×ˢ ball c₄ r₄,
      AccPt w (𝓟 {w' ∈ ball c₃ r₃ ×ˢ ball c₄ r₄ | F ((0, u₂), w') = 0})}.Countable := by
  let ΩU := ball (0 : ℂ) r₁ ×ˢ ball c₂ r₂
  let ΩV := ball c₃ r₃ ×ˢ ball c₄ r₄
  let Ω := ΩU ×ˢ ΩV
  have hΩUo : IsOpen ΩU := isOpen_ball.prod isOpen_ball
  have hΩVo : IsOpen ΩV := isOpen_ball.prod isOpen_ball
  have hΩo : IsOpen Ω := hΩUo.prod hΩVo
  have hΩVconn : IsPreconnected ΩV :=
    (convex_ball c₃ r₃).isPreconnected.prod (convex_ball c₄ r₄).isPreconnected
  -- Factor out u1^{k_j} from each nonzero coordinate of F
  classical
  let J : Finset (Fin s) := Finset.univ.filter fun j => ∃ p ∈ Ω, F p j ≠ 0
  have hJ_ne : J.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hF0 : ∀ p ∈ Ω, F p = 0 := fun p hp => funext fun j => by
      by_contra hne
      have : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hp, hne⟩
      rw [hempty] at this; exact Finset.notMem_empty j this
    have hu1 : ((r₁ / 2 : ℂ)) ∈ ball (0 : ℂ) r₁ := by
      simp [abs_of_pos hr₁]; linarith
    have hw1 : (c₃, c₄) ∈ ΩV := ⟨mem_ball_self hr₃, mem_ball_self hr₄⟩
    have hw2 : (c₃, c₄ + (r₄ / 2 : ℂ)) ∈ ΩV :=
      ⟨mem_ball_self hr₃, by simp [mem_ball, dist_eq_norm, abs_of_pos hr₄]; linarith⟩
    have he := hsub ((r₁ / 2 : ℂ), c₂) ⟨hu1, mem_ball_self hr₂⟩
      (by dsimp; exact div_ne_zero (by exact_mod_cast hr₁.ne') (by norm_num))
      ⟨hw1, hF0 _ ⟨⟨hu1, mem_ball_self hr₂⟩, hw1⟩⟩
      ⟨hw2, hF0 _ ⟨⟨hu1, mem_ball_self hr₂⟩, hw2⟩⟩
    have : (r₄ / 2 : ℂ) = 0 := by simpa using congr_arg Prod.snd he
    have : (r₄ / 2 : ℝ) = 0 := by exact_mod_cast this
    linarith
  -- Convert ((u1, u2), w) <-> (u1, (u2, w))
  let reasso : (ℂ × (ℂ × (ℂ × ℂ))) ≃L[ℂ] ((ℂ × ℂ) × (ℂ × ℂ)) :=
    { toFun := fun p => ((p.1, p.2.1), p.2.2)
      invFun := fun p => (p.1.1, (p.1.2, p.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hfac_j : ∀ j ∈ J, ∃ (kj : ℕ) (Fj : (ℂ × ℂ) × (ℂ × ℂ) → ℂ),
      MultiHolo Ω Fj ∧
      (∀ p ∈ Ω, F p j = p.1.1 ^ kj * Fj p) ∧
      (∃ u₂ ∈ ball c₂ r₂, ∃ w ∈ ΩV, Fj ((0, u₂), w) ≠ 0) ∧
      (ContDiffOn ℂ ω (fun q : ℂ × (ℂ × ℂ) => Fj ((0, q.1), q.2)) (ball c₂ r₂ ×ˢ ΩV)) := by
    intro j hj
    have hFj_cd : ContDiffOn ℂ ω (fun p => F p j) Ω :=
      (contDiff_apply ℂ ℂ j).comp_contDiffOn hF
    have hFj_mh : MultiHolo (ball (0 : ℂ) r₁ ×ˢ (ball c₂ r₂ ×ˢ ΩV)) (fun p => F (reasso p) j) :=
      ((MultiHolo.of_contDiffOn hΩo hFj_cd).comp_affine 0 reasso.toContinuousLinearMap
        (V := ball (0 : ℂ) r₁ ×ˢ (ball c₂ r₂ ×ˢ ΩV))
        (fun p hp => by
          change 0 + reasso p ∈ Ω
          rw [zero_add]
          exact ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)).congr (isOpen_ball.prod (isOpen_ball.prod hΩVo))
        (fun p _ => by simp)
    obtain ⟨p₀, hp₀, hne₀⟩ := (Finset.mem_filter.mp hj).2
    obtain ⟨kj, H', hH'_mh, hH'_eq, ⟨u₂₀, w₀⟩, ⟨hu₂₀, hw₀⟩, hH'_ne⟩ :=
      hFj_mh.factor_first_var (isOpen_ball.prod hΩVo) hr₁
        ⟨p₀.1.1, hp₀.1.1, (p₀.1.2, p₀.2), ⟨hp₀.1.2, hp₀.2⟩, by simpa [reasso] using hne₀⟩
    let Fj : (ℂ × ℂ) × (ℂ × ℂ) → ℂ := fun p => H' (reasso.symm p)
    have hcd0 : ContDiffOn ℂ ω (fun q : ℂ × (ℂ × ℂ) => Fj ((0, q.1), q.2)) (ball c₂ r₂ ×ˢ ΩV) := by
      let pdu1 : ((ℂ × ℂ) × (ℂ × ℂ) → ℂ) → (ℂ × ℂ) × (ℂ × ℂ) → ℂ :=
        fun g p => fderiv ℂ g p ((1, 0), (0, 0))
      have hcd_pdu1 : ∀ (m : ℕ), ContDiffOn ℂ ω (pdu1^[m] (fun p => F p j)) Ω := fun m => by
        induction m with
        | zero => simpa using hFj_cd
        | succ m ih =>
          simpa [Function.iterate_succ_apply', pdu1] using
            (ih.fderiv_of_isOpen hΩo (by simp)).clm_apply contDiffOn_const
      have hpdu1_iter : ∀ (m : ℕ) (g : (ℂ × ℂ) × (ℂ × ℂ) → ℂ), ContDiffOn ℂ ω g Ω →
          ∀ u₂ ∈ ball c₂ r₂, ∀ w ∈ ΩV, ∀ t ∈ ball (0 : ℂ) r₁,
            iteratedDeriv m (fun u₁ : ℂ => g ((u₁, u₂), w)) t = pdu1^[m] g ((t, u₂), w) := by
        intro m
        induction m with
        | zero => intro g _ _ _ _ _ _ _; simp
        | succ m ih =>
          intro g hg u₂ hu₂ w hw t ht
          have hev : iteratedDeriv m (fun u₁ : ℂ => g ((u₁, u₂), w)) =ᶠ[𝓝 t]
              fun s : ℂ => pdu1^[m] g ((s, u₂), w) := by
            filter_upwards [isOpen_ball.mem_nhds ht] with s hs
            exact ih g hg u₂ hu₂ w hw s hs
          rw [iteratedDeriv_succ, hev.deriv_eq, Function.iterate_succ_apply']
          have hgm : ContDiffOn ℂ ω (pdu1^[m] g) Ω := by
            clear ih hev
            induction m with
            | zero => simpa using hg
            | succ n ihn =>
              simpa [Function.iterate_succ_apply', pdu1] using
                (ihn.fderiv_of_isOpen hΩo (by simp)).clm_apply contDiffOn_const
          have h1 : HasFDerivAt (pdu1^[m] g) (fderiv ℂ (pdu1^[m] g) ((t, u₂), w)) ((t, u₂), w) :=
            ((hgm.differentiableOn (by simp)).differentiableAt (hΩo.mem_nhds ⟨⟨ht, hu₂⟩, hw⟩)).hasFDerivAt
          have h2 : HasDerivAt (fun s : ℂ => ((s, u₂), w)) (((1, 0), (0, 0)) : (ℂ × ℂ) × (ℂ × ℂ)) t :=
            ((hasDerivAt_id t).prodMk (hasDerivAt_const t u₂)).prodMk (hasDerivAt_const t w)
          exact (h1.comp_hasDerivAt t h2).deriv
      have heq : EqOn (fun q : ℂ × (ℂ × ℂ) => Fj ((0, q.1), q.2))
          (fun q => (kj.factorial : ℂ)⁻¹ * pdu1^[kj] (fun p => F p j) ((0, q.1), q.2))
          (ball c₂ r₂ ×ˢ ΩV) := by
        rintro ⟨u₂, w⟩ ⟨hu₂, hw⟩
        have hiter_eq : iteratedDeriv kj (fun u₁ : ℂ => F ((u₁, u₂), w) j) 0 =
            (kj.factorial : ℂ) * Fj ((0, u₂), w) := by
          have hmul : ∀ u₁ ∈ ball (0 : ℂ) r₁, F ((u₁, u₂), w) j = u₁ ^ kj * Fj ((u₁, u₂), w) :=
            fun u₁ hu₁ => hH'_eq u₁ hu₁ (u₂, w) ⟨hu₂, hw⟩
          have hd_Fj : DifferentiableOn ℂ (fun u₁ : ℂ => Fj ((u₁, u₂), w)) (ball (0 : ℂ) r₁) := by
            have h1 := hH'_mh.differentiableOn_line (x := (0, (u₂, w))) (v := (1, (0, 0)))
              (S := ball (0 : ℂ) r₁)
              (fun t ht => by
                simpa using ⟨mem_ball_zero_iff.mp ht, hu₂, hw⟩)
            have hfn : (fun u₁ : ℂ => Fj ((u₁, u₂), w)) =
                fun s : ℂ => H' ((0, (u₂, w)) + s • (1, (0, 0))) := by
              ext s
              have h2 : (0, (u₂, w)) + s • (1, (0, 0)) = (s, (u₂, w)) := by ext <;> simp
              rw [h2]; rfl
            rw [hfn]
            exact h1
          have hana_Fj : AnalyticAt ℂ (fun u₁ : ℂ => Fj ((u₁, u₂), w)) 0 :=
            (hd_Fj.analyticOnNhd isOpen_ball) 0 (mem_ball_self hr₁)
          have hderiv_mul : ∀ (n : ℕ) (h : ℂ → ℂ), AnalyticAt ℂ h 0 →
              iteratedDeriv n (fun u : ℂ => u ^ n * h u) 0 = (n.factorial : ℂ) * h 0 := by
            intro n
            induction n with
            | zero => intro h _; simp
            | succ n ih =>
              intro h hh
              have hderiv : deriv (fun u : ℂ => u ^ (n + 1) * h u) =ᶠ[𝓝 (0 : ℂ)]
                  fun u => u ^ n * ((n + 1 : ℂ) * h u + u * deriv h u) := by
                filter_upwards [hh.eventually_analyticAt] with u hu
                have hd : deriv (fun t : ℂ => t ^ (n + 1) * h t) u =
                    ((n + 1 : ℕ) : ℂ) * u ^ (n + 1 - 1) * h u + u ^ (n + 1) * deriv h u :=
                  ((hasDerivAt_pow (n + 1) u).mul hu.differentiableAt.hasDerivAt).deriv
                rw [hd]; simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring
              rw [iteratedDeriv_succ', hderiv.iteratedDeriv_eq]
              have hana' : AnalyticAt ℂ (fun u => (n + 1 : ℂ) * h u + u * deriv h u) 0 :=
                (analyticAt_const.mul hh).add (analyticAt_id.mul hh.deriv)
              rw [ih _ hana']; simp only [zero_mul, add_zero, Nat.factorial_succ, Nat.cast_mul,
                Nat.cast_add, Nat.cast_one]; ring
          have hev_eq : (fun u₁ : ℂ => F ((u₁, u₂), w) j) =ᶠ[𝓝 (0 : ℂ)]
              fun u₁ => u₁ ^ kj * Fj ((u₁, u₂), w) := by
            filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr₁)] with u₁ hu₁
            exact hmul u₁ hu₁
          rw [hev_eq.iteratedDeriv_eq, hderiv_mul kj _ hana_Fj]
        dsimp only
        rw [← hpdu1_iter kj (fun p => F p j) hFj_cd u₂ hu₂ w hw 0 (mem_ball_self hr₁), hiter_eq]
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero kj)]
      have hcomp_cd : ContDiffOn ℂ ω (fun q : ℂ × (ℂ × ℂ) =>
          (kj.factorial : ℂ)⁻¹ * pdu1^[kj] (fun p => F p j) ((0, q.1), q.2)) (ball c₂ r₂ ×ˢ ΩV) :=
        contDiffOn_const.mul ((hcd_pdu1 kj).comp
          ((contDiffOn_const.prodMk contDiffOn_fst).prodMk contDiffOn_snd)
          (fun q hq => ⟨⟨mem_ball_self hr₁, hq.1⟩, hq.2⟩))
      exact hcomp_cd.congr heq
    refine ⟨kj, Fj, (hH'_mh.comp_affine 0 reasso.symm.toContinuousLinearMap (V := Ω)
      (fun p hp => by
        change 0 + reasso.symm p ∈ _
        rw [zero_add]
        exact ⟨hp.1.1, hp.1.2, hp.2⟩)).congr hΩo (fun p _ => by simp [Fj]),
      fun p hp => hH'_eq p.1.1 hp.1.1 (p.1.2, p.2) ⟨hp.1.2, hp.2⟩,
      ⟨u₂₀, hu₂₀, w₀, hw₀, hH'_ne⟩, hcd0⟩
  choose k_of Fhat hFhat_mh hFhat_eq hFhat_ne hFhat_cd0 using hfac_j
  let Fh : Fin s → (ℂ × ℂ) × (ℂ × ℂ) → ℂ := fun j => if hj : j ∈ J then Fhat j hj else 0
  have hG_iff_Fhat : ∀ p ∈ Ω, F p = 0 ↔ ∀ j ∈ J, Fh j p = 0 := by
    intro p hp
    constructor
    · intro hFp
      by_cases hu1 : p.1.1 = 0
      · -- By density hG_dense, approximate p by q ∈ Ω with q.1.1 != 0 and F q = 0
        intro j hj
        simp only [Fh, hj, dite_true]
        by_contra hne
        have hcont_j := (hFhat_mh j hj).1.continuousAt (hΩo.mem_nhds hp)
        have hopen_ne : IsOpen (Ω ∩ {q | Fhat j hj q ≠ 0}) :=
          (hFhat_mh j hj).1.isOpen_inter_preimage hΩo isClosed_singleton.isOpen_compl
        obtain ⟨q, ⟨hqΩ, hqne⟩, _, hqu1, hqF⟩ :=
          mem_closure_iff.mp (hG_dense p hp hFp) _ hopen_ne ⟨hp, hne⟩
        have := hFhat_eq j hj q hqΩ
        rw [congr_fun hqF j] at this
        exact hqne ((mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero _ hqu1))
      · intro j hj
        simp only [Fh, hj, dite_true]
        have := hFhat_eq j hj p hp
        rw [congr_fun hFp j] at this
        exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero _ hu1)
    · intro hall
      ext j
      by_cases hj : j ∈ J
      · rw [hFhat_eq j hj p hp]
        have := hall j hj; simp [Fh, hj] at this; simp [this]
      · by_contra hne
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hp, hne⟩)
  -- Proceed by contradiction assuming the bad set E is uncountable
  by_contra hE_unc
  let E : Set ℂ := {u₂ ∈ ball c₂ r₂ | ∃ w ∈ ΩV, AccPt w (𝓟 {w' ∈ ΩV | F ((0, u₂), w') = 0})}
  obtain ⟨j₀, hj₀⟩ := hJ_ne
  obtain ⟨u₂_star, hu₂_star, w_star, hw_star, hf0_ne⟩ := hFhat_ne j₀ hj₀
  let f₀ : ℂ × (ℂ × ℂ) → ℂ := fun q => Fh j₀ ((0, q.1), q.2)
  have hf₀_cd : ContDiffOn ℂ ω f₀ (ball c₂ r₂ ×ˢ ΩV) := by
    simpa [f₀, Fh, hj₀] using hFhat_cd0 j₀ hj₀
  have hBad_cnt : {u₂ ∈ ball c₂ r₂ | ∀ w ∈ ΩV, f₀ (u₂, w) = 0}.Countable := by
    have hdiff : DifferentiableOn ℂ (fun u₂ => f₀ (u₂, w_star)) (ball c₂ r₂) :=
      ((hf₀_cd.differentiableOn (by simp)).comp
        (differentiableOn_id.prodMk (differentiableOn_const w_star))
        (fun u₂ hu₂ => ⟨hu₂, hw_star⟩))
    have hcnt := countable_zero_set_1d isOpen_ball (convex_ball c₂ r₂).isPreconnected hdiff
      ⟨u₂_star, hu₂_star, by simpa [f₀, Fh, hj₀] using hf0_ne⟩
    refine hcnt.mono ?_
    rintro u₂ ⟨hu₂, hall⟩
    exact ⟨hu₂, hall w_star hw_star⟩
  have hE1_unc : ¬ (E \ {u₂ ∈ ball c₂ r₂ | ∀ w ∈ ΩV, f₀ (u₂, w) = 0}).Countable := fun hc =>
    hE_unc ((hc.union hBad_cnt).mono fun u₂ hu₂ => by
      by_cases hb : u₂ ∈ {u₂ ∈ ball c₂ r₂ | ∀ w ∈ ΩV, f₀ (u₂, w) = 0}
      · exact Or.inr hb
      · exact Or.inl ⟨hu₂, hb⟩)
  -- For each u₂ in E1, pick witness w(u₂) and order/shear (k, c)
  have hchoice : ∀ u₂ ∈ E \ {u₂ ∈ ball c₂ r₂ | ∀ w ∈ ΩV, f₀ (u₂, w) = 0},
      ∃ (w : ℂ × ℂ) (k c : ℕ), w ∈ ΩV ∧ AccPt w (𝓟 {w' ∈ ΩV | F ((0, u₂), w') = 0}) ∧
        0 < k ∧ c ≤ k ∧
        (∀ m < k, iteratedDeriv m (fun t : ℂ => f₀ (u₂, (w.1 + t, w.2 + (c : ℂ) * t))) 0 = 0) ∧
        iteratedDeriv k (fun t : ℂ => f₀ (u₂, (w.1 + t, w.2 + (c : ℂ) * t))) 0 ≠ 0 := by
    intro u₂ ⟨⟨hu₂, w, hw, hacc⟩, hnotbad⟩
    have hne_w : ∃ w' ∈ ΩV, f₀ (u₂, w') ≠ 0 := by
      by_contra hall; push Not at hall; exact hnotbad ⟨hu₂, hall⟩
    have hw_mem : F ((0, u₂), w) = 0 := by
      by_contra hne
      have hc := (hF.continuousOn.mono Subset.rfl).continuousAt
        (hΩo.mem_nhds (show ((0, u₂), w) ∈ Ω from ⟨⟨mem_ball_self hr₁, hu₂⟩, hw⟩))
      have ho : IsOpen {w' ∈ ΩV | F ((0, u₂), w') ≠ 0} :=
        (hF.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun (w' : ℂ × ℂ) hw' => ⟨⟨mem_ball_self hr₁, hu₂⟩, hw'⟩)).isOpen_inter_preimage hΩVo
          isClosed_singleton.isOpen_compl
      obtain ⟨w', ⟨⟨_, hw'ne⟩, _, hw'0⟩, _⟩ := accPt_iff_nhds.mp hacc _ (ho.mem_nhds ⟨hw, hne⟩)
      exact hw'ne hw'0
    have hf₀_w0 : f₀ (u₂, w) = 0 := by
      have := (hG_iff_Fhat ((0, u₂), w) ⟨⟨mem_ball_self hr₁, hu₂⟩, hw⟩).mp hw_mem j₀ hj₀
      simpa [f₀] using this
    have hcd_w : ContDiffOn ℂ ω (fun w' => f₀ (u₂, w')) ΩV :=
      hf₀_cd.comp (contDiffOn_const.prodMk contDiffOn_id) (fun w' hw' => ⟨hu₂, hw'⟩)
    obtain ⟨k, c, hk, hck, hlt, hneq⟩ := exists_shear_order hΩVo hΩVconn hcd_w hne_w hw hf₀_w0
    exact ⟨w, k, c, hw, hacc, hk, hck, hlt, hneq⟩
  choose w_of k_of' c_of hspec using hchoice
  -- Stratify E1 by countable pair (k, c) : ℕ × ℕ
  let E1 := E \ {u₂ ∈ ball c₂ r₂ | ∀ w ∈ ΩV, f₀ (u₂, w) = 0}
  have hex_kc : ∃ kc : ℕ × ℕ, ¬ {u₂ ∈ E1 | ∃ h : u₂ ∈ E1, (k_of' u₂ h, c_of u₂ h) = kc}.Countable := by
    by_contra hall; push Not at hall
    refine hE1_unc ((countable_iUnion hall).mono fun u₂ hu₂ => ?_)
    exact mem_iUnion.mpr ⟨(k_of' u₂ hu₂, c_of u₂ hu₂), hu₂, hu₂, rfl⟩
  obtain ⟨⟨k, c⟩, hEkc_unc⟩ := hex_kc
  let E2 := {u₂ ∈ E1 | ∃ h : u₂ ∈ E1, (k_of' u₂ h, c_of u₂ h) = (k, c)}
  -- Shear map tau (w1, w2) = (w1, w2 + c * w1)
  let tau : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
    { toFun := fun w => (w.1, w.2 + (c : ℂ) * w.1)
      invFun := fun w => (w.1, w.2 - (c : ℂ) * w.1)
      left_inv := fun ⟨_, _⟩ => by ext <;> simp
      right_inv := fun ⟨_, _⟩ => by ext <;> simp
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ => Prod.ext rfl (by dsimp; ring)
      map_smul' := fun _ ⟨_, _⟩ => Prod.ext rfl (by dsimp; ring)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let Pset : Set (ℂ × (ℂ × ℂ)) := {q | ∃ h : q.1 ∈ E2, q.2 = tau.symm (w_of q.1 h.1)}
  have hPset_unc : ¬ Pset.Countable := fun hc =>
    hEkc_unc ((hc.image Prod.fst).mono (by
      intro u₂ hu₂
      exact ⟨((u₂, tau.symm (w_of u₂ hu₂.1)) : ℂ × (ℂ × ℂ)), ⟨hu₂, rfl⟩, rfl⟩))
  obtain ⟨⟨u₂', w₁₀, w₂₀⟩, ⟨hu₂'E2, hw₀_eq⟩, hcond⟩ := exists_condensation_point hPset_unc
  dsimp only at hu₂'E2 hw₀_eq
  obtain ⟨hu₂'E1, _, hkc_eq⟩ := hu₂'E2
  have hk_pos : 0 < k := by
    have := (hspec u₂' hu₂'E1).2.2.1
    rw [show k_of' u₂' hu₂'E1 = k from congr_arg Prod.fst hkc_eq] at this; exact this
  -- Choose open ball E3 × E4 around (w10, w20) mapping under tau into ΩV
  have htau_mem : tau (w₁₀, w₂₀) ∈ ΩV := by
    have : tau (w₁₀, w₂₀) = w_of u₂' hu₂'E1 := by rw [hw₀_eq]; simp
    rw [this]; exact (hspec u₂' hu₂'E1).1
  obtain ⟨E₃, E₄, hE₃o, hE₄o, hw₁₀E₃, hw₂₀E₄, hE₃₄sub⟩ :=
    isOpen_prod_iff.mp (hΩVo.preimage tau.continuous) w₁₀ w₂₀ htau_mem
  obtain ⟨ρ₀, hρ₀, hρ₀sub⟩ := Metric.isOpen_iff.mp hE₃o w₁₀ hw₁₀E₃
  -- On ball w10 ρ₀, t |-> f₀(u₂', tau(w10 + t, w20)) has exact order k at 0, hence isolated zero at w10
  let Fh_tau : Fin s → ((ℂ × ℂ) × ℂ) × ℂ → ℂ := fun j q => Fh j (q.1.1, tau (q.2, q.1.2))
  have hslice_eq : (fun t : ℂ => Fh_tau j₀ (((0, u₂'), w₂₀), w₁₀ + t)) =
      fun t : ℂ => f₀ (u₂', ((w_of u₂' hu₂'E1).1 + t, (w_of u₂' hu₂'E1).2 + (c : ℂ) * t)) := by
    ext t
    have htw := congr_arg tau hw₀_eq
    simp only [ContinuousLinearEquiv.apply_symm_apply] at htw
    have hw1 : w₁₀ = (w_of u₂' hu₂'E1).1 := congr_arg Prod.fst htw
    have hw2 : w₂₀ + (c : ℂ) * w₁₀ = (w_of u₂' hu₂'E1).2 := congr_arg Prod.snd htw
    change Fh j₀ ((0, u₂'), (w₁₀ + t, w₂₀ + (c : ℂ) * (w₁₀ + t))) = _
    rw [show w₂₀ + (c : ℂ) * (w₁₀ + t) = (w₂₀ + (c : ℂ) * w₁₀) + (c : ℂ) * t by ring, hw2, hw1]
  have hslice_diff : DifferentiableOn ℂ (fun t : ℂ => Fh_tau j₀ (((0, u₂'), w₂₀), w₁₀ + t)) (ball (0 : ℂ) ρ₀) := by
    have hcd : ContDiffOn ℂ ω (fun w' => f₀ (u₂', w')) ΩV :=
      hf₀_cd.comp (contDiffOn_const.prodMk contDiffOn_id) (fun w' hw' => ⟨hu₂'E1.1.1, hw'⟩)
    have ht_diff : DifferentiableOn ℂ (fun t : ℂ => tau (w₁₀ + t, w₂₀)) (ball (0 : ℂ) ρ₀) :=
      tau.differentiable.differentiableOn.comp
        ((differentiableOn_const w₁₀ |>.add differentiableOn_id).prodMk (differentiableOn_const w₂₀))
        (fun _ _ => mem_univ _)
    exact (hcd.differentiableOn (by simp)).comp ht_diff (fun t ht =>
      hE₃₄sub ⟨hρ₀sub (by simpa [mem_ball, dist_eq_norm] using ht), hw₂₀E₄⟩)
  have hslice_ana : AnalyticAt ℂ (fun t : ℂ => Fh_tau j₀ (((0, u₂'), w₂₀), w₁₀ + t)) 0 :=
    (hslice_diff.analyticOnNhd isOpen_ball) 0 (mem_ball_self hρ₀)
  have hslice_ne_k : iteratedDeriv k (fun t : ℂ => Fh_tau j₀ (((0, u₂'), w₂₀), w₁₀ + t)) 0 ≠ 0 := by
    rw [hslice_eq]
    have := (hspec u₂' hu₂'E1).2.2.2.2.2
    rwa [show k_of' u₂' hu₂'E1 = k from congr_arg Prod.fst hkc_eq,
      show c_of u₂' hu₂'E1 = c from congr_arg Prod.snd hkc_eq] at this
  have hslice_lt_k : ∀ m < k, iteratedDeriv m (fun t : ℂ => Fh_tau j₀ (((0, u₂'), w₂₀), w₁₀ + t)) 0 = 0 := by
    intro m hm; rw [hslice_eq]
    have := (hspec u₂' hu₂'E1).2.2.2.2.1 m (by
      rwa [show k_of' u₂' hu₂'E1 = k from congr_arg Prod.fst hkc_eq])
    rwa [show c_of u₂' hu₂'E1 = c from congr_arg Prod.snd hkc_eq] at this
  have hslice_ev_ne : ∀ᶠ t in 𝓝[≠] (0 : ℂ), Fh_tau j₀ (((0, u₂'), w₂₀), w₁₀ + t) ≠ 0 := by
    obtain ⟨p, rp, hp⟩ := hslice_ana
    have hpne : p ≠ 0 := by
      intro hp0
      have hk_smul := hp.factorial_smul 1 k
      rw [hp0, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul] at hk_smul
      exact hslice_ne_k (by simpa using hk_smul.symm)
    exact (show HasFPowerSeriesAt (fun t : ℂ => Fh_tau j₀ (((0, u₂'), w₂₀), w₁₀ + t)) p 0 from ⟨rp, hp⟩).locally_ne_zero hpne
  -- Choose 0 < ρ < ρ₀ with no zeros on 0 < |w1 - w10| ≤ ρ
  rw [eventually_nhdsWithin_iff] at hslice_ev_ne
  obtain ⟨ρ₁, hρ₁, hρ₁sub⟩ := Metric.mem_nhds_iff.mp hslice_ev_ne
  let ρ : ℝ := min (ρ₀ / 2) (ρ₁ / 2)
  have hρ : 0 < ρ := by positivity
  have hcb_ρ : closedBall w₁₀ ρ ⊆ E₃ :=
    (closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (by linarith))).trans hρ₀sub
  have hne_sph0 : ∀ w₁ ∈ sphere w₁₀ ρ, Fh_tau j₀ (((0, u₂'), w₂₀), w₁) ≠ 0 := fun w₁ hw₁ => by
    have ht : w₁ - w₁₀ ∈ ball (0 : ℂ) ρ₁ := by
      simp [← dist_eq_norm, mem_sphere.mp hw₁]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have ht0 : w₁ - w₁₀ ≠ 0 := sub_ne_zero.mpr fun he => by
      have := mem_sphere.mp hw₁; rw [he, dist_self] at this; linarith
    simpa [add_sub_cancel] using hρ₁sub ht ht0
  -- Shrink A1 × A2 × A4 around (0, u2', w20) so Fh_tau j₀ != 0 on (A1 × A2 × A4) × sphere w10 ρ
  let Wbig := (ball (0 : ℂ) r₁ ×ˢ ball c₂ r₂) ×ˢ E₄
  have hWbig_o : IsOpen Wbig := hΩUo.prod hE₄o
  have hFh_tau_mh : ∀ j ∈ J, MultiHolo (Wbig ×ˢ E₃) (Fh_tau j) := fun j hj =>
    ((hFhat_mh j hj).comp_affine 0
      ({ toFun := fun q => (q.1.1, tau (q.2, q.1.2))
         map_add' := fun a b => by
           change (a.1.1 + b.1.1, tau (a.2 + b.2, a.1.2 + b.1.2)) =
             (a.1.1, tau (a.2, a.1.2)) + (b.1.1, tau (b.2, b.1.2))
           rw [show (a.2 + b.2, a.1.2 + b.1.2) = (a.2, a.1.2) + (b.2, b.1.2) from rfl, map_add]; rfl
         map_smul' := fun t a => by
           change (t • a.1.1, tau (t • a.2, t • a.1.2)) =
             t • (a.1.1, tau (a.2, a.1.2))
           rw [show (t • a.2, t • a.1.2) = t • (a.2, a.1.2) from rfl, map_smul]; rfl
         cont := (continuous_fst.comp continuous_fst).prodMk
           (tau.continuous.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))) } :
        ((((ℂ × ℂ) × ℂ) × ℂ) →L[ℂ] ((ℂ × ℂ) × (ℂ × ℂ))))
      (V := Wbig ×ˢ E₃)
      (fun q hq => by
        change (0 : (ℂ × ℂ) × (ℂ × ℂ)) + (q.1.1, tau (q.2, q.1.2)) ∈ Ω
        rw [zero_add]
        exact ⟨hq.1.1, hE₃₄sub ⟨hq.2, hq.1.2⟩⟩)).congr (hWbig_o.prod hE₃o) (fun q _ => by simp [Fh_tau, Fh, hj])
  have htube : ∃ A₁₂₄, IsOpen A₁₂₄ ∧ ((0, u₂'), w₂₀) ∈ A₁₂₄ ∧ A₁₂₄ ⊆ Wbig ∧
      ∀ x ∈ A₁₂₄, ∀ w₁ ∈ sphere w₁₀ ρ, Fh_tau j₀ (x, w₁) ≠ 0 := by
    have hopen := (hFh_tau_mh j₀ hj₀).1.isOpen_inter_preimage (hWbig_o.prod hE₃o)
      (isClosed_singleton (x := (0 : ℂ))).isOpen_compl
    have hsub : {((0, u₂'), w₂₀)} ×ˢ sphere w₁₀ ρ ⊆
        (Wbig ×ˢ E₃) ∩ (Fh_tau j₀)⁻¹' ({0}ᶜ) := by
      rintro ⟨x, w₁⟩ ⟨hx, hw₁⟩
      simp only [mem_singleton_iff] at hx; subst hx
      exact ⟨⟨⟨⟨mem_ball_self hr₁, hu₂'E1.1.1⟩, hw₂₀E₄⟩, hcb_ρ (sphere_subset_closedBall hw₁)⟩,
        hne_sph0 w₁ hw₁⟩
    obtain ⟨A, B, hAo, _, hAx, hBs, hAB⟩ :=
      generalized_tube_lemma isCompact_singleton (isCompact_sphere w₁₀ ρ) hopen hsub
    exact ⟨A ∩ Wbig, hAo.inter hWbig_o, ⟨hAx (mem_singleton _), ⟨⟨mem_ball_self hr₁, hu₂'E1.1.1⟩, hw₂₀E₄⟩⟩,
      inter_subset_right, fun x hx w₁ hw₁ => (hAB ⟨hx.1, hBs hw₁⟩).2⟩
  obtain ⟨A₁₂₄, hA₁₂₄o, hx₀A, hAsub, hAsph⟩ := htube
  obtain ⟨A₁₂, A₄o_set, hA₁₂o, hA₄o, hx₁₂, hw₂₀A₄, hA₁₂₄prod⟩ := isOpen_prod_iff.mp hA₁₂₄o (0, u₂') w₂₀ hx₀A
  obtain ⟨A₁o_set, A₂o_set, hA₁o, hA₂o, h0A₁, hu₂'A₂, hA₁₂prod⟩ := isOpen_prod_iff.mp hA₁₂o 0 u₂' hx₁₂
  obtain ⟨ra₁, hra₁, hba₁⟩ := Metric.isOpen_iff.mp hA₁o 0 h0A₁
  obtain ⟨ra₂, hra₂, hba₂⟩ := Metric.isOpen_iff.mp hA₂o u₂' hu₂'A₂
  obtain ⟨ra₄, hra₄, hba₄⟩ := Metric.isOpen_iff.mp hA₄o w₂₀ hw₂₀A₄
  let A₁ := ball (0 : ℂ) ra₁
  let A₂ := ball u₂' ra₂
  let A₃ := ball w₁₀ ρ
  let A₄ := ball w₂₀ ra₄
  let W := (A₁ ×ˢ A₂) ×ˢ A₄
  have hWo : IsOpen W := (isOpen_ball.prod isOpen_ball).prod isOpen_ball
  have hWconn : IsPreconnected W :=
    ((convex_ball (0 : ℂ) ra₁).isPreconnected.prod (convex_ball u₂' ra₂).isPreconnected).prod
      (convex_ball w₂₀ ra₄).isPreconnected
  have hWsub : W ⊆ Wbig := fun ⟨⟨u₁, u₂⟩, w₂⟩ ⟨⟨h1, h2⟩, h4⟩ =>
    hAsub (hA₁₂₄prod ⟨hA₁₂prod ⟨hba₁ h1, hba₂ h2⟩, hba₄ h4⟩)
  have hWsph : ∀ x ∈ W, ∀ w₁ ∈ sphere w₁₀ ρ, Fh_tau j₀ (x, w₁) ≠ 0 :=
    fun ⟨⟨u₁, u₂⟩, w₂⟩ ⟨⟨h1, h2⟩, h4⟩ w₁ hw₁ =>
      hAsph _ (hA₁₂₄prod ⟨hA₁₂prod ⟨hba₁ h1, hba₂ h2⟩, hba₄ h4⟩) w₁ hw₁
  -- Count of zeros of w1 |-> Fh_tau j₀ (((0, u2'), w20), w1) in ball w10 ρ equals k
  have hcount : (2 * π * I)⁻¹ *
      (∮ w₁ in C(w₁₀, ρ), deriv (fun w => Fh_tau j₀ (((0, u₂'), w₂₀), w)) w₁ /
        Fh_tau j₀ (((0, u₂'), w₂₀), w₁)) = (k : ℂ) := by
    have hhx : DifferentiableOn ℂ (fun w => Fh_tau j₀ (((0, u₂'), w₂₀), w)) E₃ := by
      have h1 := (hFh_tau_mh j₀ hj₀).differentiableOn_line (x := (((0, u₂'), w₂₀), 0)) (v := (((0, 0), 0), 1))
        (S := E₃)
        (fun t ht => by
          simpa using ⟨⟨⟨mem_ball_self hr₁, hu₂'E1.1.1⟩, hw₂₀E₄⟩, ht⟩)
      simpa using h1
    obtain ⟨Z, μ, V, q, hVo, hcbV, _, hZ, hiff, hqd, hqne, hqfac⟩ :=
      exists_factor_zeros_closedBall hE₃o hρ hcb_ρ hhx
        (hWsph ((0, u₂'), w₂₀) ⟨⟨mem_ball_self hra₁, mem_ball_self hra₂⟩, mem_ball_self hra₄⟩)
    have hZ_eq : Z = {w₁₀} := by
      ext w₁; rw [Finset.mem_singleton]
      constructor
      · intro hwZ
        have hw1b : w₁ ∈ ball w₁₀ ρ := (hZ w₁ hwZ).1
        have hzero : Fh_tau j₀ (((0, u₂'), w₂₀), w₁) = 0 := (hiff w₁ hw1b).mpr hwZ
        by_contra hne
        have ht : w₁ - w₁₀ ∈ ball (0 : ℂ) ρ₁ := by
          simp [← dist_eq_norm]
          exact lt_trans (mem_ball.mp hw1b) (lt_of_le_of_lt (min_le_right _ _) (by linarith))
        exact hρ₁sub ht (sub_ne_zero.mpr hne) (by simpa [add_sub_cancel] using hzero)
      · intro hw1
        rw [hw1]
        refine (hiff w₁₀ (mem_ball_self hρ)).mp ?_
        have h0 := hslice_lt_k 0 hk_pos
        simpa using h0
    have hμ_eq : μ w₁₀ = k := by
      let m := μ w₁₀
      have hfac_t : (fun t : ℂ => Fh_tau j₀ (((0, u₂'), w₂₀), w₁₀ + t)) =ᶠ[𝓝 (0 : ℂ)]
          fun t => t ^ m * q (w₁₀ + t) := by
        have hcont : Continuous (fun t : ℂ => w₁₀ + t) := by fun_prop
        have hmem0 : w₁₀ + (0 : ℂ) ∈ V := by rw [add_zero]; exact hcbV (mem_closedBall_self hρ.le)
        filter_upwards [hcont.continuousAt.preimage_mem_nhds (hVo.mem_nhds hmem0)] with t ht
        have := hqfac (w₁₀ + t) ht
        rw [hZ_eq, Finset.prod_singleton] at this
        simpa [m, mul_comm] using this
      have hq_ana : AnalyticAt ℂ (fun t : ℂ => q (w₁₀ + t)) 0 := by
        have hd : DifferentiableOn ℂ (fun t : ℂ => q (w₁₀ + t)) ((fun t => w₁₀ + t) ⁻¹' V) :=
          hqd.comp (by fun_prop) (fun _ ht => ht)
        exact (hd.analyticOnNhd (hVo.preimage (by fun_prop))) 0 (by simpa using hcbV (mem_closedBall_self hρ.le))
      have hiter_pow : ∀ (n j : ℕ) (g : ℂ → ℂ), AnalyticAt ℂ g 0 →
          (j < n → iteratedDeriv j (fun t : ℂ => t ^ n * g t) 0 = 0) ∧
          iteratedDeriv n (fun t : ℂ => t ^ n * g t) 0 = (n.factorial : ℂ) * g 0 := by
        intro n
        induction n with
        | zero => intro j g _; exact ⟨fun h => absurd h (Nat.not_lt_zero j), by simp⟩
        | succ n ih =>
          intro j g hg
          have hderiv : deriv (fun t : ℂ => t ^ (n + 1) * g t) =ᶠ[𝓝 (0 : ℂ)]
              fun t => t ^ n * ((n + 1 : ℂ) * g t + t * deriv g t) := by
            filter_upwards [hg.eventually_analyticAt] with t ht
            have hd : deriv (fun s : ℂ => s ^ (n + 1) * g s) t =
                ((n + 1 : ℕ) : ℂ) * t ^ (n + 1 - 1) * g t + t ^ (n + 1) * deriv g t :=
              ((hasDerivAt_pow (n + 1) t).mul ht.differentiableAt.hasDerivAt).deriv
            rw [hd]; simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring
          have hg' : AnalyticAt ℂ (fun t => (n + 1 : ℂ) * g t + t * deriv g t) 0 :=
            (analyticAt_const.mul hg).add (analyticAt_id.mul hg.deriv)
          constructor
          · intro hjn
            cases j with
            | zero => simp
            | succ j' =>
              rw [iteratedDeriv_succ', hderiv.iteratedDeriv_eq]
              exact (ih j' _ hg').1 (by omega)
          · rw [iteratedDeriv_succ', hderiv.iteratedDeriv_eq, (ih n _ hg').2]
            simp only [zero_mul, add_zero, Nat.factorial_succ, Nat.cast_mul,
              Nat.cast_add, Nat.cast_one]; ring
      have hq0_ne : q w₁₀ ≠ 0 := hqne w₁₀ (mem_closedBall_self hρ.le)
      rcases lt_trichotomy m k with hlt | heq | hgt
      · have hne_m : iteratedDeriv m (fun t => t ^ m * q (w₁₀ + t)) 0 ≠ 0 := by
          rw [(hiter_pow m m _ hq_ana).2]
          exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero m) (by simpa using hq0_ne)
        rw [← hfac_t.iteratedDeriv_eq] at hne_m
        exact absurd (hslice_lt_k m hlt) hne_m
      · exact heq
      · have h0_k : iteratedDeriv k (fun t => t ^ m * q (w₁₀ + t)) 0 = 0 :=
          (hiter_pow m k _ hq_ana).1 hgt
        rw [← hfac_t.iteratedDeriv_eq] at h0_k
        exact absurd h0_k hslice_ne_k
    have harg := argument_principle_power_sum hVo hρ hcbV (fun w hw => (hZ w hw).1)
      hqd hqne hqfac 0
    rw [hZ_eq, Finset.sum_singleton, hμ_eq] at harg
    simpa using harg
  -- Apply Weierstrass preparation & division
  obtain ⟨a, ha_mh, hP_monic, hP_roots, hP_iff, hdiv⟩ :=
    weierstrass_prep_and_div hWo hWconn ⟨⟨mem_ball_self hra₁, mem_ball_self hra₂⟩, mem_ball_self hra₄⟩
      hE₃o hρ hcb_ρ ((hFh_tau_mh j₀ hj₀).mono (prod_mono hWsub Subset.rfl)) hWsph hk_pos hcount
  let P : ((ℂ × ℂ) × ℂ) → ℂ[X] := fun x =>
    Polynomial.X ^ k + ∑ i : Fin k, Polynomial.C (a i x) * Polynomial.X ^ i.val
  have hR_exists : ∀ j ∈ J, ∃ b : Fin k → ((ℂ × ℂ) × ℂ) → ℂ, (∀ i, MultiHolo W (b i)) ∧
      ∀ x ∈ W, ∀ w₁ ∈ A₃, (P x).eval (w₁ - w₁₀) = 0 →
        Fh_tau j (x, w₁) = (∑ i : Fin k, Polynomial.C (b i x) * Polynomial.X ^ i.val).eval (w₁ - w₁₀) :=
    fun j hj => hdiv (Fh_tau j) ((hFh_tau_mh j hj).mono (prod_mono hWsub Subset.rfl))
  choose b_of hb_mh hb_eq using hR_exists
  let R : Fin s → ((ℂ × ℂ) × ℂ) → ℂ[X] := fun j x =>
    if hj : j ∈ J then ∑ i : Fin k, Polynomial.C (b_of j hj i x) * Polynomial.X ^ i.val else 0
  have hR_deg : ∀ j ∈ J, ∀ x, (R j x).natDegree ≤ k - 1 := fun j hj x => by
    simp only [R, hj, dite_true]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  -- Resultant rho lam x = Res(P x, sum_{j in J} lam^j R j x)
  let rho : ℂ → ((ℂ × ℂ) × ℂ) → ℂ := fun lam x =>
    (P x).resultant (∑ j ∈ J, Polynomial.C (lam ^ j.val) * R j x) k (k - 1)
  have hrho_mh : ∀ lam : ℂ, MultiHolo W (rho lam) := fun lam => by
    refine MultiHolo.det fun r c_idx => ?_
    -- Every entry of the Sylvester matrix is 0, 1, a i x, or a linear combination of b_of j hj i x
    have hentry : ∀ (p : ((ℂ × ℂ) × ℂ) → ℂ[X]),
        (∀ m : ℕ, MultiHolo W (fun x => (p x).coeff m)) →
        MultiHolo W (fun x => (P x).sylvester (p x) k (k - 1) r c_idx) := fun p hp => by
      induction c_idx using Fin.addCases with
      | left j =>
        simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
        split_ifs
        · exact hp _
        · exact MultiHolo.const W 0
      | right j =>
        simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
        split_ifs
        · have : ∀ m : ℕ, MultiHolo W (fun x => (P x).coeff m) := fun m => by
            dsimp only [P]
            simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
              Polynomial.coeff_C_mul, mul_ite, mul_one, mul_zero]
            refine (MultiHolo.const W _).add (MultiHolo.sum fun i _ => ?_)
            split_ifs
            · exact ha_mh i
            · exact MultiHolo.const W 0
          exact this _
        · exact MultiHolo.const W 0
    refine hentry _ fun m => ?_
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    refine MultiHolo.sum fun j hj => (MultiHolo.const W _).mul ?_
    simp only [R, hj, dite_true, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    refine MultiHolo.sum fun i _ => ?_
    split_ifs
    · exact hb_mh j hj i
    · exact MultiHolo.const W 0
  have hrho_zero_on_G : ∀ lam : ℂ, ∀ x ∈ W, ∀ w₁ ∈ A₃,
      F ((x.1.1, x.1.2), tau (w₁, x.2)) = 0 → rho lam x = 0 := by
    intro lam x hx w₁ hw₁ hF0
    have hqΩ : ((x.1.1, x.1.2), tau (w₁, x.2)) ∈ Ω := ⟨(hWsub hx).1, hE₃₄sub ⟨hcb_ρ (ball_subset_closedBall hw₁), (hWsub hx).2⟩⟩
    have hFh0 := (hG_iff_Fhat _ hqΩ).mp hF0
    have hP0 : (P x).eval (w₁ - w₁₀) = 0 := (hP_iff x hx w₁ hw₁).mp (hFh0 j₀ hj₀)
    have hQ0 : (∑ j ∈ J, Polynomial.C (lam ^ j.val) * R j x).eval (w₁ - w₁₀) = 0 := by
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hRj := hb_eq j hj x hx w₁ hw₁ hP0
      have hFj := hFh0 j hj
      simp only [Fh_tau] at hRj
      simp only [R, hj, dite_true, ← hRj, hFj, mul_zero]
    have hQdeg : (∑ j ∈ J, Polynomial.C (lam ^ j.val) * R j x).natDegree ≤ k - 1 :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj =>
        (Polynomial.natDegree_C_mul_le _ _).trans (hR_deg j hj x)
    exact (resultant_eq_zero_iff_exists_common_root hk_pos (hP_monic x hx).1 (hP_monic x hx).2 hQdeg).mpr
      ⟨w₁ - w₁₀, hP0, hQ0⟩
  -- Uncountably many u2 ∈ A2 have (u2, tau.symm (w_of u2)) ∈ A2 × (A3 × A4)
  have hTA_unc : ¬ (Pset ∩ (A₂ ×ˢ (A₃ ×ˢ A₄))).Countable :=
    hcond _ ((isOpen_ball.prod (isOpen_ball.prod isOpen_ball)).mem_nhds
      ⟨mem_ball_self hra₂, mem_ball_self hρ, mem_ball_self hra₄⟩)
  -- For every (u2, (w1, w2)) ∈ Pset ∩ (A2 × (A3 × A4)), rho lam (0, u2, w2) = 0 for all w2 ∈ A4
  have hrho_u1_zero_TA : ∀ lam : ℂ, ∀ q ∈ Pset ∩ (A₂ ×ˢ (A₃ ×ˢ A₄)),
      ∀ w₂ ∈ A₄, rho lam ((0, q.1), w₂) = 0 := by
    intro lam ⟨u₂, w₁, w₂⟩ ⟨⟨hu₂E2, hw_eq⟩, hu₂A₂, hw₁A₃, hw₂A₄⟩
    change (w₁, w₂) = tau.symm (w_of u₂ hu₂E2.1) at hw_eq
    have hacc_w : AccPt (w₁, w₂) (𝓟 {w' ∈ A₃ ×ˢ A₄ | F ((0, u₂), tau w') = 0}) := by
      have hacc0 := (hspec u₂ hu₂E2.1).2.1
      have hacc1 : AccPt (w₁, w₂) (𝓟 {w' | tau w' ∈ ΩV ∧ F ((0, u₂), tau w') = 0}) := by
        rw [accPt_iff_nhds] at hacc0 ⊢
        intro N hN
        have hmem : tau '' N ∈ 𝓝 (w_of u₂ hu₂E2.1) := by
          have htw : tau (w₁, w₂) = w_of u₂ hu₂E2.1 := by rw [hw_eq]; simp
          obtain ⟨N₀, hN₀sub, hN₀o, hwN₀⟩ := _root_.mem_nhds_iff.mp hN
          exact Filter.mem_of_superset
            ((tau.toHomeomorph.isOpenMap N₀ hN₀o).mem_nhds ⟨(w₁, w₂), hwN₀, htw⟩)
            (Set.image_mono hN₀sub)
        obtain ⟨y, ⟨hyN, hyΩ, hyF⟩, hyn⟩ := hacc0 _ hmem
        obtain ⟨w', hw'N, rfl⟩ := hyN
        refine ⟨w', ⟨hw'N, hyΩ, hyF⟩, fun he => hyn (by rw [he, hw_eq]; simp)⟩
      rw [accPt_iff_nhds] at hacc1 ⊢
      intro N hN
      obtain ⟨y, ⟨⟨hyN, hyA⟩, _, hyF⟩, hyne⟩ :=
        hacc1 _ (inter_mem hN ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hw₁A₃, hw₂A₄⟩))
      exact ⟨y, ⟨hyN, hyA, hyF⟩, hyne⟩
    have hacc_w₂ : AccPt w₂ (𝓟 {w₂' ∈ A₄ | rho lam ((0, u₂), w₂') = 0}) := by
      rw [accPt_iff_nhds]
      intro N hN
      let S₀ := {w₁' : ℂ | (P ((0, u₂), w₂)).eval (w₁' - w₁₀) = 0}
      have hS₀_fin : (S₀ \ {w₁}).Finite := by
        have hf : S₀.Finite := by
          refine ((P ((0, u₂), w₂)).roots.toFinset.image (· + w₁₀)).finite_toSet.subset ?_
          intro w₁' hw₁'
          refine Finset.mem_image.mpr ⟨w₁' - w₁₀, Multiset.mem_toFinset.mpr
            ((Polynomial.mem_roots (hP_monic ((0, u₂), w₂) ⟨⟨mem_ball_self hra₁, hu₂A₂⟩, hw₂A₄⟩).1.ne_zero).mpr hw₁'), by ring⟩
        exact hf.sdiff
      have hU₀ : IsOpen (S₀ \ {w₁})ᶜ := hS₀_fin.isClosed.isOpen_compl
      have hnbhd : ((S₀ \ {w₁})ᶜ ×ˢ N) ∈ 𝓝 (w₁, w₂) :=
        prod_mem_nhds (hU₀.mem_nhds (by simp)) hN
      obtain ⟨⟨w₁', w₂'⟩, ⟨⟨hw₁'U, hw₂'N⟩, ⟨hw₁'A₃, hw₂'A₄⟩, hF0⟩, hne⟩ :=
        accPt_iff_nhds.mp hacc_w _ hnbhd
      have hw₂'ne : w₂' ≠ w₂ := by
        intro he
        rw [he] at hF0
        have hw₁'S₀ : w₁' ∈ S₀ := by
          have hxW : ((0, u₂), w₂) ∈ W := ⟨⟨mem_ball_self hra₁, hu₂A₂⟩, hw₂A₄⟩
          have hqΩ : ((0, u₂), tau (w₁', w₂)) ∈ Ω :=
            ⟨(hWsub hxW).1, hE₃₄sub ⟨hcb_ρ (ball_subset_closedBall hw₁'A₃), (hWsub hxW).2⟩⟩
          exact (hP_iff _ hxW w₁' hw₁'A₃).mp ((hG_iff_Fhat _ hqΩ).mp hF0 j₀ hj₀)
        have : w₁' = w₁ := by_contra fun h => hw₁'U ⟨hw₁'S₀, h⟩
        exact hne (Prod.ext this he)
      exact ⟨w₂', ⟨hw₂'N, hw₂'A₄, hrho_zero_on_G lam ((0, u₂), w₂')
        ⟨⟨mem_ball_self hra₁, hu₂A₂⟩, hw₂'A₄⟩ w₁' hw₁'A₃ hF0⟩, hw₂'ne⟩
    have hd_rho_w2 : DifferentiableOn ℂ (fun w₂' => rho lam ((0, u₂), w₂')) A₄ := by
      have h1 := (hrho_mh lam).differentiableOn_line (x := ((0, u₂), 0)) (v := ((0, 0), 1)) (S := A₄)
        (fun t ht => by
          simpa using ⟨⟨mem_ball_self hra₁, hu₂A₂⟩, ht⟩)
      simpa using h1
    exact eqOn_zero_1d_of_accPt isOpen_ball (convex_ball w₂₀ ra₄).isPreconnected
      hd_rho_w2 hw₂A₄ hacc_w₂ (fun w₂' hw₂' => hw₂'.2)
  -- By 1D identity principle in u2, rho lam (0, u2, w2) = 0 on all of A2 × A4
  have hrho_u1_zero : ∀ lam : ℂ, ∀ u₂ ∈ A₂, ∀ w₂ ∈ A₄, rho lam ((0, u₂), w₂) = 0 := by
    intro lam u₂ hu₂ w₂ hw₂
    let T_A : Set ℂ := Prod.fst '' (Pset ∩ (A₂ ×ˢ (A₃ ×ˢ A₄)))
    have hTA_unc' : ¬ T_A.Countable := fun hc => hTA_unc <| by
      have hsub : Pset ∩ (A₂ ×ˢ (A₃ ×ˢ A₄)) ⊆
          (fun a : ℂ => if ha : a ∈ E2 then (a, tau.symm (w_of a ha.1)) else (0, (0, 0))) '' T_A := by
        rintro ⟨a, b⟩ ⟨⟨haE2, hb⟩, hA⟩
        exact ⟨a, ⟨(a, b), ⟨⟨haE2, hb⟩, hA⟩, rfl⟩, by
          dsimp only; rw [dif_pos haE2]; exact Prod.ext rfl hb.symm⟩
      exact (hc.image _).mono hsub
    have hd_rho_u2 : DifferentiableOn ℂ (fun u₂' => rho lam ((0, u₂'), w₂)) A₂ := by
      have h1 := (hrho_mh lam).differentiableOn_line (x := ((0, 0), w₂)) (v := ((0, 1), 0)) (S := A₂)
        (fun t ht => by
          simpa using ⟨⟨mem_ball_self hra₁, ht⟩, hw₂⟩)
      simpa using h1
    refine eqOn_zero_1d_of_uncountable isOpen_ball (convex_ball u₂' ra₂).isPreconnected
      hd_rho_u2
      (by rintro _ ⟨q, ⟨_, hq2, _⟩, rfl⟩; exact hq2) hTA_unc'
      (by rintro _ ⟨q, hq, rfl⟩; exact hrho_u1_zero_TA lam q hq w₂ hw₂) u₂ hu₂
  -- Every (u2, w2) ∈ A2 × A4 has a lift w1 ∈ A3 with F ((0, u2), tau (w1, w2)) = 0
  have hlift0 : ∀ u₂ ∈ A₂, ∀ w₂ ∈ A₄, ∃ w₁ ∈ A₃, F ((0, u₂), tau (w₁, w₂)) = 0 := by
    intro u₂ hu₂ w₂ hw₂
    let x : (ℂ × ℂ) × ℂ := ((0, u₂), w₂)
    have hxW : x ∈ W := ⟨⟨mem_ball_self hra₁, hu₂⟩, hw₂⟩
    obtain ⟨r, hPr, hRr⟩ := exists_common_root_of_forall_resultant_lc_eq_zero hk_pos
      (hP_monic x hxW).1 (hP_monic x hxW).2 (fun j hj => hR_deg j hj x) (fun lam => hrho_u1_zero lam u₂ hu₂ w₂ hw₂)
    let w₁ := r + w₁₀
    have hPr_ev : (P x).eval (w₁ - w₁₀) = 0 := by
      simpa [P, w₁] using hPr
    have hw₁A₃ : w₁ ∈ A₃ := hP_roots x hxW w₁ hPr_ev
    refine ⟨w₁, hw₁A₃, ?_⟩
    have hqΩ : ((0, u₂), tau (w₁, w₂)) ∈ Ω :=
      ⟨(hWsub hxW).1, hE₃₄sub ⟨hcb_ρ (ball_subset_closedBall hw₁A₃), (hWsub hxW).2⟩⟩
    rw [hG_iff_Fhat _ hqΩ]
    intro j hj
    have hRj := hb_eq j hj x hxW w₁ hw₁A₃ hPr_ev
    have := hRr j hj
    simp only [R, hj, dite_true, show w₁ - w₁₀ = r by ring] at hRj this
    simpa [Fh_tau, x] using hRj.trans this
  -- Prove rho lam = 0 identically on W for all lam
  have hrho_all_zero : ∀ lam : ℂ, ∀ x ∈ W, rho lam x = 0 := by
    intro lam
    by_contra hne
    push Not at hne
    obtain ⟨x_ne, hx_neW, hx_ne0⟩ := hne
    let reasso2 : (ℂ × (ℂ × ℂ)) ≃L[ℂ] ((ℂ × ℂ) × ℂ) :=
      { toFun := fun p => ((p.1, p.2.1), p.2.2)
        invFun := fun p => (p.1.1, (p.1.2, p.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have hrho_re : MultiHolo (A₁ ×ˢ (A₂ ×ˢ A₄)) (fun p => rho lam (reasso2 p)) :=
      ((hrho_mh lam).comp_affine 0 reasso2.toContinuousLinearMap (V := A₁ ×ˢ (A₂ ×ˢ A₄))
        (fun p hp => by
          change 0 + reasso2 p ∈ W
          rw [zero_add]
          exact ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)).congr (isOpen_ball.prod (isOpen_ball.prod isOpen_ball))
        (fun p _ => by simp)
    obtain ⟨m, rho_t, hrho_t_mh, hrho_t_eq, ⟨u₂₀, w₂₀'⟩, ⟨hu₂₀A₂, hw₂₀'A₄⟩, hrho_t_ne⟩ :=
      hrho_re.factor_first_var (isOpen_ball.prod isOpen_ball) hra₁
        ⟨x_ne.1.1, hx_neW.1.1, (x_ne.1.2, x_ne.2), ⟨hx_neW.1.2, hx_neW.2⟩, by simpa [reasso2] using hx_ne0⟩
    obtain ⟨w₁_l, hw₁_lA₃, hF_l0⟩ := hlift0 u₂₀ hu₂₀A₂ w₂₀' hw₂₀'A₄
    let p_l : (ℂ × ℂ) × (ℂ × ℂ) := ((0, u₂₀), tau (w₁_l, w₂₀'))
    have hp_lΩ : p_l ∈ Ω := by
      have hxW : ((0, u₂₀), w₂₀') ∈ W := ⟨⟨mem_ball_self hra₁, hu₂₀A₂⟩, hw₂₀'A₄⟩
      exact ⟨(hWsub hxW).1, hE₃₄sub ⟨hcb_ρ (ball_subset_closedBall hw₁_lA₃), (hWsub hxW).2⟩⟩
    have hnbhd_o : IsOpen ((A₁ ×ˢ A₂) ×ˢ (tau '' (A₃ ×ˢ A₄))) :=
      (isOpen_ball.prod isOpen_ball).prod (tau.toHomeomorph.isOpenMap _ (isOpen_ball.prod isOpen_ball))
    have hp_l_nbhd : p_l ∈ (A₁ ×ˢ A₂) ×ˢ (tau '' (A₃ ×ˢ A₄)) :=
      ⟨⟨mem_ball_self hra₁, hu₂₀A₂⟩, (w₁_l, w₂₀'), ⟨hw₁_lA₃, hw₂₀'A₄⟩, rfl⟩
    let phi_t : (ℂ × ℂ) × (ℂ × ℂ) → ℂ := fun q => rho_t (q.1.1, (q.1.2, (tau.symm q.2).2))
    have hcont_phi : ContinuousAt phi_t p_l :=
      (hrho_t_mh.1.comp (by fun_prop : Continuous (fun q : (ℂ × ℂ) × (ℂ × ℂ) =>
        (q.1.1, (q.1.2, (tau.symm q.2).2)))).continuousOn
        (fun q hq => by
          obtain ⟨⟨h1, h2⟩, ⟨w', ⟨_, hw₂'⟩, hweq⟩⟩ := hq
          rw [← hweq]; simp only [ContinuousLinearEquiv.symm_apply_apply]; exact ⟨h1, h2, hw₂'⟩)).continuousAt (hnbhd_o.mem_nhds hp_l_nbhd)
    have hopen_ne : IsOpen (((A₁ ×ˢ A₂) ×ˢ (tau '' (A₃ ×ˢ A₄))) ∩ {q | phi_t q ≠ 0}) :=
      (hrho_t_mh.1.comp (by fun_prop : Continuous (fun q : (ℂ × ℂ) × (ℂ × ℂ) =>
        (q.1.1, (q.1.2, (tau.symm q.2).2)))).continuousOn
        (fun q hq => by
          obtain ⟨⟨h1, h2⟩, ⟨w', ⟨_, hw₂'⟩, hweq⟩⟩ := hq
          rw [← hweq]; simp only [ContinuousLinearEquiv.symm_apply_apply]; exact ⟨h1, h2, hw₂'⟩)).isOpen_inter_preimage hnbhd_o
        isClosed_singleton.isOpen_compl
    have hp_l_ne : phi_t p_l ≠ 0 := by
      simpa [phi_t, p_l] using hrho_t_ne
    obtain ⟨q, ⟨⟨⟨hq1, hq2⟩, ⟨⟨wq1, wq2⟩, ⟨hwq1, hwq2⟩, hwq_eq⟩⟩, hq_phi_ne⟩, _, hqu1_ne, hqF0⟩ :=
      mem_closure_iff.mp (hG_dense p_l hp_lΩ hF_l0) _ hopen_ne ⟨hp_l_nbhd, hp_l_ne⟩
    have hq_rho0 : rho lam ((q.1.1, q.1.2), wq2) = 0 :=
      hrho_zero_on_G lam ((q.1.1, q.1.2), wq2) ⟨⟨hq1, hq2⟩, hwq2⟩ wq1 hwq1 (by simpa [hwq_eq] using hqF0)
    have := hrho_t_eq q.1.1 hq1 (q.1.2, wq2) ⟨hq2, hwq2⟩
    change rho lam ((q.1.1, q.1.2), wq2) = q.1.1 ^ m * rho_t (q.1.1, (q.1.2, wq2)) at this
    rw [hq_rho0] at this
    have hzero : rho_t (q.1.1, (q.1.2, wq2)) = 0 :=
      (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero m hqu1_ne)
    exact hq_phi_ne (by simpa [phi_t, ← hwq_eq] using hzero)
  -- Pick u1 != 0 and two distinct w2, w2' in A4 to contradict hsub
  let u₁_f : ℂ := (ra₁ / 2 : ℂ)
  have hu₁_fA₁ : u₁_f ∈ A₁ := by simp [A₁, u₁_f, abs_of_pos hra₁]; linarith
  have hu₁_f_ne : u₁_f ≠ 0 := div_ne_zero (by exact_mod_cast hra₁.ne') (by norm_num)
  let w₂₁ : ℂ := w₂₀
  let w₂₂ : ℂ := w₂₀ + (ra₄ / 2 : ℂ)
  have hw₂₁A₄ : w₂₁ ∈ A₄ := mem_ball_self hra₄
  have hw₂₂A₄ : w₂₂ ∈ A₄ := by simp [A₄, w₂₂, mem_ball, dist_eq_norm, abs_of_pos hra₄]; linarith
  have hlift : ∀ w₂ ∈ A₄, ∃ w₁ ∈ A₃, F ((u₁_f, u₂'), tau (w₁, w₂)) = 0 := by
    intro w₂ hw₂
    let x : (ℂ × ℂ) × ℂ := ((u₁_f, u₂'), w₂)
    have hxW : x ∈ W := ⟨⟨hu₁_fA₁, mem_ball_self hra₂⟩, hw₂⟩
    obtain ⟨r, hPr, hRr⟩ := exists_common_root_of_forall_resultant_lc_eq_zero hk_pos
      (hP_monic x hxW).1 (hP_monic x hxW).2 (fun j hj => hR_deg j hj x) (fun lam => hrho_all_zero lam x hxW)
    let w₁ := r + w₁₀
    have hPr_ev : (P x).eval (w₁ - w₁₀) = 0 := by
      simpa [P, w₁] using hPr
    have hw₁A₃ : w₁ ∈ A₃ := hP_roots x hxW w₁ hPr_ev
    refine ⟨w₁, hw₁A₃, ?_⟩
    have hqΩ : ((u₁_f, u₂'), tau (w₁, w₂)) ∈ Ω :=
      ⟨(hWsub hxW).1, hE₃₄sub ⟨hcb_ρ (ball_subset_closedBall hw₁A₃), (hWsub hxW).2⟩⟩
    rw [hG_iff_Fhat _ hqΩ]
    intro j hj
    have hRj := hb_eq j hj x hxW w₁ hw₁A₃ hPr_ev
    have := hRr j hj
    simp only [R, hj, dite_true, show w₁ - w₁₀ = r by ring] at hRj this
    simpa [Fh_tau, x] using hRj.trans this
  obtain ⟨w₁₁, hw₁₁A₃, hF1⟩ := hlift w₂₁ hw₂₁A₄
  obtain ⟨w₁₂, hw₁₂A₃, hF2⟩ := hlift w₂₂ hw₂₂A₄
  have hw₂₁E₄ : w₂₁ ∈ E₄ :=
    (hWsub (show ((u₁_f, u₂'), w₂₁) ∈ W from ⟨⟨hu₁_fA₁, mem_ball_self hra₂⟩, hw₂₁A₄⟩)).2
  have hw₂₂E₄ : w₂₂ ∈ E₄ :=
    (hWsub (show ((u₁_f, u₂'), w₂₂) ∈ W from ⟨⟨hu₁_fA₁, mem_ball_self hra₂⟩, hw₂₂A₄⟩)).2
  have heq := hsub (u₁_f, u₂')
    (hWsub (show ((u₁_f, u₂'), w₂₁) ∈ W from ⟨⟨hu₁_fA₁, mem_ball_self hra₂⟩, hw₂₁A₄⟩)).1 hu₁_f_ne
    ⟨hE₃₄sub ⟨hcb_ρ (ball_subset_closedBall hw₁₁A₃), hw₂₁E₄⟩, hF1⟩
    ⟨hE₃₄sub ⟨hcb_ρ (ball_subset_closedBall hw₁₂A₃), hw₂₂E₄⟩, hF2⟩
  have htau_eq := congr_arg tau.symm heq
  simp only [ContinuousLinearEquiv.symm_apply_apply] at htau_eq
  have : (ra₄ / 2 : ℂ) = 0 := by simpa [w₂₁, w₂₂] using congr_arg Prod.snd htau_eq
  have : (ra₄ / 2 : ℝ) = 0 := by exact_mod_cast this
  linarith

/-! ### Section 6: Main theorem H4 -/

private noncomputable def cn2Equiv : Cn 2 ≃L[ℂ] (ℂ × ℂ) :=
  { toFun := fun z => (z 0, z 1)
    invFun := fun p => ![p.1, p.2]
    left_inv := fun z => by ext i; fin_cases i <;> rfl
    right_inv := fun ⟨_, _⟩ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

private theorem h4_prod :
    ∀ (U_X U_Y Z_X D : Set (ℂ × ℂ)) (φ : ℂ × ℂ → ℂ × ℂ),
      IsOpen U_X → IsOpen U_Y → IsOpen D → D ⊆ U_X \ Z_X →
      LocalZeros U_X Z_X → U_X ⊆ closure (U_X \ Z_X) →
      ContDiffOn ℂ ω φ D →
      let G_loc : Set ((ℂ × ℂ) × (ℂ × ℂ)) :=
        (U_X ×ˢ U_Y) ∩ closure {p : (ℂ × ℂ) × (ℂ × ℂ) | p.1 ∈ D ∧ φ p.1 = p.2}
      LocalZeros (U_X ×ˢ U_Y) G_loc →
      (∀ z ∈ U_X \ Z_X, ({w : ℂ × ℂ | w ∈ U_Y ∧ (z, w) ∈ G_loc}).Subsingleton) →
      {z : ℂ × ℂ | z ∈ U_X ∧
        ∃ w ∈ U_Y, AccPt w (𝓟 {w' : ℂ × ℂ | w' ∈ U_Y ∧ (z, w') ∈ G_loc})}.Countable := by
  intro U_X U_Y Z_X D φ hUXo hUYo _ hDsub hZXlz hUXdense _ G_loc hGlz hsub
  let S : Set (ℂ × ℂ) := {z ∈ U_X | ∃ w ∈ U_Y, AccPt w (𝓟 {w' ∈ U_Y | (z, w') ∈ G_loc})}
  -- Cover G_loc by countably many polydiscs with rational centers/radii
  let ratC : ℚ × ℚ → ℂ := fun q => (q.1 : ℂ) + (q.2 : ℂ) * I
  let QBall : (ℚ × ℚ) × ℚ → Set ℂ := fun p => ball (ratC p.1) (p.2 : ℝ)
  have hQBall_basis : ∀ {O : Set ℂ} {z : ℂ}, IsOpen O → z ∈ O →
      ∃ p : (ℚ × ℚ) × ℚ, 0 < (p.2 : ℝ) ∧ z ∈ QBall p ∧ QBall p ⊆ O := by
    intro O z hOo hzO
    obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.mp hOo z hzO
    obtain ⟨rq, hrq1, hrq2⟩ := exists_rat_btwn (show r / 4 < r / 2 by linarith)
    obtain ⟨xq, hxq1, hxq2⟩ := exists_rat_btwn (show z.re - rq / 4 < z.re + rq / 4 by linarith)
    obtain ⟨yq, hyq1, hyq2⟩ := exists_rat_btwn (show z.im - rq / 4 < z.im + rq / 4 by linarith)
    refine ⟨((xq, yq), rq), by linarith, ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm]
      have hre : |(z - ratC (xq, yq)).re| < rq / 4 := by
        simp [ratC, abs_lt]; constructor <;> linarith
      have him : |(z - ratC (xq, yq)).im| < rq / 4 := by
        simp [ratC, abs_lt]; constructor <;> linarith
      calc ‖z - ratC (xq, yq)‖ ≤ |(z - ratC (xq, yq)).re| + |(z - ratC (xq, yq)).im| :=
            Complex.norm_le_abs_re_add_abs_im _
        _ < rq / 4 + rq / 4 := add_lt_add hre him
        _ < rq := by linarith
    · intro w hw
      refine hrb (mem_ball.mpr ?_)
      have h1 : dist w (ratC (xq, yq)) < rq := mem_ball.mp hw
      have h2 : dist (ratC (xq, yq)) z < rq / 2 := by
        rw [dist_eq_norm]
        have hre : |(ratC (xq, yq) - z).re| < rq / 4 := by
          simp [ratC, abs_lt]; constructor <;> linarith
        have him : |(ratC (xq, yq) - z).im| < rq / 4 := by
          simp [ratC, abs_lt]; constructor <;> linarith
        calc ‖ratC (xq, yq) - z‖ ≤ |(ratC (xq, yq) - z).re| + |(ratC (xq, yq) - z).im| :=
              Complex.norm_le_abs_re_add_abs_im _
          _ < rq / 4 + rq / 4 := add_lt_add hre him
          _ = rq / 2 := by ring
      calc dist w z ≤ dist w (ratC (xq, yq)) + dist (ratC (xq, yq)) z := dist_triangle _ _ _
        _ < rq + rq / 2 := add_lt_add h1 h2
        _ < r := by linarith
  let Idx := ((ℚ × ℚ) × ℚ) × ((ℚ × ℚ) × ℚ) × ((ℚ × ℚ) × ℚ) × ((ℚ × ℚ) × ℚ)
  let poly : Idx → Set ((ℂ × ℂ) × (ℂ × ℂ)) :=
    fun ⟨p₁, p₂, p₃, p₄⟩ => (QBall p₁ ×ˢ QBall p₂) ×ˢ (QBall p₃ ×ˢ QBall p₄)
  let good : Idx → Prop := fun idx =>
    0 < (idx.1.2 : ℝ) ∧ 0 < (idx.2.1.2 : ℝ) ∧ 0 < (idx.2.2.1.2 : ℝ) ∧ 0 < (idx.2.2.2.2 : ℝ) ∧
    (QBall idx.1 ×ˢ QBall idx.2.1) ⊆ U_X ∧
    (QBall idx.2.2.1 ×ˢ QBall idx.2.2.2) ⊆ U_Y ∧
    (∃ (r : ℕ) (Ψ : ℂ × ℂ → Cn r), ContDiffOn ℂ ω Ψ (QBall idx.1 ×ˢ QBall idx.2.1) ∧
      ∀ z ∈ QBall idx.1 ×ˢ QBall idx.2.1, z ∈ Z_X ↔ Ψ z = 0) ∧
    (∃ (s : ℕ) (F : (ℂ × ℂ) × (ℂ × ℂ) → Cn s), ContDiffOn ℂ ω F (poly idx) ∧
      ∀ p ∈ poly idx, p ∈ G_loc ↔ F p = 0)
  have hS_sub : S ⊆ ⋃ idx : {i : Idx // good i},
      {z ∈ QBall idx.1.1 ×ˢ QBall idx.1.2.1 |
        ∃ w ∈ QBall idx.1.2.2.1 ×ˢ QBall idx.1.2.2.2,
          AccPt w (𝓟 {w' ∈ QBall idx.1.2.2.1 ×ˢ QBall idx.1.2.2.2 | (z, w') ∈ G_loc})} := by
    rintro z ⟨hzU, w, hwU, hacc⟩
    have hzwG : (z, w) ∈ G_loc := by
      refine ⟨⟨hzU, hwU⟩, mem_closure_iff.mpr fun N hNo hzwN => ?_⟩
      obtain ⟨N₁, N₂, _, hN₂o, hzN₁, hwN₂, hprod⟩ := isOpen_prod_iff.mp hNo z w hzwN
      obtain ⟨w', ⟨hw'N₂, _, hw'G⟩, _⟩ := accPt_iff_nhds.mp hacc N₂ (hN₂o.mem_nhds hwN₂)
      exact mem_closure_iff.mp hw'G.2 N hNo (hprod ⟨hzN₁, hw'N₂⟩)
    obtain ⟨W₁, r, Ψ, hW₁o, hzW₁, hW₁U, hΨ, hΨiff⟩ := hZXlz z hzU
    obtain ⟨W₂, s, F, hW₂o, hzwW₂, hW₂U, hF, hFiff⟩ := hGlz (z, w) hzwG.1
    obtain ⟨A, B, hAo, hBo, hzA, hwB, hAB⟩ := isOpen_prod_iff.mp hW₂o z w hzwW₂
    obtain ⟨A₁, A₂, hA₁o, hA₂o, hz1, hz2, hA₁₂⟩ := isOpen_prod_iff.mp (hW₁o.inter hAo) z.1 z.2 ⟨hzW₁, hzA⟩
    obtain ⟨B₁, B₂, hB₁o, hB₂o, hw1, hw2, hB₁₂⟩ := isOpen_prod_iff.mp (hUYo.inter hBo) w.1 w.2 ⟨hwU, hwB⟩
    obtain ⟨p₁, hp₁r, hp₁z, hp₁s⟩ := hQBall_basis hA₁o hz1
    obtain ⟨p₂, hp₂r, hp₂z, hp₂s⟩ := hQBall_basis hA₂o hz2
    obtain ⟨p₃, hp₃r, hp₃w, hp₃s⟩ := hQBall_basis hB₁o hw1
    obtain ⟨p₄, hp₄r, hp₄w, hp₄s⟩ := hQBall_basis hB₂o hw2
    have hXsub : QBall p₁ ×ˢ QBall p₂ ⊆ W₁ ∩ A := fun q hq => hA₁₂ ⟨hp₁s hq.1, hp₂s hq.2⟩
    have hYsub : QBall p₃ ×ˢ QBall p₄ ⊆ U_Y ∩ B := fun q hq => hB₁₂ ⟨hp₃s hq.1, hp₄s hq.2⟩
    have hgood : good (p₁, p₂, p₃, p₄) :=
      ⟨hp₁r, hp₂r, hp₃r, hp₄r,
        fun q hq => hW₁U (hXsub hq).1,
        fun q hq => (hYsub hq).1,
        ⟨r, Ψ, hΨ.mono (fun q hq => (hXsub hq).1), fun q hq => hΨiff q (hXsub hq).1⟩,
        ⟨s, F, hF.mono (fun q hq => hAB ⟨(hXsub hq.1).2, (hYsub hq.2).2⟩),
          fun q hq => hFiff q (hAB ⟨(hXsub hq.1).2, (hYsub hq.2).2⟩)⟩⟩
    refine mem_iUnion.mpr ⟨⟨(p₁, p₂, p₃, p₄), hgood⟩, ⟨hp₁z, hp₂z⟩, w, ⟨hp₃w, hp₄w⟩, ?_⟩
    rw [accPt_iff_nhds] at hacc ⊢
    intro N hN
    obtain ⟨w', ⟨⟨hw'N, hw'P⟩, hw'U, hw'G⟩, hw'ne⟩ :=
      hacc _ (inter_mem hN ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hp₃w, hp₄w⟩))
    exact ⟨w', ⟨hw'N, hw'P, hw'G⟩, hw'ne⟩
  refine (countable_iUnion fun ⟨⟨p₁, p₂, p₃, p₄⟩, hp₁r, hp₂r, hp₃r, hp₄r, hXsub, hYsub,
      ⟨r, Ψ, hΨ, hΨiff⟩, ⟨s, F, hF, hFiff⟩⟩ => ?_).mono hS_sub
  let BX := QBall p₁ ×ˢ QBall p₂
  let BY := QBall p₃ ×ˢ QBall p₄
  let S' := {z ∈ BX | ∃ w ∈ BY, AccPt w (𝓟 {w' ∈ BY | (z, w') ∈ G_loc})}
  by_contra hS'_unc
  have hS'_sub_Z : S' ⊆ BX ∩ Z_X := by
    intro z ⟨hzBX, w, _, hacc⟩
    refine ⟨hzBX, ?_⟩
    by_contra hnotZ
    refine not_accPt_of_subsingleton ((hsub z ⟨hXsub hzBX, hnotZ⟩).anti ?_) w hacc
    rintro w' ⟨hw'BY, hw'G⟩
    exact ⟨hYsub hw'BY, hw'G⟩
  have hBXo : IsOpen BX := isOpen_ball.prod isOpen_ball
  have hBXconn : IsPreconnected BX := (convex_ball _ _).isPreconnected.prod (convex_ball _ _).isPreconnected
  have hBYo : IsOpen BY := isOpen_ball.prod isOpen_ball
  -- Pick nonzero coordinate psi of Psi on BX
  have hex_i : ∃ i : Fin r, ∃ z ∈ BX, Ψ z i ≠ 0 := by
    have hctr : (ratC p₁.1, ratC p₂.1) ∈ BX :=
      ⟨mem_ball_self hp₁r, mem_ball_self hp₂r⟩
    obtain ⟨z, hzBX, _, hznotZ⟩ :=
      mem_closure_iff.mp (hUXdense (hXsub hctr)) BX hBXo hctr
    have hne : Ψ z ≠ 0 := fun h0 => hznotZ ((hΨiff z hzBX).mpr h0)
    by_contra hall; push Not at hall
    exact hne (funext fun i => hall i z hzBX)
  obtain ⟨i₀, zi₀, hzi₀, hΨi₀⟩ := hex_i
  let ψ : ℂ × ℂ → ℂ := fun z => Ψ z i₀
  have hψ_cd : ContDiffOn ℂ ω ψ BX := (contDiff_apply ℂ ℂ i₀).comp_contDiffOn hΨ
  -- Stratify S' by minimal (a, b) with pd1^a pd2^b psi z != 0
  have hord : ∀ z ∈ S', ∃ ab : ℕ × ℕ, 0 < ab.1 + ab.2 ∧ pd1^[ab.1] (pd2^[ab.2] ψ) z ≠ 0 ∧
      ∀ a' b' : ℕ, a' + b' < ab.1 + ab.2 → pd1^[a'] (pd2^[b'] ψ) z = 0 := by
    intro z hz
    have hz0 : ψ z = 0 := congr_fun ((hΨiff z (hS'_sub_Z hz).1).mp (hS'_sub_Z hz).2) i₀
    obtain ⟨a, b, h1, h2, h3⟩ := exists_min_pd_order hBXo hBXconn hψ_cd ⟨zi₀, hzi₀, hΨi₀⟩ (hS'_sub_Z hz).1 hz0
    exact ⟨(a, b), h1, h2, h3⟩
  choose ab_of hab_spec using hord
  have hex_ab : ∃ ab : ℕ × ℕ, ¬ {z ∈ S' | ∃ h : z ∈ S', ab_of z h = ab}.Countable := by
    by_contra hall; push Not at hall
    refine hS'_unc ((countable_iUnion hall).mono ?_)
    intro z hz
    exact mem_iUnion.mpr ⟨ab_of z hz, ⟨hz, hz, rfl⟩⟩
  obtain ⟨⟨a, b⟩, hSab_unc⟩ := hex_ab
  let Sab := {z ∈ S' | ∃ h : z ∈ S', ab_of z h = (a, b)}
  obtain ⟨z₀, hz₀Sab, hcond⟩ := exists_condensation_point hSab_unc
  have hpos : 0 < a + b := by
    have := (hab_spec z₀ hz₀Sab.1).1; rw [hz₀Sab.2.choose_spec] at this; exact this
  -- Swap coordinates if a = 0 so we may assume a ≥ 1
  let sw : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
    if 0 < a then ContinuousLinearEquiv.refl ℂ (ℂ × ℂ) else ContinuousLinearEquiv.prodComm ℂ ℂ ℂ
  have hcurve : ∃ (h : ℂ × ℂ → ℂ), ContDiffOn ℂ ω h (sw.symm '' BX) ∧
      (∀ z ∈ Sab, h (sw.symm z) = 0 ∧ pd1 h (sw.symm z) ≠ 0) := by
    by_cases ha : 0 < a
    · refine ⟨pd1^[a - 1] (pd2^[b] ψ), ?_, fun z ⟨hzS', _, hzab⟩ => ?_⟩
      · simpa [sw, ha] using contDiffOn_iter_pd hBXo hψ_cd (a - 1) b
      · have hs := hab_spec z hzS'; rw [hzab] at hs
        have hsucc : pd1 (pd1^[a - 1] (pd2^[b] ψ)) z = pd1^[a] (pd2^[b] ψ) z := by
          rw [← Function.iterate_succ_apply' pd1 (a - 1) (pd2^[b] ψ), show (a - 1).succ = a by omega]
        refine ⟨by simpa [sw, ha] using hs.2.2 (a - 1) b (by omega), ?_⟩
        simpa [sw, ha, hsucc] using hs.2.1
    · have ha0 : a = 0 := by omega
      have hb : 0 < b := by omega
      have hψsw : ContDiffOn ℂ ω (ψ ∘ sw) (sw.symm '' BX) :=
        hψ_cd.comp (sw.contDiff.contDiffOn) (fun _ ⟨w, hw, he⟩ => by rw [← he]; simpa using hw)
      have hsw_o : IsOpen (sw.symm '' BX) := sw.symm.toHomeomorph.isOpenMap _ hBXo
      refine ⟨pd1^[b - 1] (ψ ∘ sw), contDiffOn_iter_pd hsw_o hψsw (b - 1) 0,
        fun z ⟨hzS', _, hzab⟩ => ?_⟩
      have hs := hab_spec z hzS'; rw [hzab, ha0] at hs
      have hpd_eq : ∀ (m : ℕ), EqOn (pd1^[m] (ψ ∘ sw)) ((pd2^[m] ψ) ∘ sw) (sw.symm '' BX) := by
        intro m
        induction m with
        | zero => intro w _; rfl
        | succ m ihm =>
          intro w hw
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          have hev : pd1^[m] (ψ ∘ sw) =ᶠ[𝓝 w] (pd2^[m] ψ) ∘ sw := by
            filter_upwards [hsw_o.mem_nhds hw] with q hq
            exact ihm hq
          have hsw_w : sw w ∈ BX := by obtain ⟨x, hx, rfl⟩ := hw; simpa using hx
          have hd : DifferentiableAt ℂ (pd2^[m] ψ) (sw w) :=
            ((contDiffOn_iter_pd hBXo hψ_cd 0 m).differentiableOn (by simp)).differentiableAt (hBXo.mem_nhds hsw_w)
          have hfc := (hd.hasFDerivAt.comp w sw.hasFDerivAt).fderiv
          change fderiv ℂ (pd1^[m] (ψ ∘ sw)) w (1, 0) = fderiv ℂ (pd2^[m] ψ) (sw w) (0, 1)
          rw [hev.fderiv_eq, hfc]
          simp [sw, ha]
      refine ⟨by simpa [hpd_eq (b - 1) ⟨z, (hS'_sub_Z hzS').1, rfl⟩] using hs.2.2 0 (b - 1) (by omega), ?_⟩
      have hsucc := hpd_eq b ⟨z, (hS'_sub_Z hzS').1, rfl⟩
      have hsucc' : pd1 (pd1^[b - 1] (ψ ∘ sw)) (sw.symm z) = pd2^[b] ψ z := by
        rw [show b = (b - 1) + 1 by omega, Function.iterate_succ_apply'] at hsucc
        simpa [show (b - 1) + 1 = b by omega] using hsucc
      rw [hsucc']; simpa using hs.2.1
  obtain ⟨h, hh_cd, hh_spec⟩ := hcurve
  let z₀' := sw.symm z₀
  have hBX'_o : IsOpen (sw.symm '' BX) := sw.symm.toHomeomorph.isOpenMap _ hBXo
  have hz₀'_mem : z₀' ∈ sw.symm '' BX := ⟨z₀, (hS'_sub_Z hz₀Sab.1).1, rfl⟩
  have hh0 : h z₀' = 0 := (hh_spec z₀ hz₀Sab).1
  have hpd1_ne : pd1 h z₀' ≠ 0 := (hh_spec z₀ hz₀Sab).2
  -- Holomorphic inverse function theorem on Phi (u1, u2) = (h (u1, u2), u2)
  let Phi : ℂ × ℂ → ℂ × ℂ := fun p => (h p, p.2)
  have hPhi_cd : ContDiffAt ℂ ω Phi z₀' :=
    (hh_cd.contDiffAt (hBX'_o.mem_nhds hz₀'_mem)).prodMk contDiffAt_snd
  let d₁ : ℂ := pd1 h z₀'
  let d₂ : ℂ := pd2 h z₀'
  let eL : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
    { toFun := fun v => (d₁ * v.1 + d₂ * v.2, v.2)
      invFun := fun u => (d₁⁻¹ * (u.1 - d₂ * u.2), u.2)
      left_inv := fun ⟨v₁, v₂⟩ => Prod.ext (by dsimp; field_simp [show d₁ ≠ 0 from hpd1_ne]; ring) rfl
      right_inv := fun ⟨u₁, u₂⟩ => Prod.ext (by dsimp; field_simp [show d₁ ≠ 0 from hpd1_ne]; ring) rfl
      map_add' := fun _ _ => Prod.ext (by dsimp; ring) rfl
      map_smul' := fun _ _ => Prod.ext (by dsimp; ring) rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hPhi_deriv : HasStrictFDerivAt Phi eL.toContinuousLinearMap z₀' := by
    have hhd := ((hh_cd.contDiffAt (hBX'_o.mem_nhds hz₀'_mem)).hasStrictFDerivAt (by simp)).prodMk
      (hasStrictFDerivAt_snd (p := z₀'))
    refine hhd.congr_fderiv (ContinuousLinearMap.ext fun v => Prod.ext ?_ ?_)
    · have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
      change fderiv ℂ h z₀' v = d₁ * v.1 + d₂ * v.2
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul]; simp only [d₁, d₂, pd1, pd2, smul_eq_mul, mul_comm]
    · rfl
  let φH : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) := hPhi_deriv.toOpenPartialHomeomorph Phi
  have hφH_inv : φH.symm (0, z₀'.2) = z₀' := by
    simpa [φH, Phi, hh0] using φH.left_inv hPhi_deriv.mem_toOpenPartialHomeomorph_source
  have hφH_symm_ana : AnalyticAt ℂ φH.symm (0, z₀'.2) := by
    obtain ⟨p, hp⟩ := hPhi_cd.analyticAt
    have hp1 : p 1 = (continuousMultilinearCurryFin1 ℂ (ℂ × ℂ) (ℂ × ℂ)).symm eL.toContinuousLinearMap := by
      have hfd := hPhi_deriv.hasFDerivAt.unique hp.hasFDerivAt
      apply (continuousMultilinearCurryFin1 ℂ (ℂ × ℂ) (ℂ × ℂ)).injective
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact ContinuousLinearMap.ext fun v => congr_fun (congr_arg DFunLike.coe hfd.symm) v
    have hsym := φH.hasFPowerSeriesAt_symm (hPhi_deriv.mem_toOpenPartialHomeomorph_source) hp hp1
    simpa [φH, Phi, hh0] using hsym.analyticAt
  have hσ_cd_at : ContDiffAt ℂ ω φH.symm (0, z₀'.2) := hφH_symm_ana.contDiffAt
  obtain ⟨Vσ, hVσsub, hVσo, h0Vσ⟩ := _root_.mem_nhds_iff.mp (hσ_cd_at.eventually (by simp))
  have hσ_cd_on : ContDiffOn ℂ ω φH.symm Vσ :=
    fun x hx => (show ContDiffAt ℂ ω φH.symm x from hVσsub hx).contDiffWithinAt
  have htgt_mem : (0, z₀'.2) ∈ φH.target := by
    simpa [φH, Phi, hh0] using φH.map_source hPhi_deriv.mem_toOpenPartialHomeomorph_source
  let Vall := Vσ ∩ (φH.target ∩ (φH.symm ⁻¹' (sw.symm '' BX)))
  have hVallo : IsOpen Vall :=
    hVσo.inter (φH.continuousOn_symm.isOpen_inter_preimage φH.open_target hBX'_o)
  obtain ⟨C₁o, C₂o, hC₁o, hC₂o, h0C₁, hz₀'C₂, hCprod⟩ :=
    isOpen_prod_iff.mp hVallo 0 z₀'.2 ⟨h0Vσ, htgt_mem, Set.mem_preimage.mpr (by rw [hφH_inv]; exact hz₀'_mem)⟩
  obtain ⟨ρ₁, hρ₁, hρ₁sub⟩ := Metric.isOpen_iff.mp hC₁o 0 h0C₁
  obtain ⟨ρ₂, hρ₂, hρ₂sub⟩ := Metric.isOpen_iff.mp hC₂o z₀'.2 hz₀'C₂
  let C₁ := ball (0 : ℂ) ρ₁
  let C₂ := ball z₀'.2 ρ₂
  let σ : ℂ × ℂ → ℂ × ℂ := sw ∘ φH.symm
  have hσ_cd : ContDiffOn ℂ ω σ (C₁ ×ˢ C₂) :=
    sw.contDiff.contDiffOn.comp (hσ_cd_on.mono fun u hu => (hCprod ⟨hρ₁sub hu.1, hρ₂sub hu.2⟩).1)
      (fun _ _ => mem_univ _)
  have hσ_map : ∀ u ∈ C₁ ×ˢ C₂, σ u ∈ BX := fun u hu => by
    obtain ⟨w, hw, hwe⟩ := (hCprod ⟨hρ₁sub hu.1, hρ₂sub hu.2⟩).2.2
    show sw (φH.symm u) ∈ BX
    rw [← hwe]; simpa using hw
  -- T = {u2 ∈ C2 | σ (0, u2) ∈ Sab} is uncountable
  let T : Set ℂ := {u₂ ∈ C₂ | σ (0, u₂) ∈ Sab}
  have hσ_open : IsOpen (σ '' (C₁ ×ˢ C₂)) := by
    rw [show σ '' (C₁ ×ˢ C₂) = sw '' (φH.symm '' (C₁ ×ˢ C₂)) from Set.image_comp _ _ _]
    exact sw.toHomeomorph.isOpenMap _ (φH.symm.isOpen_image_of_subset_source
      (isOpen_ball.prod isOpen_ball) (fun u hu => (hCprod ⟨hρ₁sub hu.1, hρ₂sub hu.2⟩).2.1))
  have hz₀_in : z₀ ∈ σ '' (C₁ ×ˢ C₂) :=
    ⟨(0, z₀'.2), ⟨mem_ball_self hρ₁, mem_ball_self hρ₂⟩, by
      show sw (φH.symm (0, z₀'.2)) = z₀; rw [hφH_inv]; simp [z₀']⟩
  have hT_unc : ¬ T.Countable := by
    have hunc := hcond _ (hσ_open.mem_nhds hz₀_in)
    intro hTcnt
    refine hunc ((hTcnt.image fun u₂ => σ (0, u₂)).mono ?_)
    rintro z ⟨hzSab, u, huC, rfl⟩
    have hzero : h (φH.symm u) = 0 := by
      simpa [σ] using (hh_spec (σ u) hzSab).1
    have hu1 : u.1 = 0 := by
      have hri := φH.right_inv (hCprod ⟨hρ₁sub huC.1, hρ₂sub huC.2⟩).2.1
      exact (congr_arg Prod.fst hri).symm.trans hzero
    have hsu : (0, u.2) = u := Prod.ext hu1.symm rfl
    exact ⟨u.2, ⟨huC.2, by rw [hsu]; exact hzSab⟩, congr_arg σ hsu⟩
  -- For every j : Fin r, Ψ (σ (0, u2)) j = 0 for all u2 ∈ C2
  have hΨ_u1_zero : ∀ j : Fin r, ∀ u₂ ∈ C₂, Ψ (σ (0, u₂)) j = 0 := fun j u₂ hu₂ =>
    eqOn_zero_1d_of_uncountable isOpen_ball (convex_ball z₀'.2 ρ₂).isPreconnected
      (((contDiff_apply ℂ ℂ j).comp_contDiffOn (hΨ.comp hσ_cd hσ_map)).differentiableOn (by simp)
        |>.comp (differentiableOn_const 0 |>.prodMk differentiableOn_id) (fun t ht => ⟨mem_ball_self hρ₁, ht⟩))
      (fun _ ht => ht.1) hT_unc
      (fun t ht => congr_fun ((hΨiff _ (hS'_sub_Z ht.2.1).1).mp (hS'_sub_Z ht.2.1).2) j)
      u₂ hu₂
  -- Pick some j1 : Fin r with Ψ (σ u) j1 != 0 on C1 × C2
  have hex_j₁ : ∃ j : Fin r, ∃ u ∈ C₁ ×ˢ C₂, Ψ (σ u) j ≠ 0 := by
    obtain ⟨z, ⟨u, hu, rfl⟩, _, hznotZ⟩ :=
      mem_closure_iff.mp (hUXdense (hXsub (hS'_sub_Z hz₀Sab.1).1)) _ hσ_open hz₀_in
    have hne : Ψ (σ u) ≠ 0 := fun h0 => hznotZ ((hΨiff _ (hσ_map u hu)).mpr h0)
    by_contra hall; push Not at hall
    exact hne (funext fun j => hall j u hu)
  obtain ⟨j₁, u₁_w, hu₁_w, hΨj₁_ne⟩ := hex_j₁
  have hΨj₁_mh : MultiHolo (C₁ ×ˢ C₂) (fun u => Ψ (σ u) j₁) :=
    MultiHolo.of_contDiffOn (isOpen_ball.prod isOpen_ball)
      ((contDiff_apply ℂ ℂ j₁).comp_contDiffOn (hΨ.comp hσ_cd hσ_map))
  obtain ⟨mθ, θ, hθ_mh, hθ_eq, u₂_θ, hu₂_θ, hθ_ne⟩ :=
    hΨj₁_mh.factor_first_var isOpen_ball hρ₁ ⟨u₁_w.1, hu₁_w.1, u₁_w.2, hu₁_w.2, hΨj₁_ne⟩
  have hθ_zero_cnt : {u₂ ∈ C₂ | θ (0, u₂) = 0}.Countable := by
    have hθ_diff : DifferentiableOn ℂ (fun u₂ => θ (0, u₂)) C₂ := by
      have h1 := hθ_mh.differentiableOn_line (x := (0, 0)) (v := (0, 1)) (S := C₂)
        (fun t ht => by
          change (0, 0) + t • (0, 1) ∈ C₁ ×ˢ C₂
          simp only [Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, mul_zero, add_zero, mul_one, zero_add]
          exact ⟨mem_ball_self hρ₁, ht⟩)
      simpa using h1
    exact countable_zero_set_1d isOpen_ball (convex_ball z₀'.2 ρ₂).isPreconnected hθ_diff
      ⟨u₂_θ, hu₂_θ, hθ_ne⟩
  have hT'_unc : ¬ (T \ {u₂ ∈ C₂ | θ (0, u₂) = 0}).Countable := fun hc =>
    hT_unc ((hc.union hθ_zero_cnt).mono fun u₂ hu₂ => by
      by_cases h : θ (0, u₂) = 0
      · exact Or.inr ⟨hu₂.1, h⟩
      · exact Or.inl ⟨hu₂, fun hc' => h hc'.2⟩)
  obtain ⟨u₂_c, ⟨⟨hu₂_cC₂, _⟩, hu₂_c_notz⟩, hcond_T⟩ := exists_condensation_point hT'_unc
  have hθ_c_ne : θ (0, u₂_c) ≠ 0 := fun h => hu₂_c_notz ⟨hu₂_cC₂, h⟩
  obtain ⟨C₁'o, C₂'o, hC₁'o, hC₂'o, h0C₁', hu₂_cC₂', hC'sub⟩ :=
    isOpen_prod_iff.mp (hθ_mh.1.isOpen_inter_preimage (isOpen_ball.prod isOpen_ball)
      isClosed_singleton.isOpen_compl) 0 u₂_c ⟨⟨mem_ball_self hρ₁, hu₂_cC₂⟩, hθ_c_ne⟩
  obtain ⟨ρ₁', hρ₁', hρ₁'s⟩ := Metric.isOpen_iff.mp hC₁'o 0 h0C₁'
  obtain ⟨ρ₂', hρ₂', hρ₂'s⟩ := Metric.isOpen_iff.mp hC₂'o u₂_c hu₂_cC₂'
  let C₁' := ball (0 : ℂ) ρ₁'
  let C₂' := ball u₂_c ρ₂'
  have hZ_iff_u1 : ∀ u ∈ C₁' ×ˢ C₂', σ u ∈ Z_X ↔ u.1 = 0 := fun u hu => by
    have hmem := hC'sub ⟨hρ₁'s hu.1, hρ₂'s hu.2⟩
    constructor
    · intro hZ
      have h0 := congr_fun ((hΨiff _ (hσ_map u hmem.1)).mp hZ) j₁
      rw [hθ_eq u.1 hmem.1.1 u.2 hmem.1.2] at h0
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h0).resolve_right hmem.2)
    · intro hu0
      have h0 : u = (0, u.2) := Prod.ext hu0 rfl
      rw [h0, hΨiff _ (hσ_map (0, u.2) (by rw [← h0]; exact hmem.1))]
      exact funext fun j => hΨ_u1_zero j u.2 hmem.1.2
  -- Apply h4_flat to F_flat (u, w) = F (σ u, w) on (C1' × C2') × BY
  let F_flat : (ℂ × ℂ) × (ℂ × ℂ) → Cn s := fun p => F (σ p.1, p.2)
  have hF_flat_cd : ContDiffOn ℂ ω F_flat ((C₁' ×ˢ C₂') ×ˢ BY) :=
    hF.comp ((hσ_cd.comp contDiffOn_fst (fun p hp => (hC'sub ⟨hρ₁'s hp.1.1, hρ₂'s hp.1.2⟩).1)).prodMk contDiffOn_snd)
      (fun p hp => ⟨hσ_map p.1 (hC'sub ⟨hρ₁'s hp.1.1, hρ₂'s hp.1.2⟩).1, hp.2⟩)
  have hflat_dense : ∀ p ∈ (C₁' ×ˢ C₂') ×ˢ BY, F_flat p = 0 →
      p ∈ closure {q ∈ (C₁' ×ˢ C₂') ×ˢ BY | q.1.1 ≠ 0 ∧ F_flat q = 0} := by
    intro p hp hFp0
    have hpG : (σ p.1, p.2) ∈ G_loc :=
      (hFiff (σ p.1, p.2) ⟨hσ_map p.1 (hC'sub ⟨hρ₁'s hp.1.1, hρ₂'s hp.1.2⟩).1, hp.2⟩).mpr hFp0
    rw [_root_.mem_closure_iff]
    intro N hNo hpN
    let N' := N ∩ ((C₁' ×ˢ C₂') ×ˢ BY)
    have hN'o : IsOpen N' := hNo.inter ((isOpen_ball.prod isOpen_ball).prod hBYo)
    have himg_o : IsOpen ((fun q : (ℂ × ℂ) × (ℂ × ℂ) => (σ q.1, q.2)) '' N') := by
      have : IsOpen ((Prod.map σ id) '' N') := by
        have h1 : IsOpen ((Prod.map φH.symm id) '' N') :=
          (φH.symm.prod (OpenPartialHomeomorph.refl (ℂ × ℂ))).isOpen_image_of_subset_source hN'o
            (fun q hq => ⟨(hCprod ⟨hρ₁sub (hC'sub ⟨hρ₁'s hq.2.1.1, hρ₂'s hq.2.1.2⟩).1.1,
              hρ₂sub (hC'sub ⟨hρ₁'s hq.2.1.1, hρ₂'s hq.2.1.2⟩).1.2⟩).2.1, mem_univ _⟩)
        have heq : (Prod.map σ id) '' N' = (Prod.map sw id) '' ((Prod.map φH.symm id) '' N') := by
          rw [Set.image_image]; rfl
        rw [heq]
        exact (sw.toHomeomorph.prodCongr (Homeomorph.refl (ℂ × ℂ))).isOpenMap _ h1
      exact this
    obtain ⟨_, ⟨q, hqN', rfl⟩, hqD, hqφ⟩ :=
      mem_closure_iff.mp hpG.2 _ himg_o ⟨p, ⟨hpN, hp⟩, rfl⟩
    have hq_notZ : σ q.1 ∉ Z_X := (hDsub hqD).2
    have hq_u1 : q.1.1 ≠ 0 := fun h0 => hq_notZ ((hZ_iff_u1 q.1 hqN'.2.1).mpr h0)
    have hqG : (σ q.1, q.2) ∈ G_loc :=
      ⟨⟨hXsub (hσ_map q.1 (hC'sub ⟨hρ₁'s hqN'.2.1.1, hρ₂'s hqN'.2.1.2⟩).1), hYsub hqN'.2.2⟩,
        subset_closure ⟨hqD, hqφ⟩⟩
    have hqF : F_flat q = 0 :=
      (hFiff (σ q.1, q.2) ⟨hσ_map q.1 (hC'sub ⟨hρ₁'s hqN'.2.1.1, hρ₂'s hqN'.2.1.2⟩).1, hqN'.2.2⟩).mp hqG
    exact ⟨q, hqN'.1, hqN'.2, hq_u1, hqF⟩
  have hflat_sub : ∀ u ∈ C₁' ×ˢ C₂', u.1 ≠ 0 →
      ({w ∈ BY | F_flat (u, w) = 0}).Subsingleton := fun u hu hu1 => by
    have hnotZ : σ u ∉ Z_X := fun hZ => hu1 ((hZ_iff_u1 u hu).mp hZ)
    exact (hsub (σ u) ⟨hXsub (hσ_map u (hC'sub ⟨hρ₁'s hu.1, hρ₂'s hu.2⟩).1), hnotZ⟩).anti
      fun w ⟨hwBY, hFw⟩ => ⟨hYsub hwBY,
        (hFiff _ ⟨hσ_map u (hC'sub ⟨hρ₁'s hu.1, hρ₂'s hu.2⟩).1, hwBY⟩).mpr hFw⟩
  have hflat_cnt := h4_flat hρ₁' hρ₂' hp₃r hp₄r hF_flat_cd hflat_dense hflat_sub
  refine hcond_T C₂' (isOpen_ball.mem_nhds (mem_ball_self hρ₂')) (hflat_cnt.mono ?_)
  rintro u₂ ⟨⟨⟨_, hu₂Sab⟩, _⟩, hu₂C₂'⟩
  obtain ⟨_, w, hwBY, hacc⟩ := hu₂Sab.1
  refine ⟨hu₂C₂', w, hwBY, ?_⟩
  rw [accPt_iff_nhds] at hacc ⊢
  intro N hN
  obtain ⟨w', ⟨hw'N, hw'BY, hw'G⟩, hw'ne⟩ := hacc N hN
  exact ⟨w', ⟨hw'N, hw'BY, (hFiff _ ⟨hσ_map (0, u₂) (hC'sub ⟨hρ₁'s (mem_ball_self hρ₁'), hρ₂'s hu₂C₂'⟩).1, hw'BY⟩).mp hw'G⟩, hw'ne⟩

theorem H4_solution :
    ∀ (U_X U_Y Z_X D : Set (Cn 2)) (φ : Cn 2 → Cn 2),
      IsOpen U_X → IsOpen U_Y → IsOpen D → D ⊆ U_X \ Z_X →
      LocalZeros U_X Z_X → U_X ⊆ closure (U_X \ Z_X) →
      ContDiffOn ℂ ω φ D →
      let G_loc : Set (Cn 2 × Cn 2) :=
        (U_X ×ˢ U_Y) ∩ closure {p : Cn 2 × Cn 2 | p.1 ∈ D ∧ φ p.1 = p.2}
      LocalZeros (U_X ×ˢ U_Y) G_loc →
      (∀ z ∈ U_X \ Z_X, ({w : Cn 2 | w ∈ U_Y ∧ (z, w) ∈ G_loc}).Subsingleton) →
      {z : Cn 2 | z ∈ U_X ∧
        ∃ w ∈ U_Y, AccPt w (𝓟 {w' : Cn 2 | w' ∈ U_Y ∧ (z, w') ∈ G_loc})}.Countable := by
  intro U_X U_Y Z_X D φ hUXo hUYo hDo hDsub hZXlz hUXdense hφ G_loc hGlz hsub
  let e := cn2Equiv
  let e2 : (Cn 2 × Cn 2) ≃L[ℂ] ((ℂ × ℂ) × (ℂ × ℂ)) := e.prodCongr e
  let U_X' := e.symm ⁻¹' U_X
  let U_Y' := e.symm ⁻¹' U_Y
  let Z_X' := e.symm ⁻¹' Z_X
  let D' := e.symm ⁻¹' D
  let φ' : ℂ × ℂ → ℂ × ℂ := e ∘ φ ∘ e.symm
  let G_loc' : Set ((ℂ × ℂ) × (ℂ × ℂ)) :=
    (U_X' ×ˢ U_Y') ∩ closure {p : (ℂ × ℂ) × (ℂ × ℂ) | p.1 ∈ D' ∧ φ' p.1 = p.2}
  have hG_eq : G_loc' = e2.symm ⁻¹' G_loc := by
    have himg : {p : (ℂ × ℂ) × (ℂ × ℂ) | p.1 ∈ D' ∧ φ' p.1 = p.2} =
        e2.symm ⁻¹' {p : Cn 2 × Cn 2 | p.1 ∈ D ∧ φ p.1 = p.2} := by
      ext ⟨z, w⟩; simp [D', φ', e2, e.eq_symm_apply]
    have hsym_eq : ∀ z w, e2.symm (z, w) = (e.symm z, e.symm w) := fun z w =>
      e2.symm_apply_eq.mpr (by ext <;> simp [e2])
    have hcl : closure (e2.symm ⁻¹' {p : Cn 2 × Cn 2 | p.1 ∈ D ∧ φ p.1 = p.2}) =
        e2.symm ⁻¹' closure {p : Cn 2 × Cn 2 | p.1 ∈ D ∧ φ p.1 = p.2} :=
      (e2.symm.toHomeomorph.preimage_closure _).symm
    ext ⟨z, w⟩
    simp only [G_loc', G_loc, U_X', U_Y', mem_inter_iff, mem_prod, mem_preimage, himg, hcl, hsym_eq]
  have hcnt := h4_prod U_X' U_Y' Z_X' D' φ'
    (hUXo.preimage e.symm.continuous)
    (hUYo.preimage e.symm.continuous)
    (hDo.preimage e.symm.continuous)
    (fun z hz => hDsub hz)
    (fun z hz => by
      obtain ⟨W, r, F, hWo, hzW, hWU, hF, hiff⟩ := hZXlz (e.symm z) hz
      refine ⟨e.symm ⁻¹' W, r, F ∘ e.symm, hWo.preimage e.symm.continuous, hzW,
        fun w hw => hWU hw, hF.comp e.symm.contDiff.contDiffOn (fun _ hw => hw),
        fun w hw => hiff (e.symm w) hw⟩)
    (fun z hz => by
      have h := hUXdense hz
      rw [_root_.mem_closure_iff] at h ⊢
      intro O hOo hzO
      obtain ⟨x, hxO, hxU, hxZ⟩ := h (e.symm '' O) (e.symm.toHomeomorph.isOpenMap O hOo) ⟨z, hzO, rfl⟩
      obtain ⟨w, hwO, rfl⟩ := hxO
      exact ⟨w, hwO, hxU, hxZ⟩)
    (e.contDiff.contDiffOn.comp (hφ.comp e.symm.contDiff.contDiffOn (fun _ h => h)) (fun _ _ => mem_univ _))
    (fun p hp => by
      rw [show (U_X' ×ˢ U_Y') ∩ closure {p : (ℂ × ℂ) × (ℂ × ℂ) | p.1 ∈ D' ∧ φ' p.1 = p.2} = G_loc' from rfl, hG_eq]
      obtain ⟨W, r, F, hWo, hpW, hWU, hF, hiff⟩ := hGlz (e2.symm p) hp
      refine ⟨e2.symm ⁻¹' W, r, F ∘ e2.symm, hWo.preimage e2.symm.continuous, hpW,
        fun q hq => hWU hq, hF.comp e2.symm.contDiff.contDiffOn (fun _ hq => hq),
        fun q hq => hiff (e2.symm q) hq⟩)
    (fun z hz w₁ hw₁ w₂ hw₂ => by
      change w₁ ∈ U_Y' ∧ (z, w₁) ∈ G_loc' at hw₁
      change w₂ ∈ U_Y' ∧ (z, w₂) ∈ G_loc' at hw₂
      rw [hG_eq] at hw₁ hw₂
      exact e.symm.injective (hsub (e.symm z) hz hw₁ hw₂))
  refine (hcnt.image e.symm).mono ?_
  rintro z ⟨hzU, w, hwU, hacc⟩
  refine ⟨e z, ⟨by simpa [U_X'] using hzU, e w, by simpa [U_Y'] using hwU, ?_⟩, by simp⟩
  rw [accPt_iff_nhds] at hacc ⊢
  intro N hN
  obtain ⟨N₀, hN₀sub, hN₀o, hwN₀⟩ := _root_.mem_nhds_iff.mp hN
  have himg_nhds : e.symm '' N₀ ∈ 𝓝 w :=
    (e.symm.toHomeomorph.isOpenMap N₀ hN₀o).mem_nhds ⟨e w, hwN₀, by simp⟩
  obtain ⟨w', ⟨hw'N, hw'U, hw'G⟩, hw'ne⟩ := hacc (e.symm '' N₀) himg_nhds
  obtain ⟨y, hyN, rfl⟩ := hw'N
  exact ⟨y, ⟨hN₀sub hyN, hw'U, by
    change (e z, y) ∈ G_loc'; rw [hG_eq]; simpa [e2] using hw'G⟩,
    fun he => hw'ne (by rw [he]; simp)⟩

end OMA.Draft_mo_318788_H4

theorem OMA.solution : OMA.R_mo_318788_R1_H2_R1_H1_R1_H1_R1.H4 :=
  OMA.Draft_mo_318788_H4.H4_solution
