import OMAReductions.R_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon_R2_H3_R1

-- 改编自 lefttosolve2/open-math-agents @ 9a3fcaa9，Apache-2.0。
-- 原文件为 Erdos462.erdos_462.R1.H1.R2.H3.R1.H1.R1.lean，沿用 @laurilehtinen 对 OpenAI 证明的移植。
-- 本题将数域上的比较定理与临界线上的分析估计相接。

-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, Apache-2.0)
-- Credit: @laurilehtinen (adapted from OpenAI openai/math under Apache License 2.0)
/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, license Apache-2.0).
Shallow <=4-hypothesis reduction / proof file (<= 512 KiB) for site submission via POST /api/submit.
-/

-- === MOD: OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Rigidity ===
section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks
section
noncomputable section
open Filter Topology
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def ShiftedCrossingCost (E : Type*) [NormedAddCommGroup E] : Prop :=
  ∀ (x y : E), ‖x‖ = 1 → ‖y‖ = 1 → ∀ t u δ : ℝ, 0 < t → 0 < u →
    -(t ^ 2 + u ^ 2) < δ → δ < t ^ 2 + u ^ 2 → ∀ p m : E,
    t + u ≤ max (t * ‖x - p‖ + u * ‖y - p‖ + ‖p‖ * Real.sqrt (t ^ 2 + u ^ 2 + δ))
      (t * ‖x - m‖ + u * ‖-y - m‖ + ‖m‖ * Real.sqrt (t ^ 2 + u ^ 2 - δ))
private theorem exists_positive_direction (L : E →L[ℝ] ℝ) {r : ℝ}
    (hr : 0 ≤ r) (h : r < ‖L‖) : ∃ z : E, r * ‖z‖ < L z := by
  obtain ⟨z, hz⟩ := L.exists_mul_lt_of_lt_opNorm hr h
  rw [Real.norm_eq_abs, lt_abs] at hz
  rcases hz with h | h
  · exact ⟨z, h⟩
  · exact ⟨-z, by simpa using h⟩
private theorem eventually_cost_lt {x y z : E} {f g : E →L[ℝ] ℝ} {t u r : ℝ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hf : HasFDerivAt (‖·‖) f x) (hg : HasFDerivAt (‖·‖) g y)
    (hz : r * ‖z‖ < t * f z + u * g z) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      t * ‖x - ε • z‖ + u * ‖y - ε • z‖ + ‖ε • z‖ * r < t + u := by
  let cost (ε : ℝ) := t * ‖x - ε • z‖ + u * ‖y - ε • z‖ + ε * (‖z‖ * r)
  have dx : HasDerivAt (fun ε : ℝ => ‖x - ε • z‖) (-f z) 0 := by
    simpa [HasLineDerivAt, sub_eq_add_neg] using hf.hasLineDerivAt (-z)
  have dy : HasDerivAt (fun ε : ℝ => ‖y - ε • z‖) (-g z) 0 := by
    simpa [HasLineDerivAt, sub_eq_add_neg] using hg.hasLineDerivAt (-z)
  have hd : HasDerivAt cost (t * -f z + u * -g z + ‖z‖ * r) 0 := by
    simpa [cost, Pi.add_def] using ((dx.const_mul t).add (dy.const_mul u)).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (‖z‖ * r))
  have hs := hd.hasDerivWithinAt (s := Set.Ioi (0 : ℝ)) |>.limsup_slope_le'
    (Set.notMem_Ioi.mpr le_rfl) (show t * -f z + u * -g z + ‖z‖ * r < 0 by linarith)
  filter_upwards [hs, self_mem_nhdsWithin] with ε hε hpos
  have hp : 0 < ε := hpos
  rw [slope_def_field, sub_zero, div_lt_iff₀ hp, zero_mul, sub_lt_zero] at hε
  simpa [cost, norm_smul, Real.norm_eq_abs, abs_of_pos hp, mul_assoc, hx, hy] using hε
theorem ShiftedCrossingCost.smooth_dual {x y : E} {f g : E →L[ℝ] ℝ}
    (cost : ShiftedCrossingCost E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hf : HasFDerivAt (‖·‖) f x) (hg : HasFDerivAt (‖·‖) g y)
    {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    ‖t • f + u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ 2 * (t ^ 2 + u ^ 2) := by
  let A := ‖t • f + u • g‖
  let B := ‖t • f - u • g‖
  let S := t ^ 2 + u ^ 2
  have htf : ‖t • f‖ ≤ t := by
    simpa [norm_smul, Real.norm_eq_abs, abs_of_pos ht] using
      mul_le_mul_of_nonneg_left (hf.le_of_lipschitz lipschitzWith_one_norm) ht.le
  have hug : ‖u • g‖ ≤ u := by
    simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hu] using
      mul_le_mul_of_nonneg_left (hg.le_of_lipschitz lipschitzWith_one_norm) hu.le
  have hA : A ≤ t + u := (norm_add_le _ _).trans (add_le_add htf hug)
  have hB : B ≤ t + u := (norm_sub_le _ _).trans (add_le_add htf hug)
  have hA₀ : 0 ≤ A := norm_nonneg _
  have hB₀ : 0 ≤ B := norm_nonneg _
  have hA₂ : A ^ 2 ≤ 2 * S := by
    dsimp [S]; nlinarith [sq_le_sq' (by linarith : -(t + u) ≤ A) hA, sq_nonneg (t-u)]
  have hB₂ : B ^ 2 ≤ 2 * S := by
    dsimp [S]; nlinarith [sq_le_sq' (by linarith : -(t + u) ≤ B) hB, sq_nonneg (t-u)]
  change A ^ 2 + B ^ 2 ≤ 2 * S
  by_contra! hfail
  let δ := (A ^ 2 - B ^ 2) / 2
  have hmin : -S < δ := by dsimp [δ]; linarith
  have hmax : δ < S := by dsimp [δ]; linarith
  have hplus : Real.sqrt (S + δ) < A := by
    nlinarith [Real.sq_sqrt (show 0 ≤ S + δ by linarith), show S + δ < A ^ 2 by dsimp [δ]; linarith,
      Real.sqrt_nonneg (S + δ)]
  have hminus : Real.sqrt (S - δ) < B := by
    nlinarith [Real.sq_sqrt (show 0 ≤ S - δ by linarith), show S - δ < B ^ 2 by dsimp [δ]; linarith,
      Real.sqrt_nonneg (S - δ)]
  obtain ⟨p, hp⟩ := exists_positive_direction _ (Real.sqrt_nonneg _) hplus
  obtain ⟨m, hm⟩ := exists_positive_direction _ (Real.sqrt_nonneg _) hminus
  have hg' : HasFDerivAt (‖·‖) (-g) (-y) := by
    simpa using hg.hasFDerivAt_norm_smul_neg (show (-1 : ℝ) < 0 by norm_num)
  have ep := eventually_cost_lt hx hy hf hg (t := t) (u := u) (z := p) (by simpa using hp)
  have em := eventually_cost_lt hx (norm_neg y ▸ hy) hf hg' (t := t) (u := u) (z := m)
    (by simpa [sub_eq_add_neg] using hm)
  obtain ⟨ε, h₁, h₂⟩ := (ep.and em).exists
  exact (not_lt_of_ge (cost x y hx hy t u δ ht hu hmin hmax (ε • p) (ε • m)))
    (max_lt h₁ h₂)
end
end
end
section
open Real
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def smoothNormDerivatives (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Set (E →L[ℝ] ℝ) :=
  {f | ∃ x : E, ‖x‖ = 1 ∧ HasFDerivAt (fun z : E => ‖z‖) f x}
theorem smoothNormDerivatives_norm_le_one {f : E →L[ℝ] ℝ}
    (hf : f ∈ smoothNormDerivatives E) : ‖f‖ ≤ 1 := by
  obtain ⟨x, _, hx⟩ := hf
  rw [← hx.fderiv]
  exact NNReal.coe_one ▸ norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_one_norm (E := E))
theorem exists_smoothNormDerivative_gt [FiniteDimensional ℝ E] [Nontrivial E]
    (v : E) {r : ℝ} (hr : r < ‖v‖) :
    ∃ f ∈ smoothNormDerivatives E, r < f v := by
  obtain ⟨x, hxv, hx⟩ := Metric.dense_iff.mp (dense_differentiableAt_norm (E := E))
    v ((‖v‖ - r) / 2) (by linarith)
  change DifferentiableAt ℝ (fun z : E => ‖z‖) x at hx
  have hx0 : x ≠ 0 := fun h => not_differentiableAt_norm_zero E (h ▸ hx)
  let f := fderiv ℝ (fun z : E => ‖z‖) x
  have hmem : f ∈ smoothNormDerivatives E :=
    ⟨‖x‖⁻¹ • x, norm_smul_inv_norm (𝕜 := ℝ) hx0,
      hx.hasFDerivAt.hasFDerivAt_norm_smul_pos (inv_pos.mpr (norm_pos_iff.mpr hx0))⟩
  refine ⟨f, hmem, ?_⟩
  have hdiff : f (x - v) ≤ ‖x - v‖ := calc
    f (x - v) ≤ ‖f (x - v)‖ := le_norm_self _
    _ ≤ ‖f‖ * ‖x - v‖ := f.le_opNorm _
    _ ≤ 1 * ‖x - v‖ := by gcongr; exact smoothNormDerivatives_norm_le_one hmem
    _ = ‖x - v‖ := one_mul _
  rw [map_sub, show f x = ‖x‖ from hx.fderiv_norm_self] at hdiff
  rw [Metric.mem_ball, dist_eq_norm] at hxv
  have htri := norm_sub_norm_le v x
  rw [norm_sub_rev] at htri
  linarith
end
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem mem_closure_convexHull_of_norming {S : Set (E →L[ℝ] ℝ)}
    (hS : ∀ x : E, ∀ r < ‖x‖, ∃ g ∈ S, r < g x) {f : E →L[ℝ] ℝ} (hf : ‖f‖ ≤ 1) :
    f ∈ closure (convexHull ℝ S) := by
  by_contra hout
  obtain ⟨L, r, hsep, hr⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ S).closure isClosed_closure hout
  let L' : Module.Dual ℝ (Module.Dual ℝ E) :=
    L.toLinearMap.comp LinearMap.toContinuousLinearMap.toLinearMap
  let x := (Module.evalEquiv ℝ E).symm L'
  have heval (g : E →L[ℝ] ℝ) : g x = L g :=
    Module.apply_evalEquiv_symm_apply ℝ E g.toLinearMap L'
  have hfx : f x ≤ ‖x‖ := calc
    f x ≤ ‖f x‖ := le_abs_self _
    _ ≤ 1 * ‖x‖ := f.le_of_opNorm_le hf x
    _ = ‖x‖ := one_mul _
  rw [← heval f] at hr
  obtain ⟨g, hg, hrg⟩ := hS x r (hr.trans_le hfx)
  rw [heval g] at hrg
  exact (hsep g (subset_closure (subset_convexHull ℝ S hg))).not_gt hrg
end
section
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem crossingBound_closure_convexHull (S : Set E) (t u C : ℝ)
    (h : ∀ f ∈ S, ∀ g ∈ S, ‖t • f + u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ C)
    {f g : E} (hf : f ∈ closure (convexHull ℝ S)) (hg : g ∈ closure (convexHull ℝ S)) :
    ‖t • f + u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ C := by
  let plus : E × E →ₗ[ℝ] E := t • LinearMap.fst ℝ E E + u • LinearMap.snd ℝ E E
  let minus : E × E →ₗ[ℝ] E := t • LinearMap.fst ℝ E E - u • LinearMap.snd ℝ E E
  let A := {p : E × E | ‖t • p.1 + u • p.2‖ ^ 2 + ‖t • p.1 - u • p.2‖ ^ 2 ≤ C}
  have hsq : ConvexOn ℝ univ (fun x : E ↦ ‖x‖ ^ 2) :=
    convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) 2
  have hplus : ConvexOn ℝ univ (fun p : E × E ↦ ‖plus p‖ ^ 2) := hsq.comp_linearMap plus
  have hminus : ConvexOn ℝ univ (fun p : E × E ↦ ‖minus p‖ ^ 2) := hsq.comp_linearMap minus
  have hc : Convex ℝ A := by
    simpa [A, plus, minus] using (hplus.add hminus).convex_le C
  have hclosed : IsClosed A := isClosed_le (by fun_prop) continuous_const
  have hp : (f, g) ∈ closure (convexHull ℝ (S ×ˢ S)) := by
    rw [convexHull_prod, closure_prod_eq]
    exact ⟨hf, hg⟩
  exact closure_minimal (convexHull_min (fun p hp ↦ h p.1 hp.1 p.2 hp.2) hc) hclosed hp
variable [FiniteDimensional ℝ E] [Nontrivial E]
theorem closure_convexHull_smoothNormDerivatives :
    closure (convexHull ℝ (smoothNormDerivatives E)) = Metric.closedBall 0 1 := by
  apply Subset.antisymm
  · apply closure_minimal _ Metric.isClosed_closedBall
    apply convexHull_min _ (convex_closedBall ..)
    intro f hf
    simpa using smoothNormDerivatives_norm_le_one hf
  · exact fun _ hf ↦ mem_closure_convexHull_of_norming
      (fun x _ hr ↦ exists_smoothNormDerivative_gt x hr) (by simpa using hf)
theorem dualBall_crossingBound_of_smooth (t u : ℝ)
    (h : ∀ (x y : E) (f g : E →L[ℝ] ℝ), ‖x‖ = 1 → ‖y‖ = 1 →
      HasFDerivAt (fun z : E ↦ ‖z‖) f x → HasFDerivAt (fun z : E ↦ ‖z‖) g y →
      ‖t • f + u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ 2 * (t ^ 2 + u ^ 2))
    (f g : E →L[ℝ] ℝ) (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) :
    ‖t • f + u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ 2 * (t ^ 2 + u ^ 2) := by
  apply crossingBound_closure_convexHull (smoothNormDerivatives E) t u
  · rintro a ⟨x, hx, ha⟩ b ⟨y, hy, hb⟩
    exact h x y a b hx hy ha hb
  · simpa [closure_convexHull_smoothNormDerivatives] using hf
  · simpa [closure_convexHull_smoothNormDerivatives] using hg
end
section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
theorem parallelogram_eq_of_le (h : ∀ a b : V,
    ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2)) (x y : V) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  refine le_antisymm (h x y) ?_
  have h' := h (x + y) (x - y)
  have hp : x + y + (x - y) = (2 : ℝ) • x := by rw [two_smul]; abel
  have hm : x + y - (x - y) = (2 : ℝ) • y := by rw [two_smul]; abel
  rw [hp, hm, norm_smul, norm_smul, Real.norm_ofNat] at h'
  linarith
theorem innerProductSpace_of_dualParallelogramLe
    (h : ∀ a b : StrongDual ℝ V,
      ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2)) :
    Nonempty (InnerProductSpace ℝ V) := by
  let : InnerProductSpace ℝ (StrongDual ℝ V) :=
    InnerProductSpace.ofNorm ℝ fun a b ↦ by simpa [sq] using parallelogram_eq_of_le h a b
  let j := NormedSpace.inclusionInDoubleDualLi (E := V) ℝ
  let r := (InnerProductSpace.toDual ℝ (StrongDual ℝ V)).symm
  refine ⟨InnerProductSpace.ofNorm ℝ fun x y ↦ ?_⟩
  simpa only [← r.map_add, ← r.map_sub, ← j.map_add, ← j.map_sub,
    LinearIsometryEquiv.norm_map, LinearIsometry.norm_map]
    using parallelogram_law_with_norm_mul ℝ (r (j x)) (r (j y))
theorem innerProductSpace_of_dualBallParallelogramLe
    (h : ∀ (t u : ℝ), 0 < t → 0 < u → ∀ f g : StrongDual ℝ V, ‖f‖ ≤ 1 → ‖g‖ ≤ 1 →
      ‖t • f + u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ 2 * (t ^ 2 + u ^ 2)) :
    Nonempty (InnerProductSpace ℝ V) := by
  apply innerProductSpace_of_dualParallelogramLe
  intro a b
  by_cases ha : a = 0
  · subst a; simp; linarith
  by_cases hb : b = 0
  · subst b; simp; linarith
  have normed (v : StrongDual ℝ V) (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀
      (norm_ne_zero_iff.mpr hv)]
  simpa [smul_smul, norm_ne_zero_iff.mpr ha, norm_ne_zero_iff.mpr hb] using
    h ‖a‖ ‖b‖ (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb)
      (‖a‖⁻¹ • a) (‖b‖⁻¹ • b) (normed a ha) (normed b hb)
end
section
theorem ShiftedCrossingCost.innerProductSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (cost : ShiftedCrossingCost E) :
    Nonempty (InnerProductSpace ℝ E) := by
  cases subsingleton_or_nontrivial E with
  | inl h =>
    refine ⟨InnerProductSpace.ofNorm ℝ (fun a b ↦ ?_)⟩
    simp [Subsingleton.elim a 0, Subsingleton.elim b 0]
  | inr h =>
    apply innerProductSpace_of_dualBallParallelogramLe
    exact fun t u ht hu ↦ dualBall_crossingBound_of_smooth t u
      (fun _ _ _ _ hx hy hf hg ↦ cost.smooth_dual hx hy hf hg ht hu)
end
end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Sector ===
section
section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks
section
public def IsSegment {X : Type*} [MetricSpace X] (γ : ℝ → X) (x y : X) : Prop :=
  γ 0 = x ∧ γ 1 = y ∧
  ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    dist (γ s) (γ t) = |s - t| * dist x y
public def IsGeodesic (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ, IsSegment γ x y
end
section
open Set
variable {X : Type*} [MetricSpace X]
public def SectorFraction (a b z : X) (t : ℝ) : Prop :=
  dist a z = t * dist a b ∧ dist z b = (1-t) * dist a b
public def SectorBusemann (X : Type*) [MetricSpace X] : Prop :=
  ∀ a b a' b' z w : X, ∀ t ∈ Icc (0 : ℝ) 1,
    SectorFraction a b z t → SectorFraction a' b' w t →
    dist z w ≤ (1-t) * dist a a' + t * dist b b'
public noncomputable def sectorSegment (g : IsGeodesic X) (a b : X) : ℝ → X := (g a b).choose
theorem sectorSegment_fraction (g : IsGeodesic X) (a b : X) {t : ℝ} (ht : t ∈ Icc 0 1) :
    SectorFraction a b (sectorSegment g a b t) t := by
  have h : IsSegment (sectorSegment g a b) a b := (g a b).choose_spec
  constructor
  · calc
      dist a _ = dist (sectorSegment g a b 0) (sectorSegment g a b t) := by rw [h.1]
      _ = _ := by simpa [abs_of_nonneg ht.1] using h.2.2 0 (by norm_num) t ht
  · calc
      dist _ b = dist (sectorSegment g a b t) (sectorSegment g a b 1) := by rw [h.2.1]
      _ = _ := by simpa [abs_of_nonpos (sub_nonpos.mpr ht.2)] using h.2.2 t ht 1 (by norm_num)
theorem SectorBusemann.fraction_unique (hB : SectorBusemann X) {a b z w : X} {t : ℝ}
    (ht : t ∈ Icc 0 1) (hz : SectorFraction a b z t) (hw : SectorFraction a b w t) :
    z = w := by
  exact dist_le_zero.mp (by simpa using hB a b a b z w t ht hz hw)
public def sectorDomain (D : Set ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ∈ D}
private theorem sectorRatio_mem {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    v / (u+v) ∈ Icc 0 1 := by
  rcases eq_or_lt_of_le (add_nonneg hu hv) with h | h
  · simp [← h]
  exact ⟨div_nonneg hv h.le, (div_le_one h).mpr (by linarith)⟩
public noncomputable def sectorMap (g : IsGeodesic X) (a b : ℝ → X) (p : ℝ × ℝ) : X :=
  sectorSegment g (a (p.1+p.2)) (b (p.1+p.2)) (p.2/(p.1+p.2))
theorem sectorMap_boundary_dist (g : IsGeodesic X) {a b : ℝ → X} {D : Set ℝ} {c : ℝ}
    (hsep : ∀ r ∈ D, dist (a r) (b r) = c*r) {p : ℝ × ℝ} (hp : p ∈ sectorDomain D) :
    dist (a (p.1+p.2)) (sectorMap g a b p) = c*p.2 ∧
    dist (sectorMap g a b p) (b (p.1+p.2)) = c*p.1 := by
  obtain ⟨hu, hv, hD⟩ := hp
  obtain ⟨ha, hb⟩ := sectorSegment_fraction g (a (p.1+p.2)) (b (p.1+p.2))
    (sectorRatio_mem hu hv)
  change dist _ (sectorMap g a b p) = _ at ha
  change dist (sectorMap g a b p) _ = _ at hb
  rw [hsep _ hD] at ha hb
  rcases eq_or_lt_of_le (add_nonneg hu hv) with h | h
  · have hu0 : p.1 = 0 := by linarith
    have hv0 : p.2 = 0 := by linarith
    simpa [hu0, hv0] using And.intro ha hb
  · constructor
    · rw [ha]
      field_simp
    · rw [hb]
      field_simp
      ring
private theorem radial_fraction {a : ℝ → X} {D : Set ℝ} {A : ℝ}
    (ha : ∀ r ∈ D, ∀ s ∈ D, dist (a r) (a s) = |r-s| * A)
    {r s t : ℝ} (hr : r ∈ D) (hs : s ∈ D) (ht : t ∈ Icc 0 1)
    (hi : (1-t)*r+t*s ∈ D) :
    SectorFraction (a r) (a s) (a ((1-t)*r+t*s)) t := by
  constructor
  · rw [ha _ hr _ hi, ha _ hr _ hs, show r-((1-t)*r+t*s) = t*(r-s) by ring,
      abs_mul, abs_of_nonneg ht.1]
    ring
  · rw [ha _ hi _ hs, ha _ hr _ hs, show (1-t)*r+t*s-s = (1-t)*(r-s) by ring,
      abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    ring
theorem sectorMap_affine (g : IsGeodesic X) (hB : SectorBusemann X)
    {a b : ℝ → X} {D : Set ℝ} (hD : Convex ℝ D) {A B c : ℝ}
    (ha : ∀ r ∈ D, ∀ s ∈ D, dist (a r) (a s) = |r-s| * A)
    (hb : ∀ r ∈ D, ∀ s ∈ D, dist (b r) (b s) = |r-s| * B)
    (hsep : ∀ r ∈ D, dist (a r) (b r) = c*r)
    {p q : ℝ × ℝ} (hp : p ∈ sectorDomain D) (hq : q ∈ sectorDomain D)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    sectorMap g a b ((1-t) • p + t • q) =
      sectorSegment g (sectorMap g a b p) (sectorMap g a b q) t := by
  let k := (1-t) • p + t • q
  let w := sectorSegment g (sectorMap g a b p) (sectorMap g a b q) t
  have hw : SectorFraction (sectorMap g a b p) (sectorMap g a b q) w t :=
    sectorSegment_fraction g _ _ ht
  have hk₁ : k.1 = (1-t)*p.1+t*q.1 := rfl
  have hk₂ : k.2 = (1-t)*p.2+t*q.2 := rfl
  have hr : k.1+k.2 = (1-t)*(p.1+p.2)+t*(q.1+q.2) := by rw [hk₁, hk₂]; ring
  have ht' := sub_nonneg.mpr ht.2
  have hsum : (1-t)*(p.1+p.2)+t*(q.1+q.2) ∈ D :=
    hD hp.2.2 hq.2.2 ht' ht.1 (by ring)
  have hk : k ∈ sectorDomain D := ⟨add_nonneg (mul_nonneg ht' hp.1) (mul_nonneg ht.1 hq.1),
    add_nonneg (mul_nonneg ht' hp.2.1) (mul_nonneg ht.1 hq.2.1), hr ▸ hsum⟩
  have hp' := sectorMap_boundary_dist g hsep hp
  have hq' := sectorMap_boundary_dist g hsep hq
  have hleft := hB _ _ _ _ _ _ t ht (radial_fraction ha hp.2.2 hq.2.2 ht hsum) hw
  have hright := hB _ _ _ _ _ _ t ht hw (radial_fraction hb hp.2.2 hq.2.2 ht hsum)
  rw [←hr, hp'.1, hq'.1] at hleft
  rw [←hr, hp'.2, hq'.2] at hright
  rw [show (1-t)*(c*p.2)+t*(c*q.2) = c*k.2 by rw [hk₂]; ring] at hleft
  rw [show (1-t)*(c*p.1)+t*(c*q.1) = c*k.1 by rw [hk₁]; ring] at hright
  have htr := dist_triangle (a (k.1+k.2)) w (b (k.1+k.2))
  rw [hsep _ hk.2.2] at htr
  have hval := sectorMap_boundary_dist g hsep hk
  have hfra := sectorSegment_fraction g (a (k.1+k.2)) (b (k.1+k.2)) (sectorRatio_mem hk.1 hk.2.1)
  apply hB.fraction_unique (sectorRatio_mem hk.1 hk.2.1) hfra
  constructor
  · rw [←hfra.1]
    change dist _ w = dist _ (sectorMap g a b k)
    rw [hval.1]
    linarith only [hleft, hright, htr]
  · rw [←hfra.2]
    change dist w _ = dist (sectorMap g a b k) _
    rw [hval.2]
    linarith only [hleft, hright, htr]
theorem sectorMap_axes (g : IsGeodesic X) {a b : ℝ → X} {D : Set ℝ} {c r : ℝ}
    (hsep : ∀ s ∈ D, dist (a s) (b s) = c*s) (hr : 0 ≤ r) (hrD : r ∈ D) :
    sectorMap g a b (r,0) = a r ∧ sectorMap g a b (0,r) = b r := by
  have h₁ := (sectorMap_boundary_dist g hsep (p := (r,0)) ⟨hr, le_rfl, by simpa⟩).1
  have h₂ := (sectorMap_boundary_dist g hsep (p := (0,r)) ⟨le_rfl, hr, by simpa⟩).2
  constructor
  · exact (dist_eq_zero.mp (by simpa using h₁)).symm
  · exact dist_eq_zero.mp (by simpa using h₂)
end
section
open Set Filter
open scoped Topology
variable {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {C : Set E} (H : E → X)
    (hseg : ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, t ∈ Icc 0 1 →
      dist (H p) (H ((1 - t) • p + t • q)) = t * dist (H p) (H q))
    (hcon : ∀ z ∈ C, ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, t ∈ Icc 0 1 →
      dist (H ((1-t) • z + t • p)) (H ((1-t) • z + t • q)) ≤ t * dist (H p) (H q))
include hseg hcon
theorem convex_chord_dist_le {p q r s : E} (hp : p ∈ interior C)
    (hq : q ∈ C) (hr : r ∈ C) (hs : s ∈ C) {c : ℝ} (hc : 0 < c)
    (he : q - p = c • (s - r)) : dist (H p) (H q) ≤ c * dist (H r) (H s) := by
  let z (t : ℝ) := (1-t)⁻¹ • (p - t • r)
  have hcont : ContinuousAt z 0 := by dsimp [z]; fun_prop (disch := norm_num)
  have hz : ∀ᶠ t in 𝓝[>] (0 : ℝ), z t ∈ C := by
    apply eventually_nhdsWithin_of_eventually_nhds
    apply hcont (mem_interior_iff_mem_nhds.1 ?_)
    simpa [z] using hp
  have ht₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)
  have htc : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < c :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hc)
  have ht₀ : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,hz,ht₁,htc,ht₀⟩ := (hz.and (ht₁.and (htc.and ht₀))).exists
  have hbase : (1-t) • z t + t • r = p := by
    simp [z, smul_smul, sub_ne_zero.mpr ht₁.ne']
  have htI : t / c ∈ Icc 0 1 := ⟨div_nonneg ht₀.le hc.le, (div_le_one hc).2 htc.le⟩
  have htq : (t / c) • (q - p) = t • (s - r) := by
    rw [he, smul_smul, div_mul_cancel₀ _ hc.ne']
  have hend : (1-t) • z t + t • s = (1 - t/c) • p + (t/c) • q := by
    calc
      (1-t) • z t + t • s = ((1-t) • z t + t • r) + t • (s-r) := by rw [smul_sub]; abel
      _ = p + (t / c) • (q - p) := by rw [hbase, htq]
      _ = _ := by rw [smul_sub, sub_smul, one_smul]; abel
  have h := hcon (z t) hz r hr s hs t ⟨ht₀.le,ht₁.le⟩
  rw [hbase, hend, hseg p (interior_subset hp) q hq _ htI] at h
  have h' := mul_le_mul_of_nonneg_left h hc.le
  rw [← mul_assoc, mul_div_cancel₀ _ hc.ne'] at h'
  apply le_of_mul_le_mul_left _ ht₀
  convert h' using 1
  ring
theorem convex_chord_dist_eq {p q r s : E} (hp : p ∈ interior C)
    (hq : q ∈ C) (hr : r ∈ interior C) (hs : s ∈ C) {c : ℝ} (hc : 0 < c)
    (he : q - p = c • (s-r)) : dist (H p) (H q) = c * dist (H r) (H s) := by
  refine le_antisymm (convex_chord_dist_le H hseg hcon hp hq (interior_subset hr) hs hc he) ?_
  have he' : s - r = c⁻¹ • (q-p) := by rw [he, inv_smul_smul₀ hc.ne']
  have h := convex_chord_dist_le H hseg hcon hr hs (interior_subset hp) hq (inv_pos.mpr hc) he'
  simpa only [mul_inv_cancel_left₀ hc.ne'] using mul_le_mul_of_nonneg_left h hc.le
end
section
open Filter Set
open scoped Topology
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace X]
theorem convex_chord_dist_boundary {C : Set E} (hC : Convex ℝ C)
    (hI : (interior C).Nonempty) (H : E → X)
    (hseg : ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, t ∈ Icc 0 1 →
      dist (H p) (H ((1-t) • p + t • q)) = t * dist (H p) (H q))
    (N : Seminorm ℝ E) (hN : ∀ p ∈ interior C, ∀ q ∈ interior C,
      dist (H p) (H q) = N (p-q)) :
    ∀ p ∈ C, ∀ q ∈ C, dist (H p) (H q) = N (p-q) := by
  obtain ⟨o, ho⟩ := hI
  let chord (x : E) (t : ℝ) := (1-t) • x + t • o
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  have hzero : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlim (x : E) (hx : x ∈ C) :
      Tendsto (fun t ↦ H (chord x t)) (𝓝[>] 0) (𝓝 (H x)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have h := hzero.mul_const (dist (H x) (H o))
    simp only [zero_mul] at h
    apply h.congr'
    filter_upwards [hsmall] with t ht
    exact (hseg x hx o (interior_subset ho) t ⟨ht.1.le, ht.2.le⟩).symm.trans (dist_comm _ _)
  have hint (x : E) (hx : x ∈ C) (t : ℝ) (ht : t ∈ Ioo 0 1) :
      chord x t ∈ interior C :=
    hC.openSegment_self_interior_subset_interior hx ho
      ⟨1-t, t, sub_pos.mpr ht.2, ht.1, sub_add_cancel _ _, rfl⟩
  intro p hp q hq
  have hnorm := ((tendsto_const_nhds (x := (1 : ℝ))).sub hzero).mul_const (N (p-q))
  apply tendsto_nhds_unique ((hlim p hp).dist (hlim q hq))
  simp only [sub_zero, one_mul] at hnorm
  apply hnorm.congr'
  filter_upwards [hsmall] with t ht
  rw [hN _ (hint p hp t ht) _ (hint q hq t ht)]
  simp only [chord, add_sub_add_right_eq_sub, ← smul_sub, map_smul_eq_mul,
    Real.norm_of_nonneg (sub_nonneg.mpr ht.2.le)]
end
section
open Filter Set Topology
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace X]
private theorem seminorm_of_interior_chords {U : Set E} (hU : IsOpen U) (hne : U.Nonempty)
    (H : E → X)
    (hchord : ∀ {p q r s : E}, p ∈ U → q ∈ U → r ∈ U → s ∈ U →
      ∀ {c : ℝ}, 0 < c → q - p = c • (s - r) → dist (H p) (H q) = c * dist (H r) (H s)) :
    ∃ N : Seminorm ℝ E, ∀ p ∈ U, ∀ q ∈ U, dist (H p) (H q) = N (p - q) := by
  classical
  obtain ⟨o, ho⟩ := hne
  have shrink (v : E) : ∀ᶠ t : ℝ in 𝓝[>] 0, o + t • v ∈ U := by
    have hlim : Tendsto (fun t : ℝ ↦ o + t • v) (𝓝[>] 0) (𝓝 o) := by
      simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).smul_const v).const_add o
    exact hlim (hU.mem_nhds ho)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  choose k hk hkU using fun v ↦ (hpos.and (shrink v)).exists
  let f (v : E) := dist (H o) (H (o + k v • v)) / k v
  have rep {p q : E} (hp : p ∈ U) (hq : q ∈ U) {c : ℝ} (hc : 0 < c) (v : E)
      (he : q - p = c • v) : dist (H p) (H q) = c * f v := by
    calc
      _ = (c / k v) * dist (H o) (H (o + k v • v)) := by
        apply hchord hp hq ho (hkU v) (div_pos hc (hk v))
        rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ (hk v).ne', he]
      _ = _ := by dsimp [f]; ring
  have fzero : f 0 = 0 := by simp [f]
  have fneg (v : E) : f (-v) = f v := by
    have h := rep (hkU v) ho (hk v) (-v) (by simp)
    rw [dist_comm, rep ho (hkU v) (hk v) v (by simp)] at h
    exact (mul_left_cancel₀ (hk v).ne' h).symm
  have fpos (a : ℝ) (ha : 0 < a) (v : E) : f (a • v) = a * f v := by
    let t := k (a • v)
    have ht : 0 < t := hk _
    have h : o + t • (a • v) ∈ U := hkU _
    have hd := rep ho h ht (a • v) (by simp)
    rw [rep ho h (mul_pos ht ha) v (by rw [add_sub_cancel_left, smul_smul]), mul_assoc] at hd
    exact (mul_left_cancel₀ ht.ne' hd).symm
  have fadd (v w : E) : f (v + w) ≤ f v + f w := by
    obtain ⟨t, ht, hv, hvw⟩ := (hpos.and ((shrink v).and (shrink (v+w)))).exists
    have hd := dist_triangle (H o) (H (o+t • v)) (H (o+t • (v+w)))
    rw [rep ho hvw ht (v+w) (by simp), rep ho hv ht v (by simp),
      rep hv hvw ht w (by simp [smul_add]), ← mul_add] at hd
    exact le_of_mul_le_mul_left hd ht
  refine ⟨Seminorm.of f fadd (fun a v ↦ ?_), fun p hp q hq ↦ ?_⟩
  · rcases lt_trichotomy a 0 with ha | rfl | ha
    · have h := fpos (-a) (neg_pos.mpr ha) v
      rw [neg_smul, fneg] at h
      simpa [Real.norm_eq_abs, abs_of_neg ha] using h
    · simp [fzero]
    · rw [Real.norm_of_nonneg ha.le, fpos a ha]
  · change dist (H p) (H q) = f (p-q)
    rw [dist_comm]
    simpa using rep hq hp zero_lt_one (p-q) (by simp)
theorem convex_seminorm_of_affine {C : Set E} (hC : Convex ℝ C)
    (hI : (interior C).Nonempty) (H : E → X)
    (hseg : ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, t ∈ Icc 0 1 →
      dist (H p) (H ((1 - t) • p + t • q)) = t * dist (H p) (H q))
    (hcon : ∀ z ∈ C, ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, t ∈ Icc 0 1 →
      dist (H ((1-t) • z + t • p)) (H ((1-t) • z + t • q)) ≤ t * dist (H p) (H q)) :
    ∃ N : Seminorm ℝ E, ∀ p ∈ C, ∀ q ∈ C, dist (H p) (H q) = N (p-q) := by
  obtain ⟨N, hN⟩ := seminorm_of_interior_chords isOpen_interior hI H
    (fun {_ _ _ _} hp hq hr hs {_} hc he ↦ convex_chord_dist_eq H hseg hcon hp (interior_subset hq)
      hr (interior_subset hs) hc he)
  exact ⟨N, convex_chord_dist_boundary hC hI H hseg N hN⟩
end
section
open Set
theorem convex_sectorDomain {D : Set ℝ} (hD : Convex ℝ D) : Convex ℝ (sectorDomain D) := by
  intro p hp q hq a b ha hb hab
  refine ⟨add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hq.1),
    add_nonneg (mul_nonneg ha hp.2.1) (mul_nonneg hb hq.2.1), ?_⟩
  change (a*p.1+b*q.1)+(a*p.2+b*q.2) ∈ D
  rw [show (a*p.1+b*q.1)+(a*p.2+b*q.2) = a*(p.1+p.2)+b*(q.1+q.2) by ring]
  exact hD hp.2.2 hq.2.2 ha hb hab
theorem sectorDomain_Icc_interior_nonempty {R : ℝ} (hR : 0 < R) :
    (interior (sectorDomain (Icc 0 R))).Nonempty := by
  let U := Ioo 0 (R/2) ×ˢ Ioo 0 (R/2)
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hsub : U ⊆ sectorDomain (Icc 0 R) := by
    intro p hp
    obtain ⟨⟨hx,hx'⟩,hy,hy'⟩ := hp
    exact ⟨hx.le, hy.le, add_nonneg hx.le hy.le, by linarith⟩
  refine ⟨(R/4,R/4), interior_maximal hsub hU ?_⟩
  have hquarter : R/4 ∈ Ioo 0 (R/2) := ⟨by linarith, by linarith⟩
  exact ⟨hquarter, hquarter⟩
variable {X : Type*} [MetricSpace X]
theorem sectorMap_triangle_seminorm (g : IsGeodesic X) (hB : SectorBusemann X)
    {a b : ℝ → X} {A B c R : ℝ} (hR : 0 < R)
    (ha : ∀ r ∈ Icc 0 R, ∀ s ∈ Icc 0 R, dist (a r) (a s) = |r-s| * A)
    (hb : ∀ r ∈ Icc 0 R, ∀ s ∈ Icc 0 R, dist (b r) (b s) = |r-s| * B)
    (hsep : ∀ r ∈ Icc 0 R, dist (a r) (b r) = c*r) :
    ∃ N : Seminorm ℝ (ℝ × ℝ), ∀ p ∈ sectorDomain (Icc 0 R), ∀ q ∈ sectorDomain (Icc 0 R),
      dist (sectorMap g a b p) (sectorMap g a b q) = N (p-q) := by
  let H := sectorMap g a b
  have hfrac {p q : ℝ × ℝ} (hp : p ∈ sectorDomain (Icc 0 R))
      (hq : q ∈ sectorDomain (Icc 0 R)) {t : ℝ} (ht : t ∈ Icc 0 1) :
      SectorFraction (H p) (H q) (H ((1-t) • p + t • q)) t := by
    change SectorFraction _ _ (sectorMap g a b _) _
    rw [sectorMap_affine g hB (convex_Icc _ _) ha hb hsep hp hq ht]
    exact sectorSegment_fraction g _ _ ht
  apply convex_seminorm_of_affine (convex_sectorDomain (convex_Icc _ _))
    (sectorDomain_Icc_interior_nonempty hR) H
  · exact fun _ hp _ hq _ ht ↦ (hfrac hp hq ht).1
  · intro z hz p hp q hq t ht
    simpa using hB _ _ _ _ _ _ t ht (hfrac hz hp ht) (hfrac hz hq ht)
end
end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.ZariskiCurve ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
variable {K ι : Type*} [Field K]
public def zcl (S : Set (ι → K)) : Set (ι → K) :=
  {x | ∀ p : MvPolynomial ι K, (∀ y ∈ S, MvPolynomial.eval y p = 0) →
    MvPolynomial.eval x p = 0}
theorem subset_zcl (S : Set (ι → K)) : S ⊆ zcl S :=
  fun x hx _ hp ↦ hp x hx
@[simp] theorem zcl_idem (S : Set (ι → K)) :
    zcl (zcl S) = zcl S :=
  Set.Subset.antisymm (fun _ hx p hp ↦ hx p fun _ hy ↦ hy p hp)
    (subset_zcl _)
theorem mapsTo_zcl_of_polynomial {κ : Type*}
    (f : κ → MvPolynomial ι K) {S : Set (ι → K)} {T : Set (κ → K)}
    (hf : Set.MapsTo (fun x j ↦ MvPolynomial.eval x (f j)) S T) :
    Set.MapsTo (fun x j ↦ MvPolynomial.eval x (f j)) (zcl S)
      (zcl T) := by
  intro x hx p hp
  change MvPolynomial.eval (MvPolynomial.eval x ∘ f) p = 0
  rw [MvPolynomial.eval_assoc]
  apply hx
  intro y hy
  rw [← MvPolynomial.eval_assoc]
  exact hp _ (hf hy)
theorem mapsTo_zcl_of_mul (s : ι → K) {S : Set (ι → K)}
    (hs : Set.MapsTo (fun x i ↦ s i * x i) S S) :
    Set.MapsTo (fun x i ↦ s i * x i) (zcl S) (zcl S) := by
  let f (i : ι) : MvPolynomial ι K := MvPolynomial.C (s i) * MvPolynomial.X i
  have heval (x : ι → K) (i : ι) : MvPolynomial.eval x (f i) = s i * x i := by simp [f]
  simpa only [heval] using mapsTo_zcl_of_polynomial f (S := S) (T := S)
    (by simpa only [heval] using hs)
theorem polynomialCurve_zero_mem_zcl [Infinite K]
    (c : ι → Polynomial K) {S : Set (ι → K)}
    (hc : ∀ t : K, t ≠ 0 → (fun i ↦ (c i).eval t) ∈ S) :
    (fun i ↦ (c i).eval 0) ∈ zcl S := by
  intro p hp
  let f : Polynomial K := p.eval₂ Polynomial.C c
  have heval (t : K) : f.eval t = MvPolynomial.eval (fun i ↦ (c i).eval t) p := by
    have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by ext; simp
    rw [show f = p.eval₂ Polynomial.C c from rfl, MvPolynomial.polynomial_eval_eval₂, hC,
      MvPolynomial.eval₂_id]
  have hf : f = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.finite_singleton (0 : K)).infinite_compl.mono
    intro t ht
    exact (heval t).trans (hp _ (hc t ht))
  rw [← heval, hf, Polynomial.eval_zero]
open MvPolynomial
theorem zcl_eq_zeroLocus (S : Set (ι → K)) :
    zcl S = zeroLocus K (vanishingIdeal K S) :=
  rfl
theorem zcl_mono {S T : Set (ι → K)} (h : S ⊆ T) : zcl S ⊆ zcl T :=
  fun _ hx p hp ↦ hx p fun _ hy ↦ hp _ (h hy)
theorem mem_zcl_iff {S : Set (ι → K)} {x : ι → K} :
    x ∈ zcl S ↔ ∀ p : MvPolynomial ι K, (∀ y ∈ S, eval y p = 0) → eval x p = 0 :=
  Iff.rfl
theorem zcl_subset_zcl {S T : Set (ι → K)} (h : S ⊆ zcl T) : zcl S ⊆ zcl T := by
  simpa using zcl_mono h
@[simp] theorem zcl_univ : zcl (Set.univ : Set (ι → K)) = Set.univ :=
  Set.univ_subset_iff.mp (subset_zcl _)
@[simp] theorem zcl_empty : zcl (∅ : Set (ι → K)) = ∅ := by
  simp [zcl_eq_zeroLocus, vanishingIdeal_empty]
theorem isClosed_zcl [TopologicalSpace K] [IsTopologicalRing K] [T1Space K] (S : Set (ι → K)) :
    IsClosed (zcl S) := by
  simp only [zcl, Set.ofPred_forall]
  exact isClosed_iInter fun p ↦ isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (continuous_eval p)
theorem closure_subset_zcl [TopologicalSpace K] [IsTopologicalRing K] [T1Space K]
    (S : Set (ι → K)) : closure S ⊆ zcl S :=
  closure_minimal (subset_zcl _) (isClosed_zcl _)
theorem zcl_pi (s : ι → Set K) (hs : ∀ i, (s i).Infinite) :
    zcl (Set.univ.pi s) = Set.univ := by
  refine Set.eq_univ_of_forall fun x p hp ↦ ?_
  rw [show p = 0 from funext_set s hs (by simpa using hp), map_zero]
theorem mem_zcl_of_grid {σ : Type*} {S : Set (ι → K)} (P : ι → MvPolynomial σ K)
    (s : σ → Set K) (hs : ∀ i, (s i).Infinite)
    (h : ∀ x : σ → K, (∀ i, x i ∈ s i) → (eval x ∘ P) ∈ S) (y : σ → K) :
    (eval y ∘ P) ∈ zcl S := by
  apply mapsTo_zcl_of_polynomial P (S := Set.univ.pi s)
  · exact fun x hx ↦ h x (fun i ↦ hx i (Set.mem_univ i))
  · simp [zcl_pi s hs]
theorem mem_zcl_of_map_grid {k σ : Type*} [Field k] {S : Set (ι → K)} (φ : k →+* K)
    (P : ι → MvPolynomial σ k) (s : σ → Set k) (hs : ∀ i, (s i).Infinite)
    (h : ∀ x : σ → k, (∀ i, x i ∈ s i) → (φ ∘ eval x ∘ P) ∈ S) (y : σ → K) :
    (eval₂Hom φ y ∘ P) ∈ zcl S := by
  have he : eval₂Hom φ y ∘ P = eval y ∘ (map φ ∘ P) :=
    funext fun i ↦ (eval_map φ y (P i)).symm
  rw [he]
  refine mem_zcl_of_grid _ (fun i ↦ φ '' s i)
    (fun i ↦ (hs i).image φ.injective.injOn) ?_ _
  rintro z hz
  choose x hx hxz using hz
  rw [← show φ ∘ x = z from funext hxz,
    ← show φ ∘ eval x ∘ P = eval (φ ∘ x) ∘ (map φ ∘ P) from
      funext fun i ↦ map_eval φ x (P i)]
  exact h x hx
variable (K) in
theorem infinite_roots [CharZero K] [IsAlgClosed K] :
    Set.Infinite {x : K | IsOfFinOrder x} := by
  intro hc
  let := hc.fintype
  let S := {x : K | IsOfFinOrder x}
  let f (x : S) : S := ⟨x.val ^ 2, IsOfFinOrder.pow x.property⟩
  have hf : Function.Injective f := by
    apply Finite.injective_iff_surjective.mpr
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := IsAlgClosed.exists_pow_nat_eq y (show 0 < 2 by decide)
    exact ⟨⟨x, IsOfFinOrder.of_pow hy (by decide)⟩, rfl⟩
  have hneg : IsOfFinOrder (-1 : K) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by simp⟩
  have h : f ⟨-1, hneg⟩ = f ⟨1, IsOfFinOrder.one⟩ := by simp [f]
  have hn : (-1 : K) = 1 := congrArg Subtype.val (hf h)
  exact (by norm_num : (-1 : K) ≠ 1) hn
lemma isIntegral_root {x : K} (hx : IsOfFinOrder x) : IsIntegral ℤ x := by
  obtain ⟨n, hn, h⟩ := hx.exists_pow_eq_one
  exact IsIntegral.of_pow hn (h.symm ▸ isIntegral_one)
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchCrossing ===
section
section
noncomputable section
open Filter
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Crossing
public abbrev Label (w : ℕ) := Fin (2 ^ w)
public abbrev Table (w u v : ℕ) := Label w → Label u → Label v → ℤ
public structure Term (w : ℕ) where
  u : ℕ
  v : ℕ
  width : u + v ≤ w
  t₁ : Table w u v
  t₂ : Table w u v
  t₃ : Table w u v
  t₄ : Table w u v
  e : ℤ
public def Term.contract {w} (t : Term w) (x₁ x₂ x₃ x₄ : Label w) : ℤ :=
  ∑ i, ∑ j, ∑ a, ∑ b,
    t.t₁ x₁ i b * t.t₂ x₂ i a * t.t₃ x₃ j a * t.t₄ x₄ j b
public def Term.Small {w} (t : Term w) (C : ℕ) : Prop :=
  |t.e| ≤ (C * w : ℕ) ∧
  (∀ x i a, |t.t₁ x i a| ≤ 2 ^ (C * w)) ∧
  (∀ x i a, |t.t₂ x i a| ≤ 2 ^ (C * w)) ∧
  (∀ x i a, |t.t₃ x i a| ≤ 2 ^ (C * w)) ∧
  (∀ x i a, |t.t₄ x i a| ≤ 2 ^ (C * w))
end Crossing
open Crossing
public def CrossingRule : Prop :=
  ∀ A D : ℕ, 0 < D → ∃ C : ℕ, ∀ᶠ w : ℕ in atTop,
    ∃ (r : ℕ) (t : Fin r → Term w),
      r ≤ 2 ^ (w / D) ∧
      (∀ i, (t i).Small C) ∧
      ∀ x₁ x₂ x₃ x₄ : Label w, ∃ z : ℤ,
        |(if x₁ = x₃ ∧ x₂ = x₄ then (1 : ℝ) else 0)
         - (∑ i, (2 : ℝ) ^ (t i).e * ↑((t i).contract x₁ x₂ x₃ x₄))
         - 2 ^ (A * w) * z| ≤ (2 ^ (A * w))⁻¹
public class NoCrossing : Prop where
  impossible : ¬ CrossingRule
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.PowerSpan ===
section
section
namespace OAI.NumberTheory.Transcendence
section
variable {K : Type*} [Field K]
theorem zcl_submodule {κ : Type*} [Fintype κ] (U : Submodule K (κ → K)) :
    zcl (U : Set (κ → K)) = U := by
  classical
  apply Set.Subset.antisymm _ (subset_zcl _)
  intro x hx
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U x).mp
  intro f hf
  let e (i : κ) : κ → K := fun j ↦ if i = j then 1 else 0
  let p : MvPolynomial κ K := ∑ i, MvPolynomial.C (f (e i)) * MvPolynomial.X i
  have hp (y : κ → K) : MvPolynomial.eval y p = f y := by
    have hy : ∑ i, y i • e i = y := by
      ext j
      simp [e, Finset.sum_apply, Pi.smul_apply, mul_ite]
    simpa [p, mul_comm] using congrArg f hy
  rw [← hp x]
  apply hx p
  intro y hy
  rw [hp]
  exact (Submodule.mem_dualAnnihilator f).mp hf y hy
end
namespace Tensor
variable {ι K : Type} [Field K]
theorem tpow_mem_span_of_zcl [Fintype ι] {S : Set (ι → K)}
    {x : ι → K} (hx : x ∈ zcl S) (n : ℕ) :
    tpow x n ∈ Submodule.span K ((fun y => tpow y n) '' S) := by
  classical
  let f (w : Fin n → ι) : MvPolynomial ι K := ∏ j, MvPolynomial.X (w j)
  let U := Submodule.span K ((fun y => tpow y n) '' S)
  have heval (y : ι → K) (w : Fin n → ι) : MvPolynomial.eval y (f w) = tpow y n w := by
    simp [f, tpow]
  have hm : Set.MapsTo (fun y w ↦ MvPolynomial.eval y (f w)) S (U : Set _) := by
    intro y hy
    simp only [heval]
    exact Submodule.subset_span ⟨y, hy, rfl⟩
  have hh := mapsTo_zcl_of_polynomial f hm hx
  simp only [zcl_submodule, heval] at hh
  exact hh
end Tensor
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Tensor ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor
open scoped Classical
variable {K S S' S'' I X Y : Type} [Field K]
public structure Raw (K S : Type) [Field K] where
  X : Type
  [finite : Finite X]
  lay : Layout S X
  val : X → K
public noncomputable instance _inst_raw_fin {K S : Type} [Field K] (r : Raw K S) : Finite r.X := r.finite
variable {r s t : Raw K S}
namespace Raw
public abbrev of [Finite X] (L : Layout S X) (T : X → K) : Raw K S := ⟨X, L, T⟩
public def Iso (r s : Raw K S) : Prop :=
  ∃ e : r.X ≃ s.X, r.lay.Local s.lay e ∧ ∀ x, r.val x = s.val (e x)
lemma Iso.refl (r : Raw K S) : Iso r r := ⟨Equiv.refl _, r.lay.local_id, fun _ => rfl⟩
lemma Iso.symm (h : Iso r s) : Iso s r :=
  let ⟨e, he, hv⟩ := h
  ⟨e.symm, he.symm, fun x => by rw [hv, e.apply_symm_apply]⟩
lemma Iso.trans (h : Iso r s) (g : Iso s t) : Iso r t :=
  let ⟨e, he, hv⟩ := h
  let ⟨f, hf, hw⟩ := g
  ⟨e.trans f, hf.comp he, fun x => (hv x).trans (hw _)⟩
lemma Iso.zero (h : Iso r s) (z : s.val = 0) : r.val = 0 :=
  let ⟨_, _, hv⟩ := h
  funext fun x => by rw [hv, z]; rfl
public def Rel (r s : Raw K S) := Iso r s ∨ (r.val = 0 ∧ s.val = 0)
lemma Rel.zero (h : Rel r s) (z : s.val = 0) : r.val = 0 :=
  h.elim (fun i => i.zero z) And.left
lemma Rel.refl (r : Raw K S) : Rel r r := .inl (.refl r)
lemma Rel.symm (h : Rel r s) : Rel s r := h.imp Iso.symm And.symm
lemma Rel.trans (h : Rel r s) (g : Rel s t) : Rel r t := by
  rcases g with g|⟨z,z'⟩
  · exact h.imp (fun i => i.trans g) (fun zz => ⟨zz.1,g.symm.zero zz.2⟩)
  · exact .inr ⟨h.zero z,z'⟩
public def isoSetoid (K S : Type) [Field K] : Setoid (Raw K S) :=
  ⟨Rel, Rel.refl, Rel.symm, Rel.trans⟩
end Raw
public def Obj (K S : Type) [Field K] := Quotient (Raw.isoSetoid K S)
public def Raw.obj (r : Raw K S) : Obj K S := Quotient.mk _ r
lemma Raw.obj_eq : r.obj = s.obj ↔ Raw.Rel r s :=
  ⟨Quotient.exact, @Quotient.sound _ (Raw.isoSetoid K S) r s⟩
lemma Obj.induct {motive : Obj K S → Prop} (o : Obj K S) (mk : ∀ r, motive (Raw.obj r)) :
    motive o :=
  Quotient.inductionOn o mk
lemma Obj.exists_rep (o : Obj K S) : ∃ r : Raw K S, r.obj = o :=
  Quotient.mk_surjective o
public abbrev Raw.one (K S : Type) [Field K] : Raw K S :=
  .of (.subsingle S Unit) (fun _ => 1)
public abbrev Raw.prod (r s : Raw K S) : Raw K S :=
  .of (r.lay.prod s.lay) (tmul r.val s.val)
lemma Raw.prod_zero_left (z : r.val = 0) : (r.prod s).val = 0 := by
  funext x
  change r.val x.1 * _ = 0
  rw [z]
  exact zero_mul _
lemma Raw.prod_zero_right (z : s.val = 0) : (r.prod s).val = 0 := by
  funext x
  change _ * s.val x.2 = 0
  rw [z]
  exact mul_zero _
public instance : One (Obj K S) := ⟨(Raw.one K S).obj⟩
public instance : Mul (Obj K S) where
  mul := Quotient.lift₂ (fun r s : Raw K S => (r.prod s).obj) (by
    intro r s r' s' h g
    rw [Raw.obj_eq]
    rcases (show Raw.Rel r r' from h) with ⟨e,he,hv⟩ | ⟨a,b⟩
    · rcases (show Raw.Rel s s' from g) with ⟨f,hf,hw⟩ | ⟨a,b⟩
      · exact .inl ⟨e.prodCongr f, fun i _ _ h => ⟨he i h.1, hf i h.2⟩,
          fun x => congrArg₂ (· * ·) (hv x.1) (hw x.2)⟩
      · exact .inr ⟨Raw.prod_zero_right a, Raw.prod_zero_right b⟩
    · exact .inr ⟨Raw.prod_zero_left a, Raw.prod_zero_left b⟩)
@[simp] lemma Raw.one_obj : (Raw.one K S).obj = 1 := rfl
@[simp] lemma Raw.prod_obj (r s : Raw K S) : (r.prod s).obj = r.obj * s.obj := rfl
public instance : CommMonoid (Obj K S) where
  one_mul x := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    rw [← Raw.one_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact .inl ⟨Equiv.uniqueProd r.X Unit, fun _ _ _ h => h.2, fun x => one_mul (r.val x.2)⟩
  mul_one x := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    rw [← Raw.one_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact .inl ⟨Equiv.prodUnique r.X Unit, fun _ _ _ h => h.1, fun x => mul_one (r.val x.1)⟩
  mul_comm x y := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    rw [← Raw.prod_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact .inl ⟨Equiv.prodComm r.X s.X, fun _ _ _ h => ⟨h.2, h.1⟩,
      fun x => mul_comm (r.val x.1) (s.val x.2)⟩
  mul_assoc x y z := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    obtain ⟨t, rfl⟩ := z.exists_rep
    simp only [← Raw.prod_obj, Raw.obj_eq]
    exact .inl ⟨Equiv.prodAssoc r.X s.X t.X, fun _ _ _ h => ⟨h.1.1, h.1.2, h.2⟩,
      fun x => mul_assoc (r.val x.1.1) (s.val x.1.2) (t.val x.2)⟩
namespace Raw
public abbrev pi [Fintype I] (R : I → Raw K S) : Raw K S :=
  .of (.pi fun i => (R i).lay) (tpi fun i => (R i).val)
@[simp] lemma pi_obj [Fintype I] (R : I → Raw K S) :
    (pi R).obj = ∏ i, (R i).obj := by
  classical
  induction hn : Fintype.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    rcases isEmpty_or_nonempty I with he | ⟨⟨i⟩⟩
    · rw [Fintype.prod_empty, ← one_obj, obj_eq]
      exact .inl ⟨Equiv.ofUnique _ _, fun _ _ _ _ => trivial,
        fun x => Fintype.prod_empty (f := fun i => (R i).val (x i))⟩
    · let T (j : {j // j ≠ i}) := R j
      have ht : (pi T).obj = ∏ j : {j // j ≠ i}, (R j).obj :=
        ih _ (hn ▸ Fintype.card_subtype_lt (p := (· ≠ i)) (x := i) (not_not.mpr rfl)) T rfl
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, ← ht, ← prod_obj, obj_eq]
      exact .inl ⟨Equiv.piSplitAt i (fun j => (R j).X), fun _ _ _ h => ⟨h i, fun _ => h _⟩,
        fun x => Fintype.prod_eq_mul_prod_subtype_ne (fun j => (R j).val (x j)) i⟩
public abbrev power (r : Raw K S) (n : ℕ) := pi (fun _ : Fin n => r)
@[simp] lemma power_obj (r : Raw K S) (n : ℕ) : (r.power n).obj = r.obj ^ n := by
  simp only [power, pi_obj, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
public abbrev map (f : S → S') (r : Raw K S) : Raw K S' :=
  .of (r.lay.map f) r.val
lemma map_prod (f : S → S') (r s : Raw K S) :
    map f (r.prod s) = (r.map f).prod (s.map f) :=
  congrArg (fun L => of L (r.prod s).val) (Layout.map_prod ..)
lemma map_one (f : S → S') : map f (one K S) = one K S' := by
  refine congrArg (fun L => of L (one K S).val)
    (show (Layout.subsingle S Unit).map f = .subsingle S' Unit from ?_)
  apply Layout.ext; intro _ _ _
  simp
lemma map_map (f : S → S') (g : S' → S'') (r : Raw K S) :
    (r.map f).map g = r.map (g ∘ f) :=
  congrArg (fun L => of L r.val) (Layout.map_comp ..).symm
lemma map_id (r : Raw K S) : r.map id = r :=
  congrArg (fun L => of L r.val) (Layout.map_id _)
lemma Iso.map (h : Iso r s) (f : S → S') : Iso (r.map f) (s.map f) :=
  let ⟨e, he, hv⟩ := h
  ⟨e, he.map f, hv⟩
end Raw
public abbrev Raw.zero (K S : Type) [Field K] : Raw K S :=
  .of (.subsingle S Unit) 0
public instance : Zero (Obj K S) := ⟨(Raw.zero K S).obj⟩
@[simp] lemma Raw.zero_obj : (Raw.zero K S).obj = 0 := rfl
lemma Raw.obj_zero : r.obj = 0 ↔ r.val = 0 := by
  rw [← zero_obj, obj_eq]
  exact ⟨fun h => h.zero rfl, fun z => .inr ⟨z,rfl⟩⟩
lemma Raw.obj_ne : r.obj ≠ 0 ↔ r.val ≠ 0 := not_congr Raw.obj_zero
lemma Raw.exists_ne (h : r.obj ≠ 0) : ∃ i, r.val i ≠ 0 := by
  by_contra! g
  exact h (obj_zero.mpr (funext g))
lemma Raw.iso_of (h : r.obj = s.obj) (z : r.obj ≠ 0) : r.Iso s :=
  (obj_eq.mp h).resolve_right fun hz => z (obj_zero.mpr hz.1)
public instance : CommMonoidWithZero (Obj K S) where
  zero_mul x := by
    obtain ⟨r,rfl⟩ := x.exists_rep
    exact (@Raw.obj_zero _ _ _ ((Raw.zero K S).prod r)).mpr (Raw.prod_zero_left rfl)
  mul_zero x := by
    obtain ⟨r,rfl⟩ := x.exists_rep
    exact (@Raw.obj_zero _ _ _ (r.prod (.zero K S))).mpr (Raw.prod_zero_right rfl)
public instance : Nontrivial (Obj K S) :=
  ⟨1, 0, fun h => one_ne_zero (congrFun ((Raw.obj_zero (r := .one K S)).mp h) ())⟩
public def Obj.map (f : S → S') : Obj K S →*₀ Obj K S' where
  map_zero' := Raw.obj_zero.mpr rfl
  toFun := Quotient.lift (fun r => (r.map f).obj)
    (fun r s h => Raw.obj_eq.mpr ((show r.Rel s from h).imp (fun i => i.map f) id))
  map_one' := congrArg Raw.obj (Raw.map_one f)
  map_mul' x y := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    exact congrArg Raw.obj (Raw.map_prod f r s)
@[simp] lemma Raw.map_obj (f : S → S') (r : Raw K S) :
    (r.map f).obj = Obj.map f r.obj := rfl
lemma Obj.map_map (f : S → S') (g : S' → S'') (x : Obj K S) :
    map g (map f x) = map (g ∘ f) x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact congrArg Raw.obj (Raw.map_map f g r)
lemma Obj.map_id (x : Obj K S) : map id x = x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact congrArg Raw.obj (Raw.map_id r)
public instance : NoZeroDivisors (Obj K S) where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    obtain ⟨r,rfl⟩ := x.exists_rep
    obtain ⟨s,rfl⟩ := y.exists_rep
    rw [← Raw.prod_obj,Raw.obj_zero] at h
    by_contra! g
    obtain ⟨i,hi⟩ := Raw.exists_ne g.1
    obtain ⟨j,hj⟩ := Raw.exists_ne g.2
    exact mul_ne_zero hi hj (congrFun h (i,j))
@[simp] lemma Obj.map_eq_zero (f : S → S') (x : Obj K S) : map f x = 0 ↔ x = 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  rw [← Raw.map_obj, Raw.obj_zero, Raw.obj_zero]
lemma Raw.res_zero (r : Raw K S) (z : s.val = 0) : r.lay.Res r.val s.lay s.val := by
  let := Fintype.ofFinite r.X
  rw [z]
  change r.lay.Res r.val s.lay (fun _ => 0)
  simpa using Layout.res_kernel r.val ((r.lay.prod s.lay).pure_const (0 : K))
lemma Raw.Rel.res (h : Rel r s) : r.lay.Res r.val s.lay s.val := by
  rcases h with i|z
  · obtain ⟨e,a,h⟩ := i.symm
    rw [funext h]
    exact Layout.res_pull _ a
  · exact Raw.res_zero r z.2
namespace Obj
public def Res : Obj K S → Obj K S → Prop :=
  Quotient.lift₂ (fun r s : Raw K S => r.lay.Res r.val s.lay s.val) (by
    intro a b c d f g
    change a.Rel c at f
    change b.Rel d at g
    exact propext ⟨fun h => (f.symm.res.trans h).trans g.res,
      fun h => (f.res.trans h).trans g.symm.res⟩)
variable {x y z a b : Obj K S}
lemma res_obj : r.obj.Res s.obj ↔ r.lay.Res r.val s.lay s.val := Iff.rfl
lemma Res.refl (x : Obj K S) : x.Res x := by
  induction x using Obj.induct
  exact res_obj.mpr (Layout.res_refl _ _)
lemma Res.trans (h : x.Res y) (g : y.Res z) : x.Res z := by
  induction x using Obj.induct; induction y using Obj.induct; induction z using Obj.induct
  exact res_obj.mpr ((res_obj.mp h).trans (res_obj.mp g))
lemma Res.zero (x : Obj K S) : x.Res 0 := by
  induction x using Obj.induct
  rw [← Raw.zero_obj,res_obj]
  exact Raw.res_zero _ rfl
lemma Res.mul (h : x.Res y) (g : a.Res b) : (x * a).Res (y * b) := by
  induction x using Obj.induct; induction y using Obj.induct
  induction a using Obj.induct; induction b using Obj.induct
  rw [← Raw.prod_obj, ← Raw.prod_obj,res_obj]
  exact (res_obj.mp h).tmul (res_obj.mp g)
lemma Res.ne (h : x.Res y) (hy : y ≠ 0) : x ≠ 0 := by
  rintro rfl
  obtain ⟨r,rfl⟩ := y.exists_rep
  rw [← Raw.zero_obj,res_obj] at h
  obtain ⟨_,_,e⟩ := h
  exact hy (Raw.obj_zero.mpr (funext fun i => by rw [e]; simp [Raw.zero,Raw.of]))
lemma Res.pure (hx : x ≠ 0) (h : r.lay.Pure r.val) : x.Res r.obj := by
  obtain ⟨s,rfl⟩ := x.exists_rep
  obtain ⟨i,hi⟩ := Raw.exists_ne hx
  rw [res_obj]
  have eq : r.val = fun j => s.val i * ((s.val i)⁻¹ * r.val j) := by
    funext j; rw [mul_inv_cancel_left₀ hi]
  rw [eq]
  exact Layout.res_pull_mul (f := fun _ => i) s.val (fun k _ _ _ => s.lay.refl k i)
    ((r.lay.pure_const _).mul h)
lemma Res.one (hx : x ≠ 0) : x.Res 1 :=
  Res.pure (r := .one K S) hx (Layout.pure_const _ 1)
lemma Res.map (h : x.Res y) (f : S → S') : (Obj.map f x).Res (Obj.map f y) := by
  induction x using Obj.induct; induction y using Obj.induct
  rw [← Raw.map_obj, ← Raw.map_obj,res_obj]
  exact (res_obj.mp h).map f
lemma Res.pow (h : x.Res y) (n : ℕ) : (x^n).Res (y^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact Res.refl _
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h
lemma Res.prod {J : Type*} {s : Finset J} {f g : J → Obj K S}
    (h : ∀ i ∈ s, (f i).Res (g i)) :
    (∏ i ∈ s, f i).Res (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact Res.refl _
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))
public def supp (x : Obj K S) : Set S := if x = 0 then ∅ else (Quotient.out x).lay.supp
@[simp] lemma supp_zero : (0 : Obj K S).supp = ∅ := if_pos rfl
lemma supp_obj (hr : r.obj ≠ 0) : r.obj.supp = r.lay.supp := by
  rw [supp, if_neg hr]
  obtain ⟨e,he,_⟩ := Raw.iso_of (Quotient.out_eq r.obj).symm hr
  apply Set.Subset.antisymm
  · rintro i ⟨x,y,h⟩
    refine ⟨e.symm x, e.symm y, fun g => h ?_⟩
    simpa using he i g
  · rintro i ⟨x,y,h⟩
    refine ⟨e x, e y, fun g => h ?_⟩
    simpa using he.symm i g
lemma supp_obj_le (r : Raw K S) : r.obj.supp ⊆ r.lay.supp := by
  by_cases h : r.obj = 0
  · simp [h]
  · exact Set.Subset.rfl.trans (supp_obj h).subset
lemma finite_supp (x : Obj K S) : x.supp.Finite := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  exact r.lay.finite_supp.subset (supp_obj_le _)
lemma supp_mul (hx : x ≠ 0) (hy : y ≠ 0) : (x*y).supp = x.supp ∪ y.supp := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨s,rfl⟩ := y.exists_rep
  rw [← Raw.prod_obj, supp_obj (by rw [Raw.prod_obj]; exact mul_ne_zero hx hy),
    supp_obj hx, supp_obj hy]
  apply Set.Subset.antisymm (Layout.supp_prod _ _)
  obtain ⟨i,_⟩ := Raw.exists_ne hx
  obtain ⟨j,_⟩ := Raw.exists_ne hy
  rintro k (⟨u,v,h⟩|⟨u,v,h⟩)
  · exact ⟨(u,j),(v,j), fun a => h a.1⟩
  · exact ⟨(i,u),(i,v), fun a => h a.2⟩
lemma supp_of_dvd (hy : y ≠ 0) (h : x ∣ y) : x.supp ⊆ y.supp := by
  obtain ⟨z,rfl⟩ := h
  rw [supp_mul (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)]
  exact Set.subset_union_left
lemma supp_map (f : S → S') (x : Obj K S) : (map f x).supp = f '' x.supp := by
  by_cases h : x = 0
  · simp [h]
  · obtain ⟨r,rfl⟩ := x.exists_rep
    rw [supp_obj h, ← Raw.map_obj, supp_obj (by rwa [Raw.map_obj,Ne,map_eq_zero])]
    exact Layout.supp_map _ _
lemma map_congr {f g : S → S'} (h : Set.EqOn f g x.supp) : map f x = map g x := by
  by_cases z : x = 0
  · simp [z]
  obtain ⟨r,rfl⟩ := x.exists_rep
  rw [supp_obj z] at h
  exact congrArg (fun L => (Raw.of L r.val).obj) (r.lay.map_congr h)
end Obj
namespace Raw
variable (K)
public abbrev edge (a b : S) (X : Type) [Finite X] : Raw K S :=
  .of (.wire a b X) (wire X K)
@[simp]
lemma edge_ne (a b : S) (X : Type) [Finite X] [Nonempty X] : (edge K a b X).obj ≠ 0 := by
  rw [obj_ne]
  intro h
  have g := congrFun h (Classical.arbitrary X, Classical.arbitrary X)
  simp [wire] at g
variable (a b : S) [Finite X]
lemma map_edge (f : S → S') : (edge K a b X).map f = edge K (f a) (f b) X := by
  refine congrArg (fun L => of L (wire X K))
    (show (Layout.wire a b X).map f = .wire (f a) (f b) X from ?_)
  simp [Layout.wire]
lemma edge_equiv [Finite Y] (e : X ≃ Y) :
    (edge K a b X).obj = (edge K a b Y).obj := by
  refine obj_eq.mpr (.inl ⟨e.prodCongr e,
    fun _ _ _ h => ⟨fun g => congrArg e (h.1 g), fun g => congrArg e (h.2 g)⟩, ?_⟩)
  intro p
  change wire X K p = wire Y K (e p.1, e p.2)
  simp [wire]
lemma edge_pow (n : ℕ) :
    (edge K a b X).obj ^ n = (edge K a b (Fin n → X)).obj := by
  rw [← power_obj, obj_eq]
  refine .inl ⟨Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => X) (fun _ => X),
    fun _ _ _ h => ⟨fun g => funext (fun i => (h i).1 g),
      fun g => funext (fun i => (h i).2 g)⟩, ?_⟩
  intro p
  change ∏ i, wire X K (p i) = wire _ K (fun i => (p i).1, fun i => (p i).2)
  simp [wire, Finset.prod_boole, funext_iff]
variable [Finite I]
public abbrev label (f : I → S) (X : Type) [Finite X] : Raw K S :=
  .of (.shared f X) (shared I X K)
@[simp] lemma label_ne (f : I → S) (X : Type) [Finite X] [Nonempty X] :
    (label K f X).obj ≠ 0 := by
  rw [obj_ne]
  intro h
  have g := congrFun h (fun _ => Classical.arbitrary X)
  simp [shared] at g
lemma map_label (g : S → S') (f : I → S) :
    (label K f X).map g = label K (g ∘ f) X := by
  refine congrArg (fun L => of L (shared I X K))
    (show (Layout.shared f X).map g = .shared (g ∘ f) X from ?_)
  simp [Layout.shared]
lemma label_pow (f : I → S) (n : ℕ) :
    (label K f X).obj ^ n = (label K f (Fin n → X)).obj := by
  rw [← power_obj, obj_eq]
  refine .inl ⟨Equiv.piComm (fun _ _ => X),
    fun _ _ _ h i g => funext (fun j => h j i g), ?_⟩
  intro p
  change ∏ j, shared I X K (p j) = shared I _ K (fun i j => p j i)
  simp [shared, Finset.prod_boole, funext_iff]
  exact if_congr (forall_comm.trans (forall_congr' fun _ => forall_comm)) rfl rfl
end Raw
variable {L : Type} [Field L]
public abbrev Raw.base (f : K →+* L) (r : Raw K S) : Raw L S :=
  .of r.lay (fun i => f (r.val i))
lemma Raw.base_obj_zero (f : K →+* L) : (r.base f).obj = 0 ↔ r.obj = 0 := by
  rw [obj_zero,obj_zero,funext_iff,funext_iff]
  refine forall_congr' fun i => ?_
  change f (r.val i) = 0 ↔ r.val i = 0
  constructor
  · exact fun h => of_not_not fun g => ((isUnit_iff_ne_zero.mpr g).map f).ne_zero h
  · rintro h; rw [h,map_zero]
public def Obj.base (f : K →+* L) : Obj K S →*₀ Obj L S where
  toFun := Quotient.lift (fun r => (r.base f).obj) (by
    intro r s h
    rcases h with ⟨e,a,h⟩ | ⟨z,z'⟩
    · exact Raw.obj_eq.mpr (.inl ⟨e,a,fun i => congrArg f (h i)⟩)
    · exact ((Raw.base_obj_zero f).mpr (Raw.obj_zero.mpr z)).trans
        ((Raw.base_obj_zero f).mpr (Raw.obj_zero.mpr z')).symm)
  map_zero' := (Raw.base_obj_zero (r := .zero K S) f).mpr rfl
  map_one' := show ((Raw.one K S).base f).obj = (Raw.one L S).obj from
    congrArg (fun t => (Raw.of (.subsingle S Unit) t).obj) (funext fun _ => map_one f)
  map_mul' x y := by
    obtain ⟨r,rfl⟩ := x.exists_rep
    obtain ⟨s,rfl⟩ := y.exists_rep
    exact congrArg (fun t => (Raw.of (r.lay.prod s.lay) t).obj)
      (funext fun i => map_mul f (r.val i.1) (s.val i.2))
@[simp] lemma Raw.base_obj (f : K →+* L) : (r.base f).obj = Obj.base f r.obj := rfl
lemma Obj.Res.base {x y : Obj K S} (h : x.Res y) (f : K →+* L) :
    (Obj.base f x).Res (Obj.base f y) := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨s,rfl⟩ := y.exists_rep
  rw [← Raw.base_obj, ← Raw.base_obj, Obj.res_obj]
  exact (Obj.res_obj.mp h).hom f
@[simp]
lemma Obj.base_eq_zero (f : K →+* L) (x : Obj K S) : base f x = 0 ↔ x = 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  exact Raw.base_obj_zero f
lemma Obj.map_base (g : S → S') (f : K →+* L) (x : Obj K S) :
    map g (base f x) = base f (map g x) := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  rfl
end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Price.Basic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
variable {S S' X Y Z : Type}
theorem bits_nonneg (X : Type) : 0 ≤ bits X := by
  unfold bits
  rcases Nat.eq_zero_or_pos (Nat.card X) with h|h
  · simp [h]
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)
theorem bits_congr (e : X ≃ Y) : bits X = bits Y := by
  rw [bits,bits,Nat.card_congr e]
theorem bits_eq (X : Type) [Fintype X] :
    bits X = Real.logb 2 (Fintype.card X) := by rw [bits, Nat.card_eq_fintype_card]
theorem bits_le_iff (X : Type) [Fintype X] [Nonempty X] (r : ℝ) :
    bits X ≤ r ↔ (Fintype.card X : ℝ) ≤ (2 : ℝ)^r := by
  rw [bits_eq, Real.logb_le_iff_le_rpow (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)]
theorem rpow_bits (X : Type) [Fintype X] [Nonempty X] :
    (2 : ℝ)^(bits X) = Fintype.card X := by
  rw [bits_eq, Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)]
theorem card_le_rpow_bits (X : Type) [Fintype X] :
    (Fintype.card X : ℝ) ≤ (2 : ℝ)^(bits X) := by
  rcases isEmpty_or_nonempty X with h|h
  · rw [Fintype.card_eq_zero, Nat.cast_zero]
    positivity
  rw [rpow_bits]
theorem bits_subsingleton (X : Type) [Subsingleton X] : bits X = 0 := by
  rcases isEmpty_or_nonempty X with h|h
  · simp [bits,Nat.card_of_isEmpty]
  simp [bits,Nat.card_unique]
@[simp] theorem bits_bool : bits Bool = 1 := by norm_num [bits_eq]
theorem bits_fun (X Y : Type) [Finite X] :
    bits (X → Y) = Nat.card X * bits Y := by
  rw [bits,bits,Nat.card_fun,Nat.cast_pow,Real.logb_pow]
theorem bits_prod (X Y : Type) [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] :
    bits (X × Y) = bits X + bits Y := by
  rw [bits,Nat.card_prod,Nat.cast_mul,Real.logb_mul
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  rfl
theorem bits_pi {I : Type} [Fintype I] (X : I → Type)
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] :
    bits (∀ i, X i) = ∑ i, bits (X i) := by
  rw [bits,Nat.card_pi,Nat.cast_prod,Real.logb_prod _ _
    (fun _ _ => Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  rfl
namespace Wires
public def map (W : Wires S) (f : S → S') : Wires S' where
  E := W.E
  src := fun i => f (W.src i)
  dst := fun i => f (W.dst i)
  alphabet := W.alphabet
theorem layout_map (W : Wires S) (f : S → S') :
    (W.map f).layout = W.layout.map f := by
  simp [map,layout,Layout.wire]
theorem cost_map_le [Dist S] [Dist S'] (W : Wires S) (f : S → S') {c : ℝ}
    (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    (W.map f).cost ≤ c * W.cost := by
  simp only [map,cost,Finset.mul_sum, ← mul_assoc]
  exact Finset.sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_right (hf _ _) (bits_nonneg _)
public def empty (S : Type) : Wires S where
  E := Empty
  src := Empty.elim
  dst := Empty.elim
  alphabet := fun _ => Unit
public def single (s t : S) (X : Type) [Finite X] [Nonempty X] : Wires S where
  E := Unit
  src := fun _ => s
  dst := fun _ => t
  alphabet := fun _ => X
  finA := fun _ => Fintype.ofFinite X
public def append (V W : Wires S) : Wires S where
  E := V.E ⊕ W.E
  src := Sum.elim V.src W.src
  dst := Sum.elim V.dst W.dst
  alphabet := Sum.elim V.alphabet W.alphabet
  finA := Sum.rec V.finA W.finA
  nonempty := Sum.rec V.nonempty W.nonempty
theorem cost_append [Dist S] (V W : Wires S) :
    (V.append W).cost = V.cost + W.cost := by
  exact Fintype.sum_sum_type (fun i : V.E ⊕ W.E =>
    dist ((V.append W).src i) ((V.append W).dst i) * bits ((V.append W).alphabet i))
public def join (V W : Wires S) (p : V.Index × W.Index) : (V.append W).Index :=
  Sum.rec p.1 p.2
theorem tensor_join (V W : Wires S) (p : V.Index × W.Index) (K : Type) [CommSemiring K] :
    (V.append W).tensor K (V.join W p) = tmul (V.tensor K) (W.tensor K) p := by
  exact Fintype.prod_sum_type (fun i : V.E ⊕ W.E =>
    wire ((V.append W).alphabet i) K (V.join W p i))
theorem local_join (V W : Wires S) :
    (V.layout.prod W.layout).Local (V.append W).layout (V.join W) := by
  intro s x y h i
  cases i with
  | inl i => exact h.1 i
  | inr i => exact h.2 i
end Wires
variable [Dist S] {L : Layout S X} {M : Layout S Y}
variable {T T' : X → ℂ} {U : Y → ℂ} {p q r d : ℝ}
theorem Wires.supply (W : Wires S) : Supply W.layout (W.tensor ℂ) W.cost :=
  ⟨W, le_rfl, W.layout.res_refl _⟩
theorem Supply.mono (h : Supply L T p) (hp : p ≤ q) : Supply L T q := by
  obtain ⟨W,hw,e⟩ := h
  exact ⟨W,hw.trans hp,e⟩
theorem Supply.res [Finite X] (h : Supply L T p) (hr : L.Res T M U) :
    Supply M U p := by
  obtain ⟨W,hw,e⟩ := h
  exact ⟨W,hw,e.trans hr⟩
theorem Supply.pull [Finite X] (h : Supply L T p)
    {f : Y → X} (hf : M.Local L f) : Supply M (fun y => T (f y)) p :=
  h.res (Layout.res_pull T hf)
theorem Supply.map [Dist S'] (h : Supply L T p) (f : S → S') {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    Supply (L.map f) T (c * p) := by
  obtain ⟨W,hw,e⟩ := h
  refine ⟨W.map f, (W.cost_map_le f hf).trans (mul_le_mul_of_nonneg_left hw hc), ?_⟩
  rw [W.layout_map f]
  exact e.map f
theorem Supply.tmul (h : Supply L T p) (k : Supply M U q) :
    Supply (L.prod M) (tmul T U) (p + q) := by
  obtain ⟨V,hv,e⟩ := h
  obtain ⟨W,hw,e'⟩ := k
  have z := (V.append W).supply.pull (V.local_join W)
  rw [funext (fun p => V.tensor_join W p ℂ), Wires.cost_append] at z
  exact (z.res (e.tmul e')).mono (add_le_add hv hw)
theorem Layout.Pure.supply (h : L.Pure T) : Supply L T 0 := by
  let W := Wires.empty S
  let a : W.Index := fun i => Empty.elim i
  have hc : W.cost = 0 := by
    have : IsEmpty W.E := show IsEmpty Empty from inferInstance
    simp [Wires.cost]
  have he : W.tensor ℂ a = 1 := by
    have : IsEmpty W.E := show IsEmpty Empty from inferInstance
    simp [Wires.tensor, tpi]
  have z := W.supply.res
    (Layout.res_pull_mul _ (L.local_const W.layout a) h)
  simpa only [hc,he,one_mul] using z
theorem supply_wire (s t : S) (X : Type) [Finite X] :
    Supply (Layout.wire s t X) (wire X ℂ) (dist s t * bits X) := by
  rcases isEmpty_or_nonempty X with he | hn
  · rw [bits_subsingleton, mul_zero]
    have e : wire X ℂ = fun _ => 1 := funext fun p => isEmptyElim p.1
    rw [e]
    exact (Layout.pure_const ..).supply
  let W := Wires.single s t X
  let a (p : X × X) : W.Index := fun _ => p
  have ha : (Layout.wire s t X).Local W.layout a := fun _ _ _ h _ => h
  have hc : W.cost = dist s t * bits X := by
    have hcard : @Fintype.card W.E W.finE = 1 :=
      @Fintype.card_unique W.E (show Unique Unit from inferInstance) W.finE
    simp only [Wires.cost]
    change (∑ _ : W.E, dist s t * bits X) = _
    rw [Finset.sum_const, Finset.card_univ, hcard, one_nsmul]
  have he (p) : W.tensor ℂ (a p) = wire X ℂ p := by
    have hcard : @Fintype.card W.E W.finE = 1 :=
      @Fintype.card_unique W.E (show Unique Unit from inferInstance) W.finE
    change (∏ _ : W.E, wire X ℂ p) = _
    rw [Finset.prod_const, Finset.card_univ, hcard, pow_one]
  simpa only [hc,he] using W.supply.pull ha
theorem Supply.mul [Finite X] (h : Supply L T p) (k : Supply L T' q) :
    Supply L (fun x => T x * T' x) (p + q) :=
  (h.tmul k).pull (L.local_id.prod L.local_id)
theorem supply_prod [Finite X] {I : Type*} {s : Finset I} {T : I → X → ℂ} {p : I → ℝ}
    (h : ∀ i ∈ s, Supply L (T i) (p i)) :
    Supply L (fun x => ∏ i ∈ s, T i x) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (L.pure_const (1 : ℂ)).supply
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem supply_tpi {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)]
    {L : ∀ i, Layout S (X i)} {T : ∀ i, X i → ℂ} {p : I → ℝ}
    (h : ∀ i, Supply (L i) (T i) (p i)) :
    Supply (Layout.pi L) (tpi T) (∑ i, p i) :=
  supply_prod (fun i _ => (h i).pull (Layout.local_eval L i))
theorem Supply.tpow [Finite X] (h : Supply L T p) (n : ℕ) :
    Supply (L.pow n) (tpow T n) (n * p) := by
  simpa using supply_tpi (fun _ : Fin n => h)
theorem Supply.short (h : Supply L T p) : ShortSupply L T p 0 :=
  ⟨Unit, inferInstance, fun _ => T, by simp, fun _ => h, by simp⟩
namespace ShortSupply
theorem zero (L : Layout S X) (p r : ℝ) : ShortSupply L 0 p r :=
  ⟨Empty, inferInstance, Empty.elim,
    by simp only [Fintype.card_empty, Nat.cast_zero]; positivity, fun i => i.elim, by simp⟩
theorem mono (h : ShortSupply L T p r) (hp : p ≤ q) (hr : r ≤ d) :
    ShortSupply L T q d := by
  obtain ⟨I,inst,W,hc,hw,e⟩ := h
  exact ⟨I,inst,W,hc.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hr),
    fun i => (hw i).mono hp,e⟩
theorem map [Dist S'] (h : ShortSupply L T p r) (f : S → S') {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    ShortSupply (L.map f) T (c * p) r := by
  obtain ⟨I,inst,W,hI,hw,e⟩ := h
  exact ⟨I,inst,W,hI,fun i => (hw i).map f hc hf,e⟩
theorem res [Finite X] (h : ShortSupply L T p r) (hr : L.Res T M U) :
    ShortSupply M U p r := by
  let := Fintype.ofFinite X
  rw [Layout.res_iff] at hr
  obtain ⟨f,hf,e⟩ := hr
  obtain ⟨I,inst,W,hI,hw,he⟩ := h
  refine ⟨I,inst,fun i y => ∑ x, W i x * f (x,y), hI,
    fun i => (hw i).res (Layout.res_kernel (W i) hf), ?_⟩
  funext y
  simp only [e,he,Finset.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
theorem pull [Finite X] (h : ShortSupply L T p r)
    {f : Y → X} (hf : M.Local L f) : ShortSupply M (fun y => T (f y)) p r :=
  h.res (Layout.res_pull T hf)
theorem tmul (h : ShortSupply L T p r) (k : ShortSupply M U q d) :
    ShortSupply (L.prod M) (tmul T U) (p + q) (r + d) := by
  obtain ⟨I,inst,V,hI,hv,rfl⟩ := h
  obtain ⟨J,inst',W,hJ,hw,rfl⟩ := k
  refine ⟨I × J, inferInstance, fun a => Tensor.tmul (V a.1) (W a.2), ?_,
    fun a => (hv a.1).tmul (hw a.2), ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul, Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul hI hJ (by positivity) (by positivity)
  · funext a
    simp only [Fintype.sum_prod_type, tmul_apply, Finset.sum_apply]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
theorem mul [Finite X] (h : ShortSupply L T p r) (k : ShortSupply L T' q d) :
    ShortSupply L (fun x => T x * T' x) (p + q) (r + d) :=
  (h.tmul k).pull (L.local_id.prod L.local_id)
end ShortSupply
theorem Supply.tp [Finite X] (h : Supply L T p) : TP L T p :=
  fun ε hε => Filter.Eventually.of_forall fun n =>
    (h.tpow n).short.mono (by linarith only [mul_nonneg hε.le (Nat.cast_nonneg n)])
      (mul_nonneg hε.le (Nat.cast_nonneg n))
theorem Layout.Pure.tp [Finite X] (h : L.Pure T) : TP L T 0 := h.supply.tp
theorem Layout.At.tp [Finite X] {s : S} (h : L.At s T) : TP L T 0 := h.pure.tp
theorem Wires.tp (W : Wires S) : TP W.layout (W.tensor ℂ) W.cost := W.supply.tp
theorem tp_wire (s t : S) (X : Type) [Finite X] :
    TP (Layout.wire s t X) (wire X ℂ) (dist s t * bits X) :=
  (supply_wire ..).tp
namespace TP
theorem mono (h : TP L T p) (hp : p ≤ q) : TP L T q := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact hn.mono (by gcongr) le_rfl
theorem congr (h : TP L T p) (e : ∀ x, T x = T' x) : TP L T' p := funext e ▸ h
theorem of_forall_lt (h : ∀ q, p < q → TP L T q) : TP L T p := by
  intro ε hε
  filter_upwards [h (p + ε/2) (by linarith) _ (half_pos hε)] with n hn
  exact hn.mono (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
theorem zero (L : Layout S X) (p : ℝ) : TP L 0 p := by
  intro ε _
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have e : tpow (0 : X → ℂ) n = 0 := by funext x; simp [hn.ne']
  rw [e]
  exact ShortSupply.zero ..
theorem const (L : Layout S X) [Finite X] (c : ℂ) : TP L (fun _ => c) 0 :=
  (L.pure_const c).tp
theorem res [Finite X] (h : TP L T p) (hr : L.Res T M U) : TP M U p := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact hn.res (hr.tpow n)
theorem pull [Finite X] (h : TP L T p) {f : Y → X} (hf : M.Local L f) :
    TP M (fun y => T (f y)) p := h.res (Layout.res_pull T hf)
theorem map [Dist S'] (h : TP L T p) (f : S → S') {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    TP (L.map f) T (c * p) := by
  intro ε hε
  let δ := ε / (c+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : c * δ + δ = ε := by unfold δ; field_simp
  filter_upwards [h δ hδ] with n hn
  replace hn := hn.map f hc hf
  rw [Layout.pow, Layout.map_pi, ← mul_assoc, mul_add] at hn
  exact hn.mono (by gcongr; linarith) (by gcongr; linarith [mul_nonneg hc hδ.le])
theorem mul [Finite X] (h : TP L T p) (k : TP L T' q) :
    TP L (fun x => T x * T' x) (p + q) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), k _ (half_pos hε)] with n hn kn
  have e : tpow (fun x => T x * T' x) n = fun x => tpow T n x * tpow T' n x := by
    funext x; simp [Finset.prod_mul_distrib]
  rw [e]
  exact (hn.mul kn).mono (le_of_eq (by ring)) (le_of_eq (by ring))
theorem tmul [Finite X] [Finite Y] (h : TP L T p) (k : TP M U q) :
    TP (L.prod M) (tmul T U) (p + q) :=
  (h.pull (L.local_fst M)).mul (k.pull (L.local_snd M))
theorem smul [Finite X] (h : TP L T p) (c : ℂ) : TP L (c • T) p :=
  ((const L c).mul h).mono (zero_add p).le
theorem prod [Finite X] {I : Type*} {s : Finset I} {T : I → X → ℂ} {p : I → ℝ}
    (h : ∀ i ∈ s, TP L (T i) (p i)) :
    TP L (fun x => ∏ i ∈ s, T i x) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const L 1
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem tpi {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)]
    {L : ∀ i, Layout S (X i)} {T : ∀ i, X i → ℂ} {p : I → ℝ}
    (h : ∀ i, TP (L i) (T i) (p i)) :
    TP (Layout.pi L) (tpi T) (∑ i, p i) :=
  prod (fun i _ => (h i).pull (Layout.local_eval L i))
theorem tpow [Finite X] (h : TP L T p) (n : ℕ) :
    TP (L.pow n) (tpow T n) (n * p) := by
  simpa using tpi (fun _ : Fin n => h)
theorem contract [Finite X] [Fintype Y] {V : X × Y → ℂ} (h : TP (L.prod M) V p) :
    TP L (fun x => ∑ y, V (x,y)) p :=
  h.res (L.res_contract M V)
theorem trace [Finite X] [Fintype Y] {s t : S} {V : X × Y × Y → ℂ}
    (h : TP (L.prod (Layout.wire s t Y)) V p) :
    TP L (fun x => ∑ y, V (x,y,y)) (p + dist s t * bits Y) := by
  refine (h.mul ((tp_wire s t Y).pull (L.local_snd _))).contract.congr (fun x => ?_)
  classical
  simp [wire,Fintype.sum_prod_type]
theorem send [Finite X] [Finite Y] {s t : S} {V : X × Y → ℂ}
    (h : TP (L.prod (Layout.atom t Y)) V p) {g : X → Y} (hg : L.At s g) :
    TP L (fun x => V (x, g x)) (p + dist s t * bits Y) := by
  let := Fintype.ofFinite Y
  have hf : (L.prod (Layout.atom t Y)).Local (Layout.wire s t Y)
      (fun u => (g u.1,u.2)) :=
    (hg.local_atom.comp (L.local_fst _)).prod (L.local_snd _)
  refine (h.mul ((tp_wire s t Y).pull hf)).contract.congr (fun x => ?_)
  classical
  simp [wire]
theorem move [Finite X] [Finite Y] {t : S} {V : X × Y → ℂ}
    (h : TP (L.prod (Layout.atom t Y)) V p) (s : S) :
    TP (L.prod (Layout.atom s Y)) V (p + dist s t * bits Y) := by
  let M := L.prod (Layout.atom s Y)
  have hf : (M.prod (Layout.atom t Y)).Local (L.prod (Layout.atom t Y))
      (fun u => (u.1.1,u.2)) := fun _ _ _ h => ⟨h.1.1,h.2⟩
  have hg : M.At s Prod.snd := fun _ _ h => h.2 rfl
  exact (h.pull hf).send hg
end TP
namespace Width
variable {A B : Set S}
theorem mono (h : Width A p) (hp : p ≤ q) : Width A q where
  nonneg := h.nonneg.trans hp
  tp f hf X := (h.tp f hf X).mono (mul_le_mul_of_nonneg_right hp (bits_nonneg X))
theorem subset (h : Width A p) (hB : B ⊆ A) : Width B p where
  nonneg := h.nonneg
  tp f hf X := h.tp f (fun i => hB (hf i)) X
end Width
theorem TP.sum_res [Finite X] [Finite Y] (h : TP L T p)
    {I : Type} [Fintype I] {U : I → Y → ℂ} {w : ℝ}
    (hw : Width (L.supp ∪ M.supp) w)
    (hr : ∀ i, L.Res T M (U i)) :
    TP M (fun y => ∑ i, U i y) (p + w * bits I) := by
  let s := (L.finite_supp.union M.finite_supp).toFinset
  have he : (s : Set S) = L.supp ∪ M.supp := by simp [s]
  have hw' := hw.tp (fun i : s => (i:S))
    (by rw [← he]; exact fun i => i.property) I
  exact (h.tmul hw').res
    (Layout.res_sum_shared s
      (by rw [he]; exact Set.subset_union_left)
      (by rw [he]; exact Set.subset_union_right) hr)
end OAI.NumberTheory.Transcendence.Tensor
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Price.Power ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
variable {S X Y I : Type} [Dist S] {L : Layout S X} {T : X → ℂ}
variable {p q r d : ℝ}
namespace ShortSupply
theorem congr (h : ShortSupply L T p r) {U : X → ℂ} (e : ∀ x, T x = U x) :
    ShortSupply L U p r := funext e ▸ h
theorem prod [Finite X] {I : Type*} {s : Finset I} {T : I → X → ℂ} {p r : I → ℝ}
    (h : ∀ i ∈ s, ShortSupply L (T i) (p i) (r i)) :
    ShortSupply L (fun x => ∏ i ∈ s, T i x) (∑ i ∈ s, p i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (L.pure_const (1 : ℂ)).supply.short
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem sum [Fintype I] {T : I → X → ℂ}
    (h : ∀ i, ShortSupply L (T i) p r) :
    ShortSupply L (fun x => ∑ i, T i x) p (bits I + r) := by
  unfold ShortSupply at h
  choose J fin U hc hu he using h
  refine ⟨Σ i, J i, inferInstance, fun a => U a.1 a.2, ?_, fun a => hu a.1 a.2, ?_⟩
  · rw [Fintype.card_sigma, Nat.cast_sum, Real.rpow_add (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ ∑ _i : I, (2:ℝ)^r := Finset.sum_le_sum (fun i _ => hc i)
      _ = (Fintype.card I : ℝ) * _ := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (card_le_rpow_bits _) (by positivity)
  · funext x
    simp only [Fintype.sum_sigma, he, Finset.sum_apply]
theorem format [Finite X] (L : Layout S X) (T : X → ℂ) :
    ShortSupply L T 0 (bits X) := by
  classical
  let := Fintype.ofFinite X
  let U (i x : X) := T i * (if x = i then (1 : ℂ) else 0)
  refine ⟨X, inferInstance, U, card_le_rpow_bits _, ?_, ?_⟩
  · exact fun i => ((L.pure_const (T i)).mul
      (Layout.pure_eq L.local_id (L.local_const L i))).supply
  · funext x; simp [U]
theorem pow_add [Finite X] {m n : ℕ}
    (h : ShortSupply (L.pow m) (tpow T m) p r)
    (k : ShortSupply (L.pow n) (tpow T n) q d) :
    ShortSupply (L.pow (m+n)) (tpow T (m+n)) (p+q) (r+d) := by
  have hf : (L.pow (m+n)).Local (L.pow m) (fun x i => x (Fin.castAdd n i)) :=
    fun _ _ _ e i => e _
  have hg : (L.pow (m+n)).Local (L.pow n) (fun x i => x (Fin.natAdd m i)) :=
    fun _ _ _ e i => e _
  exact ((h.pull hf).mul (k.pull hg)).congr
    (fun x => (Fin.prod_univ_add (fun i => T (x i))).symm)
theorem pow_mul [Finite X] {m n : ℕ}
    (h : ShortSupply ((L.pow n).pow m) (tpow (tpow T n) m) p r) :
    ShortSupply (L.pow (m*n)) (tpow T (m*n)) p r := by
  have hf : (L.pow (m*n)).Local ((L.pow n).pow m)
      (fun x i j => x (finProdFinEquiv (i,j))) :=
    fun _ _ _ e i j => e _
  refine (h.pull hf).congr (fun x => ?_)
  simpa only [Fintype.prod_prod_type,tpow_apply] using
    (finProdFinEquiv.prod_comp (fun i => T (x i)))
end ShortSupply
public def Rate (L : Layout S X) (T : X → ℂ) (p r : ℝ) : Prop :=
  ∃ c : ℝ, ∀ n : ℕ, ShortSupply (L.pow n) (tpow T n) (p*n+c) (r*n+c)
theorem Rate.mono (h : Rate L T p r) (hp : p ≤ q) (hr : r ≤ d) :
    Rate L T q d := by
  obtain ⟨c,h⟩ := h
  exact ⟨c, fun n => (h n).mono (by gcongr) (by gcongr)⟩
theorem shortSupply_initial [Finite X] (L : Layout S X) (T : X → ℂ)
    (p r : ℝ) (n : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ i < n,
      ShortSupply (L.pow i) (tpow T i) (p*i+c) (r*i+c) := by
  induction n with
  | zero => exact ⟨0,le_rfl,fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨c,hc,h⟩ := ih
    let x := - (p*n)
    let y := bits (Fin n → X) - r*n
    let z := max c (max x y)
    have hcz : c ≤ z := le_max_left ..
    refine ⟨z,hc.trans hcz,?_⟩
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
    · exact (h i hi).mono (by gcongr) (by gcongr)
    · have hx : x ≤ z := le_max_of_le_right (le_max_left ..)
      have hy : y ≤ z := le_max_of_le_right (le_max_right ..)
      unfold x at hx
      unfold y at hy
      exact (ShortSupply.format ..).mono (by linarith) (by linarith)
theorem TP.rate [Finite X] (h : TP L T p) (ε : ℝ) (hε : 0 < ε) :
    Rate L T (p+ε) ε := by
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.1 (h ε hε)
  obtain ⟨c,hc,h⟩ := shortSupply_initial L T (p+ε) ε n
  refine ⟨c,fun i => ?_⟩
  rcases lt_or_ge i n with hi|hi
  · exact h i hi
  · exact (hn i hi).mono (le_add_of_nonneg_right hc) (le_add_of_nonneg_right hc)
theorem TP.of_rate (h : ∀ ε : ℝ, 0 < ε → Rate L T (p+ε) ε) : TP L T p := by
  intro ε hε
  obtain ⟨c,h⟩ := h _ (half_pos hε)
  filter_upwards [tendsto_natCast_atTop_atTop (R := ℝ)
      (Filter.eventually_ge_atTop (c / (ε/2)))] with n hn
  have hcn : c ≤ n * (ε/2) := (div_le_iff₀ (half_pos hε)).mp hn
  exact (h n).mono (by linarith) (by linarith)
theorem Rate.of_tpow [Finite X] {m : ℕ} (hm : 0 < m)
    (h : Rate (L.pow m) (tpow T m) (p*m) (r*m)) :
    Rate L T p r := by
  obtain ⟨c,h⟩ := h
  obtain ⟨d,_,k⟩ := shortSupply_initial L T p r m
  refine ⟨c+d,?_⟩
  intro n
  obtain ⟨a,b,hb,rfl⟩ : ∃ a b, b < m ∧ n = a*m + b :=
    ⟨_,_, Nat.mod_lt n hm, (Nat.div_add_mod' n m).symm⟩
  push_cast
  exact ((h a).pow_mul.pow_add (k b hb)).mono
    (le_of_eq (by ring)) (le_of_eq (by ring))
theorem TP.of_tpow [Finite X] {m : ℕ} (hm : 0 < m)
    (h : TP (L.pow m) (Tensor.tpow T m) (m * p)) : TP L T p := by
  refine TP.of_rate (fun ε hε => Rate.of_tpow hm ?_)
  exact (h.rate (ε * m) (by positivity)).mono (le_of_eq (by ring)) le_rfl
theorem ShortSupply.word [Finite X] [Fintype I]
    {Tp : I → X → ℂ} {p r c : I → ℝ}
    (h : ∀ i (n : ℕ),
      ShortSupply (L.pow n) (tpow (Tp i) n) (p i*n + c i) (r i*n + c i))
    {n : ℕ} (f : Fin n → I) :
    ShortSupply (L.pow n) (tpi fun j => Tp (f j))
      ((∑ j, p (f j)) + ∑ i, c i) ((∑ j, r (f j)) + ∑ i, c i) := by
  classical
  let V (i : I) (x : Fin n → X) := ∏ j : {j // f j = i}, Tp (f j.val) (x j)
  have hi (i : I) :
      ShortSupply (L.pow n) (V i)
        ((∑ j : {j // f j = i}, p (f j.val)) + c i)
        ((∑ j : {j // f j = i}, r (f j.val)) + c i) := by
    let m := Fintype.card {j // f j = i}
    let e : Fin m ≃ {j // f j = i} := (Fintype.equivFin _).symm
    have ha : (L.pow n).Local (L.pow m) (fun x j => x (e j)) :=
      fun _ _ _ k j => k _
    have hz (d : I → ℝ) : ∑ j : {j // f j = i}, d (f j.val) = d i*m := by
      simp [show ∀ j : {j // f j = i}, f j.val = i from Subtype.property, m, mul_comm]
    rw [hz,hz]
    exact ((h i m).pull ha).congr (fun x =>
      Fintype.prod_equiv e _ _ (fun j => by rw [(e j).property]))
  have z := ShortSupply.prod (s := Finset.univ) (fun i _ => hi i)
  rw [Finset.sum_add_distrib, Fintype.sum_fiberwise f (fun j => p (f j)),
      Finset.sum_add_distrib, Fintype.sum_fiberwise f (fun j => r (f j))] at z
  exact z.congr (fun x => Fintype.prod_fiberwise f (fun j => Tp (f j) (x j)))
theorem Rate.sum [Finite X] [Fintype I] {T : I → X → ℂ}
    (h : ∀ i, Rate L (T i) p r) :
    Rate L (fun x => ∑ i, T i x) p (bits I + r) := by
  unfold Rate at h
  obtain ⟨c,h⟩ := Classical.axiomOfChoice h
  refine ⟨∑ i, c i, fun n => ?_⟩
  have hw (f : Fin n → I) :
      ShortSupply (L.pow n) (tpi fun j => T (f j)) (p*n + ∑ i, c i) (r*n + ∑ i, c i) := by
    simpa [mul_comm] using
      ShortSupply.word (p := fun _ => p) (r := fun _ => r) (c := c) h f
  have hz := ShortSupply.sum hw
  rw [bits_fun, Nat.card_fin] at hz
  exact (hz.mono le_rfl (le_of_eq (by ring))).congr
    (fun x => (Fintype.prod_sum (fun j i => T i (x j))).symm)
theorem tp_of_blocks [Finite X]
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (I : Type) (_ : Fintype I) (U : I → (Fin n → X) → ℂ),
        0 < n ∧ bits I ≤ ε * n ∧
        (∀ i, TP (L.pow n) (U i) ((p+ε)*n)) ∧
        (∀ x, tpow T n x = ∑ i, U i x)) :
    TP L T p := by
  refine TP.of_rate (fun ε hε => ?_)
  obtain ⟨n,I,inst,U,hn,hI,hu,e⟩ := h _ (half_pos hε)
  refine Rate.of_tpow hn ?_
  rw [funext e]
  exact (Rate.sum (fun i => (hu i).rate (ε/2*n) (by positivity))).mono
    (le_of_eq (by ring)) (by linarith)
end OAI.NumberTheory.Transcendence.Tensor
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Price.Sums ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
variable {I : Type} {n : ℕ}
public def wordType (f : Fin n → I) (i : I) : Fin (n+1) :=
  ⟨Nat.card {j // f j = i}, Nat.lt_succ_of_le (by
    simpa using Nat.card_le_card_of_injective
      (fun j : {j // f j = i} => j.val) Subtype.val_injective)⟩
theorem perm_of_wordType_eq {f g : Fin n → I} (h : wordType f = wordType g) :
    ∃ e : Equiv.Perm (Fin n), ∀ j, g (e j) = f j := by
  classical
  have hc (i : I) : Fintype.card {j // f j = i} = Fintype.card {j // g j = i} := by
    simp only [← Nat.card_eq_fintype_card]
    exact congrArg Fin.val (congrFun h i)
  exact ⟨_, Equiv.ofFiberEquiv_map (fun i => Fintype.equivOfCardEq (hc i))⟩
open Filter in
theorem eventually_poly_le (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (↑(n+1 : ℕ) : ℝ)^k ≤ (2:ℝ)^(ε*n) := by
  let r := (2:ℝ)^ε
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hε
  have hr0 : 0 < r := zero_lt_one.trans hr
  have he : ∀ᶠ m : ℕ in atTop, (m:ℝ)^k / r^m ≤ 1/r :=
    (tendsto_pow_const_div_const_pow_of_one_lt k hr).eventually
      (ge_mem_nhds (by positivity))
  filter_upwards [(tendsto_add_atTop_nat 1).eventually he] with n hn
  have h := (div_le_iff₀ (pow_pos hr0 (n+1))).mp hn
  rwa [pow_succ', ← mul_assoc, one_div, inv_mul_cancel₀ hr0.ne', one_mul,
       show r = (2:ℝ)^ε from rfl, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)] at h
open Filter in
theorem eventually_bits_types (I : Type) [Finite I] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, bits (I → Fin (n+1)) ≤ ε*n := by
  classical
  let := Fintype.ofFinite I
  filter_upwards [eventually_poly_le (Fintype.card I) hε] with n hn
  rw [bits_le_iff, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  exact hn
theorem bits_wordType_fiber [Fintype I] (f : Fin n → I)
    (ℓ : I → ℝ) (hℓ : ∑ i, (2:ℝ)^(-ℓ i) ≤ 1) :
    bits {g // wordType g = wordType f} ≤ ∑ j, ℓ (f j) := by
  classical
  let len (g : Fin n → I) := ∑ j, ℓ (g j)
  let W (g : Fin n → I) := (2:ℝ)^(-len g)
  have hw : ∑ g, W g ≤ 1 := by
    calc
      _ = ∑ g : Fin n → I, ∏ j, (2:ℝ)^(-ℓ (g j)) := by
        simp only [W,len, ← Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2), Finset.sum_neg_distrib]
      _ = (∑ i, (2:ℝ)^(-ℓ i))^n := by
        simpa using (Fintype.prod_sum (fun (_ : Fin n) i => (2:ℝ)^(-ℓ i))).symm
      _ ≤ _ := pow_le_one₀ (Finset.sum_nonneg (fun _ _ => by positivity)) hℓ
  let weight (a : I → Fin (n+1)) := ∑ g : {g // wordType g = a}, W g
  have ha : weight (wordType f) ≤ 1 := by
    have hsum : ∑ a, weight a ≤ 1 :=
      (Fintype.sum_fiberwise wordType W).trans_le hw
    have hnon (a) : 0 ≤ weight a :=
      Finset.sum_nonneg (fun _ _ => by unfold W; positivity)
    exact (Finset.single_le_sum (fun a _ => hnon a) (Finset.mem_univ _)).trans hsum
  have eq (g : {g // wordType g = wordType f}) : W g = W f := by
    obtain ⟨e,he⟩ := perm_of_wordType_eq g.property
    have : len g = len f := Fintype.sum_equiv e _ _ (fun j => congrArg ℓ (he j).symm)
    simp only [W,this]
  simp only [weight,eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ha
  dsimp only [W,len] at ha
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← div_eq_mul_inv] at ha
  have : Nonempty {g // wordType g = wordType f} := ⟨⟨f,rfl⟩⟩
  rw [bits_le_iff]
  simpa using (div_le_iff₀ (by positivity)).mp ha
variable {S X : Type} [Dist S] {L : Layout S X}
omit [Dist S] in
theorem res_of_wordType_eq [Finite X] {f g : Fin n → I} (h : wordType f = wordType g)
    (L : Layout S X) (T : I → X → ℂ) :
    (L.pow n).Res (tpi fun j => T (f j)) (L.pow n) (tpi fun j => T (g j)) := by
  obtain ⟨e,he⟩ := perm_of_wordType_eq h
  have ha : (L.pow n).Local (L.pow n) (fun x j => x (e j)) := fun _ _ _ h j => h _
  have eq : (fun x => tpi (fun j => T (f j)) (fun j => x (e j))) =
      tpi (fun j => T (g j)) := by
    funext x
    exact Fintype.prod_equiv e _ _ (fun j => by simp only [he])
  rw [← eq]
  exact Layout.res_pull _ ha
variable [Finite X] {w p q : ℝ}
theorem tp_sum_length [Fintype I] {T : I → X → ℂ}
    (hw : Width L.supp w)
    (ℓ : I → ℝ) (hℓ : ∑ i, (2:ℝ)^(-ℓ i) ≤ 1)
    (h : ∀ i, TP L (T i) (p - w * ℓ i)) :
    TP L (fun x => ∑ i, T i x) p := by
  classical
  apply tp_of_blocks
  intro ε hε
  obtain ⟨n,hn,hcard⟩ :=
    ((Filter.eventually_gt_atTop 0).and (eventually_bits_types I hε)).exists
  let U (f : Fin n → I) := tpi (fun j => T (f j))
  let V (a : I → Fin (n+1)) (x : Fin n → X) :=
    ∑ f : {f // wordType f = a}, U f x
  refine ⟨n, I → Fin (n+1), inferInstance, V, hn, hcard, ?_, ?_⟩
  · intro a
    rcases isEmpty_or_nonempty {f // wordType f = a} with he | hne
    · exact (TP.zero _ _).congr (fun x => by simp [V])
    obtain ⟨⟨f,rfl⟩⟩ := hne
    have hu := TP.tpi (fun j => h (f j))
    have hw' : Width ((L.pow n).supp ∪ (L.pow n).supp) w :=
      hw.subset (Set.union_subset (L.supp_pow n) (L.supp_pow n))
    have hv := hu.sum_res hw' (fun g : {g // wordType g = wordType f} =>
      res_of_wordType_eq g.property.symm L T)
    refine hv.mono ?_
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (bits_wordType_fiber f ℓ hℓ) hw.nonneg,
                   mul_nonneg hε.le (Nat.cast_nonneg n)]
  · intro x
    exact (Fintype.prod_sum (fun j i => T i (x j))).trans
      (Fintype.sum_fiberwise wordType (fun f => U f x)).symm
theorem TP.sum [Fintype I] {T : I → X → ℂ}
    (hw : Width L.supp w) (h : ∀ i, TP L (T i) p) :
    TP L (fun x => ∑ i, T i x) (p + w * bits I) := by
  refine tp_sum_length hw (fun _ => bits I) ?_ (fun i => (h i).mono (by linarith))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr (card_le_rpow_bits _)
theorem TP.sum_sharp [Fintype I] {T : I → X → ℂ} {p : I → ℝ}
    (hw : Width L.supp w) (hw0 : 0 < w)
    (h : ∀ i, TP L (T i) (p i))
    (hq : ∑ i, (2:ℝ)^(p i/w) ≤ (2:ℝ)^(q/w)) :
    TP L (fun x => ∑ i, T i x) q := by
  refine tp_sum_length hw (fun i => q/w - p i/w) ?_ (fun i => (h i).mono ?_)
  · simp only [neg_sub, Real.rpow_sub (by norm_num : (0:ℝ)<2), ← Finset.sum_div]
    exact (div_le_one (by positivity)).mpr hq
  · exact le_of_eq (by field_simp; ring)
theorem TP.sum_finset {s : Finset I} {T : I → X → ℂ}
    (hw : Width L.supp w) (h : ∀ i ∈ s, TP L (T i) p) :
    TP L (fun x => ∑ i ∈ s, T i x) (p + w * Real.logb 2 s.card) := by
  have h' := TP.sum hw (fun i : s => h i i.property)
  rw [bits_eq, Fintype.card_coe] at h'
  exact h'.congr (fun x =>
    (s.sum_subtype (p := (· ∈ s)) (fun _ => Iff.rfl) (fun i => T i x)).symm)
theorem TP.add {T U : X → ℂ}
    (h : TP L T p) (k : TP L U q) (hw : Width L.supp w) :
    TP L (T + U) (max p q + w) := by
  let V (i : Bool) := if i then T else U
  have hv : ∀ i, TP L (V i) (max p q) := by
    intro i
    cases i
    · exact k.mono (le_max_right ..)
    · exact h.mono (le_max_left ..)
  have z := TP.sum hw hv
  rw [bits_bool,mul_one] at z
  exact z.congr (fun x => by simp [V])
theorem TP.neg {T : X → ℂ} (h : TP L T p) : TP L (-T) p := by
  simpa using h.smul (-1)
theorem TP.sub {T U : X → ℂ}
    (h : TP L T p) (k : TP L U q) (hw : Width L.supp w) :
    TP L (T - U) (max p q + w) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg hw
end OAI.NumberTheory.Transcendence.Tensor
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Signs ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open Tensor
variable {S X Y : Type} [Fintype X] [Fintype Y]
public def SignExpansion (L : Layout S X) (n : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] (f : I → X → ℂ),
    ∃ c : Fin n → ℤ, ∃ d : Fin n → X → ℤ,
      (∀ x, ∑ j, c j * d j x = 1) ∧
      ∀ j, L.Pure (d j) ∧
        ∑ i, ‖∑ x, d j x * f i x‖ ^ 2 ≤ ∑ i, ∑ x, ‖f i x‖ ^ 2
variable {I : Type} [Fintype I]
omit [Fintype X] in
private theorem tintSign (f : I → X → ℂ) (s : Finset X) :
    ∃ σ : X → ℤ, (∀ x, σ x = 1 ∨ σ x = -1) ∧
      ∑ i, ‖∑ x ∈ s, σ x * f i x‖ ^ 2 ≤ ∑ i, ∑ x ∈ s, ‖f i x‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => Or.inl rfl, by simp⟩
  | @insert x s hx ih =>
    obtain ⟨σ, hσ, h⟩ := ih
    let z (i) := ∑ y ∈ s, σ y * f i y
    obtain ⟨e, he, h'⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
        ∑ i, ‖z i + e * f i x‖ ^ 2 ≤ ∑ i, ‖z i‖ ^ 2 + ∑ i, ‖f i x‖ ^ 2 := by
      by_contra! bad
      have p := bad 1 (Or.inl rfl)
      have m := bad (-1) (Or.inr rfl)
      simp only [Int.cast_one, one_mul, Int.cast_neg, neg_mul, ← sub_eq_add_neg] at p m
      have a := Finset.sum_congr (s₁ := Finset.univ) rfl
        (fun i _ => parallelogram_law_with_norm ℂ (z i) (f i x))
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at a
      linarith only [p, m, a]
    let τ (y) := if y = x then e else σ y
    refine ⟨τ, fun y => ?_, ?_⟩
    · unfold τ; split
      · exact he
      · exact hσ y
    have t (i) : ∑ y ∈ insert x s, τ y * f i y = z i + e * f i x := by
      rw [Finset.sum_insert hx, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun y hy => ?_
        have : y ≠ x := by rintro rfl; exact hx hy
        simp [τ, this]
      · simp [τ]
    simp only [t, Finset.sum_insert hx, Finset.sum_add_distrib]
    rw [add_comm]
    exact h'.trans (add_le_add_left h _)
private theorem tintMask [DecidableEq X] (f : I → X → ℂ)
    (n : ℕ) (s : Finset X) (hs : s.card < 2 ^ n) :
    ∃ c : Fin n → ℤ, ∃ d : Fin n → X → ℤ,
      (∀ x, ∑ j, c j * d j x = if x ∈ s then 1 else 0) ∧
      ∀ j, ∑ i, ‖∑ x, d j x * f i x‖ ^ 2 ≤ ∑ i, ∑ x, ‖f i x‖ ^ 2 := by
  induction n generalizing s with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff, Finset.card_eq_zero] at hs
    exact ⟨0, 0, by simp [hs], fun j => Fin.elim0 j⟩
  | succ n ih =>
    obtain ⟨σ, hσ, h⟩ := tintSign f s
    let d₀ (x) := if x ∈ s then σ x else 0
    obtain ⟨e, t, ht, ht'⟩ : ∃ (e : ℤ) (t : Finset X), t.card < 2 ^ n ∧ ∀ x,
        e * d₀ x + 2 * (if x ∈ t then 1 else 0) = (if x ∈ s then 1 else 0) := by
      rw [pow_succ] at hs
      have a := Finset.card_filter_add_card_filter_not (s := s) (fun x => σ x = 1)
      by_cases b : (s.filter fun x => σ x = 1).card < 2 ^ n
      · refine ⟨-1, _, b, fun x => ?_⟩
        by_cases hx : x ∈ s <;> rcases hσ x with u|u <;> simp [d₀, hx, u]
      refine ⟨1, s.filter fun x => ¬ σ x = 1, by omega, fun x => ?_⟩
      by_cases hx : x ∈ s <;> rcases hσ x with u|u <;> simp [d₀, hx, u]
    obtain ⟨c, d, hc, hd⟩ := ih t ht
    refine ⟨Fin.cons e (fun j => 2 * c j), Fin.cons d₀ d, fun x => ?_, ?_⟩
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, mul_assoc, ← Finset.mul_sum, hc, ht']
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp only [Fin.cons_zero]
        have a (i) : ∑ x, d₀ x * f i x = ∑ x ∈ s, σ x * f i x := by
          simp [d₀, apply_ite Int.cast, ite_mul]
        simp only [a]
        refine h.trans (Finset.sum_le_sum fun i _ => ?_)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => sq_nonneg _
      · simpa only [Fin.cons_succ] using hd j
theorem tint_atom (s : S) (n) (h : Fintype.card X < 2 ^ n) :
    SignExpansion (Layout.atom s X) n := by
  classical
  intro I _ f
  obtain ⟨c, d, hc, hd⟩ := tintMask f n Finset.univ h
  exact ⟨c, d, by simpa using hc, fun j => ⟨(Layout.at_atom s _).pure, hd j⟩⟩
variable {L : Layout S X} {M : Layout S Y}
theorem SignExpansion.prod {a b} (h : SignExpansion L a) (k : SignExpansion M b) :
    SignExpansion (L.prod M) (b * a) := by
  intro I _ f
  obtain ⟨c, d, hc, hd⟩ := k (I × X) (fun z y => f z.1 (z.2, y))
  let g (j) (i) (x) := ∑ y, d j y * f i (x, y)
  choose u v hu hv using (fun j => h I (g j))
  let C (p : Fin b × Fin a) := c p.1 * u p.1 p.2
  let D (p : Fin b × Fin a) := tmul (v p.1 p.2) (d p.1)
  let e := finProdFinEquiv (m := b) (n := a)
  refine ⟨(fun j => C (e.symm j)), (fun j => D (e.symm j)), ?_, ?_⟩
  · rintro ⟨x, y⟩
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    have row (m n) : C (m, n) * D (m, n) (x, y) =
        (c m * d m y) * (u m n * v m n x) := by
      unfold C D tmul
      ring
    simp_rw [row, ← Finset.mul_sum, hu, mul_one]
    exact hc y
  · intro j
    dsimp only
    rcases e.symm j with ⟨m, n⟩
    refine ⟨(hv m n).1.tmul (hd m).1, ?_⟩
    have row (i) : ∑ z, D (m, n) z * f i z = ∑ x, v m n x * g m i x := by
      rw [Fintype.sum_prod_type]
      simp [D, g, Int.cast_mul, mul_assoc, Finset.mul_sum]
    simp_rw [row, Fintype.sum_prod_type]
    refine (hv m n).2.trans ?_
    simpa only [Fintype.sum_prod_type] using (hd m).2
theorem SignExpansion.pull {b} (k : SignExpansion M b) (e : X ≃ Y) (he : L.Local M e) :
    SignExpansion L b := by
  intro I _ f
  obtain ⟨c, d, hc, hd⟩ := k I (fun i y => f i (e.symm y))
  refine ⟨c, fun j x => d j (e x), fun x => hc _, fun j => ⟨(hd j).1.pull he, ?_⟩⟩
  simpa only [← e.sum_comp, Equiv.symm_apply_apply] using (hd j).2
theorem tint_subsingleton [Subsingleton X] : SignExpansion L 1 := by
  intro I _ f
  refine ⟨fun _ => 1, fun _ _ => 1, by simp, fun j => ⟨L.pure_const _, ?_⟩⟩
  rcases isEmpty_or_nonempty X with _|_
  · simp
  · let : Unique X := {default := Classical.ofNonempty, uniq := fun _ => Subsingleton.elim ..}
    simp
theorem tint_pi {A : I → Type} [∀ i, Fintype (A i)] [DecidableEq I]
    (D : ∀ i, Layout S (A i)) {b} (h : ∀ i, SignExpansion (D i) b) :
    SignExpansion (Layout.pi D) (b ^ Fintype.card I) := by
  generalize hn : Fintype.card I = n
  induction n generalizing I with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp hn
    rw [pow_zero]
    exact tint_subsingleton
  | succ n ih =>
    rw [pow_succ]
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
    have hc : Fintype.card {j // j ≠ i} = n := by
      change Fintype.card {j // ¬ j = i} = n
      rw [Fintype.card_subtype_compl, hn]
      simp
    apply ((h i).prod (ih (fun j : {j // j ≠ i} => D j.val) (fun j => h _) hc)).pull
      (Equiv.piSplitAt i A)
    exact fun _ _ _ e => ⟨e i, fun j => e j.val⟩
theorem tint [Fintype S] [Nonempty X] (L : Layout S X) (n) (h : Fintype.card X < 2 ^ n) :
    SignExpansion L (n ^ Fintype.card S) := by
  classical
  let (s : S) := Fintype.ofFinite (L.Leg s)
  have h' (s) : Fintype.card (L.Leg s) < 2 ^ n :=
    lt_of_le_of_lt (Fintype.card_le_of_surjective _ (L.coord_surjective s)) h
  exact (tint_pi _ (fun s => tint_atom s n (h' s))).pull L.legEquiv L.local_legEquiv
variable {K : Type} [Field K] [Fintype S]
theorem mask_pow {m : X → K} (hm : L.Pure m) (n : ℕ) :
    ∃ (B : Type) (_ : Fintype B), Fintype.card B ≤ (n+1) ^ Fintype.card X ∧
    ∃ c : B → K, ∃ mask : B → (Fin n → X) → ℤ,
      (∀ z, tpow m n z = ∑ i, c i * mask i z) ∧
      (∀ i, (L.pow n).Pure (mask i)) ∧
      (∀ i z, mask i z = 0 ∨ mask i z = 1) := by
  classical
  obtain ⟨r, f, hf, h⟩ := hm.factor Finset.univ (by simp)
  let g (z : Fin n → X) (s : S) := ∏ j, f s (z j)
  have hpow (z) : tpow m n z = r ^ n * ∏ s, g z s := by
    rw [tpow_apply]
    simp_rw [h]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_comm]
  let B : Type := Set.range g
  let := Fintype.ofFinite B
  let hit (z) : B := ⟨g z, z, rfl⟩
  let mask (i : B) (z) : ℤ := if i = hit z then 1 else 0
  refine ⟨B, inferInstance, ?_, fun i => r ^ n * ∏ s, i.val s, mask, fun z => ?_,
    fun i => ?_, by intros; unfold mask; split <;> simp⟩
  · choose p hp using (fun i : B => i.property)
    have inj : Function.Injective (fun i => wordType (p i)) := by
      intro i j e
      obtain ⟨σ, hσ⟩ := perm_of_wordType_eq e
      apply Subtype.ext
      rw [← hp, ← hp]
      funext s
      exact Fintype.prod_equiv σ _ _ fun k => congrArg (f s) (hσ k).symm
    simpa using Fintype.card_le_of_injective _ inj
  · rw [hpow, Finset.sum_eq_single_of_mem (hit z) (Finset.mem_univ _) (by
      intro i _ hi
      simp [mask, hi])]
    simp [mask, hit]
  · let gate (s : S) (z) : ℤ := if i.val s = g z s then 1 else 0
    refine ⟨Finset.univ, 1, gate, ?_, fun z => ?_⟩
    · intro s x y e
      have hxy : g x s = g y s := Finset.prod_congr rfl fun j _ => hf s _ _ (e j)
      simp [gate, hxy]
    · rw [one_mul]
      unfold mask
      split
      · next he => subst i; simp [gate, hit]
      · next hne =>
        have hneq : ¬ ∀ s, i.val s = g z s := fun e => hne (Subtype.ext (funext e))
        obtain ⟨s, hs⟩ := not_forall.mp hneq
        exact (Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs)).symm
private theorem tint_pow [Nonempty X] (L : Layout S X) (n : ℕ) :
    SignExpansion (L.pow n) ((n + 1) ^ (Fintype.card X * Fintype.card S)) := by
  rw [pow_mul]
  apply tint
  rw [Fintype.card_fun, Fintype.card_fin]
  calc
    _ ≤ 2 ^ (Fintype.card X * n) := by rw [pow_mul]; gcongr; exact Nat.lt_two_pow_self.le
    _ < _ := by
      apply Nat.pow_lt_pow_right (by decide)
      rw [← Nat.succ_le_iff, Nat.succ_eq_add_one, add_comm _ 1, add_comm n 1]
      exact_mod_cast one_add_mul_le_pow (a := (n : ℤ)) (by omega) (Fintype.card X)
theorem benign_power [Nonempty X] {m : X × Y → K}
    (hm : (L.prod M).Pure m) (n : ℕ) (f : I → (Fin n → X) → ℂ) :
    ∃ (J : Type) (_ : Fintype J),
      Fintype.card J ≤ (n + 1) ^ (Fintype.card (X × Y) + Fintype.card X * Fintype.card S) ∧
      ∃ (c : J → K) (d : J → (Fin n → X) × (Fin n → Y) → ℤ),
        (∀ x y, ∏ j, m (x j, y j) = ∑ b, c b * d b (x, y)) ∧
        ∀ b, ((L.pow n).prod (M.pow n)).Pure (d b) ∧
          ∑ i, ∑ y, ‖∑ x, f i x * d b (x, y)‖ ^ 2 ≤
            Fintype.card (Fin n → Y) * ∑ i, ∑ x, ‖f i x‖ ^ 2 := by
  obtain ⟨B, tB, hB, r, mask, hmask, hpur, hd⟩ := mask_pow hm n
  let g (b : B) (z : I × (Fin n → Y)) (x) :=
    f z.1 x * mask b (fun j => (x j, z.2 j))
  choose c d hc h using (fun b => tint_pow L n _ (g b))
  let J := B × Fin ((n + 1) ^ (Fintype.card X * Fintype.card S))
  let D (a : J) (z : (Fin n → X) × (Fin n → Y)) :=
    d a.1 a.2 z.1 * mask a.1 (fun j => (z.1 j, z.2 j))
  refine ⟨J, inferInstance, ?_, (fun a => r a.1 * c a.1 a.2), D,
    fun x y => ?_, fun a => ⟨?_, ?_⟩⟩
  · simpa [J, pow_add] using Nat.mul_le_mul_right
      ((n+1) ^ (Fintype.card X * Fintype.card S)) hB
  · rw [Fintype.sum_prod_type]
    refine (hmask (fun j => (x j, y j))).trans (Finset.sum_congr rfl fun b _ => ?_)
    have one : (1 : K) = ↑(∑ t, c b t * d b t x) := by rw [hc, Int.cast_one]
    rw [← mul_one (r b), one, Int.cast_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [D, Int.cast_mul, mul_assoc]
  · exact ((h a.1 a.2).1.pull ((L.pow n).local_fst (M.pow n))).mul
      ((hpur a.1).pull (fun s _ _ e j => ⟨e.1 j, e.2 j⟩))
  · have act (i y x) : f i x * D a (x, y) = d a.1 a.2 x * g a.1 (i, y) x := by
      simp only [D, g, Int.cast_mul]; ring
    simp_rw [act]
    have cost := (h a.1 a.2).2
    simp only [Fintype.sum_prod_type] at cost
    refine cost.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (Finset.sum_le_sum fun y _ =>
      (show ∑ x, ‖g a.1 (i, y) x‖ ^ 2 ≤ ∑ x, ‖f i x‖ ^ 2 from
        Finset.sum_le_sum fun x _ => ?_)).trans (by simp)
    rcases hd a.1 (fun j => (x j, y j)) with e|e
    · simp [g, e]
    · simp [g, e]
end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Dual.Symmetric ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
variable {I K : Type} {n : ℕ}
public def IsSymmetric (T : (Fin n → I) → K) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (w : Fin n → I), T (w ∘ σ) = T w
theorem isSymmetric_tpow [CommMonoid K] (x : I → K) (n : ℕ) :
    IsSymmetric (tpow x n) :=
  fun σ w => Equiv.prod_comp σ (x ∘ w)
theorem IsSymmetric.factor [Nonempty K] {T : (Fin n → I) → K} (hT : IsSymmetric T) :
    ∃ f, T = f ∘ wordType := by
  apply (Function.factorsThrough_iff T).mp
  intro w w' h
  obtain ⟨σ, hσ⟩ := perm_of_wordType_eq h
  have : w = w' ∘ σ := (funext hσ).symm
  rw [this]
  exact hT σ w'
section Linear
variable [Field K]
public def symmetricSpace (I K : Type) (n : ℕ) [Field K] :
    Submodule K ((Fin n → I) → K) where
  carrier := {T | IsSymmetric T}
  zero_mem' _ _ := rfl
  add_mem' hf hg σ w := congrArg₂ (· + ·) (hf σ w) (hg σ w)
  smul_mem' c _ hf σ w := congrArg (c • ·) (hf σ w)
theorem span_le_symmetricSpace {A : Set ((Fin n → I) → K)} (hA : ∀ T ∈ A, IsSymmetric T) :
    Submodule.span K A ≤ symmetricSpace I K n :=
  Submodule.span_le.mpr fun T => hA T
theorem finrank_symmetricSpace_le [Finite I] :
    Module.finrank K (symmetricSpace I K n) ≤ (n + 1)^Nat.card I := by
  let L := LinearMap.funLeft K K (@wordType I n)
  have h : symmetricSpace I K n ≤ LinearMap.range L := by
    intro T hT
    obtain ⟨f, rfl⟩ := IsSymmetric.factor hT
    exact ⟨f, rfl⟩
  apply (Submodule.finrank_mono h).trans
  apply L.finrank_range_le.trans
  classical
  let := Fintype.ofFinite I
  simp [Nat.card_eq_fintype_card]
theorem compress_span [Finite I] {A : Set ((Fin n → I) → K)}
    (hA : ∀ T ∈ A, IsSymmetric T) {U} (hU : U ∈ Submodule.span K A) :
    ∃ (k : ℕ) (T : Fin k → (Fin n → I) → K) (c : Fin k → K),
      k ≤ (n + 1)^Nat.card I ∧ (∀ i, T i ∈ A) ∧ U = ∑ i, c i • T i := by
  obtain ⟨T, hT, h, -⟩ := Submodule.exists_fun_fin_finrank_span_eq K A
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K (v := T) (x := U)).mp (h.symm ▸ hU)
  refine ⟨_, T, c, ?_, hT, hc.symm⟩
  exact (Submodule.finrank_mono (span_le_symmetricSpace hA)).trans finrank_symmetricSpace_le
open MvPolynomial
theorem IsSymmetric.mem_span_tpow [Finite I] [Infinite K]
    {T : (Fin n → I) → K} (hT : IsSymmetric T) :
    T ∈ Submodule.span K (Set.range fun x => tpow x n) := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨f, rfl⟩ := hT.factor
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff ..).mp
  intro φ hφ
  let H := I → Fin (n+1)
  let e (h : H) (w) : K := if h = wordType w then 1 else 0
  have formula (g : H → K) :
      φ (g ∘ wordType) = ∑ h, φ (e h) * g h := by
    rw [show g ∘ wordType = ∑ h, g h • e h by ext; simp [e, H], map_sum]
    simp [mul_comm]
  let d (h : H) : I →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => h i
  have inj : Function.Injective d := by
    intro h h' he
    exact _root_.funext fun i =>
      Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective he) i)
  have eq : ∑ h, monomial (d h) (φ (e h)) = 0 := by
    apply MvPolynomial.funext
    intro x
    simp only [map_sum, eval_monomial, map_zero]
    rw [← formula (fun h => (d h).prod (fun i j => x i ^ j))]
    apply (Submodule.mem_dualAnnihilator φ).mp hφ
    refine Submodule.subset_span ⟨x, ?_⟩
    funext w
    simp only [tpow_apply, Function.comp_apply]
    rw [Finsupp.prod_fintype _ _ (by simp)]
    simpa [d, wordType, Nat.card_eq_fintype_card] using (Fintype.prod_fiberwise' w x).symm
  rw [formula]
  apply Finset.sum_eq_zero
  intro h _
  have hz : φ (e h) = 0 := by
    simpa [MvPolynomial.coeff_sum, coeff_monomial, inj.eq_iff, H] using congrArg (fun p : MvPolynomial I K => p.coeff (d h)) eq
  rw [hz, zero_mul]
end Linear
open Filter
variable [Finite I]
theorem eventually_compress [Field K] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (A : Set ((Fin n → I) → K)),
      (∀ T ∈ A, IsSymmetric T) → ∀ U ∈ Submodule.span K A,
      ∃ (k : ℕ) (T : Fin k → (Fin n → I) → K) (c : Fin k → K),
        bits (Fin k) ≤ ε*n ∧ (∀ i, T i ∈ A) ∧ U = ∑ i, c i • T i := by
  filter_upwards [eventually_poly_le (Nat.card I) hε] with n hn
  intro A hA U hU
  obtain ⟨k, T, c, hk, hT, heq⟩ := compress_span hA hU
  refine ⟨k, T, c, ?_, hT, heq⟩
  rcases isEmpty_or_nonempty (Fin k) with h | h
  · rw [bits_subsingleton]
    positivity
  · rw [bits_le_iff, Fintype.card_fin]
    apply le_trans _ hn
    exact_mod_cast hk
variable {S : Type} [Dist S]
theorem eventually_tp_span {w ε : ℝ} (hw : 0 ≤ w) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (X : Type) [Finite X] (L : Layout S X), Width L.supp w →
      ∀ (f : ((Fin n → I) → ℂ) →ₗ[ℂ] (X → ℂ)) (p : ℝ) (A : Set ((Fin n → I) → ℂ)),
      (∀ T ∈ A, IsSymmetric T) → (∀ T ∈ A, TP L (f T) p) →
      ∀ U ∈ Submodule.span ℂ A, TP L (f U) (p + ε*n) := by
  filter_upwards [eventually_compress (I := I) (K := ℂ)
    (show 0 < ε / (w+1) by positivity)] with n hn
  intro X _ L hL f p A hsym hA U hU
  obtain ⟨k, T, c, hk, hT, rfl⟩ := hn A hsym U hU
  rw [map_sum]
  refine ((TP.sum hL fun i => (hA _ (hT i)).smul (c i)).mono ?_).congr ?_
  · gcongr 1
    calc
      w * bits (Fin k) ≤ (w+1) * (ε / (w+1) * n) :=
        mul_le_mul (by linarith) hk (bits_nonneg _) (by linarith)
      _ = ε * n := by field_simp
  · simp
theorem TP.of_mem_zcl {L : Layout S I} {p : ℝ}
    {A : Set (I → ℂ)} (hA : ∀ T ∈ A, TP L T p)
    {U} (hU : U ∈ zcl A) :
    TP L U p := by
  let := Fintype.ofFinite I
  apply tp_of_blocks
  intro ε hε
  obtain ⟨n, hn, h⟩ :=
    ((eventually_gt_atTop 0).and (eventually_compress (I := I) (K := ℂ) hε)).exists
  obtain ⟨k, T, c, hk, hT, heq⟩ :=
    h _ (by rintro _ ⟨x, -, rfl⟩; exact isSymmetric_tpow x n) _ (tpow_mem_span_of_zcl hU n)
  refine ⟨n, Fin k, inferInstance, fun i => c i • T i, hn, hk, ?_, ?_⟩
  · intro i
    obtain ⟨x, hx, he⟩ := hT i
    beta_reduce
    rw [← he]
    refine (((hA x hx).tpow n).smul (c i)).mono ?_
    rw [mul_comm]
    gcongr
    exact le_add_of_nonneg_right hε.le
  · intro x
    rw [heq, Finset.sum_apply]
end OAI.NumberTheory.Transcendence.Tensor
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Price.Width ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
variable {S X Y I J : Type}
variable [PseudoMetricSpace S]
open scoped Classical
theorem TP.shared_of_subset [Finite I] [Finite J] [Nonempty J] [Finite X]
    {f : I → S} {g : J → S} {p : ℝ}
    (h : TP (Layout.shared f X) (shared I X ℂ) p) (hs : Set.range g ⊆ Set.range f) :
    TP (Layout.shared g X) (shared J X ℂ) p := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite I
  choose j hj using fun k => hs (Set.mem_range_self (f := g) k)
  let := Fintype.ofFinite J
  have : Nonempty I := Nonempty.map j inferInstance
  have hf : ((Layout.shared f X).prod (Layout.shared g X)).Local (Layout.shared g X)
      (fun a k => a.1 (j k)) :=
    fun _ _ _ e k t => e.1 (j k) (t.trans (hj k).symm)
  apply h.res
  rw [Layout.res_iff]
  refine ⟨_, Layout.pure_eq hf (Layout.local_snd _ _), ?_⟩
  intro y
  rw [Layout.sum_shared_mul]
  simpa using Layout.sum_shared_mul
    (fun z : J → X => if z = y then (1 : ℂ) else 0)
theorem TP.shared_of_injective [Finite I] [Finite Y] {f : I → S} {p : ℝ}
    (h : TP (Layout.shared f Y) (shared I Y ℂ) p) (e : X ↪ Y) :
    TP (Layout.shared f X) (shared I X ℂ) p := by
  have hf : (Layout.shared f X).Local (Layout.shared f Y) (fun a i => e (a i)) :=
    fun _ _ _ g i t => congrArg _ (g i t)
  exact (h.pull hf).congr (by intro; simp [shared])
theorem TP.shared_of_block [Finite I] [Finite X] {f : I → S} {p : ℝ} {m : ℕ} (hm : 0 < m)
    (h : TP (Layout.shared f (Fin m → X)) (shared I (Fin m → X) ℂ) (m*p)) :
    TP (Layout.shared f X) (shared I X ℂ) p := by
  have hf : ((Layout.shared f X).pow m).Local (Layout.shared f (Fin m → X))
      (fun a i j => a j i) :=
    fun _ _ _ g i t => funext fun j => g j i t
  refine TP.of_tpow hm ((h.pull hf).congr (fun x => ?_))
  simp only [shared, tpow_apply, funext_iff]
  rw [Finset.prod_boole]
  congr 1
  simp only [Finset.mem_univ, forall_const]
  grind
theorem width_range [Finite I] {f : I → S} {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ X : Type, [Finite X] →
      TP (Layout.shared f X) (shared I X ℂ) (p * bits X)) :
    Width (Set.range f) p where
  nonneg := hp
  tp {J} _ g hg X _ := by
    rcases isEmpty_or_nonempty J with e|e
    · exact ((TP.const _ 1).congr (by simp [shared])).mono
        (mul_nonneg hp (bits_nonneg X))
    · exact (h X).shared_of_subset (by rintro _ ⟨j,rfl⟩; exact hg j)
theorem width_empty : Width (∅ : Set S) 0 := by
  exact (width_range (f := Empty.elim (C := S)) le_rfl
    (by intro X _; rw [zero_mul]; exact (TP.const _ 1).congr (by simp [shared]))).subset (Set.empty_subset _)
theorem TP.initial [Finite X] {L : Layout S X} (T : X → ℂ) (e : X → ℤ)
    (he : ∀ x, T x ≠ 0 → 0 ≤ e x) {p : ℝ}
    (h : ∀ z : ℂ, z ≠ 0 → TP L (fun x => T x * z ^ e x) p) :
    TP L (fun x => if e x = 0 then T x else 0) p := by
  let A := {u | TP L u p}
  let c (x : X) := Polynomial.C (T x) * Polynomial.X ^ (e x).toNat
  have H : TP L (fun x => (c x).eval 0) p := by
    apply TP.of_mem_zcl (A:=A) (fun _ a => a) (polynomialCurve_zero_mem_zcl c _)
    intro z hz
    apply (h z hz).congr
    intro x
    simp only [c, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    by_cases hx : T x = 0
    · simp [hx]
    rw [← zpow_natCast, Int.toNat_of_nonneg (he x hx)]
  refine H.congr (fun x => ?_)
  simp only [c, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  by_cases hx : T x = 0
  · simp [hx]
  split
  · rename_i h0; simp [h0]
  · have := he x hx
    rw [zero_pow (by omega), mul_zero]
namespace SharingCycle
variable {n q : ℕ}
public abbrev Label (q : ℕ) := Fin q × Fin q
public def atTime (x : Label q) (i : ℕ) : ℕ := x.1.val + i*x.2.val
public abbrev Track (n q : ℕ) := Fin ((n+2)*q)
public def packet (i : Fin n) (x : Label q) : Track n q :=
  ⟨atTime x (i.val+1), by
    unfold atTime
    calc
      _ < q + (n+1)*q := Nat.add_lt_add_of_lt_of_le x.1.isLt
        (Nat.mul_le_mul (by omega) x.2.isLt.le)
      _ = _ := by ring⟩
public abbrev Scene (n q : ℕ) := Fin (n+1) → Label q
public def valid (x : Scene n q) : Prop :=
  (x (Fin.last n)).2 = (x 0).2 ∧
  ∀ i : Fin n, packet i (x i.castSucc) = packet i (x i.succ)
theorem valid.sum {x : Scene n q} (h : valid x) :
    ∑ i, ((x i).2.val : ℤ) =
      atTime (x (Fin.last n)) (n+1) - (atTime (x 0) 0 : ℤ) := by
  let u (i : Fin (n+1)) : ℤ := atTime (x i) i.val
  let v (i : Fin (n+1)) : ℤ := atTime (x i) (i.val+1)
  have link (i : Fin n) : v i.castSucc = u i.succ :=
    congrArg (fun a : Track n q => (a.val : ℤ)) (h.2 i)
  have vel (i : Fin (n+1)) : ((x i).2.val : ℤ) = v i - u i := by
    unfold v u atTime
    push_cast
    ring
  change _ = v (Fin.last n) - u 0
  simp_rw [vel]
  rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc v, Fin.sum_univ_succ u]
  simp_rw [link]
  ring
public def energy (x : Scene n q) : ℤ :=
  (∑ i, ((x i).2.val : ℤ)^2) +
    (2 * (x 0).2.val * (atTime (x 0) 0 : ℤ) + (n+1 : ℤ) * ((x 0).2.val : ℤ)^2) +
    (-2 * (x (Fin.last n)).2.val * (atTime (x (Fin.last n)) (n+1) : ℤ))
theorem valid.energy_eq {x : Scene n q} (h : valid x) :
    energy x = ∑ i, (((x i).2.val : ℤ) - (x 0).2.val)^2 := by
  simp_rw [sub_sq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, h.sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold energy
  rw [h.1]
  push_cast
  ring
theorem valid.nonneg {x : Scene n q} (h : valid x) : 0 ≤ energy x := by
  rw [h.energy_eq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem zero_iff (x : Scene n q) : energy x = 0 ∧ valid x ↔ ∀ i j, x i = x j := by
  constructor
  · rintro ⟨e,h⟩
    have vel (i) : (x i).2 = (x 0).2 := by
      rw [h.energy_eq, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at e
      have := e i (Finset.mem_univ _)
      rw [sq_eq_zero_iff, sub_eq_zero] at this
      exact Fin.ext (by exact_mod_cast this)
    have eq (i : Fin n) : x i.castSucc = x i.succ := by
      have hs := congrArg Fin.val (h.2 i)
      simp only [packet, atTime] at hs
      rw [vel i.castSucc, vel i.succ] at hs
      exact Prod.ext (Fin.ext (Nat.add_right_cancel hs))
        ((vel _).trans (vel _).symm)
    have eq0 (i) : x 0 = x i :=
      Fin.induction rfl (fun i e => e.trans (eq i)) i
    exact fun i j => (eq0 _).symm.trans (eq0 _)
  · intro g
    have h : valid x :=
      ⟨congrArg _ (g ..), fun i => congrArg _ (g ..)⟩
    refine ⟨?_,h⟩
    rw [h.energy_eq]
    exact Finset.sum_eq_zero fun i _ => by rw [g i 0]; simp
variable (f : Fin (n+1) → S)
theorem site (a : Label q → ℂ) (i : Fin (n+1)) :
    TP (Layout.shared f (Label q)) (fun x => a (x i)) 0 := by
  apply Layout.At.tp (s := f i)
  exact fun _ _ h => congrArg _ (h i rfl)
theorem edge {A : Type} [Finite A] [DecidableEq A] (a : Label q → A) (i j : Fin (n+1)) :
    TP (Layout.shared f (Label q)) (fun x => if a (x i) = a (x j) then 1 else 0)
      (dist (f i) (f j) * bits A) := by
  have hf : (Layout.shared f (Label q)).Local (Layout.wire (f i) (f j) A)
      (fun x => (a (x i), a (x j))) :=
    fun _ _ _ h => ⟨fun t => congrArg a (h i t), fun t => congrArg a (h j t)⟩
  refine ((tp_wire _ _ _).pull hf).congr (fun x => ?_)
  by_cases g : a (x i) = a (x j) <;> simp [wire,g]
public def path : ℝ := ∑ i : Fin n, dist (f i.castSucc) (f i.succ)
theorem price_mask :
    TP (Layout.shared f (Label q)) (fun x => if valid x then 1 else 0)
      (dist (f (Fin.last n)) (f 0) * bits (Fin q) + path f * bits (Track n q)) := by
  rw [path, Finset.sum_mul]
  refine ((edge f Prod.snd (Fin.last n) 0).mul
    (TP.prod (fun i _ => edge f (packet i) i.castSucc i.succ))).congr ?_
  intro x
  rw [Finset.prod_boole]
  by_cases e : (x (Fin.last n)).2 = (x 0).2 <;> simp [valid,e]
theorem price_weight {z : ℂ} (hz : z ≠ 0) :
    TP (Layout.shared f (Label q)) (fun x => z ^ energy x) 0 := by
  have core (s : Finset (Fin (n+1))) : TP (Layout.shared f (Label q))
      (fun x => z ^ ∑ i ∈ s, ((x i).2.val : ℤ)^2) 0 := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, zpow_zero]
      exact TP.const _ _
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, zpow_add₀ hz]
      simpa using (site f (fun a => z ^ (a.2.val : ℤ)^2) i).mul ih
  have first := site f (q:=q)
    (fun a => z ^ (2 * a.2.val * (atTime a 0 : ℤ) + (n+1 : ℤ) * (a.2.val : ℤ)^2)) 0
  have last := site f (q:=q)
    (fun a => z ^ (-2 * a.2.val * (atTime a (n+1) : ℤ))) (Fin.last n)
  simpa only [energy, zpow_add₀ hz, add_zero] using ((core Finset.univ).mul first).mul last
theorem price :
    TP (Layout.shared f (Label q)) (shared _ _ _)
      (dist (f (Fin.last n)) (f 0) * bits (Fin q) + path f * bits (Track n q)) := by
  refine (TP.initial (L:=Layout.shared f (Label q))
    (fun x => if valid x then 1 else 0) energy ?_ ?_).congr ?_
  · simpa using (fun x h => valid.nonneg (x:=x) h)
  · intro z hz
    simpa only [add_zero] using (price_mask f (q:=q)).mul (price_weight f hz)
  · intro x
    simp [shared, ← zero_iff, ite_and]
end SharingCycle
variable {n : ℕ}
public def semiPerim (f : Fin (n+1) → S) : ℝ :=
  ((∑ i : Fin n, dist (f i.castSucc) (f i.succ)) + dist (f (Fin.last n)) (f 0)) / 2
theorem semiPerim_nonneg (f : Fin (n+1) → S) : 0 ≤ semiPerim f :=
  div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg) dist_nonneg) (by norm_num)
open SharingCycle in
theorem width_polygon (f : Fin (n+1) → S) : Width (Set.range f) (semiPerim f) := by
  refine width_range (semiPerim_nonneg f) ?_
  intro X _
  rcases isEmpty_or_nonempty X with he|hne
  · exact (TP.zero _ _).congr (fun x => isEmptyElim (x 0))
  refine TP.of_forall_lt ?_
  intro p hp
  let d := path f * bits (Fin (n+2))
  let e := p - semiPerim f * bits X
  have he : 0 < e := sub_pos.mpr hp
  obtain ⟨k,hk⟩ := exists_nat_gt (max (d/(2*e)) 0)
  have hk0 : 0 < k := Nat.cast_pos.mp (lt_of_le_of_lt (le_max_right _ _) hk)
  have hd : d ≤ k*(2*e) := (div_le_iff₀ (by positivity : 0 < 2*e)).mp
    ((le_max_left (d/(2*e)) _).trans hk.le)
  let q := Nat.card (Fin k → X)
  have hbits : bits (Fin q) = k * bits X := by
    rw [← bits_congr (Finite.equivFin (Fin k → X)), bits_fun, Nat.card_fin]
  have htrack : bits (Track n q) = bits (Fin (n+2)) + k * bits X := by
    have hq : 0 < q := Nat.card_pos
    have : NeZero q := ⟨hq.ne'⟩
    exact (bits_congr (finProdFinEquiv.symm)).trans
      ((bits_prod _ _).trans (by rw [hbits]))
  refine TP.shared_of_block (m:=k+k) (by omega) ?_
  have eq : Nat.card (Fin (k+k) → X) = Nat.card (Label q) := by
    simp [Label, q, Nat.card_fun, pow_add]
  obtain ⟨g⟩ := Finite.card_eq.mp eq
  refine ((price f).shared_of_injective g.toEmbedding).mono ?_
  rw [hbits,htrack]
  push_cast
  unfold d e semiPerim path at hd
  unfold path
  linarith only [hd]
theorem exists_width {A : Set S} (h : A.Finite) : ∃ w, Width A w := by
  rcases A.eq_empty_or_nonempty with e | hne
  · exact e.symm ▸ ⟨_, width_empty⟩
  let := h.fintype
  have : Nonempty A := hne.to_subtype
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.card A ≠ 0 from Nat.card_pos.ne')
  let e := (Finite.equivFinOfCardEq hn).symm
  let f (i : Fin (n+1)) := (e i).val
  refine ⟨_, (width_polygon f).subset (fun a ha => ?_)⟩
  exact ⟨e.symm ⟨a,ha⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
theorem Layout.exists_width [Finite X] (L : Layout S X) : ∃ w, Width L.supp w :=
  Tensor.exists_width L.finite_supp
theorem width_singleton (a : S) : Width ({a} : Set S) 0 := by
  simpa [semiPerim] using width_polygon (n:=0) (fun _ => a)
theorem width_pair (a b : S) : Width ({a,b} : Set S) (dist a b) := by
  refine ((width_polygon (n:=1) ![a,b]).subset ?_).mono ?_
  · simp [Set.insert_subset_iff]
  · simp [semiPerim,dist_comm b]
theorem width_triangle (a b c : S) :
    Width ({a,b,c} : Set S) (perim3 a b c) := by
  refine ((width_polygon (n:=2) ![a,b,c]).subset ?_).mono ?_
  · simp [Set.insert_subset_iff]
  · simp [semiPerim,perim3,Fin.sum_univ_succ]
theorem width_quad (a b c d : S) :
    Width ({a,b,c,d} : Set S) ((dist a b + dist b c + dist c d + dist d a)/2) := by
  refine ((width_polygon (n:=3) ![a,b,c,d]).subset ?_).mono ?_
  · simp [Set.insert_subset_iff]
  · simp [semiPerim,Fin.sum_univ_succ,add_assoc]
theorem tp_triple (a b c : S) (X : Type) [Finite X] :
    TP (Layout.triple a b c X) (triple X ℂ) (perim3 a b c * bits X) := by
  have hf : (Layout.triple a b c X).Local (Layout.shared ![a,b,c] X)
      (fun x => ![x.1,x.2.1,x.2.2]) := by
    intro _ _ _ h i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  refine (((width_triangle a b c).tp _ ?_ X).pull hf).congr ?_
  · intro i; fin_cases i <;> simp
  · intro x
    simp [triple,shared,Fin.forall_fin_succ]
    grind
variable {A B : Type}
public def Band (L : Layout S X) (s : S) (a : X → A) (p : ℝ) : Prop :=
  TP (L.prod (Layout.atom s A)) (fun u => if a u.1 = u.2 then 1 else 0) p
variable {L : Layout S X} {s : S} {a : X → A} {p q : ℝ}
theorem Layout.At.band [Finite X] [Finite A] (h : L.At s a) :
    Band L s a 0 :=
  (Layout.pure_eq (h.local_atom.comp (L.local_fst _)) (L.local_snd _)).tp
theorem Layout.At.band_send [Finite A] (h : L.At s a) (t : S) :
    Band L t a (dist s t * bits A) :=
  (tp_wire s t A).pull ((h.local_atom.comp (L.local_fst _)).prod (L.local_snd _))
namespace Band
theorem mono (h : Band L s a p) (hp : p ≤ q) : Band L s a q := TP.mono h hp
theorem congr (h : Band L s a p) {a' : X → A} (he : ∀ x, a x = a' x) :
    Band L s a' p := (funext he : a = a') ▸ h
theorem const [Finite X] [Finite A] (v : A) :
    Band L s (fun _ => v) 0 :=
  Layout.At.band (fun _ _ _ => rfl)
theorem pull [Finite X] [Finite A] (h : Band L s a p)
    {M : Layout S Y} {f : Y → X} (hf : M.Local L f) :
    Band M s (fun y => a (f y)) p :=
  TP.pull h ((hf.comp (M.local_fst _)).prod (M.local_snd _))
theorem send [Finite X] [Finite A] (h : Band L s a p) (t : S) :
    Band L t a (p + dist s t * bits A) := by
  rw [dist_comm]
  exact TP.move h t
theorem sub [Finite X] [Finite A] (h : Band L s a p)
    {U : X × A → ℂ} (g : TP (L.prod (Layout.atom s A)) U q) :
    TP L (fun x => U (x, a x)) (p+q) := by
  let := Fintype.ofFinite A
  exact (TP.mul h g).contract.congr (by simp)
theorem tp [Finite X] [Finite A] (h : Band L s a p) (f : A → ℂ) :
    TP L (fun x => f (a x)) p := by
  have hat : (L.prod (Layout.atom s A)).At s (fun u => f u.2) :=
    fun _ _ e => congrArg f (e.2 rfl)
  exact (h.sub hat.tp).mono (add_zero p).le
theorem tp_of_factors [Finite X] [Finite A] (h : Band L s a p)
    {T : X → ℂ} (hf : Function.FactorsThrough T a) :
    TP L T p := by
  obtain ⟨f,rfl⟩ := (Function.factorsThrough_iff T).mp hf
  exact h.tp f
theorem tp_any [Finite X] [Finite A] (h : Band L s a p)
    (ha : Function.Injective a) (T : X → ℂ) :
    TP L T p := h.tp_of_factors (fun _ _ e => congrArg T (ha e))
theorem map [Finite X] [Finite A] [Finite B] (h : Band L s a p) (f : A → B) :
    Band L s (fun x => f (a x)) p := by
  have hat : ((L.prod (Layout.atom s B)).prod (Layout.atom s A)).At s
      (fun u => if f u.2 = u.1.2 then (1:ℂ) else 0) := by
    intro u v e
    simp only [e.2 rfl, e.1.2 rfl]
  exact ((h.pull (L.local_fst _)).sub hat.tp).mono (add_zero p).le
theorem prod [Finite X] [Finite A] [Finite B] (h : Band L s a p)
    {b : X → B} (g : Band L s b q) :
    Band L s (fun x => (a x, b x)) (p+q) := by
  have hf : (L.prod (Layout.atom s (A×B))).Local
      (L.prod (Layout.atom s A)) (fun u => (u.1, u.2.1)) :=
    fun _ _ _ e => ⟨e.1, fun t => congrArg Prod.fst (e.2 t)⟩
  have hg : (L.prod (Layout.atom s (A×B))).Local
      (L.prod (Layout.atom s B)) (fun u => (u.1, u.2.2)) :=
    fun _ _ _ e => ⟨e.1, fun t => congrArg (@Prod.snd A B) (e.2 t)⟩
  refine ((TP.pull h hf).mul (TP.pull g hg)).congr ?_
  rintro ⟨x,u,v⟩
  by_cases ha : a x = u <;> simp [ha]
theorem pi [Finite X] [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    {a : ∀ i, X → A i} {p : I → ℝ} (h : ∀ i, Band L s (a i) (p i)) :
    Band L s (fun x i => a i x) (∑ i, p i) := by
  have hf (i) : (L.prod (Layout.atom s (∀ i, A i))).Local
      (L.prod (Layout.atom s (A i))) (fun u => (u.1, u.2 i)) :=
    fun _ _ _ e => ⟨e.1, fun t => congrFun (e.2 t) i⟩
  exact (TP.prod (fun i _ => TP.pull (h i) (hf i))).congr (by
    intro
    rw [Finset.prod_boole]
    simp [funext_iff])
end Band
theorem tp_star [Fintype I] (f : I → S) (A : I → Type) [∀ i, Finite (A i)]
    (T : (∀ i, A i) → ℂ) (s : S) :
    TP (Layout.pi (fun i => Layout.atom (f i) (A i))) T
      (∑ i, dist (f i) s * bits (A i)) := by
  have h (i) : (Layout.pi (fun i => Layout.atom (f i) (A i))).At (f i)
      (fun x => x i) :=
    fun _ _ e => e i rfl
  exact (Band.pi (fun i => (h i).band_send s)).tp T
theorem ShortSupply.tp [Finite X] {T : X → ℂ}
    (h : ShortSupply L T p q) {w : ℝ} (hw : Width L.supp w) :
    TP L T (p + w*q) := by
  obtain ⟨I,inst,U,hc,hu,he⟩ := h
  rcases isEmpty_or_nonempty I with e | e
  · rw [he, Fintype.sum_empty]
    exact TP.zero _ _
  have hi := (bits_le_iff I q).mpr hc
  refine ((TP.sum hw (fun i => (hu i).tp)).mono
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi hw.nonneg))).congr ?_
  intro x; rw [he, Finset.sum_apply]
theorem tp_format [Finite X] {w : ℝ} (hw : Width L.supp w) (T : X → ℂ) :
    TP L T (w * bits X) := by
  simpa using (ShortSupply.format L T).tp hw
theorem exists_tp_format [Finite X] (L : Layout S X) :
    ∃ p, ∀ T, TP L T p := by
  obtain ⟨_,h⟩ := L.exists_width
  exact ⟨_, tp_format h⟩
theorem isClosed_tp [Finite X] (L : Layout S X) (p : ℝ) :
    IsClosed {T | TP L T p} :=
  closure_subset_iff_isClosed.mp fun _ hx =>
    TP.of_mem_zcl (fun _ ht => ht) (closure_subset_zcl _ hx)
end OAI.NumberTheory.Transcendence.Tensor
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Robust.BlockSpec ===
section
section
namespace OAI.NumberTheory.Transcendence.Tensor
public structure BlockDiscount (W : Wires Plane) (δ : ℝ) (p : ℕ) (η : ℝ) where
  H : Type
  [finH : Fintype H]
  [nonemptyH : Nonempty H]
  I : Type
  [finI : Fintype I]
  [nonemptyI : Nonempty I]
  card_le : (Fintype.card I : ℝ) ≤ (2 : ℝ) ^ (η * Fintype.card H)
  z : I → (H → W.Index) → ℂ
  price : I → ℝ
  tp : ∀ i, TP (Layout.pi fun _ : H => W.layout) (z i) (price i)
  expansion : ∀ k : ℕ, ∃ J : Finset (Fin k → I),
    (∀ f ∈ J, ∑ i, price (f i) ≤ (W.cost - δ) * k * Fintype.card H) ∧
    ∀ x : Fin k → H → W.Index, ∃ d : ℤ,
      ‖(∏ i, ∏ h, W.tensor ℂ (x i h)) -
        (∑ f ∈ J, ∏ i, z (f i) (x i)) -
        (2 : ℂ) ^ (p * k * Fintype.card H) * d‖ ≤
      ((2 : ℝ) ^ (p * k * Fintype.card H))⁻¹
public noncomputable instance _inst_910c_finH_1 : {W : OAI.NumberTheory.Transcendence.Tensor.Wires OAI.NumberTheory.Transcendence.Tensor.Plane} → {δ : ℝ} → {p : ℕ} → {η : ℝ} → (self : OAI.NumberTheory.Transcendence.Tensor.BlockDiscount W δ p η) → Fintype.{0} self.H := @_root_.OAI.NumberTheory.Transcendence.Tensor.BlockDiscount.finH
public noncomputable instance _inst_910c_nonemptyH_2 : ∀ {W : OAI.NumberTheory.Transcendence.Tensor.Wires OAI.NumberTheory.Transcendence.Tensor.Plane} {δ : ℝ} {p : ℕ} {η : ℝ} (self : OAI.NumberTheory.Transcendence.Tensor.BlockDiscount W δ p η), Nonempty.{1} self.H := @_root_.OAI.NumberTheory.Transcendence.Tensor.BlockDiscount.nonemptyH
public noncomputable instance _inst_910c_finI_3 : {W : OAI.NumberTheory.Transcendence.Tensor.Wires OAI.NumberTheory.Transcendence.Tensor.Plane} → {δ : ℝ} → {p : ℕ} → {η : ℝ} → (self : OAI.NumberTheory.Transcendence.Tensor.BlockDiscount W δ p η) → Fintype.{0} self.I := @_root_.OAI.NumberTheory.Transcendence.Tensor.BlockDiscount.finI
public noncomputable instance _inst_910c_nonemptyI_4 : ∀ {W : OAI.NumberTheory.Transcendence.Tensor.Wires OAI.NumberTheory.Transcendence.Tensor.Plane} {δ : ℝ} {p : ℕ} {η : ℝ} (self : OAI.NumberTheory.Transcendence.Tensor.BlockDiscount W δ p η), Nonempty.{1} self.I := @_root_.OAI.NumberTheory.Transcendence.Tensor.BlockDiscount.nonemptyI
public class BlockObstruction : Prop where
  forbid (W : Wires Plane) (δ : ℝ) (hδ : 0 < δ) :
    ¬ ∀ p η, 0 < η → Nonempty (BlockDiscount W δ p η)
end OAI.NumberTheory.Transcendence.Tensor
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Robust.Spec ===
section
section
namespace OAI.NumberTheory.Transcendence.Tensor
public inductive IsTarget : {X : Type} → Layout Plane X → (X → ℂ) → ℝ → Prop where
  | wire (a b : Plane) (A : Type) [Finite A] [Nonempty A] :
      IsTarget (Layout.wire a b A) (wire A ℂ) (dist a b * bits A)
  | triple (a b c : Plane) (A : Type) [Finite A] [Nonempty A] :
      IsTarget (Layout.triple a b c A) (triple A ℂ) (perim3 a b c * bits A)
  | prod {X Z : Type} {L : Layout Plane X} {M : Layout Plane Z}
      {T : X → ℂ} {U : Z → ℂ} {p q : ℝ}
      (hT : IsTarget L T p) (hU : IsTarget M U q) :
      IsTarget (L.prod M) (tmul T U) (p + q)
  | pi {I : Type} [Fintype I] {X : I → Type} {L : ∀ i, Layout Plane (X i)}
      {T : ∀ i, X i → ℂ} {w : I → ℝ}
      (h : ∀ i, IsTarget (L i) (T i) (w i)) :
      IsTarget (Layout.pi L) (tpi T) (∑ i, w i)
  | reindex {X Z : Type} {L : Layout Plane X} {M : Layout Plane Z}
      {T : X → ℂ} {U : Z → ℂ} {w : ℝ}
      (h : IsTarget L T w) (e : Z ≃ X)
      (he : ∀ s x y, M.rel s x y ↔ L.rel s (e x) (e y))
      (hU : ∀ z, U z = T (e z)) :
      IsTarget M U w
public class RobustPrice : Prop where
  obstruction {X : Type} [Fintype X] {L : Layout Plane X}
    {Y : X → ℂ} {w : ℝ} (hY : IsTarget L Y w)
    {u v : ℕ} {g h : ℝ} (hg : 0 < g) (hh : 0 ≤ h)
    (hgap : u * h < v * g) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ¬ ∃ Z D : (Fin n → X) → ℂ,
        TP (L.pow n) Z ((w - g) * n) ∧
        TP (L.pow n) D ((w + h) * n) ∧
        (∀ x, ∃ c : ℤ, Z x = (c : ℂ) / 2^(u*n)) ∧
        (∀ x, ∃ c : ℤ, D x = (2 : ℂ)^(v*n) * c) ∧
        ∑ x, ‖tpow Y n x - Z x - D x‖ ≤ ((2 : ℝ)^n)⁻¹
namespace IsTarget
variable {X : Type} {L : Layout Plane X} {Y : X → ℂ} {w : ℝ}
theorem pow (h : IsTarget L Y w) (n : ℕ) :
    IsTarget (L.pow n) (tpow Y n) (w * n) := by
  simpa [mul_comm] using IsTarget.pi fun _ : Fin n => h
theorem finite (h : IsTarget L Y w) : Finite X := by
  induction h with
  | wire => infer_instance
  | triple => infer_instance
  | prod => infer_instance
  | pi => infer_instance
  | reindex _ e => exact Finite.of_equiv _ e.symm
theorem zero_or_one (h : IsTarget L Y w) (x : X) : Y x = 0 ∨ Y x = 1 := by
  induction h with
  | wire => unfold Tensor.wire; split <;> simp
  | triple => unfold Tensor.triple; split <;> simp
  | prod _ _ iT iU =>
    rw [tmul_apply]
    rcases iT x.1 with e | e
    · exact .inl (by rw [e, zero_mul])
    rw [e, one_mul]
    exact iU _
  | @pi I _ A _ T _ _ ih =>
    rw [tpi_apply]
    by_cases he : ∃ i, T i (x i) = 0
    · obtain ⟨i, hi⟩ := he
      exact .inl (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    · exact .inr (Finset.prod_eq_one fun i _ =>
        (ih i (x i)).resolve_left fun hi => he ⟨i, hi⟩)
  | reindex _ e _ hU ih => rw [hU]; exact ih (e _)
theorem exists_one (h : IsTarget L Y w) : ∃ x, Y x = 1 := by
  induction h with
  | wire _ _ A =>
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    exact ⟨(a, a), by simp [Tensor.wire]⟩
  | triple _ _ _ A =>
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    exact ⟨(a, a, a), by simp [Tensor.triple]⟩
  | prod _ _ iT iU =>
    obtain ⟨x, hx⟩ := iT
    obtain ⟨y, hy⟩ := iU
    exact ⟨(x, y), by simp [hx, hy]⟩
  | pi _ ih =>
    obtain ⟨x, hx⟩ := Classical.axiomOfChoice ih
    exact ⟨x, by simp [hx]⟩
  | reindex _ e _ hU ih =>
    obtain ⟨x, hx⟩ := ih
    exact ⟨e.symm x, by rw [hU, e.apply_symm_apply, hx]⟩
theorem nonempty (h : IsTarget L Y w) : Nonempty X := by
  obtain ⟨x, _⟩ := h.exists_one
  exact ⟨x⟩
theorem ne_zero (h : IsTarget L Y w) : Y ≠ 0 := by
  rintro rfl
  obtain ⟨_, h⟩ := h.exists_one
  exact zero_ne_one h
end IsTarget
theorem Wires.isTarget (W : Wires Plane) : IsTarget W.layout (W.tensor ℂ) W.cost :=
  .pi fun _ => .wire ..
end OAI.NumberTheory.Transcendence.Tensor
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Flat.Profile ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Flat
open Filter Topology
open scoped Classical
public abbrev sh (s : Finset Plane) (I : Type) := Layout.shared (fun x : s => x.val) I
public structure Profile where
  ρ {X : Type} (L : Layout Plane X) (T : X → ℂ) : ℝ
  nonneg {X} [Finite X] [Nonempty X] (L : Layout Plane X) (T) : 0 ≤ ρ L T
  zero {X} [Finite X] [Nonempty X] (L : Layout Plane X) : ρ L 0 = 0
  mono {X Y} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {L : Layout Plane X} {M : Layout Plane Y} {T U} :
    L.Res T M U → ρ M U ≤ ρ L T
  prod {I} [Fintype I] {X : I → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (L : ∀ i, Layout Plane (X i)) (T) :
    ρ (Layout.pi L) (tpi T) = ∏ i, ρ (L i) (T i)
  weak (s : Finset Plane) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X), L.supp ⊆ s →
    ∀ {I} [Fintype I] [Nonempty I] (T : I → X → ℂ), ∃ i,
      ρ L (∑ i, T i) ≤ ρ L (T i) * 2 ^ (c * bits I)
namespace Profile
variable (v : Profile) {s : Finset Plane}
variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  {L : Layout Plane X} {M : Layout Plane Y} {T : X → ℂ} {U : Y → ℂ}
lemma pull {f : Y → X} (hf : M.Local L f) (h : ∀ y, U y = T (f y)) : v.ρ M U ≤ v.ρ L T := by
  rw [funext h]
  exact v.mono (Layout.res_pull _ hf)
lemma equiv (e : Y ≃ X) (hf : M.Local L e) (h : ∀ y, U y = T (e y)) : v.ρ M U = v.ρ L T :=
  le_antisymm (v.pull hf h) (v.pull hf.symm (fun x => by rw [h, e.apply_symm_apply]))
lemma mul (L : Layout Plane X) (M : Layout Plane Y) (T U) :
    v.ρ (L.prod M) (tmul T U) = v.ρ L T * v.ρ M U := by
  let A (i : Bool) := cond i X Y
  have fa (i) : Finite (A i) := by cases i <;> simp only [A, cond] <;> infer_instance
  have ne (i) : Nonempty (A i) := by cases i <;> simp only [A, cond] <;> infer_instance
  let l (i : Bool) : Layout Plane (A i) := Bool.rec M L i
  let t (i : Bool) : A i → ℂ := Bool.rec U T i
  let e : (∀ i, A i) ≃ X × Y :=
    ⟨fun a => (a true, a false), fun p i => Bool.rec p.2 p.1 i,
      fun _ => funext (by rintro (_|_) <;> rfl), fun _ => rfl⟩
  rw [← v.equiv e (M := Layout.pi l) (U := tpi t), v.prod]
  · rw [Fintype.prod_bool]
  · exact fun _ _ _ h => ⟨h true, h false⟩
  · intro; rw [tpi_apply, Fintype.prod_bool]; rfl
lemma pow (L : Layout Plane X) (T) (n : ℕ) :
    v.ρ (L.pow n) (tpow T n) = v.ρ L T ^ n :=
  (v.prod _ _).trans (by simp)
lemma pure_le (h : M.Pure U) (hne : T ≠ 0) : v.ρ M U ≤ v.ρ L T := by
  obtain ⟨x, hx⟩ : ∃ x, T x ≠ 0 := not_forall.mp (fun h => hne (funext h))
  simpa only [← mul_assoc, mul_inv_cancel₀ hx, one_mul] using
    v.mono (Layout.res_pull_mul T (M.local_const L x) ((M.pure_const (T x)⁻¹).mul h))
lemma one_le (L : Layout Plane X) (h : T ≠ 0) : 1 ≤ v.ρ L T := by
  rw [← pow_zero (v.ρ L T), ← v.pow]
  exact v.pure_le (((L.pow 0).pure_const 1).congr (fun x => by simp)) h
lemma le_one (h : L.Pure T) : v.ρ L T ≤ 1 := by
  rw [← pow_zero (v.ρ L T), ← v.pow]
  apply v.pure_le h
  intro hz
  simpa using congrFun hz (Classical.arbitrary _)
lemma smul_le (L : Layout Plane X) (T) (c : ℂ) : v.ρ L (c • T) ≤ v.ρ L T := by
  rw [show c • T = fun x => T x * c from funext (fun x => mul_comm ..)]
  exact v.mono (Layout.res_mul T (L.pure_const c))
public def log (L : Layout Plane X) (T : X → ℂ) := Real.logb 2 (v.ρ L T)
lemma log_nn (L : Layout Plane X) (T : X → ℂ) : 0 ≤ v.log L T := by
  by_cases h : T = 0
  · simp [log, h, v.zero]
  exact Real.logb_nonneg (by norm_num) (v.one_le L h)
lemma rpow_log (L : Layout Plane X) (h : T ≠ 0) : (2:ℝ) ^ v.log L T = v.ρ L T :=
  Real.rpow_logb (by norm_num) (by norm_num) (zero_lt_one.trans_le (v.one_le L h))
public def shPrice (s : Finset Plane) (I : Type) := v.log (sh s I) (shared _ _ ℂ)
public def overhead (s : Finset Plane) := v.shPrice s Bool
lemma overhead_nn (s : Finset Plane) : 0 ≤ v.overhead s := v.log_nn ..
lemma shared_ne (J I : Type) [Nonempty I] : shared J I ℂ ≠ 0 := fun h => by
  simpa [shared] using congrFun h (fun _ => Classical.arbitrary I)
lemma sh_pow (s : Finset Plane) (I : Type) [Finite I] [Nonempty I] (n : ℕ) :
    v.shPrice s (Fin n → I) = n * v.shPrice s I := by
  unfold shPrice log
  rw [← Real.logb_pow, ← v.pow]
  refine congrArg _ (v.equiv (Equiv.piComm _) (fun _ _ _ h i j t => congrFun (h j t) i) ?_)
  intro y
  simp [shared, Finset.prod_boole, funext_iff]
  exact if_congr ⟨fun h i a b c d => h a b c d i, fun h a b c d i => h i a b c d⟩ rfl rfl
lemma sh_mono (s : Finset Plane) (h : bits X ≤ bits Y) :
    v.shPrice s X ≤ v.shPrice s Y := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [bits_le_iff, rpow_bits, Nat.cast_le] at h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  refine Real.logb_le_logb_of_le (by norm_num)
    (zero_lt_one.trans_le (v.one_le _ (shared_ne _ _)))
    (v.pull (f := fun a i => e (a i)) (fun _ _ _ h i t => congrArg e (h i t)) ?_)
  simp [shared]
lemma sh_eq (s : Finset Plane) (I : Type) [Finite I] [Nonempty I] :
    v.shPrice s I = v.overhead s * bits I := by
  by_contra hx
  have hp := abs_pos.mpr (sub_ne_zero.mpr hx)
  obtain ⟨n, hn⟩ := exists_nat_gt (v.overhead s / |v.shPrice s I - v.overhead s * bits I|)
  rw [div_lt_iff₀ hp, ← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← abs_mul] at hn
  let m := ⌊n * bits I⌋₊
  have lo : (m:ℝ) ≤ n * bits I :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _))
  have hi : n * bits I ≤ m + 1 := (Nat.lt_floor_add_one _).le
  have h1 : m * v.overhead s ≤ n * v.shPrice s I := by
    rw [overhead, ← v.sh_pow, ← v.sh_pow]
    apply v.sh_mono
    simpa [bits_fun]
  have h2 : n * v.shPrice s I ≤ ↑(m + 1 : ℕ) * v.overhead s := by
    rw [overhead, ← v.sh_pow, ← v.sh_pow]
    apply v.sh_mono
    simpa [bits_fun]
  push_cast at h2
  apply hn.not_ge
  rw [abs_le]
  constructor <;> linarith only [h1, h2, mul_le_mul_of_nonneg_right lo (v.overhead_nn s),
    mul_le_mul_of_nonneg_right hi (v.overhead_nn s)]
lemma sh_eq_exp (s : Finset Plane) (I : Type) [Finite I] [Nonempty I] :
    v.ρ (sh s I) (shared _ _ ℂ) = 2 ^ (v.overhead s * bits I) := by
  rw [← v.sh_eq]
  exact (v.rpow_log _ (shared_ne _ _)).symm
lemma le_of_slow (I : Type) [Finite I] {x y c : ℝ} (hy : 0 ≤ y) (hc : 0 ≤ c)
    (h : ∀ n : ℕ, x ^ n ≤ y ^ n * 2 ^ (c * bits (I → Fin (n + 1)))) : x ≤ y := by
  have lim : Tendsto (fun ε : ℝ => y * (2:ℝ) ^ (c * ε)) (𝓝[>] 0)
      (𝓝 (y * (2:ℝ) ^ (c * (0:ℝ)))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.rpow
      (tendsto_const_nhds.mul nhdsWithin_le_nhds) (.inl (by norm_num)))
  rw [mul_zero, Real.rpow_zero, mul_one] at lim
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨n, hn, he⟩ := ((eventually_gt_atTop 0).and
    (eventually_bits_types I (show 0 < ε from hε))).exists
  refine le_of_pow_le_pow_left₀ hn.ne' (by positivity) ((h n).trans ?_)
  rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), mul_assoc]
  gcongr
  norm_num
variable {I : Type} [Fintype I] {n : ℕ}
public abbrev fiber (f : Fin n → I) := {g // wordType g = wordType f}
public abbrev word (t : I → X → ℂ) (f : Fin n → I) := tpi (fun j => t (f j))
public def weight (s : Finset Plane) (L : Layout Plane X) (t : I → X → ℂ) (f : Fin n → I) :=
  v.ρ (L.pow n) (word t f) * 2 ^ (v.overhead s * bits (fiber f))
omit [Finite X] [Nonempty X] in
lemma pow_words (t : I → X → ℂ) (n : ℕ) :
    tpow (∑ i, t i) n = ∑ f, word t f := by
  funext x
  simp [word, Fintype.prod_sum]
lemma le_of_weight (hL : L.supp ⊆ s) (t : I → X → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ n (f : Fin n → I), v.weight s L t f ≤ B ^ n) :
    v.ρ L (∑ i, t i) ≤ B := by
  obtain ⟨c, hc, weak⟩ := v.weak s
  refine le_of_slow I hB hc fun n => ?_
  rw [← v.pow, pow_words, ← Fintype.sum_fiberwise wordType]
  have hL' := (L.supp_pow n).trans hL
  obtain ⟨a, ha⟩ := weak _ hL' (fun a => ∑ f : {f // wordType f = a}, word t f.val)
  refine ha.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rcases isEmpty_or_nonempty {f // wordType f = a} with he|hne
  · simpa only [Fintype.sum_empty, v.zero] using pow_nonneg hB n
  obtain ⟨⟨f, rfl⟩⟩ := hne
  have : Nonempty (fiber f) := ⟨⟨f, rfl⟩⟩
  refine le_trans ?_ (h n f)
  rw [weight, ← v.sh_eq_exp, ← v.mul]
  apply v.mono
  simpa only [← Finset.sum_apply] using Layout.res_sum_shared s hL' hL'
    (fun g : fiber f => res_of_wordType_eq g.property.symm L t)
lemma sum [Nonempty I] (hL : L.supp ⊆ s) (t : I → X → ℂ) :
    ∃ i, v.ρ L (∑ i, t i) ≤ v.ρ L (t i) * 2 ^ (v.overhead s * bits I) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => v.ρ L (t i))
    Finset.univ_nonempty
  refine ⟨i, v.le_of_weight hL t (mul_nonneg (v.nonneg ..) (by positivity)) (fun n f => ?_)⟩
  rw [weight, mul_pow]
  refine mul_le_mul ?_ ?_ (by positivity) (pow_nonneg (v.nonneg ..) _)
  · refine (v.prod _ _).trans_le ((Finset.prod_le_prod
      (fun _ _ => v.nonneg ..) (fun j _ => hi (f j) (Finset.mem_univ _))).trans_eq ?_)
    simp
  · rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), mul_assoc]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    refine mul_le_mul_of_nonneg_left ?_ (v.overhead_nn s)
    have : Nonempty (fiber f) := ⟨⟨f, rfl⟩⟩
    have h : bits (fiber f) ≤ bits (Fin n → I) := by
      rw [bits_le_iff, rpow_bits, Nat.cast_le]
      exact Fintype.card_subtype_le _
    simpa [bits_fun, mul_comm] using h
public def group (L : Layout Plane X) (t : I → X → ℂ) (p : ℝ) (a : I → Fin (n + 1)) : ℝ :=
  ∑ f : {f // wordType f = a}, v.ρ (L.pow n) (word t f) ^ p
lemma group_nn (t : I → X → ℂ) (p : ℝ) (a : I → Fin (n + 1)) : 0 ≤ v.group L t p a :=
  Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (v.nonneg ..) _)
lemma group_eq (t : I → X → ℂ) (f : Fin n → I) (hd : 0 < v.overhead s) :
    v.group L t (v.overhead s)⁻¹ (wordType f) = v.weight s L t f ^ (v.overhead s)⁻¹ := by
  have : Nonempty (fiber f) := ⟨⟨f, rfl⟩⟩
  rw [weight, Real.mul_rpow (v.nonneg ..) (by positivity),
    mul_comm (v.overhead s), Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_rpow_inv (by positivity) hd.ne', rpow_bits, mul_comm, ← nsmul_eq_mul,
    ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_congr rfl (fun g _ => congrArg (· ^ (v.overhead s)⁻¹)
    (le_antisymm (v.mono (res_of_wordType_eq g.property.symm L t))
      (v.mono (res_of_wordType_eq g.property L t))))
lemma pow_sum (t : I → X → ℂ) (p : ℝ) (n : ℕ) :
    (∑ i, v.ρ L (t i) ^ p) ^ n = ∑ a : I → Fin (n + 1), v.group L t p a := by
  unfold group
  rw [Fintype.sum_fiberwise wordType (fun f => v.ρ (L.pow n) (word t f) ^ p)]
  have h (f : Fin n → I) : ∏ j, v.ρ L (t (f j)) ^ p = v.ρ (L.pow n) (word t f) ^ p :=
    (Real.finsetProd_rpow _ _ (fun _ _ => v.nonneg ..) p).trans
      (congrArg (· ^ p) (v.prod _ _).symm)
  rw [Finset.sum_congr rfl (fun f _ => (h f).symm), ← Fintype.prod_sum (fun (_ : Fin n) i => v.ρ L (t i) ^ p)]
  simp
lemma pow_rpow_comm {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (p : ℝ) :
    (x ^ p) ^ n = (x ^ n) ^ p := by
  rw [← Real.rpow_mul_natCast hx, mul_comm, Real.rpow_natCast_mul hx]
lemma sum_le (hL : L.supp ⊆ s) (t : I → X → ℂ) (hd : 0 < v.overhead s) :
    v.ρ L (∑ i, t i) ^ (v.overhead s)⁻¹ ≤ ∑ i, v.ρ L (t i) ^ (v.overhead s)⁻¹ := by
  have hh : 0 ≤ ∑ i, v.ρ L (t i) ^ (v.overhead s)⁻¹ :=
    Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (v.nonneg ..) _)
  rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg (v.nonneg ..) _) hh hd,
    Real.rpow_inv_rpow (v.nonneg ..) hd.ne']
  refine v.le_of_weight hL t (by positivity) (fun n f => ?_)
  have hw : 0 ≤ v.weight s L t f := mul_nonneg (v.nonneg ..) (by positivity)
  rw [pow_rpow_comm hh, ← Real.rpow_inv_rpow hw hd.ne', ← v.group_eq _ f hd, v.pow_sum]
  exact Real.rpow_le_rpow (v.group_nn ..) (Finset.single_le_sum
    (fun a _ => v.group_nn (L := L) t (v.overhead s)⁻¹ a) (Finset.mem_univ _)) hd.le
public def Block (s : Finset Plane) (L : Layout Plane X) (t : I → X → ℂ) : Prop :=
  ∀ a ∈ s, ∀ i j x y, L.rel a x y → t i x ≠ 0 → t j y ≠ 0 → i = j
omit [Nonempty X] [Finite Y] [Nonempty Y] in
lemma Block.extract {t : I → X → ℂ} (ht : Block s L t) (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (hM : M.supp ⊆ s)
    {J : Type} (e : J → I) (he : Function.Injective e) (h : ∀ j, L.Res (t (e j)) M U) :
    L.Res (∑ i, t i) (M.prod (sh s J)) (tmul U (shared _ _ ℂ)) := by
  let := Fintype.ofFinite X
  simp only [Layout.res_iff] at h ⊢
  choose F hF hU using h
  choose g hg hprod using fun j => (hF j).factor_nonempty s hs
    ((L.supp_prod M).trans (Set.union_subset hL hM))
  let P (a : s) (x : X) (j : J) := ∃ z, L.rel a x z ∧ t (e j) z ≠ 0
  let k (a : s) (p : X × Y × (s → J)) :=
    if P a p.1 (p.2.2 a) then g (p.2.2 a) a (p.1, p.2.1) else 0
  refine ⟨fun p => ∏ a, k a p, Layout.pure_prod (fun a _ => Layout.At.pure (s := a.val) ?_), ?_⟩
  · intro p q r
    dsimp only [k]
    rw [r.2.2 a rfl]
    exact if_congr (exists_congr (fun z => and_congr_left (fun _ =>
      ⟨L.trans (L.symm r.1), L.trans r.1⟩))) (hg _ _ _ _ ⟨r.1, r.2.1⟩) rfl
  rintro ⟨y, f⟩
  let b : s := ⟨hs.choose, hs.choose_spec⟩
  rw [tmul_apply, hU (f b) y, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  have zero (i) (a : s) (hi : i ≠ e (f a)) : t i x * ∏ c, k c (x, y, f) = 0 := by
    refine mul_eq_zero.mpr (or_iff_not_imp_left.mpr fun hx => ?_)
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    refine if_neg ?_
    rintro ⟨z, r, hz⟩
    exact hi (ht _ a.property _ _ _ _ r hx hz)
  rw [Finset.sum_apply, Finset.sum_mul, Finset.sum_eq_single (e (f b))
    (fun i _ hi => zero i b hi) (by simp)]
  unfold shared
  split
  · rename_i hf
    rw [mul_one]
    by_cases hx : t (e (f b)) x = 0
    · simp [hx]
    rw [hprod, Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]
    refine congrArg _ (Finset.prod_congr rfl fun a _ => ?_)
    dsimp only [k]
    have heq : f a = f b := hf a b
    rw [if_pos (show P a x (f a) from heq.symm ▸ (show P a x (f b) from ⟨x, L.refl _ _, hx⟩)), heq]
  · rename_i hf
    obtain ⟨a, ha⟩ : ∃ a, f b ≠ f a := not_forall.mp (fun h => hf (fun i j => (h i).symm.trans (h j)))
    rw [mul_zero, zero _ a (he.ne ha)]
lemma weight_le {t : I → X → ℂ} (ht : Block s L t) (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (f : Fin n → I) :
    v.weight s L t f ≤ v.ρ L (∑ i, t i) ^ n := by
  have : Nonempty (fiber f) := ⟨⟨f, rfl⟩⟩
  rw [← v.pow, pow_words, weight, ← v.sh_eq_exp, ← v.mul]
  have hL' := (L.supp_pow n).trans hL
  refine v.mono (Block.extract ?_ hs hL' hL' Subtype.val Subtype.val_injective
    (fun g => res_of_wordType_eq g.property L t))
  intro a ha i j x y r hx hy
  simp only [word, tpi_apply, Ne, Finset.prod_eq_zero_iff, not_exists, Finset.mem_univ,
    true_and] at hx hy
  exact funext (fun k => ht a ha _ _ _ _ (r k) (hx k) (hy k))
lemma direct {t : I → X → ℂ} (ht : Block s L t) (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (hd : 0 < v.overhead s) :
    v.ρ L (∑ i, t i) ^ (v.overhead s)⁻¹ = ∑ i, v.ρ L (t i) ^ (v.overhead s)⁻¹ := by
  have hy : 0 ≤ v.ρ L (∑ i, t i) ^ (v.overhead s)⁻¹ :=
    Real.rpow_nonneg (v.nonneg ..) _
  refine le_antisymm (v.sum_le hL t hd) (le_of_slow I hy zero_le_one (fun n => ?_))
  rw [v.pow_sum, one_mul, rpow_bits, mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum (fun a _ => ?_)
  rcases isEmpty_or_nonempty {f // wordType f = a} with he|⟨⟨f, rfl⟩⟩
  · rw [group, Fintype.sum_empty]
    positivity
  rw [v.group_eq _ _ hd, pow_rpow_comm (v.nonneg ..)]
  exact Real.rpow_le_rpow (mul_nonneg (v.nonneg ..) (by positivity)) (v.weight_le ht hs hL f)
    (by positivity)
end Profile
lemma sh_supp (s : Finset Plane) (I : Type) : (sh s I).supp ⊆ s :=
  (Layout.supp_pi _).trans (Set.iUnion_subset fun i =>
    (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr i.property))
section
variable {K : Type} [CommSemiring K] {s t : Finset Plane} {I : Type} [Fintype I]
  {a b : Plane}
public def Push {X Y : Type} [Fintype X] [Fintype Y]
    (L : Layout Plane X) (T : X → K) (M : Layout Plane Y) (U : Y → K) : Prop :=
  ∃ f, L.Local M f ∧ ∀ g : Y → K, ∑ x, T x * g (f x) = ∑ y, U y * g y
namespace Push
variable {X Y : Type} [Fintype X] [Fintype Y] {L : Layout Plane X} {M : Layout Plane Y}
  {T : X → K} {U : Y → K}
lemma formula (h : Push L T M U) [DecidableEq Y] :
    ∃ f, L.Local M f ∧ ∀ y, U y = ∑ x, T x * (if f x = y then 1 else 0) := by
  obtain ⟨f, hf, e⟩ := h
  exact ⟨f, hf, fun y => by simpa using (e (fun z => if z = y then 1 else 0)).symm⟩
lemma res (h : Push L T M U) : L.Res T M U := by
  obtain ⟨_, hf, e⟩ := h.formula
  rw [Layout.res_iff]
  exact ⟨_, Layout.pure_eq (hf.comp (L.local_fst M)) (L.local_snd M), e⟩
lemma sh_drop (h : t ⊆ s) (ht : t.Nonempty) :
    Push (sh s I) (shared _ _ K) (sh t I) (shared _ _ K) := by
  have := ht.to_subtype
  have := (ht.mono h).to_subtype
  refine ⟨fun x i => x ⟨_, h i.property⟩, fun _ _ _ r i e => r _ e, fun g => ?_⟩
  rw [Layout.sum_shared_mul (fun x : s → I => g (fun i => x ⟨_, h i.property⟩)), Layout.sum_shared_mul]
lemma wire_mul (g : I × I → K) : ∑ x, wire I K x * g x = ∑ i, g (i, i) := by
  simp [Fintype.sum_prod_type, wire]
lemma sh_wire (ha : a ∈ s) (hb : b ∈ s) :
    Push (sh s I) (shared _ _ K) (Layout.wire a b I) (wire I K) := by
  have : Nonempty (↥s) := ⟨⟨a, ha⟩⟩
  refine ⟨fun x => (x ⟨_, ha⟩, x ⟨_, hb⟩), fun _ _ _ r => ⟨r ⟨_, ha⟩, r ⟨_, hb⟩⟩, fun g => ?_⟩
  rw [Layout.sum_shared_mul (fun x : s → I => g (x ⟨_, ha⟩, x ⟨_, hb⟩)), wire_mul]
lemma wire_sh (a b : Plane) :
    Push (Layout.wire a b I) (wire I K) (sh {a, b} I) (shared _ _ K) := by
  refine ⟨fun x i => if i.val = a then x.1 else x.2, ?_, fun g => ?_⟩
  · intro z x y r i e
    have h : i.val = a ∨ i.val = b := by simpa only [Finset.mem_insert, Finset.mem_singleton] using i.property
    dsimp only
    split
    · exact r.1 (e.trans ‹_›)
    · exact r.2 (e.trans (h.resolve_left ‹_›))
  · have : Nonempty (↥({a, b} : Finset Plane)) := ⟨⟨a, by simp⟩⟩
    rw [wire_mul (fun x => g (fun i => if i.val = a then x.1 else x.2)), Layout.sum_shared_mul]
    simp
end Push
end
namespace Profile
variable (v : Profile) {s t : Finset Plane}
lemma overhead_subsingleton (hs : s.card ≤ 1) : v.overhead s = 0 := by
  have : Subsingleton (↥s) := Fintype.card_le_one_iff_subsingleton.mp (by simpa)
  have hp : (sh s Bool).Pure (shared _ _ ℂ) :=
    ((sh s Bool).pure_const 1).congr (fun x => (if_pos
      (show ∀ i j, x i = x j from fun i j => congrArg x (Subsingleton.elim _ _))).symm)
  unfold overhead shPrice log
  rw [le_antisymm (v.le_one hp) (v.one_le _ (shared_ne _ _)), Real.logb_one]
lemma overhead_mono (h : s ⊆ t) : v.overhead s ≤ v.overhead t := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [v.overhead_subsingleton (by simp)]
    exact v.overhead_nn _
  exact Real.logb_le_logb_of_le (by norm_num)
    (zero_lt_one.trans_le (v.one_le _ (shared_ne _ _))) (v.mono (Push.sh_drop h hs).res)
lemma wire_eq (a b : Plane) (I : Type) [Finite I] [Nonempty I] :
    v.ρ (Layout.wire a b I) (wire I ℂ) = 2 ^ (v.overhead {a, b} * bits I) := by
  let := Fintype.ofFinite I
  rw [← v.sh_eq_exp]
  exact le_antisymm (v.mono (Push.sh_wire (by simp) (by simp)).res) (v.mono (Push.wire_sh _ _).res)
public def Good : Prop := ∀ a b, v.overhead {a, b} ≤ dist a b
public def Tight : Prop := ∀ a b, v.overhead {a, b} = dist a b
lemma bound_sum {X I : Type} [Finite X] [Nonempty X] {L : Layout Plane X}
    (hL : L.supp ⊆ s) [Fintype I] {T : I → X → ℂ} {p : ℝ} (h : ∀ i, v.ρ L (T i) ≤ 2 ^ p) :
    v.ρ L (∑ i, T i) ≤ 2 ^ (p + v.overhead s * bits I) := by
  rcases isEmpty_or_nonempty I with he|hne
  · rw [Fintype.sum_empty, v.zero]
    positivity
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
  obtain ⟨i, hi⟩ := v.sum hL T
  exact hi.trans (mul_le_mul_of_nonneg_right (h i) (by positivity))
variable {v} {X : Type} [Finite X] [Nonempty X] {L : Layout Plane X} {T : X → ℂ} {p : ℝ}
lemma Tight.good (h : v.Tight) : v.Good := fun a b => (h a b).le
lemma Good.supply (hv : v.Good) (h : Supply L T p) : v.ρ L T ≤ 2 ^ p := by
  obtain ⟨W, hc, hr⟩ := h
  refine (v.mono hr).trans (le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num) hc))
  rw [Wires.layout, Wires.tensor, Wires.cost, v.prod, Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]
  refine Finset.prod_le_prod (fun _ _ => v.nonneg ..) fun i _ => ?_
  rw [v.wire_eq]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right (hv _ _) (bits_nonneg _))
lemma le_exp_of_forall {x : ℝ} (h : ∀ ε : ℝ, 0 < ε → x ≤ 2 ^ (p+ε)) : x ≤ 2 ^ p := by
  rcases le_or_gt x 0 with hx|hx
  · exact hx.trans (by positivity)
  simp only [← Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) hx] at h ⊢
  exact le_of_forall_pos_le_add h
lemma Good.tp (hv : v.Good) (h : TP L T p) : v.ρ L T ≤ 2 ^ p := by
  let s := L.finite_supp.toFinset
  have sub : L.supp ⊆ s := by simp [s]
  have hnn := v.overhead_nn s
  refine le_exp_of_forall fun ε hε => ?_
  obtain ⟨n, hn, I, _, U, hc, hU, he⟩ := ((eventually_gt_atTop 0).and
    (h (ε / (1 + v.overhead s)) (by positivity))).exists
  apply le_of_pow_le_pow_left₀ hn.ne' (by positivity)
  rw [← v.pow, he]
  rcases isEmpty_or_nonempty I with he|hne
  · rw [Fintype.sum_empty, v.zero]
    positivity
  refine (v.bound_sum ((L.supp_pow n).trans sub) (fun i => hv.supply (hU i))).trans ?_
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ((add_le_add_right
    (mul_le_mul_of_nonneg_left ((bits_le_iff _ _).mpr hc) hnn) _).trans_eq ?_)
  field_simp
  ring
open SensorTwo
lemma Tight.pos (hv : v.Tight) (hs : 2 ≤ s.card) : 0 < v.overhead s := by
  obtain ⟨a, ha, b, hb, h⟩ := Finset.one_lt_card.mp hs
  have h' : ({a, b} : Finset Plane) ⊆ s := Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  exact (show 0 < v.overhead {a, b} from (hv _ _).symm ▸ dist_pos.mpr h).trans_le
    (v.overhead_mono h')
lemma directSum (hs : s.Nonempty) (hL : L.supp ⊆ s) (hd : 0 < v.overhead s)
    {I : Type} [Fintype I] [Nonempty I] (t : I → X → ℂ) :
    v.ρ (L.prod (sh s I)) (blockTensor s t) ^ (v.overhead s)⁻¹ =
      ∑ i, v.ρ L (t i) ^ (v.overhead s)⁻¹ := by
  let d (i : I) (z : s → I) := if z = (fun _ => i) then (1:ℂ) else 0
  have he : blockTensor s t = ∑ i, tmul (t i) (d i) := by funext; simp [blockTensor, d]
  have hb : Block s (L.prod (sh s I)) (fun i => tmul (t i) (d i)) := by
    intro a ha i j x y r hx hy
    simp [d] at hx hy
    have hr := r.2 ⟨a, ha⟩ rfl
    rwa [hx.1, hy.1] at hr
  rw [he, v.direct hb hs ((L.supp_prod _).trans
    (Set.union_subset hL (sh_supp _ _))) hd]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : (sh s I).Pure (d i) :=
    Layout.pure_eq (Layout.local_id _) (Layout.local_const _ _ (fun _ => i))
  have hn : d i ≠ 0 := fun h => by simpa [d] using congrFun h (fun _ => i)
  rw [v.mul, le_antisymm (v.le_one hp) (v.one_le _ hn), mul_one]
public def Tight.test (hv : v.Tight) : FlatTest where
  ρ := v.ρ
  nonneg := v.nonneg
  zero := v.zero
  mono := v.mono
  prod := v.prod
  directSum _ hs := ⟨_, hv.pos hs, fun _ hL =>
    directSum (Finset.card_pos.mp (by omega)) hL (hv.pos hs)⟩
  bit a b := by rw [v.wire_eq, hv, bits_bool, mul_one]
omit [Nonempty X] in
lemma block_res {I : Type} [Fintype I] (t : I → X → ℂ) :
    (L.prod (sh s I)).Res (blockTensor s t) L (∑ i, t i) := by
  have eq : ∑ i, t i = fun x => ∑ y, blockTensor s t (x, y) := by
    funext
    unfold blockTensor
    rw [Finset.sum_comm]
    simp
  rw [eq]
  exact Layout.res_contract ..
public def ofTest (w : FlatTest) : Profile where
  ρ := w.ρ
  nonneg := w.nonneg
  zero := w.zero
  mono := w.mono
  prod := w.prod
  weak s := by
    obtain ⟨a, b, h⟩ := exists_pair_ne Plane
    let s' := insert a (insert b s)
    obtain ⟨c, hc, he⟩ := w.directSum s' (Finset.one_lt_card.mpr
      ⟨a, by simp [s'], b, by simp [s'], h⟩)
    refine ⟨c, hc.le, ?_⟩
    intro X _ _ L hL I _ _ T
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
      (fun i => w.ρ L (T i)) Finset.univ_nonempty
    refine ⟨i, (w.mono (block_res (s := s') T)).trans ?_⟩
    have sub : L.supp ⊆ s' := fun x hx => Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (hL hx))
    unfold sh
    rw [← Real.rpow_le_rpow_iff (w.nonneg ..) (mul_nonneg (w.nonneg ..) (by positivity))
        (inv_pos.mpr hc), he L sub,
      Real.mul_rpow (w.nonneg ..) (by positivity), mul_comm c,
      Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_rpow_inv (by positivity) hc.ne',
      rpow_bits, mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun j hj => Real.rpow_le_rpow (w.nonneg ..) (hi j hj) (by positivity))
lemma tight_ofTest (w : FlatTest) : (ofTest w).Tight := by
  intro a b
  have h := (ofTest w).wire_eq a b Bool
  rw [bits_bool, mul_one] at h
  exact (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1:ℝ)<2)).injective (h.symm.trans (w.bit ..))
omit [Finite X] [Nonempty X] in
lemma ftp_iff : FTP L T p ↔ ∀ v : Profile, v.Tight → v.ρ L T ≤ 2 ^ p :=
  ⟨fun h _ hv => h hv.test, fun h w => h _ (tight_ofTest w)⟩
end Profile
end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PeriodRelations.Score.Basic ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Score
open Tensor Tensor.Flat
open scoped Classical
variable {S X Y : Type}
public def IsScore (L : Layout S X) (s : X → ℝ) : Prop :=
  L.Pure (fun x => Multiplicative.ofAdd (s x))
public abbrev total (s : X → ℝ) (n : ℕ) : (Fin n → X) → ℝ := fun x => ∑ i, s (x i)
namespace IsScore
open Multiplicative
variable {L : Layout S X} {M : Layout S Y} {s : X → ℝ}
theorem const (L : Layout S X) (c : ℝ) : IsScore L (fun _ => c) :=
  L.pure_const _
theorem zero (L : Layout S X) : IsScore L 0 := const L 0
theorem of_at {a : S} (h : L.At a s) : IsScore L s :=
  (h.then_apply ofAdd).pure
theorem atom (a : S) (s : X → ℝ) : IsScore (Layout.atom a X) s :=
  of_at (Layout.at_atom a s)
theorem congr (hs : IsScore L s) {t} (h : ∀ x, s x = t x) : IsScore L t :=
  funext h ▸ hs
theorem add (hs : IsScore L s) {t} (ht : IsScore L t) :
    IsScore L (fun x => s x + t x) :=
  Layout.Pure.mul hs ht
theorem mul (hs : IsScore L s) (c : ℝ) : IsScore L (fun x => c * s x) :=
  Layout.Pure.hom hs
    (⟨⟨fun x => ofAdd (c * x.toAdd), by simp⟩, by simp [mul_add]⟩ :
      Multiplicative ℝ →* Multiplicative ℝ)
theorem neg (hs : IsScore L s) : IsScore L (fun x => -s x) :=
  (hs.mul (-1)).congr (fun _ => neg_one_mul _)
theorem sub (hs : IsScore L s) {t} (ht : IsScore L t) :
    IsScore L (fun x => s x - t x) :=
  (hs.add ht.neg).congr (fun _ => (sub_eq_add_neg _ _).symm)
theorem finset_sum {I : Type*} {B : Finset I} {t : I → X → ℝ}
    (h : ∀ i ∈ B, IsScore L (t i)) :
    IsScore L (fun x => ∑ i ∈ B, t i x) :=
  (Layout.pure_prod h).congr fun _ => by simp
theorem sum {I : Type*} [Fintype I] {t : I → X → ℝ}
    (h : ∀ i, IsScore L (t i)) :
    IsScore L (fun x => ∑ i, t i x) :=
  finset_sum (fun i _ => h i)
theorem pull (hs : IsScore L s) {f : Y → X} (hf : M.Local L f) :
    IsScore M (fun y => s (f y)) :=
  Layout.Pure.pull (T := fun x => ofAdd (s x)) hs hf
theorem prod (hs : IsScore L s) {t} (ht : IsScore M t) :
    IsScore (L.prod M) (fun z => s z.1 + t z.2) :=
  Layout.Pure.tmul hs ht
theorem pi {I : Type} [Fintype I] {A : I → Type} {D : ∀ i, Layout S (A i)}
    {u : ∀ i, A i → ℝ} (h : ∀ i, IsScore (D i) (u i)) :
    IsScore (Layout.pi D) (fun x => ∑ i, u i (x i)) :=
  sum fun i => (h i).pull (Layout.local_eval D i)
theorem pow (hs : IsScore L s) (n : ℕ) : IsScore (L.pow n) (total s n) :=
  pi fun _ => hs
theorem map (hs : IsScore L s) {S' : Type} (f : S → S') : IsScore (L.map f) s :=
  Layout.Pure.map hs f
theorem factor (hs : IsScore L s) (A : Finset S) (hA : L.supp ⊆ A) :
    ∃ c : ℝ, ∃ f : S → X → ℝ, (∀ a, L.At a (f a)) ∧
      ∀ x, s x = c + ∑ a ∈ A, f a x := by
  obtain ⟨c, f, hf, he⟩ := Layout.Pure.factor hs A hA
  refine ⟨c.toAdd, fun a x => (f a x).toAdd, hf, fun x => ?_⟩
  simpa using congrArg toAdd (he x)
end IsScore
public def Hit (v : Profile) (L : Layout Plane X) (T : X → ℂ) (s : X → ℝ)
    (r : ℝ) : Prop :=
  ∃ (M : X → ℂ) (c : ℝ), L.Pure M ∧
    (∀ x, M x ≠ 0 → c ≤ s x) ∧ r = v.ρ L (T * M) * Real.exp c
public def Bid (v : Profile) (L : Layout Plane X) (T : X → ℂ) (s : X → ℝ)
    (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ n : ℕ, 0 < n ∧ Hit v (L.pow n) (tpow T n) (total s n) (r ^ n)
public def rate (v : Profile) (L : Layout Plane X) (T : X → ℂ) (s : X → ℝ) : ℝ :=
  sSup {r | Bid v L T s r}
public def fee (v : Profile) (L : Layout Plane X) (T : X → ℂ) (s : X → ℝ) : ℝ :=
  Real.log (rate v L T s)
variable [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
variable {v : Profile} {L : Layout Plane X} {T : X → ℂ} {s : X → ℝ} {r : ℝ}
lemma Hit.nonneg (h : Hit v L T s r) : 0 ≤ r := by
  obtain ⟨M, c, -, -, rfl⟩ := h
  exact mul_nonneg (v.nonneg ..) (Real.exp_pos _).le
lemma Hit.bound (h : Hit v L T s r) {b} (hb : ∀ x, T x ≠ 0 → s x ≤ b) :
    r ≤ v.ρ L T * Real.exp b := by
  obtain ⟨M, c, hM, hc, rfl⟩ := h
  by_cases hz : T * M = 0
  · rw [hz, v.zero, zero_mul]
    exact mul_nonneg (v.nonneg ..) (Real.exp_pos _).le
  obtain ⟨x, hx⟩ : ∃ x, (T * M) x ≠ 0 :=
    not_forall.mp fun e => hz (funext e)
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hx
  exact mul_le_mul (v.mono (Layout.res_mul _ hM))
    (Real.exp_le_exp.mpr ((hc x h2).trans (hb x h1)))
    (Real.exp_pos _).le (v.nonneg ..)
lemma Bid.bound (h : Bid v L T s r) {b} (hb : ∀ x, T x ≠ 0 → s x ≤ b) :
    r ≤ v.ρ L T * Real.exp b := by
  obtain ⟨hr,n,hn,hb'⟩ := h
  apply (pow_le_pow_iff_left₀ hr (mul_nonneg (v.nonneg ..) (Real.exp_pos _).le) hn.ne').mp
  rw [mul_pow, ← v.pow, ← Real.exp_nat_mul]
  apply hb'.bound
  intro x hx
  simpa using (Finset.sum_le_sum fun i hi => hb _ (Finset.prod_ne_zero_iff.mp hx i hi))
lemma Hit.pi {I : Type} [Fintype I] {A : I → Type}
    [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {D : ∀ i, Layout Plane (A i)} {U : ∀ i, A i → ℂ} {t : ∀ i, A i → ℝ} {b : I → ℝ}
    (h : ∀ i, Hit v (D i) (U i) (t i) (b i)) :
    Hit v (Layout.pi D) (tpi U) (fun x => ∑ i, t i (x i)) (∏ i, b i) := by
  choose M c hM hc he using h
  refine ⟨tpi M, ∑ i, c i, Layout.pure_tpi hM, fun x hx => ?_, ?_⟩
  · exact Finset.sum_le_sum fun i hi => hc i _ (Finset.prod_ne_zero_iff.mp hx i hi)
  · have hh : tpi U * tpi M = tpi (fun i => U i * M i) := by
      ext x; simp [Finset.prod_mul_distrib]
    rw [hh, v.prod, Real.exp_sum, ← Finset.prod_mul_distrib]
    simp only [he]
lemma Hit.pow (h : Hit v L T s r) (n : ℕ) :
    Hit v (L.pow n) (tpow T n) (total s n) (r ^ n) := by
  simpa using Hit.pi fun (_ : Fin n) => h
lemma Hit.bid (h : Hit v L T s r) : Bid v L T s r :=
  ⟨h.nonneg, 1, by simp, h.pow _⟩
lemma Bid.le (h : Bid v L T s r) : r ≤ rate v L T s := by
  obtain ⟨x,hx⟩ := Finite.exists_max s
  exact le_csSup ⟨_, fun _ hr => Bid.bound hr (fun y _ => hx y)⟩ h
lemma Hit.le (h : Hit v L T s r) : r ≤ rate v L T s := h.bid.le
lemma Bid.zero : Bid v L T s 0 :=
  Hit.bid ⟨0, 0, L.pure_const _, fun _ h => (h rfl).elim, by rw [mul_zero, v.zero, zero_mul]⟩
lemma rate_le (h : ∀ a, Bid v L T s a → a ≤ r) : rate v L T s ≤ r :=
  csSup_le ⟨_, Bid.zero⟩ h
variable (v L T s)
lemma rate_nonneg : 0 ≤ rate v L T s := Bid.zero.le
lemma rate_le_of_bound {b} (hb : ∀ x, T x ≠ 0 → s x ≤ b) :
    rate v L T s ≤ v.ρ L T * Real.exp b :=
  rate_le fun _ hr => hr.bound hb
lemma mask_le_rate {M : X → ℂ} {c} (hM : L.Pure M) (hc : ∀ x, M x ≠ 0 → c ≤ s x) :
    v.ρ L (T * M) * Real.exp c ≤ rate v L T s :=
  Hit.le ⟨M, c, hM, hc, rfl⟩
lemma le_rate {b} (hb : ∀ x, b ≤ s x) : v.ρ L T * Real.exp b ≤ rate v L T s := by
  simpa using mask_le_rate v L T s (M := 1) (L.pure_const _) (fun x _ => hb x)
lemma entry_le_rate (x) (hx : T x ≠ 0) : Real.exp (s x) ≤ rate v L T s := by
  let M : X → ℂ := fun y => if y = x then 1 else 0
  have hM : L.Pure M := Layout.pure_eq L.local_id (L.local_const L x)
  refine le_trans ?_ (mask_le_rate v L T s (c := s x) hM ?_)
  · refine le_mul_of_one_le_left (Real.exp_pos _).le (v.one_le L ?_)
    intro h
    exact hx (by simpa [M] using congrFun h x)
  · simp [M]
lemma rate_const (c : ℝ) : rate v L T (fun _ => c) = v.ρ L T * Real.exp c :=
  le_antisymm (rate_le_of_bound v L T _ (fun _ _ => le_rfl)) (le_rate v L T _ (fun _ => le_rfl))
lemma rate_plain : rate v L T 0 = v.ρ L T :=
  (rate_const v L T 0).trans (by simp)
@[simp] lemma rate_zero : rate v L 0 s = 0 := by
  apply le_antisymm _ (rate_nonneg ..)
  exact (rate_le_of_bound v L 0 s (b := 0) (by simp)).trans (by rw [v.zero, zero_mul])
variable {T}
lemma rate_pos (h : T ≠ 0) : 0 < rate v L T s := by
  obtain ⟨x, hx⟩ : ∃ x, T x ≠ 0 := not_forall.mp (fun e => h (funext e))
  exact (Real.exp_pos _).trans_le (entry_le_rate v L T s x hx)
@[simp] lemma rate_eq_zero : rate v L T s = 0 ↔ T = 0 :=
  ⟨fun he => by_contra fun h => (rate_pos v L s h).ne' he, fun he => he ▸ rate_zero ..⟩
lemma exp_fee (h : T ≠ 0) : Real.exp (fee v L T s) = rate v L T s :=
  Real.exp_log (rate_pos v L s h)
variable {v L s} {M : Layout Plane Y} {U : Y → ℂ} {t : Y → ℝ}
lemma Hit.equiv (h : Hit v L T s r)
    (e : Y ≃ X) (he : M.Local L e)
    (hU : ∀ y, U y = T (e y)) (ht : ∀ y, t y = s (e y)) :
    Hit v M U t r := by
  obtain ⟨m,c,hm,hc,rfl⟩ := h
  refine ⟨_, c, hm.pull he, fun y hy => (ht y).symm ▸ hc _ hy, ?_⟩
  symm
  congr 1
  exact v.equiv e he (fun y => by simp [hU])
lemma Hit.equiv_iff
    (e : Y ≃ X) (he : M.Local L e)
    (hU : ∀ y, U y = T (e y)) (ht : ∀ y, t y = s (e y)) :
    Hit v M U t r ↔ Hit v L T s r :=
  ⟨fun h => h.equiv e.symm he.symm (by simp [hU]) (by simp [ht]),
    fun h => h.equiv e he hU ht⟩
lemma rate_equiv (v : Profile)
    (e : Y ≃ X) (he : M.Local L e)
    (hU : ∀ y, U y = T (e y)) (ht : ∀ y, t y = s (e y)) :
    rate v M U t = rate v L T s := by
  unfold rate Bid
  congr 1
  ext r
  refine and_congr_right fun _ => exists_congr fun n => and_congr_right fun _ =>
    Hit.equiv_iff (Equiv.piCongrRight fun _ => e) (fun _ _ _ h i => he _ (h i)) ?_ ?_
  · simp [hU]
  · simp [total, ht]
lemma hit_pow_mul (m n : ℕ) :
    Hit v (L.pow (m*n)) (tpow T (m*n)) (total s (m*n)) r ↔
    Hit v ((L.pow n).pow m) (tpow (tpow T n) m) (total (total s n) m) r := by
  refine Hit.equiv_iff ((finProdFinEquiv.symm.arrowCongr (.refl _)).trans
    (Equiv.curry ..)) (fun _ _ _ h i j => h _) (fun x => ?_) (fun x => ?_)
  · simpa only [Fintype.prod_prod_type] using!
      (finProdFinEquiv.prod_comp (fun i => T (x i))).symm
  · simpa only [Fintype.sum_prod_type] using!
      (finProdFinEquiv.sum_comp (fun i => s (x i))).symm
lemma Hit.repeat {n : ℕ} (h : Hit v (L.pow n) (tpow T n) (total s n) (r ^ n))
    {m : ℕ} (hm : n ∣ m) :
    Hit v (L.pow m) (tpow T m) (total s m) (r ^ m) := by
  obtain ⟨k,rfl⟩ := hm
  rw [mul_comm n, hit_pow_mul, pow_mul']
  exact h.pow k
open Filter Topology
lemma rate_limit (v : Profile) (L : Layout Plane X) (T s) :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 (rate v L T s)) ∧ ∀ n, Bid v L T s (a n) := by
  obtain ⟨a, -, ht, ha⟩ := exists_seq_tendsto_sSup (S := {r | Bid v L T s r})
    ⟨_,Bid.zero⟩ ⟨_,fun _ => Bid.le⟩
  exact ⟨a,ht,ha⟩
section Product
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
variable {D : ∀ i, Layout Plane (A i)} {V : ∀ i, A i → ℂ} {u : ∀ i, A i → ℝ}
lemma hit_transpose (n : ℕ) :
    Hit v ((Layout.pi D).pow n) (tpow (tpi V) n) (total (fun x => ∑ i, u i (x i)) n) r ↔
    Hit v (Layout.pi fun i => (D i).pow n) (tpi fun i => tpow (V i) n)
      (fun x => ∑ i, total (u i) n (x i)) r :=
  Hit.equiv_iff (Equiv.piComm _) (fun _ _ _ h i j => h j i)
   (fun _ => Finset.prod_comm) (fun _ => Finset.sum_comm)
lemma Bid.pi {b : I → ℝ} (h : ∀ i, Bid v (D i) (V i) (u i) (b i)) :
    Bid v (Layout.pi D) (tpi V) (fun x => ∑ i, u i (x i)) (∏ i, b i) := by
  choose n hn he using fun i => (h i).2
  refine ⟨Finset.prod_nonneg (fun i _ => (h i).1), ∏ i, n i,
    Finset.prod_pos (fun i _ => hn i), ?_⟩
  rw [hit_transpose, ← Finset.prod_pow]
  exact Hit.pi fun i => (he i).repeat (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
variable (v D V u)
lemma le_rate_pi :
    ∏ i, rate v (D i) (V i) (u i) ≤
    rate v (Layout.pi D) (tpi V) (fun x => ∑ i, u i (x i)) := by
  choose a ht ha using fun i => rate_limit v (D i) (V i) (u i)
  exact le_of_tendsto (tendsto_finsetProd _ (fun i _ => ht i))
    (Eventually.of_forall fun n => (Bid.pi fun i => ha i n).le)
end Product
lemma rate_pow (v : Profile) (L : Layout Plane X) (T s) (n : ℕ) :
    rate v (L.pow n) (tpow T n) (total s n) = rate v L T s ^ n := by
  apply le_antisymm
  · rcases eq_or_ne n 0 with rfl | hn
    · apply le_trans (rate_le_of_bound v _ _ _ (b := 0) (by simp [total]))
      simp [v.pow]
    refine rate_le fun r ⟨hr,m,hm,he⟩ => ?_
    let a := r ^ (n : ℝ)⁻¹
    have ha : a ^ n = r := Real.rpow_inv_natCast_pow hr hn
    rw [← ha]
    refine pow_le_pow_left₀ (Real.rpow_nonneg hr _) (Bid.le ?_) _
    refine ⟨Real.rpow_nonneg hr _, m*n, mul_pos hm (Nat.pos_of_ne_zero hn), ?_⟩
    rw [hit_pow_mul, pow_mul', ha]; exact he
  · simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      using! le_rate_pi v (fun _ : Fin n => L) (fun _ => T) (fun _ => s)
section Sum
variable {I : Type} [Fintype I] {B : Finset Plane}
lemma sum_words (hL : L.supp ⊆ B) (w : I → X → ℂ) (hr : 0 ≤ r)
    (h : ∀ n (f : Fin n → I),
      rate v (L.pow n) (Profile.word w f) (total s n) ≤ r ^ n) :
    rate v L (∑ i, w i) s ≤ r * 2 ^ (v.overhead B * bits I) := by
  cases isEmpty_or_nonempty I
  · rw [Finset.univ_eq_empty, Finset.sum_empty, rate_zero]; positivity
  refine rate_le fun a ⟨_,n,hn,M,c,hM,hc,he⟩ => ?_
  refine le_of_pow_le_pow_left₀ hn.ne' (by positivity) ?_
  rw [he, Profile.pow_words, Finset.sum_mul, mul_pow,
    ← Real.rpow_mul_natCast (by norm_num), mul_assoc]
  obtain ⟨f,hf⟩ := v.sum ((L.supp_pow n).trans hL) (fun f => Profile.word w f * M)
  apply le_trans (mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le)
  rw [mul_right_comm, bits_fun, Nat.card_fin, mul_comm (n : ℝ)]
  gcongr
  exact (mask_le_rate _ _ _ _ hM hc).trans (h n f)
lemma rate_le_ticket (hL : L.supp ⊆ B) (w : I → X → ℂ) (hr : 0 ≤ r)
    (hw : ∑ i, w i = T)
    (h : ∀ i, ∃ c, (∀ x, w i x ≠ 0 → s x ≤ c) ∧ v.ρ L (w i) * Real.exp c ≤ r) :
    rate v L T s ≤ r * 2 ^ (v.overhead B * bits I) := by
  rw [← hw]
  choose c hc hp using h
  apply sum_words hL w hr
  intro n f
  refine le_trans (rate_le_of_bound _ _ _ _ (b := ∑ j, c (f j)) ?_) ?_
  · intro x hx
    exact Finset.sum_le_sum fun j hj => hc _ _ (Finset.prod_ne_zero_iff.mp hx j hj)
  · rw [Profile.word, Layout.pow, v.prod, Real.exp_sum, ← Finset.prod_mul_distrib]
    simpa using Finset.prod_le_prod (s := Finset.univ)
      (fun _ _ => mul_nonneg (v.nonneg ..) (Real.exp_pos _).le)
      (fun j _ => hp (f j))
end Sum
end OAI.NumberTheory.Transcendence.PeriodRelations.Score
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PeriodRelations.Score.Sectors ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Score
open Tensor Tensor.Flat
open scoped Classical
variable {S X Y : Type}
public structure Keys (L : Layout S X) where
  site : L.supp
  idx : L.Leg site.1
public noncomputable instance [Finite X] (L : Layout S X) : Fintype (Keys L) := by
  haveI : Finite L.supp := L.finite_supp
  haveI : Finite (Keys L) := Finite.of_surjective
    (fun k : Σ a : L.supp, L.Leg a.1 => (⟨k.1,k.2⟩ : Keys L)) (fun k => ⟨⟨k.1,k.2⟩, rfl⟩)
  exact Fintype.ofFinite _
public abbrev Sector (L : Layout S X) (n : ℕ) := Keys L → Fin (n+1)
variable {n : ℕ}
public def sect (L : Layout S X) (x : Fin n → X) : Sector L n :=
  fun k => wordType (fun i => L.coord k.1.1 (x i)) k.2
variable {L : Layout S X}
lemma sect_at (k : Keys L) :
    (L.pow n).At k.1.1 (fun x => sect L x k) := by
  intro x y h
  unfold sect
  beta_reduce
  rw [show (fun i => L.coord k.1.1 (x i)) =
      (fun i => L.coord k.1.1 (y i)) from funext fun i => L.at_coord _ _ _ (h i)]
lemma sect_local :
    (L.pow n).Local (Layout.shared (fun k : Keys L => k.1.1) (Fin (n+1))) (sect L) :=
  Layout.local_pi fun k => (sect_at k).local_atom
variable [Finite X]
lemma IsScore.total_eq {s} (hs : IsScore L s) {x y : Fin n → X}
    (h : sect L x = sect L y) : total s n x = total s n y := by
  obtain ⟨c, f, hf, he⟩ := hs.factor L.finite_supp.toFinset (by simp)
  unfold total
  simp only [he, Finset.sum_add_distrib]
  congr 1
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  have happ : wordType (fun i => L.coord a (x i)) = wordType (fun i => L.coord a (y i)) :=
    funext fun σ => congrFun h ⟨⟨a,by simpa using ha⟩,σ⟩
  obtain ⟨e,hperm⟩ := perm_of_wordType_eq happ
  exact Fintype.sum_equiv e _ _ fun i => hf a _ _ ((L.coord_eq_iff ..).mp (hperm i).symm)
public def mask (K : Type) [Zero K] [One K] (q : Sector L n) (x : Fin n → X) : K :=
  if sect L x = q then 1 else 0
theorem mask_pure (K : Type) [CommMonoidWithZero K] (q : Sector L n) :
    (L.pow n).Pure (mask K q) :=
  Layout.pure_eq sect_local ((L.pow n).local_const _ q)
public def sample [Nonempty X] (q : Sector L n) : Fin n → X := Function.invFun (sect L) q
lemma total_mask [Nonempty X] {s} (hs : IsScore L s)
    {K : Type} [Zero K] [One K] {q : Sector L n} {x}
    (hx : mask K q x ≠ 0) : total s n x = total s n (sample q) := by
  have he : sect L x = q := by_contra fun h => hx (if_neg h)
  exact hs.total_eq (he.trans (Function.invFun_eq ⟨x,he⟩).symm)
section
variable {K : Type} [CommSemiring K]
theorem sum_mask (U : (Fin n → X) → K) :
    ∑ q : Sector L n, U * mask K q = U := by
  ext x
  simp [mask]
public def piece (q : Sector L n) (T : X → K) := tpow T n * mask K q
theorem sum_piece (L : Layout S X) (T : X → K) (n : ℕ) :
    ∑ q : Sector L n, piece q T = tpow T n := sum_mask _
lemma total_piece [Nonempty X] {s} (hs : IsScore L s)
    {q : Sector L n} {T : X → K} {x} (hx : piece q T x ≠ 0) :
    total s n x = total s n (sample q) :=
  total_mask hs (right_ne_zero_of_mul hx)
lemma piece_ne {q : Sector L n} {T : X → K} {x} (hx : piece q T x ≠ 0) (i : Fin n) :
    T (x i) ≠ 0 := by
  have h : tpow T n x ≠ 0 := left_ne_zero_of_mul hx
  intro e
  exact h (Finset.prod_eq_zero (Finset.mem_univ i) e)
end
variable [Nonempty X]
variable {v : Profile} {T : X → ℂ} {s : X → ℝ} {b : ℝ}
lemma piece_le_map (v : Profile) (hs : IsScore L s) (f : S → Plane)
    (q : Sector L n) (T : X → ℂ) :
    v.ρ ((L.map f).pow n) (piece q T) * Real.exp (total s n (sample q)) ≤
      rate v (L.map f) T s ^ n := by
  rw [← rate_pow]
  apply mask_le_rate
  · simpa only [Layout.pow, Layout.map_pi] using (mask_pure ℂ q).map f
  · exact fun _ hx => (total_mask hs hx).ge
lemma rate_le_of_tickets {A : Layout Plane X} (hb : 0 ≤ b) (I : Type) [Finite I]
    (h : ∀ n : ℕ, 0 < n → ∃ (J : Type) (_ : Fintype J) (w : J → (Fin n → X) → ℂ),
      bits J ≤ bits (I → Fin (n+1)) ∧ (∑ i, w i) = tpow T n ∧
      ∀ i, ∃ c, (∀ x, w i x ≠ 0 → total s n x ≤ c) ∧
        v.ρ (A.pow n) (w i) * Real.exp c ≤ b ^ n) :
    rate v A T s ≤ b := by
  let B := A.finite_supp.toFinset
  refine Profile.le_of_slow I hb (v.overhead_nn B) (fun n => ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero, pow_zero, one_mul]
    exact Real.one_le_rpow (by norm_num) (mul_nonneg (v.overhead_nn B) (bits_nonneg _))
  rw [← rate_pow]
  obtain ⟨J, _, w, hJ, hw, he⟩ := h n hn
  have hB : (A.pow n).supp ⊆ B := (A.supp_pow n).trans (by simp [B])
  refine (rate_le_ticket hB w (pow_nonneg hb n) hw he).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_left hJ (v.overhead_nn B))) (pow_nonneg hb n)
lemma rate_le_of_sector {A : Layout Plane X} (hs : IsScore L s)
    (hb : 0 ≤ b)
    (h : ∀ n, 0 < n → ∀ q : Sector L n,
      v.ρ (A.pow n) (piece q T) * Real.exp (total s n (sample q)) ≤ b ^ n) :
    rate v A T s ≤ b :=
  rate_le_of_tickets hb (Keys L) fun n hn =>
    ⟨Sector L n, inferInstance, fun q => piece q T, le_rfl, sum_piece ..,
     fun q => ⟨_, fun _ hx => (total_piece hs hx).le, h n hn q⟩⟩
theorem rate_le_iff_sector_map (hs : IsScore L s) (hb : 0 ≤ b) (f : S → Plane) :
    rate v (L.map f) T s ≤ b ↔
    ∀ n, 0 < n → ∀ q : Sector L n,
      v.ρ ((L.map f).pow n) (piece q T) * Real.exp (total s n (sample q)) ≤ b ^ n :=
  ⟨fun h n _ q => (piece_le_map v hs f q T).trans
    (pow_le_pow_left₀ (rate_nonneg ..) h n), rate_le_of_sector hs hb⟩
variable {A : Layout Plane X}
lemma piece_le (v : Profile) (hs : IsScore A s)
    (q : Sector A n) (T : X → ℂ) :
    v.ρ (A.pow n) (piece q T) * Real.exp (total s n (sample q)) ≤
      rate v A T s ^ n := by
  simpa using piece_le_map v hs id q T
theorem rate_le_iff_sector (hs : IsScore A s) (hb : 0 ≤ b) :
    rate v A T s ≤ b ↔ ∀ n, 0 < n → ∀ q : Sector A n,
      v.ρ (A.pow n) (piece q T) * Real.exp (total s n (sample q)) ≤ b ^ n := by
  simpa using rate_le_iff_sector_map (v := v) (T := T) hs hb id
theorem fee_le_iff_sector_map (hs : IsScore L s) (hT : T ≠ 0)
    (f : S → Plane) :
    fee v (L.map f) T s ≤ b ↔ ∀ n, 0 < n → ∀ q : Sector L n, piece q T ≠ 0 →
      Real.log (v.ρ ((L.map f).pow n) (piece q T)) + total s n (sample q) ≤ n * b := by
  rw [← Real.exp_le_exp, exp_fee _ _ _ hT, rate_le_iff_sector_map hs (Real.exp_pos _).le]
  refine forall_congr' fun n => forall_congr' fun _ => forall_congr' fun q => ?_
  by_cases h : piece q T = 0
  · rw [h, v.zero, zero_mul]
    exact iff_of_true (by positivity) (by simp)
  · have hp : 0 < v.ρ ((L.map f).pow n) (piece q T) :=
      zero_lt_one.trans_le (v.one_le _ h)
    rw [imp_iff_right h, ← Real.exp_nat_mul, ← Real.log_le_log_iff (by positivity)
      (Real.exp_pos _), Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
theorem fee_le_iff_sector (hs : IsScore A s) (hT : T ≠ 0) :
    fee v A T s ≤ b ↔ ∀ n, 0 < n → ∀ q : Sector A n, piece q T ≠ 0 →
      Real.log (v.ρ (A.pow n) (piece q T)) + total s n (sample q) ≤ n * b := by
  simpa using fee_le_iff_sector_map (v := v) (b := b) hs hT id
public def Conic (v : Profile) : Prop :=
  ∀ {S X : Type} [Finite X] [Nonempty X] (L : Layout S X) (T : X → ℂ)
  (p q : S → Plane) {a b : ℝ}, 0 ≤ a → 0 ≤ b →
    v.log (L.map fun i => a • p i + b • q i) T ≤
      a * v.log (L.map p) T + b * v.log (L.map q) T
lemma fee_plain (v : Profile) (A : Layout Plane X) (T : X → ℂ) :
    fee v A T 0 = Real.log (v.ρ A T) := by rw [fee, rate_plain]
@[simp] lemma fee_zero (v : Profile) (A : Layout Plane X) (s) : fee v A 0 s = 0 := by
  rw [fee, rate_zero, Real.log_zero]
omit [Finite X] [Nonempty X] in
lemma logρ_eq (v : Profile) (A : Layout Plane X) (T) :
    Real.log (v.ρ A T) = v.log A T * Real.log 2 :=
  (div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne').symm
theorem Conic.fee_joint (hv : Conic v) (hs : IsScore L s) {t} (ht : IsScore L t)
    (T : X → ℂ) (p q : S → Plane) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    fee v (L.map fun i => a • p i + b • q i) T (fun x => a * s x + b * t x) ≤
      a * fee v (L.map p) T s + b * fee v (L.map q) T t := by
  by_cases hz : T = 0
  · simp [hz]
  rw [fee_le_iff_sector_map ((hs.mul a).add (ht.mul b)) hz]
  intro n hn k hk
  have h1 := (fee_le_iff_sector_map (v := v) hs hz p).mp le_rfl n hn k hk
  have h2 := (fee_le_iff_sector_map (v := v) ht hz q).mp le_rfl n hn k hk
  have h3 := hv (L.pow n) (piece k T) p q ha hb
  simp only [Layout.pow, Layout.map_pi] at h3
  rw [logρ_eq] at h1 h2 ⊢
  unfold total at h1 h2 ⊢
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Layout.pow] at h1 h2 ⊢
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  linear_combination a * h1 + b * h2 + Real.log 2 * h3
lemma logρ_const (v : Profile) (L : Layout S X) (z : Plane) (T : X → ℂ) :
    Real.log (v.ρ (L.map fun _ => z) T) = 0 := by
  by_cases h : T = 0
  · rw [h, v.zero, Real.log_zero]
  have ha : (L.map fun _ => z).At z T := fun _ _ e =>
    congrArg T (L.separate fun i => e i rfl)
  rw [le_antisymm (v.le_one ha.pure) (v.one_le _ h), Real.log_one]
lemma Conic.fee_smul_le (hv : Conic v) (hs : IsScore L s)
    (T : X → ℂ) (p : S → Plane) {a : ℝ} (ha : 0 ≤ a) :
    fee v (L.map fun i => a • p i) T (fun x => a * s x) ≤
      a * fee v (L.map p) T s := by
  simpa using hv.fee_joint hs hs T p p ha (le_refl 0)
theorem Conic.fee_smul (hv : Conic v) (hs : IsScore L s)
    (T : X → ℂ) (p : S → Plane) {a : ℝ} (ha : 0 ≤ a) :
    fee v (L.map fun i => a • p i) T (fun x => a * s x) =
      a * fee v (L.map p) T s := by
  rcases ha.eq_or_lt with rfl | ha
  · simpa using! (fee_plain v (L.map fun _ => 0) T).trans (logρ_const ..)
  refine le_antisymm (hv.fee_smul_le hs T p ha.le) ((le_inv_mul_iff₀ ha).mp ?_)
  simpa [ha.ne'] using hv.fee_smul_le (hs.mul a) T (fun i => a • p i) (inv_nonneg.mpr ha.le)
theorem Conic.fee_translate (hv : Conic v) (hs : IsScore L s)
    (T : X → ℂ) (p : S → Plane) (z : Plane) :
    fee v (L.map fun i => p i + z) T s = fee v (L.map p) T s := by
  have h (q : S → Plane) (w : Plane) :
      fee v (L.map fun i => q i + w) T s ≤ fee v (L.map q) T s := by
    simpa [fee_plain, logρ_const] using
      hv.fee_joint hs (IsScore.zero L) T q (fun _ => w) zero_le_one zero_le_one
  refine le_antisymm (h p z) ?_
  simpa using h (fun i => p i + z) (-z)
theorem Conic.log_smul (hv : Conic v)
    (L : Layout S X) (T : X → ℂ) (p : S → Plane) {a : ℝ} (ha : 0 ≤ a) :
    v.log (L.map fun i => a • p i) T = a * v.log (L.map p) T := by
  have h := hv.fee_smul (IsScore.zero L) T p ha
  rw [show (fun x : X => a * (0 : X → ℝ) x) = 0 by ext; simp,
    fee_plain, fee_plain] at h
  unfold Profile.log Real.logb
  rw [h, mul_div_assoc]
theorem Conic.log_translate (hv : Conic v)
    (L : Layout S X) (T : X → ℂ) (p : S → Plane) (z : Plane) :
    v.log (L.map fun i => p i + z) T = v.log (L.map p) T := by
  have h := hv.fee_translate (IsScore.zero L) T p z
  rw [fee_plain, fee_plain] at h
  unfold Profile.log Real.logb
  rw [h]
end OAI.NumberTheory.Transcendence.PeriodRelations.Score
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Tropical.Object ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Tropical
variable {S S' S'' I X Y : Type}
public structure Raw (S : Type) where
  X : Type
  [finite : Finite X]
  lay : Layout S X
  val : X → ℂ
  ne_zero : val ≠ 0
public noncomputable instance _inst_1591_finite_1 : ∀ {S : Type} (self : OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw S), Finite.{1} self.X := @_root_.OAI.NumberTheory.Transcendence.Tensor.Tropical.Raw.finite
variable {r s t : Raw S}
namespace Raw
public abbrev of [Finite X] (L : Layout S X) (T : X → ℂ) (h : T ≠ 0) : Raw S := ⟨X, L, T, h⟩
lemma exists_ne (r : Raw S) : ∃ x, r.val x ≠ 0 := by
  by_contra! h
  exact r.ne_zero (funext h)
public instance (r : Raw S) : Nonempty r.X :=
  let ⟨x, _⟩ := r.exists_ne
  ⟨x⟩
public def Iso (r s : Raw S) : Prop :=
  ∃ e : r.X ≃ s.X, r.lay.Local s.lay e ∧ ∀ x, r.val x = s.val (e x)
lemma Iso.refl (r : Raw S) : Iso r r := ⟨Equiv.refl _, r.lay.local_id, fun _ => rfl⟩
lemma Iso.symm (h : Iso r s) : Iso s r :=
  let ⟨e, he, hv⟩ := h
  ⟨e.symm, he.symm, fun x => by rw [hv, e.apply_symm_apply]⟩
lemma Iso.trans (h : Iso r s) (g : Iso s t) : Iso r t :=
  let ⟨e, he, hv⟩ := h
  let ⟨f, hf, hw⟩ := g
  ⟨e.trans f, hf.comp he, fun x => (hv x).trans (hw _)⟩
public def isoSetoid (S : Type) : Setoid (Raw S) :=
  ⟨Iso, Iso.refl, Iso.symm, Iso.trans⟩
end Raw
public def Obj (S : Type) := Quotient (Raw.isoSetoid S)
public def Raw.obj (r : Raw S) : Obj S := Quotient.mk _ r
lemma Raw.obj_eq : r.obj = s.obj ↔ Raw.Iso r s :=
  ⟨Quotient.exact, @Quotient.sound _ (Raw.isoSetoid S) r s⟩
lemma Obj.induct {motive : Obj S → Prop} (o : Obj S) (mk : ∀ r, motive (Raw.obj r)) :
    motive o :=
  Quotient.inductionOn o mk
lemma Obj.exists_rep (o : Obj S) : ∃ r : Raw S, r.obj = o :=
  Quotient.mk_surjective o
public abbrev Raw.one (S : Type) : Raw S :=
  .of (.subsingle S Unit) (fun _ => 1) fun h => one_ne_zero (congrFun h ())
public abbrev Raw.prod (r s : Raw S) : Raw S :=
  .of (r.lay.prod s.lay) (tmul r.val s.val) fun h => by
    obtain ⟨x, hx⟩ := r.exists_ne
    obtain ⟨y, hy⟩ := s.exists_ne
    exact mul_ne_zero hx hy (congrFun h (x, y))
public instance : One (Obj S) := ⟨(Raw.one S).obj⟩
public instance : Mul (Obj S) where
  mul := Quotient.lift₂ (fun r s : Raw S => (r.prod s).obj) (by
    rintro r s r' s' ⟨e, he, hv⟩ ⟨f, hf, hw⟩
    exact Raw.obj_eq.mpr ⟨e.prodCongr f,
      fun i _ _ h => ⟨he i h.1, hf i h.2⟩,
      fun x => congrArg₂ (· * ·) (hv x.1) (hw x.2)⟩)
@[simp] lemma Raw.one_obj : (Raw.one S).obj = 1 := rfl
@[simp] lemma Raw.prod_obj (r s : Raw S) : (r.prod s).obj = r.obj * s.obj := rfl
public instance : CommMonoid (Obj S) where
  one_mul x := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    rw [← Raw.one_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact ⟨Equiv.uniqueProd r.X Unit, fun _ _ _ h => h.2, fun x => one_mul (r.val x.2)⟩
  mul_one x := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    rw [← Raw.one_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact ⟨Equiv.prodUnique r.X Unit, fun _ _ _ h => h.1, fun x => mul_one (r.val x.1)⟩
  mul_comm x y := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    rw [← Raw.prod_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact ⟨Equiv.prodComm r.X s.X, fun _ _ _ h => ⟨h.2, h.1⟩,
      fun x => mul_comm (r.val x.1) (s.val x.2)⟩
  mul_assoc x y z := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    obtain ⟨t, rfl⟩ := z.exists_rep
    simp only [← Raw.prod_obj, Raw.obj_eq]
    exact ⟨Equiv.prodAssoc r.X s.X t.X, fun _ _ _ h => ⟨h.1.1, h.1.2, h.2⟩,
      fun x => mul_assoc (r.val x.1.1) (s.val x.1.2) (t.val x.2)⟩
namespace Raw
public abbrev pi [Fintype I] (R : I → Raw S) : Raw S :=
  .of (.pi fun i => (R i).lay) (tpi fun i => (R i).val) fun h => by
    choose x hx using fun i => (R i).exists_ne
    have g : ∏ i, (R i).val (x i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)
    exact g (congrFun h x)
@[simp] lemma pi_obj [Fintype I] (R : I → Raw S) :
    (pi R).obj = ∏ i, (R i).obj := by
  classical
  induction hn : Fintype.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    rcases isEmpty_or_nonempty I with he | ⟨⟨i⟩⟩
    · rw [Fintype.prod_empty, ← one_obj, obj_eq]
      exact ⟨Equiv.ofUnique _ _, fun _ _ _ _ => trivial,
        fun x => Fintype.prod_empty (f := fun i => (R i).val (x i))⟩
    · let T (j : {j // j ≠ i}) := R j
      have ht : (pi T).obj = ∏ j : {j // j ≠ i}, (R j).obj :=
        ih _ (hn ▸ Fintype.card_subtype_lt (p := (· ≠ i)) (x := i) (not_not.mpr rfl)) T rfl
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, ← ht, ← prod_obj, obj_eq]
      exact ⟨Equiv.piSplitAt i (fun j => (R j).X), fun _ _ _ h => ⟨h i, fun _ => h _⟩,
        fun x => Fintype.prod_eq_mul_prod_subtype_ne (fun j => (R j).val (x j)) i⟩
public abbrev power (r : Raw S) (n : ℕ) := pi (fun _ : Fin n => r)
@[simp] lemma power_obj (r : Raw S) (n : ℕ) : (r.power n).obj = r.obj ^ n := by
  simp only [power, pi_obj, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
public abbrev map (f : S → S') (r : Raw S) : Raw S' :=
  .of (r.lay.map f) r.val r.ne_zero
lemma map_prod (f : S → S') (r s : Raw S) :
    map f (r.prod s) = (r.map f).prod (s.map f) :=
  congrArg (fun L => of L _ (r.prod s).ne_zero) (Layout.map_prod ..)
lemma map_one (f : S → S') : map f (one S) = one S' := by
  refine congrArg (fun L => of L _ (one S).ne_zero)
    (show (Layout.subsingle S Unit).map f = .subsingle S' Unit from ?_)
  apply Layout.ext; intro _ _ _; simp
lemma map_map (f : S → S') (g : S' → S'') (r : Raw S) :
    (r.map f).map g = r.map (g ∘ f) :=
  congrArg (fun L => of L _ r.ne_zero) (Layout.map_comp ..).symm
lemma map_id (r : Raw S) : r.map id = r :=
  congrArg (fun L => of L _ r.ne_zero) (Layout.map_id _)
lemma Iso.map (h : Iso r s) (f : S → S') : Iso (r.map f) (s.map f) :=
  let ⟨e, he, hv⟩ := h
  ⟨e, he.map f, hv⟩
end Raw
public def Obj.map (f : S → S') : Obj S →* Obj S' where
  toFun := Quotient.lift (fun r => (r.map f).obj)
    (fun _ _ h => Raw.obj_eq.mpr (Raw.Iso.map h f))
  map_one' := congrArg Raw.obj (Raw.map_one f)
  map_mul' x y := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    exact congrArg Raw.obj (Raw.map_prod f r s)
@[simp] lemma Raw.map_obj (f : S → S') (r : Raw S) :
    (r.map f).obj = Obj.map f r.obj := rfl
lemma Obj.map_map (f : S → S') (g : S' → S'') (x : Obj S) :
    map g (map f x) = map (g ∘ f) x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact congrArg Raw.obj (Raw.map_map f g r)
lemma Obj.map_id (x : Obj S) : map id x = x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact congrArg Raw.obj (Raw.map_id r)
public def B (k : ℕ) : ℝ := 2 ^ k
@[simp] lemma B_zero : B 0 = 1 := pow_zero _
lemma B_pos (k : ℕ) : 0 < B k := pow_pos (by norm_num) _
lemma B_nn (k : ℕ) : 0 ≤ B k := (B_pos k).le
lemma B_mono : Monotone B := fun _ _ h => pow_le_pow_right₀ (by norm_num) h
lemma one_le_B (k : ℕ) : 1 ≤ B k := B_zero ▸ B_mono (Nat.zero_le k)
lemma B_add (k l : ℕ) : B (k + l) = B k * B l := pow_add ..
lemma B_mul (k l : ℕ) : B (k * l) = B k ^ l := pow_mul ..
lemma B_inv_mono {k l} (h : k ≤ l) : (B l)⁻¹ ≤ (B k)⁻¹ :=
  inv_anti₀ (B_pos k) (B_mono h)
lemma exists_le_B (x : ℝ) : ∃ k, x ≤ B k :=
  (pow_unbounded_of_one_lt x (by norm_num : (1:ℝ) < 2)).imp (fun _ => le_of_lt)
lemma exists_forall_le_B {J : Type*} [Finite J] (f : J → ℝ) : ∃ k, ∀ j, f j ≤ B k := by
  obtain ⟨x, hx⟩ := (Set.finite_range f).bddAbove
  obtain ⟨k, hk⟩ := exists_le_B x
  exact ⟨k, fun j => le_trans (hx (Set.mem_range_self j)) hk⟩
public structure Raw.Bounded (r : Raw S) (k : ℕ) : Prop where
  card : Nat.card r.X ≤ 2 ^ k
  norm_le (x) : ‖r.val x‖ ≤ B k
  lower : ∃ x, (B k)⁻¹ ≤ ‖r.val x‖
variable {k l : ℕ}
namespace Raw
lemma Bounded.mono (h : r.Bounded k) (hkl : k ≤ l) : r.Bounded l where
  card := h.card.trans (Nat.pow_le_pow_right (by decide) hkl)
  norm_le x := (h.norm_le x).trans (B_mono hkl)
  lower := h.lower.imp fun _ hx => (B_inv_mono hkl).trans hx
lemma Bounded.iso (h : r.Bounded k) (e : r.Iso s) : s.Bounded k := by
  obtain ⟨f, _, hv⟩ := e
  refine ⟨by rw [← Nat.card_congr f]; exact h.card, fun y => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := f.surjective y
    rw [← hv]
    exact h.norm_le _
  · obtain ⟨x, hx⟩ := h.lower
    exact ⟨f x, by rw [← hv]; exact hx⟩
lemma exists_bounded (r : Raw S) : ∃ k, r.Bounded k := by
  obtain ⟨x, hx⟩ := r.exists_ne
  obtain ⟨m, hm⟩ := exists_le_B ‖r.val x‖⁻¹
  obtain ⟨n, hn⟩ := exists_forall_le_B (fun y => ‖r.val y‖)
  exact ⟨Nat.card r.X + m + n,
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega)),
    fun y => (hn y).trans (B_mono (by omega)),
    x, (B_inv_mono (show m ≤ _ by omega)).trans (by
      simpa using inv_anti₀ (inv_pos.mpr (norm_pos_iff.mpr hx)) hm)⟩
lemma bounded_one : (one S).Bounded 0 :=
  ⟨by change Nat.card Unit ≤ _; simp,
   fun _ => (norm_one.trans B_zero.symm).le,
   (), by change _ ≤ ‖(1:ℂ)‖; simp⟩
lemma Bounded.prod (h : r.Bounded k) (g : s.Bounded l) :
    (r.prod s).Bounded (k + l) where
  card := by
    change Nat.card (r.X × s.X) ≤ _
    rw [Nat.card_prod, pow_add]
    exact Nat.mul_le_mul h.card g.card
  norm_le x := by
    change ‖r.val x.1 * s.val x.2‖ ≤ _
    rw [norm_mul, B_add]
    exact mul_le_mul (h.norm_le _) (g.norm_le _) (norm_nonneg _) (B_nn _)
  lower := by
    obtain ⟨x, hx⟩ := h.lower
    obtain ⟨y, hy⟩ := g.lower
    refine ⟨(x, y), ?_⟩
    change _ ≤ ‖r.val x * s.val y‖
    rw [norm_mul, B_add, mul_inv]
    exact mul_le_mul hx hy (inv_nonneg.mpr (B_nn _)) (norm_nonneg _)
lemma Bounded.map (h : r.Bounded k) (f : S → S') : (r.map f).Bounded k :=
  ⟨h.card, h.norm_le, h.lower⟩
lemma lower_factor (h : r.Bounded k) (g : (r.prod s).Bounded l) :
    ∃ y, (B (k + l))⁻¹ ≤ ‖s.val y‖ := by
  obtain ⟨⟨x, y⟩, hg⟩ := g.lower
  change _ ≤ ‖r.val x * s.val y‖ at hg
  rw [norm_mul] at hg
  refine ⟨y, ?_⟩
  rw [B_add, mul_inv, inv_mul_le_iff₀ (B_pos _)]
  exact hg.trans (mul_le_mul_of_nonneg_right (h.norm_le _) (norm_nonneg _))
end Raw
variable {x y : Obj S}
namespace Obj
public def Bounded (x : Obj S) (k : ℕ) : Prop :=
  Quotient.lift (fun r : Raw S => r.Bounded k) (fun _ _ e => propext
    ⟨fun h => h.iso e, fun h => h.iso (Raw.Iso.symm e)⟩) x
@[simp] lemma bounded_obj : r.obj.Bounded k ↔ r.Bounded k := Iff.rfl
lemma Bounded.mono (h : x.Bounded k) (hkl : k ≤ l) : x.Bounded l := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact (bounded_obj.mp h).mono hkl
lemma exists_bounded (x : Obj S) : ∃ k, x.Bounded k := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact r.exists_bounded
lemma bounded_one : (1 : Obj S).Bounded 0 := Raw.bounded_one
lemma Bounded.mul (h : x.Bounded k) (g : y.Bounded l) : (x * y).Bounded (k + l) := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  obtain ⟨s, rfl⟩ := y.exists_rep
  exact (bounded_obj.mp h).prod (bounded_obj.mp g)
lemma Bounded.pow (h : x.Bounded k) (n : ℕ) : (x ^ n).Bounded (k * n) := by
  induction n with
  | zero => rw [pow_zero, mul_zero]; exact bounded_one
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul h
lemma bounded_prod {a : I → Obj S} {b : I → ℕ} (s : Finset I)
    (h : ∀ i, (a i).Bounded (b i)) :
    (∏ i ∈ s, a i).Bounded (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact bounded_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i).mul ih
lemma Bounded.map (h : x.Bounded k) (f : S → S') : (map f x).Bounded k := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact (bounded_obj.mp h).map f
end Obj
public inductive Mode
  | strict
  | mod
variable {m : Mode}
namespace Obj
public def Allowed (x : Obj S) (m : Mode) : Prop :=
  Quotient.lift (fun r : Raw S => m = .mod → ∀ i, r.val i = 0 ∨ r.val i = 1) (by
    rintro r s ⟨e, _, he⟩
    simp_rw [he]
    exact congrArg (fun P => m = .mod → P)
      (propext (e.surjective.forall (p := fun i => s.val i = 0 ∨ s.val i = 1)).symm)) x
lemma allowed_obj : r.obj.Allowed m ↔ (m = .mod → ∀ i, r.val i = 0 ∨ r.val i = 1) := Iff.rfl
@[simp] lemma allowed_strict (x : Obj S) : x.Allowed .strict := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  simp [allowed_obj]
lemma allowed_one : (1 : Obj S).Allowed m := by
  rw [← Raw.one_obj, allowed_obj]
  exact fun _ _ => .inr rfl
lemma Allowed.mul (h : x.Allowed m) (g : y.Allowed m) : (x * y).Allowed m := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  obtain ⟨s, rfl⟩ := y.exists_rep
  rw [← Raw.prod_obj, allowed_obj]
  rintro hm ⟨i, j⟩
  change r.val i * s.val j = _ ∨ r.val i * s.val j = _
  rcases allowed_obj.mp h hm i with h|h <;>
    rcases allowed_obj.mp g hm j with g|g <;> simp [h, g]
lemma Allowed.pow (h : x.Allowed m) (n : ℕ) : (x ^ n).Allowed m := by
  induction n with
  | zero => rw [pow_zero]; exact allowed_one
  | succ n ih => rw [pow_succ]; exact ih.mul h
lemma allowed_prod {a : I → Obj S} (s : Finset I)
    (h : ∀ i, (a i).Allowed m) : (∏ i ∈ s, a i).Allowed m := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact allowed_one
  | insert i s hi ih => rw [Finset.prod_insert hi]; exact (h i).mul ih
lemma Allowed.map (h : x.Allowed m) (f : S → S') : (map f x).Allowed m := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  rw [allowed_obj] at h; rw [← Raw.map_obj, allowed_obj]
  exact h
end Obj
open Classical
namespace Raw
public abbrev edge (a b : S) (X : Type) [Finite X] [Nonempty X] : Raw S :=
  .of (.wire a b X) (wire X ℂ) (by
    intro h
    have := congrFun h (Classical.arbitrary X, Classical.arbitrary X)
    simp [wire] at this)
variable (a b : S) [Finite X] [Nonempty X]
lemma edge_allowed : (edge a b X).obj.Allowed m := by
  rw [Obj.allowed_obj]
  intro _ x
  change wire X ℂ x = _ ∨ wire X ℂ x = _
  unfold wire
  split
  · exact .inr rfl
  · exact .inl rfl
lemma map_edge (f : S → S') : (edge a b X).map f = edge (f a) (f b) X := by
  refine congrArg (fun L => of L _ (edge a b X).ne_zero)
    (show (Layout.wire a b X).map f = .wire (f a) (f b) X from ?_)
  simp [Layout.wire]
lemma edge_equiv [Finite Y] [Nonempty Y] (e : X ≃ Y) :
    (edge a b X).obj = (edge a b Y).obj := by
  refine obj_eq.mpr ⟨e.prodCongr e,
    fun _ _ _ h => ⟨fun g => congrArg e (h.1 g), fun g => congrArg e (h.2 g)⟩, ?_⟩
  intro p
  change wire X ℂ p = wire Y ℂ (e p.1, e p.2)
  simp [wire]
lemma edge_pow (n : ℕ) :
    (edge a b X).obj ^ n = (edge a b (Fin n → X)).obj := by
  rw [← power_obj, obj_eq]
  refine ⟨Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => X) (fun _ => X),
    fun _ _ _ h => ⟨fun g => funext (fun i => (h i).1 g),
      fun g => funext (fun i => (h i).2 g)⟩, ?_⟩
  intro p
  change ∏ i, wire X ℂ (p i) = wire _ ℂ (fun i => (p i).1, fun i => (p i).2)
  simp [wire, Finset.prod_boole, funext_iff]
variable [Fintype S]
public abbrev star (a : S) (X : Type) [Finite X] [Nonempty X] :=
  pi (fun b => edge a b X)
lemma star_obj : (star a X).obj = ∏ b, (edge a b X).obj := pi_obj _
lemma star_allowed : (star a X).obj.Allowed m := by
  rw [star_obj]
  exact Obj.allowed_prod _ (fun _ => edge_allowed _ _)
lemma star_pow (n : ℕ) :
    (star a X).obj ^ n = (star a (Fin n → X)).obj := by
  simp_rw [star_obj, ← Finset.prod_pow, edge_pow]
end Raw
public def Realizes (r : Raw S) (L : Layout S X) (k : ℕ) (T : X → ℂ) : Prop :=
  ∃ F : r.X × X → ℂ, (r.lay.prod L).Pure F ∧
    (∀ p, ‖F p‖ ≤ B k) ∧ ∀ x, T x = ∑ᶠ i, r.val i * F (i, x)
lemma norm_total_le {J : Type*} [Fintype J] {f : J → ℂ} {a : ℝ}
    (hc : Nat.card J ≤ 2 ^ k) (ha : 0 ≤ a) (h : ∀ j, ‖f j‖ ≤ a) :
    ‖∑ j, f j‖ ≤ B k * a := by
  refine (norm_sum_le_of_le _ (fun j _ => h j)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card, B]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) ha
namespace Realizes
variable {L : Layout S X} {M : Layout S Y} {T : X → ℂ}
lemma iff_sum [Fintype r.X] : Realizes r L k T ↔
    ∃ F : r.X × X → ℂ, (r.lay.prod L).Pure F ∧
      (∀ p, ‖F p‖ ≤ B k) ∧ ∀ x, T x = ∑ i, r.val i * F (i, x) := by
  simp only [Realizes, finsum_eq_sum_of_fintype]
lemma congr (h : Realizes r L k T) {T'} (e : ∀ x, T x = T' x) :
    Realizes r L k T' := funext e ▸ h
lemma mono (h : Realizes r L k T) (hkl : k ≤ l) : Realizes r L l T :=
  let ⟨F, hp, hb, he⟩ := h
  ⟨F, hp, fun p => (hb p).trans (B_mono hkl), he⟩
lemma map (h : Realizes r L k T) (f : S → S') :
    Realizes (r.map f) (L.map f) k T :=
  let ⟨F, hp, hb, he⟩ := h
  ⟨F, Layout.map_prod .. ▸ hp.map f, hb, he⟩
lemma pull (h : Realizes r L k T) {f : Y → X} (hf : M.Local L f) :
    Realizes r M k (fun y => T (f y)) := by
  obtain ⟨F, hp, hb, he⟩ := h
  have a : (r.lay.prod M).Local (r.lay.prod L) (fun p => (p.1, f p.2)) :=
    fun i _ _ g => ⟨g.1, hf i g.2⟩
  exact ⟨_, hp.pull a, fun _ => hb _, fun _ => he _⟩
lemma source (h : Realizes r L k T) (e : r.obj = s.obj) : Realizes s L k T := by
  obtain ⟨F, hp, hb, he⟩ := h
  obtain ⟨f, hf, hv⟩ := Raw.obj_eq.mp e.symm
  have a : (s.lay.prod L).Local (r.lay.prod L) (fun p => (f p.1, p.2)) :=
    fun i _ _ g => ⟨hf i g.1, g.2⟩
  refine ⟨_, hp.pull a, fun _ => hb _, fun x => ?_⟩
  rw [he]
  exact (finsum_eq_of_bijective f f.bijective (fun i => by rw [hv])).symm
lemma local_mul {f : X → r.X} (hf : L.Local r.lay f)
    {g : X → ℂ} (hg : L.Pure g) (hb : ∀ x, ‖g x‖ ≤ B k) :
    Realizes r L k (fun x => r.val (f x) * g x) := by
  let := Fintype.ofFinite r.X
  let a := r.lay.local_snd L
  refine iff_sum.mpr ⟨_,
    (hg.pull a).mul (Layout.pure_eq (r.lay.local_fst L) (hf.comp a)), ?_, ?_⟩
  · intro p
    split
    · rw [mul_one]; exact hb _
    · rw [mul_zero, norm_zero]; exact B_nn _
  · intro x
    simp
lemma refl (r : Raw S) (k : ℕ) : Realizes r r.lay k r.val := by
  simpa using local_mul (r := r) (k := k) r.lay.local_id
    (r.lay.pure_const (1:ℂ)) (by intro; rw [norm_one]; exact one_le_B _)
lemma factor (h : r.Bounded k) (g : (r.prod s).Bounded l) :
    Realizes (r.prod s) r.lay (k + l) r.val := by
  obtain ⟨y, hy⟩ := Raw.lower_factor h g
  have hn := inv_pos.mpr (B_pos (k + l))
  have hne := norm_pos_iff.mp (hn.trans_le hy)
  have hf : r.lay.Local (r.prod s).lay (fun x => (x, y)) :=
    r.lay.local_id.prod (r.lay.local_const s.lay y)
  refine (local_mul hf (r.lay.pure_const (s.val y)⁻¹) ?_).congr (fun x => ?_)
  · intro x
    rw [norm_inv]
    simpa using inv_anti₀ hn hy
  · exact mul_inv_cancel_right₀ hne _
lemma of_dvd (h : r.Bounded k) (g : s.Bounded l) (d : r.obj ∣ s.obj) :
    Realizes s r.lay (k + l) r.val := by
  obtain ⟨x, e⟩ := d
  obtain ⟨t, rfl⟩ := x.exists_rep
  rw [← Raw.prod_obj] at e
  exact (factor h (g.iso (Raw.obj_eq.mp e))).source e.symm
lemma prod (h : Realizes r L k T) {U} (g : Realizes s M l U) :
    Realizes (r.prod s) (L.prod M) (k + l) (tmul T U) := by
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite s.X
  obtain ⟨F, hp, hb, he⟩ := iff_sum.mp h
  obtain ⟨G, gp, gb, ge⟩ := iff_sum.mp g
  let D := (r.lay.prod s.lay).prod (L.prod M)
  have a : D.Local (r.lay.prod L) (fun p => (p.1.1, p.2.1)) :=
    fun _ _ _ h => ⟨h.1.1, h.2.1⟩
  have b : D.Local (s.lay.prod M) (fun p => (p.1.2, p.2.2)) :=
    fun _ _ _ h => ⟨h.1.2, h.2.2⟩
  refine iff_sum.mpr ⟨_, (hp.pull a).mul (gp.pull b), ?_, ?_⟩
  · intro p
    rw [norm_mul, B_add]
    exact mul_le_mul (hb _) (gb _) (norm_nonneg _) (B_nn _)
  · intro p
    rw [tmul_apply, he, ge, Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => mul_mul_mul_comm (r.val i) _ (s.val j) _
lemma change_target (h : Realizes r s.lay k s.val) (e : s.obj = t.obj) :
    Realizes r t.lay k t.val :=
  let ⟨_, hf, hv⟩ := Raw.obj_eq.mp e.symm
  (h.pull hf).congr (fun _ => (hv _).symm)
lemma power (h : Realizes r s.lay k s.val) (n : ℕ) :
    Realizes (r.power n) (s.power n).lay (k * n) (s.power n).val := by
  induction n with
  | zero =>
    exact change_target (refl _ _) (by simp)
  | succ n ih =>
    rw [Nat.mul_succ]
    have g : Realizes _ ((s.power n).prod s).lay _ ((s.power n).prod s).val := ih.prod h
    exact change_target (g.source (by simp [pow_succ])) (by simp [pow_succ])
lemma exists_of_res [Finite X] (h : r.lay.Res r.val L T) : ∃ k, Realizes r L k T := by
  obtain ⟨F, hp, he⟩ := h
  obtain ⟨k, hk⟩ := exists_forall_le_B (fun p => ‖F p‖)
  exact ⟨k, F, hp, hk, he⟩
lemma post [Fintype X] (h : Realizes r L k T) {G : X × Y → ℂ}
    (gp : (L.prod M).Pure G) (gb : ∀ p, ‖G p‖ ≤ B l)
    {d : ℕ} (hc : Nat.card X ≤ 2 ^ d) :
    Realizes r M (d + (k + l)) (fun y => ∑ x, T x * G (x, y)) := by
  let := Fintype.ofFinite r.X
  obtain ⟨F, hp, hb, he⟩ := iff_sum.mp h
  let D := (r.lay.prod M).prod L
  have a : D.Local (r.lay.prod L) (fun p => (p.1.1, p.2)) :=
    fun _ _ _ h => ⟨h.1.1, h.2⟩
  have b : D.Local (L.prod M) (fun p => (p.2, p.1.2)) :=
    fun _ _ _ h => ⟨h.2, h.1.2⟩
  refine iff_sum.mpr ⟨_, ((hp.pull a).mul (gp.pull b)).contract, ?_, ?_⟩
  · intro p
    rw [B_add]
    refine norm_total_le hc (B_nn _) (fun x => ?_)
    rw [norm_mul, B_add]
    exact mul_le_mul (hb _) (gb _) (norm_nonneg _) (B_nn _)
  · intro y
    simp_rw [he, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
lemma mux [Fintype S] [Fintype r.X] [Fintype I] [Nonempty I] [DecidableEq X]
    (a : S) (f : I → r.X → X) (hf : ∀ i, r.lay.Local L (f i))
    (c : I → ℂ) (hc : ∀ i, ‖c i‖ ≤ B k) :
    Realizes (r.prod (Raw.star a I)) L k
      (fun x => ∑ i, ∑ u, if f i u = x then r.val u * c i else 0) := by
  let D : Layout S ((r.X × (S → I × I)) × X) := (r.lay.prod (Raw.star a I).lay).prod L
  let weight (g : S → I) : ℂ := if ∀ b, g b = g a then c (g a) else 0
  let w (l : S → I × I) := weight (fun b => (l b).1)
  have hw : D.At a (fun p => w p.1.2) :=
    fun _ _ h => congrArg weight (funext (fun b => (h.1.2 b).1 rfl))
  let gate (b : S) (p : ((r.X × (S → I × I)) × X)) : ℂ :=
    if L.coord b (f (p.1.2 b).2 p.1.1) = L.coord b p.2 then 1 else 0
  have hg (b : S) : D.At b (gate b) := by
    intro p q h
    dsimp only [gate]
    simp only [(h.1.2 b).2 rfl,
      (L.coord_eq_iff ..).mpr h.2,
      (L.coord_eq_iff ..).mpr (hf (q.1.2 b).2 b h.1.1)]
  let F (p : ((r.X × (S → I × I)) × X)) := w p.1.2 * ∏ b, gate b p
  refine iff_sum.mpr ⟨F, hw.pure.mul (Layout.pure_prod (fun b _ => (hg b).pure)), ?_, ?_⟩
  · intro p
    have hw : ‖w p.1.2‖ ≤ B k := by
      dsimp only [w, weight]
      split
      · exact hc _
      · rw [norm_zero]; exact B_nn _
    simp only [F, gate, Finset.prod_boole]
    split
    · rw [mul_one]; exact hw
    · rw [mul_zero, norm_zero]; exact B_nn _
  intro x
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  let d (i : I) (_ : S) := (i, i)
  refine Fintype.sum_of_injective d
    (fun _ _ h => congrArg Prod.fst (congrFun h a)) _ _ ?_ ?_
  · intro l hl
    change r.val u * (∏ b, wire I ℂ (l b)) * _ = 0
    by_cases he : ∀ b, (l b).1 = (l b).2
    · have hn : ¬ ∀ b, (l b).1 = (l a).1 := fun h =>
        hl ⟨(l a).1, funext fun b => Prod.ext (h b).symm ((h b).symm.trans (he b))⟩
      simp [F, w, weight, hn]
    · simp [wire, Finset.prod_boole, he]
  · intro i
    have eq : (∀ b, L.rel b (f i u) x) ↔ f i u = x :=
      ⟨L.separate, fun h => h ▸ fun _ => L.refl ..⟩
    change _ = r.val u * (∏ b, wire I ℂ (d i b)) * _
    simp [d, wire, F, w, weight, gate, Finset.prod_boole, eq]
lemma from_star [Fintype S] [Finite I] [Nonempty I]
    (a : S) (hc : Nat.card r.X ≤ Nat.card I) (h : ∀ x, ‖r.val x‖ ≤ B k) :
    Realizes (Raw.star a I) r.lay k r.val := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite r.X
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  obtain ⟨g, hg⟩ := e.injective.hasLeftInverse
  let c (i : I) := if e (g i) = i then r.val (g i) else 0
  have hb (i) : ‖c i‖ ≤ B k := by
    dsimp only [c]
    split
    · exact h _
    · rw [norm_zero]; exact B_nn _
  have hm := mux (L := r.lay) (r := Raw.one S) a
    (fun i _ => g i) (fun _ => Layout.local_const _ _ _) c hb
  refine (hm.source (by simp)).congr ?_
  intro x
  change ∑ i, ∑ _ : Unit, (if g i = x then 1 * c i else 0) = _
  simp only [Fintype.sum_unique, one_mul]
  rw [Finset.sum_eq_single_of_mem (e x) (Finset.mem_univ _)]
  · simp [c, hg x]
  · intro i _ hne
    split
    · rename_i hi; simp [c, hi, Ne.symm hne]
    · rfl
end Realizes
end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Tropical.Separation ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Tropical
variable {A : Type*} [CommMonoid A] [SemilatticeSup A]
public class SupDistrib (A : Type*) [CommMonoid A] [SemilatticeSup A] : Prop where
  sup_mul (a b c : A) : (a ⊔ b) * c = a * c ⊔ b * c
lemma SupDistrib.mul_sup [SupDistrib A] (a b c : A) : a * (b ⊔ c) = a * b ⊔ a * c := by
  rw [mul_comm, SupDistrib.sup_mul, mul_comm b, mul_comm c]
public structure Compatible (R : A → A → Prop) : Prop where
  of_le {x y} : x ≤ y → R x y
  trans {x y z} : R x y → R y z → R x z
  mul_right {x y} (z) : R x y → R (x * z) (y * z)
  sup_le {x y z} : R x z → R y z → R (x ⊔ y) z
  one_le (x) : R 1 x
public structure IsPrice (R : A → A → Prop) (v : A → ℝ) : Prop where
  mono {x y} : R x y → v x ≤ v y
  mul (x y) : v (x * y) = v x + v y
  sup (x y) : v (x ⊔ y) = max (v x) (v y)
public def IsPowerUnit (R : A → A → Prop) (u : A) : Prop :=
  ∀ x, ∃ n : ℕ, R x (u ^ n)
public def catalytic (R : A → A → Prop) (x y : A) : Prop :=
  ∃ c, R (x * c) (y * c)
variable {R : A → A → Prop} {u x y z a b : A}
namespace Compatible
variable (hR : Compatible R)
include hR
lemma refl (x) : R x x := hR.of_le le_rfl
lemma mul_left (z) (h : R x y) : R (z * x) (z * y) := by
  rw [mul_comm z, mul_comm z]
  exact hR.mul_right _ h
lemma mul (h : R x a) (g : R y b) : R (x * y) (a * b) :=
  hR.trans (hR.mul_right _ h) (hR.mul_left _ g)
lemma sup (h : R x a) (g : R y b) : R (x ⊔ y) (a ⊔ b) :=
  hR.sup_le (hR.trans h (hR.of_le le_sup_left)) (hR.trans g (hR.of_le le_sup_right))
lemma le_mul_right (x y) : R x (x * y) := by
  simpa only [mul_one] using hR.mul_left x (hR.one_le y)
lemma pow (n : ℕ) (h : R x y) : R (x ^ n) (y ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact hR.refl _
  | succ n ih => rw [pow_succ, pow_succ]; exact hR.mul ih h
lemma pow_mono (x) {m n : ℕ} (h : m ≤ n) : R (x ^ m) (x ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  exact hR.le_mul_right _ _
lemma prod {ι : Type*} {s : Finset ι} {f g : ι → A} (h : ∀ i ∈ s, R (f i) (g i)) :
    R (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact hR.refl _
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact hR.mul (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
lemma reuse {c} (h : R (x * c) (y * c)) (n : ℕ) : R (x ^ n * c) (y ^ n * c) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact hR.refl _
  | succ n ih =>
    rw [pow_succ', pow_succ, mul_assoc, mul_assoc]
    refine hR.trans (hR.mul_left _ ih) ?_
    rw [mul_left_comm]
    exact hR.mul_left _ h
lemma powers_of_catalytic (hu : IsPowerUnit R u) (h : catalytic R x y) :
    ∃ k : ℕ, ∀ n : ℕ, R (x ^ n) (y ^ n * u ^ k) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨k, hk⟩ := hu c
  exact ⟨k, fun n => hR.trans (hR.le_mul_right _ _) (hR.trans (hR.reuse hc n) (hR.mul_left _ hk))⟩
end Compatible
namespace IsPrice
variable {v : A → ℝ} (hv : IsPrice R v)
include hv
lemma one : v 1 = 0 := by
  simpa using (hv.mul 1 1).symm
lemma nonneg (hR : Compatible R) (x) : 0 ≤ v x :=
  hv.one ▸ hv.mono (hR.one_le x)
lemma pow (x) (n : ℕ) : v (x ^ n) = n * v x := by
  induction n with
  | zero => simp [hv.one]
  | succ n ih => rw [pow_succ, hv.mul, ih, Nat.cast_succ, add_mul, one_mul]
lemma prod {ι : Type*} (s : Finset ι) (f : ι → A) :
    v (∏ i ∈ s, f i) = ∑ i ∈ s, v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hv.one]
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, hv.mul, ih]
lemma weaken {S : A → A → Prop} (h : S ≤ R) : IsPrice S v :=
  ⟨fun g => hv.mono (h _ _ g), hv.mul, hv.sup⟩
lemma scale {c : ℝ} (hc : 0 ≤ c) : IsPrice R (fun x => c * v x) where
  mono h := mul_le_mul_of_nonneg_left (hv.mono h) hc
  mul x y := by rw [hv.mul, mul_add]
  sup x y := by rw [hv.sup, mul_max_of_nonneg _ _ hc]
end IsPrice
lemma isPrice_zero : IsPrice R (fun _ => 0) where
  mono _ := le_rfl
  mul _ _ := (add_zero _).symm
  sup _ _ := (max_self _).symm
lemma isClosed_price (R : A → A → Prop) : IsClosed {v | IsPrice R v} := by
  refine isClosed_of_closure_subset fun v hv => ?_
  have c (x : A) : Continuous (fun v : A → ℝ => v x) := continuous_apply x
  constructor
  · intro x y h
    exact closure_minimal (fun _ hw => IsPrice.mono hw h) (isClosed_le (c x) (c y)) hv
  · intro x y
    exact closure_minimal (fun _ hw => IsPrice.mul hw x y)
      (isClosed_eq (c (x * y)) ((c x).add (c y))) hv
  · intro x y
    exact closure_minimal (fun _ hw => IsPrice.sup hw x y)
      (isClosed_eq (c (x ⊔ y)) ((c x).max (c y))) hv
lemma Compatible.isCompact_price (hR : Compatible R) (hu : IsPowerUnit R u) (B : ℝ) :
    IsCompact {v | IsPrice R v ∧ v u ≤ B} := by
  choose n hn using hu
  have h : IsCompact {v : A → ℝ | ∀ x, v x ∈ Set.Icc 0 (n x * B)} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  refine h.of_isClosed_subset ?_ ?_
  · exact (isClosed_price R).inter (isClosed_le (continuous_apply _) continuous_const)
  rintro v ⟨hv, hB⟩ x
  refine ⟨hv.nonneg hR x, (hv.mono (hn x)).trans ?_⟩
  rw [hv.pow]
  exact mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)
public structure CancelOrder (R : A → A → Prop) : Prop extends Compatible R where
  cancel {x y c : A} : R (x * c) (y * c) → R x y
public structure TotalOrder (R : A → A → Prop) : Prop extends CancelOrder R where
  total (x y : A) : R x y ∨ R y x
omit [SemilatticeSup A] in
lemma le_catalytic : R ≤ catalytic R :=
  fun _ _ h => ⟨1, by simpa⟩
lemma Compatible.catalytic_cancelOrder [SupDistrib A] (hR : Compatible R) :
    CancelOrder (catalytic R) where
  of_le h := le_catalytic _ _ (hR.of_le h)
  one_le x := le_catalytic _ _ (hR.one_le x)
  mul_right z := by
    rintro ⟨c, hc⟩
    exact ⟨c, by rw [mul_right_comm, mul_right_comm _ z c]; exact hR.mul_right z hc⟩
  cancel := by
    rintro x y c ⟨d, hd⟩
    exact ⟨c * d, by simpa only [mul_assoc] using hd⟩
  trans := by
    rintro x y z ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c * d, ?_⟩
    rw [← mul_assoc]
    refine hR.trans (hR.mul_right d hc) ?_
    rw [mul_right_comm, mul_comm c d, ← mul_assoc z]
    exact hR.mul_right c hd
  sup_le := by
    rintro x y z ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c * d, ?_⟩
    rw [SupDistrib.sup_mul]
    apply hR.sup_le
    · rw [← mul_assoc, ← mul_assoc]; exact hR.mul_right d hc
    · rw [mul_comm c d, ← mul_assoc, ← mul_assoc]; exact hR.mul_right c hd
public def impose (R : A → A → Prop) (a b x y : A) : Prop :=
  ∃ n : ℕ, R (x * b ^ n) (y * (a ⊔ b) ^ n)
lemma le_impose : R ≤ impose R a b :=
  fun _ _ h => ⟨0, by simpa⟩
lemma Compatible.impose_self (hR : Compatible R) (a b) : impose R a b a b := by
  refine ⟨1, ?_⟩
  rw [pow_one, pow_one, mul_comm]
  exact hR.mul_left _ (hR.of_le le_sup_left)
lemma Compatible.expand_impose (hR : Compatible R) {n : ℕ}
    (h : R (x * b ^ n) (y * (a ⊔ b) ^ n)) (m : ℕ) :
    R (x * b ^ (n + m)) (y * (a ⊔ b) ^ (n + m)) := by
  rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc]
  exact hR.mul h (hR.pow _ (hR.of_le le_sup_right))
section Impose
variable [SupDistrib A]
lemma CancelOrder.imposed (hR : CancelOrder R) (a b) : CancelOrder (impose R a b) where
  of_le h := le_impose _ _ (hR.of_le h)
  one_le x := le_impose _ _ (hR.one_le x)
  cancel := by
    rintro x y c ⟨n, hn⟩
    rw [mul_right_comm, mul_right_comm _ c] at hn
    exact ⟨n, hR.cancel hn⟩
  mul_right z := by
    rintro ⟨n, hn⟩
    exact ⟨n, by rw [mul_right_comm, mul_right_comm _ z]; exact hR.mul_right z hn⟩
  trans := by
    rintro x y z ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rw [pow_add, ← mul_assoc]
    refine hR.trans (hR.mul_right _ hn) ?_
    rw [mul_right_comm, add_comm, pow_add, ← mul_assoc z]
    exact hR.mul_right _ hm
  sup_le := by
    rintro x y z ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rw [SupDistrib.sup_mul]
    refine hR.sup_le (hR.expand_impose hn _) ?_
    rw [add_comm]
    exact hR.expand_impose hm _
lemma Compatible.sup_pow_le (hR : Compatible R) {k : ℕ}
    (h : ∀ i j : ℕ, i + j = k → R (x * a ^ i * b ^ j) z) :
    R (x * (a ⊔ b) ^ k) z := by
  induction k generalizing x with
  | zero => simpa using h 0 0 rfl
  | succ k ih =>
    rw [pow_succ', ← mul_assoc, SupDistrib.mul_sup, SupDistrib.sup_mul]
    apply hR.sup_le
    · refine ih fun i j hij => ?_
      rw [mul_assoc x, ← pow_succ']
      exact h _ _ (by omega)
    · refine ih fun i j hij => ?_
      rw [mul_right_comm x, mul_assoc _ b, ← pow_succ']
      exact h _ _ (by omega)
lemma CancelOrder.of_both (hR : CancelOrder R)
    (h : impose R a b x y) (g : impose R b a x y) : R x y := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := g
  refine hR.cancel (c := (a ⊔ b) ^ (n + m)) ?_
  refine hR.sup_pow_le fun i j hij => ?_
  by_cases hj : n ≤ j
  · rw [mul_right_comm, ← hij, add_comm, pow_add, ← mul_assoc y]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact hR.mul (hR.expand_impose hn k) (hR.pow _ (hR.of_le le_sup_left))
  · rw [sup_comm, ← hij, pow_add, ← mul_assoc y]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ i by omega)
    exact hR.mul (hR.expand_impose hm k) (hR.pow _ (hR.of_le le_sup_left))
end Impose
public def BadDirected (bad : A → A → Prop) : Prop :=
  ∀ ⦃x y a b⦄, bad x y → bad a b → ∃ p q, bad p q ∧
    ∀ S, Compatible S → (S x y ∨ S a b) → S p q
lemma CancelOrder.directedUnion {c : Set (A → A → Prop)}
    (hs : ∀ s ∈ c, CancelOrder s) (hne : c.Nonempty) (hd : DirectedOn (· ≤ ·) c) :
    CancelOrder (fun x y => ∃ s ∈ c, s x y) where
  of_le h :=
    let ⟨s, hsc⟩ := hne
    ⟨s, hsc, (hs s hsc).of_le h⟩
  one_le x :=
    let ⟨s, hsc⟩ := hne
    ⟨s, hsc, (hs s hsc).one_le x⟩
  cancel := by
    rintro x y z ⟨s, hsc, h⟩
    exact ⟨s, hsc, (hs s hsc).cancel h⟩
  mul_right z := by
    rintro ⟨s, hsc, h⟩
    exact ⟨s, hsc, (hs s hsc).mul_right z h⟩
  trans := by
    rintro x y z ⟨s, hsc, h⟩ ⟨t, htc, g⟩
    obtain ⟨r, hrc, hsr, htr⟩ := hd s hsc t htc
    exact ⟨r, hrc, (hs r hrc).trans (hsr _ _ h) (htr _ _ g)⟩
  sup_le := by
    rintro x y z ⟨s, hsc, h⟩ ⟨t, htc, g⟩
    obtain ⟨r, hrc, hsr, htr⟩ := hd s hsc t htc
    exact ⟨r, hrc, (hs r hrc).sup_le (hsr _ _ h) (htr _ _ g)⟩
lemma Compatible.exists_total [SupDistrib A] (hR : Compatible R)
    {bad : A → A → Prop} (hd : BadDirected bad)
    (ha : ∀ x y, bad x y → ¬ catalytic R x y) :
    ∃ S, TotalOrder S ∧ R ≤ S ∧ ∀ x y, bad x y → ¬ S x y := by
  let good := {S | CancelOrder S ∧ ∀ x y, bad x y → ¬ S x y}
  obtain ⟨S, hRS, ⟨hS, hs⟩, hmax⟩ := zorn_le_nonempty₀ good (by
    intro c hc hchain t ht
    refine ⟨_, ⟨CancelOrder.directedUnion (fun s h => (hc h).1) ⟨t, ht⟩ hchain.directedOn,
      ?_⟩, fun s h _ _ p => ⟨s, h, p⟩⟩
    rintro x y h ⟨s, hsc, g⟩
    exact (hc hsc).2 _ _ h g) (catalytic R) ⟨hR.catalytic_cancelOrder, ha⟩
  have violation (a b) (hn : ¬ S a b) : ∃ x y, bad x y ∧ impose S a b x y := by
    by_contra! h
    exact hn (hmax ⟨hS.imposed a b, h⟩ le_impose _ _ (hS.impose_self a b))
  refine ⟨S, ⟨hS, fun a b => ?_⟩, le_catalytic.trans hRS, hs⟩
  by_contra! h
  obtain ⟨_, _, p, f⟩ := violation _ _ h.1
  obtain ⟨_, _, q, g⟩ := violation _ _ h.2
  obtain ⟨x, y, r, hu⟩ := hd p q
  refine hs _ _ r (hS.of_both (a := a) (b := b) ?_ ?_)
  · exact hu _ (hS.imposed a b).toCompatible (.inl f)
  · exact hu _ (hS.imposed b a).toCompatible (.inr g)
lemma le_of_amortized {x y : ℝ} (c : ℝ)
    (h : ∀ n : ℕ, 0 < n → n * x ≤ n * y + c) : x ≤ y := by
  by_contra! hy
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (c / (x - y)))
  have hpos : 0 < n := by exact_mod_cast (le_max_left _ _).trans_lt hn
  have hlt : c < n * (x - y) :=
    (div_lt_iff₀ (sub_pos.mpr hy)).mp ((le_max_right _ _).trans_lt hn)
  rw [mul_sub] at hlt
  exact (not_le.mpr (lt_sub_iff_add_lt'.mp hlt)) (h n hpos)
omit [SemilatticeSup A] in
lemma IsPowerUnit.mono {S} (hu : IsPowerUnit R u) (h : R ≤ S) : IsPowerUnit S u :=
  fun x =>
    let ⟨n, hn⟩ := hu x
    ⟨n, h _ _ hn⟩
namespace TotalOrder
variable (hR : TotalOrder R) (hu : IsPowerUnit R u) (hn : ¬ R u 1)
include hR
lemma bracket (hu : IsPowerUnit R u) (x) :
    ∃ m : ℕ, R (u ^ m) x ∧ R x (u ^ (m + 1)) := by
  obtain ⟨k, hk⟩ := hu x
  induction k with
  | zero =>
    exact ⟨0, by rw [pow_zero]; exact hR.one_le _, hR.trans hk (hR.pow_mono _ (Nat.zero_le _))⟩
  | succ k ih =>
    rcases hR.total x (u ^ k) with h | h
    · exact ih h
    · exact ⟨k, h, hk⟩
include hn
lemma pow_reflect {m n : ℕ} (h : R (u ^ m) (u ^ n)) : m ≤ n := by
  by_contra! hnm
  have g := hR.trans (hR.pow_mono _ (show n + 1 ≤ m from hnm)) h
  refine hn (hR.cancel (c := u ^ n) ?_)
  rw [one_mul, ← pow_succ']
  exact g
include hu
lemma slope (x) : ∃ p : ℝ, ∀ n : ℕ, 0 < n → ∀ m : ℕ,
    (R (u ^ m) (x ^ n) → m ≤ n * p) ∧ (R (x ^ n) (u ^ m) → n * p ≤ m) := by
  let s := {a : ℝ | ∃ n : ℕ, 0 < n ∧ ∃ m : ℕ, R (u ^ m) (x ^ n) ∧ a = m / (n:ℝ)}
  have upper {n m : ℕ} (hn' : 0 < n) (h : R (x ^ n) (u ^ m)) : (m / (n:ℝ)) ∈ upperBounds s := by
    rintro _ ⟨k, hk, i, g, rfl⟩
    refine (div_le_div_iff₀ (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hn')).mpr ?_
    norm_cast
    apply hR.pow_reflect hn
    rw [pow_mul, pow_mul]
    refine hR.trans (hR.pow n g) ?_
    rw [← pow_mul, mul_comm k, pow_mul]
    exact hR.pow k h
  obtain ⟨i, hlo, hhi⟩ := hR.bracket hu (x ^ 1)
  have hs : s.Nonempty := ⟨_, 1, Nat.one_pos, i, hlo, rfl⟩
  have hb : BddAbove s := ⟨_, upper Nat.one_pos hhi⟩
  refine ⟨sSup s, fun n hpos m => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact (div_le_iff₀' (Nat.cast_pos.mpr hpos)).mp (le_csSup hb ⟨n, hpos, m, h, rfl⟩)
  · exact (le_div_iff₀' (Nat.cast_pos.mpr hpos)).mp (csSup_le hs (upper hpos h))
lemma normalize : ∃ v, IsPrice R v ∧ v u = 1 := by
  choose v hv using hR.slope hu hn
  have mono {x y} (h : R x y) : v x ≤ v y := by
    refine le_of_amortized 1 fun n hpos => ?_
    obtain ⟨m, hl, hr⟩ := hR.bracket hu (x ^ n)
    refine ((hv x n hpos _).2 hr).trans ?_
    rw [Nat.cast_succ]
    exact add_le_add_left ((hv y n hpos m).1 (hR.trans hl (hR.pow n h))) _
  refine ⟨v, ⟨mono, ?_, ?_⟩, ?_⟩
  · intro x y
    apply le_antisymm
    all_goals
      refine le_of_amortized (1 + 1) fun n hp => ?_
      obtain ⟨i, hil, hir⟩ := hR.bracket hu (x ^ n)
      obtain ⟨j, hjl, hjr⟩ := hR.bracket hu (y ^ n)
      rw [mul_add]
    · refine ((hv (x * y) n hp ((i + 1) + (j + 1))).2 ?_).trans ?_
      · rw [mul_pow, pow_add]; exact hR.mul hir hjr
      · rw [add_add_add_comm i, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_one]
        exact add_le_add_left (add_le_add ((hv x n hp i).1 hil) ((hv y n hp j).1 hjl)) _
    · refine (add_le_add ((hv x n hp _).2 hir) ((hv y n hp _).2 hjr)).trans ?_
      rw [Nat.cast_succ, Nat.cast_succ, add_add_add_comm, ← Nat.cast_add]
      refine add_le_add_left ((hv (x * y) n hp _).1 ?_) _
      rw [pow_add, mul_pow]
      exact hR.mul hil hjl
  · intro x y
    refine le_antisymm ?_
      (max_le (mono (hR.of_le le_sup_left)) (mono (hR.of_le le_sup_right)))
    rcases hR.total x y with h|h
    · exact le_max_of_le_right (mono (hR.sup_le h (hR.refl _)))
    · exact le_max_of_le_left (mono (hR.sup_le (hR.refl _) h))
  · obtain ⟨l, r⟩ := hv u 1 Nat.one_pos 1
    simpa using le_antisymm (r (hR.refl _)) (l (hR.refl _))
end TotalOrder
lemma Compatible.weak_separate [SupDistrib A] (hR : Compatible R) (hu : IsPowerUnit R u)
    (h : ¬ catalytic R x y) : ∃ v, IsPrice R v ∧ v u = 1 ∧ v y ≤ v x := by
  let bad a b := a = x ∧ b = y
  have hd : BadDirected bad := by
    rintro a b c d ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    exact ⟨_, _, ⟨rfl, rfl⟩, fun _ _ => or_self_iff.mp⟩
  obtain ⟨S, hs, hRS, hbad⟩ := hR.exists_total hd (by rintro _ _ ⟨rfl, rfl⟩; exact h)
  have hn := hbad x y ⟨rfl, rfl⟩
  have hns : ¬ S u 1 := by
    intro he
    obtain ⟨m, hm⟩ := hu x
    have g := hs.pow m he
    rw [one_pow] at g
    exact hn (hs.trans (hRS _ _ hm) (hs.trans g (hs.one_le _)))
  obtain ⟨v, hv, hvu⟩ := hs.normalize (hu.mono hRS) hns
  exact ⟨v, hv.weaken hRS, hvu, hv.mono ((hs.total x y).resolve_left hn)⟩
lemma Compatible.catalytic_comparison [SupDistrib A] (hR : Compatible R) (hu : IsPowerUnit R u)
    (h : ∀ v, IsPrice R v → v x ≤ v y) (m : ℕ) : catalytic R (x ^ m) (y ^ m * u) := by
  by_contra hn
  obtain ⟨v, hv, hvu, hle⟩ := hR.weak_separate hu hn
  rw [hv.mul, hvu, hv.pow, hv.pow] at hle
  exact not_lt_of_ge hle (lt_add_of_le_of_pos
    (mul_le_mul_of_nonneg_left (h v hv) (Nat.cast_nonneg _)) zero_lt_one)
theorem Compatible.iterates [SupDistrib A] (hR : Compatible R) (hu : IsPowerUnit R u)
    (h : ∀ v, IsPrice R v → v x ≤ v y) (m : ℕ) :
    ∃ j : ℕ, 0 < j ∧ R (x ^ (m * j)) (y ^ (m * j) * u ^ j) := by
  obtain ⟨k, hk⟩ := hR.powers_of_catalytic hu (hR.catalytic_comparison hu h (m * 2))
  have hi := hk (k + 1)
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc m, mul_assoc, ← pow_add] at hi
  exact ⟨2 * (k + 1), by omega, hR.trans hi (hR.mul_left _ (hR.pow_mono _ (by omega)))⟩
public structure Constraints (L U : A → ℝ → Prop) : Prop where
  one : L 1 0
  upper {x : A} {p} : L x p → U x p
  mul {x y : A} {p q} : L x p → L y q → L (x * y) (p + q)
  mul_upper {x y : A} {p q} : U x p → U y q → U (x * y) (p + q)
  sup {x y : A} {p q} : U x p → U y q → U (x ⊔ y) (max p q)
public def Consistent (R : A → A → Prop) (L U : A → ℝ → Prop) : Prop :=
  ∀ ⦃x y p q⦄, L x p → U y q → R x y → p ≤ q
variable {L U : A → ℝ → Prop} {c p : ℝ}
lemma Constraints.pow (hC : Constraints L U) (h : L x p) (n : ℕ) : L (x ^ n) (n * p) := by
  induction n with
  | zero => simpa using hC.one
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact hC.mul ih h
lemma Constraints.pow_upper (hC : Constraints L U) (h : U x p) (n : ℕ) : U (x ^ n) (n * p) := by
  induction n with
  | zero => simpa using (hC.upper hC.one)
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact hC.mul_upper ih h
lemma Compatible.total_consistent [SupDistrib A] (hR : Compatible R)
    (hu : IsPowerUnit R u) (hc : U u c) (hC : Constraints L U) (h : Consistent R L U) :
    ∃ S, TotalOrder S ∧ R ≤ S ∧ Consistent S L U := by
  let bad x y := ∃ p q, L x p ∧ U y q ∧ q < p
  have hd : BadDirected bad := by
    rintro x y a b ⟨p, q, hx, hy, hqp⟩ ⟨r, s, ha, hb, hsr⟩
    refine ⟨x * a, y * a ⊔ x * b, ⟨_, _, hC.mul hx ha, hC.sup (hC.mul_upper hy (hC.upper ha))
      (hC.mul_upper (hC.upper hx) hb), max_lt (by gcongr) (by gcongr)⟩, ?_⟩
    rintro S hs (g|g)
    · exact hs.trans (hs.mul_right _ g) (hs.of_le le_sup_left)
    · exact hs.trans (hs.mul_left _ g) (hs.of_le le_sup_right)
  have hn : ∀ x y, bad x y → ¬ catalytic R x y := by
    rintro x y ⟨p, q, hx, hy, hqp⟩ hxy
    obtain ⟨k, hk⟩ := hR.powers_of_catalytic hu hxy
    refine not_le_of_gt hqp (le_of_amortized (k * c) fun n _ => ?_)
    exact h (hC.pow hx n) (hC.mul_upper (hC.pow_upper hy n) (hC.pow_upper hc k)) (hk n)
  obtain ⟨S, hs, hRS, hall⟩ := hR.exists_total hd hn
  exact ⟨S, hs, hRS, fun _ _ _ _ hx hy hxy => le_of_not_gt fun g =>
    hall _ _ ⟨_, _, hx, hy, g⟩ hxy⟩
theorem Compatible.extend [SupDistrib A] (hR : Compatible R)
    (hu : IsPowerUnit R u) (hc : U u c) (hC : Constraints L U) (h : Consistent R L U) :
    ∃ v, IsPrice R v ∧ (∀ x p, L x p → v x = p) ∧ (∀ x p, U x p → v x ≤ p) := by
  by_cases hex : ∃ w d, L w d ∧ 0 < d
  swap
  · have hn {x p} (hx : U x p) : 0 ≤ p := h hC.one hx (hR.one_le _)
    exact ⟨_, isPrice_zero, fun _ _ hx => le_antisymm (hn (hC.upper hx))
      (le_of_not_gt fun hp => hex ⟨_, _, hx, hp⟩), fun _ _ => hn⟩
  obtain ⟨w, d, hw, hd⟩ := hex
  obtain ⟨S, hs, hRS, g⟩ := hR.total_consistent hu hc hC h
  have hwu : IsPowerUnit S w := by
    obtain ⟨k, hk⟩ := exists_nat_gt (c / d)
    have huv := (hs.total u (w ^ k)).resolve_right fun huv =>
      not_lt_of_ge (g (hC.pow hw k) hc huv) ((div_lt_iff₀ hd).mp hk)
    intro x
    obtain ⟨n, hn⟩ := hu x
    exact ⟨k * n, by rw [pow_mul]; exact hs.trans (hRS _ _ hn) (hs.pow n huv)⟩
  have hpos : ¬ S w 1 := fun hw1 => not_lt_of_ge (g hw (hC.upper hC.one) hw1) hd
  obtain ⟨v, hv, hvw⟩ : ∃ v, IsPrice S v ∧ v w = d := by
    obtain ⟨v, hv, hvw⟩ := hs.normalize hwu hpos
    exact ⟨_, hv.scale hd.le, by rw [hvw, mul_one]⟩
  have upper (x p) (hx : U x p) : v x ≤ p := by
    refine le_of_amortized d fun n _ => ?_
    obtain ⟨m, hl, hr⟩ := hs.bracket hwu (x ^ n)
    rw [← hv.pow]
    refine (hv.mono hr).trans ?_
    rw [hv.pow, hvw, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add_left (g (hC.pow hw m) (hC.pow_upper hx n) hl) _
  refine ⟨v, hv.weaken hRS, ?_, upper⟩
  intro x p hx
  refine le_antisymm (upper _ _ (hC.upper hx)) (le_of_amortized d fun n _ => ?_)
  obtain ⟨m, hl, hr⟩ := hs.bracket hwu (x ^ n)
  refine (g (hC.pow hx n) (hC.upper (hC.pow hw _)) hr).trans ?_
  rw [Nat.cast_succ, add_mul, one_mul, ← hvw, ← hv.pow, ← hv.pow]
  exact add_le_add_left (hv.mono hl) _
variable {B : Type*} [CommMonoid B] [SemilatticeSup B]
  {S : B → B → Prop} {v : B → ℝ}
theorem Compatible.extend_image [SupDistrib A] (hR : Compatible R)
    (hv : IsPrice S v) (f : B →* A)
    (hf : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (href : ∀ x y, R (f x) (f y) → S x y)
    {u : B} (hu : IsPowerUnit R (f u)) :
    ∃ w, IsPrice R w ∧ ∀ x, w (f x) = v x := by
  let L x p := ∃ b, f b = x ∧ v b = p
  have hm {x y p q} : L x p → L y q → L (x * y) (p + q) := by
    rintro ⟨b, rfl, rfl⟩ ⟨c, rfl, rfl⟩
    exact ⟨b * c, map_mul .., hv.mul ..⟩
  have hc : Constraints L L :=
    ⟨⟨1, map_one _, hv.one⟩, fun h => h, hm, hm, by
      rintro _ _ _ _ ⟨b, rfl, rfl⟩ ⟨c, rfl, rfl⟩
      exact ⟨b ⊔ c, hf .., hv.sup ..⟩⟩
  have h : Consistent R L L := by
    rintro _ _ _ _ ⟨b, rfl, rfl⟩ ⟨c, rfl, rfl⟩ g
    exact hv.mono (href b c g)
  obtain ⟨w, hw, he, _⟩ := hR.extend hu ⟨u, rfl, rfl⟩ hc h
  exact ⟨w, hw, fun x => he _ _ ⟨x, rfl, rfl⟩⟩
public inductive UpperJoin (r : A → ℝ) : A → ℝ → Prop
  | single (x : A) : UpperJoin r x (r x)
  | join {x y : A} {p q : ℝ} : UpperJoin r x p → UpperJoin r y q →
      UpperJoin r (x ⊔ y) (max p q)
lemma UpperJoin.mul [SupDistrib A] {r : A → ℝ} (hr : ∀ x y, r (x * y) = r x + r y)
    {q} (h : UpperJoin r x p) (g : UpperJoin r y q) : UpperJoin r (x * y) (p + q) := by
  induction h with
  | single x =>
    induction g with
    | single y => rw [← hr]; exact .single _
    | join _ _ ih ig => rw [SupDistrib.mul_sup, add_max]; exact .join ih ig
  | join _ _ ih ig => rw [SupDistrib.sup_mul, ← max_add_add_right]; exact .join ih ig
theorem Compatible.extend_move [SupDistrib A] (hR : Compatible R) (hu : IsPowerUnit R u)
    (hv : IsPrice S v) (f : B →* A)
    (r : A → ℝ) (hr : ∀ x y, r (x * y) = r x + r y) (he : ∀ b, r (f b) = v b)
    (M : A → B → Prop)
    (join : ∀ x y b c, M x b → M y c → M (x ⊔ y) (b ⊔ c))
    (transfer : ∀ b x c, R (f b) x → M x c → S b c)
    (cheap : ∀ x, ∃ b, M x b ∧ v b ≤ r x) :
    ∃ w, IsPrice R w ∧ (∀ b, w (f b) = v b) ∧ ∀ x, w x ≤ r x := by
  let L x p := ∃ b, f b = x ∧ v b = p
  have hc : Constraints L (UpperJoin r) := by
    refine ⟨⟨1, map_one _, hv.one⟩, ?_, ?_, UpperJoin.mul hr, .join⟩
    · rintro _ _ ⟨b, rfl, rfl⟩
      rw [← he]
      exact .single _
    · rintro _ _ _ _ ⟨b, rfl, rfl⟩ ⟨c, rfl, rfl⟩
      exact ⟨b * c, map_mul .., hv.mul ..⟩
  have move {x p} (h : UpperJoin r x p) : ∃ b, M x b ∧ v b ≤ p := by
    induction h with
    | single x => exact cheap x
    | join _ _ ih ig =>
      obtain ⟨b, hb, hvb⟩ := ih
      obtain ⟨c, hc, hvc⟩ := ig
      exact ⟨_, join _ _ _ _ hb hc, by rw [hv.sup]; exact max_le_max hvb hvc⟩
  have h : Consistent R L (UpperJoin r) := by
    rintro _ y _ _ ⟨b, rfl, rfl⟩ g h
    obtain ⟨c, hc, hvc⟩ := move g
    exact (hv.mono (transfer b y c h hc)).trans hvc
  obtain ⟨w, hw, hl, hr⟩ := hR.extend hu (.single _) hc h
  exact ⟨w, hw, fun b => hl _ _ ⟨b, rfl, rfl⟩, fun x => hr _ _ (.single _)⟩
end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Tropical.Simulation ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Tropical
variable {S S' X Y I : Type} {m : Mode}
variable {p q d k l : ℕ}
public def Dyadic (k : ℕ) (z : ℂ) : Prop :=
  ∃ a : GaussianInt, 2 ^ k * z = (GaussianInt.toComplex) a
public def Close : Mode → ℕ → ℂ → ℂ → Prop
  | .strict, _, x, y => x = y
  | .mod, p, x, y => ∃ a, ‖x - y - 2 ^ p * (GaussianInt.toComplex) a‖ ≤ (B p)⁻¹
lemma inv_B_nn (k : ℕ) : 0 ≤ (B k)⁻¹ := inv_nonneg.mpr (B_nn k)
lemma B_mul_inv (k l : ℕ) : B k * (B (l + k))⁻¹ = (B l)⁻¹ := by
  rw [add_comm, B_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (B_pos k).ne', one_mul]
lemma half_B (k : ℕ) : (B (k + 1))⁻¹ + (B (k + 1))⁻¹ = (B k)⁻¹ := by
  rw [← two_mul, show (2 : ℝ) = B 1 from (pow_one _).symm, B_mul_inv]
section Close
variable {x y z : ℂ}
lemma Close.of_norm (h : ‖x - y‖ ≤ (B p)⁻¹) : Close .mod p x y :=
  ⟨0, by simpa using h⟩
lemma Close.refl (x : ℂ) : Close m p x x := by
  cases m with
  | strict => rfl
  | mod => exact .of_norm (by rw [sub_self, norm_zero]; exact inv_B_nn _)
lemma Close.mono (h : Close m q x y) (hp : p ≤ q) : Close m p x y := by
  cases m with
  | strict => exact h
  | mod =>
    obtain ⟨a, ha⟩ := h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
    refine ⟨2 ^ k * a, ?_⟩
    rw [map_mul, map_pow, map_ofNat, ← mul_assoc, ← pow_add]
    exact ha.trans (B_inv_mono hp)
lemma Close.sum [Fintype I] {f g : I → ℂ} (hc : Nat.card I ≤ 2 ^ k)
    (h : ∀ i, Close m (p + k) (f i) (g i)) :
    Close m p (∑ i, f i) (∑ i, g i) := by
  cases m with
  | strict => exact Finset.sum_congr rfl fun i _ => h i
  | mod =>
    simp only [Close] at h
    choose a ha using h
    refine ⟨2 ^ k * ∑ i, a i, ?_⟩
    rw [map_mul, map_pow, map_ofNat, ← mul_assoc, ← pow_add, map_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact (norm_total_le hc (inv_B_nn _) ha).trans_eq (B_mul_inv ..)
lemma Close.trans (h : Close m (p + 1) x y) (g : Close m (p + 1) y z) :
    Close m p x z := by
  cases m with
  | strict => exact Eq.trans h g
  | mod =>
    obtain ⟨a, ha⟩ := h
    obtain ⟨b, hb⟩ := g
    refine ⟨2 * (a + b), ?_⟩
    rw [map_mul, map_ofNat, ← mul_assoc, ← pow_succ, map_add, mul_add,
      ← sub_add_sub_cancel x y z, add_sub_add_comm]
    exact (norm_add_le ..).trans ((add_le_add ha hb).trans_eq (half_B _))
lemma Close.mul (h : Close m (p + k) x y)
    (hz : m = .mod → Dyadic k z ∧ ‖z‖ ≤ B k) :
    Close m p (x * z) (y * z) := by
  cases m with
  | strict => exact congrArg (· * z) h
  | mod =>
    obtain ⟨a, ha⟩ := h
    obtain ⟨⟨b, hb⟩, hn⟩ := hz rfl
    refine ⟨b * a, ?_⟩
    rw [map_mul, ← hb, mul_right_comm (2 ^ k), ← mul_assoc, ← mul_assoc,
      ← pow_add, ← sub_mul, ← sub_mul, norm_mul, mul_comm]
    exact (mul_le_mul hn ha (norm_nonneg _) (B_nn _)).trans_eq (B_mul_inv ..)
lemma Close.mul_bit (h : Close m p x y) (hz : m = .mod → z = 0 ∨ z = 1) :
    Close m p (x * z) (y * z) := by
  cases m with
  | strict => exact congrArg (· * z) h
  | mod =>
    rcases hz rfl with rfl | rfl
    · rw [mul_zero, mul_zero]
      exact .refl _
    · rwa [mul_one, mul_one]
end Close
lemma bounded_factors [Fintype S] [Nonempty S] [Finite X]
    {L : Layout S X} {F : X → ℂ} (hp : L.Pure F) (hb : ∀ x, ‖F x‖ ≤ B k) :
    ∃ f : S → X → ℂ, (∀ s, L.At s (f s)) ∧
      (∀ s x, ‖f s x‖ ≤ B k) ∧ ∀ x, F x = ∏ s, f s x := by
  classical
  by_cases h : ∀ x, F x = 0
  · refine ⟨fun _ _ => 0, fun _ _ _ _ => rfl, ?_, ?_⟩
    · intro _ _; rw [norm_zero]; exact B_nn _
    · intro x; simp [h]
  obtain ⟨y, hy⟩ := not_forall.mp h
  have : Nonempty X := ⟨y⟩
  obtain ⟨g, hg, he⟩ := hp.factor_all
  choose p hmax using fun s => Finite.exists_max (fun x => ‖g s x‖)
  obtain ⟨z, hz⟩ := L.glue y p
  have hm (s x) : ‖g s x‖ ≤ ‖g s z‖ := by
    rw [hg s _ _ (hz s)]
    exact hmax s x
  have hn (s) : 0 < ‖g s z‖ := by
    change F y ≠ 0 at hy
    rw [he, Finset.prod_ne_zero_iff] at hy
    exact (norm_pos_iff.mpr (hy _ (Finset.mem_univ s))).trans_le (hm s y)
  have hz0 : F z ≠ 0 := by
    rw [he, Finset.prod_ne_zero_iff]
    exact fun s _ => norm_pos_iff.mp (hn s)
  let a := Classical.arbitrary S
  let c (s : S) := if s = a then F z else 1
  refine ⟨fun s x => c s * (g s x / g s z), ?_, ?_, ?_⟩
  · exact fun s => (hg s).then_apply (fun w => c s * (w / g s z))
  · intro s x
    rw [norm_mul, norm_div]
    refine (mul_le_of_le_one_right (norm_nonneg _) ((div_le_one (hn s)).mpr (hm s x))).trans ?_
    dsimp only [c]
    split
    · exact hb z
    · rw [norm_one]; exact one_le_B _
  · intro x
    have hc : ∏ s, c s = F z := by simp [c]
    rw [Finset.prod_mul_distrib, hc, Finset.prod_div_distrib, ← he x, ← he z,
      mul_div_cancel₀ _ hz0]
lemma norm_prod_B (s : Finset I) {f : I → ℂ} (hf : ∀ i, ‖f i‖ ≤ B k) :
    ‖∏ i ∈ s, f i‖ ≤ B (k * s.card) := by
  rw [norm_prod, B_mul, ← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hf i)
lemma perturb_prod (s : Finset I) {f g : I → ℂ} {ε : ℝ}
    (hf : ∀ i, ‖f i‖ ≤ B k) (hg : ∀ i, ‖g i‖ ≤ B k)
    (hε : 0 ≤ ε) (he : ∀ i, ‖f i - g i‖ ≤ ε) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ B ((k + 1) * s.card) * ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hε
  | insert i s hi ih =>
    let l := (k + 1) * s.card
    have ew : B ((k + 1) * (insert i s).card) * ε =
        B k * (B l * ε) + B (l + k) * ε := by
      rw [Finset.card_insert_of_notMem hi, mul_add, mul_one,
        ← add_assoc, B_add _ 1, show B 1 = 2 from pow_one _]
      change B (l + k) * 2 * ε = _
      rw [mul_two, add_mul, B_add, mul_comm (B l), mul_assoc]
    rw [ew, Finset.prod_insert hi, Finset.prod_insert hi]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (f i * ∏ j ∈ s, g j) _).trans ?_
    rw [← mul_sub, ← sub_mul, norm_mul, norm_mul, mul_comm ‖f i - g i‖]
    refine add_le_add (mul_le_mul (hf i) ih (norm_nonneg _) (B_nn _))
      (mul_le_mul ?_ (he i) (norm_nonneg _) (B_nn _))
    refine (norm_prod_B s hg).trans (B_mono ?_)
    unfold l
    rw [Nat.add_mul]
    omega
lemma exists_dyadic (p : ℕ) (z : ℂ) :
    ∃ w, Dyadic p w ∧ ‖z - w‖ ≤ (B p)⁻¹ := by
  let y := 2 ^ p * z
  let a : GaussianInt := ⟨round y.re, round y.im⟩
  let w := (GaussianInt.toComplex) a / 2 ^ p
  have e : 2 ^ p * w = (GaussianInt.toComplex) a := mul_div_cancel₀ _ (by simp)
  refine ⟨w, ⟨a, e⟩, ?_⟩
  rw [← one_div, le_div_iff₀' (B_pos p)]
  rw [show B p = ‖(2:ℂ) ^ p‖ by simp [B], ← norm_mul, mul_sub, e]
  refine (Complex.norm_le_abs_re_add_abs_im (y - (GaussianInt.toComplex) a)).trans ?_
  rw [Complex.sub_re, Complex.sub_im, GaussianInt.re_toComplex, GaussianInt.im_toComplex]
  exact (add_le_add (abs_sub_round _) (abs_sub_round _)).trans (by norm_num)
section Round
variable [Fintype S] [Nonempty S]
  {r : Raw S} {L : Layout S X} {T : X → ℂ}
public def roundCost (S : Type) := 3 + 3 * Nat.card S
lemma Realizes.round_factors [Fintype r.X] [Finite X]
    (hk : 1 ≤ k) (hr : r.Bounded k) (h : Realizes r L k T) :
    ∃ g : S → r.X × X → ℂ,
      (∀ s, (r.lay.prod L).At s (g s)) ∧
      (∀ s p, Dyadic (roundCost S * k) (g s p)) ∧
      (∀ s p, ‖g s p‖ ≤ B (roundCost S * k)) ∧
      ∀ x, Close .mod k (T x) (∑ i, r.val i * ∏ s, g s (i, x)) := by
  obtain ⟨F, hp, hb, he⟩ := iff_sum.mp h
  obtain ⟨f, hf, hfb, hfe⟩ := bounded_factors hp hb
  let q := roundCost S * k
  choose d hd de using exists_dyadic q
  let g s p := d (f s p)
  have gb (s p) : ‖g s p‖ ≤ B (k + 1) := by
    refine (norm_le_insert' (g s p) (f s p)).trans ?_
    rw [B_add, show B 1 = 2 from pow_one _, mul_two]
    rw [norm_sub_rev]
    exact add_le_add (hfb s p) ((de _).trans ((inv_le_one_of_one_le₀ (one_le_B _)).trans (one_le_B _)))
  have hq : q = 3 * k + (3 * k) * Fintype.card S := by
    rw [← Nat.card_eq_fintype_card, mul_right_comm, ← add_mul]
    rfl
  refine ⟨g, fun s => (hf s).then_apply d, fun _ _ => hd _,
    fun s p => (gb s p).trans (B_mono (show k + 1 ≤ q by omega)), fun x => ?_⟩
  rw [he]
  refine Close.sum hr.card fun i => Close.of_norm ?_
  rw [← mul_sub, norm_mul, ← B_mul_inv k]
  refine mul_le_mul (hr.norm_le i) ?_ (norm_nonneg _) (B_nn _)
  rw [hfe]
  refine (perturb_prod Finset.univ
    (fun s => (hfb s _).trans (B_mono (Nat.le_succ k)))
    (fun s => gb s _) (inv_B_nn q) (fun _ => de _)).trans ?_
  rw [Finset.card_univ, hq, show k + k + k = 3 * k by omega, ← B_mul_inv (3 * k * Fintype.card S) (3 * k)]
  exact mul_le_mul_of_nonneg_right (B_mono (Nat.mul_le_mul_right _ (by omega))) (inv_B_nn _)
lemma Realizes.round_kernel [Fintype r.X] [Finite X] (m : Mode)
    (hk : 1 ≤ k) (hr : r.Bounded k) (h : Realizes r L k T) :
    let d := roundCost S * k * Fintype.card S
    ∃ F : r.X × X → ℂ, (r.lay.prod L).Pure F ∧
      (∀ p, ‖F p‖ ≤ B d) ∧ (∀ p, m = .mod → Dyadic d (F p)) ∧
      ∀ x, Close m k (T x) (∑ i, r.val i * F (i, x)) := by
  cases m with
  | strict =>
    obtain ⟨F, hp, hb, he⟩ := iff_sum.mp h
    refine ⟨F, hp, fun p => (hb p).trans (B_mono ?_), by simp, he⟩
    exact le_trans (Nat.le_mul_of_pos_left k (by unfold roundCost; omega))
      (Nat.le_mul_of_pos_right _ Fintype.card_pos)
  | mod =>
    obtain ⟨g, hg, hd, hb, he⟩ := h.round_factors hk hr
    refine ⟨_, Layout.pure_prod (fun s _ => (hg s).pure), ?_, ?_, he⟩
    · intro p
      simpa using norm_prod_B Finset.univ (fun s => hb s p)
    · intro p _
      choose a ha using fun s => hd s p
      exact ⟨∏ s, a s, by
        rw [map_prod]
        simp_rw [← ha, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
        rw [pow_mul]⟩
end Round
public def Avail (A : Set (Obj S)) (L : Layout S X) (k : ℕ) (T : X → ℂ) : Prop :=
  ∃ r : Raw S, r.obj ∈ A ∧ Realizes r L k T
public def Sim (m : Mode) (A : Set (Obj S)) (p h k : ℕ) (L : Layout S X) (T : X → ℂ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (G : I → X → ℂ), Nat.card I ≤ 2 ^ h ∧
    (∀ i, Avail A L k (G i)) ∧ ∀ x, Close m p (T x) (∑ i, G i x)
variable {A D : Set (Obj S)} {L : Layout S X} {M : Layout S Y}
variable {T U : X → ℂ} {r s t : Raw S} {h e : ℕ}
lemma Avail.sim (ha : Avail A L k T) : Sim m A p h k L T :=
  ⟨Unit, inferInstance, fun _ => T, by rw [Nat.card_unique]; exact Nat.one_le_pow _ _ (by decide),
    fun _ => ha, fun x => by rw [Fintype.sum_unique]; exact Close.refl _⟩
lemma Realizes.sim (hr : r.obj ∈ A) (hg : Realizes r L k T) : Sim m A p h k L T :=
  Avail.sim ⟨_, hr, hg⟩
namespace Sim
lemma congr (hs : Sim m A p h k L T) (he : ∀ x, T x = U x) :
    Sim m A p h k L U :=
  funext he ▸ hs
lemma mono (hs : Sim m A p h k L T) (hp : q ≤ p) (hh : h ≤ e) (hk : k ≤ l) :
    Sim m A q e l L T := by
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  refine ⟨I, inst, G, hc.trans (Nat.pow_le_pow_right (by decide) hh), fun i => ?_,
    fun x => (he x).mono hp⟩
  obtain ⟨r, hr, h⟩ := hg i
  exact ⟨r, hr, h.mono hk⟩
lemma of_strict (hs : Sim .strict A q h k L T) : Sim m A p h k L T := by
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  exact ⟨I, inst, G, hc, hg, fun x => by
    rw [show T x = _ from he x]; exact Close.refl _⟩
lemma of_close (hs : Sim m A (p + 1) h k L T) (hu : ∀ x, Close m (p + 1) (U x) (T x)) :
    Sim m A p h k L U :=
  let ⟨I, inst, G, hc, hg, he⟩ := hs
  ⟨I, inst, G, hc, hg, fun x => (hu x).trans (he x)⟩
lemma pull (hs : Sim m A p h k L T) {f : Y → X} (hf : M.Local L f) :
    Sim m A p h k M (fun y => T (f y)) := by
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  refine ⟨I, inst, fun i y => G i (f y), hc, fun i => ?_, fun _ => he _⟩
  obtain ⟨r, hr, g⟩ := hg i
  exact ⟨r, hr, g.pull hf⟩
lemma iso (hs : Sim m A p h k r.lay r.val) (eq : r.obj = t.obj) :
    Sim m A p h k t.lay t.val :=
  let ⟨_, hf, hv⟩ := Raw.obj_eq.mp eq.symm
  (hs.pull hf).congr (fun _ => (hv _).symm)
lemma relocate (hs : Sim m A p h k L T) {L' : Layout S' X} {A' : Set (Obj S')}
    (hf : ∀ x ∈ A, ∃ f : S → S', L.map f = L' ∧ Obj.map f x ∈ A') :
    Sim m A' p h k L' T := by
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  refine ⟨I, inst, G, hc, fun i => ?_, he⟩
  obtain ⟨r, hr, g⟩ := hg i
  obtain ⟨f, rfl, h⟩ := hf _ hr
  exact ⟨r.map f, h, g.map f⟩
lemma prod (hs : Sim m A p h k L T) (r : Raw S) (hr : r.obj.Allowed m)
    (hD : ∀ x ∈ A, x * r.obj ∈ D) :
    Sim m D p h k (L.prod r.lay) (tmul T r.val) := by
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  refine ⟨I, inst, fun i => tmul (G i) r.val, hc, fun i => ?_, ?_⟩
  · obtain ⟨s, hs, g⟩ := hg i
    exact ⟨s.prod r, hD _ hs, g.prod (Realizes.refl r 0)⟩
  · intro x
    simp only [tmul_apply, ← Finset.sum_mul]
    exact (he x.1).mul_bit (fun hm => Obj.allowed_obj.mp hr hm _)
lemma sum [Fintype I] {G : I → X → ℂ} (hc : Nat.card I ≤ 2 ^ e)
    (hs : ∀ i, Sim m A (p + e) h k L (G i)) :
    Sim m A p (e + h) k L (fun x => ∑ i, G i x) := by
  unfold Sim at hs
  choose J inst G' hcard hg he using hs
  refine ⟨Sigma J, inferInstance, fun ij => G' ij.1 ij.2, ?_, fun ij => hg _ _, ?_⟩
  · simp only [Nat.card_eq_fintype_card] at *
    rw [Fintype.card_sigma, pow_add]
    exact (Finset.sum_le_card_nsmul _ _ _ (fun i _ => hcard i)).trans (by
      rw [Finset.card_univ, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hc)
  · intro x
    rw [Fintype.sum_sigma]
    exact Close.sum hc fun i => he i x
lemma post [Fintype X] (hs : Sim m A (p + d + l) h k L T)
    (hc : Nat.card X ≤ 2 ^ d) {F : X × Y → ℂ} (hp : (L.prod M).Pure F)
    (hb : ∀ p, ‖F p‖ ≤ B l) (hd : ∀ p, m = .mod → Dyadic l (F p)) :
    Sim m A p h (d + (k + l)) M (fun y => ∑ x, T x * F (x, y)) := by
  obtain ⟨I, inst, G, hcard, hg, he⟩ := hs
  refine ⟨I, inst, fun i y => ∑ x, G i x * F (x, y), hcard, fun i => ?_, ?_⟩
  · obtain ⟨r, hr, g⟩ := hg i
    exact ⟨r, hr, g.post hp hb hc⟩
  · intro y
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    exact Close.sum hc (fun x => (he x).mul (fun hm => ⟨hd _ hm, hb _⟩))
lemma realize [Fintype S] [Nonempty S] [Finite Y] (hq : p + 1 ≤ q)
    (hr : r.Bounded q)
    (hs : Sim m A (q + q + roundCost S * q * Fintype.card S) h k r.lay r.val)
    {G : Y → ℂ} (hg : Realizes r M q G) :
    Sim m A p h (q + (k + roundCost S * q * Fintype.card S)) M G := by
  let := Fintype.ofFinite r.X
  obtain ⟨F, hp, hb, hd, he⟩ := hg.round_kernel m (by omega) hr
  exact ((hs.post hr.card hp hb hd).mono hq le_rfl le_rfl).of_close
    (fun y => (he y).mono hq)
public def inner (S : Type) := 2 + roundCost S * Nat.card S
lemma compose [Fintype S] [Nonempty S] [Finite X]
    (hs : Sim m A (p + 1) e q L T) (hq : p + 1 + e + 1 ≤ q)
    (hb : ∀ x ∈ A, x.Bounded q)
    (hi : ∀ r : Raw S, r.obj ∈ A → Sim m D (inner S * q) h k r.lay r.val) :
    Sim m D p (e + h) (inner S * q + k) L T := by
  have eq : inner S * q = q + q + roundCost S * q * Fintype.card S := by
    rw [inner, Nat.card_eq_fintype_card, add_mul, two_mul, mul_right_comm]
  rw [eq] at hi
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  refine (sum hc (fun i => ?_)).of_close he
  obtain ⟨r, hr, g⟩ := hg i
  exact ((hi r hr).realize hq (Obj.bounded_obj.mp (hb _ hr)) g).mono le_rfl le_rfl (by omega)
lemma expand (hr : r.Bounded k) (ha : 1 ∈ A) : Sim m A p k k r.lay r.val := by
  classical
  let := Fintype.ofFinite r.X
  let g (i x : r.X) : ℂ := (if x = i then 1 else 0) * r.val i
  refine ⟨r.X, inferInstance, g, hr.card, fun i => ?_, fun x => ?_⟩
  · have hg : r.lay.Pure (g i) :=
      (Layout.pure_eq r.lay.local_id (r.lay.local_const r.lay i)).mul (Layout.pure_const _ _)
    have hb (x) : ‖g i x‖ ≤ B k := by
      dsimp only [g]
      split
      · rw [one_mul]; exact hr.norm_le _
      · rw [zero_mul, norm_zero]; exact B_nn _
    refine ⟨Raw.one S, ha, (Realizes.local_mul
      (r.lay.local_const (Raw.one S).lay ()) hg hb).congr ?_⟩
    exact fun x => one_mul _
  · rw [show ∑ i, g i x = r.val x by simp [g]]
    exact Close.refl _
end Sim
open scoped Pointwise
public def Play (m : Mode) (p h k : ℕ) (A D : Set (Obj S)) : Prop :=
  ∀ r : Raw S, r.obj ∈ A → Sim m D p h k r.lay r.val
namespace Play
lemma mk (hs : ∀ x ∈ A, ∃ r : Raw S, r.obj = x ∧ Sim m D p h k r.lay r.val) :
    Play m p h k A D :=
  fun _ hx =>
    let ⟨_, eq, hs⟩ := hs _ hx
    hs.iso eq
lemma singleton (hs : Sim m D p h k r.lay r.val) : Play m p h k {r.obj} D :=
  mk (by rintro _ rfl; exact ⟨_, rfl, hs⟩)
lemma mono (hs : Play m p h k A D) (hp : q ≤ p) (hh : h ≤ e) (hk : k ≤ l) :
    Play m q e l A D :=
  fun _ hx => (hs _ hx).mono hp hh hk
lemma of_subset (hs : A ⊆ D) : Play m p h k A D :=
  fun _ hx => Realizes.sim (hs hx) (Realizes.refl _ _)
lemma of_dvd (ha : ∀ x ∈ A, x.Bounded k) (hd : ∀ y ∈ D, y.Bounded l)
    (g : ∀ x ∈ A, ∃ y ∈ D, x ∣ y) :
    Play m p h (k + l) A D := by
  intro r hr
  obtain ⟨y, hy, d⟩ := g _ hr
  obtain ⟨s, rfl⟩ := y.exists_rep
  exact Realizes.sim hy (.of_dvd (ha _ hr) (hd _ hy) d)
lemma mul (hs : Play m p h k A D)
    (C : Set (Obj S)) (hc : ∀ z ∈ C, z.Allowed m) :
    Play m p h k (A * C) (D * C) := by
  apply mk
  intro _ hw
  obtain ⟨x, hx, z, hz, rfl⟩ := Set.mem_mul.mp hw
  obtain ⟨r, rfl⟩ := x.exists_rep
  obtain ⟨t, rfl⟩ := z.exists_rep
  exact ⟨r.prod t, rfl,
    (hs r hx).prod t (hc _ hz) (fun _ hy => Set.mul_mem_mul hy hz)⟩
lemma map (hs : Play m p h k A D) (f : S → S') :
    Play m p h k (Obj.map f '' A) (Obj.map f '' D) := by
  apply mk
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact ⟨r.map f, rfl, (hs r hx).relocate
    (fun _ hy => ⟨f, rfl, Set.mem_image_of_mem _ hy⟩)⟩
lemma retract (f : S → S') {C : Set (Obj S')} (hs : Play m p h k (Obj.map f '' A) C)
    (move : ∀ z ∈ C, ∃ g, g ∘ f = id ∧ Obj.map g z ∈ D) :
    Play m p h k A D := by
  intro r hr
  refine (hs (r.map f) (Set.mem_image_of_mem _ hr)).relocate ?_
  intro z hz
  obtain ⟨g, he, hm⟩ := move z hz
  exact ⟨g, by change (r.lay.map f).map g = _; rw [← Layout.map_comp, he, Layout.map_id], hm⟩
end Play
open Filter
public def Run (m : Mode) (p d : ℕ) (a b : ℕ → Set (Obj S)) : Prop :=
  ∃ k : ℕ, ∀ᶠ n in atTop, Play m (p * n) (n / d) (k * n) (a n) (b n)
public def ExpBound (a : ℕ → Set (Obj S)) : Prop :=
  ∃ k : ℕ, ∀ᶠ n in atTop, ∀ x ∈ a n, x.Bounded (k * n)
variable {a b c : ℕ → Set (Obj S)}
namespace Run
lemma of_subset (hs : ∀ n, a n ⊆ b n) : Run m p d a b :=
  ⟨0, Eventually.of_forall fun n => Play.of_subset (hs n)⟩
lemma of_strict (hs : Run .strict q d a b) : Run m p d a b :=
  let ⟨k, hk⟩ := hs
  ⟨k, hk.mono (fun _ g _ hx => (g _ hx).of_strict)⟩
lemma union (hs : Run m p d a c) (ht : Run m p d b c) :
    Run m p d (fun n => a n ∪ b n) c := by
  obtain ⟨k, hk⟩ := hs
  obtain ⟨l, hl⟩ := ht
  refine ⟨max k l, ?_⟩
  filter_upwards [hk, hl]
  rintro n g g' r (hr | hr)
  · exact (g r hr).mono le_rfl le_rfl (Nat.mul_le_mul_right n (le_max_left ..))
  · exact (g' r hr).mono le_rfl le_rfl (Nat.mul_le_mul_right n (le_max_right ..))
lemma mul (hs : Run m p d a b) (c : ℕ → Set (Obj S)) (hc : ∀ n, ∀ z ∈ c n, Obj.Allowed z m) :
    Run m p d (fun n => a n * c n) (fun n => b n * c n) :=
  let ⟨k, hk⟩ := hs
  ⟨k, hk.mono fun n g => g.mul _ (hc n)⟩
lemma of_dvd (ha : ExpBound a) (hb : ExpBound b)
    (g : ∀ᶠ n in atTop, ∀ x ∈ a n, ∃ y ∈ b n, x ∣ y) :
    Run m p d a b := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨l, hl⟩ := hb
  refine ⟨k + l, ?_⟩
  filter_upwards [hk, hl, g] with n hk hl hg
  rw [add_mul]
  exact Play.of_dvd hk hl hg
lemma expand (hb : ∀ᶠ n in atTop, ∀ x ∈ a n, x.Bounded (n / d)) :
    Run m p d a (fun _ => 1) := by
  refine ⟨1, ?_⟩
  filter_upwards [hb] with n hn
  rw [one_mul]
  intro r hr
  exact (Sim.expand (hn _ hr) (Set.mem_one.mpr rfl)).mono le_rfl le_rfl (Nat.div_le_self ..)
lemma compose [Fintype S] [Nonempty S] (hs : Run m (p + 1) (d * 2) a b)
    (hb : ExpBound b)
    (hi : ∀ q, Run m q (d * 2) b c) : Run m p d a c := by
  obtain ⟨k, hk⟩ := hs
  obtain ⟨l, hl⟩ := hb
  let q := k + l + (p + 3)
  obtain ⟨u, hu⟩ := hi (Sim.inner S * q)
  refine ⟨Sim.inner S * q + u, ?_⟩
  filter_upwards [hk, hl, hu, eventually_ge_atTop 1] with n g hl gu hn
  rw [add_mul, mul_assoc]
  rw [mul_assoc] at gu
  intro r hr
  have g' := (g r hr).mono (q := p * n + 1) (by rw [add_mul]; omega) le_rfl
    (Nat.mul_le_mul_right n (show k ≤ q by dsimp [q]; omega))
  have cost : n / (d * 2) + n / (d * 2) ≤ n / d := by rw [← Nat.div_div_eq_div_mul]; omega
  refine (g'.compose ?_ ?_ gu).mono le_rfl cost le_rfl
  · have := Nat.div_le_self n (d * 2)
    unfold q
    rw [add_mul, add_mul p]
    omega
  · exact fun _ hx => (hl _ hx).mono (Nat.mul_le_mul_right _ (by dsimp [q]; omega))
end Run
lemma tendsto_divide (hk : 0 < k) : Tendsto (fun n => n / k) atTop atTop :=
  (map_div_atTop_eq_nat k hk).le
lemma Run.sample (hs : Run m (p * (2 * k)) d a b) (hk : 0 < k) :
    Run m p d (fun n => a (n / k)) (fun n => b (n / k)) := by
  obtain ⟨u, hu⟩ := hs
  refine ⟨u, ?_⟩
  filter_upwards [(tendsto_divide hk).eventually hu, eventually_ge_atTop k] with n g hn
  have le := Nat.div_le_self n k
  refine g.mono ?_ (Nat.div_le_div_right le) (Nat.mul_le_mul_left u le)
  rw [mul_assoc, mul_assoc]
  apply Nat.mul_le_mul_left
  have := Nat.le_mul_of_pos_right k (Nat.div_pos hn hk)
  have := Nat.div_add_mod n k
  have := Nat.mod_lt n hk
  omega
lemma ExpBound.sample (ha : ExpBound a) (hk : 0 < k) : ExpBound (fun n => a (n / k)) := by
  obtain ⟨u, hu⟩ := ha
  refine ⟨u, ?_⟩
  filter_upwards [(tendsto_divide hk).eventually hu] with n h
  exact fun _ hx => (h _ hx).mono (Nat.mul_le_mul_left u (Nat.div_le_self ..))
lemma ExpBound.union (ha : ExpBound a) (hb : ExpBound b) :
    ExpBound (fun n => a n ∪ b n) := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨l, hl⟩ := hb
  refine ⟨max k l, ?_⟩
  filter_upwards [hk, hl]
  rintro n g g' x (hx|hx)
  · exact (g x hx).mono (Nat.mul_le_mul_right _ (le_max_left ..))
  · exact (g' x hx).mono (Nat.mul_le_mul_right _ (le_max_right ..))
lemma ExpBound.mul (ha : ExpBound a) (hb : ExpBound b) :
    ExpBound (fun n => a n * b n) := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨l, hl⟩ := hb
  refine ⟨k + l, ?_⟩
  filter_upwards [hk, hl] with n g g'
  intro _ h
  obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp h
  rw [add_mul]
  exact (g x hx).mul (g' y hy)
lemma expBound_const (x : Obj S) : ExpBound (fun _ => {x}) := by
  obtain ⟨k, hk⟩ := x.exists_bounded
  refine ⟨k, ?_⟩
  filter_upwards [eventually_gt_atTop 0]
  rintro n hn _ rfl
  exact hk.mono (Nat.le_mul_of_pos_right k hn)
lemma expBound_ray (x : Obj S) : ExpBound (fun n => {x ^ n}) := by
  obtain ⟨k, hk⟩ := x.exists_bounded
  exact ⟨k, Eventually.of_forall (by rintro n _ rfl; exact hk.pow n)⟩
lemma ExpBound.map (ha : ExpBound a) (f : S → S') :
    ExpBound (fun n => Obj.map f '' a n) :=
  let ⟨k, hk⟩ := ha
  ⟨k, hk.mono (by rintro n g _ ⟨x, hx, rfl⟩; exact (g x hx).map f)⟩
lemma Run.power_res (hrs : r.lay.Res r.val s.lay s.val) :
    Run m p d (fun n => {s.obj ^ n}) (fun n => {r.obj ^ n}) := by
  obtain ⟨k, hk⟩ := Realizes.exists_of_res hrs
  refine ⟨k, Eventually.of_forall (fun n => ?_)⟩
  dsimp only
  rw [← Raw.power_obj, ← Raw.power_obj]
  exact Play.singleton ((hk.power n).sim (Set.mem_singleton _))
lemma ExpBound.from_star [Fintype S] (ha : ExpBound a) (s : S) (m : Mode) :
    ∃ k : ℕ, ∀ p d, Run m p d a (fun n => {(Raw.star s (Fin 2)).obj ^ (k * n)}) := by
  obtain ⟨k, hk⟩ := ha
  refine ⟨k, fun p d => ⟨k, hk.mono (fun n g r hr => ?_)⟩⟩
  have hb := Obj.bounded_obj.mp (g _ hr)
  dsimp only
  rw [Raw.star_pow]
  refine Realizes.sim (Set.mem_singleton _) (.from_star s ?_ hb.norm_le)
  rw [Nat.card_fun, Nat.card_fin, Nat.card_fin]
  exact hb.card
end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Tropical.Trajectory ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Tropical
open scoped Pointwise
open Filter
public structure Traj (S : Type) (m : Mode) where
  atN : ℕ → Set (Obj S)
  nonempty (n) : (atN n).Nonempty
  allowed (n) : ∀ x ∈ atN n, x.Allowed m
  bound : ExpBound atN
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.ext {S : Type} {m : OAI.NumberTheory.Transcendence.Tensor.Tropical.Mode} {x y : OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj S m} : Eq.{2} x.atN y.atN → Eq.{2} x y := by cases x; cases y; intros; simp_all
variable {S S' S'' : Type} {m : Mode}
namespace Traj
@[simp] lemma atN_inj {x y : Traj S m} : x.atN = y.atN ↔ x = y :=
  ⟨Traj.ext, congrArg _⟩
lemma extn {x y : Traj S m} (h : ∀ n, x.atN n = y.atN n) : x = y :=
  Traj.ext (funext h)
public instance : PartialOrder (Traj S m) := PartialOrder.lift atN (fun _ _ => Traj.ext)
public instance : SemilatticeSup (Traj S m) where
  sup x y := {
    atN n := x.atN n ∪ y.atN n
    nonempty n := (x.nonempty n).mono Set.subset_union_left
    allowed n z hz := hz.elim (x.allowed n z) (y.allowed n z)
    bound := x.bound.union y.bound
  }
  le_sup_left _ _ _ := Set.subset_union_left
  le_sup_right _ _ _ := Set.subset_union_right
  sup_le _ _ _ h g n := Set.union_subset (h n) (g n)
public def konst (x : Obj S) (hx : x.Allowed m) : Traj S m where
  atN _ := {x}
  nonempty _ := Set.singleton_nonempty _
  allowed := by rintro _ _ rfl; exact hx
  bound := expBound_const _
public instance : One (Traj S m) := ⟨konst 1 Obj.allowed_one⟩
public instance : Mul (Traj S m) where
  mul x y := {
    atN n := x.atN n * y.atN n
    nonempty n := (x.nonempty n).mul (y.nonempty n)
    allowed n := by
      rintro _ h
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp h
      exact (x.allowed n a ha).mul (y.allowed n b hb)
    bound := x.bound.mul y.bound
  }
public instance : CommMonoid (Traj S m) where
  one_mul x := extn fun n => one_mul (x.atN n)
  mul_one x := extn fun n => mul_one (x.atN n)
  mul_assoc x y z := extn fun n => mul_assoc (x.atN n) (y.atN n) (z.atN n)
  mul_comm x y := extn fun n => mul_comm (x.atN n) (y.atN n)
public instance : SupDistrib (Traj S m) where
  sup_mul _ _ _ := extn fun _ => Set.union_mul
public def eval (n : ℕ) : Traj S m →* Set (Obj S) where
  toFun x := x.atN n
  map_mul' _ _ := rfl
  map_one' := rfl
@[simp] lemma one_atN (n : ℕ) : (1 : Traj S m).atN n = 1 := rfl
@[simp] lemma mul_atN (x y : Traj S m) (n) :
    (x * y).atN n = x.atN n * y.atN n := rfl
@[simp] lemma pow_atN (x : Traj S m) (k n : ℕ) :
    (x ^ k).atN n = x.atN n ^ k := map_pow (eval n) x k
@[simp] lemma sup_atN (x y : Traj S m) (n) :
    (x ⊔ y).atN n = x.atN n ∪ y.atN n := rfl
lemma le_iff {x y : Traj S m} : x ≤ y ↔ ∀ n, x.atN n ⊆ y.atN n := Iff.rfl
public def map (f : S → S') : Traj S m →* Traj S' m where
  toFun x := {
    atN n := Obj.map f '' x.atN n
    nonempty n := (x.nonempty n).image _
    allowed := by
      rintro n _ ⟨a, ha, rfl⟩
      exact (x.allowed _ a ha).map _
    bound := x.bound.map _
  }
  map_one' := extn fun _ => show Obj.map f '' {1} = {1} by rw [Set.image_singleton, map_one]
  map_mul' _ _ := extn fun _ => Set.image_mul _
@[simp] lemma map_atN (f : S → S') (x : Traj S m) (n) :
    (map f x).atN n = Obj.map f '' x.atN n := rfl
lemma map_sup (f : S → S') (x y : Traj S m) : map f (x ⊔ y) = map f x ⊔ map f y :=
  extn fun _ => Set.image_union ..
lemma map_map (f : S → S') (g : S' → S'') (x : Traj S m) :
    map g (map f x) = map (g ∘ f) x := by
  refine extn (fun n => ?_)
  rw [map_atN, map_atN, map_atN, Set.image_image, funext (Obj.map_map f g)]
@[simp] lemma map_id (x : Traj S m) : map id x = x := by
  refine extn (fun n => ?_)
  rw [map_atN, show (Obj.map id : Obj S → Obj S) = id from funext Obj.map_id, Set.image_id]
public def sample {k : ℕ} (hk : 0 < k) : Traj S m →* Traj S m where
  toFun x := {
    atN n := x.atN (n / k)
    nonempty _ := x.nonempty _
    allowed _ := x.allowed _
    bound := x.bound.sample hk
  }
  map_one' := rfl
  map_mul' _ _ := rfl
@[simp] lemma sample_atN {k : ℕ} (hk : 0 < k) (x : Traj S m) (n) :
    (sample hk x).atN n = x.atN (n / k) := rfl
public def lift : Traj S .mod →* Traj S .strict where
  toFun x := {
    atN := x.atN
    nonempty := x.nonempty
    allowed := fun _ _ _ => Obj.allowed_strict _
    bound := x.bound
  }
  map_one' := rfl
  map_mul' _ _ := rfl
end Traj
public def Tx (x y : Traj S m) : Prop :=
  ∀ p d, 0 < d → Run m p d x.atN y.atN
variable {x y z : Traj S m}
lemma Tx.of_le (h : x ≤ y) : Tx x y := fun _ _ _ => Run.of_subset h
lemma Tx.of_dvd (h : ∀ᶠ n in atTop, ∀ a ∈ x.atN n, ∃ b ∈ y.atN n, a ∣ b) : Tx x y :=
  fun _ _ _ => Run.of_dvd x.bound y.bound h
lemma Tx.refl (x : Traj S m) : Tx x x := .of_le le_rfl
lemma Tx.trans [Fintype S] [Nonempty S] (h : Tx x y) (g : Tx y z) : Tx x z :=
  fun p d hd =>
    have hpos : 0 < d * 2 := by omega
    (h (p + 1) _ hpos).compose y.bound (fun q => g q _ hpos)
lemma tx_compatible [Fintype S] [Nonempty S] : Compatible (Tx (S := S) (m := m)) where
  of_le := Tx.of_le
  trans := Tx.trans
  mul_right z h p d hd := (h p d hd).mul _ z.allowed
  sup_le h g p d hd := (h p d hd).union (g p d hd)
  one_le x := by
    refine Tx.of_dvd (Eventually.of_forall (fun n a ha => ?_))
    obtain ⟨b, hb⟩ := x.nonempty n
    exact ⟨b, hb, by rw [Set.mem_one.mp ha]; exact one_dvd _⟩
lemma Tx.map (h : Tx x y) (f : S → S') : Tx (Traj.map f x) (Traj.map f y) :=
  fun p d hd =>
    let ⟨k, hk⟩ := h p d hd
    ⟨k, hk.mono (fun _ g => g.map f)⟩
lemma Tx.sample (h : Tx x y) {k : ℕ} (hk : 0 < k) :
    Tx (Traj.sample hk x) (Traj.sample hk y) :=
  fun _ d hd => (h _ d hd).sample hk
lemma Tx.konst (a : Obj S) (ha : a.Allowed m) : Tx (Traj.konst a ha) 1 := by
  intro p d hd
  obtain ⟨k, hk⟩ := a.exists_bounded
  exact Run.expand ((tendsto_divide hd).eventually (eventually_ge_atTop k) |>.mono (by
    intro n hn b hb
    rw [show b = a from hb]
    exact hk.mono hn))
lemma Tx.drop [Fintype S] [Nonempty S]
    (h : ∀ d : ℕ, 0 < d → ∃ z : Traj S m, Tx x (y * z) ∧
      ∀ᶠ n in atTop, ∀ a ∈ z.atN n, a.Bounded (n / d)) : Tx x y := by
  intro p d hd
  have hd' : 0 < d * 2 := by omega
  obtain ⟨z, htx, hb⟩ := h _ hd'
  rw [mul_comm] at htx
  refine (htx (p + 1) _ hd').compose (z * y).bound (fun q => ?_)
  simpa only [one_mul] using! (Run.expand (p := q) hb).mul _ y.allowed
open Classical in
public def ray (m : Mode) (a : Obj S) : Traj S m :=
  if ha : a.Allowed m then
    ⟨(fun n => {a ^ n}), (fun _ => Set.singleton_nonempty _),
      (by rintro n _ rfl; exact ha.pow n), expBound_ray _⟩
  else 1
variable {a b : Obj S}
lemma ray_atN (ha : a.Allowed m) (n) : (ray m a).atN n = {a ^ n} := by
  rw [ray, dif_pos ha]
lemma ray_one : ray m (1 : Obj S) = 1 :=
  Traj.extn fun n => by rw [ray_atN Obj.allowed_one, one_pow]; rfl
lemma ray_mul (ha : a.Allowed m) (hb : b.Allowed m) :
    ray m (a * b) = ray m a * ray m b :=
  Traj.extn fun n => by
    rw [ray_atN (ha.mul hb), Traj.mul_atN, ray_atN ha, ray_atN hb,
      Set.singleton_mul_singleton, mul_pow]
lemma ray_pow (ha : a.Allowed m) (k : ℕ) :
    ray m (a ^ k) = ray m a ^ k :=
  Traj.extn fun n => by
    rw [ray_atN (ha.pow k), Traj.pow_atN, ray_atN ha, Set.singleton_pow,
      ← pow_mul, ← pow_mul, mul_comm]
lemma ray_prod {I : Type} (s : Finset I) {f : I → Obj S} (hf : ∀ i, (f i).Allowed m) :
    ray m (∏ i ∈ s, f i) = ∏ i ∈ s, ray m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, ray_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ray_mul (hf i) (Obj.allowed_prod _ hf), ih]
lemma map_ray (ha : a.Allowed m) (f : S → S') :
    Traj.map f (ray m a) = ray m (Obj.map f a) :=
  Traj.extn fun n => by
    rw [Traj.map_atN, ray_atN ha, ray_atN (ha.map f), Set.image_singleton, map_pow]
lemma lift_ray (ha : a.Allowed .mod) :
    Traj.lift (ray .mod a) = ray .strict a :=
  Traj.extn fun n => (ray_atN ha n).trans (ray_atN (Obj.allowed_strict a) n).symm
lemma Tx.ray_res {r s : Raw S} (hr : r.obj.Allowed m) (hs : s.obj.Allowed m)
    (h : r.lay.Res r.val s.lay s.val) :
    Tx (ray m s.obj) (ray m r.obj) := by
  intro p d _
  rw [funext (ray_atN hr), funext (ray_atN hs)]
  exact Run.power_res h
lemma star_unit [Fintype S] (s : S) :
    IsPowerUnit Tx (ray m (Raw.star s (Fin 2)).obj) := by
  intro x
  obtain ⟨k, hk⟩ := x.bound.from_star s m
  refine ⟨k, ?_⟩
  have ha : (Raw.star s (Fin 2)).obj.Allowed m := Raw.star_allowed _
  rw [← ray_pow ha]
  intro p d _
  rw [funext (ray_atN (ha.pow k))]
  simp_rw [← pow_mul]
  exact hk p d
section Finite
variable [Fintype S] [Nonempty S]
public structure Stable (x : Traj S m) : Prop where
  entry {k : ℕ} (hk : 0 < k) : Tx x (Traj.sample hk (x ^ k))
  exit {k : ℕ} (hk : 0 < k) : Tx (Traj.sample hk (x ^ k)) x
theorem Stable.compare (hx : Stable x) (hy : Stable y)
    (hv : ∀ v, IsPrice Tx v → v x ≤ v y) : Tx x y := by
  let s := Classical.arbitrary S
  let a := (Raw.star s (Fin 2)).obj
  have ha : a.Allowed m := Raw.star_allowed _
  obtain ⟨k, hk⟩ := a.exists_bounded
  refine Tx.drop (fun d hd => ?_)
  let M := k * d + 1
  obtain ⟨j, hj, hr⟩ := tx_compatible.iterates (star_unit s) hv M
  have hpos : 0 < M * j := Nat.mul_pos (Nat.succ_pos _) hj
  have hs := hr.sample hpos
  rw [map_mul] at hs
  refine ⟨Traj.sample hpos (ray m a ^ j),
    (hx.entry hpos).trans (hs.trans (tx_compatible.mul_right _ (hy.exit hpos))),
    Eventually.of_forall (fun n => ?_)⟩
  rw [← ray_pow ha, Traj.sample_atN, ray_atN (ha.pow j)]
  intro b hb
  rw [Set.mem_singleton_iff.mp hb]
  refine ((hk.pow j).pow _).mono ((Nat.le_div_iff_mul_le hd).mpr ?_)
  rw [mul_right_comm, mul_right_comm k j d]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))).trans
    (Nat.mul_div_le n (M * j))
lemma IsPrice.extend_strict {v : Traj S .mod → ℝ} (hv : IsPrice Tx v) :
    ∃ w, IsPrice Tx w ∧ ∀ x, w (Traj.lift x) = v x := by
  let s := Classical.arbitrary S
  refine tx_compatible.extend_image hv Traj.lift (fun _ _ => rfl)
    (fun _ _ h p d hd => (h p d hd).of_strict) (u := ray .mod (Raw.star s (Fin 2)).obj) ?_
  rw [lift_ray (Raw.star_allowed _)]
  exact star_unit s
end Finite
public def Moves (f : S → S') (u : Traj S' m) (x : Traj S m) : Prop :=
  ∀ n a, a ∈ u.atN n → ∃ g, g ∘ f = id ∧ Obj.map g a ∈ x.atN n
variable {f : S → S'} {u w : Traj S' m}
lemma Moves.retract {g : S' → S} (hg : g ∘ f = id) (u : Traj S' m) :
    Moves f u (Traj.map g u) :=
  fun _ _ ha => ⟨g, hg, Set.mem_image_of_mem _ ha⟩
lemma Moves.sup (h : Moves f u x) (h' : Moves f w y) : Moves f (u ⊔ w) (x ⊔ y) := by
  rintro n a (ha|ha)
  · obtain ⟨g, e, hg⟩ := h _ _ ha; exact ⟨g, e, .inl hg⟩
  · obtain ⟨g, e, hg⟩ := h' _ _ ha; exact ⟨g, e, .inr hg⟩
lemma Moves.transfer (h : Moves f u y) (g : Tx (Traj.map f x) u) : Tx x y :=
  fun p d hd =>
    let ⟨k, hk⟩ := g p d hd
    ⟨k, hk.mono (fun n hn => Play.retract f hn (h n))⟩
lemma IsPrice.site_extend [Fintype S'] [Nonempty S']
    {v : Traj S m → ℝ} (hv : IsPrice Tx v)
    (f : S → S') (g h : S' → S) (hg : g ∘ f = id) (hh : h ∘ f = id)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ v', IsPrice Tx v' ∧ (∀ x, v' (Traj.map f x) = v x) ∧
      (∀ u, v' u ≤ (1-t) * v (Traj.map g u) + t * v (Traj.map h u)) := by
  refine tx_compatible.extend_move (star_unit (Classical.arbitrary S')) hv (Traj.map f)
    (fun u => (1-t) * v (Traj.map g u) + t * v (Traj.map h u)) ?_ ?_ (Moves f)
    (fun _ _ _ _ => Moves.sup) (fun _ _ _ h hm => hm.transfer h) ?_
  · intro u w
    rw [map_mul, map_mul, hv.mul, hv.mul, mul_add, mul_add, add_add_add_comm]
  · intro x
    rw [Traj.map_map, Traj.map_map, hg, hh, Traj.map_id, ← add_mul, sub_add_cancel, one_mul]
  · intro u
    have e (r : ℝ) : r ≤ (1-t) * r + t * r := by rw [← add_mul, sub_add_cancel, one_mul]
    rcases le_total (v (Traj.map g u)) (v (Traj.map h u)) with le | le
    · exact ⟨_, Moves.retract hg u,
        (e _).trans (add_le_add_right (mul_le_mul_of_nonneg_left le ht.1) _)⟩
    · exact ⟨_, Moves.retract hh u, (e _).trans
        (add_le_add_left (mul_le_mul_of_nonneg_left le (sub_nonneg.mpr ht.2)) _)⟩
lemma IsPrice.comap {v : Traj S' m → ℝ} (hv : IsPrice Tx v) (f : S → S') :
    IsPrice Tx (fun x => v (Traj.map f x)) where
  mono h := hv.mono (h.map f)
  mul x y := by rw [map_mul, hv.mul]
  sup x y := by rw [Traj.map_sup, hv.sup]
public structure Basket (S : Type) (m : Mode) (I : Type) where
  letter : I → Obj S
  allowed (i) : (letter i).Allowed m
  weight : I → ℝ
  pos (i) : 0 < weight i
namespace Basket
variable {I : Type} [Fintype I] (b : Basket S m I)
public def cost (p : I → ℕ) : ℝ := ∑ i, (p i : ℝ) * b.weight i
public def pack (p : I → ℕ) : Obj S := ∏ i, b.letter i ^ p i
lemma pack_zero : b.pack 0 = 1 := by simp [pack]
lemma cost_zero : b.cost 0 = 0 := by simp [cost]
lemma pack_add (p q) : b.pack (p + q) = b.pack p * b.pack q := by
  simp only [pack, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
lemma cost_add (p q) : b.cost (p + q) = b.cost p + b.cost q := by
  simp only [cost, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
lemma pack_scale (p : I → ℕ) (k : ℕ) :
    b.pack (fun i => p i * k) = b.pack p ^ k := by
  simp only [pack, pow_mul, Finset.prod_pow]
lemma cost_scale (p : I → ℕ) (k : ℕ) :
    b.cost (fun i => p i * k) = b.cost p * k := by
  simp only [cost, Nat.cast_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_right_comm ..
lemma pack_allowed (p) : (b.pack p).Allowed m :=
  Obj.allowed_prod _ fun i => (b.allowed i).pow _
lemma cost_mono : Monotone b.cost :=
  fun _ _ h => Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h i)) (b.pos i).le
lemma le_cost (p : I → ℕ) (i) : p i * b.weight i ≤ b.cost p :=
  Finset.single_le_sum (f := fun i => (p i : ℝ) * b.weight i)
    (fun i _ => mul_nonneg (Nat.cast_nonneg _) (b.pos i).le) (Finset.mem_univ i)
lemma pack_dvd {p q} (h : p ≤ q) : b.pack p ∣ b.pack q :=
  Finset.prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow _ (h i)
public def menu (c : ℝ) : Set (Obj S) :=
  {x | ∃ p, b.cost p ≤ c ∧ b.pack p = x}
lemma pow_mem (i) (k : ℕ) {c : ℝ} (h : k * b.weight i ≤ c) :
    b.letter i ^ k ∈ b.menu c := by
  classical
  refine ⟨fun j => if j = i then k else 0, ?_, ?_⟩
  · simpa [cost, apply_ite] using h
  · simp [pack, apply_ite]
lemma one_mem {c : ℝ} (hc : 0 ≤ c) : 1 ∈ b.menu c :=
  ⟨0, by simpa [b.cost_zero], b.pack_zero⟩
lemma menu_mono {c d} (h : c ≤ d) : b.menu c ⊆ b.menu d := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p, hp.trans h, rfl⟩
lemma mul_mem {c d x y} (hx : x ∈ b.menu c) (hy : y ∈ b.menu d) :
    x * y ∈ b.menu (c + d) := by
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨q, hq, rfl⟩ := hy
  exact ⟨p + q, by rw [b.cost_add]; exact add_le_add hp hq, b.pack_add ..⟩
lemma menu_pow (c : ℝ) (k : ℕ) : b.menu c ^ k ⊆ b.menu (k * c) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact Set.singleton_subset_iff.mpr (b.one_mem le_rfl)
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    intro _ h
    obtain ⟨_, hx, _, hy, rfl⟩ := Set.mem_mul.mp h
    exact b.mul_mem (ih hx) hy
lemma word_mem {J : Type} (s : Finset J) (f : J → I) :
    (∏ j ∈ s, b.letter (f j)) ∈ b.menu (∑ j ∈ s, b.weight (f j)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact b.one_mem le_rfl
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    refine b.mul_mem ?_ ih
    rw [← pow_one (b.letter (f j))]
    exact b.pow_mem _ _ (by simp)
lemma counts_bounded : ∃ C : I → ℕ, ∀ (n : ℕ) (p : I → ℕ), b.cost p ≤ n →
    ∀ i, p i ≤ C i * n := by
  choose C hC using fun i => exists_nat_gt (b.weight i)⁻¹
  refine ⟨C, ?_⟩
  intro n p hp i
  rw [← Nat.cast_le (α := ℝ), Nat.cast_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hC i).le (Nat.cast_nonneg n))
  rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ (b.pos i)]
  exact (b.le_cost p i).trans hp
lemma finite_cost (c : ℝ) : Set.Finite {p | b.cost p ≤ c} := by
  obtain ⟨C, hC⟩ := b.counts_bounded
  obtain ⟨n, hn⟩ := exists_nat_gt c
  exact (Set.Finite.pi' (fun i => Set.finite_Iic (C i * n))).subset
    (fun p hp => hC n p ((show b.cost p ≤ c from hp).trans hn.le))
public def traj : Traj S m where
  atN n := b.menu n
  nonempty n := ⟨_, b.one_mem (Nat.cast_nonneg n)⟩
  allowed := by rintro _ _ ⟨p, _, rfl⟩; exact b.pack_allowed p
  bound := by
    obtain ⟨C, hC⟩ := b.counts_bounded
    choose k hk using fun i => (b.letter i).exists_bounded
    refine ⟨∑ i, k i * C i, Eventually.of_forall ?_⟩
    rintro n _ ⟨p, hp, rfl⟩
    rw [Finset.sum_mul]
    exact Obj.bounded_prod _ fun i => ((hk i).pow _).mono (by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (hC n p hp i))
lemma traj_atN (n) : b.traj.atN n = b.menu n := rfl
public def asStrict (b : Basket S .mod I) : Basket S .strict I where
  letter := b.letter
  allowed _ := Obj.allowed_strict _
  weight := b.weight
  pos := b.pos
lemma traj_asStrict (b : Basket S .mod I) : b.asStrict.traj = Traj.lift b.traj := rfl
lemma split_budget (k : ℕ) (hk : 0 < k) (r : ℝ) :
    ∃ z : Obj S, z.Allowed m ∧ ∀ c : ℝ, 0 ≤ c →
      ∀ x ∈ b.menu (k * c + r), ∃ y ∈ b.menu c ^ k, x ∣ y * z := by
  choose C hC using fun i => exists_nat_gt (r / b.weight i)
  let D i := C i + k
  refine ⟨_, b.pack_allowed D, ?_⟩
  rintro c hc x ⟨p, hp, rfl⟩
  let u i := p i - C i
  have hu : b.cost u ≤ k * c := by
    by_cases h : ∀ i, p i ≤ C i
    · rw [show u = 0 from funext (fun i => Nat.sub_eq_zero_of_le (h i)), b.cost_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hc
    obtain ⟨i, hi⟩ := not_forall.mp h
    let w j := p j - u j
    have hw : r ≤ b.cost w := by
      refine le_trans ?_ (b.le_cost w i)
      rw [show w i = C i by dsimp [w, u]; omega]
      exact ((div_lt_iff₀ (b.pos i)).mp (hC i)).le
    apply le_of_add_le_add_right (a := r)
    have eq : u + w=p := by
      funext j
      exact Nat.add_sub_of_le (Nat.sub_le _ _)
    refine (add_le_add_right hw _).trans ?_
    rwa [← b.cost_add, eq]
  let q i := u i / k
  have hq : b.cost q ≤ c := by
    rw [← mul_le_mul_iff_right₀ (Nat.cast_pos (α := ℝ) |>.mpr hk)]
    refine le_trans ?_ hu
    rw [mul_comm, ← b.cost_scale]
    exact b.cost_mono (fun i => Nat.div_mul_le_self _ _)
  have hmem : b.pack q ∈ b.menu c := ⟨q, hq, rfl⟩
  refine ⟨_, Set.pow_mem_pow hmem, ?_⟩
  rw [← b.pack_scale, ← b.pack_add]
  refine b.pack_dvd (fun i => ?_)
  change p i ≤ u i / k * k + (C i + k)
  have := Nat.div_add_mod (u i) k
  have := Nat.mod_lt (u i) hk
  have he : u i = p i - C i := rfl
  rw [mul_comm]
  omega
variable [Fintype S] [Nonempty S]
lemma tx_split (x y : Traj S m) (k : ℕ) (hk : 0 < k) (r : ℝ)
    (h : ∀ n, ∃ c : ℝ, 0 ≤ c ∧ x.atN n ⊆ b.menu (k * c + r) ∧ b.menu c ^ k ⊆ y.atN n) :
    Tx x y := by
  obtain ⟨z, hz, hs⟩ := b.split_budget k hk r
  have g : Tx x (y * Traj.konst z hz) := by
    refine Tx.of_dvd (Eventually.of_forall (fun n a ha => ?_))
    obtain ⟨c, hc, hx, hy⟩ := h n
    obtain ⟨w, hw, d⟩ := hs c hc a (hx ha)
    exact ⟨w * z, Set.mul_mem_mul (hy hw) (Set.mem_singleton _), d⟩
  simpa using g.trans (tx_compatible.mul_left y (Tx.konst z hz))
theorem stable : Stable b.traj where
  entry {k} hk := by
    refine b.tx_split _ _ k hk k (fun n => ?_)
    rw [Traj.sample_atN, Traj.pow_atN, traj_atN, traj_atN]
    refine ⟨_, Nat.cast_nonneg (n / k), b.menu_mono ?_, Set.Subset.rfl⟩
    norm_cast
    have := Nat.div_add_mod n k
    have := Nat.mod_lt n hk
    omega
  exit {k} hk := by
    refine Tx.of_le (Traj.le_iff.mpr (fun n => ?_))
    rw [Traj.sample_atN, Traj.pow_atN, traj_atN, traj_atN]
    refine (b.menu_pow _ k).trans (b.menu_mono ?_)
    exact_mod_cast Nat.mul_div_le n k
variable {v : Traj S m → ℝ}
lemma price_letter_le (hv : IsPrice Tx v) (i) :
    v (ray m (b.letter i)) ≤ b.weight i * v b.traj := by
  refine le_of_amortized (v b.traj) (fun l hl => ?_)
  let k := ⌈l * b.weight i⌉₊
  have hpos : 0 < l * b.weight i := mul_pos (Nat.cast_pos.mpr hl) (b.pos i)
  have hk : 0 < k := Nat.ceil_pos.mpr hpos
  have g : Tx (ray m (b.letter i) ^ l) (b.traj ^ k) := by
    refine b.tx_split _ _ k hk 0 (fun n => ?_)
    rw [Traj.pow_atN b.traj, traj_atN]
    refine ⟨n, Nat.cast_nonneg _, ?_, Set.Subset.rfl⟩
    rw [add_zero, ← ray_pow (b.allowed i), ray_atN ((b.allowed i).pow l),
      ← pow_mul, Set.singleton_subset_iff]
    refine b.pow_mem i _ ?_
    rw [Nat.cast_mul, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg n)
  rw [← hv.pow]
  refine (hv.mono g).trans ?_
  rw [hv.pow]
  refine (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hpos.le).le
    (hv.nonneg tx_compatible _)).trans ?_
  rw [add_mul, mul_assoc, one_mul]
omit [Fintype S] [Nonempty S] in
lemma price_pack_le (hv : IsPrice Tx v) {L : ℝ}
    (h : ∀ i, v (ray m (b.letter i)) ≤ b.weight i * L) (p : I → ℕ) :
    v (ray m (b.pack p)) ≤ b.cost p * L := by
  rw [pack, ray_prod _ (fun i => (b.allowed i).pow (p i)), hv.prod, cost, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [ray_pow (b.allowed i), hv.pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i) (Nat.cast_nonneg _)
omit [Fintype S] [Nonempty S] in
lemma rounded_pack (n : ℕ) (hn : 0 < n) (c : ℝ)
    {x} (hx : x ∈ b.menu (c * n)) :
    ∃ q, b.cost q ≤ c + b.cost 1 ∧ x ∣ b.pack q ^ n := by
  obtain ⟨p, hp, rfl⟩ := hx
  let u i := p i / n
  refine ⟨u + 1, ?_, ?_⟩
  · rw [cost_add]
    refine add_le_add_left ?_ _
    rw [← mul_le_mul_iff_left₀ (Nat.cast_pos (α := ℝ) |>.mpr hn), ← b.cost_scale]
    exact (b.cost_mono (fun i => Nat.div_mul_le_self (p i) n)).trans hp
  · rw [← b.pack_scale]
    refine b.pack_dvd (fun i => ?_)
    change p i ≤ (p i / n + 1) * n
    rw [add_mul, one_mul]
    exact (Nat.lt_div_mul_add hn).le
omit [Fintype S] [Nonempty S] in
lemma price_le (hv : IsPrice Tx v) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ i, v (ray m (b.letter i)) ≤ b.weight i * L) :
    v b.traj ≤ L := by
  refine le_of_amortized (b.cost 1 * L) (fun k _ => ?_)
  let s := (b.finite_cost (k + b.cost 1)).toFinset
  have hs {q} : q ∈ s ↔ b.cost q ≤ k + b.cost 1 := Set.Finite.mem_toFinset _
  have hne : s.Nonempty :=
    ⟨1, hs.mpr (le_add_of_nonneg_left (Nat.cast_nonneg _))⟩
  let R q := ray m (b.pack q)
  have g : Tx (b.traj ^ k) (s.sup' hne R) := by
    apply Tx.of_dvd
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Traj.pow_atN, traj_atN]
    intro x hx
    obtain ⟨q, hq, hd⟩ := b.rounded_pack n hn _ (b.menu_pow _ k hx)
    refine ⟨_, Traj.le_iff.mp (Finset.le_sup' R (hs.mpr hq)) n ?_, hd⟩
    change _ ∈ (ray m (b.pack q)).atN n
    rw [ray_atN (b.pack_allowed q)]
    exact Set.mem_singleton _
  rw [← hv.pow, ← add_mul]
  refine (hv.mono g).trans ?_
  rw [Finset.apply_sup'_eq_sup'_comp hne v hv.sup]
  exact Finset.sup'_le _ _ fun q hq =>
    (b.price_pack_le hv h q).trans (mul_le_mul_of_nonneg_right (hs.mp hq) hL)
end Basket
theorem stable_ray [Fintype S] [Nonempty S] (ha : a.Allowed m) : Stable (ray m a) where
  entry {k} hk := by
    let z := Traj.konst (a ^ k) (ha.pow k)
    let y := Traj.sample hk (ray m a ^ k)
    have g : Tx (ray m a) (y * z) := by
      refine Tx.of_dvd (Eventually.of_forall (fun n => ?_))
      rw [ray_atN ha]
      rintro _ rfl
      change ∃ _ ∈ (ray m a ^ k).atN (n / k) * ({a ^ k} : Set (Obj S)), _
      rw [Traj.pow_atN, ray_atN ha, Set.singleton_pow, Set.singleton_mul_singleton,
        ← pow_mul, ← pow_add]
      exact ⟨_, Set.mem_singleton _, pow_dvd_pow _ (Nat.lt_div_mul_add hk).le⟩
    have h : Tx z 1 := Tx.konst _ _
    exact g.trans (by simpa only [mul_one] using tx_compatible.mul_left y h)
  exit {k} hk := by
    refine Tx.of_dvd (Eventually.of_forall (fun n => ?_))
    rw [Traj.sample_atN, Traj.pow_atN, ray_atN ha, ray_atN ha, Set.singleton_pow, ← pow_mul]
    rintro _ rfl
    exact ⟨_, Set.mem_singleton _, pow_dvd_pow _ (Nat.div_mul_le_self ..)⟩
end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Defs ===
section
section
namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry
public abbrev Distance (I : Type) := I → I → ℝ
variable {I J : Type}
public def Distance.pull (d : Distance J) (f : I → J) : Distance I := fun x y => d (f x) (f y)
public structure IsPseudo (d : Distance I) : Prop where
  self : ∀ x, d x x = 0
  comm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z
public abbrev IsPseudo.space {d : Distance I} (h : IsPseudo d) : PseudoMetricSpace I where
  dist := d
  dist_self := h.self
  dist_comm := h.comm
  dist_triangle := h.triangle
theorem isPseudo_dist (I : Type) [PseudoMetricSpace I] : IsPseudo (dist : Distance I) :=
  ⟨dist_self, dist_comm, dist_triangle⟩
public def NonTree (d : Distance I) : Prop :=
  ∃ a b c e, max (d a c + d b e) (d a e + d b c) < d a b + d c e
public def Between (d : Distance I) (a b z : I) (t : ℝ) : Prop :=
  d a z = t * d a b ∧ d z b = (1-t) * d a b
public structure WireLaws (d : Distance I) : Prop extends IsPseudo d where
  convex : ∀ a b z a' b' z', ∀ t ∈ Set.Icc (0 : ℝ) 1,
    Between d a b z t → Between d a' b' z' t →
    d z z' ≤ (1-t) * d a a' + t * d b b'
  crossing : ∀ x y z w, ∀ t u δ : ℝ,
    0 < t → 0 < u → -(t^2+u^2) < δ → δ < t^2+u^2 → ∀ p p' m m',
    t * d x y + u * d z w ≤
    max
      (t * (d x p + d y p') + u * (d z p + d w p') + Real.sqrt (t^2+u^2+δ) * d p p')
      (t * (d x m + d y m') + u * (d w m + d z m') + Real.sqrt (t^2+u^2-δ) * d m m')
public structure Family where
  good : ∀ {I : Type} [Fintype I] [Nonempty I], Distance I → Prop
  closed : ∀ (I : Type) [Fintype I] [Nonempty I], IsClosed {d : Distance I | good d}
  pull : ∀ {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {d : Distance J}, good d → ∀ f : I → J, good (d.pull f)
  smul : ∀ {I : Type} [Fintype I] [Nonempty I] {d : Distance I}, good d →
    ∀ s : ℝ, 0 < s → good (s • d)
  insert : ∀ {I : Type} [Fintype I] [Nonempty I] {d : Distance I}, good d →
    ∀ a b : I, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    ∃ d' : Distance (Option I), good d' ∧ d'.pull some = d ∧
      Between d' (some a) (some b) none t
  laws : ∀ {I : Type} [Fintype I] [Nonempty I] {d : Distance I}, good d → WireLaws d
public structure Constraint (F : Family) (A : Type) where
  holds : ∀ {I : Type} [Fintype I] [Nonempty I], (A → I) → Distance I → Prop
  closed : ∀ {I : Type} [Fintype I] [Nonempty I] (i : A → I), IsClosed {d | holds i d}
  pull : ∀ {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {d : Distance J} (f : I → J) (i : A → I), holds (f ∘ i) d → holds i (d.pull f)
  good : ∀ {I : Type} [Fintype I] [Nonempty I] {d : Distance I} {i : A → I},
    holds i d → F.good d
  insert : ∀ {I : Type} [Fintype I] [Nonempty I] {d : Distance I} {i : A → I},
    holds i d → ∀ a b : I, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    ∃ d' : Distance (Option I), holds (some ∘ i) d' ∧ d'.pull some = d ∧
      Between d' (some a) (some b) none t
public class MetricResults : Prop where
  extend (F : Family) {A : Type} (C : Constraint F A)
    {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {d : Distance I} {i : A → I} (h : C.holds i d)
    (f : I → J) (hf : Function.Injective f)
    (p : J → EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : 0 ≤ s)
    (hd : ∀ a b, d a b ≤ s * dist (p (f a)) (p (f b))) :
    ∃ d' : Distance J, C.holds (f ∘ i) d' ∧ d'.pull f = d ∧
      ∀ a b, d' a b ≤ s * dist (p a) (p b)
  plane (F : Family) {I : Type} [Fintype I] [Nonempty I] {d : Distance I}
    (hd : F.good d) (hnt : NonTree d) {J : Type} [Fintype J] [Nonempty J]
    (p : J → EuclideanSpace ℝ (Fin 2)) :
    F.good (fun x y => dist (p x) (p y))
end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Basic ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor
open scoped Classical
variable {K S S' S'' I X Y : Type} [Field K]
open Filter Topology
open scoped Pointwise
public def ShortEntry (c : ℝ) (x : K) : Prop :=
  NumberField K → IsIntegral ℤ x ∧ ∀ σ : K →+* ℂ, ‖σ x‖ ≤ 2 ^ c
public def Tests (A : Set (Obj K S)) (c b : ℝ)
    [Fintype X] (L : Layout S X) (t : X → K) : Prop :=
  ∃ W : Finset (X → K), (W.card : ℝ) ≤ 2 ^ b ∧
    (∀ w ∈ W, (Raw.of L w).obj ∈ A) ∧
    ∀ f : X → K, (∀ x, ShortEntry c (f x)) →
      (∀ w ∈ W, ∑ x, f x * w x = 0) → ∑ x, f x * t x = 0
public def DualBound (A : Set (Obj K S)) (c b : ℝ) (x : Obj K S) : Prop :=
  ∀ (X) [Fintype X] (L : Layout S X) (t : X → K),
    (Raw.of L t).obj = x → Tests A c b L t
public abbrev Alpha (K S : Type) [Field K] := Set (ℕ × Obj K S)
public def Words (A : Alpha K S) (n : ℕ) : Set (Obj K S) :=
  {x | ∃ (I : Type) (_ : Fintype I) (l : I → ℕ) (w : I → Obj K S),
    (∀ i, 0 < l i) ∧ (∀ i, (l i, w i) ∈ A) ∧ ∑ i, l i = n ∧ ∏ i, w i = x}
public def Packets (U : Set (Obj K S)) : Alpha K S :=
  {p | ∃ y ∈ U ^ p.1, y.Res p.2}
public def AsymptoticSpan (x : Obj K S) (U : Set (Obj K S)) : Prop :=
  ∀ c : ℝ, ∀ ε : ℝ, 0 < ε →
    ∃ A : Alpha K S, A.Finite ∧ A ⊆ Packets U ∧
      ∀ᶠ n in atTop, DualBound (Words A n) (c*n) (ε*n) (x^n)
public def AsymptoticOrder (U V : Set (Obj K S)) : Prop :=
  ∀ (T) [Finite T] [Nonempty T] (f : S → T) (m : ℕ) x,
    x ∈ (Obj.map f '' U)^m → ∀ s z : Obj K T, (s * x).Res z →
    AsymptoticSpan z ({s} * (Obj.map f '' V)^m)
public def Live (U : Set (Obj K S)) := ∃ x ∈ U, x ≠ 0
public structure IsPrice (p : Obj K S → ℝ) : Prop where
  zero : p 0 = 0
  nonneg (x) : 0 ≤ p x
  mul {x y} : x ≠ 0 → y ≠ 0 → p (x*y) = p x + p y
  res {x y} : x.Res y → p y ≤ p x
  tx {x V} : V.Finite → Live V → AsymptoticOrder {x} V → ∃ y ∈ V, p x ≤ p y
public def Price (K S : Type) [Field K] := {p : Obj K S → ℝ // IsPrice p}
public instance : CoeFun (Price K S) fun _ => Obj K S → ℝ := ⟨Subtype.val⟩
public instance : TopologicalSpace (Price K S) := by unfold Price; infer_instance
namespace Price
variable (p : Price K S)
lemma ext {p q : Price K S} (h : ∀ x, p x = q x) : p = q := Subtype.ext (funext h)
lemma spec : IsPrice (p : Obj K S → ℝ) := p.2
@[simp] lemma zero : p 0 = 0 := p.spec.zero
lemma nonneg (x) : 0 ≤ p x := p.spec.nonneg x
lemma mul {x y} : x ≠ 0 → y ≠ 0 → p (x*y) = p x + p y := p.spec.mul
lemma res {x y} : x.Res y → p y ≤ p x := p.spec.res
lemma tx {x V} : V.Finite → Live V → AsymptoticOrder {x} V → ∃ y ∈ V, p x ≤ p y := p.spec.tx
@[simp] lemma one : p 1 = 0 := by
  have := p.mul (x := 1) (y := 1) one_ne_zero one_ne_zero
  rwa [one_mul, eq_comm, add_eq_left] at this
lemma mul_le (x y) : p (x*y) ≤ p x + p y := by
  by_cases hx : x = 0
  · simpa [hx] using p.nonneg y
  by_cases hy : y = 0
  · simpa [hy] using p.nonneg x
  exact (p.mul hx hy).le
@[simp] lemma pow (x) (n : ℕ) : p (x^n) = n * p x := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : x = 0
    · simp [h]
    rw [pow_succ, p.mul (pow_ne_zero _ h) h, ih, Nat.cast_succ, add_mul, one_mul]
lemma prod {J : Type*} (s : Finset J) (f : J → Obj K S) (h : ∀ i ∈ s, f i ≠ 0) :
    p (∏ i ∈ s, f i) = ∑ i ∈ s, p (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      p.mul h.1 (Finset.prod_ne_zero_iff.mpr h.2), ih h.2]
lemma prod_le {J : Type*} (s : Finset J) (f : J → Obj K S) :
    p (∏ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
  by_cases h : ∏ i ∈ s, f i = 0
  · rw [h,p.zero]
    exact Finset.sum_nonneg fun _ _ => p.nonneg _
  exact (p.prod _ _ (Finset.prod_ne_zero_iff.mp h)).le
public def d (a b : S) := p (Raw.edge K a b (Fin 2)).obj
public def width [Finite I] (g : I → S) := p (Raw.label K g (Fin 2)).obj
public def ρ (x : Obj K S) : ℝ := if x = 0 then 0 else 2 ^ p x
lemma nonneg_ρ (x) : 0 ≤ p.ρ x := by unfold ρ; split <;> positivity
@[simp] lemma ρ_zero : p.ρ 0 = 0 := by simp [ρ]
lemma ρ_of {x} (h : x ≠ 0) : p.ρ x = 2 ^ p x := if_neg h
lemma pos_ρ {x} (h : x ≠ 0) : 0 < p.ρ x := by rw [p.ρ_of h]; positivity
@[simp] lemma ρ_mul (x y) : p.ρ (x*y) = p.ρ x * p.ρ y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [p.ρ_of (mul_ne_zero hx hy), p.ρ_of hx, p.ρ_of hy, p.mul hx hy,
    Real.rpow_add (by norm_num : (0:ℝ)<2)]
lemma ρ_res {x y} (h : x.Res y) : p.ρ y ≤ p.ρ x := by
  by_cases hy : y = 0
  · simpa [hy] using p.nonneg_ρ x
  rw [p.ρ_of hy, p.ρ_of (h.ne hy)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (p.res h)
@[simp] lemma ρ_one : p.ρ 1 = 1 := by simp [ρ]
lemma ρ_prod {J : Type*} (s : Finset J) (f : J → Obj K S) :
    p.ρ (∏ i ∈ s, f i) = ∏ i ∈ s, p.ρ (f i) :=
  map_prod (⟨⟨p.ρ,p.ρ_one⟩,p.ρ_mul⟩ : Obj K S →* ℝ) _ _
end Price
lemma AsymptoticOrder.map {U V : Set (Obj K S)} (h : AsymptoticOrder U V) (f : S → S') :
    AsymptoticOrder (Obj.map f '' U) (Obj.map f '' V) := by
  intro T _ _ g m
  rw [Set.image_image, Set.image_image]
  have eq : _ := funext (Obj.map_map (K := K) f g)
  simp_rw [eq]
  exact h T _ m
lemma Live.map {U : Set (Obj K S)} (h : Live U) (f : S → S') : Live (Obj.map f '' U) :=
  let ⟨x,hx,z⟩ := h
  ⟨Obj.map f x, ⟨_,hx,rfl⟩, by simpa using z⟩
public def Price.pull (p : Price K S') (f : S → S') : Price K S :=
  ⟨fun x => p (Obj.map f x), {
    zero := by simp
    nonneg := fun _ => p.nonneg _
    mul := by
      intro x y hx hy
      rw [map_mul]
      exact p.mul (by simpa using hx) (by simpa using hy)
    res := fun h => p.res (h.map _)
    tx := by
      intro x V hf hl h
      obtain ⟨_, ⟨y,hy,rfl⟩,g⟩ := p.tx (hf.image _) (hl.map f)
        (x := Obj.map f x) (by simpa using h.map f)
      exact ⟨_,hy,g⟩
  }⟩
@[simp] lemma Price.pull_apply (p : Price K S') (f : S → S') (x) :
    p.pull f x = p (Obj.map f x) := rfl
lemma Price.pull_comp (p : Price K S'') (f : S → S') (g : S' → S'') :
    p.pull (g ∘ f) = (p.pull g).pull f := by
  apply Price.ext; intro x
  simp [Obj.map_map]
namespace Price
variable (p : Price K S)
@[simp] lemma d_pull (f : S' → S) (a b) : (p.pull f).d a b = p.d (f a) (f b) := by
  simp only [d,pull_apply]
  rw [← Raw.map_obj,Raw.map_edge]
@[simp] lemma width_pull [Finite I] (f : S' → S) (g : I → S') :
    (p.pull f).width g = p.width (f ∘ g) := by
  simp only [width,pull_apply]
  rw [← Raw.map_obj,Raw.map_label]
public def scale (c : ℝ) (h : 0 ≤ c) : Price K S :=
  ⟨fun x => c * p x, {
    zero := by simp
    nonneg := fun _ => mul_nonneg h (p.nonneg _)
    mul := by intro x y hx hy; rw [p.mul hx hy, mul_add]
    res := fun g => mul_le_mul_of_nonneg_left (p.res g) h
    tx := by
      intro x V hf hl t
      obtain ⟨y,hy,g⟩ := p.tx hf hl t
      exact ⟨_,hy,mul_le_mul_of_nonneg_left g h⟩
  }⟩
@[simp] lemma scale_apply (c h x) : p.scale c h x = c * p x := rfl
@[simp] lemma d_scale (c h a b) : (p.scale c h).d a b = c * p.d a b := rfl
@[simp] lemma width_scale [Finite I] (c h) (g : I → S) :
    (p.scale c h).width g = c * p.width g := rfl
public instance : Zero (Price K S) := ⟨⟨fun _ => 0, {
  zero := rfl
  nonneg := fun _ => le_rfl
  mul := by intros; simp
  res := fun _ => le_rfl
  tx := by
    rintro x V _ ⟨y,h,_⟩ _
    exact ⟨y,h,le_rfl⟩
}⟩⟩
@[simp] lemma zero_apply (x) : (0 : Price K S) x = 0 := rfl
public instance : Nonempty (Price K S) := ⟨0⟩
lemma continuous_val : Continuous (fun p : Price K S => (p : Obj K S → ℝ)) :=
  continuous_subtype_val
lemma continuous_eval (x) : Continuous (fun p : Price K S => p x) :=
  (continuous_apply x).comp continuous_val
lemma continuous_of {A : Type*} [TopologicalSpace A] {f : A → Price K S}
    (h : ∀ x, Continuous (fun a => f a x)) : Continuous f :=
  IsInducing.subtypeVal.continuous_iff.mpr (continuous_pi h)
lemma continuous_pull (f : S → S') : Continuous (fun p : Price K S' => p.pull f) :=
  continuous_of (fun _ => continuous_eval _)
lemma continuous_d (a b : S) : Continuous (fun p : Price K S => p.d a b) :=
  continuous_eval _
public instance : T2Space (Price K S) := inferInstanceAs (T2Space {p : Obj K S → ℝ // IsPrice p})
lemma closed : IsClosed {p : Obj K S → ℝ | IsPrice p} := by
  rw [← closure_subset_iff_isClosed]
  intro q h
  let D := {p : Obj K S → ℝ | IsPrice p}
  have aux (E : Set _) (hc : IsClosed E) (hs : D ⊆ E) : q ∈ E :=
    closure_minimal hs hc h
  have e (x) : Continuous (fun p : Obj K S → ℝ => p x) := continuous_apply x
  exact {
    zero := aux {p | p 0 = 0} (isClosed_eq (continuous_apply _) continuous_const)
      (fun _ g => g.zero)
    nonneg := fun x =>
      aux {p | 0 ≤ p x} (isClosed_le continuous_const (continuous_apply _))
        (fun _ g => g.nonneg _)
    mul := fun {x y} hx hy =>
      aux {p | p (x*y) = p x + p y}
        (isClosed_eq (continuous_apply _) ((e x).add (e y)))
        (fun _ g => g.mul hx hy)
    res := fun {x y} hxy =>
      aux {p | p y ≤ p x}
        (isClosed_le (continuous_apply _) (continuous_apply _)) (fun _ g => g.res hxy)
    tx := fun {x V} hf hl t =>
      aux {p | ∃ y ∈ V, p x ≤ p y} (by
        have eq : {p : Obj K S → ℝ | ∃ y ∈ V, p x ≤ p y} =
            ⋃ y ∈ V, {p | p x ≤ p y} := by ext; simp
        rw [eq]
        exact hf.isClosed_biUnion fun y _ => isClosed_le (e x) (e y))
        (fun _ g => g.tx hf hl t)
  }
lemma compact_of (E : Set (Price K S)) (he : IsClosed E)
    (hb : ∀ x, ∃ M, ∀ p ∈ E, p x ≤ M) : IsCompact E := by
  choose M h using hb
  have emb : IsClosedEmbedding (fun p : Price K S => (p : Obj K S → ℝ)) :=
    closed.isClosedEmbedding_subtypeVal
  rw [emb.isEmbedding.isCompact_iff]
  refine (isCompact_univ_pi (fun x => isCompact_Icc (a := 0) (b := M x))).of_isClosed_subset
    (emb.isClosedMap _ he) ?_
  rintro _ ⟨p,hp,rfl⟩ x _
  exact ⟨p.nonneg _, h x _ hp⟩
end Price
public class Laws : Prop where
  splice {K S : Type} [Field K] (x : Obj K S) (V : Set (Obj K S)) (hl : Live V)
    (h : ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
      ∃ (J : ℕ), 0 < J ∧
        ∃ (A : Alpha K S), A.Finite ∧
        (∀ m y, (m,y) ∈ A → 0 < m → AsymptoticSpan y (V^m)) ∧
        ∀ᶠ n in atTop,
          DualBound (Words A (J*n)) (c * (J*n : ℕ)) (ε * (J*n : ℕ)) (x^(J*n))) :
    AsymptoticSpan x V
  compare {K S : Type} [Field K] [Finite S] [Nonempty S]
    (U V : Set (Obj K S)) (hu : U.Finite) (hu' : Live U)
    (hv : V.Finite) (hv' : Live V)
    (h : ∀ (p : Price K S) x, x ∈ U → ∃ y ∈ V, p x ≤ p y) :
    AsymptoticOrder U V
  wirelaws {K S : Type} [Field K] (σ : K →+* ℂ) (p : Price K S) :
    WireGeometry.WireLaws p.d
  stretch {K S T : Type} [Field K]
    [Finite S] [Nonempty S] [Finite T] [Nonempty T]
    (p : Price K S) (i : S → T) (f g : T → S)
    (hf : Function.LeftInverse f i) (hg : Function.LeftInverse g i)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ q : Price K T, q.pull i = p ∧
      ∀ x, q x ≤ (1-t) * p (Obj.map f x) + t * p (Obj.map g x)
  plane (K : Type) [Field K] [NumberField K] : ∃ p : Price K Plane, p.d = dist
  compact {K S : Type} [Field K] (D : S → S → ℝ) :
    IsCompact {p : Price K S | ∀ a b, p.d a b ≤ D a b}
  lift {K S : Type} [Field K] (σ : K →+* ℂ) (p : Price K S) :
    ∃ q : Price ℂ S, ∀ x, q (Obj.base σ x) = p x
  profile (p : Price ℂ Plane) :
    ∃ v : Flat.Profile, ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X) t,
      v.ρ L t = p.ρ (Raw.of L t).obj
  summation {K S : Type} [Field K] (p : Price K S)
    {X I J : Type} [Finite X] [Finite I] [Fintype J] [Nonempty J]
    (L : Layout S X) (t : J → X → K)
    (g : I → S) (h : L.supp ⊆ Set.range g) :
    ∃ j, p (Raw.of L (∑ j, t j)).obj ≤ p (Raw.of L (t j)).obj + p.width g * bits J
  wire {K S : Type} [Field K] (p : Price K S)
    (a b : S) (X : Type) [Finite X] [Nonempty X] :
    p (Raw.edge K a b X).obj = p.d a b * bits X
  label {K S : Type} [Field K] (p : Price K S)
    {I : Type} [Finite I] (g : I → S)
    (X : Type) [Finite X] [Nonempty X] :
    p (Raw.label K g X).obj = p.width g * bits X
  width_mono {K S : Type} [Field K] (p : Price K S)
    {I J : Type} [Finite I] [Finite J] (f : I → S) (g : J → S)
    (h : Set.range f ⊆ Set.range g) :
    p.width f ≤ p.width g
  d_width {K S : Type} [Field K] (p : Price K S)
    {I : Type} [Finite I] (g : I → S) (i j : I) :
    p.d (g i) (g j) ≤ p.width g
  width_star {K S : Type} [Field K] (p : Price K S)
    {I : Type} [Fintype I] (g : I → S) (a : S) :
    p.width g ≤ ∑ i, p.d a (g i)
  cost {K S : Type} [Field K] (p : Price K S)
    (r : Raw K S) {I : Type} [Finite I] (g : I → S) (h : r.lay.supp ⊆ Set.range g) :
    p r.obj ≤ p.width g * bits r.X
  colocate {K S T : Type} [Field K] (p : Price K T)
    (x : Obj K S) (a : T) : p (Obj.map (fun _ => a) x) = 0
  move {K S T : Type} [Field K] (p : Price K T)
    (r : Raw K S) (s : Finset S) (hs : r.lay.supp ⊆ s) (f g : S → T) :
    p (Obj.map f r.obj) ≤ p (Obj.map g r.obj) + (∑ i ∈ s, p.d (f i) (g i)) * bits r.X
variable [Laws]
lemma compare_one [Finite S] [Nonempty S]
    (x y : Obj K S) (hne : x ≠ 0) (hne' : y ≠ 0)
    (h : ∀ p : Price K S, p x ≤ p y) :
    AsymptoticOrder {x} {y} :=
  Laws.compare _ _ (Set.finite_singleton _) ⟨_,rfl,hne⟩ (Set.finite_singleton _) ⟨_,rfl,hne'⟩
    (by rintro p _ rfl; exact ⟨_,rfl,h p⟩)
lemma buy_of_prices [Finite S] [Nonempty S] (x : Obj K S)
    (V : Set (Obj K S)) (hV : V.Finite) (hl : Live V)
    (h : ∀ p : Price K S, ∃ y ∈ V, p x ≤ p y) :
    AsymptoticSpan x V := by
  have t := Laws.compare ({x,1} : Set (Obj K S)) V
    ((Set.finite_singleton _).insert _) ⟨1,by simp,one_ne_zero⟩ hV hl
    (by
      rintro p _ (rfl | rfl)
      · exact h p
      · obtain ⟨y,hy,_⟩ := hl
        exact ⟨y,hy,p.one.le.trans (p.nonneg y)⟩)
  have e : ⇑(Obj.map id) = id (α := Obj K S) := funext Obj.map_id
  specialize t S id 1 x
  rw [e, Set.image_id, pow_one] at t
  specialize t (by simp) 1 x (by rw [one_mul]; exact Obj.Res.refl x)
  simpa using t
omit [Laws] in
lemma Price.mono_context (p : Price K S)
    (x y : Obj K S) (hy : y ≠ 0)
    (h : ∀ {T} [Finite T] [Nonempty T] (f : S → T) (m : ℕ) (s z : Obj K T),
      (s * Obj.map f x ^ m).Res z → AsymptoticSpan z {s * Obj.map f y ^ m}) :
    p x ≤ p y := by
  have t : AsymptoticOrder {x} {y} := by
    intro T _ _ f m
    rw [Set.image_singleton, Set.image_singleton, Set.singleton_pow, Set.singleton_pow]
    rintro _ rfl s z g
    rw [Set.singleton_mul_singleton]
    exact h _ _ _ _ g
  obtain ⟨_,rfl,b⟩ := p.tx (Set.finite_singleton _) ⟨_,rfl,hy⟩ t
  exact b
namespace Price
variable (p : Price K S)
omit [Laws] in
lemma d_nonneg (a b) : 0 ≤ p.d a b := p.nonneg _
omit [Laws] in
lemma width_nonneg [Finite I] (g : I → S) : 0 ≤ p.width g := p.nonneg _
lemma add_le [Finite X] (L : Layout S X) (t u : X → K)
    {I} [Finite I] (g : I → S) (h : L.supp ⊆ Set.range g) :
    p (Raw.of L (t + u)).obj ≤ max (p (Raw.of L t).obj) (p (Raw.of L u).obj) + p.width g := by
  obtain ⟨j,b⟩ := Laws.summation p L (fun b : Bool => if b then t else u) g h
  have e : bits Bool = 1 := by norm_num [bits]
  rw [e,mul_one] at b
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true] at b
  apply b.trans
  split
  · gcongr; exact le_max_left _ _
  · gcongr; exact le_max_right _ _
end Price
lemma obj_motion [Fintype S] (x : Obj K S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T} (p : Price K T) (f g : S → T),
      p (Obj.map f x) ≤ p (Obj.map g x) + (∑ i, p.d (f i) (g i)) * C := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  exact ⟨bits r.X, bits_nonneg _, fun p => Laws.move _ r _ (by simp)⟩
end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.Cube.Basic ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Cube
open Tensor
open TensorPrice
open Filter Topology
open scoped Classical BigOperators
variable {K S : Type} [Field K]
public structure Outline (H : Price K Plane) where
  B : Type
  [fintype : Fintype B]
  [nonempty : Nonempty B]
  b : B → Plane
  unit : ∃ i j, dist (b i) (b j) = 1
  U : Set (Price K B)
  nhds : U ∈ 𝓝 (H.pull b)
  β : ℝ
  nonneg : 0 ≤ β
  C : ℕ
public noncomputable instance _inst_out_fin {H : Price K Plane} (w : Outline H) : Fintype w.B := w.fintype
public noncomputable instance _inst_out_ne {H : Price K Plane} (w : Outline H) : Nonempty w.B := w.nonempty
public structure Device (K S B : Type) [Field K] where
  N : ℕ
  J : ℕ
  Npos : 0 < N
  Jpos : 0 < J
  Tile : Type
  [tiles : Fintype Tile]
  card : Fintype.card Tile = N*J
  X : Type
  [hidden : Fintype X]
  tile : Tile → S → X
  scaffold : Raw K (B ⊕ X)
  live : scaffold.obj ≠ 0
  indicator : ∀ x, scaffold.val x = 0 ∨ scaffold.val x = 1
public noncomputable instance _inst_dev_tiles {K S B : Type} [Field K] (d : Device K S B) : Fintype d.Tile := d.tiles
public noncomputable instance _inst_dev_hidden {K S B : Type} [Field K] (d : Device K S B) : Fintype d.X := d.hidden
public def Device.place {B : Type} (d : Device K S B) (i : d.Tile) :
    Obj K S →*₀ Obj K (B ⊕ d.X) :=
  Obj.map (Sum.inr ∘ d.tile i)
public structure Good {H : Price K Plane} (w : Outline H) (s : S → Plane) (T : Obj K S)
    (L : Finset (Obj K S)) (d : Device K S w.B) : Prop where
  sparse : (Function.support d.scaffold.val).ncard ≤ 2 ^ (w.C * d.J)
  lower (q : Price K (w.B ⊕ d.X)) : q.pull Sum.inl ∈ w.U →
    d.J * (w.β + H.pull s T - 1) ≤
      q d.scaffold.obj + ∑ i, q (d.place i T)
  upper {B' : Type} [Finite B'] (f : w.B → B') (p : Price K B') : p.pull f ∈ w.U →
    ∃ q' : Price K (B' ⊕ d.X), q'.pull Sum.inl = p ∧
      let q := q'.pull (Sum.map f id)
      q d.scaffold.obj ≤ d.J * (w.β + 1) ∧
      ∃ e : d.Tile → ℝ, (∀ i, 0 ≤ e i) ∧ (∑ i, e i) ≤ (d.N:ℝ)*d.J ∧
        ∀ i, ∀ W ∈ L, d.N * q (d.place i W) ≤ H.pull s W + e i
  rough {B' : Type} (f : w.B → B') (p : Price K B') :
    ∃ q' : Price K (B' ⊕ d.X), q'.pull Sum.inl = p ∧
      let q := q'.pull (Sum.map f id)
      q d.scaffold.obj ≤ (w.C:ℝ)*d.J*p.width f ∧
        ∀ i W, q (d.place i W) = 0
public def Square (H : Price K Plane) : Prop :=
  ∀ {S : Type} [Finite S] [Nonempty S] (s : S → Plane)
    (T : Obj K S) (L : Finset (Obj K S)),
    ∃ w : Outline H, ∀ t : ℕ, ∃ d : Device K S w.B, t ≤ d.N ∧ Good w s T L d
public def Amplification : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ),
    ∃ H : Price K Plane, H.d = dist ∧ Square H ∧
      ∃ v : Flat.Profile, v.Tight ∧ PeriodRelations.Score.Conic v ∧
        ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (T : X → K),
          v.ρ L (σ ∘ T) = H.ρ (Raw.of L T).obj
end OAI.NumberTheory.Transcendence.Schanuel.Cube
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Duality ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor
open scoped Classical
open Filter Topology
open scoped Pointwise
variable {K S S' I X : Type} [Field K]
section ShortEntry
variable {x y : K} {a b : ℝ}
lemma ShortEntry.mono (h : ShortEntry a x) (g : a ≤ b) : ShortEntry b x :=
  fun k => ⟨(h k).1, fun σ => ((h k).2 σ).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) g)⟩
lemma ShortEntry.mul (h : ShortEntry a x) (g : ShortEntry b y) : ShortEntry (a+b) (x*y) :=
  fun k => ⟨(h k).1.mul (g k).1, fun σ => by
    rw [map_mul,norm_mul,Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul ((h k).2 σ) ((g k).2 σ) (norm_nonneg _) (by positivity)⟩
lemma ShortEntry.one : ShortEntry 0 (1 : K) := fun _ => ⟨isIntegral_one,by simp⟩
lemma ShortEntry.zero (a) : ShortEntry a (0 : K) :=
  fun _ => ⟨isIntegral_zero,fun _ => by simp only [map_zero,norm_zero]; positivity⟩
lemma ShortEntry.int (n : ℤ) (h : |(n:ℝ)| ≤ 2^a) : ShortEntry a (n : K) :=
  fun _ => ⟨isIntegral_intCast _,fun _ => by simpa using h⟩
lemma ShortEntry.sum [Fintype I] (f : I → K) (h : ∀ i, ShortEntry a (f i)) :
    ShortEntry (bits I + a) (∑ i, f i) := by
  intro k
  refine ⟨IsIntegral.sum _ (fun i _ => (h i k).1), fun σ => ?_⟩
  rw [map_sum,Real.rpow_add (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ ∑ _ : I, (2:ℝ)^a :=
      (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => (h i k).2 σ)
    _ = _ * _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (card_le_rpow_bits I) (by positivity)
end ShortEntry
section DualBound
variable {A B : Set (Obj K S)} {c b c' b' : ℝ}
variable {x : Obj K S}
lemma DualBound.tests (h : DualBound A c b x) (r : Raw K S) [Fintype r.X]
    (he : r.obj = x) : Tests A c b r.lay r.val :=
  h _ _ _ he
lemma Tests.zero (A : Set (Obj K S)) (c b : ℝ) [Fintype X] (L : Layout S X) :
    Tests A c b L (0 : X → K) :=
  ⟨∅,by simpa using Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) b,by simp,by simp⟩
lemma DualBound.zero (A : Set (Obj K S)) (c b : ℝ) : DualBound A c b 0 := by
  intro X _ L t e
  have : t = 0 := Raw.obj_zero.mp e
  rw [this]
  exact Tests.zero ..
lemma Tests.of_family {J : Type*} [Fintype X] {L : Layout S X} {t : X → K}
    (u : Finset J) (w : J → X → K)
    (hb : (u.card : ℝ) ≤ 2^b)
    (hw : ∀ i ∈ u, (Raw.of L (w i)).obj ∈ A)
    (h : ∀ f : X → K, (∀ x, ShortEntry c (f x)) →
      (∀ i ∈ u, ∑ x, f x * w i x = 0) → ∑ x, f x * t x = 0) :
    Tests A c b L t := by
  refine ⟨u.image w,(Nat.cast_le.mpr Finset.card_image_le).trans hb,
    ?_,fun f ht g => h f ht fun _ hi => g _ (Finset.mem_image_of_mem _ hi)⟩
  intro z hz
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
  exact hw _ hi
lemma Tests.ticket [Fintype X] {L : Layout S X} {t : X → K}
    (h : Tests A c b L t) : DualBound A c b (Raw.of L t).obj := by
  intro Y fy M s he
  by_cases z : (Raw.of M s).obj = 0
  · exact DualBound.zero A c b _ M s z
  obtain ⟨e,hl,hv⟩ := Raw.iso_of he z
  change Y ≃ X at e
  change M.Local L e at hl
  change ∀ y, s y = t (e y) at hv
  obtain ⟨W,hb,hw,h⟩ := h
  refine Tests.of_family W (fun w y => w (e y)) hb ?_ ?_
  · intro w hwi
    have eq : (Raw.of M (fun y => w (e y))).obj = (Raw.of L w).obj :=
      Raw.obj_eq.mpr (.inl ⟨e,hl,fun _ => rfl⟩)
    rw [eq]
    exact hw _ hwi
  · intro f ht g
    simp_rw [hv]
    rw [← e.symm.sum_comp]
    simp only [Equiv.apply_symm_apply]
    refine h _ (fun _ => ht _) ?_
    intro w hwi
    rw [← e.sum_comp]
    simpa using g _ hwi
lemma ticket_obj [Fintype X] (L : Layout S X) (t : X → K) :
    DualBound A c b (Raw.of L t).obj ↔ Tests A c b L t :=
  ⟨fun h => h _ _ _ rfl, Tests.ticket⟩
lemma DualBound.refl (h : x ∈ A) (c : ℝ) : DualBound A c 0 x :=
  fun _ _ _ t e => ⟨{t},by simp,by simpa [e],fun _ _ g => g _ (by simp)⟩
lemma DualBound.mono (h : DualBound A c b x)
    (hab : A ⊆ B) (hc : c' ≤ c) (hb : b ≤ b') :
    DualBound B c' b' x := by
  intro X _ L t e
  obtain ⟨W,hw,hA,g⟩ := h _ _ _ e
  exact ⟨W,hw.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hb),
    fun _ hw => hab (hA _ hw), fun f ht => g f (fun x => (ht x).mono hc)⟩
lemma DualBound.prune (h : DualBound A c b x)
    (g : ∀ y ∈ A, y ≠ 0 → y.supp ⊆ x.supp → y ∈ B) :
    DualBound B c b x := by
  by_cases z : x = 0
  · exact z.symm ▸ DualBound.zero B c b
  intro X _ L t e
  obtain ⟨W,hw,hA,h⟩ := h _ _ _ e
  refine ⟨W.filter (· ≠ 0),
    (Nat.cast_le.mpr (Finset.card_filter_le ..)).trans hw,
    ?_,fun f ht r => h f ht ?_⟩
  · intro w hwi
    obtain ⟨hm,hz⟩ := Finset.mem_filter.mp hwi
    refine g _ (hA _ hm) (Raw.obj_ne.mpr hz) ?_
    subst x
    rw [Obj.supp_obj z]
    exact Obj.supp_obj_le _
  · intro w hm
    by_cases hz : w = 0
    · simp [hz]
    · exact r w (Finset.mem_filter.mpr ⟨hm,hz⟩)
lemma Tests.mono [Fintype X] {L : Layout S X} {t : X → K}
    (h : Tests A c b L t) (hab : A ⊆ B) (hc : c' ≤ c) (hb : b ≤ b') :
    Tests B c' b' L t :=
  (h.ticket.mono hab hc hb) _ _ _ rfl
lemma Tests.trans [Fintype X] {L : Layout S X} {t : X → K}
    (h : Tests A c b L t)
    (g : ∀ w, (Raw.of L w).obj ∈ A → Tests B c b' L w) :
    Tests B c (b+b') L t := by
  obtain ⟨W,hw,hA,h⟩ := h
  choose W' hw' hB hg using fun w : W => g w (hA w w.prop)
  refine ⟨Finset.univ.biUnion W',?_, ?_,fun f ht r => h f ht ?_⟩
  · rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
    refine (Nat.cast_le.mpr Finset.card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    refine (Finset.sum_le_card_nsmul _ _ _ (fun w _ => hw' w)).trans ?_
    simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right hw
      (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) b')
  · intro z hz
    obtain ⟨w,_,h⟩ := Finset.mem_biUnion.mp hz
    exact hB w _ h
  · intro w hm
    exact hg ⟨w,hm⟩ f ht fun z hz => r z (Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,hz⟩)
lemma DualBound.trans (h : DualBound A c b x)
    (g : ∀ y ∈ A, DualBound B c b' y) :
    DualBound B c (b+b') x := by
  intro X _ L t e
  exact (h _ _ _ e).trans fun _ hw => g _ hw _ _ _ rfl
lemma Tests.of_sum {I : Type*} [Fintype X] (L : Layout S X) (t : X → K)
    (u : Finset I) (w : I → X → K) (d : I → K)
    (hb : (u.card : ℝ) ≤ 2^b)
    (e : ∀ i, t i = ∑ j ∈ u, d j * w j i)
    (h : ∀ j ∈ u, (Raw.of L (w j)).obj ∈ A) :
    Tests A c b L t := by
  refine Tests.of_family u w hb h ?_
  intro f _ g
  simp only [e, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj => ?_
  simp_rw [mul_left_comm (f _) (d j)]
  rw [← Finset.mul_sum,g _ hj,mul_zero]
lemma DualBound.map (h : DualBound A c b x) (f : S → S') :
    DualBound (Obj.map f '' A) c b (Obj.map f x) := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  change DualBound _ _ _ (Raw.of (r.lay.map f) r.val).obj
  refine Tests.ticket ?_
  obtain ⟨W,hw,hA,hg⟩ := h.tests r rfl
  exact ⟨W,hw,fun w hm => ⟨_,hA w hm,rfl⟩,hg⟩
end DualBound
section
variable {A B : Alpha K S} {x y : Obj K S} {m n : ℕ}
lemma word_single (h : (m,x) ∈ A) (hm : 0 < m) : x ∈ Words A m :=
  ⟨Unit, inferInstance, fun _ => m, fun _ => x, fun _ => hm, fun _ => h, by simp, by simp⟩
lemma word_mul (h : x ∈ Words A m) (g : y ∈ Words A n) :
    x*y ∈ Words A (m+n) := by
  obtain ⟨I,_,l,w,hl,hw,rfl,rfl⟩ := h
  obtain ⟨J,_,l',w',hl',hw',rfl,rfl⟩ := g
  exact ⟨I ⊕ J,inferInstance,Sum.elim l l',Sum.elim w w',
    Sum.rec hl hl',Sum.rec hw hw',by simp,by simp⟩
lemma word_one : (1 : Obj K S) ∈ Words A 0 :=
  ⟨Empty,inferInstance,Empty.elim,Empty.elim,fun i => i.elim,fun i => i.elim,by simp,by simp⟩
lemma word_pow (h : x ∈ Words A m) (n : ℕ) : x^n ∈ Words A (m*n) := by
  induction n with
  | zero => rw [pow_zero,mul_zero]; exact word_one
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact word_mul ih h
lemma words_mul (A : Alpha K S) (m n : ℕ) :
    Words A m * Words A n ⊆ Words A (m+n) := by
  rintro _ ⟨_,h,_,g,rfl⟩; exact word_mul h g
lemma words_mono (h : A ⊆ B) : Words A n ⊆ Words B n :=
  fun _ ⟨I,_,l,w,hl,hw,h1,h2⟩ =>
    ⟨I,inferInstance,l,w,hl,fun i => h (hw i),h1,h2⟩
lemma word_induction {p : ℕ → Obj K S → Prop} (h : x ∈ Words A n)
    (one : p 0 1)
    (atom : ∀ m x, 0 < m → (m,x) ∈ A → p m x)
    (mul : ∀ m x n y, p m x → p n y → p (m+n) (x*y)) : p n x := by
  obtain ⟨I,_,l,w,hl,hw,rfl,rfl⟩ := h
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simpa
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    exact mul _ _ _ _ (atom _ _ (hl i) (hw i)) ih
lemma word_prod {J : Type*} (s : Finset J) (l : J → ℕ) (w : J → Obj K S)
    (h : ∀ i ∈ s, w i ∈ Words A (l i)) :
    (∏ i ∈ s, w i) ∈ Words A (∑ i ∈ s, l i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.prod_empty]; exact word_one
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    simp only [Finset.forall_mem_insert] at h
    exact word_mul h.1 (ih h.2)
public def Alpha.generators (A : Alpha K S) : Set (Multiplicative ℕ × Obj K S) :=
  (fun p => (Multiplicative.ofAdd p.1,p.2)) '' (A ∩ {p | 0 < p.1})
lemma Alpha.generators_finite (h : A.Finite) : A.generators.Finite :=
  (h.inter_of_left _).image _
lemma words_iff :
    x ∈ Words A m ↔ (Multiplicative.ofAdd m,x) ∈ Submonoid.closure A.generators := by
  constructor
  · intro h
    refine word_induction (p := fun m x => (Multiplicative.ofAdd m, x) ∈ Submonoid.closure A.generators) h ?_ ?_ ?_
    · exact Submonoid.one_mem _
    · exact fun i x hi hx => Submonoid.subset_closure ⟨(i,x),⟨hx,hi⟩,rfl⟩
    · exact fun _ _ _ _ h g => Submonoid.mul_mem _ h g
  · intro h
    refine Submonoid.closure_induction (motive := fun i _ => i.2 ∈ Words A i.1.toAdd) ?_ ?_ ?_ h
    · rintro _ ⟨⟨i,x⟩,⟨hx,hi⟩,rfl⟩
      exact word_single hx hi
    · exact word_one
    · exact fun _ _ _ _ h g => word_mul h g
lemma words_zero (A : Alpha K S) : Words A 0 = {1} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr word_one)
  rintro x ⟨I,_,l,w,hl,_,h,rfl⟩
  have : IsEmpty I :=
    ⟨fun i => (hl i).ne' (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => Nat.zero_le _)|>.mp h i (Finset.mem_univ _))⟩
  simp
lemma words_empty (hm : 0 < m) : Words (∅ : Alpha K S) m = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro x ⟨I,_,l,w,_,hw,rfl,rfl⟩
  have : IsEmpty I := ⟨hw⟩
  simp at hm
lemma word_union (h : x ∈ Words (A ∪ B) m) :
    ∃ i j, i+j=m ∧ x ∈ Words A i * Words B j := by
  refine word_induction (p := fun m x => ∃ i j, i + j = m ∧ x ∈ Words A i * Words B j) h ?_ ?_ ?_
  · exact ⟨_,_,zero_add _,_,word_one,_,word_one,one_mul _⟩
  · rintro n x hn (g|g)
    · exact ⟨_,_,add_zero _,_,word_single g hn,_,word_one,mul_one _⟩
    · exact ⟨_,_,zero_add _,_,word_one,_,word_single g hn,one_mul _⟩
  · rintro _ _ _ _ ⟨i,j,rfl,a,ha,b,hb,rfl⟩ ⟨k,l,rfl,c,hc,d,hd,rfl⟩
    exact ⟨i+k,j+l,add_add_add_comm ..,_,word_mul ha hc,_,word_mul hb hd,mul_mul_mul_comm ..⟩
lemma word_singleton (h : x ∈ Words {(n,y)} m) :
    ∃ k ≤ m, m = n*k ∧ x = y^k := by
  refine word_induction (p := fun m x => ∃ k ≤ m, m = n * k ∧ x = y ^ k) h ?_ ?_ ?_
  · exact ⟨0,le_rfl,(mul_zero _).symm,(pow_zero _).symm⟩
  · intro m x hm hx
    have e := Prod.mk.inj (Set.mem_singleton_iff.mp hx)
    rw [e.1,e.2]
    exact ⟨1,e.1 ▸ hm,(mul_one _).symm,(pow_one _).symm⟩
  · rintro _ _ _ _ ⟨i,hi,rfl,rfl⟩ ⟨j,hj,rfl,rfl⟩
    exact ⟨i+j, Nat.add_le_add hi hj,(mul_add ..).symm,(pow_add ..).symm⟩
lemma goods_of_word {U : Set (Obj K S)} (h : x ∈ Words (Packets U) m) : (m,x) ∈ Packets U := by
  refine word_induction h ?_ (fun _ _ _ h => h) ?_
  · exact ⟨1,by simp,.refl _⟩
  · rintro m x n y ⟨a,ha,g⟩ ⟨b,hb,j⟩
    exact ⟨_,pow_add U m n ▸ Set.mul_mem_mul ha hb,g.mul j⟩
lemma Packets.mono {U V : Set (Obj K S)} (h : U ⊆ V) : Packets U ⊆ Packets V :=
  fun _ ⟨x,hx,g⟩ => ⟨x, Set.pow_subset_pow_left h hx,g⟩
end
section
public def Raw.Light (r : Raw K S) (c : ℝ) : Prop :=
  ∃ d : K, d ≠ 0 ∧ ∀ i, ShortEntry (c - bits r.X) (d * r.val i)
public def Obj.Light (x : Obj K S) (c : ℝ) : Prop :=
  ∃ r : Raw K S, r.obj = x ∧ r.Light c
variable {x y : Obj K S} {a b c : ℝ}
lemma Obj.light_obj {r : Raw K S} : r.obj.Light c ↔ r.Light c := by
  refine ⟨?_,fun h => ⟨r,rfl,h⟩⟩
  rintro ⟨s,e,d,hd,h⟩
  refine ⟨d,hd,fun i => ?_⟩
  rcases Raw.obj_eq.mp e.symm with ⟨f,_,hv⟩|⟨z,_⟩
  · rw [bits_congr f,hv]
    exact h _
  · rw [z,Pi.zero_apply,mul_zero]
    exact ShortEntry.zero _
lemma Obj.Light.mono (h : x.Light a) (hab : a ≤ b) : x.Light b :=
  let ⟨r,e,d,hd,g⟩ := h
  ⟨r,e,d,hd,fun i => (g i).mono (by gcongr)⟩
lemma Obj.Light.zero (a : ℝ) : (0 : Obj K S).Light a :=
  ⟨Raw.zero K S,rfl,1,one_ne_zero,fun i => by rw [one_mul]; exact ShortEntry.zero _⟩
lemma Obj.Light.one : (1 : Obj K S).Light 0 :=
  ⟨Raw.one K S,rfl,1,one_ne_zero,fun _ => by
    change ShortEntry (0 - bits Unit) (1 * (1 : K))
    rw [bits_subsingleton,sub_zero,one_mul]
    exact ShortEntry.one⟩
lemma Obj.Light.mul (h : x.Light a) (g : y.Light b) : (x*y).Light (a+b) := by
  obtain ⟨r,rfl,d,hd,u⟩ := h
  obtain ⟨s,rfl,e,he,v⟩ := g
  refine ⟨r.prod s,rfl,d*e,mul_ne_zero hd he,?_⟩
  rintro ⟨i,j⟩
  have : Nonempty r.X := ⟨i⟩
  have : Nonempty s.X := ⟨j⟩
  change ShortEntry (a+b - bits (r.X × s.X)) ((d*e)*(r.val i * s.val j))
  rw [bits_prod, add_sub_add_comm, mul_mul_mul_comm]
  exact (u i).mul (v j)
lemma Obj.Light.pow (h : x.Light a) (n : ℕ) : (x^n).Light (a*n) := by
  induction n with
  | zero => simpa using (Obj.Light.one (K:=K) (S:=S))
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,mul_add,mul_one]
    exact ih.mul h
open NumberField in
lemma Obj.exists_light (x : Obj K S) : ∃ a : ℝ, 0 ≤ a ∧ x.Light a := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  by_cases k : NumberField K
  swap
  · exact ⟨0,le_rfl,r,rfl,1,one_ne_zero,fun _ h => (k h).elim⟩
  obtain ⟨d,h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (𝓞 K)) r.val
  let D := algebraMap (𝓞 K) K d.val
  have hd : D ≠ 0 :=
    (map_eq_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).not.mpr (nonZeroDivisors.ne_zero d.prop)
  obtain ⟨C,hC⟩ := (Set.finite_range
    (fun j : r.X × (K →+* ℂ) => ‖j.2 (D * r.val j.1)‖)).bddAbove
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ)<2)
  refine ⟨n + bits r.X, add_nonneg (by positivity) (bits_nonneg _), r, rfl, D, hd, ?_⟩
  intro i
  rw [add_sub_cancel_right]
  refine fun _ => ⟨?_,fun σ => ?_⟩
  · obtain ⟨z,hz⟩ := h i
    rw [Algebra.smul_def] at hz
    exact hz ▸ z.prop
  · rw [Real.rpow_natCast]
    exact (hC (Set.mem_range_self (i,σ))).trans hn.le
private lemma pierce [Fintype X] (t : X → K) (W : Finset (X → K))
    (h : ∀ f : X → K, (∀ x, ShortEntry (c+a) (f x)) →
      (∀ w ∈ W, ∑ x, f x * w x = 0) → ∑ x, f x * t x = 0)
    (r : Raw K S) [Fintype r.X] (hr : r.obj.Light a)
    (f : X → r.X → K) (hf : ∀ i j, ShortEntry c (f i j))
    (hw : ∀ w ∈ W, ∑ i, ∑ j, f i j * (w i * r.val j) = 0) :
    ∑ i, ∑ j, f i j * (t i * r.val j) = 0 := by
  obtain ⟨d,hd,g⟩ := Obj.light_obj.mp hr
  let F i := ∑ j, f i j * (d * r.val j)
  have eq (w : X → K) : ∑ i, F i * w i =
      d * ∑ i, ∑ j, f i j * (w i * r.val j) := by
    simp only [F,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
  rw [← eq]
  refine h F (fun i => ?_) (fun w hm => by rw [eq,hw _ hm,mul_zero])
  exact (ShortEntry.sum _ (fun j => (hf i j).mul (g j))).mono (by linarith)
lemma DualBound.mul {A B : Set (Obj K S)} {p q : ℝ}
    (h : DualBound A (c+a) p x) (g : DualBound B (c+b) q y)
    (ha : y.Light a) (hb : ∀ z ∈ A, z.Light b) :
    DualBound (A*B) c (p+q) (x*y) := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨s,rfl⟩ := y.exists_rep
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite s.X
  obtain ⟨U,hu,hm,H⟩ := h.tests r rfl
  obtain ⟨V,hv,hn,G⟩ := g.tests s rfl
  change DualBound _ _ _ (Raw.of (r.lay.prod s.lay) (tmul r.val s.val)).obj
  refine Tests.ticket (Tests.of_family (U ×ˢ V) (fun w => tmul w.1 w.2) ?_ ?_ ?_)
  · rw [Finset.card_product,Nat.cast_mul,Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul hu hv (by positivity) (by positivity)
  · rintro ⟨u,v⟩ e
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp e
    exact Set.mul_mem_mul (hm _ hu) (hn _ hv)
  · intro f hf hw
    rw [Fintype.sum_prod_type]
    refine pierce _ _ H s ha (fun i j => f (i,j)) (fun _ _ => hf _) ?_
    intro u hu
    rw [Finset.sum_comm]
    simp_rw [mul_comm (u _) (s.val _)]
    refine pierce _ _ G (Raw.of r.lay u) (hb _ (hm _ hu))
      (fun j i => f (i,j)) (fun _ _ => hf _) ?_
    intro v hv
    have eq := hw (u,v) (Finset.mem_product.mpr ⟨hu,hv⟩)
    rw [Fintype.sum_prod_type] at eq
    rw [Finset.sum_comm]
    simp_rw [mul_comm (v _) _]
    exact eq
lemma words_light {A : Alpha K S} (h : A.Finite) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ n, ∀ x ∈ Words A n, x.Light (R*n) := by
  choose a _ ha using Obj.exists_light (K:=K) (S:=S)
  obtain ⟨C,hC⟩ := (h.image (fun p => a p.2)).bddAbove
  let R := max 0 C
  have hR : 0 ≤ R := le_max_left ..
  refine ⟨R,hR,fun n x g => ?_⟩
  refine word_induction (p := fun n x => x.Light (R * n)) g ?_ ?_ ?_
  · simpa using (Obj.Light.one (K:=K) (S:=S))
  · intro m x hm hx
    exact (ha x).mono (((hC ⟨(m,x),hx,rfl⟩).trans (le_max_right _ _)).trans
      (le_mul_of_one_le_right hR (by exact_mod_cast hm)))
  · intro _ _ _ _ a b
    rw [Nat.cast_add,mul_add]
    exact a.mul b
end
public def Single (A : Alpha K S) (m : ℕ) (x : Obj K S) (p : ℝ) : Prop :=
  ∃ D : Alpha K S, D.Finite ∧ D ⊆ A ∧ ∀ c, DualBound (Words D m) c p x
public def Complete (A : Alpha K S) : Prop :=
  ∀ m, 0 < m → ∀ x, ∃ p, 0 ≤ p ∧ Single A m x p
namespace Single
variable {A B : Alpha K S} {m n : ℕ} {x y : Obj K S} {p q : ℝ}
lemma mono (h : Single A m x p) (g : A ⊆ B) (l : p ≤ q) : Single B m x q :=
  let ⟨D,f,s,t⟩ := h
  ⟨D,f,s.trans g,fun c => (t c).mono (by rfl) le_rfl l⟩
lemma one (A : Alpha K S) : Single A 0 1 0 :=
  ⟨∅,Set.finite_empty,Set.empty_subset _,DualBound.refl word_one⟩
lemma zero (A : Alpha K S) (m : ℕ) (p : ℝ) : Single A m 0 p :=
  ⟨∅,Set.finite_empty,Set.empty_subset _, fun _ => DualBound.zero _ _ _⟩
lemma atom (h : (m,x) ∈ A) (hm : 0 < m) : Single A m x 0 :=
  ⟨{(m,x)},Set.finite_singleton _,Set.singleton_subset_iff.mpr h,
    DualBound.refl (word_single rfl hm)⟩
lemma mul (h : Single A m x p) (g : Single A n y q) :
    Single A (m+n) (x*y) (p+q) := by
  obtain ⟨D,f,s,t⟩ := h
  obtain ⟨E,f',s',t'⟩ := g
  obtain ⟨_,_,ha⟩ := y.exists_light
  obtain ⟨_,_,hb⟩ := words_light f
  refine ⟨D ∪ E,f.union f',Set.union_subset s s',fun c =>
    ((t _).mul (c := c) (t' _) ha (hb m)).mono ?_ le_rfl le_rfl⟩
  rintro _ ⟨_,a,_,b,rfl⟩
  exact word_mul (words_mono Set.subset_union_left a)
    (words_mono Set.subset_union_right b)
lemma word (h : x ∈ Words A m) : Single A m x 0 := by
  refine word_induction h (one _) (fun _ _ hm h => atom h hm)
    (fun _ _ _ _ h g => ?_)
  simpa using h.mul g
lemma pow (h : Single A m x p) (n : ℕ) : Single A (m*n) (x^n) (p*n) := by
  induction n with
  | zero => simpa using one A
  | succ n ih =>
    rw [Nat.mul_succ,pow_succ,Nat.cast_succ,mul_add,mul_one]
    exact ih.mul h
lemma powers (h : Single A m x p) :
    ∃ D : Alpha K S, D.Finite ∧ D ⊆ A ∧
      ∀ n c, DualBound (Words D (m*n)) c (p*n) (x^n) := by
  obtain ⟨D,f,s,t⟩ := h
  obtain ⟨_,_,ha⟩ := x.exists_light
  obtain ⟨_,_,hb⟩ := words_light f
  refine ⟨D,f,s,?_⟩
  intro n
  induction n with
  | zero =>
    rw [pow_zero,mul_zero,Nat.cast_zero,mul_zero]
    exact DualBound.refl word_one
  | succ n ih =>
    intro c
    rw [pow_succ,Nat.mul_succ,Nat.cast_succ,mul_add,mul_one]
    exact ((ih _).mul (t _) ha (hb _)).mono (words_mul ..) le_rfl le_rfl
lemma of_finite {U : Set (Obj K S)}
    (hf : U.Finite) (h : ∀ c, DualBound U c p x)
    (g : ∀ z ∈ U, Single A m z q) :
    Single A m x (p+q) := by
  choose D f s t using fun i : U => g i i.prop
  let : Finite U := hf
  refine ⟨⋃ i, D i, Set.finite_iUnion f, Set.iUnion_subset s,fun c =>
    (h c).trans fun z hz =>
      (t ⟨z,hz⟩ c).mono (words_mono (Set.subset_iUnion _ _)) le_rfl le_rfl⟩
lemma of_sum [Finite X] (L : Layout S X) (t : X → K)
    [Fintype I] (w : I → X → K) (d : I → K)
    (e : ∀ i, t i = ∑ j, d j * w j i)
    (h : ∀ j, Single A m (Raw.of L (w j)).obj q) :
    Single A m (Raw.of L t).obj (bits I + q) := by
  let := Fintype.ofFinite X
  exact of_finite (Set.finite_range (fun j => (Raw.of L (w j)).obj)) (fun c =>
    Tests.ticket (Tests.of_sum L t Finset.univ w d (by simpa using card_le_rpow_bits I)
      e (fun j _ => Set.mem_range_self j))) (by rintro _ ⟨j,rfl⟩; exact h j)
end Single
lemma complete_of_basis {A : Alpha K S}
    (h : ∀ m, 0 < m → ∀ {X} [Finite X] (L : Layout S X) i,
      ∃ d : K, d ≠ 0 ∧ (m, (Raw.of L (fun j => if j = i then d else 0)).obj) ∈ A) :
    Complete A := by
  intro m hm x
  obtain ⟨r,rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  choose d hd hmem using h m hm r.lay
  refine ⟨bits r.X + 0,add_nonneg (bits_nonneg _) le_rfl,
    Single.of_sum r.lay r.val _ (fun i => r.val i / d i) ?_
      (fun i => Single.atom (hmem i) hm)⟩
  intro i
  simp [hd]
lemma Live.complete {V : Set (Obj K S)} (h : Live V) :
    Complete (Packets V) := by
  obtain ⟨x,hx,z⟩ := h
  refine complete_of_basis ?_
  intro m _ X _ L i
  exact ⟨1,one_ne_zero,x^m,Set.pow_mem_pow hx,
    Obj.Res.pure (pow_ne_zero _ z)
      (Layout.pure_eq (M := L) L.local_id (fun _ _ _ _ => L.refl _ _))⟩
lemma Obj.leftInverse_map {f : S → S'} {g : S' → S}
    (h : Function.LeftInverse g f) :
    Function.LeftInverse (Obj.map (K:=K) g) (Obj.map f) :=
  fun x => by rw [Obj.map_map, h.id, Obj.map_id]
public def Alpha.pre (A : Alpha K S') (f : S → S') : Alpha K S :=
  {p | (p.1,Obj.map f p.2) ∈ A}
lemma Alpha.finite_pre {A : Alpha K S'} {f : S → S'} {g : S' → S}
    (ha : A.Finite) (h : Function.LeftInverse g f) : (A.pre f).Finite := by
  refine (ha.image (fun p => (p.1,Obj.map g p.2))).subset ?_
  rintro ⟨n,x⟩ hx
  exact ⟨(n,Obj.map f x),hx, Prod.ext rfl (Obj.leftInverse_map h _)⟩
lemma word_unmap {f : S → S'} {g : S' → S}
    (h : Function.LeftInverse g f)
    {x : Obj K S} (hx : x ≠ 0) {A : Alpha K S'} {m : ℕ}
    (w : Obj.map f x ∈ Words A m) : x ∈ Words (A.pre f) m := by
  obtain ⟨I,_,l,o,hl,ho,len,e⟩ := w
  refine ⟨I,inferInstance,l,fun i => Obj.map g (o i),hl,?_,len,
    by rw [← map_prod,e]; exact Obj.leftInverse_map h _⟩
  intro i
  have sup : (o i).supp ⊆ (Obj.map f x).supp :=
    Obj.supp_of_dvd (by simpa using hx)
      (by rw [← e]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ _))
  rw [Obj.supp_map] at sup
  have fi : Set.EqOn (f ∘ g) id (o i).supp := by
    intro a ha
    obtain ⟨_,_,rfl⟩ := sup ha
    exact congrArg f (h _)
  change (l i,Obj.map f (Obj.map g (o i))) ∈ A
  rw [Obj.map_map,Obj.map_congr fi,Obj.map_id]
  exact ho _
lemma DualBound.unmap {A : Set (Obj K S')} {B : Set (Obj K S)}
    {x : Obj K S} {f : S → S'} {c b : ℝ}
    (t : DualBound A c b (Obj.map f x))
    (g : ∀ y : Obj K S, y ≠ 0 → Obj.map f y ∈ A → y ∈ B) :
    DualBound B c b x := by
  let D := {y | Obj.map f y ∈ A}
  have u : DualBound D c b x :=
    fun _ _ L w e => t _ (L.map f) w (congrArg (Obj.map f) e)
  exact u.prune fun y h z _ => g y z h
lemma DualBound.word_unmap {f : S → S'} {g : S' → S}
    (h : Function.LeftInverse g f)
    {x : Obj K S} {A : Alpha K S'} {m : ℕ} {c b : ℝ}
    (t : DualBound (Words A m) c b (Obj.map f x)) :
    DualBound (Words (A.pre f) m) c b x :=
  t.unmap (fun _ z => TensorPrice.word_unmap h z)
end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Composition ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor
open scoped Classical
open Filter Topology
open scoped Pointwise
variable {K S S' I X : Type} [Field K]
variable {A B C : Alpha K S} {r : ℝ} {m : ℕ} {x : Obj K S}
public def Rate (A : Alpha K S) (m : ℕ) (x : Obj K S) (r : ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
    ∃ D : Alpha K S, D.Finite ∧ D ⊆ A ∧
      ∀ᶠ n in atTop,
        DualBound (Words D (m*n)) (c * (m*n : ℕ)) ((r+ε) * (m*n : ℕ)) (x^n)
public def Elastic (A B : Alpha K S) (r : ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
    ∃ D : Alpha K S, D.Finite ∧ D ⊆ A ∧
      ∀ᶠ N : ℕ in atTop, ∀ n ≤ N, ∀ x ∈ Words B n,
        DualBound (Words D n) (c*N) (r*n + ε*N) x
lemma Elastic.empty (A : Alpha K S) (r : ℝ) : Elastic A ∅ r := by
  intro c _ ε he
  refine ⟨∅,Set.finite_empty,Set.empty_subset _,Eventually.of_forall ?_⟩
  intro N n _ x h
  cases n with
  | succ n =>
    rw [words_empty (Nat.succ_pos _)] at h
    exact h.elim
  | zero =>
    simp only [words_zero,Set.mem_singleton_iff] at h
    subst x
    rw [Nat.cast_zero,mul_zero,zero_add]
    exact (DualBound.refl word_one _).mono Set.Subset.rfl le_rfl (by positivity)
lemma Elastic.union (h : Elastic A B r) (g : Elastic A C r) (hf : C.Finite) :
    Elastic A (B ∪ C) r := by
  obtain ⟨a,ha,light⟩ := words_light hf
  intro c hc ε he
  obtain ⟨D,fd,sd,t⟩ := h (c+a) (by positivity) (ε/2) (by positivity)
  obtain ⟨b,hb,l⟩ := words_light fd
  obtain ⟨E,fe,se,u⟩ := g (c+b) (by positivity) (ε/2) (by positivity)
  refine ⟨D ∪ E,fd.union fe,Set.union_subset sd se,?_⟩
  filter_upwards [t,u] with N t u
  intro n hn x hx
  obtain ⟨i,j,rfl,y,hy,z,hz,rfl⟩ := word_union hx
  have hi : i ≤ N := by omega
  have hj : j ≤ N := by omega
  specialize t i hi y hy
  specialize u j hj z hz
  rw [add_mul] at t u
  refine (t.mul u ((light _ _ hz).mono (by gcongr))
    (fun _ h => (l _ _ h).mono (by gcongr))).mono ?_ le_rfl ?_
  · rintro _ ⟨_,p,_,q,rfl⟩
    exact word_mul (words_mono Set.subset_union_left p)
      (words_mono Set.subset_union_right q)
  · rw [Nat.cast_add]
    apply le_of_eq; ring
lemma Rate.elastic (h : Rate A m x r) (hc : Complete A)
    (hm : 0 < m) (hr : 0 ≤ r) : Elastic A {(m,x)} r := by
  intro c hpos ε he
  obtain ⟨p,hp,u⟩ := hc m hm x
  obtain ⟨E,fe,se,e⟩ := u.powers
  obtain ⟨M,hM⟩ := exists_nat_gt (p/ε)
  rw [div_lt_iff₀ he, mul_comm _ ε] at hM
  have hMp : 0 < M := Nat.pos_of_ne_zero (by rintro rfl; simp at hM; linarith)
  obtain ⟨D,fd,sd,d⟩ := h (c*M) (by positivity) ε he
  obtain ⟨N₀,d'⟩ := eventually_atTop.1 d
  refine ⟨D ∪ E,fd.union fe,Set.union_subset sd se,?_⟩
  filter_upwards [eventually_ge_atTop (M*N₀)] with N hN
  intro n hn y hy
  obtain ⟨k,hk,rfl,rfl⟩ := word_singleton hy
  rcases le_total (M*k) N with z|z
  · refine (e k _).mono (words_mono Set.subset_union_right) le_rfl ?_
    calc
      _ ≤ ε * M * k := by gcongr
      _ = ε * (M*k : ℕ) := by push_cast; ring
      _ ≤ ε * N := by gcongr
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · have big := Nat.le_of_mul_le_mul_left (hN.trans z) hMp
    refine (d' k big).mono (words_mono Set.subset_union_left) ?_ ?_
    · rw [mul_assoc, ← Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (z.trans (Nat.mul_le_mul_left _ hk))) hpos.le
    · rw [add_mul]
      gcongr
lemma elastic_of (hc : Complete A) (hr : 0 ≤ r)
    (hf : B.Finite) (h : ∀ m x, (m,x) ∈ B → 0 < m → Rate A m x r) :
    Elastic A B r := by
  induction B,hf using Set.Finite.induction_on with
  | empty => exact Elastic.empty A r
  | @insert p B _ hf ih =>
    obtain ⟨m,x⟩ := p
    specialize ih (fun m y hy => h m y (Set.mem_insert_of_mem _ hy))
    rcases Nat.eq_zero_or_pos m with z|hm
    · subst m
      intro c hc ε he
      obtain ⟨D,f,s,t⟩ := ih c hc ε he
      refine ⟨D,f,s,?_⟩
      filter_upwards [t] with N t
      rintro n hn y ⟨I,fi,l,w,hl,hw,rfl,rfl⟩
      refine t _ hn _ ⟨I,fi,l,w,hl,fun i => ?_,rfl,rfl⟩
      rcases hw i with e|e
      · exact ((hl i).ne' (Prod.mk.inj e).1).elim
      · exact e
    · rw [← Set.singleton_union]
      exact ((h _ _ (Set.mem_insert _ _) hm).elastic hc hm hr).union ih hf
lemma rate_multiples (hc : Complete A) (hm : 0 < m)
    (h : ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
      ∃ J : ℕ, 0 < J ∧ ∃ D : Alpha K S, D.Finite ∧ D ⊆ A ∧
        ∀ᶠ n in atTop,
          DualBound (Words D (m*(J*n))) (c * (m*(J*n) : ℕ)) (ε * (m*(J*n) : ℕ)) (x^(J*n))) :
    Rate A m x 0 := by
  obtain ⟨p,hp,u⟩ := hc m hm x
  obtain ⟨E,fe,se,v⟩ := u.powers
  obtain ⟨a,ha,la⟩ := x.exists_light
  intro c hc ε he
  obtain ⟨J,hJ,D,fd,sd,t⟩ := h (2*c+a) (by positivity) (ε/2) (by positivity)
  obtain ⟨b,_,lb⟩ := words_light fd
  obtain ⟨n₀,t'⟩ := eventually_atTop.1 t
  obtain ⟨M,hM⟩ := exists_nat_gt ((p*J)/(ε/2))
  rw [div_lt_iff₀ (by positivity : 0 < ε/2), mul_comm _ (ε/2)] at hM
  refine ⟨D ∪ E,fd.union fe,Set.union_subset sd se,?_⟩
  filter_upwards [eventually_ge_atTop (n₀*J),eventually_ge_atTop J,eventually_ge_atTop M]
    with N hn hn' hm'
  obtain ⟨n,i,hni,hi,hmin,hpos⟩ :
      ∃ n i, N = J*n + i ∧ i < J ∧ n₀ ≤ n ∧ 0 < n :=
    ⟨N/J,N%J,(Nat.div_add_mod _ _).symm,Nat.mod_lt _ hJ,
      (Nat.le_div_iff_mul_le hJ).mpr hn, Nat.div_pos hn' hJ⟩
  subst N
  let L := m * (J*n+i)
  have bound : i ≤ J*n := le_trans hi.le (Nat.le_mul_of_pos_right _ hpos)
  rw [pow_add,zero_add]
  have prec :
      c * L + a * i ≤ (2*c+a) * (m * (J*n) : ℕ) := by
    rw [add_mul]
    apply add_le_add
    · have g : L ≤ 2 * (m * (J*n)) := by
        rw [two_mul, ← Nat.mul_add]
        exact Nat.mul_le_mul_left _ (Nat.add_le_add_left bound _)
      rw [mul_comm 2 c,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hc.le
      exact_mod_cast g
    · exact mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (bound.trans (Nat.le_mul_of_pos_left _ hm))) ha
  refine (((t' n hmin).mono Set.Subset.rfl prec le_rfl).mul (v i _)
    (la.pow i) (lb _)).mono ?_ le_rfl ?_
  · rw [Nat.mul_add]
    rintro _ ⟨_,g,_,k,rfl⟩
    exact word_mul (words_mono Set.subset_union_left g)
      (words_mono Set.subset_union_right k)
  · calc
      _ ≤ ε/2 * L + ε/2 * L := by
        apply add_le_add
        · unfold L
          gcongr; omega
        · refine le_trans (b := p*J) (by gcongr) (hM.le.trans ?_)
          have : M ≤ L := hm'.trans (Nat.le_mul_of_pos_left _ hm)
          gcongr
      _ = ε * L := by ring
lemma rate_splice (hc : Complete A) (hm : 0 < m)
    (h : ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
      ∃ J : ℕ, 0 < J ∧ ∃ B : Alpha K S, B.Finite ∧
        (∀ n y, (n,y) ∈ B → 0 < n → Rate A n y ε) ∧
        ∀ᶠ n in atTop,
          DualBound (Words B (m*(J*n))) (c * (m*(J*n) : ℕ)) (ε * (m*(J*n) : ℕ)) (x^(J*n))) :
    Rate A m x 0 := by
  apply rate_multiples hc hm
  intro c hpos ε he
  obtain ⟨J,hJ,B,fb,g,t⟩ := h c hpos (ε/3) (by positivity)
  obtain ⟨D,fd,sd,u⟩ := elastic_of hc (by positivity : 0 ≤ ε/3) fb g
    c hpos (ε/3) (by positivity)
  obtain ⟨N,u'⟩ := eventually_atTop.mp u
  refine ⟨J,hJ,D,fd,sd,?_⟩
  filter_upwards [t,eventually_ge_atTop N] with n tn hn
  have hl : N ≤ m*(J*n) :=
    (hn.trans (Nat.le_mul_of_pos_left _ hJ)).trans (Nat.le_mul_of_pos_left _ hm)
  exact (tn.trans (u' _ hl _ le_rfl)).mono Set.Subset.rfl le_rfl (by apply le_of_eq; ring)
lemma Rate.mono {s : ℝ} (h : Rate A m x r) (f : A ⊆ B) (g : r ≤ s) :
    Rate B m x s := by
  intro c hc ε he
  obtain ⟨D,fd,sd,t⟩ := h c hc ε he
  exact ⟨D,fd,sd.trans f,t.mono fun _ tn => tn.mono Set.Subset.rfl le_rfl (by gcongr)⟩
lemma Single.rate (h : Single A m x (r*m)) : Rate A m x r := by
  intro c _ ε he
  obtain ⟨D,fd,sd,t⟩ := h.powers
  refine ⟨D,fd,sd,Eventually.of_forall fun n =>
    (t _ _).mono Set.Subset.rfl le_rfl ?_⟩
  rw [mul_assoc,Nat.cast_mul]
  gcongr
  linarith
lemma rate_zero (A : Alpha K S) (m : ℕ) : Rate A m 0 0 :=
  (Single.zero _ _ _).rate
lemma rate_of_exact (hc : Complete A) (hm : 0 < m)
    (h : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, 0 < J ∧
      Single A (m*J) (x^J) (ε * (m*J : ℕ))) :
    Rate A m x 0 := by
  apply rate_multiples hc hm
  intro c _ ε he
  obtain ⟨J,hJ,g⟩ := h ε he
  obtain ⟨D,fd,sd,t⟩ := g.powers
  refine ⟨J,hJ,D,fd,sd,Eventually.of_forall fun n => ?_⟩
  rw [← Nat.mul_assoc, pow_mul]
  exact (t _ _).mono Set.Subset.rfl le_rfl (by rw [mul_assoc, ← Nat.cast_mul])
lemma Rate.substitute (h : Rate B m x 0) (hc : Complete A) (hm : 0 < m)
    (g : ∀ n y, (n,y) ∈ B → 0 < n → Rate A n y 0) :
    Rate A m x 0 := by
  apply rate_splice hc hm
  intro c hc ε he
  obtain ⟨D,fd,sd,t⟩ := h c hc ε he
  exact ⟨1,one_pos,D,fd,
    fun n y hy hn => (g n y (sd hy) hn).mono Set.Subset.rfl he.le,
    by simpa only [one_mul,zero_add] using t⟩
variable {U V W : Set (Obj K S)}
lemma buy_iff : AsymptoticSpan x V ↔ Rate (Packets V) 1 x 0 := by
  constructor
  · intro h c _ ε he
    simpa only [one_mul,zero_add] using h c ε he
  · intro h c ε he
    obtain ⟨D,fd,sd,t⟩ := h (max 1 c) (lt_of_lt_of_le one_pos (le_max_left ..)) ε he
    simp only [one_mul,zero_add] at t
    refine ⟨D,fd,sd,t.mono fun _ tn => tn.mono Set.Subset.rfl
      (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) le_rfl⟩
lemma AsymptoticSpan.zero (V : Set (Obj K S)) : AsymptoticSpan 0 V := buy_iff.mpr (rate_zero _ _)
lemma AsymptoticSpan.mono (h : AsymptoticSpan x U) (g : U ⊆ V) : AsymptoticSpan x V :=
  buy_iff.mpr ((buy_iff.mp h).mono (Packets.mono g) le_rfl)
lemma AsymptoticSpan.res (h : ∃ y ∈ V, y.Res x) : AsymptoticSpan x V := by
  rw [buy_iff]
  apply Single.rate
  rw [zero_mul]
  apply Single.atom _ one_pos
  exact show ∃ y ∈ V ^ 1, y.Res x by simpa
public def pad (k : ℕ) (A : Alpha K S) : Alpha K S :=
  (fun p => (k*p.1,p.2)) '' A
lemma words_pad {k : ℕ} (hk : 0 < k) : Words A m ⊆ Words (pad k A) (k*m) := by
  rintro x ⟨I,_,l,w,hl,hw,rfl,rfl⟩
  exact ⟨I,inferInstance,fun i => k*l i,w,fun i => Nat.mul_pos hk (hl i),
    fun i => ⟨_,hw i,rfl⟩,(Finset.mul_sum ..).symm,rfl⟩
lemma AsymptoticSpan.padded (h : AsymptoticSpan x (V ^ m)) (hm : 0 < m) :
    Rate (Packets V) m x 0 := by
  intro c _ ε he
  obtain ⟨D,f,g,t⟩ := h (c*m) (ε*m) (by positivity)
  refine ⟨pad m D, f.image _, ?_, t.mono fun _ tn =>
    tn.mono (words_pad hm) ?_ ?_⟩
  · rintro _ ⟨⟨n,y⟩,hy,rfl⟩
    obtain ⟨z,hz,r⟩ := g hy
    exact show ∃ w ∈ V ^ (m*n), w.Res y from
      ⟨z,by rw [pow_mul]; exact hz,r⟩
  · rw [Nat.cast_mul,mul_assoc]
  · rw [zero_add,mul_assoc,Nat.cast_mul]
lemma AsymptoticSpan.substitute (h : AsymptoticSpan x U) (hl : Live V)
    (g : ∀ m y, (m,y) ∈ Packets U → 0 < m → AsymptoticSpan y (V ^ m)) :
    AsymptoticSpan x V :=
  buy_iff.mpr ((buy_iff.mp h).substitute hl.complete one_pos
    fun _ _ hy hm => (g _ _ hy hm).padded hm)
lemma splice (x : Obj K S) (V : Set (Obj K S)) (hl : Live V)
    (h : ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
      ∃ (J : ℕ), 0 < J ∧
        ∃ (A : Alpha K S), A.Finite ∧
        (∀ m y, (m,y) ∈ A → 0 < m → AsymptoticSpan y (V^m)) ∧
        ∀ᶠ n in atTop,
          DualBound (Words A (J*n)) (c * (J*n : ℕ)) (ε * (J*n : ℕ)) (x^(J*n))) :
    AsymptoticSpan x V := by
  rw [buy_iff]
  apply rate_splice hl.complete one_pos
  intro c hc ε he
  obtain ⟨J,hJ,D,f,g,t⟩ := h c hc ε he
  exact ⟨J,hJ,D,f,fun _ _ hy hm =>
    ((g _ _ hy hm).padded hm).mono Set.Subset.rfl he.le, by simpa only [one_mul]⟩
lemma Live.mono (h : Live U) (g : U ⊆ V) : Live V :=
  let ⟨_,a,b⟩ := h; ⟨_,g a,b⟩
lemma Live.one : Live (1 : Set (Obj K S)) := ⟨1,rfl,one_ne_zero⟩
lemma Live.singleton (h : x ≠ 0) : Live ({x} : Set (Obj K S)) := ⟨_,rfl,h⟩
lemma Live.mul (h : Live U) (g : Live V) : Live (U*V) :=
  let ⟨_,a,b⟩ := h; let ⟨_,c,d⟩ := g; ⟨_,Set.mul_mem_mul a c,mul_ne_zero b d⟩
lemma Live.pow (h : Live U) (n : ℕ) : Live (U^n) :=
  let ⟨_,a,b⟩ := h; ⟨_,Set.pow_mem_pow a,pow_ne_zero n b⟩
public def Dominated (U V : Set (Obj K S)) : Prop :=
  ∀ ⦃x⦄, x ∈ U → ∃ y ∈ V, y.Res x
lemma Dominated.map (h : Dominated U V) (f : S → S') :
    Dominated (Obj.map f '' U) (Obj.map f '' V) := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,g⟩ := h hx
  exact ⟨_,⟨_,hy,rfl⟩,g.map _⟩
lemma Dominated.of_sub (h : U ⊆ V) : Dominated U V :=
  fun _ a => ⟨_,h a,.refl _⟩
lemma Dominated.pow (h : Dominated U V) (n : ℕ) : Dominated (U^n) (V^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]; exact Dominated.of_sub Set.Subset.rfl
  | succ n ih =>
    rw [pow_succ,pow_succ]
    rintro _ ⟨_,a,_,b,rfl⟩
    obtain ⟨_,p,g⟩ := ih a
    obtain ⟨_,q,j⟩ := h b
    exact ⟨_,Set.mul_mem_mul p q,g.mul j⟩
lemma Dominated.tx (h : Dominated U V) : AsymptoticOrder U V := by
  intro _ _ _ f m x hx s z g
  obtain ⟨y,hy,r⟩ := (h.map f).pow m hx
  exact AsymptoticSpan.res ⟨_,Set.mul_mem_mul (Set.mem_singleton _) hy,
    ((Obj.Res.refl _).mul r).trans g⟩
lemma AsymptoticOrder.of_sub (h : U ⊆ V) : AsymptoticOrder U V := (Dominated.of_sub h).tx
lemma AsymptoticOrder.smaller {U' : Set (Obj K S)} (h : AsymptoticOrder U V) (g : U' ⊆ U) : AsymptoticOrder U' V :=
  fun _ _ _ f n x hx => h _ f n x (Set.pow_subset_pow_left (Set.image_mono g) hx)
lemma AsymptoticOrder.pow (h : AsymptoticOrder U V) (n : ℕ) : AsymptoticOrder (U^n) (V^n) := by
  intro _ _ _ f m
  rw [Set.image_pow,Set.image_pow,← pow_mul,← pow_mul]
  exact h _ f _
lemma AsymptoticOrder.run (h : AsymptoticOrder U V) [Finite S] [Nonempty S] (hx : x ∈ U)
    {s z : Obj K S} (g : (s*x).Res z) : AsymptoticSpan z ({s} * V) := by
  specialize h S id 1 x
  have e : ⇑(Obj.map id) = id (α := Obj K S) := funext Obj.map_id
  rw [e, Set.image_id, pow_one] at h
  simpa using h hx _ _ g
lemma AsymptoticOrder.buy (h : AsymptoticOrder U V) [Finite S] [Nonempty S] (hx : x ∈ U) : AsymptoticSpan x V := by
  simpa using h.run hx (s := 1) (z := x) (by rw [one_mul]; exact .refl _)
lemma AsymptoticOrder.trans (h : AsymptoticOrder U V) (g : AsymptoticOrder V W) (l : Live W) : AsymptoticOrder U W := by
  intro T _ _ f m x hx s z r
  by_cases hz : z = 0
  · rw [hz]; exact AsymptoticSpan.zero _
  refine (h _ f m _ hx _ _ r).substitute
    ((Live.singleton (left_ne_zero_of_mul (r.ne hz))).mul ((l.map f).pow m)) ?_
  rintro n y ⟨u,hu,q⟩ _
  change u ∈ ({s} * _) ^ n at hu
  rw [mul_pow, Set.singleton_pow] at hu ⊢
  obtain ⟨_,rfl,t,ht,rfl⟩ := hu
  exact (((g.map f).pow m).pow n).run ht q
lemma AsymptoticOrder.mul_left (h : AsymptoticOrder U V) (W : Set (Obj K S)) : AsymptoticOrder (W*U) (W*V) := by
  intro T _ _ f m
  rw [Set.image_mul,Set.image_mul,mul_pow,mul_pow]
  rintro _ ⟨x,hx,y,hy,rfl⟩ s z r
  rw [← mul_assoc] at r
  refine (h _ f m _ hy _ _ r).mono ?_
  rw [← mul_assoc]
  exact Set.mul_subset_mul
    (Set.singleton_subset_iff.mpr (Set.mul_mem_mul (Set.mem_singleton _) hx)) Set.Subset.rfl
lemma AsymptoticOrder.mul_right (h : AsymptoticOrder U V) (W : Set (Obj K S)) : AsymptoticOrder (U*W) (V*W) := by
  rw [mul_comm U,mul_comm V]; exact h.mul_left W
lemma AsymptoticOrder.mul {Z : Set (Obj K S)} (h : AsymptoticOrder U V) (g : AsymptoticOrder W Z) (l : Live (V*Z)) :
    AsymptoticOrder (U*W) (V*Z) :=
  (h.mul_right W).trans (g.mul_left V) l
lemma mem_union_pow (h : x ∈ (U ∪ V)^m) :
    ∃ i j, i+j=m ∧ x ∈ U^i * V^j := by
  induction m generalizing x with
  | zero => exact ⟨0,0,rfl,by simpa using h⟩
  | succ m ih =>
    rw [pow_succ] at h
    obtain ⟨_,a,y,b,rfl⟩ := h
    obtain ⟨i,j,rfl,u,hu,v,hv,rfl⟩ := ih a
    dsimp only
    rcases b with b|b
    · refine ⟨i+1,j,by omega,?_⟩
      rw [pow_succ,mul_right_comm u v y]
      exact Set.mul_mem_mul (Set.mul_mem_mul hu b) hv
    · refine ⟨i,j+1,by omega,?_⟩
      rw [pow_succ,mul_assoc u v y]
      exact Set.mul_mem_mul hu (Set.mul_mem_mul hv b)
lemma AsymptoticOrder.union (h : AsymptoticOrder U W) (g : AsymptoticOrder V W) (l : Live W) : AsymptoticOrder (U ∪ V) W := by
  intro T _ _ f m x hx s z r
  rw [Set.image_union] at hx
  obtain ⟨i,j,rfl,H⟩ := mem_union_pow hx
  rw [pow_add]
  exact (((h.map f).pow i).mul ((g.map f).pow j)
    (((l.map f).pow i).mul ((l.map f).pow j))).run H r
public def Supplied (x : Obj K S) (V : Set (Obj K S)) (p : ℝ) : Prop :=
  ∃ (r : Raw K S), r.obj = x ∧
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J), bits J ≤ p ∧
      ∃ t : J → r.X → K, (∀ i, r.val i = ∑ j, t j i) ∧
        ∀ j, ∃ y ∈ V, y.Res (Raw.of r.lay (t j)).obj
namespace Supplied
variable {p q : ℝ} {y : Obj K S}
lemma mono (h : Supplied x U p) (g : U ⊆ V) (l : p ≤ q) :
    Supplied x V q :=
  let ⟨r,e,J,f,n,b,t,j,z⟩ := h
  ⟨r,e,J,f,n,b.trans l,t,j,fun i =>
    let ⟨y,a,r⟩ := z i; ⟨y,g a,r⟩⟩
lemma of_mem (h : x ∈ U) : Supplied x U 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  exact ⟨r,rfl,Unit,inferInstance,inferInstance,(bits_subsingleton _).le,
    fun _ => r.val,by simp,fun _ => ⟨_,h,.refl _⟩⟩
lemma mul (h : Supplied x U p) (g : Supplied y V q) : Supplied (x*y) (U*V) (p+q) := by
  obtain ⟨r,rfl,I,_,_,a,t,e,f⟩ := h
  obtain ⟨s,rfl,J,_,_,b,w,d,g⟩ := g
  refine ⟨r.prod s,rfl,I×J,inferInstance,inferInstance,?_,
    fun ij => tmul (t ij.1) (w ij.2),?_,?_⟩
  · rw [bits_prod]; exact add_le_add a b
  · rintro ⟨i,j⟩
    change r.val i * s.val j = _
    rw [e,d,Fintype.sum_prod_type,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..
  · rintro ⟨i,j⟩
    obtain ⟨_,h,r⟩ := f i
    obtain ⟨_,k,s⟩ := g j
    exact ⟨_,Set.mul_mem_mul h k,r.mul s⟩
lemma pow (h : Supplied x U p) (m : ℕ) : Supplied (x^m) (U^m) (p*m) := by
  induction m with
  | zero =>
    rw [pow_zero,pow_zero,Nat.cast_zero,mul_zero]
    exact of_mem rfl
  | succ m ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,mul_add,mul_one]
    exact ih.mul h
lemma map (h : Supplied x U p) (f : S → S') : Supplied (Obj.map f x) (Obj.map f '' U) p :=
  let ⟨r,e,I,i,n,b,t,d,g⟩ := h
  ⟨r.map f,congrArg (Obj.map f) e,I,i,n,b,t,d,fun j =>
    let ⟨_,m,z⟩ := g j; ⟨_,⟨_,m,rfl⟩,z.map f⟩⟩
lemma res (h : Supplied x U p) (z : x.Res y) : Supplied y U p := by
  obtain ⟨r,rfl,I,_,_,b,t,d,g⟩ := h
  obtain ⟨s,rfl⟩ := y.exists_rep
  let := Fintype.ofFinite r.X
  rw [Obj.res_obj, Layout.res_iff] at z
  obtain ⟨a,ha,e⟩ := z
  refine ⟨s,rfl,I,inferInstance,inferInstance,b,
    fun j i => ∑ k, t j k * a (k,i),?_,?_⟩
  · intro i
    simp only [e,d,Finset.sum_mul]
    rw [Finset.sum_comm]
  · intro j
    obtain ⟨_,h,z⟩ := g j
    exact ⟨_,h,z.trans (Obj.res_obj.mpr (Layout.res_kernel _ ha))⟩
lemma single (h : Supplied x (V^m) p) (hm : 0 < m) :
    Single (Packets V) m x p := by
  obtain ⟨r,rfl,I,_,_,b,t,d,g⟩ := h
  refine Single.mono
    (Single.of_sum r.lay r.val t (fun _ => 1) (by simpa using d)
      (fun j => Single.atom (A := Packets V) (g j) hm))
    Set.Subset.rfl ?_
  simpa using b
lemma overhead (x : Obj K S) : ∃ R : ℝ, 0 ≤ R ∧ Supplied x 1 R := by
  by_cases z : x = 0
  · subst x
    exact ⟨0,le_rfl,(of_mem (show (1 : Obj K S) ∈ (1 : Set _) from rfl)).res (.zero _)⟩
  obtain ⟨r,rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  have : Nonempty r.X := let ⟨i,_⟩ := Raw.exists_ne z; ⟨i⟩
  exact ⟨bits r.X,bits_nonneg _,r,rfl,r.X,inferInstance,inferInstance,le_rfl,
    fun j i => r.val j * (if i = j then 1 else 0),by simp,
    fun j => ⟨1,rfl,Obj.Res.pure one_ne_zero
      ((r.lay.pure_const _).mul
        (Layout.pure_eq (M := r.lay) r.lay.local_id (fun _ _ _ _ => r.lay.refl _ _)))⟩⟩
end Supplied
lemma tx_of_exact {x : Obj K S} (l : Live V)
    (h : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧ Supplied (x^n) (V^n) (ε*n)) :
    AsymptoticOrder {x} V := by
  intro T _ _ f m
  rw [Set.image_singleton,Set.singleton_pow]
  rintro _ rfl s z r
  by_cases hz : z = 0
  · rw [hz]; exact AsymptoticSpan.zero _
  rw [buy_iff]
  apply rate_of_exact ((Live.singleton (left_ne_zero_of_mul (r.ne hz))).mul
    ((l.map f).pow m)).complete one_pos
  intro ε he
  obtain ⟨n,hn,a⟩ := h (ε/(m+1)) (by positivity)
  have b := (a.map f).pow m
  rw [Set.image_pow,map_pow,pow_right_comm _ n m,pow_right_comm _ n m] at b
  have c := (Supplied.of_mem (Set.pow_mem_pow (n := n)
    (show s ∈ ({s} : Set _) from rfl))).mul b
  rw [← mul_pow, ← mul_pow,zero_add] at c
  refine ⟨n,hn,?_⟩
  rw [one_mul]
  refine ((c.res (r.pow n)).single hn).mono Set.Subset.rfl ?_
  rw [mul_right_comm]
  have : ε / (m+1) * m ≤ ε := by
    field_simp
    linarith
  gcongr
lemma AsymptoticOrder.of_iterates {g : Obj K S} (l : Live V)
    (h : ∀ d : ℕ, 0 < d → ∃ j : ℕ, 0 < j ∧
      AsymptoticOrder (U ^ (d*j)) (V ^ (d*j) * ({g} : Set (Obj K S))^j)) :
    AsymptoticOrder U V := by
  intro T _ _ f m x hx s z r
  by_cases hz : z = 0
  · rw [hz]; exact AsymptoticSpan.zero _
  let W : Set (Obj K T) := {s} * (Obj.map f '' V)^m
  let g' := Obj.map f g
  have lw : Live W := (Live.singleton (left_ne_zero_of_mul (r.ne hz))).mul
    ((l.map f).pow m)
  obtain ⟨R,_,hr⟩ := Supplied.overhead g'
  change AsymptoticSpan z W
  rw [buy_iff]
  apply rate_splice lw.complete one_pos
  intro c hc ε he
  obtain ⟨d,hd,bd⟩ : ∃ d : ℕ, 0 < d ∧ R*m ≤ ε*d := by
    obtain ⟨d,g⟩ := exists_nat_gt (max 0 (R*m/ε))
    rw [max_lt_iff,div_lt_iff₀ he,mul_comm _ ε] at g
    exact ⟨d,by exact_mod_cast g.1,g.2.le⟩
  obtain ⟨j,hj,t⟩ := h d hd
  let k := d*j
  have hk : 0 < k := Nat.mul_pos hd hj
  have a : AsymptoticSpan (z^k) (W^k * ({g'} : Set _)^(j*m)) := by
    specialize t T f m
    rw [Set.image_pow,Set.image_mul,Set.image_pow,Set.image_pow,Set.image_singleton,
      mul_pow,pow_right_comm _ _ m,pow_right_comm (Obj.map f '' V) _ m] at t
    unfold W g'
    rw [mul_pow,Set.singleton_pow,pow_mul _ j, mul_assoc]
    exact t _ (Set.pow_mem_pow hx) _ _ (by rw [← mul_pow]; exact r.pow _)
  obtain ⟨D,fd,sd,t⟩ := a (c*k) (ε*k) (by positivity)
  refine ⟨k,hk,pad k D,fd.image _,?_,?_⟩
  · intro n y hy hn
    obtain ⟨⟨i,v⟩,hv,e⟩ := hy
    obtain ⟨e1,e2⟩ := Prod.mk.inj e
    dsimp only at e1 e2
    subst n v
    obtain ⟨u,hu,ru⟩ := sd hv
    change u ∈ (_ * _) ^ i at hu
    rw [mul_pow, ← pow_mul, ← pow_mul, Set.singleton_pow] at hu
    obtain ⟨x,hx,_,rfl,rfl⟩ := hu
    have b := ((Supplied.of_mem hx).mul (hr.pow (j*m*i))).res ru
    rw [one_pow,mul_one,zero_add] at b
    refine Single.rate ((b.single hn).mono Set.Subset.rfl ?_)
    unfold k
    push_cast
    calc
      _ = (R*m) * j * i := by ring
      _ ≤ (ε*d) * j * i := by gcongr
      _ = _ := by ring
  · filter_upwards [t] with n tn
    rw [one_mul,pow_mul]
    exact tn.mono (words_pad hk) (by rw [Nat.cast_mul,mul_assoc])
      (by rw [mul_assoc,← Nat.cast_mul])
end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor
open scoped Classical
open Filter Topology
open scoped Pointwise
variable {K S S' I X : Type} [Field K]
public structure Menu (K S : Type) [Field K] where
  carrier : Set (Obj K S)
  finite' : carrier.Finite
  live' : Live carrier
namespace Menu
variable {x y : Obj K S}
public instance : SetLike (Menu K S) (Obj K S) where
  coe := carrier
  coe_injective := by rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl; rfl
lemma ext {m n : Menu K S} (h : ∀ x, x ∈ m ↔ x ∈ n) : m = n :=
  SetLike.ext h
lemma finite (m : Menu K S) : (m : Set (Obj K S)).Finite := m.2
lemma live (m : Menu K S) : Live (m : Set (Obj K S)) := m.3
lemma nonempty (m : Menu K S) : (m : Set (Obj K S)).Nonempty :=
  let ⟨_,h,_⟩ := m.live; ⟨_,h⟩
public instance (m : Menu K S) : Nonempty m := m.nonempty.to_subtype
public instance (m : Menu K S) : Fintype m := m.finite.fintype
public instance : PartialOrder (Menu K S) := PartialOrder.lift _ SetLike.coe_injective
public instance : Max (Menu K S) :=
  ⟨fun m n => ⟨_, m.finite.union n.finite, m.live.mono Set.subset_union_left⟩⟩
public instance : SemilatticeSup (Menu K S) :=
  SetLike.coe_injective.semilatticeSup _ Iff.rfl Iff.rfl (fun _ _ => rfl)
lemma le_iff {m n : Menu K S} : m ≤ n ↔ (m : Set (Obj K S)) ⊆ n := Iff.rfl
@[simp]
lemma coe_sup (m n : Menu K S) : ↑(m ⊔ n) = (m : Set (Obj K S)) ∪ ↑n := rfl
@[simp]
lemma mem_sup {m n : Menu K S} : x ∈ m ⊔ n ↔ x ∈ m ∨ x ∈ n := Iff.rfl
public def single (x : Obj K S) (h : x ≠ 0) : Menu K S :=
  ⟨{x},Set.finite_singleton _,Live.singleton h⟩
@[simp] lemma coe_single (hx : x ≠ 0) : (single x hx : Set (Obj K S)) = {x} := rfl
@[simp] lemma mem_single (hx : x ≠ 0) : y ∈ single x hx ↔ y = x := Iff.rfl
public instance : One (Menu K S) := ⟨single 1 one_ne_zero⟩
public instance : Mul (Menu K S) :=
  ⟨fun m n => ⟨_, m.finite.mul n.finite, m.live.mul n.live⟩⟩
lemma finite_pow {α : Type*} [Monoid α] {s : Set α} (hs : s.Finite) (n : ℕ) :
    (s ^ n).Finite := by
  induction n with
  | zero => rw [pow_zero]; exact Set.finite_singleton _
  | succ n ih => rw [pow_succ]; exact ih.mul hs
public instance : Pow (Menu K S) ℕ :=
  ⟨fun m n => ⟨_, finite_pow m.finite n, m.live.pow n⟩⟩
public instance : CommMonoid (Menu K S) :=
  SetLike.coe_injective.commMonoid _ rfl (fun _ _ => rfl) (fun _ _ => rfl)
public instance : Tropical.SupDistrib (Menu K S) :=
  ⟨fun _ _ _ => SetLike.coe_injective Set.union_mul⟩
public def coeHom : Menu K S →* Set (Obj K S) := ⟨⟨SetLike.coe,rfl⟩,fun _ _ => rfl⟩
@[simp] lemma coe_one : (↑(1 : Menu K S) : Set (Obj K S)) = 1 := rfl
@[simp] lemma mem_one : x ∈ (1 : Menu K S) ↔ x = 1 := Iff.rfl
@[simp] lemma coe_mul (m n : Menu K S) : ↑(m*n) = (m : Set (Obj K S)) * (n : Set (Obj K S)) := rfl
@[simp] lemma coe_pow (m : Menu K S) (n : ℕ) :
    (↑(m^n) : Set (Obj K S)) = (m : Set (Obj K S)) ^ n := rfl
lemma mul_mem {m n : Menu K S} (hx : x ∈ m) (hy : y ∈ n) : x*y ∈ m*n :=
  Set.mul_mem_mul hx hy
lemma pow_mem {m : Menu K S} (hx : x ∈ m) (n : ℕ) : x^n ∈ m^n :=
  Set.pow_mem_pow hx
@[simp] lemma coe_prod {J : Type*} (s : Finset J) (f : J → Menu K S) :
    (↑(∏ i ∈ s, f i) : Set (Obj K S)) = ∏ i ∈ s, (f i : Set (Obj K S)) :=
  map_prod coeHom _ _
lemma single_mul (hx : x ≠ 0) (hy : y ≠ 0) :
    single (x*y) (mul_ne_zero hx hy) = single x hx * single y hy :=
  SetLike.coe_injective Set.singleton_mul_singleton.symm
public def map (f : S → S') : Menu K S →* Menu K S' where
  toFun m := ⟨_, m.finite.image _, m.live.map f⟩
  map_one' := SetLike.coe_injective (by
    change _ '' (1 : Set (Obj K S)) = 1
    rw [Set.image_one, map_one]
    rfl)
  map_mul' _ _ := SetLike.coe_injective (Set.image_mul _)
@[simp] lemma coe_map (f : S → S') (m : Menu K S) :
    (map f m : Set (Obj K S')) = Obj.map f '' (m : Set (Obj K S)) := rfl
lemma mem_map {f : S → S'} {m : Menu K S} {y : Obj K S'} :
    y ∈ map f m ↔ ∃ x ∈ m, Obj.map f x = y := Iff.rfl
lemma map_sup (f : S → S') (m n : Menu K S) : map f (m ⊔ n) = map f m ⊔ map f n :=
  SetLike.coe_injective (Set.image_union ..)
lemma map_single (f : S → S') (hx : x ≠ 0) :
    map f (single x hx) = single (Obj.map f x) (by simpa using hx) :=
  SetLike.coe_injective Set.image_singleton
public def R (m n : Menu K S) := AsymptoticOrder (m : Set (Obj K S)) n
lemma compatible : Tropical.Compatible (R (K := K) (S := S)) where
  of_le := AsymptoticOrder.of_sub
  trans h g := AsymptoticOrder.trans h g (live _)
  mul_right z h := AsymptoticOrder.mul_right h z
  sup_le h g := AsymptoticOrder.union h g (live _)
  one_le m := by
    obtain ⟨x,h,z⟩ := m.live
    exact Dominated.tx (by rintro _ rfl; exact ⟨_,h,Obj.Res.one z⟩)
end Menu
namespace Price
public def pay (p : Price K S) (m : Menu K S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x : m => p x)
lemma pay_continuous (m : Menu K S) : Continuous (fun p : Price K S => p.pay m) :=
  Continuous.finset_sup'_apply _ fun _ _ => continuous_eval _
variable (p : Price K S) {x : Obj K S}
lemma pay_le {m : Menu K S} {a : ℝ} : p.pay m ≤ a ↔ ∀ x ∈ m, p x ≤ a := by
  simp [pay]
lemma le_pay {m : Menu K S} (hx : x ∈ m) : p x ≤ p.pay m :=
  p.pay_le.mp le_rfl x hx
lemma pay_achieve (m : Menu K S) : ∃ x ∈ m, x ≠ 0 ∧ p.pay m = p x := by
  obtain ⟨⟨x,hx⟩,hx'⟩ := Finite.exists_max (fun i : m => p i)
  have b : p.pay m ≤ p x := p.pay_le.mpr (fun _ h => hx' ⟨_,h⟩)
  by_cases z : x = 0
  · obtain ⟨y,hy,zy⟩ := m.live
    rw [z,p.zero] at b
    exact ⟨_,hy,zy,le_antisymm (b.trans (p.nonneg y)) (p.le_pay hy)⟩
  · exact ⟨_,hx,z,le_antisymm b (p.le_pay hx)⟩
@[simp]
lemma pay_single (h : x ≠ 0) : p.pay (Menu.single x h) = p x :=
  let ⟨_,h',_,e⟩ := p.pay_achieve (Menu.single x h)
  e.trans (congrArg p h')
lemma pay_nonneg (m : Menu K S) : 0 ≤ p.pay m :=
  let ⟨x,h⟩ := m.nonempty; (p.nonneg x).trans (p.le_pay h)
lemma pay_le_pay {m n : Menu K S} :
    p.pay m ≤ p.pay n ↔ ∀ x ∈ m, ∃ y ∈ n, p x ≤ p y := by
  obtain ⟨y,hy,_,e⟩ := p.pay_achieve n
  refine ⟨fun h _ hx => ⟨y,hy,(p.le_pay hx).trans (h.trans e.le)⟩, fun h =>
    p.pay_le.mpr (fun x hx => ?_)⟩
  obtain ⟨_,hz,k⟩ := h x hx
  exact k.trans (p.le_pay hz)
lemma pay_tx {m n : Menu K S} (h : AsymptoticOrder (m : Set (Obj K S)) n) : p.pay m ≤ p.pay n :=
  p.pay_le_pay.mpr (fun _ hx =>
    p.tx n.finite n.live (h.smaller (Set.singleton_subset_iff.mpr hx)))
lemma pay_mono : Monotone p.pay :=
  fun _ _ h => p.pay_tx (AsymptoticOrder.of_sub h)
@[simp] lemma pay_mul (m n : Menu K S) : p.pay (m*n) = p.pay m + p.pay n := by
  apply le_antisymm
  · rw [pay_le]
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact (p.mul_le x y).trans (add_le_add (p.le_pay hx) (p.le_pay hy))
  · obtain ⟨x,hx,zx,ex⟩ := p.pay_achieve m
    obtain ⟨y,hy,zy,ey⟩ := p.pay_achieve n
    rw [ex,ey,← p.mul zx zy]
    exact p.le_pay (Menu.mul_mem hx hy)
@[simp] lemma pay_sup (m n : Menu K S) : p.pay (m ⊔ n) = max (p.pay m) (p.pay n) := by
  refine le_antisymm (p.pay_le.mpr ?_)
    (max_le (p.pay_mono le_sup_left) (p.pay_mono le_sup_right))
  rintro x (h | h)
  · exact le_max_of_le_left (p.le_pay h)
  · exact le_max_of_le_right (p.le_pay h)
lemma tropical : Tropical.IsPrice Menu.R p.pay := ⟨p.pay_tx, p.pay_mul, p.pay_sup⟩
@[simp] lemma pay_one : p.pay 1 = 0 := p.tropical.one
@[simp] lemma pay_pow (m : Menu K S) (n : ℕ) : p.pay (m^n) = n * p.pay m :=
  p.tropical.pow _ _
lemma pay_prod {J : Type*} (s : Finset J) (f : J → Menu K S) :
    p.pay (∏ i ∈ s, f i) = ∑ i ∈ s, p.pay (f i) :=
  p.tropical.prod _ _
@[simp]
lemma pay_pull (f : S' → S) (m : Menu K S') :
    (p.pull f).pay m = p.pay (Menu.map f m) := by
  refine le_antisymm ((p.pull f).pay_le.mpr (fun x hx => ?_)) (p.pay_le.mpr ?_)
  · rw [pull_apply]
    exact p.le_pay (Menu.mem_map.mpr ⟨x,hx,rfl⟩)
  · rintro _ ⟨_,hx,rfl⟩
    exact (p.pull f).le_pay hx
@[simp]
lemma pay_scale (c : ℝ) (hc : 0 ≤ c) (m : Menu K S) : (p.scale c hc).pay m = c * p.pay m := by
  apply le_antisymm
  · exact (p.scale c hc).pay_le.mpr
      (fun _ hx => mul_le_mul_of_nonneg_left (p.le_pay hx) hc)
  · obtain ⟨x,hx,_,e⟩ := p.pay_achieve m
    rw [e]
    exact (p.scale c hc).le_pay hx
@[simp]
lemma pay_zero (m : Menu K S) : (0 : Price K S).pay m = 0 :=
  let ⟨_,_,_,e⟩ := (0 : Price K S).pay_achieve m; e
lemma ext_pay {p q : Price K S} (e : ∀ m, p.pay m = q.pay m) : p = q := by
  apply Price.ext; intro x
  by_cases h : x = 0
  · simp [h]
  · simpa using e (Menu.single x h)
end Price
namespace Menu
variable {v : Menu K S → ℝ} (hv : Tropical.IsPrice R v)
include hv
lemma single_le {x : Obj K S} {m : Menu K S} (hx : x ≠ 0) (h : x ∈ m) :
    v (single x hx) ≤ v m :=
  hv.mono (AsymptoticOrder.of_sub (Set.singleton_subset_iff.mpr h))
lemma achieve (m : Menu K S) :
    ∃ x ∈ m, ∃ hx, v m = v (single x hx) := by
  let T := {x : m // (x : Obj K S) ≠ 0}
  obtain ⟨y,hy,y0⟩ := m.live
  let y' : T := ⟨⟨_,hy⟩,y0⟩
  have : Nonempty T := ⟨y'⟩
  let f : T → Menu K S := fun x => single x.1 x.2
  let n := Finset.univ.sup' Finset.univ_nonempty f
  have mem (z : T) : (z.1 : Obj K S) ∈ n := by
    have le : f z ≤ n := Finset.le_sup' f (Finset.mem_univ _)
    exact le (Set.mem_singleton _)
  have r : R m n := Dominated.tx (by
    intro x hx
    by_cases z : x = 0
    · subst x; exact ⟨_,mem y', Obj.Res.zero _⟩
    · exact ⟨_,mem ⟨⟨_,hx⟩,z⟩,Obj.Res.refl _⟩)
  have k := hv.mono r
  dsimp only [n] at k
  rw [Finset.apply_sup'_eq_sup'_comp _ _ hv.sup] at k
  obtain ⟨x,_,e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (v ∘ f)
  exact ⟨_, x.1.2, x.2, le_antisymm (k.trans e.le) (single_le hv _ x.1.2)⟩
end Menu
lemma Price.of_tropical {v : Menu K S → ℝ} (hv : Tropical.IsPrice Menu.R v) :
    ∃ p : Price K S, v = p.pay := by
  let f := fun x : Obj K S => if h : x ≠ 0 then v (Menu.single x h) else 0
  have z : f 0 = 0 := dif_neg (not_not.mpr rfl)
  have s {x} (h : x ≠ 0) : f x = v (Menu.single x h) := dif_pos h
  have nn (x) : 0 ≤ f x := by
    by_cases h : x = 0
    · rw [h,z]
    · rw [s h]
      exact hv.nonneg Menu.compatible _
  have hf : IsPrice f := {
    zero := z
    nonneg := nn
    mul := by
      intro x y hx hy
      rw [s hx,s hy,s (mul_ne_zero hx hy),Menu.single_mul,hv.mul]
    res := by
      intro x y h
      by_cases hy : y = 0
      · rw [hy,z]; exact nn x
      rw [s hy,s (h.ne hy)]
      exact hv.mono (Dominated.tx (by intro b hb; rw [show b = y from hb]; exact ⟨_,rfl,h⟩))
    tx := by
      intro x V hf hl t
      let n : Menu K S := ⟨V,hf,hl⟩
      obtain ⟨y,hy,zy,e⟩ := Menu.achieve hv n
      refine ⟨y,hy,?_⟩
      by_cases hx : x = 0
      · rw [hx,z]; exact nn y
      rw [s hx,s zy,←e]
      exact hv.mono t
  }
  let p : Price K S := ⟨f,hf⟩
  refine ⟨p, funext (fun m => ?_)⟩
  apply le_antisymm
  · obtain ⟨x,hx,zx,e⟩ := Menu.achieve hv m
    rw [e,← s zx]
    exact p.le_pay hx
  · obtain ⟨x,hx,zx,e⟩ := p.pay_achieve m
    exact e.le.trans ((s zx).le.trans (Menu.single_le hv zx hx))
lemma Menu.compare_of_unit {g : Obj K S} (hg : g ≠ 0)
    (hu : Tropical.IsPowerUnit Menu.R (Menu.single g hg))
    {m n : Menu K S} (h : ∀ p : Price K S, p.pay m ≤ p.pay n) :
    AsymptoticOrder (m : Set (Obj K S)) n := by
  refine AsymptoticOrder.of_iterates (g := g) n.live (fun d _ => ?_)
  exact Menu.compatible.iterates (x := m) (y := n) hu (fun v hv => by
    obtain ⟨p,rfl⟩ := Price.of_tropical hv
    exact h p) d
lemma Menu.tx_iff [Laws] [Finite S] [Nonempty S] (m n : Menu K S) :
    AsymptoticOrder (m : Set (Obj K S)) n ↔ ∀ p : Price K S, p.pay m ≤ p.pay n :=
  ⟨fun h p => p.pay_tx h, fun h =>
    Laws.compare _ _ m.finite m.live n.finite n.live
      (fun p => p.pay_le_pay.mp (h p))⟩
lemma Price.pay_sup' {J : Type*} (p : Price K S) {s : Finset J} (hs : s.Nonempty)
    (f : J → Menu K S) :
    p.pay (s.sup' hs f) = s.sup' hs (p.pay ∘ f) :=
  Finset.apply_sup'_eq_sup'_comp _ _ p.pay_sup
lemma Menu.mem_sup' {J : Type*} {s : Finset J} (hs : s.Nonempty)
    {f : J → Menu K S} {x : Obj K S} :
    x ∈ s.sup' hs f ↔ ∃ i ∈ s, x ∈ f i := by
  constructor
  · refine Finset.sup'_induction hs f (p := fun m => x ∈ m → ∃ i ∈ s, x ∈ f i) ?_ ?_
    · exact fun _ a _ b => Or.rec a b
    · exact fun i hi hx => ⟨i,hi,hx⟩
  · rintro ⟨i,hi,hx⟩
    exact (Menu.le_iff.mp (Finset.le_sup' f hi)) hx
lemma Menu.motion [Laws] [Fintype S] (m : Menu K S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T} (p : Price K T) (f g : S → T),
      p.pay (Menu.map f m) ≤ p.pay (Menu.map g m) + (∑ i, p.d (f i) (g i)) * C := by
  choose C nn h using fun x : m => obj_motion (x : Obj K S)
  obtain ⟨x,hx⟩ := Finite.exists_max C
  refine ⟨_,nn x,fun p f g => p.pay_le.mpr ?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact (h ⟨y,hy⟩ p f g).trans (add_le_add
    (p.le_pay (mem_map.mpr ⟨_,hy,rfl⟩))
    (mul_le_mul_of_nonneg_left (hx _) (Finset.sum_nonneg (fun _ _ => p.d_nonneg ..))))
end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice ===
section
section
namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry
public structure LogPrice (S : Type) where
  val : ∀ {X : Type} [Finite X], Layout S X → (X → ℂ) → ℝ
  d : Distance S
  penalty : ℝ
  penalty_nonneg : 0 ≤ penalty
  restriction : ∀ {X Y : Type} [Finite X] [Finite Y]
    {L : Layout S X} {T : X → ℂ} {M : Layout S Y} {U : Y → ℂ},
    U ≠ 0 → L.Res T M U → val M U ≤ val L T
  prod : ∀ {X Y : Type} [Finite X] [Finite Y] (L : Layout S X) (M : Layout S Y)
    {T : X → ℂ} {U : Y → ℂ},
    T ≠ 0 → U ≠ 0 → val (L.prod M) (tmul T U) = val L T + val M U
  pow : ∀ {X : Type} [Finite X] (L : Layout S X) {T : X → ℂ},
    T ≠ 0 → ∀ n, val (L.pow n) (tpow T n) = n * val L T
  wire : ∀ (s t : S) (X : Type) [Finite X] [Nonempty X],
    val (Layout.wire s t X) (wire X ℂ) = d s t * bits X
  add : ∀ {X : Type} [Finite X] (L : Layout S X) {T U : X → ℂ},
    T ≠ 0 → U ≠ 0 → T + U ≠ 0 → val L (T + U) ≤ max (val L T) (val L U) + penalty
public class PriceGeometry : Prop where
  laws {S : Type} [Finite S] [Nonempty S] (P : LogPrice S) : WireLaws P.d
end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Tropical.Laws ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Tropical
open WireGeometry Filter
variable {S S' X Y I : Type} {m : Mode}
public def distOf (v : Traj S m → ℝ) : Distance S := fun a b =>
  v (ray m (Raw.edge a b (Fin 2)).obj)
variable {v : Traj S m → ℝ}
lemma distOf_pull (f : S' → S) :
    distOf (fun x => v (Traj.map f x)) = (distOf v : Distance S).pull f := by
  funext a b
  dsimp only [distOf, Distance.pull]
  rw [map_ray (Raw.edge_allowed a b), ← Raw.map_obj, Raw.map_edge]
lemma bits_fin_two : bits (Fin 2) = 1 := by norm_num [bits_eq]
lemma bits_le_bits [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] :
    bits X ≤ bits Y ↔ Fintype.card X ≤ Fintype.card Y := by
  rw [bits_le_iff, rpow_bits, Nat.cast_le]
lemma Tx.edge_mono [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    (a b : S) (h : bits X ≤ bits Y) :
    Tx (ray m (Raw.edge a b X).obj) (ray m (Raw.edge a b Y).obj) := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (bits_le_bits.mp h)
  apply Tx.ray_res (Raw.edge_allowed _ _) (Raw.edge_allowed _ _)
  have hf : (Layout.wire a b X).Local (.wire a b Y) (fun p => (e p.1, e p.2)) :=
    fun _ _ _ h => ⟨fun g => congrArg e (h.1 g), fun g => congrArg e (h.2 g)⟩
  have eq : (fun p => wire Y ℂ (e p.1, e p.2)) = wire X ℂ :=
    funext fun _ => if_congr e.injective.eq_iff rfl rfl
  change (Layout.wire a b Y).Res (wire Y ℂ) (.wire a b X) (wire X ℂ)
  exact eq ▸ Layout.res_pull (wire Y ℂ) hf
lemma IsPrice.edge_compare (hv : IsPrice Tx v)
    [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    (a b : S) (n k : ℕ) (h : n * bits X ≤ k * bits Y) :
    n * v (ray m (Raw.edge a b X).obj) ≤ k * v (ray m (Raw.edge a b Y).obj) := by
  simp only [← hv.pow, ← ray_pow (Raw.edge_allowed a b), Raw.edge_pow]
  exact hv.mono (.edge_mono _ _ (by simpa only [bits_fun, Nat.card_fin]))
variable [Fintype S] [Nonempty S]
lemma IsPrice.edge (hv : IsPrice Tx v) (a b : S) (X : Type) [Finite X] [Nonempty X] :
    v (ray m (Raw.edge a b X).obj) = distOf v a b * bits X := by
  unfold distOf
  rw [mul_comm]
  apply le_antisymm <;> apply le_of_amortized (v (ray m (Raw.edge a b (Fin 2)).obj)) <;>
    intro n hn
  · refine (hv.edge_compare a b n ⌈n * bits X⌉₊ (Y := Fin 2) ?_).trans ?_
    · rw [bits_fin_two, mul_one]
      exact Nat.le_ceil _
    rw [← mul_assoc, ← add_one_mul]
    exact mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _))).le
      (hv.nonneg tx_compatible _)
  · rw [← mul_assoc]
    refine le_trans ?_ (add_le_add_left (hv.edge_compare a b ⌊n * bits X⌋₊ n
      (X := Fin 2) (by
        rw [bits_fin_two, mul_one]
        exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _)))) _)
    rw [← add_one_mul]
    exact mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le (hv.nonneg tx_compatible _)
lemma IsPrice.star_price (hv : IsPrice Tx v) (a : S) (X : Type) [Finite X] [Nonempty X] :
    v (ray m (Raw.star a X).obj) = (∑ b, distOf v a b) * bits X := by
  rw [Raw.star_obj, ray_prod _ (fun _ => Raw.edge_allowed _ _), hv.prod]
  simp only [hv.edge, Finset.sum_mul]
lemma card_small_of_rate (d n : ℕ) (hd : 0 < d) (hn : 2 * d ≤ n) (X : Type) [Fintype X]
    (h : (Fintype.card X : ℝ) ≤ (2:ℝ) ^ ((2 * d : ℝ)⁻¹ * n)) : Nat.card X ≤ 2 ^ (n / d) := by
  rw [Nat.card_eq_fintype_card, ← Nat.cast_le (α := ℝ), Nat.cast_pow, Nat.cast_ofNat,
    ← Real.rpow_natCast]
  refine h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  rw [inv_mul_le_iff₀ (by positivity)]
  norm_cast
  rw [mul_assoc]
  have := Nat.div_add_mod n d
  have := Nat.mod_lt n hd
  omega
omit [Nonempty S] in
lemma Realizes.sum_mux (a : S)
    [Finite X] (L : Layout S X) [Fintype I] [Nonempty I]
    (U : I → X → ℂ) (hU : ∀ i, U i ≠ 0)
    (P : I → Prop) [DecidablePred P] (i : I)
    (h : ∀ j, P j →
     (Raw.of L _ (hU i)).obj = (Raw.of L _ (hU j)).obj) :
    Realizes ((Raw.of L _ (hU i)).prod (Raw.star a I)) L 0
      (fun x => ∑ j, if P j then U j x else 0) := by
  classical
  let := Fintype.ofFinite X
  have hex (j) : ∃ e : X ≃ X, L.Local L e ∧ (P j → ∀ x, U i x = U j (e x)) := by
    by_cases hj : P j
    · obtain ⟨e, hl, he⟩ := Raw.obj_eq.mp (h _ hj)
      exact ⟨e, hl, fun _ => he⟩
    exact ⟨Equiv.refl _, L.local_id, fun g => (hj g).elim⟩
  choose e hl he using hex
  refine (mux a _ hl (fun j => if P j then 1 else 0) (by intro; split <;> simp)).congr ?_
  intro x
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : P j
  · rw [Finset.sum_eq_single ((e j).symm x)]
    · simpa only [Equiv.apply_symm_apply, hj, ite_true, mul_one, eq_self_iff_true] using
        he j hj ((e j).symm x)
    · intro b _ hb
      apply if_neg
      intro hb'
      exact hb ((e j).injective (hb'.trans ((e j).apply_symm_apply x).symm))
    · simp
  · simp [hj]
public def summands [Finite X] (L : Layout S X) (T : I → X → ℂ) (hT : ∀ i, T i ≠ 0) :
    Basket S .strict I where
  letter i := (Raw.of L _ (hT i)).obj
  allowed _ := Obj.allowed_strict _
  weight _ := 1
  pos _ := one_pos
omit [Nonempty S] in
lemma Tx.ordinary_sum [Finite X] [Fintype I] [Nonempty I]
    (L : Layout S X) (T : I → X → ℂ) (hT : ∀ i, T i ≠ 0)
    (hs : ∑ i, T i ≠ 0) (a : S) :
    Tx (ray .strict (Raw.of L _ hs).obj)
      ((summands L T hT).traj * ray .strict (Raw.star a I).obj) := by
  classical
  intro p d hd
  refine ⟨0, ?_⟩
  have hpos : 0 < (2 * (d:ℝ))⁻¹ := by positivity
  filter_upwards [eventually_ge_atTop (2 * d), eventually_bits_types I hpos] with n hn hbits
  rw [zero_mul, ray_atN (Obj.allowed_strict _), ← Raw.power_obj]
  apply Play.singleton
  let r i := Raw.of L _ (hT i)
  let R (f : Fin n → I) := Raw.pi (fun j => r (f j))
  let U (f : Fin n → I) : (Fin n → X) → ℂ := (R f).val
  refine ⟨I → Fin (n + 1), inferInstance,
    (fun c x => ∑ f, if wordType f = c then U f x else 0),
    card_small_of_rate d n hd hn _ ((bits_le_iff _ _).mp hbits), fun c => ?_, ?_⟩
  · let f := Classical.epsilon (fun f => wordType f = c)
    refine ⟨(R f).prod (Raw.star a (Fin n → I)), ?_, Realizes.sum_mux a (L.pow n) U
      (fun g => (R g).ne_zero) (fun g => wordType g = c) f ?_⟩
    · rw [Raw.prod_obj, Traj.mul_atN, ray_atN (Obj.allowed_strict _), Raw.star_pow]
      refine Set.mul_mem_mul ?_ (Set.mem_singleton _)
      unfold R
      rw [Raw.pi_obj]
      apply (summands L T hT).menu_mono _ ((summands L T hT).word_mem Finset.univ f)
      simp [summands]
    · intro g hg
      have hf : wordType f = c := Classical.epsilon_spec (p := fun f => wordType f = c) ⟨g, hg⟩
      obtain ⟨e, he⟩ := perm_of_wordType_eq (hf.trans hg.symm)
      change (R f).obj = (R g).obj
      simp only [R, Raw.pi_obj]
      exact Fintype.prod_equiv e _ _ (fun j => by rw [he])
  · intro x
    change ∏ j, (∑ i, T i) (x j) = _
    simp only [Finset.sum_apply]
    rw [Finset.sum_comm]
    simp only [Fintype.sum_ite_eq]
    exact Fintype.prod_sum _
public def charge (v : Traj S m → ℝ) : ℝ :=
  ∑ b, distOf v (Classical.arbitrary S) b
lemma IsPrice.charge_nonneg (hv : IsPrice Tx v) : 0 ≤ charge v :=
  Finset.sum_nonneg (fun _ _ => hv.nonneg tx_compatible _)
section Strict
variable {w : Traj S .strict → ℝ}
open Classical in
public def valOf (w : Traj S .strict → ℝ) [Finite X] (L : Layout S X) (T : X → ℂ) : ℝ :=
  if h : T ≠ 0 then w (ray .strict (Raw.of L T h).obj) else 0
omit [Fintype S] [Nonempty S] in
lemma valOf_ne [Finite X] (L : Layout S X) {T : X → ℂ} (h : T ≠ 0) :
    valOf w L T = w (ray .strict (Raw.of L T h).obj) :=
  dif_pos h
omit [Fintype S] [Nonempty S] in
lemma valOf_raw (r : Raw S) :
    valOf w r.lay r.val = w (ray .strict r.obj) :=
  valOf_ne _ r.ne_zero
lemma IsPrice.sum_nonzero [Finite X] [Fintype I] [Nonempty I] (hw : IsPrice Tx w)
    (L : Layout S X) (T : I → X → ℂ) (hT : ∀ i, T i ≠ 0)
    (hs : ∑ i, T i ≠ 0) {p : ℝ}
    (h : ∀ i, valOf w L (T i) ≤ p) :
    valOf w L (∑ i, T i) ≤ p + charge w * bits I := by
  simp only [valOf_ne _ (hT _)] at h
  rw [valOf_ne _ hs]
  refine (hw.mono (.ordinary_sum L T hT hs (Classical.arbitrary _))).trans ?_
  rw [hw.mul, hw.star_price]
  refine add_le_add ((summands L T hT).price_le hw ?_ ?_) le_rfl
  · exact (hw.nonneg tx_compatible _).trans (h (Classical.arbitrary I))
  · intro i
    change _ ≤ 1 * p
    rw [one_mul]
    exact h i
lemma IsPrice.sum_val [Finite X] [Fintype I] (hw : IsPrice Tx w)
    (L : Layout S X) (T : I → X → ℂ) (hs : ∑ i, T i ≠ 0) {p e : ℝ}
    (hc : (Fintype.card I : ℝ) ≤ (2:ℝ) ^ e)
    (h : ∀ i, T i ≠ 0 → valOf w L (T i) ≤ p) :
    valOf w L (∑ i, T i) ≤ p + charge w * e := by
  classical
  let J := {i // T i ≠ 0}
  have eq : ∑ i : J, T i = ∑ i, T i :=
    Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _
      (fun i hi => not_not.mp (fun g => hi ⟨⟨i, g⟩, rfl⟩)) (fun _ => rfl)
  rw [← eq] at hs ⊢
  have : Nonempty J := not_isEmpty_iff.mp (fun _ => hs (Fintype.sum_empty _))
  refine (hw.sum_nonzero L _ (fun i => i.property) hs
    (fun i => h i i.property)).trans (add_le_add_right ?_ _)
  refine mul_le_mul_of_nonneg_left ((bits_le_iff _ _).mpr ?_) hw.charge_nonneg
  exact (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans hc
omit [Fintype S] [Nonempty S] in
lemma IsPrice.val_res [Finite X] [Finite Y]
    {L : Layout S X} {T} {M : Layout S Y} {U}
    (hw : IsPrice Tx w) (hU : U ≠ 0) (h : L.Res T M U) :
    valOf w M U ≤ valOf w L T := by
  have hT : T ≠ 0 := by
    rintro rfl
    obtain ⟨F, _, he⟩ := h
    exact hU (funext (fun y => by simp [he]))
  rw [valOf_ne _ hU, valOf_ne _ hT]
  exact hw.mono (.ray_res (Obj.allowed_strict _) (Obj.allowed_strict _) h)
omit [Fintype S] [Nonempty S] in
lemma IsPrice.val_pow [Finite X] (hw : IsPrice Tx w)
    (L : Layout S X) {T : X → ℂ} (hT : T ≠ 0) (n : ℕ) :
    valOf w (L.pow n) (tpow T n) = n * valOf w L T :=
  (valOf_raw ((Raw.of L T hT).power n)).trans (by
    rw [Raw.power_obj, ray_pow (Obj.allowed_strict _), hw.pow, valOf_ne _ hT])
public def logPrice (hw : IsPrice Tx w) : LogPrice S where
  val := valOf w
  d := distOf w
  penalty := charge w
  penalty_nonneg := hw.charge_nonneg
  restriction := hw.val_res
  prod L M _ _ hT hU :=
    (valOf_raw ((Raw.of L _ hT).prod (Raw.of M _ hU))).trans (by
      rw [Raw.prod_obj, ray_mul (Obj.allowed_strict _) (Obj.allowed_strict _), hw.mul,
        valOf_ne _ hT, valOf_ne _ hU])
  pow := hw.val_pow
  wire a b X _ _ := (valOf_raw (Raw.edge a b X)).trans (hw.edge a b X)
  add L T U hT hU h := by
    let V (i : Bool) := if i then T else U
    have hv : ∀ i, V i ≠ 0 := by
      rintro (_|_)
      · exact hU
      · exact hT
    have he : ∑ i, V i = T + U := by simp [V]
    rw [← he] at h ⊢
    rw [← mul_one (charge _), ← bits_bool]
    apply hw.sum_nonzero L V hv h
    rintro (_|_)
    · exact le_max_right _ _
    · exact le_max_left _ _
end Strict
lemma IsPrice.wireLaws [PriceGeometry] (hv : IsPrice Tx v) : WireLaws (distOf v) := by
  cases m with
  | strict => exact PriceGeometry.laws (logPrice hv)
  | mod =>
    obtain ⟨w, hw, he⟩ := hv.extend_strict
    have eq : distOf v = distOf w := by
      funext a b
      dsimp only [distOf]
      rw [← he, lift_ray (Raw.edge_allowed a b)]
    rw [eq]
    exact PriceGeometry.laws (logPrice hw)
lemma closed_distOf (P : (Traj S m → ℝ) → Prop) (hP : IsClosed {v|P v}) :
    IsClosed {d | ∃ v, IsPrice Tx v ∧ P v ∧ distOf v = d} := by
  refine isClosed_of_closure_subset fun d hd => ?_
  let a := Classical.arbitrary S
  let g (d : Distance S) := ∑ b, d a b
  let R := g d + 1
  have ho : IsOpen {d' | g d' < R} :=
    isOpen_lt (continuous_finsetSum _ fun b _ => (continuous_apply b).comp
      (continuous_apply a)) continuous_const
  let K := {v | IsPrice Tx v ∧ v (ray m (Raw.star a (Fin 2)).obj) ≤ R} ∩ {v | P v}
  have hk : IsCompact K := (tx_compatible.isCompact_price (star_unit a) R).inter_right hP
  have hc : IsClosed (distOf '' K) := (hk.image (continuous_pi fun _ =>
    continuous_pi fun _ => continuous_apply _)).isClosed
  have hi : d ∈ distOf '' K := by
    refine closure_minimal ?_ hc (ho.inter_closure ⟨lt_add_one (g d), hd⟩)
    rintro _ ⟨h, v, hv, hp, rfl⟩
    refine ⟨v, ⟨⟨hv, ?_⟩, hp⟩, rfl⟩
    rw [hv.star_price, bits_fin_two, mul_one]
    exact le_of_lt h
  obtain ⟨v, ⟨⟨hv, _⟩, hp⟩, eq⟩ := hi
  exact ⟨v, hv, hp, eq⟩
section Geometry
variable [PriceGeometry]
lemma IsPrice.insert (hv : IsPrice Tx v) (a b : S) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ w, IsPrice Tx w ∧ (∀ x, w (Traj.map some x) = v x) ∧
      (distOf w).pull some = distOf v ∧ Between (distOf w) (some a) (some b) none t := by
  obtain ⟨w, hw, he, h⟩ := hv.site_extend some (fun x => x.getD a) (fun x => x.getD b)
    rfl rfl ht
  have eq : (distOf w).pull some = distOf v := by rw [← distOf_pull, funext he]
  refine ⟨w, hw, he, eq, ?_⟩
  have hd (x y) : distOf w x y ≤
      (1-t) * distOf v (x.getD a) (y.getD a) + t * distOf v (x.getD b) (y.getD b) := by
    apply (h _).trans
    rw [map_ray (Raw.edge_allowed x y), ← Raw.map_obj, Raw.map_edge,
      map_ray (Raw.edge_allowed x y), ← Raw.map_obj, Raw.map_edge]
    exact le_rfl
  have l := hd (some a) none
  have r := hd none (some b)
  simp only [Option.getD_some, Option.getD_none, hv.wireLaws.self, mul_zero,
    add_zero, zero_add] at l r
  have he' : distOf v a b = distOf w (some a) (some b) := congrFun (congrFun eq.symm a) b
  rw [he'] at l r
  have tri := hw.wireLaws.triangle (some a) none (some b)
  constructor <;> linarith only [l, r, tri]
public def wireFamily (m : Mode) : Family where
  good {S} _ _ d := ∃ v : Traj S m → ℝ, IsPrice Tx v ∧ distOf v = d
  closed S _ _ := by
    simpa only [true_and] using closed_distOf
      (fun _ : Traj S m → ℝ => True) isClosed_univ
  pull := by
    rintro _ _ _ _ _ _ _ ⟨v, hv, rfl⟩ f
    exact ⟨_, hv.comap f, distOf_pull f⟩
  smul := by
    rintro _ _ _ _ ⟨v, hv, rfl⟩ _ hs
    exact ⟨_, hv.scale hs.le, rfl⟩
  insert := by
    rintro _ _ _ _ ⟨v, hv, rfl⟩ a b _ ht
    obtain ⟨w, hw, _, he, hb⟩ := hv.insert a b ht
    exact ⟨_, ⟨w, hw, rfl⟩, he, hb⟩
  laws := by
    rintro _ _ _ _ ⟨v, hv, rfl⟩
    exact hv.wireLaws
public def pin (v : Traj S m → ℝ) : Constraint (wireFamily m) S where
  holds f d := ∃ w, IsPrice Tx w ∧ (∀ x, w (Traj.map f x) = v x) ∧ distOf w = d
  closed f := closed_distOf (fun w => ∀ x, w (Traj.map f x) = v x) (by
    rw [Set.ofPred_forall]
    exact isClosed_iInter (fun x => isClosed_eq (continuous_apply _) continuous_const))
  good := by
    rintro _ _ _ _ _ ⟨w, hw, _, rfl⟩
    exact ⟨w, hw, rfl⟩
  pull := by
    rintro _ _ _ _ _ _ _ f _ ⟨w, hw, he, rfl⟩
    exact ⟨_, hw.comap f, (fun x => by rw [Traj.map_map, he]), distOf_pull f⟩
  insert := by
    rintro _ _ _ _ _ ⟨w, hw, he, rfl⟩ a b _ ht
    obtain ⟨w', hw', he', hr, hb⟩ := hw.insert a b ht
    exact ⟨_, ⟨w', hw', (fun x => by rw [← Traj.map_map, he', he]), rfl⟩, hr, hb⟩
variable [MetricResults]
lemma IsPrice.extend_plane (hv : IsPrice Tx v) [Fintype S'] [Nonempty S']
    (f : S → S') (hf : Function.Injective f) (p : S' → Plane)
    {s : ℝ} (hs : 0 ≤ s) (hd : ∀ a b, distOf v a b ≤ s * dist (p (f a)) (p (f b))) :
    ∃ w, IsPrice Tx w ∧ (∀ x, w (Traj.map f x) = v x) ∧
      ∀ a b, distOf w a b ≤ s * dist (p a) (p b) := by
  have h : (pin v).holds id (distOf v) := ⟨v, hv, (fun x => by rw [Traj.map_id]), rfl⟩
  obtain ⟨_, ⟨w, hw, he, rfl⟩, _, hg⟩ := MetricResults.extend _ (pin v) h f hf p hs hd
  exact ⟨w, hw, he, hg⟩
end Geometry
public abbrev Raw.wires (W : Wires S') : Raw S' :=
  .pi fun i => .edge (W.src i) (W.dst i) (W.alphabet i)
lemma Raw.wires_allowed (W : Wires S') : (Raw.wires W).obj.Allowed m := by
  rw [Raw.wires, Raw.pi_obj]
  exact Obj.allowed_prod _ (fun _ => Raw.edge_allowed _ _)
lemma IsPrice.wires_map (hv : IsPrice Tx v) (W : Wires S') (f : S' → S) :
    v (ray m ((Raw.wires W).map f).obj) =
      ∑ i, distOf v (f (W.src i)) (f (W.dst i)) * bits (W.alphabet i) := by
  rw [Raw.map_obj, Raw.wires, Raw.pi_obj, map_prod]
  simp only [← Raw.map_obj, Raw.map_edge]
  rw [ray_prod _ (fun _ => Raw.edge_allowed _ _), hv.prod]
  simp only [hv.edge]
public def endpoints (W : Wires S') : Set S' :=
  Set.range W.src ∪ Set.range W.dst
lemma endpoints_finite (W : Wires S') : (endpoints W).Finite :=
  (Set.finite_range _).union (Set.finite_range _)
lemma src_mem (W : Wires S') (i) : W.src i ∈ endpoints W := .inl ⟨_, rfl⟩
lemma dst_mem (W : Wires S') (i) : W.dst i ∈ endpoints W := .inr ⟨_, rfl⟩
lemma finite_sites (A : Set Plane) (h : A.Finite) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (q : J → Plane) (r : Plane → J),
      Function.Injective q ∧ ∀ x ∈ A, q (r x) = x := by
  let D := insert (0 : Plane) A
  let q : D → Plane := Subtype.val
  have : Nonempty D := ⟨⟨_, Set.mem_insert _ _⟩⟩
  obtain ⟨r, hr⟩ := (Subtype.val_injective (p := (· ∈ D))).hasLeftInverse
  exact ⟨D, (h.insert 0).fintype, inferInstance, q, r, Subtype.val_injective,
    fun x hx => congrArg q (hr ⟨x, Set.mem_insert_of_mem _ hx⟩)⟩
variable [PriceGeometry] [MetricResults] {w : Traj S .strict → ℝ} {p : S → Plane}
variable {s : ℝ} (hw : IsPrice Tx w) (hp : Function.Injective p) (hs : 0 ≤ s)
  (hd : ∀ a b, distOf w a b ≤ s * dist (p a) (p b))
include hw hp hs hd
variable [Finite X] {L : Layout S X} {T : X → ℂ} {c : ℝ}
lemma IsPrice.val_supply (hT : T ≠ 0) (h : Supply (L.map p) T c) :
    valOf w L T ≤ s * c := by
  obtain ⟨W, hcost, hres⟩ := h
  obtain ⟨J, _, _, q, r, _, hr⟩ := finite_sites _ ((endpoints_finite W).union (Set.finite_range p))
  let f := r ∘ p
  have hf (x) : q (f x) = p x := hr _ (.inr ⟨_, rfl⟩)
  have hi : Function.Injective f :=
    fun _ _ g => hp (by rw [← hf, ← hf, g])
  obtain ⟨u, hu, he, hg⟩ := hw.extend_plane f hi q hs (by simp_rw [hf]; exact hd)
  have hx : Tx (ray .strict ((Raw.of L _ hT).map f).obj)
      (ray .strict ((Raw.wires W).map r).obj) := by
    apply Tx.ray_res (Obj.allowed_strict _) (Obj.allowed_strict _)
    have hk := hres.map r
    rw [← Layout.map_comp] at hk
    exact hk
  rw [valOf_ne _ hT, ← he, map_ray (Obj.allowed_strict _), ← Raw.map_obj]
  refine (hu.mono hx).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hcost hs))
  rw [hu.wires_map, Wires.cost, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((hg _ _).trans ?_) (bits_nonneg _)
  rw [hr _ (.inl (src_mem W i)), hr _ (.inl (dst_mem W i))]
theorem IsPrice.val_tp (hT : T ≠ 0) (h : TP (L.map p) T c) :
    valOf w L T ≤ s * c := by
  have step (ε : ℝ) (hε : 0 < ε) : valOf w L T ≤ s * (c+ε) + charge w * ε := by
    obtain ⟨n, ⟨I, _, U, hc, hU, he⟩, hn⟩ := ((h ε hε).and (eventually_gt_atTop 0)).exists
    have hne : ∑ i, U i ≠ 0 := he ▸ ((Raw.of L _ hT).power n).ne_zero
    rw [← mul_le_mul_iff_left₀ (Nat.cast_pos (α := ℝ) |>.mpr hn), mul_comm,
      ← hw.val_pow L hT, he, add_mul, mul_assoc, mul_assoc]
    refine hw.sum_val (L.pow n) U hne hc (fun i hi => hw.val_supply hp hs hd hi ?_)
    rw [Layout.pow, Layout.map_pi]
    exact hU i
  refine le_of_amortized (s + charge w) (fun k hk => ?_)
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  refine (mul_le_mul_of_nonneg_left (step _ (inv_pos.mpr hk')) hk'.le).trans ?_
  exact le_of_eq (by field_simp; ring)
end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Realize ===
section
namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry
open Set OAI.NumberTheory.Transcendence.Shared.SpectralBooks
variable {I J : Type}
theorem IsPseudo.nonneg {d : Distance I} (h : IsPseudo d) (x y : I) : 0 ≤ d x y := by
  let := h.space
  exact @dist_nonneg I _ x y
theorem Distance.of_pull_eq {d : Distance J} {e : Distance I} {f : I → J}
    (h : d.pull f = e) (x y : I) : d (f x) (f y) = e x y :=
  congrFun (congrFun h x) y
theorem Distance.continuous_pull (f : I → J) :
    Continuous (fun d : Distance J => d.pull f) := by unfold pull; fun_prop
public def Local (F : Family) (d : Distance I) : Prop :=
  ∀ {J : Type} [Fintype J] [Nonempty J] (p : J → I), F.good (d.pull p)
variable {F : Family}
theorem Local.laws {d : Distance I} (h : Local F d) : WireLaws d where
  self x := (F.laws (h ![x])).self 0
  comm x y := (F.laws (h ![x, y])).comm 0 1
  triangle x y z := (F.laws (h ![x, y, z])).triangle 0 1 2
  convex a b z a' b' z' t ht hz hz' :=
    (F.laws (h ![a, b, z, a', b', z'])).convex 0 1 2 3 4 5 t ht hz hz'
  crossing x y z w t u δ ht hu hl hr p p' m m' :=
    (F.laws (h ![x, y, z, w, p, p', m, m'])).crossing 0 1 2 3 t u δ ht hu hl hr 4 5 6 7
theorem Local.busemann [MetricSpace I] (h : Local F (dist : Distance I)) :
    SectorBusemann I :=
  fun _ _ _ _ _ _ => h.laws.convex _ _ _ _ _ _
theorem local_closed : IsClosed {d : Distance I | Local F d} := by
  simp only [Local, Set.ofPred_forall]
  exact isClosed_iInter fun J => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun p => (F.closed J).preimage (Distance.continuous_pull p)
public inductive Term (I : Type) where
| leaf (i : I)
| mix (a b : Term I) (t : Icc (0 : ℝ) 1)
open Term
public def height : Term I → ℕ
| .leaf _ => 0
| .mix a b _ => max (height a) (height b) + 1
public structure Request (I : Type) where
  a : Term I
  b : Term I
  t : Icc (0 : ℝ) 1
public def Request.z (v : Request I) := mix v.a v.b v.t
theorem Request.lt (v : Request I) :
    height v.a < height v.z ∧ height v.b < height v.z := by
  simp only [z, height]; omega
public def req (v : Request I) : Set (Distance (Term I)) :=
  {d | Between d v.a v.b v.z v.t}
theorem req_closed (v : Request I) : IsClosed (req v) :=
  (isClosed_eq (by fun_prop) (by fun_prop)).inter
    (isClosed_eq (by fun_prop) (by fun_prop))
variable [Fintype I] [Nonempty I]
theorem satisfy_finite {d : Distance I} (hd : F.good d) {M : ℝ} (hdM : ∀ x y, d x y ≤ M)
    (s : Finset (Request I)) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (e : Distance J) (f : Term I → J),
      F.good e ∧ (∀ x y, e x y ≤ M) ∧ e.pull (f ∘ leaf) = d ∧
      ∀ v ∈ s, e.pull f ∈ req v := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he | hne
    · let f : Term I → I
        | .leaf i => i
        | .mix .. => Classical.arbitrary _
      exact ⟨I, inferInstance, inferInstance, d, f, hd, hdM, rfl, by simp [he]⟩
    obtain ⟨v, hv, hmax⟩ := s.exists_max_image (fun v => height v.z) hne
    obtain ⟨J, _, _, e, f, he, heM, hef, hi⟩ := ih _ (Finset.erase_ssubset hv)
    obtain ⟨e', he', hp, hz⟩ := F.insert he (f v.a) (f v.b) v.t v.t.property
    have hd' := Distance.of_pull_eq hp
    let f' (u : Term I) := if u = v.z then none else some (f u)
    refine ⟨Option J, inferInstance, inferInstance, e', f', he', ?_, ?_, ?_⟩
    · have h := F.laws he'
      have hh (x : J) : e' none (some x) ≤ M := by
        apply le_trans (h.convex _ _ _ (some x) (some x) _ _ v.t.property hz
          (by simp [Between, h.self]))
        rw [hd', hd']
        exact le_trans (add_le_add
          (mul_le_mul_of_nonneg_left (heM ..) (sub_nonneg.mpr v.t.property.2))
          (mul_le_mul_of_nonneg_left (heM ..) v.t.property.1)) (by linarith)
      rintro (_ | x) (_ | y)
      · simpa [h.self, (F.laws he).self] using heM (f v.a) (f v.a)
      · exact hh y
      · rw [h.comm]; exact hh x
      · rw [hd']; exact heM x y
    · rw [← hef]
      funext i j
      simp [Distance.pull, f', Request.z, hd']
    · intro w hw
      change Between e' (f' _) (f' _) (f' _) _
      have ha : w.a ≠ v.z := ne_of_apply_ne _ (lt_of_lt_of_le w.lt.1 (hmax w hw)).ne
      have hb : w.b ≠ v.z := ne_of_apply_ne _ (lt_of_lt_of_le w.lt.2 (hmax w hw)).ne
      by_cases hwv : w = v
      · subst w
        simpa [f', ha, hb] using hz
      · have hzw : w.z ≠ v.z := by cases w; cases v; simpa [Request.z] using hwv
        simp only [f', if_neg ha, if_neg hb, if_neg hzw, Between, hd']
        exact hi w (Finset.mem_erase.mpr ⟨hwv, hw⟩)
theorem satisfy_all {d : Distance I} (hd : F.good d) :
    ∃ e : Distance (Term I), Local F e ∧ e.pull leaf = d ∧ ∀ v, e ∈ req v := by
  obtain ⟨M, hM⟩ := (finite_range (Function.uncurry d)).bddAbove
  have hc : IsCompact ({e : Distance (Term I) | ∀ x y, e x y ∈ Icc 0 M} ∩
      {e | Local F e ∧ e.pull leaf = d}) :=
    (isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_Icc).inter_right
      (local_closed.inter (isClosed_eq (Distance.continuous_pull leaf) continuous_const))
  obtain ⟨e, ⟨-, he, he'⟩, hreq⟩ := hc.inter_iInter_nonempty req req_closed fun s => by
    obtain ⟨J, _, _, e, f, he, hM, hl, hr⟩ := satisfy_finite hd
      (fun x y => hM (mem_range_self (x, y))) s
    refine ⟨e.pull f, ⟨?_, fun p => F.pull he (f ∘ p), hl⟩, mem_iInter₂.mpr hr⟩
    exact fun x y => ⟨(F.laws he).nonneg _ _, hM ..⟩
  exact ⟨e, he, he', mem_iInter.mp hreq⟩
theorem geodesic_of_fraction {X : Type} [MetricSpace X] (hb : SectorBusemann X)
    (h : ∀ x y : X, ∀ t ∈ Icc (0 : ℝ) 1, ∃ z, SectorFraction x y z t) :
    IsGeodesic X := by
  intro x y
  have hz (t : ℝ) : ∃ z, t ∈ Icc (0 : ℝ) 1 → SectorFraction x y z t := by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · simpa [ht] using h x y t ht
    · exact ⟨x, fun h => (ht h).elim⟩
  choose f hf using hz
  refine ⟨f, ?_, ?_, ?_⟩
  · exact (dist_eq_zero.mp (by simpa using (hf 0 (by simp)).1)).symm
  · exact dist_eq_zero.mp (by simpa using (hf 1 (by simp)).2)
  have hh {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s < t) :
      dist (f s) (f t) = (t - s) * dist x y := by
    have htp : 0 < t := lt_of_le_of_lt hs.1 hst
    obtain ⟨z, hz, hz'⟩ := h x (f t) (s/t) ⟨div_nonneg hs.1 ht.1, (div_le_one htp).mpr hst.le⟩
    rw [(hf t ht).1, ← mul_assoc, div_mul_cancel₀ _ htp.ne'] at hz
    rw [(hf t ht).1, ← mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ htp.ne'] at hz'
    have he : f s = z := hb.fraction_unique hs (hf s hs) ⟨hz, by
      linarith only [hz, hz', (hf t ht).2, dist_triangle z (f t) y, dist_triangle x z y]⟩
    rwa [he]
  intro s hs t ht
  rcases lt_trichotomy s t with hst | rfl | hts
  · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hst), hh hs ht hst]
  · simp
  · rw [abs_of_pos (sub_pos.mpr hts), dist_comm, hh ht hs hts]
theorem Family.realize (F : Family) {d : Distance I} (hd : F.good d) :
    ∃ (X : Type) (_ : MetricSpace X) (f : I → X),
      Local F (dist : Distance X) ∧ (∀ x y, dist (f x) (f y) = d x y) ∧ IsGeodesic X := by
  obtain ⟨e, he, hl, hr⟩ := satisfy_all hd
  let := he.laws.space
  let X := SeparationQuotient (Term I)
  let π : Term I → X := SeparationQuotient.mk
  have hp : Function.Surjective π := SeparationQuotient.surjective_mk
  have hX : Local F (dist : Distance X) := by
    intro J _ _ p
    choose q hq using fun j => hp (p j)
    rw [show p = π ∘ q from (funext hq).symm]
    exact he q
  refine ⟨X, inferInstance, π ∘ leaf, hX, Distance.of_pull_eq hl, ?_⟩
  apply geodesic_of_fraction hX.busemann
  intro x y t ht
  obtain ⟨a, rfl⟩ := hp x
  obtain ⟨b, rfl⟩ := hp y
  let v : Request I := ⟨a, b, t, ht⟩
  exact ⟨π v.z, hr v⟩
end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Comparison ===
section
namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry
open Set Filter Topology OAI.NumberTheory.Transcendence.Shared.SpectralBooks
variable {F : Family}
public def HasPlane (F : Family) : Prop :=
  Local F (dist : Distance (EuclideanSpace ℝ (Fin 2)))
section Linear
variable {E : Type} [NormedAddCommGroup E]
theorem Local.shifted [NormedSpace ℝ E] (h : Local F (dist : Distance E)) :
    ShiftedCrossingCost E := by
  intro x y hx hy t u δ ht hu hl hr p m
  have ha (z : E) : dist z (-z) = 2 * ‖z‖ := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, Real.norm_ofNat]
  have hh := h.laws.crossing x (-x) y (-y) t u δ ht hu hl hr p (-p) m (-m)
  rw [ha, ha, ha, ha, hx, hy, dist_neg_neg, dist_neg_neg, dist_neg_neg,
    show dist y (-m) = dist (-y) m by simpa using dist_neg_neg (-y) m] at hh
  simp only [dist_eq_norm, le_max_iff] at hh
  rw [le_max_iff]
  rcases hh with h'|h'
  · left; linarith only [h']
  · right; linarith only [h']
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem isometry_of_dim {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] (h : Module.finrank ℝ E ≤ Module.finrank ℝ E') :
    Nonempty (E →ₗᵢ[ℝ] E') := by
  obtain ⟨f, hf⟩ := finrank_le_iff_exists_linearMap.mp h
  let e := (stdOrthonormalBasis ℝ E).equiv (stdOrthonormalBasis ℝ f.range)
    (finCongr (LinearMap.finrank_range_of_inj hf).symm)
  exact ⟨f.range.subtypeₗᵢ.comp e.toLinearIsometry⟩
theorem Local.line (h : Local F (dist : Distance E)) (hn : ¬HasPlane F) :
    Nonempty (E →ₗᵢ[ℝ] ℝ) := by
  apply isometry_of_dim
  rw [Module.finrank_self]
  by_contra! hdim
  have : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) ≤ Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin]; omega
  obtain ⟨e⟩ := isometry_of_dim this
  apply hn
  intro I _ _ p
  convert h (e ∘ p) using 1
  funext x y
  exact (e.dist_map _ _).symm
theorem Local.acute (h : Local F (dist : Distance E)) (hn : ¬HasPlane F) (x y : E)
    (hlt : ‖x-y‖ < ‖x‖ + ‖y‖) : ‖x-y‖^2 < ‖x‖^2 + ‖y‖^2 := by
  obtain ⟨e⟩ := h.line hn
  rw [← e.norm_map, ← e.norm_map x, ← e.norm_map y, map_sub] at *
  simp only [Real.norm_eq_abs] at *
  have hh := pow_lt_pow_left₀ hlt (abs_nonneg _) (show (2:ℕ) ≠ 0 by decide)
  rw [sq_abs, add_sq, sq_abs, sq_abs, mul_assoc, ← abs_mul] at hh
  have hp : 0 < e x * e y := by
    by_contra! hh'
    rw [abs_of_nonpos hh'] at hh
    linarith only [hh]
  simp only [sq_abs]
  linarith only [hp]
end Linear
public structure SectorLaws (F : Family) (a c d : ℝ) (D : ℝ → ℝ) : Prop where
  quadratic : ∀ t ∈ Icc (0 : ℝ) 1, D t ^2 = (1-t)*a^2 + t*d^2 - t*(1-t)*c^2
  acute : ¬HasPlane F → d < a+c → d^2 < a^2+c^2
theorem sector_E {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (h : Local F (dist : Distance E))
    (x y : E) {D : ℝ → ℝ} (hD : ∀ t ∈ Icc (0 : ℝ) 1, D t = ‖x - t • y‖) :
    SectorLaws F ‖x‖ ‖y‖ ‖x-y‖ D := by
  let : InnerProductSpace ℝ E := InnerProductSpace.ofNorm ℝ (by
    obtain ⟨_⟩ := h.shifted.innerProductSpace
    exact parallelogram_law_with_norm_mul ℝ)
  refine ⟨?_, fun hn => h.acute hn x y⟩
  intro t ht
  rw [hD t ht, norm_sub_sq_real, norm_sub_sq_real,
    real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht.1]
  ring
theorem sector_N {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (N : Seminorm ℝ E) (h : Local F (fun x y => N (x-y)))
    (x y : E) {D : ℝ → ℝ} (hD : ∀ t ∈ Icc (0 : ℝ) 1, D t = N (x - t • y)) :
    SectorLaws F (N x) (N y) (N (x-y)) D := by
  let := N.toAddGroupSeminorm.toSeminormedAddCommGroup
  let : NormedSpace ℝ E := ⟨fun r z => (map_smul_eq_mul N r z).le⟩
  let π := (SeparationQuotient.mkCLM ℝ E).toLinearMap
  have hs : Function.Surjective π := SeparationQuotient.surjective_mk
  let := FiniteDimensional.of_surjective π hs
  have hn (z : E) : N z = ‖π z‖ := rfl
  rw [hn, hn y, hn (x-y), map_sub]
  refine sector_E ?_ _ _ fun t ht => ?_
  · intro I _ _ p
    choose q hq using fun i => hs (p i)
    convert h q using 1
    funext i j
    change dist _ _ = N _
    rw [hn, map_sub, hq, hq, dist_eq_norm]
  · rw [hD t ht, hn, map_sub, map_smul]
variable {X : Type} [MetricSpace X]
theorem patch (h : Local F (dist : Distance X))
    {C : Set (ℝ × ℝ)} (hc : (interior C).Nonempty)
    (H : ℝ × ℝ → X) (N : Seminorm ℝ (ℝ × ℝ))
    (hN : ∀ x ∈ C, ∀ y ∈ C, dist (H x) (H y) = N (x-y)) :
    Local F (fun x y => N (x-y)) := by
  intro I _ _ p
  obtain ⟨z, hz⟩ := hc
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, z + r • p i ∈ C := by
    apply eventually_all.mpr
    intro i
    have hh : ContinuousAt (fun r : ℝ => z + r • p i) 0 := by fun_prop
    apply hh.continuousWithinAt
    simpa using mem_interior_iff_mem_nhds.mp hz
  obtain ⟨r, hpos, hr⟩ := (eventually_mem_nhdsWithin.and hev).exists
  have hr0 : 0 < r := hpos
  convert F.smul (h (fun i => H (z + r • p i))) (r⁻¹) (inv_pos.mpr hr0) using 1
  funext i j
  change N _ = r⁻¹ * dist (H _) (H _)
  rw [hN _ (hr i) _ (hr j), add_sub_add_left_eq_sub, ← smul_sub, map_smul_eq_mul,
    Real.norm_of_nonneg hr0.le, inv_mul_cancel_left₀ hr0.ne']
theorem sector (h : Local F (dist : Distance X)) (g : IsGeodesic X)
    {o x z : X} {a b : ℝ → X} (ha : IsSegment a o x) (hb : IsSegment b o z)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, dist (a t) (b t) = dist x z * t) :
    SectorLaws F (dist o x) (dist o z) (dist x z) (fun t => dist x (b t)) := by
  obtain ⟨N, hN⟩ := sectorMap_triangle_seminorm g h.busemann zero_lt_one ha.2.2 hb.2.2 hs
  have haxes (s) (hs' : s ∈ Icc (0 : ℝ) 1) (t) (ht : t ∈ Icc (0 : ℝ) 1) :
      dist (a s) (b t) = N ((s,0)-(0,t)) := by
    rw [← (sectorMap_axes g hs hs'.1 hs').1, ← (sectorMap_axes g hs ht.1 ht).2, hN]
    · exact ⟨hs'.1, le_rfl, by simpa⟩
    · exact ⟨le_rfl, ht.1, by simpa⟩
  have hx : dist o x = N (1,0) := by
    rw [dist_comm]
    simpa [ha.2.1, hb.1, ← Prod.zero_eq_mk] using haxes 1 (by simp) 0 (by simp)
  have hz : dist o z = N (0,1) := by
    simpa only [ha.1, hb.2.1, ← Prod.zero_eq_mk, zero_sub, map_neg_eq_map] using haxes 0 (by simp) 1 (by simp)
  have hxz := haxes 1 (by simp) 1 (by simp)
  rw [ha.2.1, hb.2.1] at hxz
  rw [hx, hz, hxz]
  refine sector_N N (patch h (sectorDomain_Icc_interior_nonempty zero_lt_one) _ _ hN)
    _ _ fun t ht => ?_
  simpa [ha.2.1, Prod.smul_mk] using haxes 1 (by simp) t ht
variable {I : Type} [Fintype I] [Nonempty I] {d : Distance I}
public def Tight (F : Family) (o x y : I) (d : Distance I) : Prop :=
  ∀ e : Distance I, F.good e → e ≤ d → e o = d o → e x y = d x y → e = d
theorem tighten (hd : F.good d) (o x y : I) :
    ∃ e : Distance I, F.good e ∧ e ≤ d ∧ e o = d o ∧ e x y = d x y ∧ Tight F o x y e := by
  let K := Icc 0 d ∩ {e | F.good e ∧ e o = d o ∧ e x y = d x y}
  have hc : IsCompact K := isCompact_Icc.inter_right ((F.closed _).inter
    ((isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const)))
  have hk : d ∈ K := ⟨⟨(F.laws hd).nonneg, le_rfl⟩, hd, rfl, rfl⟩
  obtain ⟨e, ⟨⟨-, he⟩, hg, ho, hxy⟩, hm⟩ := hc.exists_isMinOn ⟨d, hk⟩
    (f := fun e => ∑ p : I × I, e p.1 p.2) (by fun_prop)
  refine ⟨e, hg, he, ho, hxy, ?_⟩
  intro b hb hle hbo hbxy
  funext i j
  by_contra hne
  refine not_lt_of_ge (isMinOn_iff.mp hm b
    ⟨⟨(F.laws hb).nonneg, hle.trans he⟩, hb, hbo.trans ho, hbxy.trans hxy⟩) ?_
  exact Finset.sum_lt_sum (fun _ _ => hle _ _) ⟨(i,j), Finset.mem_univ _, (hle i j).lt_of_ne hne⟩
variable {o x y : I}
theorem Tight.scaling (htg : Tight F o x y d) (hs : d o x + d o y = d x y)
    (h : Local F (dist : Distance X)) {p : I → X} (hp : ∀ i j, dist (p i) (p j) = d i j)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {q : I → X}
    (hq : ∀ i, SectorFraction (p o) (p i) (q i) t) (i j : I) :
    dist (q i) (q j) = t * d i j := by
  have hle (a b) : dist (q a) (q b) ≤ t * d a b := by
    simpa [dist_self, ← hp] using h.busemann _ _ _ _ _ _ _ ht (hq a) (hq b)
  rcases ht.1.eq_or_lt with h0|ht0
  · exact (hle i j).antisymm (by rw [← h0, zero_mul]; exact dist_nonneg)
  let e : Distance I := fun a b => t⁻¹ * dist (q a) (q b)
  have hed : e ≤ d := fun a b => (inv_mul_le_iff₀ ht0).mpr (hle a b)
  have hor : e o = d o := by
    funext a
    have he : p o = q o := dist_eq_zero.mp (by simpa using (hq o).1)
    dsimp [e]
    rw [← he, (hq a).1, hp, inv_mul_cancel_left₀ ht0.ne']
  have hxy : e x y = d x y := by
    refine (hed x y).antisymm ((le_inv_mul_iff₀ ht0).mpr ?_)
    have hx := dist_triangle (p x) (q x) (p y)
    rw [hp, dist_comm (p x), (hq x).2, hp] at hx
    have hy := dist_triangle (q x) (q y) (p y)
    rw [(hq y).2, hp] at hy
    rw [← hs] at hx ⊢
    linarith only [hx, hy]
  rw [← htg e (F.smul (h q) _ (inv_pos.mpr ht0)) hed hor hxy]
  exact (mul_inv_cancel_left₀ ht0.ne' _).symm
theorem glue {t L c dx dy : ℝ} {D E : ℝ → ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hL : 0 ≤ L)
    (hx : SectorLaws F (t*L) c dx D)
    (hy : SectorLaws F ((1-t)*L) c dy E)
    (hsum : ∀ s, L ≤ D s + E s) :
    c^2 ≤ (1-t)*dx^2 + t*dy^2 - t*(1-t)*L^2 ∧
      (¬HasPlane F → t*L+c ≤ dx ∨ (1-t)*L+c ≤ dy) := by
  have h0 := ht.1
  have h1 := sub_nonneg.mpr ht.2
  have he : c^2 ≤ (1-t)*dx^2 + t*dy^2 - t*(1-t)*L^2 := by
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        (1-s)*c^2 ≤ (1-t)*dx^2 + t*dy^2 - t*(1-t)*L^2 := by
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
      have hw : t*(1-t)*L^2 ≤ (1-t)*D s^2 + t*E s^2 := by
        linear_combination t*(1-t) * (pow_le_pow_left₀ hL (hsum s) 2)
          + sq_nonneg ((1-t)*D s - t*E s)
      rw [hx.quadratic s ⟨hs.1.le,hs.2⟩, hy.quadratic s ⟨hs.1.le,hs.2⟩] at hw
      apply le_of_mul_le_mul_left _ hs.1
      linear_combination hw
    have hcont : ContinuousAt (fun s : ℝ => (1-s)*c^2) 0 := by fun_prop
    simpa using le_of_tendsto hcont.continuousWithinAt hev
  refine ⟨he, fun hn => ?_⟩
  by_contra! hh
  have hxa := hx.acute hn hh.1
  have hya := hy.acute hn hh.2
  rcases h0.eq_or_lt with h | h
  · rw [← h] at he hxa
    linarith only [he, hxa]
  · linarith only [he, mul_le_mul_of_nonneg_left hxa.le h1, mul_lt_mul_of_pos_left hya h]
theorem comparisons (hd : F.good d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ho : Between d x y o t) (z : I) :
    d o z^2 ≤ (1-t)*d x z^2 + t*d y z^2 - t*(1-t)*d x y^2 ∧
      (¬HasPlane F → d o x + d o z ≤ d x z ∨ d o y + d o z ≤ d y z) := by
  obtain ⟨e, he, hle, hor, hxy, htg⟩ := tighten hd o x y
  have hx : d o x = t * d x y := ((F.laws hd).comm o x).trans ho.1
  have hs : e o x + e o y = e x y := by rw [hor, hx, ho.2, hxy]; ring
  obtain ⟨X, _, p, hX, hp, g⟩ := F.realize he
  let f (i : I) := sectorSegment g (p o) (p i)
  have hf (i : I) : IsSegment (f i) (p o) (p i) := (g (p o) (p i)).choose_spec
  have hlaws (i : I) : SectorLaws F (d o i) (d o z) (e i z)
      (fun s => dist (p i) (f z s)) := by
    rw [← hor, ← hp, ← hp o z, ← hp i z]
    apply sector hX g (hf i) (hf z)
    intro s hs'
    rw [hp, mul_comm]
    exact htg.scaling hs hX hp hs' (q := fun j => f j s)
      (fun _ => sectorSegment_fraction g _ _ hs') i z
  have hxl := hlaws x
  have hyl := hlaws y
  rw [hx] at hxl
  rw [ho.2] at hyl
  obtain ⟨hc, ha⟩ := glue ht ((F.laws hd).nonneg _ _) hxl hyl fun s => by
    rw [← hxy, ← hp]; exact dist_triangle_right ..
  have hsq (i : I) : e i z^2 ≤ d i z^2 :=
    pow_le_pow_left₀ ((F.laws he).nonneg ..) (hle i z) 2
  rw [hx, ho.2]
  exact ⟨hc.trans (sub_le_sub (add_le_add
    (mul_le_mul_of_nonneg_left (hsq x) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (hsq y) ht.1)) le_rfl),
    fun hn => (ha hn).imp (·.trans (hle x z)) (·.trans (hle y z))⟩
theorem Family.cat (F : Family) (hd : F.good d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ho : Between d x y o t) (z : I) :
    d o z^2 ≤ (1-t)*d x z^2 + t*d y z^2 - t*(1-t)*d x y^2 :=
  (comparisons hd ht ho z).1
theorem Family.plane (F : Family) (hd : F.good d) (hnt : NonTree d)
    {J : Type} [Fintype J] [Nonempty J] (p : J → EuclideanSpace ℝ (Fin 2)) :
    F.good (fun x y => dist (p x) (p y)) := by
  suffices h : HasPlane F from h p
  obtain ⟨x, y, z, w, h⟩ := hnt
  rw [max_lt_iff] at h
  have hL := F.laws hd
  have hp : 0 < d x y := by
    linarith only [h.1, hL.triangle z x w, hL.triangle x y w, hL.comm x z]
  let a := (d x z - d y z + d x y)/2
  have ha : a ∈ Icc 0 (d x y) := by
    unfold a
    constructor <;> linarith only [hL.triangle x y z, hL.triangle y x z, hL.comm x y]
  have ht : a / d x y ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ha.1 hp.le, (div_le_one hp).mpr ha.2⟩
  obtain ⟨e, he, hef, ho⟩ := F.insert hd x y _ ht
  by_contra hn
  have heq := Distance.of_pull_eq hef
  have hLe := F.laws he
  have hx : e none (some x) = a := by
    rw [hLe.comm, ho.1, heq, div_mul_cancel₀ _ hp.ne']
  have hy : e none (some y) = d x y - a := by
    rw [ho.2, heq, sub_mul, one_mul, div_mul_cancel₀ _ hp.ne']
  have hz := (comparisons he ht ho (some z)).2 hn
  have hw := (comparisons he ht ho (some w)).2 hn
  rw [heq, heq, hx, hy] at hz hw
  have hzw := hLe.triangle (some z) none (some w)
  rw [heq, hLe.comm (some z)] at hzw
  unfold a at hz hw
  rcases hz with hz | hz <;> rcases hw with hw | hw <;>
    linarith only [hz, hw, hzw, h.1, h.2]
end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end


namespace OMA.R_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon_R2_H3_R1_H1_R1

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Tensor.WireGeometry
open OAI.NumberTheory.Transcendence.Schanuel
open OAI.NumberTheory.ExtendedRiemannHypothesis Price

def H1 : Prop :=
  Diagonal.NoCrossing

def H2 : Prop :=
  Diagonal.NoCrossing → PriceGeometry ∧ BlockObstruction

def H3 : Prop :=
  PriceGeometry → BlockObstruction → TensorPrice.Laws ∧ Cube.Amplification

def H4 : Prop :=
  TensorPrice.Laws → Cube.Amplification → HeightInput

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon_R2_H3_R1.H1 := by
  intro hNC h2 h3 h4
  obtain ⟨hPG, hBO⟩ := h2 hNC
  obtain ⟨hLaws, hAmp⟩ := h3 hPG hBO
  exact h4 hLaws hAmp

end OMA.R_wp_lindelof_hypothesis_that_for_all_varepsilon_0_zeta_1_2_it_o_t_varepsilon_R2_H3_R1_H1_R1
