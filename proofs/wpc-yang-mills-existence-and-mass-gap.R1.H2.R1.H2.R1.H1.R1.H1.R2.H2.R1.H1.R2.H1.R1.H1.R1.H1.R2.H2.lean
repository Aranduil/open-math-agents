import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1_H1_R2

-- Step wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H1.R1.H1.R2.H2: hypothesis H2 of reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H1.R1.H1.R2
-- Credit: @vince-gonzalez

/-!
# Rotation covariance of the continuations

1. Edge values. Smear a tempered continuation `A` in the tube with a compactly supported smooth test
   (`Sm`). A time derivative of `A` moves to the test, so all derivatives obey the same power bound in the
   height. Integrating down gives bounds and Lipschitz estimates up to the edge (`bdd`, `lip`, `edge`).
2. Labels. Matrix elements of boosted labels are continuous at generic points, so with faithful fields
   and a countable finite-dimensional cover each label has a finite-dimensional orbit on which the boosts
   act continuously (`orbit`, `act_cont`), hence differentiably (`onepar`). See `labels_rot`.
3. Covariance of the vacuum expectation values, differentiated at zero rapidity, is an identity for the
   edge values (`inf_inv`). An analytic function above an interval with edge value zero is zero
   (`zero_above`), so the identity holds in the tube as a differential equation (`pde`).
4. At imaginary times this equation is the generator of the rotation of the time and the direction `e`.
   With coefficients solving the dual linear equation the finite sum is constant (`transport`).
-/

namespace OMA.YMRotation
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Metric SchwartzMap
open scoped Topology ContDiff

noncomputable section

section Action
open Module

variable {L : Type*} [AddCommGroup L] [Module ℂ L]

/-- An action of the translations. -/
structure Act (r : Spacetime → Module.End ℂ L) : Prop where
  zero : r 0 = 1
  add : ∀ a b, r (a + b) = r a * r b

/-- An increasing cover by finite-dimensional spaces. -/
structure Cov (V : ℕ → Submodule ℂ L) : Prop where
  fin : ∀ d, FiniteDimensional ℂ (V d)
  mono : Monotone V
  all : ∀ x, ∃ d, x ∈ V d

lemma Act.apply {r : Spacetime → Module.End ℂ L} (h : Act r) (a b : Spacetime) (x : L) :
    r (a + b) x = r a (r b x) := by rw [h.add]; rfl

lemma Act.neg {r : Spacetime → Module.End ℂ L} (h : Act r) (a : Spacetime) (x : L) :
    r (-a) (r a x) = x := by rw [← h.apply, neg_add_cancel, h.zero]; rfl

lemma Act.nsmul {r : Spacetime → Module.End ℂ L} (h : Act r) (a : Spacetime) (n : ℕ) :
    r (n • a) = r a ^ n := by
  induction n with
  | zero => rw [zero_smul, h.zero, pow_zero]
  | succ n ih => rw [succ_nsmul, h.add, ih, pow_succ]

/-- Separating functionals span the dual of a finite-dimensional space. -/
lemma dual_full (S : Set (L →ₗ[ℂ] ℂ)) (hS : ∀ x ≠ 0, ∃ l ∈ S, l x ≠ 0) (E : Submodule ℂ L)
    [FiniteDimensional ℂ E] (ψ : L →ₗ[ℂ] ℂ) : ∃ μ ∈ Submodule.span ℂ S, ∀ y ∈ E, μ y = ψ y := by
  let R : (L →ₗ[ℂ] ℂ) →ₗ[ℂ] Dual ℂ E := LinearMap.lcomp ℂ ℂ E.subtype
  let W : Submodule ℂ (Dual ℂ E) := (Submodule.span ℂ S).map R
  have h1 : W.dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    rw [Submodule.mem_dualCoannihilator] at hy
    rw [Submodule.mem_bot]
    by_contra h0
    obtain ⟨l, hl, h2⟩ := hS y.1 fun h => h0 (Subtype.ext h)
    exact h2 (hy (R l) (Submodule.mem_map_of_mem (Submodule.subset_span hl)))
  have h2 : W = ⊤ := by
    have := Subspace.dualCoannihilator_dualAnnihilator_eq (W := W)
    rw [← this, h1, Submodule.dualAnnihilator_bot]
  have h3 : R ψ ∈ W := by rw [h2]; trivial
  obtain ⟨μ, h4, h5⟩ := h3
  exact ⟨μ, h4, fun y hy => LinearMap.congr_fun h5 ⟨y, hy⟩⟩

lemma dual_fin (S : Set (L →ₗ[ℂ] ℂ)) (hS : ∀ x ≠ 0, ∃ l ∈ S, l x ≠ 0) (E : Submodule ℂ L)
    [FiniteDimensional ℂ E] : ∃ T : Finset (L →ₗ[ℂ] ℂ), (T : Set (L →ₗ[ℂ] ℂ)) ⊆ S ∧
      ∀ ψ : L →ₗ[ℂ] ℂ, ∃ μ ∈ Submodule.span ℂ (T : Set (L →ₗ[ℂ] ℂ)), ∀ y ∈ E, μ y = ψ y := by
  classical
  let R : (L →ₗ[ℂ] ℂ) →ₗ[ℂ] Dual ℂ E := LinearMap.lcomp ℂ ℂ E.subtype
  obtain ⟨t, ht⟩ := (Module.finite_def.1 (inferInstance : Module.Finite ℂ (Dual ℂ E)))
  have h1 : ∀ d : Dual ℂ E, ∃ μ ∈ Submodule.span ℂ S, R μ = d := by
    intro d
    obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend d
    obtain ⟨μ, h2, h3⟩ := dual_full S hS E ψ
    refine ⟨μ, h2, LinearMap.ext fun y => ?_⟩
    exact (h3 y.1 y.2).trans (LinearMap.congr_fun hψ y)
  choose m hm1 hm2 using h1
  obtain ⟨T, hT1, hT2⟩ := Submodule.subset_span_finite_of_subset_span (R := ℂ) (s := S)
    (t := t.image m) (by
      intro x hx
      rw [Finset.coe_image] at hx
      obtain ⟨d, _, rfl⟩ := hx
      exact hm1 d)
  refine ⟨T, hT1, fun ψ => ?_⟩
  have h2 : (⊤ : Submodule ℂ (Dual ℂ E)) ≤ (Submodule.span ℂ (T : Set (L →ₗ[ℂ] ℂ))).map R := by
    rw [← ht, Submodule.span_le]
    intro d hd
    exact ⟨m d, hT2 (by rw [Finset.coe_image]; exact ⟨d, hd, rfl⟩), hm2 d⟩
  obtain ⟨μ, h3, h4⟩ := h2 (Submodule.mem_top (x := R ψ))
  exact ⟨μ, h3, fun y hy => LinearMap.congr_fun h4 ⟨y, hy⟩⟩

lemma span_cont {r : Spacetime → Module.End ℂ L} {T : Set (L →ₗ[ℂ] ℂ)} {x : L} {a : Spacetime}
    (h : ∀ l ∈ T, ContinuousAt (fun a => l (r a x)) a) : ∀ μ ∈ Submodule.span ℂ T,
      ContinuousAt (fun a => μ (r a x)) a := by
  intro μ hμ
  induction hμ using Submodule.span_induction with
  | mem l hl => exact h l hl
  | zero => exact continuousAt_const
  | add l l' _ _ h1 h2 => exact h1.add h2
  | smul c l _ h1 => exact h1.const_smul c

/-- Generic continuity of enough matrix elements. -/
def Gen (r : Spacetime → Module.End ℂ L) (S : Set (L →ₗ[ℂ] ℂ)) : Prop :=
  ∀ l ∈ S, ∀ x, ∀ᶠ a in residual Spacetime, ContinuousAt (fun a => l (r a x)) a

lemma trap {r : Spacetime → Module.End ℂ L} {S : Set (L →ₗ[ℂ] ℂ)}
    (hS : ∀ x ≠ 0, ∃ l ∈ S, l x ≠ 0) (hc : Gen r S) {V : ℕ → Submodule ℂ L} (hV : Cov V) (x : L) :
    ∃ (d : ℕ) (a0 : Spacetime) (ε : ℝ), 0 < ε ∧
      ∀ᶠ a in residual Spacetime, a ∈ ball a0 ε → r a x ∈ V d := by
  have := hV.fin
  choose T hT1 hT2 using fun d => dual_fin S hS (V d)
  have good : ∀ᶠ a in residual Spacetime, ∀ d, ∀ l ∈ T d, ContinuousAt (fun a => l (r a x)) a :=
    eventually_countable_forall.2 fun d => (Finset.eventually_all (T d)).2 fun l hl => hc l (hT1 d hl) x
  obtain ⟨d, hd⟩ := nonempty_interior_of_iUnion_of_closed (f := fun d => closure {a | r a x ∈ V d})
    (fun d => isClosed_closure) (by
      rw [eq_univ_iff_forall]
      intro a
      obtain ⟨d, h⟩ := hV.all (r a x)
      exact mem_iUnion.2 ⟨d, subset_closure h⟩)
  obtain ⟨a0, ha0⟩ := hd
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_interior a0 ha0
  refine ⟨d, a0, ε, hε, ?_⟩
  filter_upwards [good] with a ha hab
  have h1 : a ∈ closure {a | r a x ∈ V d} := interior_subset (hb hab)
  obtain ⟨e, he⟩ := hV.all (r a x)
  by_contra h2
  obtain ⟨ψ, h3, h4⟩ := Submodule.exists_le_ker_of_notMem h2
  obtain ⟨μ, h5, h6⟩ := hT2 (max d e) ψ
  have h7 := span_cont (ha (max d e)) μ h5
  have h8 : μ (r a x) ≠ 0 := by
    rw [h6 _ (hV.mono (le_max_right d e) he)]; exact h3
  have h9 := h7.eventually_ne h8
  obtain ⟨b, h10, h11⟩ := ((mem_closure_iff_frequently.1 h1).and_eventually h9).exists
  exact h11 ((h6 _ (hV.mono (le_max_left d e) h10)).trans (h4 h10))

/-- Every orbit spans a finite-dimensional space. -/
lemma orbit {r : Spacetime → Module.End ℂ L} (hr : Act r) {S : Set (L →ₗ[ℂ] ℂ)}
    (hS : ∀ x ≠ 0, ∃ l ∈ S, l x ≠ 0) (hc : Gen r S) {V : ℕ → Submodule ℂ L} (hV : Cov V) (x : L) :
    ∃ E : Submodule ℂ L, FiniteDimensional ℂ E ∧ x ∈ E ∧ ∀ a, ∀ y ∈ E, r a y ∈ E := by
  classical
  let P : ℕ → Prop := fun n => ∃ E : Submodule ℂ L, FiniteDimensional ℂ E ∧ finrank ℂ E = n ∧
    ∃ (a0 : Spacetime) (ε : ℝ), 0 < ε ∧ ∀ᶠ a in residual Spacetime, a ∈ ball a0 ε → r a x ∈ E
  have hP : ∃ n, P n := by
    obtain ⟨d, a0, ε, h1, h2⟩ := trap hS hc hV x
    exact ⟨_, V d, hV.fin d, rfl, a0, ε, h1, h2⟩
  obtain ⟨E, hE, hn, a0, ε, hε, h⟩ := Nat.find_spec hP
  have small : ∀ b : Spacetime, ‖b‖ < ε → ∀ y ∈ E, r b y ∈ E := by
    intro b hb
    let E' : Submodule ℂ L := E ⊓ E.comap (r b)
    have hle : E' ≤ E := inf_le_left
    have hE' : FiniteDimensional ℂ E' := Submodule.finiteDimensional_of_le hle
    have h1 : P (finrank ℂ E') := by
      refine ⟨E', hE', rfl, a0, ε - ‖b‖, by linarith, ?_⟩
      have h2 : Tendsto (fun a : Spacetime => b + a) (residual Spacetime) (residual Spacetime) :=
        tendsto_residual_of_isOpenMap (continuous_const.add continuous_id) (isOpenMap_add_left b)
      filter_upwards [h, h2.eventually h] with a h3 h4 h5
      rw [mem_ball] at h5
      refine ⟨h3 (by rw [mem_ball]; linarith [norm_nonneg b]), ?_⟩
      change r b (r a x) ∈ E
      rw [← hr.apply]
      refine h4 ?_
      rw [mem_ball, dist_eq_norm]
      rw [dist_eq_norm] at h5
      calc ‖b + a - a0‖ = ‖b + (a - a0)‖ := by rw [add_sub_assoc]
        _ ≤ ‖b‖ + ‖a - a0‖ := norm_add_le _ _
        _ < ε := by linarith
    have h2 : finrank ℂ E ≤ finrank ℂ E' := by rw [hn]; exact Nat.find_min' hP h1
    have h3 : E' = E := Submodule.eq_of_le_of_finrank_le hle h2
    intro y hy
    rw [← h3] at hy
    exact hy.2
  have inv : ∀ b, ∀ y ∈ E, r b y ∈ E := by
    intro b
    obtain ⟨n, hn⟩ := exists_nat_gt (‖b‖ / ε)
    have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg (norm_nonneg b) hε.le) hn
    let c : Spacetime := (n : ℝ)⁻¹ • b
    have h1 : ‖c‖ < ε := by
      rw [norm_smul, norm_inv, Real.norm_natCast, inv_mul_lt_iff₀ hn0]
      rwa [div_lt_iff₀ hε] at hn
    have h2 : n • c = b := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn0.ne', one_smul]
    rw [← h2, hr.nsmul]
    have h3 : ∀ k : ℕ, ∀ y ∈ E, (r c ^ k) y ∈ E := by
      intro k
      induction k with
      | zero => intro y hy; exact hy
      | succ k ih => intro y hy; rw [pow_succ]; exact ih _ (small c h1 y hy)
    exact h3 n
  refine ⟨E, hE, ?_, inv⟩
  obtain ⟨a, h1, h2⟩ := (dense_of_mem_residual h).exists_mem_open isOpen_ball ⟨a0, mem_ball_self hε⟩
  rw [← hr.neg a x]
  exact inv _ _ (h1 h2)

/-- On a finite-dimensional invariant space the action is continuous. -/
lemma act_cont {r : Spacetime → Module.End ℂ L} (hr : Act r) {S : Set (L →ₗ[ℂ] ℂ)}
    (hS : ∀ x ≠ 0, ∃ l ∈ S, l x ≠ 0) (hc : Gen r S) (E : Submodule ℂ L) [FiniteDimensional ℂ E]
    (hE : ∀ a, ∀ y ∈ E, r a y ∈ E) (ψ : L →ₗ[ℂ] ℂ) {y : L} (hy : y ∈ E) :
    Continuous fun a => ψ (r a y) := by
  obtain ⟨T, hT1, hT2⟩ := dual_fin S hS E
  obtain ⟨μ, hμ, h1⟩ := hT2 ψ
  have e : ∀ y ∈ E, (fun a => ψ (r a y)) = fun a => μ (r a y) := fun y hy =>
    funext fun a => (h1 _ (hE a y hy)).symm
  obtain ⟨t, ht⟩ := (Submodule.fg_iff_finiteDimensional E).2 inferInstance
  have good : ∀ᶠ a in residual Spacetime, ∀ y ∈ t, ∀ l ∈ T, ContinuousAt (fun a => l (r a y)) a :=
    (Finset.eventually_all t).2 fun y _ => (Finset.eventually_all T).2 fun l hl => hc l (hT1 hl) y
  obtain ⟨a0, ha⟩ := (dense_of_mem_residual good).nonempty
  have h2 : ∀ z ∈ E, ContinuousAt (fun a => μ (r a z)) a0 := by
    intro z hz
    rw [← ht] at hz
    induction hz using Submodule.span_induction with
    | mem z hz => exact span_cont (ha z hz) μ hμ
    | zero => simp only [map_zero]; exact continuousAt_const
    | add z z' _ _ h3 h4 => simp only [map_add]; exact h3.add h4
    | smul c z _ h3 => simp only [map_smul]; exact h3.const_smul c
  rw [e y hy, continuous_iff_continuousAt]
  intro b
  have h3 := h2 (r (b - a0) y) (hE _ _ hy)
  have h4 : ContinuousAt (fun a : Spacetime => a - b + a0) b := by fun_prop
  have h5 : (fun a => μ (r a y)) = (fun a => μ (r a (r (b - a0) y))) ∘ fun a => a - b + a0 := by
    funext a
    change _ = μ (r (a - b + a0) (r (b - a0) y))
    rw [← hr.apply]
    congr 3
    abel
  rw [h5]
  refine ContinuousAt.comp ?_ h4
  rwa [sub_self, zero_add]

end Action

section General
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def lc {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (f : A →ₗ[ℝ] B) : A →L[ℝ] B := LinearMap.toContinuousLinearMap f

/-- Smooth one-parameter families of tests with common compact support. -/
structure Cls (F : ℝ × E → ℂ) : Prop where
  sm : ContDiff ℝ ∞ F
  sup : ∃ K : Set (E), IsCompact K ∧ ∀ p ∈ Ioo (-2 : ℝ) 2, ∀ x ∉ K, F (p, x) = 0

lemma Cls.dir {F : ℝ × E → ℂ} (hF : Cls F) (v : ℝ × E) : Cls fun q => fderiv ℝ F q v := by
  refine ⟨(hF.sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, ?_⟩
  obtain ⟨K, hK, h⟩ := hF.sup
  refine ⟨K, hK, fun p hp x hx => ?_⟩
  have h1 : F =ᶠ[𝓝 (p, x)] fun _ => 0 := by
    filter_upwards [(isOpen_Ioo.prod hK.isClosed.isOpen_compl).mem_nhds (⟨hp, hx⟩ : (p, x) ∈ Ioo (-2 : ℝ) 2 ×ˢ Kᶜ)] with q hq
    exact h q.1 hq.1 q.2 hq.2
  rw [h1.fderiv_eq]; simp

lemma Cls.slice {F : ℝ × E → ℂ} (hF : Cls F) (p : ℝ) : ContDiff ℝ ∞ fun x => F (p, x) :=
  hF.sm.comp (contDiff_prodMk_right p)

lemma Cls.slice_d {F : ℝ × E → ℂ} (hF : Cls F) (p : ℝ) (x v : E) :
    fderiv ℝ (fun x => F (p, x)) x v = fderiv ℝ F (p, x) (0, v) := by
  have h1 : HasFDerivAt (fun x : E => (p, x)) (ContinuousLinearMap.inr ℝ ℝ (E)) x := hasFDerivAt_prodMk_right p x
  have h2 := ((hF.sm.differentiable (by simp)) (p, x)).hasFDerivAt.comp x h1
  exact congrArg (fun L => L v) h2.fderiv

lemma Cls.comp {F : ℝ × E → ℂ} (hF : Cls F) {p : ℝ} (hp : p ∈ Ioo (-2 : ℝ) 2) :
    HasCompactSupport fun x => F (p, x) := by
  obtain ⟨K, hK, h⟩ := hF.sup
  exact HasCompactSupport.intro hK fun x hx => h p hp x hx

variable [MeasureSpace E] [BorelSpace E] [SecondCountableTopology E] [IsFiniteMeasureOnCompacts (volume : Measure E)]

lemma intb {K : Set (E)} (hK : IsCompact K) {g : E → ℂ} {M : ℝ} (h : ∀ x ∈ K, ‖g x‖ ≤ M)
    (h0 : ∀ x ∉ K, g x = 0) : ‖∫ x, g x‖ ≤ M * volume.real K := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  exact norm_setIntegral_le_of_norm_le_const hK.measure_lt_top h

/-- Differentiation under a compactly supported integral. -/
lemma pd {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 ℂ] {U : Set 𝕜} (hU : IsOpen U) {g g' : 𝕜 → E → ℂ}
    (hg : ContinuousOn (fun q : 𝕜 × E => g q.1 q.2) (U ×ˢ univ))
    (hg' : ContinuousOn (fun q : 𝕜 × E => g' q.1 q.2) (U ×ˢ univ))
    (hd : ∀ w ∈ U, ∀ x, HasDerivAt (fun w => g w x) (g' w x) w)
    {K : Set (E)} (hK : IsCompact K) (h0 : ∀ w ∈ U, ∀ x ∉ K, g w x = 0) (h0' : ∀ w ∈ U, ∀ x ∉ K, g' w x = 0)
    {w0 : 𝕜} (hw : w0 ∈ U) : HasDerivAt (fun w => ∫ x, g w x) (∫ x, g' w0 x) w0 := by
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hw)
  have hc : IsCompact (closedBall w0 r ×ˢ K) := (isCompact_closedBall w0 r).prod hK
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn (hg'.mono (prod_mono hb (subset_univ _)))
  have sl : ∀ {f : 𝕜 → E → ℂ}, ContinuousOn (fun q : 𝕜 × E => f q.1 q.2) (U ×ˢ univ) →
      ∀ w ∈ U, Continuous (f w) := fun hf w hw => by
    rw [← continuousOn_univ]
    exact hf.comp (f := fun x => (w, x)) (by fun_prop) fun x _ => ⟨hw, mem_univ _⟩
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := K.indicator fun _ => M)
    (closedBall_mem_nhds w0 hr) ?_ ?_ (sl hg' w0 hw).aestronglyMeasurable ?_ ?_ ?_).2
  · filter_upwards [hU.mem_nhds hw] with w hw using (sl hg w hw).aestronglyMeasurable
  · exact (sl hg w0 hw).integrable_of_hasCompactSupport (HasCompactSupport.intro hK fun x hx => h0 w0 hw x hx)
  · refine Eventually.of_forall fun x w hw => ?_
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]; exact hM (w, x) ⟨hw, hx⟩
    · rw [indicator_of_notMem hx, h0' w (hb hw) x hx, norm_zero]
  · exact (integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hK.measure_lt_top.ne)
  · exact Eventually.of_forall fun x w hw => hd w (hb hw) x

end General

/-- A function analytic above a real interval and tending to zero there vanishes near its middle. -/
lemma zero_above {g : ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ) {U : Set ℂ}
    (hU : ∀ w : ℂ, 0 < w.im → ‖w + Complex.I‖ ≤ 1 + 2 * δ → w ∈ U)
    (hg : DifferentiableOn ℂ g U) (hUo : IsOpen U)
    (h0 : ∀ w : ℂ, w.im = 0 → ‖w + Complex.I‖ ≤ 1 + 2 * δ → Tendsto g (𝓝[{w | 0 < w.im}] w) (𝓝 0)) :
    g (δ * Complex.I) = 0 := by
  classical
  let g' : ℂ → ℂ := fun w => if 0 < w.im then g w else 0
  let D : Set ℂ := {w | 0 < w.im} ∩ ball (-Complex.I) (1 + 2 * δ)
  have hup : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hDo : IsOpen D := hup.inter isOpen_ball
  have hdist : ∀ w : ℂ, dist w (-Complex.I) = ‖w + Complex.I‖ := fun w => by rw [dist_eq_norm, sub_neg_eq_add]
  have hcl : closure D ⊆ {w | 0 ≤ w.im ∧ ‖w + Complex.I‖ ≤ 1 + 2 * δ} := by
    refine closure_minimal (fun w hw => ⟨le_of_lt hw.1, ?_⟩) ?_
    · have := hw.2; rw [mem_ball, hdist] at this; exact this.le
    · exact (isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le (continuous_id.add continuous_const).norm continuous_const)
  have hcont : ContinuousOn g' (closure D) := by
    intro w hw
    obtain ⟨h1, h2⟩ := hcl hw
    rcases h1.lt_or_eq with h1 | h1
    · refine ContinuousAt.continuousWithinAt ?_
      refine ((hg.differentiableAt (hUo.mem_nhds (hU w h1 h2))).continuousAt).congr ?_
      filter_upwards [hup.mem_nhds h1] with v hv
      exact (if_pos hv).symm
    · have h3 : g' w = 0 := if_neg (by rw [← h1]; exact lt_irrefl _)
      rw [ContinuousWithinAt, h3]
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      have h4 := h0 w h1.symm h2
      rw [Metric.tendsto_nhdsWithin_nhds] at h4
      rw [Metric.tendsto_nhds_nhds]
      intro ε hε
      obtain ⟨η, hη, h5⟩ := h4 ε hε
      refine ⟨η, hη, fun {v} hv => ?_⟩
      by_cases h6 : 0 < v.im
      · have : g' v = g v := if_pos h6
        rw [this]; exact h5 h6 hv
      · have : g' v = 0 := if_neg h6
        rw [this, dist_self]; exact hε
  have hne : ∀ w ∈ {w : ℂ | 0 ≤ w.im}, w + Complex.I ≠ 0 := by
    intro w hw h
    have h1 := congrArg Complex.im h
    simp at h1
    have : 0 ≤ w.im := hw
    linarith
  have hbd : Bornology.IsBounded D := isBounded_ball.subset inter_subset_right
  have hcomp : IsCompact (closure D) := hbd.isCompact_closure
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont
  have hM0 : 0 ≤ |M| := abs_nonneg M
  let w0 : ℂ := δ * Complex.I
  have hw0i : w0.im = δ := by simp [w0]
  have hw0n : ‖w0 + Complex.I‖ = 1 + δ := by
    have : w0 + Complex.I = ((1 + δ : ℝ) : ℂ) * Complex.I := by simp only [w0]; push_cast; ring
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hw0 : w0 ∈ D := by
    refine ⟨by change 0 < w0.im; rw [hw0i]; exact hδ, ?_⟩
    rw [mem_ball, hdist, hw0n]; linarith
  have key : ∀ N : ℕ, ‖g w0‖ ≤ |M| * ((1 + δ) / (1 + 2 * δ)) ^ N := by
    intro N
    let F : ℂ → ℂ := fun w => g' w * ((w + Complex.I)⁻¹) ^ N
    have hFd : DiffContOnCl ℂ F D := by
      refine ⟨fun w hw => ?_, ?_⟩
      · have h1 : w ∈ U := hU w hw.1 (by have := hw.2; rw [mem_ball, hdist] at this; exact this.le)
        have h2 : DifferentiableAt ℂ g' w := by
          refine (hg.differentiableAt (hUo.mem_nhds h1)).congr_of_eventuallyEq ?_
          filter_upwards [hup.mem_nhds hw.1] with v hv
          exact if_pos hv
        have h3 : w + Complex.I ≠ 0 := hne w (show 0 ≤ w.im from le_of_lt hw.1)
        have h4 : DifferentiableAt ℂ (fun v : ℂ => v + Complex.I) w := by fun_prop
        have h5 : DifferentiableAt ℂ (fun v : ℂ => ((v + Complex.I)⁻¹) ^ N) w := (h4.fun_inv h3).fun_pow N
        exact (h2.mul h5).differentiableWithinAt
      · refine hcont.mul (ContinuousOn.pow (ContinuousOn.inv₀ (by fun_prop) fun w hw => ?_) N)
        exact hne w (hcl hw).1
    have h1 := Complex.norm_le_of_forall_mem_frontier_norm_le hbd hFd (C := |M| * ((1 + 2 * δ)⁻¹) ^ N) (fun w hw => by
      have hw1 := hcl (frontier_subset_closure hw)
      by_cases h : 0 < w.im
      · have h2 : ‖w + Complex.I‖ = 1 + 2 * δ := by
          refine le_antisymm hw1.2 (not_lt.1 fun h3 => ?_)
          rw [hDo.frontier_eq] at hw
          exact hw.2 ⟨h, by rw [mem_ball, hdist]; exact h3⟩
        rw [norm_mul, norm_pow, norm_inv, h2]
        exact mul_le_mul_of_nonneg_right ((hM w (frontier_subset_closure hw)).trans (le_abs_self M)) (by positivity)
      · have : g' w = 0 := if_neg h
        simp only [F, this, zero_mul, norm_zero]
        positivity) (subset_closure hw0)
    have h2 : g' w0 = g w0 := if_pos hw0.1
    simp only [F, norm_mul, norm_pow, norm_inv, hw0n, h2] at h1
    have h3 : 0 < (1 + δ) ^ N := by positivity
    calc ‖g w0‖ = (‖g w0‖ * ((1 + δ)⁻¹) ^ N) * (1 + δ) ^ N := by
          rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (by linarith), one_pow, mul_one]
      _ ≤ (|M| * ((1 + 2 * δ)⁻¹) ^ N) * (1 + δ) ^ N := mul_le_mul_of_nonneg_right h1 h3.le
      _ = _ := by rw [mul_assoc, ← mul_pow]; congr 2; rw [div_eq_mul_inv, mul_comm]
  have hq : (1 + δ) / (1 + 2 * δ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq).const_mul |M|
  rw [mul_zero] at h1
  exact norm_le_zero_iff.1 (ge_of_tendsto' h1 key)

section Smear
open scoped ContDiff
variable {n : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- A pure time vector. -/
def tm (κ : Fin n → ℂ) : (Fin n → ℂ) × (S) := (κ, 0)

lemma tubeO (n : ℕ) : IsOpen (Hierarchy.orderedTube n) := by
  have : Hierarchy.orderedTube n = ⋂ (i : Fin n) (j : Fin n) (_ : i < j), {z | (z i).im < (z j).im} := by
    ext z; simp [Hierarchy.orderedTube, StrictMono]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
    isOpen_lt (Complex.continuous_im.comp (continuous_apply i)) (Complex.continuous_im.comp (continuous_apply j))

/-- The tube with all positions. -/
def Om (n : ℕ) (S : Type*) : Set ((Fin n → ℂ) × S) := Hierarchy.orderedTube n ×ˢ univ

lemma Om_open (n : ℕ) : IsOpen (Om n S) := (tubeO n).prod isOpen_univ

/-- A tempered continuation. -/
structure Ok (A : (Fin n → ℂ) × (S) → ℂ) : Prop where
  sm : ContDiffOn ℝ ∞ A (Om n S)
  hol : ∀ X, DifferentiableOn ℂ (fun z => A (z, X)) (Hierarchy.orderedTube n)
  gr : ∃ (C : ℝ) (K : ℕ), ∀ (z : Fin n → ℂ), ∀ δ ∈ Ioc (0 : ℝ) 1,
      (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X : S,
        ‖A (z, X)‖ ≤ C * ((1 + ‖z‖ + ‖X‖) / δ) ^ K

lemma tm_add (a b : Fin n → ℂ) : tm (S := S) (a + b) = tm a + tm b := Prod.ext rfl (add_zero (0 : S)).symm
lemma tm_cont {X : Type*} [TopologicalSpace X] {f : X → Fin n → ℂ} (h : Continuous f) :
    Continuous fun x => tm (S := S) (f x) := h.prodMk continuous_const
lemma tm_zero : tm (S := S) (0 : Fin n → ℂ) = 0 := rfl

/-- Coordinates of configurations. -/
structure Geo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (tl : E →L[ℝ] (Fin n → ℂ) × S)
    (Tv : Fin n → E) : Prop where
  im : ∀ x i, ((tl x).1 i).im = 0
  Tv : ∀ i, tl (Tv i) = tm (Pi.single i 1)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {tl : E →L[ℝ] (Fin n → ℂ) × S} {Tv : Fin n → E}

/-- Time derivative of a family. -/
def dT (Tv : Fin n → E) (i : Fin n) (F : ℝ × E → ℂ) : ℝ × E → ℂ := fun q => fderiv ℝ F q (0, Tv i)
def dP (F : ℝ × E → ℂ) : ℝ × E → ℂ := fun q => fderiv ℝ F q (1, 0)

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- The continuation, moved by complex times and smeared. -/
def Sm (tl : E →L[ℝ] (Fin n → ℂ) × S) (A : (Fin n → ℂ) × (S) → ℂ) (ζ : Fin n → ℂ) (F : ℝ × E → ℂ) (p : ℝ) : ℂ :=
  ∫ x : E, A (tl x + tm (ζ)) * F (p, x)

lemma tl_mem (hG : Geo tl Tv) {ζ : Fin n → ℂ} (h : ζ ∈ Hierarchy.orderedTube n) (x : E) : tl x + tm (ζ) ∈ Om n S := by
  refine ⟨?_, mem_univ _⟩
  have : (fun i => ((tl x + tm ζ).1 i).im) = fun i => (ζ i).im := funext fun i => by
    change ((tl x).1 i + ζ i).im = _
    rw [Complex.add_im, hG.im, zero_add]
  change StrictMono fun i => ((tl x + tm ζ).1 i).im
  rw [this]; exact h

variable {A : (Fin n → ℂ) × (S) → ℂ}

/-- The complex derivative in the times is the real one. -/
lemma cder (hA : Ok A) {q : (Fin n → ℂ) × (S)} (κ : Fin n → ℂ) (w : ℂ)
    (h : q + tm (w • κ) ∈ Om n S) :
    HasDerivAt (fun w : ℂ => A (q + tm (w • κ))) (fderiv ℝ A (q + tm (w • κ)) (tm κ)) w := by
  have h1 := ((hA.hol q.2 _ h.1).differentiableAt ((tubeO n).mem_nhds h.1)).hasFDerivAt
  have h2 : HasDerivAt (fun w : ℂ => q.1 + w • κ) κ w := by
    simpa using ((hasDerivAt_id w).smul_const κ).const_add q.1
  have e : ∀ w : ℂ, q + tm (w • κ) = (q.1 + w • κ, q.2) := fun w => by ext1 <;> simp [tm]
  have h3 := h1.comp_hasDerivAt w h2
  have h4 : HasFDerivAt (fun z : Fin n → ℂ => A (z, q.2)) ((fderiv ℝ A (q + tm (w • κ))).comp
      (ContinuousLinearMap.inl ℝ (Fin n → ℂ) (S))) (q.1 + w • κ) := by
    have h5 := ((hA.sm.differentiableOn (by simp) _ h).differentiableAt ((Om_open n).mem_nhds h)).hasFDerivAt
    rw [e] at h5 ⊢
    exact h5.comp (q.1 + w • κ) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (q.1 + w • κ) q.2)
  have h6 := congrArg (fun L => L κ) ((h1.restrictScalars ℝ).unique h4)
  simp only [e] at h6 ⊢
  exact h3.congr_deriv h6

lemma dcont (hA : Ok A) (v : (Fin n → ℂ) × (S)) : ContinuousOn (fun q => fderiv ℝ A q v) (Om n S) :=
  (hA.sm.continuousOn_fderiv_of_isOpen (Om_open n) (by simp)).clm_apply continuousOn_const

lemma gder (hG : Geo tl Tv) (hA : Ok A) {ζ : Fin n → ℂ} (h : ζ ∈ Hierarchy.orderedTube n) (x : E) :
    HasFDerivAt (fun x => A (tl x + tm (ζ))) ((fderiv ℝ A (tl x + tm (ζ))).comp tl) x := by
  have h5 := ((hA.sm.differentiableOn (by simp) _ (tl_mem hG h x)).differentiableAt
    ((Om_open n).mem_nhds (tl_mem hG h x))).hasFDerivAt
  exact h5.comp x (tl.hasFDerivAt.add_const _)

lemma gcont (hG : Geo tl Tv) (hA : Ok A) {ζ : Fin n → ℂ} (h : ζ ∈ Hierarchy.orderedTube n) :
    Continuous fun x => A (tl x + tm (ζ)) :=
  continuous_iff_continuousAt.2 fun x => (gder hG hA h x).continuousAt

/-- Integration by parts against a test. -/
lemma parts (hG : Geo tl Tv) (hA : Ok A) {ζ : Fin n → ℂ} (h : ζ ∈ Hierarchy.orderedTube n) (v : E)
    {m : E → ℝ} (hm : ContDiff ℝ ∞ m) (hm0 : ∀ x, fderiv ℝ m x v = 0)
    {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∫ x, fderiv ℝ A (tl x + tm (ζ)) (tl v) * (m x * f x) =
      -∫ x, A (tl x + tm (ζ)) * (m x * fderiv ℝ f x v) := by
  have hf1 : Continuous fun x => fderiv ℝ f x v :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hc1 : HasCompactSupport fun x => fderiv ℝ f x v := hc.fderiv_apply ℝ v
  have hd1 : Continuous fun x => fderiv ℝ A (tl x + tm (ζ)) (tl v) := by
    rw [← continuousOn_univ]
    exact (dcont hA _).comp (f := fun x => tl x + tm (ζ)) (by fun_prop) fun x _ => tl_mem hG h x
  have hmc : Continuous fun x => (m x : ℂ) := Complex.continuous_ofReal.comp hm.continuous
  have hg : ∀ x, HasFDerivAt (fun x => (m x : ℂ) * f x)
      ((m x : ℂ) • fderiv ℝ f x + (f x) • (Complex.ofRealCLM.comp (fderiv ℝ m x))) x := fun x =>
    (Complex.ofRealCLM.hasFDerivAt.comp x (hm.differentiable (by simp) x).hasFDerivAt).mul
      (hf.differentiable (by simp) x).hasFDerivAt
  have hg1 : ∀ x, fderiv ℝ (fun x => (m x : ℂ) * f x) x v = m x * fderiv ℝ f x v := fun x => by
    rw [(hg x).fderiv]
    simp [hm0]
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (E)))
    (f := fun x => A (tl x + tm (ζ))) (g := fun x => (m x : ℂ) * f x) (v := v) ?_ ?_ ?_
    (fun x _ => (gder hG hA h x).differentiableAt) (fun x _ => (hg x).differentiableAt)
  · simp only [hg1] at key
    rw [key, neg_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [(gder hG hA h x).fderiv]; rfl
  · simp only [(gder hG hA h _).fderiv]
    exact (hd1.mul (hmc.mul hf.continuous)).integrable_of_hasCompactSupport ((hc.mul_left).mul_left)
  · simp only [hg1]
    exact ((gcont hG hA h).mul (hmc.mul hf1)).integrable_of_hasCompactSupport ((hc1.mul_left).mul_left)
  · exact ((gcont hG hA h).mul (hmc.mul hf.continuous)).integrable_of_hasCompactSupport ((hc.mul_left).mul_left)

/-- Moving the times differentiates the test. -/
lemma Sm_deriv (hG : Geo tl Tv) (hA : Ok A) {F : ℝ × E → ℂ} (hF : Cls F) {p : ℝ} (hp : p ∈ Ioo (-2 : ℝ) 2)
    (ζ κ : Fin n → ℂ) {w : ℂ} (hw : ζ + w • κ ∈ Hierarchy.orderedTube n) :
    HasDerivAt (fun w : ℂ => Sm tl A (ζ + w • κ) F p) (-∑ i, κ i * Sm tl A (ζ + w • κ) (dT Tv i F) p) w := by
  obtain ⟨K, hK, hK0⟩ := hF.sup
  let U : Set ℂ := {w | ζ + w • κ ∈ Hierarchy.orderedTube n}
  have hU : IsOpen U := (tubeO n).preimage (by fun_prop)
  have e : ∀ (w : ℂ) (x : E), tl x + tm (ζ + w • κ) = tl x + tm (ζ) + tm (w • κ) := fun w x => by
    rw [add_assoc, ← tm_add]
  have hm : MapsTo (fun q : ℂ × E => tl q.2 + tm (ζ + q.1 • κ)) (U ×ˢ univ) (Om n S) :=
    fun q hq => tl_mem hG hq.1 q.2
  have hac : Continuous fun q : ℂ × E => tl q.2 + tm (S := S) (ζ + q.1 • κ) :=
    (tl.continuous.comp continuous_snd).add (tm_cont (by fun_prop))
  have hFc : Continuous fun q : ℂ × E => F (p, q.2) := hF.sm.continuous.comp (by fun_prop)
  have h1 := pd hU (g := fun w x => A (tl x + tm (ζ + w • κ)) * F (p, x))
    (g' := fun w x => fderiv ℝ A (tl x + tm (ζ + w • κ)) (tm κ) * F (p, x))
    ((hA.sm.continuousOn.comp hac.continuousOn hm).mul hFc.continuousOn)
    (((dcont hA _).comp hac.continuousOn hm).mul hFc.continuousOn)
    (fun w hw x => by
      have h2 := cder hA (q := tl x + tm (ζ)) κ w (by rw [← e]; exact tl_mem hG hw x)
      simp only [← e] at h2
      exact h2.mul_const _) hK (fun w _ x hx => by rw [hK0 p hp x hx, mul_zero])
    (fun w _ x hx => by rw [hK0 p hp x hx, mul_zero]) hw
  refine h1.congr_deriv ?_
  have h3 : ∀ i, ∫ x, fderiv ℝ A (tl x + tm (ζ + w • κ)) (tl (Tv i)) * F (p, x) =
      -Sm tl A (ζ + w • κ) (dT Tv i F) p := fun i => by
    have := parts hG hA hw (Tv i) (m := fun _ => 1) contDiff_const (fun x => by simp) (hF.slice p) (hF.comp hp)
    simp only [Complex.ofReal_one, one_mul, hF.slice_d] at this
    exact this
  have h4 : ∀ x, fderiv ℝ A (tl x + tm (ζ + w • κ)) (tm κ) * F (p, x) =
      ∑ i, κ i * (fderiv ℝ A (tl x + tm (ζ + w • κ)) (tl (Tv i)) * F (p, x)) := fun x => by
    let q := tl x + tm (ζ + w • κ)
    have hq : q + tm ((0 : ℂ) • κ) ∈ Om n S := by rw [zero_smul, tm_zero, add_zero]; exact tl_mem hG hw x
    have h5 := ((hA.hol q.2 q.1 (tl_mem hG hw x).1).differentiableAt ((tubeO n).mem_nhds (tl_mem hG hw x).1)).hasFDerivAt
    have h6 : ∀ κ : Fin n → ℂ, fderiv ℝ A q (tm κ) = fderiv ℂ (fun z => A (z, q.2)) q.1 κ := fun κ => by
      have h7 := cder hA (q := q) κ 0 (by rw [zero_smul, tm_zero, add_zero]; exact tl_mem hG hw x)
      rw [zero_smul, tm_zero, add_zero] at h7
      have h8 : HasDerivAt (fun w : ℂ => q.1 + w • κ) κ 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const κ).const_add q.1
      have h9 := (show HasFDerivAt (fun z => A (z, q.2)) _ (q.1 + (0 : ℂ) • κ) by rw [zero_smul, add_zero]; exact h5).comp_hasDerivAt (0 : ℂ) h8
      refine h7.unique (h9.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_))
      change A (q + tm (w • κ)) = A (q.1 + w • κ, q.2)
      congr 1; ext1 <;> simp [tm]
    change fderiv ℝ A q (tm κ) * _ = ∑ i, κ i * (fderiv ℝ A q (tl (Tv i)) * _)
    simp only [hG.Tv, h6]
    conv_lhs => rw [pi_eq_sum_univ κ, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_assoc]
    congr 4
    funext j
    simp [Pi.single_apply, eq_comm]
  simp only [h4]
  have hi : ∀ i, Integrable fun x => fderiv ℝ A (tl x + tm (ζ + w • κ)) (tl (Tv i)) * F (p, x) := fun i => by
    have hd1 : Continuous fun x => fderiv ℝ A (tl x + tm (ζ + w • κ)) (tl (Tv i)) := by
      rw [← continuousOn_univ]
      exact (dcont hA _).comp (f := fun x => tl x + tm (ζ + w • κ)) (by fun_prop) fun x _ => tl_mem hG hw x
    exact (hd1.mul (hF.slice p).continuous).integrable_of_hasCompactSupport (hF.comp hp).mul_left
  rw [integral_finsetSum _ fun i _ => (hi i).const_mul _, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, h3, mul_neg]

/-- Moving the parameter differentiates the test. -/
lemma Sm_param (hG : Geo tl Tv) (hA : Ok A) {F : ℝ × E → ℂ} (hF : Cls F) {p : ℝ} (hp : p ∈ Ioo (-2 : ℝ) 2)
    {ζ : Fin n → ℂ} (hw : ζ ∈ Hierarchy.orderedTube n) :
    HasDerivAt (fun p => Sm tl A ζ F p) (Sm tl A ζ (dP F) p) p := by
  obtain ⟨K, hK, hK0⟩ := hF.sup
  have hG : Continuous fun q : ℝ × E => A (tl q.2 + tm (ζ)) := (gcont hG hA hw).comp continuous_snd
  have hd := hF.dir (1, 0)
  have hz : ∀ p ∈ Ioo (-2 : ℝ) 2, ∀ x ∉ K, fderiv ℝ F (p, x) (1, 0) = 0 := fun p hp x hx => by
    have h1 : F =ᶠ[𝓝 (p, x)] fun _ => 0 := by
      filter_upwards [(isOpen_Ioo.prod hK.isClosed.isOpen_compl).mem_nhds (⟨hp, hx⟩ : (p, x) ∈ Ioo (-2 : ℝ) 2 ×ˢ Kᶜ)] with q hq
      exact hK0 q.1 hq.1 q.2 hq.2
    rw [h1.fderiv_eq]; simp
  refine pd (𝕜 := ℝ) isOpen_Ioo (g := fun p x => A (tl x + tm (ζ)) * F (p, x))
    (g' := fun p x => A (tl x + tm (ζ)) * dP F (p, x)) (hG.mul hF.sm.continuous).continuousOn
    (hG.mul hd.sm.continuous).continuousOn (fun p hp x => ?_) hK
    (fun p hp x hx => by rw [hK0 p hp x hx, mul_zero]) (fun p hp x hx => by
      change _ * fderiv ℝ F (p, x) (1, 0) = 0; rw [hz p hp x hx, mul_zero]) hp
  have h1 : HasDerivAt (fun p : ℝ => (p, x)) (1, 0) p := (hasDerivAt_id p).prodMk (hasDerivAt_const p x)
  exact (((hF.sm.differentiable (by simp)) (p, x)).hasFDerivAt.comp_hasDerivAt p h1).const_mul _

end Smear

section OneDim
/-- Integrating a power bound. -/
lemma stepS {Φ Φ' : ℝ → ℂ} {M D : ℝ} (j : ℕ) (hM : 0 ≤ M) (hD : 0 ≤ D) (h : ∀ y, 1 ≤ y → HasDerivAt Φ (Φ' y) y)
    (h1 : ‖Φ 1‖ ≤ M) (h2 : ∀ y, 1 ≤ y → ‖Φ' y‖ ≤ D * y ^ (2 * j)) {y : ℝ} (hy : 1 ≤ y) :
    ‖Φ y‖ ≤ (M + D) * y ^ (2 * j + 1) := by
  have h3 := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := Φ) (f' := Φ') (a := 1) (b := y)
    (B := fun y => M + D * y ^ (2 * j + 1)) (B' := fun y => D * ((2 * j + 1 : ℕ) * y ^ (2 * j)))
    (fun x hx => (h x hx.1).continuousAt.continuousWithinAt) (fun x hx => (h x hx.1).hasDerivWithinAt)
    (by simpa using h1.trans (by linarith)) (fun x => by
      simpa using ((hasDerivAt_pow (2 * j + 1) x).const_mul D).const_add M)
    (fun x hx => (h2 x hx.1).trans (mul_le_mul_of_nonneg_left (by
      have : 0 ≤ x ^ (2 * j) := pow_nonneg (by linarith [hx.1]) _
      have h4 : (1 : ℝ) ≤ (2 * j + 1 : ℕ) := by exact_mod_cast Nat.le_add_left 1 (2 * j)
      nlinarith) hD)) (right_mem_Icc.2 hy)
  refine h3.trans ?_
  have : (1 : ℝ) ≤ y ^ (2 * j + 1) := one_le_pow₀ hy
  nlinarith

lemma step0 {Φ Φ' : ℝ → ℂ} {M D : ℝ} (hD : 0 ≤ D) (h : ∀ y, 1 ≤ y → HasDerivAt Φ (Φ' y) y)
    (h1 : ‖Φ 1‖ ≤ M) (h2 : ∀ y, 1 ≤ y → ‖Φ' y‖ ≤ D * (y ^ 2)⁻¹) {y : ℝ} (hy : 1 ≤ y) :
    ‖Φ y‖ ≤ M + D := by
  have h0 : ∀ x ∈ Icc 1 y, HasDerivAt (fun y => M + D * (1 - y⁻¹)) (D * (x ^ 2)⁻¹) x := fun x hx => by
    have := (((hasDerivAt_inv (x := x) (by linarith [hx.1])).const_sub 1).const_mul D).const_add M
    simpa using this
  have h3 := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := Φ) (f' := Φ') (a := 1) (b := y)
    (B := fun y => M + D * (1 - y⁻¹)) (B' := fun y => D * (y ^ 2)⁻¹)
    (fun x hx => (h x hx.1).continuousAt.continuousWithinAt) (fun x hx => (h x hx.1).hasDerivWithinAt)
    (by simpa using h1) (fun x hx => (h0 x hx).continuousAt.continuousWithinAt)
    (fun x hx => (h0 x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt)
    (fun x hx => h2 x hx.1) (right_mem_Icc.2 hy)
  have : 0 ≤ y⁻¹ := inv_nonneg.2 (by linarith)
  nlinarith
end OneDim

section Bounds
open scoped ContDiff
variable {n : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {tl : E →L[ℝ] (Fin n → ℂ) × S} {Tv : Fin n → E}
variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
variable {A : (Fin n → ℂ) × S → ℂ}

/-- A standard direction into the tube. -/
def iv (n : ℕ) : Fin n → ℂ := fun i => ((i : ℕ) : ℂ) * Complex.I

lemma iv_im (i : Fin n) : (iv n i).im = (i : ℕ) := by simp [iv]
lemma iv_le (i : Fin n) : ‖iv n i‖ ≤ n := by
  simp only [iv, norm_mul, Complex.norm_natCast, Complex.norm_I, mul_one]
  exact_mod_cast i.2.le
lemma iv_norm : ‖iv n‖ ≤ n := (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)).2 iv_le

/-- The point at height `y ^ (-2)` over a base point. -/
def up (ζ : Fin n → ℂ) (y : ℝ) : Fin n → ℂ := ζ + (((y ^ 2)⁻¹ : ℝ) : ℂ) • iv n

lemma up_im (ζ : Fin n → ℂ) (y : ℝ) (i : Fin n) : (up ζ y i).im = (ζ i).im + (y ^ 2)⁻¹ * (i : ℕ) := by
  simp only [up, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.add_im, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, iv_im]

lemma up_gap {ζ : Fin n → ℂ} (h : Monotone fun i => (ζ i).im) (y : ℝ) {i j : Fin n} (hij : i < j) :
    (y ^ 2)⁻¹ ≤ (up ζ y j).im - (up ζ y i).im := by
  rw [up_im, up_im]
  have h1 : (ζ i).im ≤ (ζ j).im := h hij.le
  have h2 : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hij
  have h3 : 0 ≤ (y ^ 2)⁻¹ := by positivity
  nlinarith

lemma up_mem {ζ : Fin n → ℂ} (h : Monotone fun i => (ζ i).im) {y : ℝ} (hy : 1 ≤ y) :
    up ζ y ∈ Hierarchy.orderedTube n := fun i j hij => by
  have h1 := up_gap h y hij
  have h2 : 0 < (y ^ 2)⁻¹ := by positivity
  change (up ζ y i).im < (up ζ y j).im
  linarith

lemma base (hG : Geo tl Tv) (hA : Ok A) : ∃ K : ℕ, ∀ F : ℝ × E → ℂ, Cls F → ∀ R, 0 ≤ R → ∃ L, 0 ≤ L ∧
    ∀ p ∈ Icc (-1 : ℝ) 1, ∀ ζ : Fin n → ℂ, (Monotone fun i => (ζ i).im) → ‖ζ‖ ≤ R → ∀ y, 1 ≤ y →
      ‖Sm tl A (up ζ y) F p‖ ≤ L * y ^ (2 * K + 1) := by
  obtain ⟨C, K, hC⟩ := hA.gr
  refine ⟨K, fun F hF R hR => ?_⟩
  obtain ⟨Q, hQ, hQ0⟩ := hF.sup
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hQ).exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) 1 ×ˢ Q) hF.sm.continuous.continuousOn
  obtain ⟨B, hB⟩ := hQ.exists_bound_of_continuousOn tl.continuous.continuousOn
  let W := 1 + (|B| + (R + n)) + |B|
  have hW : 0 ≤ W := by positivity
  refine ⟨|C| * W ^ K * |M| * volume.real Q, by positivity, fun p hp ζ hζ hζR y hy => ?_⟩
  have hp2 : p ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hy2 : 1 ≤ y ^ 2 := one_le_pow₀ hy
  have hyi : (y ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy2
  have h1 : ∀ x ∈ Q, ‖A (tl x + tm (up ζ y)) * F (p, x)‖ ≤ |C| * (W * y ^ 2) ^ K * |M| := fun x hx => by
    rw [norm_mul]
    refine mul_le_mul ?_ ((hM (p, x) ⟨hp, hx⟩).trans (le_abs_self M)) (norm_nonneg _) (by positivity)
    have hb : ‖tl x‖ ≤ |B| := (hB x hx).trans (le_abs_self B)
    have h2 := hC (tl x + tm (up ζ y)).1 (y ^ 2)⁻¹ ⟨by positivity, hyi⟩ (fun i j hij => by
      have h3 := up_gap hζ y hij
      change _ ≤ ((tl x).1 j + up ζ y j).im - ((tl x).1 i + up ζ y i).im
      rw [Complex.add_im, Complex.add_im, hG.im, hG.im]; linarith) (tl x + tm (up ζ y)).2
    refine h2.trans (mul_le_mul (le_abs_self C) ?_ (by positivity) (abs_nonneg C))
    rw [div_inv_eq_mul]
    refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ?_ (by positivity)) K
    have h4 : ‖up ζ y‖ ≤ R + n := by
      refine (norm_add_le _ _).trans (add_le_add hζR ?_)
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul hyi iv_norm (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
    have h5 : ‖(tl x + tm (up ζ y)).1‖ ≤ |B| + (R + n) :=
      (norm_add_le _ _).trans (add_le_add ((norm_fst_le _).trans hb) h4)
    have h6 : ‖(tl x + tm (up ζ y)).2‖ ≤ |B| := by
      change ‖(tl x).2 + 0‖ ≤ _; rw [add_zero]; exact (norm_snd_le _).trans hb
    exact add_le_add (add_le_add le_rfl h5) h6
  refine (intb hQ h1 fun x hx => by rw [hQ0 p hp2 x hx, mul_zero]).trans ?_
  have h7 : (y ^ 2) ^ K ≤ y ^ (2 * K + 1) := by rw [← pow_mul]; exact pow_le_pow_right₀ hy (by omega)
  rw [mul_pow]
  calc |C| * (W ^ K * (y ^ 2) ^ K) * |M| * volume.real Q = |C| * W ^ K * |M| * volume.real Q * (y ^ 2) ^ K := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h7 (by positivity)

lemma Cls.dT {F : ℝ × E → ℂ} (hF : Cls F) (i : Fin n) : Cls (dT Tv i F) := hF.dir _
lemma Cls.dP {F : ℝ × E → ℂ} (hF : Cls F) : Cls (dP F) := hF.dir _

lemma up_deriv (hG : Geo tl Tv) (hA : Ok A) {F : ℝ × E → ℂ} (hF : Cls F) {p : ℝ} (hp : p ∈ Icc (-1 : ℝ) 1)
    {ζ : Fin n → ℂ} (h : Monotone fun i => (ζ i).im) {y : ℝ} (hy : 1 ≤ y) :
    HasDerivAt (fun y => Sm tl A (up ζ y) F p)
      (((-(2 * y) / (y ^ 2) ^ 2 : ℝ) : ℂ) * -∑ i, iv n i * Sm tl A (up ζ y) (dT Tv i F) p) y := by
  have hp2 : p ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have h1 := (Sm_deriv hG hA hF hp2 ζ (iv n) (w := (((y ^ 2)⁻¹ : ℝ) : ℂ)) (up_mem h hy)).comp_ofReal
  have h2 : HasDerivAt (fun y : ℝ => (y ^ 2)⁻¹) (-(2 * y) / (y ^ 2) ^ 2) y := by
    simpa using (hasDerivAt_pow 2 y).fun_inv (by positivity)
  have h3 := h1.scomp y h2
  rw [Complex.real_smul] at h3
  exact h3

/-- Smeared continuations are bounded up to the edge. -/
lemma bdd0 (hG : Geo tl Tv) (hA : Ok A) {F : ℝ × E → ℂ} (hF : Cls F) {R : ℝ} (hR : 0 ≤ R) : ∃ L, 0 ≤ L ∧
    ∀ p ∈ Icc (-1 : ℝ) 1, ∀ ζ : Fin n → ℂ, (Monotone fun i => (ζ i).im) → ‖ζ‖ ≤ R → ∀ y, 1 ≤ y →
      ‖Sm tl A (up ζ y) F p‖ ≤ L := by
  obtain ⟨K, hK⟩ := base hG hA
  have key : ∀ j : ℕ, (∀ F : ℝ × E → ℂ, Cls F → ∃ L, 0 ≤ L ∧
    ∀ p ∈ Icc (-1 : ℝ) 1, ∀ ζ : Fin n → ℂ, (Monotone fun i => (ζ i).im) → ‖ζ‖ ≤ R → ∀ y, 1 ≤ y →
      ‖Sm tl A (up ζ y) F p‖ ≤ L * y ^ (2 * j + 1)) → ∀ F : ℝ × E → ℂ, Cls F → ∃ L, 0 ≤ L ∧
    ∀ p ∈ Icc (-1 : ℝ) 1, ∀ ζ : Fin n → ℂ, (Monotone fun i => (ζ i).im) → ‖ζ‖ ≤ R → ∀ y, 1 ≤ y →
      ‖Sm tl A (up ζ y) F p‖ ≤ L := by
    have der : ∀ j : ℕ, (∀ F : ℝ × E → ℂ, Cls F → ∃ L, 0 ≤ L ∧
      ∀ p ∈ Icc (-1 : ℝ) 1, ∀ ζ : Fin n → ℂ, (Monotone fun i => (ζ i).im) → ‖ζ‖ ≤ R → ∀ y, 1 ≤ y →
        ‖Sm tl A (up ζ y) F p‖ ≤ L * y ^ (2 * j + 1)) → ∀ F : ℝ × E → ℂ, Cls F → ∃ D, 0 ≤ D ∧
      ∀ p ∈ Icc (-1 : ℝ) 1, ∀ ζ : Fin n → ℂ, (Monotone fun i => (ζ i).im) → ‖ζ‖ ≤ R → ∀ y, 1 ≤ y →
        ‖((-(2 * y) / (y ^ 2) ^ 2 : ℝ) : ℂ) * -∑ i, iv n i * Sm tl A (up ζ y) (dT Tv i F) p‖ ≤
          D * (y ^ (2 * j + 1) / y ^ 3) := by
      intro j ih F hF
      choose L hL0 hL using fun i => ih _ (hF.dT (Tv := Tv) i)
      refine ⟨2 * ∑ i, n * L i, mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg n) (hL0 i)), fun p hp ζ hζ hζR y hy => ?_⟩
      have hy0 : 0 < y := by linarith
      have h1 : ‖∑ i, iv n i * Sm tl A (up ζ y) (dT Tv i F) p‖ ≤ (∑ i, n * L i) * y ^ (2 * j + 1) := by
        rw [Finset.sum_mul]
        refine norm_sum_le_of_le _ fun i _ => ?_
        rw [norm_mul, mul_assoc]
        exact mul_le_mul (iv_le i) (hL i p hp ζ hζ hζR y hy) (norm_nonneg _) (Nat.cast_nonneg n)
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (by positivity),
        abs_of_pos (by positivity)]
      calc _ ≤ 2 * y / (y ^ 2) ^ 2 * ((∑ i, n * L i) * y ^ (2 * j + 1)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by field_simp
    have one : ∀ j : ℕ, (∀ F : ℝ × E → ℂ, Cls F → ∃ L, 0 ≤ L ∧
      ∀ p ∈ Icc (-1 : ℝ) 1, ∀ ζ : Fin n → ℂ, (Monotone fun i => (ζ i).im) → ‖ζ‖ ≤ R → ∀ y, 1 ≤ y →
        ‖Sm tl A (up ζ y) F p‖ ≤ L * y ^ (2 * j + 1)) → ∀ F : ℝ × E → ℂ, Cls F → ∃ M, 0 ≤ M ∧
      ∀ p ∈ Icc (-1 : ℝ) 1, ∀ ζ : Fin n → ℂ, (Monotone fun i => (ζ i).im) → ‖ζ‖ ≤ R →
        ‖Sm tl A (up ζ 1) F p‖ ≤ M := by
      intro j ih F hF
      obtain ⟨L, h1, h2⟩ := ih F hF
      exact ⟨L, h1, fun p hp ζ hζ hζR => by simpa using h2 p hp ζ hζ hζR 1 le_rfl⟩
    intro j
    induction j with
    | zero =>
      intro ih F hF
      obtain ⟨D, hD, h1⟩ := der _ ih F hF
      obtain ⟨M, hM, h2⟩ := one _ ih F hF
      refine ⟨M + D, by positivity, fun p hp ζ hζ hζR y hy => ?_⟩
      refine step0 (Φ := fun y => Sm tl A (up ζ y) F p) hD (fun y hy => up_deriv hG hA hF hp hζ hy)
        (h2 p hp ζ hζ hζR) (fun y hy => (h1 p hp ζ hζ hζR y hy).trans (le_of_eq ?_)) hy
      have : y ≠ 0 := by linarith
      rw [mul_zero, zero_add, pow_one]
      field_simp
    | succ j jh =>
      intro ih
      refine jh fun F hF => ?_
      obtain ⟨D, hD, h1⟩ := der _ ih F hF
      obtain ⟨M, hM, h2⟩ := one _ ih F hF
      refine ⟨M + D, by positivity, fun p hp ζ hζ hζR y hy => ?_⟩
      refine stepS (Φ := fun y => Sm tl A (up ζ y) F p) j hM hD (fun y hy => up_deriv hG hA hF hp hζ hy)
        (h2 p hp ζ hζ hζR) (fun y hy => (h1 p hp ζ hζ hζR y hy).trans (le_of_eq ?_)) hy
      have : y ≠ 0 := by linarith
      rw [show 2 * (j + 1) + 1 = 2 * j + 3 by ring, pow_add]
      field_simp
  exact key K (fun F hF => hK F hF R hR) F hF

lemma bdd (hG : Geo tl Tv) (hA : Ok A) {F : ℝ × E → ℂ} (hF : Cls F) {R : ℝ} (hR : 0 ≤ R) : ∃ L, 0 ≤ L ∧
    ∀ p ∈ Icc (-1 : ℝ) 1, ∀ ζ ∈ Hierarchy.orderedTube n, ‖ζ‖ ≤ R → ‖Sm tl A ζ F p‖ ≤ L := by
  obtain ⟨L, h0, h⟩ := bdd0 hG hA hF (R := R + n) (by positivity)
  refine ⟨L, h0, fun p hp ζ hζ hζR => ?_⟩
  have h1 : Tendsto (fun y : ℝ => ζ - (((y ^ 2)⁻¹ : ℝ) : ℂ) • iv n) atTop (𝓝 ζ) := by
    have h2 : Tendsto (fun y : ℝ => (((y ^ 2)⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero))
    simpa using tendsto_const_nhds.sub (h2.smul_const (iv n))
  obtain ⟨y, hy, hy1⟩ := ((h1.eventually ((tubeO n).mem_nhds hζ)).and (eventually_ge_atTop 1)).exists
  have h3 : up (ζ - (((y ^ 2)⁻¹ : ℝ) : ℂ) • iv n) y = ζ := sub_add_cancel _ _
  have h4 := h p hp (ζ - (((y ^ 2)⁻¹ : ℝ) : ℂ) • iv n) (StrictMono.monotone hy) (by
    refine (norm_sub_le _ _).trans (add_le_add hζR ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul (inv_le_one_of_one_le₀ (one_le_pow₀ hy1)) iv_norm (norm_nonneg _) zero_le_one).trans
      (by rw [one_mul])) y hy1
  rwa [h3] at h4

lemma tube_convex (n : ℕ) : Convex ℝ (Hierarchy.orderedTube n) := by
  intro a ha b hb s t hs ht hst i j hij
  have h1 : (a i).im < (a j).im := ha hij
  have h2 : (b i).im < (b j).im := hb hij
  change ((s • a + t • b) i).im < ((s • a + t • b) j).im
  simp only [Pi.add_apply, Pi.smul_apply, Complex.add_im, Complex.smul_im, smul_eq_mul]
  rcases hs.eq_or_lt with h | h
  · have : t = 1 := by linarith
    subst this; subst h; linarith
  · nlinarith [mul_lt_mul_of_pos_left h1 h, mul_le_mul_of_nonneg_left h2.le ht]

/-- Smeared continuations are Lipschitz up to the edge. -/
lemma lip (hG : Geo tl Tv) (hA : Ok A) {F : ℝ × E → ℂ} (hF : Cls F) {R : ℝ} (hR : 0 ≤ R) : ∃ L, 0 ≤ L ∧
    ∀ p ∈ Icc (-1 : ℝ) 1, ∀ ζ ∈ Hierarchy.orderedTube n, ‖ζ‖ ≤ R → ∀ ξ ∈ Hierarchy.orderedTube n, ‖ξ‖ ≤ R →
      ‖Sm tl A ξ F p - Sm tl A ζ F p‖ ≤ L * ‖ξ - ζ‖ := by
  choose L hL0 hL using fun i => bdd hG hA (hF.dT (Tv := Tv) i) hR
  refine ⟨∑ i, L i, Finset.sum_nonneg fun i _ => hL0 i, fun p hp ζ hζ hζR ξ hξ hξR => ?_⟩
  have hp2 : p ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have e : ∀ r : ℝ, ζ + (r : ℂ) • (ξ - ζ) = (1 - r) • ζ + r • ξ := fun r => by
    ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.real_smul]
    push_cast; ring
  have hm : ∀ r ∈ Icc (0 : ℝ) 1, ζ + (r : ℂ) • (ξ - ζ) ∈ Hierarchy.orderedTube n := fun r hr => by
    rw [e]; exact tube_convex n hζ hξ (by linarith [hr.2]) hr.1 (by ring)
  have hn : ∀ r ∈ Icc (0 : ℝ) 1, ‖ζ + (r : ℂ) • (ξ - ζ)‖ ≤ R := fun r hr => by
    have h1 := convex_closedBall (0 : Fin n → ℂ) R (by simpa using hζR) (by simpa using hξR)
      (show 0 ≤ 1 - r by linarith [hr.2]) hr.1 (by ring)
    rw [e]; simpa using h1
  have key := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r : ℝ => Sm tl A (ζ + (r : ℂ) • (ξ - ζ)) F p) (C := (∑ i, L i) * ‖ξ - ζ‖)
    (fun r hr => ((Sm_deriv hG hA hF hp2 ζ (ξ - ζ) (hm r hr)).comp_ofReal).hasDerivWithinAt)
    (fun r hr => by
      rw [norm_neg, Finset.sum_mul]
      refine norm_sum_le_of_le _ fun i _ => ?_
      rw [norm_mul, mul_comm]
      exact mul_le_mul (hL i p hp _ (hm r hr) (hn r hr)) (norm_le_pi_norm _ i) (norm_nonneg _) (hL0 i))
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  simpa using key

/-- A Lipschitz function has limits at the closure. -/
lemma lim_of_lip {V : Type*} [NormedAddCommGroup V] {D : Set V} {f : V → ℂ} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ x ∈ D, ∀ y ∈ D, ‖f y - f x‖ ≤ L * ‖y - x‖) {x0 : V} (hx : x0 ∈ closure D) :
    ∃ m, ∀ x ∈ D, ‖f x - m‖ ≤ L * ‖x - x0‖ := by
  obtain ⟨u, hu, hu0⟩ := mem_closure_iff_seq_limit.1 hx
  have h1 : CauchySeq fun k => f (u k) := by
    have h2 := hu0.cauchySeq
    rw [Metric.cauchySeq_iff] at h2 ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := h2 (ε / (L + 1)) (by positivity)
    refine ⟨N, fun k hk m hm => ?_⟩
    have h3 := hN k hk m hm
    rw [dist_eq_norm] at h3 ⊢
    rw [lt_div_iff₀ (by positivity)] at h3
    have := h _ (hu m) _ (hu k)
    nlinarith [norm_nonneg (u k - u m)]
  obtain ⟨m, hm⟩ := cauchySeq_tendsto_of_complete h1
  refine ⟨m, fun x hx => ?_⟩
  exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub hm).norm ((tendsto_const_nhds.sub hu0).norm.const_mul L)
    fun k => h _ (hu k) _ hx

/-- Edge values of smeared continuations. -/
lemma edge (hG : Geo tl Tv) (hA : Ok A) {F : ℝ × E → ℂ} (hF : Cls F) {R : ℝ} (hR : 0 ≤ R) : ∃ L, 0 ≤ L ∧
    ∀ p ∈ Icc (-1 : ℝ) 1, ∀ ζ0 ∈ closure (Hierarchy.orderedTube n), ‖ζ0‖ < R → ∃ m,
      ∀ ζ ∈ Hierarchy.orderedTube n, ‖ζ‖ ≤ R → ‖Sm tl A ζ F p - m‖ ≤ L * ‖ζ - ζ0‖ := by
  obtain ⟨L, h0, h⟩ := lip hG hA hF hR
  refine ⟨L, h0, fun p hp ζ0 h1 h2 => ?_⟩
  obtain ⟨m, hm⟩ := lim_of_lip (D := Hierarchy.orderedTube n ∩ {ζ | ‖ζ‖ ≤ R}) (f := fun ζ => Sm tl A ζ F p) h0
    (fun x hx y hy => h p hp x hx.1 hx.2 y hy.1 hy.2) (x0 := ζ0) (by
      rw [mem_closure_iff_nhds]
      intro t ht
      obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ := mem_closure_iff_nhds.1 h1 (t ∩ {ζ | ‖ζ‖ < R})
        (inter_mem ht ((isOpen_lt continuous_norm continuous_const).mem_nhds h2))
      exact ⟨z, hz1, hz3, show ‖z‖ ≤ R from le_of_lt hz2⟩)
  exact ⟨m, fun ζ h3 h4 => hm ζ ⟨h3, h4⟩⟩

end Bounds

section Rotation
open scoped ContDiff
variable {n : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {tl : E →L[ℝ] (Fin n → ℂ) × S} {Tv : Fin n → E}

/-- Coordinates in the plane of the time and one space direction. -/
structure Rot (tl : E →L[ℝ] (Fin n → ℂ) × S) (Tv : Fin n → E) (t u : Fin n → E →L[ℝ] ℝ) (Ev : Fin n → E)
    (e : Fin n → S) : Prop where
  ht : ∀ x i, (tl x).1 i = (t i x : ℂ)
  tT : ∀ i j, t i (Tv j) = if i = j then 1 else 0
  tE : ∀ i j, t i (Ev j) = 0
  uT : ∀ i j, u i (Tv j) = 0
  uE : ∀ i j, u i (Ev j) = if i = j then 1 else 0
  Ev : ∀ i, tl (Ev i) = (0, e i)

variable {t u : Fin n → E →L[ℝ] ℝ} {Ev : Fin n → E} {e : Fin n → S}

/-- The simultaneous boost. -/
def bo (Tv : Fin n → E) (t u : Fin n → E →L[ℝ] ℝ) (Ev : Fin n → E) (χ : ℝ) (x : E) : E :=
  x + ∑ i, (((Real.cosh χ - 1) * t i x + Real.sinh χ * u i x) • Tv i +
    ((Real.cosh χ - 1) * u i x + Real.sinh χ * t i x) • Ev i)

lemma bo_t (hR : Rot tl Tv t u Ev e) (χ : ℝ) (x : E) (i : Fin n) :
    t i (bo Tv t u Ev χ x) = Real.cosh χ * t i x + Real.sinh χ * u i x := by
  simp only [bo, map_add, map_sum, map_smul, hR.tT, hR.tE, smul_eq_mul, mul_ite, mul_one, mul_zero, add_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

lemma bo_u (hR : Rot tl Tv t u Ev e) (χ : ℝ) (x : E) (i : Fin n) :
    u i (bo Tv t u Ev χ x) = Real.cosh χ * u i x + Real.sinh χ * t i x := by
  simp only [bo, map_add, map_sum, map_smul, hR.uT, hR.uE, smul_eq_mul, mul_ite, mul_one, mul_zero, zero_add,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

lemma bo_inv (hR : Rot tl Tv t u Ev e) (χ : ℝ) (x : E) : bo Tv t u Ev χ (bo Tv t u Ev (-χ) x) = x := by
  have h := Real.cosh_sq χ
  rw [bo]
  simp only [bo_t hR, bo_u hR, Real.cosh_neg, Real.sinh_neg]
  rw [bo, add_assoc, ← Finset.sum_add_distrib]
  refine (congrArg _ (Finset.sum_eq_zero fun i _ => ?_)).trans (add_zero x)
  simp only [Real.cosh_neg, Real.sinh_neg]
  have h1 : ∀ a b c d : ℝ, a + c = 0 → b + d = 0 → a • Tv i + b • Ev i + (c • Tv i + d • Ev i) = 0 := by
    intro a b c d h1 h2
    rw [add_add_add_comm, ← add_smul, ← add_smul, h1, h2, zero_smul, zero_smul, add_zero]
  exact h1 _ _ _ _ (by linear_combination (t i x) * h) (by linear_combination (u i x) * h)

lemma bo_smooth : ContDiff ℝ ∞ fun q : ℝ × E => bo Tv t u Ev q.1 q.2 := by
  unfold bo
  have hc : ContDiff ℝ ∞ fun q : ℝ × E => Real.cosh q.1 := Real.contDiff_cosh.comp contDiff_fst
  have hs : ContDiff ℝ ∞ fun q : ℝ × E => Real.sinh q.1 := Real.contDiff_sinh.comp contDiff_fst
  have ht : ∀ i, ContDiff ℝ ∞ fun q : ℝ × E => t i q.2 := fun i => (t i).contDiff.comp contDiff_snd
  have hu : ∀ i, ContDiff ℝ ∞ fun q : ℝ × E => u i q.2 := fun i => (u i).contDiff.comp contDiff_snd
  exact contDiff_snd.add (ContDiff.sum fun i _ =>
    ((((hc.sub contDiff_const).mul (ht i)).add (hs.mul (hu i))).smul contDiff_const).add
      ((((hc.sub contDiff_const).mul (hu i)).add (hs.mul (ht i))).smul contDiff_const))

/-- The boosted tests. -/
def fam (Tv : Fin n → E) (t u : Fin n → E →L[ℝ] ℝ) (Ev : Fin n → E) (f : E → ℂ) : ℝ × E → ℂ :=
  fun q => f (bo Tv t u Ev (-q.1) q.2)

lemma fam_cls (hR : Rot tl Tv t u Ev e) {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Cls (fam Tv t u Ev f) := by
  refine ⟨hf.comp (bo_smooth.comp (contDiff_fst.neg.prodMk contDiff_snd)),
    (fun q : ℝ × E => bo Tv t u Ev q.1 q.2) '' (Icc (-2) 2 ×ˢ tsupport f),
    (isCompact_Icc.prod hc).image bo_smooth.continuous, fun p hp x hx => ?_⟩
  by_contra h
  exact hx ⟨(p, bo Tv t u Ev (-p) x), ⟨⟨hp.1.le, hp.2.le⟩, subset_tsupport _ h⟩, bo_inv hR p x⟩

/-- The generator on tests. -/
def gN (Tv : Fin n → E) (t u : Fin n → E →L[ℝ] ℝ) (Ev : Fin n → E) (f : E → ℂ) (x : E) : ℂ :=
  -∑ i, ((u i x : ℂ) * fderiv ℝ f x (Tv i) + (t i x : ℂ) * fderiv ℝ f x (Ev i))

lemma bo_zero (x : E) : bo Tv t u Ev 0 x = x := by simp [bo]

lemma fam_dP {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (x : E) :
    dP (fam Tv t u Ev f) (0, x) = gN Tv t u Ev f x := by
  have h1 : HasDerivAt (fun p : ℝ => bo Tv t u Ev (-p) x)
      (∑ i, ((-u i x) • Tv i + (-t i x) • Ev i)) 0 := by
    unfold bo
    refine (HasDerivAt.fun_sum fun i _ => ?_).const_add x
    have hc : HasDerivAt (fun p : ℝ => Real.cosh (-p)) 0 0 := by
      exact ((Real.hasDerivAt_cosh (-0)).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).congr_deriv (by simp)
    have hs : HasDerivAt (fun p : ℝ => Real.sinh (-p)) (-1) 0 := by
      exact ((Real.hasDerivAt_sinh (-0)).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).congr_deriv (by simp)
    refine HasDerivAt.add (HasDerivAt.smul_const ?_ _) (HasDerivAt.smul_const ?_ _)
    · exact (((hc.sub_const 1).mul_const (t i x)).add (hs.mul_const (u i x))).congr_deriv (by ring)
    · exact (((hc.sub_const 1).mul_const (u i x)).add (hs.mul_const (t i x))).congr_deriv (by ring)
  have hF : ContDiff ℝ ∞ (fam Tv t u Ev f) := hf.comp (bo_smooth.comp (contDiff_fst.neg.prodMk contDiff_snd))
  have h2 : HasDerivAt (fun p : ℝ => (p, x)) (1, 0) 0 := (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x)
  have h3 := (hF.differentiable (by simp) (0, x)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
  have h5 : HasFDerivAt f (fderiv ℝ f x) (bo Tv t u Ev (-0) x) := by
    rw [neg_zero, bo_zero]; exact (hf.differentiable (by simp) x).hasFDerivAt
  have h4 := h5.comp_hasDerivAt (0 : ℝ) h1
  refine (h3.unique h4).trans ?_
  simp only [map_sum, map_add, map_smul, Complex.real_smul, gN, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast; ring

/-- A quadratic error from a bounded second derivative. -/
lemma quad {Φ Φ1 Φ2 : ℝ → ℂ} {L : ℝ} (h1 : ∀ p ∈ Icc (-1 : ℝ) 1, HasDerivAt Φ (Φ1 p) p)
    (h2 : ∀ p ∈ Icc (-1 : ℝ) 1, HasDerivAt Φ1 (Φ2 p) p) (h3 : ∀ p ∈ Icc (-1 : ℝ) 1, ‖Φ2 p‖ ≤ L) {p : ℝ}
    (hp : p ∈ Icc (-1 : ℝ) 1) : ‖Φ p - Φ 0 - p * Φ1 0‖ ≤ L * |p| ^ 2 := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have hL : 0 ≤ L := (norm_nonneg _).trans (h3 0 h0)
  let D : Set ℝ := {r | |r| ≤ |p|}
  have hD : Convex ℝ D := by
    have : D = closedBall 0 |p| := by ext; simp [D]
    rw [this]; exact convex_closedBall _ _
  have hD1 : D ⊆ Icc (-1) 1 := fun r hr => abs_le.1 (le_trans hr (abs_le.2 hp))
  have h4 : ∀ r ∈ D, ‖Φ1 r - Φ1 0‖ ≤ L * |p| := fun r hr => by
    have := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun q hq => (h2 q hq).hasDerivWithinAt) h3 h0 (hD1 hr)
    rw [sub_zero, Real.norm_eq_abs] at this
    exact this.trans (mul_le_mul_of_nonneg_left hr hL)
  have h5 := hD.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r => Φ r - r * Φ1 0)
    (f' := fun r => Φ1 r - Φ1 0) (C := L * |p|) (fun r hr => by
      have h6 : HasDerivAt (fun r : ℝ => (r : ℂ) * Φ1 0) (Φ1 0) r := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (Φ1 0)
      exact ((h1 r (hD1 hr)).sub h6).hasDerivWithinAt) h4 (show (0 : ℝ) ∈ D by simp [D]) (show p ∈ D from le_refl |p|)
  rw [sub_zero, Real.norm_eq_abs] at h5
  calc _ = ‖Φ p - p * Φ1 0 - (Φ 0 - ((0 : ℝ) : ℂ) * Φ1 0)‖ := by congr 1; push_cast; ring
    _ ≤ _ := h5
    _ = _ := by ring

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Values at the corner of the tube depend smoothly on the parameter. -/
lemma corner (hG : Geo tl Tv) {A : (Fin n → ℂ) × S → ℂ} (hA : Ok A) {F : ℝ × E → ℂ} (hF : Cls F)
    {η : ℝ → Fin n → ℂ} (hη : ∀ᶠ r in 𝓝[>] (0 : ℝ), η r ∈ Hierarchy.orderedTube n)
    (hη0 : Tendsto η (𝓝[>] 0) (𝓝 0)) {v : ℝ → ℂ}
    (hv : ∀ χ ∈ Icc (-1 : ℝ) 1, Tendsto (fun r => Sm tl A (η r) F χ) (𝓝[>] 0) (𝓝 (v χ))) :
    ∃ v', Tendsto (fun r => Sm tl A (η r) (dP F) 0) (𝓝[>] 0) (𝓝 v') ∧ HasDerivAt v v' 0 := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have hcl : (0 : Fin n → ℂ) ∈ closure (Hierarchy.orderedTube n) := mem_closure_of_tendsto hη0 hη
  obtain ⟨L1, hL1, h1⟩ := edge hG hA hF.dP (R := 1) zero_le_one
  obtain ⟨v', hv'⟩ := h1 0 h0 0 hcl (by simp)
  obtain ⟨L, hL, h2⟩ := bdd hG hA hF.dP.dP (R := 1) zero_le_one
  have hn : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖η r‖ ≤ 1 := by
    have := hη0.norm; rw [norm_zero] at this
    exact this.eventually (ge_mem_nhds zero_lt_one)
  have t1 : Tendsto (fun r => Sm tl A (η r) (dP F) 0) (𝓝[>] 0) (𝓝 v') := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h3 : Tendsto (fun r => L1 * ‖η r - 0‖) (𝓝[>] 0) (𝓝 0) := by
      have := ((hη0.sub_const 0).norm).const_mul L1
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h3
    filter_upwards [hη, hn] with r a b using hv' _ a b
  refine ⟨v', t1, ?_⟩
  have key : ∀ χ ∈ Icc (-1 : ℝ) 1, ‖v χ - v 0 - χ * v'‖ ≤ L * |χ| ^ 2 := fun χ hχ => by
    refine le_of_tendsto (((hv χ hχ).sub (hv 0 h0)).sub (t1.const_mul (χ : ℂ))).norm ?_
    filter_upwards [hη, hn] with r a b
    have m2 : ∀ p ∈ Icc (-1 : ℝ) 1, p ∈ Ioo (-2 : ℝ) 2 := fun p hp => ⟨by linarith [hp.1], by linarith [hp.2]⟩
    exact quad (fun p hp => Sm_param hG hA hF (m2 p hp) a) (fun p hp => Sm_param hG hA hF.dP (m2 p hp) a)
      (fun p hp => h2 p hp _ a b) hχ
  rw [hasDerivAt_iff_isLittleO]
  have h4 : (fun χ : ℝ => v χ - v 0 - (χ - 0) • v') =O[𝓝 0] fun χ : ℝ => χ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound L ?_
    filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)] with χ hχ
    rw [sub_zero, Complex.real_smul, norm_pow, Real.norm_eq_abs]
    exact key χ hχ
  refine h4.trans_isLittleO ?_
  simpa using Asymptotics.isLittleO_pow_id (𝕜 := ℝ) (n := 2) (by norm_num)

/-- Infinitesimal covariance at the corner. -/
lemma inf_inv (hG : Geo tl Tv) {J : Type*} [Fintype J] [DecidableEq J] {A : J → (Fin n → ℂ) × S → ℂ}
    (hA : ∀ b, Ok (A b)) {F : ℝ × E → ℂ} (hF : Cls F)
    {η : ℝ → Fin n → ℂ} (hη : ∀ᶠ r in 𝓝[>] (0 : ℝ), η r ∈ Hierarchy.orderedTube n)
    (hη0 : Tendsto η (𝓝[>] 0) (𝓝 0)) {v : J → ℝ → ℂ}
    (hv : ∀ b, ∀ χ ∈ Icc (-1 : ℝ) 1, Tendsto (fun r => Sm tl (A b) (η r) F χ) (𝓝[>] 0) (𝓝 (v b χ)))
    {M : ℝ → J → ℂ} {K : J → ℂ} (hM : ∀ b, HasDerivAt (fun χ => M χ b) (K b) 0) (a : J)
    (hM0 : ∀ b, M 0 b = if b = a then 1 else 0) (hc : ∀ χ ∈ Icc (-1 : ℝ) 1, v a 0 = ∑ b, M χ b * v b χ) :
    Tendsto (fun r => ∑ b, K b * Sm tl (A b) (η r) F 0 + Sm tl (A a) (η r) (dP F) 0) (𝓝[>] 0) (𝓝 0) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  choose v' hv1 hv2 using fun b => corner hG (hA b) hF hη hη0 (hv b)
  have h1 : HasDerivAt (fun χ => ∑ b, M χ b * v b χ) (∑ b, (K b * v b 0 + M 0 b * v' b)) 0 :=
    HasDerivAt.fun_sum fun b _ => (hM b).mul (hv2 b)
  have h2 : HasDerivAt (fun χ => ∑ b, M χ b * v b χ) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (v a 0)).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)] with χ hχ
    exact (hc χ hχ).symm
  have h3 := h1.unique h2
  rw [Finset.sum_add_distrib] at h3
  simp only [hM0, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h3
  rw [← h3]
  exact (tendsto_finsetSum _ fun b _ => (hv b 0 h0).const_mul (K b)).add (hv1 a)

end Rotation

section Pde
open scoped ContDiff
variable {n : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {tl : E →L[ℝ] (Fin n → ℂ) × S} {Tv : Fin n → E}
variable {t u : Fin n → E →L[ℝ] ℝ} {Ev : Fin n → E} {e : Fin n → S}

/-- A single test as a constant family. -/
def cst (f : E → ℂ) : ℝ × E → ℂ := fun q => f q.2

lemma cst_cls {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : Cls (cst f) :=
  ⟨hf.comp contDiff_snd, tsupport f, hc, fun _ _ x hx => image_eq_zero_of_notMem_tsupport (f := f) (x := x) hx⟩

/-- Smooth tests of compact support. -/
structure Tst (f : E → ℂ) : Prop where
  sm : ContDiff ℝ ∞ f
  cs : HasCompactSupport f

lemma Tst.cls {f : E → ℂ} (h : Tst f) : Cls (cst f) := cst_cls h.sm h.cs
lemma Tst.der {f : E → ℂ} (h : Tst f) (v : E) : Tst fun x => fderiv ℝ f x v :=
  ⟨(h.sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, h.cs.fderiv_apply ℝ v⟩
lemma Tst.mul {f : E → ℂ} (h : Tst f) (m : E →L[ℝ] ℝ) : Tst fun x => (m x : ℂ) * f x :=
  ⟨(Complex.ofRealCLM.contDiff.comp m.contDiff).mul h.sm, h.cs.mul_left⟩
lemma Tst.add {f g : E → ℂ} (h : Tst f) (h' : Tst g) : Tst fun x => f x + g x := ⟨h.sm.add h'.sm, h.cs.add h'.cs⟩
lemma Tst.zero : Tst fun _ : E => (0 : ℂ) := ⟨contDiff_const, HasCompactSupport.zero⟩
lemma Tst.sum {ι : Type*} (s : Finset ι) {f : ι → E → ℂ} (h : ∀ i, Tst (f i)) : Tst fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Tst.zero
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih
lemma Tst.smul {f : E → ℂ} (h : Tst f) (c : ℂ) : Tst fun x => c * f x := ⟨contDiff_const.mul h.sm, h.cs.mul_left⟩
lemma Tst.gen {f : E → ℂ} (h : Tst f) : Tst (gN Tv t u Ev f) := by
  have h1 := (Tst.sum Finset.univ fun i => ((h.der (Tv i)).mul (u i)).add ((h.der (Ev i)).mul (t i))).smul (-1)
  have e : (gN Tv t u Ev f) = fun x => (-1 : ℂ) * ∑ i, ((u i x : ℂ) * fderiv ℝ f x (Tv i) + (t i x : ℂ) * fderiv ℝ f x (Ev i)) :=
    funext fun x => by rw [gN, neg_one_mul]
  rw [e]; exact h1
lemma Tst.shift {f : E → ℂ} (h : Tst f) (y : E) : Tst fun x => f (x - y) :=
  ⟨h.sm.comp (contDiff_id.sub contDiff_const), by
    have h1 := h.cs.comp_homeomorph (Homeomorph.addRight (-y))
    have e : (fun x => f (x - y)) = f ∘ (Homeomorph.addRight (-y)) := funext fun x => by simp [sub_eq_add_neg]
    rw [e]; exact h1⟩

/-- The shifted generator. -/
lemma gN_shift (hR : Rot tl Tv t u Ev e) (f : E → ℂ) (h : Fin n → ℝ) (s : ℝ) (x : E) :
    gN Tv t u Ev f (x - s • ∑ i, h i • Tv i) = gN Tv t u Ev (fun x => f (x - s • ∑ i, h i • Tv i)) x +
      ∑ i, (s * h i : ℂ) * fderiv ℝ (fun x => f (x - s • ∑ i, h i • Tv i)) x (Ev i) := by
  have ht : ∀ i, t i (∑ i, h i • Tv i) = h i := fun i => by simp [hR.tT]
  have hu : ∀ i, u i (∑ i, h i • Tv i) = 0 := fun i => by simp [hR.uT]
  simp only [gN, fderiv_comp_sub, map_sub, map_smul, ht, hu, smul_eq_mul, mul_zero, sub_zero]
  rw [← sub_eq_iff_eq_add', sub_neg_eq_add, neg_add_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast; ring

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
variable {A : (Fin n → ℂ) × S → ℂ}

lemma Sm_int (hG : Geo tl Tv) (hA : Ok A) {ζ : Fin n → ℂ} (h : ζ ∈ Hierarchy.orderedTube n) {f : E → ℂ}
    (hf : Tst f) : Integrable fun x => A (tl x + tm ζ) * f x :=
  ((gcont hG hA h).mul hf.sm.continuous).integrable_of_hasCompactSupport hf.cs.mul_left

lemma Sm_add (hG : Geo tl Tv) (hA : Ok A) {ζ : Fin n → ℂ} (h : ζ ∈ Hierarchy.orderedTube n) {f g : E → ℂ}
    (hf : Tst f) (hg : Tst g) : Sm tl A ζ (cst fun x => f x + g x) 0 = Sm tl A ζ (cst f) 0 + Sm tl A ζ (cst g) 0 := by
  unfold Sm cst
  rw [← integral_add (Sm_int hG hA h hf) (Sm_int hG hA h hg)]
  exact integral_congr_ae (Eventually.of_forall fun x => mul_add _ _ _)

lemma Sm_smul (ζ : Fin n → ℂ) (c : ℂ) (f : E → ℂ) :
    Sm tl A ζ (cst fun x => c * f x) 0 = c * Sm tl A ζ (cst f) 0 := by
  unfold Sm cst
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => mul_left_comm _ _ _)

lemma Sm_sum (hG : Geo tl Tv) (hA : Ok A) {ζ : Fin n → ℂ} (h : ζ ∈ Hierarchy.orderedTube n) {ι : Type*} (s : Finset ι)
    {f : ι → E → ℂ} (hf : ∀ i, Tst (f i)) :
    Sm tl A ζ (cst fun x => ∑ i ∈ s, f i x) 0 = ∑ i ∈ s, Sm tl A ζ (cst (f i)) 0 := by
  unfold Sm cst
  rw [← integral_finsetSum _ fun i _ => Sm_int hG hA h (hf i)]
  exact integral_congr_ae (Eventually.of_forall fun x => Finset.mul_sum _ _ _)

/-- A real shift of the times moves the test. -/
lemma Sm_shift (ζ κ : Fin n → ℂ) (H : E) (hH : tl H = tm κ) (s : ℝ) (f : E → ℂ) :
    Sm tl A (ζ + (s : ℂ) • κ) (cst f) 0 = Sm tl A ζ (cst fun x => f (x - s • H)) 0 := by
  unfold Sm cst
  rw [← integral_add_right_eq_self (fun x => A (tl x + tm ζ) * f (x - s • H)) (s • H)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h1 : tl (x + s • H) + tm ζ = tl x + tm (ζ + (s : ℂ) • κ) := by
    rw [map_add, map_smul, hH, tm_add, add_assoc]
    congr 1
    rw [add_comm]
    congr 1
    refine Prod.ext (funext fun i => ?_) (smul_zero s)
    exact Complex.real_smul
  simp only [h1, add_sub_cancel_right]

/-- Limits at real points of a line of times. -/
lemma edgeT (hG : Geo tl Tv) (hA : Ok A) {F : ℝ × E → ℂ} (hF : Cls F) {h : Fin n → ℝ} (hh : StrictMono h) (s : ℂ)
    (hs : s.im = 0) : ∃ m, Tendsto (fun w : ℂ => Sm tl A (w • fun i => (h i : ℂ)) F 0) (𝓝[{w | 0 < w.im}] s) (𝓝 m) := by
  let κ : Fin n → ℂ := fun i => (h i : ℂ)
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have hm : ∀ w : ℂ, 0 < w.im → w • κ ∈ Hierarchy.orderedTube n := fun w hw i j hij => by
    change (w * (h i : ℂ)).im < (w * (h j : ℂ)).im
    rw [Complex.im_mul_ofReal, Complex.im_mul_ofReal]
    exact mul_lt_mul_of_pos_left (hh hij) hw
  have hc : Tendsto (fun w : ℂ => w • κ) (𝓝[{w | 0 < w.im}] s) (𝓝 (s • κ)) :=
    ((continuous_id.smul continuous_const).tendsto s).mono_left nhdsWithin_le_nhds
  have hne : (𝓝[{w : ℂ | 0 < w.im}] s).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, Complex.closure_setOf_lt_im]
    exact hs.ge
  have hu : ∀ᶠ w in 𝓝[{w : ℂ | 0 < w.im}] s, w • κ ∈ Hierarchy.orderedTube n := by
    filter_upwards [self_mem_nhdsWithin] with w hw using hm w hw
  obtain ⟨L, hL, h1⟩ := edge hG hA hF (R := ‖s • κ‖ + 1) (by positivity)
  obtain ⟨m, h2⟩ := h1 0 h0 (s • κ) (mem_closure_of_tendsto hc hu) (by linarith)
  refine ⟨m, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h3 : Tendsto (fun w : ℂ => L * ‖w • κ - s • κ‖) (𝓝[{w | 0 < w.im}] s) (𝓝 0) := by
    simpa using ((hc.sub_const (s • κ)).norm).const_mul L
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h3
  filter_upwards [hu, hc.norm.eventually (ge_mem_nhds (show ‖s • κ‖ < ‖s • κ‖ + 1 by linarith))] with w a b
  exact h2 _ a b

/-- Imaginary times. -/
def ih (h : Fin n → ℝ) : Fin n → ℂ := fun i => (h i : ℂ) * Complex.I

lemma ih_mem {h : Fin n → ℝ} (hh : StrictMono h) : ih h ∈ Hierarchy.orderedTube n := by
  change StrictMono fun i => ((h i : ℂ) * Complex.I).im
  simpa using hh

/-- The residual of the infinitesimal covariance. -/
def res (tl : E →L[ℝ] (Fin n → ℂ) × S) (Tv : Fin n → E) (t u : Fin n → E →L[ℝ] ℝ) (Ev : Fin n → E)
    {J : Type*} [Fintype J] (A : J → (Fin n → ℂ) × S → ℂ) (K : J → ℂ) (a : J) (h : Fin n → ℝ) (x : E) : ℂ :=
  ∑ b, K b * A b (tl x + tm (ih h)) +
    ∑ i, ((u i x : ℂ) * fderiv ℝ (A a) (tl x + tm (ih h)) (tl (Tv i)) +
      ((t i x : ℂ) + (h i : ℂ) * Complex.I) * fderiv ℝ (A a) (tl x + tm (ih h)) (tl (Ev i)))

/-- The smeared residual. -/
lemma res_int (hG : Geo tl Tv) (hR : Rot tl Tv t u Ev e) {J : Type*} [Fintype J] {A : J → (Fin n → ℂ) × S → ℂ}
    (hA : ∀ b, Ok (A b)) (K : J → ℂ) (a : J) {h : Fin n → ℝ} (hh : StrictMono h) {f : E → ℂ} (hf : Tst f) :
    ∫ x, res tl Tv t u Ev A K a h x * f x = ∑ b, K b * Sm tl (A b) (ih h) (cst f) 0 +
      Sm tl (A a) (ih h) (cst (gN Tv t u Ev f)) 0 -
        ∑ i, (h i * Complex.I) * Sm tl (A a) (ih h) (cst fun x => fderiv ℝ f x (Ev i)) 0 := by
  have hm := ih_mem hh
  have hd : ∀ v, Continuous fun x => fderiv ℝ (A a) (tl x + tm (ih h)) v := fun v => by
    rw [← continuousOn_univ]
    exact (dcont (hA a) v).comp (f := fun x => tl x + tm (ih h)) (by fun_prop) fun x _ => tl_mem hG hm x
  have hi : ∀ v (g : E → ℂ), Tst g → Integrable fun x => fderiv ℝ (A a) (tl x + tm (ih h)) v * g x := fun v g hg =>
    ((hd v).mul hg.sm.continuous).integrable_of_hasCompactSupport hg.cs.mul_left
  have p1 : ∀ i, ∫ x, fderiv ℝ (A a) (tl x + tm (ih h)) (tl (Tv i)) * ((u i x : ℂ) * f x) =
      -∫ x, A a (tl x + tm (ih h)) * ((u i x : ℂ) * fderiv ℝ f x (Tv i)) := fun i =>
    parts hG (hA a) hm (Tv i) (u i).contDiff (fun x => by rw [(u i).fderiv, hR.uT]) hf.sm hf.cs
  have p2 : ∀ i, ∫ x, fderiv ℝ (A a) (tl x + tm (ih h)) (tl (Ev i)) * ((t i x : ℂ) * f x) =
      -∫ x, A a (tl x + tm (ih h)) * ((t i x : ℂ) * fderiv ℝ f x (Ev i)) := fun i =>
    parts hG (hA a) hm (Ev i) (t i).contDiff (fun x => by rw [(t i).fderiv, hR.tE]) hf.sm hf.cs
  have p3 : ∀ i, ∫ x, fderiv ℝ (A a) (tl x + tm (ih h)) (tl (Ev i)) * f x =
      -∫ x, A a (tl x + tm (ih h)) * fderiv ℝ f x (Ev i) := fun i => by
    have := parts hG (hA a) hm (Ev i) (m := fun _ => 1) contDiff_const (fun x => by simp) hf.sm hf.cs
    simpa using this
  have e1 : ∀ x, res tl Tv t u Ev A K a h x * f x = ∑ b, K b * (A b (tl x + tm (ih h)) * f x) +
      ∑ i, (fderiv ℝ (A a) (tl x + tm (ih h)) (tl (Tv i)) * ((u i x : ℂ) * f x) +
        fderiv ℝ (A a) (tl x + tm (ih h)) (tl (Ev i)) * ((t i x : ℂ) * f x) +
          (h i * Complex.I) * (fderiv ℝ (A a) (tl x + tm (ih h)) (tl (Ev i)) * f x)) := fun x => by
    rw [res, add_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun b _ => by ring
    · exact Finset.sum_congr rfl fun b _ => by ring
  simp only [e1]
  have i1 := fun i => hi (tl (Tv i)) _ (hf.mul (u i))
  have i2 := fun i => hi (tl (Ev i)) _ (hf.mul (t i))
  have i3 := fun i => (hi (tl (Ev i)) _ hf).const_mul (h i * Complex.I)
  have i4 : ∀ i, Integrable fun x => fderiv ℝ (A a) (tl x + tm (ih h)) (tl (Tv i)) * ((u i x : ℂ) * f x) +
        fderiv ℝ (A a) (tl x + tm (ih h)) (tl (Ev i)) * ((t i x : ℂ) * f x) +
          (h i * Complex.I) * (fderiv ℝ (A a) (tl x + tm (ih h)) (tl (Ev i)) * f x) :=
    fun i => ((i1 i).add (i2 i)).add (i3 i)
  rw [integral_add (integrable_finsetSum _ fun b _ => (Sm_int hG (hA b) hm hf).const_mul _)
    (integrable_finsetSum _ fun i _ => i4 i),
    integral_finsetSum _ (fun b _ => (Sm_int hG (hA b) hm hf).const_mul _),
    integral_finsetSum _ (fun i _ => i4 i), add_sub_assoc]
  congr 1
  · exact Finset.sum_congr rfl fun b _ => integral_const_mul _ _
  · have q1 : ∀ i, Tst fun x => (u i x : ℂ) * fderiv ℝ f x (Tv i) + (t i x : ℂ) * fderiv ℝ f x (Ev i) :=
      fun i => ((hf.der (Tv i)).mul (u i)).add ((hf.der (Ev i)).mul (t i))
    have q2 : Sm tl (A a) (ih h) (cst (gN Tv t u Ev f)) 0 = ∑ i, -((∫ x, A a (tl x + tm (ih h)) *
        ((u i x : ℂ) * fderiv ℝ f x (Tv i))) + ∫ x, A a (tl x + tm (ih h)) * ((t i x : ℂ) * fderiv ℝ f x (Ev i))) := by
      have e2 : gN Tv t u Ev f = fun x => (-1 : ℂ) * ∑ i, ((u i x : ℂ) * fderiv ℝ f x (Tv i) + (t i x : ℂ) * fderiv ℝ f x (Ev i)) :=
        funext fun x => by rw [gN, neg_one_mul]
      rw [e2, Sm_smul, Sm_sum hG (hA a) hm _ q1, neg_one_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Sm_add hG (hA a) hm ((hf.der (Tv i)).mul (u i)) ((hf.der (Ev i)).mul (t i))]
      rfl
    rw [q2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have a1 := integral_add ((i1 i).add (i2 i)) (i3 i)
    have a2 := integral_add (i1 i) (i2 i)
    refine a1.trans ?_
    have a3 : ∫ x, (h i * Complex.I) * (fderiv ℝ (A a) (tl x + tm (ih h)) (tl (Ev i)) * f x) =
      (h i * Complex.I) * -∫ x, A a (tl x + tm (ih h)) * fderiv ℝ f x (Ev i) := by
      rw [integral_const_mul, p3]
    refine (congrArg₂ (· + ·) a2 a3).trans ?_
    rw [p1, p2]
    change _ = _ - _ * ∫ x, A a (tl x + tm (ih h)) * fderiv ℝ f x (Ev i)
    ring

end Pde

section Path
open scoped ContDiff
variable {n : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {tl : E →L[ℝ] (Fin n → ℂ) × S} {Tv : Fin n → E}
variable {t u : Fin n → E →L[ℝ] ℝ} {Ev : Fin n → E} {e : Fin n → S}
variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- **The infinitesimal covariance holds inside the tube.** -/
lemma pde (hG : Geo tl Tv) (hR : Rot tl Tv t u Ev e) {J : Type*} [Fintype J] {A : J → (Fin n → ℂ) × S → ℂ}
    (hA : ∀ b, Ok (A b)) (K : J → ℂ) (a : J) (Q : Set (E → ℂ)) (hQ : ∀ f ∈ Q, Tst f)
    (hQs : ∀ f ∈ Q, ∀ y, (fun x => f (x - y)) ∈ Q)
    (hQd : ∀ R : E → ℂ, Continuous R → (∀ f ∈ Q, ∫ x, R x * f x = 0) → ∀ x, R x = 0)
    (hinv : ∀ f ∈ Q, ∀ h : Fin n → ℝ, StrictMono h → Tendsto (fun r : ℝ =>
      ∑ b, K b * Sm tl (A b) ((r * Complex.I) • fun i => (h i : ℂ)) (cst f) 0 +
        Sm tl (A a) ((r * Complex.I) • fun i => (h i : ℂ)) (cst (gN Tv t u Ev f)) 0) (𝓝[>] 0) (𝓝 0))
    {h : Fin n → ℝ} (hh : StrictMono h) (x : E) : res tl Tv t u Ev A K a h x = 0 := by
  have hm := ih_mem hh
  have hd : ∀ v, Continuous fun x => fderiv ℝ (A a) (tl x + tm (ih h)) v := fun v => by
    rw [← continuousOn_univ]
    exact (dcont (hA a) v).comp (f := fun x => tl x + tm (ih h)) (by fun_prop) fun x _ => tl_mem hG hm x
  refine hQd _ ?_ (fun f hf => ?_) x
  · unfold res
    exact (continuous_finset_sum _ fun b _ => continuous_const.mul (gcont hG (hA b) hm)).add
      (continuous_finset_sum _ fun i _ => ((Complex.continuous_ofReal.comp (u i).continuous).mul (hd _)).add
        (((Complex.continuous_ofReal.comp (t i).continuous).add continuous_const).mul (hd _)))
  have hfT := hQ f hf
  let h' : Fin n → ℝ := fun i => 10 * h i
  have hh' : StrictMono h' := fun i j hij => mul_lt_mul_of_pos_left (hh hij) (by norm_num)
  let κ : Fin n → ℂ := fun i => (h' i : ℂ)
  let H : E := ∑ i, h' i • Tv i
  have hH : tl H = tm κ := by
    simp only [H, map_sum, map_smul, hG.Tv]
    have : ∀ i, h' i • tm (S := S) (Pi.single i (1 : ℂ)) = tm (Pi.single i (h' i : ℂ)) := fun i => by
      refine Prod.ext (funext fun j => ?_) (smul_zero _)
      change h' i • (Pi.single i (1 : ℂ) : Fin n → ℂ) j = (Pi.single i (h' i : ℂ) : Fin n → ℂ) j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    simp only [this]
    have h2 : ∀ s : Finset (Fin n), ∑ i ∈ s, tm (S := S) (Pi.single i (h' i : ℂ)) = tm (∑ i ∈ s, Pi.single i (h' i : ℂ)) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => rfl
      | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, tm_add]
    rw [h2, Finset.univ_sum_single]
  let q : ℂ → ℂ := fun w => ∑ b, K b * Sm tl (A b) (w • κ) (cst f) 0 +
    Sm tl (A a) (w • κ) (cst (gN Tv t u Ev f)) 0 -
      w * ∑ i, (h' i : ℂ) * Sm tl (A a) (w • κ) (cst fun x => fderiv ℝ f x (Ev i)) 0
  have hU : ∀ w : ℂ, 0 < w.im → w • κ ∈ Hierarchy.orderedTube n := fun w hw i j hij => by
    change (w * (h' i : ℂ)).im < (w * (h' j : ℂ)).im
    rw [Complex.im_mul_ofReal, Complex.im_mul_ofReal]
    exact mul_lt_mul_of_pos_left (hh' hij) hw
  have hdf : ∀ {B : (Fin n → ℂ) × S → ℂ} {g : E → ℂ}, Ok B → Tst g → ∀ w : ℂ, 0 < w.im →
      DifferentiableAt ℂ (fun w : ℂ => Sm tl B (w • κ) (cst g) 0) w := fun hB hg w hw => by
    have := Sm_deriv hG hB hg.cls (p := 0) (by constructor <;> norm_num) 0 κ (w := w) (by rw [zero_add]; exact hU w hw)
    simp only [zero_add] at this
    exact this.differentiableAt
  have hg1 : Tst (gN Tv t u Ev f) := hfT.gen
  have hq : DifferentiableOn ℂ q {w | 0 < w.im} := fun w hw => by
    refine DifferentiableAt.differentiableWithinAt ?_
    exact ((DifferentiableAt.fun_sum fun b _ => (hdf (hA b) hfT w hw).const_mul _).add (hdf (hA a) hg1 w hw)).sub
      (differentiableAt_id.mul (DifferentiableAt.fun_sum fun i _ => (hdf (hA a) (hfT.der (Ev i)) w hw).const_mul _))
  have h0 : ∀ w : ℂ, w.im = 0 → ‖w + Complex.I‖ ≤ 1 + 2 * (1 / 10) → Tendsto q (𝓝[{w | 0 < w.im}] w) (𝓝 0) := by
    intro w hw _
    obtain ⟨s, rfl⟩ : ∃ s : ℝ, w = s := ⟨w.re, Complex.ext rfl hw⟩
    choose m1 hm1 using fun b => edgeT hG (hA b) hfT.cls hh' s hw
    obtain ⟨m2, hm2⟩ := edgeT hG (hA a) hg1.cls hh' s hw
    choose m3 hm3 using fun i => edgeT hG (hA a) (hfT.der (Ev i)).cls hh' s hw
    have T1 : Tendsto q (𝓝[{w | 0 < w.im}] (s : ℂ)) (𝓝 (∑ b, K b * m1 b + m2 - s * ∑ i, (h' i : ℂ) * m3 i)) :=
      ((tendsto_finsetSum _ fun b _ => (hm1 b).const_mul _).add hm2).sub
        ((tendsto_id.mono_left nhdsWithin_le_nhds).mul (tendsto_finsetSum _ fun i _ => (hm3 i).const_mul _))
    have hv : Tendsto (fun r : ℝ => (s : ℂ) + r * Complex.I) (𝓝[>] 0) (𝓝[{w | 0 < w.im}] (s : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun r : ℝ => (s : ℂ) + r * Complex.I := by fun_prop
        have h1 := this.tendsto 0
        simp only [Complex.ofReal_zero, zero_mul, add_zero] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        have : 0 < r := hr
        simpa using this
    let f' : E → ℂ := fun x => f (x - s • H)
    have hf' : f' ∈ Q := hQs f hf _
    have hfT' := hQ f' hf'
    have hv0 : Tendsto (fun r : ℝ => (r : ℂ) * Complex.I) (𝓝[>] 0) (𝓝[{w | 0 < w.im}] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun r : ℝ => (r : ℂ) * Complex.I := by fun_prop
        have h1 := this.tendsto 0
        simp only [Complex.ofReal_zero, zero_mul] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        have : 0 < r := hr
        simpa using this
    choose m4 hm4 using fun i => edgeT hG (hA a) (hfT'.der (Ev i)).cls hh' 0 Complex.zero_im
    have hr0 : Tendsto (fun r : ℝ => (r : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 (0 : ℂ)) := hv0.mono_right nhdsWithin_le_nhds
    have T2 := (hinv f' hf' h' hh').sub (hr0.mul (tendsto_finsetSum Finset.univ fun i _ => ((hm4 i).comp hv0).const_mul (h' i : ℂ)))
    rw [zero_mul, sub_zero] at T2
    have T3 := T1.comp hv
    have e1 : ∀ᶠ r : ℝ in 𝓝[>] 0, (∑ b, K b * Sm tl (A b) ((r * Complex.I) • κ) (cst f') 0 +
        Sm tl (A a) ((r * Complex.I) • κ) (cst (gN Tv t u Ev f')) 0) - (r * Complex.I) *
          ∑ i, (h' i : ℂ) * Sm tl (A a) ((r * Complex.I) • κ) (cst fun x => fderiv ℝ f' x (Ev i)) 0 =
        (q ∘ fun r : ℝ => (s : ℂ) + r * Complex.I) r := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr' : (r * Complex.I) • κ ∈ Hierarchy.orderedTube n := hU _ (by have : 0 < r := hr; simpa using this)
      have e2 : ((s : ℂ) + r * Complex.I) • κ = (r * Complex.I) • κ + (s : ℂ) • κ := by rw [add_smul, add_comm]
      have e3 : Sm tl (A a) ((r * Complex.I) • κ) (cst fun x => gN Tv t u Ev f (x - s • H)) 0 =
          Sm tl (A a) ((r * Complex.I) • κ) (cst (gN Tv t u Ev f')) 0 +
            ∑ i, (s * h' i : ℂ) * Sm tl (A a) ((r * Complex.I) • κ) (cst fun x => fderiv ℝ f' x (Ev i)) 0 := by
        have e4 : (fun x => gN Tv t u Ev f (x - s • H)) = fun x => gN Tv t u Ev f' x +
            ∑ i, (s * h' i : ℂ) * fderiv ℝ f' x (Ev i) := funext fun x => gN_shift hR f h' s x
        rw [e4, Sm_add hG (hA a) hr' hfT'.gen (Tst.sum _ fun i => (hfT'.der (Ev i)).smul _),
          Sm_sum hG (hA a) hr' _ fun i => (hfT'.der (Ev i)).smul _]
        simp only [Sm_smul]
      have e5 : ∀ i, (fun x => fderiv ℝ f (x - s • H) (Ev i)) = fun x => fderiv ℝ f' x (Ev i) := fun i =>
        funext fun x => by simp only [f', fderiv_comp_sub]
      refine Eq.symm ?_
      change q ((s : ℂ) + r * Complex.I) = (∑ b, K b * Sm tl (A b) ((r * Complex.I) • κ) (cst f') 0 +
        Sm tl (A a) ((r * Complex.I) • κ) (cst (gN Tv t u Ev f')) 0) - (r * Complex.I) *
          ∑ i, (h' i : ℂ) * Sm tl (A a) ((r * Complex.I) • κ) (cst fun x => fderiv ℝ f' x (Ev i)) 0
      simp only [q, e2, Sm_shift _ κ H hH s, e3, e5]
      have e6 : ∑ i, (s * h' i : ℂ) * Sm tl (A a) ((r * Complex.I) • κ) (cst fun x => fderiv ℝ f' x (Ev i)) 0 =
          s * ∑ i, (h' i : ℂ) * Sm tl (A a) ((r * Complex.I) • κ) (cst fun x => fderiv ℝ f' x (Ev i)) 0 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
      rw [e6]
      ring
    have T4 := T2.congr' e1
    rw [tendsto_nhds_unique T3 T4] at T1
    exact T1
  have h1 := zero_above (g := q) (δ := 1 / 10) (by norm_num) (U := {w | 0 < w.im}) (fun w hw _ => hw) hq
    (isOpen_lt continuous_const Complex.continuous_im) h0
  have h2 : (((1 / 10 : ℝ) : ℂ) * Complex.I) • κ = ih h := funext fun i => by
    simp only [κ, h', ih, Pi.smul_apply, smul_eq_mul]; push_cast; ring
  rw [res_int hG hR hA K a hh hfT]
  simp only [q, h2] at h1
  rw [← h1]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [h']; push_cast; ring

/-- Linear equations have solutions. -/
lemma ode_sol {J : Type*} [Fintype J] [DecidableEq J] (K : J → J → ℂ) (c0 : J → ℂ) : ∃ c : J → ℝ → ℂ,
    (∀ b, c b 0 = c0 b) ∧ ∀ b r, HasDerivAt (c b) (Complex.I * ∑ a, K b a * c a r) r := by
  let T : (J → ℂ) →L[ℂ] (J → ℂ) := LinearMap.toContinuousLinearMap
    (Complex.I • Matrix.mulVecLin (Matrix.of K))
  have hT : ∀ v b, T v b = Complex.I * ∑ a, K b a * v a := fun v b => rfl
  refine ⟨fun b r => NormedSpace.exp (r • T) c0 b, fun b => ?_, fun b r => ?_⟩
  · change NormedSpace.exp ((0 : ℝ) • T) c0 b = c0 b
    have e0 : (0 : ℝ) • T = 0 := ContinuousLinearMap.ext fun v => funext fun b => zero_smul ℝ (T v b)
    rw [e0, NormedSpace.exp_zero]; rfl
  · have h1 : HasDerivAt (fun r : ℝ => NormedSpace.exp (r • T)) (T * NormedSpace.exp (r • T)) r :=
      hasDerivAt_exp_smul_const' T r
    have h2 : HasDerivAt (fun r : ℝ => NormedSpace.exp (r • T) c0) ((T * NormedSpace.exp (r • T)) c0) r :=
      ((ContinuousLinearMap.apply ℂ (J → ℂ) c0).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r h1
    exact ((hasDerivAt_pi.1 h2) b).congr_deriv (hT _ b)

/-- The derivative in the times is complex linear. -/
lemma clin (hG : Geo tl Tv) {A : (Fin n → ℂ) × S → ℂ} (hA : Ok A) {q : (Fin n → ℂ) × S} (hq : q ∈ Om n S) (κ : Fin n → ℂ) :
    fderiv ℝ A q (tm κ) = ∑ i, κ i * fderiv ℝ A q (tl (Tv i)) := by
  have h5 := ((hA.hol q.2 q.1 hq.1).differentiableAt ((tubeO n).mem_nhds hq.1)).hasFDerivAt
  have h6 : ∀ κ : Fin n → ℂ, fderiv ℝ A q (tm κ) = fderiv ℂ (fun z => A (z, q.2)) q.1 κ := fun κ => by
    have h7 := h5.restrictScalars ℝ
    have h8 := ((hA.sm.differentiableOn (by simp) _ hq).differentiableAt ((Om_open n).mem_nhds hq)).hasFDerivAt
    have h9 := h8.comp q.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1 q.2)
    exact (congrArg (fun L => L κ) (h7.unique h9)).symm
  simp only [hG.Tv, h6]
  conv_lhs => rw [pi_eq_sum_univ κ, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]
  congr 2
  funext j
  simp [Pi.single_apply, eq_comm]

/-- **Transport along a rotation.** -/
theorem transport (hG : Geo tl Tv) (hR : Rot tl Tv t u Ev e) {J : Type*} [Fintype J] [DecidableEq J]
    {A : J → (Fin n → ℂ) × S → ℂ} (hA : ∀ b, Ok (A b)) (K : J → J → ℂ)
    (hp : ∀ a, ∀ h : Fin n → ℝ, StrictMono h → ∀ x, res tl Tv t u Ev A (fun b => K b a) a h x = 0)
    {c : J → ℝ → ℂ} (hc : ∀ b r, HasDerivAt (c b) (Complex.I * ∑ a, K b a * c a r) r)
    (x : E) (hx : ∀ i, t i x = 0) (τ : Fin n → ℝ) {s : ℝ → Fin n → ℝ}
    (hs : ∀ r i, s r i = Real.cos r * τ i + Real.sin r * u i x) {Y : ℝ → S}
    (hY : ∀ r, Y r = (tl x).2 + ∑ i, ((Real.cos r - 1) * u i x - Real.sin r * τ i) • e i)
    {a b : ℝ} (hab : a ≤ b) (hm : ∀ r ∈ Icc a b, StrictMono (s r)) :
    ∑ j, c j a * A j (ih (s a), Y a) = ∑ j, c j b * A j (ih (s b), Y b) := by
  let y : ℝ → E := fun r => x + ∑ i, ((Real.cos r - 1) * u i x - Real.sin r * τ i) • Ev i
  have hyt : ∀ r i, t i (y r) = 0 := fun r i => by simp [y, hx, hR.tE]
  have hyu : ∀ r i, u i (y r) = Real.cos r * u i x - Real.sin r * τ i := fun r i => by
    simp only [y, map_add, map_sum, map_smul, hR.uE, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    ring
  have hy2 : ∀ r, tl (y r) + tm (ih (s r)) = (ih (s r), Y r) := fun r => by
    refine Prod.ext (funext fun i => ?_) ?_
    · change (tl (y r)).1 i + ih (s r) i = _
      rw [hR.ht, hyt, Complex.ofReal_zero, zero_add]
    · change (tl (y r)).2 + 0 = Y r
      rw [add_zero, hY, map_add, Prod.snd_add, map_sum, Prod.snd_sum]
      simp only [map_smul, hR.Ev, Prod.smul_snd]
  let g : J → ℝ → ℂ := fun j r => A j (tl (y r) + tm (ih (s r)))
  have hs' : ∀ r i, HasDerivAt (fun r => s r i) (u i (y r)) r := fun r i => by
    simp only [hs, hyu]
    exact (((Real.hasDerivAt_cos r).mul_const (τ i)).add ((Real.hasDerivAt_sin r).mul_const (u i x))).congr_deriv (by ring)
  have hy' : ∀ r, HasDerivAt y (∑ i, (-s r i) • Ev i) r := fun r => by
    refine (HasDerivAt.fun_sum fun i _ => HasDerivAt.smul_const ?_ _).const_add x
    rw [hs]
    exact ((((Real.hasDerivAt_cos r).sub_const 1).mul_const (u i x)).sub ((Real.hasDerivAt_sin r).mul_const (τ i))).congr_deriv
      (by ring)
  have hg : ∀ j, ∀ r ∈ Icc a b, HasDerivAt (g j) (-Complex.I * ∑ l, K l j * g l r) r := fun j r hr => by
    have hq : tl (y r) + tm (ih (s r)) ∈ Om n S := tl_mem hG (ih_mem (hm r hr)) _
    have h1 := (((hA j).sm.differentiableOn (by simp) _ hq).differentiableAt ((Om_open n).mem_nhds hq)).hasFDerivAt
    have h2 : HasDerivAt (fun r => ih (s r)) (ih fun i => u i (y r)) r := hasDerivAt_pi.2 fun i =>
      ((hs' r i).ofReal_comp).mul_const Complex.I
    have h3 : HasDerivAt (fun r => tm (S := S) (ih (s r))) (tm (ih fun i => u i (y r))) r :=
      h2.prodMk (hasDerivAt_const r (0 : S))
    have h4 := h1.comp_hasDerivAt r (((tl.hasFDerivAt).comp_hasDerivAt r (hy' r)).add h3)
    refine h4.congr_deriv ?_
    have h5 := hp j (s r) (hm r hr) (y r)
    rw [res] at h5
    have h6 : -Complex.I * ∑ l, K l j * g l r = Complex.I * ∑ i, ((u i (y r) : ℂ) * fderiv ℝ (A j) (tl (y r) + tm (ih (s r))) (tl (Tv i)) +
      ((t i (y r) : ℂ) + (s r i : ℂ) * Complex.I) * fderiv ℝ (A j) (tl (y r) + tm (ih (s r))) (tl (Ev i))) := by
      linear_combination (-Complex.I) * h5
    rw [h6, map_add, clin hG (hA j) hq, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, hyt, Complex.real_smul]
    simp only [ih]
    push_cast
    linear_combination (-(s r i : ℂ) * fderiv ℝ (A j) (tl (y r) + tm (ih (s r))) (tl (Ev i))) * Complex.I_mul_I
  have hF : ∀ r ∈ Icc a b, HasDerivAt (fun r => ∑ j, c j r * g j r) 0 r := fun r hr => by
    refine (HasDerivAt.fun_sum fun j _ => (hc j r).mul (hg j r hr)).congr_deriv ?_
    rw [Finset.sum_add_distrib]
    have h1 : ∑ j, Complex.I * (∑ l, K j l * c l r) * g j r = ∑ j, ∑ l, Complex.I * K j l * c l r * g j r :=
      Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by ring
    have h2 : ∑ j, c j r * (-Complex.I * ∑ l, K l j * g l r) = -∑ j, ∑ l, Complex.I * K l j * c j r * g l r := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [h1, h2, Finset.sum_comm (f := fun j l => Complex.I * K l j * c j r * g l r), add_neg_cancel]
  have h1 := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (fun r hr => (hF r hr).hasDerivWithinAt) (fun r _ => by simp) (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  rw [zero_mul] at h1
  have h2 := sub_eq_zero.1 (norm_le_zero_iff.1 h1)
  simp only [g, hy2] at h2
  exact h2.symm

end Path

section Points
variable {n : ℕ}

def tll (n : ℕ) : Points n →ₗ[ℝ] (Fin n → ℂ) × (Fin n → Space) where
  toFun x := (fun i => (YangMills.time (x.ofLp i) : ℂ), Hierarchy.spatialPoints x)
  map_add' x y := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · exact Complex.ofReal_add _ _
    · ext a; rfl
  map_smul' c x := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · exact (Complex.ofReal_mul _ _).trans (Complex.real_smul (x := c) (z := (YangMills.time (x.ofLp i) : ℂ))).symm
    · ext a; rfl

/-- Times and positions of a configuration. -/
def tl (n : ℕ) : Points n →L[ℝ] (Fin n → ℂ) × (Fin n → Space) := lc (tll n)

lemma tl_apply (x : Points n) : tl n x =
    (fun i => (YangMills.time (x.ofLp i) : ℂ), Hierarchy.spatialPoints x) := rfl

/-- Unit time vector in one slot. -/
def Tv (i : Fin n) : Points n := PiLp.single 2 i (EuclideanSpace.single timeAxis (1 : ℝ))

lemma tl_Tv (i : Fin n) : tl n (Tv i) = tm (Pi.single i 1) := by
  rw [tl_apply]
  unfold tm
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · by_cases h : j = i
    · subst h; simp [Tv, YangMills.time]
    · simp [Tv, YangMills.time, h]
  · ext a
    by_cases h : j = i
    · subst h
      simp [Tv, Hierarchy.spatialPoints, YangMills.spatial, (Fin.castSucc_lt_last a).ne]
    · simp [Tv, Hierarchy.spatialPoints, YangMills.spatial, h]

lemma geo (n : ℕ) : Geo (tl n) (Tv (n := n)) := ⟨fun x i => Complex.ofReal_im _, tl_Tv⟩

end Points

section Schw
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pointwise continuity of all derivatives and local bounds give continuity in Schwartz space. -/
lemma schwartz_cont {F : ℝ → 𝓢(E, ℂ)} (hb : ∀ (k m : ℕ) (χ0 : ℝ), ∃ C, ∀ᶠ χ in 𝓝 χ0, ∀ x,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (F χ) x‖ ≤ C)
    (hc : ∀ m : ℕ, Continuous fun q : ℝ × E => iteratedFDeriv ℝ m (F q.1) q.2) : Continuous F := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  refine continuous_iff_continuousAt.2 fun χ0 => ?_
  refine ((schwartz_withSeminorms ℂ E ℂ).tendsto_nhds _ _).2 fun ⟨k, m⟩ ε hε => ?_
  obtain ⟨C, hC⟩ := hb (k + 1) m χ0
  have hC0 : 0 ≤ C := by
    have := hC.self_of_nhds 0
    exact (by positivity : (0 : ℝ) ≤ _).trans this
  let R : ℝ := 4 * C / ε + 1
  have hR : 0 < R := by positivity
  have h1 : ∀ᶠ χ in 𝓝 χ0, ∀ x ∈ closedBall (0 : E) R,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (F χ) x - iteratedFDeriv ℝ m (F χ0) x‖ < ε / 2 := by
    refine (isCompact_closedBall (0 : E) R).eventually_forall_of_forall_eventually fun x _ => ?_
    have h2 : Continuous fun q : ℝ × E => ‖q.2‖ ^ k * ‖iteratedFDeriv ℝ m (F q.1) q.2 - iteratedFDeriv ℝ m (F χ0) q.2‖ :=
      (continuous_snd.norm.pow k).mul (((hc m).sub ((hc m).comp (continuous_const.prodMk continuous_snd))).norm)
    have h3 := h2.tendsto (χ0, x)
    simp only [sub_self, norm_zero, mul_zero] at h3
    exact h3.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [h1, hC] with χ a b
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℂ k m _ (half_pos hε).le fun x => ?_) (half_lt_self hε)
  have e : iteratedFDeriv ℝ m (F χ - F χ0 : 𝓢(E, ℂ)) x = iteratedFDeriv ℝ m (F χ) x - iteratedFDeriv ℝ m (F χ0) x := by
    exact iteratedFDeriv_sub_apply (((F χ).smooth m).contDiffAt) (((F χ0).smooth m).contDiffAt)
  rw [e]
  by_cases hx : x ∈ closedBall (0 : E) R
  · exact (a x hx).le
  · have hx1 : R < ‖x‖ := by simpa using hx
    have hx0 : 0 < ‖x‖ := hR.trans hx1
    have h4 := b x
    have h5 := hC.self_of_nhds x
    have h6 : ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (F χ) x - iteratedFDeriv ℝ m (F χ0) x‖ * ‖x‖ ≤ 2 * C := by
      have := norm_sub_le (iteratedFDeriv ℝ m (F χ) x) (iteratedFDeriv ℝ m (F χ0) x)
      calc _ ≤ ‖x‖ ^ k * (‖iteratedFDeriv ℝ m (F χ) x‖ + ‖iteratedFDeriv ℝ m (F χ0) x‖) * ‖x‖ := by gcongr
        _ = ‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ m (F χ) x‖ + ‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ m (F χ0) x‖ := by ring
        _ ≤ _ := by linarith
    have h7 : 2 * C ≤ ε / 2 * ‖x‖ := by
      have : 4 * C / ε ≤ ‖x‖ := by simp only [R] at hx1; linarith
      rw [div_le_iff₀ hε] at this
      linarith
    exact le_of_mul_le_mul_right (h6.trans h7) hx0

/-- Composition with a continuous family of linear changes of variables. -/
lemma linear_cont {F : ℝ → 𝓢(E, ℂ)} {f : 𝓢(E, ℂ)} {Lm Li : ℝ → E →L[ℝ] E} (hL : Continuous Lm) (hLi : Continuous Li)
    (hi : ∀ χ x, Li χ (Lm χ x) = x) (hF : ∀ χ x, F χ x = f (Lm χ x)) : Continuous F := by
  have e : ∀ (m : ℕ) (χ : ℝ) x, iteratedFDeriv ℝ m (F χ) x =
      (iteratedFDeriv ℝ m f (Lm χ x)).compContinuousLinearMap fun _ => Lm χ := fun m χ x => by
    have : (⇑(F χ) : E → ℂ) = f ∘ Lm χ := funext (hF χ)
    rw [this]
    exact (Lm χ).iteratedFDeriv_comp_right (f.smooth m) x le_rfl
  refine schwartz_cont (fun k m χ0 => ?_) fun m => ?_
  · obtain ⟨C, hC0, hC⟩ := f.decay k m
    let N := ‖Lm χ0‖ + 1
    let N' := ‖Li χ0‖ + 1
    refine ⟨N' ^ k * C * N ^ m, ?_⟩
    filter_upwards [hL.norm.continuousAt.eventually (ge_mem_nhds (show ‖Lm χ0‖ < N by simp [N])),
      hLi.norm.continuousAt.eventually (ge_mem_nhds (show ‖Li χ0‖ < N' by simp [N']))] with χ a b x
    have h1 : ‖x‖ ≤ N' * ‖Lm χ x‖ := by
      conv_lhs => rw [← hi χ x]
      exact ((Li χ).le_opNorm _).trans (mul_le_mul_of_nonneg_right b (norm_nonneg _))
    have h2 : ‖iteratedFDeriv ℝ m (F χ) x‖ ≤ ‖iteratedFDeriv ℝ m f (Lm χ x)‖ * N ^ m := by
      rw [e]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) a m) (norm_nonneg _)
    calc _ ≤ (N' * ‖Lm χ x‖) ^ k * (‖iteratedFDeriv ℝ m f (Lm χ x)‖ * N ^ m) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 k) h2 (norm_nonneg _) (by positivity)
      _ = N' ^ k * (‖Lm χ x‖ ^ k * ‖iteratedFDeriv ℝ m f (Lm χ x)‖) * N ^ m := by ring
      _ ≤ _ := by gcongr; exact hC _
  · simp only [e]
    have h1 : Continuous fun q : ℝ × E => Lm q.1 q.2 := (hL.comp continuous_fst).clm_apply continuous_snd
    have h2 : Continuous fun q : ℝ × E => iteratedFDeriv ℝ m f (Lm q.1 q.2) :=
      ((f.smooth m).continuous_iteratedFDeriv le_rfl).comp h1
    have h3 : Continuous fun q : ℝ × E => ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
        (fun _ : Fin m => E) (fun _ : Fin m => E) ℂ (fun _ => Lm q.1) :=
      (ContinuousMultilinearMap.cont _).comp (continuous_pi fun _ => hL.comp continuous_fst)
    exact h3.clm_apply h2

end Schw

section BoostE
open YangMills

/-- Unit time vector. -/
def e0 : Spacetime := EuclideanSpace.single timeAxis 1
/-- A space vector as a spacetime vector. -/
def sv (e : Space) : Spacetime := WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun a => e a) 0)

lemma sv_time (e : Space) : sv e timeAxis = 0 := by change Fin.snoc (α := fun _ => ℝ) (fun a => e a) 0 (Fin.last 3) = _; exact Fin.snoc_last _ _
lemma sv_space (e : Space) (a : SpaceAxis) : sv e a.castSucc = e a := by
  change Fin.snoc (α := fun _ => ℝ) (fun a => e a) 0 a.castSucc = _; simp
lemma e0_time : e0 timeAxis = 1 := by simp [e0]
lemma e0_space (a : SpaceAxis) : e0 a.castSucc = 0 := by simp [e0, (Fin.castSucc_lt_last a).ne]

lemma in4 (x y : Spacetime) : inner ℝ x y = ∑ a : SpaceAxis, x a.castSucc * y a.castSucc + x timeAxis * y timeAxis := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp [mul_comm]
  rfl
lemma in3 (x y : Space) : inner ℝ x y = ∑ a : SpaceAxis, x a * y a := by
  rw [PiLp.inner_apply]; simp [mul_comm]

lemma in_e0 (x : Spacetime) : inner ℝ e0 x = time x := by rw [in4]; simp [e0_time, e0_space, time]
lemma in_sv (e : Space) (x : Spacetime) : inner ℝ (sv e) x = inner ℝ e (spatial x) := by
  rw [in4, in3]; simp [sv_time, sv_space, spatial]
lemma sv_spatial (e : Space) : spatial (sv e) = e := by ext a; exact sv_space e a
lemma e0_spatial : spatial e0 = 0 := by ext a; exact e0_space a

/-- Time and the space component. -/
def tc : Spacetime →L[ℝ] ℝ := innerSL ℝ e0
def uc (e : Space) : Spacetime →L[ℝ] ℝ := innerSL ℝ (sv e)
lemma tc_apply (x : Spacetime) : tc x = time x := in_e0 x
lemma uc_apply (e : Space) (x : Spacetime) : uc e x = inner ℝ e (spatial x) := in_sv e x

lemma mink4 (x : Spacetime) : minkowskiSquare x = 2 * time x ^ 2 - inner ℝ x x := by
  have h : inner ℝ x x = inner ℝ (spatial x) (spatial x) + time x * time x := by rw [in4, in3]; rfl
  rw [h, real_inner_self_eq_norm_sq, minkowskiSquare]; ring

def Pr (e : Space) : Spacetime →L[ℝ] Spacetime := tc.smulRight e0 + (uc e).smulRight (sv e)
def Br (e : Space) : Spacetime →L[ℝ] Spacetime := (uc e).smulRight e0 + tc.smulRight (sv e)

/-- The boost in direction `e`. -/
def bE (e : Space) (χ : ℝ) : Spacetime →L[ℝ] Spacetime := 1 + ((Real.cosh χ - 1) • Pr e + Real.sinh χ • Br e)

lemma bE_apply (e : Space) (χ : ℝ) (x : Spacetime) : bE e χ x = x +
    (((Real.cosh χ - 1) * time x + Real.sinh χ * inner ℝ e (spatial x)) • e0 +
      ((Real.cosh χ - 1) * inner ℝ e (spatial x) + Real.sinh χ * time x) • sv e) := by
  change x + ((Real.cosh χ - 1) • (tc x • e0 + uc e x • sv e) + Real.sinh χ • (uc e x • e0 + tc x • sv e)) = _
  rw [tc_apply, uc_apply]
  congr 1
  module

lemma bE_cont (e : Space) : Continuous (bE e) := by
  unfold bE
  exact continuous_const.add (((Real.continuous_cosh.sub continuous_const).smul continuous_const).add
    (Real.continuous_sinh.smul continuous_const))

variable {e : Space} (he : ‖e‖ = 1)
include he

lemma ee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he]; norm_num

lemma bE_t (χ : ℝ) (x : Spacetime) : time (bE e χ x) = Real.cosh χ * time x + Real.sinh χ * inner ℝ e (spatial x) := by
  have h1 : tc e0 = 1 := by rw [tc_apply]; exact e0_time
  have h2 : tc (sv e) = 0 := by rw [tc_apply]; exact sv_time e
  rw [← tc_apply, bE_apply]
  simp only [map_add, map_smul, h1, h2, tc_apply, smul_eq_mul]; ring

lemma bE_u (χ : ℝ) (x : Spacetime) : inner ℝ e (spatial (bE e χ x)) =
    Real.cosh χ * inner ℝ e (spatial x) + Real.sinh χ * time x := by
  have h1 : uc e e0 = 0 := by rw [uc_apply, e0_spatial, inner_zero_right]
  have h2 : uc e (sv e) = 1 := by rw [uc_apply, sv_spatial, ee he]
  rw [← uc_apply, bE_apply]
  simp only [map_add, map_smul, h1, h2, uc_apply, smul_eq_mul]; ring

lemma bE_add (χ ψ : ℝ) (x : Spacetime) : bE e (χ + ψ) x = bE e χ (bE e ψ x) := by
  rw [bE_apply e χ (bE e ψ x), bE_t he, bE_u he, bE_apply, bE_apply, Real.cosh_add, Real.sinh_add]
  module

lemma bE_zero (x : Spacetime) : bE e 0 x = x := by rw [bE_apply]; simp

lemma bE_mink (χ : ℝ) (x : Spacetime) : minkowskiSquare (bE e χ x) = minkowskiSquare x := by
  have h1 : (inner ℝ e0 e0 : ℝ) = 1 := by rw [in_e0]; exact e0_time
  have h2 : (inner ℝ (sv e) (sv e) : ℝ) = 1 := by rw [in_sv, sv_spatial, ee he]
  have h3 : (inner ℝ e0 (sv e) : ℝ) = 0 := by rw [in_e0]; exact sv_time e
  have key : ∀ α β : ℝ, inner ℝ (x + (α • e0 + β • sv e)) (x + (α • e0 + β • sv e)) =
      inner ℝ x x + 2 * α * time x + 2 * β * inner ℝ e (spatial x) + α ^ 2 + β ^ 2 := fun α β => by
    have h4 : (inner ℝ x e0 : ℝ) = time x := by rw [real_inner_comm, in_e0]
    have h5 : (inner ℝ x (sv e) : ℝ) = inner ℝ e (spatial x) := by rw [real_inner_comm, in_sv]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h1, h2, h3, h4, h5,
      real_inner_comm e0 (sv e), in_e0, in_sv, RCLike.conj_to_real]
    ring
  rw [mink4, mink4, bE_t he, bE_apply, key]
  linear_combination ((time x) ^ 2 - (inner ℝ e (spatial x)) ^ 2) * Real.cosh_sq χ

lemma bE_cone (χ : ℝ) {x : Spacetime} (hx : x ∈ forwardCone) : bE e χ x ∈ forwardCone := by
  have h0 : ‖spatial x‖ ≤ time x := hx
  have hu : |inner ℝ e (spatial x)| ≤ time x := by
    have := abs_real_inner_le_norm e (spatial x)
    rw [he, one_mul] at this; exact this.trans h0
  have h2 : |Real.sinh χ| ≤ Real.cosh χ := abs_le_of_sq_le_sq (by linarith [Real.cosh_sq χ]) (Real.cosh_pos χ).le
  have h3 : |Real.sinh χ * inner ℝ e (spatial x)| ≤ Real.cosh χ * time x := by
    rw [abs_mul]; exact mul_le_mul h2 hu (abs_nonneg _) (Real.cosh_pos χ).le
  have h4 : 0 ≤ time (bE e χ x) := by
    rw [bE_t he]; linarith [neg_abs_le (Real.sinh χ * inner ℝ e (spatial x))]
  have h5 := bE_mink he χ x
  have h6 : 0 ≤ minkowskiSquare x := by unfold minkowskiSquare; nlinarith [norm_nonneg (spatial x)]
  rw [← h5] at h6
  unfold minkowskiSquare at h6
  exact (abs_le_of_sq_le_sq' (by linarith) h4).2

lemma bE_det (χ : ℝ) : LinearMap.det (bE e χ : Spacetime →ₗ[ℝ] Spacetime) = 1 := by
  let R : Spacetime →ₗ[ℝ] Spacetime := LinearMap.id - (2 : ℝ) • ((uc e).smulRight (sv e) : Spacetime →L[ℝ] Spacetime).toLinearMap
  have hR : ∀ x, R x = x - (2 : ℝ) • (inner ℝ e (spatial x) • sv e) := fun x => by
    change x - (2 : ℝ) • (uc e x • sv e) = _; rw [uc_apply]
  have hRt : ∀ x, time (R x) = time x := fun x => by
    rw [hR, ← tc_apply, map_sub, map_smul, map_smul, tc_apply, tc_apply]
    rw [show time (sv e) = 0 from sv_time e]; simp
  have hRu : ∀ x, inner ℝ e (spatial (R x)) = -inner ℝ e (spatial x) := fun x => by
    rw [hR, ← uc_apply, map_sub, map_smul, map_smul, uc_apply, uc_apply, sv_spatial, ee he, smul_eq_mul, smul_eq_mul]; ring
  have hRR : R * R = 1 := LinearMap.ext fun x => by
    change R (R x) = x
    rw [hR (R x), hRu, hR]; module
  have hc : ∀ s, R * (bE e s : Spacetime →ₗ[ℝ] Spacetime) * R = (bE e (-s) : Spacetime →ₗ[ℝ] Spacetime) := fun s =>
    LinearMap.ext fun x => by
      change R (bE e s (R x)) = bE e (-s) x
      rw [hR (bE e s (R x)), bE_u he, hRu, hRt, bE_apply, bE_apply, hRu, hRt, hR, Real.cosh_neg, Real.sinh_neg]
      module
  have h1 : ∀ s, LinearMap.det (bE e s : Spacetime →ₗ[ℝ] Spacetime) * LinearMap.det (bE e s : Spacetime →ₗ[ℝ] Spacetime) = 1 := fun s => by
    have h2 : LinearMap.det (bE e (-s) : Spacetime →ₗ[ℝ] Spacetime) = LinearMap.det (bE e s : Spacetime →ₗ[ℝ] Spacetime) := by
      have h3 : LinearMap.det R * LinearMap.det R = 1 := by rw [← map_mul, hRR, map_one]
      rw [← hc, map_mul, map_mul, mul_comm, ← mul_assoc, h3, one_mul]
    have h4 : (bE e s : Spacetime →ₗ[ℝ] Spacetime) * (bE e (-s) : Spacetime →ₗ[ℝ] Spacetime) = 1 := LinearMap.ext fun x => by
      change bE e s (bE e (-s) x) = x
      rw [← bE_add he, add_neg_cancel, bE_zero he]
    calc _ = LinearMap.det (bE e s : Spacetime →ₗ[ℝ] Spacetime) * LinearMap.det (bE e (-s) : Spacetime →ₗ[ℝ] Spacetime) := by rw [h2]
      _ = 1 := by rw [← map_mul, h4, map_one]
  have h5 : (bE e χ : Spacetime →ₗ[ℝ] Spacetime) = (bE e (χ / 2) : Spacetime →ₗ[ℝ] Spacetime) * (bE e (χ / 2) : Spacetime →ₗ[ℝ] Spacetime) :=
    LinearMap.ext fun x => by
      change bE e χ x = bE e (χ / 2) (bE e (χ / 2) x)
      rw [← bE_add he, add_halves]
  rw [h5, map_mul, h1]

/-- The boost as a proper Lorentz transformation. -/
def lorE (χ : ℝ) : ProperLorentz :=
  ⟨⟨bE e χ, bE e (-χ), by ext1 x; change bE e χ (bE e (-χ) x) = x; rw [← bE_add he, add_neg_cancel, bE_zero he], by
      ext1 x; change bE e (-χ) (bE e χ x) = x; rw [← bE_add he, neg_add_cancel, bE_zero he]⟩,
    bE_det he χ, bE_mink he χ, fun x => ⟨fun h => by
      have h1 := bE_cone he (-χ) h
      change bE e (-χ) (bE e χ x) ∈ _ at h1
      rwa [← bE_add he, neg_add_cancel, bE_zero he] at h1, bE_cone he χ⟩⟩

lemma lorE_cont : Continuous (lorE he) := by
  have h1 : Continuous fun χ => (lorE he χ).1 := Units.continuous_iff.2
    (show Continuous (bE e) ∧ Continuous fun χ => bE e (-χ) from ⟨bE_cont e, (bE_cont e).comp continuous_neg⟩)
  exact h1.subtype_mk _

end BoostE

section Flow
variable {H : HilbertSpace} {Lb : FieldLabels} (T : WightmanTheory H Lb)

/-- A one-parameter group of symmetries, indexed by spacetime. -/
structure Flow (G : Spacetime → T.poincare.Symmetry) : Prop where
  add : ∀ a b, G (a + b) = G a * G b
  zero : G 0 = 1
  ct : Continuous G
  tc : ∀ f, Continuous fun a => T.poincare.onTests (G a) f
  ti : ∀ a f, T.poincare.onTests (G a) (T.poincare.onTests (G (-a)) f) = f

/-- Action on labels. -/
def gL (G : Spacetime → T.poincare.Symmetry) (a : Spacetime) : Module.End ℂ Lb.carrier :=
  (T.poincare.onLabels (G a)).toLinearMap

/-- Matrix elements of the fields, as functionals of the label. -/
def mel (u : T.fields.domain) (f : YangMills.TestFunction) (v : T.fields.domain) :
    Lb.carrier →ₗ[ℂ] ℂ where
  toFun x := inner ℂ u.1 (T.fields.field x f v).1
  map_add' x y := by
    rw [map_add, LinearMap.add_apply, LinearMap.add_apply, Submodule.coe_add, inner_add_right]
  map_smul' c x := by
    rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, Submodule.coe_smul, inner_smul_right]
    rfl

lemma mel_sep (hf : T.fields.Faithful) (x : Lb.carrier) (hx : x ≠ 0) :
    ∃ u f v, mel T u f v x ≠ 0 := by
  obtain ⟨f, hf⟩ := hf x hx
  obtain ⟨v, hv⟩ : ∃ v, T.fields.field x f v ≠ 0 := by
    by_contra h
    push_neg at h
    exact hf (LinearMap.ext h)
  refine ⟨T.fields.field x f v, f, v, ?_⟩
  change inner ℂ _ _ ≠ (0 : ℂ)
  rw [inner_self_ne_zero]
  exact fun h => hv (Subtype.ext h)

variable {T} (hT : T.Axioms) {G : Spacetime → T.poincare.Symmetry} (hG : Flow T G)
include hT hG

variable (G) in
/-- A state translated back. -/
def back (a : Spacetime) (v : T.fields.domain) : T.fields.domain :=
  ⟨T.poincare.onStates (G (-a)) v.1, hT.w2.domainInvariant _ v.2⟩

lemma back_cont (v : T.fields.domain) : Continuous fun a => (back hT G a v).1 := by
  exact (T.poincare.stronglyContinuous v.1).comp (hG.ct.comp continuous_neg)

lemma forth_back (a : Spacetime) (v : T.fields.domain) :
    T.poincare.onStates (G a) (back hT G a v).1 = v.1 := by
  change T.poincare.onStates _ (T.poincare.onStates _ v.1) = v.1
  rw [← ContinuousLinearMap.comp_apply, ← T.poincare.composition, ← hG.add, add_neg_cancel, hG.zero, T.poincare.identity]
  rfl

variable (G) in
/-- The field at the origin side of a translation. -/
def pul (x : Lb.carrier) (f : YangMills.TestFunction) (v : T.fields.domain) (a : Spacetime) :
    T.fields.domain := T.fields.field x (T.poincare.onTests (G (-a)) f) (back hT G a v)

lemma pul_forth (x : Lb.carrier) (f : YangMills.TestFunction) (v : T.fields.domain) (a : Spacetime) :
    T.poincare.onStates (G a) (pul hT G x f v a).1 =
      (T.fields.field (gL T G a x) f v).1 := by
  unfold pul
  rw [hT.w2.fieldCovariance, hG.ti]
  have h2 : (⟨T.poincare.onStates (G a) (back hT G a v).1,
      hT.w2.domainInvariant _ (back hT G a v).2⟩ : T.fields.domain) = v := Subtype.ext (forth_back hT hG a v)
  rw [h2]
  rfl

lemma mel_pul (u : T.fields.domain) (x : Lb.carrier) (f : YangMills.TestFunction) (v : T.fields.domain)
    (a : Spacetime) : mel T u f v (gL T G a x) = inner ℂ (back hT G a u).1 (pul hT G x f v a).1 := by
  let I : H.carrier →ₗᵢ[ℂ] H.carrier :=
    ⟨(T.poincare.onStates (G a)).toLinearMap, T.poincare.unitary _⟩
  have h := I.inner_map_map (back hT G a u).1 (pul hT G x f v a).1
  rw [← h]
  change inner ℂ u.1 (T.fields.field (gL T G a x) f v).1 = inner ℂ (T.poincare.onStates _ (back hT G a u).1)
    (T.poincare.onStates _ (pul hT G x f v a).1)
  rw [forth_back hT hG, pul_forth hT hG]

lemma pul_weak (x : Lb.carrier) (f : YangMills.TestFunction) (v u : T.fields.domain) :
    Continuous fun a => inner ℂ (pul hT G x f v a).1 u.1 := by
  have h : (fun a => inner ℂ (pul hT G x f v a).1 u.1) = fun a => inner ℂ (back hT G a v).1
      (T.fields.field (T.adjointLabel x) (conjugateTest (T.poincare.onTests (G (-a)) f)) u).1 :=
    funext fun a => hT.w1.adjoint x _ (back hT G a v) u
  rw [h]
  exact (back_cont hT hG v).inner ((hT.w1.domain.tempered (T.adjointLabel x) u).comp
    (conjugateTest.continuous.comp ((hG.tc f).comp continuous_neg)))

/-- Matrix elements of translated labels are continuous at generic points. -/
lemma mel_gen (u : T.fields.domain) (f : YangMills.TestFunction) (v : T.fields.domain) (x : Lb.carrier) :
    ∀ᶠ a in residual Spacetime, ContinuousAt (fun a => mel T u f v (gL T G a x)) a := by
  let h := pul hT G x f v
  let C : ℕ → Set Spacetime := fun N => {a | ∀ w : T.fields.domain, ‖(inner ℂ (h a).1 w.1 : ℂ)‖ ≤ N * ‖w.1‖}
  have hC : ∀ N, IsClosed (C N) := fun N => by
    have : C N = ⋂ w : T.fields.domain, {a | ‖(inner ℂ (h a).1 w.1 : ℂ)‖ ≤ N * ‖w.1‖} := by
      ext a; simp [C]
    rw [this]
    exact isClosed_iInter fun w => isClosed_le (pul_weak hT hG x f v w).norm continuous_const
  have hU : ⋃ N, C N = univ := by
    rw [eq_univ_iff_forall]
    intro a
    obtain ⟨N, hN⟩ := exists_nat_ge ‖(h a).1‖
    exact mem_iUnion.2 ⟨N, fun w => (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hN (norm_nonneg _))⟩
  have hD := dense_iUnion_interior_of_closed hC hU
  filter_upwards [residual_of_dense_open (isOpen_iUnion fun N => isOpen_interior) hD] with a0 ha0
  obtain ⟨N, hN⟩ := mem_iUnion.1 ha0
  have hb : ∀ᶠ a in 𝓝 a0, ‖(h a).1‖ ≤ N := by
    filter_upwards [isOpen_interior.mem_nhds hN] with a ha
    have h1 := interior_subset ha (h a)
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq] at h1
    rcases (norm_nonneg (h a).1).eq_or_lt with h2 | h2
    · rw [← h2]; exact Nat.cast_nonneg N
    · exact le_of_mul_le_mul_right h1 h2
  have h1 : Tendsto (fun a => inner ℂ (h a).1 ((back hT G a u).1 - (back hT G a0 u).1)) (𝓝 a0) (𝓝 0) := by
    have h2 : Tendsto (fun a => (N : ℝ) * ‖(back hT G a u).1 - (back hT G a0 u).1‖) (𝓝 a0) (𝓝 0) := by
      have h3 : Continuous fun a => (N : ℝ) * ‖(back hT G a u).1 - (back hT G a0 u).1‖ :=
        ((back_cont hT hG u).sub continuous_const).norm.const_mul _ |> id
      have h4 := h3.tendsto a0
      rwa [sub_self, norm_zero, mul_zero] at h4
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [hb] with a ha
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  have h2 := h1.add ((pul_weak hT hG x f v (back hT G a0 u)).tendsto a0)
  rw [zero_add] at h2
  have h3 : ContinuousAt (fun a => inner ℂ (h a).1 (back hT G a u).1) a0 := by
    refine h2.congr fun a => ?_
    rw [← inner_add_right, sub_add_cancel]
  have h4 : (fun a => mel T u f v (gL T G a x)) = fun a => starRingEnd ℂ (inner ℂ (h a).1 (back hT G a u).1) :=
    funext fun a => by rw [mel_pul hT hG, inner_conj_symm]
  rw [h4]
  exact Complex.continuous_conj.continuousAt.comp h3


omit hT in
lemma gL_act (hT : T.Axioms) : Act (gL T G) where
  zero := by
    refine LinearMap.ext fun x => ?_
    change T.poincare.onLabels _ x = x
    rw [hG.zero, hT.w2.labelIdentity]
  add a b := by
    refine LinearMap.ext fun x => ?_
    change T.poincare.onLabels _ x = T.poincare.onLabels _ (T.poincare.onLabels _ x)
    rw [hG.add, hT.w2.labelComposition]

omit hT hG in
/-- All matrix elements. -/
def mels (T : WightmanTheory H Lb) : Set (Lb.carrier →ₗ[ℂ] ℂ) := {l | ∃ u f v, l = mel T u f v}

omit hT hG in
lemma mels_sep (hf : T.fields.Faithful) : ∀ x ≠ 0, ∃ l ∈ mels T, l x ≠ 0 := fun x hx => by
  obtain ⟨u, f, v, h⟩ := mel_sep T hf x hx
  exact ⟨_, ⟨u, f, v, rfl⟩, h⟩

lemma mels_gen : Gen (gL T G) (mels T) := by
  rintro _ ⟨u, f, v, rfl⟩ x
  exact mel_gen hT hG u f v x

end Flow

section BoostFlow
variable {H : HilbertSpace} {Lb : FieldLabels} (T : WightmanTheory H Lb) {e : Space} (he : ‖e‖ = 1)

/-- The boost as a symmetry. -/
def gs (χ : ℝ) : T.poincare.Symmetry := T.poincare.coordinates.symm (lorE he χ, 0)

lemma gs_co (χ : ℝ) : T.poincare.coordinates (gs T he χ) = (lorE he χ, 0) := T.poincare.coordinates.apply_symm_apply _

lemma gs_tests (χ : ℝ) (f : YangMills.TestFunction) (x : Spacetime) :
    T.poincare.onTests (gs T he χ) f x = f (bE e (-χ) x) := by
  rw [T.poincare.pullback, gs_co]
  change f (bE e (-χ) (x - 0)) = _
  rw [sub_zero]

lemma gs_add (χ ψ : ℝ) : gs T he (χ + ψ) = gs T he χ * gs T he ψ := by
  apply T.poincare.coordinates.injective
  have p := T.poincare.productCoordinates (gs T he χ) (gs T he ψ)
  simp only [gs_co] at p
  rw [gs_co]
  refine Prod.ext (Subtype.ext ?_) ?_
  · rw [p.1]
    refine Units.ext (ContinuousLinearMap.ext fun x => ?_)
    exact bE_add he χ ψ x
  · rw [p.2]; simp

lemma gs_zero : gs T he 0 = 1 := by
  apply T.poincare.coordinates.injective
  rw [gs_co]
  refine Prod.ext (Subtype.ext ?_) ?_
  · rw [T.poincare.identityCoordinates.1]
    exact Units.ext (ContinuousLinearMap.ext fun x => bE_zero he x)
  · rw [T.poincare.identityCoordinates.2]

lemma gs_flow : Flow T fun a => gs T he (a timeAxis) where
  add a b := gs_add T he _ _
  zero := gs_zero T he
  ct := by
    have h1 : Continuous fun a : Spacetime => a timeAxis := by fun_prop
    exact T.poincare.coordinates.symm.continuous.comp (((lorE_cont he).prodMk continuous_const).comp h1)
  tc f := by
    have h1 : Continuous fun a : Spacetime => a timeAxis := by fun_prop
    have h2 : Continuous fun χ => T.poincare.onTests (gs T he χ) f :=
      linear_cont (f := f) (Lm := fun χ => bE e (-χ)) (Li := bE e) ((bE_cont e).comp continuous_neg) (bE_cont e)
        (fun χ x => by rw [← bE_add he, add_neg_cancel, bE_zero he]) (gs_tests T he · f)
    exact h2.comp h1
  ti a f := by
    ext x
    rw [gs_tests, gs_tests, ← bE_add he]
    have : -(-a) timeAxis + -a timeAxis = 0 := by simp
    rw [this, bE_zero he]

end BoostFlow

section OnePar
/-- A continuous one-parameter group is differentiable at zero. -/
lemma onepar {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] {U : ℝ → R} (hU : Continuous U)
    (h0 : U 0 = 1) (ha : ∀ s t, U (s + t) = U s * U t) : ∃ K, HasDerivAt U K 0 := by
  let I : ℝ → R := fun s => ∫ r in (0 : ℝ)..s, U r
  have hI : ∀ s, HasDerivAt I (U s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hU.intervalIntegrable _ _) (hU.stronglyMeasurableAtFilter _ _) hU.continuousAt
  have h1 := (hasDerivAt_iff_tendsto_slope.1 (hI 0))
  rw [h0] at h1
  have h2 : ∀ᶠ y in 𝓝[≠] (0 : ℝ), IsUnit (slope I 0 y) :=
    h1.eventually (Units.isOpen.mem_nhds (show (1 : R) ∈ {x | IsUnit x} from isUnit_one))
  obtain ⟨ε, h3⟩ := h2.exists
  obtain ⟨V, hV⟩ := h3
  have h4 : slope I 0 ε = ε⁻¹ • I ε := by simp [slope, I]
  have h5 : ∀ t, U t = (ε⁻¹ • (I (t + ε) - I t)) * ↑V⁻¹ := fun t => by
    have h6 : U t * I ε = I (t + ε) - I t := by
      simp only [I]
      rw [intervalIntegral.integral_interval_sub_left (hU.intervalIntegrable _ _) (hU.intervalIntegrable _ _)]
      have := intervalIntegral.integral_comp_add_left (fun r => U r) t (a := 0) (b := ε)
      rw [add_zero] at this
      rw [← this]
      simp only [ha]
      exact ((ContinuousLinearMap.mul ℝ R (U t)).intervalIntegral_comp_comm (hU.intervalIntegrable 0 ε)).symm
    rw [← h6, ← mul_smul_comm, ← h4, ← hV, Units.mul_inv_cancel_right]
  have h7 : HasDerivAt (fun t => (ε⁻¹ • (I (t + ε) - I t)) * ↑V⁻¹) ((ε⁻¹ • (U (0 + ε) - U 0)) * ↑V⁻¹) 0 :=
    ((((hI (0 + ε)).comp_add_const 0 ε).sub (hI 0)).const_smul ε⁻¹).mul_const _
  exact ⟨_, h7.congr_of_eventuallyEq (Eventually.of_forall h5)⟩

/-- The same for matrices, entry by entry. -/
lemma onepar_mat {d : ℕ} {m : ℝ → Fin d → Fin d → ℂ} (hc : ∀ i j, Continuous fun χ => m χ i j)
    (h0 : ∀ i j, m 0 i j = if i = j then 1 else 0) (ha : ∀ s t i j, m (s + t) i j = ∑ k, m s i k * m t k j) :
    ∃ K : Fin d → Fin d → ℂ, ∀ i j, HasDerivAt (fun χ => m χ i j) (K i j) 0 := by
  letI : NormedRing (Matrix (Fin d) (Fin d) ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix (Fin d) (Fin d) ℂ) := Matrix.linftyOpNormedAlgebra
  have : CompleteSpace (Matrix (Fin d) (Fin d) ℂ) := FiniteDimensional.complete ℝ _
  obtain ⟨K, hK⟩ := onepar (R := Matrix (Fin d) (Fin d) ℂ) (U := fun χ => Matrix.of (m χ))
    (continuous_matrix fun i j => hc i j) (by ext i j; rw [Matrix.one_apply]; exact h0 i j)
    (fun s t => by ext i j; rw [Matrix.mul_apply]; exact ha s t i j)
  refine ⟨fun i j => K i j, fun i j => ?_⟩
  exact (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hK
end OnePar

section Expand
variable {H : HilbertSpace} {Lb : FieldLabels} (T : WightmanTheory H Lb)

/-- Words are multilinear in the labels. -/
def vecM : (n : ℕ) → (Fin n → YangMills.TestFunction) → MultilinearMap ℂ (fun _ : Fin n => Lb.carrier) T.fields.domain
  | 0, _ => MultilinearMap.constOfIsEmpty ℂ _ T.fields.vacuum
  | n + 1, f => LinearMap.uncurryLeft
      { toFun := fun x => (T.fields.field x (f 0)).compMultilinearMap (vecM n fun i => f i.succ)
        map_add' := fun x y => by ext v; simp
        map_smul' := fun c x => by ext v; simp }

lemma vecM_apply : ∀ (n : ℕ) (f : Fin n → YangMills.TestFunction) (l : Fin n → Lb.carrier),
    vecM T n f l = T.fields.vector (List.ofFn fun i => (l i, f i))
  | 0, _, _ => rfl
  | n + 1, f, l => by
    rw [List.ofFn_succ]
    change T.fields.field (l 0) (f 0) (vecM T n (fun i => f i.succ) (Fin.tail l)) = _
    rw [vecM_apply n]
    rfl

/-- Expansion of the labels in a finite family. -/
lemma vev_expand {n d : ℕ} (c : Fin n → Fin d → ℂ) (y : Fin d → Lb.carrier) (f : Fin n → YangMills.TestFunction) :
    T.fields.vacuumExpectation (fun i => ∑ k, c i k • y k) f =
      ∑ b : Fin n → Fin d, (∏ i, c i (b i)) * T.fields.vacuumExpectation (fun i => y (b i)) f := by
  classical
  unfold FieldSystem.vacuumExpectation
  simp only [← vecM_apply]
  rw [MultilinearMap.map_sum, Submodule.coe_sum, inner_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [MultilinearMap.map_smul_univ, Submodule.coe_smul, inner_smul_right]

/-- Covariance of the vacuum expectation values. -/
lemma vev_cov (hT : T.Axioms) (g : T.poincare.Symmetry) {n : ℕ} (l : Fin n → Lb.carrier) (f : Fin n → YangMills.TestFunction) :
    T.fields.vacuumExpectation l f =
      T.fields.vacuumExpectation (fun i => T.poincare.onLabels g (l i)) (fun i => T.poincare.onTests g (f i)) := by
  have h1 : ∀ (n : ℕ) (l : Fin n → Lb.carrier) (f : Fin n → YangMills.TestFunction),
      T.poincare.onStates g (T.fields.vector (List.ofFn fun i => (l i, f i))).1 =
        (T.fields.vector (List.ofFn fun i => (T.poincare.onLabels g (l i), T.poincare.onTests g (f i)))).1 := by
    intro n
    induction n with
    | zero => intro l f; exact hT.w2.vacuumInvariant g
    | succ n ih =>
      intro l f
      rw [List.ofFn_succ, List.ofFn_succ]
      change T.poincare.onStates g (T.fields.field (l 0) (f 0) _).1 = (T.fields.field _ _ _).1
      rw [hT.w2.fieldCovariance]
      congr 2
      exact Subtype.ext (ih _ _)
  let I : H.carrier →ₗᵢ[ℂ] H.carrier := ⟨(T.poincare.onStates g).toLinearMap, T.poincare.unitary _⟩
  unfold FieldSystem.vacuumExpectation
  rw [← h1]
  have h2 := I.inner_map_map T.fields.vacuum.1 (T.fields.vector (List.ofFn fun i => (l i, f i))).1
  rw [← h2]
  change inner ℂ (T.poincare.onStates g T.fields.vacuum.1) _ = _
  rw [hT.w2.vacuumInvariant]
  rfl

/-- **The labels of a word under boosts, in a finite family.** -/
lemma labels_rot (hT : T.Axioms) (hf : T.fields.Faithful)
    (hV : ∃ V : ℕ → Submodule ℂ Lb.carrier, (∀ d, FiniteDimensional ℂ (V d)) ∧ ∀ l, ∃ d, l ∈ V d)
    {e : Space} (he : ‖e‖ = 1) {n : ℕ} (l : Fin n → Lb.carrier) :
    ∃ (d : ℕ) (y : Fin d → Lb.carrier) (M : ℝ → (Fin n → Fin d) → (Fin n → Fin d) → ℂ)
      (K : (Fin n → Fin d) → (Fin n → Fin d) → ℂ) (c0 : (Fin n → Fin d) → ℂ),
      (∀ b a, HasDerivAt (fun χ => M χ b a) (K b a) 0) ∧ (∀ b a, M 0 b a = if b = a then 1 else 0) ∧
      (∀ χ a (σ : Equiv.Perm (Fin n)) (f : Fin n → YangMills.TestFunction),
        T.fields.vacuumExpectation (fun i => y (a (σ i))) f =
          ∑ b, M χ b a * T.fields.vacuumExpectation (fun i => y (b (σ i))) (fun i => T.poincare.onTests (gs T he χ) (f i))) ∧
      ∀ (σ : Equiv.Perm (Fin n)) (f : Fin n → YangMills.TestFunction),
        T.fields.vacuumExpectation (l ∘ σ) f = ∑ b, c0 b * T.fields.vacuumExpectation (fun i => y (b (σ i))) f := by
  classical
  obtain ⟨V, h1, h2⟩ := hV
  obtain ⟨W, hW⟩ : ∃ W : ℕ → Submodule ℂ Lb.carrier, Cov W := by
    refine ⟨fun d => (Finset.range (d + 1)).sup V, fun d => ?_, fun d e h => ?_, fun x => ?_⟩
    · exact Submodule.finiteDimensional_finset_sup _ _
    · exact Finset.sup_mono (Finset.range_mono (by omega))
    · obtain ⟨d, hd⟩ := h2 x
      exact ⟨d, Finset.le_sup (f := V) (Finset.mem_range.2 (Nat.lt_succ_self d)) hd⟩
  let G : Spacetime → T.poincare.Symmetry := fun a => gs T he (a timeAxis)
  have hG : Flow T G := gs_flow T he
  have hr := gL_act hG hT
  have hS := mels_sep hf
  have hc := mels_gen hT hG
  choose F hF1 hF2 hF3 using fun i => orbit hr hS hc hW (l i)
  let E : Submodule ℂ Lb.carrier := Finset.univ.sup F
  have hE : FiniteDimensional ℂ E := Submodule.finiteDimensional_finset_sup _ _
  have hEi : ∀ a, ∀ y ∈ E, gL T G a y ∈ E := by
    intro a
    have : E ≤ E.comap (gL T G a) := Finset.sup_le fun i _ x hx => (Finset.le_sup (f := F) (Finset.mem_univ i)) (hF3 i a x hx)
    exact this
  have hlE : ∀ i, l i ∈ E := fun i => (Finset.le_sup (f := F) (Finset.mem_univ i)) (hF2 i)
  let B := Module.finBasis ℂ E
  let d := Module.finrank ℂ E
  let y : Fin d → Lb.carrier := fun k => (B k : Lb.carrier)
  have hy : ∀ x (hx : x ∈ E), x = ∑ k, B.repr ⟨x, hx⟩ k • y k := fun x hx => by
    have := congrArg Subtype.val (B.sum_repr ⟨x, hx⟩)
    rw [Submodule.coe_sum] at this
    exact this.symm
  let v : ℝ → Spacetime := fun χ => χ • EuclideanSpace.single timeAxis (1 : ℝ)
  have hv : ∀ χ, G (v χ) = gs T he χ := fun χ => by simp [G, v]
  let m : ℝ → Fin d → Fin d → ℂ := fun χ k j => B.repr ⟨gL T G (v χ) (y j), hEi _ _ (B j).2⟩ k
  have hm : ∀ χ j, T.poincare.onLabels (gs T he χ) (y j) = ∑ k, m χ k j • y k := fun χ j => by
    rw [← hv]; exact hy _ (hEi (v χ) _ (B j).2)
  have mc : ∀ i j, Continuous fun χ => m χ i j := fun i j => by
    obtain ⟨ψ, hψ⟩ := (B.coord i).exists_extend
    have h3 := act_cont hr hS hc E hEi ψ (B j).2
    have h4 : (fun χ => m χ i j) = (fun a => ψ (gL T G a (y j))) ∘ v := funext fun χ => by
      exact (congrArg (fun L => L ⟨gL T G (v χ) (y j), hEi _ _ (B j).2⟩) hψ).symm
    rw [h4]
    exact h3.comp (by fun_prop)
  have m0 : ∀ i j, m 0 i j = if i = j then 1 else 0 := fun i j => by
    have h3 : (⟨gL T G (v 0) (y j), hEi _ _ (B j).2⟩ : E) = B j := Subtype.ext (by
      have h4 : v 0 = 0 := by simp [v]
      change gL T G (v 0) (y j) = y j
      rw [h4, hr.zero]; rfl)
    simp only [m]
    rw [h3, B.repr_self, Finsupp.single_apply]
    simp [eq_comm]
  have ma : ∀ s t i j, m (s + t) i j = ∑ k, m s i k * m t k j := fun s t i j => by
    have h3 : (⟨gL T G (v (s + t)) (y j), hEi _ _ (B j).2⟩ : E) =
        ∑ k, m t k j • (⟨gL T G (v s) (y k), hEi _ _ (B k).2⟩ : E) := Subtype.ext (by
      have h4 : v (s + t) = v s + v t := add_smul _ _ _
      rw [Submodule.coe_sum]
      change gL T G (v (s + t)) (y j) = ∑ k, m t k j • gL T G (v s) (y k)
      rw [h4, hr.apply, hy (gL T G (v t) (y j)) (hEi _ _ (B j).2), map_sum]
      exact Finset.sum_congr rfl fun k _ => map_smul _ _ _)
    simp only [m] at h3 ⊢
    rw [h3, map_sum, Finsupp.finset_sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  obtain ⟨K, hK⟩ := onepar_mat mc m0 ma
  have re : ∀ (σ : Equiv.Perm (Fin n)) (p : Fin n → Fin d → ℂ) (Φ : (Fin n → Lb.carrier) → ℂ),
      ∑ b : Fin n → Fin d, (∏ i, p (σ i) (b i)) * Φ (fun i => y (b i)) =
        ∑ b : Fin n → Fin d, (∏ i, p i (b i)) * Φ (fun i => y (b (σ i))) := fun σ p Φ => by
    refine (Fintype.sum_equiv (σ.arrowCongr (Equiv.refl (Fin d))) _ _ fun b => ?_)
    have h3 : ∀ i, (σ.arrowCongr (Equiv.refl (Fin d))) b (σ i) = b i := fun i => by simp [Equiv.arrowCongr]
    simp only [h3]
    congr 1
    refine Eq.trans ?_ (Equiv.prod_comp σ fun i => p i ((σ.arrowCongr (Equiv.refl (Fin d))) b i))
    exact Finset.prod_congr rfl fun i _ => by rw [h3]
  have hP : ∀ b a : Fin n → Fin d, ∃ D, HasDerivAt (fun χ => ∏ i, m χ (b i) (a i)) D 0 := fun b a =>
    ⟨_, HasDerivAt.fun_finsetProd fun i _ => hK (b i) (a i)⟩
  choose D hD using hP
  refine ⟨d, y, fun χ b a => ∏ i, m χ (b i) (a i), D, fun b => ∏ i, B.repr ⟨l i, hlE i⟩ (b i), hD, fun b a => ?_,
    fun χ a σ f => ?_, fun σ f => ?_⟩
  · simp only [m0]
    by_cases h : b = a
    · subst h; simp
    · rw [if_neg h]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  · rw [vev_cov T hT (gs T he χ)]
    simp only [hm]
    rw [vev_expand T (fun i k => m χ k (a (σ i)))]
    exact re σ (fun i k => m χ k (a i)) fun l => T.fields.vacuumExpectation l fun i => T.poincare.onTests (gs T he χ) (f i)
  · have h3 : l ∘ σ = fun i => ∑ k, B.repr ⟨l (σ i), hlE (σ i)⟩ k • y k := funext fun i => hy _ _
    rw [h3, vev_expand T (fun i k => B.repr ⟨l (σ i), hlE (σ i)⟩ k)]
    exact re σ (fun i k => B.repr ⟨l i, hlE i⟩ k) fun l => T.fields.vacuumExpectation l f

end Expand

section Tensors
open scoped ContDiff
variable {n : ℕ}

lemma tensor_smooth {N : ℕ} (t : Fin N → YangMills.TestFunction) :
    ContDiff ℝ ∞ (Hierarchy.tensorTest t) := by
  unfold Hierarchy.tensorTest
  refine contDiff_prod fun i _ => ?_
  exact ((t i).smooth ⊤).comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N => Spacetime) i).contDiff

lemma tensor_compact {N : ℕ} {t : Fin N → YangMills.TestFunction}
    (ht : ∀ i, HasCompactSupport (t i : Spacetime → ℂ)) :
    HasCompactSupport (Hierarchy.tensorTest t) := by
  have h1 : IsCompact (univ.pi fun i => tsupport (t i : Spacetime → ℂ)) :=
    isCompact_univ_pi fun i => ht i
  refine HasCompactSupport.intro (h1.image
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin N => Spacetime).symm.continuous) fun x hx => ?_
  by_contra h
  refine hx ⟨x.ofLp, fun i _ => subset_tsupport _ ?_, rfl⟩
  exact fun h0 => h (Finset.prod_eq_zero (Finset.mem_univ i) h0)

lemma tensor_tr {n : ℕ} (v : Points n) (f : Fin n → YangMills.TestFunction) (x : Points n) :
    Hierarchy.tensorTest f (x - v) =
      Hierarchy.tensorTest (fun i => SchwartzMap.compSubConstCLM ℂ (v.ofLp i) (f i)) x := rfl

/-- A narrow product bump of integral one. -/
lemma bump (n : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ (φ : 𝓢(Points n, ℂ)) (c : ℂ)
    (f : Fin n → YangMills.TestFunction), (∀ x, φ x = c * Hierarchy.tensorTest f x) ∧
    ∫ v, φ v = 1 ∧ ∫ v, ‖φ v‖ = 1 ∧ (∀ v, φ v ≠ 0 → ‖v‖ < δ) ∧ ∀ i, HasCompactSupport (f i : Spacetime → ℂ) := by
  have he : 0 < δ / (n + 1) := by positivity
  let b : ContDiffBump (0 : Spacetime) := ⟨δ / (n + 1) / 2, δ / (n + 1), by positivity, by linarith⟩
  have hbs : HasCompactSupport fun x => (b x : ℂ) := b.hasCompactSupport.comp_left Complex.ofReal_zero
  let f0 : YangMills.TestFunction :=
    hbs.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  let f : Fin n → YangMills.TestFunction := fun _ => f0
  have hf0 : ∀ x, f0 x = (b x : ℂ) := fun _ => rfl
  let ρ : Points n → ℝ := fun x => ∏ i, b (x.ofLp i)
  have hρ : ∀ x, Hierarchy.tensorTest f x = (ρ x : ℂ) := by
    intro x
    simp only [ρ, Complex.ofReal_prod]
    rfl
  have hc : HasCompactSupport (Hierarchy.tensorTest f) := tensor_compact fun _ => hbs
  have hρ0 : ∀ x, 0 ≤ ρ x := fun x => Finset.prod_nonneg fun i _ => b.nonneg
  have hρe : ρ = fun x => (Hierarchy.tensorTest f x).re := by
    funext x; rw [hρ, Complex.ofReal_re]
  have hρc : Continuous ρ := by
    rw [hρe]; exact Complex.continuous_re.comp (tensor_smooth f).continuous
  have hρs : HasCompactSupport ρ := by
    rw [hρe]; exact hc.comp_left Complex.zero_re
  have hpos : 0 < ∫ x, ρ x := by
    refine hρc.integral_pos_of_hasCompactSupport_nonneg_nonzero hρs hρ0 (x := 0) ?_
    refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    change b (0 : Spacetime) ≠ 0
    exact (b.pos_of_mem_ball (mem_ball_self b.rOut_pos)).ne'
  let ψ : 𝓢(Points n, ℂ) := hc.toSchwartzMap (tensor_smooth f)
  have hψ : ∀ x, ψ x = (ρ x : ℂ) := hρ
  let c : ℝ := (∫ x, ρ x)⁻¹
  have hc0 : 0 < c := inv_pos.2 hpos
  refine ⟨(c : ℂ) • ψ, c, f, fun x => rfl, ?_, ?_, fun v hv => ?_, fun _ => hbs⟩
  · have h1 : ∀ v, ((c : ℂ) • ψ) v = ((c * ρ v : ℝ) : ℂ) := fun v => by
      rw [SchwartzMap.smul_apply, hψ, smul_eq_mul, Complex.ofReal_mul]
    simp only [h1]
    rw [integral_complex_ofReal, integral_const_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
  · have h1 : ∀ v, ‖((c : ℂ) • ψ) v‖ = c * ρ v := fun v => by
      rw [SchwartzMap.smul_apply, hψ, smul_eq_mul, ← Complex.ofReal_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg hc0.le (hρ0 v))]
    simp only [h1]
    rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']
  · have h1 : ρ v ≠ 0 := fun h => hv (by rw [SchwartzMap.smul_apply, hψ, h]; simp)
    have h2 : ∀ i, ‖v.ofLp i‖ ≤ δ / (n + 1) := by
      intro i
      have h3 : b (v.ofLp i) ≠ 0 := Finset.prod_ne_zero_iff.1 h1 i (Finset.mem_univ i)
      have h4 : v.ofLp i ∈ Function.support b := h3
      rw [b.support_eq, mem_ball_zero_iff] at h4
      exact h4.le
    have h5 : v = ∑ i, PiLp.single 2 i (v.ofLp i) := by
      ext j : 1
      simp [PiLp.single_apply]
    have h6 : ‖v‖ ≤ n * (δ / (n + 1)) := by
      rw [h5]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (δ / (n + 1)) fun i _ => ?_).trans ?_)
      · rw [PiLp.norm_single]; exact h2 i
      · simp
    refine h6.trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith

/-- Products of compactly supported tests. -/
def Qt (n : ℕ) : Set (Points n → ℂ) := {f | ∃ g : Fin n → YangMills.TestFunction,
  (∀ i, HasCompactSupport (g i : Spacetime → ℂ)) ∧ f = Hierarchy.tensorTest g}

lemma Qt_tst : ∀ f ∈ Qt n, Tst f := by
  rintro f ⟨g, hg, rfl⟩
  exact ⟨tensor_smooth g, tensor_compact hg⟩

lemma tr_comp (a : Spacetime) (g : YangMills.TestFunction) (hg : HasCompactSupport (g : Spacetime → ℂ)) :
    HasCompactSupport (SchwartzMap.compSubConstCLM ℂ a g : Spacetime → ℂ) := by
  have h1 := hg.comp_homeomorph (Homeomorph.addRight (-a))
  have e : (SchwartzMap.compSubConstCLM ℂ a g : Spacetime → ℂ) = g ∘ (Homeomorph.addRight (-a)) :=
    funext fun x => by simp [sub_eq_add_neg]
  rw [e]; exact h1

lemma Qt_shift : ∀ f ∈ Qt n, ∀ y, (fun x => f (x - y)) ∈ Qt n := by
  rintro f ⟨g, hg, rfl⟩ y
  exact ⟨fun i => SchwartzMap.compSubConstCLM ℂ (y.ofLp i) (g i), fun i => tr_comp _ _ (hg i), funext fun x => tensor_tr y g x⟩

/-- Products of tests detect continuous functions. -/
lemma Qt_dense (R : Points n → ℂ) (hR : Continuous R) (h : ∀ f ∈ Qt n, ∫ x, R x * f x = 0) (x : Points n) : R x = 0 := by
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  rw [zero_add]
  obtain ⟨δ, hδ, h1⟩ := Metric.continuousAt_iff.1 (hR.continuousAt (x := x)) ε hε
  obtain ⟨φ, c, f, h2, h3, h4, h5, h6⟩ := bump n hδ
  have hφc : Continuous φ := φ.continuous
  have hφs : HasCompactSupport φ := by
    have : (φ : Points n → ℂ) = fun x => c * Hierarchy.tensorTest f x := funext h2
    rw [this]; exact (tensor_compact h6).mul_left
  have h7 : ∫ v, R (x + v) * φ v = 0 := by
    have h8 := h _ (Qt_shift _ ⟨f, h6, rfl⟩ x)
    have h9 : ∫ v, R (x + v) * φ v = ∫ v, (fun y => R y * φ (y - x)) (v + x) := by
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      simp only [add_sub_cancel_right, add_comm x v]
    rw [h9, integral_add_right_eq_self (fun y => R y * φ (y - x)) x]
    have h10 : ∀ y, R y * φ (y - x) = c * (R y * Hierarchy.tensorTest f (y - x)) := fun y => by rw [h2]; ring
    simp only [h10]
    rw [integral_const_mul, h8, mul_zero]
  have i1 : Integrable fun v => R x * φ v := (hφc.integrable_of_hasCompactSupport hφs).const_mul _
  have i2 : Integrable fun v => R (x + v) * φ v :=
    ((hR.comp (continuous_const.add continuous_id)).mul hφc).integrable_of_hasCompactSupport hφs.mul_left
  have h11 : R x = ∫ v, (R x - R (x + v)) * φ v := by
    simp only [sub_mul]
    rw [integral_sub i1 i2, h7, sub_zero, integral_const_mul, h3, mul_one]
  rw [h11]
  calc _ ≤ ∫ v, ε * ‖φ v‖ := by
        refine norm_integral_le_of_norm_le ((hφc.integrable_of_hasCompactSupport hφs).norm.const_mul ε)
          (Eventually.of_forall fun v => ?_)
        rw [norm_mul]
        by_cases hv : φ v = 0
        · rw [hv, norm_zero, mul_zero, mul_zero]
        · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have := h1 (x := x + v) (by rw [dist_eq_norm, add_sub_cancel_left]; exact h5 v hv)
          rw [dist_comm, dist_eq_norm] at this
          exact this.le
    _ = ε := by rw [integral_const_mul, h4, mul_one]

end Tensors

section Concrete
open scoped ContDiff
variable {n : ℕ}

def tP (i : Fin n) : Points n →L[ℝ] ℝ := tc.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => Spacetime) i)
def uP (e : Space) (i : Fin n) : Points n →L[ℝ] ℝ := (uc e).comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => Spacetime) i)
def EvP (e : Space) (i : Fin n) : Points n := PiLp.single 2 i (sv e)

lemma tP_apply (i : Fin n) (x : Points n) : tP i x = YangMills.time (x.ofLp i) := tc_apply _
lemma uP_apply (e : Space) (i : Fin n) (x : Points n) : uP e i x = inner ℝ e (YangMills.spatial (x.ofLp i)) := uc_apply _ _

lemma rotP {e : Space} (he : ‖e‖ = 1) : Rot (tl n) Tv tP (uP e) (EvP e) (fun i => Pi.single i e) where
  ht x i := by rw [tP_apply]; rfl
  tT i j := by
    rw [tP_apply]
    by_cases h : i = j
    · subst h; simp [Tv, YangMills.time]
    · simp [Tv, YangMills.time, h]
  tE i j := by
    rw [tP_apply]
    by_cases h : i = j
    · subst h; simpa [EvP, YangMills.time] using sv_time e
    · simp [EvP, YangMills.time, h]
  uT i j := by
    rw [uP_apply]
    by_cases h : i = j
    · subst h
      have : YangMills.spatial ((Tv i).ofLp i) = 0 := by
        have : (Tv i).ofLp i = e0 := by simp [Tv, e0]
        rw [this, e0_spatial]
      rw [this, inner_zero_right]
    · have : YangMills.spatial ((Tv j).ofLp i) = 0 := by ext a; simp [Tv, YangMills.spatial, h]
      rw [this, inner_zero_right]
  uE i j := by
    rw [uP_apply]
    by_cases h : i = j
    · subst h
      have : (EvP e i).ofLp i = sv e := by simp [EvP]
      rw [this, sv_spatial, ee he, if_pos rfl]
    · have : YangMills.spatial ((EvP e j).ofLp i) = 0 := by ext a; simp [EvP, YangMills.spatial, h]
      rw [this, inner_zero_right, if_neg h]
  Ev i := by
    rw [tl_apply]
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · by_cases h : j = i
      · subst h
        have : (EvP e j).ofLp j = sv e := by simp [EvP]
        change ((YangMills.time ((EvP e j).ofLp j) : ℝ) : ℂ) = 0
        rw [this, show YangMills.time (sv e) = 0 from sv_time e, Complex.ofReal_zero]
      · simp [EvP, YangMills.time, h]
    · by_cases h : j = i
      · subst h
        have : (EvP e j).ofLp j = sv e := by simp [EvP]
        change YangMills.spatial ((EvP e j).ofLp j) = (Pi.single j e : Fin n → Space) j
        rw [this, sv_spatial, Pi.single_eq_same]
      · change YangMills.spatial ((EvP e i).ofLp j) = (Pi.single i e : Fin n → Space) j
        rw [Pi.single_eq_of_ne h]
        ext a; simp [EvP, YangMills.spatial, h]

lemma bo_slot (e : Space) (χ : ℝ) (x : Points n) (i : Fin n) :
    (bo Tv tP (uP e) (EvP e) χ x).ofLp i = bE e χ (x.ofLp i) := by
  rw [bE_apply, bo]
  have h : ∀ (a b : Fin n → ℝ), (∑ j, (a j • Tv j + b j • EvP e j) : Points n).ofLp i = a i • e0 + b i • sv e := fun a b => by
    have h1 : (∑ j, (a j • Tv j + b j • EvP e j) : Points n) = WithLp.toLp 2 fun i => a i • e0 + b i • sv e := by
      refine PiLp.ext fun k => ?_
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      rw [Finset.sum_eq_single k]
      · simp [Tv, EvP, e0]
      · intro j _ hj
        simp [Tv, EvP, Ne.symm hj]
      · simp
    rw [h1]
  change x.ofLp i + (∑ j, _ : Points n).ofLp i = _
  rw [h]
  simp only [tP_apply, uP_apply]

lemma Sm_vev (G : (Fin n → ℂ) → (Fin n → Space) → ℂ) (r : ℝ) (h : Fin n → ℝ) (g : Fin n → YangMills.TestFunction) :
    Sm (tl n) (fun q => G q.1 q.2) ((r * Complex.I) • fun i => (h i : ℂ)) (cst (Hierarchy.tensorTest g)) 0 =
      ∫ x : Points n, G (Hierarchy.complexShift r h x) (Hierarchy.spatialPoints x) * Hierarchy.tensorTest g x := by
  unfold Sm cst
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have e1 : (tl n x + tm ((r * Complex.I) • fun i => (h i : ℂ))).1 = Hierarchy.complexShift r h x := funext fun i => by
    change (YangMills.time (x.ofLp i) : ℂ) + (r * Complex.I) * (h i : ℂ) = _ + ((r * h i : ℝ) : ℂ) * Complex.I
    push_cast; ring
  have e2 : (tl n x + tm ((r * Complex.I) • fun i => (h i : ℂ))).2 = Hierarchy.spatialPoints x := add_zero _
  change G _ _ * _ = _
  rw [e1, e2]

end Concrete

section Main
open scoped ContDiff

lemma Ok_zero {n : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] : Ok (fun _ : (Fin n → ℂ) × S => (0 : ℂ)) :=
  ⟨contDiffOn_const, fun _ => differentiableOn_const _, 0, 0, fun z δ _ _ X => by simp⟩

/-- A linear relation of the vacuum expectation values holds for the continuations. -/
lemma rel {n : ℕ} {e : Space} (he : ‖e‖ = 1) {J : Type*} [Fintype J] {A : J → (Fin n → ℂ) × (Fin n → Space) → ℂ}
    (hA : ∀ b, Ok (A b)) (K : J → ℂ) {v : J → (Fin n → YangMills.TestFunction) → ℂ}
    (hv : ∀ b g (h : Fin n → ℝ), StrictMono h → Tendsto (fun r : ℝ =>
      Sm (tl n) (A b) ((r * Complex.I) • fun i => (h i : ℂ)) (cst (Hierarchy.tensorTest g)) 0) (𝓝[>] 0) (𝓝 (v b g)))
    (h0 : ∀ g, ∑ b, K b * v b g = 0) {h : Fin n → ℝ} (hh : StrictMono h) (x : Points n) :
    ∑ b, K b * A b (tl n x + tm (ih h)) = 0 := by
  let A' : Option J → (Fin n → ℂ) × (Fin n → Space) → ℂ := fun b => b.elim (fun _ => 0) A
  let K' : Option J → ℂ := fun b => b.elim 0 K
  have hA' : ∀ b, Ok (A' b) := fun b => by cases b with
    | none => exact Ok_zero
    | some b => exact hA b
  have key := pde (geo n) (rotP he) hA' K' none (Qt n) Qt_tst Qt_shift Qt_dense (fun f hf h hh => by
    obtain ⟨g, hg, rfl⟩ := hf
    have h1 := tendsto_finsetSum Finset.univ fun b _ => (hv b g h hh).const_mul (K b)
    rw [h0] at h1
    refine h1.congr fun r => ?_
    rw [Fintype.sum_option]
    have h2 : ∀ (ζ : Fin n → ℂ) F, Sm (tl n) (A' none) ζ F 0 = 0 := fun ζ F => by simp [Sm, A']
    rw [h2, h2]
    simp [A', K']) hh x
  rw [res, Fintype.sum_option] at key
  have h3 : fderiv ℝ (A' none) = 0 := by
    have : A' none = fun _ => (0 : ℂ) := rfl
    rw [this]; exact fderiv_const 0
  simpa [h3, A', K'] using key

/-- **Rotation covariance.** -/
theorem rotation (H : HilbertSpace) (L : FieldLabels) (T : WightmanTheory H L) (hT : T.Axioms) (hf : T.fields.Faithful)
    (hV : ∃ V : ℕ → Submodule ℂ L.carrier, (∀ d, FiniteDimensional ℂ (V d)) ∧ ∀ l, ∃ d, l ∈ V d)
    (G : ∀ n, (Fin n → L.carrier) → (Fin n → ℂ) → (Fin n → Space) → ℂ)
    (ha : ∀ n (l : Fin n → L.carrier) (X : Fin n → Space),
      DifferentiableOn ℂ (fun z => G n l z X) (Hierarchy.orderedTube n))
    (hsm : ∀ n (l : Fin n → L.carrier), ContDiffOn ℝ ∞ (fun p : (Fin n → ℂ) × (Fin n → Space) =>
      G n l p.1 p.2) (Hierarchy.orderedTube n ×ˢ univ))
    (hg : ∀ n (l : Fin n → L.carrier), ∃ (A : ℝ) (K : ℕ), ∀ (z : Fin n → ℂ), ∀ δ ∈ Ioc (0 : ℝ) 1,
      (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X : Fin n → Space,
        ‖G n l z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K)
    (hb : ∀ n (l : Fin n → L.carrier) (height : Fin n → ℝ), StrictMono height →
      ∀ tests : Fin n → YangMills.TestFunction,
      Tendsto (fun r => ∫ x : Points n, G n l (Hierarchy.complexShift r height x)
        (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) (𝓝[>] 0)
        (𝓝 (T.fields.vacuumExpectation l tests)))
    (n : ℕ) (l : Fin n → L.carrier) (e : Space) (he : ‖e‖ = 1) :
    ∃ (m : ℕ) (c : Fin m → ℝ → ℂ) (q : Fin m → Fin n → L.carrier), (∀ j, Continuous (c j)) ∧
    ∀ (σ : Equiv.Perm (Fin n)) (t : Fin n → ℝ) (X : Fin n → Space),
      (StrictMono t → ∑ j, c j 0 * G n (q j ∘ σ) (fun i => t i * Complex.I) X =
        G n (l ∘ σ) (fun i => t i * Complex.I) X) ∧
      ∀ (s : ℝ → Fin n → ℝ) (Y : ℝ → Fin n → Space),
      (∀ r i, s r i = Real.cos r * t i + Real.sin r * inner ℝ e (X i)) →
      (∀ r i, Y r i = X i + ((Real.cos r - 1) * inner ℝ e (X i) - Real.sin r * t i) • e) →
      ∀ a b, a ≤ b → (∀ r ∈ Icc a b, StrictMono (s r)) →
        ∑ j, c j a * G n (q j ∘ σ) (fun i => s a i * Complex.I) (Y a) =
          ∑ j, c j b * G n (q j ∘ σ) (fun i => s b i * Complex.I) (Y b) := by
  classical
  obtain ⟨d, y, M, K, c0, hM, hM0, hMc, hc0⟩ := labels_rot T hT hf hV he l
  obtain ⟨c, hc, hcd⟩ := ode_sol K c0
  let J := Fin n → Fin d
  let ι := Fintype.equivFin J
  have hO : ∀ l : Fin n → L.carrier, Ok (fun q : (Fin n → ℂ) × (Fin n → Space) => G n l q.1 q.2) := fun l =>
    ⟨hsm n l, ha n l, hg n l⟩
  have hS : ∀ (l : Fin n → L.carrier) (g : Fin n → YangMills.TestFunction) (h : Fin n → ℝ), StrictMono h →
      Tendsto (fun r : ℝ => Sm (tl n) (fun q => G n l q.1 q.2) ((r * Complex.I) • fun i => (h i : ℂ))
        (cst (Hierarchy.tensorTest g)) 0) (𝓝[>] 0) (𝓝 (T.fields.vacuumExpectation l g)) := fun l g h hh =>
    (hb n l h hh g).congr fun r => (Sm_vev _ r h g).symm
  let px : (Fin n → Space) → Points n := fun X => WithLp.toLp 2 fun i => sv (X i)
  have hpx : ∀ X, tl n (px X) = (0, X) := fun X => by
    rw [tl_apply]
    refine Prod.ext (funext fun i => ?_) (funext fun i => sv_spatial (X i))
    change ((YangMills.time (sv (X i)) : ℝ) : ℂ) = 0
    rw [show YangMills.time (sv (X i)) = 0 from sv_time _, Complex.ofReal_zero]
  refine ⟨Fintype.card J, fun j => c (ι.symm j), fun j i => y (ι.symm j i),
    fun j => continuous_iff_continuousAt.2 fun r => (hcd _ r).continuousAt, fun σ t X => ⟨fun ht => ?_, ?_⟩⟩
  · rw [Equiv.sum_comp ι.symm fun b : J => c b 0 * G n ((fun i => y (b i)) ∘ σ) (fun i => t i * Complex.I) X]
    simp only [hc]
    let A : Option J → (Fin n → ℂ) × (Fin n → Space) → ℂ := fun b =>
      b.elim (fun q => G n (l ∘ σ) q.1 q.2) fun b q => G n (fun i => y (b (σ i))) q.1 q.2
    have key := rel he (A := A) (fun b => by cases b <;> exact hO _) (fun b => b.elim (-1) c0)
      (v := fun b g => b.elim (T.fields.vacuumExpectation (l ∘ σ) g) fun b => T.fields.vacuumExpectation (fun i => y (b (σ i))) g)
      (fun b g h hh => by cases b <;> exact hS _ g h hh)
      (fun g => by rw [Fintype.sum_option]; simp only [Option.elim]; rw [hc0]; ring) ht (px X)
    rw [Fintype.sum_option, hpx] at key
    have e1 : ((0, X) : (Fin n → ℂ) × (Fin n → Space)) + tm (ih t) = (fun i => t i * Complex.I, X) :=
      Prod.ext (zero_add _) (add_zero _)
    rw [e1] at key
    simp only [Option.elim, A] at key
    have key' := eq_neg_of_add_eq_zero_right key
    refine Eq.trans key' ?_
    ring
  · intro s Y hs hY a b hab hm
    rw [Equiv.sum_comp ι.symm fun j : J => c j a * G n ((fun i => y (j i)) ∘ σ) (fun i => s a i * Complex.I) (Y a),
      Equiv.sum_comp ι.symm fun j : J => c j b * G n ((fun i => y (j i)) ∘ σ) (fun i => s b i * Complex.I) (Y b)]
    let A : J → (Fin n → ℂ) × (Fin n → Space) → ℂ := fun b q => G n (fun i => y (b (σ i))) q.1 q.2
    have hA : ∀ b, Ok (A b) := fun b => hO _
    have hp : ∀ a, ∀ h : Fin n → ℝ, StrictMono h → ∀ x, res (tl n) Tv tP (uP e) (EvP e) A (fun b => K b a) a h x = 0 := by
      intro a h hh x
      refine pde (geo n) (rotP he) hA _ a (Qt n) Qt_tst Qt_shift Qt_dense (fun f hf h hh => ?_) hh x
      have hfT := Qt_tst f hf
      obtain ⟨g, hg, rfl⟩ := hf
      let F := fam Tv tP (uP e) (EvP e) (Hierarchy.tensorTest g)
      have hF : ∀ χ x, F (χ, x) = Hierarchy.tensorTest (fun i => T.poincare.onTests (gs T he χ) (g i)) x := fun χ x => by
        change Hierarchy.tensorTest g (bo Tv tP (uP e) (EvP e) (-χ) x) = _
        unfold Hierarchy.tensorTest
        exact Finset.prod_congr rfl fun i _ => by rw [bo_slot, gs_tests]
      have hη : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ((r * Complex.I) • fun i => (h i : ℂ)) ∈ Hierarchy.orderedTube n := by
        filter_upwards [self_mem_nhdsWithin] with r hr i j hij
        have hr' : 0 < r := hr
        change ((r * Complex.I) * (h i : ℂ)).im < ((r * Complex.I) * (h j : ℂ)).im
        rw [Complex.im_mul_ofReal, Complex.im_mul_ofReal]
        exact mul_lt_mul_of_pos_left (hh hij) (by simpa using hr')
      have hη0 : Tendsto (fun r : ℝ => (r * Complex.I) • fun i => (h i : ℂ)) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Continuous fun r : ℝ => ((r : ℂ) * Complex.I) • fun i => (h i : ℂ) := by fun_prop
        have h2 := h1.tendsto 0
        rw [Complex.ofReal_zero, zero_mul, zero_smul] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      have key := inf_inv (geo n) hA (F := F) (fam_cls (rotP he) hfT.sm hfT.cs) hη hη0
        (v := fun b χ => T.fields.vacuumExpectation (fun i => y (b (σ i))) fun i => T.poincare.onTests (gs T he χ) (g i))
        (fun b χ _ => by
          refine (hS _ (fun i => T.poincare.onTests (gs T he χ) (g i)) h hh).congr fun r => ?_
          unfold Sm cst
          simp only [hF]; rfl) (M := fun χ b => M χ b a) (K := fun b => K b a) (fun b => hM b a) a (fun b => hM0 b a)
        (fun χ _ => by
          have h1 : (fun i => T.poincare.onTests (gs T he 0) (g i)) = g := funext fun i => by
            ext x; rw [gs_tests, neg_zero, bE_zero he]
          rw [h1]; exact hMc χ a σ g)
      refine key.congr fun r => ?_
      have e1 : ∀ ζ b, Sm (tl n) (A b) ζ F 0 = Sm (tl n) (A b) ζ (cst (Hierarchy.tensorTest g)) 0 := fun ζ b => by
        unfold Sm cst
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        have : F (0, x) = Hierarchy.tensorTest g x := by
          change Hierarchy.tensorTest g (bo Tv tP (uP e) (EvP e) (-0) x) = _
          rw [neg_zero, bo_zero]
        simp only [this]
      have e2 : ∀ ζ, Sm (tl n) (A a) ζ (dP F) 0 = Sm (tl n) (A a) ζ (cst (gN Tv tP (uP e) (EvP e) (Hierarchy.tensorTest g))) 0 := fun ζ => by
        unfold Sm cst
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        have : dP F (0, x) = gN Tv tP (uP e) (EvP e) (Hierarchy.tensorTest g) x := fam_dP hfT.sm x
        simp only [this]
      simp only [e1, e2]
    have hu : ∀ i, uP e i (px X) = inner ℝ e (X i) := fun i => by rw [uP_apply]; exact congrArg _ (sv_spatial (X i))
    exact transport (geo n) (rotP he) hA K hp hcd (px X) (fun i => by rw [tP_apply]; exact sv_time (X i)) t (s := s)
      (fun r i => by rw [hu]; exact hs r i) (Y := Y) (fun r => by
        rw [hpx]
        funext i
        rw [hY]
        change _ = X i + (∑ j, _ • (Pi.single j e : Fin n → Space)) i
        rw [Finset.sum_apply, Finset.sum_eq_single i]
        · rw [Pi.smul_apply, Pi.single_eq_same, hu]
        · intro j _ hj; rw [Pi.smul_apply, Pi.single_eq_of_ne hj.symm, smul_zero]
        · simp) hab hm

end Main

end

end OMA.YMRotation

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1_H1_R2.H2 :=
  fun H L T hT hf hV G ha hsm hg hb n l e he => OMA.YMRotation.rotation H L T hT hf hV G ha hsm hg hb n l e he
