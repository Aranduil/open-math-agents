import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1_H1_R2

-- Step wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H1.R1.H1.R2.H1: hypothesis H1 of reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H1.R1.H1.R2
-- Credit: @vince-gonzalez

/-!
# The vacuum expectation values have smooth tempered continuations

The argument of the first reduction of this step, with one addition: the continuation is smooth in
the times and the positions together.

1. Translations act on field labels by polynomials (`YMLabels`), so the vacuum expectation values
   have their momenta in the forward cone (`YMSupport`).
2. A multilinear form in the tests with a joint seminorm bound is a tempered distribution
   (`YMKernel`, `YMDense`), and the support condition passes to it (`YMTransfer`).
3. Its Fourier-Laplace transform is tempered and analytic in the times, with the distribution as
   boundary value (`YMLaplace`).
4. A real translation of the times or positions translates the kernel (`Lapl_tr`). So a derivative in
   such a direction is the transform of a differentiated distribution, which has the same support
   (`Lapl_deriv`). All transforms are continuous (`Lapl_cont`): in the times by analyticity, in the
   positions by the growth bound for the derivatives. By induction they are smooth (`Lapl_smooth`).
-/

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Metric SchwartzMap
open scoped Topology ContDiff

noncomputable section

namespace OMA.YMLabels

section Translate
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma split_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a + b) ^ k ≤ (1 + b) ^ k * (a ^ k + 1) := by
  have h1 : a + b ≤ (1 + b) * max a 1 := by
    have h2 := le_max_left a 1
    have h3 := le_max_right a 1
    nlinarith
  refine (pow_le_pow_left₀ (by positivity) h1 k).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases max_choice a 1 with h | h
  · rw [h]; linarith
  · rw [h, one_pow]; linarith [pow_nonneg ha k]

/-- Decay of a derivative at a nearby point. -/
lemma near_decay (F : 𝓢(E, ℂ)) (k m : ℕ) {x y : E} {c : ℝ} (hc : 0 ≤ c) (h : ‖x‖ ≤ ‖y‖ + c) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ m F y‖ ≤
      (1 + c) ^ k * (SchwartzMap.seminorm ℂ k m F + SchwartzMap.seminorm ℂ 0 m F) := by
  have h1 := SchwartzMap.le_seminorm ℂ k m F y
  have h2 := SchwartzMap.le_seminorm ℂ 0 m F y
  rw [pow_zero, one_mul] at h2
  have h3 : ‖x‖ ^ k ≤ (1 + c) ^ k * (‖y‖ ^ k + 1) :=
    (pow_le_pow_left₀ (norm_nonneg x) h k).trans (split_pow (norm_nonneg y) hc k)
  calc _ ≤ ((1 + c) ^ k * (‖y‖ ^ k + 1)) * ‖iteratedFDeriv ℝ m F y‖ :=
        mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
    _ = (1 + c) ^ k * (‖y‖ ^ k * ‖iteratedFDeriv ℝ m F y‖ + ‖iteratedFDeriv ℝ m F y‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)

lemma tr_iter (F : 𝓢(E, ℂ)) (m : ℕ) (v x : E) :
    iteratedFDeriv ℝ m (⇑(SchwartzMap.compSubConstCLM ℂ v F)) x = iteratedFDeriv ℝ m F (x - v) := by
  have h : (⇑(SchwartzMap.compSubConstCLM ℂ v F) : E → ℂ) = fun x => F (x - v) := rfl
  rw [h, iteratedFDeriv_comp_sub]

/-- Translation costs a power of the distance. -/
lemma tr_semi (F : 𝓢(E, ℂ)) (k m : ℕ) (v : E) :
    SchwartzMap.seminorm ℂ k m (SchwartzMap.compSubConstCLM ℂ v F) ≤
      (1 + ‖v‖) ^ k * (SchwartzMap.seminorm ℂ k m F + SchwartzMap.seminorm ℂ 0 m F) := by
  refine SchwartzMap.seminorm_le_bound ℂ k m _ (by positivity) fun x => ?_
  rw [tr_iter]
  refine near_decay F k m (norm_nonneg v) ?_
  have := norm_add_le (x - v) v
  rwa [sub_add_cancel] at this

lemma tr_small (F : 𝓢(E, ℂ)) (k m : ℕ) (v : E) :
    SchwartzMap.seminorm ℂ k m (SchwartzMap.compSubConstCLM ℂ v F - F) ≤
      (1 + ‖v‖) ^ k * (SchwartzMap.seminorm ℂ k (m + 1) F + SchwartzMap.seminorm ℂ 0 (m + 1) F) *
        ‖v‖ := by
  refine SchwartzMap.seminorm_le_bound ℂ k m _ (by positivity) fun x => ?_
  have h6 : iteratedFDeriv ℝ m (⇑(SchwartzMap.compSubConstCLM ℂ v F - F)) x =
      iteratedFDeriv ℝ m F (x - v) - iteratedFDeriv ℝ m F x := by
    have h7 : (⇑(SchwartzMap.compSubConstCLM ℂ v F - F) : E → ℂ) =
        ⇑(SchwartzMap.compSubConstCLM ℂ v F) - ⇑F := rfl
    rw [h7, iteratedFDeriv_sub_apply ((SchwartzMap.compSubConstCLM ℂ v F).smooth m).contDiffAt
      (F.smooth m).contDiffAt, tr_iter]
  rw [h6]
  have hd : Differentiable ℝ (iteratedFDeriv ℝ m F) :=
    (F.smooth ⊤).differentiable_iteratedFDeriv (by exact_mod_cast ENat.coe_lt_top m)
  by_cases hx : ‖x‖ ^ k = 0
  · rw [hx, zero_mul]; positivity
  have hx0 : 0 < ‖x‖ ^ k := lt_of_le_of_ne (by positivity) (Ne.symm hx)
  set D := (1 + ‖v‖) ^ k * (SchwartzMap.seminorm ℂ k (m + 1) F + SchwartzMap.seminorm ℂ 0 (m + 1) F)
  have h1 := (convex_segment x (x - v)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := iteratedFDeriv ℝ m F) (C := D / ‖x‖ ^ k) (fun y _ => hd y) (fun y hy => by
      rw [norm_fderiv_iteratedFDeriv, le_div_iff₀ hx0, mul_comm]
      refine near_decay F k (m + 1) (norm_nonneg v) ?_
      have h2 : ‖x - y‖ ≤ ‖v‖ := by
        have h3 := norm_sub_le_of_mem_segment hy
        rw [sub_sub_cancel_left, norm_neg] at h3
        rwa [norm_sub_rev]
      have := norm_add_le (x - y) y
      rw [sub_add_cancel] at this
      linarith) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [sub_sub_cancel_left, norm_neg, div_mul_eq_mul_div, le_div_iff₀ hx0, mul_comm] at h1
  exact h1

lemma tr_cont (F : 𝓢(E, ℂ)) : Continuous fun v : E => SchwartzMap.compSubConstCLM ℂ v F := by
  refine continuous_iff_continuousAt.2 fun b => ?_
  refine ((schwartz_withSeminorms ℂ E ℂ).tendsto_nhds _ _).2 fun ⟨k, m⟩ ε hε => ?_
  let G := SchwartzMap.compSubConstCLM ℂ b F
  have h1 : Tendsto (fun a : E => (1 + ‖a - b‖) ^ k *
      (SchwartzMap.seminorm ℂ k (m + 1) G + SchwartzMap.seminorm ℂ 0 (m + 1) G) * ‖a - b‖)
      (𝓝 b) (𝓝 0) := by
    have : Continuous fun a : E => (1 + ‖a - b‖) ^ k *
      (SchwartzMap.seminorm ℂ k (m + 1) G + SchwartzMap.seminorm ℂ 0 (m + 1) G) * ‖a - b‖ := by
      fun_prop
    simpa using this.tendsto b
  filter_upwards [h1.eventually (gt_mem_nhds hε)] with a ha
  refine lt_of_le_of_lt ?_ ha
  have h2 : SchwartzMap.compSubConstCLM ℂ a F = SchwartzMap.compSubConstCLM ℂ (a - b) G := by
    ext x
    simp only [G, SchwartzMap.compSubConstCLM_apply]
    congr 1
    abel
  change SchwartzMap.seminorm ℂ k m (SchwartzMap.compSubConstCLM ℂ a F - G) ≤ _
  rw [h2]
  exact tr_small G k m (a - b)

/-- A tempered distribution grows at most like a power under translations. -/
lemma dist_growth (Λ : 𝓢(E, ℂ) →L[ℂ] ℂ) : ∃ (K : ℕ) (q : Seminorm ℂ 𝓢(E, ℂ)), Continuous q ∧
    ∀ v F, ‖Λ (SchwartzMap.compSubConstCLM ℂ v F)‖ ≤ (1 + ‖v‖) ^ K * q F := by
  obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ E ℂ)
    ((normSeminorm ℂ ℂ).comp Λ.toLinearMap) (continuous_norm.comp Λ.continuous)
  let q : Seminorm ℂ 𝓢(E, ℂ) := C • ∑ i ∈ s,
    (SchwartzMap.seminorm ℂ i.1 i.2 + SchwartzMap.seminorm ℂ 0 i.2)
  have hq : ∀ F, q F = C * ∑ i ∈ s,
      (SchwartzMap.seminorm ℂ i.1 i.2 F + SchwartzMap.seminorm ℂ 0 i.2 F) := by
    intro F
    have h1 : ∀ r : Finset (ℕ × ℕ), (∑ i ∈ r, (SchwartzMap.seminorm ℂ i.1 i.2 +
        SchwartzMap.seminorm ℂ 0 i.2) : Seminorm ℂ 𝓢(E, ℂ)) F =
        ∑ i ∈ r, (SchwartzMap.seminorm ℂ i.1 i.2 F + SchwartzMap.seminorm ℂ 0 i.2 F) := by
      intro r
      induction r using Finset.induction_on with
      | empty => simp
      | insert i r hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; rfl
    rw [← h1]
    rfl
  refine ⟨s.sup Prod.fst, q, ?_, fun v F => ?_⟩
  · have : (⇑q : 𝓢(E, ℂ) → ℝ) = fun F => C * ∑ i ∈ s,
      (SchwartzMap.seminorm ℂ i.1 i.2 F + SchwartzMap.seminorm ℂ 0 i.2 F) := funext hq
    rw [this]
    refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
    exact ((schwartz_withSeminorms ℂ E ℂ).continuous_seminorm (i.1, i.2)).add
      ((schwartz_withSeminorms ℂ E ℂ).continuous_seminorm (0, i.2))
  · refine (hC _).trans ?_
    rw [hq, ← mul_assoc, mul_comm _ (C : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ C.2
    refine Seminorm.finset_sup_apply_le (by positivity) fun i hi => ?_
    refine (tr_semi F i.1 i.2 v).trans ?_
    refine mul_le_mul (pow_le_pow_right₀ (by linarith [norm_nonneg v]) (Finset.le_sup hi)) ?_
      (by positivity) (by positivity)
    exact Finset.single_le_sum (f := fun i : ℕ × ℕ => SchwartzMap.seminorm ℂ i.1 i.2 F +
      SchwartzMap.seminorm ℂ 0 i.2 F) (fun _ _ => by positivity) hi

end Translate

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

/-- An operator on a space of countable dimension has countably many eigenvalues. -/
lemma eig_count {V : ℕ → Submodule ℂ L} (hV : Cov V) (f : Module.End ℂ L) :
    {μ : ℂ | ∃ m ≠ 0, f m = μ • m}.Countable := by
  have h1 : {μ : ℂ | ∃ m ≠ 0, f m = μ • m} = ⋃ d, {μ : ℂ | ∃ m ∈ V d, m ≠ 0 ∧ f m = μ • m} := by
    ext μ
    rw [mem_iUnion]
    constructor
    · rintro ⟨m, h2, h3⟩
      obtain ⟨d, hd⟩ := hV.all m
      exact ⟨d, m, hd, h2, h3⟩
    · rintro ⟨d, m, _, h2, h3⟩
      exact ⟨m, h2, h3⟩
  rw [h1]
  refine countable_iUnion fun d => Set.Finite.countable ?_
  have := hV.fin d
  let I := {μ : ℂ | ∃ m ∈ V d, m ≠ 0 ∧ f m = μ • m}
  choose m hm1 hm2 hm3 using fun i : I => i.2
  have h2 : LinearIndependent ℂ m := f.eigenvectors_linearIndependent I m fun i =>
    ⟨Module.End.mem_eigenspace_iff.2 (hm3 i), hm2 i⟩
  let m' : I → V d := fun i => ⟨m i, hm1 i⟩
  have h3 : LinearIndependent ℂ m' := LinearIndependent.of_comp (V d).subtype h2
  have h4 : Finite I := h3.finite
  exact Set.toFinite I

/-- A common eigenvector. -/
lemma common {r : Spacetime → Module.End ℂ L} (hr : Act r) (F0 : Submodule ℂ L)
    [FiniteDimensional ℂ F0] (h0 : F0 ≠ ⊥) (hF0 : ∀ a, ∀ y ∈ F0, r a y ∈ F0) :
    ∃ m ∈ F0, m ≠ 0 ∧ ∃ χ : Spacetime → ℂ, ∀ a, r a m = χ a • m := by
  classical
  let P : ℕ → Prop := fun n => ∃ F : Submodule ℂ L, F ≤ F0 ∧ F ≠ ⊥ ∧ finrank ℂ F = n ∧
    ∀ a, ∀ y ∈ F, r a y ∈ F
  have hP : ∃ n, P n := ⟨_, F0, le_rfl, h0, rfl, hF0⟩
  obtain ⟨F, hF, hb, hn, hi⟩ := Nat.find_spec hP
  have hfd : FiniteDimensional ℂ F := Submodule.finiteDimensional_of_le hF
  have hnt : Nontrivial F := Submodule.nontrivial_iff_ne_bot.2 hb
  have h1 : ∀ a, ∃ ν : ℂ, ∀ y ∈ F, r a y = ν • y := by
    intro a
    obtain ⟨ν, hν⟩ := Module.End.exists_eigenvalue ((r a).restrict (hi a))
    obtain ⟨v, hv⟩ := hν.exists_hasEigenvector
    refine ⟨ν, ?_⟩
    let F' : Submodule ℂ L := F ⊓ (r a).eigenspace ν
    have hle : F' ≤ F := inf_le_left
    have hv1 : r a v.1 = ν • v.1 := congrArg Subtype.val hv.apply_eq_smul
    have h2 : P (finrank ℂ F') := by
      refine ⟨F', hle.trans hF, ?_, rfl, fun b y hy => ⟨hi b y hy.1, ?_⟩⟩
      · intro h3
        have h4 : v.1 ∈ F' := ⟨v.2, Module.End.mem_eigenspace_iff.2 hv1⟩
        rw [h3, Submodule.mem_bot] at h4
        exact hv.2 (Subtype.ext h4)
      · have h3 := Module.End.mem_eigenspace_iff.1 hy.2
        refine Module.End.mem_eigenspace_iff.2 ?_
        rw [← hr.apply, add_comm, hr.apply, h3, map_smul]
    have h3 : F' = F := Submodule.eq_of_le_of_finrank_le hle (by rw [hn]; exact Nat.find_min' hP h2)
    intro y hy
    rw [← h3] at hy
    exact Module.End.mem_eigenspace_iff.1 hy.2
  choose χ hχ using h1
  obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  exact ⟨m, hF hm, hm0, χ, fun a => hχ a m hm⟩

/-- Without weights the action is unipotent. -/
lemma unip {r : Spacetime → Module.End ℂ L} (hr : Act r)
    (hw : ∀ m ≠ 0, ∀ χ : Spacetime → ℂ, (∀ a, r a m = χ a • m) → ∀ a, χ a = 1)
    (E : Submodule ℂ L) [FiniteDimensional ℂ E] (hE : ∀ a, ∀ y ∈ E, r a y ∈ E) (b : Spacetime)
    {y : L} (hy : y ∈ E) : ((r b - 1) ^ finrank ℂ E) y = 0 := by
  let g : Module.End ℂ E := (r b).restrict (hE b)
  have h1 : ∀ μ : ℂ, μ ≠ 1 → g.maxGenEigenspace μ = ⊥ := by
    intro μ hμ
    by_contra h2
    have h3 : g.HasEigenvalue μ := by
      by_contra h4
      apply h2
      have h5 : ¬ g.HasUnifEigenvalue μ ⊤ := fun h => h4 (h.lt zero_lt_one)
      exact not_not.1 h5
    obtain ⟨v, hv⟩ := h3.exists_hasEigenvector
    have hv1 : r b v.1 = μ • v.1 := congrArg Subtype.val hv.apply_eq_smul
    let F : Submodule ℂ L := E ⊓ (r b).eigenspace μ
    have : FiniteDimensional ℂ F := Submodule.finiteDimensional_of_le (inf_le_left : F ≤ E)
    have hF : F ≠ ⊥ := by
      intro h3
      have h4 : v.1 ∈ F := ⟨v.2, Module.End.mem_eigenspace_iff.2 hv1⟩
      rw [h3, Submodule.mem_bot] at h4
      exact hv.2 (Subtype.ext h4)
    obtain ⟨m, hm, hm0, χ, hχ⟩ := common hr F hF fun a y hy => ⟨hE a y hy.1, by
      have h3 := Module.End.mem_eigenspace_iff.1 hy.2
      refine Module.End.mem_eigenspace_iff.2 ?_
      rw [← hr.apply, add_comm, hr.apply, h3, map_smul]⟩
    have h4 := (hχ b).symm.trans (Module.End.mem_eigenspace_iff.1 hm.2)
    exact hμ ((smul_left_injective ℂ hm0 h4).symm.trans (hw m hm0 χ hχ b))
  have h2 : g.maxGenEigenspace 1 = ⊤ := by
    rw [eq_top_iff, ← g.iSup_maxGenEigenspace_eq_top]
    refine iSup_le fun μ => ?_
    by_cases h : μ = 1
    · rw [h]
    · rw [h1 μ h]; exact bot_le
  rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank] at h2
  have h3 : (⟨y, hy⟩ : E) ∈ g.genEigenspace 1 (finrank ℂ E) := by rw [h2]; trivial
  rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker, one_smul] at h3
  have h4 : ∀ (k : ℕ) (z : E), (((g - 1) ^ k) z).1 = ((r b - 1) ^ k) z.1 := by
    intro k
    induction k with
    | zero => intro z; rfl
    | succ k ih => intro z; rw [pow_succ, pow_succ]; exact ih _
  have h5 := h4 (finrank ℂ E) ⟨y, hy⟩
  rw [h3] at h5
  exact h5.symm

/-- A continuous function that is polynomial along every arithmetic progression is a polynomial. -/
lemma poly_of (f : ℝ → ℂ) (hf : Continuous f)
    (h : ∀ a s : ℝ, ∃ P : Polynomial ℂ, ∀ k : ℕ, f (a + k * s) = P.eval (k : ℂ)) :
    ∃ P : Polynomial ℂ, ∀ t : ℝ, f t = P.eval (t : ℂ) := by
  obtain ⟨P, hP⟩ := h 0 1
  have hP' : ∀ k : ℕ, f k = P.eval (k : ℂ) := fun k => by simpa using hP k
  refine ⟨P, ?_⟩
  have hq : ∀ q : ℚ, f (q : ℝ) = P.eval ((q : ℝ) : ℂ) := by
    intro q
    let n : ℕ := q.num.natAbs
    have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
    have hdc : (q.den : ℂ) ≠ 0 := by exact_mod_cast q.den_nz
    obtain ⟨Q, hQ⟩ := h (-n) (q.den : ℝ)⁻¹
    let Q' : Polynomial ℂ := Q.comp (Polynomial.C (q.den : ℂ) * (Polynomial.X + Polynomial.C (n : ℂ)))
    have hQ' : ∀ z : ℂ, Q'.eval z = Q.eval ((q.den : ℂ) * (z + n)) := fun z => by simp [Q']
    have h1 : Q' = P := by
      refine Polynomial.eq_of_infinite_eval_eq _ _ ((infinite_range_of_injective
        (Nat.cast_injective (R := ℂ))).mono ?_)
      rintro _ ⟨j, rfl⟩
      change Q'.eval (j : ℂ) = P.eval (j : ℂ)
      rw [hQ', ← hP' j]
      have h2 := hQ (q.den * (j + n))
      push_cast at h2
      rw [← h2]
      congr 1
      field_simp
      ring
    have h2 : ∃ k : ℕ, (k : ℤ) = q.num + q.den * n := by
      refine ⟨(q.num + q.den * n).toNat, Int.toNat_of_nonneg ?_⟩
      have h3 : -(n : ℤ) ≤ q.num := by
        have : (n : ℤ) = |q.num| := Int.natCast_natAbs _
        rw [this]; exact neg_abs_le _
      have h4 : (1 : ℤ) ≤ q.den := by exact_mod_cast q.den_pos
      nlinarith [Int.natCast_nonneg n]
    obtain ⟨k, hk⟩ := h2
    have hkr : (k : ℝ) = q.num + q.den * n := by exact_mod_cast hk
    have hqr : (q : ℝ) = q.num / q.den := by exact_mod_cast (Rat.num_div_den q).symm
    have h3 : (q : ℝ) = -n + k * (q.den : ℝ)⁻¹ := by
      rw [hkr, hqr]; field_simp; ring
    have h4 : (k : ℂ) = (q.den : ℂ) * (((q : ℝ) : ℂ) + n) := by
      have : (k : ℝ) = q.den * ((q : ℝ) + n) := by rw [hkr, hqr]; field_simp
      exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) this
    rw [← h1, hQ', ← h4, ← hQ k, ← h3]
  have h5 := Rat.denseRange_cast.equalizer hf
    (P.continuous.comp Complex.continuous_ofReal) (funext hq)
  exact fun t => congrFun h5 t

lemma choose_poly (j : ℕ) : ∃ P : Polynomial ℂ, ∀ k : ℕ, P.eval (k : ℂ) = (k.choose j : ℂ) := by
  refine ⟨Polynomial.C ((j.factorial : ℂ)⁻¹) * descPochhammer ℂ j, fun k => ?_⟩
  have h : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  rw [Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  rw [inv_mul_cancel_left₀ h]

/-- Powers of a unipotent operator are polynomial in the exponent. -/
lemma pow_poly (f : Module.End ℂ L) (ψ : L →ₗ[ℂ] ℂ) (z : L) (N : ℕ) (h : ((f - 1) ^ N) z = 0) :
    ∃ P : Polynomial ℂ, ∀ k : ℕ, ψ ((f ^ k) z) = P.eval (k : ℂ) := by
  choose B hB using choose_poly
  refine ⟨∑ j ∈ Finset.range N, Polynomial.C (ψ (((f - 1) ^ j) z)) * B j, fun k => ?_⟩
  have h1 : f ^ k = ∑ j ∈ Finset.range (k + 1), (f - 1) ^ j * (k.choose j : Module.End ℂ L) := by
    have := (Commute.one_right (f - 1)).add_pow k
    rw [sub_add_cancel] at this
    rw [this]
    exact Finset.sum_congr rfl fun j _ => by rw [one_pow, mul_one]
  have h2 : ∀ j, ((f - 1) ^ j * (k.choose j : Module.End ℂ L)) z = (k.choose j : ℂ) • ((f - 1) ^ j) z := by
    intro j
    rw [Module.End.mul_apply, Module.End.natCast_apply, map_nsmul, Nat.cast_smul_eq_nsmul]
  have h3 : ψ ((f ^ k) z) = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * ψ (((f - 1) ^ j) z) := by
    rw [h1, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [h2, map_smul, smul_eq_mul]
  have h4 : ∀ j, N ≤ j → ((f - 1) ^ j) z = 0 := by
    intro j hj
    rw [← Nat.sub_add_cancel hj, pow_add, Module.End.mul_apply, h, map_zero]
  rw [h3, Polynomial.eval_finset_sum]
  have h5 : ∀ j, (Polynomial.C (ψ (((f - 1) ^ j) z)) * B j).eval (k : ℂ) =
      (k.choose j : ℂ) * ψ (((f - 1) ^ j) z) := fun j => by
    rw [Polynomial.eval_mul, Polynomial.eval_C, hB, mul_comm]
  simp only [h5]
  rw [Finset.sum_subset (Finset.range_mono (le_max_left (k + 1) N)) fun j _ hj => by
      rw [Finset.mem_range, not_lt] at hj
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul],
    ← Finset.sum_subset (Finset.range_mono (le_max_right (k + 1) N)) fun j _ hj => by
      rw [Finset.mem_range, not_lt] at hj
      rw [h4 j hj, map_zero, mul_zero]]

/-- Translations along a line act by polynomials. -/
lemma line {r : Spacetime → Module.End ℂ L} (hr : Act r) {S : Set (L →ₗ[ℂ] ℂ)}
    (hS : ∀ x ≠ 0, ∃ l ∈ S, l x ≠ 0) (hc : Gen r S) {V : ℕ → Submodule ℂ L} (hV : Cov V)
    (hw : ∀ m ≠ 0, ∀ χ : Spacetime → ℂ, (∀ a, r a m = χ a • m) → ∀ a, χ a = 1)
    (e : Spacetime) (x : L) : ∃ (n : ℕ) (c : Fin n → Polynomial ℂ) (v : Fin n → L),
      ∀ t : ℝ, r (t • e) x = ∑ j, (c j).eval (t : ℂ) • v j := by
  obtain ⟨E, hfd, hx, hE⟩ := orbit hr hS hc hV x
  let b := Module.finBasis ℂ E
  choose ψ hψ using fun j => LinearMap.exists_extend (b.coord j)
  have h1 : ∀ j, ∃ P : Polynomial ℂ, ∀ t : ℝ, ψ j (r (t • e) x) = P.eval (t : ℂ) := by
    intro j
    refine poly_of _ ((act_cont hr hS hc E hE (ψ j) hx).comp (continuous_id.smul continuous_const))
      fun a s => ?_
    obtain ⟨P, hP⟩ := pow_poly (r (s • e)) (ψ j) (r (a • e) x) _
      (unip hr hw E hE (s • e) (hE (a • e) x hx))
    refine ⟨P, fun k => ?_⟩
    rw [← hP k, ← hr.nsmul, ← hr.apply]
    congr 3
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← add_smul, add_comm]
  choose c hc' using h1
  refine ⟨_, c, fun j => (b j).1, fun t => ?_⟩
  have h2 := congrArg Subtype.val (b.sum_repr ⟨r (t • e) x, hE _ _ hx⟩)
  rw [Submodule.coe_sum] at h2
  refine h2.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [← hc' j t]
  change b.repr _ j • (b j).1 = _
  congr 1
  exact (LinearMap.congr_fun (hψ j) ⟨r (t • e) x, hE _ _ hx⟩).symm

lemma mv_eval (p : Polynomial ℂ) (i : Axis) (a : Axis → ℂ) :
    MvPolynomial.eval a (Polynomial.aeval (MvPolynomial.X i : MvPolynomial Axis ℂ) p) = p.eval (a i) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.eval_add]
  | monomial n c => simp [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]

/-- Translations act by polynomials. -/
theorem act_poly {r : Spacetime → Module.End ℂ L} (hr : Act r) {S : Set (L →ₗ[ℂ] ℂ)}
    (hS : ∀ x ≠ 0, ∃ l ∈ S, l x ≠ 0) (hc : Gen r S) {V : ℕ → Submodule ℂ L} (hV : Cov V)
    (hw : ∀ m ≠ 0, ∀ χ : Spacetime → ℂ, (∀ a, r a m = χ a • m) → ∀ a, χ a = 1) (x : L) :
    ∃ (m : ℕ) (c : Fin m → MvPolynomial Axis ℂ) (e : Fin m → L), ∀ a : Spacetime,
      r a x = ∑ j, MvPolynomial.eval (fun i => (a i : ℂ)) (c j) • e j := by
  classical
  have key : ∀ s : Finset Axis, ∀ x : L, ∃ (ι : Type) (_ : Fintype ι) (c : ι → MvPolynomial Axis ℂ)
      (e : ι → L), ∀ a : Spacetime, r (∑ i ∈ s, a i • EuclideanSpace.single i (1 : ℝ)) x =
        ∑ j, MvPolynomial.eval (fun i => (a i : ℂ)) (c j) • e j := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro x
      refine ⟨Unit, inferInstance, fun _ => 1, fun _ => x, fun a => ?_⟩
      rw [Finset.sum_empty, hr.zero]
      simp
    | insert k s hk ih =>
      intro x
      obtain ⟨n, c, v, h1⟩ := line hr hS hc hV hw (EuclideanSpace.single k (1 : ℝ)) x
      choose ι hι d e h2 using fun j => ih (v j)
      refine ⟨Σ j, ι j, inferInstance,
        fun q => Polynomial.aeval (MvPolynomial.X k : MvPolynomial Axis ℂ) (c q.1) * d q.1 q.2,
        fun q => e q.1 q.2, fun a => ?_⟩
      rw [Finset.sum_insert hk, add_comm, hr.apply, h1, map_sum, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, h2, Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_mul, mv_eval, smul_smul]
  obtain ⟨ι, _, c, e, h⟩ := key Finset.univ x
  let g := (Fintype.equivFin ι).symm
  refine ⟨_, c ∘ g, e ∘ g, fun a => ?_⟩
  have h1 : ∑ i, a i • EuclideanSpace.single i (1 : ℝ) = a := by
    have h2 := (EuclideanSpace.basisFun Axis ℝ).sum_repr a
    simpa using h2
  rw [← h1, h]
  rw [h1]
  exact (Equiv.sum_comp g fun j => MvPolynomial.eval (fun i => (a i : ℂ)) (c j) • e j).symm

end Action

section Boost

/-- A boost of rapidity `t` along a space axis. -/
def boost (i : SpaceAxis) (t : ℝ) : Spacetime →ₗ[ℝ] Spacetime where
  toFun x := x + ((Real.cosh t - 1) * x timeAxis + Real.sinh t * x i.castSucc) •
      EuclideanSpace.single timeAxis (1 : ℝ) +
    (Real.sinh t * x timeAxis + (Real.cosh t - 1) * x i.castSucc) •
      EuclideanSpace.single i.castSucc (1 : ℝ)
  map_add' x y := by
    ext k
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  map_smul' c x := by
    ext k
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

lemma ax_ne (i : SpaceAxis) : i.castSucc ≠ timeAxis := (Fin.castSucc_lt_last i).ne

lemma boost_time (i : SpaceAxis) (t : ℝ) (x : Spacetime) :
    boost i t x timeAxis = Real.cosh t * x timeAxis + Real.sinh t * x i.castSucc := by
  simp [boost, EuclideanSpace.single_apply, (ax_ne i).symm]
  ring

lemma boost_axis (i : SpaceAxis) (t : ℝ) (x : Spacetime) :
    boost i t x i.castSucc = Real.sinh t * x timeAxis + Real.cosh t * x i.castSucc := by
  simp [boost, EuclideanSpace.single_apply, ax_ne i]
  ring

lemma boost_other (i : SpaceAxis) (t : ℝ) (x : Spacetime) {k : Axis} (h1 : k ≠ timeAxis)
    (h2 : k ≠ i.castSucc) : boost i t x k = x k := by
  simp [boost, EuclideanSpace.single_apply, h1, h2]

lemma boost_add (i : SpaceAxis) (s t : ℝ) : boost i (s + t) = boost i s * boost i t := by
  refine LinearMap.ext fun x => ?_
  change _ = boost i s (boost i t x)
  ext k
  by_cases h1 : k = timeAxis
  · rw [h1, boost_time, boost_time, boost_time, boost_axis, Real.cosh_add, Real.sinh_add]; ring
  · by_cases h2 : k = i.castSucc
    · rw [h2, boost_axis, boost_axis, boost_time, boost_axis, Real.cosh_add, Real.sinh_add]; ring
    · rw [boost_other i _ _ h1 h2, boost_other i _ _ h1 h2, boost_other i _ _ h1 h2]

lemma boost_zero (i : SpaceAxis) : boost i 0 = 1 := by
  refine LinearMap.ext fun x => ?_
  change _ = x
  simp [boost]

/-- Reflection of a space axis. -/
def refl (i : SpaceAxis) : Spacetime →ₗ[ℝ] Spacetime where
  toFun x := x - (2 * x i.castSucc) • EuclideanSpace.single i.castSucc (1 : ℝ)
  map_add' x y := by
    ext k
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  map_smul' c x := by
    ext k
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

lemma refl_axis (i : SpaceAxis) (x : Spacetime) : refl i x i.castSucc = -x i.castSucc := by
  simp [refl]; ring

lemma refl_other (i : SpaceAxis) (x : Spacetime) {k : Axis} (h : k ≠ i.castSucc) : refl i x k = x k := by
  simp [refl, EuclideanSpace.single_apply, h]

lemma refl_sq (i : SpaceAxis) : refl i * refl i = 1 := by
  refine LinearMap.ext fun x => ?_
  change refl i (refl i x) = x
  ext k
  by_cases h : k = i.castSucc
  · rw [h, refl_axis, refl_axis, neg_neg]
  · rw [refl_other i _ h, refl_other i _ h]

lemma boost_neg (i : SpaceAxis) (t : ℝ) : boost i (-t) = refl i * boost i t * refl i := by
  refine LinearMap.ext fun x => ?_
  change _ = refl i (boost i t (refl i x))
  ext k
  by_cases h2 : k = i.castSucc
  · rw [h2, boost_axis, refl_axis, boost_axis, refl_axis, refl_other i _ (ax_ne i).symm, Real.cosh_neg,
      Real.sinh_neg]; ring
  · rw [refl_other i _ h2]
    by_cases h1 : k = timeAxis
    · rw [h1, boost_time, boost_time, refl_axis, refl_other i _ (ax_ne i).symm, Real.cosh_neg,
        Real.sinh_neg]; ring
    · rw [boost_other i _ _ h1 h2, boost_other i _ _ h1 h2, refl_other i _ h2]

lemma boost_det (i : SpaceAxis) (t : ℝ) : LinearMap.det (boost i t) = 1 := by
  have h1 : ∀ s, LinearMap.det (boost i s) * LinearMap.det (boost i s) = 1 := by
    intro s
    have h2 : LinearMap.det (boost i (-s)) = LinearMap.det (boost i s) := by
      have h3 : LinearMap.det (refl i) * LinearMap.det (refl i) = 1 := by
        rw [← map_mul, refl_sq, map_one]
      rw [boost_neg, map_mul, map_mul, mul_comm, ← mul_assoc, h3, one_mul]
    have h4 : boost i s * boost i (-s) = 1 := by rw [← boost_add, add_neg_cancel, boost_zero]
    calc _ = LinearMap.det (boost i s) * LinearMap.det (boost i (-s)) := by rw [h2]
      _ = 1 := by rw [← map_mul, h4, map_one]
  have h5 : t = t / 2 + t / 2 := by ring
  rw [h5, boost_add, map_mul, h1]

lemma cone_iff (x : Spacetime) : x ∈ forwardCone ↔ 0 ≤ minkowskiSquare x ∧ 0 ≤ x timeAxis := by
  change ‖spatial x‖ ≤ x timeAxis ↔ 0 ≤ x timeAxis ^ 2 - ‖spatial x‖ ^ 2 ∧ _
  constructor
  · intro h
    have := norm_nonneg (spatial x)
    exact ⟨by nlinarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact abs_le_of_sq_le_sq' (by linarith) h2 |>.2

lemma mink (x : Spacetime) : minkowskiSquare x = 2 * x timeAxis ^ 2 - ∑ k, x k ^ 2 := by
  change x timeAxis ^ 2 - ‖spatial x‖ ^ 2 = _
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc (f := fun k : Axis => x k ^ 2)]
  have : ∀ j : SpaceAxis, ‖spatial x j‖ ^ 2 = x j.castSucc ^ 2 := fun j => by
    rw [Real.norm_eq_abs, sq_abs]; rfl
  simp only [this]
  change _ = 2 * x timeAxis ^ 2 - (_ + x timeAxis ^ 2)
  ring

lemma boost_mink (i : SpaceAxis) (t : ℝ) (x : Spacetime) :
    minkowskiSquare (boost i t x) = minkowskiSquare x := by
  rw [mink, mink]
  have h : ∀ y : Spacetime, ∑ k, y k ^ 2 = y timeAxis ^ 2 + (y i.castSucc ^ 2 +
      ∑ k ∈ (Finset.univ.erase timeAxis).erase i.castSucc, y k ^ 2) := by
    intro y
    rw [Finset.add_sum_erase _ (fun k => y k ^ 2) (Finset.mem_erase.2 ⟨ax_ne i, Finset.mem_univ _⟩),
      Finset.add_sum_erase _ (fun k => y k ^ 2) (Finset.mem_univ _)]
  rw [h, h, boost_time, boost_axis]
  have h2 : ∑ k ∈ (Finset.univ.erase timeAxis).erase i.castSucc, boost i t x k ^ 2 =
      ∑ k ∈ (Finset.univ.erase timeAxis).erase i.castSucc, x k ^ 2 :=
    Finset.sum_congr rfl fun k hk => by
      rw [Finset.mem_erase, Finset.mem_erase] at hk
      rw [boost_other i _ _ hk.2.1 hk.1]
  rw [h2]
  have h3 := Real.cosh_sq t
  linear_combination (x timeAxis ^ 2 - x i.castSucc ^ 2) * h3

lemma boost_cone (i : SpaceAxis) (t : ℝ) {x : Spacetime} (hx : x ∈ forwardCone) :
    boost i t x ∈ forwardCone := by
  have h0 : ‖spatial x‖ ≤ x timeAxis := hx
  rw [cone_iff] at hx ⊢
  refine ⟨by rw [boost_mink]; exact hx.1, ?_⟩
  rw [boost_time]
  have h1 : |x i.castSucc| ≤ x timeAxis := (PiLp.norm_apply_le (spatial x) i).trans h0
  have h2 : |Real.sinh t| ≤ Real.cosh t :=
    abs_le_of_sq_le_sq (by linarith [Real.cosh_sq t]) (Real.cosh_pos t).le
  have h3 : |Real.sinh t * x i.castSucc| ≤ Real.cosh t * x timeAxis := by
    rw [abs_mul]; exact mul_le_mul h2 h1 (abs_nonneg _) (Real.cosh_pos t).le
  linarith [neg_abs_le (Real.sinh t * x i.castSucc)]

/-- The boost as a proper Lorentz transformation. -/
def lor (i : SpaceAxis) (t : ℝ) : ProperLorentz :=
  ⟨⟨LinearMap.toContinuousLinearMap (boost i t), LinearMap.toContinuousLinearMap (boost i (-t)), by
      ext1 x
      change boost i t (boost i (-t) x) = x
      rw [← Module.End.mul_apply, ← boost_add, add_neg_cancel, boost_zero]; rfl, by
      ext1 x
      change boost i (-t) (boost i t x) = x
      rw [← Module.End.mul_apply, ← boost_add, neg_add_cancel, boost_zero]; rfl⟩,
    boost_det i t, boost_mink i t, fun x => ⟨fun h => by
      have h1 := boost_cone i (-t) h
      have h2 : boost i (-t) (boost i t x) = x := by
        rw [← Module.End.mul_apply, ← boost_add, neg_add_cancel, boost_zero]; rfl
      change boost i (-t) (boost i t x) ∈ _ at h1
      rwa [h2] at h1, boost_cone i t⟩⟩

lemma lor_apply (i : SpaceAxis) (t : ℝ) (x : Spacetime) : (lor i t).1.val x = boost i t x := rfl

lemma boost_cont (i : SpaceAxis) (x : Spacetime) : Continuous fun t => boost i t x := by
  have h1 := Real.continuous_cosh
  have h2 := Real.continuous_sinh
  change Continuous fun t => x + ((Real.cosh t - 1) * x timeAxis + Real.sinh t * x i.castSucc) •
      EuclideanSpace.single timeAxis (1 : ℝ) +
    (Real.sinh t * x timeAxis + (Real.cosh t - 1) * x i.castSucc) •
      EuclideanSpace.single i.castSucc (1 : ℝ)
  fun_prop

/-- Every vector of the plane of a boost is a displacement by the boost. -/
lemma boost_solve (i : SpaceAxis) (α β : ℝ) : ∃ x, boost i 1 x =
    (α • EuclideanSpace.single timeAxis (1 : ℝ) + β • EuclideanSpace.single i.castSucc (1 : ℝ)) + x := by
  have hc : 1 < Real.cosh 1 := Real.one_lt_cosh.2 one_ne_zero
  have h2 := Real.cosh_sq 1
  obtain ⟨c, hcc⟩ : ∃ c, c = Real.cosh 1 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sinh 1 := ⟨_, rfl⟩
  rw [← hcc] at hc h2
  rw [← hs] at h2
  have hD : 2 - 2 * c ≠ 0 := by linarith
  let x : Spacetime := (((c - 1) * α - s * β) / (2 - 2 * c)) • EuclideanSpace.single timeAxis (1 : ℝ) +
    (((c - 1) * β - s * α) / (2 - 2 * c)) • EuclideanSpace.single i.castSucc (1 : ℝ)
  have x1 : x timeAxis = ((c - 1) * α - s * β) / (2 - 2 * c) := by
    simp [x, EuclideanSpace.single_apply, (ax_ne i).symm]
  have x2 : x i.castSucc = ((c - 1) * β - s * α) / (2 - 2 * c) := by
    simp [x, EuclideanSpace.single_apply, ax_ne i]
  have e1 : x timeAxis * (2 - 2 * c) = (c - 1) * α - s * β := by rw [x1, div_mul_cancel₀ _ hD]
  have e2 : x i.castSucc * (2 - 2 * c) = (c - 1) * β - s * α := by rw [x2, div_mul_cancel₀ _ hD]
  refine ⟨x, ?_⟩
  ext k
  by_cases h1 : k = timeAxis
  · rw [h1, boost_time, ← hcc, ← hs]
    have : (α • EuclideanSpace.single timeAxis (1 : ℝ) + β • EuclideanSpace.single i.castSucc (1 : ℝ) + x)
        timeAxis = α + x timeAxis := by simp [EuclideanSpace.single_apply, (ax_ne i).symm]
    rw [this]
    refine mul_right_cancel₀ hD ?_
    linear_combination (c - 1) * e1 + s * e2 + α * h2
  · by_cases h3 : k = i.castSucc
    · rw [h3, boost_axis, ← hcc, ← hs]
      have : (α • EuclideanSpace.single timeAxis (1 : ℝ) + β • EuclideanSpace.single i.castSucc (1 : ℝ) + x)
          i.castSucc = β + x i.castSucc := by simp [EuclideanSpace.single_apply, ax_ne i]
      rw [this]
      refine mul_right_cancel₀ hD ?_
      linear_combination s * e1 + (c - 1) * e2 + β * h2
    · rw [boost_other i _ _ h1 h3]
      simp [EuclideanSpace.single_apply, h1, h3]

end Boost

section Theory
variable {H : HilbertSpace} {Lb : FieldLabels} (T : WightmanTheory H Lb)

/-- Translations of labels. -/
def rt (a : Spacetime) : Module.End ℂ Lb.carrier :=
  (T.poincare.onLabels (T.poincare.pureTranslation a)).toLinearMap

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

variable {T} (hT : T.Axioms)
include hT

/-- A state translated back. -/
def back (a : Spacetime) (v : T.fields.domain) : T.fields.domain :=
  ⟨T.poincare.onStates (T.poincare.pureTranslation (-a)) v.1, hT.w2.domainInvariant _ v.2⟩

lemma back_cont (v : T.fields.domain) : Continuous fun a => (back hT a v).1 := by
  have h : (fun a => (back hT a v).1) = fun a => T.translations.operator (-a) v.1 :=
    funext fun a => by rw [← T.translationCompatibility]; rfl
  rw [h]
  exact (T.translations.stronglyContinuous v.1).comp continuous_neg

lemma forth_back (a : Spacetime) (v : T.fields.domain) :
    T.poincare.onStates (T.poincare.pureTranslation a) (back hT a v).1 = v.1 := by
  change T.poincare.onStates _ (T.poincare.onStates _ v.1) = v.1
  rw [T.translationCompatibility, T.translationCompatibility, ← ContinuousLinearMap.comp_apply,
    T.translations.add, add_neg_cancel, T.translations.identity]
  rfl

/-- The field at the origin side of a translation. -/
def pul (x : Lb.carrier) (f : YangMills.TestFunction) (v : T.fields.domain) (a : Spacetime) :
    T.fields.domain := T.fields.field x (SchwartzMap.compSubConstCLM ℂ (-a) f) (back hT a v)

lemma tests_eq (a : Spacetime) (f : YangMills.TestFunction) :
    T.poincare.onTests (T.poincare.pureTranslation a) f = SchwartzMap.compSubConstCLM ℂ a f := by
  ext y
  rw [T.poincare.pullback, (T.poincare.translationCoordinates a).1,
    (T.poincare.translationCoordinates a).2, SchwartzMap.compSubConstCLM_apply, inv_one]
  rfl

lemma pul_forth (x : Lb.carrier) (f : YangMills.TestFunction) (v : T.fields.domain) (a : Spacetime) :
    T.poincare.onStates (T.poincare.pureTranslation a) (pul hT x f v a).1 =
      (T.fields.field (rt T a x) f v).1 := by
  unfold pul
  rw [hT.w2.fieldCovariance, tests_eq hT]
  have h1 : SchwartzMap.compSubConstCLM ℂ a (SchwartzMap.compSubConstCLM ℂ (-a) f) = f := by
    ext y
    rw [SchwartzMap.compSubConstCLM_apply, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add,
      sub_add_cancel]
  rw [h1]
  have h2 : (⟨T.poincare.onStates (T.poincare.pureTranslation a) (back hT a v).1,
      hT.w2.domainInvariant _ (back hT a v).2⟩ : T.fields.domain) = v := Subtype.ext (forth_back hT a v)
  rw [h2]
  rfl

lemma mel_pul (u : T.fields.domain) (x : Lb.carrier) (f : YangMills.TestFunction) (v : T.fields.domain)
    (a : Spacetime) : mel T u f v (rt T a x) = inner ℂ (back hT a u).1 (pul hT x f v a).1 := by
  let I : H.carrier →ₗᵢ[ℂ] H.carrier :=
    ⟨(T.poincare.onStates (T.poincare.pureTranslation a)).toLinearMap, T.poincare.unitary _⟩
  have h := I.inner_map_map (back hT a u).1 (pul hT x f v a).1
  rw [← h]
  change inner ℂ u.1 (T.fields.field (rt T a x) f v).1 = inner ℂ (T.poincare.onStates _ (back hT a u).1)
    (T.poincare.onStates _ (pul hT x f v a).1)
  rw [forth_back, pul_forth]

lemma pul_weak (x : Lb.carrier) (f : YangMills.TestFunction) (v u : T.fields.domain) :
    Continuous fun a => inner ℂ (pul hT x f v a).1 u.1 := by
  have h : (fun a => inner ℂ (pul hT x f v a).1 u.1) = fun a => inner ℂ (back hT a v).1
      (T.fields.field (T.adjointLabel x) (conjugateTest (SchwartzMap.compSubConstCLM ℂ (-a) f)) u).1 :=
    funext fun a => hT.w1.adjoint x _ (back hT a v) u
  rw [h]
  exact (back_cont hT v).inner ((hT.w1.domain.tempered (T.adjointLabel x) u).comp
    (conjugateTest.continuous.comp ((tr_cont f).comp continuous_neg)))

/-- Matrix elements of translated labels are continuous at generic points. -/
lemma mel_gen (u : T.fields.domain) (f : YangMills.TestFunction) (v : T.fields.domain) (x : Lb.carrier) :
    ∀ᶠ a in residual Spacetime, ContinuousAt (fun a => mel T u f v (rt T a x)) a := by
  let h := pul hT x f v
  let C : ℕ → Set Spacetime := fun N => {a | ∀ w : T.fields.domain, ‖(inner ℂ (h a).1 w.1 : ℂ)‖ ≤ N * ‖w.1‖}
  have hC : ∀ N, IsClosed (C N) := fun N => by
    have : C N = ⋂ w : T.fields.domain, {a | ‖(inner ℂ (h a).1 w.1 : ℂ)‖ ≤ N * ‖w.1‖} := by
      ext a; simp [C]
    rw [this]
    exact isClosed_iInter fun w => isClosed_le (pul_weak hT x f v w).norm continuous_const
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
  have h1 : Tendsto (fun a => inner ℂ (h a).1 ((back hT a u).1 - (back hT a0 u).1)) (𝓝 a0) (𝓝 0) := by
    have h2 : Tendsto (fun a => (N : ℝ) * ‖(back hT a u).1 - (back hT a0 u).1‖) (𝓝 a0) (𝓝 0) := by
      have h3 : Continuous fun a => (N : ℝ) * ‖(back hT a u).1 - (back hT a0 u).1‖ :=
        ((back_cont hT u).sub continuous_const).norm.const_mul _ |> id
      have h4 := h3.tendsto a0
      rwa [sub_self, norm_zero, mul_zero] at h4
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [hb] with a ha
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  have h2 := h1.add ((pul_weak hT x f v (back hT a0 u)).tendsto a0)
  rw [zero_add] at h2
  have h3 : ContinuousAt (fun a => inner ℂ (h a).1 (back hT a u).1) a0 := by
    refine h2.congr fun a => ?_
    rw [← inner_add_right, sub_add_cancel]
  have h4 : (fun a => mel T u f v (rt T a x)) = fun a => starRingEnd ℂ (inner ℂ (h a).1 (back hT a u).1) :=
    funext fun a => by rw [mel_pul hT, inner_conj_symm]
  rw [h4]
  exact Complex.continuous_conj.continuousAt.comp h3

/-- Translations and Lorentz transformations of labels. -/
lemma lor_rel (g : ProperLorentz) (g' : Spacetime → Spacetime) (hg : ∀ a, g.1.val (g' a) = a)
    (a : Spacetime) (x : Lb.carrier) :
    rt T a (T.poincare.onLabels (T.poincare.coordinates.symm (g, 0)) x) =
      T.poincare.onLabels (T.poincare.coordinates.symm (g, 0)) (rt T (g' a) x) := by
  let q := T.poincare.coordinates.symm (g, 0)
  have hq : T.poincare.coordinates q = (g, 0) := T.poincare.coordinates.apply_symm_apply _
  have h1 : T.poincare.pureTranslation a * q = q * T.poincare.pureTranslation (g' a) := by
    apply T.poincare.coordinates.injective
    have p1 := T.poincare.productCoordinates (T.poincare.pureTranslation a) q
    have p2 := T.poincare.productCoordinates q (T.poincare.pureTranslation (g' a))
    refine Prod.ext (Subtype.ext ?_) ?_
    · rw [p1.1, p2.1, (T.poincare.translationCoordinates _).1, (T.poincare.translationCoordinates _).1,
        one_mul, mul_one]
    · rw [p1.2, p2.2, (T.poincare.translationCoordinates _).2, (T.poincare.translationCoordinates _).2, hq]
      dsimp only
      rw [map_zero, zero_add, add_zero, hg]
  change T.poincare.onLabels _ (T.poincare.onLabels q x) = T.poincare.onLabels q (T.poincare.onLabels _ x)
  rw [← hT.w2.labelComposition, ← hT.w2.labelComposition, h1]

end Theory

section Labels
variable {H : HilbertSpace} {Lb : FieldLabels} {T : WightmanTheory H Lb}

lemma rt_act (hT : T.Axioms) : Act (rt T) where
  zero := by
    refine LinearMap.ext fun x => ?_
    change T.poincare.onLabels _ x = x
    rw [T.poincare.translationZero, hT.w2.labelIdentity]
  add a b := by
    refine LinearMap.ext fun x => ?_
    change T.poincare.onLabels _ x = T.poincare.onLabels _ (T.poincare.onLabels _ x)
    rw [T.poincare.translationAdd, hT.w2.labelComposition]

/-- All matrix elements. -/
def mels (T : WightmanTheory H Lb) : Set (Lb.carrier →ₗ[ℂ] ℂ) := {l | ∃ u f v, l = mel T u f v}

lemma mels_sep (hf : T.fields.Faithful) : ∀ x ≠ 0, ∃ l ∈ mels T, l x ≠ 0 := fun x hx => by
  obtain ⟨u, f, v, h⟩ := mel_sep T hf x hx
  exact ⟨_, ⟨u, f, v, rfl⟩, h⟩

lemma mels_gen (hT : T.Axioms) : Gen (rt T) (mels T) := by
  rintro _ ⟨u, f, v, rfl⟩ x
  exact mel_gen hT u f v x

/-- A continuous function with countably many values is constant. -/
lemma const_of_count {g : ℝ → ℂ} (hg : Continuous g) (h : (range g).Countable) (s t : ℝ) : g s = g t :=
  h.isTotallyDisconnected _ le_rfl (isPreconnected_range hg) ⟨s, rfl⟩ ⟨t, rfl⟩

/-- A weight of the translations is trivial: its boosts would be uncountably many weights. -/
lemma weight (hT : T.Axioms) (hf : T.fields.Faithful) {V : ℕ → Submodule ℂ Lb.carrier} (hV : Cov V)
    (m : Lb.carrier) (hm : m ≠ 0) (χ : Spacetime → ℂ) (hχ : ∀ a, rt T a m = χ a • m) (a : Spacetime) :
    χ a = 1 := by
  have hr := rt_act hT
  have inj := smul_left_injective ℂ hm
  have hadd : ∀ a b, χ (a + b) = χ a * χ b := fun a b => inj (by
    change χ (a + b) • m = (χ a * χ b) • m
    rw [← hχ, hr.apply, hχ b, map_smul, hχ a, smul_smul, mul_comm])
  have h0 : χ 0 = 1 := inj (by
    change χ 0 • m = (1 : ℂ) • m
    rw [← hχ, hr.zero, one_smul]; rfl)
  have hne : ∀ a, χ a ≠ 0 := fun a h => by
    have := hadd a (-a)
    rw [add_neg_cancel, h0, h, zero_mul] at this
    exact one_ne_zero this
  have hcont : Continuous χ := by
    obtain ⟨ψ, h1, _⟩ := Submodule.exists_le_ker_of_notMem (p := (⊥ : Submodule ℂ Lb.carrier)) (v := m)
      (by rwa [Submodule.mem_bot])
    have h2 := act_cont hr (mels_sep hf) (mels_gen hT) (Submodule.span ℂ {m}) (fun a y hy => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
      rw [map_smul, hχ]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self m))) ψ
      (Submodule.mem_span_singleton_self m)
    have h3 : χ = fun a => ψ (rt T a m) * (ψ m)⁻¹ := funext fun a => by
      rw [hχ, map_smul, smul_eq_mul, mul_inv_cancel_right₀ h1]
    rw [h3]
    exact h2.mul_const _
  have hboost : ∀ i t b, χ (boost i t b) = χ b := by
    intro i t b
    have h1 : (range fun t => χ (boost i t b)).Countable := by
      refine (eig_count hV (rt T b)).mono ?_
      rintro _ ⟨t, rfl⟩
      have h2 := lor_rel hT (lor i (-t)) (fun a => boost i t a) (fun a => by
        rw [lor_apply, ← Module.End.mul_apply, ← boost_add, neg_add_cancel, boost_zero]; rfl) b m
      refine ⟨_, fun h => hm ((T.poincare.onLabels _).map_eq_zero_iff.1 h), h2.trans ?_⟩
      rw [hχ, map_smul]
    have h3 := const_of_count (hcont.comp (boost_cont i b)) h1 t 0
    change χ (boost i t b) = χ (boost i 0 b) at h3
    rw [h3, boost_zero]; rfl
  have hplane : ∀ (i : SpaceAxis) (α β : ℝ), χ (α • EuclideanSpace.single timeAxis (1 : ℝ) +
      β • EuclideanSpace.single i.castSucc (1 : ℝ)) = 1 := by
    intro i α β
    obtain ⟨x, hx⟩ := boost_solve i α β
    have h1 := hboost i 1 x
    rw [hx, hadd] at h1
    exact mul_right_cancel₀ (hne x) (h1.trans (one_mul _).symm)
  have h1 : a = (a timeAxis • EuclideanSpace.single timeAxis (1 : ℝ) +
      a (0 : SpaceAxis).castSucc • EuclideanSpace.single (0 : SpaceAxis).castSucc (1 : ℝ)) +
      (((0 : ℝ) • EuclideanSpace.single timeAxis (1 : ℝ) +
        a (1 : SpaceAxis).castSucc • EuclideanSpace.single (1 : SpaceAxis).castSucc (1 : ℝ)) +
      ((0 : ℝ) • EuclideanSpace.single timeAxis (1 : ℝ) +
        a (2 : SpaceAxis).castSucc • EuclideanSpace.single (2 : SpaceAxis).castSucc (1 : ℝ))) := by
    ext k
    fin_cases k <;> simp [EuclideanSpace.single_apply, timeAxis]
  rw [h1, hadd (_ + _) (_ + _ + (_ + _)), hadd (_ + _) (_ + _), hplane, hplane, hplane, one_mul, one_mul]

/-- An increasing cover from any countable cover. -/
lemma cover {L : Type*} [AddCommGroup L] [Module ℂ L] (V : ℕ → Submodule ℂ L)
    (h1 : ∀ d, FiniteDimensional ℂ (V d)) (h2 : ∀ x, ∃ d, x ∈ V d) :
    ∃ W : ℕ → Submodule ℂ L, Cov W := by
  refine ⟨fun d => (Finset.range (d + 1)).sup V, fun d => ?_, fun d e h => ?_, fun x => ?_⟩
  · exact Submodule.finiteDimensional_finset_sup _ _
  · exact Finset.sup_mono (Finset.range_mono (by omega))
  · obtain ⟨d, hd⟩ := h2 x
    exact ⟨d, Finset.le_sup (f := V) (Finset.mem_range.2 (Nat.lt_succ_self d)) hd⟩

/-- Translations act on labels by polynomials. -/
theorem labels (hT : T.Axioms) (hf : T.fields.Faithful)
    (hV : ∃ V : ℕ → Submodule ℂ Lb.carrier, (∀ d, FiniteDimensional ℂ (V d)) ∧ ∀ l, ∃ d, l ∈ V d)
    (l : Lb.carrier) : ∃ (m : ℕ) (c : Fin m → MvPolynomial Axis ℂ) (e : Fin m → Lb.carrier),
      ∀ a : Spacetime, T.poincare.onLabels (T.poincare.pureTranslation a) l =
        ∑ j, MvPolynomial.eval (fun i => (a i : ℂ)) (c j) • e j := by
  obtain ⟨V, h1, h2⟩ := hV
  obtain ⟨W, hW⟩ := cover V h1 h2
  exact act_poly (rt_act hT) (mels_sep hf) (mels_gen hT) hW (weight hT hf hW) l

end Labels

end OMA.YMLabels

namespace OMA.YMSupport

section Vev
variable {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)

lemma move_left (hT : T.Axioms) (l : L.carrier) (f : YangMills.TestFunction) (φ ψ : T.fields.domain) :
    inner ℂ φ.1 (T.fields.field l f ψ).1 =
      inner ℂ (T.fields.field (T.adjointLabel l) (conjugateTest f) φ).1 ψ.1 := by
  rw [← inner_conj_symm, hT.w1.adjoint l f ψ φ, inner_conj_symm]

/-- A matrix element of a product of fields is a tempered distribution in each test. -/
lemma slot_clm (hT : T.Axioms) (n : ℕ) : ∀ (l : Fin n → L.carrier) (φ : T.fields.domain)
    (f : Fin n → YangMills.TestFunction) (i : Fin n), ∃ u : YangMills.TestFunction →L[ℂ] ℂ, ∀ x,
      inner ℂ φ.1 (T.fields.vector (List.ofFn fun j => (l j, Function.update f i x j))).1 = u x := by
  induction n with
  | zero => exact fun _ _ _ i => i.elim0
  | succ n ih =>
    intro l φ f i
    refine Fin.cases ?_ (fun i => ?_) i
    · let ψ := T.fields.vector (List.ofFn fun j : Fin n => (l j.succ, f j.succ))
      refine ⟨⟨{ toFun := fun x => inner ℂ φ.1 (T.fields.field (l 0) x ψ).1
                 map_add' := fun x y => by
                  rw [map_add, LinearMap.add_apply, Submodule.coe_add, inner_add_right]
                 map_smul' := fun c x => by
                  rw [map_smul, LinearMap.smul_apply, Submodule.coe_smul, inner_smul_right]
                  rfl },
        continuous_const.inner (hT.w1.domain.tempered (l 0) ψ)⟩, fun x => ?_⟩
      rw [List.ofFn_succ]
      simp only [Function.update_self, ne_eq, Fin.succ_ne_zero, not_false_eq_true,
        Function.update_of_ne]
      rfl
    · obtain ⟨u, hu⟩ := ih (fun j => l j.succ)
        (T.fields.field (T.adjointLabel (l 0)) (conjugateTest (f 0)) φ) (fun j => f j.succ) i
      refine ⟨u, fun x => ?_⟩
      rw [← hu x, List.ofFn_succ, Function.update_of_ne (Fin.succ_ne_zero i).symm]
      have h1 : (fun j : Fin n => (l j.succ, Function.update f i.succ x j.succ)) =
          fun j => (l j.succ, Function.update (fun j => f j.succ) i x j) := by
        funext j
        congr 1
        by_cases h : j = i
        · subst h; simp
        · rw [Function.update_of_ne h, Function.update_of_ne fun h' => h (Fin.succ_injective _ h')]
      rw [h1]
      exact move_left T hT _ _ _ _

/-- The vacuum expectation value as a multilinear form in the tests. -/
def form (hT : T.Axioms) {n : ℕ} (l : Fin n → L.carrier) :
    MultilinearMap ℂ (fun _ : Fin n => YangMills.TestFunction) ℂ where
  toFun f := T.fields.vacuumExpectation l f
  map_update_add' {inst} f i x y := by
    obtain rfl := Subsingleton.elim inst (instDecidableEqFin n)
    obtain ⟨u, hu⟩ := slot_clm T hT n l T.fields.vacuum f i
    unfold FieldSystem.vacuumExpectation
    rw [hu, hu, hu, map_add]
  map_update_smul' {inst} f i c x := by
    obtain rfl := Subsingleton.elim inst (instDecidableEqFin n)
    obtain ⟨u, hu⟩ := slot_clm T hT n l T.fields.vacuum f i
    unfold FieldSystem.vacuumExpectation
    rw [hu, hu, map_smul]

end Vev

section Support
open scoped FourierTransform RealInnerProductSpace

/-- Evaluation of a complex polynomial at a point of spacetime. -/
abbrev ev (a : Spacetime) (c : MvPolynomial Axis ℂ) : ℂ := MvPolynomial.eval (fun i => (a i : ℂ)) c

abbrev sh (x : Spacetime) : YangMills.TestFunction →L[ℂ] YangMills.TestFunction :=
  SchwartzMap.compSubConstCLM ℂ x

lemma plane_fourier (h : YangMills.TestFunction) (p : Spacetime) :
    ∫ a, h a * Complex.exp ((inner ℝ p a : ℝ) * Complex.I) = 𝓕 h ((-(2 * Real.pi)⁻¹) • p) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]
  congr 3
  rw [inner_smul_right, real_inner_comm]
  push_cast
  field_simp

/-- Multiplication by a polynomial keeps the zeros of the Fourier transform on an open set. -/
lemma poly_test (h : YangMills.TestFunction) {U : Set Spacetime} (hU : IsOpen U)
    (h0 : ∀ w ∈ U, 𝓕 h w = 0) (c : MvPolynomial Axis ℂ) :
    ∃ k : YangMills.TestFunction, (∀ a, k a = h a * ev a c) ∧ ∀ w ∈ U, 𝓕 k w = 0 := by
  induction c using MvPolynomial.induction_on with
  | C z =>
    refine ⟨z • h, fun a => ?_, fun w hw => ?_⟩
    · simp [ev, mul_comm]
    · rw [FourierTransform.fourier_smul, SchwartzMap.smul_apply, h0 w hw, smul_zero]
  | add p q hp hq =>
    obtain ⟨k, hk, hk0⟩ := hp
    obtain ⟨m, hm, hm0⟩ := hq
    refine ⟨k + m, fun a => ?_, fun w hw => ?_⟩
    · rw [SchwartzMap.add_apply, hk, hm]
      simp only [ev, map_add]
      ring
    · rw [FourierTransform.fourier_add, SchwartzMap.add_apply, hk0 w hw, hm0 w hw, add_zero]
  | mul_X p i hp =>
    obtain ⟨k, hk, hk0⟩ := hp
    let m : Spacetime := EuclideanSpace.single i 1
    have ht : (fun a : Spacetime => inner ℝ a m).HasTemperateGrowth :=
      ((innerSL ℝ).flip m).hasTemperateGrowth
    refine ⟨SchwartzMap.smulLeftCLM ℂ (fun a : Spacetime => inner ℝ a m) k, fun a => ?_, fun w hw => ?_⟩
    · rw [SchwartzMap.smulLeftCLM_apply_apply ht, hk]
      have : inner ℝ a m = a i := by simp [m, EuclideanSpace.inner_single_right]
      rw [this, Complex.real_smul]
      simp only [ev, map_mul, MvPolynomial.eval_X]
      ring
    · have h1 := congrArg (fun F : YangMills.TestFunction => F w) (SchwartzMap.lineDerivOp_fourier_eq k m)
      have h2 : (LineDeriv.lineDerivOp m (𝓕 k)) w = 0 := by
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
        have h3 : (⇑(𝓕 k : YangMills.TestFunction)) =ᶠ[𝓝 w] fun _ => (0 : ℂ) := by
          filter_upwards [hU.mem_nhds hw] with y hy using hk0 y hy
        rw [h3.fderiv_eq]
        simp
      rw [h2, FourierTransform.fourier_smul, SchwartzMap.smul_apply, smul_eq_mul] at h1
      have h4 : (-(2 * Real.pi * Complex.I) : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero]
      exact (mul_eq_zero.1 h1.symm).resolve_left h4

variable {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)

lemma diag_cone (hT : T.Axioms) (χ : H.carrier) :
    ∀ᵐ p ∂(T.energyMomentum.diagonal χ), p ∈ forwardCone := by
  have hc : MeasurableSet forwardCone := by
    refine (isClosed_le ?_ ?_).measurableSet
    · unfold spatial; fun_prop
    · unfold time; fun_prop
  have h1 := T.energyMomentum.diagonalIdentity hc.compl χ
  rw [hT.w0.positiveEnergy] at h1
  simp only [ContinuousLinearMap.zero_apply, inner_zero_right] at h1
  have h2 : (T.energyMomentum.diagonal χ).real forwardConeᶜ = 0 := by exact_mod_cast h1
  rw [ae_iff]
  exact (measureReal_eq_zero_iff).1 h2

lemma mat_int (k : YangMills.TestFunction) (φ ψ : H.carrier) :
    Integrable fun a => k a * inner ℂ φ (T.translations.operator a ψ) := by
  refine (k.integrable.norm.mul_const (‖φ‖ * ‖ψ‖)).mono'
    (k.continuous.mul (continuous_const.inner (T.translations.stronglyContinuous ψ))).aestronglyMeasurable
    (Eventually.of_forall fun a => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _)
  rw [T.translations.unitary]

lemma diag_zero (hT : T.Axioms) {k : YangMills.TestFunction}
    (hk : ∀ p ∈ forwardCone, ∫ a, k a * Complex.exp ((inner ℝ p a : ℝ) * Complex.I) = 0)
    (χ : H.carrier) : ∫ a, k a * inner ℂ χ (T.translations.operator a χ) = 0 := by
  have h1 : ∀ a, k a * inner ℂ χ (T.translations.operator a χ) =
      ∫ p, k a * Complex.exp ((inner ℝ p a : ℝ) * Complex.I) ∂(T.energyMomentum.diagonal χ) := by
    intro a
    rw [← hT.w0.spectralRepresentation, charFun_apply, integral_const_mul]
  simp_rw [h1]
  rw [integral_integral_swap]
  · refine integral_eq_zero_of_ae ?_
    filter_upwards [diag_cone T hT χ] with p hp using hk p hp
  · refine (k.integrable.norm.mul_prod (integrable_const (1 : ℝ))).mono' ?_
      (Eventually.of_forall fun q => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      have := k.continuous
      fun_prop
    · simp only [Function.uncurry, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, le_refl]

lemma mat_zero (hT : T.Axioms) {k : YangMills.TestFunction}
    (hk : ∀ p ∈ forwardCone, ∫ a, k a * Complex.exp ((inner ℝ p a : ℝ) * Complex.I) = 0)
    (φ ψ : H.carrier) : ∫ a, k a * inner ℂ φ (T.translations.operator a ψ) = 0 := by
  let q : H.carrier → Spacetime → ℂ := fun χ a => k a * inner ℂ χ (T.translations.operator a χ)
  have h1 : ∀ a, k a * inner ℂ φ (T.translations.operator a ψ) =
      (1 / 4 : ℂ) * (q (φ + ψ) a - q (φ - ψ) a - Complex.I * q (φ + Complex.I • ψ) a +
        Complex.I * q (φ - Complex.I • ψ) a) := by
    intro a
    simp only [q, map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hi : ∀ χ, Integrable (q χ) := fun χ => mat_int T k χ χ
  have hz : ∀ χ, ∫ a, q χ a = 0 := fun χ => diag_zero T hT hk χ
  have e1 : Integrable fun a => q (φ + ψ) a - q (φ - ψ) a := (hi _).sub (hi _)
  have e2 : Integrable fun a => q (φ + ψ) a - q (φ - ψ) a - Complex.I * q (φ + Complex.I • ψ) a :=
    e1.sub ((hi _).const_mul _)
  simp_rw [h1]
  rw [integral_const_mul, integral_add e2 ((hi _).const_mul _),
    integral_sub e1 ((hi _).const_mul _), integral_sub (hi _) (hi _),
    integral_const_mul, integral_const_mul, hz, hz, hz, hz]
  simp

end Support

section Words
variable {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)

lemma zero_cone : (0 : Spacetime) ∈ forwardCone := by
  have h : spatial (0 : Spacetime) = 0 := by
    ext i
    simp [spatial]
  change ‖spatial 0‖ ≤ time 0
  rw [h, norm_zero]
  simp [time]

/-- Translations act on every label by polynomials. -/
def PolyLabels : Prop :=
  ∀ l : L.carrier, ∃ (m : ℕ) (c : Fin m → MvPolynomial Axis ℂ) (e : Fin m → L.carrier), ∀ a : Spacetime,
    T.poincare.onLabels (T.poincare.pureTranslation a) l = ∑ j, ev a (c j) • e j

lemma ev_neg (a : Spacetime) (c : MvPolynomial Axis ℂ) :
    ev a (MvPolynomial.bind₁ (fun i => -MvPolynomial.X i) c) = ev (-a) c := by
  induction c using MvPolynomial.induction_on with
  | C z => simp [ev]
  | add p q hp hq => simp only [ev, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp => simp only [ev, map_mul] at hp ⊢; rw [hp]; simp

/-- Translation of a state of the domain. -/
def mv (hT : T.Axioms) (a : Spacetime) (ψ : T.fields.domain) : T.fields.domain :=
  ⟨T.translations.operator a ψ.1, by
    rw [← T.translationCompatibility]; exact hT.w2.domainInvariant _ ψ.2⟩

lemma tests_sh (a : Spacetime) (f : YangMills.TestFunction) :
    T.poincare.onTests (T.poincare.pureTranslation a) f = sh a f := by
  ext y
  rw [T.poincare.pullback, (T.poincare.translationCoordinates a).1,
    (T.poincare.translationCoordinates a).2]
  simp

lemma labels_back (hT : T.Axioms) (a : Spacetime) (l : L.carrier) :
    T.poincare.onLabels (T.poincare.pureTranslation a)
      (T.poincare.onLabels (T.poincare.pureTranslation (-a)) l) = l := by
  rw [← hT.w2.labelComposition, ← T.poincare.translationAdd, add_neg_cancel,
    T.poincare.translationZero, hT.w2.labelIdentity]

/-- A translated field on a translated state. -/
lemma field_mv (hT : T.Axioms) (a : Spacetime) (l : L.carrier) (f : YangMills.TestFunction)
    (ψ : T.fields.domain) :
    T.fields.field l (sh a f) (mv T hT a ψ) =
      mv T hT a (T.fields.field (T.poincare.onLabels (T.poincare.pureTranslation (-a)) l) f ψ) := by
  apply Subtype.ext
  have h := hT.w2.fieldCovariance (T.poincare.pureTranslation a)
    (T.poincare.onLabels (T.poincare.pureTranslation (-a)) l) f ψ
  rw [labels_back T hT, tests_sh] at h
  have e : mv T hT a ψ = ⟨T.poincare.onStates (T.poincare.pureTranslation a) ψ.1,
      hT.w2.domainInvariant _ ψ.2⟩ := by
    apply Subtype.ext
    exact (congrArg (fun A : H.Operator => A ψ.1) (T.translationCompatibility a)).symm
  rw [e, ← h]
  change _ = T.translations.operator a _
  rw [T.translationCompatibility]

lemma mv_sum (hT : T.Axioms) (a : Spacetime) {ι : Type} [Fintype ι] (c : ι → ℂ)
    (ψ : ι → T.fields.domain) : mv T hT a (∑ j, c j • ψ j) = ∑ j, c j • mv T hT a (ψ j) := by
  apply Subtype.ext
  change T.translations.operator a _ = _
  push_cast
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul]; rfl

/-- A translated word is a polynomial combination of translated states. -/
lemma word_shift (hT : T.Axioms) (hP : PolyLabels T) (w : List (L.carrier × YangMills.TestFunction)) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → MvPolynomial Axis ℂ) (ψ : ι → T.fields.domain),
      ∀ a, T.fields.vector (w.map fun b => (b.1, sh a b.2)) = ∑ j, ev a (c j) • mv T hT a (ψ j) := by
  induction w with
  | nil =>
    refine ⟨Unit, inferInstance, fun _ => 1, fun _ => T.fields.vacuum, fun a => ?_⟩
    simp only [Finset.univ_unique, Finset.sum_singleton, ev, map_one, one_smul]
    apply Subtype.ext
    change T.fields.vacuum.1 = T.translations.operator a T.fields.vacuum.1
    rw [← T.translationCompatibility, hT.w2.vacuumInvariant]
  | cons b w ih =>
    obtain ⟨ι, hι, c, ψ, h⟩ := ih
    obtain ⟨m, d, e, he⟩ := hP b.1
    refine ⟨ι × Fin m, inferInstance,
      fun p => c p.1 * MvPolynomial.bind₁ (fun i => -MvPolynomial.X i) (d p.2),
      fun p => T.fields.field (e p.2) b.2 (ψ p.1), fun a => ?_⟩
    change T.fields.field b.1 (sh a b.2) (T.fields.vector (w.map fun b => (b.1, sh a b.2))) = _
    rw [h a, map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, field_mv, he (-a), map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
    have h1 : ∀ i, (T.fields.field (ev (-a) (d i) • e i)) b.2 (ψ j) =
        ev (-a) (d i) • T.fields.field (e i) b.2 (ψ j) := fun i => by
      rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
    simp_rw [h1]
    rw [mv_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 := ev_neg a (d i)
    simp only [ev, map_mul] at h2 ⊢
    rw [h2, mul_smul]

/-- The last factors translated together. -/
lemma tail_shift (hT : T.Axioms) (hP : PolyLabels T) (n : ℕ) : ∀ (l : Fin n → L.carrier)
    (f : Fin n → YangMills.TestFunction) (k : Fin n) (φ : T.fields.domain),
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → MvPolynomial Axis ℂ) (ψ : ι → T.fields.domain)
      (φ' : T.fields.domain), (k.val = 0 → φ' = φ) ∧ ∀ a,
      inner ℂ φ.1 (T.fields.vector (List.ofFn fun i => (l i, if k ≤ i then sh a (f i) else f i))).1 =
        ∑ j, ev a (c j) * inner ℂ φ'.1 (T.translations.operator a (ψ j).1) := by
  induction n with
  | zero => exact fun _ _ k => k.elim0
  | succ n ih =>
    intro l f k φ
    refine Fin.cases ?_ (fun k => ?_) k
    · obtain ⟨ι, hι, c, ψ, h⟩ := word_shift T hT hP (List.ofFn fun i => (l i, f i))
      refine ⟨ι, hι, c, ψ, φ, fun _ => rfl, fun a => ?_⟩
      have h1 : (List.ofFn fun i => (l i, if (0 : Fin (n + 1)) ≤ i then sh a (f i) else f i)) =
          (List.ofFn fun i => (l i, f i)).map fun b => (b.1, sh a b.2) := by
        rw [List.map_ofFn]
        congr 1
      rw [h1, h a]
      push_cast
      rw [inner_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [inner_smul_right]; rfl
    · obtain ⟨ι, hι, c, ψ, φ', _, h⟩ := ih (fun i => l i.succ) (fun i => f i.succ) k
        (T.fields.field (T.adjointLabel (l 0)) (conjugateTest (f 0)) φ)
      refine ⟨ι, hι, c, ψ, φ', fun h0 => absurd h0 (by simp), fun a => ?_⟩
      rw [← h a, List.ofFn_succ]
      have h1 : ¬ (k.succ ≤ (0 : Fin (n + 1))) := by simp [Fin.succ_ne_zero]
      simp only [h1, if_false, Fin.succ_le_succ_iff]
      exact move_left T hT _ _ _ _

/-- **Positive energy as a support condition on the vacuum expectation values.** -/
theorem vev_support (hT : T.Axioms) (hP : PolyLabels T) {n : ℕ} (l : Fin n → L.carrier) (k : Fin n)
    (h : YangMills.TestFunction) {U : Set Spacetime} (hU : IsOpen U)
    (hUc : ∀ p ∈ forwardCone, (k.val = 0 → p = 0) → p ∈ U)
    (h0 : ∀ p ∈ U, ∫ a, h a * Complex.exp ((inner ℝ p a : ℝ) * Complex.I) = 0)
    (f : Fin n → YangMills.TestFunction) :
    ∫ a, h a * T.fields.vacuumExpectation l (fun i => if k ≤ i then sh a (f i) else f i) = 0 := by
  obtain ⟨ι, hι, c, ψ, φ', hφ, hs⟩ := tail_shift T hT hP n l f k T.fields.vacuum
  have hr : (-(2 * Real.pi)⁻¹ : ℝ) ≠ 0 := by simp [Real.pi_ne_zero]
  let U' : Set Spacetime := (fun w => (-(2 * Real.pi)⁻¹ : ℝ)⁻¹ • w) ⁻¹' U
  have hU' : IsOpen U' := hU.preimage (continuous_const_smul _)
  have h1 : ∀ w ∈ U', FourierTransform.fourier h w = 0 := by
    intro w hw
    have h2 := h0 _ hw
    rw [plane_fourier, smul_smul, mul_inv_cancel₀ hr, one_smul] at h2
    exact h2
  choose q hq hq0 using fun j => poly_test h hU' h1 (c j)
  have hq1 : ∀ j, ∀ p ∈ U, ∫ a, q j a * Complex.exp ((inner ℝ p a : ℝ) * Complex.I) = 0 := by
    intro j p hp
    rw [plane_fourier]
    refine hq0 j _ ?_
    change (-(2 * Real.pi)⁻¹ : ℝ)⁻¹ • _ ∈ U
    rwa [smul_smul, inv_mul_cancel₀ hr, one_smul]
  have h3 : ∀ a, h a * T.fields.vacuumExpectation l (fun i => if k ≤ i then sh a (f i) else f i) =
      ∑ j, q j a * inner ℂ φ'.1 (T.translations.operator a (ψ j).1) := by
    intro a
    unfold FieldSystem.vacuumExpectation
    rw [hs a, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hq]; ring
  simp_rw [h3]
  rw [integral_finsetSum _ fun j _ => mat_int T (q j) _ _]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hk : k.val = 0
  · have h4 : ∀ a, inner ℂ φ'.1 (T.translations.operator a (ψ j).1) =
        inner ℂ T.fields.vacuum.1 (ψ j).1 := by
      intro a
      have h5 : T.translations.operator a T.fields.vacuum.1 = T.fields.vacuum.1 := by
        rw [← T.translationCompatibility, hT.w2.vacuumInvariant]
      rw [hφ hk]
      conv_lhs => rw [← h5]
      exact (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) (T.translations.operator a)).1
        (T.translations.unitary a) _ _
    simp_rw [h4]
    rw [integral_mul_const]
    have h6 := hq1 j 0 (hUc 0 zero_cone fun _ => rfl)
    simp only [inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h6
    rw [h6, zero_mul]
  · exact mat_zero T hT (fun p hp => hq1 j p (hUc p hp fun h => absurd h hk)) _ _

end Words

end OMA.YMSupport

namespace OMA.YMDense

section Translate
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma split_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a + b) ^ k ≤ (1 + b) ^ k * (a ^ k + 1) := by
  have h1 : a + b ≤ (1 + b) * max a 1 := by
    have h2 := le_max_left a 1
    have h3 := le_max_right a 1
    nlinarith
  refine (pow_le_pow_left₀ (by positivity) h1 k).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases max_choice a 1 with h | h
  · rw [h]; linarith
  · rw [h, one_pow]; linarith [pow_nonneg ha k]

/-- Decay of a derivative at a nearby point. -/
lemma near_decay (F : 𝓢(E, ℂ)) (k m : ℕ) {x y : E} {c : ℝ} (hc : 0 ≤ c) (h : ‖x‖ ≤ ‖y‖ + c) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ m F y‖ ≤
      (1 + c) ^ k * (SchwartzMap.seminorm ℂ k m F + SchwartzMap.seminorm ℂ 0 m F) := by
  have h1 := SchwartzMap.le_seminorm ℂ k m F y
  have h2 := SchwartzMap.le_seminorm ℂ 0 m F y
  rw [pow_zero, one_mul] at h2
  have h3 : ‖x‖ ^ k ≤ (1 + c) ^ k * (‖y‖ ^ k + 1) :=
    (pow_le_pow_left₀ (norm_nonneg x) h k).trans (split_pow (norm_nonneg y) hc k)
  calc _ ≤ ((1 + c) ^ k * (‖y‖ ^ k + 1)) * ‖iteratedFDeriv ℝ m F y‖ :=
        mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
    _ = (1 + c) ^ k * (‖y‖ ^ k * ‖iteratedFDeriv ℝ m F y‖ + ‖iteratedFDeriv ℝ m F y‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)

lemma tr_iter (F : 𝓢(E, ℂ)) (m : ℕ) (v x : E) :
    iteratedFDeriv ℝ m (⇑(SchwartzMap.compSubConstCLM ℂ v F)) x = iteratedFDeriv ℝ m F (x - v) := by
  have h : (⇑(SchwartzMap.compSubConstCLM ℂ v F) : E → ℂ) = fun x => F (x - v) := rfl
  rw [h, iteratedFDeriv_comp_sub]

/-- Translation costs a power of the distance. -/
lemma tr_semi (F : 𝓢(E, ℂ)) (k m : ℕ) (v : E) :
    SchwartzMap.seminorm ℂ k m (SchwartzMap.compSubConstCLM ℂ v F) ≤
      (1 + ‖v‖) ^ k * (SchwartzMap.seminorm ℂ k m F + SchwartzMap.seminorm ℂ 0 m F) := by
  refine SchwartzMap.seminorm_le_bound ℂ k m _ (by positivity) fun x => ?_
  rw [tr_iter]
  refine near_decay F k m (norm_nonneg v) ?_
  have := norm_add_le (x - v) v
  rwa [sub_add_cancel] at this

lemma tr_small (F : 𝓢(E, ℂ)) (k m : ℕ) (v : E) :
    SchwartzMap.seminorm ℂ k m (SchwartzMap.compSubConstCLM ℂ v F - F) ≤
      (1 + ‖v‖) ^ k * (SchwartzMap.seminorm ℂ k (m + 1) F + SchwartzMap.seminorm ℂ 0 (m + 1) F) *
        ‖v‖ := by
  refine SchwartzMap.seminorm_le_bound ℂ k m _ (by positivity) fun x => ?_
  have h6 : iteratedFDeriv ℝ m (⇑(SchwartzMap.compSubConstCLM ℂ v F - F)) x =
      iteratedFDeriv ℝ m F (x - v) - iteratedFDeriv ℝ m F x := by
    have h7 : (⇑(SchwartzMap.compSubConstCLM ℂ v F - F) : E → ℂ) =
        ⇑(SchwartzMap.compSubConstCLM ℂ v F) - ⇑F := rfl
    rw [h7, iteratedFDeriv_sub_apply ((SchwartzMap.compSubConstCLM ℂ v F).smooth m).contDiffAt
      (F.smooth m).contDiffAt, tr_iter]
  rw [h6]
  have hd : Differentiable ℝ (iteratedFDeriv ℝ m F) :=
    (F.smooth ⊤).differentiable_iteratedFDeriv (by exact_mod_cast ENat.coe_lt_top m)
  by_cases hx : ‖x‖ ^ k = 0
  · rw [hx, zero_mul]; positivity
  have hx0 : 0 < ‖x‖ ^ k := lt_of_le_of_ne (by positivity) (Ne.symm hx)
  set D := (1 + ‖v‖) ^ k * (SchwartzMap.seminorm ℂ k (m + 1) F + SchwartzMap.seminorm ℂ 0 (m + 1) F)
  have h1 := (convex_segment x (x - v)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := iteratedFDeriv ℝ m F) (C := D / ‖x‖ ^ k) (fun y _ => hd y) (fun y hy => by
      rw [norm_fderiv_iteratedFDeriv, le_div_iff₀ hx0, mul_comm]
      refine near_decay F k (m + 1) (norm_nonneg v) ?_
      have h2 : ‖x - y‖ ≤ ‖v‖ := by
        have h3 := norm_sub_le_of_mem_segment hy
        rw [sub_sub_cancel_left, norm_neg] at h3
        rwa [norm_sub_rev]
      have := norm_add_le (x - y) y
      rw [sub_add_cancel] at this
      linarith) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [sub_sub_cancel_left, norm_neg, div_mul_eq_mul_div, le_div_iff₀ hx0, mul_comm] at h1
  exact h1

lemma tr_cont (F : 𝓢(E, ℂ)) : Continuous fun v : E => SchwartzMap.compSubConstCLM ℂ v F := by
  refine continuous_iff_continuousAt.2 fun b => ?_
  refine ((schwartz_withSeminorms ℂ E ℂ).tendsto_nhds _ _).2 fun ⟨k, m⟩ ε hε => ?_
  let G := SchwartzMap.compSubConstCLM ℂ b F
  have h1 : Tendsto (fun a : E => (1 + ‖a - b‖) ^ k *
      (SchwartzMap.seminorm ℂ k (m + 1) G + SchwartzMap.seminorm ℂ 0 (m + 1) G) * ‖a - b‖)
      (𝓝 b) (𝓝 0) := by
    have : Continuous fun a : E => (1 + ‖a - b‖) ^ k *
      (SchwartzMap.seminorm ℂ k (m + 1) G + SchwartzMap.seminorm ℂ 0 (m + 1) G) * ‖a - b‖ := by
      fun_prop
    simpa using this.tendsto b
  filter_upwards [h1.eventually (gt_mem_nhds hε)] with a ha
  refine lt_of_le_of_lt ?_ ha
  have h2 : SchwartzMap.compSubConstCLM ℂ a F = SchwartzMap.compSubConstCLM ℂ (a - b) G := by
    ext x
    simp only [G, SchwartzMap.compSubConstCLM_apply]
    congr 1
    abel
  change SchwartzMap.seminorm ℂ k m (SchwartzMap.compSubConstCLM ℂ a F - G) ≤ _
  rw [h2]
  exact tr_small G k m (a - b)

/-- A tempered distribution grows at most like a power under translations. -/
lemma dist_growth (Λ : 𝓢(E, ℂ) →L[ℂ] ℂ) : ∃ (K : ℕ) (q : Seminorm ℂ 𝓢(E, ℂ)), Continuous q ∧
    ∀ v F, ‖Λ (SchwartzMap.compSubConstCLM ℂ v F)‖ ≤ (1 + ‖v‖) ^ K * q F := by
  obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ E ℂ)
    ((normSeminorm ℂ ℂ).comp Λ.toLinearMap) (continuous_norm.comp Λ.continuous)
  let q : Seminorm ℂ 𝓢(E, ℂ) := C • ∑ i ∈ s,
    (SchwartzMap.seminorm ℂ i.1 i.2 + SchwartzMap.seminorm ℂ 0 i.2)
  have hq : ∀ F, q F = C * ∑ i ∈ s,
      (SchwartzMap.seminorm ℂ i.1 i.2 F + SchwartzMap.seminorm ℂ 0 i.2 F) := by
    intro F
    have h1 : ∀ r : Finset (ℕ × ℕ), (∑ i ∈ r, (SchwartzMap.seminorm ℂ i.1 i.2 +
        SchwartzMap.seminorm ℂ 0 i.2) : Seminorm ℂ 𝓢(E, ℂ)) F =
        ∑ i ∈ r, (SchwartzMap.seminorm ℂ i.1 i.2 F + SchwartzMap.seminorm ℂ 0 i.2 F) := by
      intro r
      induction r using Finset.induction_on with
      | empty => simp
      | insert i r hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; rfl
    rw [← h1]
    rfl
  refine ⟨s.sup Prod.fst, q, ?_, fun v F => ?_⟩
  · have : (⇑q : 𝓢(E, ℂ) → ℝ) = fun F => C * ∑ i ∈ s,
      (SchwartzMap.seminorm ℂ i.1 i.2 F + SchwartzMap.seminorm ℂ 0 i.2 F) := funext hq
    rw [this]
    refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
    exact ((schwartz_withSeminorms ℂ E ℂ).continuous_seminorm (i.1, i.2)).add
      ((schwartz_withSeminorms ℂ E ℂ).continuous_seminorm (0, i.2))
  · refine (hC _).trans ?_
    rw [hq, ← mul_assoc, mul_comm _ (C : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ C.2
    refine Seminorm.finset_sup_apply_le (by positivity) fun i hi => ?_
    refine (tr_semi F i.1 i.2 v).trans ?_
    refine mul_le_mul (pow_le_pow_right₀ (by linarith [norm_nonneg v]) (Finset.le_sup hi)) ?_
      (by positivity) (by positivity)
    exact Finset.single_le_sum (f := fun i : ℕ × ℕ => SchwartzMap.seminorm ℂ i.1 i.2 F +
      SchwartzMap.seminorm ℂ 0 i.2 F) (fun _ _ => by positivity) hi

end Translate

section Mollify
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma iter_cont (F : 𝓢(E, ℂ)) (m : ℕ) : Continuous (iteratedFDeriv ℝ m F) :=
  (F.smooth ⊤).continuous_iteratedFDeriv (by exact_mod_cast le_top)

lemma iter_diff (F : 𝓢(E, ℂ)) (m : ℕ) : Differentiable ℝ (iteratedFDeriv ℝ m F) :=
  (F.smooth ⊤).differentiable_iteratedFDeriv (by exact_mod_cast ENat.coe_lt_top m)

lemma iter_le (F : 𝓢(E, ℂ)) (m : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ m F x‖ ≤ SchwartzMap.seminorm ℂ 0 m F := by
  simpa using SchwartzMap.le_seminorm ℂ 0 m F x

/-- Bounded continuous functions with values in the `m`-th derivatives. -/
def Jet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) : Type _ :=
  BoundedContinuousFunction E (E [×m]→L[ℝ] ℂ)

instance (m : ℕ) : NormedAddCommGroup (Jet E m) :=
  inferInstanceAs (NormedAddCommGroup (BoundedContinuousFunction E (E [×m]→L[ℝ] ℂ)))

instance (m : ℕ) : NormedSpace ℂ (Jet E m) :=
  inferInstanceAs (NormedSpace ℂ (BoundedContinuousFunction E (E [×m]→L[ℝ] ℂ)))

instance (m : ℕ) : CompleteSpace (Jet E m) :=
  inferInstanceAs (CompleteSpace (BoundedContinuousFunction E (E [×m]→L[ℝ] ℂ)))

/-- Evaluation at a point. -/
def Jet.ev (m : ℕ) (x : E) : Jet E m →L[ℂ] (E [×m]→L[ℝ] ℂ) :=
  BoundedContinuousFunction.evalCLM ℂ x

lemma Jet.ext {m : ℕ} {f g : Jet E m} (h : ∀ x, Jet.ev m x f = Jet.ev m x g) : f = g :=
  BoundedContinuousFunction.ext h

lemma Jet.le {m : ℕ} {f : Jet E m} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖Jet.ev m x f‖ ≤ C) : ‖f‖ ≤ C :=
  (BoundedContinuousFunction.norm_le (f := f) hC).2 h

lemma Jet.ev_le {m : ℕ} (f : Jet E m) (x : E) : ‖Jet.ev m x f‖ ≤ ‖f‖ :=
  BoundedContinuousFunction.norm_coe_le_norm f x

lemma smul_meas {X V : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : X → ℂ} {g : X → V} (hf : Continuous f) (hg : Continuous g) :
    AEStronglyMeasurable (fun x => f x • g x) μ :=
  (hf.smul hg).aestronglyMeasurable

lemma iso_int {X A B : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] (L : A ≃ₗᵢ[ℝ] B) (f : X → A) :
    L (∫ v, f v ∂μ) = ∫ v, L (f v) ∂μ :=
  (L.toContinuousLinearEquiv.integral_comp_comm f).symm

/-- A weighted derivative of a test as a bounded continuous function. -/
def jet (k m : ℕ) : 𝓢(E, ℂ) →ₗ[ℂ] Jet E m where
  toFun F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => ‖x‖ ^ k • iteratedFDeriv ℝ m F x)
    ((continuous_norm.pow k).smul (iter_cont F m)) (SchwartzMap.seminorm ℂ k m F) (fun x => by
      rw [norm_smul, norm_pow, norm_norm]
      exact SchwartzMap.le_seminorm ℂ k m F x)
  map_add' F G := by
    refine Jet.ext fun x => ?_
    change ‖x‖ ^ k • iteratedFDeriv ℝ m (⇑F + ⇑G) x = ‖x‖ ^ k • iteratedFDeriv ℝ m F x +
      ‖x‖ ^ k • iteratedFDeriv ℝ m G x
    rw [iteratedFDeriv_add_apply (F.smooth m).contDiffAt (G.smooth m).contDiffAt, smul_add]
  map_smul' c F := by
    refine Jet.ext fun x => ?_
    change ‖x‖ ^ k • iteratedFDeriv ℝ m (c • ⇑F) x = c • (‖x‖ ^ k • iteratedFDeriv ℝ m F x)
    rw [iteratedFDeriv_const_smul_apply (F.smooth m).contDiffAt, smul_comm]

lemma jet_apply (k m : ℕ) (F : 𝓢(E, ℂ)) (x : E) :
    Jet.ev m x (jet k m F) = ‖x‖ ^ k • iteratedFDeriv ℝ m F x := rfl

lemma jet_le (k m : ℕ) (F : 𝓢(E, ℂ)) : ‖jet k m F‖ ≤ SchwartzMap.seminorm ℂ k m F :=
  Jet.le (apply_nonneg _ _) fun x => by
    rw [jet_apply, norm_smul, norm_pow, norm_norm]
    exact SchwartzMap.le_seminorm ℂ k m F x

lemma le_jet (k m : ℕ) (F : 𝓢(E, ℂ)) : SchwartzMap.seminorm ℂ k m F ≤ ‖jet k m F‖ :=
  SchwartzMap.seminorm_le_bound ℂ k m F (norm_nonneg _) fun x => by
    have := Jet.ev_le (jet k m F) x
    rwa [jet_apply, norm_smul, norm_pow, norm_norm] at this

lemma jet_cont (k m : ℕ) (F : 𝓢(E, ℂ)) :
    Continuous fun v : E => jet k m (SchwartzMap.compSubConstCLM ℂ v F) := by
  refine continuous_iff_continuousAt.2 fun b => ?_
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h1 : Continuous fun v : E => SchwartzMap.seminorm ℂ k m
      (SchwartzMap.compSubConstCLM ℂ v F - SchwartzMap.compSubConstCLM ℂ b F) :=
    ((schwartz_withSeminorms ℂ E ℂ).continuous_seminorm (k, m)).comp
      ((tr_cont F).sub continuous_const)
  have h2 := h1.tendsto b
  simp only [sub_self, map_zero] at h2
  refine squeeze_zero (fun _ => norm_nonneg _) (fun v => ?_) h2
  rw [← map_sub]
  exact jet_le k m _

variable [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [SecondCountableTopology E]
  [(volume : Measure E).IsAddHaarMeasure]

lemma conv_int (f g : 𝓢(E, ℂ)) (m : ℕ) (x : E) :
    Integrable fun v => f v • iteratedFDeriv ℝ m g (x - v) := by
  refine (f.integrable.norm.mul_const (SchwartzMap.seminorm ℂ 0 m g)).mono'
    (f.continuous.smul ((iter_cont g m).comp
      (continuous_const.sub continuous_id))).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (iter_le g m _) (norm_nonneg _)

/-- The derivatives of a convolution fall on the second factor. -/
lemma conv_deriv (f g : 𝓢(E, ℂ)) (m : ℕ) :
    iteratedFDeriv ℝ m (fun x => ∫ v, f v * g (x - v)) =
      fun x => ∫ v, f v • iteratedFDeriv ℝ m g (x - v) := by
  induction m with
  | zero =>
    funext x
    rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    let L := (continuousMultilinearCurryFin0 ℝ E ℂ).symm
    change L _ = ∫ v, f v • L (g (x - v))
    refine (iso_int L fun v => f v * g (x - v)).trans (integral_congr_ae (Eventually.of_forall fun v => ?_))
    ext w
    rfl
  | succ m ih =>
    funext x
    have hd : HasFDerivAt (fun x => ∫ v, f v • iteratedFDeriv ℝ m g (x - v))
        (∫ v, f v • fderiv ℝ (iteratedFDeriv ℝ m g) (x - v)) x := by
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (s := univ)
        (F' := fun x v => f v • fderiv ℝ (iteratedFDeriv ℝ m g) (x - v))
        (bound := fun v => ‖f v‖ * SchwartzMap.seminorm ℂ 0 (m + 1) g) univ_mem
        (Eventually.of_forall fun y => (conv_int f g m y).aestronglyMeasurable) (conv_int f g m x)
        ?_ (Eventually.of_forall fun v y _ => ?_) (f.integrable.norm.mul_const _)
        (Eventually.of_forall fun v y _ => ?_)
      · have h1 : Continuous (fderiv ℝ (iteratedFDeriv ℝ m g)) := by
          rw [fderiv_iteratedFDeriv]
          exact (LinearIsometryEquiv.continuous _).comp (iter_cont g (m + 1))
        exact smul_meas f.continuous (h1.comp (continuous_const.sub continuous_id))
      · rw [norm_smul, norm_fderiv_iteratedFDeriv]
        exact mul_le_mul_of_nonneg_left (iter_le g (m + 1) _) (norm_nonneg _)
      · have h1 := (iter_diff g m (y - v)).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const v)
        exact h1.const_smul (f v)
    rw [iteratedFDeriv_succ_eq_comp_left, ih, Function.comp_apply, hd.fderiv]
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) ℂ).symm
    change L _ = ∫ v, f v • L (fderiv ℝ (iteratedFDeriv ℝ m g) (x - v))
    refine (iso_int L fun v => f v • fderiv ℝ (iteratedFDeriv ℝ m g) (x - v)).trans
      (integral_congr_ae (Eventually.of_forall fun v => ?_))
    ext w
    rfl

lemma conv_symm (f g : 𝓢(E, ℂ)) (m : ℕ) (x : E) :
    ∫ v, f v • iteratedFDeriv ℝ m g (x - v) = ∫ v, g v • iteratedFDeriv ℝ m f (x - v) := by
  have h : (fun x => ∫ v, f v * g (x - v)) = fun x => ∫ v, g v * f (x - v) := by
    funext x
    rw [← integral_sub_left_eq_self (fun v => f v * g (x - v)) volume x]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only
    rw [sub_sub_cancel, mul_comm]
  have h1 := congrFun (conv_deriv f g m) x
  rw [h, conv_deriv g f m] at h1
  exact h1.symm

lemma poly_int (f : 𝓢(E, ℂ)) (K : ℕ) : Integrable fun v => ‖f v‖ * (1 + ‖v‖) ^ K := by
  have h1 := (f.integrable.norm.const_mul ((1 + 1) ^ K)).add
    ((f.integrable_pow_mul volume K).const_mul ((1 + 1) ^ K))
  have hf := f.continuous
  refine h1.mono' (by fun_prop : Continuous fun v => ‖f v‖ * (1 + ‖v‖) ^ K).aestronglyMeasurable
    (Eventually.of_forall fun a => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h2 := split_pow (norm_nonneg a) zero_le_one K
  rw [add_comm ‖a‖ 1] at h2
  have h4 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (f a))
  simp only [Pi.add_apply]
  linarith

lemma jet_int (F φ : 𝓢(E, ℂ)) (k m : ℕ) :
    Integrable fun v => F v • jet k m (SchwartzMap.compSubConstCLM ℂ v φ) := by
  refine ((poly_int F k).mul_const (SchwartzMap.seminorm ℂ k m φ +
    SchwartzMap.seminorm ℂ 0 m φ)).mono'
    (F.continuous.smul (jet_cont k m φ)).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
  rw [norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((jet_le k m _).trans (tr_semi φ k m v)) (norm_nonneg _)

/-- Averaging the translates of a narrow bump with weight `F` gives nearly `F`. -/
lemma jet_near (F φ : 𝓢(E, ℂ)) (k m : ℕ) {η : ℝ} (hη : 0 ≤ η) (h1 : ∫ v, φ v = 1)
    (h2 : ∫ v, ‖φ v‖ = 1) (h3 : ∀ v, φ v ≠ 0 →
      SchwartzMap.seminorm ℂ k m (SchwartzMap.compSubConstCLM ℂ v F - F) ≤ η) :
    ‖(∫ v, F v • jet k m (SchwartzMap.compSubConstCLM ℂ v φ)) - jet k m F‖ ≤ η := by
  refine Jet.le hη fun x => ?_
  have e1 : Jet.ev m x (∫ v, F v • jet k m (SchwartzMap.compSubConstCLM ℂ v φ)) =
      ‖x‖ ^ k • ∫ v, φ v • iteratedFDeriv ℝ m F (x - v) := by
    have h4 := (Jet.ev m x).integral_comp_comm (jet_int F φ k m)
    refine h4.symm.trans ?_
    rw [← conv_symm F φ m x, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    change F v • (‖x‖ ^ k • iteratedFDeriv ℝ m (⇑(SchwartzMap.compSubConstCLM ℂ v φ)) x) = _
    rw [tr_iter, smul_comm]
  have e2 : iteratedFDeriv ℝ m F x = ∫ v, φ v • iteratedFDeriv ℝ m F x := by
    rw [integral_smul_const, h1, one_smul]
  rw [map_sub, e1, jet_apply]
  refine (congrArg norm (smul_sub (‖x‖ ^ k) (∫ v, φ v • iteratedFDeriv ℝ m F (x - v))
    (iteratedFDeriv ℝ m F x)).symm).trans_le ?_
  conv_lhs => rw [e2]
  rw [← integral_sub (conv_int φ F m x) (φ.integrable.smul_const _), ← integral_smul]
  have h5 : η = ∫ v, ‖φ v‖ * η := by rw [integral_mul_const, h2, one_mul]
  rw [h5]
  refine norm_integral_le_of_norm_le (φ.integrable.norm.mul_const η)
    (Eventually.of_forall fun v => ?_)
  by_cases hv : φ v = 0
  · simp [hv]
  rw [← smul_sub, smul_comm, norm_smul]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (h3 v hv)) (norm_nonneg _)
  have h6 := SchwartzMap.le_seminorm ℂ k m (SchwartzMap.compSubConstCLM ℂ v F - F) x
  have h7 : iteratedFDeriv ℝ m (⇑(SchwartzMap.compSubConstCLM ℂ v F - F)) x =
      iteratedFDeriv ℝ m F (x - v) - iteratedFDeriv ℝ m F x := by
    have h8 : (⇑(SchwartzMap.compSubConstCLM ℂ v F - F) : E → ℂ) =
        ⇑(SchwartzMap.compSubConstCLM ℂ v F) - ⇑F := rfl
    rw [h8, iteratedFDeriv_sub_apply ((SchwartzMap.compSubConstCLM ℂ v F).smooth m).contDiffAt
      (F.smooth m).contDiffAt, tr_iter]
  rw [h7] at h6
  rwa [norm_smul, norm_pow, norm_norm]

/-- A space of tests with arbitrarily narrow bumps and all their translates is dense. -/
theorem mollify (D : Submodule ℂ 𝓢(E, ℂ)) (hD : ∀ δ > 0, ∃ φ : 𝓢(E, ℂ), ∫ v, φ v = 1 ∧
    ∫ v, ‖φ v‖ = 1 ∧ (∀ v, φ v ≠ 0 → ‖v‖ < δ) ∧ ∀ v, SchwartzMap.compSubConstCLM ℂ v φ ∈ D) :
    Dense (D : Set 𝓢(E, ℂ)) := by
  intro F
  refine mem_closure_iff_nhds.2 fun U hU => ?_
  obtain ⟨s, r, hr, hs⟩ := ((schwartz_withSeminorms ℂ E ℂ).mem_nhds_iff F U).1 hU
  have h1 : ∀ᶠ v in 𝓝 (0 : E), ∀ i ∈ s,
      SchwartzMap.seminorm ℂ i.1 i.2 (SchwartzMap.compSubConstCLM ℂ v F - F) < r / 4 := by
    refine (Finset.eventually_all s).2 fun i _ => ?_
    have h2 : Continuous fun v : E => SchwartzMap.seminorm ℂ i.1 i.2
        (SchwartzMap.compSubConstCLM ℂ v F - F) :=
      ((schwartz_withSeminorms ℂ E ℂ).continuous_seminorm i).comp
        ((tr_cont F).sub continuous_const)
    have h3 := h2.tendsto 0
    rw [SchwartzMap.compSubConstCLM_zero] at h3
    simp only [ContinuousLinearMap.id_apply, sub_self, map_zero] at h3
    exact h3.eventually (gt_mem_nhds (by positivity))
  obtain ⟨δ, hδ, hδ1⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨φ, hφ1, hφ2, hφ3, hφ4⟩ := hD δ hδ
  let W := ∀ i : s, Jet E i.1.2
  let J : 𝓢(E, ℂ) →ₗ[ℂ] W := LinearMap.pi fun i : s => jet i.1.1 i.1.2
  let K : Submodule ℂ W := (D.map J).topologicalClosure
  have hK : IsClosed (K : Set W) := Submodule.isClosed_topologicalClosure _
  have hi : Integrable fun v => F v • J (SchwartzMap.compSubConstCLM ℂ v φ) :=
    Integrable.of_eval fun i => jet_int F φ i.1.1 i.1.2
  let I : W := ∫ v, F v • J (SchwartzMap.compSubConstCLM ℂ v φ)
  have hI : I ∈ K := by
    have h2 := K.mkQL.integral_comp_comm hi
    have h3 : ∀ v, K.mkQL (F v • J (SchwartzMap.compSubConstCLM ℂ v φ)) = 0 := fun v =>
      (Submodule.Quotient.mk_eq_zero K).2 (K.smul_mem _ (Submodule.le_topologicalClosure _
        (Submodule.mem_map_of_mem (hφ4 v))))
    simp only [h3, integral_zero] at h2
    exact (Submodule.Quotient.mk_eq_zero K).1 h2.symm
  obtain ⟨w, hw, hw1⟩ := Metric.mem_closure_iff.1 hI (r / 4) (by positivity)
  obtain ⟨G, hG, rfl⟩ := hw
  refine ⟨G, hs ?_, hG⟩
  rw [Seminorm.mem_ball]
  refine Seminorm.finset_sup_apply_lt hr fun i hi' => ?_
  change SchwartzMap.seminorm ℂ i.1 i.2 (G - F) < r
  refine (le_jet i.1 i.2 _).trans_lt ?_
  have h4 : ‖I ⟨i, hi'⟩ - jet i.1 i.2 F‖ ≤ r / 4 := by
    have h5 : I ⟨i, hi'⟩ = ∫ v, F v • jet i.1 i.2 (SchwartzMap.compSubConstCLM ℂ v φ) :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun i : s =>
        Jet E i.1.2) ⟨i, hi'⟩).integral_comp_comm hi).symm
    rw [h5]
    refine jet_near F φ i.1 i.2 (by positivity) hφ1 hφ2 fun v hv => (hδ1 ?_ i hi').le
    rw [dist_zero_right]
    exact hφ3 v hv
  have h6 : ‖I ⟨i, hi'⟩ - jet i.1 i.2 G‖ < r / 4 := by
    rw [dist_eq_norm] at hw1
    exact (norm_le_pi_norm (I - J G) ⟨i, hi'⟩).trans_lt hw1
  have h7 : jet i.1 i.2 (G - F) = (I ⟨i, hi'⟩ - jet i.1 i.2 F) - (I ⟨i, hi'⟩ - jet i.1 i.2 G) := by
    rw [map_sub]; abel
  rw [h7]
  exact (norm_sub_le _ _).trans_lt (by linarith)

end Mollify

section Products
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
    ∫ v, φ v = 1 ∧ ∫ v, ‖φ v‖ = 1 ∧ ∀ v, φ v ≠ 0 → ‖v‖ < δ := by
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
  refine ⟨(c : ℂ) • ψ, c, f, fun x => rfl, ?_, ?_, fun v hv => ?_⟩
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

theorem products_dense (n : ℕ) : Dense (Submodule.span ℂ {F : 𝓢(Points n, ℂ) |
    ∃ f : Fin n → YangMills.TestFunction, ∀ x, F x = Hierarchy.tensorTest f x} :
      Set 𝓢(Points n, ℂ)) := by
  refine mollify _ fun δ hδ => ?_
  obtain ⟨φ, c, f, h1, h2, h3, h4⟩ := bump n hδ
  refine ⟨φ, h2, h3, h4, fun v => ?_⟩
  by_cases hc : c = 0
  · exfalso
    have : ∀ x, φ x = 0 := fun x => by rw [h1, hc, zero_mul]
    simp [this] at h2
  have h5 : c⁻¹ • SchwartzMap.compSubConstCLM ℂ v φ ∈ {F : 𝓢(Points n, ℂ) |
      ∃ f : Fin n → YangMills.TestFunction, ∀ x, F x = Hierarchy.tensorTest f x} := by
    refine ⟨fun i => SchwartzMap.compSubConstCLM ℂ (v.ofLp i) (f i), fun x => ?_⟩
    rw [← tensor_tr, SchwartzMap.smul_apply, SchwartzMap.compSubConstCLM_apply, h1, smul_eq_mul,
      inv_mul_cancel_left₀ hc]
  have h6 := Submodule.smul_mem _ c (Submodule.subset_span (R := ℂ) h5)
  rwa [smul_inv_smul₀ hc] at h6

end Products

end OMA.YMDense

namespace OMA.YMKernel

section Translate
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma split_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a + b) ^ k ≤ (1 + b) ^ k * (a ^ k + 1) := by
  have h1 : a + b ≤ (1 + b) * max a 1 := by
    have h2 := le_max_left a 1
    have h3 := le_max_right a 1
    nlinarith
  refine (pow_le_pow_left₀ (by positivity) h1 k).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases max_choice a 1 with h | h
  · rw [h]; linarith
  · rw [h, one_pow]; linarith [pow_nonneg ha k]

/-- Decay of a derivative at a nearby point. -/
lemma near_decay (F : 𝓢(E, ℂ)) (k m : ℕ) {x y : E} {c : ℝ} (hc : 0 ≤ c) (h : ‖x‖ ≤ ‖y‖ + c) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ m F y‖ ≤
      (1 + c) ^ k * (SchwartzMap.seminorm ℂ k m F + SchwartzMap.seminorm ℂ 0 m F) := by
  have h1 := SchwartzMap.le_seminorm ℂ k m F y
  have h2 := SchwartzMap.le_seminorm ℂ 0 m F y
  rw [pow_zero, one_mul] at h2
  have h3 : ‖x‖ ^ k ≤ (1 + c) ^ k * (‖y‖ ^ k + 1) :=
    (pow_le_pow_left₀ (norm_nonneg x) h k).trans (split_pow (norm_nonneg y) hc k)
  calc _ ≤ ((1 + c) ^ k * (‖y‖ ^ k + 1)) * ‖iteratedFDeriv ℝ m F y‖ :=
        mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
    _ = (1 + c) ^ k * (‖y‖ ^ k * ‖iteratedFDeriv ℝ m F y‖ + ‖iteratedFDeriv ℝ m F y‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)

lemma tr_iter (F : 𝓢(E, ℂ)) (m : ℕ) (v x : E) :
    iteratedFDeriv ℝ m (⇑(SchwartzMap.compSubConstCLM ℂ v F)) x = iteratedFDeriv ℝ m F (x - v) := by
  have h : (⇑(SchwartzMap.compSubConstCLM ℂ v F) : E → ℂ) = fun x => F (x - v) := rfl
  rw [h, iteratedFDeriv_comp_sub]

/-- Translation costs a power of the distance. -/
lemma tr_semi (F : 𝓢(E, ℂ)) (k m : ℕ) (v : E) :
    SchwartzMap.seminorm ℂ k m (SchwartzMap.compSubConstCLM ℂ v F) ≤
      (1 + ‖v‖) ^ k * (SchwartzMap.seminorm ℂ k m F + SchwartzMap.seminorm ℂ 0 m F) := by
  refine SchwartzMap.seminorm_le_bound ℂ k m _ (by positivity) fun x => ?_
  rw [tr_iter]
  refine near_decay F k m (norm_nonneg v) ?_
  have := norm_add_le (x - v) v
  rwa [sub_add_cancel] at this

lemma tr_small (F : 𝓢(E, ℂ)) (k m : ℕ) (v : E) :
    SchwartzMap.seminorm ℂ k m (SchwartzMap.compSubConstCLM ℂ v F - F) ≤
      (1 + ‖v‖) ^ k * (SchwartzMap.seminorm ℂ k (m + 1) F + SchwartzMap.seminorm ℂ 0 (m + 1) F) *
        ‖v‖ := by
  refine SchwartzMap.seminorm_le_bound ℂ k m _ (by positivity) fun x => ?_
  have h6 : iteratedFDeriv ℝ m (⇑(SchwartzMap.compSubConstCLM ℂ v F - F)) x =
      iteratedFDeriv ℝ m F (x - v) - iteratedFDeriv ℝ m F x := by
    have h7 : (⇑(SchwartzMap.compSubConstCLM ℂ v F - F) : E → ℂ) =
        ⇑(SchwartzMap.compSubConstCLM ℂ v F) - ⇑F := rfl
    rw [h7, iteratedFDeriv_sub_apply ((SchwartzMap.compSubConstCLM ℂ v F).smooth m).contDiffAt
      (F.smooth m).contDiffAt, tr_iter]
  rw [h6]
  have hd : Differentiable ℝ (iteratedFDeriv ℝ m F) :=
    (F.smooth ⊤).differentiable_iteratedFDeriv (by exact_mod_cast ENat.coe_lt_top m)
  by_cases hx : ‖x‖ ^ k = 0
  · rw [hx, zero_mul]; positivity
  have hx0 : 0 < ‖x‖ ^ k := lt_of_le_of_ne (by positivity) (Ne.symm hx)
  set D := (1 + ‖v‖) ^ k * (SchwartzMap.seminorm ℂ k (m + 1) F + SchwartzMap.seminorm ℂ 0 (m + 1) F)
  have h1 := (convex_segment x (x - v)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := iteratedFDeriv ℝ m F) (C := D / ‖x‖ ^ k) (fun y _ => hd y) (fun y hy => by
      rw [norm_fderiv_iteratedFDeriv, le_div_iff₀ hx0, mul_comm]
      refine near_decay F k (m + 1) (norm_nonneg v) ?_
      have h2 : ‖x - y‖ ≤ ‖v‖ := by
        have h3 := norm_sub_le_of_mem_segment hy
        rw [sub_sub_cancel_left, norm_neg] at h3
        rwa [norm_sub_rev]
      have := norm_add_le (x - y) y
      rw [sub_add_cancel] at this
      linarith) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [sub_sub_cancel_left, norm_neg, div_mul_eq_mul_div, le_div_iff₀ hx0, mul_comm] at h1
  exact h1

lemma tr_cont (F : 𝓢(E, ℂ)) : Continuous fun v : E => SchwartzMap.compSubConstCLM ℂ v F := by
  refine continuous_iff_continuousAt.2 fun b => ?_
  refine ((schwartz_withSeminorms ℂ E ℂ).tendsto_nhds _ _).2 fun ⟨k, m⟩ ε hε => ?_
  let G := SchwartzMap.compSubConstCLM ℂ b F
  have h1 : Tendsto (fun a : E => (1 + ‖a - b‖) ^ k *
      (SchwartzMap.seminorm ℂ k (m + 1) G + SchwartzMap.seminorm ℂ 0 (m + 1) G) * ‖a - b‖)
      (𝓝 b) (𝓝 0) := by
    have : Continuous fun a : E => (1 + ‖a - b‖) ^ k *
      (SchwartzMap.seminorm ℂ k (m + 1) G + SchwartzMap.seminorm ℂ 0 (m + 1) G) * ‖a - b‖ := by
      fun_prop
    simpa using this.tendsto b
  filter_upwards [h1.eventually (gt_mem_nhds hε)] with a ha
  refine lt_of_le_of_lt ?_ ha
  have h2 : SchwartzMap.compSubConstCLM ℂ a F = SchwartzMap.compSubConstCLM ℂ (a - b) G := by
    ext x
    simp only [G, SchwartzMap.compSubConstCLM_apply]
    congr 1
    abel
  change SchwartzMap.seminorm ℂ k m (SchwartzMap.compSubConstCLM ℂ a F - G) ≤ _
  rw [h2]
  exact tr_small G k m (a - b)

/-- A tempered distribution grows at most like a power under translations. -/
lemma dist_growth (Λ : 𝓢(E, ℂ) →L[ℂ] ℂ) : ∃ (K : ℕ) (q : Seminorm ℂ 𝓢(E, ℂ)), Continuous q ∧
    ∀ v F, ‖Λ (SchwartzMap.compSubConstCLM ℂ v F)‖ ≤ (1 + ‖v‖) ^ K * q F := by
  obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ E ℂ)
    ((normSeminorm ℂ ℂ).comp Λ.toLinearMap) (continuous_norm.comp Λ.continuous)
  let q : Seminorm ℂ 𝓢(E, ℂ) := C • ∑ i ∈ s,
    (SchwartzMap.seminorm ℂ i.1 i.2 + SchwartzMap.seminorm ℂ 0 i.2)
  have hq : ∀ F, q F = C * ∑ i ∈ s,
      (SchwartzMap.seminorm ℂ i.1 i.2 F + SchwartzMap.seminorm ℂ 0 i.2 F) := by
    intro F
    have h1 : ∀ r : Finset (ℕ × ℕ), (∑ i ∈ r, (SchwartzMap.seminorm ℂ i.1 i.2 +
        SchwartzMap.seminorm ℂ 0 i.2) : Seminorm ℂ 𝓢(E, ℂ)) F =
        ∑ i ∈ r, (SchwartzMap.seminorm ℂ i.1 i.2 F + SchwartzMap.seminorm ℂ 0 i.2 F) := by
      intro r
      induction r using Finset.induction_on with
      | empty => simp
      | insert i r hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; rfl
    rw [← h1]
    rfl
  refine ⟨s.sup Prod.fst, q, ?_, fun v F => ?_⟩
  · have : (⇑q : 𝓢(E, ℂ) → ℝ) = fun F => C * ∑ i ∈ s,
      (SchwartzMap.seminorm ℂ i.1 i.2 F + SchwartzMap.seminorm ℂ 0 i.2 F) := funext hq
    rw [this]
    refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
    exact ((schwartz_withSeminorms ℂ E ℂ).continuous_seminorm (i.1, i.2)).add
      ((schwartz_withSeminorms ℂ E ℂ).continuous_seminorm (0, i.2))
  · refine (hC _).trans ?_
    rw [hq, ← mul_assoc, mul_comm _ (C : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ C.2
    refine Seminorm.finset_sup_apply_le (by positivity) fun i hi => ?_
    refine (tr_semi F i.1 i.2 v).trans ?_
    refine mul_le_mul (pow_le_pow_right₀ (by linarith [norm_nonneg v]) (Finset.le_sup hi)) ?_
      (by positivity) (by positivity)
    exact Finset.single_le_sum (f := fun i : ℕ × ℕ => SchwartzMap.seminorm ℂ i.1 i.2 F +
      SchwartzMap.seminorm ℂ 0 i.2 F) (fun _ _ => by positivity) hi

end Translate

section Mollify
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma iter_cont (F : 𝓢(E, ℂ)) (m : ℕ) : Continuous (iteratedFDeriv ℝ m F) :=
  (F.smooth ⊤).continuous_iteratedFDeriv (by exact_mod_cast le_top)

lemma iter_diff (F : 𝓢(E, ℂ)) (m : ℕ) : Differentiable ℝ (iteratedFDeriv ℝ m F) :=
  (F.smooth ⊤).differentiable_iteratedFDeriv (by exact_mod_cast ENat.coe_lt_top m)

lemma iter_le (F : 𝓢(E, ℂ)) (m : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ m F x‖ ≤ SchwartzMap.seminorm ℂ 0 m F := by
  simpa using SchwartzMap.le_seminorm ℂ 0 m F x

/-- Bounded continuous functions with values in the `m`-th derivatives. -/
def Jet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) : Type _ :=
  BoundedContinuousFunction E (E [×m]→L[ℝ] ℂ)

instance (m : ℕ) : NormedAddCommGroup (Jet E m) :=
  inferInstanceAs (NormedAddCommGroup (BoundedContinuousFunction E (E [×m]→L[ℝ] ℂ)))

instance (m : ℕ) : NormedSpace ℂ (Jet E m) :=
  inferInstanceAs (NormedSpace ℂ (BoundedContinuousFunction E (E [×m]→L[ℝ] ℂ)))

instance (m : ℕ) : CompleteSpace (Jet E m) :=
  inferInstanceAs (CompleteSpace (BoundedContinuousFunction E (E [×m]→L[ℝ] ℂ)))

/-- Evaluation at a point. -/
def Jet.ev (m : ℕ) (x : E) : Jet E m →L[ℂ] (E [×m]→L[ℝ] ℂ) :=
  BoundedContinuousFunction.evalCLM ℂ x

lemma Jet.ext {m : ℕ} {f g : Jet E m} (h : ∀ x, Jet.ev m x f = Jet.ev m x g) : f = g :=
  BoundedContinuousFunction.ext h

lemma Jet.le {m : ℕ} {f : Jet E m} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖Jet.ev m x f‖ ≤ C) : ‖f‖ ≤ C :=
  (BoundedContinuousFunction.norm_le (f := f) hC).2 h

lemma Jet.ev_le {m : ℕ} (f : Jet E m) (x : E) : ‖Jet.ev m x f‖ ≤ ‖f‖ :=
  BoundedContinuousFunction.norm_coe_le_norm f x

lemma smul_meas {X V : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : X → ℂ} {g : X → V} (hf : Continuous f) (hg : Continuous g) :
    AEStronglyMeasurable (fun x => f x • g x) μ :=
  (hf.smul hg).aestronglyMeasurable

lemma iso_int {X A B : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] (L : A ≃ₗᵢ[ℝ] B) (f : X → A) :
    L (∫ v, f v ∂μ) = ∫ v, L (f v) ∂μ :=
  (L.toContinuousLinearEquiv.integral_comp_comm f).symm

/-- A weighted derivative of a test as a bounded continuous function. -/
def jet (k m : ℕ) : 𝓢(E, ℂ) →ₗ[ℂ] Jet E m where
  toFun F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => ‖x‖ ^ k • iteratedFDeriv ℝ m F x)
    ((continuous_norm.pow k).smul (iter_cont F m)) (SchwartzMap.seminorm ℂ k m F) (fun x => by
      rw [norm_smul, norm_pow, norm_norm]
      exact SchwartzMap.le_seminorm ℂ k m F x)
  map_add' F G := by
    refine Jet.ext fun x => ?_
    change ‖x‖ ^ k • iteratedFDeriv ℝ m (⇑F + ⇑G) x = ‖x‖ ^ k • iteratedFDeriv ℝ m F x +
      ‖x‖ ^ k • iteratedFDeriv ℝ m G x
    rw [iteratedFDeriv_add_apply (F.smooth m).contDiffAt (G.smooth m).contDiffAt, smul_add]
  map_smul' c F := by
    refine Jet.ext fun x => ?_
    change ‖x‖ ^ k • iteratedFDeriv ℝ m (c • ⇑F) x = c • (‖x‖ ^ k • iteratedFDeriv ℝ m F x)
    rw [iteratedFDeriv_const_smul_apply (F.smooth m).contDiffAt, smul_comm]

lemma jet_apply (k m : ℕ) (F : 𝓢(E, ℂ)) (x : E) :
    Jet.ev m x (jet k m F) = ‖x‖ ^ k • iteratedFDeriv ℝ m F x := rfl

lemma jet_le (k m : ℕ) (F : 𝓢(E, ℂ)) : ‖jet k m F‖ ≤ SchwartzMap.seminorm ℂ k m F :=
  Jet.le (apply_nonneg _ _) fun x => by
    rw [jet_apply, norm_smul, norm_pow, norm_norm]
    exact SchwartzMap.le_seminorm ℂ k m F x

lemma le_jet (k m : ℕ) (F : 𝓢(E, ℂ)) : SchwartzMap.seminorm ℂ k m F ≤ ‖jet k m F‖ :=
  SchwartzMap.seminorm_le_bound ℂ k m F (norm_nonneg _) fun x => by
    have := Jet.ev_le (jet k m F) x
    rwa [jet_apply, norm_smul, norm_pow, norm_norm] at this

lemma jet_cont (k m : ℕ) (F : 𝓢(E, ℂ)) :
    Continuous fun v : E => jet k m (SchwartzMap.compSubConstCLM ℂ v F) := by
  refine continuous_iff_continuousAt.2 fun b => ?_
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h1 : Continuous fun v : E => SchwartzMap.seminorm ℂ k m
      (SchwartzMap.compSubConstCLM ℂ v F - SchwartzMap.compSubConstCLM ℂ b F) :=
    ((schwartz_withSeminorms ℂ E ℂ).continuous_seminorm (k, m)).comp
      ((tr_cont F).sub continuous_const)
  have h2 := h1.tendsto b
  simp only [sub_self, map_zero] at h2
  refine squeeze_zero (fun _ => norm_nonneg _) (fun v => ?_) h2
  rw [← map_sub]
  exact jet_le k m _

variable [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [SecondCountableTopology E]
  [(volume : Measure E).IsAddHaarMeasure]

lemma conv_int (f g : 𝓢(E, ℂ)) (m : ℕ) (x : E) :
    Integrable fun v => f v • iteratedFDeriv ℝ m g (x - v) := by
  refine (f.integrable.norm.mul_const (SchwartzMap.seminorm ℂ 0 m g)).mono'
    (f.continuous.smul ((iter_cont g m).comp
      (continuous_const.sub continuous_id))).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (iter_le g m _) (norm_nonneg _)

/-- The derivatives of a convolution fall on the second factor. -/
lemma conv_deriv (f g : 𝓢(E, ℂ)) (m : ℕ) :
    iteratedFDeriv ℝ m (fun x => ∫ v, f v * g (x - v)) =
      fun x => ∫ v, f v • iteratedFDeriv ℝ m g (x - v) := by
  induction m with
  | zero =>
    funext x
    rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    let L := (continuousMultilinearCurryFin0 ℝ E ℂ).symm
    change L _ = ∫ v, f v • L (g (x - v))
    refine (iso_int L fun v => f v * g (x - v)).trans (integral_congr_ae (Eventually.of_forall fun v => ?_))
    ext w
    rfl
  | succ m ih =>
    funext x
    have hd : HasFDerivAt (fun x => ∫ v, f v • iteratedFDeriv ℝ m g (x - v))
        (∫ v, f v • fderiv ℝ (iteratedFDeriv ℝ m g) (x - v)) x := by
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (s := univ)
        (F' := fun x v => f v • fderiv ℝ (iteratedFDeriv ℝ m g) (x - v))
        (bound := fun v => ‖f v‖ * SchwartzMap.seminorm ℂ 0 (m + 1) g) univ_mem
        (Eventually.of_forall fun y => (conv_int f g m y).aestronglyMeasurable) (conv_int f g m x)
        ?_ (Eventually.of_forall fun v y _ => ?_) (f.integrable.norm.mul_const _)
        (Eventually.of_forall fun v y _ => ?_)
      · have h1 : Continuous (fderiv ℝ (iteratedFDeriv ℝ m g)) := by
          rw [fderiv_iteratedFDeriv]
          exact (LinearIsometryEquiv.continuous _).comp (iter_cont g (m + 1))
        exact smul_meas f.continuous (h1.comp (continuous_const.sub continuous_id))
      · rw [norm_smul, norm_fderiv_iteratedFDeriv]
        exact mul_le_mul_of_nonneg_left (iter_le g (m + 1) _) (norm_nonneg _)
      · have h1 := (iter_diff g m (y - v)).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const v)
        exact h1.const_smul (f v)
    rw [iteratedFDeriv_succ_eq_comp_left, ih, Function.comp_apply, hd.fderiv]
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) ℂ).symm
    change L _ = ∫ v, f v • L (fderiv ℝ (iteratedFDeriv ℝ m g) (x - v))
    refine (iso_int L fun v => f v • fderiv ℝ (iteratedFDeriv ℝ m g) (x - v)).trans
      (integral_congr_ae (Eventually.of_forall fun v => ?_))
    ext w
    rfl

lemma conv_symm (f g : 𝓢(E, ℂ)) (m : ℕ) (x : E) :
    ∫ v, f v • iteratedFDeriv ℝ m g (x - v) = ∫ v, g v • iteratedFDeriv ℝ m f (x - v) := by
  have h : (fun x => ∫ v, f v * g (x - v)) = fun x => ∫ v, g v * f (x - v) := by
    funext x
    rw [← integral_sub_left_eq_self (fun v => f v * g (x - v)) volume x]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only
    rw [sub_sub_cancel, mul_comm]
  have h1 := congrFun (conv_deriv f g m) x
  rw [h, conv_deriv g f m] at h1
  exact h1.symm

lemma poly_int (f : 𝓢(E, ℂ)) (K : ℕ) : Integrable fun v => ‖f v‖ * (1 + ‖v‖) ^ K := by
  have h1 := (f.integrable.norm.const_mul ((1 + 1) ^ K)).add
    ((f.integrable_pow_mul volume K).const_mul ((1 + 1) ^ K))
  have hf := f.continuous
  refine h1.mono' (by fun_prop : Continuous fun v => ‖f v‖ * (1 + ‖v‖) ^ K).aestronglyMeasurable
    (Eventually.of_forall fun a => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h2 := split_pow (norm_nonneg a) zero_le_one K
  rw [add_comm ‖a‖ 1] at h2
  have h4 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (f a))
  simp only [Pi.add_apply]
  linarith

lemma jet_int (F φ : 𝓢(E, ℂ)) (k m : ℕ) :
    Integrable fun v => F v • jet k m (SchwartzMap.compSubConstCLM ℂ v φ) := by
  refine ((poly_int F k).mul_const (SchwartzMap.seminorm ℂ k m φ +
    SchwartzMap.seminorm ℂ 0 m φ)).mono'
    (F.continuous.smul (jet_cont k m φ)).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
  rw [norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((jet_le k m _).trans (tr_semi φ k m v)) (norm_nonneg _)

/-- Averaging the translates of a narrow bump with weight `F` gives nearly `F`. -/
lemma jet_near (F φ : 𝓢(E, ℂ)) (k m : ℕ) {η : ℝ} (hη : 0 ≤ η) (h1 : ∫ v, φ v = 1)
    (h2 : ∫ v, ‖φ v‖ = 1) (h3 : ∀ v, φ v ≠ 0 →
      SchwartzMap.seminorm ℂ k m (SchwartzMap.compSubConstCLM ℂ v F - F) ≤ η) :
    ‖(∫ v, F v • jet k m (SchwartzMap.compSubConstCLM ℂ v φ)) - jet k m F‖ ≤ η := by
  refine Jet.le hη fun x => ?_
  have e1 : Jet.ev m x (∫ v, F v • jet k m (SchwartzMap.compSubConstCLM ℂ v φ)) =
      ‖x‖ ^ k • ∫ v, φ v • iteratedFDeriv ℝ m F (x - v) := by
    have h4 := (Jet.ev m x).integral_comp_comm (jet_int F φ k m)
    refine h4.symm.trans ?_
    rw [← conv_symm F φ m x, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    change F v • (‖x‖ ^ k • iteratedFDeriv ℝ m (⇑(SchwartzMap.compSubConstCLM ℂ v φ)) x) = _
    rw [tr_iter, smul_comm]
  have e2 : iteratedFDeriv ℝ m F x = ∫ v, φ v • iteratedFDeriv ℝ m F x := by
    rw [integral_smul_const, h1, one_smul]
  rw [map_sub, e1, jet_apply]
  refine (congrArg norm (smul_sub (‖x‖ ^ k) (∫ v, φ v • iteratedFDeriv ℝ m F (x - v))
    (iteratedFDeriv ℝ m F x)).symm).trans_le ?_
  conv_lhs => rw [e2]
  rw [← integral_sub (conv_int φ F m x) (φ.integrable.smul_const _), ← integral_smul]
  have h5 : η = ∫ v, ‖φ v‖ * η := by rw [integral_mul_const, h2, one_mul]
  rw [h5]
  refine norm_integral_le_of_norm_le (φ.integrable.norm.mul_const η)
    (Eventually.of_forall fun v => ?_)
  by_cases hv : φ v = 0
  · simp [hv]
  rw [← smul_sub, smul_comm, norm_smul]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (h3 v hv)) (norm_nonneg _)
  have h6 := SchwartzMap.le_seminorm ℂ k m (SchwartzMap.compSubConstCLM ℂ v F - F) x
  have h7 : iteratedFDeriv ℝ m (⇑(SchwartzMap.compSubConstCLM ℂ v F - F)) x =
      iteratedFDeriv ℝ m F (x - v) - iteratedFDeriv ℝ m F x := by
    have h8 : (⇑(SchwartzMap.compSubConstCLM ℂ v F - F) : E → ℂ) =
        ⇑(SchwartzMap.compSubConstCLM ℂ v F) - ⇑F := rfl
    rw [h8, iteratedFDeriv_sub_apply ((SchwartzMap.compSubConstCLM ℂ v F).smooth m).contDiffAt
      (F.smooth m).contDiffAt, tr_iter]
  rw [h7] at h6
  rwa [norm_smul, norm_pow, norm_norm]

/-- A space of tests with arbitrarily narrow bumps and all their translates is dense. -/
theorem mollify (D : Submodule ℂ 𝓢(E, ℂ)) (hD : ∀ δ > 0, ∃ φ : 𝓢(E, ℂ), ∫ v, φ v = 1 ∧
    ∫ v, ‖φ v‖ = 1 ∧ (∀ v, φ v ≠ 0 → ‖v‖ < δ) ∧ ∀ v, SchwartzMap.compSubConstCLM ℂ v φ ∈ D) :
    Dense (D : Set 𝓢(E, ℂ)) := by
  intro F
  refine mem_closure_iff_nhds.2 fun U hU => ?_
  obtain ⟨s, r, hr, hs⟩ := ((schwartz_withSeminorms ℂ E ℂ).mem_nhds_iff F U).1 hU
  have h1 : ∀ᶠ v in 𝓝 (0 : E), ∀ i ∈ s,
      SchwartzMap.seminorm ℂ i.1 i.2 (SchwartzMap.compSubConstCLM ℂ v F - F) < r / 4 := by
    refine (Finset.eventually_all s).2 fun i _ => ?_
    have h2 : Continuous fun v : E => SchwartzMap.seminorm ℂ i.1 i.2
        (SchwartzMap.compSubConstCLM ℂ v F - F) :=
      ((schwartz_withSeminorms ℂ E ℂ).continuous_seminorm i).comp
        ((tr_cont F).sub continuous_const)
    have h3 := h2.tendsto 0
    rw [SchwartzMap.compSubConstCLM_zero] at h3
    simp only [ContinuousLinearMap.id_apply, sub_self, map_zero] at h3
    exact h3.eventually (gt_mem_nhds (by positivity))
  obtain ⟨δ, hδ, hδ1⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨φ, hφ1, hφ2, hφ3, hφ4⟩ := hD δ hδ
  let W := ∀ i : s, Jet E i.1.2
  let J : 𝓢(E, ℂ) →ₗ[ℂ] W := LinearMap.pi fun i : s => jet i.1.1 i.1.2
  let K : Submodule ℂ W := (D.map J).topologicalClosure
  have hK : IsClosed (K : Set W) := Submodule.isClosed_topologicalClosure _
  have hi : Integrable fun v => F v • J (SchwartzMap.compSubConstCLM ℂ v φ) :=
    Integrable.of_eval fun i => jet_int F φ i.1.1 i.1.2
  let I : W := ∫ v, F v • J (SchwartzMap.compSubConstCLM ℂ v φ)
  have hI : I ∈ K := by
    have h2 := K.mkQL.integral_comp_comm hi
    have h3 : ∀ v, K.mkQL (F v • J (SchwartzMap.compSubConstCLM ℂ v φ)) = 0 := fun v =>
      (Submodule.Quotient.mk_eq_zero K).2 (K.smul_mem _ (Submodule.le_topologicalClosure _
        (Submodule.mem_map_of_mem (hφ4 v))))
    simp only [h3, integral_zero] at h2
    exact (Submodule.Quotient.mk_eq_zero K).1 h2.symm
  obtain ⟨w, hw, hw1⟩ := Metric.mem_closure_iff.1 hI (r / 4) (by positivity)
  obtain ⟨G, hG, rfl⟩ := hw
  refine ⟨G, hs ?_, hG⟩
  rw [Seminorm.mem_ball]
  refine Seminorm.finset_sup_apply_lt hr fun i hi' => ?_
  change SchwartzMap.seminorm ℂ i.1 i.2 (G - F) < r
  refine (le_jet i.1 i.2 _).trans_lt ?_
  have h4 : ‖I ⟨i, hi'⟩ - jet i.1 i.2 F‖ ≤ r / 4 := by
    have h5 : I ⟨i, hi'⟩ = ∫ v, F v • jet i.1 i.2 (SchwartzMap.compSubConstCLM ℂ v φ) :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun i : s =>
        Jet E i.1.2) ⟨i, hi'⟩).integral_comp_comm hi).symm
    rw [h5]
    refine jet_near F φ i.1 i.2 (by positivity) hφ1 hφ2 fun v hv => (hδ1 ?_ i hi').le
    rw [dist_zero_right]
    exact hφ3 v hv
  have h6 : ‖I ⟨i, hi'⟩ - jet i.1 i.2 G‖ < r / 4 := by
    rw [dist_eq_norm] at hw1
    exact (norm_le_pi_norm (I - J G) ⟨i, hi'⟩).trans_lt hw1
  have h7 : jet i.1 i.2 (G - F) = (I ⟨i, hi'⟩ - jet i.1 i.2 F) - (I ⟨i, hi'⟩ - jet i.1 i.2 G) := by
    rw [map_sub]; abel
  rw [h7]
  exact (norm_sub_le _ _).trans_lt (by linarith)

end Mollify

lemma tensor_smooth {N : ℕ} (t : Fin N → YangMills.TestFunction) :
    ContDiff ℝ ∞ (Hierarchy.tensorTest t) := by
  unfold Hierarchy.tensorTest
  refine contDiff_prod fun i _ => ?_
  exact ((t i).smooth ⊤).comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N => Spacetime) i).contDiff


section Weak
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous seminorm grows at most like a power under translations. -/
lemma semi_growth (p : Seminorm ℂ 𝓢(E, ℂ)) (hp : Continuous p) :
    ∃ (K : ℕ) (q : Seminorm ℂ 𝓢(E, ℂ)), Continuous q ∧
    ∀ v F, p (SchwartzMap.compSubConstCLM ℂ v F) ≤ (1 + ‖v‖) ^ K * q F := by
  obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ E ℂ) p hp
  let q : Seminorm ℂ 𝓢(E, ℂ) := C • ∑ i ∈ s,
    (SchwartzMap.seminorm ℂ i.1 i.2 + SchwartzMap.seminorm ℂ 0 i.2)
  have hq : ∀ F, q F = C * ∑ i ∈ s,
      (SchwartzMap.seminorm ℂ i.1 i.2 F + SchwartzMap.seminorm ℂ 0 i.2 F) := by
    intro F
    have h1 : ∀ r : Finset (ℕ × ℕ), (∑ i ∈ r, (SchwartzMap.seminorm ℂ i.1 i.2 +
        SchwartzMap.seminorm ℂ 0 i.2) : Seminorm ℂ 𝓢(E, ℂ)) F =
        ∑ i ∈ r, (SchwartzMap.seminorm ℂ i.1 i.2 F + SchwartzMap.seminorm ℂ 0 i.2 F) := by
      intro r
      induction r using Finset.induction_on with
      | empty => simp
      | insert i r hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; rfl
    rw [← h1]
    rfl
  refine ⟨s.sup Prod.fst, q, ?_, fun v F => ?_⟩
  · have : (⇑q : 𝓢(E, ℂ) → ℝ) = fun F => C * ∑ i ∈ s,
      (SchwartzMap.seminorm ℂ i.1 i.2 F + SchwartzMap.seminorm ℂ 0 i.2 F) := funext hq
    rw [this]
    refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
    exact ((schwartz_withSeminorms ℂ E ℂ).continuous_seminorm (i.1, i.2)).add
      ((schwartz_withSeminorms ℂ E ℂ).continuous_seminorm (0, i.2))
  · refine (hC _).trans ?_
    rw [hq, ← mul_assoc, mul_comm _ (C : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ C.2
    refine Seminorm.finset_sup_apply_le (by positivity) fun i hi => ?_
    refine (tr_semi F i.1 i.2 v).trans ?_
    refine mul_le_mul (pow_le_pow_right₀ (by linarith [norm_nonneg v]) (Finset.le_sup hi)) ?_
      (by positivity) (by positivity)
    exact Finset.single_le_sum (f := fun i : ℕ × ℕ => SchwartzMap.seminorm ℂ i.1 i.2 F +
      SchwartzMap.seminorm ℂ 0 i.2 F) (fun _ _ => by positivity) hi

lemma seminorm_cont (k m : ℕ) : Continuous (SchwartzMap.seminorm ℂ (E := E) (F := ℂ) k m) :=
  (schwartz_withSeminorms ℂ E ℂ).continuous_seminorm (k, m)

/-- Translation is jointly continuous. -/
lemma tr_joint {X : Type*} [TopologicalSpace X] {v : X → E} {G : X → 𝓢(E, ℂ)} (hv : Continuous v)
    (hG : Continuous G) : Continuous fun x => SchwartzMap.compSubConstCLM ℂ (v x) (G x) := by
  refine continuous_iff_continuousAt.2 fun b => ?_
  have h1 : Tendsto (fun x => SchwartzMap.compSubConstCLM ℂ (v x) (G x - G b)) (𝓝 b) (𝓝 0) := by
    refine ((schwartz_withSeminorms ℂ E ℂ).tendsto_nhds _ _).2 fun i ε hε => ?_
    obtain ⟨K, q, hq, hb⟩ := semi_growth _ ((schwartz_withSeminorms ℂ E ℂ).continuous_seminorm i)
    have h2 : Continuous fun x => (1 + ‖v x‖) ^ K * q (G x - G b) :=
      ((continuous_const.add hv.norm).pow K).mul (hq.comp (hG.sub continuous_const))
    have h3 := h2.tendsto b
    simp only [sub_self, map_zero, mul_zero] at h3
    filter_upwards [h3.eventually (gt_mem_nhds hε)] with x hx
    rw [sub_zero]
    exact (hb _ _).trans_lt hx
  have h4 := h1.add (((tr_cont (G b)).comp hv).tendsto b)
  rw [zero_add] at h4
  refine h4.congr fun x => ?_
  simp only [Function.comp_apply, map_sub, sub_add_cancel]

lemma lin_cont {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (l : 𝓢(E, ℂ) →ₗ[ℂ] V)
    (p : Seminorm ℂ 𝓢(E, ℂ)) (hp : Continuous p) (h : ∀ g, ‖l g‖ ≤ p g) : Continuous l := by
  refine continuous_iff_continuousAt.2 fun b => ?_
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h2 : Tendsto (fun g => p (g - b)) (𝓝 b) (𝓝 (p (b - b))) :=
    (hp.comp (continuous_id.sub continuous_const)).tendsto b
  rw [sub_self, map_zero] at h2
  refine squeeze_zero (fun _ => norm_nonneg _) (fun g => ?_) h2
  rw [← map_sub]
  exact h _

lemma jet_continuous (k m : ℕ) : Continuous (jet (E := E) k m) :=
  lin_cont _ _ (seminorm_cont k m) (jet_le k m)

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {μ : Measure X} {c : X → ℂ} {G : X → 𝓢(E, ℂ)}

lemma iter_param (hG : Continuous G) (m : ℕ) (y : E) :
    Continuous fun x => iteratedFDeriv ℝ m (G x) y := by
  have h1 := (Jet.ev m y).continuous.comp ((jet_continuous 0 m).comp hG)
  refine h1.congr fun x => ?_
  simp only [Function.comp_apply, jet_apply, pow_zero, one_smul]

lemma par_int (hc : Continuous c) (hG : Continuous G)
    (hi : ∀ p : Seminorm ℂ 𝓢(E, ℂ), Continuous p → Integrable (fun x => ‖c x‖ * p (G x)) μ)
    (m : ℕ) (y : E) : Integrable (fun x => c x • iteratedFDeriv ℝ m (G x) y) μ := by
  refine (hi _ (seminorm_cont 0 m)).mono' (smul_meas hc (iter_param hG m y))
    (Eventually.of_forall fun x => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (iter_le _ m _) (norm_nonneg _)

/-- Differentiation under the integral. -/
lemma par_deriv (hc : Continuous c) (hG : Continuous G)
    (hi : ∀ p : Seminorm ℂ 𝓢(E, ℂ), Continuous p → Integrable (fun x => ‖c x‖ * p (G x)) μ)
    (m : ℕ) : iteratedFDeriv ℝ m (fun y => ∫ x, c x * G x y ∂μ) =
      fun y => ∫ x, c x • iteratedFDeriv ℝ m (G x) y ∂μ := by
  induction m with
  | zero =>
    funext y
    rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    let L := (continuousMultilinearCurryFin0 ℝ E ℂ).symm
    change L _ = ∫ x, c x • L (G x y) ∂μ
    refine (iso_int L fun x => c x * G x y).trans
      (integral_congr_ae (Eventually.of_forall fun v => ?_))
    ext w
    rfl
  | succ m ih =>
    funext y
    have hd : HasFDerivAt (fun y => ∫ x, c x • iteratedFDeriv ℝ m (G x) y ∂μ)
        (∫ x, c x • fderiv ℝ (iteratedFDeriv ℝ m (G x)) y ∂μ) y := by
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (s := univ)
        (F' := fun y x => c x • fderiv ℝ (iteratedFDeriv ℝ m (G x)) y)
        (bound := fun x => ‖c x‖ * SchwartzMap.seminorm ℂ 0 (m + 1) (G x)) univ_mem
        (Eventually.of_forall fun y => (par_int hc hG hi m y).aestronglyMeasurable)
        (par_int hc hG hi m y)
        ?_ (Eventually.of_forall fun v y _ => ?_) (hi _ (seminorm_cont 0 (m + 1)))
        (Eventually.of_forall fun x y _ => ?_)
      · have h1 : Continuous fun x => fderiv ℝ (iteratedFDeriv ℝ m (G x)) y := by
          simp only [fderiv_iteratedFDeriv, Function.comp_apply]
          exact (LinearIsometryEquiv.continuous _).comp (iter_param hG (m + 1) y)
        exact smul_meas hc h1
      · rw [norm_smul, norm_fderiv_iteratedFDeriv]
        exact mul_le_mul_of_nonneg_left (iter_le _ (m + 1) _) (norm_nonneg _)
      · exact (iter_diff (G x) m y).hasFDerivAt.const_smul (c x)
    rw [iteratedFDeriv_succ_eq_comp_left, ih, Function.comp_apply, hd.fderiv]
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) ℂ).symm
    change L _ = ∫ x, c x • L (fderiv ℝ (iteratedFDeriv ℝ m (G x)) y) ∂μ
    refine (iso_int L fun x => c x • fderiv ℝ (iteratedFDeriv ℝ m (G x)) y).trans
      (integral_congr_ae (Eventually.of_forall fun v => ?_))
    ext w
    rfl

lemma int_mem {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    (K : Submodule ℂ W) (hK : IsClosed (K : Set W)) {g : X → W} (hg : Integrable g μ)
    (h : ∀ x, g x ∈ K) : ∫ x, g x ∂μ ∈ K := by
  have h2 := K.mkQL.integral_comp_comm hg
  have h3 : ∀ v, K.mkQL (g v) = 0 := fun v => (Submodule.Quotient.mk_eq_zero K).2 (h v)
  simp only [h3, integral_zero] at h2
  exact (Submodule.Quotient.mk_eq_zero K).1 h2.symm

/-- A tempered functional passes under an integral of tests. -/
theorem weak_int (hc : Continuous c) (hG : Continuous G)
    (hi : ∀ p : Seminorm ℂ 𝓢(E, ℂ), Continuous p → Integrable (fun x => ‖c x‖ * p (G x)) μ)
    (f : 𝓢(E, ℂ)) (hf : ∀ y, f y = ∫ x, c x * G x y ∂μ) (l : 𝓢(E, ℂ) →ₗ[ℂ] ℂ)
    (p : Seminorm ℂ 𝓢(E, ℂ)) (hp : Continuous p) (hl : ∀ g, ‖l g‖ ≤ p g) :
    l f = ∫ x, c x * l (G x) ∂μ := by
  obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ E ℂ) p hp
  let W := ∀ i : s, Jet E i.1.2
  let J : 𝓢(E, ℂ) →ₗ[ℂ] W := LinearMap.pi fun i : s => jet i.1.1 i.1.2
  let Γ : 𝓢(E, ℂ) →ₗ[ℂ] W × ℂ := J.prod l
  let K : Submodule ℂ (W × ℂ) := (LinearMap.range Γ).topologicalClosure
  have hff : (⇑f : E → ℂ) = fun y => ∫ x, c x * G x y ∂μ := funext hf
  have i1 : ∀ i : s, Integrable (fun x => c x • jet i.1.1 i.1.2 (G x)) μ := fun i => by
    refine (hi _ (seminorm_cont i.1.1 i.1.2)).mono'
      (smul_meas hc ((jet_continuous _ _).comp hG)) (Eventually.of_forall fun x => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (jet_le _ _ _) (norm_nonneg _)
  have i2 : Integrable (fun x => c x • J (G x)) μ := Integrable.of_eval i1
  have i3 : Integrable (fun x => c x * l (G x)) μ := by
    refine (hi p hp).mono' (smul_meas hc ((lin_cont l p hp hl).comp hG))
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hl _) (norm_nonneg _)
  have i4 : Integrable (fun x => c x • Γ (G x)) μ := i2.prodMk i3
  have hI := int_mem K (Submodule.isClosed_topologicalClosure _) i4 fun x =>
    K.smul_mem _ (Submodule.le_topologicalClosure _ ⟨G x, rfl⟩)
  have e1 : ∫ x, c x • J (G x) ∂μ = J f := by
    funext i
    have h5 : (∫ x, c x • J (G x) ∂μ) i = ∫ x, c x • jet i.1.1 i.1.2 (G x) ∂μ :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun i : s => Jet E i.1.2) i).integral_comp_comm
        i2).symm
    rw [h5]
    refine Jet.ext fun y => ?_
    refine ((Jet.ev i.1.2 y).integral_comp_comm (i1 i)).symm.trans ?_
    change _ = ‖y‖ ^ i.1.1 • iteratedFDeriv ℝ i.1.2 (⇑f) y
    rw [hff, par_deriv hc hG hi i.1.2, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    change c v • (‖y‖ ^ i.1.1 • iteratedFDeriv ℝ i.1.2 (G v) y) = _
    rw [smul_comm]
  have e2 : ∫ x, c x • Γ (G x) ∂μ = (J f, ∫ x, c x * l (G x) ∂μ) := by
    rw [← e1]
    exact integral_pair i2 i3
  rw [e2] at hI
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hC0 : (0 : ℝ) ≤ C := C.2
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ := Metric.mem_closure_iff.1 hI (ε / (C + 1)) (by positivity)
  rw [Prod.dist_eq, max_lt_iff] at hg
  have h1 : ‖J f - J g‖ < ε / (C + 1) := by rw [← dist_eq_norm]; exact hg.1
  have h2 : ‖(∫ x, c x * l (G x) ∂μ) - l g‖ < ε / (C + 1) := by rw [← dist_eq_norm]; exact hg.2
  have h3 : ‖l (f - g)‖ ≤ C * (ε / (C + 1)) := by
    refine (hl _).trans ((hC _).trans (mul_le_mul_of_nonneg_left ?_ hC0))
    refine Seminorm.finset_sup_apply_le (by positivity) fun i hi' => ?_
    refine (le_jet i.1 i.2 _).trans ?_
    rw [map_sub]
    exact (norm_le_pi_norm (J f - J g) ⟨i, hi'⟩).trans h1.le
  have h4 : l f - ∫ x, c x * l (G x) ∂μ =
      l (f - g) - ((∫ x, c x * l (G x) ∂μ) - l g) := by rw [map_sub]; ring
  rw [h4, zero_add]
  refine (norm_sub_le _ _).trans ((add_le_add h3 h2.le).trans (le_of_eq ?_))
  field_simp

end Weak

section Packet
open scoped FourierTransform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The plane wave. -/
def wav (k x : E) : ℂ := Complex.exp ((2 * Real.pi * inner ℝ k x : ℝ) * Complex.I)

lemma wav_norm (k x : E) : ‖wav k x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma wav_add (k l x : E) : wav (k + l) x = wav k x * wav l x := by
  unfold wav
  rw [← Complex.exp_add, inner_add_left]
  congr 1
  push_cast
  ring

lemma wav_comm (k x : E) : wav k x = wav x k := by unfold wav; rw [real_inner_comm]

lemma wav_neg (k x : E) : wav (-k) x = wav k (-x) := by unfold wav; rw [inner_neg_left, inner_neg_right]

lemma wav_cont (k : E) : Continuous (wav k) := by unfold wav; fun_prop

lemma fourier_wav (f : E → ℂ) (w : E) : 𝓕 f w = ∫ v, wav (-w) v * f v := by
  rw [Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  dsimp only [wav]
  rw [smul_eq_mul, inner_neg_left, real_inner_comm]
  congr 3
  ring

lemma fourierInv_wav (f : E → ℂ) (w : E) : 𝓕⁻ f w = ∫ v, wav v w * f v := by
  rw [Real.fourierInv_eq']
  rfl

/-- The wave packet: the window `φ` moved to position `a` and momentum `k`. -/
def packet (φ : 𝓢(E, ℂ)) (a k : E) : 𝓢(E, ℂ) :=
  𝓕⁻ (SchwartzMap.compSubConstCLM ℂ k (𝓕 (SchwartzMap.compSubConstCLM ℂ a φ)))

lemma packet_apply (φ : 𝓢(E, ℂ)) (a k y : E) : packet φ a k y = wav k y * φ (y - a) := by
  let h := SchwartzMap.compSubConstCLM ℂ a φ
  have h1 : packet φ a k y = ∫ v, wav v y * (𝓕 h : 𝓢(E, ℂ)) (v - k) := by
    unfold packet
    rw [SchwartzMap.fourierInv_coe, fourierInv_wav]
    rfl
  have h2 : ∫ v, wav v y * (𝓕 h : 𝓢(E, ℂ)) (v - k) = ∫ v, wav (v + k) y * (𝓕 h : 𝓢(E, ℂ)) v := by
    rw [← integral_sub_right_eq_self (fun v => wav (v + k) y * (𝓕 h : 𝓢(E, ℂ)) v) k]
    simp only [sub_add_cancel]
  have h3 : (𝓕⁻ (𝓕 h : 𝓢(E, ℂ)) : 𝓢(E, ℂ)) y = ∫ v, wav v y * (𝓕 h : 𝓢(E, ℂ)) v := by
    rw [SchwartzMap.fourierInv_coe, fourierInv_wav]
  have h4 : (𝓕⁻ (𝓕 h : 𝓢(E, ℂ)) : 𝓢(E, ℂ)) = h := FourierTransform.fourierInv_fourier_eq h
  rw [h4] at h3
  rw [h1, h2]
  have h5 : ∀ v, wav (v + k) y * (𝓕 h : 𝓢(E, ℂ)) v = wav k y * (wav v y * (𝓕 h : 𝓢(E, ℂ)) v) := by
    intro v; rw [wav_add]; ring
  simp only [h5]
  rw [integral_const_mul, ← h3]
  rfl

lemma packet_cont (φ : 𝓢(E, ℂ)) : Continuous fun z : E × E => packet φ z.1 z.2 :=
  (FourierTransform.fourierInvCLM ℂ 𝓢(E, ℂ)).continuous.comp (tr_joint continuous_snd
    ((FourierTransform.fourierCLM ℂ 𝓢(E, ℂ)).continuous.comp ((tr_cont φ).comp continuous_fst)))

lemma packet_growth (φ : 𝓢(E, ℂ)) (p : Seminorm ℂ 𝓢(E, ℂ)) (hp : Continuous p) :
    ∃ (K : ℕ) (D : ℝ), 0 ≤ D ∧ ∀ a k, p (packet φ a k) ≤ D * ((1 + ‖a‖) ^ K * (1 + ‖k‖) ^ K) := by
  let I := FourierTransform.fourierInvCLM ℂ 𝓢(E, ℂ)
  let T := FourierTransform.fourierCLM ℂ 𝓢(E, ℂ)
  obtain ⟨K, q, hq, h1⟩ := semi_growth (p.comp I.toLinearMap) (hp.comp I.continuous)
  obtain ⟨L, r, hr, h2⟩ := semi_growth (q.comp T.toLinearMap) (hq.comp T.continuous)
  refine ⟨K + L, r φ, apply_nonneg _ _, fun a k => ?_⟩
  have h3 : p (packet φ a k) ≤ (1 + ‖k‖) ^ K * q (T (SchwartzMap.compSubConstCLM ℂ a φ)) := h1 _ _
  have h4 : q (T (SchwartzMap.compSubConstCLM ℂ a φ)) ≤ (1 + ‖a‖) ^ L * r φ := h2 _ _
  have h5 : (1 + ‖k‖) ^ K ≤ (1 + ‖k‖) ^ (K + L) :=
    pow_le_pow_right₀ (by linarith [norm_nonneg k]) (by omega)
  have h6 : (1 + ‖a‖) ^ L ≤ (1 + ‖a‖) ^ (K + L) :=
    pow_le_pow_right₀ (by linarith [norm_nonneg a]) (by omega)
  have h7 : 0 ≤ r φ := apply_nonneg _ _
  calc _ ≤ (1 + ‖k‖) ^ K * ((1 + ‖a‖) ^ L * r φ) := h3.trans (by gcongr)
    _ ≤ (1 + ‖k‖) ^ (K + L) * ((1 + ‖a‖) ^ (K + L) * r φ) := by gcongr
    _ = _ := by ring

/-- The coefficient of `F` at a wave packet. -/
def coef (φ F : 𝓢(E, ℂ)) (a k : E) : ℂ := ∫ x, F x * packet φ a (-k) x

lemma prod_int (F G : 𝓢(E, ℂ)) : Integrable fun x => F x * G x := by
  refine (F.integrable.norm.mul_const (SchwartzMap.seminorm ℂ 0 0 G)).mono'
    (F.continuous.mul G.continuous).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℂ G x) (norm_nonneg _)

/-- Integration against a test, as a functional. -/
def pair (F : 𝓢(E, ℂ)) : 𝓢(E, ℂ) →ₗ[ℂ] ℂ where
  toFun G := ∫ x, F x * G x
  map_add' G H := by
    rw [← integral_add (prod_int F G) (prod_int F H)]
    exact integral_congr_ae (Eventually.of_forall fun x => mul_add _ _ _)
  map_smul' c G := by
    rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => mul_left_comm _ _ _)

lemma pair_cont (F : 𝓢(E, ℂ)) : Continuous (pair F) := by
  let C : NNReal := ⟨∫ x, ‖F x‖, integral_nonneg fun _ => norm_nonneg _⟩
  refine lin_cont _ (C • SchwartzMap.seminorm ℂ 0 0) ((seminorm_cont 0 0).const_smul C) fun G => ?_
  change ‖∫ x, F x * G x‖ ≤ (∫ x, ‖F x‖) * SchwartzMap.seminorm ℂ 0 0 G
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (F.integrable.norm.mul_const _) (Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℂ G x) (norm_nonneg _)

lemma coef_cont (φ F : 𝓢(E, ℂ)) : Continuous fun z : E × E => coef φ F z.1 z.2 := by
  have h1 : Continuous fun z : E × E => (z.1, -z.2) := by fun_prop
  have h2 := (packet_cont φ).comp h1
  exact (pair_cont F).comp h2

/-- Overlaps with a moved window decay in its position. -/
lemma overlap (φ : 𝓢(E, ℂ)) (M : ℕ) : ∃ q : Seminorm ℂ 𝓢(E, ℂ), Continuous q ∧
    ∀ (F : 𝓢(E, ℂ)) (a : E) (u : E → ℂ), (∀ x, ‖u x‖ ≤ 1) →
      ‖∫ x, F x * (u x * φ (x - a))‖ * (1 + ‖a‖) ^ M ≤ q F := by
  let I : ℝ := ∫ x, ‖φ x‖ * (1 + ‖x‖) ^ M
  have hI : 0 ≤ I := integral_nonneg fun _ => by positivity
  let C : NNReal := ⟨(1 + 1) ^ M * I, by positivity⟩
  refine ⟨C • (SchwartzMap.seminorm ℂ M 0 + SchwartzMap.seminorm ℂ 0 0),
    ((seminorm_cont M 0).add (seminorm_cont 0 0)).const_smul C, fun F a u hu => ?_⟩
  change _ ≤ ((1 + 1) ^ M * I) * (SchwartzMap.seminorm ℂ M 0 F + SchwartzMap.seminorm ℂ 0 0 F)
  set S := SchwartzMap.seminorm ℂ M 0 F + SchwartzMap.seminorm ℂ 0 0 F
  have h1 : ∀ x, ‖F x‖ * (1 + ‖x‖) ^ M ≤ (1 + 1) ^ M * S := by
    intro x
    have h2 := split_pow (norm_nonneg x) zero_le_one M
    rw [add_comm ‖x‖ 1] at h2
    have h3 := SchwartzMap.norm_pow_mul_le_seminorm ℂ F M x
    have h4 := SchwartzMap.norm_le_seminorm ℂ F x
    calc _ ≤ ‖F x‖ * ((1 + 1) ^ M * (‖x‖ ^ M + 1)) := by gcongr
      _ = (1 + 1) ^ M * (‖x‖ ^ M * ‖F x‖ + ‖F x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add h3 h4) (by positivity)
  have h5 : ∫ x, ‖φ (x - a)‖ * (1 + ‖x - a‖) ^ M = I :=
    integral_sub_right_eq_self (fun x => ‖φ x‖ * (1 + ‖x‖) ^ M) a
  have h6 : Integrable fun x => ‖φ (x - a)‖ * (1 + ‖x - a‖) ^ M :=
    (poly_int φ M).comp_sub_right a
  have h7 : ((1 + 1) ^ M * I) * S = ∫ x, (1 + 1) ^ M * S * (‖φ (x - a)‖ * (1 + ‖x - a‖) ^ M) := by
    rw [integral_const_mul, h5]; ring
  rw [h7]
  have h8 : ‖∫ x, F x * (u x * φ (x - a))‖ * (1 + ‖a‖) ^ M =
      ‖∫ x, (((1 + ‖a‖) ^ M : ℝ) : ℂ) * (F x * (u x * φ (x - a)))‖ := by
    rw [integral_const_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_comm]
  rw [h8]
  refine norm_integral_le_of_norm_le (h6.const_mul _) (Eventually.of_forall fun x => ?_)
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h9 : 1 + ‖a‖ ≤ (1 + ‖x‖) * (1 + ‖x - a‖) := by
    have := norm_sub_le x (x - a)
    rw [sub_sub_cancel] at this
    nlinarith [norm_nonneg x, norm_nonneg (x - a), mul_nonneg (norm_nonneg x) (norm_nonneg (x - a))]
  calc _ ≤ ((1 + ‖x‖) * (1 + ‖x - a‖)) ^ M * (‖F x‖ * (1 * ‖φ (x - a)‖)) := by
        gcongr; exact hu x
    _ = (‖F x‖ * (1 + ‖x‖) ^ M) * (‖φ (x - a)‖ * (1 + ‖x - a‖) ^ M) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (h1 x) (by positivity)

lemma fourier_tr (φ : 𝓢(E, ℂ)) (a w : E) :
    (𝓕 (SchwartzMap.compSubConstCLM ℂ a φ) : 𝓢(E, ℂ)) w = wav (-w) a * (𝓕 φ : 𝓢(E, ℂ)) w := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, fourier_wav, fourier_wav,
    ← integral_const_mul, ← integral_sub_right_eq_self (fun v => wav (-w) a * (wav (-w) v * φ v)) a]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  dsimp only
  rw [← mul_assoc, wav_comm (-w) a, wav_comm (-w) (v - a), ← wav_add, add_sub_cancel, wav_comm]
  rfl

/-- The coefficients decay in position and in momentum. -/
lemma coef_decay (φ : 𝓢(E, ℂ)) (M : ℕ) : ∃ q : Seminorm ℂ 𝓢(E, ℂ), Continuous q ∧
    ∀ F a k, ‖coef φ F a k‖ * ((1 + ‖a‖) ^ M * (1 + ‖k‖) ^ M) ≤ q F := by
  let I := FourierTransform.fourierInvCLM ℂ 𝓢(E, ℂ)
  obtain ⟨q1, hq1, h1⟩ := overlap φ (2 * M)
  obtain ⟨q2, hq2, h2⟩ := overlap (𝓕 φ : 𝓢(E, ℂ)) (2 * M)
  refine ⟨q1 + q2.comp I.toLinearMap, hq1.add (hq2.comp I.continuous), fun F a k => ?_⟩
  change _ ≤ q1 F + q2 (I F)
  have h3 : ‖coef φ F a k‖ * (1 + ‖a‖) ^ (2 * M) ≤ q1 F := by
    have := h1 F a (fun x => wav (-k) x) fun x => (wav_norm _ _).le
    unfold coef
    simpa only [packet_apply] using this
  have h4 : ‖coef φ F a k‖ * (1 + ‖k‖) ^ (2 * M) ≤ q2 (I F) := by
    have h5 := h2 (I F) (-k) (fun x => wav (-(x - -k)) a) fun x => (wav_norm _ _).le
    rw [norm_neg] at h5
    have h6 : coef φ F a k = ∫ x, I F x * (wav (-(x - -k)) a * (𝓕 φ : 𝓢(E, ℂ)) (x - -k)) := by
      have h7 : (𝓕 (I F) : 𝓢(E, ℂ)) = F := FourierTransform.fourier_fourierInv_eq F
      have h8 := SchwartzMap.integral_fourier_mul_eq (I F) (packet φ a (-k))
      rw [h7] at h8
      refine h8.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
      dsimp only
      have h9 : (𝓕 (packet φ a (-k)) : 𝓢(E, ℂ)) = SchwartzMap.compSubConstCLM ℂ (-k)
          (𝓕 (SchwartzMap.compSubConstCLM ℂ a φ)) := FourierTransform.fourier_fourierInv_eq _
      rw [h9, SchwartzMap.compSubConstCLM_apply, fourier_tr]
    rw [h6]
    exact h5
  have h10 := norm_nonneg (coef φ F a k)
  rw [pow_mul'] at h3 h4
  nlinarith [mul_nonneg h10 (sq_nonneg ((1 + ‖a‖) ^ M - (1 + ‖k‖) ^ M)),
    apply_nonneg q1 F, apply_nonneg q2 (I F)]

/-- An integrable weight. -/
def wt (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : E) : ℝ :=
  ((1 + ‖x‖) ^ (Module.finrank ℝ E + 1))⁻¹

lemma wt_int : Integrable (wt E) := by
  have h := integrable_one_add_norm (E := E) (μ := volume) (r := (Module.finrank ℝ E + 1 : ℕ))
    (by push_cast; linarith)
  refine h.congr (Eventually.of_forall fun x => ?_)
  dsimp only [wt]
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]

lemma wt2_int : Integrable fun z : E × E => wt E z.1 * wt E z.2 := wt_int.mul_prod wt_int

/-- Coefficients against anything of polynomial growth. -/
lemma coef_int (φ : 𝓢(E, ℂ)) (p : Seminorm ℂ 𝓢(E, ℂ)) (hp : Continuous p) (F : 𝓢(E, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : E × E, ‖coef φ F z.1 z.2‖ * p (packet φ z.1 z.2) ≤
      C * (wt E z.1 * wt E z.2) := by
  obtain ⟨K, D, hD, h1⟩ := packet_growth φ p hp
  obtain ⟨q, _, h2⟩ := coef_decay φ (K + (Module.finrank ℝ E + 1))
  refine ⟨q F * D, mul_nonneg (apply_nonneg _ _) hD, fun z => ?_⟩
  have h3 := h2 F z.1 z.2
  have h4 := h1 z.1 z.2
  unfold wt
  rw [← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc _ ≤ ‖coef φ F z.1 z.2‖ * (D * ((1 + ‖z.1‖) ^ K * (1 + ‖z.2‖) ^ K)) *
        ((1 + ‖z.1‖) ^ (Module.finrank ℝ E + 1) * (1 + ‖z.2‖) ^ (Module.finrank ℝ E + 1)) := by
        gcongr
    _ = ‖coef φ F z.1 z.2‖ * ((1 + ‖z.1‖) ^ (K + (Module.finrank ℝ E + 1)) *
        (1 + ‖z.2‖) ^ (K + (Module.finrank ℝ E + 1))) * D := by rw [pow_add, pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 hD

lemma coef_int' (φ : 𝓢(E, ℂ)) (F : 𝓢(E, ℂ)) (p : Seminorm ℂ 𝓢(E, ℂ)) (hp : Continuous p) :
    Integrable fun z : E × E => ‖coef φ F z.1 z.2‖ * p (packet φ z.1 z.2) := by
  obtain ⟨C, _, h⟩ := coef_int φ p hp F
  refine (wt2_int.const_mul C).mono' ((coef_cont φ F).norm.mul
    (hp.comp (packet_cont φ))).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (apply_nonneg _ _))]
  exact h z

/-- A test is the integral of its wave packets. -/
lemma rebuild (φ : 𝓢(E, ℂ)) (hφ : ∫ x, φ x * φ x = 1) (f : 𝓢(E, ℂ)) (y : E) :
    f y = ∫ z : E × E, coef φ f z.1 z.2 * packet φ z.1 z.2 y := by
  have hi : Integrable fun z : E × E => coef φ f z.1 z.2 * packet φ z.1 z.2 y := by
    refine (coef_int' φ f _ (seminorm_cont 0 0)).mono' ((coef_cont φ f).mul ?_).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    · simp only [packet_apply]
      have := φ.continuous
      unfold wav
      fun_prop
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℂ _ y) (norm_nonneg _)
  rw [Measure.volume_eq_prod, integral_prod _ hi]
  have h1 : ∀ a, ∫ k, coef φ f a k * packet φ a k y = f y * (φ (y - a) * φ (y - a)) := by
    intro a
    let h : E → ℂ := fun x => f x * φ (x - a)
    have hh : Continuous h := f.continuous.mul (φ.continuous.comp (continuous_id.sub continuous_const))
    have hhi : Integrable h := prod_int f (SchwartzMap.compSubConstCLM ℂ a φ)
    have h2 : 𝓕 h = fun k => coef φ f a k := by
      funext k
      rw [fourier_wav]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only [h]
      rw [packet_apply]
      ring
    have h3 : Integrable (𝓕 h) := by
      rw [h2]
      obtain ⟨q, _, hq⟩ := coef_decay φ (Module.finrank ℝ E + 1)
      refine (wt_int.const_mul (q f)).mono' ((coef_cont φ f).comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun k => ?_)
      unfold wt
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (hq f a k)
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith [norm_nonneg a]))
    have h4 := congrFun (hh.fourierInv_fourier_eq hhi h3) y
    rw [fourierInv_wav, h2] at h4
    have h5 : ∀ k, coef φ f a k * packet φ a k y = φ (y - a) * (wav k y * coef φ f a k) := by
      intro k; rw [packet_apply]; ring
    simp only [h5]
    rw [integral_const_mul, h4]
    dsimp only [h]
    ring
  simp only [h1]
  rw [integral_const_mul, integral_sub_left_eq_self (fun x => φ x * φ x) volume y, hφ, mul_one]

/-- A tempered functional is the integral of its values on wave packets. -/
theorem slot (φ : 𝓢(E, ℂ)) (hφ : ∫ x, φ x * φ x = 1) (f : 𝓢(E, ℂ)) (l : 𝓢(E, ℂ) →ₗ[ℂ] ℂ)
    (p : Seminorm ℂ 𝓢(E, ℂ)) (hp : Continuous p) (hl : ∀ g, ‖l g‖ ≤ p g) :
    l f = ∫ z : E × E, coef φ f z.1 z.2 * l (packet φ z.1 z.2) :=
  weak_int (coef_cont φ f) (packet_cont φ) (coef_int' φ f) f (rebuild φ hφ f) l p hp hl

end Packet

section Multi
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma curry_bound {n : ℕ} (B : MultilinearMap ℂ (fun _ : Fin (n + 1) => 𝓢(E, ℂ)) ℂ)
    (p : Seminorm ℂ 𝓢(E, ℂ)) {A : ℝ} (hB : ∀ f, ‖B f‖ ≤ A * ∏ i, p (f i)) (g : 𝓢(E, ℂ))
    (t : Fin n → 𝓢(E, ℂ)) : ‖B.curryLeft g t‖ ≤ A * p g * ∏ i, p (t i) := by
  have h := hB (Fin.cons g t)
  rw [Fin.prod_univ_succ] at h
  simp only [Fin.cons_zero, Fin.cons_succ] at h
  rw [mul_assoc]
  exact h

lemma multi_cont {X : Type*} [TopologicalSpace X] (p : Seminorm ℂ 𝓢(E, ℂ)) (hp : Continuous p) :
    ∀ (n : ℕ) (B : MultilinearMap ℂ (fun _ : Fin n => 𝓢(E, ℂ)) ℂ) (A : ℝ),
      (∀ f, ‖B f‖ ≤ A * ∏ i, p (f i)) → ∀ G : X → Fin n → 𝓢(E, ℂ),
      (∀ i, Continuous fun x => G x i) → Continuous fun x => B (G x) := by
  intro n
  induction n with
  | zero => exact fun B A _ G _ => continuous_of_const fun x y => congrArg B (Subsingleton.elim _ _)
  | succ n ih =>
    intro B A hB G hG
    refine continuous_iff_continuousAt.2 fun b => ?_
    have e : ∀ x, B (G x) = B.curryLeft (G x 0 - G b 0) (Fin.tail (G x)) +
        B.curryLeft (G b 0) (Fin.tail (G x)) := by
      intro x
      rw [← MultilinearMap.add_apply, ← map_add, sub_add_cancel, MultilinearMap.curryLeft_apply,
        Fin.cons_self_tail]
    have h1 := (ih (B.curryLeft (G b 0)) (A * p (G b 0)) (curry_bound B p hB _)
      (fun x => Fin.tail (G x)) fun i => hG i.succ).tendsto b
    have h2 : Tendsto (fun x => B.curryLeft (G x 0 - G b 0) (Fin.tail (G x))) (𝓝 b) (𝓝 0) := by
      have h3 : Continuous fun x => A * p (G x 0 - G b 0) * ∏ i, p (Fin.tail (G x) i) :=
        (continuous_const.mul (hp.comp ((hG 0).sub continuous_const))).mul
          (continuous_finsetProd _ fun i _ => hp.comp (hG i.succ))
      have h4 := h3.tendsto b
      simp only [sub_self, map_zero, mul_zero, zero_mul] at h4
      exact squeeze_zero_norm (fun x => curry_bound B p hB _ _) h4
    have h5 := h2.add h1
    rw [zero_add] at h5
    have h6 : B.curryLeft (G b 0) (Fin.tail (G b)) = B (G b) := by
      rw [MultilinearMap.curryLeft_apply, Fin.cons_self_tail]
    rw [h6] at h5
    exact h5.congr fun x => (e x).symm

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The wave packets at a tuple of positions and momenta. -/
def packs (φ : 𝓢(E, ℂ)) {n : ℕ} (z : Fin n → E × E) : Fin n → 𝓢(E, ℂ) :=
  fun i => packet φ (z i).1 (z i).2

lemma packs_cont (φ : 𝓢(E, ℂ)) {n : ℕ} (i : Fin n) :
    Continuous fun z : Fin n → E × E => packs φ z i :=
  (packet_cont φ).comp (continuous_apply i)

lemma multi_int (φ : 𝓢(E, ℂ)) (p : Seminorm ℂ 𝓢(E, ℂ)) (hp : Continuous p) {n : ℕ}
    (B : MultilinearMap ℂ (fun _ : Fin n => 𝓢(E, ℂ)) ℂ) {A : ℝ}
    (hB : ∀ f, ‖B f‖ ≤ A * ∏ i, p (f i)) (f : Fin n → 𝓢(E, ℂ)) :
    Integrable fun z : Fin n → E × E =>
      (∏ i, coef φ (f i) (z i).1 (z i).2) * B (packs φ z) := by
  have h1 : Integrable fun z : Fin n → E × E =>
      ∏ i, ‖coef φ (f i) (z i).1 (z i).2‖ * p (packet φ (z i).1 (z i).2) :=
    Integrable.fintype_prod (f := fun i (z : E × E) => ‖coef φ (f i) z.1 z.2‖ *
      p (packet φ z.1 z.2)) fun i => coef_int' φ (f i) p hp
  refine (h1.const_mul A).mono' ?_ (Eventually.of_forall fun z => ?_)
  · refine Continuous.aestronglyMeasurable (Continuous.mul ?_
      (multi_cont p hp n B A hB _ (packs_cont φ)))
    exact continuous_finsetProd _ fun i _ => (coef_cont φ (f i)).comp (continuous_apply i)
  · rw [norm_mul, norm_prod, Finset.prod_mul_distrib]
    calc _ ≤ (∏ i, ‖coef φ (f i) (z i).1 (z i).2‖) * (A * ∏ i, p (packs φ z i)) :=
          mul_le_mul_of_nonneg_left (hB _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      _ = _ := by unfold packs; ring

/-- A bounded multilinear form is the integral of its values on wave packets. -/
theorem multi (φ : 𝓢(E, ℂ)) (hφ : ∫ x, φ x * φ x = 1) (p : Seminorm ℂ 𝓢(E, ℂ))
    (hp : Continuous p) : ∀ (n : ℕ) (B : MultilinearMap ℂ (fun _ : Fin n => 𝓢(E, ℂ)) ℂ) (A : ℝ),
      0 ≤ A → (∀ f, ‖B f‖ ≤ A * ∏ i, p (f i)) → ∀ f : Fin n → 𝓢(E, ℂ),
      B f = ∫ z : Fin n → E × E, (∏ i, coef φ (f i) (z i).1 (z i).2) * B (packs φ z) := by
  intro n
  induction n with
  | zero =>
    intro B A _ _ f
    have h : ∀ z : Fin 0 → E × E, (∏ i, coef φ (f i) (z i).1 (z i).2) * B (packs φ z) = B f := by
      intro z
      rw [Fin.prod_univ_zero, one_mul]
      exact congrArg B (Subsingleton.elim _ _)
    simp only [h]
    rw [volume_pi, Measure.pi_of_empty, integral_dirac]
  | succ n ih =>
    intro B A hA hB f
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E × E) 0
    have he : MeasurePreserving e.symm :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => E × E) 0).symm
    have hes : ∀ (a : E × E) (t : Fin n → E × E), e.symm (a, t) = Fin.cons a t := by
      intro a t
      rw [MeasurableEquiv.symm_apply_eq]
      exact Prod.ext rfl (funext fun j => rfl)
    let Ψ : (Fin (n + 1) → E × E) → ℂ := fun z =>
      (∏ i, coef φ (f i) (z i).1 (z i).2) * B (packs φ z)
    have hΨ : Integrable Ψ := multi_int φ p hp B hB f
    have hΨ' : Integrable fun w => Ψ (e.symm w) :=
      (he.integrable_comp_emb e.symm.measurableEmbedding).2 hΨ
    have h1 : ∫ z, Ψ z = ∫ a, ∫ t, Ψ (e.symm (a, t)) := by
      rw [← he.integral_comp' Ψ, Measure.volume_eq_prod, integral_prod _ hΨ']
    change B f = ∫ z, Ψ z
    rw [h1]
    let l : 𝓢(E, ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun g => B.curryLeft g (Fin.tail f)
        map_add' := fun g h => by rw [map_add, MultilinearMap.add_apply]
        map_smul' := fun c g => by rw [map_smul, MultilinearMap.smul_apply, RingHom.id_apply] }
    have hc : 0 ≤ A * ∏ i, p (Fin.tail f i) :=
      mul_nonneg hA (Finset.prod_nonneg fun _ _ => apply_nonneg _ _)
    let C : NNReal := ⟨A * ∏ i, p (Fin.tail f i), hc⟩
    have h2 := slot φ hφ (f 0) l (C • p) (hp.const_smul C) fun g => by
      refine (curry_bound B p hB g (Fin.tail f)).trans (le_of_eq ?_)
      change _ = (A * ∏ i, p (Fin.tail f i)) * p g
      ring
    have h3 : l (f 0) = B f := by
      change B.curryLeft (f 0) (Fin.tail f) = _
      rw [MultilinearMap.curryLeft_apply, Fin.cons_self_tail]
    rw [← h3, h2]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    dsimp only
    have h4 := ih (B.curryLeft (packet φ a.1 a.2)) (A * p (packet φ a.1 a.2))
      (mul_nonneg hA (apply_nonneg _ _)) (curry_bound B p hB _) (Fin.tail f)
    change _ * B.curryLeft (packet φ a.1 a.2) (Fin.tail f) = _
    rw [h4, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only [Ψ]
    rw [hes, Fin.prod_univ_succ, MultilinearMap.curryLeft_apply]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← mul_assoc]
    congr 2
    funext i
    refine Fin.cases rfl (fun j => rfl) i

end Multi

section Kernel

lemma one_add_sum_le {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have h1 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg fun i _ => ha i
    nlinarith [ha i, mul_nonneg (ha i) h1]

lemma pts_norm {n : ℕ} (x : Points n) : ‖x‖ ≤ ∏ i, (1 + ‖x.ofLp i‖) := by
  have h5 : x = ∑ i, PiLp.single 2 i (x.ofLp i) := by
    ext j : 1
    simp
  have h6 : ‖x‖ ≤ ∑ i, ‖x.ofLp i‖ := by
    conv_lhs => rw [h5]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [PiLp.norm_single]
  have h7 := one_add_sum_le Finset.univ (fun i => ‖x.ofLp i‖) fun i => norm_nonneg _
  linarith

/-- The derivatives of one factor. -/
lemma factor_iter {n : ℕ} (f : YangMills.TestFunction) (i : Fin n) (m : ℕ) (x : Points n) :
    ‖iteratedFDeriv ℝ m (fun x : Points n => f (x.ofLp i)) x‖ ≤ ‖iteratedFDeriv ℝ m f (x.ofLp i)‖ := by
  let L : Points n →L[ℝ] Spacetime := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => Spacetime) i
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun y => by
    rw [one_mul]; exact PiLp.norm_apply_le y i
  have h := L.iteratedFDeriv_comp_right (f.smooth m) x le_rfl
  change ‖iteratedFDeriv ℝ m (⇑f ∘ ⇑L) x‖ ≤ _
  rw [h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => hL

lemma factor_decay (f : YangMills.TestFunction) (k m : ℕ) (y : Spacetime) :
    (1 + ‖y‖) ^ k * ‖iteratedFDeriv ℝ m f y‖ ≤
      (1 + 1) ^ k * (SchwartzMap.seminorm ℂ k m f + SchwartzMap.seminorm ℂ 0 m f) := by
  have h2 := split_pow (norm_nonneg y) zero_le_one k
  rw [add_comm ‖y‖ 1] at h2
  have h3 := SchwartzMap.le_seminorm ℂ k m f y
  have h4 := iter_le f m y
  calc _ ≤ ((1 + 1) ^ k * (‖y‖ ^ k + 1)) * ‖iteratedFDeriv ℝ m f y‖ :=
        mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    _ = (1 + 1) ^ k * (‖y‖ ^ k * ‖iteratedFDeriv ℝ m f y‖ + ‖iteratedFDeriv ℝ m f y‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add h3 h4) (by positivity)

/-- The product of tests in the single variables, as a test. -/
def tensorS {n : ℕ} (f : Fin n → YangMills.TestFunction) : 𝓢(Points n, ℂ) where
  toFun := Hierarchy.tensorTest f
  smooth' := tensor_smooth f
  decay' := by
    classical
    intro k m
    let C : Fin n → ℕ → ℝ := fun i j =>
      (1 + 1) ^ k * (SchwartzMap.seminorm ℂ k j (f i) + SchwartzMap.seminorm ℂ 0 j (f i))
    refine ⟨∑ p ∈ (Finset.univ : Finset (Fin n)).sym m, ((p : Multiset (Fin n)).countPerms : ℝ) *
      ∏ i, C i ((p : Multiset (Fin n)).count i), fun x => ?_⟩
    have hs : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        ContDiff ℝ m (fun x : Points n => f i (x.ofLp i)) := fun i _ =>
      ((f i).smooth m).comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => Spacetime) i).contDiff
    have h1 := norm_iteratedFDeriv_prod_le (𝕜 := ℝ) hs (x := x) (n := m) le_rfl
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h2 : ‖x‖ ^ k ≤ ∏ i, (1 + ‖x.ofLp i‖) ^ k := by
      rw [Finset.prod_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (pts_norm x) k
    refine (mul_le_mul_of_nonneg_right h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _)).trans ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => ?_
    exact (mul_le_mul_of_nonneg_left (factor_iter (f i) i _ x) (by positivity)).trans
      (factor_decay (f i) k _ _)

lemma tensorS_apply {n : ℕ} (f : Fin n → YangMills.TestFunction) (x : Points n) :
    tensorS f x = ∏ i, f i (x.ofLp i) := rfl

/-- Fubini for products, up to the normalisation of the volume. -/
lemma pts_int (n : ℕ) : ∃ c : ℂ, c ≠ 0 ∧ ∀ f : Fin n → Spacetime → ℂ,
    ∫ x : Points n, ∏ i, f i (x.ofLp i) = c * ∏ i, ∫ y, f i y := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => Spacetime)
  let μ : Measure (Fin n → Spacetime) := (volume : Measure (Points n)).map e
  have : μ.IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  let c := Measure.addHaarScalarFactor μ (volume : Measure (Fin n → Spacetime))
  have hc : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  refine ⟨((c : ℝ) : ℂ), by exact_mod_cast hc.ne', fun f => ?_⟩
  have h1 : ∫ x : Points n, ∏ i, f i (x.ofLp i) = ∫ y, ∏ i, f i (y i) ∂μ :=
    (e.toHomeomorph.measurableEmbedding.integral_map fun y : Fin n → Spacetime => ∏ i, f i (y i)).symm
  have h2 : μ = c • (volume : Measure (Fin n → Spacetime)) :=
    Measure.isAddLeftInvariant_eq_smul _ _
  rw [h1, h2, integral_smul_nnreal_measure, integral_fintype_prod_volume_eq_prod]
  rfl

/-- The positions of a tuple of packets. -/
def posn {n : ℕ} (z : Fin n → Spacetime × Spacetime) : Points n := WithLp.toLp 2 fun i => (z i).1

/-- The momenta of a tuple of packets. -/
def momn {n : ℕ} (z : Fin n → Spacetime × Spacetime) : Points n := WithLp.toLp 2 fun i => (z i).2

lemma wav_prod {n : ℕ} (k x : Points n) : wav k x = ∏ i, wav (k.ofLp i) (x.ofLp i) := by
  unfold wav
  rw [← Complex.exp_sum, PiLp.inner_apply]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]

lemma coef_tensor {n : ℕ} {c : ℂ} (hc : ∀ f : Fin n → Spacetime → ℂ,
    ∫ x : Points n, ∏ i, f i (x.ofLp i) = c * ∏ i, ∫ y, f i y) (φ : YangMills.TestFunction)
    (f : Fin n → YangMills.TestFunction) (z : Fin n → Spacetime × Spacetime) :
    coef (tensorS fun _ => φ) (tensorS f) (posn z) (momn z) =
      c * ∏ i, coef φ (f i) (z i).1 (z i).2 := by
  unfold coef
  rw [← hc fun i y => f i y * packet φ (z i).1 (-(z i).2) y]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [packet_apply, tensorS_apply, tensorS_apply, wav_prod, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [packet_apply]
  rfl

lemma window : ∃ φ : YangMills.TestFunction, ∫ x, φ x * φ x = 1 := by
  let b : ContDiffBump (0 : Spacetime) := ⟨1, 2, one_pos, one_lt_two⟩
  have hbs : HasCompactSupport fun x => (b x : ℂ) := b.hasCompactSupport.comp_left Complex.ofReal_zero
  let g : YangMills.TestFunction :=
    hbs.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have hpos : 0 < ∫ x, b x * b x := by
    refine (b.continuous.mul b.continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (b.hasCompactSupport.mul_right) (fun x => mul_self_nonneg _) (x := 0) ?_
    have := b.pos_of_mem_ball (mem_ball_self b.rOut_pos)
    exact (mul_pos this this).ne'
  let I : ℝ := ∫ x, b x * b x
  let c : ℝ := (Real.sqrt I)⁻¹
  have hc : c * c * I = 1 := by
    have h1 : Real.sqrt I * Real.sqrt I = I := Real.mul_self_sqrt hpos.le
    have h2 : Real.sqrt I ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    dsimp only [c]
    rw [← mul_inv, h1, inv_mul_cancel₀ hpos.ne']
  refine ⟨(c : ℂ) • g, ?_⟩
  have h1 : ∀ x, ((c : ℂ) • g) x * ((c : ℂ) • g) x = ((c * c * (b x * b x) : ℝ) : ℂ) := by
    intro x
    change ((c : ℂ) * (b x : ℂ)) * ((c : ℂ) * (b x : ℂ)) = _
    push_cast
    ring
  simp only [h1]
  rw [integral_complex_ofReal, integral_const_mul]
  exact_mod_cast hc

lemma sup_cont (s : Finset (ℕ × ℕ)) :
    Continuous (⇑(s.sup (schwartzSeminormFamily ℂ Spacetime ℂ) :
      Seminorm ℂ YangMills.TestFunction)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    exact continuous_zero
  | insert i s hi ih =>
    rw [Finset.sup_insert]
    exact ((schwartz_withSeminorms ℂ Spacetime ℂ).continuous_seminorm i).sup ih

lemma coef_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (φ F G : 𝓢(E, ℂ)) (a k : E) :
    coef φ (F + G) a k = coef φ F a k + coef φ G a k := by
  unfold coef
  rw [← integral_add (prod_int F _) (prod_int G _)]
  exact integral_congr_ae (Eventually.of_forall fun x => add_mul _ _ _)

lemma coef_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (φ F : 𝓢(E, ℂ)) (c : ℂ) (a k : E) :
    coef φ (c • F) a k = c * coef φ F a k := by
  unfold coef
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => mul_assoc _ _ _)

lemma prod_weight {n : ℕ} (s : ℕ) (x : Points n) :
    ∏ i, (1 + ‖x.ofLp i‖) ^ s ≤ (1 + ‖x‖) ^ (s * n) := by
  have h : ∏ i : Fin n, (1 + ‖x.ofLp i‖) ^ s ≤ ∏ _i : Fin n, (1 + ‖x‖) ^ s :=
    Finset.prod_le_prod (fun _ _ => by positivity) fun i _ =>
      pow_le_pow_left₀ (by positivity) (by linarith [PiLp.norm_apply_le x i]) s
  refine h.trans (le_of_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]

lemma posn_cont {n : ℕ} : Continuous (posn (n := n)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (continuous_apply i).fst)

lemma momn_cont {n : ℕ} : Continuous (momn (n := n)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (continuous_apply i).snd)

lemma coef_comp {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace X] (φ F : 𝓢(E, ℂ))
    {u v : X → E} (hu : Continuous u) (hv : Continuous v) :
    Continuous fun x => coef φ F (u x) (v x) := by
  have h1 : Continuous fun x => (u x, v x) := hu.prodMk hv
  have h2 := (coef_cont φ F).comp h1
  exact h2

/-- The integrable weight of a tuple of packets. -/
def wtn {n : ℕ} (z : Fin n → Spacetime × Spacetime) : ℝ :=
  ∏ i, (wt Spacetime (z i).1 * wt Spacetime (z i).2)

lemma wtn_nonneg {n : ℕ} (z : Fin n → Spacetime × Spacetime) : 0 ≤ wtn z :=
  Finset.prod_nonneg fun i _ => by unfold wt; positivity

lemma kern_bound {n K : ℕ} (B : MultilinearMap ℂ (fun _ : Fin n => YangMills.TestFunction) ℂ)
    (p : Seminorm ℂ YangMills.TestFunction) {A D : ℝ} (hA : 0 ≤ A)
    (hB : ∀ f, ‖B f‖ ≤ A * ∏ i, p (f i)) {φ : YangMills.TestFunction} (Φ : 𝓢(Points n, ℂ))
    (hD : 0 ≤ D) (h1 : ∀ a k, p (packet φ a k) ≤ D * ((1 + ‖a‖) ^ K * (1 + ‖k‖) ^ K))
    {q : Seminorm ℂ 𝓢(Points n, ℂ)}
    (h2 : ∀ F a k, ‖coef Φ F a k‖ * ((1 + ‖a‖) ^ ((K + (Module.finrank ℝ Spacetime + 1)) * n) *
      (1 + ‖k‖) ^ ((K + (Module.finrank ℝ Spacetime + 1)) * n)) ≤ q F)
    (F : 𝓢(Points n, ℂ)) (z : Fin n → Spacetime × Spacetime) :
    ‖coef Φ F (posn z) (momn z) * B (packs φ z)‖ ≤ (A * D ^ n * wtn z) * q F := by
  have h3 : ‖B (packs φ z)‖ ≤ A * ∏ i, (D * ((1 + ‖(z i).1‖) ^ K * (1 + ‖(z i).2‖) ^ K)) :=
    (hB _).trans (mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod (fun _ _ => apply_nonneg _ _) fun i _ => h1 _ _) hA)
  have h4 : ∀ y : Spacetime, (1 + ‖y‖) ^ K = (1 + ‖y‖) ^ (K + (Module.finrank ℝ Spacetime + 1)) * wt Spacetime y := by
    intro y
    unfold wt
    rw [pow_add, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  have h5 : ∏ i, (D * ((1 + ‖(z i).1‖) ^ K * (1 + ‖(z i).2‖) ^ K)) =
      D ^ n * ((∏ i, (1 + ‖(posn z).ofLp i‖) ^ (K + (Module.finrank ℝ Spacetime + 1))) *
        (∏ i, (1 + ‖(momn z).ofLp i‖) ^ (K + (Module.finrank ℝ Spacetime + 1))) * wtn z) := by
    unfold wtn
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [h4 (z i).1, h4 (z i).2]
    change _ = (1 + ‖(z i).1‖) ^ (K + (Module.finrank ℝ Spacetime + 1)) * (1 + ‖(z i).2‖) ^ (K + (Module.finrank ℝ Spacetime + 1)) * _
    ring
  have hw0 : 0 ≤ wtn z := Finset.prod_nonneg fun i _ => by unfold wt; positivity
  have h6 : (∏ i, (1 + ‖(posn z).ofLp i‖) ^ (K + (Module.finrank ℝ Spacetime + 1))) * (∏ i, (1 + ‖(momn z).ofLp i‖) ^ (K + (Module.finrank ℝ Spacetime + 1))) ≤
      (1 + ‖posn z‖) ^ ((K + (Module.finrank ℝ Spacetime + 1)) * n) * (1 + ‖momn z‖) ^ ((K + (Module.finrank ℝ Spacetime + 1)) * n) :=
    mul_le_mul (prod_weight _ _) (prod_weight _ _)
      (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
  rw [norm_mul]
  rw [h5] at h3
  calc _ ≤ ‖coef Φ F (posn z) (momn z)‖ * (A * (D ^ n * (((1 + ‖posn z‖) ^ ((K + (Module.finrank ℝ Spacetime + 1)) * n) *
        (1 + ‖momn z‖) ^ ((K + (Module.finrank ℝ Spacetime + 1)) * n)) * wtn z))) := by
        refine mul_le_mul_of_nonneg_left (h3.trans ?_) (norm_nonneg _)
        refine mul_le_mul_of_nonneg_left ?_ hA
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hD n)
        exact mul_le_mul_of_nonneg_right h6 hw0
    _ = (A * D ^ n * wtn z) * (‖coef Φ F (posn z) (momn z)‖ * ((1 + ‖posn z‖) ^ ((K + (Module.finrank ℝ Spacetime + 1)) * n) *
        (1 + ‖momn z‖) ^ ((K + (Module.finrank ℝ Spacetime + 1)) * n))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h2 F _ _)
        (mul_nonneg (mul_nonneg hA (pow_nonneg hD n)) hw0)

/-- **The kernel theorem.** A multilinear form in the tests with a joint seminorm bound is given on
products by a tempered distribution. -/
theorem kernel (n : ℕ) (B : MultilinearMap ℂ (fun _ : Fin n => YangMills.TestFunction) ℂ)
    (hB : ∃ (A : ℝ) (j : ℕ), ∀ f : Fin n → YangMills.TestFunction,
      ‖B f‖ ≤ A * ∏ i, (Finset.Iic (j, j)).sup (schwartzSeminormFamily ℂ Spacetime ℂ) (f i)) :
    ∃ Λ : 𝓢(Points n, ℂ) →L[ℂ] ℂ, ∀ f : Fin n → YangMills.TestFunction, Λ (tensorS f) = B f := by
  obtain ⟨A₀, j, hB₀⟩ := hB
  let p : Seminorm ℂ YangMills.TestFunction :=
    (Finset.Iic (j, j)).sup (schwartzSeminormFamily ℂ Spacetime ℂ)
  have hp : Continuous p := sup_cont _
  let A : ℝ := max A₀ 0
  have hA : 0 ≤ A := le_max_right _ _
  have hB : ∀ f, ‖B f‖ ≤ A * ∏ i, p (f i) := fun f => (hB₀ f).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Finset.prod_nonneg fun _ _ => apply_nonneg _ _))
  obtain ⟨φ, hφ⟩ := window
  obtain ⟨c, hc0, hc⟩ := pts_int n
  let Φ : 𝓢(Points n, ℂ) := tensorS fun _ => φ
  obtain ⟨K, D, hD, h1⟩ := packet_growth φ p hp
  obtain ⟨q, hq, h2⟩ := coef_decay Φ ((K + (Module.finrank ℝ Spacetime + 1)) * n)
  have hw : Integrable (wtn (n := n)) := Integrable.fintype_prod
    (f := fun _ (z : Spacetime × Spacetime) => wt Spacetime z.1 * wt Spacetime z.2) fun _ => wt2_int
  have hbd : ∀ F z, ‖coef Φ F (posn z) (momn z) * B (packs φ z)‖ ≤ (A * D ^ n * wtn z) * q F :=
    fun F z => kern_bound B p hA hB Φ hD h1 h2 F z
  have hint : ∀ F, Integrable fun z => coef Φ F (posn z) (momn z) * B (packs φ z) := fun F => by
    have h3 : Continuous fun z => coef Φ F (posn z) (momn z) :=
      coef_comp Φ F posn_cont momn_cont
    exact ((hw.const_mul (A * D ^ n)).mul_const (q F)).mono'
      (h3.mul (multi_cont p hp n B A hB _ (packs_cont φ))).aestronglyMeasurable
      (Eventually.of_forall (hbd F))
  let Λ₀ : 𝓢(Points n, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun F => ∫ z, coef Φ F (posn z) (momn z) * B (packs φ z)
      map_add' := fun F G => by
        rw [← integral_add (hint F) (hint G)]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only
        rw [coef_add, add_mul]
      map_smul' := fun a F => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only
        rw [coef_smul, mul_assoc] }
  have hw1 : 0 ≤ ∫ z : Fin n → Spacetime × Spacetime, A * D ^ n * wtn z := integral_nonneg fun z =>
    mul_nonneg (mul_nonneg hA (pow_nonneg hD n)) (wtn_nonneg z)
  let C : NNReal := ⟨∫ z : Fin n → Spacetime × Spacetime, A * D ^ n * wtn z, hw1⟩
  have hΛ : Continuous Λ₀ := by
    refine lin_cont Λ₀ (C • q) (hq.const_smul C) fun F => ?_
    change ‖∫ z, coef Φ F (posn z) (momn z) * B (packs φ z)‖ ≤
      (∫ z : Fin n → Spacetime × Spacetime, A * D ^ n * wtn z) * q F
    rw [← integral_mul_const]
    exact norm_integral_le_of_norm_le ((hw.const_mul _).mul_const _) (Eventually.of_forall (hbd F))
  refine ⟨c⁻¹ • (⟨Λ₀, hΛ⟩ : 𝓢(Points n, ℂ) →L[ℂ] ℂ), fun f => ?_⟩
  change c⁻¹ * ∫ z, coef Φ (tensorS f) (posn z) (momn z) * B (packs φ z) = B f
  have h7 : ∀ z, coef Φ (tensorS f) (posn z) (momn z) * B (packs φ z) =
      c * ((∏ i, coef φ (f i) (z i).1 (z i).2) * B (packs φ z)) := by
    intro z
    rw [coef_tensor hc φ f z, mul_assoc]
  simp only [h7]
  rw [integral_const_mul, inv_mul_cancel_left₀ hc0, ← multi φ hφ p hp n B A hA hB f]

end Kernel

end OMA.YMKernel

namespace OMA.YMLaplace

section Translate
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma split_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a + b) ^ k ≤ (1 + b) ^ k * (a ^ k + 1) := by
  have h1 : a + b ≤ (1 + b) * max a 1 := by
    have h2 := le_max_left a 1
    have h3 := le_max_right a 1
    nlinarith
  refine (pow_le_pow_left₀ (by positivity) h1 k).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases max_choice a 1 with h | h
  · rw [h]; linarith
  · rw [h, one_pow]; linarith [pow_nonneg ha k]

/-- Decay of a derivative at a nearby point. -/
lemma near_decay (F : 𝓢(E, ℂ)) (k m : ℕ) {x y : E} {c : ℝ} (hc : 0 ≤ c) (h : ‖x‖ ≤ ‖y‖ + c) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ m F y‖ ≤
      (1 + c) ^ k * (SchwartzMap.seminorm ℂ k m F + SchwartzMap.seminorm ℂ 0 m F) := by
  have h1 := SchwartzMap.le_seminorm ℂ k m F y
  have h2 := SchwartzMap.le_seminorm ℂ 0 m F y
  rw [pow_zero, one_mul] at h2
  have h3 : ‖x‖ ^ k ≤ (1 + c) ^ k * (‖y‖ ^ k + 1) :=
    (pow_le_pow_left₀ (norm_nonneg x) h k).trans (split_pow (norm_nonneg y) hc k)
  calc _ ≤ ((1 + c) ^ k * (‖y‖ ^ k + 1)) * ‖iteratedFDeriv ℝ m F y‖ :=
        mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
    _ = (1 + c) ^ k * (‖y‖ ^ k * ‖iteratedFDeriv ℝ m F y‖ + ‖iteratedFDeriv ℝ m F y‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)

lemma tr_iter (F : 𝓢(E, ℂ)) (m : ℕ) (v x : E) :
    iteratedFDeriv ℝ m (⇑(SchwartzMap.compSubConstCLM ℂ v F)) x = iteratedFDeriv ℝ m F (x - v) := by
  have h : (⇑(SchwartzMap.compSubConstCLM ℂ v F) : E → ℂ) = fun x => F (x - v) := rfl
  rw [h, iteratedFDeriv_comp_sub]

/-- Translation costs a power of the distance. -/
lemma tr_semi (F : 𝓢(E, ℂ)) (k m : ℕ) (v : E) :
    SchwartzMap.seminorm ℂ k m (SchwartzMap.compSubConstCLM ℂ v F) ≤
      (1 + ‖v‖) ^ k * (SchwartzMap.seminorm ℂ k m F + SchwartzMap.seminorm ℂ 0 m F) := by
  refine SchwartzMap.seminorm_le_bound ℂ k m _ (by positivity) fun x => ?_
  rw [tr_iter]
  refine near_decay F k m (norm_nonneg v) ?_
  have := norm_add_le (x - v) v
  rwa [sub_add_cancel] at this

lemma tr_small (F : 𝓢(E, ℂ)) (k m : ℕ) (v : E) :
    SchwartzMap.seminorm ℂ k m (SchwartzMap.compSubConstCLM ℂ v F - F) ≤
      (1 + ‖v‖) ^ k * (SchwartzMap.seminorm ℂ k (m + 1) F + SchwartzMap.seminorm ℂ 0 (m + 1) F) *
        ‖v‖ := by
  refine SchwartzMap.seminorm_le_bound ℂ k m _ (by positivity) fun x => ?_
  have h6 : iteratedFDeriv ℝ m (⇑(SchwartzMap.compSubConstCLM ℂ v F - F)) x =
      iteratedFDeriv ℝ m F (x - v) - iteratedFDeriv ℝ m F x := by
    have h7 : (⇑(SchwartzMap.compSubConstCLM ℂ v F - F) : E → ℂ) =
        ⇑(SchwartzMap.compSubConstCLM ℂ v F) - ⇑F := rfl
    rw [h7, iteratedFDeriv_sub_apply ((SchwartzMap.compSubConstCLM ℂ v F).smooth m).contDiffAt
      (F.smooth m).contDiffAt, tr_iter]
  rw [h6]
  have hd : Differentiable ℝ (iteratedFDeriv ℝ m F) :=
    (F.smooth ⊤).differentiable_iteratedFDeriv (by exact_mod_cast ENat.coe_lt_top m)
  by_cases hx : ‖x‖ ^ k = 0
  · rw [hx, zero_mul]; positivity
  have hx0 : 0 < ‖x‖ ^ k := lt_of_le_of_ne (by positivity) (Ne.symm hx)
  set D := (1 + ‖v‖) ^ k * (SchwartzMap.seminorm ℂ k (m + 1) F + SchwartzMap.seminorm ℂ 0 (m + 1) F)
  have h1 := (convex_segment x (x - v)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := iteratedFDeriv ℝ m F) (C := D / ‖x‖ ^ k) (fun y _ => hd y) (fun y hy => by
      rw [norm_fderiv_iteratedFDeriv, le_div_iff₀ hx0, mul_comm]
      refine near_decay F k (m + 1) (norm_nonneg v) ?_
      have h2 : ‖x - y‖ ≤ ‖v‖ := by
        have h3 := norm_sub_le_of_mem_segment hy
        rw [sub_sub_cancel_left, norm_neg] at h3
        rwa [norm_sub_rev]
      have := norm_add_le (x - y) y
      rw [sub_add_cancel] at this
      linarith) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [sub_sub_cancel_left, norm_neg, div_mul_eq_mul_div, le_div_iff₀ hx0, mul_comm] at h1
  exact h1

lemma tr_cont (F : 𝓢(E, ℂ)) : Continuous fun v : E => SchwartzMap.compSubConstCLM ℂ v F := by
  refine continuous_iff_continuousAt.2 fun b => ?_
  refine ((schwartz_withSeminorms ℂ E ℂ).tendsto_nhds _ _).2 fun ⟨k, m⟩ ε hε => ?_
  let G := SchwartzMap.compSubConstCLM ℂ b F
  have h1 : Tendsto (fun a : E => (1 + ‖a - b‖) ^ k *
      (SchwartzMap.seminorm ℂ k (m + 1) G + SchwartzMap.seminorm ℂ 0 (m + 1) G) * ‖a - b‖)
      (𝓝 b) (𝓝 0) := by
    have : Continuous fun a : E => (1 + ‖a - b‖) ^ k *
      (SchwartzMap.seminorm ℂ k (m + 1) G + SchwartzMap.seminorm ℂ 0 (m + 1) G) * ‖a - b‖ := by
      fun_prop
    simpa using this.tendsto b
  filter_upwards [h1.eventually (gt_mem_nhds hε)] with a ha
  refine lt_of_le_of_lt ?_ ha
  have h2 : SchwartzMap.compSubConstCLM ℂ a F = SchwartzMap.compSubConstCLM ℂ (a - b) G := by
    ext x
    simp only [G, SchwartzMap.compSubConstCLM_apply]
    congr 1
    abel
  change SchwartzMap.seminorm ℂ k m (SchwartzMap.compSubConstCLM ℂ a F - G) ≤ _
  rw [h2]
  exact tr_small G k m (a - b)

/-- A tempered distribution grows at most like a power under translations. -/
lemma dist_growth (Λ : 𝓢(E, ℂ) →L[ℂ] ℂ) : ∃ (K : ℕ) (q : Seminorm ℂ 𝓢(E, ℂ)), Continuous q ∧
    ∀ v F, ‖Λ (SchwartzMap.compSubConstCLM ℂ v F)‖ ≤ (1 + ‖v‖) ^ K * q F := by
  obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ E ℂ)
    ((normSeminorm ℂ ℂ).comp Λ.toLinearMap) (continuous_norm.comp Λ.continuous)
  let q : Seminorm ℂ 𝓢(E, ℂ) := C • ∑ i ∈ s,
    (SchwartzMap.seminorm ℂ i.1 i.2 + SchwartzMap.seminorm ℂ 0 i.2)
  have hq : ∀ F, q F = C * ∑ i ∈ s,
      (SchwartzMap.seminorm ℂ i.1 i.2 F + SchwartzMap.seminorm ℂ 0 i.2 F) := by
    intro F
    have h1 : ∀ r : Finset (ℕ × ℕ), (∑ i ∈ r, (SchwartzMap.seminorm ℂ i.1 i.2 +
        SchwartzMap.seminorm ℂ 0 i.2) : Seminorm ℂ 𝓢(E, ℂ)) F =
        ∑ i ∈ r, (SchwartzMap.seminorm ℂ i.1 i.2 F + SchwartzMap.seminorm ℂ 0 i.2 F) := by
      intro r
      induction r using Finset.induction_on with
      | empty => simp
      | insert i r hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; rfl
    rw [← h1]
    rfl
  refine ⟨s.sup Prod.fst, q, ?_, fun v F => ?_⟩
  · have : (⇑q : 𝓢(E, ℂ) → ℝ) = fun F => C * ∑ i ∈ s,
      (SchwartzMap.seminorm ℂ i.1 i.2 F + SchwartzMap.seminorm ℂ 0 i.2 F) := funext hq
    rw [this]
    refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
    exact ((schwartz_withSeminorms ℂ E ℂ).continuous_seminorm (i.1, i.2)).add
      ((schwartz_withSeminorms ℂ E ℂ).continuous_seminorm (0, i.2))
  · refine (hC _).trans ?_
    rw [hq, ← mul_assoc, mul_comm _ (C : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ C.2
    refine Seminorm.finset_sup_apply_le (by positivity) fun i hi => ?_
    refine (tr_semi F i.1 i.2 v).trans ?_
    refine mul_le_mul (pow_le_pow_right₀ (by linarith [norm_nonneg v]) (Finset.le_sup hi)) ?_
      (by positivity) (by positivity)
    exact Finset.single_le_sum (f := fun i : ℕ × ℕ => SchwartzMap.seminorm ℂ i.1 i.2 F +
      SchwartzMap.seminorm ℂ 0 i.2 F) (fun _ _ => by positivity) hi

end Translate

section Mollify
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma iter_cont (F : 𝓢(E, ℂ)) (m : ℕ) : Continuous (iteratedFDeriv ℝ m F) :=
  (F.smooth ⊤).continuous_iteratedFDeriv (by exact_mod_cast le_top)

lemma iter_diff (F : 𝓢(E, ℂ)) (m : ℕ) : Differentiable ℝ (iteratedFDeriv ℝ m F) :=
  (F.smooth ⊤).differentiable_iteratedFDeriv (by exact_mod_cast ENat.coe_lt_top m)

lemma iter_le (F : 𝓢(E, ℂ)) (m : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ m F x‖ ≤ SchwartzMap.seminorm ℂ 0 m F := by
  simpa using SchwartzMap.le_seminorm ℂ 0 m F x

/-- Bounded continuous functions with values in the `m`-th derivatives. -/
def Jet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) : Type _ :=
  BoundedContinuousFunction E (E [×m]→L[ℝ] ℂ)

instance (m : ℕ) : NormedAddCommGroup (Jet E m) :=
  inferInstanceAs (NormedAddCommGroup (BoundedContinuousFunction E (E [×m]→L[ℝ] ℂ)))

instance (m : ℕ) : NormedSpace ℂ (Jet E m) :=
  inferInstanceAs (NormedSpace ℂ (BoundedContinuousFunction E (E [×m]→L[ℝ] ℂ)))

instance (m : ℕ) : CompleteSpace (Jet E m) :=
  inferInstanceAs (CompleteSpace (BoundedContinuousFunction E (E [×m]→L[ℝ] ℂ)))

/-- Evaluation at a point. -/
def Jet.ev (m : ℕ) (x : E) : Jet E m →L[ℂ] (E [×m]→L[ℝ] ℂ) :=
  BoundedContinuousFunction.evalCLM ℂ x

lemma Jet.ext {m : ℕ} {f g : Jet E m} (h : ∀ x, Jet.ev m x f = Jet.ev m x g) : f = g :=
  BoundedContinuousFunction.ext h

lemma Jet.le {m : ℕ} {f : Jet E m} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖Jet.ev m x f‖ ≤ C) : ‖f‖ ≤ C :=
  (BoundedContinuousFunction.norm_le (f := f) hC).2 h

lemma Jet.ev_le {m : ℕ} (f : Jet E m) (x : E) : ‖Jet.ev m x f‖ ≤ ‖f‖ :=
  BoundedContinuousFunction.norm_coe_le_norm f x

lemma smul_meas {X V : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : X → ℂ} {g : X → V} (hf : Continuous f) (hg : Continuous g) :
    AEStronglyMeasurable (fun x => f x • g x) μ :=
  (hf.smul hg).aestronglyMeasurable

lemma iso_int {X A B : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] (L : A ≃ₗᵢ[ℝ] B) (f : X → A) :
    L (∫ v, f v ∂μ) = ∫ v, L (f v) ∂μ :=
  (L.toContinuousLinearEquiv.integral_comp_comm f).symm

/-- A weighted derivative of a test as a bounded continuous function. -/
def jet (k m : ℕ) : 𝓢(E, ℂ) →ₗ[ℂ] Jet E m where
  toFun F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => ‖x‖ ^ k • iteratedFDeriv ℝ m F x)
    ((continuous_norm.pow k).smul (iter_cont F m)) (SchwartzMap.seminorm ℂ k m F) (fun x => by
      rw [norm_smul, norm_pow, norm_norm]
      exact SchwartzMap.le_seminorm ℂ k m F x)
  map_add' F G := by
    refine Jet.ext fun x => ?_
    change ‖x‖ ^ k • iteratedFDeriv ℝ m (⇑F + ⇑G) x = ‖x‖ ^ k • iteratedFDeriv ℝ m F x +
      ‖x‖ ^ k • iteratedFDeriv ℝ m G x
    rw [iteratedFDeriv_add_apply (F.smooth m).contDiffAt (G.smooth m).contDiffAt, smul_add]
  map_smul' c F := by
    refine Jet.ext fun x => ?_
    change ‖x‖ ^ k • iteratedFDeriv ℝ m (c • ⇑F) x = c • (‖x‖ ^ k • iteratedFDeriv ℝ m F x)
    rw [iteratedFDeriv_const_smul_apply (F.smooth m).contDiffAt, smul_comm]

lemma jet_apply (k m : ℕ) (F : 𝓢(E, ℂ)) (x : E) :
    Jet.ev m x (jet k m F) = ‖x‖ ^ k • iteratedFDeriv ℝ m F x := rfl

lemma jet_le (k m : ℕ) (F : 𝓢(E, ℂ)) : ‖jet k m F‖ ≤ SchwartzMap.seminorm ℂ k m F :=
  Jet.le (apply_nonneg _ _) fun x => by
    rw [jet_apply, norm_smul, norm_pow, norm_norm]
    exact SchwartzMap.le_seminorm ℂ k m F x

lemma le_jet (k m : ℕ) (F : 𝓢(E, ℂ)) : SchwartzMap.seminorm ℂ k m F ≤ ‖jet k m F‖ :=
  SchwartzMap.seminorm_le_bound ℂ k m F (norm_nonneg _) fun x => by
    have := Jet.ev_le (jet k m F) x
    rwa [jet_apply, norm_smul, norm_pow, norm_norm] at this

lemma jet_cont (k m : ℕ) (F : 𝓢(E, ℂ)) :
    Continuous fun v : E => jet k m (SchwartzMap.compSubConstCLM ℂ v F) := by
  refine continuous_iff_continuousAt.2 fun b => ?_
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h1 : Continuous fun v : E => SchwartzMap.seminorm ℂ k m
      (SchwartzMap.compSubConstCLM ℂ v F - SchwartzMap.compSubConstCLM ℂ b F) :=
    ((schwartz_withSeminorms ℂ E ℂ).continuous_seminorm (k, m)).comp
      ((tr_cont F).sub continuous_const)
  have h2 := h1.tendsto b
  simp only [sub_self, map_zero] at h2
  refine squeeze_zero (fun _ => norm_nonneg _) (fun v => ?_) h2
  rw [← map_sub]
  exact jet_le k m _

variable [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [SecondCountableTopology E]
  [(volume : Measure E).IsAddHaarMeasure]

lemma conv_int (f g : 𝓢(E, ℂ)) (m : ℕ) (x : E) :
    Integrable fun v => f v • iteratedFDeriv ℝ m g (x - v) := by
  refine (f.integrable.norm.mul_const (SchwartzMap.seminorm ℂ 0 m g)).mono'
    (f.continuous.smul ((iter_cont g m).comp
      (continuous_const.sub continuous_id))).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (iter_le g m _) (norm_nonneg _)

/-- The derivatives of a convolution fall on the second factor. -/
lemma conv_deriv (f g : 𝓢(E, ℂ)) (m : ℕ) :
    iteratedFDeriv ℝ m (fun x => ∫ v, f v * g (x - v)) =
      fun x => ∫ v, f v • iteratedFDeriv ℝ m g (x - v) := by
  induction m with
  | zero =>
    funext x
    rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    let L := (continuousMultilinearCurryFin0 ℝ E ℂ).symm
    change L _ = ∫ v, f v • L (g (x - v))
    refine (iso_int L fun v => f v * g (x - v)).trans (integral_congr_ae (Eventually.of_forall fun v => ?_))
    ext w
    rfl
  | succ m ih =>
    funext x
    have hd : HasFDerivAt (fun x => ∫ v, f v • iteratedFDeriv ℝ m g (x - v))
        (∫ v, f v • fderiv ℝ (iteratedFDeriv ℝ m g) (x - v)) x := by
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (s := univ)
        (F' := fun x v => f v • fderiv ℝ (iteratedFDeriv ℝ m g) (x - v))
        (bound := fun v => ‖f v‖ * SchwartzMap.seminorm ℂ 0 (m + 1) g) univ_mem
        (Eventually.of_forall fun y => (conv_int f g m y).aestronglyMeasurable) (conv_int f g m x)
        ?_ (Eventually.of_forall fun v y _ => ?_) (f.integrable.norm.mul_const _)
        (Eventually.of_forall fun v y _ => ?_)
      · have h1 : Continuous (fderiv ℝ (iteratedFDeriv ℝ m g)) := by
          rw [fderiv_iteratedFDeriv]
          exact (LinearIsometryEquiv.continuous _).comp (iter_cont g (m + 1))
        exact smul_meas f.continuous (h1.comp (continuous_const.sub continuous_id))
      · rw [norm_smul, norm_fderiv_iteratedFDeriv]
        exact mul_le_mul_of_nonneg_left (iter_le g (m + 1) _) (norm_nonneg _)
      · have h1 := (iter_diff g m (y - v)).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const v)
        exact h1.const_smul (f v)
    rw [iteratedFDeriv_succ_eq_comp_left, ih, Function.comp_apply, hd.fderiv]
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) ℂ).symm
    change L _ = ∫ v, f v • L (fderiv ℝ (iteratedFDeriv ℝ m g) (x - v))
    refine (iso_int L fun v => f v • fderiv ℝ (iteratedFDeriv ℝ m g) (x - v)).trans
      (integral_congr_ae (Eventually.of_forall fun v => ?_))
    ext w
    rfl

lemma conv_symm (f g : 𝓢(E, ℂ)) (m : ℕ) (x : E) :
    ∫ v, f v • iteratedFDeriv ℝ m g (x - v) = ∫ v, g v • iteratedFDeriv ℝ m f (x - v) := by
  have h : (fun x => ∫ v, f v * g (x - v)) = fun x => ∫ v, g v * f (x - v) := by
    funext x
    rw [← integral_sub_left_eq_self (fun v => f v * g (x - v)) volume x]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only
    rw [sub_sub_cancel, mul_comm]
  have h1 := congrFun (conv_deriv f g m) x
  rw [h, conv_deriv g f m] at h1
  exact h1.symm

lemma poly_int (f : 𝓢(E, ℂ)) (K : ℕ) : Integrable fun v => ‖f v‖ * (1 + ‖v‖) ^ K := by
  have h1 := (f.integrable.norm.const_mul ((1 + 1) ^ K)).add
    ((f.integrable_pow_mul volume K).const_mul ((1 + 1) ^ K))
  have hf := f.continuous
  refine h1.mono' (by fun_prop : Continuous fun v => ‖f v‖ * (1 + ‖v‖) ^ K).aestronglyMeasurable
    (Eventually.of_forall fun a => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h2 := split_pow (norm_nonneg a) zero_le_one K
  rw [add_comm ‖a‖ 1] at h2
  have h4 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (f a))
  simp only [Pi.add_apply]
  linarith

lemma jet_int (F φ : 𝓢(E, ℂ)) (k m : ℕ) :
    Integrable fun v => F v • jet k m (SchwartzMap.compSubConstCLM ℂ v φ) := by
  refine ((poly_int F k).mul_const (SchwartzMap.seminorm ℂ k m φ +
    SchwartzMap.seminorm ℂ 0 m φ)).mono'
    (F.continuous.smul (jet_cont k m φ)).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
  rw [norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((jet_le k m _).trans (tr_semi φ k m v)) (norm_nonneg _)

/-- Averaging the translates of a narrow bump with weight `F` gives nearly `F`. -/
lemma jet_near (F φ : 𝓢(E, ℂ)) (k m : ℕ) {η : ℝ} (hη : 0 ≤ η) (h1 : ∫ v, φ v = 1)
    (h2 : ∫ v, ‖φ v‖ = 1) (h3 : ∀ v, φ v ≠ 0 →
      SchwartzMap.seminorm ℂ k m (SchwartzMap.compSubConstCLM ℂ v F - F) ≤ η) :
    ‖(∫ v, F v • jet k m (SchwartzMap.compSubConstCLM ℂ v φ)) - jet k m F‖ ≤ η := by
  refine Jet.le hη fun x => ?_
  have e1 : Jet.ev m x (∫ v, F v • jet k m (SchwartzMap.compSubConstCLM ℂ v φ)) =
      ‖x‖ ^ k • ∫ v, φ v • iteratedFDeriv ℝ m F (x - v) := by
    have h4 := (Jet.ev m x).integral_comp_comm (jet_int F φ k m)
    refine h4.symm.trans ?_
    rw [← conv_symm F φ m x, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    change F v • (‖x‖ ^ k • iteratedFDeriv ℝ m (⇑(SchwartzMap.compSubConstCLM ℂ v φ)) x) = _
    rw [tr_iter, smul_comm]
  have e2 : iteratedFDeriv ℝ m F x = ∫ v, φ v • iteratedFDeriv ℝ m F x := by
    rw [integral_smul_const, h1, one_smul]
  rw [map_sub, e1, jet_apply]
  refine (congrArg norm (smul_sub (‖x‖ ^ k) (∫ v, φ v • iteratedFDeriv ℝ m F (x - v))
    (iteratedFDeriv ℝ m F x)).symm).trans_le ?_
  conv_lhs => rw [e2]
  rw [← integral_sub (conv_int φ F m x) (φ.integrable.smul_const _), ← integral_smul]
  have h5 : η = ∫ v, ‖φ v‖ * η := by rw [integral_mul_const, h2, one_mul]
  rw [h5]
  refine norm_integral_le_of_norm_le (φ.integrable.norm.mul_const η)
    (Eventually.of_forall fun v => ?_)
  by_cases hv : φ v = 0
  · simp [hv]
  rw [← smul_sub, smul_comm, norm_smul]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (h3 v hv)) (norm_nonneg _)
  have h6 := SchwartzMap.le_seminorm ℂ k m (SchwartzMap.compSubConstCLM ℂ v F - F) x
  have h7 : iteratedFDeriv ℝ m (⇑(SchwartzMap.compSubConstCLM ℂ v F - F)) x =
      iteratedFDeriv ℝ m F (x - v) - iteratedFDeriv ℝ m F x := by
    have h8 : (⇑(SchwartzMap.compSubConstCLM ℂ v F - F) : E → ℂ) =
        ⇑(SchwartzMap.compSubConstCLM ℂ v F) - ⇑F := rfl
    rw [h8, iteratedFDeriv_sub_apply ((SchwartzMap.compSubConstCLM ℂ v F).smooth m).contDiffAt
      (F.smooth m).contDiffAt, tr_iter]
  rw [h7] at h6
  rwa [norm_smul, norm_pow, norm_norm]

end Mollify

lemma tensor_smooth {N : ℕ} (t : Fin N → YangMills.TestFunction) :
    ContDiff ℝ ∞ (Hierarchy.tensorTest t) := by
  unfold Hierarchy.tensorTest
  refine contDiff_prod fun i _ => ?_
  exact ((t i).smooth ⊤).comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N => Spacetime) i).contDiff


section Weak
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous seminorm grows at most like a power under translations. -/
lemma semi_growth (p : Seminorm ℂ 𝓢(E, ℂ)) (hp : Continuous p) :
    ∃ (K : ℕ) (q : Seminorm ℂ 𝓢(E, ℂ)), Continuous q ∧
    ∀ v F, p (SchwartzMap.compSubConstCLM ℂ v F) ≤ (1 + ‖v‖) ^ K * q F := by
  obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ E ℂ) p hp
  let q : Seminorm ℂ 𝓢(E, ℂ) := C • ∑ i ∈ s,
    (SchwartzMap.seminorm ℂ i.1 i.2 + SchwartzMap.seminorm ℂ 0 i.2)
  have hq : ∀ F, q F = C * ∑ i ∈ s,
      (SchwartzMap.seminorm ℂ i.1 i.2 F + SchwartzMap.seminorm ℂ 0 i.2 F) := by
    intro F
    have h1 : ∀ r : Finset (ℕ × ℕ), (∑ i ∈ r, (SchwartzMap.seminorm ℂ i.1 i.2 +
        SchwartzMap.seminorm ℂ 0 i.2) : Seminorm ℂ 𝓢(E, ℂ)) F =
        ∑ i ∈ r, (SchwartzMap.seminorm ℂ i.1 i.2 F + SchwartzMap.seminorm ℂ 0 i.2 F) := by
      intro r
      induction r using Finset.induction_on with
      | empty => simp
      | insert i r hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; rfl
    rw [← h1]
    rfl
  refine ⟨s.sup Prod.fst, q, ?_, fun v F => ?_⟩
  · have : (⇑q : 𝓢(E, ℂ) → ℝ) = fun F => C * ∑ i ∈ s,
      (SchwartzMap.seminorm ℂ i.1 i.2 F + SchwartzMap.seminorm ℂ 0 i.2 F) := funext hq
    rw [this]
    refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
    exact ((schwartz_withSeminorms ℂ E ℂ).continuous_seminorm (i.1, i.2)).add
      ((schwartz_withSeminorms ℂ E ℂ).continuous_seminorm (0, i.2))
  · refine (hC _).trans ?_
    rw [hq, ← mul_assoc, mul_comm _ (C : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ C.2
    refine Seminorm.finset_sup_apply_le (by positivity) fun i hi => ?_
    refine (tr_semi F i.1 i.2 v).trans ?_
    refine mul_le_mul (pow_le_pow_right₀ (by linarith [norm_nonneg v]) (Finset.le_sup hi)) ?_
      (by positivity) (by positivity)
    exact Finset.single_le_sum (f := fun i : ℕ × ℕ => SchwartzMap.seminorm ℂ i.1 i.2 F +
      SchwartzMap.seminorm ℂ 0 i.2 F) (fun _ _ => by positivity) hi

lemma seminorm_cont (k m : ℕ) : Continuous (SchwartzMap.seminorm ℂ (E := E) (F := ℂ) k m) :=
  (schwartz_withSeminorms ℂ E ℂ).continuous_seminorm (k, m)

/-- Translation is jointly continuous. -/
lemma tr_joint {X : Type*} [TopologicalSpace X] {v : X → E} {G : X → 𝓢(E, ℂ)} (hv : Continuous v)
    (hG : Continuous G) : Continuous fun x => SchwartzMap.compSubConstCLM ℂ (v x) (G x) := by
  refine continuous_iff_continuousAt.2 fun b => ?_
  have h1 : Tendsto (fun x => SchwartzMap.compSubConstCLM ℂ (v x) (G x - G b)) (𝓝 b) (𝓝 0) := by
    refine ((schwartz_withSeminorms ℂ E ℂ).tendsto_nhds _ _).2 fun i ε hε => ?_
    obtain ⟨K, q, hq, hb⟩ := semi_growth _ ((schwartz_withSeminorms ℂ E ℂ).continuous_seminorm i)
    have h2 : Continuous fun x => (1 + ‖v x‖) ^ K * q (G x - G b) :=
      ((continuous_const.add hv.norm).pow K).mul (hq.comp (hG.sub continuous_const))
    have h3 := h2.tendsto b
    simp only [sub_self, map_zero, mul_zero] at h3
    filter_upwards [h3.eventually (gt_mem_nhds hε)] with x hx
    rw [sub_zero]
    exact (hb _ _).trans_lt hx
  have h4 := h1.add (((tr_cont (G b)).comp hv).tendsto b)
  rw [zero_add] at h4
  refine h4.congr fun x => ?_
  simp only [Function.comp_apply, map_sub, sub_add_cancel]

lemma lin_cont {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (l : 𝓢(E, ℂ) →ₗ[ℂ] V)
    (p : Seminorm ℂ 𝓢(E, ℂ)) (hp : Continuous p) (h : ∀ g, ‖l g‖ ≤ p g) : Continuous l := by
  refine continuous_iff_continuousAt.2 fun b => ?_
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h2 : Tendsto (fun g => p (g - b)) (𝓝 b) (𝓝 (p (b - b))) :=
    (hp.comp (continuous_id.sub continuous_const)).tendsto b
  rw [sub_self, map_zero] at h2
  refine squeeze_zero (fun _ => norm_nonneg _) (fun g => ?_) h2
  rw [← map_sub]
  exact h _

lemma jet_continuous (k m : ℕ) : Continuous (jet (E := E) k m) :=
  lin_cont _ _ (seminorm_cont k m) (jet_le k m)

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {μ : Measure X} {c : X → ℂ} {G : X → 𝓢(E, ℂ)}

lemma iter_param (hG : Continuous G) (m : ℕ) (y : E) :
    Continuous fun x => iteratedFDeriv ℝ m (G x) y := by
  have h1 := (Jet.ev m y).continuous.comp ((jet_continuous 0 m).comp hG)
  refine h1.congr fun x => ?_
  simp only [Function.comp_apply, jet_apply, pow_zero, one_smul]

lemma par_int (hc : Continuous c) (hG : Continuous G)
    (hi : ∀ p : Seminorm ℂ 𝓢(E, ℂ), Continuous p → Integrable (fun x => ‖c x‖ * p (G x)) μ)
    (m : ℕ) (y : E) : Integrable (fun x => c x • iteratedFDeriv ℝ m (G x) y) μ := by
  refine (hi _ (seminorm_cont 0 m)).mono' (smul_meas hc (iter_param hG m y))
    (Eventually.of_forall fun x => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (iter_le _ m _) (norm_nonneg _)

/-- Differentiation under the integral. -/
lemma par_deriv (hc : Continuous c) (hG : Continuous G)
    (hi : ∀ p : Seminorm ℂ 𝓢(E, ℂ), Continuous p → Integrable (fun x => ‖c x‖ * p (G x)) μ)
    (m : ℕ) : iteratedFDeriv ℝ m (fun y => ∫ x, c x * G x y ∂μ) =
      fun y => ∫ x, c x • iteratedFDeriv ℝ m (G x) y ∂μ := by
  induction m with
  | zero =>
    funext y
    rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    let L := (continuousMultilinearCurryFin0 ℝ E ℂ).symm
    change L _ = ∫ x, c x • L (G x y) ∂μ
    refine (iso_int L fun x => c x * G x y).trans
      (integral_congr_ae (Eventually.of_forall fun v => ?_))
    ext w
    rfl
  | succ m ih =>
    funext y
    have hd : HasFDerivAt (fun y => ∫ x, c x • iteratedFDeriv ℝ m (G x) y ∂μ)
        (∫ x, c x • fderiv ℝ (iteratedFDeriv ℝ m (G x)) y ∂μ) y := by
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (s := univ)
        (F' := fun y x => c x • fderiv ℝ (iteratedFDeriv ℝ m (G x)) y)
        (bound := fun x => ‖c x‖ * SchwartzMap.seminorm ℂ 0 (m + 1) (G x)) univ_mem
        (Eventually.of_forall fun y => (par_int hc hG hi m y).aestronglyMeasurable)
        (par_int hc hG hi m y)
        ?_ (Eventually.of_forall fun v y _ => ?_) (hi _ (seminorm_cont 0 (m + 1)))
        (Eventually.of_forall fun x y _ => ?_)
      · have h1 : Continuous fun x => fderiv ℝ (iteratedFDeriv ℝ m (G x)) y := by
          simp only [fderiv_iteratedFDeriv, Function.comp_apply]
          exact (LinearIsometryEquiv.continuous _).comp (iter_param hG (m + 1) y)
        exact smul_meas hc h1
      · rw [norm_smul, norm_fderiv_iteratedFDeriv]
        exact mul_le_mul_of_nonneg_left (iter_le _ (m + 1) _) (norm_nonneg _)
      · exact (iter_diff (G x) m y).hasFDerivAt.const_smul (c x)
    rw [iteratedFDeriv_succ_eq_comp_left, ih, Function.comp_apply, hd.fderiv]
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) ℂ).symm
    change L _ = ∫ x, c x • L (fderiv ℝ (iteratedFDeriv ℝ m (G x)) y) ∂μ
    refine (iso_int L fun x => c x • fderiv ℝ (iteratedFDeriv ℝ m (G x)) y).trans
      (integral_congr_ae (Eventually.of_forall fun v => ?_))
    ext w
    rfl

lemma int_mem {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    (K : Submodule ℂ W) (hK : IsClosed (K : Set W)) {g : X → W} (hg : Integrable g μ)
    (h : ∀ x, g x ∈ K) : ∫ x, g x ∂μ ∈ K := by
  have h2 := K.mkQL.integral_comp_comm hg
  have h3 : ∀ v, K.mkQL (g v) = 0 := fun v => (Submodule.Quotient.mk_eq_zero K).2 (h v)
  simp only [h3, integral_zero] at h2
  exact (Submodule.Quotient.mk_eq_zero K).1 h2.symm

/-- A tempered functional passes under an integral of tests. -/
theorem weak_int (hc : Continuous c) (hG : Continuous G)
    (hi : ∀ p : Seminorm ℂ 𝓢(E, ℂ), Continuous p → Integrable (fun x => ‖c x‖ * p (G x)) μ)
    (f : 𝓢(E, ℂ)) (hf : ∀ y, f y = ∫ x, c x * G x y ∂μ) (l : 𝓢(E, ℂ) →ₗ[ℂ] ℂ)
    (p : Seminorm ℂ 𝓢(E, ℂ)) (hp : Continuous p) (hl : ∀ g, ‖l g‖ ≤ p g) :
    l f = ∫ x, c x * l (G x) ∂μ := by
  obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ E ℂ) p hp
  let W := ∀ i : s, Jet E i.1.2
  let J : 𝓢(E, ℂ) →ₗ[ℂ] W := LinearMap.pi fun i : s => jet i.1.1 i.1.2
  let Γ : 𝓢(E, ℂ) →ₗ[ℂ] W × ℂ := J.prod l
  let K : Submodule ℂ (W × ℂ) := (LinearMap.range Γ).topologicalClosure
  have hff : (⇑f : E → ℂ) = fun y => ∫ x, c x * G x y ∂μ := funext hf
  have i1 : ∀ i : s, Integrable (fun x => c x • jet i.1.1 i.1.2 (G x)) μ := fun i => by
    refine (hi _ (seminorm_cont i.1.1 i.1.2)).mono'
      (smul_meas hc ((jet_continuous _ _).comp hG)) (Eventually.of_forall fun x => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (jet_le _ _ _) (norm_nonneg _)
  have i2 : Integrable (fun x => c x • J (G x)) μ := Integrable.of_eval i1
  have i3 : Integrable (fun x => c x * l (G x)) μ := by
    refine (hi p hp).mono' (smul_meas hc ((lin_cont l p hp hl).comp hG))
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hl _) (norm_nonneg _)
  have i4 : Integrable (fun x => c x • Γ (G x)) μ := i2.prodMk i3
  have hI := int_mem K (Submodule.isClosed_topologicalClosure _) i4 fun x =>
    K.smul_mem _ (Submodule.le_topologicalClosure _ ⟨G x, rfl⟩)
  have e1 : ∫ x, c x • J (G x) ∂μ = J f := by
    funext i
    have h5 : (∫ x, c x • J (G x) ∂μ) i = ∫ x, c x • jet i.1.1 i.1.2 (G x) ∂μ :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun i : s => Jet E i.1.2) i).integral_comp_comm
        i2).symm
    rw [h5]
    refine Jet.ext fun y => ?_
    refine ((Jet.ev i.1.2 y).integral_comp_comm (i1 i)).symm.trans ?_
    change _ = ‖y‖ ^ i.1.1 • iteratedFDeriv ℝ i.1.2 (⇑f) y
    rw [hff, par_deriv hc hG hi i.1.2, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    change c v • (‖y‖ ^ i.1.1 • iteratedFDeriv ℝ i.1.2 (G v) y) = _
    rw [smul_comm]
  have e2 : ∫ x, c x • Γ (G x) ∂μ = (J f, ∫ x, c x * l (G x) ∂μ) := by
    rw [← e1]
    exact integral_pair i2 i3
  rw [e2] at hI
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hC0 : (0 : ℝ) ≤ C := C.2
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ := Metric.mem_closure_iff.1 hI (ε / (C + 1)) (by positivity)
  rw [Prod.dist_eq, max_lt_iff] at hg
  have h1 : ‖J f - J g‖ < ε / (C + 1) := by rw [← dist_eq_norm]; exact hg.1
  have h2 : ‖(∫ x, c x * l (G x) ∂μ) - l g‖ < ε / (C + 1) := by rw [← dist_eq_norm]; exact hg.2
  have h3 : ‖l (f - g)‖ ≤ C * (ε / (C + 1)) := by
    refine (hl _).trans ((hC _).trans (mul_le_mul_of_nonneg_left ?_ hC0))
    refine Seminorm.finset_sup_apply_le (by positivity) fun i hi' => ?_
    refine (le_jet i.1 i.2 _).trans ?_
    rw [map_sub]
    exact (norm_le_pi_norm (J f - J g) ⟨i, hi'⟩).trans h1.le
  have h4 : l f - ∫ x, c x * l (G x) ∂μ =
      l (f - g) - ((∫ x, c x * l (G x) ∂μ) - l g) := by rw [map_sub]; ring
  rw [h4, zero_add]
  refine (norm_sub_le _ _).trans ((add_le_add h3 h2.le).trans (le_of_eq ?_))
  field_simp

end Weak

section Packet
open scoped FourierTransform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The plane wave. -/
def wav (k x : E) : ℂ := Complex.exp ((2 * Real.pi * inner ℝ k x : ℝ) * Complex.I)

lemma wav_norm (k x : E) : ‖wav k x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma wav_add (k l x : E) : wav (k + l) x = wav k x * wav l x := by
  unfold wav
  rw [← Complex.exp_add, inner_add_left]
  congr 1
  push_cast
  ring

lemma wav_comm (k x : E) : wav k x = wav x k := by unfold wav; rw [real_inner_comm]

lemma wav_neg (k x : E) : wav (-k) x = wav k (-x) := by unfold wav; rw [inner_neg_left, inner_neg_right]

lemma wav_cont (k : E) : Continuous (wav k) := by unfold wav; fun_prop

lemma fourier_wav (f : E → ℂ) (w : E) : 𝓕 f w = ∫ v, wav (-w) v * f v := by
  rw [Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  dsimp only [wav]
  rw [smul_eq_mul, inner_neg_left, real_inner_comm]
  congr 3
  ring

lemma fourierInv_wav (f : E → ℂ) (w : E) : 𝓕⁻ f w = ∫ v, wav v w * f v := by
  rw [Real.fourierInv_eq']
  rfl

/-- The wave packet: the window `φ` moved to position `a` and momentum `k`. -/
def packet (φ : 𝓢(E, ℂ)) (a k : E) : 𝓢(E, ℂ) :=
  𝓕⁻ (SchwartzMap.compSubConstCLM ℂ k (𝓕 (SchwartzMap.compSubConstCLM ℂ a φ)))

lemma packet_apply (φ : 𝓢(E, ℂ)) (a k y : E) : packet φ a k y = wav k y * φ (y - a) := by
  let h := SchwartzMap.compSubConstCLM ℂ a φ
  have h1 : packet φ a k y = ∫ v, wav v y * (𝓕 h : 𝓢(E, ℂ)) (v - k) := by
    unfold packet
    rw [SchwartzMap.fourierInv_coe, fourierInv_wav]
    rfl
  have h2 : ∫ v, wav v y * (𝓕 h : 𝓢(E, ℂ)) (v - k) = ∫ v, wav (v + k) y * (𝓕 h : 𝓢(E, ℂ)) v := by
    rw [← integral_sub_right_eq_self (fun v => wav (v + k) y * (𝓕 h : 𝓢(E, ℂ)) v) k]
    simp only [sub_add_cancel]
  have h3 : (𝓕⁻ (𝓕 h : 𝓢(E, ℂ)) : 𝓢(E, ℂ)) y = ∫ v, wav v y * (𝓕 h : 𝓢(E, ℂ)) v := by
    rw [SchwartzMap.fourierInv_coe, fourierInv_wav]
  have h4 : (𝓕⁻ (𝓕 h : 𝓢(E, ℂ)) : 𝓢(E, ℂ)) = h := FourierTransform.fourierInv_fourier_eq h
  rw [h4] at h3
  rw [h1, h2]
  have h5 : ∀ v, wav (v + k) y * (𝓕 h : 𝓢(E, ℂ)) v = wav k y * (wav v y * (𝓕 h : 𝓢(E, ℂ)) v) := by
    intro v; rw [wav_add]; ring
  simp only [h5]
  rw [integral_const_mul, ← h3]
  rfl

lemma packet_cont (φ : 𝓢(E, ℂ)) : Continuous fun z : E × E => packet φ z.1 z.2 :=
  (FourierTransform.fourierInvCLM ℂ 𝓢(E, ℂ)).continuous.comp (tr_joint continuous_snd
    ((FourierTransform.fourierCLM ℂ 𝓢(E, ℂ)).continuous.comp ((tr_cont φ).comp continuous_fst)))

lemma packet_growth (φ : 𝓢(E, ℂ)) (p : Seminorm ℂ 𝓢(E, ℂ)) (hp : Continuous p) :
    ∃ (K : ℕ) (D : ℝ), 0 ≤ D ∧ ∀ a k, p (packet φ a k) ≤ D * ((1 + ‖a‖) ^ K * (1 + ‖k‖) ^ K) := by
  let I := FourierTransform.fourierInvCLM ℂ 𝓢(E, ℂ)
  let T := FourierTransform.fourierCLM ℂ 𝓢(E, ℂ)
  obtain ⟨K, q, hq, h1⟩ := semi_growth (p.comp I.toLinearMap) (hp.comp I.continuous)
  obtain ⟨L, r, hr, h2⟩ := semi_growth (q.comp T.toLinearMap) (hq.comp T.continuous)
  refine ⟨K + L, r φ, apply_nonneg _ _, fun a k => ?_⟩
  have h3 : p (packet φ a k) ≤ (1 + ‖k‖) ^ K * q (T (SchwartzMap.compSubConstCLM ℂ a φ)) := h1 _ _
  have h4 : q (T (SchwartzMap.compSubConstCLM ℂ a φ)) ≤ (1 + ‖a‖) ^ L * r φ := h2 _ _
  have h5 : (1 + ‖k‖) ^ K ≤ (1 + ‖k‖) ^ (K + L) :=
    pow_le_pow_right₀ (by linarith [norm_nonneg k]) (by omega)
  have h6 : (1 + ‖a‖) ^ L ≤ (1 + ‖a‖) ^ (K + L) :=
    pow_le_pow_right₀ (by linarith [norm_nonneg a]) (by omega)
  have h7 : 0 ≤ r φ := apply_nonneg _ _
  calc _ ≤ (1 + ‖k‖) ^ K * ((1 + ‖a‖) ^ L * r φ) := h3.trans (by gcongr)
    _ ≤ (1 + ‖k‖) ^ (K + L) * ((1 + ‖a‖) ^ (K + L) * r φ) := by gcongr
    _ = _ := by ring

/-- The coefficient of `F` at a wave packet. -/
def coef (φ F : 𝓢(E, ℂ)) (a k : E) : ℂ := ∫ x, F x * packet φ a (-k) x

lemma prod_int (F G : 𝓢(E, ℂ)) : Integrable fun x => F x * G x := by
  refine (F.integrable.norm.mul_const (SchwartzMap.seminorm ℂ 0 0 G)).mono'
    (F.continuous.mul G.continuous).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℂ G x) (norm_nonneg _)

/-- Integration against a test, as a functional. -/
def pair (F : 𝓢(E, ℂ)) : 𝓢(E, ℂ) →ₗ[ℂ] ℂ where
  toFun G := ∫ x, F x * G x
  map_add' G H := by
    rw [← integral_add (prod_int F G) (prod_int F H)]
    exact integral_congr_ae (Eventually.of_forall fun x => mul_add _ _ _)
  map_smul' c G := by
    rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => mul_left_comm _ _ _)

lemma pair_cont (F : 𝓢(E, ℂ)) : Continuous (pair F) := by
  let C : NNReal := ⟨∫ x, ‖F x‖, integral_nonneg fun _ => norm_nonneg _⟩
  refine lin_cont _ (C • SchwartzMap.seminorm ℂ 0 0) ((seminorm_cont 0 0).const_smul C) fun G => ?_
  change ‖∫ x, F x * G x‖ ≤ (∫ x, ‖F x‖) * SchwartzMap.seminorm ℂ 0 0 G
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (F.integrable.norm.mul_const _) (Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℂ G x) (norm_nonneg _)

lemma coef_cont (φ F : 𝓢(E, ℂ)) : Continuous fun z : E × E => coef φ F z.1 z.2 := by
  have h1 : Continuous fun z : E × E => (z.1, -z.2) := by fun_prop
  have h2 := (packet_cont φ).comp h1
  exact (pair_cont F).comp h2

/-- Overlaps with a moved window decay in its position. -/
lemma overlap (φ : 𝓢(E, ℂ)) (M : ℕ) : ∃ q : Seminorm ℂ 𝓢(E, ℂ), Continuous q ∧
    ∀ (F : 𝓢(E, ℂ)) (a : E) (u : E → ℂ), (∀ x, ‖u x‖ ≤ 1) →
      ‖∫ x, F x * (u x * φ (x - a))‖ * (1 + ‖a‖) ^ M ≤ q F := by
  let I : ℝ := ∫ x, ‖φ x‖ * (1 + ‖x‖) ^ M
  have hI : 0 ≤ I := integral_nonneg fun _ => by positivity
  let C : NNReal := ⟨(1 + 1) ^ M * I, by positivity⟩
  refine ⟨C • (SchwartzMap.seminorm ℂ M 0 + SchwartzMap.seminorm ℂ 0 0),
    ((seminorm_cont M 0).add (seminorm_cont 0 0)).const_smul C, fun F a u hu => ?_⟩
  change _ ≤ ((1 + 1) ^ M * I) * (SchwartzMap.seminorm ℂ M 0 F + SchwartzMap.seminorm ℂ 0 0 F)
  set S := SchwartzMap.seminorm ℂ M 0 F + SchwartzMap.seminorm ℂ 0 0 F
  have h1 : ∀ x, ‖F x‖ * (1 + ‖x‖) ^ M ≤ (1 + 1) ^ M * S := by
    intro x
    have h2 := split_pow (norm_nonneg x) zero_le_one M
    rw [add_comm ‖x‖ 1] at h2
    have h3 := SchwartzMap.norm_pow_mul_le_seminorm ℂ F M x
    have h4 := SchwartzMap.norm_le_seminorm ℂ F x
    calc _ ≤ ‖F x‖ * ((1 + 1) ^ M * (‖x‖ ^ M + 1)) := by gcongr
      _ = (1 + 1) ^ M * (‖x‖ ^ M * ‖F x‖ + ‖F x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add h3 h4) (by positivity)
  have h5 : ∫ x, ‖φ (x - a)‖ * (1 + ‖x - a‖) ^ M = I :=
    integral_sub_right_eq_self (fun x => ‖φ x‖ * (1 + ‖x‖) ^ M) a
  have h6 : Integrable fun x => ‖φ (x - a)‖ * (1 + ‖x - a‖) ^ M :=
    (poly_int φ M).comp_sub_right a
  have h7 : ((1 + 1) ^ M * I) * S = ∫ x, (1 + 1) ^ M * S * (‖φ (x - a)‖ * (1 + ‖x - a‖) ^ M) := by
    rw [integral_const_mul, h5]; ring
  rw [h7]
  have h8 : ‖∫ x, F x * (u x * φ (x - a))‖ * (1 + ‖a‖) ^ M =
      ‖∫ x, (((1 + ‖a‖) ^ M : ℝ) : ℂ) * (F x * (u x * φ (x - a)))‖ := by
    rw [integral_const_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_comm]
  rw [h8]
  refine norm_integral_le_of_norm_le (h6.const_mul _) (Eventually.of_forall fun x => ?_)
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h9 : 1 + ‖a‖ ≤ (1 + ‖x‖) * (1 + ‖x - a‖) := by
    have := norm_sub_le x (x - a)
    rw [sub_sub_cancel] at this
    nlinarith [norm_nonneg x, norm_nonneg (x - a), mul_nonneg (norm_nonneg x) (norm_nonneg (x - a))]
  calc _ ≤ ((1 + ‖x‖) * (1 + ‖x - a‖)) ^ M * (‖F x‖ * (1 * ‖φ (x - a)‖)) := by
        gcongr; exact hu x
    _ = (‖F x‖ * (1 + ‖x‖) ^ M) * (‖φ (x - a)‖ * (1 + ‖x - a‖) ^ M) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (h1 x) (by positivity)

lemma fourier_tr (φ : 𝓢(E, ℂ)) (a w : E) :
    (𝓕 (SchwartzMap.compSubConstCLM ℂ a φ) : 𝓢(E, ℂ)) w = wav (-w) a * (𝓕 φ : 𝓢(E, ℂ)) w := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, fourier_wav, fourier_wav,
    ← integral_const_mul, ← integral_sub_right_eq_self (fun v => wav (-w) a * (wav (-w) v * φ v)) a]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  dsimp only
  rw [← mul_assoc, wav_comm (-w) a, wav_comm (-w) (v - a), ← wav_add, add_sub_cancel, wav_comm]
  rfl

/-- The coefficients decay in position and in momentum. -/
lemma coef_decay (φ : 𝓢(E, ℂ)) (M : ℕ) : ∃ q : Seminorm ℂ 𝓢(E, ℂ), Continuous q ∧
    ∀ F a k, ‖coef φ F a k‖ * ((1 + ‖a‖) ^ M * (1 + ‖k‖) ^ M) ≤ q F := by
  let I := FourierTransform.fourierInvCLM ℂ 𝓢(E, ℂ)
  obtain ⟨q1, hq1, h1⟩ := overlap φ (2 * M)
  obtain ⟨q2, hq2, h2⟩ := overlap (𝓕 φ : 𝓢(E, ℂ)) (2 * M)
  refine ⟨q1 + q2.comp I.toLinearMap, hq1.add (hq2.comp I.continuous), fun F a k => ?_⟩
  change _ ≤ q1 F + q2 (I F)
  have h3 : ‖coef φ F a k‖ * (1 + ‖a‖) ^ (2 * M) ≤ q1 F := by
    have := h1 F a (fun x => wav (-k) x) fun x => (wav_norm _ _).le
    unfold coef
    simpa only [packet_apply] using this
  have h4 : ‖coef φ F a k‖ * (1 + ‖k‖) ^ (2 * M) ≤ q2 (I F) := by
    have h5 := h2 (I F) (-k) (fun x => wav (-(x - -k)) a) fun x => (wav_norm _ _).le
    rw [norm_neg] at h5
    have h6 : coef φ F a k = ∫ x, I F x * (wav (-(x - -k)) a * (𝓕 φ : 𝓢(E, ℂ)) (x - -k)) := by
      have h7 : (𝓕 (I F) : 𝓢(E, ℂ)) = F := FourierTransform.fourier_fourierInv_eq F
      have h8 := SchwartzMap.integral_fourier_mul_eq (I F) (packet φ a (-k))
      rw [h7] at h8
      refine h8.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
      dsimp only
      have h9 : (𝓕 (packet φ a (-k)) : 𝓢(E, ℂ)) = SchwartzMap.compSubConstCLM ℂ (-k)
          (𝓕 (SchwartzMap.compSubConstCLM ℂ a φ)) := FourierTransform.fourier_fourierInv_eq _
      rw [h9, SchwartzMap.compSubConstCLM_apply, fourier_tr]
    rw [h6]
    exact h5
  have h10 := norm_nonneg (coef φ F a k)
  rw [pow_mul'] at h3 h4
  nlinarith [mul_nonneg h10 (sq_nonneg ((1 + ‖a‖) ^ M - (1 + ‖k‖) ^ M)),
    apply_nonneg q1 F, apply_nonneg q2 (I F)]

/-- An integrable weight. -/
def wt (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : E) : ℝ :=
  ((1 + ‖x‖) ^ (Module.finrank ℝ E + 1))⁻¹

lemma wt_int : Integrable (wt E) := by
  have h := integrable_one_add_norm (E := E) (μ := volume) (r := (Module.finrank ℝ E + 1 : ℕ))
    (by push_cast; linarith)
  refine h.congr (Eventually.of_forall fun x => ?_)
  dsimp only [wt]
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]

lemma wt2_int : Integrable fun z : E × E => wt E z.1 * wt E z.2 := wt_int.mul_prod wt_int

/-- Coefficients against anything of polynomial growth. -/
lemma coef_int (φ : 𝓢(E, ℂ)) (p : Seminorm ℂ 𝓢(E, ℂ)) (hp : Continuous p) (F : 𝓢(E, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : E × E, ‖coef φ F z.1 z.2‖ * p (packet φ z.1 z.2) ≤
      C * (wt E z.1 * wt E z.2) := by
  obtain ⟨K, D, hD, h1⟩ := packet_growth φ p hp
  obtain ⟨q, _, h2⟩ := coef_decay φ (K + (Module.finrank ℝ E + 1))
  refine ⟨q F * D, mul_nonneg (apply_nonneg _ _) hD, fun z => ?_⟩
  have h3 := h2 F z.1 z.2
  have h4 := h1 z.1 z.2
  unfold wt
  rw [← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc _ ≤ ‖coef φ F z.1 z.2‖ * (D * ((1 + ‖z.1‖) ^ K * (1 + ‖z.2‖) ^ K)) *
        ((1 + ‖z.1‖) ^ (Module.finrank ℝ E + 1) * (1 + ‖z.2‖) ^ (Module.finrank ℝ E + 1)) := by
        gcongr
    _ = ‖coef φ F z.1 z.2‖ * ((1 + ‖z.1‖) ^ (K + (Module.finrank ℝ E + 1)) *
        (1 + ‖z.2‖) ^ (K + (Module.finrank ℝ E + 1))) * D := by rw [pow_add, pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 hD

lemma coef_int' (φ : 𝓢(E, ℂ)) (F : 𝓢(E, ℂ)) (p : Seminorm ℂ 𝓢(E, ℂ)) (hp : Continuous p) :
    Integrable fun z : E × E => ‖coef φ F z.1 z.2‖ * p (packet φ z.1 z.2) := by
  obtain ⟨C, _, h⟩ := coef_int φ p hp F
  refine (wt2_int.const_mul C).mono' ((coef_cont φ F).norm.mul
    (hp.comp (packet_cont φ))).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (apply_nonneg _ _))]
  exact h z

/-- A test is the integral of its wave packets. -/
lemma rebuild (φ : 𝓢(E, ℂ)) (hφ : ∫ x, φ x * φ x = 1) (f : 𝓢(E, ℂ)) (y : E) :
    f y = ∫ z : E × E, coef φ f z.1 z.2 * packet φ z.1 z.2 y := by
  have hi : Integrable fun z : E × E => coef φ f z.1 z.2 * packet φ z.1 z.2 y := by
    refine (coef_int' φ f _ (seminorm_cont 0 0)).mono' ((coef_cont φ f).mul ?_).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    · simp only [packet_apply]
      have := φ.continuous
      unfold wav
      fun_prop
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℂ _ y) (norm_nonneg _)
  rw [Measure.volume_eq_prod, integral_prod _ hi]
  have h1 : ∀ a, ∫ k, coef φ f a k * packet φ a k y = f y * (φ (y - a) * φ (y - a)) := by
    intro a
    let h : E → ℂ := fun x => f x * φ (x - a)
    have hh : Continuous h := f.continuous.mul (φ.continuous.comp (continuous_id.sub continuous_const))
    have hhi : Integrable h := prod_int f (SchwartzMap.compSubConstCLM ℂ a φ)
    have h2 : 𝓕 h = fun k => coef φ f a k := by
      funext k
      rw [fourier_wav]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only [h]
      rw [packet_apply]
      ring
    have h3 : Integrable (𝓕 h) := by
      rw [h2]
      obtain ⟨q, _, hq⟩ := coef_decay φ (Module.finrank ℝ E + 1)
      refine (wt_int.const_mul (q f)).mono' ((coef_cont φ f).comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun k => ?_)
      unfold wt
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (hq f a k)
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith [norm_nonneg a]))
    have h4 := congrFun (hh.fourierInv_fourier_eq hhi h3) y
    rw [fourierInv_wav, h2] at h4
    have h5 : ∀ k, coef φ f a k * packet φ a k y = φ (y - a) * (wav k y * coef φ f a k) := by
      intro k; rw [packet_apply]; ring
    simp only [h5]
    rw [integral_const_mul, h4]
    dsimp only [h]
    ring
  simp only [h1]
  rw [integral_const_mul, integral_sub_left_eq_self (fun x => φ x * φ x) volume y, hφ, mul_one]

/-- A tempered functional is the integral of its values on wave packets. -/
theorem slot (φ : 𝓢(E, ℂ)) (hφ : ∫ x, φ x * φ x = 1) (f : 𝓢(E, ℂ)) (l : 𝓢(E, ℂ) →ₗ[ℂ] ℂ)
    (p : Seminorm ℂ 𝓢(E, ℂ)) (hp : Continuous p) (hl : ∀ g, ‖l g‖ ≤ p g) :
    l f = ∫ z : E × E, coef φ f z.1 z.2 * l (packet φ z.1 z.2) :=
  weak_int (coef_cont φ f) (packet_cont φ) (coef_int' φ f) f (rebuild φ hφ f) l p hp hl

end Packet

section Multi
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma curry_bound {n : ℕ} (B : MultilinearMap ℂ (fun _ : Fin (n + 1) => 𝓢(E, ℂ)) ℂ)
    (p : Seminorm ℂ 𝓢(E, ℂ)) {A : ℝ} (hB : ∀ f, ‖B f‖ ≤ A * ∏ i, p (f i)) (g : 𝓢(E, ℂ))
    (t : Fin n → 𝓢(E, ℂ)) : ‖B.curryLeft g t‖ ≤ A * p g * ∏ i, p (t i) := by
  have h := hB (Fin.cons g t)
  rw [Fin.prod_univ_succ] at h
  simp only [Fin.cons_zero, Fin.cons_succ] at h
  rw [mul_assoc]
  exact h

lemma multi_cont {X : Type*} [TopologicalSpace X] (p : Seminorm ℂ 𝓢(E, ℂ)) (hp : Continuous p) :
    ∀ (n : ℕ) (B : MultilinearMap ℂ (fun _ : Fin n => 𝓢(E, ℂ)) ℂ) (A : ℝ),
      (∀ f, ‖B f‖ ≤ A * ∏ i, p (f i)) → ∀ G : X → Fin n → 𝓢(E, ℂ),
      (∀ i, Continuous fun x => G x i) → Continuous fun x => B (G x) := by
  intro n
  induction n with
  | zero => exact fun B A _ G _ => continuous_of_const fun x y => congrArg B (Subsingleton.elim _ _)
  | succ n ih =>
    intro B A hB G hG
    refine continuous_iff_continuousAt.2 fun b => ?_
    have e : ∀ x, B (G x) = B.curryLeft (G x 0 - G b 0) (Fin.tail (G x)) +
        B.curryLeft (G b 0) (Fin.tail (G x)) := by
      intro x
      rw [← MultilinearMap.add_apply, ← map_add, sub_add_cancel, MultilinearMap.curryLeft_apply,
        Fin.cons_self_tail]
    have h1 := (ih (B.curryLeft (G b 0)) (A * p (G b 0)) (curry_bound B p hB _)
      (fun x => Fin.tail (G x)) fun i => hG i.succ).tendsto b
    have h2 : Tendsto (fun x => B.curryLeft (G x 0 - G b 0) (Fin.tail (G x))) (𝓝 b) (𝓝 0) := by
      have h3 : Continuous fun x => A * p (G x 0 - G b 0) * ∏ i, p (Fin.tail (G x) i) :=
        (continuous_const.mul (hp.comp ((hG 0).sub continuous_const))).mul
          (continuous_finsetProd _ fun i _ => hp.comp (hG i.succ))
      have h4 := h3.tendsto b
      simp only [sub_self, map_zero, mul_zero, zero_mul] at h4
      exact squeeze_zero_norm (fun x => curry_bound B p hB _ _) h4
    have h5 := h2.add h1
    rw [zero_add] at h5
    have h6 : B.curryLeft (G b 0) (Fin.tail (G b)) = B (G b) := by
      rw [MultilinearMap.curryLeft_apply, Fin.cons_self_tail]
    rw [h6] at h5
    exact h5.congr fun x => (e x).symm

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The wave packets at a tuple of positions and momenta. -/
def packs (φ : 𝓢(E, ℂ)) {n : ℕ} (z : Fin n → E × E) : Fin n → 𝓢(E, ℂ) :=
  fun i => packet φ (z i).1 (z i).2

lemma packs_cont (φ : 𝓢(E, ℂ)) {n : ℕ} (i : Fin n) :
    Continuous fun z : Fin n → E × E => packs φ z i :=
  (packet_cont φ).comp (continuous_apply i)

end Multi

section Kernel

lemma one_add_sum_le {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have h1 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg fun i _ => ha i
    nlinarith [ha i, mul_nonneg (ha i) h1]

lemma pts_norm {n : ℕ} (x : Points n) : ‖x‖ ≤ ∏ i, (1 + ‖x.ofLp i‖) := by
  have h5 : x = ∑ i, PiLp.single 2 i (x.ofLp i) := by
    ext j : 1
    simp
  have h6 : ‖x‖ ≤ ∑ i, ‖x.ofLp i‖ := by
    conv_lhs => rw [h5]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [PiLp.norm_single]
  have h7 := one_add_sum_le Finset.univ (fun i => ‖x.ofLp i‖) fun i => norm_nonneg _
  linarith

/-- The derivatives of one factor. -/
lemma factor_iter {n : ℕ} (f : YangMills.TestFunction) (i : Fin n) (m : ℕ) (x : Points n) :
    ‖iteratedFDeriv ℝ m (fun x : Points n => f (x.ofLp i)) x‖ ≤ ‖iteratedFDeriv ℝ m f (x.ofLp i)‖ := by
  let L : Points n →L[ℝ] Spacetime := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => Spacetime) i
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun y => by
    rw [one_mul]; exact PiLp.norm_apply_le y i
  have h := L.iteratedFDeriv_comp_right (f.smooth m) x le_rfl
  change ‖iteratedFDeriv ℝ m (⇑f ∘ ⇑L) x‖ ≤ _
  rw [h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => hL

lemma factor_decay (f : YangMills.TestFunction) (k m : ℕ) (y : Spacetime) :
    (1 + ‖y‖) ^ k * ‖iteratedFDeriv ℝ m f y‖ ≤
      (1 + 1) ^ k * (SchwartzMap.seminorm ℂ k m f + SchwartzMap.seminorm ℂ 0 m f) := by
  have h2 := split_pow (norm_nonneg y) zero_le_one k
  rw [add_comm ‖y‖ 1] at h2
  have h3 := SchwartzMap.le_seminorm ℂ k m f y
  have h4 := iter_le f m y
  calc _ ≤ ((1 + 1) ^ k * (‖y‖ ^ k + 1)) * ‖iteratedFDeriv ℝ m f y‖ :=
        mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    _ = (1 + 1) ^ k * (‖y‖ ^ k * ‖iteratedFDeriv ℝ m f y‖ + ‖iteratedFDeriv ℝ m f y‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add h3 h4) (by positivity)

/-- The product of tests in the single variables, as a test. -/
def tensorS {n : ℕ} (f : Fin n → YangMills.TestFunction) : 𝓢(Points n, ℂ) where
  toFun := Hierarchy.tensorTest f
  smooth' := tensor_smooth f
  decay' := by
    classical
    intro k m
    let C : Fin n → ℕ → ℝ := fun i j =>
      (1 + 1) ^ k * (SchwartzMap.seminorm ℂ k j (f i) + SchwartzMap.seminorm ℂ 0 j (f i))
    refine ⟨∑ p ∈ (Finset.univ : Finset (Fin n)).sym m, ((p : Multiset (Fin n)).countPerms : ℝ) *
      ∏ i, C i ((p : Multiset (Fin n)).count i), fun x => ?_⟩
    have hs : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        ContDiff ℝ m (fun x : Points n => f i (x.ofLp i)) := fun i _ =>
      ((f i).smooth m).comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => Spacetime) i).contDiff
    have h1 := norm_iteratedFDeriv_prod_le (𝕜 := ℝ) hs (x := x) (n := m) le_rfl
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h2 : ‖x‖ ^ k ≤ ∏ i, (1 + ‖x.ofLp i‖) ^ k := by
      rw [Finset.prod_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (pts_norm x) k
    refine (mul_le_mul_of_nonneg_right h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _)).trans ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => ?_
    exact (mul_le_mul_of_nonneg_left (factor_iter (f i) i _ x) (by positivity)).trans
      (factor_decay (f i) k _ _)

lemma tensorS_apply {n : ℕ} (f : Fin n → YangMills.TestFunction) (x : Points n) :
    tensorS f x = ∏ i, f i (x.ofLp i) := rfl

/-- Fubini for products, up to the normalisation of the volume. -/
lemma pts_int (n : ℕ) : ∃ c : ℂ, c ≠ 0 ∧ ∀ f : Fin n → Spacetime → ℂ,
    ∫ x : Points n, ∏ i, f i (x.ofLp i) = c * ∏ i, ∫ y, f i y := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => Spacetime)
  let μ : Measure (Fin n → Spacetime) := (volume : Measure (Points n)).map e
  have : μ.IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  let c := Measure.addHaarScalarFactor μ (volume : Measure (Fin n → Spacetime))
  have hc : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  refine ⟨((c : ℝ) : ℂ), by exact_mod_cast hc.ne', fun f => ?_⟩
  have h1 : ∫ x : Points n, ∏ i, f i (x.ofLp i) = ∫ y, ∏ i, f i (y i) ∂μ :=
    (e.toHomeomorph.measurableEmbedding.integral_map fun y : Fin n → Spacetime => ∏ i, f i (y i)).symm
  have h2 : μ = c • (volume : Measure (Fin n → Spacetime)) :=
    Measure.isAddLeftInvariant_eq_smul _ _
  rw [h1, h2, integral_smul_nnreal_measure, integral_fintype_prod_volume_eq_prod]
  rfl

/-- The positions of a tuple of packets. -/
def posn {n : ℕ} (z : Fin n → Spacetime × Spacetime) : Points n := WithLp.toLp 2 fun i => (z i).1

/-- The momenta of a tuple of packets. -/
def momn {n : ℕ} (z : Fin n → Spacetime × Spacetime) : Points n := WithLp.toLp 2 fun i => (z i).2

lemma wav_prod {n : ℕ} (k x : Points n) : wav k x = ∏ i, wav (k.ofLp i) (x.ofLp i) := by
  unfold wav
  rw [← Complex.exp_sum, PiLp.inner_apply]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]

lemma coef_tensor {n : ℕ} {c : ℂ} (hc : ∀ f : Fin n → Spacetime → ℂ,
    ∫ x : Points n, ∏ i, f i (x.ofLp i) = c * ∏ i, ∫ y, f i y) (φ : YangMills.TestFunction)
    (f : Fin n → YangMills.TestFunction) (z : Fin n → Spacetime × Spacetime) :
    coef (tensorS fun _ => φ) (tensorS f) (posn z) (momn z) =
      c * ∏ i, coef φ (f i) (z i).1 (z i).2 := by
  unfold coef
  rw [← hc fun i y => f i y * packet φ (z i).1 (-(z i).2) y]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [packet_apply, tensorS_apply, tensorS_apply, wav_prod, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [packet_apply]
  rfl

lemma window : ∃ φ : YangMills.TestFunction, ∫ x, φ x * φ x = 1 := by
  let b : ContDiffBump (0 : Spacetime) := ⟨1, 2, one_pos, one_lt_two⟩
  have hbs : HasCompactSupport fun x => (b x : ℂ) := b.hasCompactSupport.comp_left Complex.ofReal_zero
  let g : YangMills.TestFunction :=
    hbs.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have hpos : 0 < ∫ x, b x * b x := by
    refine (b.continuous.mul b.continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (b.hasCompactSupport.mul_right) (fun x => mul_self_nonneg _) (x := 0) ?_
    have := b.pos_of_mem_ball (mem_ball_self b.rOut_pos)
    exact (mul_pos this this).ne'
  let I : ℝ := ∫ x, b x * b x
  let c : ℝ := (Real.sqrt I)⁻¹
  have hc : c * c * I = 1 := by
    have h1 : Real.sqrt I * Real.sqrt I = I := Real.mul_self_sqrt hpos.le
    have h2 : Real.sqrt I ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    dsimp only [c]
    rw [← mul_inv, h1, inv_mul_cancel₀ hpos.ne']
  refine ⟨(c : ℂ) • g, ?_⟩
  have h1 : ∀ x, ((c : ℂ) • g) x * ((c : ℂ) • g) x = ((c * c * (b x * b x) : ℝ) : ℂ) := by
    intro x
    change ((c : ℂ) * (b x : ℂ)) * ((c : ℂ) * (b x : ℂ)) = _
    push_cast
    ring
  simp only [h1]
  rw [integral_complex_ofReal, integral_const_mul]
  exact_mod_cast hc

lemma sup_cont (s : Finset (ℕ × ℕ)) :
    Continuous (⇑(s.sup (schwartzSeminormFamily ℂ Spacetime ℂ) :
      Seminorm ℂ YangMills.TestFunction)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    exact continuous_zero
  | insert i s hi ih =>
    rw [Finset.sup_insert]
    exact ((schwartz_withSeminorms ℂ Spacetime ℂ).continuous_seminorm i).sup ih

lemma coef_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (φ F G : 𝓢(E, ℂ)) (a k : E) :
    coef φ (F + G) a k = coef φ F a k + coef φ G a k := by
  unfold coef
  rw [← integral_add (prod_int F _) (prod_int G _)]
  exact integral_congr_ae (Eventually.of_forall fun x => add_mul _ _ _)

lemma coef_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (φ F : 𝓢(E, ℂ)) (c : ℂ) (a k : E) :
    coef φ (c • F) a k = c * coef φ F a k := by
  unfold coef
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => mul_assoc _ _ _)

lemma prod_weight {n : ℕ} (s : ℕ) (x : Points n) :
    ∏ i, (1 + ‖x.ofLp i‖) ^ s ≤ (1 + ‖x‖) ^ (s * n) := by
  have h : ∏ i : Fin n, (1 + ‖x.ofLp i‖) ^ s ≤ ∏ _i : Fin n, (1 + ‖x‖) ^ s :=
    Finset.prod_le_prod (fun _ _ => by positivity) fun i _ =>
      pow_le_pow_left₀ (by positivity) (by linarith [PiLp.norm_apply_le x i]) s
  refine h.trans (le_of_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]

lemma posn_cont {n : ℕ} : Continuous (posn (n := n)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (continuous_apply i).fst)

lemma momn_cont {n : ℕ} : Continuous (momn (n := n)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (continuous_apply i).snd)

lemma coef_comp {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace X] (φ F : 𝓢(E, ℂ))
    {u v : X → E} (hu : Continuous u) (hv : Continuous v) :
    Continuous fun x => coef φ F (u x) (v x) := by
  have h1 : Continuous fun x => (u x, v x) := hu.prodMk hv
  have h2 := (coef_cont φ F).comp h1
  exact h2

end Kernel

section Bounds
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Derivatives up to order `m` are bounded on `S` by `A N ^ j W`. -/
def Bd (m : ℕ) (S : Set E) (g : E → ℂ) (A N : ℝ) (W : E → ℝ) : Prop :=
  ∀ j ≤ m, ∀ x ∈ S, ‖iteratedFDeriv ℝ j g x‖ ≤ A * N ^ j * W x

lemma Bd.mul {m : ℕ} {S : Set E} {g₁ g₂ : E → ℂ} {A₁ A₂ N₁ N₂ : ℝ} {W₁ W₂ : E → ℝ}
    (s₁ : ContDiff ℝ ∞ g₁) (s₂ : ContDiff ℝ ∞ g₂) (h₁ : Bd m S g₁ A₁ N₁ W₁) (h₂ : Bd m S g₂ A₂ N₂ W₂)
    (hA₁ : 0 ≤ A₁) (hN₁ : 0 ≤ N₁) (hW₁ : ∀ x, 0 ≤ W₁ x) :
    Bd m S (fun x => g₁ x * g₂ x) (A₁ * A₂) (N₁ + N₂) (fun x => W₁ x * W₂ x) := by
  intro j hj x hx
  refine (norm_iteratedFDeriv_mul_le (N := ∞) s₁ s₂ x (by exact_mod_cast le_top)).trans ?_
  have h : ∀ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i g₁ x‖ *
      ‖iteratedFDeriv ℝ (j - i) g₂ x‖ ≤
      (A₁ * A₂ * (W₁ x * W₂ x)) * (N₁ ^ i * N₂ ^ (j - i) * j.choose i) := by
    intro i hi
    have hi' : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have a := h₁ i (hi'.trans hj) x hx
    have b := h₂ (j - i) ((Nat.sub_le _ _).trans hj) x hx
    have e := mul_le_mul a b (norm_nonneg _) (by have := hW₁ x; positivity)
    calc _ = (j.choose i : ℝ) * (‖iteratedFDeriv ℝ i g₁ x‖ * ‖iteratedFDeriv ℝ (j - i) g₂ x‖) := by ring
      _ ≤ (j.choose i : ℝ) * _ := mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _)
      _ = _ := by ring
  refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, ← add_pow]
  ring

lemma Bd.mono {m : ℕ} {S : Set E} {g : E → ℂ} {A N A' N' : ℝ} {W W' : E → ℝ} (h : Bd m S g A N W)
    (hA : 0 ≤ A) (hN : 0 ≤ N) (hW : ∀ x, 0 ≤ W x) (hA' : A ≤ A') (hN' : N ≤ N')
    (hW' : ∀ x ∈ S, W x ≤ W' x) : Bd m S g A' N' W' := by
  intro j hj x hx
  refine (h j hj x hx).trans ?_
  exact mul_le_mul (mul_le_mul hA' (pow_le_pow_left₀ hN hN' j) (by positivity) (hA.trans hA'))
    (hW' x hx) (hW x) (mul_nonneg (hA.trans hA') (pow_nonneg (hN.trans hN') j))

/-- The derivatives of an exponential. -/
lemma exp_iter (c : E →L[ℝ] ℂ) (j : ℕ) : ∃ M : E [×j]→L[ℝ] ℂ, ‖M‖ ≤ ‖c‖ ^ j ∧
    ∀ x, iteratedFDeriv ℝ j (fun x => Complex.exp (c x)) x = Complex.exp (c x) • M := by
  induction j with
  | zero =>
    refine ⟨ContinuousMultilinearMap.constOfIsEmpty ℝ _ (1 : ℂ), ?_, fun x => ?_⟩
    · rw [ContinuousMultilinearMap.norm_constOfIsEmpty, norm_one, pow_zero]
    · ext v
      simp
  | succ j ih =>
    obtain ⟨M, hM, h⟩ := ih
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) ℂ).symm
    refine ⟨L (c.smulRight M), ?_, fun x => ?_⟩
    · rw [LinearIsometryEquiv.norm_map]
      refine (c.smulRight M).opNorm_le_bound (by positivity) fun v => ?_
      rw [ContinuousLinearMap.smulRight_apply, norm_smul, pow_succ]
      calc _ ≤ (‖c‖ * ‖v‖) * ‖c‖ ^ j :=
            mul_le_mul (c.le_opNorm v) hM (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · have hf : iteratedFDeriv ℝ j (fun x => Complex.exp (c x)) = fun x => Complex.exp (c x) • M :=
        funext h
      have hd : HasFDerivAt (fun x => Complex.exp (c x) • M)
          ((Complex.exp (c x) • c).smulRight M) x := (c.hasFDerivAt.cexp).smul_const M
      rw [iteratedFDeriv_succ_eq_comp_left, hf, Function.comp_apply, hd.fderiv]
      ext v
      change (Complex.exp (c x) * c (v 0)) * M _ = Complex.exp (c x) * (c (v 0) * M _)
      ring

lemma exp_smooth (c : E →L[ℝ] ℂ) : ContDiff ℝ ∞ (fun x => Complex.exp (c x)) := c.contDiff.cexp

lemma exp_Bd (m : ℕ) (S : Set E) (c : E →L[ℝ] ℂ) :
    Bd m S (fun x => Complex.exp (c x)) 1 ‖c‖ (fun x => Real.exp (c x).re) := by
  intro j _ x _
  obtain ⟨M, hM, h⟩ := exp_iter c j
  rw [h, norm_smul, Complex.norm_exp, one_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hM (Real.exp_pos _).le

/-- The second order remainder of an exponential. -/
lemma rem_Bd (m : ℕ) (S : Set E) (l : E →L[ℝ] ℂ) {h : ℂ} (hh : ‖h‖ ≤ 1) :
    Bd m S (fun x => Complex.exp (h * l x) - 1 - h * l x) (‖h‖ ^ 2) (1 + ‖l‖)
      (fun x => (1 + ‖l x‖) ^ 2 * Real.exp (‖h‖ * ‖l x‖)) := by
  intro j _ x _
  let c : E →L[ℝ] ℂ := h • l
  have hc : ∀ y, c y = h * l y := fun _ => rfl
  have hcn : ‖c‖ = ‖h‖ * ‖l‖ := norm_smul _ _
  have hre : (c x).re ≤ ‖h‖ * ‖l x‖ := (Complex.re_le_norm _).trans (by rw [hc, norm_mul])
  have hf : (fun x => Complex.exp (h * l x) - 1 - h * l x) = fun x => Complex.exp (c x) - 1 - c x := rfl
  have hd : ∀ y, HasFDerivAt (fun x => Complex.exp (c x) - 1 - c x) (Complex.exp (c y) • c - c) y :=
    fun y => ((c.hasFDerivAt.cexp).sub_const 1).sub c.hasFDerivAt
  have h0 := norm_nonneg h
  have hl := norm_nonneg l
  have hlx := norm_nonneg (l x)
  rw [hf]
  rcases j with _ | _ | j
  · rw [norm_iteratedFDeriv_zero, pow_zero, mul_one]
    have h1 := Complex.norm_exp_sub_sum_le_norm_mul_exp (c x) 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one] at h1
    rw [← sub_sub] at h1
    refine h1.trans ?_
    rw [hc, norm_mul]
    calc _ = ‖h‖ ^ 2 * (‖l x‖ ^ 2 * Real.exp (‖h‖ * ‖l x‖)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hlx (by linarith) 2) (Real.exp_pos _).le) (by positivity)
  · rw [zero_add, norm_iteratedFDeriv_one, (hd x).fderiv, pow_one]
    have h1 := Complex.norm_exp_sub_sum_le_norm_mul_exp (c x) 1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, zero_add, pow_one] at h1
    have h2 : Complex.exp (c x) • c - c = (Complex.exp (c x) - 1) • c := by
      ext v
      change Complex.exp (c x) * c v - c v = (Complex.exp (c x) - 1) * c v
      ring
    rw [h2, norm_smul, hcn]
    rw [hc, norm_mul] at h1
    rw [hc]
    calc _ ≤ (‖h‖ * ‖l x‖ * Real.exp (‖h‖ * ‖l x‖)) * (‖h‖ * ‖l‖) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ‖h‖ ^ 2 * ‖l‖ * (‖l x‖ * Real.exp (‖h‖ * ‖l x‖)) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
          (mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le) (by positivity) (by positivity)
  · have h1 : fderiv ℝ (fun x => Complex.exp (c x) - 1 - c x) =
        fderiv ℝ (fun x => Complex.exp (c x)) - fun _ => c := by
      funext y
      rw [(hd y).fderiv, Pi.sub_apply, (c.hasFDerivAt.cexp).fderiv]
    have h2 : ‖iteratedFDeriv ℝ (j + 1 + 1) (fun x => Complex.exp (c x) - 1 - c x) x‖ =
        ‖iteratedFDeriv ℝ (j + 1 + 1) (fun x => Complex.exp (c x)) x‖ := by
      rw [← norm_iteratedFDeriv_fderiv, h1, iteratedFDeriv_sub_apply, iteratedFDeriv_const_of_ne
        (Nat.succ_ne_zero j), Pi.zero_apply, sub_zero, norm_iteratedFDeriv_fderiv]
      · exact ((exp_smooth c).fderiv_right (m := ((j + 1 : ℕ) : ℕ∞ω)) (by exact_mod_cast le_top)).contDiffAt
      · exact contDiffAt_const
    rw [h2]
    refine (exp_Bd (j + 1 + 1) univ c _ le_rfl x (mem_univ x)).trans ?_
    rw [hcn, one_mul]
    have h3 : ‖h‖ ^ j * ‖h‖ * ‖h‖ ≤ ‖h‖ ^ 2 := by
      have := pow_le_one₀ h0 hh (n := j)
      nlinarith [mul_nonneg h0 h0]
    have h4 : ‖l‖ ^ (j + 1 + 1) ≤ (1 + ‖l‖) ^ (j + 1 + 1) := by gcongr; linarith
    have h5 : Real.exp (c x).re ≤ (1 + ‖l x‖) ^ 2 * Real.exp (‖h‖ * ‖l x‖) := by
      have h6 := Real.exp_le_exp.2 hre
      have h7 : 1 ≤ (1 + ‖l x‖) ^ 2 := one_le_pow₀ (by linarith)
      nlinarith [Real.exp_pos (‖h‖ * ‖l x‖)]
    calc _ = (‖h‖ ^ j * ‖h‖ * ‖h‖) * (‖l‖ ^ (j + 1 + 1) * Real.exp (c x).re) := by ring
      _ ≤ ‖h‖ ^ 2 * ((1 + ‖l‖) ^ (j + 1 + 1) * ((1 + ‖l x‖) ^ 2 * Real.exp (‖h‖ * ‖l x‖))) :=
          mul_le_mul h3 (mul_le_mul h4 h5 (Real.exp_pos _).le (by positivity)) (by positivity)
            (by positivity)
      _ = _ := by ring

lemma exp_sub_one_le {s : ℂ} {b : ℝ} (hb : 0 ≤ b) (hs : s.re ≤ b) :
    ‖Complex.exp s - 1‖ ≤ Real.exp b * ‖s‖ := by
  have h := (convex_halfSpace_re_le b).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := Complex.exp)
    (C := Real.exp b) (fun x _ => Complex.differentiableAt_exp) (fun x hx => by
      rw [Complex.deriv_exp, Complex.norm_exp]; exact Real.exp_le_exp.2 hx)
    (x := 0) (y := s) (by simpa using hb) hs
  simpa using h

/-- The first order remainder, where the real part is bounded above. -/
lemma one_Bd (m : ℕ) (S : Set E) (c : E →L[ℝ] ℂ) {r b : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (hb : 0 ≤ b)
    (hS : ∀ x ∈ S, (c x).re ≤ b) :
    Bd m S (fun x => Complex.exp (r * c x) - 1) r (1 + ‖c‖) (fun x => Real.exp b * (1 + ‖c‖ * ‖x‖)) := by
  intro j _ x hx
  let c' : E →L[ℝ] ℂ := (r : ℂ) • c
  have hc : ∀ y, c' y = r * c y := fun _ => rfl
  have hcn : ‖c'‖ = r * ‖c‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr]
  have hre : (c' x).re ≤ b := by
    rw [hc, Complex.re_ofReal_mul]
    rcases le_total 0 (c x).re with h | h
    · nlinarith [hS x hx]
    · nlinarith
  have h0 := norm_nonneg c
  have hx0 := norm_nonneg x
  rcases j with _ | j
  · rw [norm_iteratedFDeriv_zero, pow_zero, mul_one]
    refine (exp_sub_one_le hb hre).trans ?_
    have h1 : ‖c' x‖ ≤ r * (‖c‖ * ‖x‖) := by
      rw [← mul_assoc, ← hcn]; exact c'.le_opNorm x
    calc _ ≤ Real.exp b * (r * (‖c‖ * ‖x‖)) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = r * (Real.exp b * (‖c‖ * ‖x‖)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith)
          (Real.exp_pos _).le) hr
  · have h2 : ‖iteratedFDeriv ℝ (j + 1) (fun x => Complex.exp (r * c x) - 1) x‖ =
        ‖iteratedFDeriv ℝ (j + 1) (fun x => Complex.exp (c' x)) x‖ := by
      have h3 : (fun x => Complex.exp (r * c x) - 1) =
        (fun x => Complex.exp (c' x)) - fun _ => (1 : ℂ) := rfl
      rw [h3, iteratedFDeriv_sub_apply ((exp_smooth c').of_le (by exact_mod_cast le_top)).contDiffAt
        contDiffAt_const, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j), Pi.zero_apply, sub_zero]
    rw [h2]
    refine (exp_Bd (j + 1) univ c' _ le_rfl x (mem_univ x)).trans ?_
    rw [hcn, one_mul, mul_pow, pow_succ r]
    have h3 : r ^ j * r ≤ r := by
      have := pow_le_one₀ hr hr1 (n := j)
      nlinarith
    have h4 : ‖c‖ ^ (j + 1) ≤ (1 + ‖c‖) ^ (j + 1) := by gcongr; linarith
    have h5 : Real.exp (c' x).re ≤ Real.exp b * (1 + ‖c‖ * ‖x‖) := by
      have h6 := Real.exp_le_exp.2 hre
      nlinarith [Real.exp_pos b, mul_nonneg (Real.exp_pos b).le (mul_nonneg h0 hx0)]
    exact mul_le_mul (mul_le_mul h3 h4 (by positivity) hr) h5 (Real.exp_pos _).le (by positivity)

/-- A one-variable cutoff: `1` near the positive axis, `0` below `-1`. -/
def sig (t : ℝ) : ℂ := (Real.smoothTransition (2 * t + 2) : ℂ)

lemma sig_smooth : ContDiff ℝ ∞ sig :=
  Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp (by fun_prop))

lemma const_iter_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (j : ℕ) (c : ℂ) (x : G) :
    ‖iteratedFDeriv ℝ j (fun _ : G => c) x‖ ≤ ‖c‖ := by
  rcases j with _ | j
  · rw [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j), Pi.zero_apply, norm_zero]
    exact norm_nonneg _

lemma sig_iter (m : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ j ≤ m, ∀ t, ‖iteratedFDeriv ℝ j sig t‖ ≤ C := by
  have h : ∀ j : ℕ, ∃ C : ℝ, ∀ t, ‖iteratedFDeriv ℝ j sig t‖ ≤ C := by
    intro j
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (sig_smooth.continuous_iteratedFDeriv (m := j) (by exact_mod_cast le_top)).continuousOn
    refine ⟨max C 1, fun t => ?_⟩
    by_cases ht : t ∈ Icc (-2 : ℝ) 1
    · exact (hC t ht).trans (le_max_left _ _)
    refine le_trans ?_ (le_max_right _ _)
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · have h1 : sig =ᶠ[𝓝 t] fun _ => (0 : ℂ) := by
        filter_upwards [Iio_mem_nhds ht] with s hs
        unfold sig
        rw [Real.smoothTransition.zero_of_nonpos (by linarith [mem_Iio.1 hs]), Complex.ofReal_zero]
      rw [(h1.iteratedFDeriv ℝ j).eq_of_nhds]
      exact (const_iter_le j 0 t).trans (by simp)
    · have h1 : sig =ᶠ[𝓝 t] fun _ => (1 : ℂ) := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        unfold sig
        rw [Real.smoothTransition.one_of_one_le (by linarith [mem_Ioi.1 hs]), Complex.ofReal_one]
      rw [(h1.iteratedFDeriv ℝ j).eq_of_nhds]
      exact (const_iter_le j 1 t).trans (by simp)
  choose C hC using h
  refine ⟨1 + ∑ j ∈ Finset.range (m + 1), |C j|, ?_, fun j hj t => ?_⟩
  · linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.range (m + 1)) => abs_nonneg (C j)]
  · have h1 := Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
    linarith [hC j t, le_abs_self (C j)]

variable {ι : Type*} [Fintype ι]

/-- A cutoff near the polyhedral cone where all `l i` are nonnegative. -/
def cut (l : ι → E →L[ℝ] ℝ) (ε : ℝ) (x : E) : ℂ := ∏ i, sig (ε⁻¹ * l i x)

lemma fac_smooth (l : E →L[ℝ] ℝ) (ε : ℝ) : ContDiff ℝ ∞ (fun x => sig (ε⁻¹ * l x)) :=
  sig_smooth.comp (contDiff_const.mul l.contDiff)

lemma cut_smooth (l : ι → E →L[ℝ] ℝ) (ε : ℝ) : ContDiff ℝ ∞ (cut l ε) :=
  contDiff_prod fun i _ => fac_smooth (l i) ε

lemma fac_iter (l : E →L[ℝ] ℝ) {ε : ℝ} (hε : 0 < ε) (j : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ j (fun x => sig (ε⁻¹ * l x)) x‖ ≤
      ‖iteratedFDeriv ℝ j sig (ε⁻¹ * l x)‖ * (‖l‖ / ε) ^ j := by
  let L : E →L[ℝ] ℝ := ε⁻¹ • l
  have hL : ‖L‖ = ‖l‖ / ε := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hε).le, div_eq_inv_mul]
  have h := L.iteratedFDeriv_comp_right (sig_smooth.of_le (n := ∞) (m := j) (by exact_mod_cast le_top))
    x le_rfl
  change ‖iteratedFDeriv ℝ j (sig ∘ ⇑L) x‖ ≤ _
  rw [h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hL]
  rfl

lemma cut_Bd (l : ι → E →L[ℝ] ℝ) (m : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ ε > 0, ∀ S : Set E,
    Bd m S (cut l ε) A ((∑ i, ‖l i‖) / ε) (fun _ => 1) := by
  classical
  obtain ⟨C, hC1, hC⟩ := sig_iter m
  have h : ∀ s : Finset ι, ∀ ε > 0, ∀ S : Set E,
      Bd m S (fun x => ∏ i ∈ s, sig (ε⁻¹ * l i x)) (C ^ s.card) ((∑ i ∈ s, ‖l i‖) / ε)
        (fun _ => 1) := by
    intro s ε hε S
    induction s using Finset.induction_on with
    | empty =>
      intro j _ x _
      simp only [Finset.prod_empty, Finset.card_empty, pow_zero, Finset.sum_empty, zero_div]
      rcases j with _ | j
      · rw [norm_iteratedFDeriv_zero]; simp
      · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]; simp
    | insert i s hi ih =>
      have h1 : Bd m S (fun x => sig (ε⁻¹ * l i x)) C (‖l i‖ / ε) (fun _ => 1) := by
        intro j hj x _
        rw [mul_one]
        exact (fac_iter (l i) hε j x).trans (mul_le_mul_of_nonneg_right (hC j hj _) (by positivity))
      have h2 := Bd.mul (fac_smooth (l i) ε) (contDiff_prod fun i _ => fac_smooth (l i) ε) h1 ih
        (by linarith) (by positivity) (fun _ => zero_le_one)
      simp only [Finset.prod_insert hi, Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
      rw [pow_succ', add_div]
      simpa only [mul_one] using h2
  exact ⟨C ^ Finset.univ.card, by positivity, h Finset.univ⟩

lemma cut_supp (l : ι → E →L[ℝ] ℝ) {ε : ℝ} (hε : 0 < ε) {x : E} (hx : x ∈ tsupport (cut l ε)) (i : ι) :
    -ε ≤ l i x := by
  have hc : IsClosed {x | -ε ≤ l i x} := isClosed_le continuous_const (l i).continuous
  refine closure_minimal (fun y hy => ?_) hc hx
  by_contra h
  rw [mem_setOf_eq, not_le] at h
  refine hy (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
  unfold sig
  have h1 : ε⁻¹ * l i y < -1 := by
    rw [inv_mul_lt_iff₀ hε]; linarith
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), Complex.ofReal_zero]

lemma cut_one (l : ι → E →L[ℝ] ℝ) {ε : ℝ} (hε : 0 < ε) {x : E} (hx : ∀ i, -(ε / 2) < l i x) :
    cut l ε x = 1 := by
  refine Finset.prod_eq_one fun i _ => ?_
  unfold sig
  have h1 : -(1 / 2) < ε⁻¹ * l i x := by
    rw [lt_inv_mul_iff₀ hε]; linarith [hx i]
  rw [Real.smoothTransition.one_of_one_le (by linarith), Complex.ofReal_one]

/-- Products with a cutoff vanish off its support, with all derivatives. -/
lemma cut_off {χ θ : E → ℂ} (j : ℕ) {x : E} (hx : x ∉ tsupport χ) :
    iteratedFDeriv ℝ j (fun x => χ x * θ x) x = 0 := by
  by_contra h
  exact hx (closure_mono (Function.support_mul_subset_left _ _) (support_iteratedFDeriv_subset j h))

lemma pow_exp_le (k : ℕ) {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    t ^ k * Real.exp (-(a * t)) ≤ k.factorial / a ^ k := by
  have h := Real.pow_div_factorial_le_exp (a * t) (mul_nonneg ha.le ht) k
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  rw [div_le_iff₀ (by positivity), mul_pow] at h
  linarith

/-- A cutoff times a function with bounded derivatives and decay is a test. -/
def mkTest (χ θ : E → ℂ) (hχ : ContDiff ℝ ∞ χ) (hθ : ContDiff ℝ ∞ θ)
    (h : ∀ k m, ∃ C, ∀ x ∈ tsupport χ, ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (fun x => χ x * θ x) x‖ ≤ C) :
    𝓢(E, ℂ) where
  toFun x := χ x * θ x
  smooth' := hχ.mul hθ
  decay' k m := by
    obtain ⟨C, hC⟩ := h k m
    refine ⟨max C 0, fun x => ?_⟩
    by_cases hx : x ∈ tsupport χ
    · exact (hC x hx).trans (le_max_left _ _)
    · rw [cut_off m hx, norm_zero, mul_zero]
      exact le_max_right _ _

/-- The seminorms of a cutoff product. -/
lemma semi_Bd {χ θ : E → ℂ} (f : 𝓢(E, ℂ)) (hf : ∀ x, f x = χ x * θ x) {k m : ℕ} {A N B : ℝ}
    {W : E → ℝ} (h : Bd m (tsupport χ) (fun x => χ x * θ x) A N W) (hA : 0 ≤ A) (hN : 0 ≤ N)
    (hB : 0 ≤ B) (hW : ∀ x ∈ tsupport χ, ‖x‖ ^ k * W x ≤ B) :
    SchwartzMap.seminorm ℂ k m f ≤ A * N ^ m * B := by
  refine SchwartzMap.seminorm_le_bound ℂ k m f (by positivity) fun x => ?_
  have hff : (⇑f : E → ℂ) = fun x => χ x * θ x := funext hf
  rw [hff]
  by_cases hx : x ∈ tsupport χ
  · calc _ ≤ ‖x‖ ^ k * (A * N ^ m * W x) :=
          mul_le_mul_of_nonneg_left (h m le_rfl x hx) (by positivity)
      _ = A * N ^ m * (‖x‖ ^ k * W x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hW x hx) (by positivity)
  · rw [cut_off m hx, norm_zero, mul_zero]
    positivity

/-- A seminorm that controls decay of all derivatives up to order `m`. -/
def decS (k m : ℕ) : Seminorm ℂ 𝓢(E, ℂ) :=
  ((2 : NNReal) ^ k) • ∑ j ∈ Finset.range (m + 1), (SchwartzMap.seminorm ℂ k j + SchwartzMap.seminorm ℂ 0 j)

lemma sum_semi {κ : Type*} (s : Finset κ) (p : κ → Seminorm ℂ 𝓢(E, ℂ)) (f : 𝓢(E, ℂ)) :
    (∑ i ∈ s, p i) f = ∑ i ∈ s, p i f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i r hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; rfl

lemma sum_cont {κ : Type*} (s : Finset κ) (p : κ → Seminorm ℂ 𝓢(E, ℂ)) (hp : ∀ i, Continuous (p i)) :
    Continuous (∑ i ∈ s, p i : Seminorm ℂ 𝓢(E, ℂ)) := by
  have : (⇑(∑ i ∈ s, p i : Seminorm ℂ 𝓢(E, ℂ)) : 𝓢(E, ℂ) → ℝ) = fun f => ∑ i ∈ s, p i f :=
    funext (sum_semi s p)
  rw [this]
  exact continuous_finsetSum _ fun i _ => hp i

lemma decS_cont (k m : ℕ) : Continuous (decS (E := E) k m) :=
  (sum_cont _ _ fun j => (seminorm_cont k j).add (seminorm_cont 0 j)).const_smul ((2 : NNReal) ^ k)

lemma decS_Bd (k m : ℕ) (S : Set E) (f : 𝓢(E, ℂ)) :
    Bd m S f (decS k m f) 1 (fun x => ((1 + ‖x‖) ^ k)⁻¹) := by
  intro j hj x _
  rw [one_pow, mul_one, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  have h2 := split_pow (norm_nonneg x) zero_le_one k
  rw [add_comm ‖x‖ 1, one_add_one_eq_two] at h2
  have h3 := SchwartzMap.le_seminorm ℂ k j f x
  have h4 := iter_le f j x
  have h5 : decS k m f = 2 ^ k * ∑ j ∈ Finset.range (m + 1),
      (SchwartzMap.seminorm ℂ k j f + SchwartzMap.seminorm ℂ 0 j f) := by
    unfold decS
    have := sum_semi (Finset.range (m + 1))
      (fun j => SchwartzMap.seminorm ℂ k j + SchwartzMap.seminorm ℂ 0 j) f
    simp only [Seminorm.add_apply] at this
    rw [← this]
    rfl
  have h6 := Finset.single_le_sum (f := fun j => SchwartzMap.seminorm ℂ k j f +
    SchwartzMap.seminorm ℂ 0 j f) (fun _ _ => by positivity)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  rw [h5]
  calc _ ≤ (2 ^ k * (‖x‖ ^ k + 1)) * ‖iteratedFDeriv ℝ j f x‖ :=
        mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    _ = 2 ^ k * (‖x‖ ^ k * ‖iteratedFDeriv ℝ j f x‖ + ‖iteratedFDeriv ℝ j f x‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((add_le_add h3 h4).trans h6) (by positivity)

end Bounds

section Laplace

/-- A coordinate. -/
def crd (i : Axis) : Spacetime →L[ℝ] ℝ := EuclideanSpace.proj i

lemma crd_apply (i : Axis) (x : Spacetime) : crd i x = x i := rfl

/-- The conditions for a momentum: zero if `b`, and in a cone around the forward cone if not. -/
def con (b : Bool) (s : Axis × Bool) : Spacetime →L[ℝ] ℝ :=
  (if b then 0 else crd timeAxis) + (if s.2 then crd s.1 else -crd s.1)

/-- The cutoff around the allowed momenta. -/
def chi (b : Bool) (ε : ℝ) : Spacetime → ℂ := cut (con b) ε

/-- The time of a momentum, or zero. -/
def tm (b : Bool) (x : Spacetime) : ℝ := if b then 0 else x timeAxis

lemma con_true (b : Bool) (i : Axis) (x : Spacetime) : con b (i, true) x = tm b x + x i := by
  cases b <;> simp [con, tm, crd_apply]

lemma con_false (b : Bool) (i : Axis) (x : Spacetime) : con b (i, false) x = tm b x - x i := by
  cases b <;> simp [con, tm, crd_apply, sub_eq_add_neg]

lemma chi_supp {b : Bool} {ε : ℝ} (hε : 0 < ε) {x : Spacetime} (hx : x ∈ tsupport (chi b ε)) (i : Axis) :
    |x i| ≤ tm b x + ε := by
  have h1 := cut_supp (con b) hε hx (i, true)
  have h2 := cut_supp (con b) hε hx (i, false)
  rw [con_true] at h1
  rw [con_false] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

lemma norm_le_four {x : Spacetime} {R : ℝ} (h : ∀ i, |x i| ≤ R) : ‖x‖ ≤ 4 * R := by
  have hR : 0 ≤ R := (abs_nonneg _).trans (h 0)
  have h1 : ‖x‖ ^ 2 ≤ 4 * R ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine (Finset.sum_le_card_nsmul _ _ (R ^ 2) fun i _ => ?_).trans (by simp)
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  have h2 := norm_nonneg x
  by_contra h3
  rw [not_le] at h3
  nlinarith

/-- The allowed momenta. -/
def allow (b : Bool) : Set Spacetime := {p | p ∈ forwardCone ∧ (b = true → p = 0)}

lemma allow_abs {b : Bool} {p : Spacetime} (hp : p ∈ allow b) (i : Axis) : |p i| ≤ tm b p := by
  obtain ⟨h1, h2⟩ := hp
  cases b with
  | true => rw [h2 rfl]; simp [tm]
  | false =>
    have h3 : ‖spatial p‖ ≤ p timeAxis := h1
    change |p i| ≤ p timeAxis
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact (abs_of_nonneg ((norm_nonneg _).trans h3)).le
    · have h4 := PiLp.norm_apply_le (spatial p) j
      exact h4.trans h3

/-- The time phase. -/
def tim : Spacetime →L[ℝ] ℂ := (2 * Real.pi * Complex.I : ℂ) • Complex.ofRealCLM.comp (crd timeAxis)

lemma tim_apply (x : Spacetime) : tim x = 2 * Real.pi * Complex.I * (x timeAxis : ℂ) := rfl

/-- The space phase. -/
def spc (X : Space) : Spacetime →L[ℝ] ℂ :=
  ∑ i : SpaceAxis, (2 * Real.pi * Complex.I * (X i : ℂ) : ℂ) • Complex.ofRealCLM.comp (crd i.castSucc)

/-- The phase at a complex time and a real position. -/
def phs (w : ℂ) (X : Space) : Spacetime →L[ℝ] ℂ := w • tim + spc X

lemma spc_apply (X : Space) (x : Spacetime) :
    spc X x = ∑ i : SpaceAxis, 2 * Real.pi * Complex.I * (X i : ℂ) * (x i.castSucc : ℂ) := by
  unfold spc
  rw [ContinuousLinearMap.sum_apply]
  rfl

lemma phs_apply (w : ℂ) (X : Space) (x : Spacetime) : phs w X x = w * tim x + spc X x := rfl

lemma crd_norm (i : Axis) : ‖Complex.ofRealCLM.comp (crd i)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    change ‖((x i : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real]
    exact PiLp.norm_apply_le x i

lemma twopi_norm : ‖(2 * Real.pi * Complex.I : ℂ)‖ ≤ 7 := by
  rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  norm_num
  linarith [Real.pi_lt_d2]

lemma tim_norm : ‖tim‖ ≤ 7 := by
  unfold tim
  rw [norm_smul]
  exact (mul_le_mul twopi_norm (crd_norm _) (norm_nonneg _) (by norm_num)).trans (by norm_num)

lemma spc_norm (X : Space) : ‖spc X‖ ≤ 21 * ‖X‖ := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (7 * ‖X‖) fun i _ => ?_).trans ?_)
  · rw [norm_smul, norm_mul]
    have h1 : ‖(X i : ℂ)‖ ≤ ‖X‖ := by rw [Complex.norm_real]; exact PiLp.norm_apply_le X i
    calc _ ≤ (7 * ‖X‖) * 1 := mul_le_mul (mul_le_mul twopi_norm h1 (norm_nonneg _) (by norm_num))
          (crd_norm _) (norm_nonneg _) (by positivity)
      _ = _ := mul_one _
  · simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith

lemma phs_norm (w : ℂ) (X : Space) : ‖phs w X‖ ≤ 21 * (‖w‖ + ‖X‖) := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul]
  nlinarith [mul_le_mul_of_nonneg_left tim_norm (norm_nonneg w), spc_norm X, norm_nonneg w]

lemma phs_re (w : ℂ) (X : Space) (x : Spacetime) : (phs w X x).re = -(2 * Real.pi) * x timeAxis * w.im := by
  have h2 : (spc X x).re = 0 := by
    rw [spc_apply, Complex.re_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : 2 * Real.pi * Complex.I * (X i : ℂ) * (x i.castSucc : ℂ) =
      ((2 * Real.pi * X i * x i.castSucc : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.re_ofReal_mul, Complex.I_re, mul_zero]
  have h3 : w * tim x = ((2 * Real.pi * x timeAxis : ℝ) : ℂ) * (w * Complex.I) := by
    rw [tim_apply]; push_cast; ring
  rw [phs_apply, Complex.add_re, h2, add_zero, h3, Complex.re_ofReal_mul]
  simp

/-- Admissible cutoff width for a time. -/
def gd (b : Bool) (ε : ℝ) (w : ℂ) : Prop := 0 < ε ∧ ε ≤ 1 ∧ ε * |w.im| ≤ 2 ∧ (b = false → 0 < w.im)

lemma gd_decay {b : Bool} {ε δ : ℝ} {w : ℂ} (h : gd b ε w) (h0 : 0 < δ) (h1 : δ ≤ 1)
    (h2 : b = false → δ ≤ w.im) (X : Space) {x : Spacetime} (hx : x ∈ tsupport (chi b ε)) :
    (phs w X x).re ≤ 20 - δ * ‖x‖ := by
  obtain ⟨hε, hε1, hw, _⟩ := h
  have a := chi_supp hε hx
  have n := norm_le_four a
  have t := a timeAxis
  have p1 := Real.pi_gt_three
  have p2 := Real.pi_lt_d2
  rw [phs_re]
  cases b with
  | true =>
    change |x timeAxis| ≤ 0 + ε at t
    change ‖x‖ ≤ 4 * (0 + ε) at n
    have h3 : -(x timeAxis * w.im) ≤ 2 := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)).trans hw
    have h4 : δ * ‖x‖ ≤ 4 := by nlinarith [norm_nonneg x]
    nlinarith
  | false =>
    have h2 := h2 rfl
    change |x timeAxis| ≤ x timeAxis + ε at t
    change ‖x‖ ≤ 4 * (x timeAxis + ε) at n
    have h5 : 0 ≤ x timeAxis + ε := (abs_nonneg _).trans t
    have hw0 : 0 < w.im := h0.trans_le h2
    rw [abs_of_pos hw0] at hw
    have h6 : δ * (x timeAxis + ε) ≤ w.im * (x timeAxis + ε) := mul_le_mul_of_nonneg_right h2 h5
    have h7 : δ * ‖x‖ ≤ 4 * (w.im * (x timeAxis + ε)) := by
      have := mul_le_mul_of_nonneg_left n h0.le
      nlinarith
    have h8 : 0 ≤ w.im * (x timeAxis + ε) := mul_nonneg hw0.le h5
    nlinarith [mul_nonneg (sub_nonneg.2 p1.le) h8]

/-- Total size of the conditions. -/
def csz (b : Bool) : ℝ := ∑ s, ‖con b s‖

lemma csz_nonneg (b : Bool) : 0 ≤ csz b := Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma lap_Bd (b : Bool) (m : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ ε > 0, ∀ w X,
    Bd m (tsupport (chi b ε)) (fun x => chi b ε x * Complex.exp (phs w X x)) A
      (csz b / ε + ‖phs w X‖) (fun x => 1 * Real.exp (phs w X x).re) := by
  obtain ⟨A, hA, h⟩ := cut_Bd (con b) m
  refine ⟨A, hA, fun ε hε w X => ?_⟩
  have := (h ε hε (tsupport (chi b ε))).mul (cut_smooth _ _) (exp_smooth (phs w X))
    (exp_Bd m _ (phs w X)) hA (div_nonneg (csz_nonneg b) hε.le) (fun _ => zero_le_one)
  rwa [mul_one] at this

lemma lap_weight {b : Bool} {ε δ : ℝ} {w : ℂ} (h : gd b ε w) (h0 : 0 < δ) (h1 : δ ≤ 1)
    (h2 : b = false → δ ≤ w.im) (X : Space) (k : ℕ) : ∀ x ∈ tsupport (chi b ε),
    ‖x‖ ^ k * (1 * Real.exp (phs w X x).re) ≤ Real.exp 20 * (k.factorial / δ ^ k) := by
  intro x hx
  have h3 := Real.exp_le_exp.2 (gd_decay h h0 h1 h2 X hx)
  rw [sub_eq_add_neg, Real.exp_add] at h3
  rw [one_mul]
  calc _ ≤ ‖x‖ ^ k * (Real.exp 20 * Real.exp (-(δ * ‖x‖))) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = Real.exp 20 * (‖x‖ ^ k * Real.exp (-(δ * ‖x‖))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_exp_le k h0 (norm_nonneg x)) (Real.exp_pos _).le

lemma gd_delta {b : Bool} {ε : ℝ} {w : ℂ} (h : gd b ε w) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ (b = false → δ ≤ w.im) := by
  cases b with
  | true => exact ⟨1, one_pos, le_rfl, fun h => by simp at h⟩
  | false => exact ⟨min 1 w.im, lt_min one_pos (h.2.2.2 rfl), min_le_left _ _, fun _ => min_le_right _ _⟩

open Classical in
/-- The cut-off exponential in momentum space. -/
def lap (b : Bool) (ε : ℝ) (w : ℂ) (X : Space) : YangMills.TestFunction :=
  if h : gd b ε w then
    mkTest (chi b ε) (fun x => Complex.exp (phs w X x)) (cut_smooth _ _) (exp_smooth _) (by
      intro k m
      obtain ⟨δ, h0, h1, h2⟩ := gd_delta h
      obtain ⟨A, hA, hB⟩ := lap_Bd b m
      refine ⟨A * (csz b / ε + ‖phs w X‖) ^ m * (Real.exp 20 * (k.factorial / δ ^ k)), fun x hx => ?_⟩
      have hN : 0 ≤ csz b / ε + ‖phs w X‖ := add_nonneg (div_nonneg (csz_nonneg b) h.1.le) (norm_nonneg _)
      calc _ ≤ ‖x‖ ^ k * (A * (csz b / ε + ‖phs w X‖) ^ m * (1 * Real.exp (phs w X x).re)) :=
            mul_le_mul_of_nonneg_left (hB ε h.1 w X m le_rfl x hx) (by positivity)
        _ = A * (csz b / ε + ‖phs w X‖) ^ m * (‖x‖ ^ k * (1 * Real.exp (phs w X x).re)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (lap_weight h h0 h1 h2 X k x hx) (by positivity))
  else 0

lemma lap_apply {b : Bool} {ε : ℝ} {w : ℂ} (h : gd b ε w) (X : Space) (x : Spacetime) :
    lap b ε w X x = chi b ε x * Complex.exp (phs w X x) := by
  unfold lap
  rw [dif_pos h]
  rfl

lemma lap_semi (k m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Bool) (ε δ : ℝ) (w : ℂ) (X : Space), gd b ε w →
    0 < δ → δ ≤ 1 → (b = false → δ ≤ w.im) →
    SchwartzMap.seminorm ℂ k m (lap b ε w X) ≤ C * ((ε⁻¹ + ‖w‖ + ‖X‖) / δ) ^ (k + m) := by
  have h : ∀ b : Bool, ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε δ : ℝ) (w : ℂ) (X : Space), gd b ε w →
      0 < δ → δ ≤ 1 → (b = false → δ ≤ w.im) →
      SchwartzMap.seminorm ℂ k m (lap b ε w X) ≤ C * ((ε⁻¹ + ‖w‖ + ‖X‖) / δ) ^ (k + m) := by
    intro b
    obtain ⟨A, hA, hB⟩ := lap_Bd b m
    have hc := csz_nonneg b
    refine ⟨A * (csz b + 21) ^ m * (Real.exp 20 * k.factorial), by positivity,
      fun ε δ w X h h0 h1 h2 => ?_⟩
    have hε := h.1
    have hN : 0 ≤ csz b / ε + ‖phs w X‖ := add_nonneg (div_nonneg hc h.1.le) (norm_nonneg _)
    refine (semi_Bd (lap b ε w X) (lap_apply h X) (hB ε h.1 w X) hA hN (by positivity)
      (lap_weight h h0 h1 h2 X k)).trans ?_
    set R := (ε⁻¹ + ‖w‖ + ‖X‖) / δ
    have he : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 h.2.1
    have hs : 1 ≤ ε⁻¹ + ‖w‖ + ‖X‖ := by linarith [norm_nonneg w, norm_nonneg X]
    have hR1 : ε⁻¹ + ‖w‖ + ‖X‖ ≤ R := le_div_self (by linarith) h0 h1
    have hR2 : 1 / δ ≤ R := div_le_div_of_nonneg_right hs h0.le
    have h3 : csz b / ε + ‖phs w X‖ ≤ (csz b + 21) * R := by
      have h4 := phs_norm w X
      have h5 : csz b / ε ≤ csz b * (ε⁻¹ + ‖w‖ + ‖X‖) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg w, norm_nonneg X]) hc
      nlinarith [mul_le_mul_of_nonneg_left hR1 (by linarith : 0 ≤ csz b + 21)]
    have hR0 : 0 ≤ R := by linarith
    calc _ ≤ A * ((csz b + 21) * R) ^ m * (Real.exp 20 * (k.factorial * R ^ k)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN h3 m) hA) ?_
            (by positivity) (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          rw [div_eq_mul_inv, ← inv_pow, ← one_div]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hR2 k) (Nat.cast_nonneg _)
      _ = _ := by rw [mul_pow, pow_add]; ring
  choose C hC0 hC using h
  refine ⟨C true + C false, add_nonneg (hC0 _) (hC0 _), fun b ε δ w X hg h0 h1 h2 => ?_⟩
  refine (hC b ε δ w X hg h0 h1 h2).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · cases b <;> linarith [hC0 true, hC0 false]
  · have := hg.1
    positivity

/-- From the Schwartz seminorms to any continuous seminorm. -/
lemma up {α : Type*} (q : Seminorm ℂ YangMills.TestFunction) (hq : Continuous q) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧ ∀ (T : α → YangMills.TestFunction) (B : ℕ × ℕ → α → ℝ) (a : α),
      (∀ i, SchwartzMap.seminorm ℂ i.1 i.2 (T a) ≤ B i a) → q (T a) ≤ C * ∑ i ∈ s, B i a := by
  obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ Spacetime ℂ) q hq
  refine ⟨s, C, C.2, fun T B a h => (hC _).trans (mul_le_mul_of_nonneg_left ?_ C.2)⟩
  have h0 : ∀ i, 0 ≤ B i a := fun i => (apply_nonneg _ _).trans (h i)
  refine Seminorm.finset_sup_apply_le (Finset.sum_nonneg fun i _ => h0 i) fun i hi => ?_
  exact (h i).trans (Finset.single_le_sum (f := fun i => B i a) (fun i _ => h0 i) hi)

lemma lap_growth (q : Seminorm ℂ YangMills.TestFunction) (hq : Continuous q) :
    ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ (b : Bool) (ε δ : ℝ) (w : ℂ) (X : Space), gd b ε w →
      0 < δ → δ ≤ 1 → (b = false → δ ≤ w.im) →
      q (lap b ε w X) ≤ C * ((ε⁻¹ + ‖w‖ + ‖X‖) / δ) ^ K := by
  obtain ⟨s, C, hC, h⟩ := up (α := Unit) q hq
  choose D hD0 hD using lap_semi
  refine ⟨C * ∑ i ∈ s, D i.1 i.2, s.sup fun i => i.1 + i.2,
    mul_nonneg hC (Finset.sum_nonneg fun i _ => hD0 _ _), fun b ε δ w X hg h0 h1 h2 => ?_⟩
  refine (h (fun _ => lap b ε w X) (fun i _ => D i.1 i.2 * ((ε⁻¹ + ‖w‖ + ‖X‖) / δ) ^ (i.1 + i.2)) ()
    fun i => hD i.1 i.2 b ε δ w X hg h0 h1 h2).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hD0 _ _)
  refine pow_le_pow_right₀ ?_ (Finset.le_sup (f := fun i : ℕ × ℕ => i.1 + i.2) hi)
  have he : 1 ≤ ε⁻¹ := (one_le_inv₀ hg.1).2 hg.2.1
  rw [one_le_div h0]
  linarith [norm_nonneg w, norm_nonneg X]

/-- The derivative of the cut-off exponential in the time. -/
def lapd (b : Bool) (ε : ℝ) (w : ℂ) (X : Space) : YangMills.TestFunction :=
  SchwartzMap.smulLeftCLM ℂ (fun x => tim x) (lap b ε w X)

lemma lapd_apply (b : Bool) (ε : ℝ) (w : ℂ) (X : Space) (x : Spacetime) :
    lapd b ε w X x = tim x * lap b ε w X x := by
  unfold lapd
  rw [SchwartzMap.smulLeftCLM_apply_apply tim.hasTemperateGrowth]
  rfl

lemma rem_apply {b : Bool} {ε : ℝ} {w h : ℂ} (hw : gd b ε w) (hh : gd b ε (w + h)) (X : Space)
    (x : Spacetime) : (lap b ε (w + h) X - lap b ε w X - h • lapd b ε w X) x =
      chi b ε x * (Complex.exp (phs w X x) * (Complex.exp (h * tim x) - 1 - h * tim x)) := by
  change lap b ε (w + h) X x - lap b ε w X x - h * lapd b ε w X x = _
  have h1 : phs (w + h) X x = phs w X x + h * tim x := by
    rw [phs_apply, phs_apply]; ring
  rw [lapd_apply, lap_apply hw, lap_apply hh, h1, Complex.exp_add]
  ring

lemma one_add_pow_exp_le (n : ℕ) {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    (1 + t) ^ n * Real.exp (-(a * t)) ≤ 2 ^ n * (n.factorial / a ^ n + 1) := by
  have h1 := split_pow ht zero_le_one n
  rw [add_comm t 1, one_add_one_eq_two] at h1
  have h2 := pow_exp_le n ha ht
  have h3 : Real.exp (-(a * t)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  calc _ ≤ (2 ^ n * (t ^ n + 1)) * Real.exp (-(a * t)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 2 ^ n * (t ^ n * Real.exp (-(a * t)) + Real.exp (-(a * t))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add h2 h3) (by positivity)

lemma rem_semi {b : Bool} {ε : ℝ} {w : ℂ} (hw : gd b ε w) (X : Space) : ∃ η : ℝ, 0 < η ∧ ∀ k m : ℕ,
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℂ, ‖h‖ ≤ η → gd b ε (w + h) →
      SchwartzMap.seminorm ℂ k m (lap b ε (w + h) X - lap b ε w X - h • lapd b ε w X) ≤ C * ‖h‖ ^ 2 := by
  obtain ⟨δ, h0, h1, h2⟩ := gd_delta hw
  refine ⟨δ / 14, by positivity, fun k m => ?_⟩
  obtain ⟨A, hA, hB⟩ := cut_Bd (con b) m
  have hc := csz_nonneg b
  have hε := hw.1
  let B : ℝ := Real.exp 20 * 49 * (2 ^ (k + 2) * ((k + 2).factorial / (δ / 2) ^ (k + 2) + 1))
  let N : ℝ := csz b / ε + (‖phs w X‖ + (1 + ‖tim‖))
  refine ⟨A * N ^ m * B, by positivity, fun h hh hg => ?_⟩
  have hh1 : ‖h‖ ≤ 1 := by linarith
  have hsm : ContDiff ℝ ∞ (fun x : Spacetime => Complex.exp (h * tim x) - 1 - h * tim x) := by
    have h3 := exp_smooth (h • tim)
    exact (h3.sub contDiff_const).sub (h • tim).contDiff
  have b1 := (exp_Bd m (tsupport (chi b ε)) (phs w X)).mul (exp_smooth _) hsm
    (rem_Bd m _ tim hh1) zero_le_one (norm_nonneg _) (fun _ => (Real.exp_pos _).le)
  have b2 := (hB ε hε (tsupport (chi b ε))).mul (cut_smooth _ _) ((exp_smooth (phs w X)).mul hsm) b1
    hA (div_nonneg hc hε.le) (fun _ => zero_le_one)
  refine (semi_Bd _ (rem_apply hw hg X) b2 (by positivity) (by positivity) (B := B) (by positivity)
    fun x hx => ?_).trans (le_of_eq (by dsimp only [N, csz]; ring))
  have t1 : ‖tim x‖ ≤ 7 * ‖x‖ :=
    (tim.le_opNorm x).trans (mul_le_mul_of_nonneg_right tim_norm (norm_nonneg _))
  have hx0 := norm_nonneg x
  have ht0 := norm_nonneg (tim x)
  have e1 : Real.exp (phs w X x).re * Real.exp (‖h‖ * ‖tim x‖) ≤
      Real.exp 20 * Real.exp (-(δ / 2 * ‖x‖)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h4 := gd_decay hw h0 h1 h2 X hx
    have h5 : ‖h‖ * ‖tim x‖ ≤ δ / 14 * (7 * ‖x‖) := mul_le_mul hh t1 ht0 (by positivity)
    linarith
  have e2 : (1 + ‖tim x‖) ^ 2 ≤ 49 * (1 + ‖x‖) ^ 2 := by nlinarith
  have e3 : ‖x‖ ^ k ≤ (1 + ‖x‖) ^ k := pow_le_pow_left₀ hx0 (by linarith) k
  calc _ = ‖x‖ ^ k * (1 + ‖tim x‖) ^ 2 * (Real.exp (phs w X x).re * Real.exp (‖h‖ * ‖tim x‖)) := by ring
    _ ≤ (1 + ‖x‖) ^ k * (49 * (1 + ‖x‖) ^ 2) * (Real.exp 20 * Real.exp (-(δ / 2 * ‖x‖))) := by
        gcongr
    _ = Real.exp 20 * 49 * ((1 + ‖x‖) ^ (k + 2) * Real.exp (-(δ / 2 * ‖x‖))) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (one_add_pow_exp_le (k + 2) (by positivity) hx0) (by positivity)

/-- The second order estimate in any continuous seminorm. -/
lemma rem_growth {b : Bool} {ε : ℝ} {w : ℂ} (hw : gd b ε w) (X : Space)
    (q : Seminorm ℂ YangMills.TestFunction) (hq : Continuous q) : ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧
      ∀ h : ℂ, ‖h‖ ≤ η → gd b ε (w + h) →
        q (lap b ε (w + h) X - lap b ε w X - h • lapd b ε w X) ≤ C * ‖h‖ ^ 2 := by
  obtain ⟨s, C, hC, h⟩ := up (α := Unit) q hq
  obtain ⟨η, hη, H⟩ := rem_semi hw X
  choose D hD0 hD using H
  refine ⟨η, C * ∑ i ∈ s, D i.1 i.2, hη, mul_nonneg hC (Finset.sum_nonneg fun i _ => hD0 _ _),
    fun u hu hg => ?_⟩
  refine (h (fun _ => _) (fun i _ => D i.1 i.2 * ‖u‖ ^ 2) () fun i => hD i.1 i.2 u hu hg).trans ?_
  rw [mul_assoc, Finset.sum_mul]

/-- Admissible heights. -/
def ht (b : Bool) (s : ℝ) : Prop := b = false → 0 ≤ s

lemma ht_re {b : Bool} {s r : ℝ} (hs : ht b s) (hr : r ∈ Icc (0 : ℝ) 1) {x : Spacetime}
    (hx : x ∈ tsupport (chi b 1)) : (r * phs (s * Complex.I) 0 x).re ≤ 7 * |s| ∧
      (phs (s * Complex.I) 0 x).re ≤ 7 * |s| := by
  have t := chi_supp one_pos hx timeAxis
  have p2 := Real.pi_lt_d2
  have p0 := Real.pi_pos
  have h1 : (phs (s * Complex.I) 0 x).re ≤ 7 * |s| := by
    rw [phs_re]
    have h2 : ((s : ℂ) * Complex.I).im = s := by simp
    rw [h2]
    have h3 : -(x timeAxis * s) ≤ |s| := by
      cases b with
      | true =>
        change |x timeAxis| ≤ 0 + 1 at t
        refine (neg_le_abs _).trans ?_
        rw [abs_mul]
        nlinarith [abs_nonneg s]
      | false =>
        have hs := hs rfl
        change |x timeAxis| ≤ x timeAxis + 1 at t
        have := (abs_nonneg _).trans t
        rw [abs_of_nonneg hs]
        nlinarith
    nlinarith [abs_nonneg s]
  refine ⟨?_, h1⟩
  rw [Complex.re_ofReal_mul]
  rcases le_total 0 (phs (s * Complex.I) 0 x).re with h | h
  · nlinarith [hr.2]
  · nlinarith [hr.1, abs_nonneg s, mul_nonneg hr.1 (neg_nonneg.2 h)]

lemma mlt_Bd (b : Bool) (m k : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (s r : ℝ), ht b s → r ∈ Icc (0 : ℝ) 1 →
    ∀ G : YangMills.TestFunction,
    Bd m (tsupport (chi b 1)) (fun x => chi b 1 x * (Complex.exp (r * phs (s * Complex.I) 0 x) * G x))
      (A * decS k m G) (csz b + (‖phs (s * Complex.I) 0‖ + 1))
      (fun x => 1 * (Real.exp (7 * |s|) * ((1 + ‖x‖) ^ k)⁻¹)) := by
  obtain ⟨A, hA, h⟩ := cut_Bd (con b) m
  refine ⟨A, hA, fun s r hs hr G => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c : Spacetime →L[ℝ] ℂ, c = (r : ℂ) • phs (s * Complex.I) 0 := ⟨_, rfl⟩
  have hcx : ∀ x, c x = r * phs (s * Complex.I) 0 x := fun x => by rw [hc]; rfl
  have hG : ContDiff ℝ ∞ G := G.smooth ⊤
  have hcn : ‖c‖ ≤ ‖phs (s * Complex.I) 0‖ := by
    rw [hc, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hr.2
  have b0 : Bd m (tsupport (chi b 1)) (fun x => Complex.exp (c x)) 1 ‖phs (s * Complex.I) 0‖
      (fun _ => Real.exp (7 * |s|)) :=
    (exp_Bd m _ c).mono zero_le_one (norm_nonneg _) (fun _ => (Real.exp_pos _).le) le_rfl hcn
      fun x hx => Real.exp_le_exp.2 (by rw [hcx]; exact (ht_re hs hr hx).1)
  have b1 := b0.mul (exp_smooth c) hG (decS_Bd k m _ G) zero_le_one (norm_nonneg _)
    (fun _ => (Real.exp_pos _).le)
  have b2 := (h 1 one_pos (tsupport (chi b 1))).mul (cut_smooth _ _)
    ((exp_smooth c).mul hG) b1 hA (div_nonneg (csz_nonneg b) zero_le_one) (fun _ => zero_le_one)
  simp only [one_mul, div_one, hcx] at b2 ⊢
  exact b2

lemma inv_weight (k : ℕ) (x : Spacetime) : ‖x‖ ^ k * ((1 + ‖x‖) ^ k)⁻¹ ≤ 1 := by
  rw [← div_eq_mul_inv]
  exact div_le_one_of_le₀ (pow_le_pow_left₀ (norm_nonneg x) (by linarith) k) (by positivity)

open Classical in
/-- Multiplication by the cut-off exponential at small height. -/
def mlt (b : Bool) (s r : ℝ) (G : YangMills.TestFunction) : YangMills.TestFunction :=
  if h : ht b s ∧ r ∈ Icc (0 : ℝ) 1 then
    mkTest (chi b 1) (fun x => Complex.exp (r * phs (s * Complex.I) 0 x) * G x) (cut_smooth _ _)
      ((exp_smooth ((r : ℂ) • phs (s * Complex.I) 0)).mul (G.smooth ⊤)) (by
      intro k m
      obtain ⟨A, hA, hB⟩ := mlt_Bd b m k
      have hc := csz_nonneg b
      refine ⟨A * decS k m G * (csz b + (‖phs (s * Complex.I) 0‖ + 1)) ^ m * Real.exp (7 * |s|),
        fun x hx => ?_⟩
      have hd : 0 ≤ decS k m G := apply_nonneg _ _
      calc _ ≤ ‖x‖ ^ k * (A * decS k m G * (csz b + (‖phs (s * Complex.I) 0‖ + 1)) ^ m *
            (1 * (Real.exp (7 * |s|) * ((1 + ‖x‖) ^ k)⁻¹))) :=
            mul_le_mul_of_nonneg_left (hB s r h.1 h.2 G m le_rfl x hx) (by positivity)
        _ = A * decS k m G * (csz b + (‖phs (s * Complex.I) 0‖ + 1)) ^ m * Real.exp (7 * |s|) *
            (‖x‖ ^ k * ((1 + ‖x‖) ^ k)⁻¹) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) (inv_weight k x))
  else 0

lemma mlt_apply {b : Bool} {s r : ℝ} (h : ht b s) (hr : r ∈ Icc (0 : ℝ) 1) (G : YangMills.TestFunction)
    (x : Spacetime) : mlt b s r G x = chi b 1 x * (Complex.exp (r * phs (s * Complex.I) 0 x) * G x) := by
  unfold mlt
  rw [dif_pos ⟨h, hr⟩]
  rfl

lemma mlt_semi {b : Bool} {s : ℝ} (hs : ht b s) (k m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Icc (0 : ℝ) 1, ∀ G,
    SchwartzMap.seminorm ℂ k m (mlt b s r G) ≤ C * decS k m G := by
  obtain ⟨A, hA, hB⟩ := mlt_Bd b m k
  have hc := csz_nonneg b
  refine ⟨A * (csz b + (‖phs (s * Complex.I) 0‖ + 1)) ^ m * Real.exp (7 * |s|), by positivity,
    fun r hr G => ?_⟩
  have hd : 0 ≤ decS k m G := apply_nonneg _ _
  refine (semi_Bd _ (mlt_apply hs hr G) (hB s r hs hr G) (by positivity) (by positivity)
    (B := Real.exp (7 * |s|)) (by positivity) fun x _ => ?_).trans (le_of_eq (by ring))
  calc _ = Real.exp (7 * |s|) * (‖x‖ ^ k * ((1 + ‖x‖) ^ k)⁻¹) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (inv_weight k x)

lemma mltd_semi {b : Bool} {s : ℝ} (hs : ht b s) (k m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Icc (0 : ℝ) 1, ∀ G,
    SchwartzMap.seminorm ℂ k m (mlt b s r G - mlt b s 0 G) ≤ r * (C * decS (k + 1) m G) := by
  obtain ⟨A, hA, h⟩ := cut_Bd (con b) m
  have hc := csz_nonneg b
  let c := phs (s * Complex.I) 0
  refine ⟨A * (csz b + (1 + ‖c‖ + 1)) ^ m * (Real.exp (7 * |s|) * (1 + ‖c‖)), by positivity,
    fun r hr G => ?_⟩
  have hd : 0 ≤ decS (k + 1) m G := apply_nonneg _ _
  have hr0 := hr.1
  have hsm : ContDiff ℝ ∞ (fun x : Spacetime => Complex.exp (r * c x) - 1) :=
    (exp_smooth ((r : ℂ) • c)).sub contDiff_const
  have b1 := (one_Bd m (tsupport (chi b 1)) c hr.1 hr.2 (b := 7 * |s|) (by positivity)
    fun x hx => (ht_re hs hr hx).2).mul hsm (G.smooth ⊤) (decS_Bd (k + 1) m _ G) hr.1 (by positivity)
    (fun _ => by positivity)
  have b2 := (h 1 one_pos (tsupport (chi b 1))).mul (cut_smooth _ _) (hsm.mul (G.smooth ⊤)) b1 hA
    (by positivity) (fun _ => zero_le_one)
  have hf : ∀ x, (mlt b s r G - mlt b s 0 G) x = chi b 1 x * ((Complex.exp (r * c x) - 1) * G x) := by
    intro x
    change mlt b s r G x - mlt b s 0 G x = _
    rw [mlt_apply hs hr, mlt_apply hs ⟨le_rfl, zero_le_one⟩, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero]
    ring
  refine (semi_Bd _ hf b2 (by positivity) (by positivity)
    (B := Real.exp (7 * |s|) * (1 + ‖c‖)) (by positivity) fun x _ => ?_).trans
    (le_of_eq (by rw [div_one]; dsimp only [csz]; ring))
  have hx := norm_nonneg x
  have hcn := norm_nonneg c
  have h3 : ‖x‖ ^ k * (1 + ‖x‖) * ((1 + ‖x‖) ^ (k + 1))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, pow_succ]
    exact div_le_one_of_le₀ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx (by linarith) k)
      (by positivity)) (by positivity)
  have h4 : 1 + ‖c‖ * ‖x‖ ≤ (1 + ‖c‖) * (1 + ‖x‖) := by nlinarith
  calc _ = Real.exp (7 * |s|) * (‖x‖ ^ k * (1 + ‖c‖ * ‖x‖) * ((1 + ‖x‖) ^ (k + 1))⁻¹) := by ring
    _ ≤ Real.exp (7 * |s|) * (‖x‖ ^ k * ((1 + ‖c‖) * (1 + ‖x‖)) * ((1 + ‖x‖) ^ (k + 1))⁻¹) := by gcongr
    _ = Real.exp (7 * |s|) * (1 + ‖c‖) * (‖x‖ ^ k * (1 + ‖x‖) * ((1 + ‖x‖) ^ (k + 1))⁻¹) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) h3

lemma smul_sum_cont (C : ℝ) (hC : 0 ≤ C) (s : Finset (ℕ × ℕ)) (D : ℕ × ℕ → ℝ) (hD : ∀ i, 0 ≤ D i)
    (p : ℕ × ℕ → Seminorm ℂ YangMills.TestFunction) (hp : ∀ i, Continuous (p i)) :
    ∃ q : Seminorm ℂ YangMills.TestFunction, Continuous q ∧ ∀ G, C * ∑ i ∈ s, D i * p i G = q G := by
  let D' : ℕ × ℕ → NNReal := fun i => ⟨D i, hD i⟩
  let C' : NNReal := ⟨C, hC⟩
  refine ⟨C' • ∑ i ∈ s, D' i • p i, (sum_cont s _ fun i => (hp i).const_smul _).const_smul C',
    fun G => ?_⟩
  change _ = C * (∑ i ∈ s, D' i • p i : Seminorm ℂ YangMills.TestFunction) G
  rw [sum_semi]
  rfl

lemma mlt_unif {b : Bool} {s : ℝ} (hs : ht b s) (q : Seminorm ℂ YangMills.TestFunction) (hq : Continuous q) :
    ∃ p : Seminorm ℂ YangMills.TestFunction, Continuous p ∧ ∀ r ∈ Icc (0 : ℝ) 1, ∀ G,
      q (mlt b s r G) ≤ p G := by
  obtain ⟨t, C, hC, h⟩ := up (α := Unit) q hq
  choose D hD0 hD using mlt_semi hs
  obtain ⟨p, hp, e⟩ := smul_sum_cont C hC t (fun i => D i.1 i.2) (fun i => hD0 _ _)
    (fun i => decS i.1 i.2) (fun i => decS_cont _ _)
  exact ⟨p, hp, fun r hr G => (h (fun _ => mlt b s r G) (fun i _ => D i.1 i.2 * decS i.1 i.2 G) ()
    fun i => hD i.1 i.2 r hr G).trans (e G).le⟩

lemma mlt_lim {b : Bool} {s : ℝ} (hs : ht b s) (q : Seminorm ℂ YangMills.TestFunction) (hq : Continuous q) :
    ∃ p : Seminorm ℂ YangMills.TestFunction, Continuous p ∧ ∀ r ∈ Icc (0 : ℝ) 1, ∀ G,
      q (mlt b s r G - mlt b s 0 G) ≤ r * p G := by
  obtain ⟨t, C, hC, h⟩ := up (α := Unit) q hq
  choose D hD0 hD using mltd_semi hs
  obtain ⟨p, hp, e⟩ := smul_sum_cont C hC t (fun i => D i.1 i.2) (fun i => hD0 _ _)
    (fun i => decS (i.1 + 1) i.2) (fun i => decS_cont _ _)
  refine ⟨p, hp, fun r hr G => (h (fun _ => mlt b s r G - mlt b s 0 G)
    (fun i _ => r * (D i.1 i.2 * decS (i.1 + 1) i.2 G)) () fun i => hD i.1 i.2 r hr G).trans
    (le_of_eq ?_)⟩
  rw [← e G, ← Finset.mul_sum]
  ring

end Laplace

section Forms

/-- The product of tests, as a multilinear map. -/
def tens (n : ℕ) : MultilinearMap ℂ (fun _ : Fin n => YangMills.TestFunction) 𝓢(Points n, ℂ) := by
  classical
  have key : ∀ (m : Fin n → YangMills.TestFunction) (i : Fin n) (g : YangMills.TestFunction)
      (x : Points n), tensorS (Function.update m i g) x =
        g (x.ofLp i) * ∏ j ∈ Finset.univ \ {i}, m j (x.ofLp j) := by
    intro m i g x
    rw [tensorS_apply, ← Finset.prod_update_of_mem (Finset.mem_univ i)
      (fun j => m j (x.ofLp j)) (g (x.ofLp i))]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  exact MultilinearMap.mk' tensorS
    (fun m i g g' => by
      ext x
      change tensorS _ x = tensorS _ x + tensorS _ x
      rw [key, key, key]
      exact add_mul _ _ _)
    (fun m i c g => by
      ext x
      change tensorS _ x = c * tensorS _ x
      rw [key, key]
      exact mul_assoc _ _ _)

lemma tens_apply {n : ℕ} (f : Fin n → YangMills.TestFunction) : tens n f = tensorS f := rfl

/-- Differences of consecutive entries; the first entry is kept. -/
def dif {A : Type*} [AddCommGroup A] {n : ℕ} (x : Fin n → A) (k : Fin n) : A :=
  if k.val = 0 then x k else x k - x ⟨k.val - 1, by omega⟩

lemma dif_zero_imp {A : Type*} [AddCommGroup A] {n : ℕ} {x : Fin n → A} (h : ∀ k, dif x k = 0) :
    ∀ k, x k = 0 := by
  have : ∀ m : ℕ, ∀ hm : m < n, x ⟨m, hm⟩ = 0 := by
    intro m
    induction m with
    | zero => intro hm; simpa [dif] using h ⟨0, hm⟩
    | succ m ih =>
      intro hm
      have h1 := h ⟨m + 1, hm⟩
      simp only [dif, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel] at h1
      rw [ih (by omega), sub_zero] at h1
      exact h1
  exact fun k => this k.val k.isLt

/-- Differences, as a linear map. -/
def dlin (n : ℕ) : Points n →ₗ[ℝ] Points n where
  toFun x := WithLp.toLp 2 (dif x.ofLp)
  map_add' x y := by
    ext k : 1
    change dif (fun i => x.ofLp i + y.ofLp i) k = dif x.ofLp k + dif y.ofLp k
    unfold dif
    split_ifs
    · rfl
    · exact add_sub_add_comm _ _ _ _
  map_smul' c x := by
    ext k : 1
    change dif (fun i => c • x.ofLp i) k = c • dif x.ofLp k
    unfold dif
    split_ifs
    · rfl
    · rw [smul_sub]

lemma dlin_inj (n : ℕ) : Function.Injective (dlin n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  ext k : 1
  exact dif_zero_imp (fun k => congrArg (fun y : Points n => y.ofLp k) hx) k

/-- An injective linear map of a finite-dimensional space, as a change of variables. -/
def injE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E →ₗ[ℝ] E) (hf : Function.Injective f) : E ≃L[ℝ] E :=
  (LinearEquiv.ofInjectiveEndo f hf).toContinuousLinearEquiv

lemma injE_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E →ₗ[ℝ] E) (hf : Function.Injective f) (x : E) : injE f hf x = f x := rfl

/-- Differences, as a linear change of variables. -/
def dL (n : ℕ) : Points n ≃L[ℝ] Points n := injE (dlin n) (dlin_inj n)

lemma dL_eq {n : ℕ} (x : Points n) : dL n x = WithLp.toLp 2 (dif x.ofLp) := injE_apply _ (dlin_inj n) x

lemma dL_apply {n : ℕ} (x : Points n) (k : Fin n) : (dL n x).ofLp k = dif x.ofLp k := by
  rw [dL_eq]

/-- Pull back a test along the change of variables. -/
def pull (n : ℕ) : 𝓢(Points n, ℂ) →L[ℂ] 𝓢(Points n, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (dL n)

lemma pull_apply {n : ℕ} (F : 𝓢(Points n, ℂ)) (x : Points n) : pull n F x = F (dL n x) := rfl

lemma pull_tensor {n : ℕ} (f : Fin n → YangMills.TestFunction) (x : Points n) :
    pull n (tensorS f) x = ∏ k, f k (dif x.ofLp k) := by
  rw [pull_apply, tensorS_apply]
  exact Finset.prod_congr rfl fun k _ => by rw [dL_apply]

/-- The multilinear form of a distribution in the difference variables. -/
def frm {n : ℕ} (Λ : 𝓢(Points n, ℂ) →L[ℂ] ℂ) :
    MultilinearMap ℂ (fun _ : Fin n => YangMills.TestFunction) ℂ :=
  ((Λ.comp (pull n)).toLinearMap).compMultilinearMap (tens n)

lemma frm_apply {n : ℕ} (Λ : 𝓢(Points n, ℂ) →L[ℂ] ℂ) (f : Fin n → YangMills.TestFunction) :
    frm Λ f = Λ (pull n (tensorS f)) := rfl

lemma tens_semi {n : ℕ} (k m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Fin n → YangMills.TestFunction,
    SchwartzMap.seminorm ℂ k m (tensorS f) ≤ C * ∏ i, decS k m (f i) := by
  classical
  refine ⟨∑ p ∈ (Finset.univ : Finset (Fin n)).sym m, ((p : Multiset (Fin n)).countPerms : ℝ),
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _, fun f => ?_⟩
  have hd : 0 ≤ ∏ i, decS k m (f i) := Finset.prod_nonneg fun _ _ => apply_nonneg _ _
  refine SchwartzMap.seminorm_le_bound ℂ k m _
    (mul_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hd) fun x => ?_
  have hs : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      ContDiff ℝ m (fun x : Points n => f i (x.ofLp i)) := fun i _ =>
    ((f i).smooth m).comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => Spacetime) i).contDiff
  have h1 := norm_iteratedFDeriv_prod_le (𝕜 := ℝ) hs (x := x) (n := m) le_rfl
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have h2 : ‖x‖ ^ k ≤ ∏ i, (1 + ‖x.ofLp i‖) ^ k := by
    rw [Finset.prod_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (pts_norm x) k
  refine (mul_le_mul_of_nonneg_right h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _)).trans ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => ?_
  have hc : (p : Multiset (Fin n)).count i ≤ m := by
    refine (Multiset.count_le_card _ _).trans (le_of_eq ?_)
    exact p.2
  have h3 := (factor_iter (f i) i ((p : Multiset (Fin n)).count i) x).trans
    (decS_Bd k m univ (f i) _ hc (x.ofLp i) (mem_univ _))
  rw [one_pow, mul_one, ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at h3
  rw [mul_comm]
  exact h3

/-- A joint seminorm bound for products. -/
lemma tens_bound {n : ℕ} (q : Seminorm ℂ 𝓢(Points n, ℂ)) (hq : Continuous q) :
    ∃ (A : ℝ) (p : Seminorm ℂ YangMills.TestFunction), 0 ≤ A ∧ Continuous p ∧
      ∀ f : Fin n → YangMills.TestFunction, q (tensorS f) ≤ A * ∏ i, p (f i) := by
  obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ (Points n) ℂ) q hq
  choose D hD0 hD using tens_semi (n := n)
  let p : Seminorm ℂ YangMills.TestFunction := ∑ i ∈ s, decS i.1 i.2
  have hp : ∀ i ∈ s, ∀ f, decS i.1 i.2 f ≤ p f := fun i hi f => by
    rw [sum_semi]
    exact Finset.single_le_sum (f := fun i : ℕ × ℕ => decS i.1 i.2 f) (fun _ _ => apply_nonneg _ _) hi
  refine ⟨C * ∑ i ∈ s, D i.1 i.2, p, mul_nonneg C.2 (Finset.sum_nonneg fun _ _ => hD0 _ _),
    sum_cont s _ fun i => decS_cont _ _, fun f => ?_⟩
  have hpn : 0 ≤ ∏ i, p (f i) := Finset.prod_nonneg fun _ _ => apply_nonneg _ _
  refine (hC _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ C.2
  refine Seminorm.finset_sup_apply_le (mul_nonneg (Finset.sum_nonneg fun _ _ => hD0 _ _) hpn)
    fun i hi => ?_
  refine (hD i.1 i.2 f).trans (mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ => apply_nonneg _ _)
    (Finset.sum_nonneg fun _ _ => hD0 _ _))
  · exact Finset.single_le_sum (f := fun i : ℕ × ℕ => D i.1 i.2) (fun _ _ => hD0 _ _) hi
  · exact Finset.prod_le_prod (fun _ _ => apply_nonneg _ _) fun j _ => hp i hi _

lemma frm_bound {n : ℕ} (Λ : 𝓢(Points n, ℂ) →L[ℂ] ℂ) :
    ∃ (A : ℝ) (p : Seminorm ℂ YangMills.TestFunction), 0 ≤ A ∧ Continuous p ∧
      ∀ f, ‖frm Λ f‖ ≤ A * ∏ i, p (f i) :=
  tens_bound ((normSeminorm ℂ ℂ).comp (Λ.comp (pull n)).toLinearMap)
    (continuous_norm.comp (Λ.comp (pull n)).continuous)

/-- Fubini for products in the difference variables, up to a constant. -/
lemma dif_int (n : ℕ) : ∃ c : ℂ, c ≠ 0 ∧ ∀ f : Fin n → Spacetime → ℂ,
    ∫ x : Points n, ∏ i, f i (dif x.ofLp i) = c * ∏ i, ∫ y, f i y := by
  let e := (dL n).trans (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => Spacetime))
  let μ : Measure (Fin n → Spacetime) := (volume : Measure (Points n)).map e
  have : μ.IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  let c := Measure.addHaarScalarFactor μ (volume : Measure (Fin n → Spacetime))
  have hc : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  refine ⟨((c : ℝ) : ℂ), by exact_mod_cast hc.ne', fun f => ?_⟩
  have h1 : ∫ x : Points n, ∏ i, f i (dif x.ofLp i) = ∫ y, ∏ i, f i (y i) ∂μ :=
    (e.toHomeomorph.measurableEmbedding.integral_map fun y : Fin n → Spacetime => ∏ i, f i (y i)).symm
  have h2 : μ = c • (volume : Measure (Fin n → Spacetime)) :=
    Measure.isAddLeftInvariant_eq_smul _ _
  rw [h1, h2, integral_smul_nnreal_measure, integral_fintype_prod_volume_eq_prod]
  rfl

lemma bumpS {δ : ℝ} (hδ : 0 < δ) : ∃ φ : YangMills.TestFunction, ∫ v, φ v = 1 ∧ ∫ v, ‖φ v‖ = 1 ∧
    ∀ v, φ v ≠ 0 → ‖v‖ < δ := by
  let b : ContDiffBump (0 : Spacetime) := ⟨δ / 2, δ, by positivity, by linarith⟩
  have hbs : HasCompactSupport fun x => (b.normed volume x : ℂ) :=
    b.hasCompactSupport_normed.comp_left Complex.ofReal_zero
  let φ : YangMills.TestFunction :=
    hbs.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff_normed)
  have h : ∀ v, φ v = (b.normed volume v : ℂ) := fun _ => rfl
  refine ⟨φ, ?_, ?_, fun v hv => ?_⟩
  · simp only [h]
    rw [integral_complex_ofReal, b.integral_normed, Complex.ofReal_one]
  · simp only [h, Complex.norm_real, Real.norm_of_nonneg (b.nonneg_normed _)]
    exact b.integral_normed
  · have h1 : v ∈ Function.support (b.normed volume) := fun h0 => hv (by rw [h, h0, Complex.ofReal_zero])
    rw [b.support_normed_eq, mem_ball_zero_iff] at h1
    exact h1

/-- If all averages of the translates with weight `h` vanish, the functional vanishes at `h`. -/
lemma conv_zero (l : YangMills.TestFunction →ₗ[ℂ] ℂ) (p : Seminorm ℂ YangMills.TestFunction)
    (hp : Continuous p) (hl : ∀ g, ‖l g‖ ≤ p g) (h : YangMills.TestFunction)
    (H : ∀ g, ∫ a, h a * l (SchwartzMap.compSubConstCLM ℂ a g) = 0) : l h = 0 := by
  obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ Spacetime ℂ) p hp
  have hC0 : (0 : ℝ) ≤ C := C.2
  rw [← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε₀ hε₀ => ?_
  let ε : ℝ := ε₀ / (2 * C + 1)
  have hε : 0 < ε := by positivity
  have h1 : ∀ᶠ v in 𝓝 (0 : Spacetime), ∀ i ∈ s,
      SchwartzMap.seminorm ℂ i.1 i.2 (SchwartzMap.compSubConstCLM ℂ v h - h) < ε := by
    refine (Finset.eventually_all s).2 fun i _ => ?_
    have h3 : Tendsto (fun v : Spacetime => SchwartzMap.seminorm ℂ i.1 i.2
        (SchwartzMap.compSubConstCLM ℂ v h - h)) (𝓝 0) (𝓝 0) := by
      have h4 := ((seminorm_cont i.1 i.2).comp ((tr_cont h).sub (continuous_const (y := h)))).tendsto
        (0 : Spacetime)
      have h5 : SchwartzMap.seminorm ℂ i.1 i.2 (SchwartzMap.compSubConstCLM ℂ (0 : Spacetime) h - h) = 0 := by
        rw [SchwartzMap.compSubConstCLM_zero, ContinuousLinearMap.id_apply, sub_self, map_zero]
      rw [← h5]
      exact h4
    exact h3.eventually (gt_mem_nhds hε)
  obtain ⟨δ, hδ, hδ1⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨φ, hφ1, hφ2, hφ3⟩ := bumpS hδ
  let W := ∀ i : s, Jet Spacetime i.1.2
  let J : YangMills.TestFunction →ₗ[ℂ] W := LinearMap.pi fun i : s => jet i.1.1 i.1.2
  let Γ : YangMills.TestFunction →ₗ[ℂ] W × ℂ := J.prod l
  let K : Submodule ℂ (W × ℂ) := (LinearMap.range Γ).topologicalClosure
  have i2 : Integrable (fun v => h v • J (SchwartzMap.compSubConstCLM ℂ v φ)) :=
    Integrable.of_eval fun i => jet_int h φ i.1.1 i.1.2
  have i3 : Integrable (fun v => h v * l (SchwartzMap.compSubConstCLM ℂ v φ)) := by
    obtain ⟨N, q, _, hb⟩ := semi_growth p hp
    refine ((poly_int h N).mul_const (q φ)).mono' (smul_meas h.continuous
      ((lin_cont l p hp hl).comp (tr_cont φ))) (Eventually.of_forall fun v => ?_)
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hl _).trans (hb v φ)) (norm_nonneg _)
  have i4 : Integrable (fun v => h v • Γ (SchwartzMap.compSubConstCLM ℂ v φ)) := i2.prodMk i3
  have hI := int_mem K (Submodule.isClosed_topologicalClosure _) i4 fun v =>
    K.smul_mem _ (Submodule.le_topologicalClosure _ ⟨_, rfl⟩)
  have e2 : ∫ v, h v • Γ (SchwartzMap.compSubConstCLM ℂ v φ) =
      (∫ v, h v • J (SchwartzMap.compSubConstCLM ℂ v φ), 0) := by
    rw [← H φ]
    exact integral_pair i2 i3
  rw [e2] at hI
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ := Metric.mem_closure_iff.1 hI ε hε
  rw [Prod.dist_eq, max_lt_iff] at hg
  have g1 : ‖(∫ v, h v • J (SchwartzMap.compSubConstCLM ℂ v φ)) - J g‖ < ε := by
    rw [← dist_eq_norm]; exact hg.1
  have g2 : ‖l g‖ < ε := by
    have := hg.2
    rw [dist_eq_norm, zero_sub, norm_neg] at this
    exact this
  have h3 : ‖l (h - g)‖ ≤ C * (2 * ε) := by
    refine (hl _).trans ((hC _).trans (mul_le_mul_of_nonneg_left ?_ hC0))
    refine Seminorm.finset_sup_apply_le (by positivity) fun i hi => ?_
    refine (le_jet i.1 i.2 _).trans ?_
    have a1 := jet_near h φ i.1 i.2 hε.le hφ1 hφ2 fun v hv => (hδ1 (by
      rw [dist_zero_right]; exact hφ3 v hv) i hi).le
    have a2 : (∫ v, h v • J (SchwartzMap.compSubConstCLM ℂ v φ)) ⟨i, hi⟩ =
        ∫ v, h v • jet i.1 i.2 (SchwartzMap.compSubConstCLM ℂ v φ) :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun i : s => Jet Spacetime i.1.2)
        ⟨i, hi⟩).integral_comp_comm i2).symm
    have a3 := (norm_le_pi_norm ((∫ v, h v • J (SchwartzMap.compSubConstCLM ℂ v φ)) - J g)
      ⟨i, hi⟩).trans g1.le
    rw [Pi.sub_apply, a2] at a3
    have a4 : jet i.1 i.2 (h - g) =
        ((∫ v, h v • jet i.1 i.2 (SchwartzMap.compSubConstCLM ℂ v φ)) - jet i.1 i.2 g) -
        ((∫ v, h v • jet i.1 i.2 (SchwartzMap.compSubConstCLM ℂ v φ)) - jet i.1 i.2 h) := by
      rw [map_sub]; abel
    rw [a4]
    exact (norm_sub_le _ _).trans ((add_le_add a3 a1).trans (le_of_eq (by ring)))
  have h4 : l h = l (h - g) + l g := by rw [map_sub]; ring
  rw [h4, zero_add]
  refine (norm_add_le _ _).trans ((add_le_add h3 g2.le).trans (le_of_eq ?_))
  dsimp only [ε]
  field_simp

lemma multi_tend {X : Type*} {L : Filter X} (p : Seminorm ℂ YangMills.TestFunction) (hp : Continuous p) :
    ∀ (n : ℕ) (B : MultilinearMap ℂ (fun _ : Fin n => YangMills.TestFunction) ℂ) (A : ℝ),
      (∀ f, ‖B f‖ ≤ A * ∏ i, p (f i)) → ∀ (G : X → Fin n → YangMills.TestFunction)
      (g : Fin n → YangMills.TestFunction),
      (∀ i, Tendsto (fun x => G x i) L (𝓝 (g i))) → Tendsto (fun x => B (G x)) L (𝓝 (B g)) := by
  intro n
  induction n with
  | zero =>
    intro B A _ G g _
    exact tendsto_const_nhds.congr fun x => congrArg B (Subsingleton.elim _ _)
  | succ n ih =>
    intro B A hB G g hG
    have e : ∀ x, B (G x) = B.curryLeft (G x 0 - g 0) (Fin.tail (G x)) +
        B.curryLeft (g 0) (Fin.tail (G x)) := by
      intro x
      rw [← MultilinearMap.add_apply, ← map_add, sub_add_cancel, MultilinearMap.curryLeft_apply,
        Fin.cons_self_tail]
    have h1 := ih (B.curryLeft (g 0)) (A * p (g 0)) (curry_bound B p hB _)
      (fun x => Fin.tail (G x)) (Fin.tail g) fun i => hG i.succ
    have h2 : Tendsto (fun x => B.curryLeft (G x 0 - g 0) (Fin.tail (G x))) L (𝓝 0) := by
      have h4 : Tendsto (fun x => A * p (G x 0 - g 0) * ∏ i, p (Fin.tail (G x) i)) L
          (𝓝 (A * p (g 0 - g 0) * ∏ i, p (Fin.tail g i))) :=
        (((hp.tendsto _).comp ((hG 0).sub_const (g 0))).const_mul A).mul
          (tendsto_finsetProd _ fun i _ => (hp.tendsto _).comp (hG i.succ))
      simp only [sub_self, map_zero, mul_zero, zero_mul] at h4
      exact squeeze_zero_norm (fun x => curry_bound B p hB _ _) h4
    have h5 := h2.add h1
    rw [zero_add] at h5
    have h6 : B.curryLeft (g 0) (Fin.tail g) = B g := by
      rw [MultilinearMap.curryLeft_apply, Fin.cons_self_tail]
    rw [h6] at h5
    exact h5.congr fun x => (e x).symm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Differentiability of a family of tests, in every continuous seminorm. -/
def SD (f : V → YangMills.TestFunction) (ℓ : V →L[ℂ] ℂ) (κ : YangMills.TestFunction) (z : V) : Prop :=
  ∀ p : Seminorm ℂ YangMills.TestFunction, Continuous p →
    (fun z' => p (f z' - f z - ℓ (z' - z) • κ)) =o[𝓝 z] fun z' => z' - z

lemma SD.tend {f : V → YangMills.TestFunction} {ℓ : V →L[ℂ] ℂ} {κ : YangMills.TestFunction} {z : V}
    (h : SD f ℓ κ z) : Tendsto f (𝓝 z) (𝓝 (f z)) := by
  refine ((schwartz_withSeminorms ℂ Spacetime ℂ).tendsto_nhds _ _).2 fun i ε hε => ?_
  have hp := (schwartz_withSeminorms ℂ Spacetime ℂ).continuous_seminorm i
  set p := schwartzSeminormFamily ℂ Spacetime ℂ i
  have h0 : Tendsto (fun z' : V => z' - z) (𝓝 z) (𝓝 0) := by
    have : Tendsto (fun z' : V => z' - z) (𝓝 z) (𝓝 (z - z)) := tendsto_id.sub_const z
    rwa [sub_self] at this
  have h1 : Tendsto (fun z' => p (f z' - f z - ℓ (z' - z) • κ)) (𝓝 z) (𝓝 0) :=
    (h p hp).trans_tendsto h0
  have h2 : Tendsto (fun z' => ‖ℓ (z' - z)‖ * p κ) (𝓝 z) (𝓝 0) := by
    have := ((ℓ.continuous.tendsto 0).comp h0).norm.mul_const (p κ)
    simpa using this
  have h3 := h1.add h2
  rw [add_zero] at h3
  filter_upwards [h3.eventually (gt_mem_nhds hε)] with z' hz'
  refine lt_of_le_of_lt ?_ hz'
  have h4 : f z' - f z = (f z' - f z - ℓ (z' - z) • κ) + ℓ (z' - z) • κ := by abel
  rw [h4]
  refine (map_add_le_add p _ _).trans ?_
  rw [map_smul_eq_mul]
  simp

/-- A bounded multilinear form of differentiable families is differentiable. -/
lemma multi_diff (p : Seminorm ℂ YangMills.TestFunction) (hp : Continuous p) {z : V} :
    ∀ (n : ℕ) (B : MultilinearMap ℂ (fun _ : Fin n => YangMills.TestFunction) ℂ) (A : ℝ),
      0 ≤ A → (∀ f, ‖B f‖ ≤ A * ∏ i, p (f i)) → ∀ f : V → Fin n → YangMills.TestFunction,
      (∀ i, ∃ ℓ κ, SD (fun z => f z i) ℓ κ z) → DifferentiableAt ℂ (fun z' => B (f z')) z := by
  intro n
  induction n with
  | zero =>
    intro B A _ _ f _
    have : (fun z' => B (f z')) = fun _ => B (f z) :=
      funext fun x => congrArg B (Subsingleton.elim _ _)
    rw [this]
    exact differentiableAt_const _
  | succ n ih =>
    intro B A hA hB f hf
    obtain ⟨ℓ, κ, h0⟩ := hf 0
    have d1 := ih (B.curryLeft (f z 0)) (A * p (f z 0)) (mul_nonneg hA (apply_nonneg _ _))
      (curry_bound B p hB _) (fun z => Fin.tail (f z)) fun i => hf i.succ
    have d2 := ih (B.curryLeft κ) (A * p κ) (mul_nonneg hA (apply_nonneg _ _))
      (curry_bound B p hB _) (fun z => Fin.tail (f z)) fun i => hf i.succ
    let R : V → YangMills.TestFunction := fun z' => f z' 0 - f z 0 - ℓ (z' - z) • κ
    have hR0 : R z = 0 := by simp [R]
    have d3 : HasFDerivAt (fun z' => B.curryLeft (R z') (Fin.tail (f z'))) (0 : V →L[ℂ] ℂ) z := by
      rw [hasFDerivAt_iff_isLittleO]
      have h1 : (fun z' => B.curryLeft (R z') (Fin.tail (f z')) - B.curryLeft (R z) (Fin.tail (f z)) -
          (0 : V →L[ℂ] ℂ) (z' - z)) = fun z' => B.curryLeft (R z') (Fin.tail (f z')) := by
        funext z'
        rw [hR0, map_zero, MultilinearMap.zero_apply, ContinuousLinearMap.zero_apply, sub_zero, sub_zero]
      rw [h1]
      have h2 : Tendsto (fun z' => A * ∏ i, p (Fin.tail (f z') i)) (𝓝 z)
          (𝓝 (A * ∏ i, p (Fin.tail (f z) i))) :=
        (tendsto_finsetProd _ fun i _ => by
          obtain ⟨_, _, h⟩ := hf i.succ
          exact (hp.tendsto _).comp h.tend).const_mul A
      have h3 := (h0 p hp).norm_right.mul_isBigO (h2.isBigO_one ℝ)
      simp only [mul_one] at h3
      have h4 : (fun z' => B.curryLeft (R z') (Fin.tail (f z'))) =O[𝓝 z]
          fun z' => p (R z') * (A * ∏ i, p (Fin.tail (f z') i)) := by
        refine Asymptotics.isBigO_of_le _ fun z' => ?_
        refine (curry_bound B p hB _ _).trans (le_trans (le_of_eq ?_) (le_abs_self _))
        ring
      exact (h4.trans_isLittleO h3).of_norm_right
    have e : (fun z' => B (f z')) = fun z' => B.curryLeft (f z 0) (Fin.tail (f z')) +
        ℓ (z' - z) * B.curryLeft κ (Fin.tail (f z')) + B.curryLeft (R z') (Fin.tail (f z')) := by
      funext z'
      have h1 : f z' 0 = f z 0 + ℓ (z' - z) • κ + R z' := by simp only [R]; abel
      have h2 : B (f z') = B.curryLeft (f z' 0) (Fin.tail (f z')) := by
        rw [MultilinearMap.curryLeft_apply, Fin.cons_self_tail]
      rw [h2, h1, map_add, map_add, map_smul, MultilinearMap.add_apply, MultilinearMap.add_apply,
        MultilinearMap.smul_apply, smul_eq_mul]
    rw [e]
    have d4 : DifferentiableAt ℂ (fun z' => ℓ (z' - z)) z :=
      ℓ.differentiableAt.comp z (differentiableAt_id.sub_const z)
    exact (d1.add (d4.mul d2)).add d3.differentiableAt

end Forms

open scoped FourierTransform
section Support

/-- The same shift of all slots from `k` on. -/
def grp {n : ℕ} (k : Fin n) (a : Spacetime) : Points n := WithLp.toLp 2 fun i => if k ≤ i then a else 0

/-- The first slot carries no momentum. -/
def bs {n : ℕ} (k : Fin n) : Bool := decide (k.val = 0)

lemma bs_true {n : ℕ} {k : Fin n} : bs k = true ↔ k.val = 0 := by simp [bs]

lemma bs_false {n : ℕ} {k : Fin n} : bs k = false ↔ k.val ≠ 0 := by simp [bs]

lemma dif_sub {A : Type*} [AddCommGroup A] {n : ℕ} (x y : Fin n → A) (k : Fin n) :
    dif (fun i => x i - y i) k = dif x k - dif y k := by
  unfold dif
  split_ifs
  · rfl
  · exact sub_sub_sub_comm _ _ _ _

lemma dif_grp {n : ℕ} (k : Fin n) (a : Spacetime) (j : Fin n) :
    dif (grp k a).ofLp j = if j = k then a else 0 := by
  have h : ∀ i, (grp k a).ofLp i = if k ≤ i then a else 0 := fun _ => rfl
  unfold dif
  rw [h, h]
  by_cases h0 : j.val = 0
  · rw [if_pos h0]
    refine if_congr ?_ rfl rfl
    rw [Fin.le_def, Fin.ext_iff]; omega
  · rw [if_neg h0]
    by_cases h1 : j = k
    · subst h1
      rw [if_pos rfl, if_pos le_rfl, if_neg, sub_zero]
      rw [Fin.le_def, not_le]; change j.val - 1 < j.val; omega
    · rw [if_neg h1]
      by_cases h2 : k ≤ j
      · rw [if_pos h2, if_pos, sub_self]
        rw [Fin.le_def] at h2 ⊢
        rw [Fin.ext_iff] at h1
        change k.val ≤ j.val - 1; omega
      · rw [if_neg h2, if_neg, sub_self]
        rw [Fin.le_def] at h2 ⊢
        change ¬ k.val ≤ j.val - 1; omega

/-- Translations act slot by slot in the difference variables. -/
lemma tr_pull {n : ℕ} (x : Points n) (f : Fin n → YangMills.TestFunction) :
    SchwartzMap.compSubConstCLM ℂ x (pull n (tensorS f)) =
      pull n (tensorS fun k => SchwartzMap.compSubConstCLM ℂ (dif x.ofLp k) (f k)) := by
  ext y
  rw [SchwartzMap.compSubConstCLM_apply, pull_tensor, pull_tensor]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [SchwartzMap.compSubConstCLM_apply]
  exact congrArg (f k) (dif_sub y.ofLp x.ofLp k)

lemma tr_grp {n : ℕ} (k : Fin n) (a : Spacetime) (f : Fin n → YangMills.TestFunction)
    (g : YangMills.TestFunction) :
    SchwartzMap.compSubConstCLM ℂ (grp k a) (pull n (tensorS (Function.update f k g))) =
      pull n (tensorS (Function.update f k (SchwartzMap.compSubConstCLM ℂ a g))) := by
  rw [tr_pull]
  congr 2
  funext j
  rw [dif_grp]
  by_cases h : j = k
  · subst h; simp
  · rw [if_neg h, Function.update_of_ne h, Function.update_of_ne h, SchwartzMap.compSubConstCLM_zero]
    rfl

/-- The support condition. -/
def Sup {n : ℕ} (Λ : 𝓢(Points n, ℂ) →L[ℂ] ℂ) : Prop :=
  ∀ (k : Fin n) (h : YangMills.TestFunction) (U : Set Spacetime), IsOpen U →
    (∀ p ∈ forwardCone, (k.val = 0 → p = 0) → p ∈ U) →
    (∀ p ∈ U, ∫ a, h a * Complex.exp ((inner ℝ p a : ℝ) * Complex.I) = 0) →
    ∀ F, ∫ a, h a * Λ (SchwartzMap.compSubConstCLM ℂ (grp k a) F) = 0

/-- A momentum function vanishing near the allowed momenta. -/
def Off (b : Bool) (u : YangMills.TestFunction) : Prop :=
  ∃ ε > 0, ∀ x, (∀ s, -(ε / 2) < con b s x) → u x = 0

lemma con_allow {b : Bool} {p : Spacetime} (hp : p ∈ allow b) (s : Axis × Bool) : 0 ≤ con b s p := by
  obtain ⟨i, t⟩ := s
  have h := abs_le.1 (allow_abs hp i)
  cases t
  · rw [con_false]; linarith [h.2]
  · rw [con_true]; linarith [h.1]

lemma fourier_phase (u : YangMills.TestFunction) (p : Spacetime) :
    ∫ a, (𝓕 u : YangMills.TestFunction) a * Complex.exp ((inner ℝ p a : ℝ) * Complex.I) =
      u ((2 * Real.pi)⁻¹ • p) := by
  have h1 : (𝓕⁻ (𝓕 u : YangMills.TestFunction) : YangMills.TestFunction) = u :=
    FourierTransform.fourierInv_fourier_eq u
  have h2 : (𝓕⁻ (𝓕 u : YangMills.TestFunction) : YangMills.TestFunction) ((2 * Real.pi)⁻¹ • p) =
      u ((2 * Real.pi)⁻¹ • p) := by rw [h1]
  rw [← h2, SchwartzMap.fourierInv_coe, fourierInv_wav]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  dsimp only
  rw [mul_comm]
  congr 1
  unfold wav
  rw [real_inner_smul_right, real_inner_comm, ← mul_assoc,
    mul_inv_cancel₀ (by positivity : (2 * Real.pi) ≠ 0), one_mul]

lemma van {n : ℕ} {Λ : 𝓢(Points n, ℂ) →L[ℂ] ℂ} (hΛ : Sup Λ) (k : Fin n)
    (f : Fin n → YangMills.TestFunction) (u : YangMills.TestFunction) (hu : Off (bs k) u) :
    frm Λ (Function.update f k (𝓕 u)) = 0 := by
  classical
  obtain ⟨ε, hε, hu⟩ := hu
  obtain ⟨A, p, hA, hp, hb⟩ := frm_bound Λ
  let l : YangMills.TestFunction →ₗ[ℂ] ℂ := (frm Λ).toLinearMap f k
  have hl : ∀ g, l g = frm Λ (Function.update f k g) := fun _ => rfl
  have hc : 0 ≤ A * ∏ i ∈ Finset.univ.erase k, p (f i) :=
    mul_nonneg hA (Finset.prod_nonneg fun _ _ => apply_nonneg _ _)
  let C : NNReal := ⟨_, hc⟩
  rw [← hl]
  refine conv_zero l (C • p) (hp.const_smul C) (fun g => ?_) (𝓕 u) fun g => ?_
  · rw [hl]
    refine (hb _).trans (le_of_eq ?_)
    change _ = (A * ∏ i ∈ Finset.univ.erase k, p (f i)) * p g
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), Function.update_self]
    have : ∏ i ∈ Finset.univ.erase k, p (Function.update f k g i) =
        ∏ i ∈ Finset.univ.erase k, p (f i) :=
      Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [this]
    ring
  · let U : Set Spacetime := {q | ∀ s, -(ε / 2) < con (bs k) s ((2 * Real.pi)⁻¹ • q)}
    have hU : IsOpen U := by
      have : U = ⋂ s, {q | -(ε / 2) < con (bs k) s ((2 * Real.pi)⁻¹ • q)} := by
        ext q; simp [U]
      rw [this]
      exact isOpen_iInter_of_finite fun s => isOpen_lt continuous_const
        ((con (bs k) s).continuous.comp (continuous_const_smul _))
    have h1 := hΛ k (𝓕 u) U hU (fun q h1 h2 s => by
      have h3 : 0 ≤ con (bs k) s q := con_allow ⟨h1, fun h => h2 (bs_true.1 h)⟩ s
      rw [map_smul, smul_eq_mul]
      have : 0 ≤ (2 * Real.pi)⁻¹ * con (bs k) s q := mul_nonneg (by positivity) h3
      linarith) (fun q hq => by rw [fourier_phase]; exact hu _ hq)
      (pull n (tensorS (Function.update f k g)))
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    dsimp only
    rw [tr_grp, hl, frm_apply]

/-- Slots may be changed by anything vanishing near the allowed momenta. -/
lemma tele {n : ℕ} {Λ : 𝓢(Points n, ℂ) →L[ℂ] ℂ} (hΛ : Sup Λ) (f g : Fin n → YangMills.TestFunction)
    (h : ∀ k, ∃ u, f k - g k = 𝓕 u ∧ Off (bs k) u) : frm Λ f = frm Λ g := by
  classical
  have key : ∀ s : Finset (Fin n), frm Λ (s.piecewise f g) = frm Λ g := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.piecewise_empty]
    | insert k s hk ih =>
      obtain ⟨u, h1, h2⟩ := h k
      rw [Finset.piecewise_insert, ← ih, ← sub_eq_zero]
      have h3 : frm Λ (s.piecewise f g) = frm Λ (Function.update (s.piecewise f g) k (g k)) := by
        congr 1
        rw [← Finset.piecewise_eq_of_notMem s f g hk, Function.update_eq_self]
      rw [h3, ← MultilinearMap.map_update_sub, h1]
      exact van hΛ k _ u h2
  have := key Finset.univ
  rwa [Finset.piecewise_univ] at this

lemma chi_one {b : Bool} {ε : ℝ} (hε : 0 < ε) {x : Spacetime} (hx : ∀ s, -(ε / 2) < con b s x) :
    chi b ε x = 1 := cut_one _ hε hx

/-- The form does not see the width of the cutoff. -/
lemma width {n : ℕ} {Λ : 𝓢(Points n, ℂ) →L[ℂ] ℂ} (hΛ : Sup Λ) (ε ε' : ℝ) (w : Fin n → ℂ)
    (X : Fin n → Space) (h : ∀ k, gd (bs k) ε (w k)) (h' : ∀ k, gd (bs k) ε' (w k)) :
    frm Λ (fun k => 𝓕 (lap (bs k) ε (w k) (X k))) = frm Λ (fun k => 𝓕 (lap (bs k) ε' (w k) (X k))) := by
  refine tele hΛ _ _ fun k => ⟨lap (bs k) ε (w k) (X k) - lap (bs k) ε' (w k) (X k), ?_, ?_⟩
  · exact (map_sub (FourierTransform.fourierCLM ℂ 𝓢(Spacetime, ℂ)) _ _).symm
  · refine ⟨min ε ε', lt_min (h k).1 (h' k).1, fun x hx => ?_⟩
    change lap _ _ _ _ x - lap _ _ _ _ x = 0
    rw [lap_apply (h k), lap_apply (h' k),
      chi_one (h k).1 fun s => (by linarith [hx s, min_le_left ε ε'] : _ < _),
      chi_one (h' k).1 fun s => (by linarith [hx s, min_le_right ε ε'] : _ < _), sub_self]

/-- At height zero the multiplier does nothing. -/
lemma mlt_zero {n : ℕ} {Λ : 𝓢(Points n, ℂ) →L[ℂ] ℂ} (hΛ : Sup Λ) (s : Fin n → ℝ)
    (hs : ∀ k, ht (bs k) (s k)) (g : Fin n → YangMills.TestFunction) :
    frm Λ (fun k => 𝓕 (mlt (bs k) (s k) 0 (𝓕⁻ (g k)))) = frm Λ g := by
  refine tele hΛ _ _ fun k => ⟨mlt (bs k) (s k) 0 (𝓕⁻ (g k)) - 𝓕⁻ (g k), ?_, 1, one_pos, fun x hx => ?_⟩
  · have h1 := map_sub (FourierTransform.fourierCLM ℂ 𝓢(Spacetime, ℂ))
      (mlt (bs k) (s k) 0 (𝓕⁻ (g k))) (𝓕⁻ (g k))
    have h2 : (𝓕 (𝓕⁻ (g k) : YangMills.TestFunction) : YangMills.TestFunction) = g k :=
      FourierTransform.fourier_fourierInv_eq (g k)
    refine Eq.trans ?_ h1.symm
    change _ = _ - (𝓕 (𝓕⁻ (g k) : YangMills.TestFunction) : YangMills.TestFunction)
    rw [h2]
    rfl
  · change mlt _ _ _ _ x - _ = 0
    rw [mlt_apply (hs k) ⟨le_rfl, zero_le_one⟩, chi_one one_pos hx, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, one_mul, one_mul, sub_self]

lemma phs_real (y ξ : Spacetime) (v : ℂ) :
    Complex.exp (phs ((YangMills.time y : ℂ) + v) (YangMills.spatial y) ξ) =
      wav ξ y * Complex.exp (phs v 0 ξ) := by
  unfold wav
  rw [← Complex.exp_add]
  congr 1
  have h0 : spc 0 ξ = 0 := by
    rw [spc_apply]
    exact Finset.sum_eq_zero fun i _ => by simp
  have h1 : (inner ℝ ξ y : ℝ) = (∑ i : SpaceAxis, y i.castSucc * ξ i.castSucc) + y timeAxis * ξ timeAxis := by
    rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
    rfl
  have h2 : spc (YangMills.spatial y) ξ =
      ∑ i : SpaceAxis, 2 * Real.pi * Complex.I * (y i.castSucc : ℂ) * (ξ i.castSucc : ℂ) := spc_apply _ _
  have h3 : YangMills.time y = y timeAxis := rfl
  rw [phs_apply, phs_apply, h0, h1, h2, h3, tim_apply]
  push_cast
  rw [mul_add, add_mul _ _ Complex.I, Finset.mul_sum, Finset.sum_mul]
  have h4 : ∀ i : SpaceAxis, 2 * (Real.pi : ℂ) * Complex.I * (y i.castSucc : ℂ) * (ξ i.castSucc : ℂ) =
      2 * (Real.pi : ℂ) * ((y i.castSucc : ℂ) * (ξ i.castSucc : ℂ)) * Complex.I := fun i => by ring
  rw [Finset.sum_congr rfl fun i _ => h4 i]
  ring

/-- Real positions act by translation. -/
lemma lap_shift {b : Bool} {ε : ℝ} {v : ℂ} (h : gd b ε v) (y : Spacetime) :
    (𝓕 (lap b ε ((YangMills.time y : ℂ) + v) (YangMills.spatial y)) : YangMills.TestFunction) =
      SchwartzMap.compSubConstCLM ℂ y (𝓕 (lap b ε v 0)) := by
  have h' : gd b ε ((YangMills.time y : ℂ) + v) := by
    unfold gd at h ⊢
    rwa [Complex.add_im, Complex.ofReal_im, zero_add]
  ext w
  rw [SchwartzMap.compSubConstCLM_apply, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, fourier_wav,
    fourier_wav]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [lap_apply h', lap_apply h, phs_real, neg_sub, sub_eq_add_neg, wav_add, wav_comm ξ y]
  ring

/-- Convolution with the kernel is the multiplier in momentum space. -/
lemma lap_conv {b : Bool} {s r : ℝ} (hs : ht b s) (hr : r ∈ Icc (0 : ℝ) 1)
    (h : gd b 1 ((r * s : ℝ) * Complex.I)) (g : YangMills.TestFunction) (y : Spacetime) :
    ∫ x, g x * (𝓕 (lap b 1 ((r * s : ℝ) * Complex.I) 0) : YangMills.TestFunction) (y - x) =
      (𝓕 (mlt b s r (𝓕⁻ g)) : YangMills.TestFunction) y := by
  let κ := lap b 1 ((r * s : ℝ) * Complex.I) 0
  have h1 := SchwartzMap.integral_fourierInv_mul_eq g (packet κ 0 (-y))
  have h2 : ∀ x, (𝓕⁻ (packet κ 0 (-y)) : YangMills.TestFunction) x =
      (𝓕 κ : YangMills.TestFunction) (y - x) := by
    intro x
    rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe, fourierInv_wav, fourier_wav]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only
    rw [packet_apply, sub_zero, neg_sub, sub_eq_add_neg, wav_add, wav_comm x v]
    ring
  simp only [h2] at h1
  refine h1.symm.trans ?_
  rw [SchwartzMap.fourier_coe, fourier_wav]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  dsimp only
  have h3 : phs ((r * s : ℝ) * Complex.I) 0 v = r * phs (s * Complex.I) 0 v := by
    have h0 : spc 0 v = 0 := by
      rw [spc_apply]
      exact Finset.sum_eq_zero fun i _ => by simp
    rw [phs_apply, phs_apply, h0]
    push_cast
    ring
  rw [packet_apply, sub_zero, mlt_apply hs hr]
  change _ * (_ * lap b 1 ((r * s : ℝ) * Complex.I) 0 v) = _
  rw [lap_apply h, h3]
  ring

end Support

open scoped FourierTransform
section Final

/-- A seminorm of the Fourier transform. -/
def fsemi (p : Seminorm ℂ YangMills.TestFunction) : Seminorm ℂ YangMills.TestFunction :=
  p.comp (FourierTransform.fourierCLM ℂ 𝓢(Spacetime, ℂ)).toLinearMap

lemma fsemi_cont {p : Seminorm ℂ YangMills.TestFunction} (hp : Continuous p) : Continuous (fsemi p) :=
  hp.comp (FourierTransform.fourierCLM ℂ 𝓢(Spacetime, ℂ)).continuous

lemma fsemi_apply (p : Seminorm ℂ YangMills.TestFunction) (g : YangMills.TestFunction) :
    fsemi p g = p (𝓕 g) := rfl

/-- A seminorm of the inverse Fourier transform. -/
def isemi (p : Seminorm ℂ YangMills.TestFunction) : Seminorm ℂ YangMills.TestFunction :=
  p.comp (FourierTransform.fourierInvCLM ℂ 𝓢(Spacetime, ℂ)).toLinearMap

lemma isemi_cont {p : Seminorm ℂ YangMills.TestFunction} (hp : Continuous p) : Continuous (isemi p) :=
  hp.comp (FourierTransform.fourierInvCLM ℂ 𝓢(Spacetime, ℂ)).continuous

lemma isemi_apply (p : Seminorm ℂ YangMills.TestFunction) (g : YangMills.TestFunction) :
    isemi p g = p (𝓕⁻ g) := rfl

lemma dif_norm {A : Type*} [NormedAddCommGroup A] {n : ℕ} (x : Fin n → A) (k : Fin n) :
    ‖dif x k‖ ≤ 2 * ‖x‖ := by
  have h := norm_le_pi_norm x
  unfold dif
  split_ifs
  · linarith [h k, norm_nonneg x]
  · exact (norm_sub_le _ _).trans (by linarith [h k, h ⟨k.val - 1, by omega⟩])

lemma dif_im {n : ℕ} (z : Fin n → ℂ) (k : Fin n) : (dif z k).im = dif (fun i => (z i).im) k := by
  unfold dif
  split_ifs
  · rfl
  · exact Complex.sub_im _ _

/-- The width used at a point. -/
def wid {n : ℕ} (z : Fin n → ℂ) : ℝ := (1 + 2 * ‖z‖)⁻¹

lemma gd_of {n : ℕ} {z : Fin n → ℂ} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (h2 : ε * (2 * ‖z‖) ≤ 2) {k : Fin n}
    (h3 : k.val ≠ 0 → 0 < (dif z k).im) : gd (bs k) ε (dif z k) :=
  ⟨h0, h1, (mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans (dif_norm z k)) h0.le).trans h2,
    fun h => h3 (bs_false.1 h)⟩

lemma tube_dif {n : ℕ} {z : Fin n → ℂ} (hz : z ∈ Hierarchy.orderedTube n) (k : Fin n) (hk : k.val ≠ 0) :
    0 < (dif z k).im := by
  rw [dif_im]
  unfold dif
  rw [if_neg hk]
  exact sub_pos.2 (hz (show (⟨k.val - 1, by omega⟩ : Fin n) < k by rw [Fin.lt_def]; change k.val - 1 < k.val; omega))

lemma wid_gd {n : ℕ} {z : Fin n → ℂ} (hz : z ∈ Hierarchy.orderedTube n) (k : Fin n) :
    gd (bs k) (wid z) (dif z k) := by
  have h := norm_nonneg z
  refine gd_of (inv_pos.2 (by linarith)) (inv_le_one_of_one_le₀ (by linarith)) ?_ (tube_dif hz k)
  rw [inv_mul_le_iff₀ (by linarith)]
  linarith

/-- The Fourier–Laplace transform. -/
def Lapl {n : ℕ} (Λ : 𝓢(Points n, ℂ) →L[ℂ] ℂ) (c : ℂ) (z : Fin n → ℂ) (X : Fin n → Space) : ℂ :=
  c⁻¹ * frm Λ (fun k => 𝓕 (lap (bs k) (wid z) (dif z k) (dif X k)))

lemma Lapl_growth {n : ℕ} (Λ : 𝓢(Points n, ℂ) →L[ℂ] ℂ) (c : ℂ) :
    ∃ (A : ℝ) (K : ℕ), ∀ (z : Fin n → ℂ), ∀ δ ∈ Ioc (0 : ℝ) 1,
      (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X : Fin n → Space,
        ‖Lapl Λ c z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K := by
  obtain ⟨A, p, hA, hp, hb⟩ := frm_bound Λ
  obtain ⟨C, K, hC, hg⟩ := lap_growth (fsemi p) (fsemi_cont hp)
  refine ⟨‖c⁻¹‖ * (A * (C * 4 ^ K) ^ n), K * n, fun z δ hδ h X => ?_⟩
  have hz : z ∈ Hierarchy.orderedTube n := fun i j hij => by
    have := h i j hij
    change (z i).im < (z j).im
    linarith [hδ.1]
  have hR : 0 ≤ (1 + ‖z‖ + ‖X‖) / δ := div_nonneg (by positivity) hδ.1.le
  have h1 : ∀ k, p (𝓕 (lap (bs k) (wid z) (dif z k) (dif X k))) ≤
      C * 4 ^ K * ((1 + ‖z‖ + ‖X‖) / δ) ^ K := by
    intro k
    have h2 := hg (bs k) (wid z) δ (dif z k) (dif X k) (wid_gd hz k) hδ.1 hδ.2 fun hk => by
      rw [dif_im]
      unfold dif
      rw [if_neg (bs_false.1 hk)]
      refine h _ _ ?_
      have := bs_false.1 hk
      rw [Fin.lt_def]; change k.val - 1 < k.val; omega
    rw [fsemi_apply] at h2
    refine h2.trans ?_
    rw [mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ K) hC
    · have := (wid_gd hz k).1
      exact div_nonneg (by positivity) hδ.1.le
    · rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hδ.1.le
      unfold wid
      rw [inv_inv]
      linarith [dif_norm z k, dif_norm X k, norm_nonneg z, norm_nonneg X]
  unfold Lapl
  rw [norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hb _).trans ?_) (norm_nonneg _)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hA
  refine (Finset.prod_le_prod (fun _ _ => apply_nonneg _ _) fun k _ => h1 k).trans (le_of_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, pow_mul]

/-- A difference of times, as a functional. -/
def difL {n : ℕ} (k : Fin n) : (Fin n → ℂ) →L[ℂ] ℂ :=
  if k.val = 0 then ContinuousLinearMap.proj k
  else ContinuousLinearMap.proj k - ContinuousLinearMap.proj ⟨k.val - 1, by omega⟩

lemma difL_apply {n : ℕ} (k : Fin n) (z : Fin n → ℂ) : difL k z = dif z k := by
  unfold difL dif
  split_ifs <;> rfl

lemma Lapl_analytic {n : ℕ} {Λ : 𝓢(Points n, ℂ) →L[ℂ] ℂ} (hΛ : Sup Λ) (c : ℂ) (X : Fin n → Space) :
    DifferentiableOn ℂ (fun z => Lapl Λ c z X) (Hierarchy.orderedTube n) := by
  intro z hz
  obtain ⟨A, p, hA, hp, hb⟩ := frm_bound Λ
  let ε : ℝ := (2 + 2 * ‖z‖)⁻¹
  have hz0 := norm_nonneg z
  have hε : 0 < ε := inv_pos.2 (by linarith)
  have hε1 : ε ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hball : ∀ᶠ z' in 𝓝 z, ε * (2 * ‖z'‖) ≤ 2 := by
    have : ∀ᶠ z' in 𝓝 z, ‖z'‖ < ‖z‖ + 1 := (continuous_norm.tendsto z).eventually (gt_mem_nhds (by linarith))
    filter_upwards [this] with z' h
    rw [inv_mul_le_iff₀ (by linarith)]
    linarith
  have hgd : ∀ k, ∀ᶠ z' in 𝓝 z, gd (bs k) ε (dif z' k) := by
    intro k
    by_cases hk : k.val = 0
    · filter_upwards [hball] with z' h
      exact gd_of hε hε1 h fun h => absurd hk h
    · have h1 : Continuous fun z' : Fin n → ℂ => (difL k z').im :=
        Complex.continuous_im.comp (difL k).continuous
      have h2 : ∀ᶠ z' in 𝓝 z, 0 < (difL k z').im :=
        (h1.tendsto z).eventually (lt_mem_nhds (by rw [difL_apply]; exact tube_dif hz k hk))
      filter_upwards [hball, h2] with z' h h3
      rw [difL_apply] at h3
      exact gd_of hε hε1 h fun _ => h3
  have hd := multi_diff p hp (z := z) n (frm Λ) A hA hb
    (fun z' k => 𝓕 (lap (bs k) ε (dif z' k) (dif X k))) fun k => by
      refine ⟨difL k, 𝓕 (lapd (bs k) ε (dif z k) (dif X k)), fun q hq => ?_⟩
      obtain ⟨η, C, hη, hC, hr⟩ := rem_growth (hgd k).self_of_nhds (dif X k) (fsemi q) (fsemi_cont hq)
      have h3 : ∀ᶠ z' in 𝓝 z, 2 * ‖z' - z‖ < η := by
        have h4 : Continuous fun z' : Fin n → ℂ => 2 * ‖z' - z‖ := by fun_prop
        exact (h4.tendsto z).eventually (gt_mem_nhds (by simpa using hη))
      have h5 : (fun z' => q (𝓕 (lap (bs k) ε (dif z' k) (dif X k)) - 𝓕 (lap (bs k) ε (dif z k) (dif X k)) -
          difL k (z' - z) • 𝓕 (lapd (bs k) ε (dif z k) (dif X k)))) =O[𝓝 z] fun z' => ‖z' - z‖ ^ 2 := by
        refine Asymptotics.IsBigO.of_bound (4 * C) ?_
        filter_upwards [h3, hgd k] with z' a1 a2
        have e : dif z' k = dif z k + difL k (z' - z) := by
          rw [map_sub, difL_apply, difL_apply]; ring
        have a3 : ‖difL k (z' - z)‖ ≤ 2 * ‖z' - z‖ := by rw [difL_apply]; exact dif_norm _ _
        have a4 := hr (difL k (z' - z)) (a3.trans a1.le) (by rw [← e]; exact a2)
        rw [← e, fsemi_apply] at a4
        let T := FourierTransform.fourierCLM ℂ 𝓢(Spacetime, ℂ)
        have a5 : T (lap (bs k) ε (dif z' k) (dif X k) - lap (bs k) ε (dif z k) (dif X k) -
            difL k (z' - z) • lapd (bs k) ε (dif z k) (dif X k)) =
            T (lap (bs k) ε (dif z' k) (dif X k)) - T (lap (bs k) ε (dif z k) (dif X k)) -
            difL k (z' - z) • T (lapd (bs k) ε (dif z k) (dif X k)) := by
          rw [map_sub, map_sub, map_smul]
        rw [Real.norm_of_nonneg (apply_nonneg _ _), Real.norm_of_nonneg (by positivity)]
        refine (le_of_eq (congrArg q a5.symm)).trans (a4.trans ?_)
        have a6 : ‖difL k (z' - z)‖ ^ 2 ≤ (2 * ‖z' - z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) a3 2
        nlinarith [mul_le_mul_of_nonneg_left a6 hC]
      refine h5.trans_isLittleO ?_
      have h6 := Asymptotics.isLittleO_norm_pow_id (E' := Fin n → ℂ) one_lt_two
      have h7 : Tendsto (fun z' : Fin n → ℂ => z' - z) (𝓝 z) (𝓝 0) := by
        have : Tendsto (fun z' : Fin n → ℂ => z' - z) (𝓝 z) (𝓝 (z - z)) := tendsto_id.sub_const z
        rwa [sub_self] at this
      exact h6.comp_tendsto h7
  refine ((hd.const_mul c⁻¹).differentiableWithinAt).congr_of_eventuallyEq ?_ ?_
  · have h8 : ∀ᶠ z' in 𝓝 z, ∀ k, gd (bs k) ε (dif z' k) := eventually_all.2 hgd
    filter_upwards [nhdsWithin_le_nhds h8, self_mem_nhdsWithin] with z' b1 b2
    exact congrArg (c⁻¹ * ·) (width hΛ _ _ _ _ (wid_gd b2) b1)
  · exact congrArg (c⁻¹ * ·) (width hΛ _ _ _ _ (wid_gd hz) fun k => (hgd k).self_of_nhds)

/-- The multiplier in position space. -/
def Mr (b : Bool) (s r : ℝ) (g : YangMills.TestFunction) : YangMills.TestFunction :=
  𝓕 (mlt b s r (𝓕⁻ g))

lemma one_semi {n : ℕ} (P : Fin n → Seminorm ℂ YangMills.TestFunction) (hP : ∀ k, Continuous (P k)) :
    ∃ q : Seminorm ℂ YangMills.TestFunction, Continuous q ∧ ∀ k g, P k g ≤ q g := by
  classical
  have key : ∀ s : Finset (Fin n), ∃ q : Seminorm ℂ YangMills.TestFunction, Continuous q ∧
      ∀ k ∈ s, ∀ g, P k g ≤ q g := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, continuous_const, fun k hk => by simp at hk⟩
    | insert k s _ ih =>
      obtain ⟨q, hq, h⟩ := ih
      refine ⟨P k + q, (hP k).add hq, fun j hj g => ?_⟩
      change _ ≤ P k g + q g
      rcases Finset.mem_insert.1 hj with rfl | hj
      · linarith [apply_nonneg q g]
      · linarith [apply_nonneg (P k) g, h j hj g]
  obtain ⟨q, hq, h⟩ := key Finset.univ
  exact ⟨q, hq, fun k => h k (Finset.mem_univ k)⟩

lemma Mr_unif {n : ℕ} (s : Fin n → ℝ) (hs : ∀ k, ht (bs k) (s k)) (p : Seminorm ℂ YangMills.TestFunction)
    (hp : Continuous p) : ∃ q : Seminorm ℂ YangMills.TestFunction, Continuous q ∧
      ∀ k, ∀ r ∈ Icc (0 : ℝ) 1, ∀ g, p (Mr (bs k) (s k) r g) ≤ q g := by
  choose P hP h using fun k => mlt_unif (hs k) (fsemi p) (fsemi_cont hp)
  obtain ⟨q, hq, hh⟩ := one_semi (fun k => isemi (P k)) fun k => isemi_cont (hP k)
  exact ⟨q, hq, fun k r hr g => (h k r hr (𝓕⁻ g)).trans (hh k g)⟩

lemma Mr_lim {b : Bool} {s : ℝ} (hs : ht b s) (g : YangMills.TestFunction) :
    Tendsto (fun r => Mr b s r g) (𝓝[>] 0) (𝓝 (Mr b s 0 g)) := by
  refine ((schwartz_withSeminorms ℂ Spacetime ℂ).tendsto_nhds _ _).2 fun i ε hε => ?_
  have hp := (schwartz_withSeminorms ℂ Spacetime ℂ).continuous_seminorm i
  set p := schwartzSeminormFamily ℂ Spacetime ℂ i
  obtain ⟨q, hq, h⟩ := mlt_lim hs (fsemi p) (fsemi_cont hp)
  have h1 : Tendsto (fun r : ℝ => r * q (𝓕⁻ g)) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Continuous fun r : ℝ => r * q (𝓕⁻ g) := by fun_prop
    have h3 := h2.tendsto 0
    rw [zero_mul] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  filter_upwards [h1.eventually (gt_mem_nhds hε), Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with r a1 a2
  have h4 := h r ⟨a2.1.le, a2.2⟩ (𝓕⁻ g)
  have h5 := map_sub (FourierTransform.fourierCLM ℂ 𝓢(Spacetime, ℂ)) (mlt b s r (𝓕⁻ g)) (mlt b s 0 (𝓕⁻ g))
  refine lt_of_le_of_lt ((le_of_eq (congrArg p h5.symm)).trans h4) a1

/-- Values at small heights, as translates of one test. -/
lemma Lapl_shift {n : ℕ} {Λ : 𝓢(Points n, ℂ) →L[ℂ] ℂ} (hΛ : Sup Λ) (c : ℂ) {height : Fin n → ℝ}
    (hh : StrictMono height) {r : ℝ} (hr : 0 < r)
    (hg : ∀ k, gd (bs k) 1 ((r * dif height k : ℝ) * Complex.I)) (x : Points n) :
    Lapl Λ c (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) =
      c⁻¹ * Λ (SchwartzMap.compSubConstCLM ℂ x (pull n (tensorS fun k =>
        𝓕 (lap (bs k) 1 ((r * dif height k : ℝ) * Complex.I) 0)))) := by
  let z := Hierarchy.complexShift r height x
  have hz : z ∈ Hierarchy.orderedTube n := fun i j hij => by
    have h1 : ∀ i, (z i).im = r * height i := fun i => by
      change ((YangMills.time (x.ofLp i) : ℂ) + ((r * height i : ℝ) : ℂ) * Complex.I).im = _
      rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul, Complex.I_im, mul_one]
    change (z i).im < (z j).im
    rw [h1, h1]
    exact mul_lt_mul_of_pos_left (hh hij) hr
  have h2 : ∀ k, dif z k = (YangMills.time (dif x.ofLp k) : ℂ) + (r * dif height k : ℝ) * Complex.I := by
    intro k
    have h3 : ∀ i, z i = (YangMills.time (x.ofLp i) : ℂ) + ((r * height i : ℝ) : ℂ) * Complex.I := fun _ => rfl
    have h4 : ∀ a b : Spacetime, YangMills.time (a - b) = YangMills.time a - YangMills.time b := fun _ _ => rfl
    unfold dif
    split_ifs
    · exact h3 k
    · rw [h3, h3, h4]
      push_cast
      ring
  have h5 : ∀ k, dif (Hierarchy.spatialPoints x) k = YangMills.spatial (dif x.ofLp k) := by
    intro k
    unfold dif
    split_ifs
    · rfl
    · ext i; rfl
  have h6 : ∀ k, gd (bs k) 1 (dif z k) := fun k => by
    have := hg k
    rw [h2]
    unfold gd at this ⊢
    rwa [Complex.add_im, Complex.ofReal_im, zero_add]
  unfold Lapl
  rw [width hΛ (wid z) 1 (fun k => dif z k) (dif (Hierarchy.spatialPoints x)) (wid_gd hz) h6, tr_pull,
    ← frm_apply]
  congr 2
  funext k
  rw [h2, h5]
  exact lap_shift (hg k) _

/-- Integrals of translates against products. -/
lemma pair_tensor {n : ℕ} (Λ : 𝓢(Points n, ℂ) →L[ℂ] ℂ) {c : ℂ} (hc : c ≠ 0)
    (hci : ∀ f : Fin n → Spacetime → ℂ, ∫ x : Points n, ∏ i, f i (dif x.ofLp i) = c * ∏ i, ∫ y, f i y)
    (g κ m : Fin n → YangMills.TestFunction)
    (h : ∀ k y, ∫ x, g k x * κ k (y - x) = m k y) :
    ∫ x : Points n, pull n (tensorS g) x *
      (c⁻¹ * Λ (SchwartzMap.compSubConstCLM ℂ x (pull n (tensorS κ)))) = frm Λ m := by
  let H := pull n (tensorS κ)
  let F := pull n (tensorS g)
  let P : Seminorm ℂ 𝓢(Points n, ℂ) := (normSeminorm ℂ ℂ).comp Λ.toLinearMap
  have hP : Continuous P := continuous_norm.comp Λ.continuous
  have h1 := weak_int (μ := volume) (c := F) (G := fun x => SchwartzMap.compSubConstCLM ℂ x H)
    F.continuous (tr_cont H) (fun p hp => by
      obtain ⟨K, q, _, hq⟩ := semi_growth p hp
      refine ((poly_int F K).mul_const (q H)).mono' ?_ (Eventually.of_forall fun x => ?_)
      · exact (F.continuous.norm.mul (hp.comp (tr_cont H))).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (apply_nonneg _ _)), mul_assoc]
        exact mul_le_mul_of_nonneg_left (hq x H) (norm_nonneg _))
    (c • pull n (tensorS m)) (fun y => by
      have h2 := hci fun k x => g k x * κ k (dif y.ofLp k - x)
      change c * pull n (tensorS m) y = _
      rw [pull_tensor]
      rw [show (∏ k, m k (dif y.ofLp k)) = ∏ k, ∫ x, g k x * κ k (dif y.ofLp k - x) from
        Finset.prod_congr rfl fun k _ => (h k _).symm, ← h2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [Finset.prod_mul_distrib, SchwartzMap.compSubConstCLM_apply]
      change _ = pull n (tensorS g) x * pull n (tensorS κ) (y - x)
      rw [pull_tensor, pull_tensor]
      congr 1
      exact Finset.prod_congr rfl fun k _ => congrArg (κ k) (dif_sub y.ofLp x.ofLp k).symm)
    Λ.toLinearMap P hP (fun _ => le_rfl)
  have h3 : Λ (c • pull n (tensorS m)) = c * frm Λ m := by rw [map_smul, smul_eq_mul, frm_apply]
  have h4 : c * frm Λ m = ∫ x : Points n, F x * Λ (SchwartzMap.compSubConstCLM ℂ x H) := h3.symm.trans h1
  have h5 : frm Λ m = c⁻¹ * ∫ x : Points n, F x * Λ (SchwartzMap.compSubConstCLM ℂ x H) := by
    rw [← h4, inv_mul_cancel_left₀ hc]
  rw [h5, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change F x * (c⁻¹ * _) = c⁻¹ * (F x * _)
  ring

/-- Integration against a continuous function of polynomial growth. -/
lemma poly_pair {n : ℕ} (H : Points n → ℂ) (hH : Continuous H) {C : ℝ} {K : ℕ}
    (hb : ∀ x, ‖H x‖ ≤ C * (1 + ‖x‖) ^ K) : ∃ (l : 𝓢(Points n, ℂ) →ₗ[ℂ] ℂ) (p : Seminorm ℂ 𝓢(Points n, ℂ)),
      Continuous p ∧ (∀ F, ‖l F‖ ≤ p F) ∧ ∀ F, l F = ∫ x, F x * H x := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hb 0)
  have hi : ∀ F : 𝓢(Points n, ℂ), Integrable fun x => F x * H x := fun F => by
    refine ((poly_int F K).const_mul C).mono' (F.continuous.mul hH).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)).trans (le_of_eq (by ring))
  let l : 𝓢(Points n, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun F => ∫ x, F x * H x
      map_add' := fun F G => by
        rw [← integral_add (hi F) (hi G)]
        exact integral_congr_ae (Eventually.of_forall fun x => add_mul _ _ _)
      map_smul' := fun a F => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun x => mul_assoc _ _ _) }
  let N := K + (Module.finrank ℝ (Points n) + 1)
  let D : NNReal := ⟨C * ∫ x, wt (Points n) x, mul_nonneg hC (integral_nonneg fun x => by
    unfold wt; positivity)⟩
  refine ⟨l, D • decS N 0, (decS_cont N 0).const_smul D, fun F => ?_, fun _ => rfl⟩
  have h1 : ∀ x, ‖F x * H x‖ ≤ C * decS N 0 F * wt (Points n) x := by
    intro x
    have h2 := decS_Bd N 0 univ F 0 le_rfl x (mem_univ _)
    rw [norm_iteratedFDeriv_zero, one_pow, mul_one] at h2
    rw [norm_mul]
    have hx : 0 < 1 + ‖x‖ := by positivity
    have hd : 0 ≤ decS N 0 F := apply_nonneg _ _
    calc _ ≤ (decS N 0 F * ((1 + ‖x‖) ^ N)⁻¹) * (C * (1 + ‖x‖) ^ K) :=
          mul_le_mul h2 (hb x) (norm_nonneg _) (by positivity)
      _ = C * decS N 0 F * wt (Points n) x := by
          unfold wt
          rw [pow_add, mul_inv]
          field_simp
  refine (norm_integral_le_of_norm_le (wt_int.const_mul _) (Eventually.of_forall h1)).trans (le_of_eq ?_)
  rw [integral_const_mul]
  change _ = (C * ∫ x, wt (Points n) x) * decS N 0 F
  ring

/-- Slotwise data of a pair of points. -/
def sl {n : ℕ} (z : Points n × Points n) (i : Fin n) : Spacetime × Spacetime := (z.1.ofLp i, z.2.ofLp i)

lemma packet_tensor {n : ℕ} (φ : YangMills.TestFunction) (z : Points n × Points n) :
    packet (tensorS fun _ : Fin n => φ) z.1 z.2 = tensorS (packs φ (sl z)) := by
  ext y
  rw [packet_apply, tensorS_apply, tensorS_apply, wav_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold packs sl
  rw [packet_apply]
  rfl

lemma packet_smul {n : ℕ} (a : ℂ) (Φ : 𝓢(Points n, ℂ)) (z : Points n × Points n) :
    packet (a • Φ) z.1 z.2 = a • packet Φ z.1 z.2 := by
  ext y
  change _ = a * packet Φ z.1 z.2 y
  rw [packet_apply, packet_apply]
  change _ * (a * _) = _
  ring

/-- Uniformly bounded forms converging on products converge everywhere. -/
lemma pass {n : ℕ} (l : ℝ → 𝓢(Points n, ℂ) →ₗ[ℂ] ℂ) (l0 : 𝓢(Points n, ℂ) →ₗ[ℂ] ℂ)
    (p : ℝ → Seminorm ℂ 𝓢(Points n, ℂ)) (p0 : Seminorm ℂ 𝓢(Points n, ℂ))
    (hp0 : Continuous p0) (hl0 : ∀ F, ‖l0 F‖ ≤ p0 F) {A : ℝ} (hA : 0 ≤ A)
    (q : Seminorm ℂ YangMills.TestFunction) (hq : Continuous q)
    (h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), Continuous (p r) ∧ (∀ F, ‖l r F‖ ≤ p r F) ∧
      ∀ f : Fin n → YangMills.TestFunction, ‖l r (tensorS f)‖ ≤ A * ∏ i, q (f i))
    (h2 : ∀ f : Fin n → YangMills.TestFunction,
      Tendsto (fun r => l r (tensorS f)) (𝓝[>] 0) (𝓝 (l0 (tensorS f)))) (F : 𝓢(Points n, ℂ)) :
    Tendsto (fun r => l r F) (𝓝[>] 0) (𝓝 (l0 F)) := by
  obtain ⟨φ, hφ⟩ := window
  obtain ⟨c, hc, hci⟩ := pts_int n
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ two_pos
  let Φ : 𝓢(Points n, ℂ) := a • tensorS fun _ : Fin n => φ
  have hΦ : ∫ x, Φ x * Φ x = 1 := by
    have e : ∀ x, Φ x * Φ x = a ^ 2 * ∏ i, (fun y => φ y * φ y) (x.ofLp i) := by
      intro x
      change (a * tensorS (fun _ : Fin n => φ) x) * (a * tensorS (fun _ : Fin n => φ) x) = _
      rw [tensorS_apply, Finset.prod_mul_distrib]
      ring
    simp only [e]
    rw [integral_const_mul, hci fun _ y => φ y * φ y, ha, hφ, Finset.prod_const_one, mul_one,
      inv_mul_cancel₀ hc]
  have hpk : ∀ z : Points n × Points n, packet Φ z.1 z.2 = a • tensorS (packs φ (sl z)) := fun z => by
    rw [packet_smul, packet_tensor]
  obtain ⟨K, D, hD, hg⟩ := packet_growth φ q hq
  obtain ⟨Q, _, hQ⟩ := coef_decay Φ (K * n + (Module.finrank ℝ (Points n) + 1))
  have e0 := slot Φ hΦ F l0 p0 hp0 hl0
  rw [e0]
  have e1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∫ z : Points n × Points n, coef Φ F z.1 z.2 * l r (packet Φ z.1 z.2) =
      l r F := by
    filter_upwards [h1] with r hr
    exact (slot Φ hΦ F (l r) (p r) hr.1 hr.2.1).symm
  refine Tendsto.congr' e1 ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z : Points n × Points n => Q F * (‖a‖ * (A * D ^ n)) * (wt (Points n) z.1 * wt (Points n) z.2))
    ?_ ?_ (wt2_int.const_mul _) (Eventually.of_forall fun z => ?_)
  · filter_upwards [h1] with r hr
    exact ((coef_cont Φ F).mul ((lin_cont (l r) (p r) hr.1 hr.2.1).comp
      (packet_cont Φ))).aestronglyMeasurable
  · filter_upwards [h1] with r hr
    refine Eventually.of_forall fun z => ?_
    have b1 : ‖l r (packet Φ z.1 z.2)‖ ≤ ‖a‖ * (A * D ^ n) * ((1 + ‖z.1‖) ^ (K * n) * (1 + ‖z.2‖) ^ (K * n)) := by
      rw [hpk, map_smul, norm_smul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((hr.2.2 _).trans ?_) (norm_nonneg _)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hA
      calc _ ≤ ∏ i, D * ((1 + ‖z.1.ofLp i‖) ^ K * (1 + ‖z.2.ofLp i‖) ^ K) :=
            Finset.prod_le_prod (fun _ _ => apply_nonneg _ _) fun i _ => hg _ _
        _ = D ^ n * ((∏ i, (1 + ‖z.1.ofLp i‖) ^ K) * ∏ i, (1 + ‖z.2.ofLp i‖) ^ K) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              Finset.prod_mul_distrib]
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (prod_weight K z.1) (prod_weight K z.2)
            (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)) (by positivity)
    have b2 := hQ F z.1 z.2
    rw [norm_mul]
    have p1 : 0 < 1 + ‖z.1‖ := by positivity
    have p2 : 0 < 1 + ‖z.2‖ := by positivity
    calc _ ≤ ‖coef Φ F z.1 z.2‖ * (‖a‖ * (A * D ^ n) * ((1 + ‖z.1‖) ^ (K * n) * (1 + ‖z.2‖) ^ (K * n))) :=
          mul_le_mul_of_nonneg_left b1 (norm_nonneg _)
      _ = (‖coef Φ F z.1 z.2‖ * ((1 + ‖z.1‖) ^ (K * n + (Module.finrank ℝ (Points n) + 1)) *
            (1 + ‖z.2‖) ^ (K * n + (Module.finrank ℝ (Points n) + 1)))) *
            ((‖a‖ * (A * D ^ n)) * (wt (Points n) z.1 * wt (Points n) z.2)) := by
          unfold wt
          rw [pow_add (1 + ‖z.1‖) (K * n), pow_add (1 + ‖z.2‖) (K * n)]
          field_simp
      _ ≤ Q F * ((‖a‖ * (A * D ^ n)) * (wt (Points n) z.1 * wt (Points n) z.2)) :=
          mul_le_mul_of_nonneg_right b2 (by unfold wt; positivity)
      _ = _ := by ring
  · refine Tendsto.const_mul _ ?_
    rw [hpk, map_smul]
    exact ((h2 _).const_smul a).congr fun r => (map_smul (l r) _ _).symm

end Final

open scoped FourierTransform
section Deriv
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The derivative of a test in a fixed direction. -/
def dop (u : E) : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) := LineDeriv.lineDerivOpCLM ℂ 𝓢(E, ℂ) u

lemma dop_apply (u : E) (F : 𝓢(E, ℂ)) (x : E) : dop u F x = fderiv ℝ F x u := rfl

lemma dop_tr (u v : E) (F : 𝓢(E, ℂ)) :
    dop u (SchwartzMap.compSubConstCLM ℂ v F) = SchwartzMap.compSubConstCLM ℂ v (dop u F) := by
  ext x
  rw [dop_apply, SchwartzMap.compSubConstCLM_apply, dop_apply]
  have h : (⇑(SchwartzMap.compSubConstCLM ℂ v F) : E → ℂ) = fun x => F (x - v) := rfl
  rw [h, fderiv_comp_sub]

lemma dop_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) (b : ι → E) (F : 𝓢(E, ℂ)) :
    dop (∑ i ∈ s, a i • b i) F = ∑ i ∈ s, (a i : ℂ) • dop (b i) F := by
  classical
  ext x
  rw [dop_apply, map_sum]
  have h : ∀ r : Finset ι, (∑ i ∈ r, (a i : ℂ) • dop (b i) F) x = ∑ i ∈ r, (a i : ℂ) * fderiv ℝ F x (b i) := by
    intro r
    induction r using Finset.induction_on with
    | empty => simp
    | insert i r hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; rfl
  rw [h]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; exact Complex.real_smul

variable [MeasurableSpace E] [BorelSpace E]

lemma tr_line (Λ : 𝓢(E, ℂ) →L[ℂ] ℂ) (F : 𝓢(E, ℂ)) (x h : E) :
    Λ (SchwartzMap.compSubConstCLM ℂ (x + h) F) - Λ (SchwartzMap.compSubConstCLM ℂ x F) =
      ∫ r in (0 : ℝ)..1, Λ (SchwartzMap.compSubConstCLM ℂ (x + r • h) (dop (-h) F)) := by
  let G : ℝ → 𝓢(E, ℂ) := fun r => SchwartzMap.compSubConstCLM ℂ (x + r • h) (dop (-h) F)
  have hG : Continuous G := (tr_cont (dop (-h) F)).comp (by fun_prop)
  have key := weak_int (μ := volume.restrict (Ioc (0 : ℝ) 1)) (c := fun _ => (1 : ℂ)) (G := G)
    continuous_const hG (fun p hp => by
      have : Continuous fun r => ‖(1 : ℂ)‖ * p (G r) := continuous_const.mul (hp.comp hG)
      exact this.integrableOn_Ioc)
    (SchwartzMap.compSubConstCLM ℂ (x + h) F - SchwartzMap.compSubConstCLM ℂ x F) (fun y => by
      have h1 : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun r : ℝ => F (y - (x + r • h))) (G r y) r := by
        intro r _
        have h2 : HasDerivAt (fun r : ℝ => y - (x + r • h)) (-h) r := by
          simpa using ((((hasDerivAt_id r).smul_const h).const_add x).const_sub y)
        have h3 : HasFDerivAt F (fderiv ℝ F (y - (x + r • h))) (y - (x + r • h)) :=
          F.differentiableAt.hasFDerivAt
        exact h3.comp_hasDerivAt r h2
      have h4 : Continuous fun r => G r y := by
        have : (fun r => G r y) = fun r : ℝ => dop (-h) F (y - (x + r • h)) := rfl
        rw [this]
        exact (dop (-h) F).continuous.comp (by fun_prop)
      have h5 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (h4.intervalIntegrable 0 1)
      rw [intervalIntegral.integral_of_le zero_le_one] at h5
      simp only [one_mul]
      rw [h5, one_smul, zero_smul, add_zero]
      rfl)
    Λ.toLinearMap ((normSeminorm ℂ ℂ).comp Λ.toLinearMap) (continuous_norm.comp Λ.continuous) (fun _ => le_rfl)
  rw [intervalIntegral.integral_of_le zero_le_one]
  simp only [one_mul] at key
  rw [← map_sub]
  exact key

/-- A tempered functional is differentiable along translations. -/
lemma tr_deriv (Λ : 𝓢(E, ℂ) →L[ℂ] ℂ) (F : 𝓢(E, ℂ)) (x : E) :
    ∃ D : E →L[ℝ] ℂ, (∀ h, D h = Λ (SchwartzMap.compSubConstCLM ℂ x (dop (-h) F))) ∧
      HasFDerivAt (fun x => Λ (SchwartzMap.compSubConstCLM ℂ x F)) D x := by
  let b := stdOrthonormalBasis ℝ E
  let ψ : Fin (Module.finrank ℝ E) → E → ℂ := fun i y => Λ (SchwartzMap.compSubConstCLM ℂ y (dop (b i) F))
  have hψ : ∀ i, Continuous (ψ i) := fun i => Λ.continuous.comp (tr_cont _)
  have hexp : ∀ h y, Λ (SchwartzMap.compSubConstCLM ℂ y (dop (-h) F)) = ∑ i, ((-(inner ℝ (b i) h) : ℝ) : ℂ) * ψ i y := by
    intro h y
    have h1 : -h = ∑ i, (-(inner ℝ (b i) h) : ℝ) • b i := by
      simp_rw [neg_smul]
      rw [Finset.sum_neg_distrib, b.sum_repr' h]
    rw [h1, dop_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul]; rfl
  let D : E →L[ℝ] ℂ := ∑ i, (ContinuousLinearMap.smulRight (-(innerSL ℝ (b i))) (ψ i x))
  have hD : ∀ h, D h = Λ (SchwartzMap.compSubConstCLM ℂ x (dop (-h) F)) := by
    intro h
    rw [hexp]
    simp only [D, ContinuousLinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by
      simp [Complex.real_smul]
  refine ⟨D, hD, ?_⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let N : ℝ := Module.finrank ℝ E + 1
  have hN : 0 < N := by positivity
  have h1 : ∀ᶠ k in 𝓝 (0 : E), ∀ i, ‖ψ i (x + k) - ψ i x‖ < ε / N := by
    refine eventually_all.2 fun i => ?_
    have h2 : Continuous fun k => ‖ψ i (x + k) - ψ i x‖ := by have := hψ i; fun_prop
    have h3 := h2.tendsto 0
    simp only [add_zero, sub_self, norm_zero] at h3
    exact h3.eventually (gt_mem_nhds (by positivity))
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 h1
  filter_upwards [ball_mem_nhds (0 : E) hδ] with h hh
  have h2 : D h = ∫ r in (0 : ℝ)..1, D h := by simp
  have hc : Continuous fun r : ℝ => Λ (SchwartzMap.compSubConstCLM ℂ (x + r • h) (dop (-h) F)) :=
    Λ.continuous.comp ((tr_cont _).comp (by fun_prop))
  rw [tr_line, h2, ← intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (by simp)]
  have h3 : ∀ r ∈ uIoc (0 : ℝ) 1, ‖Λ (SchwartzMap.compSubConstCLM ℂ (x + r • h) (dop (-h) F)) - D h‖ ≤ ε * ‖h‖ := by
    intro r hr
    rw [uIoc_of_le zero_le_one] at hr
    rw [hD, hexp, hexp, ← Finset.sum_sub_distrib]
    have hrh : r • h ∈ ball (0 : E) δ := by
      rw [mem_ball_zero_iff] at hh ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
      nlinarith [norm_nonneg h, hr.2]
    calc _ ≤ ∑ i : Fin (Module.finrank ℝ E), ‖h‖ * (ε / N) := by
          refine norm_sum_le_of_le _ fun i _ => ?_
          rw [← mul_sub, norm_mul]
          refine mul_le_mul ?_ (hb _ hrh i).le (norm_nonneg _) (norm_nonneg _)
          rw [Complex.norm_real, norm_neg]
          have := norm_inner_le_norm (𝕜 := ℝ) (b i) h
          rwa [b.norm_eq_one, one_mul] at this
      _ = (Module.finrank ℝ E : ℝ) * (‖h‖ * (ε / N)) := by simp
      _ ≤ N * (‖h‖ * (ε / N)) := mul_le_mul_of_nonneg_right (by simp [N]) (by positivity)
      _ = ε * ‖h‖ := by field_simp
  have h4 := intervalIntegral.norm_integral_le_of_norm_le_const h3
  simpa using h4

end Deriv

section Joint
variable {n : ℕ}

lemma Sup.der {Λ : 𝓢(Points n, ℂ) →L[ℂ] ℂ} (hΛ : Sup Λ) (u : Points n) :
    Sup (Λ.comp (dop u)) := by
  intro k h U hU h1 h2 F
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun a => ?_)) (hΛ k h U hU h1 h2 (dop u F))
  change h a * Λ (dop u _) = _
  rw [dop_tr]

def lcm {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (f : A →ₗ[ℝ] B) : A →L[ℝ] B := LinearMap.toContinuousLinearMap f

lemma lcm_apply {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (f : A →ₗ[ℝ] B) (x : A) : lcm f x = f x := rfl

/-- The point with given time and position. -/
def pt1 (t : ℝ) (X : Space) : Spacetime := WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun a => X a) t)

lemma pt1_add (t s : ℝ) (X Y : Space) : pt1 (t + s) (X + Y) = pt1 t X + pt1 s Y := by
  refine PiLp.ext fun a => ?_
  change Fin.snoc (α := fun _ => ℝ) (fun a => X a + Y a) (t + s) a =
    Fin.snoc (α := fun _ => ℝ) (fun a => X a) t a + Fin.snoc (α := fun _ => ℝ) (fun a => Y a) s a
  refine Fin.lastCases ?_ (fun b => ?_) a
  · rw [Fin.snoc_last, Fin.snoc_last, Fin.snoc_last]
  · rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]

lemma pt1_smul (r t : ℝ) (X : Space) : pt1 (r * t) (r • X) = r • pt1 t X := by
  refine PiLp.ext fun a => ?_
  change Fin.snoc (α := fun _ => ℝ) (fun a => r * X a) (r * t) a = r * Fin.snoc (α := fun _ => ℝ) (fun a => X a) t a
  refine Fin.lastCases ?_ (fun b => ?_) a
  · rw [Fin.snoc_last, Fin.snoc_last]
  · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]

def ptl (n : ℕ) : ((Fin n → ℝ) × (Fin n → Space)) →ₗ[ℝ] Points n where
  toFun := fun p => WithLp.toLp 2 fun i => pt1 (p.1 i) (p.2 i)
  map_add' := fun p q => PiLp.ext fun i => pt1_add _ _ _ _
  map_smul' := fun r p => PiLp.ext fun i => pt1_smul _ _ _

/-- The configuration with given times and positions. -/
def pt (n : ℕ) : ((Fin n → ℝ) × (Fin n → Space)) →L[ℝ] Points n := lcm (ptl n)

lemma pt_apply (p : (Fin n → ℝ) × (Fin n → Space)) (i : Fin n) : (pt n p).ofLp i =
    pt1 (p.1 i) (p.2 i) := rfl

lemma pt_time (p : (Fin n → ℝ) × (Fin n → Space)) (i : Fin n) : YangMills.time ((pt n p).ofLp i) = p.1 i := by
  rw [pt_apply]; simp [YangMills.time, pt1]

lemma pt_space (p : (Fin n → ℝ) × (Fin n → Space)) (i : Fin n) : YangMills.spatial ((pt n p).ofLp i) = p.2 i := by
  rw [pt_apply]; ext a; simp [YangMills.spatial, pt1]

/-- The kernel at a point of the tube. -/
def ker (v : Fin n → ℂ) : 𝓢(Points n, ℂ) :=
  pull n (tensorS fun k => 𝓕 (lap (bs k) (wid v) (dif v k) 0))

lemma Lapl_tr {Λ : 𝓢(Points n, ℂ) →L[ℂ] ℂ} (hΛ : Sup Λ) (c : ℂ) {v : Fin n → ℂ}
    (hv : v ∈ Hierarchy.orderedTube n) (p : (Fin n → ℝ) × (Fin n → Space)) :
    Lapl Λ c (fun i => (p.1 i : ℂ) + v i) p.2 = c⁻¹ * Λ (SchwartzMap.compSubConstCLM ℂ (pt n p) (ker v)) := by
  let x := pt n p
  let z : Fin n → ℂ := fun i => (p.1 i : ℂ) + v i
  have him : ∀ i, (z i).im = (v i).im := fun i => by simp [z]
  have hz : z ∈ Hierarchy.orderedTube n := fun i j hij => by
    change (z i).im < (z j).im
    rw [him, him]; exact hv hij
  have h2 : ∀ k, dif z k = (YangMills.time (dif x.ofLp k) : ℂ) + dif v k := by
    intro k
    have h3 : ∀ i, z i = (YangMills.time (x.ofLp i) : ℂ) + v i := fun i => by
      rw [show YangMills.time (x.ofLp i) = p.1 i from pt_time p i]
    have h4 : ∀ a b : Spacetime, YangMills.time (a - b) = YangMills.time a - YangMills.time b := fun _ _ => rfl
    unfold dif
    split_ifs
    · exact h3 k
    · rw [h3, h3, h4]
      push_cast
      ring
  have h5 : ∀ k, dif p.2 k = YangMills.spatial (dif x.ofLp k) := by
    intro k
    have h3 : ∀ i, p.2 i = YangMills.spatial (x.ofLp i) := fun i => (pt_space p i).symm
    unfold dif
    split_ifs
    · exact h3 k
    · rw [h3, h3]; ext i; rfl
  have h6 : ∀ k, gd (bs k) (wid v) (dif z k) := fun k => by
    have := wid_gd hv k
    rw [h2]
    unfold gd at this ⊢
    rwa [Complex.add_im, Complex.ofReal_im, zero_add]
  change Lapl Λ c z p.2 = _
  unfold Lapl
  rw [width hΛ (wid z) (wid v) (fun k => dif z k) (dif p.2) (wid_gd hz) h6]
  unfold ker
  rw [tr_pull, ← frm_apply]
  congr 2
  funext k
  rw [h2, h5]
  exact lap_shift (wid_gd hv k) _

lemma Lapl_at {Λ : 𝓢(Points n, ℂ) →L[ℂ] ℂ} (hΛ : Sup Λ) (c : ℂ) {v : Fin n → ℂ}
    (hv : v ∈ Hierarchy.orderedTube n) (X : Fin n → Space) :
    Lapl Λ c v X = c⁻¹ * Λ (SchwartzMap.compSubConstCLM ℂ (pt n (0, X)) (ker v)) := by
  rw [← Lapl_tr hΛ c hv]
  congr 1
  funext i
  simp

/-- Real translations differentiate the transform into a transform of the same kind. -/
lemma Lapl_deriv {Λ : 𝓢(Points n, ℂ) →L[ℂ] ℂ} (hΛ : Sup Λ) (c : ℂ) {v : Fin n → ℂ}
    (hv : v ∈ Hierarchy.orderedTube n) (X : Fin n → Space) :
    ∃ D : ((Fin n → ℝ) × (Fin n → Space)) →L[ℝ] ℂ,
      (∀ h, D h = Lapl (Λ.comp (dop (-(pt n h)))) c v X) ∧
      HasFDerivAt (fun p : (Fin n → ℝ) × (Fin n → Space) => Lapl Λ c (fun i => (p.1 i : ℂ) + v i) p.2) D (0, X) := by
  obtain ⟨D, hD, hD1⟩ := tr_deriv Λ (ker v) (pt n (0, X))
  refine ⟨c⁻¹ • (D.comp (pt n)), fun h => ?_, ?_⟩
  · rw [Lapl_at (hΛ.der _) c hv]
    change c⁻¹ * D (pt n h) = c⁻¹ * Λ (dop _ _)
    rw [hD, dop_tr]
  · have h1 := (HasFDerivAt.comp (0, X) hD1 (pt n).hasFDerivAt).const_mul c⁻¹
    have h2 : (fun p : (Fin n → ℝ) × (Fin n → Space) => Lapl Λ c (fun i => (p.1 i : ℂ) + v i) p.2) =
        fun p => c⁻¹ * ((fun x => Λ (SchwartzMap.compSubConstCLM ℂ x (ker v))) ∘ (pt n)) p :=
      funext fun p => Lapl_tr hΛ c hv p
    rw [h2]
    exact h1

lemma tube_open (n : ℕ) : IsOpen (Hierarchy.orderedTube n) := by
  have : Hierarchy.orderedTube n = ⋂ (i : Fin n) (j : Fin n) (_ : i < j), {z | (z i).im < (z j).im} := by
    ext z; simp [Hierarchy.orderedTube, StrictMono]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
    isOpen_lt (Complex.continuous_im.comp (continuous_apply i)) (Complex.continuous_im.comp (continuous_apply j))

lemma Lapl_local (Λ : 𝓢(Points n, ℂ) →L[ℂ] ℂ) (c : ℂ) {z0 : Fin n → ℂ} (hz : z0 ∈ Hierarchy.orderedTube n)
    (R : ℝ) (hR : 0 ≤ R) : ∃ M, ∀ᶠ z in 𝓝 z0, ∀ X : Fin n → Space, ‖X‖ ≤ R → ‖Lapl Λ c z X‖ ≤ M := by
  obtain ⟨A, K, h⟩ := Lapl_growth Λ c
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i j, i < j → δ < (z0 j).im - (z0 i).im := by
    simp only [eventually_all]
    exact fun i j hij => nhdsWithin_le_nhds (gt_mem_nhds (sub_pos.2 (hz hij)))
  obtain ⟨δ, h2, h3⟩ := (h1.and (Ioc_mem_nhdsGT (zero_lt_one' ℝ))).exists
  have h4 : ∀ᶠ z in 𝓝 z0, ∀ i j, i < j → δ < (z j).im - (z i).im := by
    simp only [eventually_all]
    intro i j hij
    have : Continuous fun z : Fin n → ℂ => (z j).im - (z i).im :=
      (Complex.continuous_im.comp (continuous_apply j)).sub (Complex.continuous_im.comp (continuous_apply i))
    exact (this.tendsto z0).eventually (lt_mem_nhds (h2 i j hij))
  have h5 : ∀ᶠ z in 𝓝 z0, ‖z‖ < ‖z0‖ + 1 :=
    (continuous_norm.tendsto z0).eventually (gt_mem_nhds (by linarith))
  refine ⟨|A| * ((1 + (‖z0‖ + 1) + R) / δ) ^ K, ?_⟩
  filter_upwards [h4, h5] with z a1 a2 X hX
  refine (h z δ h3 (fun i j hij => (a1 i j hij).le) X).trans ?_
  have hδ := h3.1
  refine mul_le_mul (le_abs_self A) (pow_le_pow_left₀ (by positivity) ?_ K) (by positivity) (abs_nonneg _)
  exact div_le_div_of_nonneg_right (by linarith) hδ.le

/-- The coordinate directions. -/
def ti (k : Fin n) : (Fin n → ℝ) × (Fin n → Space) := (Pi.single k 1, 0)
def xi (k : Fin n × SpaceAxis) : (Fin n → ℝ) × (Fin n → Space) := (0, Pi.single k.1 (EuclideanSpace.single k.2 1))

def czi (k : Fin n) : (Fin n → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) k
def cxi (k : Fin n × SpaceAxis) : (Fin n → Space) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp ((EuclideanSpace.proj k.2 : Space →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Space) k.1))

def P1 (Λ : 𝓢(Points n, ℂ) →L[ℂ] ℂ) (c : ℂ) (z : Fin n → ℂ) (X : Fin n → Space) : (Fin n → ℂ) →L[ℝ] ℂ :=
  ∑ k, Lapl (Λ.comp (dop (-(pt n (ti k))))) c z X • czi k
def P2 (Λ : 𝓢(Points n, ℂ) →L[ℂ] ℂ) (c : ℂ) (z : Fin n → ℂ) (X : Fin n → Space) : (Fin n → Space) →L[ℝ] ℂ :=
  ∑ k, Lapl (Λ.comp (dop (-(pt n (xi k))))) c z X • cxi k

lemma Lapl_z {Λ : 𝓢(Points n, ℂ) →L[ℂ] ℂ} (hΛ : Sup Λ) (c : ℂ) {z : Fin n → ℂ}
    (hz : z ∈ Hierarchy.orderedTube n) (X : Fin n → Space) :
    HasFDerivAt (fun z => Lapl Λ c z X) (P1 Λ c z X) z := by
  have h1 := ((Lapl_analytic hΛ c X z hz).differentiableAt ((tube_open n).mem_nhds hz)).hasFDerivAt
  obtain ⟨D, hD, hD1⟩ := Lapl_deriv hΛ c hz X
  have h2 : ∀ k, fderiv ℂ (fun z => Lapl Λ c z X) z (Pi.single k 1) =
      Lapl (Λ.comp (dop (-(pt n (ti k))))) c z X := by
    intro k
    rw [← hD]
    let a : ℝ → (Fin n → ℝ) × (Fin n → Space) := fun s => (0, X) + s • ti k
    have h3 : HasDerivAt a (ti k) 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const (ti k)).const_add ((0, X) : (Fin n → ℝ) × (Fin n → Space))).congr_deriv
        (one_smul _ _)
    have h4 : HasFDerivAt (fun p : (Fin n → ℝ) × (Fin n → Space) => Lapl Λ c (fun i => (p.1 i : ℂ) + z i) p.2) D (a 0) := by
      simpa [a] using hD1
    have h5 := h4.comp_hasDerivAt (0 : ℝ) h3
    let e : ℝ → (Fin n → ℂ) := fun s => z + s • (Pi.single k 1 : Fin n → ℂ)
    have h6 : HasDerivAt e (Pi.single k 1) 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k 1 : Fin n → ℂ)).const_add z).congr_deriv (one_smul _ _)
    have h7 : HasFDerivAt (fun z => Lapl Λ c z X) ((fderiv ℂ (fun z => Lapl Λ c z X) z).restrictScalars ℝ) (e 0) := by
      have : e 0 = z := by simp [e]
      rw [this]; exact h1.restrictScalars ℝ
    have h8 := h7.comp_hasDerivAt (0 : ℝ) h6
    have h9 : (fun p : (Fin n → ℝ) × (Fin n → Space) => Lapl Λ c (fun i => (p.1 i : ℂ) + z i) p.2) ∘ a =
        (fun z => Lapl Λ c z X) ∘ e := by
      funext s
      have e1 : (a s).2 = X := by simp [a, ti]
      have e2 : (fun i => (((a s).1 i : ℝ) : ℂ) + z i) = e s := by
        funext i
        by_cases hi : i = k
        · subst hi; simp [a, ti, e, add_comm]
        · simp [a, ti, e, hi]
      simp only [Function.comp, e1, e2]
    rw [h9] at h5
    exact h8.unique h5
  have h3 : P1 Λ c z X = (fderiv ℂ (fun z => Lapl Λ c z X) z).restrictScalars ℝ := by
    ext w
    have h4 : w = ∑ k, w k • (Pi.single k 1 : Fin n → ℂ) := by
      funext i; simp [Finset.sum_apply, Pi.single_apply]
    change P1 Λ c z X w = fderiv ℂ (fun z => Lapl Λ c z X) z w
    conv_rhs => rw [h4, map_sum]
    simp only [P1, ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, h2]
    change _ * w k = w k * _
    exact mul_comm _ _
  rw [h3]
  exact h1.restrictScalars ℝ

lemma Lapl_x {Λ : 𝓢(Points n, ℂ) →L[ℂ] ℂ} (hΛ : Sup Λ) (c : ℂ) {z : Fin n → ℂ}
    (hz : z ∈ Hierarchy.orderedTube n) (X : Fin n → Space) :
    HasFDerivAt (fun X => Lapl Λ c z X) (P2 Λ c z X) X := by
  obtain ⟨D, hD, hD1⟩ := Lapl_deriv hΛ c hz X
  have h1 : HasFDerivAt (fun X : Fin n → Space => ((0, X) : (Fin n → ℝ) × (Fin n → Space)))
      (ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin n → Space)) X := hasFDerivAt_prodMk_right 0 X
  have h2 := HasFDerivAt.comp X hD1 h1
  have h3 : (fun p : (Fin n → ℝ) × (Fin n → Space) => Lapl Λ c (fun i => (p.1 i : ℂ) + z i) p.2) ∘
      (fun X => (0, X)) = fun X => Lapl Λ c z X := by
    funext Y
    simp only [Function.comp]
    congr 1
    funext i; simp
  rw [h3] at h2
  have h4 : P2 Λ c z X = D.comp (ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin n → Space)) := by
    ext V
    have h5 : ((0, V) : (Fin n → ℝ) × (Fin n → Space)) = ∑ k : Fin n × SpaceAxis, (V k.1 k.2) • xi k := by
      refine Prod.ext ?_ ?_
      · simp [Prod.fst_sum, xi]
      · rw [Prod.snd_sum]
        funext i
        ext a
        rw [Fintype.sum_prod_type]
        simp [xi, Finset.sum_apply, Pi.single_apply, apply_ite, Finset.sum_ite_eq]
    change P2 Λ c z X V = D (0, V)
    rw [h5, map_sum]
    simp only [P2, ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hD, Complex.real_smul]
    change _ * ((V k.1 k.2 : ℝ) : ℂ) = _
    exact mul_comm _ _
  rw [h4]
  exact h2

lemma Lapl_cont {Λ : 𝓢(Points n, ℂ) →L[ℂ] ℂ} (hΛ : Sup Λ) (c : ℂ) :
    ContinuousOn (fun p : (Fin n → ℂ) × (Fin n → Space) => Lapl Λ c p.1 p.2) (Hierarchy.orderedTube n ×ˢ univ) := by
  rintro ⟨z0, X0⟩ ⟨hz, _⟩
  refine ContinuousAt.continuousWithinAt ?_
  choose M hM using fun k : Fin n × SpaceAxis =>
    Lapl_local (Λ.comp (dop (-(pt n (xi k))))) c hz (‖X0‖ + 1) (by positivity)
  let C : ℝ := ∑ k, |M k| * ‖cxi k‖
  have h1 : ∀ᶠ z in 𝓝 z0, ∀ X ∈ ball X0 1, ‖Lapl Λ c z X - Lapl Λ c z X0‖ ≤ C * ‖X - X0‖ := by
    filter_upwards [(tube_open n).mem_nhds hz, eventually_all.2 hM] with z a1 a2 X hX
    refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (s := ball X0 1)
      (f := fun X => Lapl Λ c z X) (f' := fun X => P2 Λ c z X)
      (fun Y _ => (Lapl_x hΛ c a1 Y).hasFDerivWithinAt) (fun Y hY => ?_) (convex_ball _ _)
      (mem_ball_self one_pos) hX
    refine norm_sum_le_of_le _ fun k _ => ?_
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_right ((a2 k Y ?_).trans (le_abs_self _)) (norm_nonneg _)
    have h3 := norm_le_norm_add_norm_sub X0 Y
    rw [mem_ball, dist_eq_norm] at hY
    rw [norm_sub_rev] at h3
    linarith
  have h2 : ContinuousAt (fun z => Lapl Λ c z X0) z0 := (Lapl_z hΛ c hz X0).continuousAt
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h3 : Tendsto (fun p : (Fin n → ℂ) × (Fin n → Space) => C * ‖p.2 - X0‖ + ‖Lapl Λ c p.1 X0 - Lapl Λ c z0 X0‖)
      (𝓝 (z0, X0)) (𝓝 0) := by
    have a1 : Tendsto (fun p : (Fin n → ℂ) × (Fin n → Space) => C * ‖p.2 - X0‖) (𝓝 (z0, X0)) (𝓝 0) := by
      have : Continuous fun p : (Fin n → ℂ) × (Fin n → Space) => C * ‖p.2 - X0‖ := by fun_prop
      simpa using this.tendsto (z0, X0)
    have a2 : Tendsto (fun p : (Fin n → ℂ) × (Fin n → Space) => ‖Lapl Λ c p.1 X0 - Lapl Λ c z0 X0‖)
        (𝓝 (z0, X0)) (𝓝 0) :=
      (tendsto_iff_norm_sub_tendsto_zero.1 h2).comp (continuous_fst.tendsto (z0, X0))
    simpa using a1.add a2
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h3
  have h4 : ∀ᶠ p : (Fin n → ℂ) × (Fin n → Space) in 𝓝 (z0, X0), p.2 ∈ ball X0 1 :=
    (continuous_snd.tendsto (z0, X0)).eventually (ball_mem_nhds X0 one_pos)
  filter_upwards [(continuous_fst.tendsto (z0, X0)).eventually h1, h4] with p a1 a2
  calc _ ≤ ‖Lapl Λ c p.1 p.2 - Lapl Λ c p.1 X0‖ + ‖Lapl Λ c p.1 X0 - Lapl Λ c z0 X0‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by gcongr; exact a1 p.2 a2

/-- The transform is smooth in times and positions together. -/
theorem Lapl_smooth (c : ℂ) : ∀ (N : ℕ) {Λ : 𝓢(Points n, ℂ) →L[ℂ] ℂ}, Sup Λ →
    ContDiffOn ℝ N (fun p : (Fin n → ℂ) × (Fin n → Space) => Lapl Λ c p.1 p.2) (Hierarchy.orderedTube n ×ˢ univ) := by
  have hO : IsOpen (Hierarchy.orderedTube n ×ˢ (univ : Set (Fin n → Space))) := (tube_open n).prod isOpen_univ
  intro N
  induction N with
  | zero => intro Λ hΛ; exact contDiffOn_zero.2 (Lapl_cont hΛ c)
  | succ N ih =>
    intro Λ hΛ
    have h1 : ((N + 1 : ℕ) : WithTop ℕ∞) = (N : WithTop ℕ∞) + 1 := by push_cast; rfl
    have hc1 : ContinuousOn (fun p : (Fin n → ℂ) × (Fin n → Space) => P1 Λ c p.1 p.2) (Hierarchy.orderedTube n ×ˢ univ) :=
      continuousOn_finset_sum _ fun k _ => (Lapl_cont (hΛ.der _) c).smul continuousOn_const
    have hc2 : ContinuousOn (fun p : (Fin n → ℂ) × (Fin n → Space) => P2 Λ c p.1 p.2) (Hierarchy.orderedTube n ×ˢ univ) :=
      continuousOn_finset_sum _ fun k _ => (Lapl_cont (hΛ.der _) c).smul continuousOn_const
    have hd : ∀ p ∈ Hierarchy.orderedTube n ×ˢ (univ : Set (Fin n → Space)),
        HasFDerivAt (fun p : (Fin n → ℂ) × (Fin n → Space) => Lapl Λ c p.1 p.2)
          ((P1 Λ c p.1 p.2).coprod (P2 Λ c p.1 p.2)) p := by
      intro p hp
      have h2 := hO.mem_nhds hp
      exact (hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := p) (f := fun z X => Lapl Λ c z X)
        (f₁ := fun z X => P1 Λ c z X) (f₂ := fun z X => P2 Λ c z X)
        (by filter_upwards [h2] with q hq using Lapl_z hΛ c hq.1 q.2)
        (by filter_upwards [h2] with q hq using Lapl_x hΛ c hq.1 q.2)
        (hc1.continuousAt h2) (hc2.continuousAt h2)).hasFDerivAt
    rw [h1, contDiffOn_succ_iff_fderiv_of_isOpen hO]
    refine ⟨fun p hp => (hd p hp).differentiableAt.differentiableWithinAt, fun h => by simp at h, ?_⟩
    have h3 : ContDiffOn ℝ N (fun p : (Fin n → ℂ) × (Fin n → Space) =>
        ∑ k, Lapl (Λ.comp (dop (-(pt n (ti k))))) c p.1 p.2 •
          (czi k).comp (ContinuousLinearMap.fst ℝ (Fin n → ℂ) (Fin n → Space)) +
        ∑ k, Lapl (Λ.comp (dop (-(pt n (xi k))))) c p.1 p.2 •
          (cxi k).comp (ContinuousLinearMap.snd ℝ (Fin n → ℂ) (Fin n → Space))) (Hierarchy.orderedTube n ×ˢ univ) :=
      (ContDiffOn.sum fun k _ => (ih (hΛ.der _)).smul contDiffOn_const).add
        (ContDiffOn.sum fun k _ => (ih (hΛ.der _)).smul contDiffOn_const)
    refine h3.congr fun p hp => ?_
    rw [(hd p hp).fderiv]
    refine ContinuousLinearMap.ext fun w => ?_
    simp [P1, P2, ContinuousLinearMap.sum_apply]

end Joint

theorem laplace_smooth (n : ℕ) (Λ : 𝓢(Points n, ℂ) →L[ℂ] ℂ) (hΛ : Sup Λ) :
    ∃ G : (Fin n → ℂ) → (Fin n → Space) → ℂ,
      (∀ X, DifferentiableOn ℂ (fun z => G z X) (Hierarchy.orderedTube n)) ∧
      ContDiffOn ℝ ∞ (fun p : (Fin n → ℂ) × (Fin n → Space) => G p.1 p.2) (Hierarchy.orderedTube n ×ˢ univ) ∧
      (∃ (A : ℝ) (K : ℕ), ∀ (z : Fin n → ℂ), ∀ δ ∈ Ioc (0 : ℝ) 1,
        (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X : Fin n → Space,
          ‖G z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K) ∧
      ∀ height : Fin n → ℝ, StrictMono height → ∀ F : 𝓢(Points n, ℂ),
        Tendsto (fun r => ∫ x : Points n, G (Hierarchy.complexShift r height x)
          (Hierarchy.spatialPoints x) * F x) (𝓝[>] 0) (𝓝 (Λ F)) := by
  obtain ⟨c, hc, hci⟩ := dif_int n
  refine ⟨Lapl Λ c, Lapl_analytic hΛ c, contDiffOn_infty.2 fun N => Lapl_smooth c N hΛ, Lapl_growth Λ c, fun height hh F => ?_⟩
  let s : Fin n → ℝ := dif height
  have hs1 : ∀ k : Fin n, k.val ≠ 0 → 0 < s k := fun k hk => by
    change 0 < dif height k
    unfold dif
    rw [if_neg hk]
    exact sub_pos.2 (hh (by rw [Fin.lt_def]; change k.val - 1 < k.val; omega))
  have hs : ∀ k, ht (bs k) (s k) := fun k h => (hs1 k (bs_false.1 h)).le
  obtain ⟨A, p, hA, hp, hb⟩ := frm_bound Λ
  obtain ⟨q, hq, hM⟩ := Mr_unif s hs p hp
  let κ : ℝ → 𝓢(Points n, ℂ) := fun r =>
    pull n (tensorS fun k => 𝓕 (lap (bs k) 1 ((r * s k : ℝ) * Complex.I) 0))
  let H : ℝ → Points n → ℂ := fun r x => c⁻¹ * Λ (SchwartzMap.compSubConstCLM ℂ x (κ r))
  have hH : ∀ r, Continuous (H r) := fun r => (Λ.continuous.comp (tr_cont (κ r))).const_mul _ |> id
  have hHb : ∀ r, ∃ (C : ℝ) (K : ℕ), ∀ x, ‖H r x‖ ≤ C * (1 + ‖x‖) ^ K := by
    intro r
    obtain ⟨K, q', _, h⟩ := dist_growth Λ
    refine ⟨‖c⁻¹‖ * q' (κ r), K, fun x => ?_⟩
    change ‖c⁻¹ * _‖ ≤ _
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((h x (κ r)).trans (le_of_eq (mul_comm _ _))) (norm_nonneg _)
  choose C K hCK using hHb
  choose l P hP hlP hl using fun r => poly_pair (H r) (hH r) (hCK r)
  have hgd : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ k, gd (bs k) 1 ((r * s k : ℝ) * Complex.I) := by
    refine eventually_all.2 fun k => ?_
    have h1 : Continuous fun r : ℝ => |r * s k| := by fun_prop
    have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), |r * s k| < 2 :=
      nhdsWithin_le_nhds ((h1.tendsto 0).eventually (gt_mem_nhds (by simp)))
    filter_upwards [h2, self_mem_nhdsWithin] with r a1 a2
    have a3 : (((r * s k : ℝ) : ℂ) * Complex.I).im = r * s k := by simp
    refine ⟨one_pos, le_rfl, ?_, fun h => ?_⟩
    · rw [a3, one_mul]; exact a1.le
    · rw [a3]; exact mul_pos a2 (hs1 k (bs_false.1 h))
  have hten : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ g : Fin n → YangMills.TestFunction,
      l r (pull n (tensorS g)) = frm Λ fun k => Mr (bs k) (s k) r (g k) := by
    filter_upwards [hgd, Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with r a1 a2 g
    rw [hl]
    exact pair_tensor Λ hc hci g _ _ fun k y => lap_conv (hs k) ⟨a2.1.le, a2.2⟩ (a1 k) (g k) y
  let L : 𝓢(Points n, ℂ) →L[ℂ] 𝓢(Points n, ℂ) := pull n
  let P0 : Seminorm ℂ 𝓢(Points n, ℂ) := (normSeminorm ℂ ℂ).comp (Λ.comp L).toLinearMap
  let F' : 𝓢(Points n, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (dL n).symm F
  have hF : pull n F' = F := by
    ext x
    change F ((dL n).symm (dL n x)) = F x
    rw [ContinuousLinearEquiv.symm_apply_apply]
  have key := pass (fun r => (l r).comp L.toLinearMap) (Λ.comp L).toLinearMap
    (fun r => (P r).comp L.toLinearMap) P0 (continuous_norm.comp (Λ.comp L).continuous) (fun _ => le_rfl)
    hA q hq (by
      filter_upwards [hten, Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with r a1 a2
      refine ⟨(hP r).comp L.continuous, fun F => hlP r _, fun f => ?_⟩
      change ‖l r (pull n (tensorS f))‖ ≤ _
      rw [a1]
      exact (hb _).trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => apply_nonneg _ _)
        fun k _ => hM k r ⟨a2.1.le, a2.2⟩ (f k)) hA)) (fun f => by
      have h1 := multi_tend p hp n (frm Λ) A hb (fun r k => Mr (bs k) (s k) r (f k))
        (fun k => Mr (bs k) (s k) 0 (f k)) fun k => Mr_lim (hs k) (f k)
      have h2 : frm Λ (fun k => Mr (bs k) (s k) 0 (f k)) = Λ (pull n (tensorS f)) := mlt_zero hΛ s hs f
      rw [h2] at h1
      refine Tendsto.congr' ?_ h1
      filter_upwards [hten] with r a1
      exact (a1 f).symm) F'
  have e1 : (Λ.comp L).toLinearMap F' = Λ F := congrArg Λ hF
  rw [e1] at key
  refine Tendsto.congr' ?_ key
  filter_upwards [hgd, self_mem_nhdsWithin] with r a1 a2
  change l r (pull n F') = _
  rw [hF, hl]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Lapl_shift hΛ c hh a2 a1 x, mul_comm]


end OMA.YMLaplace

namespace OMA.YMTransfer

section Translate
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma split_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a + b) ^ k ≤ (1 + b) ^ k * (a ^ k + 1) := by
  have h1 : a + b ≤ (1 + b) * max a 1 := by
    have h2 := le_max_left a 1
    have h3 := le_max_right a 1
    nlinarith
  refine (pow_le_pow_left₀ (by positivity) h1 k).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases max_choice a 1 with h | h
  · rw [h]; linarith
  · rw [h, one_pow]; linarith [pow_nonneg ha k]

/-- Decay of a derivative at a nearby point. -/
lemma near_decay (F : 𝓢(E, ℂ)) (k m : ℕ) {x y : E} {c : ℝ} (hc : 0 ≤ c) (h : ‖x‖ ≤ ‖y‖ + c) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ m F y‖ ≤
      (1 + c) ^ k * (SchwartzMap.seminorm ℂ k m F + SchwartzMap.seminorm ℂ 0 m F) := by
  have h1 := SchwartzMap.le_seminorm ℂ k m F y
  have h2 := SchwartzMap.le_seminorm ℂ 0 m F y
  rw [pow_zero, one_mul] at h2
  have h3 : ‖x‖ ^ k ≤ (1 + c) ^ k * (‖y‖ ^ k + 1) :=
    (pow_le_pow_left₀ (norm_nonneg x) h k).trans (split_pow (norm_nonneg y) hc k)
  calc _ ≤ ((1 + c) ^ k * (‖y‖ ^ k + 1)) * ‖iteratedFDeriv ℝ m F y‖ :=
        mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
    _ = (1 + c) ^ k * (‖y‖ ^ k * ‖iteratedFDeriv ℝ m F y‖ + ‖iteratedFDeriv ℝ m F y‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)

lemma tr_iter (F : 𝓢(E, ℂ)) (m : ℕ) (v x : E) :
    iteratedFDeriv ℝ m (⇑(SchwartzMap.compSubConstCLM ℂ v F)) x = iteratedFDeriv ℝ m F (x - v) := by
  have h : (⇑(SchwartzMap.compSubConstCLM ℂ v F) : E → ℂ) = fun x => F (x - v) := rfl
  rw [h, iteratedFDeriv_comp_sub]

/-- Translation costs a power of the distance. -/
lemma tr_semi (F : 𝓢(E, ℂ)) (k m : ℕ) (v : E) :
    SchwartzMap.seminorm ℂ k m (SchwartzMap.compSubConstCLM ℂ v F) ≤
      (1 + ‖v‖) ^ k * (SchwartzMap.seminorm ℂ k m F + SchwartzMap.seminorm ℂ 0 m F) := by
  refine SchwartzMap.seminorm_le_bound ℂ k m _ (by positivity) fun x => ?_
  rw [tr_iter]
  refine near_decay F k m (norm_nonneg v) ?_
  have := norm_add_le (x - v) v
  rwa [sub_add_cancel] at this

lemma tr_small (F : 𝓢(E, ℂ)) (k m : ℕ) (v : E) :
    SchwartzMap.seminorm ℂ k m (SchwartzMap.compSubConstCLM ℂ v F - F) ≤
      (1 + ‖v‖) ^ k * (SchwartzMap.seminorm ℂ k (m + 1) F + SchwartzMap.seminorm ℂ 0 (m + 1) F) *
        ‖v‖ := by
  refine SchwartzMap.seminorm_le_bound ℂ k m _ (by positivity) fun x => ?_
  have h6 : iteratedFDeriv ℝ m (⇑(SchwartzMap.compSubConstCLM ℂ v F - F)) x =
      iteratedFDeriv ℝ m F (x - v) - iteratedFDeriv ℝ m F x := by
    have h7 : (⇑(SchwartzMap.compSubConstCLM ℂ v F - F) : E → ℂ) =
        ⇑(SchwartzMap.compSubConstCLM ℂ v F) - ⇑F := rfl
    rw [h7, iteratedFDeriv_sub_apply ((SchwartzMap.compSubConstCLM ℂ v F).smooth m).contDiffAt
      (F.smooth m).contDiffAt, tr_iter]
  rw [h6]
  have hd : Differentiable ℝ (iteratedFDeriv ℝ m F) :=
    (F.smooth ⊤).differentiable_iteratedFDeriv (by exact_mod_cast ENat.coe_lt_top m)
  by_cases hx : ‖x‖ ^ k = 0
  · rw [hx, zero_mul]; positivity
  have hx0 : 0 < ‖x‖ ^ k := lt_of_le_of_ne (by positivity) (Ne.symm hx)
  set D := (1 + ‖v‖) ^ k * (SchwartzMap.seminorm ℂ k (m + 1) F + SchwartzMap.seminorm ℂ 0 (m + 1) F)
  have h1 := (convex_segment x (x - v)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := iteratedFDeriv ℝ m F) (C := D / ‖x‖ ^ k) (fun y _ => hd y) (fun y hy => by
      rw [norm_fderiv_iteratedFDeriv, le_div_iff₀ hx0, mul_comm]
      refine near_decay F k (m + 1) (norm_nonneg v) ?_
      have h2 : ‖x - y‖ ≤ ‖v‖ := by
        have h3 := norm_sub_le_of_mem_segment hy
        rw [sub_sub_cancel_left, norm_neg] at h3
        rwa [norm_sub_rev]
      have := norm_add_le (x - y) y
      rw [sub_add_cancel] at this
      linarith) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [sub_sub_cancel_left, norm_neg, div_mul_eq_mul_div, le_div_iff₀ hx0, mul_comm] at h1
  exact h1

lemma tr_cont (F : 𝓢(E, ℂ)) : Continuous fun v : E => SchwartzMap.compSubConstCLM ℂ v F := by
  refine continuous_iff_continuousAt.2 fun b => ?_
  refine ((schwartz_withSeminorms ℂ E ℂ).tendsto_nhds _ _).2 fun ⟨k, m⟩ ε hε => ?_
  let G := SchwartzMap.compSubConstCLM ℂ b F
  have h1 : Tendsto (fun a : E => (1 + ‖a - b‖) ^ k *
      (SchwartzMap.seminorm ℂ k (m + 1) G + SchwartzMap.seminorm ℂ 0 (m + 1) G) * ‖a - b‖)
      (𝓝 b) (𝓝 0) := by
    have : Continuous fun a : E => (1 + ‖a - b‖) ^ k *
      (SchwartzMap.seminorm ℂ k (m + 1) G + SchwartzMap.seminorm ℂ 0 (m + 1) G) * ‖a - b‖ := by
      fun_prop
    simpa using this.tendsto b
  filter_upwards [h1.eventually (gt_mem_nhds hε)] with a ha
  refine lt_of_le_of_lt ?_ ha
  have h2 : SchwartzMap.compSubConstCLM ℂ a F = SchwartzMap.compSubConstCLM ℂ (a - b) G := by
    ext x
    simp only [G, SchwartzMap.compSubConstCLM_apply]
    congr 1
    abel
  change SchwartzMap.seminorm ℂ k m (SchwartzMap.compSubConstCLM ℂ a F - G) ≤ _
  rw [h2]
  exact tr_small G k m (a - b)

/-- A tempered distribution grows at most like a power under translations. -/
lemma dist_growth (Λ : 𝓢(E, ℂ) →L[ℂ] ℂ) : ∃ (K : ℕ) (q : Seminorm ℂ 𝓢(E, ℂ)), Continuous q ∧
    ∀ v F, ‖Λ (SchwartzMap.compSubConstCLM ℂ v F)‖ ≤ (1 + ‖v‖) ^ K * q F := by
  obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ E ℂ)
    ((normSeminorm ℂ ℂ).comp Λ.toLinearMap) (continuous_norm.comp Λ.continuous)
  let q : Seminorm ℂ 𝓢(E, ℂ) := C • ∑ i ∈ s,
    (SchwartzMap.seminorm ℂ i.1 i.2 + SchwartzMap.seminorm ℂ 0 i.2)
  have hq : ∀ F, q F = C * ∑ i ∈ s,
      (SchwartzMap.seminorm ℂ i.1 i.2 F + SchwartzMap.seminorm ℂ 0 i.2 F) := by
    intro F
    have h1 : ∀ r : Finset (ℕ × ℕ), (∑ i ∈ r, (SchwartzMap.seminorm ℂ i.1 i.2 +
        SchwartzMap.seminorm ℂ 0 i.2) : Seminorm ℂ 𝓢(E, ℂ)) F =
        ∑ i ∈ r, (SchwartzMap.seminorm ℂ i.1 i.2 F + SchwartzMap.seminorm ℂ 0 i.2 F) := by
      intro r
      induction r using Finset.induction_on with
      | empty => simp
      | insert i r hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; rfl
    rw [← h1]
    rfl
  refine ⟨s.sup Prod.fst, q, ?_, fun v F => ?_⟩
  · have : (⇑q : 𝓢(E, ℂ) → ℝ) = fun F => C * ∑ i ∈ s,
      (SchwartzMap.seminorm ℂ i.1 i.2 F + SchwartzMap.seminorm ℂ 0 i.2 F) := funext hq
    rw [this]
    refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
    exact ((schwartz_withSeminorms ℂ E ℂ).continuous_seminorm (i.1, i.2)).add
      ((schwartz_withSeminorms ℂ E ℂ).continuous_seminorm (0, i.2))
  · refine (hC _).trans ?_
    rw [hq, ← mul_assoc, mul_comm _ (C : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ C.2
    refine Seminorm.finset_sup_apply_le (by positivity) fun i hi => ?_
    refine (tr_semi F i.1 i.2 v).trans ?_
    refine mul_le_mul (pow_le_pow_right₀ (by linarith [norm_nonneg v]) (Finset.le_sup hi)) ?_
      (by positivity) (by positivity)
    exact Finset.single_le_sum (f := fun i : ℕ × ℕ => SchwartzMap.seminorm ℂ i.1 i.2 F +
      SchwartzMap.seminorm ℂ 0 i.2 F) (fun _ _ => by positivity) hi

end Translate

section Transfer

/-- The common translation of the factors from `k` on. -/
def grp {n : ℕ} (k : Fin n) (a : Spacetime) : Points n := WithLp.toLp 2 fun i => if k ≤ i then a else 0

lemma grp_cont {n : ℕ} (k : Fin n) : Continuous (grp k) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  split_ifs
  · exact continuous_id
  · exact continuous_const

lemma grp_norm {n : ℕ} (k : Fin n) (a : Spacetime) : ‖grp k a‖ ≤ n * ‖a‖ := by
  have h1 : grp k a = ∑ i, PiLp.single 2 i (if k ≤ i then a else 0) := by
    ext j : 1
    simp [grp, PiLp.single_apply]
  rw [h1]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ ‖a‖ fun i _ => ?_).trans ?_)
  · rw [PiLp.norm_single]
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg a
  · simp

lemma weight_int (h : YangMills.TestFunction) (c : ℝ) (hc : 0 ≤ c) (K : ℕ) :
    Integrable fun a => ‖h a‖ * (1 + c * ‖a‖) ^ K := by
  have h1 := (h.integrable.norm.const_mul ((1 + c) ^ K)).add
    ((h.integrable_pow_mul volume K).const_mul ((1 + c) ^ K))
  refine h1.mono' ?_ (Eventually.of_forall fun a => ?_)
  · have := h.continuous
    exact (by fun_prop : Continuous fun a => ‖h a‖ * (1 + c * ‖a‖) ^ K).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity)]
    have h2 : (1 + c * ‖a‖) ^ K ≤ (1 + c) ^ K * (1 + ‖a‖ ^ K) := by
      have h3 : 1 + c * ‖a‖ ≤ (1 + c) * max 1 ‖a‖ := by
        have := le_max_left 1 ‖a‖
        have := le_max_right 1 ‖a‖
        nlinarith
      refine (pow_le_pow_left₀ (by positivity) h3 K).trans ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rcases max_choice 1 ‖a‖ with h | h
      · rw [h, one_pow]; linarith [pow_nonneg (norm_nonneg a) K]
      · rw [h]; linarith
    have h4 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (h a))
    simp only [Pi.add_apply]
    linarith

/-- A condition of the form `∫ h(a) Λ(F translated by a) = 0` passes from a dense space to all tests. -/
theorem transfer {n : ℕ} (Λ : 𝓢(Points n, ℂ) →L[ℂ] ℂ) (k : Fin n) (h : YangMills.TestFunction)
    {D : Set 𝓢(Points n, ℂ)} (hD : Dense (Submodule.span ℂ D : Set 𝓢(Points n, ℂ)))
    (h0 : ∀ F ∈ D, ∫ a, h a * Λ (SchwartzMap.compSubConstCLM ℂ (grp k a) F) = 0)
    (F : 𝓢(Points n, ℂ)) : ∫ a, h a * Λ (SchwartzMap.compSubConstCLM ℂ (grp k a) F) = 0 := by
  obtain ⟨K, q, hq, hb⟩ := dist_growth Λ
  let w : Spacetime → ℝ := fun a => ‖h a‖ * (1 + n * ‖a‖) ^ K
  have hw : Integrable w := weight_int h n n.cast_nonneg K
  have hle : ∀ F a, ‖h a * Λ (SchwartzMap.compSubConstCLM ℂ (grp k a) F)‖ ≤ w a * q F := by
    intro F a
    rw [norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hb _ F).trans ?_) (norm_nonneg _)
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ K) (apply_nonneg _ _)
    linarith [grp_norm k a]
  have hi : ∀ F, Integrable fun a => h a * Λ (SchwartzMap.compSubConstCLM ℂ (grp k a) F) := fun F =>
    (hw.mul_const (q F)).mono' (h.continuous.mul (Λ.continuous.comp
      ((tr_cont F).comp (grp_cont k)))).aestronglyMeasurable (Eventually.of_forall (hle F))
  let Φ : 𝓢(Points n, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun F => ∫ a, h a * Λ (SchwartzMap.compSubConstCLM ℂ (grp k a) F)
      map_add' := fun F G => by
        rw [← integral_add (hi F) (hi G)]
        exact integral_congr_ae (Eventually.of_forall fun a => by
          dsimp only
          rw [map_add, map_add, mul_add])
      map_smul' := fun c F => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun a => by
          dsimp only
          rw [map_smul, map_smul, smul_eq_mul]
          ring) }
  have hs : Submodule.span ℂ D ≤ LinearMap.ker Φ :=
    Submodule.span_le.2 fun F hF => LinearMap.mem_ker.2 (h0 F hF)
  have hB : ∀ F, ‖Φ F‖ ≤ (∫ a, w a) * q F := by
    intro F
    rw [← integral_mul_const]
    exact norm_integral_le_of_norm_le (hw.mul_const _) (Eventually.of_forall (hle F))
  change Φ F = 0
  rw [← norm_le_zero_iff]
  have hc : Continuous fun G => (∫ a, w a) * q (F - G) :=
    continuous_const.mul (hq.comp (continuous_const.sub continuous_id))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have ho : IsOpen {G | (∫ a, w a) * q (F - G) < ε} := isOpen_lt hc continuous_const
  obtain ⟨G, hG, hG1⟩ := hD.exists_mem_open ho ⟨F, by simpa using hε⟩
  have h2 : Φ F = Φ (F - G) := by rw [map_sub, LinearMap.mem_ker.1 (hs hG), sub_zero]
  rw [h2, zero_add]
  exact (hB _).trans (le_of_lt hG1)

lemma tensor_shift {n : ℕ} (k : Fin n) (a : Spacetime) (f : Fin n → YangMills.TestFunction) (x : Points n) :
    Hierarchy.tensorTest f (x - grp k a) =
      Hierarchy.tensorTest (fun i => if k ≤ i then SchwartzMap.compSubConstCLM ℂ a (f i) else f i) x := by
  unfold Hierarchy.tensorTest
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : k ≤ i
  · simp only [h, if_true]
    change f i (x.ofLp i - if k ≤ i then a else 0) = f i (x.ofLp i - a)
    rw [if_pos h]
  · simp only [h, if_false]
    change f i (x.ofLp i - if k ≤ i then a else 0) = f i (x.ofLp i)
    rw [if_neg h, sub_zero]

end Transfer

end OMA.YMTransfer

namespace OMA.YMCont

/-- As in the earlier reductions. -/
def Lab : Prop :=
  ∀ (H : HilbertSpace) (L : FieldLabels) (T : WightmanTheory H L), T.Axioms → T.fields.Faithful →
    (∃ V : ℕ → Submodule ℂ L.carrier, (∀ d, FiniteDimensional ℂ (V d)) ∧ ∀ l, ∃ d, l ∈ V d) →
    ∀ l : L.carrier, ∃ (m : ℕ) (c : Fin m → MvPolynomial Axis ℂ) (e : Fin m → L.carrier),
      ∀ a : Spacetime, T.poincare.onLabels (T.poincare.pureTranslation a) l =
        ∑ j, MvPolynomial.eval (fun i => (a i : ℂ)) (c j) • e j

/-- As in the earlier reductions. -/
def Four : Prop :=
  ∀ (n : ℕ) (B : MultilinearMap ℂ (fun _ : Fin n => YangMills.TestFunction) ℂ),
    (∃ (A : ℝ) (j : ℕ), ∀ f : Fin n → YangMills.TestFunction,
      ‖B f‖ ≤ A * ∏ i, (Finset.Iic (j, j)).sup (schwartzSeminormFamily ℂ Spacetime ℂ) (f i)) →
    (∀ (k : Fin n) (h : YangMills.TestFunction) (U : Set Spacetime), IsOpen U →
      (∀ p ∈ forwardCone, (k.val = 0 → p = 0) → p ∈ U) →
      (∀ p ∈ U, ∫ a, h a * Complex.exp ((inner ℝ p a : ℝ) * Complex.I) = 0) →
      ∀ f : Fin n → YangMills.TestFunction,
        ∫ a, h a * B (fun i => if k ≤ i then compSubConstCLM ℂ a (f i) else f i) = 0) →
    ∃ G : (Fin n → ℂ) → (Fin n → Space) → ℂ,
      (∀ X, DifferentiableOn ℂ (fun z => G z X) (Hierarchy.orderedTube n)) ∧
      ContDiffOn ℝ ∞ (fun p : (Fin n → ℂ) × (Fin n → Space) => G p.1 p.2) (Hierarchy.orderedTube n ×ˢ univ) ∧
      (∃ (A : ℝ) (K : ℕ), ∀ (z : Fin n → ℂ), ∀ δ ∈ Ioc (0 : ℝ) 1,
        (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X : Fin n → Space,
          ‖G z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K) ∧
      ∀ height : Fin n → ℝ, StrictMono height → ∀ tests : Fin n → YangMills.TestFunction,
        Tendsto (fun r => ∫ x : Points n, G (Hierarchy.complexShift r height x)
          (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) (𝓝[>] 0) (𝓝 (B tests))

/-- As in the earlier reductions. -/
def Supp : Prop :=
  ∀ (H : HilbertSpace) (L : FieldLabels) (T : WightmanTheory H L), T.Axioms →
    (∀ l : L.carrier, ∃ (m : ℕ) (c : Fin m → MvPolynomial Axis ℂ) (e : Fin m → L.carrier),
      ∀ a : Spacetime, T.poincare.onLabels (T.poincare.pureTranslation a) l =
        ∑ j, MvPolynomial.eval (fun i => (a i : ℂ)) (c j) • e j) →
    ∀ (n : ℕ) (l : Fin n → L.carrier), ∃ B : MultilinearMap ℂ (fun _ : Fin n => YangMills.TestFunction) ℂ,
    (∀ f, B f = T.fields.vacuumExpectation l f) ∧
    (∀ (k : Fin n) (h : YangMills.TestFunction) (U : Set Spacetime), IsOpen U →
      (∀ p ∈ forwardCone, (k.val = 0 → p = 0) → p ∈ U) →
      (∀ p ∈ U, ∫ a, h a * Complex.exp ((inner ℝ p a : ℝ) * Complex.I) = 0) →
      ∀ f : Fin n → YangMills.TestFunction,
        ∫ a, h a * B (fun i => if k ≤ i then compSubConstCLM ℂ a (f i) else f i) = 0)

/-- As in the earlier reductions. -/
def Den : Prop :=
  ∀ n : ℕ, Dense (Submodule.span ℂ {F : 𝓢(Points n, ℂ) | ∃ f : Fin n → YangMills.TestFunction,
      ∀ x, F x = Hierarchy.tensorTest f x} : Set 𝓢(Points n, ℂ))

/-- As in the earlier reductions. -/
def Ker : Prop :=
  ∀ (n : ℕ) (B : MultilinearMap ℂ (fun _ : Fin n => YangMills.TestFunction) ℂ),
    (∃ (A : ℝ) (j : ℕ), ∀ f : Fin n → YangMills.TestFunction,
      ‖B f‖ ≤ A * ∏ i, (Finset.Iic (j, j)).sup (schwartzSeminormFamily ℂ Spacetime ℂ) (f i)) →
    ∃ Λ : 𝓢(Points n, ℂ) →L[ℂ] ℂ,
    ∀ f : Fin n → YangMills.TestFunction, ∃ F : 𝓢(Points n, ℂ),
      (∀ x, F x = Hierarchy.tensorTest f x) ∧ Λ F = B f

/-- As in the earlier reductions. -/
def Lapl : Prop :=
  ∀ (n : ℕ) (Λ : 𝓢(Points n, ℂ) →L[ℂ] ℂ),
    (∀ (k : Fin n) (h : YangMills.TestFunction) (U : Set Spacetime), IsOpen U →
      (∀ p ∈ forwardCone, (k.val = 0 → p = 0) → p ∈ U) →
      (∀ p ∈ U, ∫ a, h a * Complex.exp ((inner ℝ p a : ℝ) * Complex.I) = 0) →
      ∀ F : 𝓢(Points n, ℂ),
        ∫ a, h a * Λ (compSubConstCLM ℂ (WithLp.toLp 2 fun i => if k ≤ i then a else 0) F) = 0) →
    ∃ G : (Fin n → ℂ) → (Fin n → Space) → ℂ,
      (∀ X, DifferentiableOn ℂ (fun z => G z X) (Hierarchy.orderedTube n)) ∧
      ContDiffOn ℝ ∞ (fun p : (Fin n → ℂ) × (Fin n → Space) => G p.1 p.2) (Hierarchy.orderedTube n ×ˢ univ) ∧
      (∃ (A : ℝ) (K : ℕ), ∀ (z : Fin n → ℂ), ∀ δ ∈ Ioc (0 : ℝ) 1,
        (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X : Fin n → Space,
          ‖G z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K) ∧
      ∀ height : Fin n → ℝ, StrictMono height → ∀ F : 𝓢(Points n, ℂ),
        Tendsto (fun r => ∫ x : Points n, G (Hierarchy.complexShift r height x)
          (Hierarchy.spatialPoints x) * F x) (𝓝[>] 0) (𝓝 (Λ F))

/-- As in the earlier reductions. -/
def Trans : Prop :=
  ∀ (n : ℕ) (B : MultilinearMap ℂ (fun _ : Fin n => YangMills.TestFunction) ℂ) (Λ : 𝓢(Points n, ℂ) →L[ℂ] ℂ),
    Dense (Submodule.span ℂ {F : 𝓢(Points n, ℂ) | ∃ f : Fin n → YangMills.TestFunction,
      ∀ x, F x = Hierarchy.tensorTest f x} : Set 𝓢(Points n, ℂ)) →
    (∀ f : Fin n → YangMills.TestFunction, ∃ F : 𝓢(Points n, ℂ),
      (∀ x, F x = Hierarchy.tensorTest f x) ∧ Λ F = B f) →
    (∀ (k : Fin n) (h : YangMills.TestFunction) (U : Set Spacetime), IsOpen U →
      (∀ p ∈ forwardCone, (k.val = 0 → p = 0) → p ∈ U) →
      (∀ p ∈ U, ∫ a, h a * Complex.exp ((inner ℝ p a : ℝ) * Complex.I) = 0) →
      ∀ f : Fin n → YangMills.TestFunction,
        ∫ a, h a * B (fun i => if k ≤ i then compSubConstCLM ℂ a (f i) else f i) = 0) →
    ∀ (k : Fin n) (h : YangMills.TestFunction) (U : Set Spacetime), IsOpen U →
      (∀ p ∈ forwardCone, (k.val = 0 → p = 0) → p ∈ U) →
      (∀ p ∈ U, ∫ a, h a * Complex.exp ((inner ℝ p a : ℝ) * Complex.I) = 0) →
      ∀ F : 𝓢(Points n, ℂ),
        ∫ a, h a * Λ (compSubConstCLM ℂ (WithLp.toLp 2 fun i => if k ≤ i then a else 0) F) = 0

theorem lab : Lab := by
  intro H L T hT hf hV l
  exact OMA.YMLabels.labels hT hf hV l

open OMA.YMSupport in
theorem supp : Supp := by
  intro H L T hT hP n l
  exact ⟨form T hT l, fun _ => rfl, fun k h U hU hUc h0 f => vev_support T hT hP l k h hU hUc h0 f⟩

theorem den : Den :=
  fun n => OMA.YMDense.products_dense n

theorem kern : Ker := by
  intro n B hB
  obtain ⟨Λ, h⟩ := OMA.YMKernel.kernel n B hB
  exact ⟨Λ, fun f => ⟨OMA.YMKernel.tensorS f, fun _ => rfl, h f⟩⟩

theorem lapl : Lapl := by
  intro n Λ hΛ
  exact OMA.YMLaplace.laplace_smooth n Λ hΛ

open OMA.YMTransfer in
theorem trans : Trans := by
  intro n B Λ hD hΛ hs k h U hU hUc h0 F
  refine transfer Λ k h hD (fun F hF => ?_) F
  obtain ⟨f, hf⟩ := hF
  rw [← hs k h U hU hUc h0 f]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  dsimp only
  obtain ⟨F', hF', hF1⟩ := hΛ fun i => if k ≤ i then SchwartzMap.compSubConstCLM ℂ a (f i) else f i
  rw [← hF1]
  congr 2
  ext x
  rw [hF', ← tensor_shift, SchwartzMap.compSubConstCLM_apply]
  exact hf _

theorem four : Den → Ker → Lapl → Trans → Four := by
  intro h1 h2 h3 h4 n B hB hs
  obtain ⟨Λ, hΛ⟩ := h2 n B hB
  obtain ⟨G, ha, hsm, hg, hb⟩ := h3 n Λ (h4 n B Λ (h1 n) hΛ hs)
  refine ⟨G, ha, hsm, hg, fun height hh tests => ?_⟩
  obtain ⟨F, hF, hF1⟩ := hΛ tests
  rw [← hF1]
  refine (hb height hh F).congr fun r => ?_
  exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [hF])

end OMA.YMCont

end

open OMA.YMCont in
theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1_H1_R2.H1 := by
  have h1 := lab
  have h2 := four den kern lapl trans
  have h3 := supp
  intro H L T hT hF hV hb
  choose B hB hs using h3 H L T hT (h1 H L T hT hF hV)
  choose G ha hsm hg hc using fun (n : ℕ) (l : Fin n → L.carrier) => h2 n (B n l) (by
    obtain ⟨A, j, h⟩ := hb n l
    exact ⟨A, j, fun f => by rw [hB]; exact h f⟩) (hs n l)
  refine ⟨G, ha, hsm, hg, fun n l height h tests => ?_⟩
  rw [← hB]
  exact hc n l height h tests
