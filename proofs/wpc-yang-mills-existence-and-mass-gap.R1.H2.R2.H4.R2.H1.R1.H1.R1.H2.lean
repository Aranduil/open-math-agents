import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H1_R1_H1_R1

-- Step wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H4.R2.H1.R1.H1.R1.H2: hypothesis H2 of reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H4.R2.H1.R1.H1.R1
-- Credit: @vince-gonzalez

/-!
# Locally integrable continuations are locally bounded

Let `F` be the stored continuation of a word, holomorphic in the times and locally integrable in the
times and the positions together. The Wightman functions have a tempered continuation `G` with the
same boundary values. Put `D = F - G`.

1. By the mean value property over balls (`mean_ball`), on a compact set of times `D` is bounded by a
   function of the positions which is integrable on bounded sets (`dom`). So the smeared function
   `∫ D(z, X) P(X) dX` is holomorphic in `z`, and the integrals in the boundary condition converge
   for tests with compact support (`slice`, `slice_pt`).
2. A function holomorphic in the upper half plane whose limit along every vertical line at the real
   axis is zero vanishes (`radial_zero`, by Baire's theorem). Applied along one direction of the tube
   it shows that the smeared function is zero (`uniq_smear`).
3. At imaginary times `D` is continuous in the positions, so it is zero there, and by analyticity it
   is zero on the tube (`imag_zero`). So `F = G`, and `G` is bounded on the sets in question
   (`growth_li`).

The tempered continuation `G` and the shared tools are copied from my earlier proofs of steps of this
problem, since a proof cannot import another proof.
-/

section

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

theorem laplace_c (n : ℕ) (Λ : 𝓢(Points n, ℂ) →L[ℂ] ℂ) (hΛ : Sup Λ) :
    ∃ c : ℂ,
      (∀ X, DifferentiableOn ℂ (fun z => Lapl Λ c z X) (Hierarchy.orderedTube n)) ∧
      ContDiffOn ℝ ∞ (fun p : (Fin n → ℂ) × (Fin n → Space) => Lapl Λ c p.1 p.2) (Hierarchy.orderedTube n ×ˢ univ) ∧
      (∃ (A : ℝ) (K : ℕ), ∀ (z : Fin n → ℂ), ∀ δ ∈ Ioc (0 : ℝ) 1,
        (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X : Fin n → Space,
          ‖Lapl Λ c z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K) ∧
      ∀ height : Fin n → ℝ, StrictMono height → ∀ F : 𝓢(Points n, ℂ),
        Tendsto (fun r => ∫ x : Points n, Lapl Λ c (Hierarchy.complexShift r height x)
          (Hierarchy.spatialPoints x) * F x) (𝓝[>] 0) (𝓝 (Λ F)) := by
  obtain ⟨c, hc, hci⟩ := dif_int n
  refine ⟨c, Lapl_analytic hΛ c, contDiffOn_infty.2 fun N => Lapl_smooth c N hΛ, Lapl_growth Λ c, fun height hh F => ?_⟩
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
  obtain ⟨c, h⟩ := laplace_c n Λ hΛ
  exact ⟨Lapl Λ c, h⟩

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

namespace OMA.YMJointBound

open scoped SchwartzMap

/-- Schwartz space is complete. -/
theorem schwartz_complete {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] : CompleteSpace 𝓢(E, F) := by
  haveI : (uniformity 𝓢(E, F)).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  refine UniformSpace.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hc : ∀ k m : ℕ, ∀ ε > 0, ∃ N, ∀ a ≥ N, ∀ b ≥ N, ∀ x,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (u a) x - iteratedFDeriv ℝ m (u b) x‖ ≤ ε := by
    intro k m ε hε
    have h1 : Tendsto (fun p : ℕ × ℕ => SchwartzMap.seminorm ℝ k m (u p.1 - u p.2))
        (atTop ×ˢ atTop) (𝓝 0) := by
      have h2 : Tendsto (fun p : ℕ × ℕ => u p.1 - u p.2) (atTop ×ˢ atTop) (𝓝 0) := by
        have := hu.tendsto_uniformity
        rw [uniformity_eq_comap_nhds_zero_swapped] at this
        rw [prod_atTop_atTop_eq]
        exact tendsto_comap_iff.1 this
      have h3 := ((schwartz_withSeminorms ℝ E F).continuous_seminorm (k, m)).tendsto 0
      rw [map_zero] at h3
      exact h3.comp h2
    rw [prod_atTop_atTop_eq] at h1
    obtain ⟨⟨N, M⟩, h⟩ := eventually_atTop.1 (h1.eventually (ge_mem_nhds hε))
    refine ⟨max N M, fun a ha b hb x => ?_⟩
    have h4 := h (a, b) ⟨(le_max_left _ _).trans ha, (le_max_right _ _).trans hb⟩
    have h5 := SchwartzMap.le_seminorm ℝ k m (u a - u b) x
    have h6 : iteratedFDeriv ℝ m (⇑(u a - u b)) x =
        iteratedFDeriv ℝ m (u a) x - iteratedFDeriv ℝ m (u b) x := by
      have : (⇑(u a - u b) : E → F) = ⇑(u a) - ⇑(u b) := rfl
      rw [this, iteratedFDeriv_sub_apply ((u a).smooth m).contDiffAt ((u b).smooth m).contDiffAt]
    rw [h6] at h5
    exact h5.trans h4
  have hl : ∀ m x, ∃ y, Tendsto (fun a => iteratedFDeriv ℝ m (u a) x) atTop (𝓝 y) := by
    intro m x
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
    obtain ⟨N, h⟩ := hc 0 m (ε / 2) (half_pos hε)
    refine ⟨N, fun a ha => ?_⟩
    have := h a ha N le_rfl x
    rw [pow_zero, one_mul] at this
    rw [dist_eq_norm]
    linarith
  choose G hG using hl
  have hb : ∀ k m : ℕ, ∀ ε > 0, ∃ N, ∀ a ≥ N, ∀ x,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (u a) x - G m x‖ ≤ ε := by
    intro k m ε hε
    obtain ⟨N, h⟩ := hc k m ε hε
    refine ⟨N, fun a ha x => ?_⟩
    refine le_of_tendsto (((tendsto_const_nhds.sub (hG m x)).norm).const_mul (‖x‖ ^ k)) ?_
    filter_upwards [eventually_ge_atTop N] with b hb using h a ha b hb x
  have hun : ∀ m, TendstoUniformly (fun a => iteratedFDeriv ℝ m (u a)) (G m) atTop := by
    intro m
    refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    obtain ⟨N, h⟩ := hb 0 m (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop N] with a ha x
    have := h a ha x
    rw [pow_zero, one_mul] at this
    rw [dist_comm, dist_eq_norm]
    linarith
  have hd : ∀ m x, HasFDerivAt (G m) (G (m + 1) x).curryLeft x := by
    intro m x
    refine hasFDerivAt_of_tendstoUniformly (l := atTop)
      (f := fun a => iteratedFDeriv ℝ m (u a))
      (f' := fun a x => (iteratedFDeriv ℝ (m + 1) (u a) x).curryLeft)
      (g' := fun x => (G (m + 1) x).curryLeft) ?_ ?_ (fun x => hG m x) x
    · refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
      filter_upwards [Metric.tendstoUniformly_iff.1 (hun (m + 1)) ε hε] with a ha y
      have h1 := ha y
      rw [dist_eq_norm] at h1 ⊢
      refine lt_of_le_of_lt (le_of_eq ?_) h1
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F).norm_map
        (G (m + 1) y - iteratedFDeriv ℝ (m + 1) (u a) y)
    · intro a y
      have h1 : ContDiff ℝ (⊤ : ℕ∞) (u a) := (u a).smooth ⊤
      have h2 := (h1.differentiable_iteratedFDeriv (m := m) (by exact_mod_cast ENat.coe_lt_top m) y).hasFDerivAt
      rwa [fderiv_iteratedFDeriv] at h2
  let f : E → F := fun x => (G 0 x).curry0
  have hT : HasFTaylorSeriesUpTo (⊤ : ℕ∞) f (fun x m => G m x) :=
    ⟨fun _ => rfl, fun m _ x => hd m x, fun m _ =>
      continuous_iff_continuousAt.2 fun x => (hd m x).continuousAt⟩
  have hi : ∀ m x, iteratedFDeriv ℝ m f x = G m x := fun m x =>
    (hT.eq_iteratedFDeriv (by exact_mod_cast le_top) x).symm
  let g : 𝓢(E, F) := ⟨f, hT.contDiff, fun k m => by
    obtain ⟨N, h⟩ := hb k m 1 one_pos
    obtain ⟨M, hM⟩ := (u N).decay k m
    refine ⟨M + 1, fun x => ?_⟩
    rw [hi]
    have h1 := h N le_rfl x
    have h2 := hM.2 x
    have h3 : ‖G m x‖ ≤ ‖iteratedFDeriv ℝ m (u N) x‖ +
        ‖iteratedFDeriv ℝ m (u N) x - G m x‖ := by
      have := norm_sub_le (iteratedFDeriv ℝ m (u N) x) (iteratedFDeriv ℝ m (u N) x - G m x)
      rwa [sub_sub_cancel] at this
    have h4 := mul_le_mul_of_nonneg_left h3 (pow_nonneg (norm_nonneg x) k)
    rw [mul_add] at h4
    linarith⟩
  refine ⟨g, ((schwartz_withSeminorms ℝ E F).tendsto_nhds u g).2 fun ⟨k, m⟩ ε hε => ?_⟩
  obtain ⟨N, h⟩ := hb k m (ε / 2) (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with a ha
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℝ k m _ (half_pos hε).le fun x => ?_)
    (half_lt_self hε)
  have h6 : iteratedFDeriv ℝ m (⇑(u a - g)) x = iteratedFDeriv ℝ m (u a) x - G m x := by
    have h7 : (⇑(u a - g) : E → F) = ⇑(u a) - ⇑g := rfl
    rw [h7, iteratedFDeriv_sub_apply ((u a).smooth m).contDiffAt (g.smooth m).contDiffAt]
    congr 1
    exact hi m x
  rw [h6]
  exact h a ha x

section Joint
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The increasing family of seminorms. -/
def P (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (j : ℕ) : Seminorm ℂ 𝓢(E, ℂ) :=
  (Finset.Iic (j, j)).sup (schwartzSeminormFamily ℂ E ℂ)

lemma P_mono {i j : ℕ} (h : i ≤ j) : P E i ≤ P E j :=
  Finset.sup_mono (Finset.Iic_subset_Iic.2 ⟨h, h⟩)

lemma P_pos {j : ℕ} {f : 𝓢(E, ℂ)} (hf : f ≠ 0) : 0 < P E j f := by
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (SchwartzMap.ext h)
  have h1 := SchwartzMap.norm_le_seminorm ℂ f x
  have h2 : schwartzSeminormFamily ℂ E ℂ (0, 0) ≤ P E j :=
    Finset.le_sup (f := schwartzSeminormFamily ℂ E ℂ) (Finset.mem_Iic.2 ⟨Nat.zero_le _, Nat.zero_le _⟩)
  exact (norm_pos_iff.2 hx).trans_le (h1.trans (h2 f))

/-- Uniform boundedness: a pointwise bounded sequence has one seminorm bound. -/
lemma ubp (u : ℕ → 𝓢(E, ℂ) →L[ℂ] ℂ) (h : ∀ x, ∃ M, ∀ k, ‖u k x‖ ≤ M) :
    ∃ (C : ℝ) (j : ℕ), 0 ≤ C ∧ ∀ k x, ‖u k x‖ ≤ C * P E j x := by
  haveI : CompleteSpace 𝓢(E, ℂ) := schwartz_complete
  haveI : (uniformity 𝓢(E, ℂ)).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  have h1 := (norm_withSeminorms ℂ ℂ).banach_steinhaus (𝓕 := u) (fun _ x => by
    obtain ⟨M, hM⟩ := h x
    exact ⟨M, by rintro _ ⟨k, rfl⟩; exact hM k⟩)
  obtain ⟨p, hp, hp1⟩ := ((norm_withSeminorms ℂ ℂ).uniformEquicontinuous_iff_exists_continuous_seminorm
    (fun k => (u k).toLinearMap)).1 h1 0
  obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ E ℂ) p hp
  obtain ⟨j, hj⟩ : ∃ j : ℕ, s ⊆ Finset.Iic (j, j) := by
    refine ⟨s.sup fun a => max a.1 a.2, fun a ha => Finset.mem_Iic.2 ?_⟩
    have := Finset.le_sup (f := fun a : ℕ × ℕ => max a.1 a.2) ha
    exact ⟨(le_max_left _ _).trans this, (le_max_right _ _).trans this⟩
  refine ⟨C, j, C.2, fun k x => (hp1 k x).trans ((hC x).trans ?_)⟩
  exact mul_le_mul_of_nonneg_left (Finset.sup_mono (f := schwartzSeminormFamily ℂ E ℂ) hj x) C.2

/-- Bounded sequences of tests give bounded values. -/
lemma seq_bound (n : ℕ) : ∀ (B : ℕ → MultilinearMap ℂ (fun _ : Fin n => 𝓢(E, ℂ)) ℂ),
    (∀ k f i, Continuous fun x => B k (Function.update f i x)) →
    (∀ f, ∃ M, ∀ k, ‖B k f‖ ≤ M) →
    ∀ f : ℕ → Fin n → 𝓢(E, ℂ), (∀ i j, ∃ M, ∀ k, P E j (f k i) ≤ M) → ∃ M, ∀ k, ‖B k (f k)‖ ≤ M := by
  induction n with
  | zero =>
    intro B _ hb f _
    obtain ⟨M, hM⟩ := hb 0
    exact ⟨M, fun k => by rw [Subsingleton.elim (f k) 0]; exact hM k⟩
  | succ n ih =>
    intro B hc hb f hf
    let t : ℕ → Fin n → 𝓢(E, ℂ) := fun k i => f k i.succ
    let u : ℕ → 𝓢(E, ℂ) →L[ℂ] ℂ := fun k =>
      ⟨{ toFun := fun x => B k (Fin.cons x (t k))
         map_add' := fun x y => MultilinearMap.cons_add (B k) (t k) x y
         map_smul' := fun c x => MultilinearMap.cons_smul (B k) (t k) c x }, by
        have h := hc k (Fin.cons 0 (t k)) 0
        simp only [Fin.update_cons_zero] at h
        exact h⟩
    obtain ⟨C, j, hC, h⟩ := ubp u fun x => by
      refine ih (fun k => (B k).curryLeft x) (fun k g i => ?_) (fun g => ?_) t fun i j => hf i.succ j
      · have h := hc k (Fin.cons x g) i.succ
        simp only [← Fin.cons_update] at h
        exact h
      · exact hb (Fin.cons x g)
    obtain ⟨M, hM⟩ := hf 0 j
    refine ⟨C * M, fun k => ?_⟩
    have h1 := h k (f k 0)
    have h2 : u k (f k 0) = B k (f k) := by
      change B k (Fin.cons (f k 0) (t k)) = _
      congr 1
      exact Fin.cons_self_tail (f k)
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hM k) hC)

/-- A separately continuous multilinear form on Schwartz space has a joint seminorm bound. -/
theorem joint_bound {n : ℕ} (B : MultilinearMap ℂ (fun _ : Fin n => 𝓢(E, ℂ)) ℂ)
    (hc : ∀ f i, Continuous fun x => B (Function.update f i x)) :
    ∃ (C : ℝ) (j : ℕ), 0 ≤ C ∧ ∀ f, ‖B f‖ ≤ C * ∏ i, P E j (f i) := by
  by_contra h
  push Not at h
  have h1 : ∀ k : ℕ, ∃ f, (k : ℝ) * ∏ i, P E k (f i) < ‖B f‖ := fun k => h k k k.cast_nonneg
  choose f hf using h1
  have h0 : ∀ k i, 0 < P E k (f k i) := by
    intro k i
    refine P_pos fun h2 => ?_
    have h3 := hf k
    rw [B.map_coord_zero i h2, norm_zero] at h3
    exact absurd h3 (not_lt.2 (mul_nonneg k.cast_nonneg (Finset.prod_nonneg fun i _ => apply_nonneg _ _)))
  let c : ℕ → Fin n → ℂ := fun k i => ((P E k (f k i))⁻¹ : ℝ)
  have hn : ∀ k i, P E k (c k i • f k i) = 1 := by
    intro k i
    rw [map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (h0 k i).le),
      inv_mul_cancel₀ (h0 k i).ne']
  obtain ⟨M, hM⟩ := seq_bound n (fun _ => B) (fun _ => hc) (fun f => ⟨‖B f‖, fun _ => le_rfl⟩)
    (fun k i => c k i • f k i) (fun i j => by
      refine ⟨1 + ∑ k ∈ Finset.range j, P E j (c k i • f k i), fun k => ?_⟩
      have hs : 0 ≤ ∑ k ∈ Finset.range j, P E j (c k i • f k i) :=
        Finset.sum_nonneg fun _ _ => apply_nonneg _ _
      rcases le_or_gt j k with hk | hk
      · have := (P_mono (E := E) hk (c k i • f k i)).trans (hn k i).le
        linarith
      · have := Finset.single_le_sum (f := fun k => P E j (c k i • f k i))
          (fun _ _ => apply_nonneg _ _) (Finset.mem_range.2 hk)
        linarith)
  obtain ⟨k, hk⟩ := exists_nat_gt M
  have h2 := hM k
  rw [B.map_smul_univ, norm_smul, norm_prod] at h2
  have h3 : ∏ i, ‖c k i‖ = (∏ i, P E k (f k i))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun i _ => by
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (h0 k i).le)]
  have h4 : 0 < ∏ i, P E k (f k i) := Finset.prod_pos fun i _ => h0 k i
  rw [h3, inv_mul_le_iff₀ h4] at h2
  have h5 := hf k
  nlinarith [mul_lt_mul_of_pos_right hk h4]

end Joint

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

/-- **A joint seminorm bound for the vacuum expectation values.** -/
theorem vev_bound (hT : T.Axioms) {n : ℕ} (l : Fin n → L.carrier) :
    ∃ (C : ℝ) (j : ℕ), 0 ≤ C ∧ ∀ f : Fin n → YangMills.TestFunction,
      ‖T.fields.vacuumExpectation l f‖ ≤
        C * ∏ i, (Finset.Iic (j, j)).sup (schwartzSeminormFamily ℂ Spacetime ℂ) (f i) := by
  refine joint_bound (form T hT l) fun f i => ?_
  obtain ⟨u, hu⟩ := slot_clm T hT n l T.fields.vacuum f i
  exact u.continuous.congr fun x => (hu x).symm

end Vev

end OMA.YMJointBound

namespace OMA.YMMeanZero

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

section Good
lemma inner_of_norm {H : HilbertSpace} (U : H.Operator) (hU : ∀ v, ‖U v‖ = ‖v‖)
    (v w : H.carrier) : inner ℂ (U v) (U w) = inner ℂ v w :=
  LinearIsometry.inner_map_map (⟨U.toLinearMap, hU⟩ : H.carrier →ₗᵢ[ℂ] H.carrier) v w

lemma spatial_sq (x : Spacetime) : ‖spatial x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

lemma cone_axis {x : Spacetime} (h : x ∈ forwardCone) : |x 0| ≤ x 3 := by
  have h1 : ‖spatial x‖ ≤ x 3 := h
  refine le_trans ?_ h1
  refine abs_le_of_sq_le_sq (by rw [spatial_sq]; nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)])
    (norm_nonneg _)

lemma vacuum_diagonal {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)
    (hT : T.Axioms) :
    T.energyMomentum.diagonal T.fields.vacuum.1 = Measure.dirac 0 := by
  apply Measure.ext_of_charFun
  ext x
  rw [hT.w0.spectralRepresentation, charFun_dirac, ← T.translationCompatibility,
    hT.w2.vacuumInvariant, inner_self_eq_norm_sq_to_K, hT.w1.domain.normalizedVacuum]
  simp

lemma projection_zero {H : HilbertSpace} (P : EnergyMomentumMeasure H) {S : Set Spacetime}
    (hS : MeasurableSet S) {u : H.carrier} (h : P.diagonal u S = 0) : P.projection S u = 0 := by
  have h1 := P.diagonalIdentity hS u
  rw [Measure.real, h] at h1
  have h2 : inner ℂ (P.projection S u) (P.projection S u) = (0 : ℂ) := by
    rw [← ContinuousLinearMap.adjoint_inner_right, P.selfAdjoint hS]
    have h3 := DFunLike.congr_fun (P.intersection hS hS) u
    rw [Set.inter_self] at h3
    change P.projection S (P.projection S u) = P.projection S u at h3
    rw [h3, ← h1]
    simp
  exact inner_self_eq_zero.1 h2

variable {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)

lemma ae_cone (hT : T.Axioms) (v : H.carrier) :
    ∀ᵐ p ∂(T.energyMomentum.diagonal v), p ∈ forwardCone := by
  have hconeMeas : MeasurableSet forwardCone := by
    have : (forwardCone : Set Spacetime) = {x | ‖spatial x‖ ≤ time x} := rfl
    rw [this]
    refine measurableSet_le ?_ ?_
    · refine Measurable.norm ?_
      unfold spatial
      fun_prop
    · unfold time
      fun_prop
  have h1 := T.energyMomentum.diagonalIdentity hconeMeas.compl v
  rw [hT.w0.positiveEnergy] at h1
  have h2 : (T.energyMomentum.diagonal v).real forwardConeᶜ = 0 := by
    have : ((T.energyMomentum.diagonal v).real forwardConeᶜ : ℂ) = 0 := by
      rw [h1]
      simp
    exact_mod_cast this
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 h2)] with p hp
  exact not_not.1 hp

lemma cone_zero {p : Spacetime} (hp : p ∈ forwardCone) (h : p 3 ≤ 0) : p = 0 := by
  have h1 : ‖spatial p‖ ≤ p 3 := hp
  have h2 : ‖spatial p‖ = 0 := le_antisymm (h1.trans h) (norm_nonneg _)
  have h3 : p 3 = 0 := le_antisymm h ((norm_nonneg _).trans h1)
  have h4 := spatial_sq p
  rw [h2] at h4
  ext i
  fin_cases i
  · change p 0 = 0
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]
  · change p 1 = 0
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]
  · change p 2 = 0
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]
  · exact h3

lemma diag_univ (hT : T.Axioms) (v : H.carrier) :
    (((T.energyMomentum.diagonal v).real univ : ℝ) : ℂ) = inner ℂ v v := by
  rw [T.energyMomentum.diagonalIdentity MeasurableSet.univ, T.energyMomentum.univ]
  rfl

lemma diag_univ' (hT : T.Axioms) (v : H.carrier) :
    (T.energyMomentum.diagonal v).real univ = ‖v‖ ^ 2 := by
  have h := congrArg Complex.re (diag_univ T hT v)
  rw [Complex.ofReal_re] at h
  rw [h]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) v

/-- A phase that is almost surely one is an invariance. -/
lemma invariant_of_phase (hT : T.Axioms) {v : H.carrier} {x : Spacetime}
    (h : ∀ᵐ p ∂(T.energyMomentum.diagonal v), inner ℝ p x = 0) :
    T.translations.operator x v = v := by
  have h1 : inner ℂ v (T.translations.operator x v) = inner ℂ v v := by
    rw [← hT.w0.spectralRepresentation, charFun_apply, ← diag_univ T hT]
    rw [integral_congr_ae (g := fun _ => (1 : ℂ))]
    · simp
    · filter_upwards [h] with p hp
      rw [hp]
      simp
  have h2 : inner ℂ (T.translations.operator x v) v = inner ℂ v v := by
    rw [← inner_conj_symm, h1, inner_conj_symm]
  have h3 := inner_of_norm _ (T.translations.unitary x) v v
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ), inner_sub_left, inner_sub_right,
    inner_sub_right, h1, h2, h3]
  ring

lemma vac_unit (hT : T.Axioms) :
    inner ℂ T.fields.vacuum.1 T.fields.vacuum.1 = (1 : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K, hT.w1.domain.normalizedVacuum]
  simp

lemma vac_trans (hT : T.Axioms) (x : Spacetime) :
    T.translations.operator x T.fields.vacuum.1 = T.fields.vacuum.1 := by
  rw [← T.translationCompatibility]
  exact hT.w2.vacuumInvariant _

lemma vec_eq_vac (hT : T.Axioms) {v : H.carrier}
    (h : ∀ᵐ p ∂(T.energyMomentum.diagonal v), p = 0) (h0 : inner ℂ T.fields.vacuum.1 v = 0) :
    v = 0 := by
  obtain ⟨s, hs⟩ := hT.w0.uniqueVacuum v fun x => invariant_of_phase T hT (by
    filter_upwards [h] with p hp
    rw [hp, inner_zero_left])
  rw [← hs, inner_smul_right, vac_unit T hT, mul_one] at h0
  rw [← hs, h0, zero_smul]

/-- The part of `v` with spectrum in `S` has its spectral measure on `S`. -/
lemma ae_projection {S : Set Spacetime} (hS : MeasurableSet S) (v : H.carrier) :
    ∀ᵐ p ∂(T.energyMomentum.diagonal (T.energyMomentum.projection S v)), p ∈ S := by
  have h1 := T.energyMomentum.diagonalIdentity hS.compl (T.energyMomentum.projection S v)
  have h3 := DFunLike.congr_fun (T.energyMomentum.intersection hS.compl hS) v
  change T.energyMomentum.projection Sᶜ (T.energyMomentum.projection S v) = _ at h3
  rw [h3, Set.compl_inter_self, T.energyMomentum.empty] at h1
  have h2 : (T.energyMomentum.diagonal (T.energyMomentum.projection S v)).real Sᶜ = 0 := by
    have : ((T.energyMomentum.diagonal (T.energyMomentum.projection S v)).real Sᶜ : ℂ) = 0 := by
      rw [h1]
      simp
    exact_mod_cast this
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 h2)] with p hp
  exact not_not.1 hp

lemma projection_symm {S : Set Spacetime} (hS : MeasurableSet S) (v w : H.carrier) :
    inner ℂ v (T.energyMomentum.projection S w) = inner ℂ (T.energyMomentum.projection S v) w := by
  conv_lhs => rw [← T.energyMomentum.selfAdjoint hS]
  exact ContinuousLinearMap.adjoint_inner_right _ _ _

lemma projection_vac (hT : T.Axioms) {S : Set Spacetime} (hS : MeasurableSet S)
    (h0 : (0 : Spacetime) ∈ S) :
    T.energyMomentum.projection S T.fields.vacuum.1 = T.fields.vacuum.1 := by
  have hc : T.energyMomentum.projection Sᶜ T.fields.vacuum.1 = 0 := by
    refine projection_zero _ hS.compl ?_
    rw [vacuum_diagonal T hT, Measure.dirac_apply' _ hS.compl]
    simp [h0]
  have h1 := T.energyMomentum.countablyAdditive (fun i => if i = 0 then S else if i = 1 then Sᶜ else ∅)
    (fun i => by
      split_ifs
      · exact hS
      · exact hS.compl
      · exact MeasurableSet.empty)
    (by
      intro i j hij
      simp only [Function.onFun]
      split_ifs <;> first
        | (simp; done)
        | exact disjoint_compl_right
        | exact disjoint_compl_left
        | omega)
    T.fields.vacuum.1
  have h2 : (⋃ i : ℕ, if i = 0 then S else if i = 1 then Sᶜ else ∅) = univ := by
    rw [eq_univ_iff_forall]
    intro x
    by_cases hx : x ∈ S
    · exact mem_iUnion.2 ⟨0, by simpa using hx⟩
    · exact mem_iUnion.2 ⟨1, by simpa using hx⟩
  rw [h2, T.energyMomentum.univ] at h1
  have h3 := hasSum_single (f := fun i : ℕ => T.energyMomentum.projection
    (if i = 0 then S else if i = 1 then Sᶜ else ∅) T.fields.vacuum.1) 0 (by
      intro i hi
      by_cases h1 : i = 1
      · simp [h1, hc]
      · simp [hi, h1, T.energyMomentum.empty])
  have h4 := h1.unique h3
  simpa using h4.symm

/-- With a gap and no vacuum part, all the energy is at least `b`. -/
lemma ae_gap (hT : T.Axioms) {b : ℝ} {v : H.carrier}
    (hgap : T.energyMomentum.projection {p | 0 < time p ∧ time p < b} v = 0)
    (h0 : inner ℂ T.fields.vacuum.1 v = 0) :
    ∀ᵐ p ∂(T.energyMomentum.diagonal v), b ≤ p 3 := by
  have hmt : Measurable (time : Spacetime → ℝ) := by
    unfold time
    fun_prop
  have hS : MeasurableSet {p : Spacetime | 0 < time p ∧ time p < b} :=
    (measurableSet_lt measurable_const hmt).inter (measurableSet_lt hmt measurable_const)
  have hz : T.energyMomentum.projection {0} v = 0 := by
    refine vec_eq_vac T hT (ae_projection T (measurableSet_singleton 0) v) ?_
    rw [projection_symm T (measurableSet_singleton 0), projection_vac T hT
      (measurableSet_singleton 0) rfl, h0]
  have hnull : ∀ {S : Set Spacetime}, MeasurableSet S → T.energyMomentum.projection S v = 0 →
      ∀ᵐ p ∂(T.energyMomentum.diagonal v), p ∉ S := by
    intro S hS h
    have h1 := T.energyMomentum.diagonalIdentity hS v
    rw [h, inner_zero_right] at h1
    exact measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 (by exact_mod_cast h1))
  filter_upwards [hnull hS hgap, hnull (measurableSet_singleton 0) hz, ae_cone T hT v]
    with p h1 h2 h3
  by_contra hb
  refine h1 ⟨?_, not_le.1 hb⟩
  by_contra h4
  exact h2 (cone_zero h3 (not_lt.1 h4))


omit T in
lemma mv_conj (A : PoincareAction H L) (g : A.Symmetry) (x y : Spacetime) (hxy : (A.coordinates g).1.val.val y = x) :
    A.pureTranslation x * g = g * A.pureTranslation y := by
  apply A.coordinates.injective
  apply Prod.ext
  · apply Subtype.ext
    rw [(A.productCoordinates _ _).1, (A.productCoordinates _ _).1,
      (A.translationCoordinates x).1, (A.translationCoordinates y).1, one_mul, mul_one]
  · rw [(A.productCoordinates _ _).2, (A.productCoordinates _ _).2,
      (A.translationCoordinates x).1, (A.translationCoordinates x).2,
      (A.translationCoordinates y).2, hxy]
    change (A.coordinates g).2 + x = _
    exact add_comm _ _

omit T in
lemma inv_co (A : PoincareAction H L) {g g' : A.Symmetry} (h : g * g' = 1) (x : Spacetime) :
    (A.coordinates g).1.val.val ((A.coordinates g').1.val.val x) = x ∧
    (A.coordinates g).1.val.val (A.coordinates g').2 + (A.coordinates g).2 = 0 ∧
    ((A.coordinates g).1.val⁻¹).val x = (A.coordinates g').1.val.val x := by
  have p := A.productCoordinates g g'
  rw [h, A.identityCoordinates.1, A.identityCoordinates.2] at p
  have h1 : (A.coordinates g).1.val⁻¹ = (A.coordinates g').1.val := inv_eq_of_mul_eq_one_right p.1.symm
  refine ⟨?_, p.2.symm, by rw [h1]⟩
  have := congrArg (fun u : (Spacetime →L[ℝ] Spacetime)ˣ => u.val x) p.1
  exact this.symm

omit T in
lemma tests_inv (A : PoincareAction H L) {g g' : A.Symmetry} (h : g * g' = 1) (h' : g' * g = 1) (f : YangMills.TestFunction) :
    A.onTests g (A.onTests g' f) = f := by
  ext x
  rw [A.pullback, A.pullback, (inv_co A h' _).2.2, (inv_co A h _).2.2]
  congr 1
  rw [map_sub, (inv_co A h _).1, sub_sub, add_comm, (inv_co A h x).2.1, sub_zero]

lemma st_inv {g g' : T.poincare.Symmetry} (h : g * g' = 1) (v : H.carrier) :
    T.poincare.onStates g (T.poincare.onStates g' v) = v := by
  rw [← ContinuousLinearMap.comp_apply, ← T.poincare.composition, h, T.poincare.identity]; rfl

/-- A field at a moved label. -/
lemma fld_mv (hT : T.Axioms) {g g' : T.poincare.Symmetry} (h : g * g' = 1) (h' : g' * g = 1) (l : L.carrier)
    (f : YangMills.TestFunction) (b : T.fields.domain) :
    (T.fields.field (T.poincare.onLabels g l) f b).1 = T.poincare.onStates g
      (T.fields.field l (T.poincare.onTests g' f) ⟨T.poincare.onStates g' b.1, hT.w2.domainInvariant g' b.2⟩).1 := by
  rw [hT.w2.fieldCovariance, tests_inv _ h h']
  congr 2
  exact Subtype.ext (st_inv T h b.1).symm

lemma conj_tests (g : T.poincare.Symmetry) (f : YangMills.TestFunction) :
    T.poincare.onTests g (conjugateTest f) = conjugateTest (T.poincare.onTests g f) := by
  ext x
  rw [T.poincare.pullback]
  change (starRingEnd ℂ) (f _) = (starRingEnd ℂ) (T.poincare.onTests g f x)
  rw [T.poincare.pullback]

/-- Symmetries commute with taking adjoint labels. -/
lemma adj_mv (hT : T.Axioms) (hf : T.fields.Faithful) {g g' : T.poincare.Symmetry} (h : g * g' = 1) (h' : g' * g = 1)
    (l : L.carrier) : T.adjointLabel (T.poincare.onLabels g l) = T.poincare.onLabels g (T.adjointLabel l) := by
  by_contra hne
  obtain ⟨f, hf⟩ := hf _ (sub_ne_zero.2 hne)
  refine hf (LinearMap.ext fun b => Subtype.ext ?_)
  have cc : conjugateTest (conjugateTest f) = f := by
    ext y; exact Complex.conj_conj _
  have key : ∀ a : T.fields.domain, inner ℂ a.1 (T.fields.field (T.adjointLabel (T.poincare.onLabels g l)) f b).1 =
      inner ℂ a.1 (T.fields.field (T.poincare.onLabels g (T.adjointLabel l)) f b).1 := fun a => by
    have h1 := hT.w1.adjoint (T.poincare.onLabels g l) (conjugateTest f) a b
    rw [cc] at h1
    have iso := inner_of_norm (T.poincare.onStates g) (T.poincare.unitary g)
    rw [← h1, fld_mv T hT h h', fld_mv T hT h h']
    conv_lhs => rw [← st_inv T h b.1]
    conv_rhs => rw [← st_inv T h a.1]
    rw [iso, iso, conj_tests]
    have h2 := hT.w1.adjoint l (conjugateTest (T.poincare.onTests g' f))
      ⟨T.poincare.onStates g' a.1, hT.w2.domainInvariant g' a.2⟩ ⟨T.poincare.onStates g' b.1, hT.w2.domainInvariant g' b.2⟩
    have cc' : conjugateTest (conjugateTest (T.poincare.onTests g' f)) = T.poincare.onTests g' f := by
      ext y; exact Complex.conj_conj _
    rw [cc'] at h2
    exact h2
  rw [map_sub]
  change ((T.fields.field _ f b - T.fields.field _ f b : T.fields.domain) : H.carrier) = 0
  set w := T.fields.field (T.adjointLabel (T.poincare.onLabels g l)) f b - T.fields.field (T.poincare.onLabels g (T.adjointLabel l)) f b with hw
  rw [← inner_self_eq_zero (𝕜 := ℂ)]
  have := key w
  rw [← sub_eq_zero, ← inner_sub_right] at this
  exact this

lemma time_set (b : ℝ) : MeasurableSet {p : Spacetime | 0 < time p ∧ time p < b} := by
  have hmt : Measurable (time : Spacetime → ℝ) := by unfold time; fun_prop
  exact (measurableSet_lt measurable_const hmt).inter (measurableSet_lt hmt measurable_const)

lemma in_split (p w : Spacetime) : inner ℝ p w = time p * time w + inner ℝ (spatial p) (spatial w) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc, add_comm]
  congr 1
  exact mul_comm _ _

/-- The spectral measure of a moved vector is the moved spectral measure. -/
lemma diag_mv (hT : T.Axioms) {g g' : T.poincare.Symmetry} (h : g * g' = 1) (v : H.carrier) :
    T.energyMomentum.diagonal (T.poincare.onStates g v) =
      (T.energyMomentum.diagonal v).map (ContinuousLinearMap.adjoint (T.poincare.coordinates g').1.val.val) := by
  have hm : Measurable (ContinuousLinearMap.adjoint (T.poincare.coordinates g').1.val.val) := ContinuousLinearMap.measurable _
  have : IsFiniteMeasure ((T.energyMomentum.diagonal v).map (ContinuousLinearMap.adjoint (T.poincare.coordinates g').1.val.val)) :=
    Measure.isFiniteMeasure_map _ _
  apply Measure.ext_of_charFun
  ext x
  have h1 : charFun ((T.energyMomentum.diagonal v).map (ContinuousLinearMap.adjoint (T.poincare.coordinates g').1.val.val)) x =
      charFun (T.energyMomentum.diagonal v) ((T.poincare.coordinates g').1.val.val x) := by
    rw [charFun_apply, charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
    simp only [ContinuousLinearMap.adjoint_inner_left]
  rw [h1, hT.w0.spectralRepresentation, hT.w0.spectralRepresentation]
  have h2 := congrArg T.poincare.onStates (mv_conj T.poincare g x _ (inv_co T.poincare h x).1)
  rw [T.poincare.composition, T.poincare.composition] at h2
  have h3 := DFunLike.congr_fun h2 v
  simp only [ContinuousLinearMap.comp_apply, T.translationCompatibility] at h3
  rw [h3, inner_of_norm _ (T.poincare.unitary g)]

/-- A gap survives a change of frame, with another rate. -/
lemma gap_mv (hT : T.Axioms) {g g' : T.poincare.Symmetry} (h : g * g' = 1) {c : ℝ} (hc : 0 < c) :
    ∃ c' > 0, ∀ v, T.energyMomentum.projection {p | 0 < time p ∧ time p < c} v = 0 → inner ℂ T.fields.vacuum.1 v = 0 →
      T.energyMomentum.projection {p | 0 < time p ∧ time p < c'} (T.poincare.onStates g v) = 0 := by
  let Λ := (T.poincare.coordinates g').1
  let e : Spacetime := EuclideanSpace.single timeAxis (1 : ℝ)
  let w := Λ.val.val e
  have ht : time e = 1 := by simp [time, e]
  have hs : spatial e = 0 := by
    ext i; simp [spatial, e, timeAxis, Fin.ext_iff]
    try exact fun h => absurd h (by have := i.2; omega)
  have h1 : minkowskiSquare w = 1 := by
    have := Λ.2.2.1 e
    change minkowskiSquare w = _ at this
    rw [this, minkowskiSquare, ht, hs]; simp
  have h2 : ‖spatial w‖ ≤ time w := (Λ.2.2.2 e).2 (by change ‖spatial e‖ ≤ time e; rw [ht, hs]; simp)
  have h3 : 0 < time w - ‖spatial w‖ := by
    rcases h2.lt_or_eq with h4 | h4
    · linarith
    · rw [minkowskiSquare, h4, sub_self] at h1; norm_num at h1
  refine ⟨(time w - ‖spatial w‖) * c, mul_pos h3 hc, fun v hv h0 => projection_zero _ (time_set _) ?_⟩
  rw [diag_mv T hT h, Measure.map_apply (ContinuousLinearMap.measurable _) (time_set _)]
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [ae_gap T hT hv h0, ae_cone T hT v] with p hp hq hr
  have h4 : time (ContinuousLinearMap.adjoint Λ.val.val p) = inner ℝ p w := by
    have h5 : time (ContinuousLinearMap.adjoint Λ.val.val p) = inner ℝ (ContinuousLinearMap.adjoint Λ.val.val p) e := by
      rw [in_split, ht, hs]; simp
    rw [h5, ContinuousLinearMap.adjoint_inner_left]
  have h6 : time (ContinuousLinearMap.adjoint Λ.val.val p) < _ := hr.2
  rw [h4, in_split] at h6
  have h7 := abs_le.1 (abs_real_inner_le_norm (spatial p) (spatial w))
  have hp' : c ≤ time p := hp
  have hq' : ‖spatial p‖ ≤ time p := hq
  have h8 := mul_le_mul_of_nonneg_right hq' (norm_nonneg (spatial w))
  have h9 := mul_le_mul_of_nonneg_left hp' h3.le
  linarith [h7.1]

lemma proj_mono {a b : ℝ} (hab : a ≤ b) {v : H.carrier}
    (h : T.energyMomentum.projection {p | 0 < time p ∧ time p < b} v = 0) :
    T.energyMomentum.projection {p | 0 < time p ∧ time p < a} v = 0 := by
  have h1 := DFunLike.congr_fun (T.energyMomentum.intersection (time_set a) (time_set b)) v
  rw [ContinuousLinearMap.comp_apply, h, map_zero] at h1
  have h2 : {p : Spacetime | 0 < time p ∧ time p < a} ∩ {p | 0 < time p ∧ time p < b} = {p | 0 < time p ∧ time p < a} :=
    inter_eq_left.2 fun p hp => ⟨hp.1, hp.2.trans_le hab⟩
  rw [h2] at h1
  exact h1.symm

lemma mean_adj (hT : T.Axioms) {l : L.carrier} (h : ∀ f, inner ℂ T.fields.vacuum.1 (T.fields.field l f T.fields.vacuum).1 = 0)
    (f : YangMills.TestFunction) : inner ℂ T.fields.vacuum.1 (T.fields.field (T.adjointLabel l) f T.fields.vacuum).1 = 0 := by
  have h1 := hT.w1.adjoint l (conjugateTest f) T.fields.vacuum T.fields.vacuum
  have cc : conjugateTest (conjugateTest f) = f := by ext y; exact Complex.conj_conj _
  rw [cc, ← inner_conj_symm, h, map_zero] at h1
  exact h1.symm

/-- Labels of mean zero whose adjoint has an energy gap form a subspace which the symmetries preserve. -/
lemma good_sub (hT : T.Axioms) (hf : T.fields.Faithful) : ∃ N : Submodule ℂ L.carrier,
    (∀ l, l ∈ N ↔ (∀ f, inner ℂ T.fields.vacuum.1 (T.fields.field l f T.fields.vacuum).1 = 0) ∧
      ∃ k : ℕ, ∀ f, T.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / (k + 1 : ℝ)}
        (T.fields.field (T.adjointLabel l) f T.fields.vacuum).1 = 0) ∧
    ∀ g g' : T.poincare.Symmetry, g * g' = 1 → g' * g = 1 → ∀ l ∈ N, T.poincare.onLabels g l ∈ N := by
  let Q : Set L.carrier := {l | (∀ f, inner ℂ T.fields.vacuum.1 (T.fields.field l f T.fields.vacuum).1 = 0) ∧
      ∃ k : ℕ, ∀ f, T.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / (k + 1 : ℝ)}
        (T.fields.field (T.adjointLabel l) f T.fields.vacuum).1 = 0}
  have q0 : (0 : L.carrier) ∈ Q := ⟨fun f => by simp, 0, fun f => by simp⟩
  refine ⟨⟨⟨⟨Q, ?_⟩, q0⟩, ?_⟩, fun l => Iff.rfl, ?_⟩
  · rintro a b ⟨ha, k, hk⟩ ⟨hb, m, hm⟩
    have mo : ∀ {i j : ℕ}, i ≤ j → 1 / (j + 1 : ℝ) ≤ 1 / (i + 1 : ℝ) := fun {i j} hij => by
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    refine ⟨fun f => ?_, max k m, fun f => ?_⟩
    · rw [map_add, LinearMap.add_apply, LinearMap.add_apply, Submodule.coe_add, inner_add_right, ha, hb, add_zero]
    · rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, Submodule.coe_add, map_add,
        proj_mono T (mo (le_max_left k m)) (hk f), proj_mono T (mo (le_max_right k m)) (hm f), add_zero]
  · rintro c a ⟨ha, k, hk⟩
    refine ⟨fun f => ?_, k, fun f => ?_⟩
    · rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, Submodule.coe_smul, inner_smul_right, ha, mul_zero]
    · rw [map_smulₛₗ, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, Submodule.coe_smul, map_smul, hk, smul_zero]
  · rintro g g' h h' l ⟨hl, k, hk⟩
    have hv : ∀ f, (T.fields.field l f ⟨T.poincare.onStates g' T.fields.vacuum.1, hT.w2.domainInvariant g' T.fields.vacuum.2⟩) =
        T.fields.field l f T.fields.vacuum := fun f => congrArg _ (Subtype.ext (hT.w2.vacuumInvariant g'))
    have hv' : ∀ f, (T.fields.field (T.adjointLabel l) f ⟨T.poincare.onStates g' T.fields.vacuum.1, hT.w2.domainInvariant g' T.fields.vacuum.2⟩) =
        T.fields.field (T.adjointLabel l) f T.fields.vacuum := fun f => congrArg _ (Subtype.ext (hT.w2.vacuumInvariant g'))
    refine ⟨fun f => ?_, ?_⟩
    · rw [fld_mv T hT h h', hv]
      conv_lhs => rw [← hT.w2.vacuumInvariant g]
      rw [inner_of_norm _ (T.poincare.unitary g), hl]
    · obtain ⟨c', hc', hg⟩ := gap_mv T hT h (c := 1 / (k + 1 : ℝ)) (by positivity)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hc'
      refine ⟨m, fun f => proj_mono T hm.le ?_⟩
      rw [adj_mv T hT hf h h', fld_mv T hT h h', hv']
      exact hg _ (hk _) (mean_adj T hT hl _)

end Good

section Turn
lemma turn (p q s t : ℝ) : Real.cos t * p + Real.sin t * q =
    Real.cos (t - s) * (Real.cos s * p + Real.sin s * q) +
      Real.sin (t - s) * (Real.cos s * q - Real.sin s * p) := by
  have h1 : Real.cos t = Real.cos (t - s) * Real.cos s - Real.sin (t - s) * Real.sin s := by
    rw [← Real.cos_add]; ring_nf
  have h2 : Real.sin t = Real.sin (t - s) * Real.cos s + Real.cos (t - s) * Real.sin s := by
    rw [← Real.sin_add]; ring_nf
  rw [h1, h2]; ring

lemma turn_ne {p q : ℝ} (h : ¬ (p = 0 ∧ q = 0)) {s : ℝ} (hs : Real.cos s * p + Real.sin s * q = 0) :
    Real.cos s * q - Real.sin s * p ≠ 0 := by
  intro h1
  have h2 := Real.cos_sq_add_sin_sq s
  exact h ⟨by linear_combination (-p) * h2 + Real.cos s * hs - Real.sin s * h1,
    by linear_combination (-q) * h2 + Real.sin s * hs + Real.cos s * h1⟩

lemma sin_right (s : ℝ) : ∀ᶠ t in 𝓝[>] s, 0 < Real.sin (t - s) := by
  filter_upwards [Ioo_mem_nhdsGT (show s < s + Real.pi by linarith [Real.pi_pos])] with t ht
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])

lemma sin_left (s : ℝ) : ∀ᶠ t in 𝓝[<] s, Real.sin (t - s) < 0 := by
  filter_upwards [Ioo_mem_nhdsLT (show s - Real.pi < s by linarith [Real.pi_pos])] with t ht
  exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [ht.2]) (by linarith [ht.1])

lemma turn_near {p q : ℝ} (h : ¬ (p = 0 ∧ q = 0)) (s : ℝ) :
    ∀ᶠ t in 𝓝[≠] s, Real.cos t * p + Real.sin t * q ≠ 0 := by
  by_cases hs : Real.cos s * p + Real.sin s * q = 0
  · have h1 := turn_ne h hs
    have h2 : ∀ᶠ t in 𝓝[≠] s, Real.sin (t - s) ≠ 0 := by
      rw [← nhdsLT_sup_nhdsGT, eventually_sup]
      exact ⟨(sin_left s).mono fun _ h => h.ne, (sin_right s).mono fun _ h => h.ne'⟩
    filter_upwards [h2] with t ht
    rw [turn p q s t, hs, mul_zero, zero_add]
    exact mul_ne_zero ht h1
  · have h1 : Continuous fun t => Real.cos t * p + Real.sin t * q := by fun_prop
    exact ((h1.tendsto s).mono_left nhdsWithin_le_nhds).eventually_ne hs

lemma sorted {n : ℕ} {t : Fin n → ℝ} (h : Function.Injective t) :
    ∃ σ : Equiv.Perm (Fin n), StrictMono (t ∘ σ) :=
  ⟨Tuple.sort t, (Tuple.monotone_sort t).strictMono_of_injective (h.comp (Tuple.sort t).injective)⟩

lemma sorted_inj {n : ℕ} {t : Fin n → ℝ} {σ : Equiv.Perm (Fin n)} (h : StrictMono (t ∘ σ)) :
    Function.Injective t := by
  have h1 := h.injective.comp σ.symm.injective
  have h2 : (t ∘ σ) ∘ σ.symm = t := by ext i; simp
  rwa [h2] at h1

lemma open_sorted {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsOpen {p : (Fin n → ℝ) × (Fin n → Space) | StrictMono (p.1 ∘ σ)} := by
  have : {p : (Fin n → ℝ) × (Fin n → Space) | StrictMono (p.1 ∘ σ)} =
      ⋂ (i : Fin n) (j : Fin n) (_ : i < j), {p | p.1 (σ i) < p.1 (σ j)} := by
    ext p; simp [StrictMono]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
    isOpen_lt (by fun_prop) (by fun_prop)


lemma zeros_count {p q : ℝ} (h : ¬ (p = 0 ∧ q = 0)) : {t : ℝ | Real.cos t * p + Real.sin t * q = 0}.Countable := by
  rcases Set.eq_empty_or_nonempty {t : ℝ | Real.cos t * p + Real.sin t * q = 0} with h0 | ⟨s, hs⟩
  · rw [h0]; exact countable_empty
  refine (Set.countable_range fun n : ℤ => s + n * Real.pi).mono fun t ht => ?_
  have h1 : Real.cos t * p + Real.sin t * q = 0 := ht
  rw [turn p q s t, show Real.cos s * p + Real.sin s * q = 0 from hs, mul_zero, zero_add] at h1
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 ((mul_eq_zero.1 h1).resolve_right (turn_ne h hs))
  exact ⟨n, by change s + n * Real.pi = t; rw [hn]; ring⟩

/-- **Rotation of the symmetric correlations through any angle.** -/
lemma rotS {n m : ℕ} {Λ : Type*} {G S : (Fin n → Λ) → (Fin n → ℝ) × (Fin n → Space) → ℂ}
    (hS : ∀ l, ContinuousOn (S l) {p | ∀ i j, p.1 i = p.1 j → p.2 i = p.2 j → i = j})
    (hsym : ∀ l p (σ : Equiv.Perm (Fin n)), StrictMono (p.1 ∘ σ) → S l p = G (l ∘ σ) (p.1 ∘ σ, p.2 ∘ σ))
    {e : Space} (he : ‖e‖ = 1) {R : ℝ → (Fin n → ℝ) × (Fin n → Space) → (Fin n → ℝ) × (Fin n → Space)}
    (hR : ∀ r p, R r p = (fun i => Real.cos r * p.1 i + Real.sin r * inner ℝ e (p.2 i),
      fun i => p.2 i + ((Real.cos r - 1) * inner ℝ e (p.2 i) - Real.sin r * p.1 i) • e))
    {l : Fin n → Λ} {c : Fin m → ℝ → ℂ} {q : Fin m → Fin n → Λ} (hc : ∀ j, Continuous (c j))
    (h0 : ∀ (σ : Equiv.Perm (Fin n)) p, StrictMono p.1 → ∑ j, c j 0 * G (q j ∘ σ) p = G (l ∘ σ) p)
    (hrot : ∀ (σ : Equiv.Perm (Fin n)) p a b, a ≤ b → (∀ r ∈ Icc a b, StrictMono (R r p).1) →
      ∑ j, c j a * G (q j ∘ σ) (R a p) = ∑ j, c j b * G (q j ∘ σ) (R b p))
    {p : (Fin n → ℝ) × (Fin n → Space)} (r : ℝ) (hr : Function.Injective (R r p).1) :
    S l p = ∑ j, c j r * S (q j) (R r p) := by
  let P : Set ((Fin n → ℝ) × (Fin n → Space)) := {p | ∀ i j, p.1 i = p.1 j → p.2 i = p.2 j → i = j}
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hpq : ∀ i j, i ≠ j → ¬ (p.1 i - p.1 j = 0 ∧ inner ℝ e (p.2 i) - inner ℝ e (p.2 j) = 0) := fun i j hij h => by
    refine hij (hr ?_)
    rw [hR]
    change Real.cos r * p.1 i + Real.sin r * inner ℝ e (p.2 i) = Real.cos r * p.1 j + Real.sin r * inner ℝ e (p.2 j)
    rw [sub_eq_zero.1 h.1, sub_eq_zero.1 h.2]
  have hsep : ∀ s, R s p ∈ P := fun s i j h1 h2 => by
    by_contra hij
    rw [hR] at h1 h2
    change Real.cos s * p.1 i + Real.sin s * inner ℝ e (p.2 i) = Real.cos s * p.1 j + Real.sin s * inner ℝ e (p.2 j) at h1
    have h3 := congrArg (fun v => inner ℝ e v) h2
    simp only [inner_add_right, inner_smul_right, hee, mul_one] at h3
    exact turn_ne (hpq i j hij) (s := s) (by linear_combination h1) (by linear_combination h3)
  have hRc : Continuous fun s => R s p := by
    simp only [hR]
    fun_prop
  have hinj : ∀ s, ¬ Function.Injective (R s p).1 → ∃ i j, i ≠ j ∧
      Real.cos s * (p.1 i - p.1 j) + Real.sin s * (inner ℝ e (p.2 i) - inner ℝ e (p.2 j)) = 0 := fun s h => by
    rw [hR] at h
    simp only [Function.Injective, not_forall] at h
    obtain ⟨i, j, h1, h2⟩ := h
    exact ⟨i, j, h2, by linear_combination h1⟩
  let h : ℝ → ℂ := fun s => ∑ j, c j s * S (q j) (R s p)
  have hh : Continuous h := continuous_finset_sum _ fun j _ => (hc j).mul
    ((hS (q j)).comp_continuous hRc hsep)
  have hd : ∀ s, Function.Injective (R s p).1 → HasDerivAt h 0 s := fun s hs => by
    obtain ⟨σ, hσ⟩ := sorted hs
    have hO : IsOpen {t | StrictMono ((R t p).1 ∘ σ)} := (open_sorted σ).preimage hRc
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO s hσ
    have e1 : ∀ t, R t (p.1 ∘ σ, p.2 ∘ σ) = ((R t p).1 ∘ σ, (R t p).2 ∘ σ) := fun t => by rw [hR, hR]; rfl
    have key : ∀ a b, a ≤ b → a ∈ ball s ε → b ∈ ball s ε → h a = h b := fun a b hab ha hb' => by
      have h1 : ∀ t ∈ Icc a b, StrictMono ((R t p).1 ∘ σ) := fun t ht => hb (by
        rw [mem_ball, Real.dist_eq, abs_lt] at ha hb' ⊢
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      have h2 := hrot σ (p.1 ∘ σ, p.2 ∘ σ) a b hab (fun t ht => by rw [e1]; exact h1 t ht)
      rw [e1, e1] at h2
      have f1 : h a = ∑ j, c j a * G (q j ∘ σ) ((R a p).1 ∘ σ, (R a p).2 ∘ σ) :=
        Finset.sum_congr rfl fun j _ => by rw [hsym (q j) _ σ (h1 a (left_mem_Icc.2 hab))]
      have f2 : h b = ∑ j, c j b * G (q j ∘ σ) ((R b p).1 ∘ σ, (R b p).2 ∘ σ) :=
        Finset.sum_congr rfl fun j _ => by rw [hsym (q j) _ σ (h1 b (right_mem_Icc.2 hab))]
      rw [f1, f2]; exact h2
    refine (hasDerivAt_const s (h s)).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds s hε] with t ht
    rcases le_total s t with h1 | h1
    · exact (key s t h1 (mem_ball_self hε) ht).symm
    · exact key t s h1 ht (mem_ball_self hε)
  have hD : {s | ¬ Function.Injective (R s p).1}.Countable := by
    refine (countable_iUnion fun i : Fin n => countable_iUnion fun j : Fin n => countable_iUnion fun hij : i ≠ j =>
      zeros_count (hpq i j hij)).mono fun s hs => ?_
    obtain ⟨i, j, h1, h2⟩ := hinj s hs
    exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨h1, h2⟩⟩⟩
  have hconst : h r = h 0 := by
    have h1 := integral_eq_of_hasDerivAt_off_countable h (fun _ => 0) (a := 0) (b := r) hD hh.continuousOn
      (fun s hs => hd s (not_not.1 hs.2)) intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at h1
    exact (sub_eq_zero.1 h1.symm)
  have hstart : S l p = h 0 := by
    have hev : ∀ᶠ s in 𝓝[≠] (0 : ℝ), Function.Injective (R s p).1 := by
      have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ i j : Fin n, i ≠ j →
          Real.cos s * (p.1 i - p.1 j) + Real.sin s * (inner ℝ e (p.2 i) - inner ℝ e (p.2 j)) ≠ 0 := by
        simp only [eventually_all]
        exact fun i j hij => turn_near (hpq i j hij) 0
      filter_upwards [h1] with s hs
      by_contra h2
      obtain ⟨i, j, h3, h4⟩ := hinj s h2
      exact hs i j h3 h4
    have hR0 : R 0 p = p := by rw [hR]; ext i <;> simp
    have t1 : Tendsto (fun s => S l (R s p)) (𝓝[≠] 0) (𝓝 (S l p)) := by
      have : Tendsto (fun s => S l (R s p)) (𝓝 0) (𝓝 (S l (R 0 p))) := ((hS l).comp_continuous hRc hsep).tendsto 0
      rw [hR0] at this
      exact this.mono_left nhdsWithin_le_nhds
    have t2 : Tendsto (fun s => ∑ j, c j 0 * S (q j) (R s p)) (𝓝[≠] 0) (𝓝 (h 0)) :=
      ((continuous_finset_sum _ fun j _ => continuous_const.mul ((hS (q j)).comp_continuous hRc hsep)).tendsto 0).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique t1 (t2.congr' ?_)
    filter_upwards [hev] with s hs
    obtain ⟨σ, hσ⟩ := sorted hs
    rw [hsym l _ σ hσ, ← h0 σ _ hσ]
    exact Finset.sum_congr rfl fun j _ => by rw [hsym (q j) _ σ hσ]
  rw [hstart, ← hconst]

end Turn

section Dirs

lemma expo (K : ℕ) {c : ℝ} (hc : 0 < c) : ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, 0 ≤ s → (1 + s) ^ K * Real.exp (-(c * s)) ≤ M := by
  have h1 : Tendsto (fun s : ℝ => (1 + s) ^ K * Real.exp (-(c * s))) atTop (𝓝 0) := by
    have h2 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero K
    have h3 : Tendsto (fun s : ℝ => c * (1 + s)) atTop atTop :=
      (tendsto_atTop_add_const_left _ 1 tendsto_id).const_mul_atTop hc
    have h4 := (h2.comp h3).const_mul ((c ^ K)⁻¹ * Real.exp c)
    rw [mul_zero] at h4
    refine h4.congr fun s => ?_
    have : Real.exp (-(c * (1 + s))) * Real.exp c = Real.exp (-(c * s)) := by rw [← Real.exp_add]; congr 1; ring
    simp only [Function.comp, mul_pow, ← this]
    field_simp
  obtain ⟨S, hS⟩ := (h1.eventually (ge_mem_nhds zero_lt_one)).exists_forall_of_atTop
  have hc1 : Continuous fun s : ℝ => (1 + s) ^ K * Real.exp (-(c * s)) := by fun_prop
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := S)).exists_bound_of_continuousOn hc1.continuousOn
  refine ⟨max M 1, le_trans zero_le_one (le_max_right _ _), fun s hs => ?_⟩
  rcases le_total s S with h | h
  · exact ((le_abs_self _).trans (hM s ⟨hs, h⟩)).trans (le_max_left _ _)
  · exact (hS s h).trans (le_max_right _ _)

lemma st_norm (x : Spacetime) : ‖x‖ ^ 2 = time x ^ 2 + ‖spatial x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, add_comm]
  simp only [Real.norm_eq_abs, sq_abs]; rfl

lemma st_inner (p w : Spacetime) : inner ℝ p w = time p * time w + inner ℝ (spatial p) (spatial w) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc, add_comm]
  congr 1
  exact mul_comm _ _

/-- A direction as a rotated time axis. -/
lemma as_angle {u : Spacetime} (hu : ‖u‖ = 1) : ∃ (r : ℝ) (e : Space), ‖e‖ = 1 ∧
    ∀ y : Spacetime, Real.cos r * time y + Real.sin r * inner ℝ e (spatial y) = inner ℝ y u := by
  have h1 := st_norm u
  rw [hu] at h1
  have h2 : time u ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖spatial u‖]
  have h3 := abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith : time u * time u ≤ 1))
  have hc := Real.cos_arccos h3.1 h3.2
  have hs : Real.sin (Real.arccos (time u)) = ‖spatial u‖ := by
    rw [Real.sin_arccos, show 1 - time u ^ 2 = ‖spatial u‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _)]
  by_cases h0 : spatial u = 0
  · refine ⟨Real.arccos (time u), EuclideanSpace.single 0 1, by simp, fun y => ?_⟩
    rw [hc, hs, h0, norm_zero, zero_mul, add_zero, st_inner, h0, inner_zero_right, add_zero, mul_comm]
  · have h4 : ‖spatial u‖ ≠ 0 := norm_ne_zero_iff.2 h0
    refine ⟨Real.arccos (time u), ‖spatial u‖⁻¹ • spatial u, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h4], fun y => ?_⟩
    rw [hc, hs, inner_smul_left, st_inner, real_inner_comm]
    simp only [conj_trivial]
    field_simp

/-- Finitely many directions, in general position for given vectors, suffice for all points. -/
lemma dirs {ι : Type*} [Finite ι] (d : ι → Spacetime) (hd : ∀ i, d i ≠ 0) :
    ∃ F : Finset (ℝ × Space), (∀ k ∈ F, ‖k.2‖ = 1 ∧ ∀ i, Real.cos k.1 * time (d i) + Real.sin k.1 * inner ℝ k.2 (spatial (d i)) ≠ 0) ∧
      ∀ y : Spacetime, y ≠ 0 → ∃ k ∈ F, Real.cos k.1 * time y + Real.sin k.1 * inner ℝ k.2 (spatial y) ≤ -(‖y‖ / 2) := by
  classical
  have hdense : Dense {u : Spacetime | ∀ i, inner ℝ (d i) u ≠ 0} := by
    have e : {u : Spacetime | ∀ i, inner ℝ (d i) u ≠ 0} = ⋂ i, {u : Spacetime | inner ℝ (d i) u ≠ 0} := by ext; simp
    rw [e]
    refine dense_iInter_of_isOpen (fun i => isOpen_ne_fun (by fun_prop) continuous_const) fun i => ?_
    intro u
    rw [mem_closure_iff_seq_limit]
    by_cases h : inner ℝ (d i) u = 0
    · refine ⟨fun n : ℕ => u + (1 / ((n : ℝ) + 1)) • d i, fun n => ?_, ?_⟩
      · change inner ℝ (d i) _ ≠ 0
        rw [inner_add_right, h, zero_add, inner_smul_right]
        exact mul_ne_zero (by positivity) (inner_self_ne_zero.2 (hd i))
      · simpa using tendsto_const_nhds.add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (d i))
    · exact ⟨fun _ => u, fun _ => h, tendsto_const_nhds⟩
  have hu : ∀ v : Spacetime, ‖v‖ = 1 → ∃ u : Spacetime, ‖u‖ = 1 ∧ (∀ i, inner ℝ (d i) u ≠ 0) ∧ inner ℝ v u < -(1 / 2) := fun v hv => by
    have ho : IsOpen {u : Spacetime | inner ℝ v u < -(1 / 2) * ‖u‖} := isOpen_lt (by fun_prop) (by fun_prop)
    have hne : {u : Spacetime | inner ℝ v u < -(1 / 2) * ‖u‖}.Nonempty := ⟨-v, by
      change inner ℝ v (-v) < _
      rw [inner_neg_right, real_inner_self_eq_norm_sq, norm_neg, hv]; norm_num⟩
    obtain ⟨w, hw1, hw2⟩ := hdense.exists_mem_open ho hne
    have hw0 : w ≠ 0 := fun h => by
      have : inner ℝ v w < -(1 / 2) * ‖w‖ := hw2
      rw [h] at this; simp at this
    have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
    refine ⟨‖w‖⁻¹ • w, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'], fun i => ?_, ?_⟩
    · rw [inner_smul_right]; exact mul_ne_zero (inv_ne_zero hn.ne') (hw1 i)
    · rw [inner_smul_right, inv_mul_lt_iff₀ hn]
      have : inner ℝ v w < -(1 / 2) * ‖w‖ := hw2
      linarith
  choose! U h1 h2 h3 using hu
  obtain ⟨F, hF1, hF2⟩ := (isCompact_sphere (0 : Spacetime) 1).elim_nhds_subcover (fun v => {x | inner ℝ x (U v) < -(1 / 2)})
    fun v hv => (isOpen_lt (by fun_prop) continuous_const).mem_nhds (h3 v (by simpa using hv))
  choose! ρ E hE1 hE2 using fun u (hu : ‖u‖ = 1) => as_angle hu
  refine ⟨F.image fun v => (ρ (U v), E (U v)), fun k hk => ?_, fun y hy => ?_⟩
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hk
    have hv1 : ‖v‖ = 1 := by simpa using hF1 v hv
    refine ⟨hE1 _ (h1 v hv1), fun i => ?_⟩
    change Real.cos (ρ (U v)) * _ + Real.sin (ρ (U v)) * inner ℝ (E (U v)) _ ≠ 0
    rw [hE2 _ (h1 v hv1)]; exact h2 v hv1 i
  · have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
    obtain ⟨v, hv, hv2⟩ := mem_iUnion₂.1 (hF2 (show ‖y‖⁻¹ • y ∈ sphere (0 : Spacetime) 1 by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']))
    have hv1 : ‖v‖ = 1 := by simpa using hF1 v hv
    refine ⟨_, Finset.mem_image_of_mem _ hv, ?_⟩
    change Real.cos (ρ (U v)) * _ + Real.sin (ρ (U v)) * inner ℝ (E (U v)) _ ≤ _
    rw [hE2 _ (h1 v hv1)]
    have h4 : inner ℝ (‖y‖⁻¹ • y) (U v) < -(1 / 2) := hv2
    rw [inner_smul_left, conj_trivial, inv_mul_lt_iff₀ hn] at h4
    linarith

end Dirs

section Vitali
open BoundedContinuousFunction

/-- A bounded sequence of holomorphic functions is a holomorphic map to bounded sequences. -/
lemma bcf_diff {V : Set ℂ} (hV : IsOpen V) {a : ℕ → ℂ → ℂ} {M : ℝ} (ha : ∀ k, DifferentiableOn ℂ (a k) V)
    (hM : ∀ k, ∀ w ∈ V, ‖a k w‖ ≤ M) :
    ∃ Φ : ℂ → (ℕ →ᵇ ℂ), DifferentiableOn ℂ Φ V ∧ ∀ w ∈ V, ∀ k, Φ w k = a k w := by
  classical
  let Φ : ℂ → (ℕ →ᵇ ℂ) := fun w => if h : w ∈ V then
    BoundedContinuousFunction.ofNormedAddCommGroup (fun k => a k w) continuous_of_discreteTopology M (fun k => hM k w h) else 0
  have hΦ : ∀ w ∈ V, ∀ k, Φ w k = a k w := fun w hw k => by simp only [Φ, dif_pos hw]; rfl
  refine ⟨Φ, fun w0 hw0 => ?_, hΦ⟩
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hV w0 hw0
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 w0 hw0)
  have hd : ∀ k, DifferentiableOn ℂ (a k) (ball w0 r) := fun k => (ha k).mono hb
  have m1 : ∀ k, MapsTo (a k) (ball w0 r) (closedBall (a k w0) (2 * M)) := fun k w hw => by
    rw [mem_closedBall, dist_eq_norm]
    linarith [norm_sub_le (a k w) (a k w0), hM k w (hb hw), hM k w0 hw0]
  have g1 : ∀ k, ∀ w ∈ ball w0 r, ‖dslope (a k) w0 w‖ ≤ 2 * M / r := fun k w hw =>
    Complex.norm_dslope_le_div_of_mapsTo_ball (hd k) (m1 k) hw
  have g2 : ∀ k, DifferentiableOn ℂ (dslope (a k) w0) (ball w0 r) := fun k =>
    (Complex.differentiableOn_dslope (ball_mem_nhds _ hr)).2 (hd k)
  have m2 : ∀ k, MapsTo (dslope (a k) w0) (ball w0 r) (closedBall (dslope (a k) w0 w0) (2 * (2 * M / r))) := fun k w hw => by
    rw [mem_closedBall, dist_eq_norm]
    linarith [norm_sub_le (dslope (a k) w0 w) (dslope (a k) w0 w0), g1 k w hw, g1 k w0 (mem_ball_self hr)]
  let Φ' : ℕ →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup (fun k => dslope (a k) w0 w0)
    continuous_of_discreteTopology (2 * M / r) (fun k => g1 k w0 (mem_ball_self hr))
  have key : HasDerivAt Φ Φ' w0 := by
    rw [hasDerivAt_iff_isLittleO]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun w => ‖w - w0‖ ^ 2) ?_ (Asymptotics.isLittleO_pow_sub_sub w0 (by norm_num))
    refine Asymptotics.IsBigO.of_bound (2 * (2 * M / r) / r) ?_
    filter_upwards [ball_mem_nhds w0 hr] with w hw
    rw [norm_pow, norm_norm]
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun k => ?_
    have e1 : (Φ w - Φ w0 - (w - w0) • Φ') k = (w - w0) * (dslope (a k) w0 w - dslope (a k) w0 w0) := by
      change Φ w k - Φ w0 k - (w - w0) * dslope (a k) w0 w0 = _
      rw [hΦ w (hb hw), hΦ w0 hw0, mul_sub]
      have := sub_smul_dslope (a k) w0 w
      rw [smul_eq_mul] at this
      rw [this]
    rw [e1, norm_mul]
    have := Complex.dist_le_div_mul_dist_of_mapsTo_ball (g2 k) (m2 k) hw
    rw [dist_eq_norm, dist_eq_norm] at this
    calc _ ≤ ‖w - w0‖ * (2 * (2 * M / r) / r * ‖w - w0‖) := mul_le_mul_of_nonneg_left this (norm_nonneg _)
      _ = _ := by ring
  exact key.differentiableAt.differentiableWithinAt

/-- **Convergence of bounded holomorphic functions spreads.** -/
lemma vitali {V : Set ℂ} (hV : IsOpen V) (hc : IsPreconnected V) {a : ℕ → ℂ → ℂ} {M : ℝ}
    (ha : ∀ k, DifferentiableOn ℂ (a k) V) (hM : ∀ k, ∀ w ∈ V, ‖a k w‖ ≤ M) {z0 : ℂ} (hz : z0 ∈ V)
    (h0 : ∃ᶠ w in 𝓝[≠] z0, Tendsto (fun k => a k w) atTop (𝓝 0)) {w : ℂ} (hw : w ∈ V) :
    Tendsto (fun k => a k w) atTop (𝓝 0) := by
  obtain ⟨Φ, hΦ, he⟩ := bcf_diff hV ha hM
  let Z : Submodule ℂ (ℕ →ᵇ ℂ) :=
    { carrier := {g | Tendsto g atTop (𝓝 0)}
      zero_mem' := tendsto_const_nhds
      add_mem' := fun {f g} hf hg => by
        have := Tendsto.add (show Tendsto f atTop (𝓝 0) from hf) (show Tendsto g atTop (𝓝 0) from hg)
        rw [add_zero] at this; exact this
      smul_mem' := fun c f hf => by
        have := Tendsto.const_mul c (show Tendsto f atTop (𝓝 0) from hf)
        rw [mul_zero] at this; exact this }
  have hZ : IsClosed (Z : Set (ℕ →ᵇ ℂ)) := by
    refine isClosed_of_closure_subset fun g hg => ?_
    change Tendsto g atTop (𝓝 0)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨g', hg', hd⟩ := Metric.mem_closure_iff.1 hg (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (show Tendsto g' atTop (𝓝 0) from hg') (ε / 2) (half_pos hε)
    refine ⟨N, fun k hk => ?_⟩
    linarith [dist_triangle (g k) (g' k) 0, hN k hk, BoundedContinuousFunction.dist_coe_le_dist (f := g) (g := g') k]
  have : IsClosed (Z : Set (ℕ →ᵇ ℂ)) := hZ
  have h1 : DifferentiableOn ℂ (fun w => Z.mkQL (Φ w)) V := Z.mkQL.differentiable.comp_differentiableOn hΦ
  have h2 : ∃ᶠ w in 𝓝[≠] z0, Z.mkQL (Φ w) = 0 := by
    refine (h0.and_eventually (nhdsWithin_le_nhds (hV.mem_nhds hz))).mono fun w hw => ?_
    refine (Submodule.Quotient.mk_eq_zero Z).2 ?_
    change Tendsto (Φ w) atTop (𝓝 0)
    exact hw.1.congr fun k => (he w hw.2 k).symm
  have h3 := (h1.analyticOnNhd hV).eqOn_zero_of_preconnected_of_frequently_eq_zero hc hz h2 hw
  have h4 : Tendsto (Φ w) atTop (𝓝 0) := (Submodule.Quotient.mk_eq_zero Z).1 h3
  exact h4.congr fun k => he w hw k

variable {n : ℕ} {S : Type*} [NormedAddCommGroup S]

/-- Tempered growth. -/
def Gr (f : (Fin n → ℂ) → S → ℂ) : Prop := ∃ (C : ℝ) (K : ℕ), ∀ (z : Fin n → ℂ), ∀ δ ∈ Ioc (0 : ℝ) 1,
      (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X : S, ‖f z X‖ ≤ C * ((1 + ‖z‖ + ‖X‖) / δ) ^ K

lemma Gr.bd {f : (Fin n → ℂ) → S → ℂ} (hf : Gr f) {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) (R : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ z : Fin n → ℂ,
    (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ‖z‖ ≤ R → ∀ X : S, ‖X‖ ≤ R → ‖f z X‖ ≤ M := by
  obtain ⟨C, K, h⟩ := hf
  refine ⟨|C| * ((1 + |R| + |R|) / δ) ^ K, mul_nonneg (abs_nonneg _) (pow_nonneg (div_nonneg (by positivity) hδ.1.le) _), fun z hz h1 X h2 => (h z δ hδ hz X).trans ?_⟩
  have h3 := le_abs_self R
  have h4 : (0 : ℝ) ≤ (1 + ‖z‖ + ‖X‖) / δ := div_nonneg (by positivity) hδ.1.le
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ h4 (div_le_div_of_nonneg_right (by linarith) hδ.1.le) K)
    (pow_nonneg h4 _) (abs_nonneg _)

lemma gap_of {t : Fin n → ℝ} (ht : StrictMono t) : ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ i j, i < j → δ ≤ t j - t i := by
  classical
  let s : Finset ℝ := insert 1 ((Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).image fun p => t p.2 - t p.1)
  have hs : s.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨s.min' hs, ⟨?_, s.min'_le _ (Finset.mem_insert_self _ _)⟩, fun i j hij => s.min'_le _ ?_⟩
  · rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact one_pos
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
      exact sub_pos.2 (ht (Finset.mem_filter.1 hp).2)
  · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩, rfl⟩)

/-- Continuity in the positions spreads from imaginary times to the tube. -/
lemma spread {f : (Fin n → ℂ) → S → ℂ} (ha : ∀ X, DifferentiableOn ℂ (fun z => f z X) (Hierarchy.orderedTube n)) (hg : Gr f)
    (hs : ∀ t : Fin n → ℝ, StrictMono t → Continuous fun X => f (fun i => t i * Complex.I) X)
    {z0 : Fin n → ℂ} (hz : z0 ∈ Hierarchy.orderedTube n) : Continuous fun X => f z0 X := by
  rw [continuous_iff_seqContinuous]
  intro X X0 hX
  obtain ⟨δ, hδ, hgap⟩ := gap_of (t := fun i => (z0 i).im) hz
  obtain ⟨R, hR⟩ := hX.norm.bddAbove_range
  have hR' : ∀ k, ‖X k‖ ≤ R := fun k => hR (mem_range_self k)
  let ε := δ / (4 * (1 + ‖z0‖))
  have hn := norm_nonneg z0
  have hε : 0 < ε := div_pos hδ.1 (by positivity)
  let ℓ : ℂ → Fin n → ℂ := fun w i => w * ((z0 i).re : ℂ) + ((z0 i).im : ℂ) * Complex.I
  have hℓd : Differentiable ℂ ℓ := by
    rw [differentiable_pi]
    intro i
    simp only [ℓ]
    fun_prop
  let V : Set ℂ := {w | |w.im| < ε} ∩ ball 0 2
  have hVo : IsOpen V := (isOpen_lt (by fun_prop) continuous_const).inter isOpen_ball
  have hVc : IsPreconnected V := by
    refine Convex.isPreconnected (Convex.inter ?_ (convex_ball _ _))
    have : {w : ℂ | |w.im| < ε} = Complex.imLm ⁻¹' (Ioo (-ε) ε) := by
      ext w
      change |w.im| < ε ↔ -ε < w.im ∧ w.im < ε
      exact abs_lt
    rw [this]
    exact (convex_Ioo _ _).linear_preimage _
  have him : ∀ w i, (ℓ w i).im = w.im * (z0 i).re + (z0 i).im := fun w i => by simp [ℓ]
  have hre : ∀ i, |(z0 i).re| ≤ ‖z0‖ := fun i => (Complex.abs_re_le_norm _).trans (norm_le_pi_norm z0 i)
  have hgp : ∀ w ∈ V, ∀ i j, i < j → δ / 2 ≤ (ℓ w j).im - (ℓ w i).im := fun w hw i j hij => by
    have h1 : |w.im| < ε := hw.1
    have h2 : |w.im * ((z0 j).re - (z0 i).re)| ≤ ε * (2 * ‖z0‖) := by
      have h2' : |(z0 j).re - (z0 i).re| ≤ 2 * ‖z0‖ :=
        abs_le.2 ⟨by linarith [(abs_le.1 (hre i)).2, (abs_le.1 (hre j)).1], by linarith [(abs_le.1 (hre i)).1, (abs_le.1 (hre j)).2]⟩
      rw [abs_mul]
      exact mul_le_mul h1.le h2' (abs_nonneg _) hε.le
    have h3 : ε * (2 * ‖z0‖) ≤ δ / 2 := by
      have h4 : ε * (4 * (1 + ‖z0‖)) = δ := div_mul_cancel₀ _ (by positivity)
      nlinarith
    rw [him, him]
    have h5 := hgap i j hij
    have h6 := abs_le.1 h2
    nlinarith [h6.1]
  have hδ2 : δ / 2 ∈ Ioc (0 : ℝ) 1 := ⟨half_pos hδ.1, by linarith [hδ.1, hδ.2]⟩
  obtain ⟨M, hM0, hM⟩ := hg.bd hδ2 (max (3 * ‖z0‖) (max R ‖X0‖))
  have hℓn : ∀ w ∈ V, ‖ℓ w‖ ≤ 3 * ‖z0‖ := fun w hw => by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : ‖w‖ < 2 := by simpa using hw.2
    have h2 := (Complex.abs_im_le_norm _).trans (norm_le_pi_norm z0 i)
    nlinarith [hre i, abs_nonneg (z0 i).re, norm_nonneg w]
  have hℓt : ∀ w ∈ V, ℓ w ∈ Hierarchy.orderedTube n := fun w hw i j hij => by
    have h1 := hgp w hw i j hij
    change (ℓ w i).im < (ℓ w j).im
    linarith [hδ2.1]
  have hb : ∀ w ∈ V, ∀ Y : S, (‖Y‖ ≤ R ∨ ‖Y‖ ≤ ‖X0‖) → ‖f (ℓ w) Y‖ ≤ M := fun w hw Y hY =>
    hM _ (hgp w hw) ((hℓn w hw).trans (le_max_left _ _)) Y (hY.elim (fun h => h.trans ((le_max_left _ _).trans (le_max_right _ _)))
      fun h => h.trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hd : ∀ Y : S, DifferentiableOn ℂ (fun w => f (ℓ w) Y) V := fun Y => (ha Y).comp hℓd.differentiableOn hℓt
  have h0V : (0 : ℂ) ∈ V := ⟨by simpa using hε, by simp⟩
  have h1V : (1 : ℂ) ∈ V := ⟨by simpa using hε, by simp⟩
  have key := vitali hVo hVc (a := fun k w => f (ℓ w) (X k) - f (ℓ w) X0) (M := M + M) (fun k => (hd _).sub (hd _))
    (fun k w hw => (norm_sub_le _ _).trans (add_le_add (hb w hw _ (Or.inl (hR' k))) (hb w hw _ (Or.inr le_rfl)))) h0V (by
      have hv : Tendsto (fun s : ℝ => (s : ℂ) * Complex.I) (𝓝[>] 0) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Continuous fun s : ℝ => (s : ℂ) * Complex.I := by fun_prop
          have := this.tendsto 0
          simp only [Complex.ofReal_zero, zero_mul] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s hs
          have : (0 : ℝ) < s := hs
          simp [this.ne']
      refine hv.frequently (Eventually.frequently ?_)
      filter_upwards [hv.eventually (nhdsWithin_le_nhds (hVo.mem_nhds h0V))] with s hsV
      have e1 : ℓ (s * Complex.I) = fun i => ((s * (z0 i).re + (z0 i).im : ℝ) : ℂ) * Complex.I := by
        funext i; simp only [ℓ]; push_cast; ring
      have h2 : StrictMono fun i => s * (z0 i).re + (z0 i).im := fun i j hij => by
        have := hℓt _ hsV hij
        simpa [him] using this
      rw [e1]
      have h3 := ((hs _ h2).tendsto X0).comp hX
      have h4 := h3.sub_const (f (fun i => ((s * (z0 i).re + (z0 i).im : ℝ) : ℂ) * Complex.I) X0)
      rw [sub_self] at h4
      exact h4) h1V
  have e2 : ℓ 1 = z0 := by funext i; simp only [ℓ, one_mul]; exact Complex.re_add_im _
  rw [e2] at key
  have := key.add_const (f z0 X0)
  simp only [sub_add_cancel, zero_add] at this
  exact this

/-- Then the continuation is continuous in all variables. -/
lemma joint {f : (Fin n → ℂ) → S → ℂ} (ha : ∀ X, DifferentiableOn ℂ (fun z => f z X) (Hierarchy.orderedTube n)) (hg : Gr f)
    (hs : ∀ z ∈ Hierarchy.orderedTube n, Continuous fun X => f z X) :
    ContinuousOn (fun p : (Fin n → ℂ) × S => f p.1 p.2) (Hierarchy.orderedTube n ×ˢ univ) := by
  rintro ⟨z0, X0⟩ ⟨hz, _⟩
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨δ, hδ, hgap⟩ := gap_of (t := fun i => (z0 i).im) hz
  let r := δ / 4
  have hr : 0 < r := by have := hδ.1; positivity
  have hgp : ∀ z ∈ ball z0 r, ∀ i j, i < j → δ / 2 ≤ (z j).im - (z i).im := fun z hz i j hij => by
    have h1 : ∀ k, |(z k).im - (z0 k).im| ≤ r := fun k => by
      rw [← Complex.sub_im]
      refine (Complex.abs_im_le_norm _).trans ((norm_le_pi_norm (z - z0) k).trans ?_)
      rw [mem_ball, dist_eq_norm] at hz; exact hz.le
    have h2 := abs_le.1 (h1 i)
    have h3 := abs_le.1 (h1 j)
    have h4 := hgap i j hij
    simp only [r] at h2 h3
    linarith [h2.2, h3.1]
  have hδ2 : δ / 2 ∈ Ioc (0 : ℝ) 1 := ⟨half_pos hδ.1, by linarith [hδ.1, hδ.2]⟩
  have hsub : ball z0 r ⊆ Hierarchy.orderedTube n := fun z hz i j hij => by
    have h1 := hgp z hz i j hij
    change (z i).im < (z j).im
    linarith [hδ2.1]
  obtain ⟨M, hM0, hM⟩ := hg.bd hδ2 (max (‖z0‖ + r) (‖X0‖ + 1))
  have hb : ∀ z ∈ ball z0 r, ∀ X ∈ ball X0 1, ‖f z X‖ ≤ M := fun z hz X hX => by
    refine hM z (hgp z hz) (le_trans ?_ (le_max_left _ _)) X (le_trans ?_ (le_max_right _ _))
    · rw [mem_ball, dist_eq_norm] at hz
      linarith [norm_le_norm_add_norm_sub' z z0]
    · rw [mem_ball, dist_eq_norm] at hX
      linarith [norm_le_norm_add_norm_sub' X X0]
  have hL : ∀ z ∈ ball z0 r, ∀ X ∈ ball X0 1, dist (f z X) (f z0 X) ≤ 2 * M / r * dist z z0 := fun z hz X hX =>
    Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := fun z => f z X) ((ha X).mono hsub) (fun y hy => by
      rw [mem_closedBall, dist_eq_norm]
      linarith [norm_sub_le (f y X) (f z0 X), hb y hy X hX, hb z0 (mem_ball_self hr) X hX]) hz
  have h5 : Tendsto (fun p : (Fin n → ℂ) × S => 2 * M / r * dist p.1 z0 + dist (f z0 p.2) (f z0 X0)) (𝓝 (z0, X0)) (𝓝 0) := by
    have h6 : Continuous fun p : (Fin n → ℂ) × S => 2 * M / r * dist p.1 z0 + dist (f z0 p.2) (f z0 X0) :=
      (continuous_const.mul (continuous_fst.dist continuous_const)).add (((hs z0 hz).comp continuous_snd).dist continuous_const)
    have := h6.tendsto (z0, X0)
    simpa using this
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h5)
  filter_upwards [prod_mem_nhds (ball_mem_nhds z0 hr) (ball_mem_nhds X0 one_pos)] with p hp
  exact (dist_triangle _ (f z0 p.2) _).trans (add_le_add_left (hL p.1 hp.1 p.2 hp.2) _)

end Vitali

section HolInt
variable {n : ℕ}

/-- A dominated integral of holomorphic functions is holomorphic. -/
lemma int_hol {α : Type*} [MeasurableSpace α] {μ : Measure α} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {D : (Fin n → ℂ) → α → ℂ} (hD : ∀ a, DifferentiableOn ℂ (fun z => D z a) U)
    (hm : ∀ z ∈ U, AEStronglyMeasurable (D z) μ)
    (hb : ∀ z0 ∈ U, ∃ r > 0, ∃ g : α → ℝ, Integrable g μ ∧ ∀ z ∈ ball z0 r, ∀ a, ‖D z a‖ ≤ g a) :
    DifferentiableOn ℂ (fun z => ∫ a, D z a ∂μ) U := by
  intro z0 hz0
  obtain ⟨r1, hr1, g, hg, hb1⟩ := hb z0 hz0
  obtain ⟨r2, hr2, hU2⟩ := Metric.isOpen_iff.1 hU z0 hz0
  let r := min r1 r2 / 2
  have hr : 0 < r := half_pos (lt_min hr1 hr2)
  have hs : ∀ z ∈ ball z0 r, ball z r ⊆ ball z0 (min r1 r2) := fun z hz => by
    refine ball_subset_ball' ?_
    have : dist z z0 < r := hz
    have h2 : r + r = min r1 r2 := add_halves _
    linarith
  have hs1 : ∀ z ∈ ball z0 r, ball z r ⊆ ball z0 r1 := fun z hz => (hs z hz).trans (ball_subset_ball (min_le_left _ _))
  have hs2 : ∀ z ∈ ball z0 r, ball z r ⊆ U := fun z hz => ((hs z hz).trans (ball_subset_ball (min_le_right _ _))).trans hU2
  have hsU : ∀ z ∈ ball z0 r, z ∈ U := fun z hz => hs2 z hz (mem_ball_self hr)
  have hF : ∀ a, ∀ z ∈ U, HasFDerivAt (fun z => D z a) (fderiv ℂ (fun z => D z a) z) z := fun a z hz =>
    ((hD a).differentiableAt (hU.mem_nhds hz)).hasFDerivAt
  have hdir : ∀ v : Fin n → ℂ, AEStronglyMeasurable (fun a => fderiv ℂ (fun z => D z a) z0 v) μ := fun v => by
    have hv : Tendsto (fun k : ℕ => ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩
      · have := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        rw [Complex.ofReal_zero] at this
        exact this
      · have : (1 / ((k : ℝ) + 1) : ℝ) ≠ 0 := by positivity
        exact Complex.ofReal_ne_zero.2 this
    have hin : ∀ᶠ k : ℕ in atTop, z0 + ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) • v ∈ U := by
      have : Continuous fun c : ℂ => z0 + c • v := by fun_prop
      have h1 := this.tendsto 0
      rw [zero_smul, add_zero] at h1
      exact (h1.comp (hv.mono_right nhdsWithin_le_nhds)).eventually (hU.mem_nhds hz0)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hin
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun (k : ℕ) a => (((1 / (((k + N : ℕ) : ℝ) + 1) : ℝ) : ℂ))⁻¹ •
      (D (z0 + ((1 / (((k + N : ℕ) : ℝ) + 1) : ℝ) : ℂ) • v) a - D z0 a)) (fun k => ?_) (Eventually.of_forall fun a => ?_)
    · exact ((hm _ (hN (k + N) (Nat.le_add_left _ _))).sub (hm z0 hz0)).const_smul ((((1 / (((k + N : ℕ) : ℝ) + 1) : ℝ) : ℂ))⁻¹)
    · have h1 := (hF a z0 hz0).hasLineDerivAt v
      have h2 := (hasDerivAt_iff_tendsto_slope_zero.1 h1).comp (hv.comp (tendsto_add_atTop_nat N))
      simpa [Function.comp_def] using h2
  have hmF : AEStronglyMeasurable (fun a => fderiv ℂ (fun z => D z a) z0) μ := by
    have e : (fun a => fderiv ℂ (fun z => D z a) z0) = fun a => ∑ i,
        (fderiv ℂ (fun z => D z a) z0 (Pi.single i 1)) • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i) := by
      funext a
      ext v
      rw [_root_.sum_apply]
      conv_lhs => rw [pi_eq_sum_univ' v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      change _ = _ * v i
      rw [smul_eq_mul, mul_comm]
    rw [e]
    exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hdir _).smul_const _
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ) (μ := μ) (F := D) (F' := fun z a => fderiv ℂ (fun z => D z a) z)
    (x₀ := z0) (bound := fun a => 2 * g a / r) (s := ball z0 r) (ball_mem_nhds z0 hr)
    (by filter_upwards [ball_mem_nhds z0 hr] with z hz using hm z (hsU z hz))
    (hg.mono' (hm z0 hz0) (Eventually.of_forall fun a => hb1 z0 (mem_ball_self hr1) a)) hmF
    (Eventually.of_forall fun a z hz => Complex.norm_fderiv_le_div_of_mapsTo_ball ((hD a).mono (hs2 z hz)) (fun y hy => by
      rw [mem_closedBall, dist_eq_norm]
      linarith [norm_sub_le (D y a) (D z a), hb1 y (hs1 z hz hy) a, hb1 z (hs1 z hz (mem_ball_self hr)) a]) hr)
    ((hg.const_mul 2).div_const r) (Eventually.of_forall fun a z hz => hF a z (hsU z hz))
  exact key.differentiableAt.differentiableWithinAt

/-- A holomorphic function of several variables is smooth. -/
lemma hol_smooth {U : Set (Fin n → ℂ)} (hU : IsOpen U) : ∀ (N : ℕ) {f : (Fin n → ℂ) → ℂ}, DifferentiableOn ℂ f U → ContDiffOn ℂ N f U := by
  have key : ∀ {f : (Fin n → ℂ) → ℂ}, DifferentiableOn ℂ f U → ∀ v, DifferentiableOn ℂ (fun z => fderiv ℂ f z v) U := by
    intro f hf v z0 hz0
    obtain ⟨R, hR, hb⟩ := Metric.isOpen_iff.1 hU z0 hz0
    have hv := norm_nonneg v
    let ρ := R / (4 * (1 + ‖v‖))
    have hρ : 0 < ρ := div_pos hR (by positivity)
    have hρv : ρ * ‖v‖ ≤ R / 4 := by
      have h4 : ρ * (4 * (1 + ‖v‖)) = R := div_mul_cancel₀ _ (by positivity)
      nlinarith
    have hin : ∀ z ∈ ball z0 (R / 4), ∀ ζ : ℂ, ‖ζ‖ ≤ ρ → z + ζ • v ∈ ball z0 (R / 2) := fun z hz ζ hζ => by
      rw [mem_ball, dist_eq_norm] at hz ⊢
      have h1 : ‖ζ • v‖ ≤ R / 4 := by rw [norm_smul]; exact (mul_le_mul_of_nonneg_right hζ hv).trans hρv
      calc _ = ‖(z - z0) + ζ • v‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
        _ < _ := by linarith
    have hb2 : ball z0 (R / 2) ⊆ U := (ball_subset_ball (by linarith)).trans hb
    have hcomp : IsCompact (closedBall z0 (R / 2)) := isCompact_closedBall _ _
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn (hf.continuousOn.mono ((closedBall_subset_ball (by linarith)).trans hb))
    have h1 : DifferentiableOn ℂ (fun z => ∫ θ in (0 : ℝ)..2 * Real.pi, deriv (circleMap 0 ρ) θ • ((circleMap 0 ρ θ - 0) ^ 2)⁻¹ • f (z + circleMap 0 ρ θ • v)) (ball z0 (R / 4)) := by
      simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
      have hcm : ∀ θ, ‖circleMap 0 ρ θ‖ = ρ := fun θ => by simp [circleMap, abs_of_pos hρ]
      refine int_hol isOpen_ball (fun θ => ?_) (fun z hz => ?_) (fun z1 hz1 => ?_)
      · exact ((hf.comp (by fun_prop) fun z hz => hb2 (hin z hz _ (hcm θ).le)).const_smul (((circleMap 0 ρ θ - 0) ^ 2)⁻¹ : ℂ)).const_smul (deriv (circleMap 0 ρ) θ)
      · refine Continuous.aestronglyMeasurable ?_
        have c1 : Continuous fun θ => f (z + circleMap 0 ρ θ • v) := by
          rw [← continuousOn_univ]
          exact hf.continuousOn.comp (by fun_prop) fun θ _ => hb2 (hin z hz _ (hcm θ).le)
        have c2 : Continuous fun θ => ((circleMap 0 ρ θ - 0) ^ 2)⁻¹ := by
          refine Continuous.inv₀ (by fun_prop) fun θ => ?_
          rw [sub_zero]
          exact pow_ne_zero _ (norm_pos_iff.1 (by rw [hcm]; exact hρ))
        have c3 : Continuous fun θ => deriv (circleMap 0 ρ) θ := by simp only [deriv_circleMap]; fun_prop
        exact c3.smul (c2.smul c1)
      · obtain ⟨r, hr, hr2⟩ := Metric.isOpen_iff.1 isOpen_ball z1 hz1
        refine ⟨r, hr, fun _ => ρ * ((ρ ^ 2)⁻¹ * M), integrable_const _, fun z hz θ => ?_⟩
        rw [norm_smul, norm_smul, sub_zero, norm_inv, norm_pow, hcm, deriv_circleMap, norm_mul, hcm, Complex.norm_I, mul_one]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM _ ?_) (by positivity)) hρ.le
        exact ball_subset_closedBall (hin z (hr2 hz) _ (hcm θ).le)
    have h2 : ∀ z ∈ ball z0 (R / 4), fderiv ℂ f z v = (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∫ θ in (0 : ℝ)..2 * Real.pi, deriv (circleMap 0 ρ) θ • ((circleMap 0 ρ θ - 0) ^ 2)⁻¹ • f (z + circleMap 0 ρ θ • v) := fun z hz => by
      have hO : IsOpen {ζ : ℂ | z + ζ • v ∈ ball z0 (R / 2)} := isOpen_ball.preimage (by fun_prop)
      have h3 : DifferentiableOn ℂ (fun ζ : ℂ => f (z + ζ • v)) {ζ : ℂ | z + ζ • v ∈ ball z0 (R / 2)} :=
        hf.comp (by fun_prop) fun ζ hζ => hb2 hζ
      have h4 := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable hO
        (c := 0) (R := ρ) (w₀ := 0) (fun ζ hζ => hin z hz ζ (by simpa using hζ)) h3 (mem_ball_self hρ)
      have h5 : HasDerivAt (fun ζ : ℂ => f (z + ζ • v)) (fderiv ℂ f z v) 0 :=
        ((hf.differentiableAt (hU.mem_nhds (hb2 (by simpa using hin z hz 0 (by simpa using hρ.le))))).hasFDerivAt.hasLineDerivAt v)
      rw [← h5.deriv, ← h4]
      rfl
    exact ((h1.const_smul (2 * Real.pi * Complex.I : ℂ)⁻¹).congr h2).differentiableAt (ball_mem_nhds z0 (by linarith)) |>.differentiableWithinAt
  intro N
  induction N with
  | zero => intro f hf; exact contDiffOn_zero.2 hf.continuousOn
  | succ N ih =>
    intro f hf
    rw [show ((N + 1 : ℕ) : WithTop ℕ∞) = (N : WithTop ℕ∞) + 1 by norm_cast, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨hf, by simp, contDiffOn_clm_apply.2 fun v => ih (key hf v)⟩

lemma hol_real {U : Set (Fin n → ℂ)} (hU : IsOpen U) {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f U) : ContDiffOn ℝ ∞ f U :=
  contDiffOn_infty.2 fun N => (hol_smooth hU N hf).restrict_scalars ℝ

end HolInt

section Uniq
variable {n : ℕ}

/-- Continuous functions are determined by products of tests. -/
lemma prod_dense {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [SecondCountableTopology V]
    [MeasureSpace V] [BorelSpace V] [(volume : Measure V).IsAddHaarMeasure] {R : (Fin n → V) → ℂ} (hR : Continuous R)
    (h : ∀ g : Fin n → V → ℂ, (∀ i, ContDiff ℝ ∞ (g i) ∧ HasCompactSupport (g i)) → ∫ x, R x * ∏ i, g i (x i) = 0) (x : Fin n → V) :
    R x = 0 := by
  by_contra hx
  let u : (Fin n → V) → ℝ := fun y => ((R x)⁻¹ * R y).re
  have hu : Continuous u := Complex.continuous_re.comp (continuous_const.mul hR)
  have hux : u x = 1 := by simp only [u, inv_mul_cancel₀ hx, Complex.one_re]
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (isOpen_lt continuous_const hu : IsOpen {y | (1 / 2 : ℝ) < u y}) x (by
    change (1 / 2 : ℝ) < u x; rw [hux]; norm_num)
  let b : ∀ i, ContDiffBump (x i) := fun i => ⟨δ / 3, δ / 2, by positivity, by linarith⟩
  let p : (Fin n → V) → ℝ := fun y => ∏ i, b i (y i)
  have hp : Continuous p := continuous_finsetProd _ fun i _ => (b i).continuous.comp (continuous_apply i)
  have hp0 : ∀ y, 0 ≤ p y := fun y => Finset.prod_nonneg fun i _ => (b i).nonneg
  have hsupp : ∀ y, p y ≠ 0 → y ∈ closedBall x (δ / 2) := fun y hy => by
    rw [mem_closedBall, dist_pi_le_iff (by positivity)]
    intro i
    have h1 : b i (y i) ≠ 0 := fun h0 => hy (Finset.prod_eq_zero (Finset.mem_univ i) h0)
    have h2 : y i ∈ Function.support (b i) := h1
    rw [(b i).support_eq] at h2
    exact (le_of_lt h2)
  have hpc : HasCompactSupport p := HasCompactSupport.intro (isCompact_closedBall x (δ / 2)) fun y hy => by
    by_contra h0; exact hy (hsupp y h0)
  have hpx : p x ≠ 0 := by
    have : p x = 1 := Finset.prod_eq_one fun i _ => (b i).one_of_mem_closedBall (mem_closedBall_self (b i).rIn_pos.le)
    rw [this]; exact one_ne_zero
  have hpos : 0 < ∫ y, p y := hp.integral_pos_of_hasCompactSupport_nonneg_nonzero hpc hp0 hpx
  have h1 := h (fun i v => ((b i v : ℝ) : ℂ)) fun i => ⟨Complex.ofRealCLM.contDiff.comp (b i).contDiff,
    (b i).hasCompactSupport.comp_left Complex.ofReal_zero⟩
  have hint : Integrable fun y => (R x)⁻¹ * (R y * ∏ i, ((b i (y i) : ℝ) : ℂ)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact continuous_const.mul (hR.mul (continuous_finsetProd _ fun i _ => Complex.continuous_ofReal.comp ((b i).continuous.comp (continuous_apply i))))
    · refine HasCompactSupport.intro (isCompact_closedBall x (δ / 2)) fun y hy => ?_
      have : p y = 0 := by by_contra h0; exact hy (hsupp y h0)
      rw [← Complex.ofReal_prod]
      change _ * (_ * ((p y : ℝ) : ℂ)) = 0
      rw [this]; simp
  have h2 : ∫ y, u y * p y = 0 := by
    have h3 := Complex.reCLM.integral_comp_comm hint
    rw [integral_const_mul, h1, mul_zero, map_zero] at h3
    rw [← h3]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change u y * p y = ((R x)⁻¹ * (R y * ∏ i, ((b i (y i) : ℝ) : ℂ))).re
    rw [← Complex.ofReal_prod, ← mul_assoc, Complex.re_mul_ofReal]
  have h4 : ∫ y, (1 / 2) * p y ≤ ∫ y, u y * p y := by
    refine integral_mono ((hp.integrable_of_hasCompactSupport hpc).const_mul _)
      ((hu.mul hp).integrable_of_hasCompactSupport hpc.mul_left) fun y => ?_
    by_cases hy : p y = 0
    · simp [hy]
    · refine mul_le_mul_of_nonneg_right (le_of_lt ?_) (hp0 y)
      exact hb (closedBall_subset_ball (by linarith) (hsupp y hy))
  rw [integral_const_mul, h2] at h4
  linarith

section Zero
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {tl : E →L[ℝ] (Fin n → ℂ) × S} {Tv : Fin n → E}
variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- A tempered continuation with boundary values zero vanishes. -/
lemma zero_in (hG : Geo tl Tv) {A : (Fin n → ℂ) × S → ℂ} (hA : Ok A) (Q : Set (E → ℂ)) (hQ : ∀ f ∈ Q, Tst f)
    (hQs : ∀ f ∈ Q, ∀ y, (fun x => f (x - y)) ∈ Q)
    (hQd : ∀ R : E → ℂ, Continuous R → (∀ f ∈ Q, ∫ x, R x * f x = 0) → ∀ x, R x = 0)
    (hinv : ∀ f ∈ Q, ∀ h : Fin n → ℝ, StrictMono h → Tendsto (fun r : ℝ =>
      Sm tl A ((r * Complex.I) • fun i => (h i : ℂ)) (cst f) 0) (𝓝[>] 0) (𝓝 0))
    {h : Fin n → ℝ} (hh : StrictMono h) (x : E) : A (tl x + tm (ih h)) = 0 := by
  have hm := ih_mem hh
  refine hQd (fun x => A (tl x + tm (ih h))) (gcont hG hA hm) (fun f hf => ?_) x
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
  let q : ℂ → ℂ := fun w => Sm tl A (w • κ) (cst f) 0
  have hU : ∀ w : ℂ, 0 < w.im → w • κ ∈ Hierarchy.orderedTube n := fun w hw i j hij => by
    change (w * (h' i : ℂ)).im < (w * (h' j : ℂ)).im
    rw [Complex.im_mul_ofReal, Complex.im_mul_ofReal]
    exact mul_lt_mul_of_pos_left (hh' hij) hw
  have hq : DifferentiableOn ℂ q {w | 0 < w.im} := fun w hw => by
    refine DifferentiableAt.differentiableWithinAt ?_
    have := Sm_deriv hG hA hfT.cls (p := 0) (by constructor <;> norm_num) 0 κ (w := w) (by rw [zero_add]; exact hU w hw)
    simp only [zero_add] at this
    exact this.differentiableAt
  have h0 : ∀ w : ℂ, w.im = 0 → ‖w + Complex.I‖ ≤ 1 + 2 * (1 / 10) → Tendsto q (𝓝[{w | 0 < w.im}] w) (𝓝 0) := by
    intro w hw _
    obtain ⟨s, rfl⟩ : ∃ s : ℝ, w = s := ⟨w.re, Complex.ext rfl hw⟩
    obtain ⟨m1, T1⟩ := edgeT hG hA hfT.cls hh' s hw
    have hv : Tendsto (fun r : ℝ => (s : ℂ) + r * Complex.I) (𝓝[>] 0) (𝓝[{w | 0 < w.im}] (s : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun r : ℝ => (s : ℂ) + r * Complex.I := by fun_prop
        have h1 := this.tendsto 0
        simp only [Complex.ofReal_zero, zero_mul, add_zero] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        have : 0 < r := hr
        simpa using this
    have T2 := hinv (fun x => f (x - s • H)) (hQs f hf _) h' hh'
    have T3 := T1.comp hv
    have T4 : Tendsto (q ∘ fun r : ℝ => (s : ℂ) + r * Complex.I) (𝓝[>] 0) (𝓝 0) := by
      refine T2.congr fun r => ?_
      have e2 : ((s : ℂ) + r * Complex.I) • κ = (r * Complex.I) • κ + (s : ℂ) • κ := by rw [add_smul, add_comm]
      change _ = Sm tl A (((s : ℂ) + r * Complex.I) • κ) (cst f) 0
      rw [e2, Sm_shift _ κ H hH s]
    have T5 : Tendsto q (𝓝[{w | 0 < w.im}] (s : ℂ)) (𝓝 m1) := T1
    rw [tendsto_nhds_unique T3 T4] at T5
    exact T5
  have h1 := zero_above (g := q) (δ := 1 / 10) (by norm_num) (U := {w | 0 < w.im}) (fun w hw _ => hw) hq
    (isOpen_lt continuous_const Complex.continuous_im) h0
  have h2 : (((1 / 10 : ℝ) : ℂ) * Complex.I) • κ = ih h := funext fun i => by
    simp only [κ, h', ih, Pi.smul_apply, smul_eq_mul]; push_cast; ring
  simp only [q, h2] at h1
  exact h1

end Zero

/-- Real times. -/
def tr (n : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℂ) × (Fin 0 → ℝ) :=
  lc { toFun := fun t => (fun i => (t i : ℂ), 0)
       map_add' := fun a b => Prod.ext (funext fun i => Complex.ofReal_add _ _) (add_zero _).symm
       map_smul' := fun c a => Prod.ext (funext fun i => by simp) (smul_zero _).symm }

lemma tr_apply (t : Fin n → ℝ) : tr n t = (fun i => (t i : ℂ), 0) := rfl

lemma tr_geo : Geo (tr n) (fun i => Pi.single i (1 : ℝ)) := by
  classical
  refine ⟨fun x i => Complex.ofReal_im _, fun i => Prod.ext (funext fun j => ?_) rfl⟩
  change (((Pi.single i (1 : ℝ) : Fin n → ℝ) j : ℝ) : ℂ) = (Pi.single i (1 : ℂ) : Fin n → ℂ) j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- Times and positions of a configuration. -/
def txl (n : ℕ) : Points n →ₗ[ℝ] (Fin n → ℝ) × (Fin n → Space) where
  toFun x := (fun i => YangMills.time (x.ofLp i), fun i => YangMills.spatial (x.ofLp i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma txl_bij (n : ℕ) : Function.Bijective (txl n) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 : ∀ i, x.ofLp i = 0 := fun i => by
      have h2 : YangMills.time (x.ofLp i) = 0 := congrFun (congrArg Prod.fst hx) i
      have h3 : YangMills.spatial (x.ofLp i) = 0 := congrFun (congrArg Prod.snd hx) i
      have h4 := st_norm (x.ofLp i)
      rw [h2, h3, norm_zero] at h4
      exact norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 (by rw [h4]; norm_num))
    ext i : 1
    exact h1 i
  · intro p
    refine ⟨WithLp.toLp 2 fun i => p.1 i • e0 + sv (p.2 i), Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
    · change YangMills.time (p.1 i • e0 + sv (p.2 i)) = _
      rw [← tc_apply, map_add, map_smul, tc_apply, tc_apply]
      change p.1 i * e0 timeAxis + sv (p.2 i) timeAxis = _
      rw [e0_time, sv_time, mul_one, add_zero]
    · ext a
      change p.1 i * e0 a.castSucc + sv (p.2 i) a.castSucc = _
      rw [e0_space, sv_space, mul_zero, zero_add]

/-- A bijective linear map, as a change of variables. -/
def bijE {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (f : A →ₗ[ℝ] B) (h : Function.Bijective f) : A ≃L[ℝ] B := (LinearEquiv.ofBijective f h).toContinuousLinearEquiv

/-- Times and positions, as a change of variables. -/
def tx (n : ℕ) : Points n ≃L[ℝ] (Fin n → ℝ) × (Fin n → Space) :=
  bijE (txl n) (txl_bij n)

/-- A linear change of variables multiplies integrals by a constant. -/
lemma cov {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [MeasureSpace A] [BorelSpace A] [FiniteDimensional ℝ A]
    [(volume : Measure A).IsAddHaarMeasure] [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasureSpace B] [BorelSpace B]
    [FiniteDimensional ℝ B] [SecondCountableTopology B] (h : (volume : Measure B).IsAddHaarMeasure) (e : A ≃L[ℝ] B) :
    ∃ c : ℝ, ∀ F : B → ℂ, ∫ p, F p = c • ∫ x, F (e x) := by
  have h1 : (Measure.map e (volume : Measure A)).IsAddHaarMeasure := e.isAddHaarMeasure_map _
  refine ⟨(Measure.addHaarScalarFactor (volume : Measure B) (Measure.map e (volume : Measure A)) : ℝ), fun F => ?_⟩
  conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul (volume : Measure B) (Measure.map e (volume : Measure A))]
  rw [integral_smul_nnreal_measure]
  congr 1
  exact e.toHomeomorph.measurableEmbedding.integral_map F

lemma tx_int (n : ℕ) : ∃ c : ℝ, ∀ F : (Fin n → ℝ) × (Fin n → Space) → ℂ, ∫ p, F p = c • ∫ x : Points n, F (tx n x) :=
  cov (by
    have h1 : (volume : Measure (Fin n → ℝ)).IsAddHaarMeasure := by rw [volume_pi]; infer_instance
    have h2 : (volume : Measure (Fin n → Space)).IsAddHaarMeasure := by rw [volume_pi]; infer_instance
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _) (tx n)

/-- A product of a test in the time and one in the position. -/
lemma tprod {α : ℝ → ℂ} {β : Space → ℂ} (h1 : ContDiff ℝ ∞ α) (h2 : HasCompactSupport α) (h3 : ContDiff ℝ ∞ β)
    (h4 : HasCompactSupport β) : ∃ g : YangMills.TestFunction, HasCompactSupport (g : Spacetime → ℂ) ∧ ∀ y, g y = α (time y) * β (spatial y) := by
  obtain ⟨a, ha⟩ := h2.isBounded.subset_closedBall 0
  obtain ⟨b, hb⟩ := h4.isBounded.subset_closedBall 0
  have ht : ContDiff ℝ ∞ (time : Spacetime → ℝ) := by unfold time; fun_prop
  have hs : ContDiff ℝ ∞ (spatial : Spacetime → Space) := by
    unfold spatial
    exact (PiLp.contDiff_toLp).comp (contDiff_pi.2 fun i => by fun_prop)
  have hc : HasCompactSupport fun y : Spacetime => α (time y) * β (spatial y) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Spacetime) (|a| + |b|)) fun y hy => ?_
    by_contra h0
    refine hy ?_
    have e1 := ha (subset_tsupport _ (show time y ∈ Function.support α from left_ne_zero_of_mul h0))
    have e2 := hb (subset_tsupport _ (show spatial y ∈ Function.support β from right_ne_zero_of_mul h0))
    rw [mem_closedBall_zero_iff] at e1 e2 ⊢
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [st_norm]
    have e3 : time y ^ 2 ≤ |a| ^ 2 := sq_le_sq.2 (by rw [abs_abs]; exact e1.trans (le_abs_self a))
    have e4 : ‖spatial y‖ ^ 2 ≤ |b| ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (e2.trans (le_abs_self b)) 2
    nlinarith [abs_nonneg a, abs_nonneg b]
  exact ⟨hc.toSchwartzMap ((h1.comp ht).mul (h3.comp hs)), hc, fun y => rfl⟩

lemma near_gap {z0 : Fin n → ℂ} (hz : z0 ∈ Hierarchy.orderedTube n) : ∃ r > 0, ∃ δ ∈ Ioc (0 : ℝ) 1,
    ∀ z ∈ ball z0 r, ∀ i j, i < j → δ ≤ (z j).im - (z i).im := by
  obtain ⟨δ, hδ, hgap⟩ := gap_of (t := fun i => (z0 i).im) hz
  refine ⟨δ / 4, by have := hδ.1; positivity, δ / 2, ⟨half_pos hδ.1, by linarith [hδ.1, hδ.2]⟩, fun z hz i j hij => ?_⟩
  have h1 : ∀ k, |(z k).im - (z0 k).im| ≤ δ / 4 := fun k => by
    rw [← Complex.sub_im]
    refine (Complex.abs_im_le_norm _).trans ((norm_le_pi_norm (z - z0) k).trans ?_)
    rw [mem_ball, dist_eq_norm] at hz; exact hz.le
  have h2 := abs_le.1 (h1 i)
  have h3 := abs_le.1 (h1 j)
  have h4 := hgap i j hij
  linarith [h2.2, h3.1]

/-- **A tempered continuation is determined by its boundary values.** -/
theorem uniq {D : (Fin n → ℂ) → (Fin n → Space) → ℂ}
    (hc : ContinuousOn (fun p : (Fin n → ℂ) × (Fin n → Space) => D p.1 p.2) (Hierarchy.orderedTube n ×ˢ univ))
    (ha : ∀ X, DifferentiableOn ℂ (fun z => D z X) (Hierarchy.orderedTube n)) (hg : Gr D)
    (hb : ∀ height : Fin n → ℝ, StrictMono height → ∀ tests : Fin n → YangMills.TestFunction, (∀ i, HasCompactSupport (tests i : Spacetime → ℂ)) →
      Tendsto (fun r => ∫ x : Points n, D (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) *
        Hierarchy.tensorTest tests x) (𝓝[>] 0) (𝓝 0))
    {z : Fin n → ℂ} (hz : z ∈ Hierarchy.orderedTube n) (X : Fin n → Space) : D z X = 0 := by
  have hcX : ∀ z ∈ Hierarchy.orderedTube n, Continuous fun X => D z X := fun z hz => by
    rw [← continuousOn_univ]
    exact hc.comp (f := fun X => (z, X)) (by fun_prop) fun X _ => ⟨hz, mem_univ _⟩
  refine prod_dense (hcX z hz) (fun β hβ => ?_) X
  let P : (Fin n → Space) → ℂ := fun X => ∏ i, β i (X i)
  have hP : Continuous P := continuous_finsetProd _ fun i _ => (hβ i).1.continuous.comp (continuous_apply i)
  have hbd : ∀ i, ∃ R : ℝ, ∀ v, β i v ≠ 0 → ‖v‖ ≤ R := fun i => by
    obtain ⟨R, hR⟩ := (hβ i).2.isBounded.subset_closedBall 0
    exact ⟨R, fun v hv => by simpa using hR (subset_tsupport _ hv)⟩
  choose R hR using hbd
  let R0 := ∑ i, |R i|
  have hR0 : 0 ≤ R0 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hPs : ∀ X, P X ≠ 0 → ‖X‖ ≤ R0 := fun X hX => (pi_norm_le_iff_of_nonneg hR0).2 fun i =>
    ((hR i _ fun h0 => hX (Finset.prod_eq_zero (Finset.mem_univ i) h0)).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |R i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have hPc : HasCompactSupport P := HasCompactSupport.intro (isCompact_closedBall 0 R0) fun X hX => by
    by_contra h0; exact hX (by simpa using hPs X h0)
  have hPi : Integrable P := hP.integrable_of_hasCompactSupport hPc
  let B : (Fin n → ℂ) → ℂ := fun z => ∫ X, D z X * P X
  have hB : DifferentiableOn ℂ B (Hierarchy.orderedTube n) := by
    refine int_hol (tubeO n) (fun X => (ha X).mul_const _) (fun z hz => ((hcX z hz).mul hP).aestronglyMeasurable) fun z0 hz0 => ?_
    obtain ⟨r, hr, δ, hδ, h1⟩ := near_gap hz0
    obtain ⟨M, hM0, hM⟩ := hg.bd hδ (max (‖z0‖ + r) R0)
    refine ⟨r, hr, fun X => M * ‖P X‖, hPi.norm.const_mul M, fun z hz X => ?_⟩
    rw [norm_mul]
    by_cases h0 : P X = 0
    · simp [h0]
    · refine mul_le_mul_of_nonneg_right (hM z (h1 z hz) (le_trans ?_ (le_max_left _ _)) X ((hPs X h0).trans (le_max_right _ _))) (norm_nonneg _)
      rw [mem_ball, dist_eq_norm] at hz
      linarith [norm_le_norm_add_norm_sub' z z0]
  have hOk : Ok (fun q : (Fin n → ℂ) × (Fin 0 → ℝ) => B q.1) := by
    refine ⟨(hol_real (tubeO n) hB).comp contDiff_fst.contDiffOn fun q hq => hq.1, fun _ => hB, ?_⟩
    obtain ⟨C, K, h⟩ := hg
    refine ⟨|C| * (1 + R0) ^ K * ∫ X, ‖P X‖, K, fun z δ hδ hz Y => ?_⟩
    have h2 : (0 : ℝ) ≤ (1 + ‖z‖) / δ := div_nonneg (by positivity) hδ.1.le
    have h1 : ∀ X, ‖D z X * P X‖ ≤ |C| * ((1 + R0) * ((1 + ‖z‖) / δ)) ^ K * ‖P X‖ := fun X => by
      rw [norm_mul]
      by_cases h0 : P X = 0
      · simp [h0]
      · refine mul_le_mul_of_nonneg_right ((h z δ hδ hz X).trans ?_) (norm_nonneg _)
        have h4 : (0 : ℝ) ≤ (1 + ‖z‖ + ‖X‖) / δ := div_nonneg (by positivity) hδ.1.le
        refine mul_le_mul (le_abs_self C) (pow_le_pow_left₀ h4 ?_ K) (pow_nonneg h4 _) (abs_nonneg _)
        rw [← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ hδ.1.le
        nlinarith [hPs X h0, norm_nonneg z, norm_nonneg X]
    refine (norm_integral_le_of_norm_le (hPi.norm.const_mul _) (Eventually.of_forall h1)).trans ?_
    rw [integral_const_mul]
    have h5 : (0 : ℝ) ≤ ∫ X, ‖P X‖ := integral_nonneg fun _ => norm_nonneg _
    have h6 : ((1 + ‖z‖) / δ) ^ K ≤ ((1 + ‖z‖ + ‖Y‖) / δ) ^ K :=
      pow_le_pow_left₀ h2 (div_le_div_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) hδ.1.le) K
    calc _ = |C| * (1 + R0) ^ K * (∫ X, ‖P X‖) * ((1 + ‖z‖) / δ) ^ K := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)
  obtain ⟨c, hcint⟩ := tx_int n
  let Q : Set ((Fin n → ℝ) → ℂ) := {f | ∃ α : Fin n → ℝ → ℂ, (∀ i, ContDiff ℝ ∞ (α i) ∧ HasCompactSupport (α i)) ∧ f = fun t => ∏ i, α i (t i)}
  have hQ : ∀ f ∈ Q, Tst f := by
    rintro f ⟨α, hα, rfl⟩
    refine ⟨contDiff_prod fun i _ => (hα i).1.comp (contDiff_apply ℝ ℝ i), ?_⟩
    have hbd : ∀ i, ∃ R : ℝ, ∀ v, α i v ≠ 0 → ‖v‖ ≤ R := fun i => by
      obtain ⟨R, hR⟩ := (hα i).2.isBounded.subset_closedBall 0
      exact ⟨R, fun v hv => by simpa using hR (subset_tsupport _ hv)⟩
    choose R' hR' using hbd
    refine HasCompactSupport.intro (isCompact_closedBall 0 (∑ i, |R' i|)) fun t ht => ?_
    by_contra h0
    refine ht ?_
    rw [mem_closedBall_zero_iff]
    exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 fun i =>
      ((hR' i _ fun h1 => h0 (Finset.prod_eq_zero (Finset.mem_univ i) h1)).trans (le_abs_self _)).trans
        (Finset.single_le_sum (f := fun i => |R' i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have key := zero_in (tr_geo (n := n)) hOk Q hQ (by
      rintro f ⟨α, hα, rfl⟩ y
      refine ⟨fun i s => α i (s - y i), fun i => ⟨(hα i).1.comp (contDiff_id.sub contDiff_const), ?_⟩, rfl⟩
      exact (hα i).2.comp_homeomorph (Homeomorph.subRight (y i)))
    (fun R hR h x => prod_dense hR (fun g hg => h _ ⟨g, hg, rfl⟩) x) (by
      rintro f ⟨α, hα, rfl⟩ h hh
      choose g hgc hg using fun i => tprod (hα i).1 (hα i).2 (hβ i).1 (hβ i).2
      have h1 := (hb h hh g hgc).const_smul c
      rw [smul_zero] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr' : (0 : ℝ) < r := hr
      let ζ : (Fin n → ℝ) → Fin n → ℂ := fun t i => (t i : ℂ) + ((r * h i : ℝ) : ℂ) * Complex.I
      have hζ : ∀ t, ζ t ∈ Hierarchy.orderedTube n := fun t i j hij => by
        simp only [ζ, Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul, Complex.I_im, mul_one]
        exact mul_lt_mul_of_pos_left (hh hij) hr'
      have hint : Integrable fun p : (Fin n → ℝ) × (Fin n → Space) => D (ζ p.1) p.2 * P p.2 * ∏ i, α i (p.1 i) := by
        have hαT := hQ _ ⟨α, hα, rfl⟩
        refine Continuous.integrable_of_hasCompactSupport ?_ ?_
        · have c1 : Continuous fun p : (Fin n → ℝ) × (Fin n → Space) => D (ζ p.1) p.2 := by
            rw [← continuousOn_univ]
            refine hc.comp (f := fun p : (Fin n → ℝ) × (Fin n → Space) => (ζ p.1, p.2)) ?_ fun p _ => ⟨hζ p.1, mem_univ _⟩
            simp only [ζ]
            fun_prop
          exact (c1.mul (hP.comp continuous_snd)).mul (hαT.sm.continuous.comp continuous_fst)
        · refine HasCompactSupport.intro (hαT.cs.isCompact.prod hPc.isCompact) fun p hp => ?_
          by_contra h0
          exact hp ⟨subset_tsupport _ (right_ne_zero_of_mul h0), subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul h0))⟩
      have e1 := hcint fun p => D (ζ p.1) p.2 * P p.2 * ∏ i, α i (p.1 i)
      rw [Measure.volume_eq_prod, integral_prod _ hint] at e1
      have e2 : ∀ x : Points n, D (Hierarchy.complexShift r h x) (Hierarchy.spatialPoints x) * Hierarchy.tensorTest g x =
          D (ζ (tx n x).1) (tx n x).2 * P (tx n x).2 * ∏ i, α i ((tx n x).1 i) := fun x => by
        have e3 : Hierarchy.tensorTest g x = P (tx n x).2 * ∏ i, α i ((tx n x).1 i) := by
          unfold Hierarchy.tensorTest
          simp only [hg, Finset.prod_mul_distrib]
          exact mul_comm _ _
        rw [e3, mul_assoc]; rfl
      simp only [e2]
      rw [← e1]
      unfold Sm cst
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only
      rw [integral_mul_const]
      congr 1
      change B (ζ t) = B _
      congr 1
      funext i
      change (t i : ℂ) + ((r * h i : ℝ) : ℂ) * Complex.I = (t i : ℂ) + (r * Complex.I) * (h i : ℂ)
      push_cast; ring) (h := fun i => (z i).im) hz (fun i => (z i).re)
  change B z = 0
  rw [← key]
  change B z = B _
  congr 1
  funext i
  exact (Complex.re_add_im (z i)).symm

/-- Two tempered continuations with the same boundary values agree. -/
theorem uniq2 {D D' : (Fin n → ℂ) → (Fin n → Space) → ℂ}
    (hc : ContinuousOn (fun p : (Fin n → ℂ) × (Fin n → Space) => D p.1 p.2) (Hierarchy.orderedTube n ×ˢ univ))
    (hc' : ContinuousOn (fun p : (Fin n → ℂ) × (Fin n → Space) => D' p.1 p.2) (Hierarchy.orderedTube n ×ˢ univ))
    (ha : ∀ X, DifferentiableOn ℂ (fun z => D z X) (Hierarchy.orderedTube n))
    (ha' : ∀ X, DifferentiableOn ℂ (fun z => D' z X) (Hierarchy.orderedTube n)) (hg : Gr D) (hg' : Gr D')
    {v : (Fin n → YangMills.TestFunction) → ℂ}
    (hb : ∀ height : Fin n → ℝ, StrictMono height → ∀ tests : Fin n → YangMills.TestFunction,
      Tendsto (fun r => ∫ x : Points n, D (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) *
        Hierarchy.tensorTest tests x) (𝓝[>] 0) (𝓝 (v tests)))
    (hb' : ∀ height : Fin n → ℝ, StrictMono height → ∀ tests : Fin n → YangMills.TestFunction,
      Tendsto (fun r => ∫ x : Points n, D' (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) *
        Hierarchy.tensorTest tests x) (𝓝[>] 0) (𝓝 (v tests)))
    {z : Fin n → ℂ} (hz : z ∈ Hierarchy.orderedTube n) (X : Fin n → Space) : D z X = D' z X := by
  refine sub_eq_zero.1 (uniq (D := fun z X => D z X - D' z X) (hc.sub hc') (fun X => (ha X).sub (ha' X)) ?_ (fun h hh g hgc => ?_) hz X)
  · obtain ⟨C1, K1, h1⟩ := hg
    obtain ⟨C2, K2, h2⟩ := hg'
    refine ⟨|C1| + |C2|, K1 + K2, fun z δ hδ hz X => (norm_sub_le _ _).trans ?_⟩
    have h5 : (1 : ℝ) ≤ (1 + ‖z‖ + ‖X‖) / δ := (one_le_div hδ.1).2 (by linarith [hδ.2, norm_nonneg z, norm_nonneg X])
    rw [add_mul]
    refine add_le_add ((h1 z δ hδ hz X).trans ?_) ((h2 z δ hδ hz X).trans ?_)
    · exact mul_le_mul (le_abs_self _) (pow_le_pow_right₀ h5 (Nat.le_add_right _ _)) (by positivity) (abs_nonneg _)
    · exact mul_le_mul (le_abs_self _) (pow_le_pow_right₀ h5 (Nat.le_add_left _ _)) (by positivity) (abs_nonneg _)
  · have h1 := (hb h hh g).sub (hb' h hh g)
    rw [sub_self] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : (0 : ℝ) < r := hr
    have hm : ∀ x : Points n, Hierarchy.complexShift r h x ∈ Hierarchy.orderedTube n := fun x i j hij => by
      simp only [Hierarchy.complexShift, Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul, Complex.I_im, mul_one]
      exact mul_lt_mul_of_pos_left (hh hij) hr'
    have hp : Continuous fun x : Points n => (Hierarchy.complexShift r h x, Hierarchy.spatialPoints x) := by
      have e : (fun x : Points n => (Hierarchy.complexShift r h x, Hierarchy.spatialPoints x)) =
          fun x => ((fun i => ((tx n x).1 i : ℂ) + ((r * h i : ℝ) : ℂ) * Complex.I), (tx n x).2) := rfl
      rw [e]
      have := (tx n).continuous
      fun_prop
    have hi : ∀ {F : (Fin n → ℂ) → (Fin n → Space) → ℂ},
        ContinuousOn (fun p : (Fin n → ℂ) × (Fin n → Space) => F p.1 p.2) (Hierarchy.orderedTube n ×ˢ univ) →
        Integrable fun x : Points n => F (Hierarchy.complexShift r h x) (Hierarchy.spatialPoints x) * Hierarchy.tensorTest g x := fun {F} hF => by
      refine Continuous.integrable_of_hasCompactSupport (Continuous.mul ?_ (tensor_smooth g).continuous) (tensor_compact hgc).mul_left
      rw [← continuousOn_univ]
      exact hF.comp (f := fun x : Points n => (Hierarchy.complexShift r h x, Hierarchy.spatialPoints x)) hp.continuousOn fun x _ => ⟨hm x, mem_univ _⟩
    rw [← integral_sub (hi hc) (hi hc')]
    exact integral_congr_ae (Eventually.of_forall fun x => (sub_mul _ _ _).symm)

end Uniq

section Gapped
open OMA.YMSupport
variable {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)

lemma op_back (x : Spacetime) (v : H.carrier) : T.translations.operator x (T.translations.operator (-x) v) = v := by
  rw [← ContinuousLinearMap.comp_apply, T.translations.add, add_neg_cancel, T.translations.identity]; rfl

/-- Matrix elements see only the spectral support of the left vector. -/
lemma mat_left (hT : T.Axioms) (q : YangMills.TestFunction) {φ : H.carrier}
    (hφ : ∀ᵐ p ∂(T.energyMomentum.diagonal φ), ∫ a, q a * Complex.exp ((inner ℝ p a : ℝ) * Complex.I) = 0) (ψ : H.carrier) :
    ∫ a, q a * inner ℂ φ (T.translations.operator a ψ) = 0 := by
  let u : Spacetime → H.carrier := fun a => (starRingEnd ℂ) (q a) • T.translations.operator (-a) φ
  have huc : Continuous u := (Complex.continuous_conj.comp q.continuous).smul ((T.translations.stronglyContinuous φ).comp continuous_neg)
  have hu : Integrable u := (q.integrable.norm.mul_const ‖φ‖).mono' huc.aestronglyMeasurable (Eventually.of_forall fun a => by
    rw [norm_smul, RCLike.norm_conj, T.translations.unitary])
  let v := ∫ a, u a
  have iso := fun a => inner_of_norm (T.translations.operator a) (T.translations.unitary a)
  have hA : ∀ w, ∫ a, q a * inner ℂ φ (T.translations.operator a w) = inner ℂ v w := fun w => by
    rw [← inner_conj_symm, ← integral_inner hu w, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    dsimp only [u]
    rw [inner_smul_right, map_mul, Complex.conj_conj, inner_conj_symm, ← iso a (T.translations.operator (-a) φ), op_back]
  have hB : ∀ b, inner ℂ v (T.translations.operator (-b) φ) = 0 := fun b => by
    rw [← hA]
    have h1 : ∀ a, q a * inner ℂ φ (T.translations.operator a (T.translations.operator (-b) φ)) =
        ∫ p, q a * Complex.exp ((inner ℝ p (a + -b) : ℝ) * Complex.I) ∂(T.energyMomentum.diagonal φ) := fun a => by
      rw [← ContinuousLinearMap.comp_apply, T.translations.add, ← hT.w0.spectralRepresentation, charFun_apply, integral_const_mul]
    simp_rw [h1]
    rw [integral_integral_swap]
    · refine integral_eq_zero_of_ae ?_
      filter_upwards [hφ] with p hp
      have h2 : ∀ a, q a * Complex.exp ((inner ℝ p (a + -b) : ℝ) * Complex.I) =
          (q a * Complex.exp ((inner ℝ p a : ℝ) * Complex.I)) * Complex.exp ((inner ℝ p (-b) : ℝ) * Complex.I) := fun a => by
        rw [inner_add_right, Complex.ofReal_add, add_mul, Complex.exp_add, mul_assoc]
      simp_rw [h2]
      rw [integral_mul_const, hp, zero_mul]; rfl
    · refine (q.integrable.norm.mul_prod (integrable_const (1 : ℝ))).mono' ?_ (Eventually.of_forall fun z => ?_)
      · refine Continuous.aestronglyMeasurable ?_
        have := q.continuous
        fun_prop
      · simp only [Function.uncurry, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, le_refl]
  have hv : v = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ)]
    change inner ℂ v (∫ a, u a) = 0
    rw [← integral_inner hu v]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun b => ?_)
    dsimp only [u]
    rw [inner_smul_right, hB, mul_zero]; rfl
  rw [hA, hv, inner_zero_left]

/-- **The support condition above the gap.** -/
lemma vev_gap (hT : T.Axioms) (hP : PolyLabels T) {n : ℕ} (l : Fin (n + 2) → L.carrier) {c : ℝ}
    (hm : ∀ f, inner ℂ T.fields.vacuum.1 (T.fields.field (l 0) f T.fields.vacuum).1 = 0)
    (hg : ∀ f, T.energyMomentum.projection {p | 0 < time p ∧ time p < c} (T.fields.field (T.adjointLabel (l 0)) f T.fields.vacuum).1 = 0)
    (h : YangMills.TestFunction) {U : Set Spacetime} (hU : IsOpen U) (hUc : ∀ p ∈ forwardCone, c ≤ time p → p ∈ U)
    (h0 : ∀ p ∈ U, ∫ a, h a * Complex.exp ((inner ℝ p a : ℝ) * Complex.I) = 0) (f : Fin (n + 2) → YangMills.TestFunction) :
    ∫ a, h a * T.fields.vacuumExpectation l (fun i => if (1 : Fin (n + 2)) ≤ i then OMA.YMSupport.sh a (f i) else f i) = 0 := by
  let φ := T.fields.field (T.adjointLabel (l 0)) (conjugateTest (f 0)) T.fields.vacuum
  obtain ⟨ι, hι, c', ψ, φ', hφ, hs⟩ := tail_shift T hT hP (n + 1) (fun i => l i.succ) (fun i => f i.succ) 0 φ
  rw [hφ rfl] at hs
  have hr : (-(2 * Real.pi)⁻¹ : ℝ) ≠ 0 := by simp [Real.pi_ne_zero]
  let U' : Set Spacetime := (fun w => (-(2 * Real.pi)⁻¹ : ℝ)⁻¹ • w) ⁻¹' U
  have hU' : IsOpen U' := hU.preimage (continuous_const_smul _)
  have h1 : ∀ w ∈ U', FourierTransform.fourier h w = 0 := by
    intro w hw
    have h2 := h0 _ hw
    rw [plane_fourier, smul_smul, mul_inv_cancel₀ hr, one_smul] at h2
    exact h2
  choose q hq hq0 using fun j => poly_test h hU' h1 (c' j)
  have hq1 : ∀ j, ∀ p ∈ U, ∫ a, q j a * Complex.exp ((inner ℝ p a : ℝ) * Complex.I) = 0 := by
    intro j p hp
    rw [plane_fourier]
    refine hq0 j _ ?_
    change (-(2 * Real.pi)⁻¹ : ℝ)⁻¹ • _ ∈ U
    rwa [smul_smul, inv_mul_cancel₀ hr, one_smul]
  have h3 : ∀ a, h a * T.fields.vacuumExpectation l (fun i => if (1 : Fin (n + 2)) ≤ i then OMA.YMSupport.sh a (f i) else f i) =
      ∑ j, q j a * inner ℂ φ.1 (T.translations.operator a (ψ j).1) := by
    intro a
    have e : T.fields.vacuumExpectation l (fun i => if (1 : Fin (n + 2)) ≤ i then OMA.YMSupport.sh a (f i) else f i) =
        ∑ j, ev a (c' j) * inner ℂ φ.1 (T.translations.operator a (ψ j).1) := by
      rw [← hs a]
      unfold FieldSystem.vacuumExpectation
      rw [List.ofFn_succ]
      have e1 : ¬ ((1 : Fin (n + 2)) ≤ 0) := by simp
      have e2 : ∀ i : Fin (n + 1), ((1 : Fin (n + 2)) ≤ i.succ) = ((0 : Fin (n + 1)) ≤ i) := fun i =>
        propext (Fin.succ_le_succ_iff (a := 0) (b := i))
      simp only [e1, if_false, e2]
      exact move_left T hT _ _ _ _
    rw [e, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hq]; ring
  simp_rw [h3]
  rw [integral_finsetSum _ fun j _ => mat_int T (q j) _ _]
  refine Finset.sum_eq_zero fun j _ => mat_left T hT (q j) ?_ _
  filter_upwards [ae_cone T hT φ.1, ae_gap T hT (hg _) (mean_adj T hT hm _)] with p hp hp' using hq1 j p (hUc p hp hp')

end Gapped

section Shift
open OMA.YMSupport

lemma e0_t : time e0 = 1 := e0_time
lemma tc_e0 : tc e0 = 1 := by rw [tc_apply, e0_t]

/-- Double the position and keep the time. -/
def dw : Spacetime →L[ℝ] Spacetime := (2 : ℝ) • ContinuousLinearMap.id ℝ Spacetime - tc.smulRight e0
/-- Halve the position and keep the time. -/
def hf : Spacetime →L[ℝ] Spacetime := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ Spacetime + tc.smulRight e0)

lemma dw_apply (y : Spacetime) : dw y = (2 : ℝ) • y - time y • e0 := by simp [dw, tc_apply]
lemma hf_apply (y : Spacetime) : hf y = (1 / 2 : ℝ) • (y + time y • e0) := by simp [hf, tc_apply]
lemma t_add (a b : Spacetime) : time (a + b) = time a + time b := rfl
lemma t_smul (c : ℝ) (a : Spacetime) : time (c • a) = c * time a := rfl
lemma t_sub (a b : Spacetime) : time (a - b) = time a - time b := rfl
lemma s_add (a b : Spacetime) : spatial (a + b) = spatial a + spatial b := rfl
lemma s_smul (c : ℝ) (a : Spacetime) : spatial (c • a) = c • spatial a := rfl
lemma s_sub (a b : Spacetime) : spatial (a - b) = spatial a - spatial b := rfl
lemma dw_t (y : Spacetime) : time (dw y) = time y := by rw [dw_apply, t_sub, t_smul, t_smul, e0_t]; ring
lemma hf_t (y : Spacetime) : time (hf y) = time y := by rw [hf_apply, t_smul, t_add, t_smul, e0_t]; ring
lemma dw_s (y : Spacetime) : spatial (dw y) = (2 : ℝ) • spatial y := by rw [dw_apply, s_sub, s_smul, s_smul, e0_spatial, smul_zero, sub_zero]
lemma hf_s (y : Spacetime) : spatial (hf y) = (1 / 2 : ℝ) • spatial y := by rw [hf_apply, s_smul, s_add, s_smul, e0_spatial, smul_zero, add_zero]
lemma hf_dw (y : Spacetime) : hf (dw y) = y := by rw [hf_apply, dw_t, dw_apply, sub_add_cancel, smul_smul]; norm_num
lemma dw_hf (y : Spacetime) : dw (hf y) = y := by rw [dw_apply, hf_t, hf_apply, smul_smul]; norm_num

lemma hf_symm (p a : Spacetime) : inner ℝ p (hf a) = inner ℝ (hf p) a := by
  have h1 : inner ℝ p e0 = time p := by rw [real_inner_comm, in_e0]
  rw [hf_apply, hf_apply, real_inner_smul_right, real_inner_smul_left, inner_add_right, inner_add_left, real_inner_smul_right,
    real_inner_smul_left, in_e0, h1]
  ring

/-- The change of variables. -/
def dl : Spacetime ≃L[ℝ] Spacetime := ContinuousLinearEquiv.equivOfInverse dw hf hf_dw dw_hf
lemma dl_apply (y : Spacetime) : dl y = dw y := rfl
lemma dl_symm (y : Spacetime) : dl.symm y = hf y := rfl

/-- A phase in the time. -/
def ph (θ : ℝ) (y : Spacetime) : ℂ := Complex.exp ((θ * time y : ℝ) * Complex.I)

lemma ph_add (θ : ℝ) (x y : Spacetime) : ph θ (x + y) = ph θ x * ph θ y := by
  unfold ph; rw [← Complex.exp_add, t_add]; congr 1; push_cast; ring
lemma ph_time (θ : ℝ) {x y : Spacetime} (h : time x = time y) : ph θ x = ph θ y := by unfold ph; rw [h]
lemma ph_zero (y : Spacetime) : ph 0 y = 1 := by simp [ph]
lemma ph_neg (θ : ℝ) (y : Spacetime) : ph θ y * ph (-θ) y = 1 := by
  unfold ph; rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; ring

lemma ph_temp (θ : ℝ) : (ph θ).HasTemperateGrowth := by
  let c : Spacetime →L[ℝ] ℂ := (θ * Complex.I : ℂ) • Complex.ofRealCLM.comp tc
  have hc : ph θ = fun y => Complex.exp (c y) := funext fun y => by
    unfold ph
    congr 1
    change _ = (θ * Complex.I : ℂ) * ((tc y : ℝ) : ℂ)
    rw [tc_apply]; push_cast; ring
  rw [hc]
  refine ⟨c.contDiff.cexp, fun j => ?_⟩
  obtain ⟨M, _, h⟩ := OMA.YMLaplace.exp_iter c j
  refine ⟨0, ‖M‖, fun x => ?_⟩
  have h1 := congrFun hc x
  rw [h x, norm_smul, ← h1, ph, Complex.norm_exp_ofReal_mul_I, one_mul, pow_zero, mul_one]

/-- Rescale the position, then multiply by a phase. -/
def Th (θ : ℝ) : YangMills.TestFunction →L[ℂ] YangMills.TestFunction :=
  (SchwartzMap.smulLeftCLM ℂ (ph θ)).comp (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ dl)

lemma Th_apply (θ : ℝ) (f : YangMills.TestFunction) (y : Spacetime) : Th θ f y = ph θ y * f (dw y) := by
  change (SchwartzMap.smulLeftCLM ℂ (ph θ)) (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ dl f) y = _
  rw [SchwartzMap.smulLeftCLM_apply_apply (ph_temp θ)]; rfl

/-- The inverse operation. -/
def Ti (θ : ℝ) : YangMills.TestFunction →L[ℂ] YangMills.TestFunction :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ dl.symm).comp (SchwartzMap.smulLeftCLM ℂ (ph (-θ)))

lemma Ti_apply (θ : ℝ) (f : YangMills.TestFunction) (y : Spacetime) : Ti θ f y = ph (-θ) (hf y) * f (hf y) := by
  change (SchwartzMap.smulLeftCLM ℂ (ph (-θ)) f) (hf y) = _
  rw [SchwartzMap.smulLeftCLM_apply_apply (ph_temp _)]; rfl

lemma Th_Ti (θ : ℝ) (f : YangMills.TestFunction) : Th θ (Ti θ f) = f := by
  ext y
  rw [Th_apply, Ti_apply, hf_dw, ← mul_assoc, ph_neg, one_mul]

lemma Th_sh (θ : ℝ) (a : Spacetime) (f : YangMills.TestFunction) :
    Th θ (OMA.YMSupport.sh a f) = ph θ (hf a) • OMA.YMSupport.sh (hf a) (Th θ f) := by
  ext y
  rw [_root_.smul_apply, Th_apply]
  change _ * f (dw y - a) = _ • Th θ f (y - hf a)
  rw [Th_apply, show dw (y - hf a) = dw y - a by rw [map_sub, dw_hf], smul_eq_mul, ← mul_assoc, ← ph_add, add_sub_cancel]

lemma clm_sup (Φ : YangMills.TestFunction →L[ℂ] YangMills.TestFunction) (j : ℕ) : ∃ (C : ℝ) (j' : ℕ), 0 ≤ C ∧ ∀ i ≥ j', ∀ f,
    (Finset.Iic (j, j)).sup (schwartzSeminormFamily ℂ Spacetime ℂ) (Φ f) ≤
      C * (Finset.Iic (i, i)).sup (schwartzSeminormFamily ℂ Spacetime ℂ) f := by
  have hq : Continuous (((Finset.Iic (j, j)).sup (schwartzSeminormFamily ℂ Spacetime ℂ)).comp Φ.toLinearMap) :=
    (OMA.YMLaplace.sup_cont _).comp Φ.continuous
  obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ Spacetime ℂ) _ hq
  refine ⟨C, s.sup fun p => max p.1 p.2, C.2, fun i hi f => (hC f).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ C.2
  refine (Finset.sup_mono (f := schwartzSeminormFamily ℂ Spacetime ℂ) fun p hp => ?_) f
  have h1 : max p.1 p.2 ≤ i := (Finset.le_sup (f := fun p : ℕ × ℕ => max p.1 p.2) hp).trans hi
  exact Finset.mem_Iic.2 ⟨(le_max_left _ _).trans h1, (le_max_right _ _).trans h1⟩

end Shift

section Rep
open OMA.YMSupport OMA.YMCont
variable {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)

/-- The phases of the slots. -/
def th {n : ℕ} (b : ℝ) (i : Fin (n + 2)) : ℝ := if i = 0 then b else if i = 1 then -b else 0

/-- The shifted and rescaled vacuum expectation value. -/
def Bs (hT : T.Axioms) {n : ℕ} (l : Fin (n + 2) → L.carrier) (b : ℝ) :
    MultilinearMap ℂ (fun _ : Fin (n + 2) => YangMills.TestFunction) ℂ :=
  (form T hT l).compLinearMap fun i => (Th (th b i)).toLinearMap

lemma Bs_apply (hT : T.Axioms) {n : ℕ} (l : Fin (n + 2) → L.carrier) (b : ℝ) (f : Fin (n + 2) → YangMills.TestFunction) :
    Bs T hT l b f = T.fields.vacuumExpectation l fun i => Th (th b i) (f i) := rfl

lemma ph_sum {ι : Type*} (s : Finset ι) (θ : ι → ℝ) (y : Spacetime) : ∏ i ∈ s, ph (θ i) y = ph (∑ i ∈ s, θ i) y := by
  unfold ph
  rw [← Complex.exp_sum]
  congr 1
  rw [Finset.sum_mul, Complex.ofReal_sum, Finset.sum_mul]

lemma th_sum {n : ℕ} (b : ℝ) (k : Fin (n + 2)) : ∑ i, (if k ≤ i then th b i else 0) = if k = 1 then -b else 0 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h1 : ∀ i : Fin n, (if k ≤ i.succ.succ then th b i.succ.succ else 0) = 0 := fun i => by
    have h2 : (i.succ.succ : Fin (n + 2)) ≠ 1 := fun h => by
      have := congrArg Fin.val h; simp at this
    simp [th, h2]
  rw [Finset.sum_eq_zero fun i _ => h1 i]
  have e1 : (Fin.succ (0 : Fin (n + 1)) : Fin (n + 2)) = 1 := rfl
  have e2 : th b (0 : Fin (n + 2)) = b := by simp [th]
  have e3 : th b (1 : Fin (n + 2)) = -b := by simp [th]
  rw [e1, e2, e3]
  by_cases h0 : k = 0
  · subst h0; simp
  · have h3 : ¬ k ≤ 0 := fun h => h0 (Fin.le_zero_iff.1 h)
    rw [if_neg h3]
    by_cases h4 : k = 1
    · subst h4; simp
    · have h5 : ¬ k ≤ 1 := fun h => by
        have h6 : k.val ≤ 1 := h
        have h7 : k.val ≠ 0 := fun h => h0 (Fin.ext h)
        exact h4 (Fin.ext (by change k.val = 1; omega))
      rw [if_neg h5, if_neg h4]; simp

/-- The shifted functional has the full support condition. -/
lemma Bs_support (hT : T.Axioms) (hP : PolyLabels T) {n : ℕ} (l : Fin (n + 2) → L.carrier) {c : ℝ} (hc : 0 < c)
    (hm : ∀ f, inner ℂ T.fields.vacuum.1 (T.fields.field (l 0) f T.fields.vacuum).1 = 0)
    (hg : ∀ f, T.energyMomentum.projection {p | 0 < time p ∧ time p < c} (T.fields.field (T.adjointLabel (l 0)) f T.fields.vacuum).1 = 0)
    (k : Fin (n + 2)) (h : YangMills.TestFunction) {U : Set Spacetime} (hU : IsOpen U)
    (hUc : ∀ p ∈ forwardCone, (k.val = 0 → p = 0) → p ∈ U)
    (h0 : ∀ p ∈ U, ∫ a, h a * Complex.exp ((inner ℝ p a : ℝ) * Complex.I) = 0) (f : Fin (n + 2) → YangMills.TestFunction) :
    ∫ a, h a * Bs T hT l (c / 2) (fun i => if k ≤ i then SchwartzMap.compSubConstCLM ℂ a (f i) else f i) = 0 := by
  let b := c / 2
  let Θ : ℝ := if k = 1 then -b else 0
  let g : Fin (n + 2) → YangMills.TestFunction := fun i => Th (th b i) (f i)
  let h1 : YangMills.TestFunction := Th Θ h
  let U1 : Set Spacetime := {p | hf p + Θ • e0 ∈ U}
  have hU1 : IsOpen U1 := hU.preimage (hf.continuous.add continuous_const)
  have hz : ∀ p ∈ U1, ∫ a, h1 a * Complex.exp ((inner ℝ p a : ℝ) * Complex.I) = 0 := fun p hp => by
    obtain ⟨c1, hc1⟩ := cov (A := Spacetime) (B := Spacetime) inferInstance dl.symm
    rw [hc1]
    have e : ∀ a, h1 (dl.symm a) * Complex.exp ((inner ℝ p (dl.symm a) : ℝ) * Complex.I) =
        h a * Complex.exp ((inner ℝ (hf p + Θ • e0) a : ℝ) * Complex.I) := fun a => by
      rw [dl_symm, Th_apply, dw_hf, hf_symm, inner_add_left, real_inner_smul_left, in_e0]
      unfold ph
      rw [hf_t, mul_comm (Complex.exp _) (h a), mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    simp only [e]
    rw [h0 _ hp, smul_zero]
  have key : ∫ a, h1 a * T.fields.vacuumExpectation l (fun i => if k ≤ i then OMA.YMSupport.sh a (g i) else g i) = 0 := by
    by_cases hk : k = 1
    · have hΘ : Θ = -b := if_pos hk
      rw [hk]
      refine vev_gap T hT hP l hm hg h1 hU1 (fun p hp hpc => ?_) hz g
      refine hUc _ ?_ fun h => absurd h (by rw [hk]; simp)
      change ‖spatial _‖ ≤ time _
      have hp' : ‖spatial p‖ ≤ time p := hp
      rw [s_add, t_add, s_smul, t_smul, e0_spatial, e0_t, smul_zero, add_zero, hf_s, hf_t, norm_smul, hΘ]
      rw [Real.norm_of_nonneg (by norm_num)]
      simp only [b]
      linarith
    · have hΘ : Θ = 0 := if_neg hk
      refine vev_support T hT hP l k h1 hU1 (fun p hp hp0 => ?_) hz g
      change hf p + Θ • e0 ∈ U
      rw [hΘ, zero_smul, add_zero]
      refine hUc _ ?_ fun h => by rw [hp0 h, map_zero]
      change ‖spatial _‖ ≤ time _
      have hp' : ‖spatial p‖ ≤ time p := hp
      rw [hf_s, hf_t, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [norm_nonneg (spatial p)]
  obtain ⟨c2, hc2⟩ := cov (A := Spacetime) (B := Spacetime) inferInstance dl
  rw [hc2]
  have e : ∀ a, h (dl a) * Bs T hT l b (fun i => if k ≤ i then SchwartzMap.compSubConstCLM ℂ (dl a) (f i) else f i) =
      h1 a * T.fields.vacuumExpectation l (fun i => if k ≤ i then OMA.YMSupport.sh a (g i) else g i) := fun a => by
    rw [Bs_apply]
    have e1 : (fun i => Th (th b i) (if k ≤ i then SchwartzMap.compSubConstCLM ℂ (dl a) (f i) else f i)) =
        fun i => (ph (if k ≤ i then th b i else 0) a) • (if k ≤ i then OMA.YMSupport.sh a (g i) else g i) := funext fun i => by
      by_cases hi : k ≤ i
      · simp only [if_pos hi]
        have := Th_sh (th b i) (dl a) (f i)
        rw [dl_apply, hf_dw] at this
        exact this
      · simp only [if_neg hi, ph_zero, one_smul]; rfl
    rw [e1]
    change _ * form T hT l _ = _ * form T hT l _
    rw [MultilinearMap.map_smul_univ, ph_sum, th_sum, smul_eq_mul, ← mul_assoc]
    congr 1
    change _ = Th Θ h a
    rw [Th_apply, dl_apply, mul_comm]
  change c2 • ∫ a, h (dl a) * Bs T hT l b (fun i => if k ≤ i then SchwartzMap.compSubConstCLM ℂ (dl a) (f i) else f i) = 0
  simp only [e]
  rw [key, smul_zero]

/-- The shifted functional has a joint seminorm bound. -/
lemma Bs_bound (hT : T.Axioms) {n : ℕ} (l : Fin (n + 2) → L.carrier) (b : ℝ) :
    ∃ (A : ℝ) (j : ℕ), ∀ f : Fin (n + 2) → YangMills.TestFunction,
      ‖Bs T hT l b f‖ ≤ A * ∏ i, (Finset.Iic (j, j)).sup (schwartzSeminormFamily ℂ Spacetime ℂ) (f i) := by
  obtain ⟨A, j, hA, h⟩ := OMA.YMJointBound.vev_bound T hT l
  choose C j' hC h' using fun i => clm_sup (Th (th (n := n) b i)) j
  let J := Finset.univ.sup j'
  refine ⟨A * ∏ i, C i, J, fun f => (h _).trans ?_⟩
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun i _ => apply_nonneg _ _) fun i _ => ?_) hA
  exact h' i J (Finset.le_sup (f := j') (Finset.mem_univ i)) (f i)

/-- Doubling the positions of a configuration. -/
def dP2l (n : ℕ) : Points n →ₗ[ℝ] Points n where
  toFun x := WithLp.toLp 2 fun i => dw (x.ofLp i)
  map_add' x y := by ext i : 1; exact map_add dw _ _
  map_smul' c x := by ext i : 1; exact map_smul dw _ _

lemma dP2_bij (n : ℕ) : Function.Bijective (dP2l n) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun x => WithLp.toLp 2 fun i => hf (x.ofLp i), fun x => ?_, fun x => ?_⟩
  · ext i : 1; exact hf_dw _
  · ext i : 1; exact dw_hf _

def dP2 (n : ℕ) : Points n ≃L[ℝ] Points n := bijE (dP2l n) (dP2_bij n)

lemma dP2_apply {n : ℕ} (x : Points n) (i : Fin n) : (dP2 n x).ofLp i = dw (x.ofLp i) := rfl

/-- **With a gap, the continuation decays in the first time difference.** -/
theorem gap_decay (hT : T.Axioms) (hP : PolyLabels T) {n : ℕ} (l : Fin (n + 2) → L.carrier) {c : ℝ} (hc : 0 < c)
    (hm : ∀ f, inner ℂ T.fields.vacuum.1 (T.fields.field (l 0) f T.fields.vacuum).1 = 0)
    (hg : ∀ f, T.energyMomentum.projection {p | 0 < time p ∧ time p < c} (T.fields.field (T.adjointLabel (l 0)) f T.fields.vacuum).1 = 0)
    {G : (Fin (n + 2) → ℂ) → (Fin (n + 2) → Space) → ℂ}
    (hGc : ContinuousOn (fun p : (Fin (n + 2) → ℂ) × (Fin (n + 2) → Space) => G p.1 p.2) (Hierarchy.orderedTube (n + 2) ×ˢ univ))
    (hGa : ∀ X, DifferentiableOn ℂ (fun z => G z X) (Hierarchy.orderedTube (n + 2))) (hGg : Gr G)
    (hGb : ∀ height : Fin (n + 2) → ℝ, StrictMono height → ∀ tests : Fin (n + 2) → YangMills.TestFunction,
      Tendsto (fun r => ∫ x : Points (n + 2), G (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) *
        Hierarchy.tensorTest tests x) (𝓝[>] 0) (𝓝 (T.fields.vacuumExpectation l tests))) :
    ∃ (A : ℝ) (K : ℕ), ∀ (z : Fin (n + 2) → ℂ), ∀ δ ∈ Ioc (0 : ℝ) 1, (∀ i j, i < j → δ ≤ (z j).im - (z i).im) →
      ∀ X : Fin (n + 2) → Space, ‖G z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K * Real.exp (-(c / 2 * ((z 1).im - (z 0).im))) := by
  let b := c / 2
  obtain ⟨G2, ha, hsm, ⟨A, K, hA⟩, hb⟩ := four den kern lapl trans (n + 2) (Bs T hT l b) (Bs_bound T hT l b)
    fun k h U hU hUc h0 f => Bs_support T hT hP l hc hm hg k h hU hUc h0 f
  obtain ⟨J, hJ⟩ := cov (A := Points (n + 2)) (B := Points (n + 2)) inferInstance (dP2 (n + 2))
  let E : (Fin (n + 2) → ℂ) → ℂ := fun z => Complex.exp (Complex.I * b * (z 1 - z 0))
  have hEn : ∀ z, ‖E z‖ = Real.exp (-(b * ((z 1).im - (z 0).im))) := fun z => by
    rw [Complex.norm_exp]; congr 1
    rw [mul_assoc, Complex.I_mul_re, Complex.im_ofReal_mul, Complex.sub_im]
  let G3 : (Fin (n + 2) → ℂ) → (Fin (n + 2) → Space) → ℂ := fun z X => (J : ℂ) * E z * G2 z ((2 : ℝ) • X)
  have hE : Differentiable ℂ E := by simp only [E]; fun_prop
  have bound : ∀ (z : Fin (n + 2) → ℂ), ∀ δ ∈ Ioc (0 : ℝ) 1, (∀ i j, i < j → δ ≤ (z j).im - (z i).im) →
      ∀ X : Fin (n + 2) → Space, ‖G3 z X‖ ≤ |J| * |A| * 2 ^ K * ((1 + ‖z‖ + ‖X‖) / δ) ^ K * Real.exp (-(b * ((z 1).im - (z 0).im))) := by
    intro z δ hδ hz X
    simp only [G3]
    rw [norm_mul, norm_mul, hEn, Complex.norm_real, Real.norm_eq_abs]
    have h1 := hA z δ hδ hz ((2 : ℝ) • X)
    have h2 : (1 + ‖z‖ + ‖(2 : ℝ) • X‖) / δ ≤ 2 * ((1 + ‖z‖ + ‖X‖) / δ) := by
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hδ.1.le
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [norm_nonneg z]
    have h3 : (0 : ℝ) ≤ (1 + ‖z‖ + ‖(2 : ℝ) • X‖) / δ := div_nonneg (by positivity) hδ.1.le
    have h4 : ‖G2 z ((2 : ℝ) • X)‖ ≤ |A| * (2 ^ K * ((1 + ‖z‖ + ‖X‖) / δ) ^ K) := by
      rw [← mul_pow]
      exact h1.trans (mul_le_mul (le_abs_self A) (pow_le_pow_left₀ h3 h2 K) (pow_nonneg h3 _) (abs_nonneg _))
    calc _ ≤ |J| * Real.exp (-(b * ((z 1).im - (z 0).im))) * (|A| * (2 ^ K * ((1 + ‖z‖ + ‖X‖) / δ) ^ K)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by ring
  have h01 : (0 : Fin (n + 2)) < 1 := by simp
  have hG3g : Gr G3 := by
    refine ⟨|J| * |A| * 2 ^ K, K, fun z δ hδ hz X => (bound z δ hδ hz X).trans ?_⟩
    have h5 : (0 : ℝ) ≤ (1 + ‖z‖ + ‖X‖) / δ := div_nonneg (by positivity) hδ.1.le
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (half_pos hc).le ?_)))
    exact hδ.1.le.trans (hz 0 1 h01)
  have hG3a : ∀ X, DifferentiableOn ℂ (fun z => G3 z X) (Hierarchy.orderedTube (n + 2)) := fun X =>
    ((hE.const_mul _).differentiableOn).mul (ha _)
  have hG3c : ContinuousOn (fun p : (Fin (n + 2) → ℂ) × (Fin (n + 2) → Space) => G3 p.1 p.2) (Hierarchy.orderedTube (n + 2) ×ˢ univ) := by
    refine ((continuous_const.mul (hE.continuous.comp continuous_fst)).continuousOn).mul ?_
    exact hsm.continuousOn.comp (f := fun p : (Fin (n + 2) → ℂ) × (Fin (n + 2) → Space) => (p.1, (2 : ℝ) • p.2)) (by fun_prop)
      fun p hp => ⟨hp.1, mem_univ _⟩
  have hG3b : ∀ height : Fin (n + 2) → ℝ, StrictMono height → ∀ tests : Fin (n + 2) → YangMills.TestFunction,
      Tendsto (fun r => ∫ x : Points (n + 2), G3 (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) *
        Hierarchy.tensorTest tests x) (𝓝[>] 0) (𝓝 (T.fields.vacuumExpectation l tests)) := by
    intro h hh g
    let f : Fin (n + 2) → YangMills.TestFunction := fun i => Ti (th b i) (g i)
    have h1 := hb h hh f
    have h2 : Bs T hT l b f = T.fields.vacuumExpectation l g := by
      rw [Bs_apply]; congr 1; funext i; exact Th_Ti _ _
    rw [h2] at h1
    have h3 : Tendsto (fun r : ℝ => (Real.exp (-(b * (r * (h 1 - h 0)))) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
      have : Continuous fun r : ℝ => (Real.exp (-(b * (r * (h 1 - h 0)))) : ℂ) := by fun_prop
      have := this.tendsto 0
      simp only [zero_mul, mul_zero, neg_zero, Real.exp_zero, Complex.ofReal_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h4 := h3.mul h1
    rw [one_mul] at h4
    refine h4.congr fun r => ?_
    rw [hJ, Complex.real_smul, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    have e1 : Hierarchy.complexShift r h (dP2 (n + 2) x) = Hierarchy.complexShift r h x := funext fun i => by
      unfold Hierarchy.complexShift; rw [dP2_apply, dw_t]
    have e2 : Hierarchy.spatialPoints (dP2 (n + 2) x) = (2 : ℝ) • Hierarchy.spatialPoints x := funext fun i => by
      unfold Hierarchy.spatialPoints; rw [dP2_apply, dw_s]; rfl
    have e3 : Hierarchy.tensorTest f (dP2 (n + 2) x) = ph b (x.ofLp 1) * ph (-b) (x.ofLp 0) * Hierarchy.tensorTest g x := by
      unfold Hierarchy.tensorTest
      have : ∀ i, f i ((dP2 (n + 2) x).ofLp i) = ph (-(th b i)) (x.ofLp i) * g i (x.ofLp i) := fun i => by
        rw [dP2_apply]; simp only [f]; rw [Ti_apply, hf_dw]
      simp only [this, Finset.prod_mul_distrib]
      congr 1
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      have h1 : ∀ i : Fin n, ph (-(th b i.succ.succ)) (x.ofLp i.succ.succ) = 1 := fun i => by
        have h2 : (i.succ.succ : Fin (n + 2)) ≠ 1 := fun h => by
          have := congrArg Fin.val h; simp at this
        simp [th, h2, ph_zero]
      rw [Finset.prod_eq_one fun i _ => h1 i, mul_one, mul_comm]
      have e1 : (Fin.succ (0 : Fin (n + 1)) : Fin (n + 2)) = 1 := rfl
      have e2 : th b (0 : Fin (n + 2)) = b := by simp [th]
      have e3 : th b (1 : Fin (n + 2)) = -b := by simp [th]
      rw [e1, e2, e3, neg_neg]
    rw [e1, e2, e3]
    simp only [G3]
    have e4 : E (Hierarchy.complexShift r h x) = (Real.exp (-(b * (r * (h 1 - h 0)))) : ℂ) * (ph b (x.ofLp 1) * ph (-b) (x.ofLp 0)) := by
      unfold ph
      simp only [E]
      rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      unfold Hierarchy.complexShift
      push_cast
      linear_combination (b * (r * (h 1 - h 0)) : ℂ) * Complex.I_sq
    rw [e4]; ring
  refine ⟨|J| * |A| * 2 ^ K, K, fun z δ hδ hz X => ?_⟩
  have hzt : z ∈ Hierarchy.orderedTube (n + 2) := fun i j hij => by
    have := hz i j hij
    change (z i).im < (z j).im
    linarith [hδ.1]
  rw [uniq2 hGc hG3c hGa hG3a hGg hG3g hGb hG3b hzt X]
  exact bound z δ hδ hz X

end Rep

section Slots
open scoped ContDiff
variable {H : HilbertSpace} {Lb : FieldLabels} (T : WightmanTheory H Lb)

/-- The orbit of one label under boosts, inside an invariant subspace. -/
lemma slot_rot (hT : T.Axioms) (hf : T.fields.Faithful)
    (hV : ∃ V : ℕ → Submodule ℂ Lb.carrier, (∀ d, FiniteDimensional ℂ (V d)) ∧ ∀ l, ∃ d, l ∈ V d)
    {e : Space} (he : ‖e‖ = 1) (P : Submodule ℂ Lb.carrier)
    (hP : ∀ g g' : T.poincare.Symmetry, g * g' = 1 → g' * g = 1 → ∀ x ∈ P, T.poincare.onLabels g x ∈ P) {l : Lb.carrier} (hl : l ∈ P) :
    ∃ (d : ℕ) (y : Fin d → Lb.carrier) (m : ℝ → Fin d → Fin d → ℂ) (K : Fin d → Fin d → ℂ) (r : Fin d → ℂ),
      (∀ k, y k ∈ P) ∧ (∀ χ j, T.poincare.onLabels (gs T he χ) (y j) = ∑ k, m χ k j • y k) ∧
      (∀ i j, m 0 i j = if i = j then 1 else 0) ∧ (∀ i j, HasDerivAt (fun χ => m χ i j) (K i j) 0) ∧ l = ∑ k, r k • y k := by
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
  obtain ⟨F, hF1, hF2, hF3⟩ := orbit hr hS hc hW l
  let E : Submodule ℂ Lb.carrier := F ⊓ P
  have hE : FiniteDimensional ℂ E := Submodule.finiteDimensional_inf_left _ _
  have gg : ∀ s, gs T he s * gs T he (-s) = 1 := fun s => by rw [← gs_add, add_neg_cancel, gs_zero]
  have gg' : ∀ s, gs T he (-s) * gs T he s = 1 := fun s => by rw [← gs_add, neg_add_cancel, gs_zero]
  have hEi : ∀ a, ∀ y ∈ E, gL T G a y ∈ E := fun a y hy =>
    ⟨hF3 a y hy.1, hP (gs T he (a timeAxis)) (gs T he (-(a timeAxis))) (gg _) (gg' _) y hy.2⟩
  have hlE : l ∈ E := ⟨hF2, hl⟩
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
  exact ⟨d, y, m, K, fun k => B.repr ⟨l, hlE⟩ k, fun k => (B k).2.2, hm, m0, hK, hy l hlE⟩

/-- Expansion of the labels, slot by slot. -/
lemma vev_slots {n : ℕ} {d : Fin n → ℕ} (c : ∀ i, Fin (d i) → ℂ) (y : ∀ i, Fin (d i) → Lb.carrier) (σ : Equiv.Perm (Fin n))
    (f : Fin n → YangMills.TestFunction) :
    T.fields.vacuumExpectation ((fun i => ∑ k, c i k • y i k) ∘ σ) f =
      ∑ b : ∀ i, Fin (d i), (∏ i, c i (b i)) * T.fields.vacuumExpectation (fun i => y (σ i) (b (σ i))) f := by
  classical
  have h1 : ∀ l : Fin n → Lb.carrier, T.fields.vacuumExpectation (l ∘ σ) f =
      inner ℂ T.fields.vacuum.1 ((vecM T n f).domDomCongr σ l).1 := fun l => by
    unfold FieldSystem.vacuumExpectation
    rw [← vecM_apply]; rfl
  rw [h1, MultilinearMap.map_sum, Submodule.coe_sum, inner_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [MultilinearMap.map_smul_univ, Submodule.coe_smul, inner_smul_right, ← h1]
  rfl

/-- **The labels of a word under boosts, each slot in its own invariant space.** -/
lemma labels_slot (hT : T.Axioms) (hf : T.fields.Faithful)
    (hV : ∃ V : ℕ → Submodule ℂ Lb.carrier, (∀ d, FiniteDimensional ℂ (V d)) ∧ ∀ l, ∃ d, l ∈ V d)
    {e : Space} (he : ‖e‖ = 1) {n : ℕ} (l : Fin n → Lb.carrier) (N : Fin n → Submodule ℂ Lb.carrier) (hN : ∀ i, l i ∈ N i)
    (hNi : ∀ i (g g' : T.poincare.Symmetry), g * g' = 1 → g' * g = 1 → ∀ x ∈ N i, T.poincare.onLabels g x ∈ N i) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (y : J → Fin n → Lb.carrier) (M : ℝ → J → J → ℂ) (K : J → J → ℂ) (c0 : J → ℂ),
      (∀ b i, y b i ∈ N i) ∧ (∀ b a, HasDerivAt (fun χ => M χ b a) (K b a) 0) ∧ (∀ b a, M 0 b a = if b = a then 1 else 0) ∧
      (∀ χ a (σ : Equiv.Perm (Fin n)) (f : Fin n → YangMills.TestFunction),
        T.fields.vacuumExpectation (fun i => y a (σ i)) f =
          ∑ b, M χ b a * T.fields.vacuumExpectation (fun i => y b (σ i)) (fun i => T.poincare.onTests (gs T he χ) (f i))) ∧
      ∀ (σ : Equiv.Perm (Fin n)) (f : Fin n → YangMills.TestFunction),
        T.fields.vacuumExpectation (l ∘ σ) f = ∑ b, c0 b * T.fields.vacuumExpectation (fun i => y b (σ i)) f := by
  classical
  choose d y m K r hy hm m0 hK hr using fun i => slot_rot T hT hf hV he (N i) (hNi i) (hN i)
  have hP : ∀ b a : ∀ i, Fin (d i), ∃ D, HasDerivAt (fun χ => ∏ i, m i χ (b i) (a i)) D 0 := fun b a =>
    ⟨_, HasDerivAt.fun_finsetProd fun i _ => hK i (b i) (a i)⟩
  choose D hD using hP
  refine ⟨∀ i, Fin (d i), inferInstance, inferInstance, fun b i => y i (b i), fun χ b a => ∏ i, m i χ (b i) (a i), D,
    fun b => ∏ i, r i (b i), fun b i => hy i _, hD, fun b a => ?_, fun χ a σ f => ?_, fun σ f => ?_⟩
  · simp only [m0]
    by_cases h : b = a
    · subst h; simp
    · rw [if_neg h]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  · rw [vev_cov T hT (gs T he χ)]
    simp only [hm]
    exact vev_slots T (fun i k => m i χ k (a i)) y σ _
  · have h3 : l = fun i => ∑ k, r i k • y i k := funext hr
    conv_lhs => rw [h3]
    exact vev_slots T r y σ f

end Slots
section RotSlot
open scoped ContDiff

/-- **Rotation covariance.** -/
theorem rotation_slot (H : HilbertSpace) (L : FieldLabels) (T : WightmanTheory H L) (hT : T.Axioms) (hf : T.fields.Faithful)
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
    (n : ℕ) (l : Fin n → L.carrier) (e : Space) (he : ‖e‖ = 1) (N : Fin n → Submodule ℂ L.carrier)
    (hN : ∀ i, l i ∈ N i) (hNi : ∀ i (g g' : T.poincare.Symmetry), g * g' = 1 → g' * g = 1 → ∀ x ∈ N i, T.poincare.onLabels g x ∈ N i) :
    ∃ (m : ℕ) (c : Fin m → ℝ → ℂ) (q : Fin m → Fin n → L.carrier), (∀ j, Continuous (c j)) ∧ (∀ j i, q j i ∈ N i) ∧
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
  obtain ⟨J, fJ, dJ, y, M, K, c0, hyN, hM, hM0, hMc, hc0⟩ := labels_slot T hT hf hV he l N hN hNi
  obtain ⟨c, hc, hcd⟩ := ode_sol K c0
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
  refine ⟨Fintype.card J, fun j => c (ι.symm j), fun j i => y (ι.symm j) i,
    fun j => continuous_iff_continuousAt.2 fun r => (hcd _ r).continuousAt, fun j i => hyN _ _, fun σ t X => ⟨fun ht => ?_, ?_⟩⟩
  · rw [Equiv.sum_comp ι.symm fun b : J => c b 0 * G n ((fun i => y b i) ∘ σ) (fun i => t i * Complex.I) X]
    simp only [hc]
    let A : Option J → (Fin n → ℂ) × (Fin n → Space) → ℂ := fun b =>
      b.elim (fun q => G n (l ∘ σ) q.1 q.2) fun b q => G n (fun i => y b (σ i)) q.1 q.2
    have key := rel he (A := A) (fun b => by cases b <;> exact hO _) (fun b => b.elim (-1) c0)
      (v := fun b g => b.elim (T.fields.vacuumExpectation (l ∘ σ) g) fun b => T.fields.vacuumExpectation (fun i => y b (σ i)) g)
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
    rw [Equiv.sum_comp ι.symm fun j : J => c j a * G n ((fun i => y j i) ∘ σ) (fun i => s a i * Complex.I) (Y a),
      Equiv.sum_comp ι.symm fun j : J => c j b * G n ((fun i => y j i) ∘ σ) (fun i => s b i * Complex.I) (Y b)]
    let A : J → (Fin n → ℂ) × (Fin n → Space) → ℂ := fun b q => G n (fun i => y b (σ i)) q.1 q.2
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
        (v := fun b χ => T.fields.vacuumExpectation (fun i => y b (σ i)) fun i => T.poincare.onTests (gs T he χ) (g i))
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

end RotSlot

section Assemble
open OMA.YMSupport

/-- The smooth tempered continuations of all labelled words. -/
lemma exG {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L) (hT : T.Axioms) (hF : T.fields.Faithful)
    (hV : ∃ V : ℕ → Submodule ℂ L.carrier, (∀ d, FiniteDimensional ℂ (V d)) ∧ ∀ l, ∃ d, l ∈ V d) :
    ∃ G : ∀ n, (Fin n → L.carrier) → (Fin n → ℂ) → (Fin n → Space) → ℂ,
      (∀ n l X, DifferentiableOn ℂ (fun z => G n l z X) (Hierarchy.orderedTube n)) ∧
      (∀ n l, ContDiffOn ℝ ∞ (fun p : (Fin n → ℂ) × (Fin n → Space) => G n l p.1 p.2) (Hierarchy.orderedTube n ×ˢ univ)) ∧
      (∀ n l, Gr (G n l)) ∧
      ∀ n (l : Fin n → L.carrier) (height : Fin n → ℝ), StrictMono height → ∀ tests : Fin n → YangMills.TestFunction,
        Tendsto (fun r => ∫ x : Points n, G n l (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) *
          Hierarchy.tensorTest tests x) (𝓝[>] 0) (𝓝 (T.fields.vacuumExpectation l tests)) := by
  choose B hB hs using OMA.YMCont.supp H L T hT (OMA.YMCont.lab H L T hT hF hV)
  choose G ha hsm hg hc using fun (n : ℕ) (l : Fin n → L.carrier) =>
    OMA.YMCont.four OMA.YMCont.den OMA.YMCont.kern OMA.YMCont.lapl OMA.YMCont.trans n (B n l) (by
      obtain ⟨A, j, _, h⟩ := OMA.YMJointBound.vev_bound T hT l
      exact ⟨A, j, fun f => by rw [hB]; exact h f⟩) (hs n l)
  refine ⟨G, ha, hsm, hg, fun n l height h tests => ?_⟩
  rw [← hB]
  exact hc n l height h tests

/-- Decay in the first time, for any number of further points. -/
lemma dec {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L) (hT : T.Axioms) (hP : PolyLabels T) :
    ∀ {n : ℕ} (l : Fin (n + 1) → L.carrier) {c : ℝ}, 0 < c →
    (∀ f, inner ℂ T.fields.vacuum.1 (T.fields.field (l 0) f T.fields.vacuum).1 = 0) →
    (∀ f, T.energyMomentum.projection {p | 0 < time p ∧ time p < c} (T.fields.field (T.adjointLabel (l 0)) f T.fields.vacuum).1 = 0) →
    ∀ {G : (Fin (n + 1) → ℂ) → (Fin (n + 1) → Space) → ℂ},
    ContinuousOn (fun p : (Fin (n + 1) → ℂ) × (Fin (n + 1) → Space) => G p.1 p.2) (Hierarchy.orderedTube (n + 1) ×ˢ univ) →
    (∀ X, DifferentiableOn ℂ (fun z => G z X) (Hierarchy.orderedTube (n + 1))) → Gr G →
    (∀ height : Fin (n + 1) → ℝ, StrictMono height → ∀ tests : Fin (n + 1) → YangMills.TestFunction,
      Tendsto (fun r => ∫ x : Points (n + 1), G (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) *
        Hierarchy.tensorTest tests x) (𝓝[>] 0) (𝓝 (T.fields.vacuumExpectation l tests))) →
    ∃ (A : ℝ) (K : ℕ), 0 ≤ A ∧ ∀ (t : Fin (n + 1) → ℝ), ∀ δ ∈ Ioc (0 : ℝ) 1, (∀ i j, i < j → δ ≤ t j - t i) →
      ∀ (X : Fin (n + 1) → Space) (w : ℝ), (∀ i : Fin n, w ≤ t i.succ - t 0) →
        ‖G (fun i => t i * Complex.I) X‖ ≤ A * ((1 + ‖t‖ + ‖X‖) / δ) ^ K * Real.exp (-(c / 2 * w))
  | 0, l, c, hc, hm, hg, G, hGc, hGa, hGg, hGb => by
    have hv : ∀ f, T.fields.vacuumExpectation l f = 0 := fun f => by
      unfold FieldSystem.vacuumExpectation
      exact hm (f 0)
    refine ⟨0, 0, le_rfl, fun t δ hδ ht X w _ => ?_⟩
    have h1 := uniq2 (D' := fun _ _ => 0) hGc continuousOn_const hGa (fun _ => differentiableOn_const _) hGg ⟨0, 0, fun _ _ _ _ _ => by simp⟩ hGb
      (fun h hh g => by simp only [zero_mul, integral_zero, hv]; exact tendsto_const_nhds) (z := fun i => t i * Complex.I)
      (fun i j hij => absurd hij (by have := i.2; have := j.2; rw [Fin.lt_def]; omega)) X
    rw [h1]; simp
  | n + 1, l, c, hc, hm, hg, G, hGc, hGa, hGg, hGb => by
    obtain ⟨A, K, h⟩ := gap_decay T hT hP l hc hm hg hGc hGa hGg hGb
    refine ⟨|A|, K, abs_nonneg _, fun t δ hδ ht X w hw => ?_⟩
    have him : ∀ i, ((t i : ℂ) * Complex.I).im = t i := fun i => by simp
    have h1 := h (fun i => t i * Complex.I) δ hδ (fun i j hij => by simp only [him]; exact ht i j hij) X
    simp only [him] at h1
    have hn : ‖fun i => (t i : ℂ) * Complex.I‖ ≤ ‖t‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real]; exact norm_le_pi_norm t i
    have h3 : (0 : ℝ) ≤ (1 + ‖fun i => (t i : ℂ) * Complex.I‖ + ‖X‖) / δ := div_nonneg (by positivity) hδ.1.le
    refine h1.trans (mul_le_mul (mul_le_mul (le_abs_self A) (pow_le_pow_left₀ h3 (div_le_div_of_nonneg_right (by linarith) hδ.1.le) K)
      (pow_nonneg h3 _) (abs_nonneg _)) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le ?_)
    · have h4 : w ≤ t 1 - t 0 := hw 0
      have := mul_le_mul_of_nonneg_left h4 (half_pos hc).le
      linarith
    · have : (0 : ℝ) ≤ (1 + ‖t‖ + ‖X‖) / δ := div_nonneg (by positivity) hδ.1.le
      positivity

variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- The label of a tag. -/
def lb (a : T.Tag) : T.labels.carrier := T.toLabel a.1 a.2

lemma sep_iff {n : ℕ} (x : Points n) : x ∈ WilsonFamily.separated n ↔ Function.Injective x.ofLp := Iff.rfl

lemma tx_im {n : ℕ} (p : (Fin n → ℝ) × (Fin n → Space)) : Hierarchy.imaginaryTimes ((tx n).symm p) = fun i => (p.1 i : ℂ) * Complex.I := by
  have h : tx n ((tx n).symm p) = p := (tx n).apply_symm_apply p
  exact congrArg (fun q : (Fin n → ℝ) × (Fin n → Space) => fun i => (q.1 i : ℂ) * Complex.I) h

lemma tx_sp {n : ℕ} (p : (Fin n → ℝ) × (Fin n → Space)) : Hierarchy.spatialPoints ((tx n).symm p) = p.2 :=
  congrArg Prod.snd ((tx n).apply_symm_apply p)

lemma tx_t {n : ℕ} (p : (Fin n → ℝ) × (Fin n → Space)) (i : Fin n) : YangMills.time (((tx n).symm p).ofLp i) = p.1 i :=
  congrFun (congrArg Prod.fst ((tx n).apply_symm_apply p)) i

lemma tx_s {n : ℕ} (p : (Fin n → ℝ) × (Fin n → Space)) (i : Fin n) : YangMills.spatial (((tx n).symm p).ofLp i) = p.2 i :=
  congrFun (congrArg Prod.snd ((tx n).apply_symm_apply p)) i

lemma st_ext {a b : Spacetime} (h1 : time a = time b) (h2 : spatial a = spatial b) : a = b := by
  have h := st_norm (a - b)
  rw [t_sub, s_sub, h1, h2, sub_self, sub_self, norm_zero] at h
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 (by rw [h]; norm_num)))

lemma tx_sep {n : ℕ} {p : (Fin n → ℝ) × (Fin n → Space)} (h : ∀ i j, p.1 i = p.1 j → p.2 i = p.2 j → i = j) :
    (tx n).symm p ∈ WilsonFamily.separated n := (sep_iff _).2 fun i j hij => h i j
      (by rw [← tx_t, ← tx_t, hij]) (by rw [← tx_s, ← tx_s, hij])

/-- At ordered times the correlations are the values of the smooth continuation. -/
lemma corr_eq (hU : T.Reconstructed) (hgr : ∀ n (v : Fin n → T.Tag), Gr (T.continuation v))
    {G : ∀ n, (Fin n → T.labels.carrier) → (Fin n → ℂ) → (Fin n → Space) → ℂ}
    (ha : ∀ n l X, DifferentiableOn ℂ (fun z => G n l z X) (Hierarchy.orderedTube n))
    (hsm : ∀ n l, ContDiffOn ℝ ∞ (fun p : (Fin n → ℂ) × (Fin n → Space) => G n l p.1 p.2) (Hierarchy.orderedTube n ×ˢ univ))
    (hg : ∀ n l, Gr (G n l))
    (hb : ∀ n (l : Fin n → T.labels.carrier) (height : Fin n → ℝ), StrictMono height → ∀ tests : Fin n → YangMills.TestFunction,
        Tendsto (fun r => ∫ x : Points n, G n l (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) *
          Hierarchy.tensorTest tests x) (𝓝[>] 0) (𝓝 (T.theory.fields.vacuumExpectation l tests)))
    {n : ℕ} (v : Fin n → T.Tag) {p : (Fin n → ℝ) × (Fin n → Space)} (hp : StrictMono p.1) :
    T.correlation (some T.selected) v ((tx n).symm p) = G n (lb T ∘ v) (fun i => p.1 i * Complex.I) p.2 := by
  have hr : ∀ p : (Fin n → ℝ) × (Fin n → Space), StrictMono p.1 →
      T.continuation v (fun i => p.1 i * Complex.I) p.2 = T.correlation (some T.selected) v ((tx n).symm p) := fun p hp => by
    have h1 := hU.root v ((tx n).symm p) (by
      have : (fun i => YangMills.time (((tx n).symm p).ofLp i)) = p.1 := funext fun i => tx_t p i
      change StrictMono fun i => YangMills.time (((tx n).symm p).ofLp i)
      rw [this]; exact hp)
    rw [tx_im, tx_sp] at h1
    exact h1
  rw [← hr p hp]
  have hs : ∀ z ∈ Hierarchy.orderedTube n, Continuous fun X => T.continuation v z X := fun z hz =>
    spread (fun X => hU.analytic v X) (hgr n v) (fun t ht => by
      have e : (fun X => T.continuation v (fun i => (t i : ℂ) * Complex.I) X) =
          fun X => T.correlation (some T.selected) v ((tx n).symm (t, X)) := funext fun X => hr (t, X) ht
      rw [e, ← continuousOn_univ]
      refine (hU.smooth (some T.selected) v).continuousOn.comp (f := fun X => (tx n).symm (t, X)) ?_ fun X _ => ?_
      · exact ((tx n).symm.continuous.comp (by fun_prop : Continuous fun X : Fin n → Space => (t, X))).continuousOn
      · exact tx_sep fun i j h _ => ht.injective h) hz
  exact uniq2 (joint (fun X => hU.analytic v X) (hgr n v) hs) (hsm n _).continuousOn (fun X => hU.analytic v X) (ha n _) (hgr n v) (hg n _)
    (fun h hh tests => hU.boundary v h hh tests) (hb n _) (z := fun i => p.1 i * Complex.I)
    (fun i j hij => by
      change ((p.1 i : ℂ) * Complex.I).im < ((p.1 j : ℂ) * Complex.I).im
      simpa using hp hij) p.2

/-- The rotated time. -/
def rt (r : ℝ) (e : Space) (y : Spacetime) : ℝ := Real.cos r * time y + Real.sin r * inner ℝ e (spatial y)
/-- The rotated position. -/
def rs (r : ℝ) (e : Space) (y : Spacetime) : Space := spatial y + ((Real.cos r - 1) * inner ℝ e (spatial y) - Real.sin r * time y) • e

lemma rt_le (r : ℝ) {e : Space} (he : ‖e‖ = 1) (y : Spacetime) : |rt r e y| ≤ 4 * ‖y‖ ∧ ‖rs r e y‖ ≤ 4 * ‖y‖ := by
  have h := st_norm y
  have h1 : |time y| ≤ ‖y‖ := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖spatial y‖]) (norm_nonneg _) |> abs_le.2
  have h2 : ‖spatial y‖ ≤ ‖y‖ := by
    refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
    nlinarith [sq_nonneg (time y)]
  have h3 : |inner ℝ e (spatial y)| ≤ ‖y‖ := (abs_real_inner_le_norm _ _).trans (by rw [he, one_mul]; exact h2)
  have c1 := Real.abs_cos_le_one r
  have s1 := Real.abs_sin_le_one r
  have a1 : |Real.cos r * time y| ≤ ‖y‖ := by rw [abs_mul]; nlinarith [abs_nonneg (time y), abs_nonneg (Real.cos r)]
  have a2 : |Real.sin r * inner ℝ e (spatial y)| ≤ ‖y‖ := by rw [abs_mul]; nlinarith [abs_nonneg (inner ℝ e (spatial y)), abs_nonneg (Real.sin r)]
  have a3 : |Real.sin r * time y| ≤ ‖y‖ := by rw [abs_mul]; nlinarith [abs_nonneg (time y), abs_nonneg (Real.sin r)]
  have a4 : |Real.cos r * inner ℝ e (spatial y)| ≤ ‖y‖ := by rw [abs_mul]; nlinarith [abs_nonneg (inner ℝ e (spatial y)), abs_nonneg (Real.cos r)]
  constructor
  · refine (abs_add_le _ _).trans ?_
    linarith [norm_nonneg y]
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, he, mul_one, Real.norm_eq_abs]
    have : |(Real.cos r - 1) * inner ℝ e (spatial y) - Real.sin r * time y| ≤ 3 * ‖y‖ := by
      rw [abs_le] at *
      constructor <;> nlinarith [a3.1, a3.2, a4.1, a4.2, h3.1, h3.2]
    linarith

/-- The rotated configuration. -/
def Rr (e : Space) {n : ℕ} (r : ℝ) (p : (Fin n → ℝ) × (Fin n → Space)) : (Fin n → ℝ) × (Fin n → Space) :=
  (fun i => Real.cos r * p.1 i + Real.sin r * inner ℝ e (p.2 i),
    fun i => p.2 i + ((Real.cos r - 1) * inner ℝ e (p.2 i) - Real.sin r * p.1 i) • e)

/-- After a rotation, the correlation is a finite sum of continuations which decay in the first time. -/
lemma rot_corr (hU : T.Reconstructed) (hgr : ∀ n (v : Fin n → T.Tag), Gr (T.continuation v)) (a : T.Tag)
    (hm : ∀ f, inner ℂ T.theory.fields.vacuum.1 (T.theory.fields.field (lb T a) f T.theory.fields.vacuum).1 = 0)
    (hgap : ∃ k : ℕ, ∀ f, T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / (k + 1 : ℝ)}
      (T.theory.fields.field (T.theory.adjointLabel (lb T a)) f T.theory.fields.vacuum).1 = 0)
    {n : ℕ} (f : Fin n → T.Tag) (r : ℝ) {e : Space} (he : ‖e‖ = 1) (σ : Equiv.Perm (Fin (n + 1))) (s0 : σ 0 = 0) :
    ∃ (m : ℕ) (c : Fin m → ℂ) (F : Fin m → (Fin (n + 1) → ℝ) × (Fin (n + 1) → Space) → ℂ),
      (∀ j, ∃ (A : ℝ) (K : ℕ) (b : ℝ), 0 ≤ A ∧ 0 < b ∧ ∀ (t : Fin (n + 1) → ℝ), ∀ δ ∈ Ioc (0 : ℝ) 1, (∀ i j, i < j → δ ≤ t j - t i) →
        ∀ (X : Fin (n + 1) → Space) (w : ℝ), (∀ i : Fin n, w ≤ t i.succ - t 0) →
          ‖F j (t, X)‖ ≤ A * ((1 + ‖t‖ + ‖X‖) / δ) ^ K * Real.exp (-(b * w))) ∧
      ∀ p, StrictMono ((Rr e r p).1 ∘ σ) → T.correlation (some T.selected) (Fin.cons (α := fun _ => T.Tag) a f) ((tx (n + 1)).symm p) =
        ∑ j, c j * F j ((Rr e r p).1 ∘ σ, (Rr e r p).2 ∘ σ) := by
  classical
  have hT := hU.wightman
  have hF := hU.faithful
  have hV : ∃ V : ℕ → Submodule ℂ T.labels.carrier, (∀ d, FiniteDimensional ℂ (V d)) ∧ ∀ l, ∃ d, l ∈ V d := by
    refine ⟨fun d => LinearMap.range (T.toLabel d), fun d => inferInstance, fun l => ?_⟩
    obtain ⟨a, ha⟩ := hU.covers l
    exact ⟨a.1, a.2, ha⟩
  have hP : PolyLabels T.theory := OMA.YMCont.lab _ _ T.theory hT hF hV
  obtain ⟨G, hGa, hGs, hGg, hGb⟩ := exG T.theory hT hF hV
  obtain ⟨N, hN, hNi⟩ := good_sub T.theory hT hF
  choose tg htg using hU.covers
  have htg' : ∀ l, lb T (tg l) = l := htg
  let v : Fin (n + 1) → T.Tag := Fin.cons a f
  let NN : Fin (n + 1) → Submodule ℂ T.labels.carrier := fun i => if i = 0 then N else ⊤
  obtain ⟨m, c, q, hc, hq, hrel⟩ := rotation_slot _ _ T.theory hT hF hV G hGa hGs hGg hGb (n + 1) (lb T ∘ v) e he NN
    (fun i => by
      by_cases h : i = 0
      · subst h
        change lb T a ∈ if (0 : Fin (n + 1)) = 0 then N else ⊤
        rw [if_pos rfl]
        exact (hN _).2 ⟨hm, hgap⟩
      · simp only [NN, if_neg h]; exact Submodule.mem_top)
    (fun i g g' h h' y hy => by
      by_cases h0 : i = 0
      · simp only [NN, if_pos h0] at hy ⊢; exact hNi g g' h h' y hy
      · simp only [NN, if_neg h0]; exact Submodule.mem_top)
  have hq0 : ∀ j, q j 0 ∈ N := fun j => by have := hq j 0; simp only [NN, if_pos rfl] at this; exact this
  let S : (Fin (n + 1) → T.Tag) → (Fin (n + 1) → ℝ) × (Fin (n + 1) → Space) → ℂ := fun w p =>
    T.correlation (some T.selected) w ((tx (n + 1)).symm p)
  let G' : (Fin (n + 1) → T.Tag) → (Fin (n + 1) → ℝ) × (Fin (n + 1) → Space) → ℂ := fun w p =>
    G (n + 1) (lb T ∘ w) (fun i => p.1 i * Complex.I) p.2
  let q' : Fin m → Fin (n + 1) → T.Tag := fun j i => tg (q j i)
  have hq' : ∀ j (σ : Equiv.Perm (Fin (n + 1))), lb T ∘ (q' j ∘ σ) = q j ∘ σ := fun j σ => funext fun i => htg' _
  have hSc : ∀ w, ContinuousOn (S w) {p | ∀ i j, p.1 i = p.1 j → p.2 i = p.2 j → i = j} := fun w =>
    (hU.smooth (some T.selected) w).continuousOn.comp (tx (n + 1)).symm.continuous.continuousOn fun p hp => tx_sep hp
  have hsym : ∀ w p (σ : Equiv.Perm (Fin (n + 1))), StrictMono (p.1 ∘ σ) → S w p = G' (w ∘ σ) (p.1 ∘ σ, p.2 ∘ σ) := fun w p σ hσ => by
    have hpi : Function.Injective p.1 := fun i j h => by
      have := hσ.injective (a₁ := σ.symm i) (a₂ := σ.symm j) (by simpa using h)
      exact σ.symm.injective this
    have h1 := hU.permutation (some T.selected) w ((tx (n + 1)).symm p) (tx_sep fun i j h _ => hpi h) σ
    have h2 : WithLp.toLp 2 (((tx (n + 1)).symm p).ofLp ∘ σ) = (tx (n + 1)).symm (p.1 ∘ σ, p.2 ∘ σ) := by
      apply (tx (n + 1)).injective
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact Prod.ext (funext fun i => tx_t p (σ i)) (funext fun i => tx_s p (σ i))
    rw [h2] at h1
    change T.correlation _ w _ = _
    rw [← h1]
    exact corr_eq T hU hgr hGa hGs hGg hGb (w ∘ σ) hσ
  have key : ∀ p, Function.Injective (Rr e r p).1 → S v p = ∑ j, c j r * S (q' j) (Rr e r p) := fun p hp =>
    rotS (G := G') hSc hsym he (R := Rr e) (fun _ _ => rfl) (l := v) (c := c) (q := q') hc (fun σ p hp => by
        have h1 := (hrel σ p.1 p.2).1 hp
        simp only [G', hq']
        exact h1)
      (fun σ p a b hab h => by
        have h1 := (hrel σ p.1 p.2).2 (fun r => (Rr e r p).1) (fun r => (Rr e r p).2) (fun _ _ => rfl) (fun _ _ => rfl) a b hab h
        simp only [G', hq']
        exact h1) r hp
  choose k hk using fun j => ((hN _).1 (hq0 j)).2
  have h1 : ∀ j, (q j ∘ σ) 0 = q j 0 := fun j => congrArg (q j) s0
  refine ⟨m, fun j => c j r, fun j => G' (q' j ∘ σ), fun j => ?_, fun p hp => ?_⟩
  · have hcc : (0 : ℝ) < 1 / ((k j : ℝ) + 1) := by positivity
    obtain ⟨A, K, hA, h⟩ := dec T.theory hT hP (q j ∘ σ) hcc (by rw [h1]; exact ((hN _).1 (hq0 j)).1) (by rw [h1]; exact hk j)
      (hGs (n + 1) _).continuousOn (hGa (n + 1) _) (hGg (n + 1) _) (hGb (n + 1) _)
    refine ⟨A, K, 1 / ((k j : ℝ) + 1) / 2, hA, half_pos hcc, fun t δ hδ ht X w hw => ?_⟩
    simp only [G', hq']
    exact h t δ hδ ht X w hw
  · have hRi : Function.Injective (Rr e r p).1 := fun i j h => by
      have := hp.injective (a₁ := σ.symm i) (a₂ := σ.symm j) (by simpa using h)
      exact σ.symm.injective this
    refine (key p hRi).trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [hsym (q' j) _ σ hp]

/-- An exponential in the distance beats a power. -/
lemma est {A Q b B s u : ℝ} (K : ℕ) (hA : 0 ≤ A) (hQ : 0 ≤ Q) {E : ℝ} (hs : 0 ≤ s) (hE : (1 + s) ^ (K + 5) * Real.exp (-(b / 2 * s)) ≤ E)
    (hu0 : 0 ≤ u) (hu : u ≤ Q * (1 + s)) :
    A * u ^ K * Real.exp (-(b * (s / 2 - B))) ≤ |A * Q ^ K * Real.exp (b * B) * E| * (1 + s) ^ (-5 : ℝ) := by
  have b7 : (1 + s) ^ (-5 : ℝ) = ((1 + s) ^ 5)⁻¹ := by
    rw [Real.rpow_neg (by positivity)]; congr 1; exact_mod_cast Real.rpow_natCast (1 + s) 5
  have b8 : (1 + s) ^ K * Real.exp (-(b / 2 * s)) ≤ E * ((1 + s) ^ 5)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    rw [pow_add] at hE
    linarith
  have b9 : A * (Q * (1 + s)) ^ K * Real.exp (-(b * (s / 2 - B))) =
      (A * Q ^ K * Real.exp (b * B)) * ((1 + s) ^ K * Real.exp (-(b / 2 * s))) := by
    have : Real.exp (-(b * (s / 2 - B))) = Real.exp (b * B) * Real.exp (-(b / 2 * s)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this, mul_pow]; ring
  have b10 : (0 : ℝ) ≤ A * Q ^ K * Real.exp (b * B) := mul_nonneg (mul_nonneg hA (pow_nonneg hQ _)) (Real.exp_pos _).le
  have b6 : A * u ^ K * Real.exp (-(b * (s / 2 - B))) ≤ A * (Q * (1 + s)) ^ K * Real.exp (-(b * (s / 2 - B))) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0 hu _) hA) (Real.exp_pos _).le
  rw [b7]
  refine (b6.trans (b9.le.trans (mul_le_mul_of_nonneg_left b8 b10))).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)

/-- Gaps and sizes of the rotated configuration. -/
lemma geom {n : ℕ} (x : Points n) (r : ℝ) {e : Space} (he : ‖e‖ = 1) {σ0 : Equiv.Perm (Fin n)} {δ B : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1)
    (hgp : ∀ i j, i < j → δ ≤ rt r e (x.ofLp (σ0 j)) - rt r e (x.ofLp (σ0 i))) (hB0 : 0 ≤ B) (hB : ∀ i, 4 * ‖x.ofLp i‖ ≤ B)
    {y : Spacetime} (hy : 2 * (B + 1) ≤ ‖y‖) (hyt : rt r e y ≤ -(‖y‖ / 2)) {τ : Fin (n + 1) → ℝ} {Y : Fin (n + 1) → Space}
    (t0 : τ 0 = rt r e y) (t1 : ∀ i : Fin n, τ i.succ = rt r e (x.ofLp (σ0 i)))
    (Y0 : Y 0 = rs r e y) (Y1 : ∀ i : Fin n, Y i.succ = rs r e (x.ofLp (σ0 i))) :
    (∀ i j, i < j → δ ≤ τ j - τ i) ∧ (∀ i : Fin n, ‖y‖ / 2 - B ≤ τ i.succ - τ 0) ∧ ‖τ‖ ≤ B + 4 * ‖y‖ ∧ ‖Y‖ ≤ B + 4 * ‖y‖ := by
  have hx : ∀ i, |rt r e (x.ofLp i)| ≤ B := fun i => (rt_le r he _).1.trans (hB i)
  have hw : ∀ i, ‖y‖ / 2 - B ≤ rt r e (x.ofLp i) - rt r e y := fun i => by linarith [(abs_le.1 (hx i)).1]
  have hyn := norm_nonneg y
  refine ⟨fun i j => ?_, fun i => by rw [t0, t1]; exact hw _, ?_, ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) j
    · intro h; exact absurd h (Fin.not_lt_zero i)
    · refine Fin.cases ?_ (fun i => ?_) i
      · intro _
        rw [t0, t1]
        linarith [hw (σ0 j), hδ.2]
      · intro h
        rw [t1, t1]
        exact hgp i j (Fin.succ_lt_succ_iff.1 h)
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [t0, Real.norm_eq_abs]; linarith [(rt_le r he y).1]
    · rw [t1, Real.norm_eq_abs]; linarith [hx (σ0 i)]
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [Y0]; linarith [(rt_le r he y).2]
    · rw [Y1]; linarith [(rt_le r he (x.ofLp (σ0 i))).2, hB (σ0 i)]

/-- The decay in the cone of directions which one rotation turns to negative times. -/
lemma one_dir (hU : T.Reconstructed) (hgr : ∀ n (v : Fin n → T.Tag), Gr (T.continuation v)) (a : T.Tag)
    (hm : ∀ f, inner ℂ T.theory.fields.vacuum.1 (T.theory.fields.field (lb T a) f T.theory.fields.vacuum).1 = 0)
    (hgap : ∃ k : ℕ, ∀ f, T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / (k + 1 : ℝ)}
      (T.theory.fields.field (T.theory.adjointLabel (lb T a)) f T.theory.fields.vacuum).1 = 0)
    {n : ℕ} (f : Fin n → T.Tag) (x : Points n) (r : ℝ) {e : Space} (he : ‖e‖ = 1)
    (hinj : Function.Injective fun i => rt r e (x.ofLp i)) :
    ∃ M ρ : ℝ, ∀ y : Spacetime, ρ ≤ ‖y‖ → rt r e y ≤ -(‖y‖ / 2) →
      ‖T.correlation (some T.selected) (Fin.cons a f) (WithLp.toLp 2 (Fin.cons y x.ofLp))‖ ≤ M * (1 + ‖y‖) ^ (-5 : ℝ) := by
  classical
  obtain ⟨σ0, hσ0⟩ := sorted hinj
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.Perm.decomposeFin.symm (0, σ0)
  have s0 : σ 0 = 0 := Equiv.Perm.decomposeFin_symm_apply_zero 0 σ0
  have ss : ∀ i : Fin n, σ i.succ = (σ0 i).succ := fun i => by
    have := Equiv.Perm.decomposeFin_symm_apply_succ σ0 0 i
    rw [Equiv.swap_self] at this
    exact this
  obtain ⟨m, c, F, hF, hsum⟩ := rot_corr T hU hgr a hm hgap f r he σ s0
  clear_value σ
  choose A K b hA hb hAK using hF
  obtain ⟨δ, hδ, hgp⟩ := gap_of hσ0
  let B : ℝ := ∑ i, 4 * ‖x.ofLp i‖
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => by positivity
  have hB : ∀ i, 4 * ‖x.ofLp i‖ ≤ B := fun i => Finset.single_le_sum (f := fun i => 4 * ‖x.ofLp i‖) (fun _ _ => by positivity) (Finset.mem_univ i)
  choose E hE0 hE using fun j => expo (K j + 5) (c := b j / 2) (half_pos (hb j))
  let Q : ℝ := (1 + 2 * B + 8) / δ
  have hQ : 0 ≤ Q := div_nonneg (by positivity) hδ.1.le
  refine ⟨∑ j, ‖c j‖ * |A j * Q ^ K j * Real.exp (b j * B) * E j|, 2 * (B + 1), fun y hy hyt => ?_⟩
  let p := tx (n + 1) (WithLp.toLp 2 (Fin.cons (α := fun _ => Spacetime) y x.ofLp))
  have p0 : (Rr e r p).1 0 = rt r e y ∧ (Rr e r p).2 0 = rs r e y := ⟨rfl, rfl⟩
  have p1 : ∀ i : Fin n, (Rr e r p).1 i.succ = rt r e (x.ofLp i) ∧ (Rr e r p).2 i.succ = rs r e (x.ofLp i) := fun i => ⟨rfl, rfl⟩
  obtain ⟨hτ, hw, b1, b2⟩ := geom x r he hδ hgp hB0 hB hy hyt (τ := (Rr e r p).1 ∘ σ) (Y := (Rr e r p).2 ∘ σ)
    ((congrArg _ s0).trans p0.1) (fun i => (congrArg _ (ss i)).trans (p1 _).1) ((congrArg _ s0).trans p0.2)
    (fun i => (congrArg _ (ss i)).trans (p1 _).2)
  have hmono : StrictMono ((Rr e r p).1 ∘ σ) := fun i j hij => by linarith [hτ i j hij, hδ.1]
  have e1 : T.correlation (some T.selected) (Fin.cons a f) (WithLp.toLp 2 (Fin.cons y x.ofLp)) =
      ∑ j, c j * F j ((Rr e r p).1 ∘ σ, (Rr e r p).2 ∘ σ) := by
    rw [← hsum p hmono]
    congr 1
    exact ((tx (n + 1)).symm_apply_apply _).symm
  rw [e1, Finset.sum_mul]
  generalize (Rr e r p).1 ∘ σ = τ at *
  generalize (Rr e r p).2 ∘ σ = Y at *
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  have hyn := norm_nonneg y
  have b3 := hAK j τ δ hδ hτ Y (‖y‖ / 2 - B) hw
  have b4 : (1 + ‖τ‖ + ‖Y‖) / δ ≤ Q * (1 + ‖y‖) := by
    simp only [Q]
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hδ.1.le
    nlinarith
  have b5 : (0 : ℝ) ≤ (1 + ‖τ‖ + ‖Y‖) / δ := div_nonneg (by positivity) hδ.1.le
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (b3.trans (est (K j) (hA j) hQ hyn (hE j ‖y‖ hyn) b5 b4)) (norm_nonneg _)

/-- **Decay of the Euclidean correlations.** -/
theorem eucl_decay (hU : T.Reconstructed) (hgr : ∀ n (v : Fin n → T.Tag), Gr (T.continuation v)) (a : T.Tag)
    (hm : ∀ f, inner ℂ T.theory.fields.vacuum.1 (T.theory.fields.field (lb T a) f T.theory.fields.vacuum).1 = 0)
    (hgap : ∃ k : ℕ, ∀ f, T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / (k + 1 : ℝ)}
      (T.theory.fields.field (T.theory.adjointLabel (lb T a)) f T.theory.fields.vacuum).1 = 0)
    {n : ℕ} (f : Fin n → T.Tag) (x : Points n) (hx : x ∈ WilsonFamily.separated n) :
    ∃ M ρ : ℝ, ∀ y : Spacetime, ρ ≤ ‖y‖ →
      ‖T.correlation (some T.selected) (Fin.cons a f) (WithLp.toLp 2 (Fin.cons y x.ofLp))‖ ≤ M * (1 + ‖y‖) ^ (-5 : ℝ) := by
  classical
  obtain ⟨F, hF1, hF2⟩ := dirs (fun p : {p : Fin n × Fin n // p.1 ≠ p.2} => x.ofLp p.1.1 - x.ofLp p.1.2)
    fun p h => p.2 ((sep_iff x).1 hx (sub_eq_zero.1 h))
  have h1 : ∀ k ∈ F, ∃ M ρ : ℝ, ∀ y : Spacetime, ρ ≤ ‖y‖ → rt k.1 k.2 y ≤ -(‖y‖ / 2) →
      ‖T.correlation (some T.selected) (Fin.cons a f) (WithLp.toLp 2 (Fin.cons y x.ofLp))‖ ≤ M * (1 + ‖y‖) ^ (-5 : ℝ) := fun k hk =>
    one_dir T hU hgr a hm hgap f x k.1 (hF1 k hk).1 fun i j hij => by
      by_contra h
      refine (hF1 k hk).2 ⟨(i, j), h⟩ ?_
      have h2 : rt k.1 k.2 (x.ofLp i) = rt k.1 k.2 (x.ofLp j) := hij
      unfold rt at h2
      rw [t_sub, s_sub, inner_sub_right]
      linear_combination h2
  choose! M ρ hM using h1
  refine ⟨∑ k ∈ F, |M k|, 1 + ∑ k ∈ F, |ρ k|, fun y hy => ?_⟩
  have h2 : 0 ≤ ∑ k ∈ F, |ρ k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨k, hk, hky⟩ := hF2 y (norm_pos_iff.1 (by linarith))
  refine (hM k hk y ?_ hky).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  · have := Finset.single_le_sum (f := fun k => |ρ k|) (fun _ _ => abs_nonneg _) hk
    have := le_abs_self (ρ k)
    simp only at *
    linarith
  · exact (le_abs_self _).trans (Finset.single_le_sum (f := fun k => |M k|) (fun _ _ => abs_nonneg _) hk)

end Assemble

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

section Wedge

/-- Two holomorphic halves agreeing on the real line glue. -/
lemma half {u v : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D) (hu : DifferentiableOn ℂ u (D ∩ {w | 0 ≤ w.im}))
    (hv : DifferentiableOn ℂ v (D ∩ {w | w.im ≤ 0})) (h : ∀ s : ℝ, (s : ℂ) ∈ D → u s = v s) :
    DifferentiableOn ℂ (fun w => if 0 ≤ w.im then u w else v w) D := by
  intro w hw
  have hDw := hD.mem_nhds hw
  refine DifferentiableAt.differentiableWithinAt ?_
  rcases lt_trichotomy w.im 0 with h1 | h1 | h1
  · have o : {w : ℂ | w.im < 0} ∈ 𝓝 w := (isOpen_lt Complex.continuous_im continuous_const).mem_nhds h1
    have h2 := (hv w ⟨hw, h1.le⟩).differentiableAt (by
      filter_upwards [hDw, o] with z a b using ⟨a, le_of_lt b⟩)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [o] with z hz using if_neg (not_le.2 hz)
  · have hwr : w = ((w.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h1)
    have huv : u w = v w := by rw [hwr]; exact h _ (hwr ▸ hw)
    have d1 := (hu w ⟨hw, h1.ge⟩).hasDerivWithinAt
    have d2 := (hv w ⟨hw, h1.le⟩).hasDerivWithinAt
    let R : Set ℂ := D ∩ {w | w.im = 0}
    have acc : UniqueDiffWithinAt ℂ R w := by
      rw [uniqueDiffWithinAt_iff_accPt, accPt_iff_frequently]
      have t : Tendsto (fun s : ℝ => w + (s : ℂ)) (𝓝[>] 0) (𝓝 w) := by
        have : Continuous fun s : ℝ => w + (s : ℂ) := by fun_prop
        have := this.tendsto 0
        rw [Complex.ofReal_zero, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine t.frequently (Eventually.frequently ?_)
      filter_upwards [self_mem_nhdsWithin, t.eventually hDw] with s hs hs2
      have hs' : (0 : ℝ) < s := hs
      refine ⟨fun h3 => ?_, hs2, ?_⟩
      · have : (s : ℂ) = 0 := by simpa using h3
        exact hs'.ne' (by exact_mod_cast this)
      · change (w + (s : ℂ)).im = 0; simp [h1]
    have r1 : R ⊆ D ∩ {w | 0 ≤ w.im} := fun z hz => ⟨hz.1, (show z.im = 0 from hz.2).ge⟩
    have r2 : R ⊆ D ∩ {w | w.im ≤ 0} := fun z hz => ⟨hz.1, (show z.im = 0 from hz.2).le⟩
    have e := acc.eq_deriv _ (d1.mono r1) ((d2.mono r2).congr (fun z hz => by
        have hz2 : z.im = 0 := hz.2
        have : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using hz2)
        rw [this]; exact h _ (this ▸ hz.1)) huv)
    let g : ℂ → ℂ := fun w => if 0 ≤ w.im then u w else v w
    have g1 : HasDerivWithinAt g (derivWithin u (D ∩ {w | 0 ≤ w.im}) w) (D ∩ {w | 0 ≤ w.im}) w :=
      d1.congr (fun z hz => if_pos hz.2) (if_pos h1.ge)
    have g2 : HasDerivWithinAt g (derivWithin u (D ∩ {w | 0 ≤ w.im}) w) (D ∩ {w | w.im ≤ 0}) w := by
      rw [e]
      refine d2.congr (fun z hz => ?_) ((if_pos h1.ge).trans huv)
      by_cases h3 : 0 ≤ z.im
      · have hz2 : z.im = 0 := le_antisymm hz.2 h3
        have : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using hz2)
        refine (if_pos h3).trans ?_
        rw [this]; exact h _ (this ▸ hz.1)
      · exact if_neg h3
    exact ((g1.union g2).hasDerivAt (by
      filter_upwards [hDw] with z hz
      rcases le_total 0 z.im with h3 | h3
      · exact Or.inl ⟨hz, h3⟩
      · exact Or.inr ⟨hz, h3⟩)).differentiableAt
  · have o : {w : ℂ | 0 < w.im} ∈ 𝓝 w := (isOpen_lt continuous_const Complex.continuous_im).mem_nhds h1
    have h2 := (hu w ⟨hw, h1.le⟩).differentiableAt (by
      filter_upwards [hDw, o] with z a b using ⟨a, le_of_lt b⟩)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [o] with z hz using if_pos (le_of_lt hz)

lemma uni_up (z : ℂ) (hz : 0 ≤ z.im) : UniqueDiffWithinAt ℂ {w : ℂ | 0 ≤ w.im} z := by
  rw [uniqueDiffWithinAt_iff_accPt, accPt_iff_frequently]
  have t : Tendsto (fun s : ℝ => z + (s : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 z) := by
    have : Continuous fun s : ℝ => z + (s : ℂ) * Complex.I := by fun_prop
    have := this.tendsto 0
    rw [Complex.ofReal_zero, zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine t.frequently (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : (0 : ℝ) < s := hs
  refine ⟨fun h => ?_, ?_⟩
  · have := congrArg Complex.im h
    simp at this; exact hs'.ne' this
  · change 0 ≤ (z + (s : ℂ) * Complex.I).im
    simp; linarith

lemma uni_dn (z : ℂ) (hz : z.im ≤ 0) : UniqueDiffWithinAt ℂ {w : ℂ | w.im ≤ 0} z := by
  rw [uniqueDiffWithinAt_iff_accPt, accPt_iff_frequently]
  have t : Tendsto (fun s : ℝ => z - (s : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 z) := by
    have : Continuous fun s : ℝ => z - (s : ℂ) * Complex.I := by fun_prop
    have := this.tendsto 0
    rw [Complex.ofReal_zero, zero_mul, sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine t.frequently (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : (0 : ℝ) < s := hs
  refine ⟨fun h => ?_, ?_⟩
  · have := congrArg Complex.im h
    simp at this; exact hs'.ne' this
  · change (z - (s : ℂ) * Complex.I).im ≤ 0
    simp; linarith

/-- Two functions, holomorphic above and below a real interval on which they agree, one of them decaying:
the value in the middle is small. -/
lemma wedge {F1 F2 Θ1 Θ2 : ℂ → ℂ} {M c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) (hM : 0 ≤ M)
    (h1 : ∀ z : ℂ, 0 ≤ z.im → HasDerivWithinAt Θ1 (F1 z) {w | 0 ≤ w.im} z)
    (h2 : ∀ z : ℂ, z.im ≤ 0 → HasDerivWithinAt Θ2 (F2 z) {w | w.im ≤ 0} z)
    (b1 : ∀ z : ℂ, 0 ≤ z.im → ‖F1 z‖ ≤ M) (b2 : ∀ z : ℂ, z.im ≤ 0 → ‖F2 z‖ ≤ M * Real.exp (c * z.im))
    (he : ∀ t : ℝ, |t| < ρ → F1 t = F2 t) : ‖F1 0‖ ≤ M * Real.exp (-(c * ρ / 8)) := by
  let u : ℂ → ℂ := fun z => Θ1 z - Θ1 0
  let v : ℂ → ℂ := fun z => Θ2 z - Θ2 0
  let D : Set ℂ := ball 0 ρ
  have hu : ∀ z : ℂ, 0 ≤ z.im → HasDerivWithinAt u (F1 z) {w | 0 ≤ w.im} z := fun z hz => (h1 z hz).sub_const _
  have hv : ∀ z : ℂ, z.im ≤ 0 → HasDerivWithinAt v (F2 z) {w | w.im ≤ 0} z := fun z hz => (h2 z hz).sub_const _
  have huv : ∀ s : ℝ, (s : ℂ) ∈ D → u s = v s := by
    intro s hs
    have hs' : |s| < ρ := by simpa [D] using hs
    have d : ∀ t ∈ Ioo (-ρ) ρ, HasDerivWithinAt (fun t : ℝ => u t - v t) (0 : ℂ) (Ioo (-ρ) ρ) t := fun t ht => by
      have e1 : HasDerivAt (fun t : ℝ => u t) (F1 t) t := by
        have := (hu t (by simp)).comp_hasDerivAt t (Complex.ofRealCLM.hasDerivAt (x := t)) (Eventually.of_forall fun s => by
          change 0 ≤ ((s : ℝ) : ℂ).im; simp)
        simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] at this
        exact this
      have e2 : HasDerivAt (fun t : ℝ => v t) (F2 t) t := by
        have := (hv t (by simp)).comp_hasDerivAt t (Complex.ofRealCLM.hasDerivAt (x := t)) (Eventually.of_forall fun s => by
          change ((s : ℝ) : ℂ).im ≤ 0; simp)
        simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] at this
        exact this
      have e3 := e1.sub e2
      rw [he t (abs_lt.2 ht), sub_self] at e3
      exact e3.hasDerivWithinAt
    have := (convex_Ioo (-ρ) ρ).norm_image_sub_le_of_norm_hasDerivWithin_le d (C := 0) (fun t _ => by rw [norm_zero])
      (show (0 : ℝ) ∈ Ioo (-ρ) ρ from ⟨by linarith, hρ⟩) (abs_lt.1 hs')
    rw [zero_mul, norm_le_zero_iff] at this
    simp only [Complex.ofReal_zero, u, v, sub_self, sub_zero] at this
    exact sub_eq_zero.1 this
  let G : ℂ → ℂ := fun w => if 0 ≤ w.im then u w else v w
  have hG : DifferentiableOn ℂ G D := half isOpen_ball
    (fun z hz => ((hu z hz.2).mono inter_subset_right).differentiableWithinAt)
    (fun z hz => ((hv z hz.2).mono inter_subset_right).differentiableWithinAt) huv
  have hGa : ∀ z ∈ D, HasDerivAt G (deriv G z) z := fun z hz => (hG.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have e1 : ∀ z ∈ D, 0 ≤ z.im → deriv G z = F1 z := fun z hz h0 =>
    (uni_up z h0).eq_deriv _ (hGa z hz).hasDerivWithinAt ((hu z h0).congr (fun w hw => if_pos hw) (if_pos h0))
  have e2 : ∀ z ∈ D, z.im ≤ 0 → deriv G z = F2 z := fun z hz h0 => by
    have hN : HasDerivWithinAt G (deriv G z) ({w : ℂ | w.im ≤ 0} ∩ D) z := (hGa z hz).hasDerivWithinAt
    have g0 : ∀ w ∈ {w : ℂ | w.im ≤ 0} ∩ D, G w = v w := fun w hw => by
      by_cases h3 : 0 ≤ w.im
      · have h4 : w.im = 0 := le_antisymm hw.1 h3
        have : w = ((w.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h4)
        refine (if_pos h3).trans ?_
        rw [this]; exact huv _ (this ▸ hw.2)
      · exact if_neg h3
    exact ((uni_dn z h0).inter (isOpen_ball.mem_nhds hz)).eq_deriv _ hN
      (((hv z h0).mono inter_subset_left).congr g0 (g0 z ⟨h0, hz⟩))
  let r := ρ / 2
  have hr : 0 < r := half_pos hρ
  let κ := c * r / 4
  let q : ℂ → ℂ := fun z => Complex.I * (c / 2 : ℝ) * z + ((κ : ℝ) : ℂ) - ((κ / r ^ 2 : ℝ) : ℂ) * z ^ 2
  have hq : ∀ z : ℂ, (q z).re = -(c / 2 * z.im) + κ - κ / r ^ 2 * (z.re ^ 2 - z.im ^ 2) := fun z => by
    simp only [q, Complex.sub_re, Complex.add_re, Complex.ofReal_re, pow_two, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im]
    ring
  have hrD : closedBall (0 : ℂ) r ⊆ D := closedBall_subset_ball (by simp only [r]; linarith)
  have hK : DiffContOnCl ℂ (fun z => deriv G z * Complex.exp (q z)) (ball 0 r) := by
    refine DifferentiableOn.diffContOnCl ?_
    have hq' : Differentiable ℂ fun z => Complex.exp (q z) := by simp only [q]; fun_prop
    exact ((hG.deriv isOpen_ball).mono (closure_ball_subset_closedBall.trans hrD)).mul hq'.differentiableOn
  have key := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hK (C := M) (fun z hz => by
    rw [frontier_ball _ hr.ne'] at hz
    have hzr : ‖z‖ = r := by simpa using hz
    have hzD : z ∈ D := hrD (sphere_subset_closedBall hz)
    have h5 : z.re ^ 2 + z.im ^ 2 = r ^ 2 := by
      rw [← hzr, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have h6 : (q z).re = -(c / 2 * z.im) + c / 2 * (z.im ^ 2 / r) := by
      rw [hq]
      have : z.re ^ 2 = r ^ 2 - z.im ^ 2 := by linarith
      rw [this]; simp only [κ]; field_simp; ring
    have h7 : |z.im| ≤ r := hzr ▸ Complex.abs_im_le_norm z
    have h8 : z.im ^ 2 / r ≤ |z.im| := by
      rw [div_le_iff₀ hr, ← sq_abs, sq]; exact mul_le_mul_of_nonneg_left h7 (abs_nonneg _)
    rw [norm_mul, Complex.norm_exp, h6]
    rcases le_total 0 z.im with h9 | h9
    · rw [e1 z hzD h9]
      rw [abs_of_nonneg h9] at h8
      calc _ ≤ M * Real.exp 0 := mul_le_mul (b1 z h9) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_nonneg _) hM
        _ = M := by rw [Real.exp_zero, mul_one]
    · rw [e2 z hzD h9]
      rw [abs_of_nonpos h9] at h8
      calc _ ≤ M * Real.exp (c * z.im) * Real.exp (-(c / 2 * z.im) + c / 2 * (z.im ^ 2 / r)) :=
            mul_le_mul_of_nonneg_right (b2 z h9) (Real.exp_nonneg _)
        _ = M * Real.exp (c * z.im + (-(c / 2 * z.im) + c / 2 * (z.im ^ 2 / r))) := by rw [mul_assoc, ← Real.exp_add]
        _ ≤ M * Real.exp 0 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hM
        _ = M := by rw [Real.exp_zero, mul_one]) (z := 0) (subset_closure (mem_ball_self hr))
  have h0D : (0 : ℂ) ∈ D := mem_ball_self hρ
  rw [norm_mul, Complex.norm_exp, hq, e1 0 h0D (by simp)] at key
  have h9 : -(c / 2 * (0 : ℂ).im) + κ - κ / r ^ 2 * ((0 : ℂ).re ^ 2 - (0 : ℂ).im ^ 2) = c * ρ / 8 := by
    simp [κ, r]; ring
  rw [h9] at key
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact key

end Wedge

section Transform
variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [IsFiniteMeasure ν] {s : E → ℝ}

def eeq (q : ℝ) (z : ℂ) : ℂ := Complex.exp (Complex.I * z * q)
def gg (q : ℝ) (z : ℂ) : ℂ := if q = 0 then z else (Complex.exp (Complex.I * z * q) - 1) / (Complex.I * q)

lemma eeq_norm (q : ℝ) (z : ℂ) : ‖eeq q z‖ = Real.exp (-(z.im * q)) := by
  rw [eeq, Complex.norm_exp, Complex.re_mul_ofReal]
  simp

lemma gg_deriv (q : ℝ) (z : ℂ) : HasDerivAt (gg q) (eeq q z) z := by
  by_cases h : q = 0
  · subst h
    have e : gg 0 = fun z => z := funext fun z => if_pos rfl
    rw [e]
    have h1 : eeq 0 z = 1 := by simp [eeq]
    rw [h1]; exact hasDerivAt_id' z
  · have e : gg q = fun z => (Complex.exp (Complex.I * z * q) - 1) / (Complex.I * q) := funext fun z => if_neg h
    have hq : (q : ℂ) ≠ 0 := by exact_mod_cast h
    rw [e]
    have h1 : HasDerivAt (fun z : ℂ => Complex.I * z * q) (Complex.I * 1 * q) z :=
      ((hasDerivAt_id z).const_mul Complex.I).mul_const _
    have h2 := (h1.cexp.sub_const 1).div_const (Complex.I * q)
    refine h2.congr_deriv ?_
    rw [eeq]; field_simp [Complex.I_ne_zero]

lemma gg_lip {q : ℝ} (hq : 0 ≤ q) {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 ≤ w.im) : ‖gg q w - gg q z‖ ≤ 1 * ‖w - z‖ := by
  have hc : Convex ℝ {w : ℂ | 0 ≤ w.im} := (convex_Ici (0 : ℝ)).linear_preimage Complex.imCLM.toLinearMap
  refine hc.norm_image_sub_le_of_norm_hasDerivWithin_le (fun x _ => (gg_deriv q x).hasDerivWithinAt) (fun x hx => ?_) hz hw
  rw [eeq_norm, Real.exp_le_one_iff]
  have : 0 ≤ x.im := hx
  nlinarith [mul_nonneg this hq]

lemma gg_zero (q : ℝ) : gg q 0 = 0 := by unfold gg; split_ifs <;> simp

lemma gg_meas (hs : Measurable s) (z : ℂ) : Measurable fun p => gg (s p) z := by
  unfold gg
  exact Measurable.ite (hs (measurableSet_singleton 0)) measurable_const (by fun_prop)

lemma eeq_meas (hs : Measurable s) (z : ℂ) : Measurable fun p => eeq (s p) z := by unfold eeq; fun_prop

lemma PP_deriv (hs : Measurable s) (h0 : ∀ᵐ p ∂ν, 0 ≤ s p) {h : E → ℂ} (hh : Measurable h) (h1' : ∀ p, ‖h p‖ ≤ 1)
    {z : ℂ} (hz : 0 ≤ z.im) :
    HasDerivWithinAt (fun z => ∫ p, h p * gg (s p) z ∂ν) (∫ p, h p * eeq (s p) z ∂ν) {w | 0 ≤ w.im} z := by
  have hi : ∀ w : ℂ, 0 ≤ w.im → Integrable (fun p => h p * gg (s p) w) ν := fun w hw => by
    refine Integrable.of_bound (hh.mul (gg_meas hs w)).aestronglyMeasurable (1 * ‖w - 0‖) ?_
    filter_upwards [h0] with p hp
    have := gg_lip hp (z := 0) (w := w) (by simp) hw
    rw [gg_zero, sub_zero] at this
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h1' p)).trans this
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have h1 : Tendsto (fun w => ∫ p, h p * slope (gg (s p)) z w ∂ν) (𝓝[{w | 0 ≤ w.im} \ {z}] z) (𝓝 (∫ p, h p * eeq (s p) z ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_ (integrable_const _) ?_
    · refine Eventually.of_forall fun w => ?_
      simp only [slope_def_field]
      exact (hh.mul (((gg_meas hs w).sub (gg_meas hs z)).div_const _)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with w hw
      filter_upwards [h0] with p hp
      rw [norm_mul, slope_def_field, norm_div]
      exact (mul_le_of_le_one_left (div_nonneg (norm_nonneg _) (norm_nonneg _)) (h1' p)).trans
        (div_le_of_le_mul₀ (norm_nonneg _) zero_le_one (gg_lip hp hz hw.1))
    · refine Eventually.of_forall fun p => ?_
      exact (hasDerivWithinAt_iff_tendsto_slope.1 (gg_deriv (s p) z).hasDerivWithinAt).const_mul _
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  simp only [slope_def_field, mul_div_assoc', mul_sub]
  rw [integral_div, integral_sub (hi w hw.1) (hi z hz)]

lemma EE_bd {h : E → ℂ} (h1' : ∀ p, ‖h p‖ ≤ 1) {m : ℝ} (h0 : ∀ᵐ p ∂ν, m ≤ s p) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖∫ p, h p * eeq (s p) z ∂ν‖ ≤ ν.real univ * Real.exp (-(m * z.im)) := by
  refine (norm_integral_le_of_norm_le (integrable_const (Real.exp (-(m * z.im)))) ?_).trans ?_
  · filter_upwards [h0] with p hp
    rw [norm_mul, eeq_norm]
    exact (mul_le_of_le_one_left (Real.exp_nonneg _) (h1' p)).trans
      (Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_right hp hz]))
  · rw [integral_const, smul_eq_mul]

end Transform

section Arc
open scoped Real
/-- Jensen's inequality for the positive logarithm. -/
lemma jensen_posLog {F : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hF : AnalyticOnNhd ℂ F (closedBall 0 r)) (h0 : F 0 ≠ 0) :
    Real.log ‖F 0‖ ≤ Real.circleAverage (fun z => Real.posLog ‖F z‖) 0 r := by
  have hF' : AnalyticOnNhd ℂ F (closedBall 0 |r|) := by rwa [abs_of_pos hr]
  have hj := hF'.circleAverage_log_norm hr.ne' h0
  have hn : 0 ≤ ∑ᶠ u, (MeromorphicOn.divisor F (closedBall 0 |r|) u : ℝ) *
      Real.log (r * ‖(0 : ℂ) - u‖⁻¹) := by
    refine finsum_nonneg fun u => ?_
    by_cases hu : u ∈ closedBall (0 : ℂ) |r|
    · refine mul_nonneg (by exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hF' u) ?_
      rcases eq_or_ne u 0 with rfl | hne
      · simp
      · have hp : 0 < ‖(0 : ℂ) - u‖ := by simpa using hne
        apply Real.log_nonneg
        rw [← div_eq_mul_inv, one_le_div hp]
        simpa [abs_of_pos hr] using hu
    · simp [hu]
  have h1 : Real.log ‖F 0‖ ≤ Real.circleAverage (fun z => Real.log ‖F z‖) 0 r := by
    rw [hj]
    linarith
  refine h1.trans (Real.circleAverage_mono ?_ ?_ fun z _ => le_max_right 0 _)
  · exact (hF'.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  · apply ContinuousOn.circleIntegrable hr.le
    exact Real.continuous_posLog.comp_continuousOn
      ((hF.continuousOn.mono sphere_subset_closedBall).norm)

/-- Jensen's inequality up to the unit circle, for a bounded function that may fail to
extend continuously at `1` and `-1`. -/
lemma jensen_boundary {F : ℂ → ℂ} {M : ℝ} (hd : DifferentiableOn ℂ F (ball 0 1))
    (hc : ContinuousOn F (closedBall 0 1 \ {1, -1})) (hM : ∀ w ∈ closedBall (0 : ℂ) 1, ‖F w‖ ≤ M)
    (h0 : F 0 ≠ 0) :
    Real.log ‖F 0‖ ≤ (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, Real.posLog ‖F (circleMap 0 1 θ)‖ := by
  let r : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hr0 : ∀ n, 0 < r n := fun n => by
    have : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    simp only [r]
    linarith
  have hr1 : ∀ n, r n < 1 := fun n => by
    have : 0 < 1 / ((n : ℝ) + 2) := by positivity
    simp only [r]
    linarith
  have hrl : Tendsto r atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop))
    simpa [r] using h
  have hmem : ∀ n θ, circleMap 0 (r n) θ ∈ ball (0 : ℂ) 1 := fun n θ => by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos (hr0 n)]
    exact hr1 n
  have hnice : ∀ w ∈ ball (0 : ℂ) 1, w ∈ closedBall (0 : ℂ) 1 \ {1, -1} := by
    intro w hw
    refine ⟨ball_subset_closedBall hw, ?_⟩
    rintro (h | h) <;> · rw [h] at hw; simp at hw
  have hj : ∀ n, Real.log ‖F 0‖ ≤
      (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, Real.posLog ‖F (circleMap 0 (r n) θ)‖ := by
    intro n
    exact jensen_posLog (hr0 n)
      ((hd.analyticOnNhd isOpen_ball).mono (closedBall_subset_ball (hr1 n))) h0
  have hbad : ∀ᵐ θ : ℝ, circleMap 0 1 θ ∈ closedBall (0 : ℂ) 1 \ {1, -1} := by
    have hcount : ({θ : ℝ | circleMap 0 1 θ ∈ ({1, -1} : Set ℂ)}).Countable := by
      refine (Set.countable_range fun n : ℤ => (n : ℝ) * π).mono ?_
      intro θ hθ
      have hs : Real.sin θ = 0 := by
        have him := congrArg Complex.im (show circleMap 0 1 θ = Complex.exp (θ * Complex.I) by
          simp [circleMap])
        rw [Complex.exp_ofReal_mul_I_im] at him
        rw [← him]
        rcases hθ with h | h
        · rw [h]; simp
        · rw [h]; simp
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hs
      exact ⟨n, hn⟩
    filter_upwards [hcount.ae_notMem volume] with θ hθ
    exact ⟨by simp [circleMap], hθ⟩
  have hlim : Tendsto (fun n => ∫ θ in (0 : ℝ)..2 * π, Real.posLog ‖F (circleMap 0 (r n) θ)‖)
      atTop (𝓝 (∫ θ in (0 : ℝ)..2 * π, Real.posLog ‖F (circleMap 0 1 θ)‖)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => Real.posLog M) ?_ ?_ intervalIntegrable_const ?_
    · refine Eventually.of_forall fun n => ?_
      have : Continuous fun θ => Real.posLog ‖F (circleMap 0 (r n) θ)‖ :=
        Real.continuous_posLog.comp (continuous_norm.comp
          (hd.continuousOn.comp_continuous (continuous_circleMap 0 (r n)) (hmem n)))
      exact this.aestronglyMeasurable
    · refine Eventually.of_forall fun n => Eventually.of_forall fun θ _ => ?_
      rw [Real.norm_of_nonneg Real.posLog_nonneg]
      exact Real.posLog_le_posLog (norm_nonneg _) (hM _ (ball_subset_closedBall (hmem n θ)))
    · filter_upwards [hbad] with θ hθ _
      have h1 : Tendsto (fun n => circleMap 0 (r n) θ) atTop
          (𝓝[closedBall (0 : ℂ) 1 \ {1, -1}] (circleMap 0 1 θ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => hnice _ (hmem n θ)⟩
        have : Continuous fun ρ : ℝ => circleMap 0 ρ θ := by
          unfold circleMap
          fun_prop
        exact (this.tendsto 1).comp hrl
      exact (Real.continuous_posLog.tendsto _).comp ((hc _ hθ).tendsto.comp h1).norm
  exact ge_of_tendsto' (hlim.const_mul _) hj

lemma cayley_re (w : ℂ) : ((1 + w) / (1 - w)).re =
    (1 - Complex.normSq w) / Complex.normSq (1 - w) := by
  rw [Complex.div_re, ← add_div]
  congr 1
  simp [Complex.normSq_apply]
  ring

lemma cayley_re' (w : ℂ) : ((1 - w) / (1 + w)).re =
    (1 - Complex.normSq w) / Complex.normSq (1 + w) := by
  have := cayley_re (-w)
  simpa [sub_eq_add_neg] using this

/-- The complexified plane wave, on the disk of complex unit directions. -/
def wave (R x y : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (-(R / 2 : ℂ) * (x * ((1 + w) / (1 - w)) + y * ((1 - w) / (1 + w))))

lemma wave_norm {R x y : ℝ} (hR : 0 ≤ R) (hx : 0 ≤ x) (hy : 0 ≤ y) {w : ℂ}
    (hw : w ∈ closedBall (0 : ℂ) 1) : ‖wave R x y w‖ ≤ 1 := by
  have h1 : 0 ≤ 1 - Complex.normSq w := by
    rw [mem_closedBall_zero_iff] at hw
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  have ha : 0 ≤ ((1 + w) / (1 - w)).re := by
    rw [cayley_re]
    exact div_nonneg h1 (Complex.normSq_nonneg _)
  have hb : 0 ≤ ((1 - w) / (1 + w)).re := by
    rw [cayley_re']
    exact div_nonneg h1 (Complex.normSq_nonneg _)
  rw [wave, Complex.norm_exp, Real.exp_le_one_iff]
  have he : (-(R / 2 : ℂ) * (x * ((1 + w) / (1 - w)) + y * ((1 - w) / (1 + w)))).re =
      -((R / 2) * (x * ((1 + w) / (1 - w)).re + y * ((1 - w) / (1 + w)).re)) := by
    have : (-(R / 2 : ℂ)) = ((-(R / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    ring
  rw [he]
  have := mul_nonneg (by linarith : (0 : ℝ) ≤ R / 2)
    (add_nonneg (mul_nonneg hx ha) (mul_nonneg hy hb))
  linarith

lemma wave_measurable {E : Type*} [MeasurableSpace E] {x y : E → ℝ} (hx : Measurable x)
    (hy : Measurable y) (R : ℝ) (w : ℂ) : Measurable fun p => wave R (x p) (y p) w := by
  unfold wave
  fun_prop

lemma wave_diff (R x y : ℝ) {w : ℂ} (h1 : 1 - w ≠ 0) (h2 : 1 + w ≠ 0) :
    HasDerivAt (wave R x y) (wave R x y w * (-(R / 2 : ℂ) *
      (x * deriv (fun w : ℂ => (1 + w) / (1 - w)) w +
        y * deriv (fun w : ℂ => (1 - w) / (1 + w)) w))) w := by
  have ha : DifferentiableAt ℂ (fun w : ℂ => (1 + w) / (1 - w)) w :=
    DifferentiableAt.div (by fun_prop) (by fun_prop) h1
  have hb : DifferentiableAt ℂ (fun w : ℂ => (1 - w) / (1 + w)) w :=
    DifferentiableAt.div (by fun_prop) (by fun_prop) h2
  exact (((ha.hasDerivAt.const_mul (x : ℂ)).add (hb.hasDerivAt.const_mul (y : ℂ))).const_mul
    (-(R / 2 : ℂ))).cexp

lemma ne_of_mem_disk {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1 \ {1, -1}) :
    1 - w ≠ 0 ∧ 1 + w ≠ 0 := by
  refine ⟨fun h => hw.2 (Or.inl (sub_eq_zero.1 h).symm), fun h => hw.2 (Or.inr ?_)⟩
  exact (neg_eq_of_add_eq_zero_right h).symm

lemma ball_nice {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : w ∈ closedBall (0 : ℂ) 1 \ {1, -1} := by
  refine ⟨ball_subset_closedBall hw, ?_⟩
  rintro (h | h) <;> · rw [h] at hw; simp at hw

section
/-- The boost parameter of a boundary direction. -/
def bp (θ : ℝ) : ℝ := -(((1 + circleMap 0 1 θ) / (1 - circleMap 0 1 θ)).im - (((1 + circleMap 0 1 θ) / (1 - circleMap 0 1 θ)).im)⁻¹) / 2

lemma bp_meas : Measurable bp := by
  have h : Measurable fun θ : ℝ => ((1 + circleMap 0 1 θ) / (1 - circleMap 0 1 θ)).im := by
    have := (continuous_circleMap 0 1).measurable
    exact Complex.measurable_im.comp ((measurable_const.add this).div (measurable_const.sub this))
  exact ((h.sub h.inv).neg).div_const _

/-- The rate on the arc of moderate boosts, zero elsewhere. -/
def kap (c θ : ℝ) : ℝ := if |bp θ| ≤ 3 / 4 then c else 0

lemma kap_meas (c : ℝ) : Measurable (kap c) :=
  Measurable.ite (measurableSet_le (continuous_abs.measurable.comp bp_meas) measurable_const) measurable_const measurable_const

lemma kap_bd {c : ℝ} (hc : 0 < c) (θ : ℝ) : 0 ≤ kap c θ ∧ kap c θ ≤ c := by
  unfold kap; split_ifs <;> constructor <;> linarith

lemma kap_int {c : ℝ} (hc : 0 < c) (a b : ℝ) : IntervalIntegrable (kap c) volume a b := by
  refine (intervalIntegrable_const (c := c)).mono_fun (kap_meas c).aestronglyMeasurable (Eventually.of_forall fun θ => ?_)
  change ‖kap c θ‖ ≤ ‖c‖
  rw [Real.norm_of_nonneg (kap_bd hc θ).1, Real.norm_of_nonneg hc.le]
  exact (kap_bd hc θ).2

lemma kap_pos {c : ℝ} (hc : 0 < c) : 0 < ∫ θ in (0 : ℝ)..2 * π, kap c θ := by
  have hw : circleMap 0 1 (π / 2) = Complex.I := by
    simp [circleMap, Complex.exp_pi_div_two_mul_I]
  have hn : (1 : ℂ) - Complex.I ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
  have hv : (1 + Complex.I) / (1 - Complex.I) = Complex.I := by
    rw [div_eq_iff hn, mul_sub, Complex.I_mul_I]; ring
  have hc1 : ContinuousAt (fun θ : ℝ => ((1 + circleMap 0 1 θ) / (1 - circleMap 0 1 θ)).im) (π / 2) := by
    have h := (continuous_circleMap 0 1).continuousAt (x := π / 2)
    refine Complex.continuous_im.continuousAt.comp ((continuousAt_const.add h).div (continuousAt_const.sub h) ?_)
    rw [hw]; exact hn
  have hc2 : ContinuousAt bp (π / 2) := by
    refine ((hc1.sub (hc1.inv₀ ?_)).neg).div_const _
    rw [hw, hv]; simp
  have h0 : bp (π / 2) = 0 := by unfold bp; rw [hw, hv]; simp
  have hN : ∀ᶠ θ in 𝓝 (π / 2), |bp θ| < 3 / 4 := by
    have := hc2.abs
    rw [ContinuousAt, h0, abs_zero] at this
    exact this.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 hN
  let d := min (ε / 2) 1
  have hd : 0 < d := lt_min (half_pos hε) one_pos
  have hd1 : d ≤ 1 := min_le_right _ _
  have hd2 : d ≤ ε / 2 := min_le_left _ _
  have hpi := Real.pi_gt_three
  calc 0 < ∫ θ in (π / 2)..(π / 2 + d), c := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring_nf; positivity
    _ = ∫ θ in (π / 2)..(π / 2 + d), kap c θ := by
        refine intervalIntegral.integral_congr fun θ hθ => ?_
        rw [uIcc_of_le (by linarith)] at hθ
        have : θ ∈ ball (π / 2) ε := by
          rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hθ.1])]; linarith [hθ.2]
        exact (if_pos (hb θ this).le).symm
    _ ≤ _ := intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
        (Eventually.of_forall fun θ => (kap_bd hc θ).1) (kap_int hc _ _)

variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [IsFiniteMeasure ν] {x y : E → ℝ}

lemma wave_int_diff (hx : Measurable x) (hy : Measurable y) (hx0 : ∀ᵐ p ∂ν, 0 ≤ x p)
    (hy0 : ∀ᵐ p ∂ν, 0 ≤ y p) {R : ℝ} (hR : 0 ≤ R) :
    DifferentiableOn ℂ (fun w => ∫ p, wave R (x p) (y p) w ∂ν) (ball 0 1) := by
  intro w₀ hw₀
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 isOpen_ball w₀ hw₀
  have hin : ∀ w ∈ ball w₀ (ε / 2), closedBall w (ε / 4) ⊆ ball (0 : ℂ) 1 := by
    intro w hw z hz
    apply hsub
    rw [mem_ball] at hw ⊢
    rw [mem_closedBall] at hz
    linarith [dist_triangle z w w₀]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν)
    (F := fun w p => wave R (x p) (y p) w)
    (F' := fun w p => wave R (x p) (y p) w * (-(R / 2 : ℂ) *
      (x p * deriv (fun w : ℂ => (1 + w) / (1 - w)) w +
        y p * deriv (fun w : ℂ => (1 - w) / (1 + w)) w)))
    (bound := fun _ => 1 / (ε / 4)) (ball_mem_nhds w₀ (half_pos hε)) ?_ ?_ ?_ ?_
    (integrable_const _) ?_).2.differentiableAt.differentiableWithinAt
  · exact Eventually.of_forall fun w => (wave_measurable hx hy R w).aestronglyMeasurable
  · refine Integrable.of_bound (wave_measurable hx hy R w₀).aestronglyMeasurable 1 ?_
    filter_upwards [hx0, hy0] with p h1 h2
    exact wave_norm hR h1 h2 (ball_subset_closedBall hw₀)
  · refine Measurable.aestronglyMeasurable ?_
    have := wave_measurable hx hy R w₀
    fun_prop
  · filter_upwards [hx0, hy0] with p h1 h2 w hw
    have hwin : w ∈ ball (0 : ℂ) 1 := hin w hw (mem_closedBall_self (by linarith))
    obtain ⟨n1, n2⟩ := ne_of_mem_disk (ball_nice hwin)
    rw [← (wave_diff R (x p) (y p) n1 n2).deriv]
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith) ?_ ?_
    · refine DifferentiableOn.diffContOnCl fun z hz => ?_
      have hz' : z ∈ ball (0 : ℂ) 1 := hin w hw (closure_ball_subset_closedBall hz)
      obtain ⟨m1, m2⟩ := ne_of_mem_disk (ball_nice hz')
      exact (wave_diff R (x p) (y p) m1 m2).differentiableAt.differentiableWithinAt
    · intro z hz
      exact wave_norm hR h1 h2 (ball_subset_closedBall (hin w hw (sphere_subset_closedBall hz)))
  · refine Eventually.of_forall fun p w hw => ?_
    have hwin : w ∈ ball (0 : ℂ) 1 := hin w hw (mem_closedBall_self (by linarith))
    obtain ⟨n1, n2⟩ := ne_of_mem_disk (ball_nice hwin)
    exact wave_diff R (x p) (y p) n1 n2

lemma wave_int_cont (hx : Measurable x) (hy : Measurable y) (hx0 : ∀ᵐ p ∂ν, 0 ≤ x p)
    (hy0 : ∀ᵐ p ∂ν, 0 ≤ y p) {R : ℝ} (hR : 0 ≤ R) :
    ContinuousOn (fun w => ∫ p, wave R (x p) (y p) w ∂ν) (closedBall 0 1 \ {1, -1}) := by
  intro w hw
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_
    (integrable_const _) ?_
  · exact Eventually.of_forall fun w => (wave_measurable hx hy R w).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with z hz
    filter_upwards [hx0, hy0] with p h1 h2
    exact wave_norm hR h1 h2 hz.1
  · refine Eventually.of_forall fun p => ?_
    obtain ⟨n1, n2⟩ := ne_of_mem_disk hw
    exact (wave_diff R (x p) (y p) n1 n2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Decay at one rate along moderately boosted directions leaves no low energy. -/
theorem low_arc {t s : E → ℝ} (ht : Measurable t) (hs : Measurable s)
    (hcone : ∀ᵐ p ∂ν, |s p| ≤ t p) {c : ℝ} (hc : 0 < c)
    (hdec : ∀ a b : ℝ, b ^ 2 - a ^ 2 = 1 → |a| ≤ 3 / 4 → ∃ A : ℝ, ∀ R : ℝ, 0 ≤ R →
      ‖∫ p, Complex.exp (((R * (a * t p + b * s p) : ℝ) : ℂ) * Complex.I) ∂ν‖ ≤
        A * Real.exp (-(c * R))) :
    ν {p | t p < (2 * π)⁻¹ * (∫ θ in (0 : ℝ)..2 * π, kap c θ) / 2} = 0 := by
  set η : ℝ := (2 * π)⁻¹ * (∫ θ in (0 : ℝ)..2 * π, kap c θ) / 2 with hη
  have hη0 : 0 < η := by
    have := kap_pos hc
    positivity
  by_contra hne
  let x : E → ℝ := fun p => t p + s p
  let y : E → ℝ := fun p => t p - s p
  have hx : Measurable x := ht.add hs
  have hy : Measurable y := ht.sub hs
  have hx0 : ∀ᵐ p ∂ν, 0 ≤ x p := by
    filter_upwards [hcone] with p hp
    have := (abs_le.1 hp).1
    simp only [x]
    linarith
  have hy0 : ∀ᵐ p ∂ν, 0 ≤ y p := by
    filter_upwards [hcone] with p hp
    have := (abs_le.1 hp).2
    simp only [y]
    linarith
  let F : ℝ → ℂ → ℂ := fun R w => ∫ p, wave R (x p) (y p) w ∂ν
  let M : ℝ := ν.real univ
  have hM0 : 0 ≤ M := measureReal_nonneg
  have hFM : ∀ R, 0 ≤ R → ∀ w ∈ closedBall (0 : ℂ) 1, ‖F R w‖ ≤ M := by
    intro R hR w hw
    have h := norm_integral_le_of_norm_le_const (μ := ν) (f := fun p => wave R (x p) (y p) w)
      (C := 1) (by
        filter_upwards [hx0, hy0] with p h1 h2
        exact wave_norm hR h1 h2 hw)
    simpa [M] using h
  let m : ℝ := ν.real {p | t p < η}
  have hm : 0 < m := ENNReal.toReal_pos hne (measure_ne_top _ _)
  have hlow : ∀ R, 0 ≤ R → m * Real.exp (-(R * η)) ≤ ‖F R 0‖ := by
    intro R hR
    have h1 : F R 0 = ((∫ p, Real.exp (-(R * t p)) ∂ν : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [wave, x, y]
      push_cast
      congr 1
      simp
      ring
    have hi : Integrable (fun p => Real.exp (-(R * t p))) ν := by
      refine Integrable.of_bound (by fun_prop) 1 ?_
      filter_upwards [hcone] with p hp
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
      have := mul_nonneg hR ((abs_nonneg _).trans hp)
      linarith
    have h2 := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun p => Real.exp_nonneg (-(R * t p))) hi
      (Real.exp (-(R * η)))
    rw [h1, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun p => Real.exp_nonneg _)]
    refine le_trans ?_ h2
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    refine measureReal_mono ?_
    intro p hp
    have hp' : t p < η := hp
    change Real.exp (-(R * η)) ≤ Real.exp (-(R * t p))
    apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_left hp'.le hR
    linarith
  have hedge : ∀ θ : ℝ, circleMap 0 1 θ ∈ sphere (0 : ℂ) 1 \ {1, -1} → ∃ A : ℝ, ∀ R, 0 ≤ R →
      ‖F R (circleMap 0 1 θ)‖ ≤ A * Real.exp (-(kap c θ * R)) := by
    intro θ hw
    by_cases hkap : |bp θ| ≤ 3 / 4
    swap
    · refine ⟨M, fun R hR => ?_⟩
      rw [kap, if_neg hkap, zero_mul, neg_zero, Real.exp_zero, mul_one]
      exact hFM R hR _ (sphere_subset_closedBall hw.1)
    rw [kap, if_pos hkap]
    unfold bp at hkap
    generalize circleMap 0 1 θ = w at hw hkap
    have hw1 : Complex.normSq w = 1 := by
      rw [Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.1 hw.1]
      norm_num
    obtain ⟨n1, n2⟩ := ne_of_mem_disk ⟨sphere_subset_closedBall hw.1, hw.2⟩
    let α : ℝ := ((1 + w) / (1 - w)).im
    have hα : (1 + w) / (1 - w) = α * Complex.I := by
      apply Complex.ext
      · rw [cayley_re, hw1]
        simp
      · simp [α]
    have hα0 : α ≠ 0 := by
      intro h
      rw [h] at hα
      simp only [Complex.ofReal_zero, zero_mul, div_eq_zero_iff] at hα
      tauto
    have hβ : (1 - w) / (1 + w) = -((α⁻¹ : ℝ) : ℂ) * Complex.I := by
      rw [← inv_div, hα, mul_inv, Complex.inv_I]
      push_cast
      ring
    obtain ⟨A, hA⟩ := hdec (-(α - α⁻¹) / 2) (-(α + α⁻¹) / 2) (by field_simp; ring) hkap
    refine ⟨A, fun R hR => ?_⟩
    have he : F R w = ∫ p, Complex.exp (((R * (-(α - α⁻¹) / 2 * t p +
        -(α + α⁻¹) / 2 * s p) : ℝ) : ℂ) * Complex.I) ∂ν := by
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [wave, x, y, hα, hβ]
      congr 1
      push_cast
      ring
    rw [he]
    exact hA R hR
  -- the averaged boundary logarithm
  let G : ℕ → ℝ → ℝ := fun n θ =>
    (((n : ℝ) + 1))⁻¹ * Real.posLog (‖F ((n : ℝ) + 1) (circleMap 0 1 θ)‖ *
      Real.exp (kap c θ * ((n : ℝ) + 1)))
  have hn0 : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have hbad : ∀ᵐ θ : ℝ, circleMap 0 1 θ ∈ sphere (0 : ℂ) 1 \ {1, -1} := by
    have hcount : ({θ : ℝ | circleMap 0 1 θ ∈ ({1, -1} : Set ℂ)}).Countable := by
      refine (Set.countable_range fun n : ℤ => (n : ℝ) * π).mono ?_
      intro θ hθ
      have hs : Real.sin θ = 0 := by
        have him := congrArg Complex.im (show circleMap 0 1 θ = Complex.exp (θ * Complex.I) by
          simp [circleMap])
        rw [Complex.exp_ofReal_mul_I_im] at him
        rw [← him]
        rcases hθ with h | h
        · rw [h]; simp
        · rw [h]; simp
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hs
      exact ⟨n, hn⟩
    filter_upwards [hcount.ae_notMem volume] with θ hθ
    exact ⟨by simp [circleMap], hθ⟩
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hFm : ∀ n : ℕ, AEStronglyMeasurable (fun θ => ‖F ((n : ℝ) + 1) (circleMap 0 1 θ)‖) volume := by
    intro n
    have hcont : ContinuousOn (fun θ => ‖F ((n : ℝ) + 1) (circleMap 0 1 θ)‖)
        {θ : ℝ | circleMap 0 1 θ ∈ sphere (0 : ℂ) 1 \ {1, -1}} := by
      refine ((wave_int_cont hx hy hx0 hy0 (hn0 n).le).comp
        (continuous_circleMap 0 1).continuousOn fun θ hθ => ?_).norm
      exact ⟨sphere_subset_closedBall hθ.1, hθ.2⟩
    have hopen : MeasurableSet {θ : ℝ | circleMap 0 1 θ ∈ sphere (0 : ℂ) 1 \ {1, -1}} :=
      (continuous_circleMap 0 1).measurable
        (isClosed_sphere.measurableSet.diff (Set.toFinite _).measurableSet)
    have := hcont.aestronglyMeasurable (μ := volume) hopen
    have hall : volume.restrict {θ : ℝ | circleMap 0 1 θ ∈ sphere (0 : ℂ) 1 \ {1, -1}} =
        volume := Measure.restrict_eq_self_of_ae_mem hbad
    rwa [hall] at this
  have hGm : ∀ n : ℕ, AEStronglyMeasurable (G n) volume := fun n =>
    (Real.continuous_posLog.comp_aestronglyMeasurable ((hFm n).mul
      (Real.measurable_exp.comp ((kap_meas c).mul_const _)).aestronglyMeasurable)).const_mul _
  have hGb : ∀ (n : ℕ) (θ : ℝ), ‖G n θ‖ ≤ Real.posLog M + c := by
    intro n θ
    have hb : Real.posLog (‖F ((n : ℝ) + 1) (circleMap 0 1 θ)‖ * Real.exp (kap c θ * ((n : ℝ) + 1))) ≤
        Real.posLog M + c * ((n : ℝ) + 1) := by
      refine Real.posLog_mul.trans (add_le_add ?_ ?_)
      · exact Real.posLog_le_posLog (norm_nonneg _)
          (hFM _ (hn0 n).le _ (by simp [circleMap]))
      · change max 0 (Real.log (Real.exp (kap c θ * ((n : ℝ) + 1)))) ≤ _
        rw [Real.log_exp]
        exact max_le (by have := hn0 n; positivity) (mul_le_mul_of_nonneg_right (kap_bd hc θ).2 (hn0 n).le)
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 (hn0 n).le) Real.posLog_nonneg)]
    calc _ ≤ ((n : ℝ) + 1)⁻¹ * (Real.posLog M + c * ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hb (inv_nonneg.2 (hn0 n).le)
      _ = ((n : ℝ) + 1)⁻¹ * Real.posLog M + c := by
          have := (hn0 n).ne'
          field_simp
      _ ≤ Real.posLog M + c := by
          have h1 : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
            have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
            linarith)
          have := mul_le_mul_of_nonneg_right h1 (Real.posLog_nonneg (x := M))
          linarith
  have hGi : ∀ n : ℕ, IntervalIntegrable (G n) volume 0 (2 * π) := fun n =>
    (intervalIntegrable_const (c := Real.posLog M + c)).mono_fun (hGm n).restrict (Eventually.of_forall fun θ =>
      (hGb n θ).trans (le_abs_self _))
  have hGlim : Tendsto (fun n => ∫ θ in (0 : ℝ)..2 * π, G n θ) atTop (𝓝 0) := by
    suffices h : Tendsto (fun n => ∫ θ in (0 : ℝ)..2 * π, G n θ) atTop
        (𝓝 (∫ θ in (0 : ℝ)..2 * π, (0 : ℝ))) by simpa using h
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => Real.posLog M + c) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun n => (hGm n).restrict
    · exact Eventually.of_forall fun n => Eventually.of_forall fun θ _ => hGb n θ
    · exact intervalIntegrable_const
    · filter_upwards [hbad] with θ hθ _
      obtain ⟨A, hA⟩ := hedge θ hθ
      refine squeeze_zero (g := fun n : ℕ => ((n : ℝ) + 1)⁻¹ * Real.posLog A)
        (fun n => mul_nonneg (inv_nonneg.2 (hn0 n).le) Real.posLog_nonneg) (fun n => ?_) ?_
      · refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (hn0 n).le)
        refine Real.posLog_le_posLog (by positivity) ?_
        calc _ ≤ A * Real.exp (-(kap c θ * ((n : ℝ) + 1))) * Real.exp (kap c θ * ((n : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right (hA _ (hn0 n).le) (Real.exp_nonneg _)
          _ = A := by
              rw [mul_assoc, ← Real.exp_add]
              simp
      · simpa using hinv.mul_const (Real.posLog A)
  have hmain : ∀ n : ℕ, ((n : ℝ) + 1)⁻¹ * Real.log m + (c - η) ≤
      (2 * π)⁻¹ * ((∫ θ in (0 : ℝ)..2 * π, G n θ) + ∫ θ in (0 : ℝ)..2 * π, (c - kap c θ)) := by
    intro n
    let R : ℝ := (n : ℝ) + 1
    have hR : 0 < R := hn0 n
    let e : ℂ := ((Real.exp (c * R) : ℝ) : ℂ)
    have he : ∀ z : ℂ, ‖z * e‖ = ‖z‖ * Real.exp (c * R) := fun z => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hpos : 0 < ‖F R 0‖ := lt_of_lt_of_le (by positivity) (hlow R hR.le)
    have hj := jensen_boundary (F := fun w => F R w * e) (M := M * Real.exp (c * R))
      ((wave_int_diff hx hy hx0 hy0 hR.le).mul_const e)
      ((wave_int_cont hx hy hx0 hy0 hR.le).mul continuousOn_const)
      (fun w hw => by
        rw [he]
        exact mul_le_mul_of_nonneg_right (hFM R hR.le w hw) (Real.exp_nonneg _))
      (by
        rw [← norm_pos_iff, he]
        positivity)
    simp only [he] at hj
    have hl : Real.log m - R * η + c * R ≤ Real.log (‖F R 0‖ * Real.exp (c * R)) := by
      rw [Real.log_mul hpos.ne' (Real.exp_ne_zero _), Real.log_exp]
      have := Real.log_le_log (by positivity) (hlow R hR.le)
      rw [Real.log_mul hm.ne' (Real.exp_ne_zero _), Real.log_exp] at this
      linarith
    have hG : R⁻¹ * (∫ θ in (0 : ℝ)..2 * π, Real.posLog (‖F R (circleMap 0 1 θ)‖ * Real.exp (c * R))) ≤
        (∫ θ in (0 : ℝ)..2 * π, G n θ) + ∫ θ in (0 : ℝ)..2 * π, (c - kap c θ) := by
      have i2 : IntervalIntegrable (fun θ => c - kap c θ) volume 0 (2 * π) := intervalIntegrable_const.sub (kap_int hc _ _)
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (hGi n) i2]
      refine intervalIntegral.integral_mono_on (by positivity) ?_ ((hGi n).add i2) fun θ _ => ?_
      · refine (intervalIntegrable_const (c := R⁻¹ * (Real.posLog M + c * R))).mono_fun
          (((Real.continuous_posLog.comp_aestronglyMeasurable
            ((hFm n).mul aestronglyMeasurable_const)).const_mul _).restrict) (Eventually.of_forall fun θ => ?_)
        have hb : Real.posLog (‖F R (circleMap 0 1 θ)‖ * Real.exp (c * R)) ≤ Real.posLog M + c * R := by
          refine Real.posLog_mul.trans (add_le_add ?_ ?_)
          · exact Real.posLog_le_posLog (norm_nonneg _) (hFM _ hR.le _ (by simp [circleMap]))
          · change max 0 (Real.log (Real.exp (c * R))) ≤ _
            rw [Real.log_exp]
            exact max_le (by positivity) le_rfl
        have hp := Real.posLog_nonneg (x := ‖F R (circleMap 0 1 θ)‖ * Real.exp (c * R))
        change ‖R⁻¹ * Real.posLog (‖F R (circleMap 0 1 θ)‖ * Real.exp (c * R))‖ ≤ _
        rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 hR.le) hp),
          Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 hR.le) (hp.trans hb))]
        exact mul_le_mul_of_nonneg_left hb (inv_nonneg.2 hR.le)
      · have e1 : ‖F R (circleMap 0 1 θ)‖ * Real.exp (c * R) =
            ‖F R (circleMap 0 1 θ)‖ * Real.exp (kap c θ * R) * Real.exp ((c - kap c θ) * R) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        have e2 : Real.posLog (Real.exp ((c - kap c θ) * R)) = (c - kap c θ) * R := by
          change max 0 (Real.log _) = _
          rw [Real.log_exp]
          exact max_eq_right (mul_nonneg (by linarith [(kap_bd hc θ).2]) hR.le)
        have e3 := Real.posLog_mul (x := ‖F R (circleMap 0 1 θ)‖ * Real.exp (kap c θ * R)) (y := Real.exp ((c - kap c θ) * R))
        rw [← e1, e2] at e3
        calc _ ≤ R⁻¹ * (Real.posLog (‖F R (circleMap 0 1 θ)‖ * Real.exp (kap c θ * R)) + (c - kap c θ) * R) :=
              mul_le_mul_of_nonneg_left e3 (inv_nonneg.2 hR.le)
          _ = G n θ + (c - kap c θ) := by
              simp only [G, R]; field_simp
    have h3 := mul_le_mul_of_nonneg_left (hl.trans hj) (inv_nonneg.2 hR.le)
    calc _ = R⁻¹ * (Real.log m - R * η + c * R) := by
          have := hR.ne'
          change R⁻¹ * Real.log m + (c - η) = _
          field_simp
          ring
      _ ≤ _ := h3
      _ = (2 * π)⁻¹ * (R⁻¹ * (∫ θ in (0 : ℝ)..2 * π, Real.posLog (‖F R (circleMap 0 1 θ)‖ * Real.exp (c * R)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hG (by positivity)
  have hleft : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * Real.log m + (c - η)) atTop
      (𝓝 (0 * Real.log m + (c - η))) := (hinv.mul_const _).add_const _
  have := le_of_tendsto_of_tendsto' hleft ((hGlim.add_const _).const_mul (2 * π)⁻¹) hmain
  rw [intervalIntegral.integral_sub intervalIntegrable_const (kap_int hc _ _), intervalIntegral.integral_const] at this
  have e5 : (2 * π)⁻¹ * (0 + ((2 * π - 0) • c - ∫ θ in (0 : ℝ)..2 * π, kap c θ)) = c - 2 * η := by
    rw [hη, smul_eq_mul]; field_simp; ring
  rw [e5] at this
  linarith

end

end Arc

section Compact

/-- Compactly supported tests. -/
def cpt : Submodule ℂ YangMills.TestFunction where
  carrier := {f | HasCompactSupport (f : Spacetime → ℂ)}
  add_mem' := fun {f g} hf hg => HasCompactSupport.add hf hg
  zero_mem' := HasCompactSupport.zero
  smul_mem' := fun c f hf => HasCompactSupport.smul_left (f := fun _ => c) hf

lemma cpt_tr (a : Spacetime) (g : YangMills.TestFunction) (hg : HasCompactSupport (g : Spacetime → ℂ)) :
    HasCompactSupport (SchwartzMap.compSubConstCLM ℂ a g : Spacetime → ℂ) := by
  have h1 := hg.comp_homeomorph (Homeomorph.addRight (-a))
  have e : (SchwartzMap.compSubConstCLM ℂ a g : Spacetime → ℂ) = g ∘ (Homeomorph.addRight (-a)) :=
    funext fun x => by simp [sub_eq_add_neg]
  rw [e]; exact h1

/-- Compactly supported tests are dense. -/
theorem cpt_dense : Dense (cpt : Set YangMills.TestFunction) := by
  refine mollify _ fun δ hδ => ?_
  let b : ContDiffBump (0 : Spacetime) := ⟨δ / 2, δ, by positivity, by linarith⟩
  have hs : HasCompactSupport fun x => (b.normed volume x : ℂ) :=
    b.hasCompactSupport_normed.comp_left Complex.ofReal_zero
  let φ : YangMills.TestFunction := hs.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff_normed)
  have e : ∀ x, φ x = (b.normed volume x : ℂ) := fun _ => rfl
  refine ⟨φ, ?_, ?_, fun v hv => ?_, fun v => cpt_tr v φ hs⟩
  · simp only [e]
    rw [integral_complex_ofReal, b.integral_normed, Complex.ofReal_one]
  · simp only [e, Complex.norm_real, Real.norm_of_nonneg (b.nonneg_normed _)]
    exact b.integral_normed
  · have h1 : v ∈ Function.support (b.normed volume) := fun h => hv (by rw [e, h, Complex.ofReal_zero])
    rw [b.support_normed_eq] at h1
    simpa using h1

end Compact

section Spectral
variable {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)

/-- Subtract the vacuum part. -/
def conn (v : H.carrier) : H.carrier := v - inner ℂ T.fields.vacuum.1 v • T.fields.vacuum.1

lemma conn_vac (hT : T.Axioms) (v : H.carrier) :
    inner ℂ T.fields.vacuum.1 (conn T v) = 0 := by
  rw [conn, inner_sub_right, inner_smul_right, vac_unit T hT]
  ring

lemma conn_gap (hT : T.Axioms) {b : ℝ} {v : H.carrier}
    (hgap : T.energyMomentum.projection {p | 0 < time p ∧ time p < b} v = 0) :
    ∀ᵐ p ∂(T.energyMomentum.diagonal (conn T v)), b ≤ p 3 := by
  have hmt : Measurable (time : Spacetime → ℝ) := by
    unfold time
    fun_prop
  have hS : MeasurableSet {p : Spacetime | 0 < time p ∧ time p < b} :=
    (measurableSet_lt measurable_const hmt).inter (measurableSet_lt hmt measurable_const)
  refine ae_gap T hT ?_ (conn_vac T hT v)
  have hΩ : T.energyMomentum.projection {p | 0 < time p ∧ time p < b} T.fields.vacuum.1 = 0 := by
    refine projection_zero _ hS ?_
    rw [vacuum_diagonal T hT, Measure.dirac_apply' _ hS]
    have : (0 : Spacetime) ∉ {p : Spacetime | 0 < time p ∧ time p < b} :=
      fun h => lt_irrefl (0 : ℝ) h.1
    simp [this]
  rw [conn, map_sub, map_smul, hgap, hΩ]
  simp

/-- Translation of a test function. -/
abbrev sh (x : Spacetime) : YangMills.TestFunction →L[ℂ] YangMills.TestFunction :=
  SchwartzMap.compSubConstCLM ℂ x

lemma sh_apply (x : Spacetime) (f : YangMills.TestFunction) (y : Spacetime) :
    sh x f y = f (y - x) := rfl

lemma conj_apply (f : YangMills.TestFunction) (y : Spacetime) :
    conjugateTest f y = (starRingEnd ℂ) (f y) := rfl

lemma conj_tsupport (f : YangMills.TestFunction) :
    tsupport (conjugateTest f : Spacetime → ℂ) = tsupport (f : Spacetime → ℂ) := by
  unfold tsupport
  congr 1
  ext y
  simp [Function.mem_support, conj_apply]

lemma sh_tsupport {x : Spacetime} {f : YangMills.TestFunction} {y : Spacetime}
    (h : y ∈ tsupport (sh x f : Spacetime → ℂ)) : y - x ∈ tsupport (f : Spacetime → ℂ) := by
  have h1 : (sh x f : Spacetime → ℂ) = (f : Spacetime → ℂ) ∘ fun y => y - x := rfl
  rw [h1] at h
  exact tsupport_comp_subset_preimage (f : Spacetime → ℂ) (f := fun y => y - x) (by fun_prop) h

lemma flip_adj (hT : T.Axioms) (l : L.carrier) (f : YangMills.TestFunction)
    (a b : T.fields.domain) :
    inner ℂ a.1 (T.fields.field l f b).1 =
      inner ℂ (T.fields.field (T.adjointLabel l) (conjugateTest f) a).1 b.1 := by
  rw [← inner_conj_symm, hT.w1.adjoint, inner_conj_symm]


end Spectral

section Core
variable {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)

lemma mv_field (hT : T.Axioms) (x : Spacetime) (l : L.carrier) (f : YangMills.TestFunction) (ψ φ : T.fields.domain)
    (h : T.translations.operator x ψ.1 = φ.1) : T.translations.operator x (T.fields.field l f ψ).1 =
      (T.fields.field (T.poincare.onLabels (T.poincare.pureTranslation x) l) (sh x f) φ).1 := by
  have h1 := hT.w2.fieldCovariance (T.poincare.pureTranslation x) l f ψ
  have h2 : T.poincare.onTests (T.poincare.pureTranslation x) f = sh x f := by
    ext y
    rw [T.poincare.pullback, (T.poincare.translationCoordinates x).1, (T.poincare.translationCoordinates x).2]
    simp [sh_apply]
  have h3 : (⟨T.poincare.onStates (T.poincare.pureTranslation x) ψ.1,
      hT.w2.domainInvariant (T.poincare.pureTranslation x) ψ.2⟩ : T.fields.domain) = φ := by
    apply Subtype.ext
    change T.poincare.onStates (T.poincare.pureTranslation x) ψ.1 = φ.1
    rw [T.translationCompatibility, h]
  rw [h3, h2, T.translationCompatibility] at h1
  exact h1

lemma conj_conj (f : YangMills.TestFunction) : conjugateTest (conjugateTest f) = f := by
  ext y
  rw [conj_apply, conj_apply, Complex.conj_conj]

/-- A field commutes past its adjoint at spacelike distance. -/
lemma swap_adj (hT : T.Axioms) (l : L.carrier) (g : YangMills.TestFunction) (x : Spacetime)
    (hs : FieldSystem.SpacelikeSeparated (conjugateTest g) (sh x g)) :
    inner ℂ (T.fields.field (T.adjointLabel l) g T.fields.vacuum).1
      (T.translations.operator x (T.fields.field (T.adjointLabel l) g T.fields.vacuum).1) =
    inner ℂ (T.fields.field l (conjugateTest g) T.fields.vacuum).1
      (T.translations.operator (-x) (T.fields.field l (conjugateTest g) T.fields.vacuum).1) := by
  let u := T.fields.field l (conjugateTest g) T.fields.vacuum
  have hm : T.translations.operator (-x) u.1 ∈ T.fields.domain := by
    rw [← T.translationCompatibility]
    exact hT.w2.domainInvariant _ u.2
  let ψ : T.fields.domain := ⟨T.translations.operator (-x) u.1, hm⟩
  have h1 : T.translations.operator x ψ.1 = u.1 := by
    have := DFunLike.congr_fun (T.translations.add x (-x)) u.1
    rw [add_neg_cancel, T.translations.identity] at this
    exact this
  rw [mv_field T hT x _ g T.fields.vacuum T.fields.vacuum (vac_trans T hT x)]
  have h2 := flip_adj T hT l (conjugateTest g) T.fields.vacuum (T.fields.field
    (T.poincare.onLabels (T.poincare.pureTranslation x) (T.adjointLabel l)) (sh x g) T.fields.vacuum)
  rw [conj_conj] at h2
  rw [← h2, hT.w3.locality _ _ _ _ hs, ← mv_field T hT x _ g ψ u h1]
  have h3 := inner_of_norm _ (T.translations.unitary x) T.fields.vacuum.1 (T.fields.field (T.adjointLabel l) g ψ).1
  rw [vac_trans T hT] at h3
  rw [h3]
  have h4 := hT.w1.adjoint l (conjugateTest g) T.fields.vacuum ψ
  rw [conj_conj] at h4
  exact h4.symm

lemma conn_char (hT : T.Axioms) (v : H.carrier) (x : Spacetime) :
    charFun (T.energyMomentum.diagonal (conn T v)) x =
      inner ℂ v (T.translations.operator x v) - inner ℂ v T.fields.vacuum.1 * inner ℂ T.fields.vacuum.1 v := by
  have hΩT : ∀ w, inner ℂ T.fields.vacuum.1 (T.translations.operator x w) = inner ℂ T.fields.vacuum.1 w := fun w => by
    have := inner_of_norm _ (T.translations.unitary x) T.fields.vacuum.1 w
    rwa [vac_trans T hT] at this
  rw [hT.w0.spectralRepresentation]
  simp only [conn, map_sub, map_smul, vac_trans T hT, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, hΩT, vac_unit T hT, inner_conj_symm]
  ring

lemma char_eq (hT : T.Axioms) (l : L.carrier) (g : YangMills.TestFunction) (x : Spacetime)
    (hs : FieldSystem.SpacelikeSeparated (conjugateTest g) (sh x g)) :
    charFun (T.energyMomentum.diagonal (conn T (T.fields.field (T.adjointLabel l) g T.fields.vacuum).1)) x =
      charFun (T.energyMomentum.diagonal (conn T (T.fields.field l (conjugateTest g) T.fields.vacuum).1)) (-x) := by
  have h := hT.w1.adjoint l (conjugateTest g) T.fields.vacuum T.fields.vacuum
  rw [conj_conj] at h
  rw [conn_char T hT, conn_char T hT, swap_adj T hT l g x hs, ← h]
  congr 1
  rw [← inner_conj_symm, ← h, inner_conj_symm, mul_comm]

/-- The point at distance `R` along the boosted axis and time `t` in the boosted frame. -/
def bpt (a b R t : ℝ) : Spacetime :=
  EuclideanSpace.single (3 : Axis) (R * a + t * b) + EuclideanSpace.single (0 : Axis) (R * b + t * a)

lemma bpt_inner (a b R t : ℝ) (p : Spacetime) :
    inner ℝ p (bpt a b R t) = R * (a * p 3 + b * p 0) + t * (b * p 3 + a * p 0) := by
  simp [bpt, inner_add_right, EuclideanSpace.inner_single_right]; ring

lemma bpt3 (a b R t : ℝ) : bpt a b R t 3 = R * a + t * b := by simp [bpt]
lemma bpt0 (a b R t : ℝ) : bpt a b R t 0 = R * b + t * a := by simp [bpt]

lemma bpt_sep {g : YangMills.TestFunction} {r a b R t : ℝ} (hg : ∀ y ∈ tsupport (g : Spacetime → ℂ), ‖y‖ ≤ r)
    (h1 : 1 / 2 ≤ b - a) (h2 : 1 / 2 ≤ b + a) (ht : 8 * r < R - |t|) :
    FieldSystem.SpacelikeSeparated (conjugateTest g) (sh (bpt a b R t) g) := by
  intro y hy y' hy'
  rw [conj_tsupport] at hy
  have k1 := hg y hy
  have k2 := hg _ (sh_tsupport hy')
  set k : Spacetime := y - (y' - bpt a b R t) with hk
  have k3 : ‖k‖ ≤ 2 * r := (norm_sub_le _ _).trans (by linarith)
  have kc : ∀ i, |k i| ≤ 2 * r := fun i => by
    have := PiLp.norm_apply_le (p := 2) k i
    rw [Real.norm_eq_abs] at this
    exact this.trans k3
  have e : y - y' = k - bpt a b R t := by rw [hk]; abel
  have hr : 0 ≤ r := (norm_nonneg _).trans k1
  change minkowskiSquare (y - y') < 0
  unfold minkowskiSquare
  rw [spatial_sq]
  change (y - y') 3 ^ 2 - _ < 0
  have e3 : (y - y') 3 = k 3 - (R * a + t * b) := by rw [e, PiLp.sub_apply, bpt3]
  have e0 : (y - y') 0 = k 0 - (R * b + t * a) := by rw [e, PiLp.sub_apply, bpt0]
  rw [e3, e0]
  have q3 := abs_le.1 (kc 3)
  have q0 := abs_le.1 (kc 0)
  have t1 := le_abs_self t
  have t2 := neg_abs_le t
  have m1 : (R - |t|) / 2 ≤ (R - t) * (b - a) := by nlinarith [abs_nonneg t]
  have m2 : (R - |t|) / 2 ≤ (R + t) * (b + a) := by nlinarith [abs_nonneg t]
  have w1 : 0 < (R * b + t * a - k 0) - (R * a + t * b - k 3) := by nlinarith
  have w2 : 0 < (R * b + t * a - k 0) + (R * a + t * b - k 3) := by nlinarith
  nlinarith [mul_pos w1 w2, sq_nonneg ((y - y') 1), sq_nonneg ((y - y') 2)]

lemma phase_norm (q : ℝ) : ‖Complex.exp ((q : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I q

/-- The adjoint field has connected correlations decaying along moderately boosted axes. -/
lemma adj_decay (hT : T.Axioms) (l : L.carrier) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ f, T.energyMomentum.projection {p | 0 < time p ∧ time p < c} (T.fields.field l f T.fields.vacuum).1 = 0)
    (g : YangMills.TestFunction) (hg : HasCompactSupport (g : Spacetime → ℂ)) {a b : ℝ} (hb : 0 < b)
    (hab : b ^ 2 - a ^ 2 = 1) (ha : |a| ≤ 3 / 4) : ∃ A : ℝ, ∀ R : ℝ, 0 ≤ R →
      ‖∫ p, Complex.exp (((R * (a * p 3 + b * p 0) : ℝ) : ℂ) * Complex.I)
        ∂(T.energyMomentum.diagonal (conn T (T.fields.field (T.adjointLabel l) g T.fields.vacuum).1))‖ ≤
        A * Real.exp (-(c / 16 * R)) := by
  set μ' := T.energyMomentum.diagonal (conn T (T.fields.field (T.adjointLabel l) g T.fields.vacuum).1) with hμ'
  set μ := T.energyMomentum.diagonal (conn T (T.fields.field l (conjugateTest g) T.fields.vacuum).1) with hμ
  obtain ⟨r, hr⟩ := hg.isBounded.exists_norm_le
  have ha' := abs_le.1 ha
  have hb2 : b ≤ 5 / 4 := by nlinarith
  have d1 : 1 / 2 ≤ b - a := by nlinarith
  have d2 : 1 / 2 ≤ b + a := by nlinarith
  let s : Spacetime → ℝ := fun p => b * p 3 + a * p 0
  have hs : Measurable s := by simp only [s]; fun_prop
  have hlow : ∀ p : Spacetime, |p 0| ≤ p 3 → p 3 / 2 ≤ s p := fun p hp => by
    have := abs_le.1 hp
    simp only [s]
    nlinarith
  have s1 : ∀ᵐ p ∂μ', 0 ≤ s p := by
    filter_upwards [ae_cone T hT (conn T (T.fields.field (T.adjointLabel l) g T.fields.vacuum).1)] with p hp
    have h1 := cone_axis hp
    exact le_trans (by linarith [abs_nonneg (p 0)]) (hlow p h1)
  have s2 : ∀ᵐ p ∂μ, c / 2 ≤ s p := by
    filter_upwards [ae_cone T hT (conn T (T.fields.field l (conjugateTest g) T.fields.vacuum).1),
      conn_gap T hT (hgap (conjugateTest g))] with p hp hp'
    exact le_trans (by linarith) (hlow p (cone_axis hp))
  let M := μ'.real univ + μ.real univ
  have hM1 : μ'.real univ ≤ M := le_add_of_nonneg_right measureReal_nonneg
  have hM2 : μ.real univ ≤ M := le_add_of_nonneg_left measureReal_nonneg
  have hM : 0 ≤ M := measureReal_nonneg.trans hM1
  let C := 8 * |r| + 1
  refine ⟨M * Real.exp (c / 16 * C), fun R _ => ?_⟩
  let h1 : Spacetime → ℂ := fun p => Complex.exp (((R * (a * p 3 + b * p 0) : ℝ) : ℂ) * Complex.I)
  let h2 : Spacetime → ℂ := fun p => Complex.exp (((-(R * (a * p 3 + b * p 0)) : ℝ) : ℂ) * Complex.I)
  have m1 : Measurable h1 := by simp only [h1]; fun_prop
  have m2 : Measurable h2 := by simp only [h2]; fun_prop
  have n1 : ∀ p, ‖h1 p‖ ≤ 1 := fun p => (phase_norm _).le
  have n2 : ∀ p, ‖h2 p‖ ≤ 1 := fun p => (phase_norm _).le
  let F1 : ℂ → ℂ := fun z => ∫ p, h1 p * eeq (s p) z ∂μ'
  let F2 : ℂ → ℂ := fun z => ∫ p, h2 p * eeq (s p) (-z) ∂μ
  have e0 : F1 0 = ∫ p, h1 p ∂μ' := by
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp [eeq]
  have b1 : ∀ z : ℂ, 0 ≤ z.im → ‖F1 z‖ ≤ M := fun z hz => by
    have := EE_bd (ν := μ') n1 (m := 0) s1 hz
    rw [zero_mul, neg_zero, Real.exp_zero, mul_one] at this
    exact this.trans hM1
  change ‖∫ p, h1 p ∂μ'‖ ≤ _
  rw [← e0, mul_assoc, ← Real.exp_add]
  rcases le_or_gt R C with hR | hR
  · refine (b1 0 (by simp)).trans (le_mul_of_one_le_right hM (Real.one_le_exp ?_))
    nlinarith
  have hR' : 0 < R - C := sub_pos.2 hR
  have key := wedge (F1 := F1) (F2 := F2) (Θ1 := fun z => ∫ p, h1 p * gg (s p) z ∂μ')
    (Θ2 := fun z => -∫ p, h2 p * gg (s p) (-z) ∂μ) (c := c / 2) (ρ := R - C) (M := M) (by linarith) hR' hM
    (fun z hz => PP_deriv hs s1 m1 n1 hz) (fun z hz => ?_) b1 (fun z hz => ?_) (fun t ht => ?_)
  · refine key.trans (le_of_eq ?_)
    congr 2; ring
  · have hz' : 0 ≤ (-z).im := by simpa using hz
    have q1 := PP_deriv (ν := μ) hs (s2.mono fun p hp => le_trans (by linarith) hp) m2 n2 hz'
    have q2 : HasDerivWithinAt (fun w : ℂ => -w) (-1) {w : ℂ | w.im ≤ 0} z := (hasDerivAt_neg z).hasDerivWithinAt
    have q3 := (q1.scomp z q2 (fun w hw => by
      have : w.im ≤ 0 := hw
      change 0 ≤ (-w).im
      simpa using this)).neg
    refine q3.congr_deriv ?_
    rw [neg_smul, one_smul, neg_neg]
  · have hz' : 0 ≤ (-z).im := by simpa using hz
    refine (EE_bd (ν := μ) n2 s2 hz').trans ?_
    have : -(c / 2 * (-z).im) = c / 2 * z.im := by rw [Complex.neg_im]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hM2 (Real.exp_nonneg _)
  · have hsep : FieldSystem.SpacelikeSeparated (conjugateTest g) (sh (bpt a b R t) g) :=
      bpt_sep (r := |r|) (fun y hy => (hr y hy).trans (le_abs_self r)) d1 d2 (by simp only [C] at ht; linarith)
    have h3 := char_eq T hT l g _ hsep
    rw [← hμ', ← hμ, charFun_apply, charFun_apply] at h3
    have f1 : F1 t = ∫ p, Complex.exp ((inner ℝ p (bpt a b R t) : ℝ) * Complex.I) ∂μ' := by
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [h1, eeq, s]
      rw [← Complex.exp_add, bpt_inner]
      congr 1; push_cast; ring
    have f2 : F2 t = ∫ p, Complex.exp ((inner ℝ p (-bpt a b R t) : ℝ) * Complex.I) ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [h2, eeq, s]
      rw [← Complex.exp_add, inner_neg_right, bpt_inner]
      congr 1; push_cast; ring
    rw [f1, f2]
    exact h3

/-- The energy gap of a field passes to its adjoint. -/
theorem adj_gap (hT : T.Axioms) (l : L.carrier)
    (h : ∃ k : ℕ, ∀ f, T.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / (k + 1 : ℝ)}
      (T.fields.field l f T.fields.vacuum).1 = 0) :
    ∃ k : ℕ, ∀ f, T.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / (k + 1 : ℝ)}
      (T.fields.field (T.adjointLabel l) f T.fields.vacuum).1 = 0 := by
  obtain ⟨k0, hk0⟩ := h
  let c : ℝ := 1 / (k0 + 1 : ℝ)
  have hc : 0 < c := by positivity
  have hc' : 0 < c / 16 := by positivity
  let η : ℝ := (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..2 * Real.pi, kap (c / 16) θ) / 2
  have hη : 0 < η := by
    have := kap_pos hc'
    have := Real.pi_pos
    positivity
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hη
  refine ⟨k, fun f => ?_⟩
  have hmt : Measurable (time : Spacetime → ℝ) := by
    unfold time
    fun_prop
  let S : Set Spacetime := {p | 0 < time p ∧ time p < 1 / (k + 1 : ℝ)}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const hmt).inter (measurableSet_lt hmt measurable_const)
  have hcl : IsClosed {f | T.energyMomentum.projection S (T.fields.field (T.adjointLabel l) f T.fields.vacuum).1 = 0} :=
    isClosed_eq ((T.energyMomentum.projection S).continuous.comp (hT.w1.domain.tempered _ _)) continuous_const
  refine hcl.closure_subset_iff.2 (fun g hg => ?_) (cpt_dense f)
  let u := (T.fields.field (T.adjointLabel l) g T.fields.vacuum).1
  have hmain := low_arc (ν := T.energyMomentum.diagonal (conn T u)) (t := fun p => p 3) (s := fun p => p 0)
    (by fun_prop) (by fun_prop) ((ae_cone T hT (conn T u)).mono fun p hp => cone_axis hp) hc' (by
      intro a b hab ha
      have hb0 : b ≠ 0 := by
        rintro rfl
        nlinarith [sq_nonneg a]
      rcases lt_or_gt_of_ne hb0 with hb | hb
      · obtain ⟨A, hA⟩ := adj_decay T hT l hc hk0 g hg (a := -a) (b := -b) (by linarith)
          (by linarith [neg_sq a, neg_sq b]) (by rwa [abs_neg])
        refine ⟨A, fun R hR => le_of_eq_of_le ?_ (hA R hR)⟩
        rw [← Complex.norm_conj, ← integral_conj]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        simp only [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
        congr 1; push_cast; ring
      · exact adj_decay T hT l hc hk0 g hg hb hab ha)
  have hv : T.energyMomentum.projection S (conn T u) = 0 :=
    projection_zero _ hS (measure_mono_null (fun p hp => hp.2.trans hk) hmain)
  have hΩ0 : T.energyMomentum.projection S T.fields.vacuum.1 = 0 := by
    refine projection_zero _ hS ?_
    rw [vacuum_diagonal T hT, Measure.dirac_apply' _ hS]
    have : (0 : Spacetime) ∉ S := fun h => lt_irrefl (0 : ℝ) h.1
    simp [this]
  have hu : u = conn T u + inner ℂ T.fields.vacuum.1 u • T.fields.vacuum.1 := by simp [conn]
  change T.energyMomentum.projection S u = 0
  rw [hu, map_add, map_smul, hv, hΩ0]
  simp

end Core

section Unif
open OMA.YMJointBound
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A pointwise bounded family of separately continuous multilinear forms has one joint bound. -/
theorem joint_unif {ι : Type*} {n : ℕ} (B : ι → MultilinearMap ℂ (fun _ : Fin n => 𝓢(E, ℂ)) ℂ)
    (hc : ∀ a f i, Continuous fun x => B a (Function.update f i x)) (hb : ∀ f, ∃ M, ∀ a, ‖B a f‖ ≤ M) :
    ∃ (C : ℝ) (j : ℕ), 0 ≤ C ∧ ∀ a f, ‖B a f‖ ≤ C * ∏ i, P E j (f i) := by
  by_contra h
  push Not at h
  have h1 : ∀ k : ℕ, ∃ a f, (k : ℝ) * ∏ i, P E k (f i) < ‖B a f‖ := fun k => h k k k.cast_nonneg
  choose a f hf using h1
  have h0 : ∀ k i, 0 < P E k (f k i) := by
    intro k i
    refine P_pos fun h2 => ?_
    have h3 := hf k
    rw [(B (a k)).map_coord_zero i h2, norm_zero] at h3
    exact absurd h3 (not_lt.2 (mul_nonneg k.cast_nonneg (Finset.prod_nonneg fun i _ => apply_nonneg _ _)))
  let c : ℕ → Fin n → ℂ := fun k i => ((P E k (f k i))⁻¹ : ℝ)
  have hn : ∀ k i, P E k (c k i • f k i) = 1 := by
    intro k i
    rw [map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (h0 k i).le),
      inv_mul_cancel₀ (h0 k i).ne']
  obtain ⟨M, hM⟩ := seq_bound n (fun k => B (a k)) (fun k => hc (a k)) (fun f => by
      obtain ⟨M, hM⟩ := hb f
      exact ⟨M, fun k => hM (a k)⟩)
    (fun k i => c k i • f k i) (fun i j => by
      refine ⟨1 + ∑ k ∈ Finset.range j, P E j (c k i • f k i), fun k => ?_⟩
      have hs : 0 ≤ ∑ k ∈ Finset.range j, P E j (c k i • f k i) :=
        Finset.sum_nonneg fun _ _ => apply_nonneg _ _
      rcases le_or_gt j k with hk | hk
      · have := (P_mono (E := E) hk (c k i • f k i)).trans (hn k i).le
        linarith
      · have := Finset.single_le_sum (f := fun k => P E j (c k i • f k i))
          (fun _ _ => apply_nonneg _ _) (Finset.mem_range.2 hk)
        linarith)
  obtain ⟨k, hk⟩ := exists_nat_gt M
  have h2 := hM k
  rw [(B (a k)).map_smul_univ, norm_smul, norm_prod] at h2
  have h3 : ∏ i, ‖c k i‖ = (∏ i, P E k (f k i))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun i _ => by
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (h0 k i).le)]
  have h4 : 0 < ∏ i, P E k (f k i) := Finset.prod_pos fun i _ => h0 k i
  rw [h3, inv_mul_le_iff₀ h4] at h2
  have h5 := hf k
  nlinarith [mul_lt_mul_of_pos_right hk h4]

/-- The sizes in a joint bound only grow with the index. -/
lemma prod_mono {n : ℕ} {j j' : ℕ} (h : j ≤ j') (f : Fin n → 𝓢(E, ℂ)) : ∏ i, P E j (f i) ≤ ∏ i, P E j' (f i) :=
  Finset.prod_le_prod (fun _ _ => apply_nonneg _ _) fun i _ => P_mono h (f i)

variable {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)

/-- A matrix element of a word, as a multilinear form in the tests. -/
def mform (hT : T.Axioms) {n : ℕ} (l : Fin n → L.carrier) (φ : T.fields.domain) :
    MultilinearMap ℂ (fun _ : Fin n => YangMills.TestFunction) ℂ where
  toFun f := inner ℂ φ.1 (T.fields.vector (List.ofFn fun j => (l j, f j))).1
  map_update_add' {inst} f i x y := by
    obtain rfl := Subsingleton.elim inst (instDecidableEqFin n)
    obtain ⟨u, hu⟩ := slot_clm T hT n l φ f i
    rw [hu, hu, hu, map_add]
  map_update_smul' {inst} f i c x := by
    obtain rfl := Subsingleton.elim inst (instDecidableEqFin n)
    obtain ⟨u, hu⟩ := slot_clm T hT n l φ f i
    rw [hu, hu, map_smul]

/-- A joint seminorm bound for the vectors created by words. -/
theorem vec_bound (hT : T.Axioms) {n : ℕ} (l : Fin n → L.carrier) :
    ∃ (C : ℝ) (j : ℕ), 0 ≤ C ∧ ∀ f : Fin n → YangMills.TestFunction,
      ‖(T.fields.vector (List.ofFn fun i => (l i, f i))).1‖ ≤ C * ∏ i, P Spacetime j (f i) := by
  obtain ⟨C, j, hC, h⟩ := joint_unif (ι := {φ : T.fields.domain // ‖φ.1‖ ≤ 1}) (fun φ => mform T hT l φ.1) (fun φ f i => by
      obtain ⟨u, hu⟩ := slot_clm T hT n l φ.1 f i
      exact u.continuous.congr fun x => (hu x).symm) (fun f =>
      ⟨‖(T.fields.vector (List.ofFn fun i => (l i, f i))).1‖, fun φ =>
        (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) φ.2)⟩)
  refine ⟨C, j, hC, fun f => ?_⟩
  set ψ := T.fields.vector (List.ofFn fun i => (l i, f i)) with hψ
  by_cases h0 : ‖ψ.1‖ = 0
  · rw [h0]; exact mul_nonneg hC (Finset.prod_nonneg fun _ _ => apply_nonneg _ _)
  have h1 := h ⟨((‖ψ.1‖⁻¹ : ℝ) : ℂ) • ψ, by
    rw [Submodule.coe_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ h0]⟩ f
  refine le_trans (le_of_eq ?_) h1
  change _ = ‖inner ℂ (((‖ψ.1‖⁻¹ : ℝ) : ℂ) • ψ : T.fields.domain).1 ψ.1‖
  rw [Submodule.coe_smul, inner_smul_left, inner_self_eq_norm_sq_to_K, norm_mul, RCLike.norm_conj, Complex.norm_real, norm_inv, norm_norm]
  simp only [norm_pow, RCLike.norm_ofReal, abs_norm]
  field_simp

end Unif

section Split
variable {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)

/-- Vectors with spectrum on complementary sets stay orthogonal under translations. -/
lemma cross (hT : T.Axioms) {S : Set Spacetime} (hS : MeasurableSet S) (v w : H.carrier) (x : Spacetime) :
    inner ℂ (T.energyMomentum.projection Sᶜ v) (T.translations.operator x (T.energyMomentum.projection S w)) = 0 := by
  let Q := T.energyMomentum.projection
  have hz : ∀ (A B : Set Spacetime), MeasurableSet A → MeasurableSet B → A ∩ B = ∅ → ∀ v, Q A (Q B v) = 0 := fun A B hA hB h v => by
    have := DFunLike.congr_fun (T.energyMomentum.intersection hA hB) v
    rw [h, T.energyMomentum.empty] at this
    exact this
  set a := Q Sᶜ v
  set b := Q S w
  have h1 : ∀ u : ℂ, ‖u‖ = 1 → T.energyMomentum.diagonal (a + u • b) = T.energyMomentum.diagonal a + T.energyMomentum.diagonal b := fun u hu => by
    refine Measure.ext fun A hA => (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
    change (T.energyMomentum.diagonal (a + u • b)).real A = (T.energyMomentum.diagonal a + T.energyMomentum.diagonal b).real A
    have k1 : inner ℂ a (Q A b) = 0 := by
      change inner ℂ (Q Sᶜ v) (Q A (Q S w)) = 0
      have e : Q A (Q S w) = Q (A ∩ S) w := DFunLike.congr_fun (T.energyMomentum.intersection hA hS) w
      rw [e, ← projection_symm T hS.compl, hz _ _ hS.compl (hA.inter hS) (by ext y; simp; tauto), inner_zero_right]
    have k2 : inner ℂ b (Q A a) = 0 := by
      change inner ℂ (Q S w) (Q A (Q Sᶜ v)) = 0
      have e : Q A (Q Sᶜ v) = Q (A ∩ Sᶜ) v := DFunLike.congr_fun (T.energyMomentum.intersection hA hS.compl) v
      rw [e, ← projection_symm T hS, hz _ _ hS (hA.inter hS.compl) (by ext y; simp; tauto), inner_zero_right]
    have k3 : (starRingEnd ℂ) u * u = 1 := by rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hu]; simp
    have k4 : (((T.energyMomentum.diagonal (a + u • b)).real A : ℝ) : ℂ) =
        ((T.energyMomentum.diagonal a).real A : ℝ) + ((T.energyMomentum.diagonal b).real A : ℝ) := by
      rw [T.energyMomentum.diagonalIdentity hA, T.energyMomentum.diagonalIdentity hA, T.energyMomentum.diagonalIdentity hA]
      change inner ℂ (a + u • b) (Q A (a + u • b)) = inner ℂ a (Q A a) + inner ℂ b (Q A b)
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right,
        inner_smul_right, k1, k2]
      linear_combination (inner ℂ b (Q A b)) * k3
    rw [measureReal_add_apply]
    exact_mod_cast k4
  have h2 : ∀ u : ℂ, ‖u‖ = 1 → u * inner ℂ a (T.translations.operator x b) + (starRingEnd ℂ) u * inner ℂ b (T.translations.operator x a) = 0 := fun u hu => by
    have k1 := hT.w0.spectralRepresentation (a + u • b) x
    have k3 : (starRingEnd ℂ) u * u = 1 := by rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hu]; simp
    have k2 : charFun (T.energyMomentum.diagonal a + T.energyMomentum.diagonal b) x =
        charFun (T.energyMomentum.diagonal a) x + charFun (T.energyMomentum.diagonal b) x := by
      simp only [charFun_apply]
      have hi : ∀ (μ : Measure Spacetime) [IsFiniteMeasure μ], Integrable (fun y : Spacetime => Complex.exp ((inner ℝ y x : ℝ) * Complex.I)) μ := fun μ _ =>
        Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun p => (Complex.norm_exp_ofReal_mul_I _).le)
      exact integral_add_measure (hi _) (hi _)
    rw [h1 u hu, k2, hT.w0.spectralRepresentation, hT.w0.spectralRepresentation, map_add, map_smul, inner_add_left, inner_add_right,
      inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right] at k1
    linear_combination -k1 - (inner ℂ b (T.translations.operator x b)) * k3
  have h3 := h2 1 (by simp)
  have h4 := h2 Complex.I (by simp)
  rw [map_one] at h3
  rw [Complex.conj_I] at h4
  have h5 : (2 : ℂ) * inner ℂ a (T.translations.operator x b) = 0 := by
    linear_combination h3 - Complex.I * h4 + (inner ℂ a (T.translations.operator x b) - inner ℂ b (T.translations.operator x a)) * Complex.I_mul_I
  exact (mul_eq_zero.1 h5).resolve_left two_ne_zero

/-- A vector is the sum of its splitS in a set and in the complement. -/
lemma splitS {S : Set Spacetime} (hS : MeasurableSet S) (v : H.carrier) :
    T.energyMomentum.projection S v + T.energyMomentum.projection Sᶜ v = v := by
  have h1 := T.energyMomentum.countablyAdditive (fun i => if i = 0 then S else if i = 1 then Sᶜ else ∅)
    (fun i => by
      split_ifs
      · exact hS
      · exact hS.compl
      · exact MeasurableSet.empty)
    (by
      intro i j hij
      simp only [Function.onFun]
      split_ifs <;> first
        | (simp; done)
        | exact disjoint_compl_right
        | exact disjoint_compl_left
        | omega) v
  have h2 : (⋃ i : ℕ, if i = 0 then S else if i = 1 then Sᶜ else ∅) = univ := by
    rw [eq_univ_iff_forall]
    intro x
    by_cases hx : x ∈ S
    · exact mem_iUnion.2 ⟨0, by simpa using hx⟩
    · exact mem_iUnion.2 ⟨1, by simpa using hx⟩
  rw [h2, T.energyMomentum.univ] at h1
  have h3 : HasSum (fun i : ℕ => T.energyMomentum.projection (if i = 0 then S else if i = 1 then Sᶜ else ∅) v)
      (∑ i ∈ ({0, 1} : Finset ℕ), T.energyMomentum.projection (if i = 0 then S else if i = 1 then Sᶜ else ∅) v) := hasSum_sum_of_ne_finset_zero (fun i hi => by
      have h0 : i ≠ 0 := fun h => hi (by simp [h])
      have h1 : i ≠ 1 := fun h => hi (by simp [h])
      simp [h0, h1, T.energyMomentum.empty])
  have h4 := h1.unique h3
  rw [Finset.sum_pair (by norm_num)] at h4
  simpa using h4.symm

/-- The time axis. -/
def ax (t : ℝ) : Spacetime := EuclideanSpace.single (3 : Axis) t

lemma ax_inner (p : Spacetime) (t : ℝ) : inner ℝ p (ax t) = t * p 3 := by simp [ax, EuclideanSpace.inner_single_right]

lemma ax_neg (t : ℝ) : ax (-t) = -ax t := by ext i; by_cases h : i = 3 <;> simp [ax, h]

lemma ms (m : ℝ) : MeasurableSet {p : Spacetime | m ≤ p 3} := measurableSet_le measurable_const (by fun_prop)

/-- A matrix element of the time translations continues to the upper half plane. -/
lemma mat_hol0 (hT : T.Axioms) (φ ψ : H.carrier) {m : ℝ} (hm : 0 ≤ m)
    (h1 : T.energyMomentum.projection {p | m ≤ p 3} φ = φ) (h2 : T.energyMomentum.projection {p | m ≤ p 3} ψ = ψ) :
    ∃ F Θ : ℂ → ℂ, (∀ z : ℂ, 0 ≤ z.im → HasDerivWithinAt Θ (F z) {w | 0 ≤ w.im} z) ∧
      (∀ z : ℂ, 0 ≤ z.im → ‖F z‖ ≤ (‖φ‖ + ‖ψ‖) ^ 2 * Real.exp (-(m * z.im))) ∧
      ∀ t : ℝ, F t = inner ℂ φ (T.translations.operator (ax t) ψ) := by
  let μ := T.energyMomentum.diagonal
  let v : Fin 4 → H.carrier := ![φ + ψ, φ - ψ, φ + Complex.I • ψ, φ - Complex.I • ψ]
  let c : Fin 4 → ℂ := ![1 / 4, -(1 / 4), -(Complex.I / 4), Complex.I / 4]
  have hv : ∀ k, T.energyMomentum.projection {p | m ≤ p 3} (v k) = v k := by
    intro k
    fin_cases k <;> simp [v, h1, h2]
  have hn : ∀ k, ‖v k‖ ≤ ‖φ‖ + ‖ψ‖ := by
    have hi : ‖Complex.I • ψ‖ = ‖ψ‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    intro k
    fin_cases k
    · exact norm_add_le _ _
    · exact norm_sub_le _ _
    · exact (norm_add_le _ _).trans (by rw [hi])
    · exact (norm_sub_le _ _).trans (by rw [hi])
  have hc : ∀ k, ‖c k‖ = 1 / 4 := by intro k; fin_cases k <;> simp [c]
  have hae : ∀ k, ∀ᵐ p ∂(μ (v k)), m ≤ p 3 := fun k => by
    have := ae_projection T (ms m) (v k)
    rw [hv k] at this
    exact this
  have hs : Measurable fun p : Spacetime => p 3 := by fun_prop
  let F : ℂ → ℂ := fun z => ∑ k, c k * ∫ p, 1 * eeq (p 3) z ∂(μ (v k))
  let Θ : ℂ → ℂ := fun z => ∑ k, c k * ∫ p, 1 * gg (p 3) z ∂(μ (v k))
  refine ⟨F, Θ, fun z hz => ?_, fun z hz => ?_, fun t => ?_⟩
  · exact HasDerivWithinAt.fun_sum fun k _ => (PP_deriv (ν := μ (v k)) hs ((hae k).mono fun p hp => hm.trans hp)
      (h := fun _ => 1) measurable_const (fun _ => by simp) hz).const_mul (c k)
  · refine (norm_sum_le _ _).trans ?_
    have : ∀ k ∈ (Finset.univ : Finset (Fin 4)), ‖c k * ∫ p, 1 * eeq (p 3) z ∂(μ (v k))‖ ≤ 1 / 4 * ((‖φ‖ + ‖ψ‖) ^ 2 * Real.exp (-(m * z.im))) := fun k _ => by
      rw [norm_mul, hc]
      refine mul_le_mul_of_nonneg_left ((EE_bd (ν := μ (v k)) (h := fun _ => 1) (fun _ => by simp) (hae k) hz).trans ?_) (by norm_num)
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
      rw [diag_univ' T hT]
      exact pow_le_pow_left₀ (norm_nonneg _) (hn k) 2
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp only [nsmul_eq_mul]; push_cast; ring
  · have h3 : ∀ k, ∫ p, 1 * eeq (p 3) t ∂(μ (v k)) = inner ℂ (v k) (T.translations.operator (ax t) (v k)) := fun k => by
      rw [← hT.w0.spectralRepresentation, charFun_apply]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      dsimp only
      rw [ax_inner, eeq, one_mul]
      congr 1; push_cast; ring
    simp only [F, h3]
    rw [Fin.sum_univ_four]
    simp only [v, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, Complex.conj_I]
    ring_nf
    simp only [Complex.I_sq]
    ring

lemma pos_part (hT : T.Axioms) (φ : H.carrier) : T.energyMomentum.projection {p | (0 : ℝ) ≤ p 3} φ = φ := by
  have h := splitS T (ms 0) φ
  rw [projection_zero _ (ms 0).compl, add_zero] at h
  · exact h
  · refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [ae_cone T hT φ] with p hp
    exact fun h => h ((abs_nonneg _).trans (cone_axis hp))

lemma gap_part (φ : H.carrier) {m : ℝ} (h0 : ∀ᵐ p ∂(T.energyMomentum.diagonal φ), m ≤ p 3) : T.energyMomentum.projection {p | m ≤ p 3} φ = φ := by
  have h := splitS T (ms m) φ
  rw [projection_zero _ (ms m).compl, add_zero] at h
  · exact h
  · refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h0] with p hp
    exact fun h => h hp

/-- The same with a gap for the left vector only. -/
lemma mat_hol (hT : T.Axioms) (φ ψ : H.carrier) {m : ℝ} (hm : 0 ≤ m) (h : ∀ᵐ p ∂(T.energyMomentum.diagonal φ), m ≤ p 3) :
    ∃ F Θ : ℂ → ℂ, (∀ z : ℂ, 0 ≤ z.im → HasDerivWithinAt Θ (F z) {w | 0 ≤ w.im} z) ∧
      (∀ z : ℂ, 0 ≤ z.im → ‖F z‖ ≤ (‖φ‖ + ‖ψ‖) ^ 2 * Real.exp (-(m * z.im))) ∧
      ∀ t : ℝ, F t = inner ℂ φ (T.translations.operator (ax t) ψ) := by
  let S : Set Spacetime := {p | m ≤ p 3}
  have hφ := gap_part T φ h
  have h2 : T.energyMomentum.projection S (T.energyMomentum.projection S ψ) = T.energyMomentum.projection S ψ := by
    have := DFunLike.congr_fun (T.energyMomentum.intersection (ms m) (ms m)) ψ
    rw [Set.inter_self] at this
    exact this
  obtain ⟨F, Θ, k1, k2, k3⟩ := mat_hol0 T hT φ (T.energyMomentum.projection S ψ) hm hφ h2
  have h3 : ‖T.energyMomentum.projection S ψ‖ ≤ ‖ψ‖ := by
    have e : ‖T.energyMomentum.projection S ψ‖ ^ 2 ≤ ‖T.energyMomentum.projection S ψ‖ * ‖ψ‖ := by
      have := norm_inner_le_norm (𝕜 := ℂ) (T.energyMomentum.projection S ψ) ψ
      rw [← projection_symm T (ms m)] at this
      have e2 : inner ℂ (T.energyMomentum.projection S ψ) (T.energyMomentum.projection S ψ) = inner ℂ ψ (T.energyMomentum.projection S ψ) := by
        rw [← projection_symm T (ms m)]; congr 1
      rw [projection_symm T (ms m)] at this
      have e3 := e2 ▸ inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (T.energyMomentum.projection S ψ)
      rw [projection_symm T (ms m)] at e3
      rw [e3] at this
      simpa using this
    by_contra hh
    push Not at hh
    nlinarith [norm_nonneg ψ, norm_nonneg (T.energyMomentum.projection S ψ)]
  refine ⟨F, Θ, k1, fun z hz => (k2 z hz).trans ?_, fun t => ?_⟩
  · refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 2) (Real.exp_nonneg _)
  · rw [k3]
    have e := splitS T (ms m) ψ
    have e1 := cross T hT (ms m).compl φ ψ (ax t)
    rw [compl_compl, hφ] at e1
    conv_rhs => rw [← e, map_add, inner_add_right, e1, add_zero]

/-- A word acting on a state. -/
def act (w : List (L.carrier × YangMills.TestFunction)) (ψ : T.fields.domain) : T.fields.domain :=
  w.foldr (fun q s => T.fields.field q.1 q.2 s) ψ

lemma act_vac (w : List (L.carrier × YangMills.TestFunction)) : act T w T.fields.vacuum = T.fields.vector w := by
  induction w with
  | nil => rfl
  | cons q w ih => exact congrArg (T.fields.field q.1 q.2) ih

/-- The adjoint word. -/
def bk (w : List (L.carrier × YangMills.TestFunction)) : List (L.carrier × YangMills.TestFunction) :=
  (w.map fun q => (T.adjointLabel q.1, conjugateTest q.2)).reverse

lemma act_adj (hT : T.Axioms) (w : List (L.carrier × YangMills.TestFunction)) : ∀ φ ψ : T.fields.domain,
    inner ℂ φ.1 (act T w ψ).1 = inner ℂ (act T (bk T w) φ).1 ψ.1 := by
  induction w with
  | nil => exact fun _ _ => rfl
  | cons q w ih =>
    intro φ ψ
    change inner ℂ φ.1 (T.fields.field q.1 q.2 (act T w ψ)).1 = _
    rw [flip_adj T hT, ih]
    congr 2
    unfold act bk
    rw [List.map_cons, List.reverse_cons, List.foldr_append]
    rfl

lemma act_comm (hT : T.Axioms) (b : L.carrier) (g : YangMills.TestFunction) (w : List (L.carrier × YangMills.TestFunction))
    (hs : ∀ q ∈ w, FieldSystem.SpacelikeSeparated g q.2) (ψ : T.fields.domain) :
    T.fields.field b g (act T w ψ) = act T w (T.fields.field b g ψ) := by
  induction w with
  | nil => rfl
  | cons q w ih =>
    change T.fields.field b g (T.fields.field q.1 q.2 (act T w ψ)) = T.fields.field q.1 q.2 (act T w (T.fields.field b g ψ))
    rw [hT.w3.locality _ _ _ _ (hs q (by simp)), ih fun q' h => hs q' (by simp [h])]

/-- **Decay past spacelike separation.** -/
lemma mid_bound (hT : T.Axioms) {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) (a : L.carrier) (g : YangMills.TestFunction)
    (w : List (L.carrier × YangMills.TestFunction))
    (h0 : inner ℂ T.fields.vacuum.1 (T.fields.field (T.adjointLabel a) (conjugateTest g) T.fields.vacuum).1 = 0)
    (hg : T.energyMomentum.projection {p | 0 < time p ∧ time p < c} (T.fields.field (T.adjointLabel a) (conjugateTest g) T.fields.vacuum).1 = 0)
    (hs : ∀ t : ℝ, |t| < ρ → ∀ q ∈ w, FieldSystem.SpacelikeSeparated (sh (ax t) g) q.2) :
    ‖inner ℂ T.fields.vacuum.1 (T.fields.field a g (T.fields.vector w)).1‖ ≤
      ((‖(T.fields.vector (bk T w)).1‖ + ‖(T.fields.field a g T.fields.vacuum).1‖) ^ 2 +
        (‖(T.fields.field (T.adjointLabel a) (conjugateTest g) T.fields.vacuum).1‖ + ‖(T.fields.vector w).1‖) ^ 2) * Real.exp (-(c * ρ / 8)) := by
  set Ω := T.fields.vacuum
  set u := T.fields.field a g Ω
  set u' := T.fields.field (T.adjointLabel a) (conjugateTest g) Ω
  set W := T.fields.vector w
  set V := T.fields.vector (bk T w)
  obtain ⟨F1, Θ1, d1, b1, e1⟩ := mat_hol0 T hT V.1 u.1 le_rfl (pos_part T hT _) (pos_part T hT _)
  obtain ⟨F, Θ, d2, b2, e2⟩ := mat_hol T hT u'.1 W.1 hc.le (ae_gap T hT hg h0)
  have hz : ∀ z : ℂ, z.im ≤ 0 → 0 ≤ (-z).im := fun z hz => by simpa using hz
  have key := wedge (F1 := F1) (F2 := fun z => F (-z)) (Θ1 := Θ1) (Θ2 := fun z => -Θ (-z)) (c := c) (ρ := ρ)
    (M := (‖V.1‖ + ‖u.1‖) ^ 2 + (‖u'.1‖ + ‖W.1‖) ^ 2) hc hρ (by positivity) d1 (fun z h => ?_) (fun z h => ?_) (fun z h => ?_) (fun t ht => ?_)
  · have e0 : F1 0 = inner ℂ Ω.1 (T.fields.field a g W).1 := by
      have := e1 0
      rw [Complex.ofReal_zero] at this
      have a0 : ax 0 = 0 := by simp [ax]
      rw [this, a0, T.translations.identity]
      change inner ℂ V.1 u.1 = _
      have k := act_comm T hT a g w (fun q hq => by
        have := hs 0 (by simpa using hρ) q hq
        have e : sh (ax 0) g = g := by ext y; rw [sh_apply, a0, sub_zero]
        rwa [e] at this) Ω
      rw [act_vac] at k
      change _ = inner ℂ Ω.1 (T.fields.field a g (T.fields.vector w)).1
      rw [k, act_adj T hT, act_vac]
    rwa [e0] at key
  · have q2 : HasDerivWithinAt (fun w : ℂ => -w) (-1) {w : ℂ | w.im ≤ 0} z := (hasDerivAt_neg z).hasDerivWithinAt
    have q3 := ((d2 (-z) (hz z h)).scomp z q2 (fun w hw => hz w hw)).neg
    refine q3.congr_deriv ?_
    rw [neg_smul, one_smul, neg_neg]
  · refine (b1 z h).trans ?_
    rw [zero_mul, neg_zero, Real.exp_zero, mul_one]
    exact le_add_of_nonneg_right (by positivity)
  · refine (b2 (-z) (hz z h)).trans ?_
    have : -(c * (-z).im) = c * z.im := by rw [Complex.neg_im]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (Real.exp_nonneg _)
  · let x := ax t
    have hm : T.translations.operator (-x) W.1 ∈ T.fields.domain := by
      rw [← T.translationCompatibility]
      exact hT.w2.domainInvariant _ W.2
    let ψ : T.fields.domain := ⟨T.translations.operator (-x) W.1, hm⟩
    have h1 : T.translations.operator x ψ.1 = W.1 := by
      have := DFunLike.congr_fun (T.translations.add x (-x)) W.1
      rw [add_neg_cancel, T.translations.identity] at this
      exact this
    have f2 : F (-(t : ℂ)) = inner ℂ u'.1 ψ.1 := by
      have := e2 (-t)
      rw [ax_neg] at this
      push_cast at this
      exact this
    rw [f2, e1, mv_field T hT x a g Ω Ω (vac_trans T hT x), ← flip_adj T hT a g Ω ψ]
    have k := act_comm T hT (T.poincare.onLabels (T.poincare.pureTranslation x) a) (sh x g) w (hs t ht) Ω
    have h3 := inner_of_norm _ (T.translations.unitary x) Ω.1 (T.fields.field a g ψ).1
    rw [vac_trans T hT, mv_field T hT x a g ψ W h1] at h3
    rw [← h3]
    change _ = inner ℂ Ω.1 (T.fields.field _ _ (T.fields.vector w)).1
    rw [← act_vac T w, k, act_adj T hT, act_vac]

end Split

section Cut
open OMA.YMJointBound

lemma P_of {j : ℕ} {f : YangMills.TestFunction} {K : ℝ} (hK : 0 ≤ K) (h : ∀ k ≤ j, ∀ m ≤ j, SchwartzMap.seminorm ℂ k m f ≤ K) : P Spacetime j f ≤ K :=
  Seminorm.finset_sup_apply_le hK fun i hi => h i.1 (Finset.mem_Iic.1 hi).1 i.2 (Finset.mem_Iic.1 hi).2

lemma le_P {j k m : ℕ} (hk : k ≤ j) (hm : m ≤ j) (f : YangMills.TestFunction) : SchwartzMap.seminorm ℂ k m f ≤ P Spacetime j f := by
  have : (k, m) ∈ Finset.Iic (j, j) := Finset.mem_Iic.2 ⟨hk, hm⟩
  exact Finset.le_sup (f := schwartzSeminormFamily ℂ Spacetime ℂ) this f

lemma P_conj (j : ℕ) (f : YangMills.TestFunction) : P Spacetime j (conjugateTest f) ≤ P Spacetime j f := by
  refine P_of (apply_nonneg _ _) fun k hk m hm => le_trans ?_ (le_P hk hm f)
  refine SchwartzMap.seminorm_le_bound ℂ k m _ (apply_nonneg _ _) fun x => ?_
  have e : (conjugateTest f : Spacetime → ℂ) = Complex.conjLIE ∘ (f : Spacetime → ℂ) := rfl
  rw [e, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left]
  exact SchwartzMap.le_seminorm ℂ k m f x

lemma P_sh (j : ℕ) (x : Spacetime) (f : YangMills.TestFunction) : P Spacetime j (sh x f) ≤ 2 * (1 + ‖x‖) ^ j * P Spacetime j f := by
  have h0 := apply_nonneg (P Spacetime j) f
  refine P_of (by positivity) fun k hk m hm => (tr_semi f k m x).trans ?_
  have h1 := le_P hk hm f
  have h2 := le_P (Nat.zero_le j) hm f
  have h3 : (1 + ‖x‖) ^ k ≤ (1 + ‖x‖) ^ j := pow_le_pow_right₀ (by linarith [norm_nonneg x]) hk
  calc _ ≤ (1 + ‖x‖) ^ j * (P Spacetime j f + P Spacetime j f) := mul_le_mul h3 (add_le_add h1 h2) (by positivity) (by positivity)
    _ = _ := by ring

/-- Cut a test at radius `ρ`: the inner part is bounded and the rest is small, in every seminorm. -/
lemma cuts (g : YangMills.TestFunction) (j N : ℕ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ ρ : ℝ, 1 ≤ ρ → ∃ h t : YangMills.TestFunction, g = h + t ∧
    (∀ y ∈ tsupport (h : Spacetime → ℂ), ‖y‖ ≤ 2 * ρ) ∧ P Spacetime j h ≤ K ∧ P Spacetime j t ≤ K * (ρ ^ N)⁻¹ := by
  let b : ContDiffBump (0 : Spacetime) := ⟨1, 2, one_pos, one_lt_two⟩
  let χ : Spacetime → ℂ := fun y => ((b y : ℝ) : ℂ)
  have hχ : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hχc : HasCompactSupport χ := b.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero
  let X : YangMills.TestFunction := hχc.toSchwartzMap hχ
  let D : ℕ → ℝ := fun i => SchwartzMap.seminorm ℂ 0 i X
  have hD0 : ∀ i, 0 ≤ D i := fun i => apply_nonneg _ _
  let B : ℕ → ℕ → ℝ := fun k m => ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * D i * SchwartzMap.seminorm ℂ k (m - i) g
  have hB0 : ∀ k m, 0 ≤ B k m := fun k m => Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hD0 i)) (apply_nonneg _ _)
  let K : ℝ := 1 + ∑ k ∈ Finset.range (j + N + 1), ∑ m ∈ Finset.range (j + 1), (B k m + SchwartzMap.seminorm ℂ k m g)
  have hK : ∀ k ≤ j + N, ∀ m ≤ j, B k m + SchwartzMap.seminorm ℂ k m g ≤ K := fun k hk m hm => by
    have h0 : ∀ k m, 0 ≤ B k m + SchwartzMap.seminorm ℂ k m g := fun k m => add_nonneg (hB0 k m) (apply_nonneg _ _)
    have h1 := Finset.single_le_sum (f := fun m => B k m + SchwartzMap.seminorm ℂ k m g) (fun m _ => h0 k m) (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
    have h2 := Finset.single_le_sum (f := fun k => ∑ m ∈ Finset.range (j + 1), (B k m + SchwartzMap.seminorm ℂ k m g))
      (fun k _ => Finset.sum_nonneg fun m _ => h0 k m) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
    exact (h1.trans h2).trans (le_add_of_nonneg_left zero_le_one)
  have hK1 : 1 ≤ K := le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun m _ => add_nonneg (hB0 k m) (apply_nonneg _ _))
  refine ⟨K, hK1, fun ρ hρ => ?_⟩
  have hρ0 : 0 < ρ := by linarith
  let S : Spacetime →L[ℝ] Spacetime := ρ⁻¹ • ContinuousLinearMap.id ℝ _
  have hSa : ∀ y, S y = ρ⁻¹ • y := fun y => rfl
  have hSn : ‖S‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    rw [hSa, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ0.le)]
    exact mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hρ) (norm_nonneg _)
  let θ : Spacetime → ℂ := χ ∘ S
  have hθ : ContDiff ℝ ∞ θ := hχ.comp S.contDiff
  have hθs : ∀ y, θ y ≠ 0 → ‖y‖ ≤ 2 * ρ := fun y hy => by
    by_contra h
    push Not at h
    refine hy ?_
    change ((b (S y) : ℝ) : ℂ) = 0
    rw [b.zero_of_le_dist, Complex.ofReal_zero]
    rw [dist_zero_right, hSa, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ0.le), ← div_eq_inv_mul, le_div_iff₀ hρ0]
    exact h.le
  have hθc : HasCompactSupport fun y => θ y * g y := HasCompactSupport.intro (isCompact_closedBall (0 : Spacetime) (2 * ρ)) fun y hy => by
    by_cases h : θ y = 0
    · rw [h, zero_mul]
    · exact absurd (mem_closedBall_zero_iff.2 (hθs y h)) hy
  let h : YangMills.TestFunction := hθc.toSchwartzMap (hθ.mul (g.smooth ⊤))
  have hh : (h : Spacetime → ℂ) = fun y => θ y * g y := rfl
  have hθd : ∀ i y, ‖iteratedFDeriv ℝ i θ y‖ ≤ D i := fun i y => by
    change ‖iteratedFDeriv ℝ i (χ ∘ S) y‖ ≤ _
    rw [S.iteratedFDeriv_comp_right hχ y (i := i) (by exact_mod_cast le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const]
    refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hSn)).trans ?_
    have := SchwartzMap.le_seminorm ℂ 0 i X (S y)
    rw [pow_zero, one_mul] at this
    exact this
  have hhb : ∀ k m y, ‖y‖ ^ k * ‖iteratedFDeriv ℝ m h y‖ ≤ B k m := fun k m y => by
    rw [hh]
    have h1 := norm_iteratedFDeriv_mul_le (n := m) hθ (g.smooth ⊤) y (by exact_mod_cast le_top)
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h2 := SchwartzMap.le_seminorm ℂ k (m - i) g y
    calc _ = ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i θ y‖) * (‖y‖ ^ k * ‖iteratedFDeriv ℝ (m - i) g y‖) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (hθd i y) (Nat.cast_nonneg _)) h2 (by positivity) (mul_nonneg (Nat.cast_nonneg _) (hD0 i))
  refine ⟨h, g - h, by abel, fun y hy => ?_, ?_, ?_⟩
  · have : tsupport (h : Spacetime → ℂ) ⊆ closedBall 0 (2 * ρ) := closure_minimal (fun y hy => by
      rw [mem_closedBall_zero_iff]
      refine hθs y fun h0 => hy ?_
      rw [hh]; simp only [h0, zero_mul]) isClosed_closedBall
    exact mem_closedBall_zero_iff.1 (this hy)
  · refine P_of (by linarith) fun k hk m hm => (SchwartzMap.seminorm_le_bound ℂ k m _ (hB0 k m) (hhb k m)).trans ?_
    linarith [hK k (by omega) m hm, apply_nonneg (SchwartzMap.seminorm ℂ k m) g]
  · refine P_of (by positivity) fun k hk m hm => SchwartzMap.seminorm_le_bound ℂ k m _ (by positivity) fun y => ?_
    have hc : ((g - h : YangMills.TestFunction) : Spacetime → ℂ) = (g : Spacetime → ℂ) - (h : Spacetime → ℂ) := rfl
    rcases lt_or_ge ‖y‖ ρ with hy | hy
    · have h1 : ((g - h : YangMills.TestFunction) : Spacetime → ℂ) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [(isOpen_ball (x := (0 : Spacetime)) (ε := ρ)).mem_nhds (mem_ball_zero_iff.2 hy)] with z hz
        rw [hc, hh]
        have : θ z = 1 := by
          change ((b (S z) : ℝ) : ℂ) = 1
          rw [b.one_of_mem_closedBall, Complex.ofReal_one]
          rw [mem_closedBall_zero_iff, hSa, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ0.le), ← div_eq_inv_mul, div_le_iff₀ hρ0]
          have := (mem_ball_zero_iff.1 hz).le
          change ‖z‖ ≤ 1 * ρ
          linarith
        simp only [Pi.sub_apply, this, one_mul, sub_self]
      rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) h1 m).eq_of_nhds]
      have h2 : iteratedFDeriv ℝ m (fun _ : Spacetime => (0 : ℂ)) y = 0 := by simp
      rw [h2, norm_zero, mul_zero]
      positivity
    · rw [hc, iteratedFDeriv_sub_apply (g.smooth m).contDiffAt (h.smooth m).contDiffAt]
      have h1 : ‖y‖ ^ (k + N) * ‖iteratedFDeriv ℝ m g y - iteratedFDeriv ℝ m h y‖ ≤ K := by
        refine le_trans ?_ (hK (k + N) (by omega) m hm)
        refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans ?_
        rw [mul_add]
        linarith [hhb (k + N) m y, SchwartzMap.le_seminorm ℂ (k + N) m g y]
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      refine le_trans ?_ h1
      rw [pow_add]
      have h3 : ρ ^ N ≤ ‖y‖ ^ N := pow_le_pow_left₀ hρ0.le hy N
      calc _ ≤ ‖y‖ ^ k * ‖iteratedFDeriv ℝ m g y - iteratedFDeriv ℝ m h y‖ * ‖y‖ ^ N := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by ring

end Cut
section Front
variable {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)

/-- A field at spacelike distance from all others may be moved to the front. -/
lemma pull_front (hT : T.Axioms) : ∀ (n : ℕ) (h : Fin (n + 1) → L.carrier × YangMills.TestFunction) (p : Fin (n + 1)),
    (∀ i, FieldSystem.SpacelikeSeparated (h p).2 (h (p.succAbove i)).2) →
    T.fields.vector (List.ofFn h) = T.fields.field (h p).1 (h p).2 (T.fields.vector (List.ofFn fun i => h (p.succAbove i))) := by
  intro n
  induction n with
  | zero =>
    intro h p _
    obtain rfl : p = 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [List.ofFn_succ]; rfl
  | succ n ih =>
    intro h p hs
    refine Fin.cases (fun _ => ?_) (fun q hs => ?_) p hs
    · rw [List.ofFn_succ]; rfl
    · rw [List.ofFn_succ]
      change T.fields.field (h 0).1 (h 0).2 (T.fields.vector (List.ofFn fun i => h i.succ)) = _
      rw [ih (fun i => h i.succ) q (fun i => by
        have := hs i.succ
        rwa [Fin.succ_succAbove_succ] at this)]
      have h0 := hs 0
      rw [Fin.succ_succAbove_zero] at h0
      rw [← hT.w3.locality _ _ _ _ h0]
      congr 1
      rw [List.ofFn_succ, Fin.succ_succAbove_zero]
      simp only [Fin.succ_succAbove_succ]
      rfl

/-- The position `v` at time zero. -/
def sp (v : Space) : Spacetime := WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun a => v a) 0)

lemma sp_t (v : Space) : time (sp v) = 0 := by simp [time, sp]
lemma sp_s (v : Space) : spatial (sp v) = v := by
  ext a
  change Fin.snoc (α := fun _ => ℝ) (fun a => v a) 0 (Fin.castSucc a) = v a
  rw [Fin.snoc_castSucc]

lemma sp_norm (v : Space) : ‖sp v‖ = ‖v‖ := by
  have h := st_norm (sp v)
  rw [sp_t, sp_s] at h
  nlinarith [norm_nonneg (sp v), norm_nonneg v]

lemma ax_t (t : ℝ) : time (ax t) = t := by
  change (ax t) 3 = t
  simp [ax]

lemma ax_s (t : ℝ) : spatial (ax t) = 0 := by
  have h := spatial_sq (ax t)
  have h1 : ‖spatial (ax t)‖ ^ 2 = 0 := by rw [h]; simp [ax]
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)

lemma far_sep {f g : YangMills.TestFunction} {v : Space} {t : ℝ} (hv : 0 < ‖v‖) (hf : ∀ y ∈ tsupport (f : Spacetime → ℂ), ‖y‖ ≤ ‖v‖ / 8)
    (hg : ∀ y ∈ tsupport (g : Spacetime → ℂ), ‖y‖ ≤ ‖v‖ / 8) (ht : |t| < ‖v‖ / 4) :
    FieldSystem.SpacelikeSeparated (sh (ax t) (sh (sp v) f)) g := by
  intro y hy y' hy'
  have k1 := hf _ (sh_tsupport (sh_tsupport hy))
  have k2 := hg _ hy'
  set k : Spacetime := y - ax t - sp v - y' with hk
  have k3 : ‖k‖ ≤ ‖v‖ / 4 := (norm_sub_le _ _).trans (by linarith)
  have e : y - y' = k + ax t + sp v := by rw [hk]; abel
  have ta : ∀ a b : Spacetime, time (a + b) = time a + time b := fun a b => rfl
  have sa : ∀ a b : Spacetime, spatial (a + b) = spatial a + spatial b := fun a b => rfl
  have n1 := st_norm k
  have n2 : |time k| ≤ ‖v‖ / 4 := (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg ‖spatial k‖]) (norm_nonneg k)).trans k3
  have n3 : ‖spatial k‖ ≤ ‖v‖ / 4 := by
    refine le_trans ?_ k3
    nlinarith [sq_nonneg (time k), norm_nonneg k, norm_nonneg (spatial k)]
  change minkowskiSquare (y - y') < 0
  unfold minkowskiSquare
  rw [e, ta, ta, sa, sa, ax_t, ax_s, sp_t, sp_s, add_zero, add_zero]
  have n4 : ‖v‖ - ‖v‖ / 4 ≤ ‖spatial k + v‖ := by
    have := norm_sub_le (spatial k + v) (spatial k)
    rw [add_sub_cancel_left] at this
    linarith
  have n5 : |time k + t| < ‖v‖ / 2 := (abs_add_le _ _).trans_lt (by linarith)
  have n6 := abs_lt.1 n5
  nlinarith [norm_nonneg (spatial k + v)]

end Front
section Pointwise
open OMA.YMJointBound
variable {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)

/-- The vacuum expectation value with slot `p` moved by `v`. -/
def sform (hT : T.Axioms) {n : ℕ} (l : Fin (n + 1) → L.carrier) (p : Fin (n + 1)) (v : Space) :
    MultilinearMap ℂ (fun _ : Fin (n + 1) => YangMills.TestFunction) ℂ :=
  (form T hT l).compLinearMap fun i => if i = p then (sh (sp v)).toLinearMap else LinearMap.id

lemma sform_apply (hT : T.Axioms) {n : ℕ} (l : Fin (n + 1) → L.carrier) (p : Fin (n + 1)) (v : Space) (f : Fin (n + 1) → YangMills.TestFunction) :
    sform T hT l p v f = T.fields.vacuumExpectation l fun i => if i = p then sh (sp v) (f i) else f i := by
  change T.fields.vacuumExpectation l _ = _
  congr 1
  funext i
  change (if i = p then (sh (sp v)).toLinearMap else LinearMap.id : YangMills.TestFunction →ₗ[ℂ] YangMills.TestFunction) (f i) = _
  split_ifs <;> rfl

lemma prod_le {n j : ℕ} (f : Fin n → YangMills.TestFunction) {K : ℝ} (hK : ∀ i, P Spacetime j (f i) ≤ K) : ∏ i, P Spacetime j (f i) ≤ K ^ n := by
  refine (Finset.prod_le_prod (fun _ _ => apply_nonneg _ _) fun i _ => hK i).trans (le_of_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma bk_ofFn {n : ℕ} (l : Fin n → L.carrier) (f : Fin n → YangMills.TestFunction) :
    bk T (List.ofFn fun i => (l i, f i)) = List.ofFn fun i => (T.adjointLabel (l i.rev), conjugateTest (f i.rev)) := by
  unfold bk
  rw [List.map_ofFn]
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  simp only [List.length_reverse, List.length_ofFn] at h1 h2
  rw [List.getElem_reverse, List.getElem_ofFn, List.getElem_ofFn]
  simp only [Function.comp, List.length_ofFn]
  have : (⟨n - 1 - k, by omega⟩ : Fin n) = Fin.rev ⟨k, h2⟩ := by ext; simp [Fin.rev]; omega
  rw [this]

/-- The bound for tests supported in a ball of an eighth of the distance. -/
lemma near_bound (hT : T.Axioms) {n : ℕ} (l : Fin n → L.carrier) (a : L.carrier) (p : Fin (n + 1)) {c : ℝ} (hc : 0 < c)
    (hm : ∀ f, inner ℂ T.fields.vacuum.1 (T.fields.field (T.adjointLabel a) f T.fields.vacuum).1 = 0)
    (hg : ∀ f, T.energyMomentum.projection {p | 0 < time p ∧ time p < c} (T.fields.field (T.adjointLabel a) f T.fields.vacuum).1 = 0) :
    ∃ (C : ℝ) (j0 : ℕ), 0 ≤ C ∧ ∀ j ≥ j0, ∀ (K : ℝ), 1 ≤ K → ∀ (v : Space), 0 < ‖v‖ → ∀ f : Fin (n + 1) → YangMills.TestFunction,
      (∀ i, P Spacetime j (f i) ≤ K) → (∀ i, ∀ y ∈ tsupport (f i : Spacetime → ℂ), ‖y‖ ≤ ‖v‖ / 8) →
      ‖sform T hT (p.insertNth (α := fun _ => L.carrier) a l) p v f‖ ≤ C * ((2 * (1 + ‖v‖) ^ j * K) ^ (n + 1)) ^ 2 * Real.exp (-(c / 32 * ‖v‖)) := by
  obtain ⟨C1, j1, hC1, h1⟩ := vec_bound T hT l
  obtain ⟨C2, j2, hC2, h2⟩ := vec_bound T hT fun i : Fin n => T.adjointLabel (l i.rev)
  obtain ⟨C3, j3, hC3, h3⟩ := vec_bound T hT fun _ : Fin 1 => a
  obtain ⟨C4, j4, hC4, h4⟩ := vec_bound T hT fun _ : Fin 1 => T.adjointLabel a
  refine ⟨(C2 + C3) ^ 2 + (C4 + C1) ^ 2, max (max j1 j2) (max j3 j4), by positivity, fun j hj K hK v hv f hf hs => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hj
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hj
  let R := 2 * (1 + ‖v‖) ^ j
  have hR : 1 ≤ R := by
    have : (1 : ℝ) ≤ (1 + ‖v‖) ^ j := one_le_pow₀ (by linarith)
    simp only [R]; linarith
  have hRK : 1 ≤ R * K := one_le_mul_of_one_le_of_one_le hR hK
  have hKR : K ≤ R * K := le_mul_of_one_le_left (by linarith) hR
  let Y := (R * K) ^ (n + 1)
  have y1 : K ^ n ≤ Y := (pow_le_pow_left₀ (by linarith) hKR n).trans (pow_le_pow_right₀ hRK (Nat.le_succ n))
  have y2 : (R * K) ^ 1 ≤ Y := pow_le_pow_right₀ hRK (by omega)
  have hY : 0 ≤ Y := by positivity
  let g := sh (sp v) (f p)
  let w := List.ofFn fun i : Fin n => (l i, f (p.succAbove i))
  have hgP : P Spacetime j g ≤ R * K := (P_sh j (sp v) (f p)).trans (by
    rw [sp_norm]; exact mul_le_mul_of_nonneg_left (hf p) (by positivity))
  have hP : ∀ {j' : ℕ}, j' ≤ j → ∀ q : YangMills.TestFunction, P Spacetime j' q ≤ P Spacetime j q := fun h q => P_mono h q
  have b1 : ‖(T.fields.vector w).1‖ ≤ C1 * Y := (h1 _).trans (mul_le_mul_of_nonneg_left
    ((prod_le _ fun i => (hP a1 _).trans (hf _)).trans y1) hC1)
  have b2 : ‖(T.fields.vector (bk T w)).1‖ ≤ C2 * Y := by
    simp only [w]
    rw [bk_ofFn]
    exact (h2 _).trans (mul_le_mul_of_nonneg_left ((prod_le _ fun i => ((hP a2 _).trans (P_conj j _)).trans (hf _)).trans y1) hC2)
  have b3 : ‖(T.fields.field a g T.fields.vacuum).1‖ ≤ C3 * Y := by
    have := h3 fun _ => g
    refine this.trans (mul_le_mul_of_nonneg_left ((prod_le _ fun i => (hP a3 _).trans hgP).trans y2) hC3)
  have b4 : ‖(T.fields.field (T.adjointLabel a) (conjugateTest g) T.fields.vacuum).1‖ ≤ C4 * Y := by
    have := h4 fun _ => conjugateTest g
    refine this.trans (mul_le_mul_of_nonneg_left ((prod_le _ fun i => ((hP a4 _).trans (P_conj j _)).trans hgP).trans y2) hC4)
  have hsep : ∀ t : ℝ, |t| < ‖v‖ / 4 → ∀ i : Fin n, FieldSystem.SpacelikeSeparated (sh (ax t) g) (f (p.succAbove i)) := fun t ht i =>
    far_sep hv (hs p) (hs _) ht
  have key := mid_bound T hT hc (ρ := ‖v‖ / 4) (by positivity) a g w (hm _) (hg _) (fun t ht q hq => by
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hq
    exact hsep t ht i)
  have e1 : sform T hT (p.insertNth (α := fun _ => L.carrier) a l) p v f = inner ℂ T.fields.vacuum.1 (T.fields.field a g (T.fields.vector w)).1 := by
    rw [sform_apply]
    unfold FieldSystem.vacuumExpectation
    have a0 : sh (ax 0) g = g := by
      have : ax 0 = 0 := by simp [ax]
      ext y; rw [sh_apply, this, sub_zero]
    rw [pull_front T hT n _ p (fun i => by
      have := hsep 0 (by simpa using hv) i
      rw [a0] at this
      simpa [Fin.succAbove_ne] using this)]
    simp [Fin.succAbove_ne, g, w]
  rw [e1]
  have ex : -(c * (‖v‖ / 4) / 8) = -(c / 32 * ‖v‖) := by ring
  rw [ex] at key
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
  have q1 := pow_le_pow_left₀ (by positivity) (add_le_add b2 b3) 2
  have q2 := pow_le_pow_left₀ (by positivity) (add_le_add b4 b1) 2
  refine (add_le_add q1 q2).trans (le_of_eq ?_)
  change _ = ((C2 + C3) ^ 2 + (C4 + C1) ^ 2) * Y ^ 2
  ring

/-- **Smeared correlations decay in the position of one field.** -/
theorem pt_decay (hT : T.Axioms) {n : ℕ} (l : Fin n → L.carrier) (a : L.carrier) (p : Fin (n + 1)) {c : ℝ} (hc : 0 < c)
    (hm : ∀ f, inner ℂ T.fields.vacuum.1 (T.fields.field (T.adjointLabel a) f T.fields.vacuum).1 = 0)
    (hg : ∀ f, T.energyMomentum.projection {p | 0 < time p ∧ time p < c} (T.fields.field (T.adjointLabel a) f T.fields.vacuum).1 = 0)
    (f : Fin (n + 1) → YangMills.TestFunction) :
    ∃ M, ∀ v : Space, (1 + ‖v‖) ^ 5 * ‖sform T hT (p.insertNth (α := fun _ => L.carrier) a l) p v f‖ ≤ M := by
  classical
  obtain ⟨C, j0, hC, h1⟩ := near_bound T hT l a p hc hm hg
  obtain ⟨C', j1, hC', h2⟩ := vev_bound T hT (p.insertNth (α := fun _ => L.carrier) a l)
  let j := max j0 j1
  let N := 5 + j * (n + 1)
  let B := sform T hT (p.insertNth (α := fun _ => L.carrier) a l) p
  choose K0 hK0 hcut using fun i => cuts (f i) j N
  let K := ∑ i, K0 i
  have hKi : ∀ i, K0 i ≤ K := fun i => Finset.single_le_sum (f := K0) (fun i _ => zero_le_one.trans (hK0 i)) (Finset.mem_univ i)
  have hK : 1 ≤ K := (hK0 p).trans (hKi p)
  -- the bound without decay
  have hB : ∀ v g, ‖B v g‖ ≤ C' * ∏ i, (2 * (1 + ‖v‖) ^ j * P Spacetime j (g i)) := fun v g => by
    simp only [B]
    rw [sform_apply]
    refine (h2 _).trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => apply_nonneg _ _) fun i _ => ?_) hC')
    change P Spacetime j1 _ ≤ _
    refine (P_mono (le_max_right j0 j1) _).trans ?_
    have h0 := apply_nonneg (P Spacetime j) (g i)
    split_ifs with h
    · have := P_sh j (sp v) (g i)
      rwa [sp_norm] at this
    · have : (1 : ℝ) ≤ (1 + ‖v‖) ^ j := one_le_pow₀ (by linarith [norm_nonneg v])
      exact le_mul_of_one_le_left h0 (by linarith)
  obtain ⟨E, hE0, hE⟩ := expo (5 + j * (n + 1) * 2) (c := c / 32) (by positivity)
  let M1 := 17 ^ 5 * (C' * ∏ i, (2 * 17 ^ j * P Spacetime j (f i)))
  let M2 := C * ((2 * K) ^ (n + 1)) ^ 2 * E
  let M3 := C' * (2 * K) ^ (n + 1) * 17 ^ N
  have hM1 : 0 ≤ M1 := mul_nonneg (by positivity) (mul_nonneg hC' (Finset.prod_nonneg fun i _ => mul_nonneg (by positivity) (apply_nonneg _ _)))
  have hM2 : 0 ≤ M2 := by positivity
  have hM3 : 0 ≤ M3 := by positivity
  refine ⟨M1 + ∑ s : Finset (Fin (n + 1)), (M2 + M3), fun v => ?_⟩
  have hsum : 0 ≤ ∑ s : Finset (Fin (n + 1)), (M2 + M3) := Finset.sum_nonneg fun _ _ => by positivity
  have hv0 := norm_nonneg v
  rcases lt_or_ge ‖v‖ 16 with hv | hv
  · have k1 : (1 + ‖v‖) ^ 5 * ‖B v f‖ ≤ M1 := by
      refine mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 5) ((hB v f).trans (mul_le_mul_of_nonneg_left ?_ hC')) (norm_nonneg _) (by positivity)
      refine Finset.prod_le_prod (fun i _ => mul_nonneg (by positivity) (apply_nonneg _ _)) fun i _ => ?_
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) j) zero_le_two) (apply_nonneg _ _)
    exact k1.trans (le_add_of_nonneg_right hsum)
  let ρ := ‖v‖ / 16
  have hρ : 1 ≤ ρ := by simp only [ρ]; linarith
  have hρ0 : 0 < ρ := by linarith
  choose h t hht hh1 hh2 ht using fun i => hcut i ρ hρ
  have e1 : f = h + t := funext hht
  change (1 + ‖v‖) ^ 5 * ‖B v f‖ ≤ _
  rw [e1, MultilinearMap.map_add_univ]
  refine le_trans ((mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_) (le_add_of_nonneg_left hM1)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases hs : s = Finset.univ
  · refine le_trans ?_ (le_add_of_nonneg_right hM3)
    have e2 : s.piecewise h t = h := by rw [hs]; exact Finset.piecewise_univ h t
    rw [e2]
    have k1 := h1 j (le_max_left _ _) K hK v (by linarith) h (fun i => (hh2 i).trans (hKi i)) (fun i y hy => (hh1 i y hy).trans (by simp only [ρ]; linarith))
    refine (mul_le_mul_of_nonneg_left k1 (by positivity)).trans ?_
    have k2 := hE ‖v‖ hv0
    calc _ = C * ((2 * K) ^ (n + 1)) ^ 2 * ((1 + ‖v‖) ^ (5 + j * (n + 1) * 2) * Real.exp (-(c / 32 * ‖v‖))) := by
          have e3 : (1 + ‖v‖) ^ (5 + j * (n + 1) * 2) = (1 + ‖v‖) ^ 5 * (((1 + ‖v‖) ^ j) ^ (n + 1)) ^ 2 := by
            rw [pow_add, pow_mul, pow_mul]
          have e4 : 2 * (1 + ‖v‖) ^ j * K = 2 * K * (1 + ‖v‖) ^ j := by ring
          rw [e3, e4, mul_pow (2 * K) ((1 + ‖v‖) ^ j)]
          generalize ((1 + ‖v‖) ^ j) ^ (n + 1) = α
          generalize (2 * K) ^ (n + 1) = β
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left k2 (by positivity)
  · refine le_trans ?_ (le_add_of_nonneg_left hM2)
    obtain ⟨i0, hi0⟩ : ∃ i, i ∉ s := by
      by_contra hh
      push Not at hh
      exact hs (Finset.eq_univ_iff_forall.2 hh)
    let u := s.piecewise h t
    have hinv : (ρ ^ N)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hρ)
    have k1 : ∀ i, P Spacetime j (u i) ≤ K := fun i => by
      by_cases hi : i ∈ s
      · simp only [u, Finset.piecewise_eq_of_mem _ _ _ hi]; exact (hh2 i).trans (hKi i)
      · simp only [u, Finset.piecewise_eq_of_notMem _ _ _ hi]
        exact (ht i).trans ((mul_le_of_le_one_right (zero_le_one.trans (hK0 i)) hinv).trans (hKi i))
    have k2 : P Spacetime j (u i0) ≤ K * (ρ ^ N)⁻¹ := by
      simp only [u, Finset.piecewise_eq_of_notMem _ _ _ hi0]
      exact (ht i0).trans (mul_le_mul_of_nonneg_right (hKi i0) (by positivity))
    have k3 : ∏ i, (2 * (1 + ‖v‖) ^ j * P Spacetime j (u i)) ≤ (2 * (1 + ‖v‖) ^ j * K) ^ (n + 1) * (ρ ^ N)⁻¹ := by
      have h0 : ∀ i, 0 ≤ 2 * (1 + ‖v‖) ^ j * P Spacetime j (u i) := fun i => mul_nonneg (by positivity) (apply_nonneg _ _)
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
      have q1 : ∏ i ∈ Finset.univ.erase i0, (2 * (1 + ‖v‖) ^ j * P Spacetime j (u i)) ≤ (2 * (1 + ‖v‖) ^ j * K) ^ n := by
        refine (Finset.prod_le_prod (fun i _ => h0 i) fun i _ => mul_le_mul_of_nonneg_left (k1 i) (by positivity)).trans (le_of_eq ?_)
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left k2 (by positivity)) q1 (Finset.prod_nonneg fun i _ => h0 i) (by positivity)).trans (le_of_eq ?_)
      rw [pow_succ]; ring
    refine (mul_le_mul_of_nonneg_left ((hB v u).trans (mul_le_mul_of_nonneg_left k3 hC')) (by positivity)).trans ?_
    have k4 : (1 + ‖v‖) ^ N * (ρ ^ N)⁻¹ ≤ 17 ^ N := by
      rw [← div_eq_mul_inv, ← div_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ N
      rw [div_le_iff₀ hρ0]; simp only [ρ]; linarith
    calc _ = C' * (2 * K) ^ (n + 1) * ((1 + ‖v‖) ^ N * (ρ ^ N)⁻¹) := by
          have e3 : (1 + ‖v‖) ^ N = (1 + ‖v‖) ^ 5 * ((1 + ‖v‖) ^ j) ^ (n + 1) := by
            simp only [N]; rw [pow_add, pow_mul]
          have e4 : 2 * (1 + ‖v‖) ^ j * K = 2 * K * (1 + ‖v‖) ^ j := by ring
          rw [e3, e4, mul_pow (2 * K) ((1 + ‖v‖) ^ j)]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left k4 (by positivity)

/-- Uniform decay of the moved forms. -/
theorem unif_decay (hT : T.Axioms) {n : ℕ} (l : Fin n → L.carrier) (a : L.carrier) (p : Fin (n + 1)) {c : ℝ} (hc : 0 < c)
    (hm : ∀ f, inner ℂ T.fields.vacuum.1 (T.fields.field (T.adjointLabel a) f T.fields.vacuum).1 = 0)
    (hg : ∀ f, T.energyMomentum.projection {p | 0 < time p ∧ time p < c} (T.fields.field (T.adjointLabel a) f T.fields.vacuum).1 = 0) :
    ∃ (C : ℝ) (j : ℕ), 0 ≤ C ∧ ∀ (v : Space) f,
      ‖sform T hT (p.insertNth (α := fun _ => L.carrier) a l) p v f‖ ≤ C * ((1 + ‖v‖) ^ 5)⁻¹ * ∏ i, P Spacetime j (f i) := by
  obtain ⟨C, j, hC, h⟩ := joint_unif (fun v : Space => (((1 + ‖v‖) ^ 5 : ℝ) : ℂ) • sform T hT (p.insertNth (α := fun _ => L.carrier) a l) p v)
    (fun v f i => by
      obtain ⟨u, hu⟩ := slot_clm T hT (n + 1) (p.insertNth (α := fun _ => L.carrier) a l) T.fields.vacuum (fun i => if i = p then sh (sp v) (f i) else f i) i
      have e : (fun x => (((((1 + ‖v‖) ^ 5 : ℝ) : ℂ) • sform T hT (p.insertNth (α := fun _ => L.carrier) a l) p v) (Function.update f i x))) =
          fun x => (((1 + ‖v‖) ^ 5 : ℝ) : ℂ) * u ((if i = p then sh (sp v) else ContinuousLinearMap.id ℂ _) x) := funext fun x => by
        rw [MultilinearMap.smul_apply, sform_apply, smul_eq_mul, ← hu]
        congr 1
        unfold FieldSystem.vacuumExpectation
        congr 5
        funext k
        by_cases hk : k = i
        · subst hk
          simp only [Function.update_self]
          split_ifs <;> rfl
        · simp only [Function.update_of_ne hk]
      rw [e]
      fun_prop)
    (fun f => by
      obtain ⟨M, hM⟩ := pt_decay T hT l a p hc hm hg f
      refine ⟨M, fun v => ?_⟩
      rw [MultilinearMap.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact hM v)
  refine ⟨C, j, hC, fun v f => ?_⟩
  have := h v f
  rw [MultilinearMap.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
  have h0 : (0 : ℝ) < (1 + ‖v‖) ^ 5 := by have := norm_nonneg v; positivity
  rw [mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ h0]
  linarith

end Pointwise

section UnifKernel
open OMA.YMKernel OMA.YMJointBound

/-- The kernel theorem with a bound that is uniform in the form. -/
theorem kernel_unif (n j : ℕ) : ∃ Q : Seminorm ℂ 𝓢(Points n, ℂ), Continuous Q ∧
    ∀ (A : ℝ), 0 ≤ A → ∀ B : MultilinearMap ℂ (fun _ : Fin n => YangMills.TestFunction) ℂ,
      (∀ f, ‖B f‖ ≤ A * ∏ i, P Spacetime j (f i)) →
      ∃ Λ : 𝓢(Points n, ℂ) →L[ℂ] ℂ, (∀ f : Fin n → YangMills.TestFunction, Λ (OMA.YMKernel.tensorS f) = B f) ∧ ∀ F, ‖Λ F‖ ≤ A * Q F := by
  let p : Seminorm ℂ YangMills.TestFunction :=
    (Finset.Iic (j, j)).sup (schwartzSeminormFamily ℂ Spacetime ℂ)
  have hp : Continuous p := OMA.YMKernel.sup_cont _
  obtain ⟨φ, hφ⟩ := window
  obtain ⟨c, hc0, hc⟩ := OMA.YMKernel.pts_int n
  let Φ : 𝓢(Points n, ℂ) := OMA.YMKernel.tensorS fun _ => φ
  obtain ⟨K, D, hD, h1⟩ := packet_growth φ p hp
  obtain ⟨q, hq, h2⟩ := coef_decay Φ ((K + (Module.finrank ℝ Spacetime + 1)) * n)
  have hw : Integrable (wtn (n := n)) := Integrable.fintype_prod
    (f := fun _ (z : Spacetime × Spacetime) => wt Spacetime z.1 * wt Spacetime z.2) fun _ => wt2_int
  let I : ℝ := ∫ z : Fin n → Spacetime × Spacetime, wtn z
  have hI : 0 ≤ I := integral_nonneg fun z => wtn_nonneg z
  let C : NNReal := ⟨‖c⁻¹‖ * (D ^ n * I), by positivity⟩
  refine ⟨C • q, hq.const_smul C, fun A hA B hB => ?_⟩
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
  have hb0 : ∀ F, ‖Λ₀ F‖ ≤ (A * D ^ n * I) * q F := fun F => by
    change ‖∫ z, coef Φ F (posn z) (momn z) * B (packs φ z)‖ ≤ _
    have e : (A * D ^ n * I) * q F = ∫ z : Fin n → Spacetime × Spacetime, (A * D ^ n * wtn z) * q F := by
      rw [integral_mul_const, integral_const_mul]
    rw [e]
    exact norm_integral_le_of_norm_le ((hw.const_mul _).mul_const _) (Eventually.of_forall (hbd F))
  let C0 : NNReal := ⟨A * D ^ n * I, by positivity⟩
  have hΛ : Continuous Λ₀ := OMA.YMKernel.lin_cont Λ₀ (C0 • q) (hq.const_smul C0) hb0
  refine ⟨c⁻¹ • (⟨Λ₀, hΛ⟩ : 𝓢(Points n, ℂ) →L[ℂ] ℂ), fun f => ?_, fun F => ?_⟩
  · change c⁻¹ * ∫ z, coef Φ (OMA.YMKernel.tensorS f) (posn z) (momn z) * B (packs φ z) = B f
    have h7 : ∀ z, coef Φ (OMA.YMKernel.tensorS f) (posn z) (momn z) * B (packs φ z) =
        c * ((∏ i, coef φ (f i) (z i).1 (z i).2) * B (packs φ z)) := by
      intro z
      rw [coef_tensor hc φ f z, mul_assoc]
    simp only [h7]
    rw [integral_const_mul, inv_mul_cancel_left₀ hc0, ← multi φ hφ p hp n B A hA hB f]
  · change ‖c⁻¹ * Λ₀ F‖ ≤ A * ((‖c⁻¹‖ * (D ^ n * I)) * q F)
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (hb0 F) (norm_nonneg _)).trans (le_of_eq ?_)
    ring

end UnifKernel
section LaplBound
open OMA.YMLaplace OMA.YMJointBound
open scoped FourierTransform

/-- The configuration with slot `p` at `v` and the others at the origin. -/
def slot {n : ℕ} (p : Fin n) (v : Space) : Points n := WithLp.toLp 2 fun i => if i = p then sp v else 0

lemma sh_zero (f : YangMills.TestFunction) : sh 0 f = f := by ext y; rw [sh_apply, sub_zero]

lemma slot_tensor {n : ℕ} (p : Fin n) (v : Space) (f : Fin n → YangMills.TestFunction) :
    SchwartzMap.compSubConstCLM ℂ (slot p v) (OMA.YMKernel.tensorS f) = OMA.YMKernel.tensorS fun i => if i = p then sh (sp v) (f i) else f i := by
  ext x
  change ∏ i, f i ((x - slot p v).ofLp i) = ∏ i, (if i = p then sh (sp v) (f i) else f i) (x.ofLp i)
  refine Finset.prod_congr rfl fun i _ => ?_
  change f i (x.ofLp i - (if i = p then sp v else 0)) = _
  split_ifs
  · rfl
  · rw [sub_zero]

/-- The transform of a functional decaying in slot `p` decays in the position of slot `p`. -/
theorem lapl_slot {n : ℕ} {Λ : 𝓢(Points n, ℂ) →L[ℂ] ℂ} (hΛ : Sup Λ) (c : ℂ) (p : Fin n) {Q : Seminorm ℂ 𝓢(Points n, ℂ)} (hQ : Continuous Q)
    (hd : ∀ v F, ‖Λ (SchwartzMap.compSubConstCLM ℂ (slot p v) F)‖ ≤ ((1 + ‖v‖) ^ 5)⁻¹ * Q F) :
    ∃ (A : ℝ) (K : ℕ), 0 ≤ A ∧ ∀ (z : Fin n → ℂ), ∀ δ ∈ Ioc (0 : ℝ) 1, (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X : Fin n → Space,
      ‖Lapl Λ c z X‖ ≤ A * ((1 + ‖z‖ + ‖Function.update X p 0‖) / δ) ^ K * ((1 + ‖X p‖) ^ 5)⁻¹ := by
  obtain ⟨K1, q, hq, h1⟩ := semi_growth Q hQ
  obtain ⟨A2, r, hA2, hr, h2⟩ := tens_bound (q.comp (pull n).toLinearMap) (hq.comp (pull n).continuous)
  obtain ⟨C, K, hC, h3⟩ := lap_growth (fsemi r) (fsemi_cont hr)
  let N := ‖pt n‖
  have hN : 0 ≤ N := norm_nonneg _
  refine ⟨‖c⁻¹‖ * ((1 + N) ^ K1 * (A2 * (C * 4 ^ K) ^ n)), K1 + K * n, by positivity, fun z δ hδ h X => ?_⟩
  have hz : z ∈ Hierarchy.orderedTube n := fun i j hij => by
    have := h i j hij
    change (z i).im < (z j).im
    linarith [hδ.1]
  set X0 := Function.update X p 0 with hX0
  let W := (1 + ‖z‖ + ‖X0‖) / δ
  have hz0 := norm_nonneg z
  have hx0 := norm_nonneg X0
  have hW0 : 1 + ‖z‖ + ‖X0‖ ≤ W := (le_div_iff₀ hδ.1).2 (mul_le_of_le_one_right (by positivity) hδ.2)
  have hW : 1 ≤ W := by linarith
  have e1 : pt n (0, X) = pt n (0, X0) + slot p (X p) := by
    refine PiLp.ext fun i => ?_
    change pt1 0 (X i) = pt1 0 (X0 i) + (if i = p then sp (X p) else 0)
    by_cases hi : i = p
    · subst hi
      have e : sp (X i) = pt1 0 (X i) := rfl
      rw [if_pos rfl, e, ← pt1_add, hX0, Function.update_self, zero_add, zero_add]
    · rw [if_neg hi, add_zero, hX0, Function.update_of_ne hi]
  have e2 : SchwartzMap.compSubConstCLM ℂ (pt n (0, X)) (ker z) =
      SchwartzMap.compSubConstCLM ℂ (slot p (X p)) (SchwartzMap.compSubConstCLM ℂ (pt n (0, X0)) (ker z)) := by
    ext y
    simp only [SchwartzMap.compSubConstCLM_apply]
    rw [e1]; congr 1; abel
  have k1 : ∀ k : Fin n, r (𝓕 (lap (bs k) (wid z) (dif z k) 0)) ≤ C * 4 ^ K * W ^ K := by
    intro k
    have h2 := h3 (bs k) (wid z) δ (dif z k) 0 (wid_gd hz k) hδ.1 hδ.2 fun hk => by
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
      rw [inv_inv, norm_zero]
      linarith [dif_norm z k]
  have k2 : q (ker z) ≤ A2 * (C * 4 ^ K * W ^ K) ^ n := by
    have := h2 fun k => 𝓕 (lap (bs k) (wid z) (dif z k) 0)
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hA2)
    refine (Finset.prod_le_prod (fun _ _ => apply_nonneg _ _) fun k _ => k1 k).trans (le_of_eq ?_)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have k3 : ‖pt n ((0 : Fin n → ℝ), X0)‖ ≤ N * ‖X0‖ := by
    refine ((pt n).le_opNorm _).trans (le_of_eq ?_)
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg X0)]
  have k4 : (1 + ‖pt n ((0 : Fin n → ℝ), X0)‖) ^ K1 ≤ ((1 + N) * W) ^ K1 := by
    refine pow_le_pow_left₀ (by positivity) ?_ K1
    nlinarith
  have k5 : Q (SchwartzMap.compSubConstCLM ℂ (pt n (0, X0)) (ker z)) ≤ ((1 + N) * W) ^ K1 * (A2 * (C * 4 ^ K * W ^ K) ^ n) :=
    (h1 _ _).trans (mul_le_mul k4 k2 (apply_nonneg _ _) (by positivity))
  rw [Lapl_at hΛ c hz, e2, norm_mul]
  refine (mul_le_mul_of_nonneg_left ((hd _ _).trans (mul_le_mul_of_nonneg_left k5 (by positivity))) (norm_nonneg _)).trans (le_of_eq ?_)
  change _ = ‖c⁻¹‖ * ((1 + N) ^ K1 * (A2 * (C * 4 ^ K) ^ n)) * W ^ (K1 + K * n) * _
  rw [mul_pow (1 + N) W, mul_pow (C * 4 ^ K) (W ^ K), ← pow_mul, pow_add]
  ring

end LaplBound
section Last
open OMA.YMJointBound
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

lemma tx_t' {n : ℕ} (p : (Fin n → ℝ) × (Fin n → Space)) (i : Fin n) : YangMills.time (((tx n).symm p).ofLp i) = p.1 i :=
  congrFun (congrArg Prod.fst ((tx n).apply_symm_apply p)) i

lemma tx_s' {n : ℕ} (p : (Fin n → ℝ) × (Fin n → Space)) : Hierarchy.spatialPoints ((tx n).symm p) = p.2 :=
  congrArg Prod.snd ((tx n).apply_symm_apply p)

lemma tx_i' {n : ℕ} (p : (Fin n → ℝ) × (Fin n → Space)) : Hierarchy.imaginaryTimes ((tx n).symm p) = fun i => (p.1 i : ℂ) * Complex.I :=
  congrArg (fun q : (Fin n → ℝ) × (Fin n → Space) => fun i => (q.1 i : ℂ) * Complex.I) ((tx n).apply_symm_apply p)

/-- The stored continuation is jointly continuous. -/
lemma cont_joint (hU : T.Reconstructed) {n : ℕ} (v : Fin n → T.Tag) (hgr : Gr (T.continuation v)) :
    ContinuousOn (fun p : (Fin n → ℂ) × (Fin n → Space) => T.continuation v p.1 p.2) (Hierarchy.orderedTube n ×ˢ univ) := by
  have hr : ∀ p : (Fin n → ℝ) × (Fin n → Space), StrictMono p.1 →
      T.continuation v (fun i => p.1 i * Complex.I) p.2 = T.correlation (some T.selected) v ((tx n).symm p) := fun p hp => by
    have h1 := hU.root v ((tx n).symm p) (by
      have : (fun i => YangMills.time (((tx n).symm p).ofLp i)) = p.1 := funext fun i => tx_t' p i
      change StrictMono fun i => YangMills.time (((tx n).symm p).ofLp i)
      rw [this]; exact hp)
    rw [tx_i', tx_s'] at h1
    exact h1
  refine joint (fun X => hU.analytic v X) hgr fun z hz => spread (fun X => hU.analytic v X) hgr (fun t ht => ?_) hz
  have e : (fun X => T.continuation v (fun i => (t i : ℂ) * Complex.I) X) =
      fun X => T.correlation (some T.selected) v ((tx n).symm (t, X)) := funext fun X => hr (t, X) ht
  rw [e, ← continuousOn_univ]
  refine (hU.smooth (some T.selected) v).continuousOn.comp (f := fun X => (tx n).symm (t, X)) ?_ fun X _ => ?_
  · exact ((tx n).symm.continuous.comp (by fun_prop : Continuous fun X : Fin n → Space => (t, X))).continuousOn
  · intro i j hij
    refine ht.injective ?_
    have := congrArg YangMills.time hij
    rwa [tx_t', tx_t'] at this

/-- **Decay of the continued correlations in the position of one field.** -/
theorem cont_decay (hU : T.Reconstructed) (hgr : ∀ n (v : Fin n → T.Tag), Gr (T.continuation v)) (a : T.Tag)
    (hm : ∀ f, inner ℂ T.theory.fields.vacuum.1 (T.theory.fields.field (T.toLabel a.1 a.2) f T.theory.fields.vacuum).1 = 0)
    (hgap : ∃ k : ℕ, ∀ f, T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / (k + 1 : ℝ)}
      (T.theory.fields.field (T.theory.adjointLabel (T.toLabel a.1 a.2)) f T.theory.fields.vacuum).1 = 0)
    (n : ℕ) (v : Fin n → T.Tag) (p : Fin (n + 1)) : ∃ (A : ℝ) (K : ℕ),
      ∀ z, ∀ δ ∈ Ioc (0 : ℝ) 1, (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X,
        ‖T.continuation (p.insertNth (α := fun _ => T.Tag) a v) z X‖ ≤
          A * ((1 + ‖z‖ + ‖X ∘ p.succAbove‖) / δ) ^ K * (1 + ‖X p‖) ^ (-5 : ℝ) := by
  have hT := hU.wightman
  have hF := hU.faithful
  have hV : ∃ V : ℕ → Submodule ℂ T.labels.carrier, (∀ d, FiniteDimensional ℂ (V d)) ∧ ∀ l, ∃ d, l ∈ V d := by
    refine ⟨fun d => LinearMap.range (T.toLabel d), fun d => inferInstance, fun l => ?_⟩
    obtain ⟨a, ha⟩ := hU.covers l
    exact ⟨a.1, a.2, ha⟩
  obtain ⟨k, hk⟩ := hgap
  let la := T.toLabel a.1 a.2
  let lv : Fin n → T.labels.carrier := fun i => T.toLabel (v i).1 (v i).2
  let l := p.insertNth (α := fun _ => T.labels.carrier) la lv
  have hm' : ∀ f, inner ℂ T.theory.fields.vacuum.1 (T.theory.fields.field (T.theory.adjointLabel la) f T.theory.fields.vacuum).1 = 0 := fun f => by
    have h1 := hT.w1.adjoint la (conjugateTest f) T.theory.fields.vacuum T.theory.fields.vacuum
    rw [conj_conj] at h1
    rw [← h1, ← inner_conj_symm, hm, map_zero]
  obtain ⟨C0, j, hC0, hdec⟩ := unif_decay T.theory hT lv la p (c := 1 / (k + 1 : ℝ)) (by positivity) hm' hk
  -- the distribution of the word
  obtain ⟨B, hB, hs⟩ := OMA.YMCont.supp _ _ T.theory hT (OMA.YMCont.lab _ _ T.theory hT hF hV) (n + 1) l
  obtain ⟨Λ, hΛ⟩ := OMA.YMKernel.kernel (n + 1) B (by
    obtain ⟨A, j, _, h⟩ := vev_bound T.theory hT l
    exact ⟨A, j, fun f => by rw [hB]; exact h f⟩)
  have hSup : OMA.YMLaplace.Sup Λ := OMA.YMCont.trans (n + 1) B Λ (OMA.YMCont.den (n + 1))
    (fun f => ⟨OMA.YMKernel.tensorS f, fun _ => rfl, hΛ f⟩) hs
  obtain ⟨Q, hQ, hker⟩ := kernel_unif (n + 1) j
  have hmove : ∀ w F, ‖Λ (SchwartzMap.compSubConstCLM ℂ (slot p w) F)‖ ≤ ((1 + ‖w‖) ^ 5)⁻¹ * (C0.toNNReal • Q) F := fun w F => by
    obtain ⟨Λ', h1, h2⟩ := hker (C0 * ((1 + ‖w‖) ^ 5)⁻¹) (by positivity) (sform T.theory hT l p w) (hdec w)
    have h3 : Λ.comp (SchwartzMap.compSubConstCLM ℂ (slot p w)) = Λ' := by
      refine ContinuousLinearMap.ext_on (OMA.YMCont.den (n + 1)) ?_
      rintro F ⟨f, hf⟩
      have e : F = OMA.YMKernel.tensorS f := by ext x; exact hf x
      rw [e, h1, ContinuousLinearMap.comp_apply, slot_tensor, hΛ, hB, sform_apply]
    have h4 := h2 F
    rw [← h3] at h4
    refine h4.trans (le_of_eq ?_)
    change _ = ((1 + ‖w‖) ^ 5)⁻¹ * ((C0.toNNReal : ℝ) * Q F)
    rw [Real.coe_toNNReal _ hC0]; ring
  obtain ⟨c, h1, h2, h3, h4⟩ := OMA.YMLaplace.laplace_c (n + 1) Λ hSup
  obtain ⟨A, K, hA, hAK⟩ := lapl_slot hSup c p (hQ.const_smul C0.toNNReal) hmove
  let tv := p.insertNth (α := fun _ => T.Tag) a v
  have hl : (fun i => T.toLabel (tv i).1 (tv i).2) = l := by
    funext i
    refine p.succAboveCases ?_ (fun i => ?_) i
    · have q1 : tv p = a := Fin.insertNth_apply_same (α := fun _ => T.Tag) p a v
      have q2 : l p = la := Fin.insertNth_apply_same (α := fun _ => T.labels.carrier) p la lv
      rw [q2]
      exact congrArg (fun b : T.Tag => T.toLabel b.1 b.2) q1
    · have q1 : tv (p.succAbove i) = v i := Fin.insertNth_apply_succAbove (α := fun _ => T.Tag) p a v i
      have q2 : l (p.succAbove i) = lv i := Fin.insertNth_apply_succAbove (α := fun _ => T.labels.carrier) p la lv i
      rw [q2]
      exact congrArg (fun b : T.Tag => T.toLabel b.1 b.2) q1
  refine ⟨A, K, fun z δ hδ hz X => ?_⟩
  have hzt : z ∈ Hierarchy.orderedTube (n + 1) := fun i j hij => by
    have := hz i j hij
    change (z i).im < (z j).im
    linarith [hδ.1]
  have e := uniq2 (cont_joint T hU tv (hgr _ tv)) h2.continuousOn (fun X => hU.analytic tv X) h1 (hgr _ tv) h3
    (v := T.theory.fields.vacuumExpectation l)
    (fun h hh tests => by have := hU.boundary tv h hh tests; rw [← hl]; exact this)
    (fun h hh tests => by
      have := h4 h hh (OMA.YMKernel.tensorS tests)
      rw [hΛ, hB] at this
      exact this) hzt X
  rw [e]
  have b7 : (1 + ‖X p‖) ^ (-5 : ℝ) = ((1 + ‖X p‖) ^ 5)⁻¹ := by
    rw [Real.rpow_neg (by positivity)]; congr 1; exact_mod_cast Real.rpow_natCast (1 + ‖X p‖) 5
  rw [b7]
  refine (hAK z δ hδ hz X).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (by positivity) hδ.1.le) ?_ K) hA) (by positivity))
  refine div_le_div_of_nonneg_right ?_ hδ.1.le
  have : ‖Function.update X p 0‖ ≤ ‖X ∘ p.succAbove‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
    refine p.succAboveCases ?_ (fun i => ?_) i
    · rw [Function.update_self, norm_zero]; exact norm_nonneg _
    · rw [Function.update_of_ne (Fin.succAbove_ne p i)]
      exact norm_le_pi_norm (X ∘ p.succAbove) i
  linarith

end Last

section Centered
variable {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)

/-- The vacuum mean of a field. -/
def mean (l : L.carrier) (f : YangMills.TestFunction) : ℂ :=
  inner ℂ T.fields.vacuum.1 (T.fields.field l f T.fields.vacuum).1

lemma mean_add_l (l l' : L.carrier) (f : YangMills.TestFunction) : mean T (l + l') f = mean T l f + mean T l' f := by
  unfold mean
  rw [map_add, LinearMap.add_apply, LinearMap.add_apply, Submodule.coe_add, inner_add_right]

lemma mean_smul_l (c : ℂ) (l : L.carrier) (f : YangMills.TestFunction) : mean T (c • l) f = c * mean T l f := by
  unfold mean
  rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, Submodule.coe_smul, inner_smul_right]

lemma mean_add_f (l : L.carrier) (f f' : YangMills.TestFunction) : mean T l (f + f') = mean T l f + mean T l f' := by
  unfold mean
  rw [map_add, LinearMap.add_apply, Submodule.coe_add, inner_add_right]

lemma mean_smul_f (c : ℂ) (l : L.carrier) (f : YangMills.TestFunction) : mean T l (c • f) = c * mean T l f := by
  unfold mean
  rw [map_smul, LinearMap.smul_apply, Submodule.coe_smul, inner_smul_right]

/-- The fields with their vacuum means removed. -/
def cenF : FieldSystem H L where
  domain := T.fields.domain
  vacuum := T.fields.vacuum
  field :=
    { toFun := fun l =>
        { toFun := fun f => T.fields.field l f - mean T l f • LinearMap.id
          map_add' := fun f f' => by rw [map_add, mean_add_f, add_smul]; abel
          map_smul' := fun c f => by rw [map_smul, mean_smul_f, mul_smul, RingHom.id_apply, smul_sub] }
      map_add' := fun l l' => by
        refine LinearMap.ext fun f => ?_
        change T.fields.field (l + l') f - mean T (l + l') f • LinearMap.id =
          (T.fields.field l f - mean T l f • LinearMap.id) + (T.fields.field l' f - mean T l' f • LinearMap.id)
        rw [map_add, LinearMap.add_apply, mean_add_l, add_smul]; abel
      map_smul' := fun c l => by
        refine LinearMap.ext fun f => ?_
        change T.fields.field (c • l) f - mean T (c • l) f • LinearMap.id =
          c • (T.fields.field l f - mean T l f • LinearMap.id)
        rw [map_smul, LinearMap.smul_apply, mean_smul_l, mul_smul, smul_sub] }

/-- The centered theory. -/
def cen : WightmanTheory H L where
  fields := cenF T
  adjointLabel := T.adjointLabel
  translations := T.translations
  energyMomentum := T.energyMomentum
  poincare := T.poincare
  translationCompatibility := T.translationCompatibility

lemma cen_apply (l : L.carrier) (f : YangMills.TestFunction) (v : T.fields.domain) :
    ((cen T).fields.field l f v).1 = (T.fields.field l f v).1 - mean T l f • v.1 := rfl

lemma cen_eq (l : L.carrier) (f : YangMills.TestFunction) (v : T.fields.domain) :
    (cen T).fields.field l f v = T.fields.field l f v - mean T l f • v := rfl

lemma vac_one (hT : T.Axioms) : inner ℂ T.fields.vacuum.1 T.fields.vacuum.1 = (1 : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K, hT.w1.domain.normalizedVacuum]; norm_num

lemma mean_star (hT : T.Axioms) (l : L.carrier) (f : YangMills.TestFunction) :
    mean T (T.adjointLabel l) (conjugateTest f) = starRingEnd ℂ (mean T l f) := by
  unfold mean
  rw [← hT.w1.adjoint, inner_conj_symm]

lemma mean_cov (hT : T.Axioms) (g : T.poincare.Symmetry) (l : L.carrier) (f : YangMills.TestFunction) :
    mean T (T.poincare.onLabels g l) (T.poincare.onTests g f) = mean T l f := by
  have h1 := hT.w2.fieldCovariance g l f T.fields.vacuum
  have h2 : (⟨T.poincare.onStates g T.fields.vacuum.1, hT.w2.domainInvariant g T.fields.vacuum.2⟩ : T.fields.domain) =
      T.fields.vacuum := Subtype.ext (hT.w2.vacuumInvariant g)
  rw [h2] at h1
  unfold mean
  rw [← h1]
  conv_lhs => rw [← hT.w2.vacuumInvariant g]
  exact inner_of_norm _ (T.poincare.unitary g) _ _

lemma cen_word (hT : T.Axioms) (v : T.fields.domain) :
    v.1 ∈ Submodule.span ℂ (Set.range fun w => ((cen T).fields.vector w).1) := by
  let W := Submodule.span ℂ (Set.range fun w => ((cen T).fields.vector w).1)
  have hsub : ∀ x ∈ W, ∃ y : T.fields.domain, y.1 = x ∧ ∀ l f, (T.fields.field l f y).1 ∈ W := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨w, rfl⟩ := h
      refine ⟨(cen T).fields.vector w, rfl, fun l f => ?_⟩
      have h1 : (T.fields.field l f ((cen T).fields.vector w)).1 =
          ((cen T).fields.vector ((l, f) :: w)).1 + mean T l f • ((cen T).fields.vector w).1 := by
        exact (sub_add_cancel (T.fields.field l f ((cen T).fields.vector w)).1 (mean T l f • ((cen T).fields.vector w).1)).symm
      rw [h1]
      exact W.add_mem (Submodule.subset_span ⟨_, rfl⟩) (W.smul_mem _ (Submodule.subset_span ⟨_, rfl⟩))
    | zero => exact ⟨0, rfl, fun l f => by rw [map_zero]; exact W.zero_mem⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, ha'⟩ := hx
      obtain ⟨b, hb, hb'⟩ := hy
      exact ⟨a + b, by rw [Submodule.coe_add, ha, hb], fun l f => by
        rw [map_add, Submodule.coe_add]; exact W.add_mem (ha' l f) (hb' l f)⟩
    | smul c x _ hx =>
      obtain ⟨a, ha, ha'⟩ := hx
      exact ⟨c • a, by rw [Submodule.coe_smul, ha], fun l f => by
        rw [map_smul, Submodule.coe_smul]; exact W.smul_mem _ (ha' l f)⟩
  have hw : ∀ w, (T.fields.vector w).1 ∈ W := by
    intro w
    induction w with
    | nil => exact Submodule.subset_span ⟨[], rfl⟩
    | cons a w ih =>
      obtain ⟨y, hy, h⟩ := hsub _ ih
      have : y = T.fields.vector w := Subtype.ext hy
      rw [this] at h
      exact h a.1 a.2
  have h1 : v.1 ∈ Submodule.span ℂ (Set.range fun w => (T.fields.vector w).1) := hT.w1.domain.cyclicVacuum ▸ v.2
  exact (Submodule.span_le.2 (by rintro _ ⟨w, rfl⟩; exact hw w)) h1

/-- The centered theory satisfies the axioms. -/
theorem cen_ax (hT : T.Axioms) : (cen T).Axioms where
  w0 := ⟨hT.w0.spectralRepresentation, hT.w0.positiveEnergy, hT.w0.uniqueVacuum⟩
  w1 := by
    refine ⟨⟨hT.w1.domain.normalizedVacuum, hT.w1.domain.denseDomain, ?_, fun l v => ?_⟩, fun l f (a b : T.fields.domain) => ?_⟩
    · refine le_antisymm (fun x hx => cen_word T hT ⟨x, hx⟩) (Submodule.span_le.2 ?_)
      rintro _ ⟨w, rfl⟩
      exact ((cen T).fields.vector w).2
    · change Continuous fun f => (T.fields.field l f v).1 - mean T l f • v.1
      have h1 := hT.w1.domain.tempered l T.fields.vacuum
      exact (hT.w1.domain.tempered l v).sub ((continuous_const.inner h1).smul continuous_const)
    · change inner ℂ ((T.fields.field l f a).1 - mean T l f • a.1) b.1 =
        inner ℂ a.1 ((T.fields.field (T.adjointLabel l) (conjugateTest f) b).1 - mean T (T.adjointLabel l) (conjugateTest f) • b.1)
      rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, mean_star T hT, hT.w1.adjoint]
  w2 := by
    refine ⟨hT.w2.labelIdentity, hT.w2.labelComposition, hT.w2.domainInvariant, hT.w2.vacuumInvariant, fun (g : T.poincare.Symmetry) l f (v : T.fields.domain) => ?_⟩
    change T.poincare.onStates g ((T.fields.field l f v).1 - mean T l f • v.1) =
      (T.fields.field (T.poincare.onLabels g l) (T.poincare.onTests g f) ⟨T.poincare.onStates g v.1, _⟩).1 -
        mean T (T.poincare.onLabels g l) (T.poincare.onTests g f) • T.poincare.onStates g v.1
    rw [map_sub, map_smul, mean_cov T hT, hT.w2.fieldCovariance]
  w3 := ⟨fun l l' f f' h (v : T.fields.domain) => by
    have h1 := hT.w3.locality l l' f f' h v
    change T.fields.field l f (T.fields.field l' f' v - mean T l' f' • v) - mean T l f • (T.fields.field l' f' v - mean T l' f' • v) =
      T.fields.field l' f' (T.fields.field l f v - mean T l f • v) - mean T l' f' • (T.fields.field l f v - mean T l f • v)
    rw [map_sub, map_smul, map_sub, map_smul, h1]
    module⟩

lemma cen_mean (hT : T.Axioms) (l : L.carrier) (f : YangMills.TestFunction) :
    inner ℂ (cen T).fields.vacuum.1 ((cen T).fields.field l f (cen T).fields.vacuum).1 = 0 := by
  change inner ℂ T.fields.vacuum.1 ((T.fields.field l f T.fields.vacuum).1 - mean T l f • T.fields.vacuum.1) = 0
  rw [inner_sub_right, inner_smul_right, vac_one T hT, mul_one]
  exact sub_self _

/-- Removing the means keeps an energy gap. -/
lemma cen_gap (hT : T.Axioms) {l : L.carrier} {c : ℝ} {f : YangMills.TestFunction}
    (h : T.energyMomentum.projection {p | 0 < time p ∧ time p < c} (T.fields.field l f T.fields.vacuum).1 = 0) :
    (cen T).energyMomentum.projection {p | 0 < time p ∧ time p < c} ((cen T).fields.field l f (cen T).fields.vacuum).1 = 0 := by
  change T.energyMomentum.projection _ ((T.fields.field l f T.fields.vacuum).1 - mean T l f • T.fields.vacuum.1) = 0
  have h0 : T.energyMomentum.projection {p | 0 < time p ∧ time p < c} T.fields.vacuum.1 = 0 := by
    refine projection_zero _ (time_set _) ?_
    rw [vacuum_diagonal T hT, Measure.dirac_apply' _ (time_set _)]
    simp [time]
  rw [map_sub, map_smul, h, h0, smul_zero, sub_zero]

/-- The two-point function of the centered theory. -/
lemma cen_two (hT : T.Axioms) (l : Fin 2 → L.carrier) (f : Fin 2 → YangMills.TestFunction) :
    (cen T).fields.vacuumExpectation l f = T.fields.vacuumExpectation l f - mean T (l 0) (f 0) * mean T (l 1) (f 1) := by
  change inner ℂ T.fields.vacuum.1 ((cen T).fields.field (l 0) (f 0) ((cen T).fields.field (l 1) (f 1) T.fields.vacuum)).1 =
    inner ℂ T.fields.vacuum.1 (T.fields.field (l 0) (f 0) (T.fields.field (l 1) (f 1) T.fields.vacuum)).1 - _
  have e : ((cen T).fields.field (l 0) (f 0) ((cen T).fields.field (l 1) (f 1) T.fields.vacuum)).1 =
      (T.fields.field (l 0) (f 0) (T.fields.field (l 1) (f 1) T.fields.vacuum)).1 -
        mean T (l 1) (f 1) • (T.fields.field (l 0) (f 0) T.fields.vacuum).1 -
        mean T (l 0) (f 0) • ((T.fields.field (l 1) (f 1) T.fields.vacuum).1 - mean T (l 1) (f 1) • T.fields.vacuum.1) := by
    change (T.fields.field (l 0) (f 0) (T.fields.field (l 1) (f 1) T.fields.vacuum - mean T (l 1) (f 1) • T.fields.vacuum)).1 - _ = _
    rw [map_sub, map_smul]
    rfl
  have m0 : ∀ l f, inner ℂ T.fields.vacuum.1 (T.fields.field l f T.fields.vacuum).1 = mean T l f := fun _ _ => rfl
  rw [e, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, inner_sub_right, inner_smul_right, vac_one T hT, m0, m0]
  ring

end Centered

section Gen
open scoped ContDiff
variable {H : HilbertSpace} {Lb : FieldLabels}

/-- The expansion of labels under boosts, as a property of the action on labels. -/
def SlotP (T : WightmanTheory H Lb) : Prop :=
  ∀ {e : Space} (he : ‖e‖ = 1) (P : Submodule ℂ Lb.carrier)
    (hP : ∀ g g' : T.poincare.Symmetry, g * g' = 1 → g' * g = 1 → ∀ x ∈ P, T.poincare.onLabels g x ∈ P) {l : Lb.carrier} (hl : l ∈ P), ∃ (d : ℕ) (y : Fin d → Lb.carrier) (m : ℝ → Fin d → Fin d → ℂ) (K : Fin d → Fin d → ℂ) (r : Fin d → ℂ),
      (∀ k, y k ∈ P) ∧ (∀ χ j, T.poincare.onLabels (gs T he χ) (y j) = ∑ k, m χ k j • y k) ∧
      (∀ i j, m 0 i j = if i = j then 1 else 0) ∧ (∀ i j, HasDerivAt (fun χ => m χ i j) (K i j) 0) ∧ l = ∑ k, r k • y k

lemma slotP_of (T : WightmanTheory H Lb) (hT : T.Axioms) (hf : T.fields.Faithful)
    (hV : ∃ V : ℕ → Submodule ℂ Lb.carrier, (∀ d, FiniteDimensional ℂ (V d)) ∧ ∀ l, ∃ d, l ∈ V d) : SlotP T :=
  fun he P hP _ hl => slot_rot T hT hf hV he P hP hl
end Gen
section Gen2
variable {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)

/-- The adjoint of labels commutes with the symmetries. -/
def AdjMv : Prop := ∀ {g g' : T.poincare.Symmetry} (h : g * g' = 1) (h' : g' * g = 1)
    (l : L.carrier) , T.adjointLabel (T.poincare.onLabels g l) = T.poincare.onLabels g (T.adjointLabel l)

lemma good_sub2 (hT : T.Axioms) (ham : AdjMv T) : ∃ N : Submodule ℂ L.carrier,
    (∀ l, l ∈ N ↔ (∀ f, inner ℂ T.fields.vacuum.1 (T.fields.field l f T.fields.vacuum).1 = 0) ∧
      ∃ k : ℕ, ∀ f, T.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / (k + 1 : ℝ)}
        (T.fields.field (T.adjointLabel l) f T.fields.vacuum).1 = 0) ∧
    ∀ g g' : T.poincare.Symmetry, g * g' = 1 → g' * g = 1 → ∀ l ∈ N, T.poincare.onLabels g l ∈ N := by
  let Q : Set L.carrier := {l | (∀ f, inner ℂ T.fields.vacuum.1 (T.fields.field l f T.fields.vacuum).1 = 0) ∧
      ∃ k : ℕ, ∀ f, T.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / (k + 1 : ℝ)}
        (T.fields.field (T.adjointLabel l) f T.fields.vacuum).1 = 0}
  have q0 : (0 : L.carrier) ∈ Q := ⟨fun f => by simp, 0, fun f => by simp⟩
  refine ⟨⟨⟨⟨Q, ?_⟩, q0⟩, ?_⟩, fun l => Iff.rfl, ?_⟩
  · rintro a b ⟨ha, k, hk⟩ ⟨hb, m, hm⟩
    have mo : ∀ {i j : ℕ}, i ≤ j → 1 / (j + 1 : ℝ) ≤ 1 / (i + 1 : ℝ) := fun {i j} hij => by
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    refine ⟨fun f => ?_, max k m, fun f => ?_⟩
    · rw [map_add, LinearMap.add_apply, LinearMap.add_apply, Submodule.coe_add, inner_add_right, ha, hb, add_zero]
    · rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, Submodule.coe_add, map_add,
        proj_mono T (mo (le_max_left k m)) (hk f), proj_mono T (mo (le_max_right k m)) (hm f), add_zero]
  · rintro c a ⟨ha, k, hk⟩
    refine ⟨fun f => ?_, k, fun f => ?_⟩
    · rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, Submodule.coe_smul, inner_smul_right, ha, mul_zero]
    · rw [map_smulₛₗ, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, Submodule.coe_smul, map_smul, hk, smul_zero]
  · rintro g g' h h' l ⟨hl, k, hk⟩
    have hv : ∀ f, (T.fields.field l f ⟨T.poincare.onStates g' T.fields.vacuum.1, hT.w2.domainInvariant g' T.fields.vacuum.2⟩) =
        T.fields.field l f T.fields.vacuum := fun f => congrArg _ (Subtype.ext (hT.w2.vacuumInvariant g'))
    have hv' : ∀ f, (T.fields.field (T.adjointLabel l) f ⟨T.poincare.onStates g' T.fields.vacuum.1, hT.w2.domainInvariant g' T.fields.vacuum.2⟩) =
        T.fields.field (T.adjointLabel l) f T.fields.vacuum := fun f => congrArg _ (Subtype.ext (hT.w2.vacuumInvariant g'))
    refine ⟨fun f => ?_, ?_⟩
    · rw [fld_mv T hT h h', hv]
      conv_lhs => rw [← hT.w2.vacuumInvariant g]
      rw [inner_of_norm _ (T.poincare.unitary g), hl]
    · obtain ⟨c', hc', hg⟩ := gap_mv T hT h (c := 1 / (k + 1 : ℝ)) (by positivity)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hc'
      refine ⟨m, fun f => proj_mono T hm.le ?_⟩
      rw [ham h h', fld_mv T hT h h', hv']
      exact hg _ (hk _) (mean_adj T hT hl _)

end Gen2
section Gen3
open scoped ContDiff
variable {H : HilbertSpace} {Lb : FieldLabels} (T : WightmanTheory H Lb)
lemma labels_slot2 (hT : T.Axioms) (hsl : SlotP T)
    {e : Space} (he : ‖e‖ = 1) {n : ℕ} (l : Fin n → Lb.carrier) (N : Fin n → Submodule ℂ Lb.carrier) (hN : ∀ i, l i ∈ N i)
    (hNi : ∀ i (g g' : T.poincare.Symmetry), g * g' = 1 → g' * g = 1 → ∀ x ∈ N i, T.poincare.onLabels g x ∈ N i) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (y : J → Fin n → Lb.carrier) (M : ℝ → J → J → ℂ) (K : J → J → ℂ) (c0 : J → ℂ),
      (∀ b i, y b i ∈ N i) ∧ (∀ b a, HasDerivAt (fun χ => M χ b a) (K b a) 0) ∧ (∀ b a, M 0 b a = if b = a then 1 else 0) ∧
      (∀ χ a (σ : Equiv.Perm (Fin n)) (f : Fin n → YangMills.TestFunction),
        T.fields.vacuumExpectation (fun i => y a (σ i)) f =
          ∑ b, M χ b a * T.fields.vacuumExpectation (fun i => y b (σ i)) (fun i => T.poincare.onTests (gs T he χ) (f i))) ∧
      ∀ (σ : Equiv.Perm (Fin n)) (f : Fin n → YangMills.TestFunction),
        T.fields.vacuumExpectation (l ∘ σ) f = ∑ b, c0 b * T.fields.vacuumExpectation (fun i => y b (σ i)) f := by
  classical
  choose d y m K r hy hm m0 hK hr using fun i => hsl he (N i) (hNi i) (hN i)
  have hP : ∀ b a : ∀ i, Fin (d i), ∃ D, HasDerivAt (fun χ => ∏ i, m i χ (b i) (a i)) D 0 := fun b a =>
    ⟨_, HasDerivAt.fun_finsetProd fun i _ => hK i (b i) (a i)⟩
  choose D hD using hP
  refine ⟨∀ i, Fin (d i), inferInstance, inferInstance, fun b i => y i (b i), fun χ b a => ∏ i, m i χ (b i) (a i), D,
    fun b => ∏ i, r i (b i), fun b i => hy i _, hD, fun b a => ?_, fun χ a σ f => ?_, fun σ f => ?_⟩
  · simp only [m0]
    by_cases h : b = a
    · subst h; simp
    · rw [if_neg h]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  · rw [vev_cov T hT (gs T he χ)]
    simp only [hm]
    exact vev_slots T (fun i k => m i χ k (a i)) y σ _
  · have h3 : l = fun i => ∑ k, r i k • y i k := funext hr
    conv_lhs => rw [h3]
    exact vev_slots T r y σ f

end Gen3
section RotSlot
open scoped ContDiff
theorem rotation_slot2 (H : HilbertSpace) (L : FieldLabels) (T : WightmanTheory H L) (hT : T.Axioms) (hsl : SlotP T)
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
    (n : ℕ) (l : Fin n → L.carrier) (e : Space) (he : ‖e‖ = 1) (N : Fin n → Submodule ℂ L.carrier)
    (hN : ∀ i, l i ∈ N i) (hNi : ∀ i (g g' : T.poincare.Symmetry), g * g' = 1 → g' * g = 1 → ∀ x ∈ N i, T.poincare.onLabels g x ∈ N i) :
    ∃ (m : ℕ) (c : Fin m → ℝ → ℂ) (q : Fin m → Fin n → L.carrier), (∀ j, Continuous (c j)) ∧ (∀ j i, q j i ∈ N i) ∧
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
  obtain ⟨J, fJ, dJ, y, M, K, c0, hyN, hM, hM0, hMc, hc0⟩ := labels_slot2 T hT hsl he l N hN hNi
  obtain ⟨c, hc, hcd⟩ := ode_sol K c0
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
  refine ⟨Fintype.card J, fun j => c (ι.symm j), fun j i => y (ι.symm j) i,
    fun j => continuous_iff_continuousAt.2 fun r => (hcd _ r).continuousAt, fun j i => hyN _ _, fun σ t X => ⟨fun ht => ?_, ?_⟩⟩
  · rw [Equiv.sum_comp ι.symm fun b : J => c b 0 * G n ((fun i => y b i) ∘ σ) (fun i => t i * Complex.I) X]
    simp only [hc]
    let A : Option J → (Fin n → ℂ) × (Fin n → Space) → ℂ := fun b =>
      b.elim (fun q => G n (l ∘ σ) q.1 q.2) fun b q => G n (fun i => y b (σ i)) q.1 q.2
    have key := rel he (A := A) (fun b => by cases b <;> exact hO _) (fun b => b.elim (-1) c0)
      (v := fun b g => b.elim (T.fields.vacuumExpectation (l ∘ σ) g) fun b => T.fields.vacuumExpectation (fun i => y b (σ i)) g)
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
    rw [Equiv.sum_comp ι.symm fun j : J => c j a * G n ((fun i => y j i) ∘ σ) (fun i => s a i * Complex.I) (Y a),
      Equiv.sum_comp ι.symm fun j : J => c j b * G n ((fun i => y j i) ∘ σ) (fun i => s b i * Complex.I) (Y b)]
    let A : J → (Fin n → ℂ) × (Fin n → Space) → ℂ := fun b q => G n (fun i => y b (σ i)) q.1 q.2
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
        (v := fun b χ => T.fields.vacuumExpectation (fun i => y b (σ i)) fun i => T.poincare.onTests (gs T he χ) (g i))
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

end RotSlot

section GenDecay
open scoped ContDiff
open OMA.YMSupport
variable {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)

/-- The rotation step for any continuous symmetric family with the given ordered values. -/
lemma rot_gen (hT : T.Axioms) (hsl : SlotP T) (ham : AdjMv T) (hP : PolyLabels T)
    {G : ∀ n, (Fin n → L.carrier) → (Fin n → ℂ) → (Fin n → Space) → ℂ}
    (hGa : ∀ n l X, DifferentiableOn ℂ (fun z => G n l z X) (Hierarchy.orderedTube n))
    (hGs : ∀ n l, ContDiffOn ℝ ∞ (fun p : (Fin n → ℂ) × (Fin n → Space) => G n l p.1 p.2) (Hierarchy.orderedTube n ×ˢ univ))
    (hGg : ∀ n l, Gr (G n l))
    (hGb : ∀ n (l : Fin n → L.carrier) (height : Fin n → ℝ), StrictMono height → ∀ tests : Fin n → YangMills.TestFunction,
        Tendsto (fun r => ∫ x : Points n, G n l (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) *
          Hierarchy.tensorTest tests x) (𝓝[>] 0) (𝓝 (T.fields.vacuumExpectation l tests)))
    {n : ℕ} {S : (Fin (n + 1) → L.carrier) → (Fin (n + 1) → ℝ) × (Fin (n + 1) → Space) → ℂ}
    (hSc : ∀ w, ContinuousOn (S w) {p | ∀ i j, p.1 i = p.1 j → p.2 i = p.2 j → i = j})
    (hsym : ∀ w p (σ : Equiv.Perm (Fin (n + 1))), StrictMono (p.1 ∘ σ) → S w p = G (n + 1) (w ∘ σ) (fun i => (p.1 ∘ σ) i * Complex.I) (p.2 ∘ σ))
    (v : Fin (n + 1) → L.carrier)
    (hm : ∀ f, inner ℂ T.fields.vacuum.1 (T.fields.field (v 0) f T.fields.vacuum).1 = 0)
    (hgap : ∃ k : ℕ, ∀ f, T.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / (k + 1 : ℝ)}
      (T.fields.field (T.adjointLabel (v 0)) f T.fields.vacuum).1 = 0)
    (r : ℝ) {e : Space} (he : ‖e‖ = 1) (σ : Equiv.Perm (Fin (n + 1))) (s0 : σ 0 = 0) :
    ∃ (m : ℕ) (c : Fin m → ℂ) (F : Fin m → (Fin (n + 1) → ℝ) × (Fin (n + 1) → Space) → ℂ),
      (∀ j, ∃ (A : ℝ) (K : ℕ) (b : ℝ), 0 ≤ A ∧ 0 < b ∧ ∀ (t : Fin (n + 1) → ℝ), ∀ δ ∈ Ioc (0 : ℝ) 1, (∀ i j, i < j → δ ≤ t j - t i) →
        ∀ (X : Fin (n + 1) → Space) (w : ℝ), (∀ i : Fin n, w ≤ t i.succ - t 0) →
          ‖F j (t, X)‖ ≤ A * ((1 + ‖t‖ + ‖X‖) / δ) ^ K * Real.exp (-(b * w))) ∧
      ∀ p, StrictMono ((Rr e r p).1 ∘ σ) → S v p =
        ∑ j, c j * F j ((Rr e r p).1 ∘ σ, (Rr e r p).2 ∘ σ) := by
  classical
  obtain ⟨N, hN, hNi⟩ := good_sub2 T hT ham
  let NN : Fin (n + 1) → Submodule ℂ L.carrier := fun i => if i = 0 then N else ⊤
  obtain ⟨m, c, q, hc, hq, hrel⟩ := rotation_slot2 _ _ T hT hsl G hGa hGs hGg hGb (n + 1) v e he NN
    (fun i => by
      by_cases h : i = 0
      · subst h
        change v 0 ∈ if (0 : Fin (n + 1)) = 0 then N else ⊤
        rw [if_pos rfl]
        exact (hN _).2 ⟨hm, hgap⟩
      · simp only [NN, if_neg h]; exact Submodule.mem_top)
    (fun i g g' h h' y hy => by
      by_cases h0 : i = 0
      · simp only [NN, if_pos h0] at hy ⊢; exact hNi g g' h h' y hy
      · simp only [NN, if_neg h0]; exact Submodule.mem_top)
  have hq0 : ∀ j, q j 0 ∈ N := fun j => by have := hq j 0; simp only [NN, if_pos rfl] at this; exact this
  let G' : (Fin (n + 1) → L.carrier) → (Fin (n + 1) → ℝ) × (Fin (n + 1) → Space) → ℂ := fun w p =>
    G (n + 1) w (fun i => p.1 i * Complex.I) p.2
  have key : ∀ p, Function.Injective (Rr e r p).1 → S v p = ∑ j, c j r * S (q j) (Rr e r p) := fun p hp =>
    rotS (G := G') hSc hsym he (R := Rr e) (fun _ _ => rfl) (l := v) (c := c) (q := q) hc (fun σ p hp => by
        have h1 := (hrel σ p.1 p.2).1 hp
        exact h1)
      (fun σ p a b hab h => by
        have h1 := (hrel σ p.1 p.2).2 (fun r => (Rr e r p).1) (fun r => (Rr e r p).2) (fun _ _ => rfl) (fun _ _ => rfl) a b hab h
        exact h1) r hp
  choose k hk using fun j => ((hN _).1 (hq0 j)).2
  have h1 : ∀ j, (q j ∘ σ) 0 = q j 0 := fun j => congrArg (q j) s0
  refine ⟨m, fun j => c j r, fun j => G' (q j ∘ σ), fun j => ?_, fun p hp => ?_⟩
  · have hcc : (0 : ℝ) < 1 / ((k j : ℝ) + 1) := by positivity
    obtain ⟨A, K, hA, h⟩ := dec T hT hP (q j ∘ σ) hcc (by rw [h1]; exact ((hN _).1 (hq0 j)).1) (by rw [h1]; exact hk j)
      (hGs (n + 1) _).continuousOn (hGa (n + 1) _) (hGg (n + 1) _) (hGb (n + 1) _)
    refine ⟨A, K, 1 / ((k j : ℝ) + 1) / 2, hA, half_pos hcc, fun t δ hδ ht X w hw => ?_⟩
    exact h t δ hδ ht X w hw
  · have hRi : Function.Injective (Rr e r p).1 := fun i j h => by
      have := hp.injective (a₁ := σ.symm i) (a₂ := σ.symm j) (by simpa using h)
      exact σ.symm.injective this
    refine (key p hRi).trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [hsym (q j) _ σ hp]


lemma dir_gen (hT : T.Axioms) (hsl : SlotP T) (ham : AdjMv T) (hP : PolyLabels T)
    {G : ∀ n, (Fin n → L.carrier) → (Fin n → ℂ) → (Fin n → Space) → ℂ}
    (hGa : ∀ n l X, DifferentiableOn ℂ (fun z => G n l z X) (Hierarchy.orderedTube n))
    (hGs : ∀ n l, ContDiffOn ℝ ∞ (fun p : (Fin n → ℂ) × (Fin n → Space) => G n l p.1 p.2) (Hierarchy.orderedTube n ×ˢ univ))
    (hGg : ∀ n l, Gr (G n l))
    (hGb : ∀ n (l : Fin n → L.carrier) (height : Fin n → ℝ), StrictMono height → ∀ tests : Fin n → YangMills.TestFunction,
        Tendsto (fun r => ∫ x : Points n, G n l (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) *
          Hierarchy.tensorTest tests x) (𝓝[>] 0) (𝓝 (T.fields.vacuumExpectation l tests)))
    {n : ℕ} {S : (Fin (n + 1) → L.carrier) → (Fin (n + 1) → ℝ) × (Fin (n + 1) → Space) → ℂ}
    (hSc : ∀ w, ContinuousOn (S w) {p | ∀ i j, p.1 i = p.1 j → p.2 i = p.2 j → i = j})
    (hsym : ∀ w p (σ : Equiv.Perm (Fin (n + 1))), StrictMono (p.1 ∘ σ) → S w p = G (n + 1) (w ∘ σ) (fun i => (p.1 ∘ σ) i * Complex.I) (p.2 ∘ σ))
    (v : Fin (n + 1) → L.carrier)
    (hm : ∀ f, inner ℂ T.fields.vacuum.1 (T.fields.field (v 0) f T.fields.vacuum).1 = 0)
    (hgap : ∃ k : ℕ, ∀ f, T.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / (k + 1 : ℝ)}
      (T.fields.field (T.adjointLabel (v 0)) f T.fields.vacuum).1 = 0)
    (x : Points n) (r : ℝ) {e : Space} (he : ‖e‖ = 1)
    (hinj : Function.Injective fun i => rt r e (x.ofLp i)) :
    ∃ M ρ : ℝ, ∀ y : Spacetime, ρ ≤ ‖y‖ → rt r e y ≤ -(‖y‖ / 2) →
      ‖S v (tx (n + 1) (WithLp.toLp 2 (Fin.cons (α := fun _ => Spacetime) y x.ofLp)))‖ ≤ M * (1 + ‖y‖) ^ (-5 : ℝ) := by
  classical
  obtain ⟨σ0, hσ0⟩ := sorted hinj
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.Perm.decomposeFin.symm (0, σ0)
  have s0 : σ 0 = 0 := Equiv.Perm.decomposeFin_symm_apply_zero 0 σ0
  have ss : ∀ i : Fin n, σ i.succ = (σ0 i).succ := fun i => by
    have := Equiv.Perm.decomposeFin_symm_apply_succ σ0 0 i
    rw [Equiv.swap_self] at this
    exact this
  obtain ⟨m, c, F, hF, hsum⟩ := rot_gen T hT hsl ham hP hGa hGs hGg hGb hSc hsym v hm hgap r he σ s0
  clear_value σ
  choose A K b hA hb hAK using hF
  obtain ⟨δ, hδ, hgp⟩ := gap_of hσ0
  let B : ℝ := ∑ i, 4 * ‖x.ofLp i‖
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => by positivity
  have hB : ∀ i, 4 * ‖x.ofLp i‖ ≤ B := fun i => Finset.single_le_sum (f := fun i => 4 * ‖x.ofLp i‖) (fun _ _ => by positivity) (Finset.mem_univ i)
  choose E hE0 hE using fun j => expo (K j + 5) (c := b j / 2) (half_pos (hb j))
  let Q : ℝ := (1 + 2 * B + 8) / δ
  have hQ : 0 ≤ Q := div_nonneg (by positivity) hδ.1.le
  refine ⟨∑ j, ‖c j‖ * |A j * Q ^ K j * Real.exp (b j * B) * E j|, 2 * (B + 1), fun y hy hyt => ?_⟩
  let p := tx (n + 1) (WithLp.toLp 2 (Fin.cons (α := fun _ => Spacetime) y x.ofLp))
  have p0 : (Rr e r p).1 0 = rt r e y ∧ (Rr e r p).2 0 = rs r e y := ⟨rfl, rfl⟩
  have p1 : ∀ i : Fin n, (Rr e r p).1 i.succ = rt r e (x.ofLp i) ∧ (Rr e r p).2 i.succ = rs r e (x.ofLp i) := fun i => ⟨rfl, rfl⟩
  obtain ⟨hτ, hw, b1, b2⟩ := geom x r he hδ hgp hB0 hB hy hyt (τ := (Rr e r p).1 ∘ σ) (Y := (Rr e r p).2 ∘ σ)
    ((congrArg _ s0).trans p0.1) (fun i => (congrArg _ (ss i)).trans (p1 _).1) ((congrArg _ s0).trans p0.2)
    (fun i => (congrArg _ (ss i)).trans (p1 _).2)
  have hmono : StrictMono ((Rr e r p).1 ∘ σ) := fun i j hij => by linarith [hτ i j hij, hδ.1]
  have e1 : S v (tx (n + 1) (WithLp.toLp 2 (Fin.cons (α := fun _ => Spacetime) y x.ofLp))) =
      ∑ j, c j * F j ((Rr e r p).1 ∘ σ, (Rr e r p).2 ∘ σ) := by
    rw [← hsum p hmono]
  rw [e1, Finset.sum_mul]
  generalize (Rr e r p).1 ∘ σ = τ at *
  generalize (Rr e r p).2 ∘ σ = Y at *
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  have hyn := norm_nonneg y
  have b3 := hAK j τ δ hδ hτ Y (‖y‖ / 2 - B) hw
  have b4 : (1 + ‖τ‖ + ‖Y‖) / δ ≤ Q * (1 + ‖y‖) := by
    simp only [Q]
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hδ.1.le
    nlinarith
  have b5 : (0 : ℝ) ≤ (1 + ‖τ‖ + ‖Y‖) / δ := div_nonneg (by positivity) hδ.1.le
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (b3.trans (est (K j) (hA j) hQ hyn (hE j ‖y‖ hyn) b5 b4)) (norm_nonneg _)


/-- Decay in the first point for any continuous symmetric family with the given ordered values. -/
theorem gen_decay (hT : T.Axioms) (hsl : SlotP T) (ham : AdjMv T) (hP : PolyLabels T)
    {G : ∀ n, (Fin n → L.carrier) → (Fin n → ℂ) → (Fin n → Space) → ℂ}
    (hGa : ∀ n l X, DifferentiableOn ℂ (fun z => G n l z X) (Hierarchy.orderedTube n))
    (hGs : ∀ n l, ContDiffOn ℝ ∞ (fun p : (Fin n → ℂ) × (Fin n → Space) => G n l p.1 p.2) (Hierarchy.orderedTube n ×ˢ univ))
    (hGg : ∀ n l, Gr (G n l))
    (hGb : ∀ n (l : Fin n → L.carrier) (height : Fin n → ℝ), StrictMono height → ∀ tests : Fin n → YangMills.TestFunction,
        Tendsto (fun r => ∫ x : Points n, G n l (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) *
          Hierarchy.tensorTest tests x) (𝓝[>] 0) (𝓝 (T.fields.vacuumExpectation l tests)))
    {n : ℕ} {S : (Fin (n + 1) → L.carrier) → (Fin (n + 1) → ℝ) × (Fin (n + 1) → Space) → ℂ}
    (hSc : ∀ w, ContinuousOn (S w) {p | ∀ i j, p.1 i = p.1 j → p.2 i = p.2 j → i = j})
    (hsym : ∀ w p (σ : Equiv.Perm (Fin (n + 1))), StrictMono (p.1 ∘ σ) → S w p = G (n + 1) (w ∘ σ) (fun i => (p.1 ∘ σ) i * Complex.I) (p.2 ∘ σ))
    (v : Fin (n + 1) → L.carrier)
    (hm : ∀ f, inner ℂ T.fields.vacuum.1 (T.fields.field (v 0) f T.fields.vacuum).1 = 0)
    (hgap : ∃ k : ℕ, ∀ f, T.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / (k + 1 : ℝ)}
      (T.fields.field (T.adjointLabel (v 0)) f T.fields.vacuum).1 = 0)
    (x : Points n) (hx : x ∈ WilsonFamily.separated n) :
    ∃ M ρ : ℝ, ∀ y : Spacetime, ρ ≤ ‖y‖ →
      ‖S v (tx (n + 1) (WithLp.toLp 2 (Fin.cons (α := fun _ => Spacetime) y x.ofLp)))‖ ≤ M * (1 + ‖y‖) ^ (-5 : ℝ) := by
  classical
  obtain ⟨F, hF1, hF2⟩ := dirs (fun p : {p : Fin n × Fin n // p.1 ≠ p.2} => x.ofLp p.1.1 - x.ofLp p.1.2)
    fun p h => p.2 ((sep_iff x).1 hx (sub_eq_zero.1 h))
  have h1 : ∀ k ∈ F, ∃ M ρ : ℝ, ∀ y : Spacetime, ρ ≤ ‖y‖ → rt k.1 k.2 y ≤ -(‖y‖ / 2) →
      ‖S v (tx (n + 1) (WithLp.toLp 2 (Fin.cons (α := fun _ => Spacetime) y x.ofLp)))‖ ≤ M * (1 + ‖y‖) ^ (-5 : ℝ) := fun k hk =>
    dir_gen T hT hsl ham hP hGa hGs hGg hGb hSc hsym v hm hgap x k.1 (hF1 k hk).1 fun i j hij => by
      by_contra h
      refine (hF1 k hk).2 ⟨(i, j), h⟩ ?_
      have h2 : rt k.1 k.2 (x.ofLp i) = rt k.1 k.2 (x.ofLp j) := hij
      unfold rt at h2
      rw [t_sub, s_sub, inner_sub_right]
      linear_combination h2
  choose! M ρ hM using h1
  refine ⟨∑ k ∈ F, |M k|, 1 + ∑ k ∈ F, |ρ k|, fun y hy => ?_⟩
  have h2 : 0 ≤ ∑ k ∈ F, |ρ k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨k, hk, hky⟩ := hF2 y (norm_pos_iff.1 (by linarith))
  refine (hM k hk y ?_ hky).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  · have := Finset.single_le_sum (f := fun k => |ρ k|) (fun _ _ => abs_nonneg _) hk
    have := le_abs_self (ρ k)
    simp only at *
    linarith
  · exact (le_abs_self _).trans (Finset.single_le_sum (f := fun k => |M k|) (fun _ _ => abs_nonneg _) hk)

end GenDecay

/-- Insert a point in a configuration. -/
def join {m : ℕ} (p : Fin (m + 1)) (y : Spacetime) (x : Points m) : Points (m + 1) :=
  WithLp.toLp 2 (Fin.insertNth (α := fun _ => Spacetime) p y x.ofLp)

/-- Insert an entry in a list of entries. -/
def ins {α : Type} {m : ℕ} (p : Fin (m + 1)) (a : α) (f : Fin m → α) : Fin (m + 1) → α :=
  Fin.insertNth (α := fun _ => α) p a f

@[simp] lemma ins_same {α : Type} {m : ℕ} (p : Fin (m + 1)) (a : α) (f : Fin m → α) :
    ins p a f p = a := Fin.insertNth_apply_same _ _ _
@[simp] lemma ins_succ {α : Type} {m : ℕ} (p : Fin (m + 1)) (a : α) (f : Fin m → α) (i : Fin m) :
    ins p a f (p.succAbove i) = f i := Fin.insertNth_apply_succAbove _ _ _ _
@[simp] lemma join_same {m : ℕ} (p : Fin (m + 1)) (y : Spacetime) (x : Points m) :
    join p y x p = y := by
  unfold join
  exact Fin.insertNth_apply_same (α := fun _ => Spacetime) p y x.ofLp
@[simp] lemma join_succ {m : ℕ} (p : Fin (m + 1)) (y : Spacetime) (x : Points m) (i : Fin m) :
    join p y x (p.succAbove i) = x i := by
  unfold join
  exact Fin.insertNth_apply_succAbove (α := fun _ => Spacetime) p y x.ofLp i

lemma join_time {m : ℕ} (p : Fin (m + 1)) (y : Spacetime) (x : Points m) (i : Fin (m + 1)) :
    time (join p y x i) = ins p (time y) (fun i => time (x i)) i := by
  obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove p i <;> simp

lemma join_cont {m : ℕ} (p : Fin (m + 1)) :
    Continuous fun q : Spacetime × Points m => join p q.1 q.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  obtain rfl | ⟨i, rfl⟩ := Fin.eq_self_or_eq_succAbove p i
  · simpa using continuous_fst
  · have : Continuous fun q : Spacetime × Points m => q.2 i :=
      (PiLp.continuous_apply 2 _ i).comp continuous_snd
    simpa using this

section split

/-- The other points. -/
def rest {m : ℕ} (p : Fin (m + 1)) (X : Points (m + 1)) : Points m :=
  WithLp.toLp 2 fun i => X (p.succAbove i)

lemma rest_apply {m : ℕ} (p : Fin (m + 1)) (X : Points (m + 1)) (i : Fin m) :
    rest p X i = X (p.succAbove i) := rfl

@[simp] lemma rest_join {m : ℕ} (p : Fin (m + 1)) (y : Spacetime) (x : Points m) :
    rest p (join p y x) = x := by
  ext i : 1
  rw [rest_apply, join_succ]

lemma join_rest {m : ℕ} (p : Fin (m + 1)) (X : Points (m + 1)) : join p (X p) (rest p X) = X := by
  ext i : 1
  obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove p i
  · rw [join_same]
  · rw [join_succ, rest_apply]

lemma norm_split {m : ℕ} (p : Fin (m + 1)) (X : Points (m + 1)) :
    ‖X‖ ^ 2 = ‖X p‖ ^ 2 + ‖rest p X‖ ^ 2 := by
  have h1 := PiLp.norm_sq_eq_of_L2 _ X
  have h2 := PiLp.norm_sq_eq_of_L2 _ (rest p X)
  rw [h1, h2, Fin.sum_univ_succAbove _ p]
  rfl

/-- Splitting off one point is an isometry. -/
def splitL {m : ℕ} (p : Fin (m + 1)) : Points (m + 1) ≃ₗᵢ[ℝ] WithLp 2 (Spacetime × Points m) where
  toFun X := WithLp.toLp 2 (X p, rest p X)
  invFun q := join p q.fst q.snd
  map_add' X Y := rfl
  map_smul' c X := rfl
  left_inv X := join_rest p X
  right_inv q := by
    change WithLp.toLp 2 (join p q.fst q.snd p, rest p (join p q.fst q.snd)) = q
    rw [join_same, rest_join]
    rfl
  norm_map' X := by
    have h : ‖(WithLp.toLp 2 (X p, rest p X) : WithLp 2 (Spacetime × Points m))‖ ^ 2 = ‖X‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      exact (norm_split p X).symm
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

lemma join_mp {m : ℕ} (p : Fin (m + 1)) :
    MeasurePreserving (fun q : Spacetime × Points m => join p q.1 q.2)
      ((volume : Measure Spacetime).prod volume) volume :=
  (splitL p).symm.measurePreserving.comp (WithLp.volume_preserving_toLp _ _)

lemma join_emb {m : ℕ} (p : Fin (m + 1)) :
    MeasurableEmbedding (fun q : Spacetime × Points m => join p q.1 q.2) := by
  refine (join_cont p).measurableEmbedding fun q q' h => ?_
  have h1 : join p q.1 q.2 = join p q'.1 q'.2 := h
  refine Prod.ext ?_ ?_
  · have := congrArg (fun X : Points (m + 1) => X p) h1
    simpa using this
  · have := congrArg (rest p) h1
    simpa using this

lemma rest_cont {m : ℕ} (p : Fin (m + 1)) : ContDiff ℝ ∞ (rest p) := by
  refine contDiff_piLp' 2 fun i => ?_
  change ContDiff ℝ ∞ fun X : Points (m + 1) => X (p.succAbove i)
  fun_prop

end split

section UnitSlot
open scoped ContDiff
open OMA.YMSupport

lemma join_int {n : ℕ} (k : Fin (n + 1)) (F : Spacetime → ℂ) (K : Points n → ℂ) :
    ∫ X : Points (n + 1), F (X k) * K (rest k X) = (∫ y, F y) * ∫ x, K x := by
  rw [← (join_mp k).integral_comp (join_emb k)]
  simp only [join_same, rest_join]
  exact integral_prod_mul F K

/-- Smooth tempered continuations of all words of a theory. -/
def GData {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)
    (G : ∀ n, (Fin n → L.carrier) → (Fin n → ℂ) → (Fin n → Space) → ℂ) : Prop :=
  (∀ n l X, DifferentiableOn ℂ (fun z => G n l z X) (Hierarchy.orderedTube n)) ∧
  (∀ n l, ContDiffOn ℝ ∞ (fun p : (Fin n → ℂ) × (Fin n → Space) => G n l p.1 p.2) (Hierarchy.orderedTube n ×ˢ univ)) ∧
  (∀ n l, Gr (G n l)) ∧
  ∀ n (l : Fin n → L.carrier) (height : Fin n → ℝ), StrictMono height → ∀ tests : Fin n → YangMills.TestFunction,
    Tendsto (fun r => ∫ x : Points n, G n l (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) *
      Hierarchy.tensorTest tests x) (𝓝[>] 0) (𝓝 (T.fields.vacuumExpectation l tests))

/-- A linear relation of boundary values holds at ordered imaginary times. -/
lemma lin_rel {n : ℕ} {J : Type} [Fintype J] {A : J → (Fin n → ℂ) → (Fin n → Space) → ℂ}
    (hO : ∀ j, Ok fun q : (Fin n → ℂ) × (Fin n → Space) => A j q.1 q.2) (c : J → ℂ)
    {v : J → (Fin n → YangMills.TestFunction) → ℂ}
    (hb : ∀ j (height : Fin n → ℝ), StrictMono height → ∀ tests : Fin n → YangMills.TestFunction,
      Tendsto (fun r => ∫ x : Points n, A j (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) *
        Hierarchy.tensorTest tests x) (𝓝[>] 0) (𝓝 (v j tests)))
    (h0 : ∀ g, ∑ j, c j * v j g = 0) {t : Fin n → ℝ} (ht : StrictMono t) (X : Fin n → Space) :
    ∑ j, c j * A j (fun i => t i * Complex.I) X = 0 := by
  let e : Space := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have key := rel he (A := fun j q => A j q.1 q.2) hO c (v := v)
    (fun j g h hh => (hb j h hh g).congr fun r => (Sm_vev _ r h g).symm) h0 ht (WithLp.toLp 2 fun i => sv (X i))
  have e1 : tl n (WithLp.toLp 2 fun i => sv (X i)) + tm (ih t) = (fun i => t i * Complex.I, X) := by
    rw [tl_apply]
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · change ((YangMills.time (sv (X i)) : ℝ) : ℂ) + (t i : ℂ) * Complex.I = _
      rw [show YangMills.time (sv (X i)) = 0 from sv_time _, Complex.ofReal_zero, zero_add]
    · change spatial (sv (X i)) + 0 = _
      rw [add_zero, sv_spatial]
  rw [e1] at key
  exact key

variable {H : HilbertSpace} {L : FieldLabels} {T : WightmanTheory H L}
    {G : ∀ n, (Fin n → L.carrier) → (Fin n → ℂ) → (Fin n → Space) → ℂ}

lemma GData.ok (h : GData T G) (n : ℕ) (l : Fin n → L.carrier) :
    Ok fun q : (Fin n → ℂ) × (Fin n → Space) => G n l q.1 q.2 := ⟨h.2.1 n l, h.1 n l, h.2.2.1 n l⟩

/-- Linearity in one slot. -/
lemma GData.lin (h : GData T G) {n : ℕ} (w : Fin n → L.carrier) (k : Fin n) (a1 a2 : L.carrier) (c : ℂ)
    {t : Fin n → ℝ} (ht : StrictMono t) (X : Fin n → Space) :
    G n (Function.update w k (a1 + c • a2)) (fun i => t i * Complex.I) X =
      G n (Function.update w k a1) (fun i => t i * Complex.I) X +
        c * G n (Function.update w k a2) (fun i => t i * Complex.I) X := by
  let u : Fin 3 → Fin n → L.carrier := ![Function.update w k (a1 + c • a2), Function.update w k a1, Function.update w k a2]
  have key := lin_rel (A := fun j => G n (u j)) (fun j => h.ok n _) ![1, -1, -c]
    (v := fun j => T.fields.vacuumExpectation (u j)) (fun j => h.2.2.2 n _) (fun g => by
      have hv : ∀ l : Fin n → L.carrier, T.fields.vacuumExpectation l g = inner ℂ T.fields.vacuum.1 (vecM T n g l).1 := fun l => by
        rw [vecM_apply]; rfl
      rw [Fin.sum_univ_three]
      change (1 : ℂ) * T.fields.vacuumExpectation (Function.update w k (a1 + c • a2)) g +
        (-1) * T.fields.vacuumExpectation (Function.update w k a1) g + (-c) * T.fields.vacuumExpectation (Function.update w k a2) g = 0
      rw [hv, hv, hv, MultilinearMap.map_update_add, MultilinearMap.map_update_smul, Submodule.coe_add, Submodule.coe_smul,
        inner_add_right, inner_smul_right]
      ring) ht X
  rw [Fin.sum_univ_three] at key
  change (1 : ℂ) * G n (Function.update w k (a1 + c • a2)) _ X + (-1) * G n (Function.update w k a1) _ X +
    (-c) * G n (Function.update w k a2) _ X = 0 at key
  linear_combination key

lemma vec_ins (F : FieldSystem H L) (a : L.carrier × YangMills.TestFunction) (c : ℂ)
    (ha : F.field a.1 a.2 = c • LinearMap.id) : ∀ {n : ℕ} (k : Fin (n + 1)) (w : Fin n → L.carrier × YangMills.TestFunction),
    F.vector (List.ofFn (ins k a w)) = c • F.vector (List.ofFn w) := by
  have h0 : ∀ {n : ℕ} (w : Fin n → L.carrier × YangMills.TestFunction),
      F.vector (List.ofFn (ins 0 a w)) = c • F.vector (List.ofFn w) := fun w => by
    rw [List.ofFn_succ]
    have h1 : (fun i : Fin _ => ins 0 a w i.succ) = w := funext fun i => ins_succ 0 a w i
    have h2 : ins 0 a w 0 = a := ins_same 0 a w
    rw [h1, h2]
    change F.field a.1 a.2 _ = _
    rw [ha]; rfl
  intro n
  induction n with
  | zero => intro k w; rw [Fin.fin_one_eq_zero k]; exact h0 w
  | succ m ih =>
    intro k w
    refine Fin.cases (h0 w) (fun k => ?_) k
    have h1 : ins k.succ a w 0 = w 0 := ins_succ k.succ a w 0
    have h2 : (fun i : Fin (m + 1) => ins k.succ a w i.succ) = ins k a fun i => w i.succ := funext fun i => by
      obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove k i
      · rw [ins_same, ins_same]
      · rw [ins_succ, ← Fin.succ_succAbove_succ, ins_succ]
    have h3 : List.ofFn w = w 0 :: List.ofFn fun i => w i.succ := List.ofFn_succ
    rw [List.ofFn_succ, h1, h2, h3]
    change F.field (w 0).1 (w 0).2 (F.vector (List.ofFn (ins k a fun i => w i.succ))) = _
    rw [ih, map_smul]
    rfl

lemma vev_ins (F : FieldSystem H L) {e : L.carrier} (he : ∀ f, F.field e f = (∫ x, f x) • LinearMap.id) {n : ℕ}
    (k : Fin (n + 1)) (l : Fin n → L.carrier) (g : Fin (n + 1) → YangMills.TestFunction) :
    F.vacuumExpectation (ins k e l) g = (∫ x, g k x) * F.vacuumExpectation l fun i => g (k.succAbove i) := by
  have h1 : (fun i => (ins k e l i, g i)) = ins k (e, g k) fun i => (l i, g (k.succAbove i)) := funext fun i => by
    obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove k i <;> simp
  unfold FieldSystem.vacuumExpectation
  rw [h1, vec_ins F (e, g k) _ (he _), Submodule.coe_smul, inner_smul_right]

/-- Reading only some slots keeps the class of continuations. -/
lemma Ok.sub {n m : ℕ} {A : (Fin m → ℂ) → (Fin m → Space) → ℂ} (hA : Ok fun q : (Fin m → ℂ) × (Fin m → Space) => A q.1 q.2)
    {s : Fin m → Fin n} (hs : StrictMono s) :
    Ok fun q : (Fin n → ℂ) × (Fin n → Space) => A (q.1 ∘ s) (q.2 ∘ s) := by
  have hm : ∀ z ∈ Hierarchy.orderedTube n, z ∘ s ∈ Hierarchy.orderedTube m := fun z hz => hz.comp hs
  refine ⟨?_, fun X => ?_, ?_⟩
  · refine hA.sm.comp (f := fun q : (Fin n → ℂ) × (Fin n → Space) => (q.1 ∘ s, q.2 ∘ s)) ?_ fun q hq => ⟨hm _ hq.1, mem_univ _⟩
    refine ContDiff.contDiffOn ?_
    exact (contDiff_pi.2 fun i => by change ContDiff ℝ ∞ fun q : (Fin n → ℂ) × (Fin n → Space) => q.1 (s i); fun_prop).prodMk
      (contDiff_pi.2 fun i => by change ContDiff ℝ ∞ fun q : (Fin n → ℂ) × (Fin n → Space) => q.2 (s i); fun_prop)
  · refine (hA.hol (X ∘ s)).comp (f := fun z : Fin n → ℂ => z ∘ s) ?_ hm
    exact (differentiable_pi.2 fun i => by change Differentiable ℂ fun z : Fin n → ℂ => z (s i); fun_prop).differentiableOn
  · obtain ⟨C, K, h⟩ := hA.gr
    refine ⟨|C|, K, fun z δ hδ hz X => (h (z ∘ s) δ hδ (fun i j hij => hz _ _ (hs hij)) (X ∘ s)).trans ?_⟩
    have h1 : ‖z ∘ s‖ ≤ ‖z‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm z _
    have h2 : ‖X ∘ s‖ ≤ ‖X‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm X _
    have h3 : (0 : ℝ) ≤ (1 + ‖z ∘ s‖ + ‖X ∘ s‖) / δ := div_nonneg (by positivity) hδ.1.le
    exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ h3 (div_le_div_of_nonneg_right (by linarith) hδ.1.le) K)
      (pow_nonneg h3 _) (abs_nonneg _)

lemma Ok.mul {n : ℕ} {A B : (Fin n → ℂ) → (Fin n → Space) → ℂ} (hA : Ok fun q : (Fin n → ℂ) × (Fin n → Space) => A q.1 q.2)
    (hB : Ok fun q : (Fin n → ℂ) × (Fin n → Space) => B q.1 q.2) :
    Ok fun q : (Fin n → ℂ) × (Fin n → Space) => A q.1 q.2 * B q.1 q.2 := by
  refine ⟨hA.sm.mul hB.sm, fun X => (hA.hol X).mul (hB.hol X), ?_⟩
  obtain ⟨C, K, h⟩ := hA.gr
  obtain ⟨C', K', h'⟩ := hB.gr
  refine ⟨C * C', K + K', fun z δ hδ hz X => ?_⟩
  have h1 := h z δ hδ hz X
  have h2 := h' z δ hδ hz X
  rw [norm_mul]
  refine (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)).trans (le_of_eq ?_)
  rw [pow_add]; ring

/-- A word with the unit inserted. -/
lemma GData.unit (h : GData T G) {e : L.carrier} (he : ∀ f, T.fields.field e f = (∫ x, f x) • LinearMap.id) {n : ℕ}
    (k : Fin (n + 1)) (l : Fin n → L.carrier) {t : Fin (n + 1) → ℝ} (ht : StrictMono t) (X : Fin (n + 1) → Space) :
    G (n + 1) (ins k e l) (fun i => t i * Complex.I) X =
      G n l (fun i => t (k.succAbove i) * Complex.I) fun i => X (k.succAbove i) := by
  let A : Fin 2 → (Fin (n + 1) → ℂ) → (Fin (n + 1) → Space) → ℂ :=
    ![G (n + 1) (ins k e l), fun z X => G n l (z ∘ k.succAbove) (X ∘ k.succAbove)]
  have hs : StrictMono k.succAbove := Fin.strictMono_succAbove k
  have key := lin_rel (A := A) (fun j => by
      fin_cases j
      · exact h.ok _ _
      · exact (h.ok n l).sub hs) ![1, -1] (v := fun _ => T.fields.vacuumExpectation (ins k e l)) (fun j ht' hh g => by
      fin_cases j
      · exact h.2.2.2 _ _ ht' hh g
      · have h1 := (h.2.2.2 n l (ht' ∘ k.succAbove) (hh.comp hs) fun i => g (k.succAbove i)).const_mul (∫ x, g k x)
        rw [← vev_ins T.fields he] at h1
        refine h1.congr fun r => ?_
        rw [← join_int k (fun y => g k y)]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        change g k (x k) * (G n l _ _ * _) = G n l _ _ * Hierarchy.tensorTest g x
        have e2 : Hierarchy.tensorTest g x = g k (x k) * Hierarchy.tensorTest (fun i => g (k.succAbove i)) (rest k x) :=
          Fin.prod_univ_succAbove _ k
        rw [e2, mul_left_comm]
        rfl) (fun g => by rw [Fin.sum_univ_two]; simp) ht X
  rw [Fin.sum_univ_two] at key
  change (1 : ℂ) * G (n + 1) (ins k e l) _ X + (-1) * G n l _ _ = 0 at key
  have := eq_neg_of_add_eq_zero_left key
  rw [one_mul, neg_mul, neg_neg, one_mul] at this
  exact this

lemma pts0 : (volume : Measure (Points 0)).real univ = 1 := by
  have h := (stdOrthonormalBasis ℝ (Points 0)).volume_parallelepiped
  have h1 : parallelepiped (stdOrthonormalBasis ℝ (Points 0)) = univ :=
    (Subsingleton.eq_univ_of_nonempty ⟨_, (mem_parallelepiped_iff _ _).2 ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩)
  rw [h1] at h
  rw [Measure.real, h]; rfl

lemma one_int (F : Spacetime → ℂ) : ∫ X : Points 1, F (X 0) = ∫ y, F y := by
  have h := join_int (n := 0) 0 F fun _ => 1
  rw [integral_const, pts0, one_smul, mul_one] at h
  rw [← h]
  simp

lemma two_int (F K : Spacetime → ℂ) : ∫ X : Points 2, F (X 0) * K (X 1) = (∫ y, F y) * ∫ y, K y := by
  rw [← one_int K, ← join_int (n := 1) 0 F fun x => K (x 0)]
  rfl

lemma vev_one (F : FieldSystem H L) (l : Fin 1 → L.carrier) (g : Fin 1 → YangMills.TestFunction) :
    F.vacuumExpectation l g = inner ℂ F.vacuum.1 (F.field (l 0) (g 0) F.vacuum).1 := rfl

/-- The one-point function as a word with one slot. -/
def one (G : ∀ n, (Fin n → L.carrier) → (Fin n → ℂ) → (Fin n → Space) → ℂ) (a : L.carrier) (z : ℂ) (X : Space) : ℂ :=
  G 1 (fun _ => a) (fun _ => z) fun _ => X

/-- Products of one-point functions have products of means as boundary values. -/
lemma GData.two (h : GData T G) (a b : L.carrier) :
    (Ok fun q : (Fin 2 → ℂ) × (Fin 2 → Space) => one G a (q.1 0) (q.2 0) * one G b (q.1 1) (q.2 1)) ∧
    ∀ height : Fin 2 → ℝ, StrictMono height → ∀ g : Fin 2 → YangMills.TestFunction,
      Tendsto (fun r => ∫ x : Points 2, one G a (Hierarchy.complexShift r height x 0) (Hierarchy.spatialPoints x 0) *
        one G b (Hierarchy.complexShift r height x 1) (Hierarchy.spatialPoints x 1) * Hierarchy.tensorTest g x) (𝓝[>] 0)
        (𝓝 (inner ℂ T.fields.vacuum.1 (T.fields.field a (g 0) T.fields.vacuum).1 *
          inner ℂ T.fields.vacuum.1 (T.fields.field b (g 1) T.fields.vacuum).1)) := by
  have hs : ∀ i : Fin 2, StrictMono fun _ : Fin 1 => i := fun i => Subsingleton.strictMono _
  refine ⟨Ok.mul (A := fun z X => one G a (z 0) (X 0)) (B := fun z X => one G b (z 1) (X 1))
    ((h.ok 1 fun _ => a).sub (hs 0)) ((h.ok 1 fun _ => b).sub (hs 1)), fun ht hh g => ?_⟩
  have h1 := h.2.2.2 1 (fun _ => a) (fun _ => ht 0) (Subsingleton.strictMono _) fun _ => g 0
  have h2 := h.2.2.2 1 (fun _ => b) (fun _ => ht 1) (Subsingleton.strictMono _) fun _ => g 1
  refine (h1.mul h2).congr fun r => ?_
  let F : L.carrier → Fin 2 → Spacetime → ℂ := fun a i y =>
    one G a ((time y : ℂ) + ((r * ht i : ℝ) : ℂ) * Complex.I) (spatial y) * g i y
  have e1 : ∀ a i, ∫ x : Points 1, G 1 (fun _ => a) (Hierarchy.complexShift r (fun _ => ht i) x) (Hierarchy.spatialPoints x) *
      Hierarchy.tensorTest (fun _ => g i) x = ∫ y, F a i y := fun a i => by
    rw [← one_int]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have e2 : Hierarchy.complexShift r (fun _ => ht i) x = fun _ => (time (x 0) : ℂ) + ((r * ht i : ℝ) : ℂ) * Complex.I :=
      funext fun j => by rw [Subsingleton.elim j 0]; rfl
    have e3 : Hierarchy.spatialPoints x = fun _ => spatial (x 0) := funext fun j => by rw [Subsingleton.elim j 0]; rfl
    have e4 : Hierarchy.tensorTest (fun _ => g i) x = g i (x 0) := Fin.prod_univ_one _
    dsimp only
    rw [e2, e3, e4]
    rfl
  rw [e1, e1, ← two_int]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have e4 : Hierarchy.tensorTest g x = g 0 (x 0) * g 1 (x 1) := Fin.prod_univ_two _
  dsimp only
  rw [e4]
  change one G a _ _ * g 0 (x 0) * (one G b _ _ * g 1 (x 1)) = one G a _ _ * one G b _ _ * (_ * _)
  exact mul_mul_mul_comm _ _ _ _

end UnitSlot

section Means
open scoped ContDiff
open OMA.YMSupport

/-- Configurations of distinct points, in times and positions. -/
def Sp (n : ℕ) : Set ((Fin n → ℝ) × (Fin n → Space)) := {p | ∀ i j, p.1 i = p.1 j → p.2 i = p.2 j → i = j}

/-- Continuous functions which agree at distinct times agree. -/
lemma agree {n : ℕ} {A B : (Fin n → ℝ) × (Fin n → Space) → ℂ} (hA : ContinuousOn A (Sp n)) (hB : ContinuousOn B (Sp n))
    (h : ∀ p, Function.Injective p.1 → A p = B p) {p : (Fin n → ℝ) × (Fin n → Space)} (hp : p ∈ Sp n) : A p = B p := by
  let q : ℝ → (Fin n → ℝ) × (Fin n → Space) := fun ε => (fun i => p.1 i + ε * (i : ℕ), p.2)
  have hq : Continuous q := (continuous_pi fun i => by fun_prop).prodMk continuous_const
  have q0 : q 0 = p := Prod.ext (funext fun i => by simp [q]) rfl
  have hi : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Function.Injective (q ε).1 := by
    have h1 : ∀ i j : Fin n, ∀ᶠ ε in 𝓝[>] (0 : ℝ), i ≠ j → (q ε).1 i ≠ (q ε).1 j := fun i j => by
      by_cases hij : p.1 i = p.1 j
      · filter_upwards [self_mem_nhdsWithin] with ε hε hne h2
        have h3 : p.1 i + ε * (i : ℕ) = p.1 j + ε * (j : ℕ) := h2
        rw [hij] at h3
        have h4 := mul_left_cancel₀ (ne_of_gt hε) (add_left_cancel h3)
        exact hne (Fin.ext (by exact_mod_cast h4))
      · have h2 : ContinuousAt (fun ε => (q ε).1 i - (q ε).1 j) 0 := by
          simp only [q]; fun_prop
        have h3 : (fun ε => (q ε).1 i - (q ε).1 j) 0 ≠ 0 := by
          simp only [q0]; exact sub_ne_zero.2 hij
        filter_upwards [(h2.eventually_ne h3).filter_mono nhdsWithin_le_nhds] with ε hε _ h4
        exact hε (sub_eq_zero.2 h4)
    filter_upwards [eventually_all.2 fun i => eventually_all.2 (h1 i)] with ε hε i j hij
    by_contra hne
    exact hε i j hne hij
  have hs : Tendsto q (𝓝[>] 0) (𝓝[Sp n] p) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hi.mono fun ε hε i j h1 _ => hε h1⟩
    have := (hq.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [q0] at this
  exact tendsto_nhds_unique (((hA p hp).tendsto.comp hs).congr' (hi.mono fun ε hε => h _ hε)) ((hB p hp).tendsto.comp hs)

/-- Continuations from polynomial label actions. -/
lemma exG2 {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L) (hT : T.Axioms) (hP : PolyLabels T) :
    ∃ G, GData T G := by
  choose B hB hs using OMA.YMCont.supp H L T hT hP
  choose G ha hsm hg hc using fun (n : ℕ) (l : Fin n → L.carrier) =>
    OMA.YMCont.four OMA.YMCont.den OMA.YMCont.kern OMA.YMCont.lapl OMA.YMCont.trans n (B n l) (by
      obtain ⟨A, j, _, h⟩ := OMA.YMJointBound.vev_bound T hT l
      exact ⟨A, j, fun f => by rw [hB]; exact h f⟩) (hs n l)
  refine ⟨G, ha, hsm, hg, fun n l height h tests => ?_⟩
  rw [← hB]
  exact hc n l height h tests

lemma cen_G {H : HilbertSpace} {L : FieldLabels} {T : WightmanTheory H L} (hT : T.Axioms) {G G'} (hG : GData T G)
    (hG' : GData (cen T) G') (l : Fin 2 → L.carrier) {t : Fin 2 → ℝ} (ht : StrictMono t) (X : Fin 2 → Space) :
    G' 2 l (fun i => t i * Complex.I) X = G 2 l (fun i => t i * Complex.I) X -
      one G (l 0) (t 0 * Complex.I) (X 0) * one G (l 1) (t 1 * Complex.I) (X 1) := by
  let A : Fin 3 → (Fin 2 → ℂ) → (Fin 2 → Space) → ℂ :=
    ![G' 2 l, G 2 l, fun z X => one G (l 0) (z 0) (X 0) * one G (l 1) (z 1) (X 1)]
  let v : Fin 3 → (Fin 2 → YangMills.TestFunction) → ℂ :=
    ![(cen T).fields.vacuumExpectation l, T.fields.vacuumExpectation l, fun g => mean T (l 0) (g 0) * mean T (l 1) (g 1)]
  have key := lin_rel (A := A) (fun j => by
      fin_cases j
      · exact hG'.ok _ _
      · exact hG.ok _ _
      · exact (hG.two (l 0) (l 1)).1) ![1, -1, 1] (v := v) (fun j ht' hh g => by
      fin_cases j
      · exact hG'.2.2.2 _ _ ht' hh g
      · exact hG.2.2.2 _ _ ht' hh g
      · exact (hG.two (l 0) (l 1)).2 ht' hh g) (fun g => by
      rw [Fin.sum_univ_three]
      change (1 : ℂ) * (cen T).fields.vacuumExpectation l g + (-1) * T.fields.vacuumExpectation l g +
        1 * (mean T (l 0) (g 0) * mean T (l 1) (g 1)) = 0
      rw [cen_two T hT]; ring) ht X
  rw [Fin.sum_univ_three] at key
  change (1 : ℂ) * G' 2 l _ X + (-1) * G 2 l _ X + 1 * (one G (l 0) _ _ * one G (l 1) _ _) = 0 at key
  linear_combination key

variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- The stored correlation, in times and positions. -/
def Cr {n : ℕ} (v : Fin n → T.Tag) (p : (Fin n → ℝ) × (Fin n → Space)) : ℂ :=
  T.correlation (some T.selected) v ((tx n).symm p)

/-- The stored one-point function. -/
def cone (a : T.Tag) (y : Spacetime) : ℂ := T.correlation (some T.selected) (fun _ : Fin 1 => a) (WithLp.toLp 2 fun _ => y)

variable {T}

lemma cr_cont (hU : T.Reconstructed) {n : ℕ} (v : Fin n → T.Tag) : ContinuousOn (Cr T v) (Sp n) :=
  (hU.smooth (some T.selected) v).continuousOn.comp (tx n).symm.continuous.continuousOn fun _ hp => tx_sep hp

lemma cr_sym (hU : T.Reconstructed) (hgr : ∀ n (v : Fin n → T.Tag), Gr (T.continuation v)) {G} (hG : GData T.theory G)
    {n : ℕ} (v : Fin n → T.Tag) {p : (Fin n → ℝ) × (Fin n → Space)} {σ : Equiv.Perm (Fin n)} (hσ : StrictMono (p.1 ∘ σ)) :
    Cr T v p = G n (lb T ∘ v ∘ σ) (fun i => p.1 (σ i) * Complex.I) (p.2 ∘ σ) := by
  have hpi : Function.Injective p.1 := sorted_inj hσ
  have h1 := hU.permutation (some T.selected) v ((tx n).symm p) (tx_sep fun i j h _ => hpi h) σ
  have h2 : WithLp.toLp 2 (((tx n).symm p).ofLp ∘ σ) = (tx n).symm (p.1 ∘ σ, p.2 ∘ σ) := by
    apply (tx n).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact Prod.ext (funext fun i => tx_t p (σ i)) (funext fun i => tx_s p (σ i))
  rw [h2] at h1
  unfold Cr
  rw [← h1]
  exact corr_eq T hU hgr hG.1 hG.2.1 hG.2.2.1 hG.2.2.2 (v ∘ σ) (p := (p.1 ∘ σ, p.2 ∘ σ)) hσ

/-- The stored correlations depend only on the labels. -/
lemma cr_congr (hU : T.Reconstructed) (hgr : ∀ n (v : Fin n → T.Tag), Gr (T.continuation v)) {G} (hG : GData T.theory G)
    {n : ℕ} {v w : Fin n → T.Tag} (h : lb T ∘ v = lb T ∘ w) {p} (hp : p ∈ Sp n) : Cr T v p = Cr T w p := by
  refine agree (cr_cont hU v) (cr_cont hU w) (fun p hi => ?_) hp
  obtain ⟨σ, hσ⟩ := sorted hi
  rw [cr_sym hU hgr hG v hσ, cr_sym hU hgr hG w hσ, ← Function.comp_assoc, h, Function.comp_assoc]

/-- A correlation with the unit as the first field does not see it. -/
lemma cr_unit (hU : T.Reconstructed) (hgr : ∀ n (v : Fin n → T.Tag), Gr (T.continuation v)) {G} (hG : GData T.theory G)
    {e : T.Field 4} (he : ∀ f, T.theory.fields.field (T.toLabel 4 e) f = (∫ x, f x) • LinearMap.id) {n : ℕ} (f : Fin n → T.Tag)
    {p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → Space)} (hp : p ∈ Sp (n + 1)) :
    Cr T (Fin.cons (α := fun _ => T.Tag) ⟨4, e⟩ f) p = Cr T f (p.1 ∘ Fin.succ, p.2 ∘ Fin.succ) := by
  have hm : MapsTo (fun p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → Space) => (p.1 ∘ Fin.succ, p.2 ∘ Fin.succ)) (Sp (n + 1)) (Sp n) :=
    fun p hp i j h1 h2 => Fin.succ_injective _ (hp _ _ h1 h2)
  refine agree (B := fun p => Cr T f (p.1 ∘ Fin.succ, p.2 ∘ Fin.succ)) (cr_cont hU _)
    ((cr_cont hU f).comp (Continuous.continuousOn (by
      exact (continuous_pi fun i => by change Continuous fun p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → Space) => p.1 i.succ; fun_prop).prodMk
        (continuous_pi fun i => by change Continuous fun p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → Space) => p.2 i.succ; fun_prop))) hm)
    (fun p hi => ?_) hp
  obtain ⟨σ, hσ⟩ := sorted hi
  let k := σ.symm 0
  have hk : σ k = 0 := σ.apply_symm_apply 0
  have h1 : ∀ i, ∃ j : Fin n, σ (k.succAbove i) = j.succ := fun i => by
    obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 fun h : σ (k.succAbove i) = 0 =>
      Fin.succAbove_ne k i (σ.injective (h.trans hk.symm))
    exact ⟨j, hj.symm⟩
  choose q hq using h1
  have hqi : Function.Injective q := fun i j h => by
    have : σ (k.succAbove i) = σ (k.succAbove j) := by rw [hq, hq, h]
    exact Fin.succAbove_right_injective (σ.injective this)
  let τ : Equiv.Perm (Fin n) := Equiv.ofBijective q (Finite.injective_iff_bijective.1 hqi)
  have hτ : ∀ i, σ (k.succAbove i) = (τ i).succ := hq
  have h2 : StrictMono ((p.1 ∘ Fin.succ) ∘ τ) := fun i j hij => by
    change p.1 (τ i).succ < p.1 (τ j).succ
    rw [← hτ, ← hτ]
    exact hσ (Fin.strictMono_succAbove k hij)
  have h3 : lb T ∘ Fin.cons (α := fun _ => T.Tag) ⟨4, e⟩ f ∘ σ = ins k (T.toLabel 4 e) (lb T ∘ f ∘ τ) := funext fun i => by
    obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove k i
    · rw [ins_same]
      change lb T (Fin.cons (α := fun _ => T.Tag) ⟨4, e⟩ f (σ k)) = _
      rw [hk]; rfl
    · rw [ins_succ]
      change lb T (Fin.cons (α := fun _ => T.Tag) ⟨4, e⟩ f (σ (k.succAbove j))) = _
      rw [hτ]; rfl
  rw [cr_sym hU hgr hG _ hσ, h3, cr_sym hU hgr hG f (p := (p.1 ∘ Fin.succ, p.2 ∘ Fin.succ)) h2]
  refine (hG.unit he k _ (t := p.1 ∘ σ) hσ (p.2 ∘ σ)).trans ?_
  congr 1
  · funext i; exact congrArg (fun j => (p.1 j : ℂ) * Complex.I) (hτ i)
  · funext i; exact congrArg p.2 (hτ i)

/-- Linearity in the first field. -/
lemma cr_lin (hU : T.Reconstructed) (hgr : ∀ n (v : Fin n → T.Tag), Gr (T.continuation v)) {G} (hG : GData T.theory G)
    {a a1 a2 : T.Tag} {c : ℂ} (h : lb T a = lb T a1 + c • lb T a2) {n : ℕ} (f : Fin n → T.Tag)
    {p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → Space)} (hp : p ∈ Sp (n + 1)) :
    Cr T (Fin.cons (α := fun _ => T.Tag) a f) p = Cr T (Fin.cons (α := fun _ => T.Tag) a1 f) p +
      c * Cr T (Fin.cons (α := fun _ => T.Tag) a2 f) p := by
  refine agree (B := fun p => Cr T (Fin.cons (α := fun _ => T.Tag) a1 f) p + c * Cr T (Fin.cons (α := fun _ => T.Tag) a2 f) p)
    (cr_cont hU _) ((cr_cont hU _).add (continuousOn_const.mul (cr_cont hU _))) (fun p hi => ?_) hp
  obtain ⟨σ, hσ⟩ := sorted hi
  let w : Fin (n + 1) → T.labels.carrier := lb T ∘ Fin.cons (α := fun _ => T.Tag) a f ∘ σ
  have hk : σ (σ.symm 0) = 0 := σ.apply_symm_apply 0
  have h1 : ∀ b : T.Tag, lb T ∘ Fin.cons (α := fun _ => T.Tag) b f ∘ σ = Function.update w (σ.symm 0) (lb T b) := fun b => funext fun i => by
    by_cases hi : i = σ.symm 0
    · subst hi
      rw [Function.update_self]
      change lb T (Fin.cons (α := fun _ => T.Tag) b f (σ (σ.symm 0))) = _
      rw [hk]; rfl
    · rw [Function.update_of_ne hi]
      obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 fun h : σ i = 0 => hi (by rw [← h, σ.symm_apply_apply])
      change lb T (Fin.cons (α := fun _ => T.Tag) b f (σ i)) = lb T (Fin.cons (α := fun _ => T.Tag) a f (σ i))
      rw [← hj]; rfl
  rw [cr_sym hU hgr hG _ hσ, cr_sym hU hgr hG _ hσ, cr_sym hU hgr hG _ hσ, h1, h1, h1, h]
  exact hG.lin w _ _ _ c (t := p.1 ∘ σ) hσ _

lemma sp_one (p : (Fin 1 → ℝ) × (Fin 1 → Space)) : p ∈ Sp 1 := fun i j _ _ => Subsingleton.elim i j

lemma cone_cr (a : T.Tag) (y : Spacetime) : cone T a y = Cr T (fun _ : Fin 1 => a) (fun _ => time y, fun _ => spatial y) := by
  unfold cone Cr
  congr 1
  apply (tx 1).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

lemma cone_G (hU : T.Reconstructed) (hgr : ∀ n (v : Fin n → T.Tag), Gr (T.continuation v)) {G} (hG : GData T.theory G)
    (a : T.Tag) (y : Spacetime) : cone T a y = one G (lb T a) (time y * Complex.I) (spatial y) := by
  rw [cone_cr, cr_sym hU hgr hG _ (σ := 1) (Subsingleton.strictMono _)]
  rfl

end Means

section Const
open scoped ContDiff
open OMA.YMSupport
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

/-- The stored correlations of a hierarchy, with their growth, come from one family of continuations. -/
lemma exT (hU : T.Reconstructed) : ∃ G, GData T.theory G := by
  refine exG T.theory hU.wightman hU.faithful ⟨fun d => LinearMap.range (T.toLabel d), fun d => inferInstance, fun l => ?_⟩
  obtain ⟨a, ha⟩ := hU.covers l
  exact ⟨a.1, a.2, ha⟩

/-- Decay of the centered two-point function. -/
lemma two_decay (hU : T.Reconstructed) (hgr : ∀ n (v : Fin n → T.Tag), Gr (T.continuation v)) (a c : T.Tag)
    (hgap : ∃ k : ℕ, ∀ f, T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / (k + 1 : ℝ)}
      (T.theory.fields.field (lb T a) f T.theory.fields.vacuum).1 = 0) (x : Points 1) :
    ∃ M ρ : ℝ, ∀ y : Spacetime, ρ ≤ ‖y‖ →
      ‖T.correlation (some T.selected) (Fin.cons (α := fun _ => T.Tag) a fun _ : Fin 1 => c) (WithLp.toLp 2 (Fin.cons (α := fun _ => Spacetime) y x.ofLp)) -
        cone T a y * cone T c (x 0)‖ ≤ M * (1 + ‖y‖) ^ (-5 : ℝ) := by
  have hT := hU.wightman
  have hF := hU.faithful
  have hV : ∃ V : ℕ → Submodule ℂ T.labels.carrier, (∀ d, FiniteDimensional ℂ (V d)) ∧ ∀ l, ∃ d, l ∈ V d := by
    refine ⟨fun d => LinearMap.range (T.toLabel d), fun d => inferInstance, fun l => ?_⟩
    obtain ⟨a, ha⟩ := hU.covers l
    exact ⟨a.1, a.2, ha⟩
  have hP : PolyLabels T.theory := OMA.YMCont.lab _ _ T.theory hT hF hV
  have hP' : PolyLabels (cen T.theory) := hP
  have hsl' : SlotP (cen T.theory) := slotP_of T.theory hT hF hV
  have ham' : AdjMv (cen T.theory) := fun h h' l => adj_mv T.theory hT hF h h' l
  have hT' := cen_ax T.theory hT
  obtain ⟨G, hG⟩ := exT hU
  obtain ⟨G', hG'⟩ := exG2 (cen T.theory) hT' hP'
  obtain ⟨k, hk⟩ := adj_gap T.theory hT (lb T a) hgap
  choose tg htg using hU.covers
  have htg' : ∀ l, lb T (tg l) = l := htg
  let K : T.Tag → (Fin 2 → ℝ) × (Fin 2 → Space) → Fin 2 → ℂ := fun a p i => Cr T (fun _ : Fin 1 => a) (fun _ => p.1 i, fun _ => p.2 i)
  have hK : ∀ a i, Continuous fun p => K a p i := fun a i => by
    have h1 : Continuous (Cr T fun _ : Fin 1 => a) := by
      rw [← continuousOn_univ]
      exact (cr_cont hU _).mono fun p _ => sp_one p
    exact h1.comp ((continuous_pi fun _ => by change Continuous fun p : (Fin 2 → ℝ) × (Fin 2 → Space) => p.1 i; fun_prop).prodMk
      (continuous_pi fun _ => by change Continuous fun p : (Fin 2 → ℝ) × (Fin 2 → Space) => p.2 i; fun_prop))
  have hKG : ∀ a p i, K a p i = one G (lb T a) (p.1 i * Complex.I) (p.2 i) := fun a p i => by
    have := cr_sym hU hgr hG (fun _ : Fin 1 => a) (p := (fun _ => p.1 i, fun _ => p.2 i)) (σ := 1) (Subsingleton.strictMono _)
    exact this
  let S : (Fin 2 → T.labels.carrier) → (Fin 2 → ℝ) × (Fin 2 → Space) → ℂ := fun w p =>
    Cr T (tg ∘ w) p - K (tg (w 0)) p 0 * K (tg (w 1)) p 1
  have hSc : ∀ w, ContinuousOn (S w) {p | ∀ i j, p.1 i = p.1 j → p.2 i = p.2 j → i = j} := fun w =>
    (cr_cont hU _).sub ((hK _ 0).mul (hK _ 1)).continuousOn
  have hsym : ∀ w p (σ : Equiv.Perm (Fin 2)), StrictMono (p.1 ∘ σ) →
      S w p = G' 2 (w ∘ σ) (fun i => (p.1 ∘ σ) i * Complex.I) (p.2 ∘ σ) := fun w p σ hσ => by
    rw [cen_G hT hG hG' (w ∘ σ) (t := p.1 ∘ σ) hσ]
    have h1 : lb T ∘ (tg ∘ w) ∘ σ = w ∘ σ := funext fun i => htg' _
    change Cr T (tg ∘ w) p - _ = _
    rw [cr_sym hU hgr hG (tg ∘ w) hσ, h1, hKG, hKG, htg', htg']
    have h2 := Equiv.prod_comp σ fun i => one G (w i) (p.1 i * Complex.I) (p.2 i)
    rw [Fin.prod_univ_two, Fin.prod_univ_two] at h2
    exact congrArg _ h2.symm
  obtain ⟨M, ρ, h⟩ := gen_decay (cen T.theory) hT' hsl' ham' hP' hG'.1 hG'.2.1 hG'.2.2.1 hG'.2.2.2 hSc hsym
    (Fin.cons (α := fun _ => T.labels.carrier) (lb T a) fun _ => lb T c) (cen_mean T.theory hT _)
    ⟨k, fun f => cen_gap T.theory hT (hk f)⟩ x ((sep_iff x).2 (Function.injective_of_subsingleton _))
  refine ⟨M, max ρ (‖x 0‖ + 1), fun y hy => ?_⟩
  refine le_of_eq_of_le (congrArg norm ?_) (h y ((le_max_left _ _).trans hy))
  let p := tx 2 (WithLp.toLp 2 (Fin.cons (α := fun _ => Spacetime) y x.ofLp))
  have hne : y ≠ x 0 := fun h => by
    have := (le_max_right ρ (‖x 0‖ + 1)).trans hy
    rw [h] at this; linarith
  have hsp : p ∈ Sp 2 := fun i j h1 h2 => by
    have h3 : (Fin.cons (α := fun _ => Spacetime) y x.ofLp : Fin 2 → Spacetime) i = (Fin.cons (α := fun _ => Spacetime) y x.ofLp : Fin 2 → Spacetime) j :=
      st_ext h1 h2
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hne h3).elim
    · exact (hne h3.symm).elim
    · rfl
  have e1 : ∀ a' (y' : Spacetime), Cr T (fun _ : Fin 1 => tg (lb T a')) (fun _ => time y', fun _ => spatial y') = cone T a' y' := fun a' y' => by
    rw [cone_cr]
    exact cr_congr hU hgr hG (funext fun _ => htg' _) (sp_one _)
  have e2 : Cr T (tg ∘ Fin.cons (α := fun _ => T.labels.carrier) (lb T a) fun _ => lb T c) p =
      Cr T (Fin.cons (α := fun _ => T.Tag) a fun _ : Fin 1 => c) p := cr_congr hU hgr hG (funext fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact htg' _
    · exact htg' _) hsp
  change _ = Cr T (tg ∘ Fin.cons (α := fun _ => T.labels.carrier) (lb T a) fun _ => lb T c) p -
    Cr T (fun _ : Fin 1 => tg (lb T a)) (fun _ => time y, fun _ => spatial y) *
    Cr T (fun _ : Fin 1 => tg (lb T c)) (fun _ => time (x 0), fun _ => spatial (x 0))
  rw [e1, e1, e2]
  congr 2
  exact ((tx 2).symm_apply_apply _).symm

/-- The bump used for large windows. -/
def bmp : ContDiffBump (0 : Spacetime) := ⟨1, 2, one_pos, one_lt_two⟩

/-- Windows which grow. -/
def big (k : ℕ) (y : Spacetime) : ℝ := bmp (((k : ℝ) + 1)⁻¹ • y)

lemma big_one {k : ℕ} {y : Spacetime} (h : ‖y‖ < (k : ℝ) + 1) : big k =ᶠ[𝓝 y] fun _ => 1 := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h1 : ∀ᶠ z in 𝓝 y, ‖z‖ < (k : ℝ) + 1 := continuous_norm.continuousAt.eventually_lt_const h
  filter_upwards [h1] with z hz
  refine bmp.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ?_)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hk.le)]
  exact (inv_mul_le_iff₀ hk).2 (by change ‖z‖ ≤ (k + 1 : ℝ) * 1; rw [mul_one]; exact hz.le)

lemma big_smooth (k : ℕ) : ContDiff ℝ ∞ (big k) := bmp.contDiff.comp (contDiff_const_smul _)

lemma big_compact (k : ℕ) : HasCompactSupport (big k) :=
  bmp.hasCompactSupport.comp_smul (inv_ne_zero (by positivity))

lemma big_zero {k : ℕ} (a : Axis) {y : Spacetime} (h : ‖y‖ < (k : ℝ) + 1) : Maxwell.partialD a (big k) y = 0 := by
  unfold Maxwell.partialD
  rw [(big_one h).fderiv_eq, fderiv_const_apply]; rfl

lemma big_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ k a y, |Maxwell.partialD a (big k) y| ≤ B := by
  obtain ⟨B, hB⟩ := (bmp.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    ((bmp.contDiff (n := 1)).continuous_fderiv one_ne_zero)
  refine ⟨B, (norm_nonneg _).trans (hB 0), fun k a y => ?_⟩
  have h1 : fderiv ℝ (big k) y = ((k : ℝ) + 1)⁻¹ • fderiv ℝ bmp (((k : ℝ) + 1)⁻¹ • y) := by
    exact fderiv_comp_smul _
  unfold Maxwell.partialD
  rw [h1, ContinuousLinearMap.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity)]
  have h2 : |fderiv ℝ bmp (((k : ℝ) + 1)⁻¹ • y) (EuclideanSpace.single a 1)| ≤ B := by
    refine ((fderiv ℝ bmp _).le_opNorm _).trans ?_
    rw [EuclideanSpace.norm_single, norm_one, mul_one]
    exact hB _
  have h3 : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  exact (mul_le_mul h3 h2 (abs_nonneg _) zero_le_one).trans (one_mul B).le

/-- A window derivative against a decaying function goes to zero. -/
lemma flux_zero (a : Axis) {R : Spacetime → ℂ} {M ρ : ℝ} (hR : ∀ y, ρ ≤ ‖y‖ → ‖R y‖ ≤ M * (1 + ‖y‖) ^ (-5 : ℝ)) {K : ℕ} (hK : ρ ≤ K)
    (hI : ∀ k, K ≤ k → Integrable fun y => ((Maxwell.partialD a (big k) y : ℝ) : ℂ) * R y) :
    Tendsto (fun k => ∫ y, ((Maxwell.partialD a (big (k + K)) y : ℝ) : ℂ) * R y) atTop (𝓝 0) := by
  obtain ⟨B, hB0, hB⟩ := big_bound
  have h5 : Integrable fun y : Spacetime => B * (|M| * (1 + ‖y‖) ^ (-5 : ℝ)) :=
    ((integrable_one_add_norm (by simp; norm_num)).const_mul _).const_mul _
  have := tendsto_integral_of_dominated_convergence (F := fun k y => ((Maxwell.partialD a (big (k + K)) y : ℝ) : ℂ) * R y)
    (f := fun _ => 0) _ (fun k => (hI (k + K) (Nat.le_add_left _ _)).aestronglyMeasurable) h5 (fun k => Eventually.of_forall fun y => by
      by_cases h : ‖y‖ < ((k + K : ℕ) : ℝ) + 1
      · rw [big_zero a h]; simp; positivity
      · have h1 : ρ ≤ ‖y‖ := by
          push_cast at h
          linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k), not_lt.1 h]
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul (hB _ _ _) ((hR y h1).trans (mul_le_mul_of_nonneg_right (le_abs_self M) (by positivity))) (norm_nonneg _) hB0)
    (Eventually.of_forall fun y => by
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨m, hm⟩ := exists_nat_gt ‖y‖
      filter_upwards [eventually_ge_atTop m] with k hk
      have : (m : ℝ) ≤ k := by exact_mod_cast hk
      rw [big_zero a (by push_cast; linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)])]; simp)
  simpa using this

lemma big_window {k : ℕ} (x : Points 1) (h : ‖x 0‖ < (k : ℝ) + 1) : TranslationWindow x (big k) :=
  ⟨big_smooth k, big_compact k, big_one h, fun i => i.elim0⟩

lemma sep1 (x : Points 1) : x ∈ WilsonFamily.separated 1 := (sep_iff x).2 (Function.injective_of_subsingleton _)

lemma corr_cone (a : T.Tag) (x : Points 1) : T.correlation (some T.selected) (fun _ : Fin 1 => a) x = cone T a (x 0) := by
  unfold cone
  congr 1
  ext i : 1
  rw [Subsingleton.elim i 0]

lemma unit_mean (hU : T.Reconstructed) (hgr : ∀ n (v : Fin n → T.Tag), Gr (T.continuation v)) {e : T.Field 4} (he : ∀ f, T.theory.fields.field (T.toLabel 4 e) f = (∫ x, f x) • LinearMap.id) (y y' : Spacetime) :
    cone T ⟨4, e⟩ y = cone T ⟨4, e⟩ y' := by
  obtain ⟨G, hG⟩ := exT hU
  have h1 : ∀ y, cone T ⟨4, e⟩ y = Cr T (Fin.elim0 : Fin 0 → T.Tag) (Fin.elim0, Fin.elim0) := fun y => by
    have h2 := cr_unit hU hgr hG he (Fin.elim0 : Fin 0 → T.Tag) (sp_one (fun _ => time y, fun _ => spatial y))
    rw [cone_cr]
    refine (congrArg (fun v => Cr T v _) (funext fun i => ?_)).trans (h2.trans (congrArg _ (Subsingleton.elim _ _)))
    rw [Subsingleton.elim i 0]; rfl
  rw [h1, h1]

lemma swap_cr (hU : T.Reconstructed) {n : ℕ} (v : Fin n → T.Tag) {p : (Fin n → ℝ) × (Fin n → Space)} (hp : p ∈ Sp n)
    (σ : Equiv.Perm (Fin n)) : Cr T (v ∘ σ) (p.1 ∘ σ, p.2 ∘ σ) = Cr T v p := by
  have h1 := hU.permutation (some T.selected) v ((tx n).symm p) (tx_sep hp) σ
  have h2 : WithLp.toLp 2 (((tx n).symm p).ofLp ∘ σ) = (tx n).symm (p.1 ∘ σ, p.2 ∘ σ) := by
    apply (tx n).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact Prod.ext (funext fun i => tx_t p (σ i)) (funext fun i => tx_s p (σ i))
  rw [h2] at h1
  exact h1

lemma pair_sp {x : Points 1} {y : Spacetime} (hy : y ≠ x 0) :
    ((fun i => time ((Fin.cons (α := fun _ => Spacetime) y x.ofLp : Fin 2 → Spacetime) i),
      fun i => spatial ((Fin.cons (α := fun _ => Spacetime) y x.ofLp : Fin 2 → Spacetime) i)) : (Fin 2 → ℝ) × (Fin 2 → Space)) ∈ Sp 2 := by
  intro i j h1 h2
  have h3 : (Fin.cons (α := fun _ => Spacetime) y x.ofLp : Fin 2 → Spacetime) i = (Fin.cons (α := fun _ => Spacetime) y x.ofLp : Fin 2 → Spacetime) j :=
    st_ext h1 h2
  fin_cases i <;> fin_cases j
  · rfl
  · exact (hy h3).elim
  · exact (hy h3.symm).elim
  · rfl

lemma cr_of {n : ℕ} (v : Fin n → T.Tag) (z : Fin n → Spacetime) :
    T.correlation (some T.selected) v (WithLp.toLp 2 z) = Cr T v (fun i => time (z i), fun i => spatial (z i)) := by
  unfold Cr
  congr 1
  apply (tx n).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- With the unit as the other field, the one-point function appears. -/
lemma with_unit (hU : T.Reconstructed) (hgr : ∀ n (v : Fin n → T.Tag), Gr (T.continuation v)) {e : T.Field 4}
    (he : ∀ f, T.theory.fields.field (T.toLabel 4 e) f = (∫ x, f x) • LinearMap.id) (a : T.Tag) (x : Points 1)
    {y : Spacetime} (hy : y ≠ x 0) :
    T.correlation (some T.selected) (Fin.cons (α := fun _ => T.Tag) a fun _ : Fin 1 => ⟨4, e⟩)
      (WithLp.toLp 2 (Fin.cons (α := fun _ => Spacetime) y x.ofLp)) = cone T a y := by
  obtain ⟨G, hG⟩ := exT hU
  have hp := pair_sp hy
  rw [cr_of, cone_cr, ← swap_cr hU _ hp (Equiv.swap 0 1)]
  have h3 : (Fin.cons (α := fun _ => T.Tag) a fun _ : Fin 1 => (⟨4, e⟩ : T.Tag)) ∘ (Equiv.swap (0 : Fin 2) 1) =
      Fin.cons (α := fun _ => T.Tag) ⟨4, e⟩ fun _ : Fin 1 => a := funext fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Function.comp_apply, Equiv.swap_apply_left]; rfl
    · rw [Subsingleton.elim j 0, Function.comp_apply]
      change Fin.cons (α := fun _ => T.Tag) a (fun _ : Fin 1 => (⟨4, e⟩ : T.Tag)) (Equiv.swap (0 : Fin 2) 1 1) = _
      rw [Equiv.swap_apply_right]; rfl
  rw [h3]
  have hq := (fun i j h1 h2 => (Equiv.swap (0 : Fin 2) 1).injective (hp _ _ h1 h2) :
    ((fun i => time ((Fin.cons (α := fun _ => Spacetime) y x.ofLp : Fin 2 → Spacetime) i)) ∘ Equiv.swap (0 : Fin 2) 1,
      (fun i => spatial ((Fin.cons (α := fun _ => Spacetime) y x.ofLp : Fin 2 → Spacetime) i)) ∘ Equiv.swap (0 : Fin 2) 1) ∈ Sp 2)
  rw [cr_unit hU hgr hG he _ hq]
  have h4 : ∀ j : Fin 1, Equiv.swap (0 : Fin 2) 1 j.succ = 0 := fun j => by
    rw [Subsingleton.elim j 0]; exact Equiv.swap_apply_right _ _
  congr 1
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · change time ((Fin.cons (α := fun _ => Spacetime) y x.ofLp : Fin 2 → Spacetime) (Equiv.swap (0 : Fin 2) 1 j.succ)) = _
    rw [h4]; rfl
  · change spatial ((Fin.cons (α := fun _ => Spacetime) y x.ofLp : Fin 2 → Spacetime) (Equiv.swap (0 : Fin 2) 1 j.succ)) = _
    rw [h4]; rfl

/-- The derivative of a one-point function, as a flux of the centered correlation. -/
lemma flux_eq (hU : T.Reconstructed) (hgr : ∀ n (v : Fin n → T.Tag), Gr (T.continuation v))
    {s : Axis → Axis → T.Field 4} {e : T.Field 4} (he : ∀ f, T.theory.fields.field (T.toLabel 4 e) f = (∫ x, f x) • LinearMap.id)
    (hw : ∀ (n : ℕ) (f : Fin (n + 1) → T.Tag) (x : Points (n + 1)), x ∈ WilsonFamily.separated (n + 1) →
      ∀ χ : Spacetime → ℝ, TranslationWindow x χ → ∀ b : Axis,
        (∀ a, Integrable fun y => ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T (some T.selected) s f x a b y) ∧
        -(∑ a, ∫ y, ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T (some T.selected) s f x a b y) =
          fderiv ℝ (T.correlation (some T.selected) f) x (PiLp.single 2 0 (EuclideanSpace.single b 1)))
    (c : T.Tag) (x : Points 1) (b : Axis) {χ : Spacetime → ℝ} (hχ : TranslationWindow x χ) :
    let R := fun a y => stressCorrelation T (some T.selected) s (fun _ : Fin 1 => c) x a b y -
      stressCorrelation T (some T.selected) s (fun _ : Fin 1 => ⟨4, e⟩) x a b y * cone T c (x 0)
    (∀ a, Integrable fun y => ((Maxwell.partialD a χ y : ℝ) : ℂ) * R a y) ∧
    -∑ a, ∫ y, ((Maxwell.partialD a χ y : ℝ) : ℂ) * R a y =
      fderiv ℝ (T.correlation (some T.selected) fun _ : Fin 1 => c) x (PiLp.single 2 0 (EuclideanSpace.single b 1)) := by
  intro R
  have h1 := hw 0 (fun _ : Fin 1 => c) x (sep1 x) _ hχ b
  have h2 := hw 0 (fun _ : Fin 1 => ⟨4, e⟩) x (sep1 x) _ hχ b
  have h3 : fderiv ℝ (T.correlation (some T.selected) fun _ : Fin 1 => (⟨4, e⟩ : T.Tag)) x = 0 := by
    have : (T.correlation (some T.selected) fun _ : Fin 1 => (⟨4, e⟩ : T.Tag)) = fun _ => cone T ⟨4, e⟩ 0 :=
      funext fun x => (corr_cone _ x).trans (unit_mean hU hgr he _ _)
    rw [this, fderiv_const_apply]
  rw [h3, ContinuousLinearMap.zero_apply, neg_eq_zero] at h2
  have hz : ∀ a, (fun y => ((Maxwell.partialD a χ y : ℝ) : ℂ) * R a y) = fun y =>
      ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T (some T.selected) s (fun _ : Fin 1 => c) x a b y -
      ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T (some T.selected) s (fun _ : Fin 1 => ⟨4, e⟩) x a b y * cone T c (x 0) :=
    fun a => funext fun y => by change _ * (_ - _ * _) = _; ring
  refine ⟨fun a => by rw [hz]; exact (h1.1 a).sub ((h2.1 a).mul_const _), ?_⟩
  rw [← h1.2]
  congr 1
  have h4 : ∀ a, ∫ y, ((Maxwell.partialD a χ y : ℝ) : ℂ) * R a y =
      (∫ y, ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T (some T.selected) s (fun _ : Fin 1 => c) x a b y) -
      (∫ y, ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T (some T.selected) s (fun _ : Fin 1 => ⟨4, e⟩) x a b y) * cone T c (x 0) := fun a => by
    rw [hz, integral_sub (h1.1 a) ((h2.1 a).mul_const _), integral_mul_const]
  rw [Finset.sum_congr rfl fun a _ => h4 a, Finset.sum_sub_distrib, ← Finset.sum_mul, h2.2, zero_mul, sub_zero]

/-- One-point functions have no derivative. -/
lemma mean_deriv (hU : T.Reconstructed) (hgr : ∀ n (v : Fin n → T.Tag), Gr (T.continuation v))
    {s : Axis → Axis → T.Field 4} {e : T.Field 4} (he : ∀ f, T.theory.fields.field (T.toLabel 4 e) f = (∫ x, f x) • LinearMap.id)
    (hw : ∀ (n : ℕ) (f : Fin (n + 1) → T.Tag) (x : Points (n + 1)), x ∈ WilsonFamily.separated (n + 1) →
      ∀ χ : Spacetime → ℝ, TranslationWindow x χ → ∀ b : Axis,
        (∀ a, Integrable fun y => ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T (some T.selected) s f x a b y) ∧
        -(∑ a, ∫ y, ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T (some T.selected) s f x a b y) =
          fderiv ℝ (T.correlation (some T.selected) f) x (PiLp.single 2 0 (EuclideanSpace.single b 1)))
    (hgap : ∃ k : ℕ, ∀ (v : T.Field 4) f, T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / (k + 1 : ℝ)}
      (T.theory.fields.field (T.toLabel 4 v) f T.theory.fields.vacuum).1 = 0) (c : T.Tag) (x : Points 1) (b : Axis) :
    fderiv ℝ (T.correlation (some T.selected) fun _ : Fin 1 => c) x (PiLp.single 2 0 (EuclideanSpace.single b 1)) = 0 := by
  obtain ⟨kg, hkg⟩ := hgap
  choose M ρ hM using fun a => two_decay hU hgr ⟨4, s a b⟩ c ⟨kg, hkg _⟩ x
  obtain ⟨K, hK⟩ := exists_nat_ge (∑ a, |ρ a| + ‖x 0‖ + 1)
  have hs0 : 0 ≤ ∑ a, |ρ a| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hKρ : ∀ a, ρ a ⊔ (‖x 0‖ + 1) ≤ K := fun a => by
    have h1 : |ρ a| ≤ ∑ a, |ρ a| := Finset.single_le_sum (f := fun a => |ρ a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
    exact max_le (by linarith [le_abs_self (ρ a), norm_nonneg (x 0)]) (by linarith)
  have hx0 : ∀ k, K ≤ k → ‖x 0‖ < (k : ℝ) + 1 := fun k hk => by
    have h1 : (K : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have key := fun k (hk : K ≤ k) => flux_eq hU hgr he hw c x b (big_window x (hx0 k hk))
  have hl := (tendsto_finsetSum Finset.univ fun a _ => flux_zero a (ρ := ρ a ⊔ (‖x 0‖ + 1)) (M := M a) (fun y hy => by
    have hne : y ≠ x 0 := fun h => by
      have := (le_max_right (ρ a) (‖x 0‖ + 1)).trans hy
      rw [h] at this; linarith
    have h1 : stressCorrelation T (some T.selected) s (fun _ : Fin 1 => ⟨4, e⟩) x a b y = cone T ⟨4, s a b⟩ y :=
      with_unit hU hgr he _ x hne
    rw [h1]
    exact hM a y ((le_max_left _ _).trans hy)) (hKρ a) fun k hk => (key k hk).1 a).neg
  rw [Finset.sum_const_zero, neg_zero] at hl
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun k => ((key (k + K) (Nat.le_add_left _ _)).2).symm) hl

/-- **Every vacuum mean is constant.** -/
theorem means_const (hU : T.Reconstructed) (hgr : ∀ n (v : Fin n → T.Tag), Gr (T.continuation v))
    {s : Axis → Axis → T.Field 4} {e : T.Field 4} (he : ∀ f, T.theory.fields.field (T.toLabel 4 e) f = (∫ x, f x) • LinearMap.id)
    (hw : ∀ (n : ℕ) (f : Fin (n + 1) → T.Tag) (x : Points (n + 1)), x ∈ WilsonFamily.separated (n + 1) →
      ∀ χ : Spacetime → ℝ, TranslationWindow x χ → ∀ b : Axis,
        (∀ a, Integrable fun y => ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T (some T.selected) s f x a b y) ∧
        -(∑ a, ∫ y, ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T (some T.selected) s f x a b y) =
          fderiv ℝ (T.correlation (some T.selected) f) x (PiLp.single 2 0 (EuclideanSpace.single b 1)))
    (hgap : ∃ k : ℕ, ∀ (v : T.Field 4) f, T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / (k + 1 : ℝ)}
      (T.theory.fields.field (T.toLabel 4 v) f T.theory.fields.vacuum).1 = 0) (c : T.Tag) (y y' : Spacetime) :
    cone T c y = cone T c y' := by
  let F : Points 1 → ℂ := T.correlation (some T.selected) fun _ : Fin 1 => c
  have hF : Differentiable ℝ F := by
    rw [← differentiableOn_univ]
    exact ((hU.smooth (some T.selected) _).mono fun x _ => sep1 x).differentiableOn (by simp)
  have hd0 : ∀ x, fderiv ℝ F x = 0 := fun x => by
    refine ContinuousLinearMap.ext fun v => ?_
    have hv : v = ∑ b, (v 0) b • (PiLp.single 2 0 (EuclideanSpace.single b (1 : ℝ)) : Points 1) := by
      ext i j
      rw [Subsingleton.elim i 0]
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    exact Finset.sum_eq_zero fun b _ => by rw [map_smul, mean_deriv hU hgr he hw hgap, smul_zero]
  exact is_const_of_fderiv_eq_zero hF hd0 (WithLp.toLp 2 fun _ => y) (WithLp.toLp 2 fun _ => y')

end Const

section Zero
open scoped ContDiff
open OMA.YMSupport
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

/-- The unit has mean one. -/
lemma unit_one (hU : T.Reconstructed) (hgr : ∀ n (v : Fin n → T.Tag), Gr (T.continuation v)) {e : T.Field 4}
    (he : ∀ f, T.theory.fields.field (T.toLabel 4 e) f = (∫ x, f x) • LinearMap.id) (y : Spacetime) : cone T ⟨4, e⟩ y = 1 := by
  obtain ⟨G, hG⟩ := exT hU
  let v0 : Fin 0 → T.Tag := Fin.elim0
  have h2 := cr_unit hU hgr hG he v0 (sp_one (fun _ => time y, fun _ => spatial y))
  have h1 : cone T ⟨4, e⟩ y = T.correlation (some T.selected) v0 0 := by
    rw [cone_cr]
    refine (congrArg (fun v => Cr T v _) (funext fun i => ?_)).trans (h2.trans (congrArg (T.correlation (some T.selected) v0) (Subsingleton.elim _ _)))
    rw [Subsingleton.elim i 0]; rfl
  have h3 := hU.root v0 0 (Subsingleton.strictMono _)
  have h4 := hU.boundary v0 (fun _ => 0) (Subsingleton.strictMono _) (fun _ => 0)
  have h5 : ∀ r : ℝ, ∫ x : Points 0, T.continuation v0 (Hierarchy.complexShift r (fun _ => 0) x) (Hierarchy.spatialPoints x) *
      Hierarchy.tensorTest (fun _ => 0) x = T.correlation (some T.selected) v0 0 := fun r => by
    have h6 : ∀ x : Points 0, T.continuation v0 (Hierarchy.complexShift r (fun _ => 0) x) (Hierarchy.spatialPoints x) *
        Hierarchy.tensorTest (fun _ => 0) x = T.correlation (some T.selected) v0 0 := fun x => by
      rw [← h3, Subsingleton.elim (Hierarchy.complexShift r (fun _ => 0) x) (Hierarchy.imaginaryTimes 0),
        Subsingleton.elim (Hierarchy.spatialPoints x) (Hierarchy.spatialPoints 0)]
      unfold Hierarchy.tensorTest
      rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    simp only [h6]
    rw [integral_const, pts0, one_smul]
  simp only [h5] at h4
  rw [h1, tendsto_nhds_unique tendsto_const_nhds h4]
  exact vac_one T.theory hU.wightman

/-- A field whose one-point function vanishes has mean zero. -/
lemma mean_of_cone (hU : T.Reconstructed) (hgr : ∀ n (v : Fin n → T.Tag), Gr (T.continuation v)) {a : T.Tag}
    (h : ∀ y, cone T a y = 0) (f : YangMills.TestFunction) :
    inner ℂ T.theory.fields.vacuum.1 (T.theory.fields.field (lb T a) f T.theory.fields.vacuum).1 = 0 := by
  obtain ⟨G, hG⟩ := exT hU
  have h1 : ∀ (t : ℝ) X, one G (lb T a) (t * Complex.I) X = 0 := fun t X => by
    let y := (tx 1).symm (fun _ => t, fun _ => X) 0
    have h2 := cone_G hU hgr hG a y
    have h3 : time y = t := tx_t _ 0
    have h4 : spatial y = X := tx_s _ 0
    rw [h, h3, h4] at h2
    exact h2.symm
  have h2 : ∀ z X, one G (lb T a) z X = 0 := fun z X => by
    let F : ℂ → ℂ := fun w => one G (lb T a) (w * Complex.I) X
    have hF : Differentiable ℂ F := by
      rw [← differentiableOn_univ]
      refine (hG.1 1 (fun _ => lb T a) fun _ => X).comp (f := fun w : ℂ => fun _ : Fin 1 => w * Complex.I) ?_ fun w _ => ?_
      · exact (differentiable_pi.2 fun _ => by fun_prop).differentiableOn
      · exact Subsingleton.strictMono _
    have hA : AnalyticOnNhd ℂ F univ := fun w _ => hF.analyticAt w
    have hfr : ∃ᶠ w in 𝓝[≠] (0 : ℂ), F w = 0 := by
      have h3 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have := (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
          rwa [Complex.ofReal_zero] at this
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact Complex.ofReal_ne_zero.2 ht
      exact h3.frequently (Eventually.of_forall fun t => h1 t X).frequently
    have h4 := hA.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ 0) hfr (mem_univ (z * -Complex.I))
    have h5 : z * -Complex.I * Complex.I = z := by rw [mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, mul_one]
    change one G (lb T a) (z * -Complex.I * Complex.I) X = 0 at h4
    rwa [h5] at h4
  have h3 := hG.2.2.2 1 (fun _ => lb T a) (fun _ => 0) (Subsingleton.strictMono _) fun _ => f
  have h4 : ∀ (z : Fin 1 → ℂ) (X : Fin 1 → Space), G 1 (fun _ => lb T a) z X = 0 := fun z X => by
    have e1 : z = fun _ => z 0 := funext fun i => by rw [Subsingleton.elim i 0]
    have e2 : X = fun _ => X 0 := funext fun i => by rw [Subsingleton.elim i 0]
    rw [e1, e2]; exact h2 _ _
  simp only [h4, zero_mul, integral_zero] at h3
  exact (tendsto_nhds_unique tendsto_const_nhds h3).symm

lemma cons_sp {n : ℕ} {x : Points n} (hx : x ∈ WilsonFamily.separated n) {y : Spacetime} (hy : ∀ i, y ≠ x i) :
    ((fun i => time ((Fin.cons (α := fun _ => Spacetime) y x.ofLp : Fin (n + 1) → Spacetime) i),
      fun i => spatial ((Fin.cons (α := fun _ => Spacetime) y x.ofLp : Fin (n + 1) → Spacetime) i)) :
      (Fin (n + 1) → ℝ) × (Fin (n + 1) → Space)) ∈ Sp (n + 1) := by
  intro i j h1 h2
  have h3 : (Fin.cons (α := fun _ => Spacetime) y x.ofLp : Fin (n + 1) → Spacetime) i =
      (Fin.cons (α := fun _ => Spacetime) y x.ofLp : Fin (n + 1) → Spacetime) j := st_ext h1 h2
  have h4 : Function.Injective (Fin.cons (α := fun _ => Spacetime) y x.ofLp : Fin (n + 1) → Spacetime) :=
    Fin.cons_injective_iff.2 ⟨by rintro ⟨i, hi⟩; exact hy i hi.symm, (sep_iff x).1 hx⟩
  exact h4 h3

/-- Subtracting a multiple of the unit from the first field. -/
lemma corr_sub (hU : T.Reconstructed) (hgr : ∀ n (v : Fin n → T.Tag), Gr (T.continuation v)) {e : T.Field 4}
    (he : ∀ f, T.theory.fields.field (T.toLabel 4 e) f = (∫ x, f x) • LinearMap.id) (s : T.Field 4) (m : ℂ) {n : ℕ}
    (f : Fin n → T.Tag) {x : Points n} (hx : x ∈ WilsonFamily.separated n) {y : Spacetime} (hy : ∀ i, y ≠ x i) :
    T.correlation (some T.selected) (Fin.cons (α := fun _ => T.Tag) ⟨4, s - m • e⟩ f) (WithLp.toLp 2 (Fin.cons (α := fun _ => Spacetime) y x.ofLp)) =
      T.correlation (some T.selected) (Fin.cons (α := fun _ => T.Tag) ⟨4, s⟩ f) (WithLp.toLp 2 (Fin.cons (α := fun _ => Spacetime) y x.ofLp)) -
        m * T.correlation (some T.selected) f x := by
  obtain ⟨G, hG⟩ := exT hU
  have hp := cons_sp hx hy
  rw [cr_of, cr_of, cr_lin hU hgr hG (a1 := ⟨4, s⟩) (a2 := ⟨4, e⟩) (c := -m) (by
    change T.toLabel 4 (s - m • e) = T.toLabel 4 s + (-m) • T.toLabel 4 e
    rw [map_sub, map_smul, neg_smul, sub_eq_add_neg]) f hp, cr_unit hU hgr hG he f hp]
  have h1 : T.correlation (some T.selected) f x = Cr T f (fun i => time (x i), fun i => spatial (x i)) := cr_of f x.ofLp
  rw [h1, neg_mul, ← sub_eq_add_neg]
  rfl

lemma window_int {n : ℕ} {x : Points (n + 1)} {χ : Spacetime → ℝ} (h : TranslationWindow x χ) (a : Axis) :
    Integrable (fun y => ((Maxwell.partialD a χ y : ℝ) : ℂ)) ∧ ∫ y, ((Maxwell.partialD a χ y : ℝ) : ℂ) = 0 := by
  have h1 : Integrable fun y => Maxwell.partialD a χ y :=
    ((h.1.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport (h.2.1.fderiv_apply (𝕜 := ℝ) _)
  refine ⟨h1.ofReal, ?_⟩
  rw [integral_complex_ofReal]
  have h2 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ) (μ := (volume : Measure Spacetime)) (f := fun _ => (1 : ℝ)) (g := χ)
    (v := EuclideanSpace.single a 1) (by simp) (by simpa [Maxwell.partialD] using h1) (by simpa using h.1.continuous.integrable_of_hasCompactSupport h.2.1)
    (fun _ _ => differentiableAt_const _) (fun y _ => (h.1.differentiable (by simp)) y)
  have h3 : ∫ y, Maxwell.partialD a χ y = 0 := by simpa [Maxwell.partialD] using h2
  rw [h3, Complex.ofReal_zero]

lemma window_off {n : ℕ} {x : Points (n + 1)} {χ : Spacetime → ℝ} (h : TranslationWindow x χ) (a : Axis) {y : Spacetime}
    (hy : ∃ i, y = x i) : Maxwell.partialD a χ y = 0 := by
  obtain ⟨i, rfl⟩ := hy
  unfold Maxwell.partialD
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [h.2.2.1.fderiv_eq, fderiv_const_apply]; rfl
  · rw [(notMem_tsupport_iff_eventuallyEq.1 (h.2.2.2 i)).fderiv_eq]
    exact congrArg (fun L : Spacetime →L[ℝ] ℝ => L _) (fderiv_const_apply (0 : ℝ))

/-- **The stress tensor can be chosen with mean zero.** -/
theorem mean_zero (hU : T.Reconstructed) (hgr : ∀ n (v : Fin n → T.Tag), Gr (T.continuation v))
    {s : Axis → Axis → T.Field 4} {e : T.Field 4}
    (he : ∀ f, T.theory.fields.field (T.toLabel 4 e) f = (∫ x, f x) • LinearMap.id)
    (hw : ∀ (n : ℕ) (f : Fin (n + 1) → T.Tag) (x : Points (n + 1)), x ∈ WilsonFamily.separated (n + 1) →
      ∀ χ : Spacetime → ℝ, TranslationWindow x χ → ∀ b : Axis,
        (∀ a, Integrable fun y => ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T (some T.selected) s f x a b y) ∧
        -(∑ a, ∫ y, ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T (some T.selected) s f x a b y) =
          fderiv ℝ (T.correlation (some T.selected) f) x (PiLp.single 2 0 (EuclideanSpace.single b 1)))
    (hgap : ∃ k : ℕ, ∀ (v : T.Field 4) f, T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / (k + 1 : ℝ)}
      (T.theory.fields.field (T.toLabel 4 v) f T.theory.fields.vacuum).1 = 0) :
    ∃ s' : Axis → Axis → T.Field 4,
      (∀ a b f, inner ℂ T.theory.fields.vacuum.1 (T.theory.fields.field (T.toLabel 4 (s' a b)) f T.theory.fields.vacuum).1 = 0) ∧
      ∀ (n : ℕ) (f : Fin (n + 1) → T.Tag) (x : Points (n + 1)), x ∈ WilsonFamily.separated (n + 1) →
      ∀ χ : Spacetime → ℝ, TranslationWindow x χ → ∀ b : Axis,
        -(∑ a, ∫ y, ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T (some T.selected) s' f x a b y) =
          fderiv ℝ (T.correlation (some T.selected) f) x (PiLp.single 2 0 (EuclideanSpace.single b 1)) := by
  let m : Axis → Axis → ℂ := fun a b => cone T ⟨4, s a b⟩ 0
  refine ⟨fun a b => s a b - m a b • e, fun a b f => mean_of_cone hU hgr (a := ⟨4, s a b - m a b • e⟩) (fun y => ?_) f, fun n f x hx χ hχ b => ?_⟩
  · obtain ⟨G, hG⟩ := exT hU
    have hc : ∀ a : T.Tag, cone T a y = Cr T (Fin.cons (α := fun _ => T.Tag) a (Fin.elim0 : Fin 0 → T.Tag)) (fun _ => time y, fun _ => spatial y) := fun a => by
      rw [cone_cr]
      congr 1
      funext i; rw [Subsingleton.elim i 0]; rfl
    rw [hc, cr_lin hU hgr hG (a1 := ⟨4, s a b⟩) (a2 := ⟨4, e⟩) (c := -m a b) (by
      change T.toLabel 4 (s a b - m a b • e) = T.toLabel 4 (s a b) + (-m a b) • T.toLabel 4 e
      rw [map_sub, map_smul, neg_smul, sub_eq_add_neg]) _ (sp_one _), ← hc, ← hc, unit_one hU hgr he,
      means_const hU hgr he hw hgap ⟨4, s a b⟩ y 0]
    simp only [m]; ring
  · obtain ⟨h1, h2⟩ := hw n f x hx χ hχ b
    rw [← h2]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    obtain ⟨h3, h4⟩ := window_int hχ a
    have h5 : ∀ y, ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T (some T.selected) (fun a b => s a b - m a b • e) f x a b y =
        ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T (some T.selected) s f x a b y -
          ((Maxwell.partialD a χ y : ℝ) : ℂ) * (m a b * T.correlation (some T.selected) f x) := fun y => by
      by_cases hy : ∃ i, y = x i
      · rw [window_off hχ a hy, Complex.ofReal_zero, zero_mul, zero_mul, zero_mul, sub_zero]
      · rw [← mul_sub]
        exact congrArg _ (corr_sub hU hgr he (s a b) (m a b) f hx fun i h => hy ⟨i, h⟩)
    simp only [h5]
    rw [integral_sub (h1 a) (h3.mul_const _), integral_mul_const, h4, zero_mul, sub_zero]

end Zero

end OMA.YMMeanZero

end

end

section

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Metric SchwartzMap ContDiff
open scoped Topology ContDiff InnerProductSpace

noncomputable section

namespace OMA.YMLocalBound

section Radial

/-- **Radial limits determine a holomorphic function.** A function holomorphic in the upper half plane, whose limit
along every vertical line at the real axis is zero, vanishes. No bound is assumed; Baire's theorem gives one. -/
theorem radial_zero {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q {w | 0 < w.im})
    (h : ∀ s : ℝ, Tendsto (fun r : ℝ => q (s + r * Complex.I)) (𝓝[>] 0) (𝓝 0)) {w : ℂ} (hw : 0 < w.im) : q w = 0 := by
  have hUo : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hline : ∀ r : ℝ, 0 < r → Continuous fun s : ℝ => q (s + r * Complex.I) := fun r hr => by
    rw [← continuousOn_univ]
    exact hq.continuousOn.comp (f := fun s : ℝ => (s : ℂ) + r * Complex.I) (by fun_prop) fun s _ => by
      change 0 < ((s : ℂ) + r * Complex.I).im
      simpa using hr
  let E : ℕ → Set ℝ := fun k => {s | ∀ r ∈ Ioc (0 : ℝ) (1 / ((k : ℝ) + 1)), ‖q (s + r * Complex.I)‖ ≤ 1}
  have hEc : ∀ k, IsClosed (E k) := fun k => by
    have e : E k = ⋂ r ∈ Ioc (0 : ℝ) (1 / ((k : ℝ) + 1)), {s : ℝ | ‖q (s + r * Complex.I)‖ ≤ 1} := by
      ext s; simp [E]
    rw [e]
    exact isClosed_biInter fun r hr => isClosed_le (hline r hr.1).norm continuous_const
  have hEu : ⋃ k, E k = univ := eq_univ_of_forall fun s => by
    have h1 : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ‖q (s + r * Complex.I)‖ ≤ 1 := by
      have h3 := (tendsto_zero_iff_norm_tendsto_zero.1 (h s)).eventually (Iio_mem_nhds (zero_lt_one' ℝ))
      filter_upwards [h3] with r hr
      exact le_of_lt (show ‖q (s + r * Complex.I)‖ < 1 from hr)
    obtain ⟨ε, hε, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε from hε)
    exact mem_iUnion.2 ⟨k, fun r hr => h2 ⟨hr.1, hr.2.trans_lt hk⟩⟩
  obtain ⟨k, s0, hs0⟩ := nonempty_interior_of_iUnion_of_closed hEc hEu
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 isOpen_interior s0 hs0
  have hB : ∀ s : ℝ, |s - s0| < η → ∀ r ∈ Ioc (0 : ℝ) (1 / ((k : ℝ) + 1)), ‖q (s + r * Complex.I)‖ ≤ 1 := fun s hs =>
    interior_subset (hball (by rw [mem_ball, Real.dist_eq]; exact hs))
  let b : ℝ := 1 / ((k : ℝ) + 1)
  have hb : 0 < b := by positivity
  let a : ℝ := η / 4
  have ha : 0 < a := by positivity
  let δ : ℝ := min (b / 4) (min 1 (a ^ 2 / 16))
  have hδ : 0 < δ := by positivity
  have hδb : 2 * δ < b := by
    have : δ ≤ b / 4 := min_le_left _ _
    linarith
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδa : δ ≤ a ^ 2 / 16 := (min_le_right _ _).trans (min_le_right _ _)
  have hreg : ∀ w : ℂ, 0 ≤ w.im → ‖w + Complex.I‖ ≤ 1 + 2 * δ → |w.re| < a ∧ w.im < b := fun w h0 h1 => by
    have h2 : ‖w + Complex.I‖ ^ 2 ≤ (1 + 2 * δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h2
    simp only [Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, add_zero] at h2
    constructor
    · refine abs_lt_of_sq_lt_sq ?_ ha.le
      nlinarith [sq_nonneg w.im, sq_pos_of_pos ha]
    · nlinarith [sq_nonneg w.re, sq_nonneg (w.im + 1)]
  have key : ∀ s1 : ℝ, |s1 - s0| < a → ∀ c ∈ Ioc (0 : ℝ) a, ∫ x in (0 : ℝ)..c, q ((s1 + x : ℝ) + δ * Complex.I) = 0 := fun s1 hs1 c hc => by
    let φ : ℝ → ℝ := fun x => max 0 (min x c)
    have hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ c := fun x => ⟨le_max_left _ _, max_le hc.1.le (min_le_right _ _)⟩
    have hφc : Continuous φ := by fun_prop
    have hφe : ∀ x ∈ Ioc (0 : ℝ) c, φ x = x := fun x hx => by simp only [φ]; rw [min_eq_left hx.2, max_eq_right hx.1.le]
    let U : Set ℂ := {w | |w.re| < a ∧ 0 < w.im ∧ w.im < b}
    have hUo' : IsOpen U := (isOpen_lt (f := fun w : ℂ => |w.re|) (Complex.continuous_re.abs) continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const))
    let g : ℂ → ℂ := fun w => ∫ x in Ioc (0 : ℝ) c, q (s1 + w + φ x)
    have hbig : ∀ w ∈ U, ∀ x, ‖q (s1 + w + φ x)‖ ≤ 1 := fun w hw x => by
      have e : (s1 : ℂ) + w + φ x = ((s1 + w.re + φ x : ℝ) : ℂ) + (w.im : ℂ) * Complex.I := by
        conv_lhs => rw [← Complex.re_add_im w]
        push_cast; ring
      rw [e]
      refine hB _ ?_ _ ⟨hw.2.1, hw.2.2.le⟩
      have h1 := abs_lt.1 hs1
      have h2 := abs_lt.1 hw.1
      have h3 := hφ x
      have h4 := hc.2
      have h5 : η = 4 * a := by simp only [a]; ring
      rw [abs_lt]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
    have hin : ∀ w : ℂ, 0 < w.im → ∀ x, (s1 : ℂ) + w + φ x ∈ {w : ℂ | 0 < w.im} := fun w hw x => by
      change 0 < ((s1 : ℂ) + w + φ x).im
      simpa using hw
    have hg : DifferentiableOn ℂ g U := by
      let U1 : Set (Fin 1 → ℂ) := {z | z 0 ∈ U}
      have hU1 : IsOpen U1 := hUo'.preimage (continuous_apply 0)
      have h1 : DifferentiableOn ℂ (fun z : Fin 1 → ℂ => ∫ x in Ioc (0 : ℝ) c, q (s1 + z 0 + φ x)) U1 := by
        refine OMA.YMMeanZero.int_hol hU1 (fun x => ?_) (fun z hz => ?_) fun z0 hz0 => ?_
        · exact hq.comp (f := fun z : Fin 1 → ℂ => (s1 : ℂ) + z 0 + φ x) (Differentiable.differentiableOn (by fun_prop))
            fun z hz => hin _ hz.2.1 x
        · refine Continuous.aestronglyMeasurable ?_
          rw [← continuousOn_univ]
          exact hq.continuousOn.comp (f := fun x : ℝ => (s1 : ℂ) + z 0 + φ x) (by fun_prop) fun x _ => hin _ hz.2.1 x
        · obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU1 z0 hz0
          exact ⟨r, hr, fun _ => 1, integrable_const _, fun z hz x => hbig _ (hrU hz) x⟩
      exact h1.comp (f := fun w : ℂ => fun _ : Fin 1 => w) (Differentiable.differentiableOn (by fun_prop)) fun w hw => hw
    have hgI : ∀ w : ℂ, g w = ∫ x in (0 : ℝ)..c, q ((s1 + w.re + x : ℝ) + w.im * Complex.I) := fun w => by
      rw [intervalIntegral.integral_of_le hc.1.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      rw [hφe x hx]
      congr 1
      conv_lhs => rw [← Complex.re_add_im w]
      push_cast; ring
    have h0 : ∀ w : ℂ, w.im = 0 → ‖w + Complex.I‖ ≤ 1 + 2 * δ → Tendsto g (𝓝[{w | 0 < w.im}] w) (𝓝 0) := fun w hw0 hw1 => by
      have hwa := (hreg w hw0.ge hw1).1
      let ψ : ℝ → ℂ := fun r => ∫ x in (0 : ℝ)..c, q ((s1 + w.re + x : ℝ) + r * Complex.I)
      have hψ : Tendsto ψ (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto ψ (𝓝[>] 0) (𝓝 (∫ x in (0 : ℝ)..c, (0 : ℂ))) := by
          refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_ intervalIntegrable_const ?_
          · filter_upwards [self_mem_nhdsWithin] with r hr
            exact ((hline r hr).comp (by fun_prop : Continuous fun x : ℝ => s1 + w.re + x)).aestronglyMeasurable
          · filter_upwards [Ioc_mem_nhdsGT hb] with r hr
            refine Eventually.of_forall fun x hx => hB _ ?_ r hr
            rw [uIoc_of_le hc.1.le] at hx
            have h1 := abs_lt.1 hs1
            have h2 := abs_lt.1 hwa
            have h5 : η = 4 * a := by simp only [a]; ring
            rw [abs_lt]
            constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hx.1, hx.2, hc.2]
          · exact Eventually.of_forall fun x _ => h _
        simpa using h1
      have him : Tendsto (fun v : ℂ => v.im) (𝓝[{w | 0 < w.im}] w) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, self_mem_nhdsWithin⟩
        have := Complex.continuous_im.tendsto w
        rw [hw0] at this
        exact this.mono_left nhdsWithin_le_nhds
      have hre : Tendsto (fun v : ℂ => 2 * |v.re - w.re|) (𝓝[{w | 0 < w.im}] w) (𝓝 0) := by
        have : Continuous fun v : ℂ => 2 * |v.re - w.re| := by fun_prop
        have h1 := this.tendsto w
        simp only [sub_self, abs_zero, mul_zero] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      have hsum := (hψ.comp him).norm.add hre
      rw [norm_zero, add_zero] at hsum
      refine squeeze_zero_norm' ?_ hsum
      have hnear : ∀ᶠ v in 𝓝[{w : ℂ | 0 < w.im}] w, |v.re| < a ∧ v.im < b := by
        refine nhdsWithin_le_nhds (IsOpen.mem_nhds ?_ ⟨hwa, by rw [hw0]; exact hb⟩)
        exact (isOpen_lt (f := fun w : ℂ => |w.re|) (Complex.continuous_re.abs) continuous_const).inter (isOpen_lt Complex.continuous_im continuous_const)
      filter_upwards [hnear, self_mem_nhdsWithin] with v hv hv0
      have hv0' : 0 < v.im := hv0
      let p : ℝ → ℂ := fun x => q ((x : ℝ) + v.im * Complex.I)
      have hp : Continuous p := hline _ hv0'
      have e1 : g v = ∫ x in (s1 + v.re)..(s1 + v.re + c), p x := by
        rw [hgI, intervalIntegral.integral_comp_add_left (fun x => p x) (s1 + v.re), add_zero]
      have e2 : ψ v.im = ∫ x in (s1 + w.re)..(s1 + w.re + c), p x := by
        change (∫ x in (0 : ℝ)..c, p (s1 + w.re + x)) = _
        rw [intervalIntegral.integral_comp_add_left (fun x => p x) (s1 + w.re), add_zero]
      have hpi : ∀ x y : ℝ, IntervalIntegrable p volume x y := fun x y => hp.intervalIntegrable x y
      have e3 : g v = ψ v.im + ((∫ x in (s1 + v.re)..(s1 + w.re), p x) - ∫ x in (s1 + v.re + c)..(s1 + w.re + c), p x) := by
        rw [e1, e2, ← intervalIntegral.integral_interval_sub_interval_comm (hpi _ _) (hpi _ _) (hpi _ _)]
        ring
      have hpb : ∀ x : ℝ, |x - s0| < η → ‖p x‖ ≤ 1 := fun x hx => hB x hx _ ⟨hv0', hv.2.le⟩
      have h1 := abs_lt.1 hs1
      have h2 := abs_lt.1 hwa
      have h3 := abs_lt.1 hv.1
      have h5 : η = 4 * a := by simp only [a]; ring
      have b1 : ‖∫ x in (s1 + v.re)..(s1 + w.re), p x‖ ≤ |v.re - w.re| := by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun x hx => hpb x ?_).trans (le_of_eq ?_)
        · rw [Set.mem_uIoc] at hx
          rw [abs_lt]
          rcases hx with hx | hx <;> constructor <;> linarith [hx.1, hx.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
        · rw [one_mul, abs_sub_comm]; congr 1; ring
      have b2 : ‖∫ x in (s1 + v.re + c)..(s1 + w.re + c), p x‖ ≤ |v.re - w.re| := by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun x hx => hpb x ?_).trans (le_of_eq ?_)
        · rw [Set.mem_uIoc] at hx
          rw [abs_lt]
          rcases hx with hx | hx <;> constructor <;> linarith [hx.1, hx.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, hc.1, hc.2]
        · rw [one_mul, abs_sub_comm]; congr 1; ring
      rw [e3]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sub_le _ _).trans ?_))
      linarith
    have h1 := OMA.YMMeanZero.zero_above (g := g) hδ (U := U) (fun w hw hn => ⟨(hreg w hw.le hn).1, hw, (hreg w hw.le hn).2⟩) hg hUo' h0
    rw [hgI] at h1
    simpa using h1
  have hz : ∀ s1 : ℝ, |s1 - s0| < a → q (((s1 + a / 2 : ℝ) : ℂ) + δ * Complex.I) = 0 := fun s1 hs1 => by
    have hp : Continuous fun x : ℝ => q ((s1 + x : ℝ) + δ * Complex.I) := (hline δ hδ).comp (by fun_prop : Continuous fun x : ℝ => s1 + x)
    have h1 := hp.deriv_integral (fun x : ℝ => q ((s1 + x : ℝ) + δ * Complex.I)) 0 (a / 2)
    rw [← h1]
    have h2 : (fun u => ∫ x in (0 : ℝ)..u, q ((s1 + x : ℝ) + δ * Complex.I)) =ᶠ[𝓝 (a / 2)] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds (half_pos ha) (half_lt_self ha)] with u hu
      exact key s1 hs1 u ⟨hu.1, hu.2.le⟩
    rw [h2.deriv_eq, deriv_const]
  let z0 : ℂ := ((s0 + a / 2 : ℝ) : ℂ) + δ * Complex.I
  have hz0 : z0 ∈ {w : ℂ | 0 < w.im} := by
    change 0 < z0.im
    simpa [z0] using hδ
  have hf : ∃ᶠ w in 𝓝[≠] z0, q w = 0 := by
    have hv : Tendsto (fun s : ℝ => z0 + s) (𝓝[>] 0) (𝓝[≠] z0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun s : ℝ => z0 + s := by fun_prop
        have h1 := this.tendsto 0
        simp only [Complex.ofReal_zero, add_zero] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        have : (0 : ℝ) < s := hs
        simp [this.ne']
    refine hv.frequently (Eventually.frequently ?_)
    filter_upwards [Ioo_mem_nhdsGT ha] with s hs
    have h1 := hz (s0 + s) (by rw [add_sub_cancel_left, abs_of_pos hs.1]; exact hs.2)
    rw [← h1]
    congr 1
    simp only [z0]; push_cast; ring
  have hconv : IsPreconnected {w : ℂ | 0 < w.im} := (convex_halfSpace_im_gt 0).isPreconnected
  exact (hq.analyticOnNhd hUo).eqOn_zero_of_preconnected_of_frequently_eq_zero hconv hz0 hf hw

end Radial

end OMA.YMLocalBound

end

end

section

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Metric SchwartzMap ContDiff
open scoped Topology ContDiff InnerProductSpace

noncomputable section

namespace OMA.YMLocalBound
open OMA.YMMeanZero

section Mean
variable {n : ℕ}

/-- The mean value property over balls. -/
lemma mean_ball {f : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)} (hf : DifferentiableOn ℂ f U) {z0 : Fin n → ℂ} {r : ℝ}
    (hr : 0 < r) (hU : closedBall z0 r ⊆ U) (hUo : IsOpen U) :
    ∫ z in ball z0 r, f z = (volume.real (ball (0 : Fin n → ℂ) r) : ℂ) * f z0 := by
  have hin : ∀ w : ℂ, ‖w‖ ≤ 1 → ∀ ζ ∈ closedBall (0 : Fin n → ℂ) r, z0 + w • ζ ∈ closedBall z0 r := fun w hw ζ hζ => by
    rw [mem_closedBall_zero_iff] at hζ
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
    nlinarith [norm_nonneg ζ, norm_nonneg w]
  have e0 : ∫ z in ball z0 r, f z = ∫ ζ in ball (0 : Fin n → ℂ) r, f (z0 + ζ) := by
    have h1 := (measurePreserving_add_left (volume : Measure (Fin n → ℂ)) z0).setIntegral_preimage_emb (measurableEmbedding_addLeft z0) f (ball z0 r)
    have e : (fun x => z0 + x) ⁻¹' ball z0 r = ball (0 : Fin n → ℂ) r := by
      ext x; simp [mem_ball, dist_eq_norm]
    rw [e] at h1
    exact h1.symm
  let c : ℝ → ℂ := fun θ => Complex.exp (θ * Complex.I)
  have hc : ∀ θ, ‖c θ‖ = 1 := fun θ => Complex.norm_exp_ofReal_mul_I θ
  have hc0 : ∀ θ, c θ ≠ 0 := fun θ => Complex.exp_ne_zero _
  have e1 : ∀ θ : ℝ, ∫ ζ in ball (0 : Fin n → ℂ) r, f (z0 + c θ • ζ) = ∫ ζ in ball (0 : Fin n → ℂ) r, f (z0 + ζ) := fun θ => by
    have h1 : MeasurePreserving (fun ζ : Fin n → ℂ => c θ • ζ) := by
      have h2 : ∀ _ : Fin n, MeasurePreserving (fun w : ℂ => c θ * w) := fun _ => by
        have h3 := (rotation (Circle.exp θ)).measurePreserving
        have h4 : (rotation (Circle.exp θ) : ℂ → ℂ) = fun w : ℂ => c θ * w := funext fun w => by
          rw [rotation_apply, Circle.coe_exp]
        rwa [h4] at h3
      exact volume_preserving_pi h2
    have h2 := h1.setIntegral_preimage_emb (Homeomorph.smulOfNeZero (c θ) (hc0 θ)).measurableEmbedding (fun ζ => f (z0 + ζ)) (ball 0 r)
    have e : (fun ζ : Fin n → ℂ => c θ • ζ) ⁻¹' ball (0 : Fin n → ℂ) r = ball (0 : Fin n → ℂ) r := by
      ext x; simp only [mem_preimage, mem_ball_zero_iff, norm_smul, hc, one_mul]
    rw [e] at h2
    exact h2
  have e2 : ∀ ζ ∈ ball (0 : Fin n → ℂ) r, ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), f (z0 + c θ • ζ) = (2 * Real.pi : ℝ) * f z0 := fun ζ hζ => by
    have hd : DiffContOnCl ℂ (fun w : ℂ => f (z0 + w • ζ)) (ball 0 |1|) := by
      refine DifferentiableOn.diffContOnCl fun w hw => ?_
      have hw' : ‖w‖ ≤ 1 := by
        have := closure_ball_subset_closedBall hw
        simpa using this
      have h1 : DifferentiableAt ℂ f (z0 + w • ζ) := hf.differentiableAt (hUo.mem_nhds (hU (hin w hw' ζ (ball_subset_closedBall hζ))))
      exact (h1.comp w (f := fun w : ℂ => z0 + w • ζ) (by fun_prop)).differentiableWithinAt
    have h1 := hd.circleAverage
    rw [Real.circleAverage_def, zero_smul, add_zero] at h1
    have h2 : ∀ θ : ℝ, circleMap 0 1 θ = c θ := fun θ => by simp [circleMap, c]
    simp only [h2] at h1
    rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le, ← h1, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ Real.two_pi_pos.ne', Complex.ofReal_one, one_mul]
  have hint : Integrable (Function.uncurry fun (θ : ℝ) (ζ : Fin n → ℂ) => f (z0 + c θ • ζ))
      ((volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).prod (volume.restrict (ball (0 : Fin n → ℂ) r))) := by
    rw [Measure.prod_restrict]
    have h1 : IntegrableOn (Function.uncurry fun (θ : ℝ) (ζ : Fin n → ℂ) => f (z0 + c θ • ζ))
        (Icc (0 : ℝ) (2 * Real.pi) ×ˢ closedBall (0 : Fin n → ℂ) r) (volume.prod volume) := by
      refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall _ _)) ?_
      refine (hf.continuousOn.mono hU).comp (f := fun p : ℝ × (Fin n → ℂ) => z0 + c p.1 • p.2) ?_ fun p hp => hin _ (hc _).le _ hp.2
      exact Continuous.continuousOn (by simp only [c]; fun_prop)
    exact h1.mono_set (Set.prod_mono Ioc_subset_Icc_self ball_subset_closedBall)
  have h1 := integral_integral_swap hint
  simp only [e1] at h1
  rw [setIntegral_congr_fun measurableSet_ball e2, setIntegral_const, setIntegral_const] at h1
  rw [e0]
  have h2 : volume.real (Ioc (0 : ℝ) (2 * Real.pi)) = 2 * Real.pi := by
    rw [Real.volume_real_Ioc_of_le Real.two_pi_pos.le, sub_zero]
  rw [h2, Complex.real_smul, Complex.real_smul] at h1
  have h3 : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.two_pi_pos.ne'
  refine mul_left_cancel₀ h3 (h1.trans ?_)
  ring

/-- A function continuous in one variable and measurable in the other is measurable. -/
lemma cara {ι Ω : Type*} [TopologicalSpace ι] [TopologicalSpace.MetrizableSpace ι] [SecondCountableTopology ι] [Nonempty ι]
    [MeasurableSpace ι] [OpensMeasurableSpace ι] [MeasurableSpace Ω] {ν : Measure ι} {μ : Measure Ω} [SFinite μ] [SFinite ν]
    {u : ι → Ω → ℂ} (h1 : ∀ x, Continuous fun i => u i x) (h2 : ∀ i, AEStronglyMeasurable (u i) μ) :
    AEStronglyMeasurable (fun p : ι × Ω => u p.1 p.2) (ν.prod μ) := by
  let d := TopologicalSpace.denseSeq ι
  have h3 : ∀ᵐ x ∂μ, ∀ k : ℕ, u (d k) x = (h2 (d k)).mk _ x := ae_all_iff.2 fun k => (h2 (d k)).ae_eq_mk
  let N : Set Ω := toMeasurable μ {x | ¬ ∀ k : ℕ, u (d k) x = (h2 (d k)).mk _ x}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : μ N = 0 := (measure_toMeasurable _).trans h3
  have hNs : ∀ x, x ∉ N → ∀ k, u (d k) x = (h2 (d k)).mk _ x := fun x hx => by
    by_contra h; exact hx (subset_toMeasurable _ _ h)
  let v : ι → Ω → ℂ := fun i => Nᶜ.indicator (u i)
  have hv1 : ∀ x, Continuous fun i => v i x := fun x => by
    by_cases hx : x ∈ N
    · have : (fun i => v i x) = fun _ => 0 := funext fun i => Set.indicator_of_notMem (by simpa using hx) _
      rw [this]; exact continuous_const
    · have : (fun i => v i x) = fun i => u i x := funext fun i => Set.indicator_of_mem (by exact hx) _
      rw [this]; exact h1 x
  have hvd : ∀ k, StronglyMeasurable (v (d k)) := fun k => by
    have : v (d k) = Nᶜ.indicator ((h2 (d k)).mk _) := by
      refine Set.indicator_congr fun x hx => hNs x hx k
    rw [this]
    exact (h2 (d k)).stronglyMeasurable_mk.indicator hN.compl
  have hv2 : ∀ i, StronglyMeasurable (v i) := fun i => by
    obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.1 ((TopologicalSpace.denseRange_denseSeq ι) i)
    choose k hk using hs
    refine stronglyMeasurable_of_tendsto atTop (f := fun j => v (d (k j))) (fun j => hvd _) ?_
    refine tendsto_pi_nhds.2 fun x => ?_
    have e : ∀ j, d (k j) = s j := hk
    simp only [e]
    exact ((hv1 x).tendsto i).comp hlim
  refine ⟨_, stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hv1 hv2, ?_⟩
  have h4 : ∀ᵐ x ∂μ, x ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := ν) (ν := μ)).ae h4] with p hp
  exact (Set.indicator_of_mem (show p.2 ∈ Nᶜ from hp) _).symm

end Mean

section Dom
variable {n : ℕ} {D : (Fin n → ℂ) → (Fin n → Space) → ℂ}

/-- A locally integrable family of holomorphic functions is dominated on compact sets. -/
lemma dom (ha : ∀ X, DifferentiableOn ℂ (fun z => D z X) (Hierarchy.orderedTube n))
    (hL : LocallyIntegrableOn (fun p : (Fin n → ℂ) × (Fin n → Space) => D p.1 p.2) (Hierarchy.orderedTube n ×ˢ univ))
    {K : Set (Fin n → ℂ)} (hK : IsCompact K) (hKt : K ⊆ Hierarchy.orderedTube n) (R : ℝ) :
    ∃ g : (Fin n → Space) → ℝ, (∀ X, 0 ≤ g X) ∧ IntegrableOn g (closedBall 0 R) ∧ ∀ z ∈ K, ∀ X, ‖D z X‖ ≤ g X := by
  obtain ⟨ε, hε, hεK⟩ := hK.exists_cthickening_subset_open (tubeO n) hKt
  have hK' : IsCompact (cthickening ε K) := hK.cthickening
  let V : ℝ := volume.real (ball (0 : Fin n → ℂ) ε)
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos _ _ hε).ne' measure_ball_lt_top.ne
  refine ⟨fun X => V⁻¹ * ∫ z in cthickening ε K, ‖D z X‖, fun X => mul_nonneg (inv_nonneg.2 hV.le) (integral_nonneg fun _ => norm_nonneg _), ?_, fun z hz X => ?_⟩
  · have h1 : IntegrableOn (fun p : (Fin n → ℂ) × (Fin n → Space) => D p.1 p.2) (cthickening ε K ×ˢ closedBall 0 R) (volume.prod volume) :=
      hL.integrableOn_compact_subset (Set.prod_mono hεK (subset_univ _)) (hK'.prod (isCompact_closedBall _ _))
    rw [IntegrableOn, ← Measure.prod_restrict] at h1
    exact h1.integral_norm_prod_right.const_mul _
  · have hb : closedBall z ε ⊆ cthickening ε K := closedBall_subset_cthickening hz ε
    have h1 := mean_ball (ha X) hε (hb.trans hεK) (tubeO n)
    have h2 := norm_integral_le_integral_norm (μ := volume.restrict (ball z ε)) (fun z => D z X)
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg] at h2
    have h3 : ∫ z in ball z ε, ‖D z X‖ ≤ ∫ z in cthickening ε K, ‖D z X‖ :=
      setIntegral_mono_set ((((ha X).continuousOn.mono hεK).integrableOn_compact hK').norm) (Eventually.of_forall fun _ => norm_nonneg _)
        (LE.le.eventuallyLE (ball_subset_closedBall.trans hb))
    change _ ≤ V⁻¹ * ∫ z in cthickening ε K, ‖D z X‖
    rw [inv_mul_eq_div, le_div_iff₀ hV, mul_comm]
    exact h2.trans h3

/-- Every section in the positions is measurable. -/
lemma sect (ha : ∀ X, DifferentiableOn ℂ (fun z => D z X) (Hierarchy.orderedTube n))
    (hL : LocallyIntegrableOn (fun p : (Fin n → ℂ) × (Fin n → Space) => D p.1 p.2) (Hierarchy.orderedTube n ×ˢ univ))
    {z : Fin n → ℂ} (hz : z ∈ Hierarchy.orderedTube n) (R : ℝ) : AEStronglyMeasurable (D z) (volume.restrict (closedBall 0 R)) := by
  obtain ⟨ε, hε, hεU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((tubeO n).mem_nhds hz)
  let V : ℝ := volume.real (ball (0 : Fin n → ℂ) ε)
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos _ _ hε).ne' measure_ball_lt_top.ne
  have h1 : IntegrableOn (fun p : (Fin n → ℂ) × (Fin n → Space) => D p.1 p.2) (ball z ε ×ˢ closedBall 0 R) (volume.prod volume) :=
    (hL.integrableOn_compact_subset (Set.prod_mono hεU (subset_univ _)) ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).mono_set
      (Set.prod_mono ball_subset_closedBall le_rfl)
  rw [IntegrableOn, ← Measure.prod_restrict] at h1
  have h2 := (h1.integral_prod_right.const_mul ((V : ℂ)⁻¹)).aestronglyMeasurable
  refine h2.congr (Eventually.of_forall fun X => ?_)
  dsimp only
  rw [mean_ball (ha X) hε hεU (tubeO n), ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hV.ne'), one_mul]

variable {P : (Fin n → Space) → ℂ}

lemma sectP (ha : ∀ X, DifferentiableOn ℂ (fun z => D z X) (Hierarchy.orderedTube n))
    (hL : LocallyIntegrableOn (fun p : (Fin n → ℂ) × (Fin n → Space) => D p.1 p.2) (Hierarchy.orderedTube n ×ˢ univ))
    (hP : Continuous P) (hPc : HasCompactSupport P) {z : Fin n → ℂ} (hz : z ∈ Hierarchy.orderedTube n) :
    AEStronglyMeasurable fun X => D z X * P X := by
  obtain ⟨R, hR⟩ := hPc.isBounded.subset_closedBall 0
  have h1 := (sect ha hL hz R).mul hP.aestronglyMeasurable
  have h2 := (aestronglyMeasurable_indicator_iff (measurableSet_closedBall (x := (0 : Fin n → Space)) (ε := R))).2 h1
  refine h2.congr (Eventually.of_forall fun X => ?_)
  by_cases hX : X ∈ closedBall (0 : Fin n → Space) R
  · exact Set.indicator_of_mem hX _
  · rw [Set.indicator_of_notMem hX]
    have : P X = 0 := by by_contra h; exact hX (hR (subset_tsupport _ h))
    dsimp only
    rw [this, mul_zero]

lemma domP (ha : ∀ X, DifferentiableOn ℂ (fun z => D z X) (Hierarchy.orderedTube n))
    (hL : LocallyIntegrableOn (fun p : (Fin n → ℂ) × (Fin n → Space) => D p.1 p.2) (Hierarchy.orderedTube n ×ˢ univ))
    (hP : Continuous P) (hPc : HasCompactSupport P)
    {K : Set (Fin n → ℂ)} (hK : IsCompact K) (hKt : K ⊆ Hierarchy.orderedTube n) :
    ∃ g : (Fin n → Space) → ℝ, (∀ X, 0 ≤ g X) ∧ Integrable g ∧ ∀ z ∈ K, ∀ X, ‖D z X * P X‖ ≤ g X := by
  obtain ⟨R, hR⟩ := hPc.isBounded.subset_closedBall 0
  obtain ⟨CP, hCP⟩ := hP.bounded_above_of_compact_support hPc
  obtain ⟨g, hg0, hg, hgb⟩ := dom ha hL hK hKt R
  refine ⟨fun X => g X * ‖P X‖, fun X => mul_nonneg (hg0 X) (norm_nonneg _), ?_, fun z hz X => ?_⟩
  · have h1 : IntegrableOn (fun X => g X * ‖P X‖) (closedBall 0 R) :=
      Integrable.mono' (hg.mul_const CP) (hg.aestronglyMeasurable.mul hP.norm.aestronglyMeasurable) (Eventually.of_forall fun X => by
        rw [Real.norm_of_nonneg (mul_nonneg (hg0 X) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_left (hCP X) (hg0 X))
    refine h1.integrable_of_forall_notMem_eq_zero fun X hX => ?_
    have : P X = 0 := by by_contra h; exact hX (hR (subset_tsupport _ h))
    rw [this, norm_zero, mul_zero]
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hgb z hz X) (norm_nonneg _)

/-- The integrals over real times and positions converge. -/
lemma slice (ha : ∀ X, DifferentiableOn ℂ (fun z => D z X) (Hierarchy.orderedTube n))
    (hL : LocallyIntegrableOn (fun p : (Fin n → ℂ) × (Fin n → Space) => D p.1 p.2) (Hierarchy.orderedTube n ×ˢ univ))
    (hP : Continuous P) (hPc : HasCompactSupport P) {A : (Fin n → ℝ) → ℂ} (hA : Continuous A) (hAc : HasCompactSupport A)
    {ζ : Fin n → ℂ} (hζ : ζ ∈ Hierarchy.orderedTube n) :
    Integrable fun p : (Fin n → ℝ) × (Fin n → Space) => D (fun i => (p.1 i : ℂ) + ζ i) p.2 * P p.2 * A p.1 := by
  have hm : ∀ t : Fin n → ℝ, (fun i => (t i : ℂ) + ζ i) ∈ Hierarchy.orderedTube n := fun t i j hij => by
    change ((t i : ℂ) + ζ i).im < ((t j : ℂ) + ζ j).im
    simpa using hζ hij
  have hc : Continuous fun t : Fin n → ℝ => (fun i => (t i : ℂ) + ζ i : Fin n → ℂ) := by fun_prop
  obtain ⟨g, hg0, hg, hgb⟩ := domP ha hL hP hPc (hAc.isCompact.image hc) (by rintro _ ⟨t, _, rfl⟩; exact hm t)
  have hmeas : AEStronglyMeasurable (fun p : (Fin n → ℝ) × (Fin n → Space) => D (fun i => (p.1 i : ℂ) + ζ i) p.2 * P p.2 * A p.1) (volume.prod volume) :=
    cara (u := fun (t : Fin n → ℝ) X => D (fun i => (t i : ℂ) + ζ i) X * P X * A t)
      (fun X => by
        refine Continuous.mul (Continuous.mul ?_ continuous_const) hA
        rw [← continuousOn_univ]
        exact (ha X).continuousOn.comp (f := fun t : Fin n → ℝ => (fun i => (t i : ℂ) + ζ i : Fin n → ℂ)) hc.continuousOn fun t _ => hm t)
      fun t => (sectP ha hL hP hPc (hm t)).mul_const _
  refine Integrable.mono' ((hA.integrable_of_hasCompactSupport hAc).norm.mul_prod hg) hmeas (Eventually.of_forall fun p => ?_)
  rw [norm_mul, mul_comm]
  by_cases h0 : A p.1 = 0
  · simp [h0]
  · exact mul_le_mul_of_nonneg_left (hgb _ ⟨p.1, subset_tsupport _ h0, rfl⟩ _) (norm_nonneg _)

/-- The same over the space of points, for any continuous test with compact support. -/
lemma slice_pt (ha : ∀ X, DifferentiableOn ℂ (fun z => D z X) (Hierarchy.orderedTube n))
    (hL : LocallyIntegrableOn (fun p : (Fin n → ℂ) × (Fin n → Space) => D p.1 p.2) (Hierarchy.orderedTube n ×ˢ univ))
    {ζ : Fin n → ℂ} (hζ : ζ ∈ Hierarchy.orderedTube n) {t : Points n → ℂ} (ht : Continuous t) (htc : HasCompactSupport t) :
    Integrable fun x : Points n => D (fun i => (time (x.ofLp i) : ℂ) + ζ i) (Hierarchy.spatialPoints x) * t x := by
  obtain ⟨R, hR⟩ := htc.isBounded.subset_closedBall 0
  let N : ℝ := ‖((tx n : Points n ≃L[ℝ] (Fin n → ℝ) × (Fin n → Space)) : Points n →L[ℝ] (Fin n → ℝ) × (Fin n → Space))‖
  let ba : ContDiffBump (0 : Fin n → ℝ) := ⟨N * |R| + 1, N * |R| + 2, by positivity, by linarith⟩
  let bp : ContDiffBump (0 : Fin n → Space) := ⟨N * |R| + 1, N * |R| + 2, by positivity, by linarith⟩
  have h1 := slice ha hL (P := fun X => ((bp X : ℝ) : ℂ)) (A := fun t => ((ba t : ℝ) : ℂ)) (Complex.continuous_ofReal.comp bp.continuous)
    (bp.hasCompactSupport.comp_left Complex.ofReal_zero) (Complex.continuous_ofReal.comp ba.continuous) (ba.hasCompactSupport.comp_left Complex.ofReal_zero) hζ
  have h2 : Integrable (fun x : Points n => D (fun i => ((tx n x).1 i : ℂ) + ζ i) (tx n x).2 * ((bp (tx n x).2 : ℝ) : ℂ) * ((ba (tx n x).1 : ℝ) : ℂ)) := by
    have h3 : (Measure.map (tx n).symm (volume : Measure ((Fin n → ℝ) × (Fin n → Space)))).IsAddHaarMeasure := by
      have q1 : (volume : Measure (Fin n → ℝ)).IsAddHaarMeasure := by rw [volume_pi]; infer_instance
      have q2 : (volume : Measure (Fin n → Space)).IsAddHaarMeasure := by rw [volume_pi]; infer_instance
      have q3 : (volume : Measure ((Fin n → ℝ) × (Fin n → Space))).IsAddHaarMeasure := by
        rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure _ _
      exact (tx n).symm.isAddHaarMeasure_map _
    have h4 : (volume : Measure (Points n)) = Measure.addHaarScalarFactor (volume : Measure (Points n)) (Measure.map (tx n).symm volume) •
        Measure.map (tx n).symm volume := Measure.isAddLeftInvariant_eq_smul _ _
    rw [h4]
    refine Integrable.smul_measure_nnreal ?_
    refine (MeasurableEmbedding.integrable_map_iff (f := (tx n).symm) ?_).2 ?_
    · exact (tx n).symm.toHomeomorph.isClosedEmbedding.measurableEmbedding
    refine h1.congr (Eventually.of_forall fun p => ?_)
    have e : tx n ((tx n).symm p) = p := (tx n).apply_symm_apply p
    simp only [Function.comp_def, e]
  obtain ⟨M, hM⟩ := ht.bounded_above_of_compact_support htc
  refine (h2.mul_bdd (c := M) ht.aestronglyMeasurable (Eventually.of_forall hM)).congr (Eventually.of_forall fun x => ?_)
  dsimp only
  by_cases h0 : t x = 0
  · rw [h0, mul_zero, mul_zero]
  have hx : ‖x‖ ≤ |R| := by
    have := hR (subset_tsupport _ h0)
    rw [mem_closedBall_zero_iff] at this
    exact this.trans (le_abs_self R)
  have hx2 : ‖tx n x‖ ≤ N * |R| :=
    (((tx n : Points n ≃L[ℝ] (Fin n → ℝ) × (Fin n → Space)) : Points n →L[ℝ] (Fin n → ℝ) × (Fin n → Space)).le_opNorm x).trans
      (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  have e1 : ba (tx n x).1 = 1 := ba.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff]
    exact ((norm_fst_le _).trans hx2).trans (by change _ ≤ N * |R| + 1; linarith))
  have e2 : bp (tx n x).2 = 1 := bp.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff]
    exact ((norm_snd_le _).trans hx2).trans (by change _ ≤ N * |R| + 1; linarith))
  rw [e1, e2, Complex.ofReal_one, mul_one, mul_one]
  rfl

end Dom

end OMA.YMLocalBound

end

end

section

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Metric SchwartzMap ContDiff
open scoped Topology ContDiff InnerProductSpace

noncomputable section

namespace OMA.YMLocalBound
open OMA.YMMeanZero

section UniqLI
variable {n : ℕ}

/-- **A locally integrable continuation is determined by its boundary values**, after smearing in the positions. -/
lemma uniq_smear {D : (Fin n → ℂ) → (Fin n → Space) → ℂ}
    (ha : ∀ X, DifferentiableOn ℂ (fun z => D z X) (Hierarchy.orderedTube n))
    (hL : LocallyIntegrableOn (fun p : (Fin n → ℂ) × (Fin n → Space) => D p.1 p.2) (Hierarchy.orderedTube n ×ˢ univ))
    (hb : ∀ height : Fin n → ℝ, StrictMono height → ∀ tests : Fin n → YangMills.TestFunction, (∀ i, HasCompactSupport (tests i : Spacetime → ℂ)) →
      Tendsto (fun r => ∫ x : Points n, D (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) *
        Hierarchy.tensorTest tests x) (𝓝[>] 0) (𝓝 0))
    {β : Fin n → Space → ℂ} (hβ : ∀ i, ContDiff ℝ ∞ (β i) ∧ HasCompactSupport (β i))
    {z : Fin n → ℂ} (hz : z ∈ Hierarchy.orderedTube n) : ∫ X, D z X * ∏ i, β i (X i) = 0 := by
  let P : (Fin n → Space) → ℂ := fun X => ∏ i, β i (X i)
  have hP : Continuous P := continuous_finsetProd _ fun i _ => (hβ i).1.continuous.comp (continuous_apply i)
  have hbd : ∀ i, ∃ R : ℝ, ∀ v, β i v ≠ 0 → ‖v‖ ≤ R := fun i => by
    obtain ⟨R, hR⟩ := (hβ i).2.isBounded.subset_closedBall 0
    exact ⟨R, fun v hv => by simpa using hR (subset_tsupport _ hv)⟩
  choose R hR using hbd
  let R0 := ∑ i, |R i|
  have hR0 : 0 ≤ R0 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hPs : ∀ X, P X ≠ 0 → ‖X‖ ≤ R0 := fun X hX => (pi_norm_le_iff_of_nonneg hR0).2 fun i =>
    ((hR i _ fun h0 => hX (Finset.prod_eq_zero (Finset.mem_univ i) h0)).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |R i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have hPc : HasCompactSupport P := HasCompactSupport.intro (isCompact_closedBall 0 R0) fun X hX => by
    by_contra h0; exact hX (by simpa using hPs X h0)
  have hPi : Integrable P := hP.integrable_of_hasCompactSupport hPc
  let b : (Fin n → ℂ) → ℂ := fun z => ∫ X, D z X * P X
  have hbd' : DifferentiableOn ℂ b (Hierarchy.orderedTube n) := by
    refine int_hol (tubeO n) (fun X => (ha X).mul_const _) (fun z hz => sectP ha hL hP hPc hz) fun z0 hz0 => ?_
    obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((tubeO n).mem_nhds hz0)
    obtain ⟨g, _, hg, hgb⟩ := domP ha hL hP hPc (isCompact_closedBall z0 r) hrU
    exact ⟨r, hr, g, hg, fun z hz X => hgb z (ball_subset_closedBall hz) X⟩
  obtain ⟨c, hcint⟩ := tx_int n
  let Q : Set ((Fin n → ℝ) → ℂ) := {f | ∃ α : Fin n → ℝ → ℂ, (∀ i, ContDiff ℝ ∞ (α i) ∧ HasCompactSupport (α i)) ∧ f = fun t => ∏ i, α i (t i)}
  have hQ : ∀ f ∈ Q, Tst f := by
    rintro f ⟨α, hα, rfl⟩
    refine ⟨contDiff_prod fun i _ => (hα i).1.comp (contDiff_apply ℝ ℝ i), ?_⟩
    have hbd : ∀ i, ∃ R : ℝ, ∀ v, α i v ≠ 0 → ‖v‖ ≤ R := fun i => by
      obtain ⟨R, hR⟩ := (hα i).2.isBounded.subset_closedBall 0
      exact ⟨R, fun v hv => by simpa using hR (subset_tsupport _ hv)⟩
    choose R' hR' using hbd
    refine HasCompactSupport.intro (isCompact_closedBall 0 (∑ i, |R' i|)) fun t ht => ?_
    by_contra h0
    refine ht ?_
    rw [mem_closedBall_zero_iff]
    exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 fun i =>
      ((hR' i _ fun h1 => h0 (Finset.prod_eq_zero (Finset.mem_univ i) h1)).trans (le_abs_self _)).trans
        (Finset.single_le_sum (f := fun i => |R' i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  let h : Fin n → ℝ := fun i => (z i).im
  have hh : StrictMono h := hz
  have hshift : ∀ ζ ∈ Hierarchy.orderedTube n, ∀ t : Fin n → ℝ, (fun i => (t i : ℂ) + ζ i) ∈ Hierarchy.orderedTube n := fun ζ hζ t i j hij => by
    change ((t i : ℂ) + ζ i).im < ((t j : ℂ) + ζ j).im
    simpa using hζ hij
  have hbc : ∀ ζ ∈ Hierarchy.orderedTube n, Continuous fun t : Fin n → ℝ => b (fun i => (t i : ℂ) + ζ i) := fun ζ hζ => by
    rw [← continuousOn_univ]
    exact hbd'.continuousOn.comp (f := fun t : Fin n → ℝ => (fun i => (t i : ℂ) + ζ i : Fin n → ℂ)) (Continuous.continuousOn (by fun_prop)) fun t _ => hshift ζ hζ t
  have hζ : ∀ w : ℂ, 0 < w.im → (fun i => w * (h i : ℂ)) ∈ Hierarchy.orderedTube n := fun w hw i j hij => by
    change (w * (h i : ℂ)).im < (w * (h j : ℂ)).im
    rw [Complex.im_mul_ofReal, Complex.im_mul_ofReal]
    exact mul_lt_mul_of_pos_left (hh hij) hw
  -- the limits along the direction of `z`
  have hlim : ∀ α : Fin n → ℝ → ℂ, (∀ i, ContDiff ℝ ∞ (α i) ∧ HasCompactSupport (α i)) →
      Tendsto (fun r : ℝ => ∫ t : Fin n → ℝ, b (fun i => (t i : ℂ) + (r * Complex.I) * (h i : ℂ)) * ∏ i, α i (t i)) (𝓝[>] 0) (𝓝 0) := fun α hα => by
    choose g hgc hg using fun i => tprod (hα i).1 (hα i).2 (hβ i).1 (hβ i).2
    have h1 := (hb h hh g hgc).const_smul c
    rw [smul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < ((r : ℂ) * Complex.I).im := by
      have : (0 : ℝ) < r := hr
      simpa using this
    have hαT := hQ _ ⟨α, hα, rfl⟩
    have hint := slice ha hL hP hPc hαT.sm.continuous hαT.cs (hζ _ hr')
    have e1 := hcint fun p => D (fun i => (p.1 i : ℂ) + (r * Complex.I) * (h i : ℂ)) p.2 * P p.2 * ∏ i, α i (p.1 i)
    rw [Measure.volume_eq_prod, integral_prod _ hint] at e1
    have e2 : ∀ x : Points n, D (Hierarchy.complexShift r h x) (Hierarchy.spatialPoints x) * Hierarchy.tensorTest g x =
        D (fun i => ((tx n x).1 i : ℂ) + (r * Complex.I) * (h i : ℂ)) (tx n x).2 * P (tx n x).2 * ∏ i, α i ((tx n x).1 i) := fun x => by
      have e3 : Hierarchy.tensorTest g x = P (tx n x).2 * ∏ i, α i ((tx n x).1 i) := by
        unfold Hierarchy.tensorTest
        simp only [hg, Finset.prod_mul_distrib]
        exact mul_comm _ _
      have e4 : Hierarchy.complexShift r h x = fun i => ((tx n x).1 i : ℂ) + (r * Complex.I) * (h i : ℂ) := funext fun i => by
        change (time (x.ofLp i) : ℂ) + ((r * h i : ℝ) : ℂ) * Complex.I = (time (x.ofLp i) : ℂ) + _
        push_cast; ring
      rw [e3, e4, mul_assoc]; rfl
    simp only [e2]
    rw [← e1]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [integral_mul_const]
  have key : ∀ α : Fin n → ℝ → ℂ, (∀ i, ContDiff ℝ ∞ (α i) ∧ HasCompactSupport (α i)) →
      ∫ t : Fin n → ℝ, b (fun i => (t i : ℂ) + Complex.I * (h i : ℂ)) * ∏ i, α i (t i) = 0 := fun α hα => by
    have hαT := hQ _ ⟨α, hα, rfl⟩
    let a : (Fin n → ℝ) → ℂ := fun t => ∏ i, α i (t i)
    have haC : Continuous a := hαT.sm.continuous
    have hac : HasCompactSupport a := hαT.cs
    have hB : DifferentiableOn ℂ (fun ζ : Fin n → ℂ => ∫ t : Fin n → ℝ, b (fun i => (t i : ℂ) + ζ i) * a t) (Hierarchy.orderedTube n) := by
      refine int_hol (tubeO n) (fun t => ?_) (fun ζ hζ => ((hbc ζ hζ).mul haC).aestronglyMeasurable) fun z0 hz0 => ?_
      · refine DifferentiableOn.mul_const ?_ _
        exact hbd'.comp (f := fun ζ : Fin n → ℂ => fun i => (t i : ℂ) + ζ i) (Differentiable.differentiableOn (by fun_prop)) fun ζ hζ => hshift ζ hζ t
      · obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((tubeO n).mem_nhds hz0)
        have hK : IsCompact ((fun p : (Fin n → ℝ) × (Fin n → ℂ) => (fun i => (p.1 i : ℂ) + p.2 i : Fin n → ℂ)) '' (tsupport a ×ˢ closedBall z0 r)) :=
          (hac.isCompact.prod (isCompact_closedBall _ _)).image (by fun_prop)
        obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hbd'.continuousOn.mono (by
          rintro _ ⟨p, hp, rfl⟩
          exact hshift _ (hrU hp.2) _))
        refine ⟨r, hr, fun t => M * ‖a t‖, (haC.integrable_of_hasCompactSupport hac).norm.const_mul M, fun ζ hζ t => ?_⟩
        rw [norm_mul]
        by_cases h0 : a t = 0
        · simp [h0]
        · exact mul_le_mul_of_nonneg_right (hM _ ⟨(t, ζ), ⟨subset_tsupport _ h0, ball_subset_closedBall hζ⟩, rfl⟩) (norm_nonneg _)
    have hq : DifferentiableOn ℂ (fun w : ℂ => ∫ t : Fin n → ℝ, b (fun i => (t i : ℂ) + w * (h i : ℂ)) * a t) {w | 0 < w.im} :=
      hB.comp (f := fun w : ℂ => fun i => w * (h i : ℂ)) (Differentiable.differentiableOn (by fun_prop)) hζ
    refine radial_zero hq (fun s => ?_) (w := Complex.I) (by simp)
    refine (hlim (fun i t => α i (t - s * h i)) fun i => ⟨(hα i).1.comp (contDiff_id.sub contDiff_const), ?_⟩).congr fun r => ?_
    · exact (hα i).2.comp_homeomorph (Homeomorph.subRight (s * h i))
    · rw [← integral_add_right_eq_self _ (fun i => s * h i : Fin n → ℝ)]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [Pi.add_apply, add_sub_cancel_right, a]
      congr 2
      funext i
      push_cast; ring
  have h1 := prod_dense (hbc _ (hζ Complex.I (by simp))) (fun α hα => key α hα) (fun i => (z i).re)
  have e : (fun i => (((z i).re : ℝ) : ℂ) + Complex.I * (h i : ℂ)) = z := funext fun i => by
    simp only [h]
    rw [mul_comm]
    exact Complex.re_add_im (z i)
  rw [e] at h1
  exact h1

/-- A holomorphic function on the tube which vanishes at imaginary times vanishes. -/
lemma imag_zero {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (Hierarchy.orderedTube n))
    (h0 : ∀ t : Fin n → ℝ, StrictMono t → f (fun i => t i * Complex.I) = 0) {z : Fin n → ℂ} (hz : z ∈ Hierarchy.orderedTube n) : f z = 0 := by
  let ℓ : ℂ → Fin n → ℂ := fun w i => w * ((z i).re : ℂ) + ((z i).im : ℂ) * Complex.I
  have hℓd : Differentiable ℂ ℓ := by
    rw [differentiable_pi]
    intro i
    simp only [ℓ]
    fun_prop
  let V : Set ℂ := ℓ ⁻¹' Hierarchy.orderedTube n
  have hVo : IsOpen V := (tubeO n).preimage hℓd.continuous
  have hVc : IsPreconnected V := by
    refine Convex.isPreconnected fun x hx y hy a b ha hb hab => ?_
    have e : ℓ (a • x + b • y) = a • ℓ x + b • ℓ y := funext fun i => by
      simp only [ℓ, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
      have : ((a : ℂ) + b) = 1 := by exact_mod_cast hab
      linear_combination (-(((z i).im : ℂ) * Complex.I)) * this
    change ℓ (a • x + b • y) ∈ Hierarchy.orderedTube n
    rw [e]
    exact tube_convex n hx hy ha hb hab
  have h0V : (0 : ℂ) ∈ V := by
    intro i j hij
    change (ℓ 0 i).im < (ℓ 0 j).im
    simpa [ℓ] using hz hij
  have e1 : ℓ 1 = z := funext fun i => by
    simp only [ℓ, one_mul]
    exact Complex.re_add_im (z i)
  have h1V : (1 : ℂ) ∈ V := by
    change ℓ 1 ∈ Hierarchy.orderedTube n
    rw [e1]; exact hz
  have hg : DifferentiableOn ℂ (fun w => f (ℓ w)) V := hf.comp hℓd.differentiableOn fun w hw => hw
  have hfr : ∃ᶠ w in 𝓝[≠] (0 : ℂ), f (ℓ w) = 0 := by
    have hv : Tendsto (fun s : ℝ => (s : ℂ) * Complex.I) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun s : ℝ => (s : ℂ) * Complex.I := by fun_prop
        have := this.tendsto 0
        simp only [Complex.ofReal_zero, zero_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        have : (0 : ℝ) < s := hs
        simp [this.ne']
    refine hv.frequently (Eventually.frequently ?_)
    filter_upwards [hv.eventually (nhdsWithin_le_nhds (hVo.mem_nhds h0V))] with s hsV
    have e2 : ℓ (s * Complex.I) = fun i => ((s * (z i).re + (z i).im : ℝ) : ℂ) * Complex.I := by
      funext i; simp only [ℓ]; push_cast; ring
    rw [e2]
    refine h0 _ fun i j hij => ?_
    have h2 : (ℓ (s * Complex.I) i).im < (ℓ (s * Complex.I) j).im := hsV hij
    rw [e2] at h2
    simpa using h2
  have h1 := (hg.analyticOnNhd hVo).eqOn_zero_of_preconnected_of_frequently_eq_zero hVc h0V hfr h1V
  simp only [e1] at h1
  exact h1

end UniqLI

section MainLI
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- **Locally integrable continuations are bounded on bounded sets.** -/
theorem growth_li (hU : T.Reconstructed) {n : ℕ} (v : Fin n → T.Tag)
    (hL : LocallyIntegrableOn (fun p : (Fin n → ℂ) × (Fin n → Space) => T.continuation v p.1 p.2) (Hierarchy.orderedTube n ×ˢ univ)) :
    ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ R : ℝ, ∃ M : ℝ, ∀ z : Fin n → ℂ,
      (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ‖z‖ ≤ R → ∀ X, ‖X‖ ≤ R → ‖T.continuation v z X‖ ≤ M := by
  obtain ⟨G, hG⟩ := exT hU
  let E : (Fin n → ℂ) → (Fin n → Space) → ℂ := G n (lb T ∘ v)
  have haE : ∀ X, DifferentiableOn ℂ (fun z => E z X) (Hierarchy.orderedTube n) := hG.1 n _
  have hcE : ContinuousOn (fun p : (Fin n → ℂ) × (Fin n → Space) => E p.1 p.2) (Hierarchy.orderedTube n ×ˢ univ) := (hG.2.1 n _).continuousOn
  have hLE : LocallyIntegrableOn (fun p : (Fin n → ℂ) × (Fin n → Space) => E p.1 p.2) (Hierarchy.orderedTube n ×ˢ univ) :=
    hcE.locallyIntegrableOn ((tubeO n).measurableSet.prod MeasurableSet.univ)
  let D : (Fin n → ℂ) → (Fin n → Space) → ℂ := fun z X => T.continuation v z X - E z X
  have haD : ∀ X, DifferentiableOn ℂ (fun z => D z X) (Hierarchy.orderedTube n) := fun X => (hU.analytic v X).sub (haE X)
  have hLD : LocallyIntegrableOn (fun p : (Fin n → ℂ) × (Fin n → Space) => D p.1 p.2) (Hierarchy.orderedTube n ×ˢ univ) := hL.sub hLE
  have hbF : ∀ height : Fin n → ℝ, StrictMono height → ∀ tests : Fin n → YangMills.TestFunction, (∀ i, HasCompactSupport (tests i : Spacetime → ℂ)) →
      Tendsto (fun r => ∫ x : Points n, D (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) *
        Hierarchy.tensorTest tests x) (𝓝[>] 0) (𝓝 0) := fun h hh g hgc => by
    have h1 := (hU.boundary v h hh g).sub (hG.2.2.2 n (lb T ∘ v) h hh g)
    have e0 : T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) g = T.theory.fields.vacuumExpectation (lb T ∘ v) g := rfl
    rw [e0, sub_self] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : (0 : ℝ) < r := hr
    have hz1 : (fun i => ((r * h i : ℝ) : ℂ) * Complex.I) ∈ Hierarchy.orderedTube n := fun i j hij => by
      change (((r * h i : ℝ) : ℂ) * Complex.I).im < (((r * h j : ℝ) : ℂ) * Complex.I).im
      simp only [Complex.im_ofReal_mul, Complex.I_im, mul_one]
      exact mul_lt_mul_of_pos_left (hh hij) hr'
    have hi : ∀ {F : (Fin n → ℂ) → (Fin n → Space) → ℂ}, (∀ X, DifferentiableOn ℂ (fun z => F z X) (Hierarchy.orderedTube n)) →
        LocallyIntegrableOn (fun p : (Fin n → ℂ) × (Fin n → Space) => F p.1 p.2) (Hierarchy.orderedTube n ×ˢ univ) →
        Integrable fun x : Points n => F (Hierarchy.complexShift r h x) (Hierarchy.spatialPoints x) * Hierarchy.tensorTest g x := fun {F} h1 h2 =>
      slice_pt h1 h2 hz1 (tensor_smooth g).continuous (tensor_compact hgc)
    rw [← integral_sub (hi (hU.analytic v) hL) (hi haE hLE)]
    exact integral_congr_ae (Eventually.of_forall fun x => (sub_mul _ _ _).symm)
  have hr : ∀ p : (Fin n → ℝ) × (Fin n → Space), StrictMono p.1 →
      T.continuation v (fun i => p.1 i * Complex.I) p.2 = T.correlation (some T.selected) v ((tx n).symm p) := fun p hp => by
    have h1 := hU.root v ((tx n).symm p) (by
      have : (fun i => time (((tx n).symm p).ofLp i)) = p.1 := funext fun i => tx_t' p i
      change StrictMono fun i => time (((tx n).symm p).ofLp i)
      rw [this]; exact hp)
    rw [tx_i', tx_s'] at h1
    exact h1
  have him : ∀ t : Fin n → ℝ, StrictMono t → (fun i => (t i : ℂ) * Complex.I) ∈ Hierarchy.orderedTube n := fun t ht i j hij => by
    change ((t i : ℂ) * Complex.I).im < ((t j : ℂ) * Complex.I).im
    simpa using ht hij
  have hz0 : ∀ t : Fin n → ℝ, StrictMono t → ∀ X, D (fun i => (t i : ℂ) * Complex.I) X = 0 := fun t ht X => by
    refine prod_dense (R := D fun i => (t i : ℂ) * Complex.I) (Continuous.sub ?_ ?_) (fun β hβ => uniq_smear haD hLD hbF hβ (him t ht)) X
    · have e : (fun X => T.continuation v (fun i => (t i : ℂ) * Complex.I) X) =
          fun X => T.correlation (some T.selected) v ((tx n).symm (t, X)) := funext fun X => hr (t, X) ht
      change Continuous fun X => T.continuation v (fun i => (t i : ℂ) * Complex.I) X
      rw [e, ← continuousOn_univ]
      refine (hU.smooth (some T.selected) v).continuousOn.comp (f := fun X => (tx n).symm (t, X)) ?_ fun X _ => ?_
      · exact ((tx n).symm.continuous.comp (by fun_prop : Continuous fun X : Fin n → Space => (t, X))).continuousOn
      · intro i j hij
        refine ht.injective ?_
        have := congrArg time hij
        rwa [tx_t', tx_t'] at this
    · change Continuous fun X => E (fun i => (t i : ℂ) * Complex.I) X
      rw [← continuousOn_univ]
      exact hcE.comp (f := fun X => ((fun i => (t i : ℂ) * Complex.I : Fin n → ℂ), X)) (Continuous.continuousOn (by fun_prop)) fun X _ => ⟨him t ht, mem_univ _⟩
  intro δ hδ R
  obtain ⟨M, _, hM⟩ := Gr.bd (hG.2.2.1 n (lb T ∘ v)) hδ R
  refine ⟨M, fun z hz h1 X h2 => ?_⟩
  have hzt : z ∈ Hierarchy.orderedTube n := fun i j hij => by
    have := hz i j hij
    change (z i).im < (z j).im
    linarith [hδ.1]
  have h3 : T.continuation v z X = E z X := sub_eq_zero.1 (imag_zero (haD X) (fun t ht => hz0 t ht X) hzt)
  rw [h3]
  exact hM z hz h1 X h2

end MainLI

end OMA.YMLocalBound

end

end

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H1_R1_H1_R1.H2 :=
  fun _ _ _ T hp hL n v => OMA.YMLocalBound.growth_li T hp.reconstruction v (hL n v)
