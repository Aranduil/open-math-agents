import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1

-- Step wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1
-- Credit: @vince-gonzalez

/-!
# Translations act on field labels by polynomials

1. Matrix elements of the field separate labels, because the fields are faithful (`mel_sep`). By
   covariance a matrix element of a translated label is a product of a strongly continuous vector and
   a weakly continuous one. By Baire's theorem the second is locally bounded near generic points, so
   the matrix element is continuous there (`mel_gen`).
2. The labels are a countable union of finite-dimensional spaces. By Baire's theorem again, the
   translates of a label lie in one of them for generic translations in some ball. A space of least
   dimension with this property is invariant, so every orbit spans a finite-dimensional space
   (`orbit`), and there the action is continuous (`act_cont`).
3. A weight of the translations is trivial. Boosts carry a weight to other weights. An operator on a
   space of countable dimension has countably many eigenvalues, so the weight is constant along
   boosts, and the displacements by boosts generate all translations (`weight`).
4. So translations are unipotent on every orbit (`unip`). A continuous function that is polynomial
   along every arithmetic progression is a polynomial (`poly_of`), hence translations along a line,
   and then all translations, act by polynomials (`line`, `act_poly`).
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

end

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro H L T hT hf hV l
  exact OMA.YMLabels.labels hT hf hV l
