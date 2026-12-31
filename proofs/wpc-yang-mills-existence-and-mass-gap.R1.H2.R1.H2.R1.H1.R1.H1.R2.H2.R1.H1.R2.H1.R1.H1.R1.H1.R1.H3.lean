import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1

-- Step wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H1.R1.H1.R1.H3: hypothesis H3 of reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H1.R1.H1.R1
-- Credit: @vince-gonzalez

/-!
# A joint seminorm bound for vacuum expectation values

1. Schwartz space is complete (`schwartz_complete`), so it is barrelled and the uniform
   boundedness principle holds (`ubp`).
2. A separately continuous multilinear form maps bounded sequences to bounded sequences, by
   induction on the number of arguments (`seq_bound`). If no joint bound existed, normalised
   counterexamples would be such a sequence (`joint_bound`).
3. The fields to the left of a slot are moved to the other side of the inner product by the
   adjoint axiom, so a vacuum expectation value is continuous in each test (`slot_clm`).
-/

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Metric SchwartzMap
open scoped Topology ContDiff

noncomputable section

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

end

open OMA.YMJointBound in
theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1.H3 := by
  intro H L T hT n l
  obtain ⟨A, j, _, h⟩ := vev_bound T hT l
  exact ⟨A, j, h⟩
