import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H1.R1.H1.R2 of step wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H1.R1.H1
-- Credit: @vince-gonzalez

/-!
# The continuation of the Wightman functions, with locality in two separate facts

This is a second reduction of the same step. The first one asks for symmetric smooth Euclidean
values from continuations `G` about which nothing is said in the spatial variables: `G` may then be
changed at a single spatial configuration, and its values at ordered points are not smooth. Here
the continuation is smooth in all variables together, and the theorem of Bargmann, Hall and
Wightman with locality is divided.

H1 (open, classical): the vacuum expectation values are boundary values of tempered functions in
the ordered tube, analytic in the times and smooth in times and positions together.

H2 (open): covariance. A Lorentz boost at imaginary time is a rotation of a time and a space
direction. The labels move in a finite dimensional space, so the values at a configuration are a
finite sum over labels, with continuous coefficients, of the values at the rotated configuration,
as long as the order of the times does not change on the way.

H3 (open): locality. When two neighbouring times coincide at different positions, the continuation
and the one with the two fields interchanged have the same limit.

H4: the joint seminorm bound of the first reduction, whose proof applies word for word.

`main` proves that these give symmetric functions, smooth at all separated points. A separated
configuration is rotated a little so that its times become distinct. For configurations in general
position the times then cross one pair at a time, and at every crossing H3 applies (`cross`), so the
transported value does not depend on the angle (`line_const`).
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1_H1_R2

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter SchwartzMap ContDiff Metric
open scoped Topology InnerProductSpace

noncomputable section

/-- Local smooth extensions glue. -/
lemma assembly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T U : Set E} (hTU : T ⊆ U)
    (hd : ∀ x ∈ U, (𝓝[T] x).NeBot) {f : E → ℂ}
    (h : ∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧ ∃ F : E → ℂ, ContDiffOn ℝ ∞ F W ∧ ∀ y ∈ W ∩ T, F y = f y) :
    ContDiffOn ℝ ∞ (extendFrom T f) U ∧ (∀ x ∈ T, extendFrom T f x = f x) ∧
      ∀ x ∈ U, Tendsto f (𝓝[T] x) (𝓝 (extendFrom T f x)) := by
  have key : ∀ (W : Set E) (F : E → ℂ), IsOpen W → ContDiffOn ℝ ∞ F W → (∀ y ∈ W ∩ T, F y = f y) →
      ∀ x ∈ W, Tendsto f (𝓝[T] x) (𝓝 (F x)) := by
    intro W F hW hF he x hx
    have h1 : Tendsto F (𝓝[T] x) (𝓝 (F x)) :=
      ((hF.continuousOn.continuousAt (hW.mem_nhds hx)).tendsto).mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hx)] with y hy hy1
    exact he y ⟨hy1, hy⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨W, hW, hxW, F, hF, he⟩ := h x hx
    have h1 : ContDiffWithinAt ℝ ∞ F U x := (hF.contDiffAt (hW.mem_nhds hxW)).contDiffWithinAt
    refine h1.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hxW)] with y hy hy1
      haveI := hd y hy
      exact extendFrom_eq (mem_closure_iff_nhdsWithin_neBot.2 (hd y hy)) (key W F hW hF he y hy1)
    · haveI := hd x hx
      exact extendFrom_eq (mem_closure_iff_nhdsWithin_neBot.2 (hd x hx)) (key W F hW hF he x hxW)
  · obtain ⟨W, hW, hxW, F, hF, he⟩ := h x (hTU hx)
    rw [extendFrom_eq (subset_closure hx) (key W F hW hF he x hxW)]
    exact he x ⟨hxW, hx⟩
  · obtain ⟨W, hW, hxW, F, hF, he⟩ := h x hx
    rw [extendFrom_eq (mem_closure_iff_nhdsWithin_neBot.2 (hd x hx)) (key W F hW hF he x hxW)]
    exact key W F hW hF he x hxW

/-- A function on the line which is constant around every point, apart from the point itself. -/
lemma line_const {h : ℝ → ℂ} (H : ∀ s, ∃ w, ∀ᶠ t in 𝓝[≠] s, h t = w) {a b : ℝ}
    (ha : ∀ᶠ t in 𝓝[≠] a, h t = h a) (hb : ∀ᶠ t in 𝓝[≠] b, h t = h b) : h a = h b := by
  choose w hw using H
  have h1 : IsLocallyConstant w := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro s
    have h2 := eventually_eventually_nhdsWithin.2 (hw s)
    have h3 : ∀ᶠ t in 𝓝[≠] s, w t = w s := by
      filter_upwards [h2, self_mem_nhdsWithin] with t ht hts
      have h4 : ∀ᶠ r in 𝓝[≠] t, h r = w s := by
        have h5 : ∀ᶠ r in 𝓝 t, h r = w s := by
          rwa [(isOpen_compl_singleton (x := s)).nhdsWithin_eq hts] at ht
        exact h5.filter_mono nhdsWithin_le_nhds
      obtain ⟨r, hr1, hr2⟩ := ((hw t).and h4).exists
      exact hr1.symm.trans hr2
    rw [← nhdsNE_sup_pure, eventually_sup]
    exact ⟨h3, by simp⟩
  have h2 : w a = w b := h1.apply_eq_of_preconnectedSpace a b
  obtain ⟨r, hr1, hr2⟩ := (ha.and (hw a)).exists
  obtain ⟨s, hs1, hs2⟩ := (hb.and (hw b)).exists
  rw [← hr1, ← hs1, hr2, hs2, h2]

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

lemma sorted_unique {n : ℕ} {t : Fin n → ℝ} {σ τ : Equiv.Perm (Fin n)} (h : StrictMono (t ∘ σ))
    (h' : StrictMono (t ∘ τ)) : σ = τ := by
  have h1 : t ∘ σ = t ∘ τ := (StrictMono.range_inj h h').1 (by
    rw [σ.surjective.range_comp, τ.surjective.range_comp])
  exact Equiv.ext fun i => sorted_inj h (congrFun h1 i)

lemma open_sorted {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsOpen {p : (Fin n → ℝ) × (Fin n → Space) | StrictMono (p.1 ∘ σ)} := by
  have : {p : (Fin n → ℝ) × (Fin n → Space) | StrictMono (p.1 ∘ σ)} =
      ⋂ (i : Fin n) (j : Fin n) (_ : i < j), {p | p.1 (σ i) < p.1 (σ j)} := by
    ext p; simp [StrictMono]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
    isOpen_lt (by fun_prop) (by fun_prop)

lemma swap_strict {n : ℕ} {t : Fin n → ℝ} {a b : Fin n} (hab : a.val + 1 = b.val)
    (h : ∀ u v, u < v → ¬ (u = a ∧ v = b) → t u < t v) (h' : t b < t a) :
    StrictMono (t ∘ Equiv.swap a b) := by
  intro u v huv
  have hne : a ≠ b := fun h => by rw [h] at hab; omega
  simp only [Function.comp]
  rcases eq_or_ne u a with rfl | hua
  · rcases eq_or_ne v b with rfl | hvb
    · simpa using h'
    · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne huv.ne' hvb]
      refine h _ _ (Fin.lt_def.2 ?_) fun h => hne h.1.symm
      have := Fin.lt_def.1 huv
      have h2 : v.val ≠ b.val := fun h => hvb (Fin.ext h)
      omega
  rcases eq_or_ne u b with rfl | hub
  · have h3 : v ≠ a := fun h => by rw [h] at huv; have := Fin.lt_def.1 huv; omega
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h3 huv.ne']
    exact h _ _ (Fin.lt_def.2 (by have := Fin.lt_def.1 huv; omega)) fun h => huv.ne' h.2
  rw [Equiv.swap_apply_of_ne_of_ne hua hub]
  rcases eq_or_ne v a with rfl | hva
  · rw [Equiv.swap_apply_left]
    exact h _ _ (Fin.lt_def.2 (by have := Fin.lt_def.1 huv; omega)) fun h => hua h.1
  rcases eq_or_ne v b with rfl | hvb
  · rw [Equiv.swap_apply_right]
    have h2 : u.val ≠ a.val := fun h => hua (Fin.ext h)
    exact h _ _ (Fin.lt_def.2 (by have := Fin.lt_def.1 huv; omega)) fun h => hua h.1
  rw [Equiv.swap_apply_of_ne_of_ne hva hvb]
  exact h _ _ huv fun h => hua h.1

lemma quad_dense {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : E → ℝ} {v : E}
    (h : ∀ p, ∃ A B C : ℝ, ¬ (B = 0 ∧ C = 0) ∧ ∀ s : ℝ, Q (p + s • v) = A + B * s + C * s ^ 2) :
    Dense {p | Q p ≠ 0} := by
  intro p
  obtain ⟨A, B, C, hn, hQ⟩ := h p
  let P : Polynomial ℝ := Polynomial.C A + Polynomial.C B * Polynomial.X + Polynomial.C C * Polynomial.X ^ 2
  have hP : P ≠ 0 := by
    intro h0
    refine hn ⟨?_, ?_⟩
    · have := congrArg (fun R => Polynomial.coeff R 1) h0
      simpa [P, Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow] using this
    · have := congrArg (fun R => Polynomial.coeff R 2) h0
      simpa [P, Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow] using this
  have hf : {s | P.IsRoot s}.Finite := Polynomial.finite_setOfPred_isRoot hP
  have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℝ), s ∉ {s | P.IsRoot s} \ {0} :=
    nhdsWithin_le_nhds ((hf.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp))
  have h2 : Tendsto (fun s : ℝ => p + s • v) (𝓝[≠] 0) (𝓝 p) := by
    have : Continuous fun s : ℝ => p + s • v := by fun_prop
    simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  refine mem_closure_of_tendsto h2 ?_
  filter_upwards [h1, self_mem_nhdsWithin] with s hs hs0
  intro h3
  refine hs ⟨?_, hs0⟩
  change P.eval s = 0
  rw [hQ] at h3
  simpa [P] using h3

lemma times_dense (n : ℕ) : Dense {p : (Fin n → ℝ) × (Fin n → Space) | Function.Injective p.1} := by
  have h1 : {p : (Fin n → ℝ) × (Fin n → Space) | Function.Injective p.1} =
      ⋂ x : {x : Fin n × Fin n // x.1 ≠ x.2}, {p | p.1 x.1.1 - p.1 x.1.2 ≠ 0} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter, Subtype.forall, Prod.forall, sub_ne_zero]
    exact ⟨fun h i j hij h' => hij (h h'), fun h i j h' => by_contra fun hij => h i j hij h'⟩
  rw [h1]
  refine dense_iInter_of_isOpen (fun x => isOpen_ne_fun (by fun_prop) continuous_const) fun x => ?_
  refine quad_dense (v := (Pi.single x.1.1 1, 0)) fun p => ⟨p.1 x.1.1 - p.1 x.1.2, 1, 0, by simp, fun s => ?_⟩
  simp [Pi.single_apply, x.2.symm]
  ring

lemma gen_dense {n : ℕ} {e : Space} (he : ‖e‖ = 1) :
    Dense {p : (Fin n → ℝ) × (Fin n → Space) | ∀ i j k l : Fin n, i ≠ j → k ≠ l →
      ¬ (i = k ∧ j = l ∨ i = l ∧ j = k) →
      (p.1 i - p.1 j) * (inner ℝ e (p.2 k) - inner ℝ e (p.2 l)) -
        (p.1 k - p.1 l) * (inner ℝ e (p.2 i) - inner ℝ e (p.2 j)) ≠ 0} := by
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  let J := {x : (Fin n × Fin n) × (Fin n × Fin n) // x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2 ∧
    ¬ (x.1.1 = x.2.1 ∧ x.1.2 = x.2.2 ∨ x.1.1 = x.2.2 ∧ x.1.2 = x.2.1)}
  let Q : J → (Fin n → ℝ) × (Fin n → Space) → ℝ := fun x p =>
    (p.1 x.1.1.1 - p.1 x.1.1.2) * (inner ℝ e (p.2 x.1.2.1) - inner ℝ e (p.2 x.1.2.2)) -
        (p.1 x.1.2.1 - p.1 x.1.2.2) * (inner ℝ e (p.2 x.1.1.1) - inner ℝ e (p.2 x.1.1.2))
  have h1 : Dense (⋂ x : J, {p | Q x p ≠ 0}) := by
    refine dense_iInter_of_isOpen (fun x => isOpen_ne_fun (by simp only [Q]; fun_prop) continuous_const) fun x => ?_
    obtain ⟨⟨⟨i, j⟩, k, l⟩, h1, h2, h3⟩ := x
    dsimp only at h1 h2 h3
    -- an index of the first pair outside the second
    have h4 : (i ≠ k ∧ i ≠ l) ∨ (j ≠ k ∧ j ≠ l) := by
      by_contra h
      push Not at h
      obtain ⟨ha, hb⟩ := h
      by_cases hik : i = k
      · have hjk : j ≠ k := fun h => h1 (hik.trans h.symm)
        exact h3 (Or.inl ⟨hik, hb hjk⟩)
      · have hil := ha hik
        by_cases hjk : j = k
        · exact h3 (Or.inr ⟨hil, hjk⟩)
        · exact h1 (hil.trans (hb hjk).symm)
    rcases h4 with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · refine quad_dense (v := (Pi.single i 1, Pi.single k e)) fun p =>
        ⟨Q ⟨((i, j), k, l), h1, h2, h3⟩ p,
          (inner ℝ e (p.2 k) - inner ℝ e (p.2 l)) + (p.1 i - p.1 j)
            - (p.1 k - p.1 l) * (inner ℝ e ((Pi.single k e : Fin n → Space) i)
              - inner ℝ e ((Pi.single k e : Fin n → Space) j)), 1, by simp, fun s => ?_⟩
      simp only [Q, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
        Pi.smul_apply, inner_add_right, real_inner_smul_right, smul_eq_mul]
      rw [show (Pi.single k e : Fin n → Space) k = e from Pi.single_eq_same _ _,
        show (Pi.single k e : Fin n → Space) l = 0 from Pi.single_eq_of_ne h2.symm _,
        show (Pi.single i 1 : Fin n → ℝ) i = 1 from Pi.single_eq_same _ _,
        show (Pi.single i 1 : Fin n → ℝ) j = 0 from Pi.single_eq_of_ne h1.symm _,
        show (Pi.single i 1 : Fin n → ℝ) k = 0 from Pi.single_eq_of_ne h4.symm _,
        show (Pi.single i 1 : Fin n → ℝ) l = 0 from Pi.single_eq_of_ne h5.symm _, hee, inner_zero_right]
      ring
    · refine quad_dense (v := (Pi.single j 1, Pi.single k e)) fun p =>
        ⟨Q ⟨((i, j), k, l), h1, h2, h3⟩ p,
          -(inner ℝ e (p.2 k) - inner ℝ e (p.2 l)) + (p.1 i - p.1 j)
            - (p.1 k - p.1 l) * (inner ℝ e ((Pi.single k e : Fin n → Space) i)
              - inner ℝ e ((Pi.single k e : Fin n → Space) j)), -1, by simp, fun s => ?_⟩
      simp only [Q, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
        Pi.smul_apply, inner_add_right, real_inner_smul_right, smul_eq_mul]
      rw [show (Pi.single k e : Fin n → Space) k = e from Pi.single_eq_same _ _,
        show (Pi.single k e : Fin n → Space) l = 0 from Pi.single_eq_of_ne h2.symm _,
        show (Pi.single j 1 : Fin n → ℝ) j = 1 from Pi.single_eq_same _ _,
        show (Pi.single j 1 : Fin n → ℝ) i = 0 from Pi.single_eq_of_ne h1 _,
        show (Pi.single j 1 : Fin n → ℝ) k = 0 from Pi.single_eq_of_ne h4.symm _,
        show (Pi.single j 1 : Fin n → ℝ) l = 0 from Pi.single_eq_of_ne h5.symm _, hee, inner_zero_right]
      ring
  refine h1.mono fun p hp i j k l hij hkl h => ?_
  exact mem_iInter.1 hp ⟨((i, j), k, l), hij, hkl, h⟩

lemma pick {ι : Type*} [Finite ι] (v : ι → Space) (hv : ∀ i, v i ≠ 0) :
    ∃ e : Space, ‖e‖ = 1 ∧ ∀ i, inner ℝ e (v i) ≠ 0 := by
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun i : Option ι => i.elim (EuclideanSpace.single 0 1 : Space) v) (by
      rintro (_ | i)
      · simp
      · exact hv i)
  let u : Space := (InnerProductSpace.toDual ℝ Space).symm (LinearMap.toContinuousLinearMap f)
  have hu : ∀ x, inner ℝ u x = f x := fun x => by
    simp only [u, InnerProductSpace.toDual_symm_apply]; rfl
  have hu0 : u ≠ 0 := fun h => hf none (by rw [← hu, h, inner_zero_left])
  refine ⟨‖u‖⁻¹ • u, norm_smul_inv_norm hu0, fun i => ?_⟩
  rw [real_inner_smul_left, hu]
  exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hu0)) (hf (some i))

/-- One side of a crossing: the transported value is constant and equal to its limit. -/
lemma side {n m : ℕ} {Λ : Type*} {g : (Fin n → Λ) → (Fin n → ℝ) × (Fin n → Space) → ℂ}
    {S : (Fin n → Λ) → (Fin n → ℝ) × (Fin n → Space) → ℂ}
    (hS : ∀ l p (σ : Equiv.Perm (Fin n)), StrictMono (p.1 ∘ σ) → S l p = g (l ∘ σ) (p.1 ∘ σ, p.2 ∘ σ))
    {c : Fin m → ℝ → ℂ} {q : Fin m → Fin n → Λ} (hc : ∀ j, Continuous (c j))
    {R : ℝ → (Fin n → ℝ) × (Fin n → Space)} {σ : Equiv.Perm (Fin n)}
    (hrot : ∀ a b, a ≤ b → (∀ r ∈ Icc a b, StrictMono ((R r).1 ∘ σ)) →
      ∑ j, c j a * g (q j ∘ σ) ((R a).1 ∘ σ, (R a).2 ∘ σ) =
        ∑ j, c j b * g (q j ∘ σ) ((R b).1 ∘ σ, (R b).2 ∘ σ))
    {s : ℝ} {I : Set ℝ} (hI : I.OrdConnected) [(𝓝[I] s).NeBot]
    (hev : ∀ᶠ r in 𝓝[I] s, StrictMono ((R r).1 ∘ σ)) {w : Fin m → ℂ}
    (hw : ∀ j, Tendsto (fun r => g (q j ∘ σ) ((R r).1 ∘ σ, (R r).2 ∘ σ)) (𝓝[I] s) (𝓝 (w j))) :
    ∀ᶠ r in 𝓝[I] s, ∑ j, c j r * S (q j) (R r) = ∑ j, c j s * w j := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1 hev
  have h1 : ∀ r ∈ ball s ε ∩ I, ∀ r' ∈ ball s ε ∩ I, r ≤ r' →
      ∑ j, c j r * g (q j ∘ σ) ((R r).1 ∘ σ, (R r).2 ∘ σ) =
        ∑ j, c j r' * g (q j ∘ σ) ((R r').1 ∘ σ, (R r').2 ∘ σ) := by
    intro r hr r' hr' hrr
    refine hrot r r' hrr fun x hx => hb ⟨?_, hI.out hr.2 hr'.2 hx⟩
    rw [Real.ball_eq_Ioo] at hr hr' ⊢
    exact ⟨hr.1.1.trans_le hx.1, hx.2.trans_lt hr'.1.2⟩
  have h2 : Tendsto (fun r => ∑ j, c j r * g (q j ∘ σ) ((R r).1 ∘ σ, (R r).2 ∘ σ)) (𝓝[I] s)
      (𝓝 (∑ j, c j s * w j)) :=
    tendsto_finset_sum _ fun j _ => (((hc j).tendsto s).mono_left nhdsWithin_le_nhds).mul (hw j)
  have hmem : ball s ε ∩ I ∈ 𝓝[I] s := inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds s hε)) self_mem_nhdsWithin
  filter_upwards [hmem] with r hr
  have h3 : ∑ j, c j r * S (q j) (R r) = ∑ j, c j r * g (q j ∘ σ) ((R r).1 ∘ σ, (R r).2 ∘ σ) :=
    Finset.sum_congr rfl fun j _ => by rw [hS _ _ σ (hb hr)]
  rw [h3]
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h2
  filter_upwards [hmem] with r' hr'
  rcases le_total r r' with h | h
  · exact h1 r hr r' hr' h
  · exact (h1 r' hr' r hr h).symm

/-- The value transported along the rotation is constant around every angle. -/
lemma cross {n m : ℕ} {Λ : Type*} {g : (Fin n → Λ) → (Fin n → ℝ) × (Fin n → Space) → ℂ}
    (hs : ∀ l, ContDiffOn ℝ ∞ (g l) {p | StrictMono p.1})
    (hsw : ∀ (l : Fin n → Λ) (i j : Fin n), i.val + 1 = j.val →
      ∀ p : (Fin n → ℝ) × (Fin n → Space), (∀ a b, a < b → ¬ (a = i ∧ b = j) → p.1 a < p.1 b) →
        p.1 i = p.1 j → p.2 i ≠ p.2 j → ∃ w,
        Tendsto (g l) (𝓝[{p | StrictMono p.1}] p) (𝓝 w) ∧
        Tendsto (fun p => g (l ∘ Equiv.swap i j) (p.1 ∘ Equiv.swap i j, p.2 ∘ Equiv.swap i j))
          (𝓝[{p | StrictMono (p.1 ∘ Equiv.swap i j)}] p) (𝓝 w))
    {S : (Fin n → Λ) → (Fin n → ℝ) × (Fin n → Space) → ℂ}
    (hS : ∀ l p (σ : Equiv.Perm (Fin n)), StrictMono (p.1 ∘ σ) → S l p = g (l ∘ σ) (p.1 ∘ σ, p.2 ∘ σ))
    {e : Space} (he : ‖e‖ = 1) {c : Fin m → ℝ → ℂ} {q : Fin m → Fin n → Λ} (hc : ∀ j, Continuous (c j))
    {p : (Fin n → ℝ) × (Fin n → Space)} {R : ℝ → (Fin n → ℝ) × (Fin n → Space)}
    (hR : ∀ r, R r = (fun i => Real.cos r * p.1 i + Real.sin r * inner ℝ e (p.2 i),
      fun i => p.2 i + ((Real.cos r - 1) * inner ℝ e (p.2 i) - Real.sin r * p.1 i) • e))
    (hrot : ∀ σ : Equiv.Perm (Fin n), ∀ a b, a ≤ b → (∀ r ∈ Icc a b, StrictMono ((R r).1 ∘ σ)) →
      ∑ j, c j a * g (q j ∘ σ) ((R a).1 ∘ σ, (R a).2 ∘ σ) =
        ∑ j, c j b * g (q j ∘ σ) ((R b).1 ∘ σ, (R b).2 ∘ σ))
    (hp : Function.Injective p.1)
    (hgen : ∀ i j k l : Fin n, i ≠ j → k ≠ l → ¬ (i = k ∧ j = l ∨ i = l ∧ j = k) →
      (p.1 i - p.1 j) * (inner ℝ e (p.2 k) - inner ℝ e (p.2 l)) -
        (p.1 k - p.1 l) * (inner ℝ e (p.2 i) - inner ℝ e (p.2 j)) ≠ 0) (s : ℝ) :
    (Function.Injective (R s).1 → ∀ᶠ r in 𝓝[≠] s, ∑ j, c j r * S (q j) (R r) = ∑ j, c j s * S (q j) (R s)) ∧
      ∃ w, ∀ᶠ r in 𝓝[≠] s, ∑ j, c j r * S (q j) (R r) = w := by
  have hRc : Continuous R := by
    rw [show R = _ from funext hR]; fun_prop
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hperm : ∀ σ : Equiv.Perm (Fin n), Continuous fun x : (Fin n → ℝ) × (Fin n → Space) =>
      ((x.1 ∘ σ, x.2 ∘ σ) : (Fin n → ℝ) × (Fin n → Space)) := fun σ =>
    (continuous_pi fun i => by fun_prop).prodMk (continuous_pi fun i => by fun_prop)
  have hdiff : ∀ i j r, (R r).1 i - (R r).1 j = Real.cos r * (p.1 i - p.1 j) +
      Real.sin r * (inner ℝ e (p.2 i) - inner ℝ e (p.2 j)) := by
    intro i j r; rw [hR]; ring
  have hne0 : ∀ i j, i ≠ j → ¬ (p.1 i - p.1 j = 0 ∧ inner ℝ e (p.2 i) - inner ℝ e (p.2 j) = 0) :=
    fun i j hij h => hij (hp (sub_eq_zero.1 h.1))
  by_cases hinj : Function.Injective (R s).1
  · have h1 : ∀ᶠ r in 𝓝[≠] s, ∑ j, c j r * S (q j) (R r) = ∑ j, c j s * S (q j) (R s) := by
      obtain ⟨σ, hσ⟩ := sorted hinj
      have h2 : ∀ᶠ r in 𝓝[univ] s, StrictMono ((R r).1 ∘ σ) := by
        rw [nhdsWithin_univ]
        exact hRc.continuousAt.eventually ((open_sorted σ).mem_nhds hσ)
      haveI : (𝓝[univ] s).NeBot := by rw [nhdsWithin_univ]; infer_instance
      have h3 := side hS hc (hrot σ) (s := s) ordConnected_univ h2
        (w := fun j => g (q j ∘ σ) ((R s).1 ∘ σ, (R s).2 ∘ σ)) (fun j => by
          rw [nhdsWithin_univ]
          have h4 : ContinuousAt (g (q j ∘ σ)) ((R s).1 ∘ σ, (R s).2 ∘ σ) :=
            (hs _).continuousOn.continuousAt ((show IsOpen {p : (Fin n → ℝ) × (Fin n → Space) | StrictMono p.1}
              from open_sorted (Equiv.refl _)).mem_nhds hσ)
          exact ContinuousAt.tendsto (ContinuousAt.comp (f := fun r => (((R r).1 ∘ σ, (R r).2 ∘ σ) :
            (Fin n → ℝ) × (Fin n → Space))) h4 ((hperm σ).comp hRc).continuousAt))
      rw [nhdsWithin_univ] at h3
      refine (h3.filter_mono nhdsWithin_le_nhds).mono fun r hr => ?_
      rw [hr]
      exact Finset.sum_congr rfl fun j _ => by rw [hS _ _ σ hσ]
    exact ⟨fun _ => h1, _, h1⟩
  refine ⟨fun h => absurd h hinj, ?_⟩
  -- exactly one pair of times coincides
  have huniq : ∀ i j k l, i ≠ j → k ≠ l → (R s).1 i = (R s).1 j → (R s).1 k = (R s).1 l →
      (i = k ∧ j = l ∨ i = l ∧ j = k) := by
    intro i j k l hij hkl h1 h2
    by_contra h
    refine hgen i j k l hij hkl h ?_
    have h3 := hdiff i j s
    have h4 := hdiff k l s
    rw [h1, sub_self] at h3
    rw [h2, sub_self] at h4
    have h5 := Real.cos_sq_add_sin_sq s
    generalize Real.cos s = C at *
    generalize Real.sin s = D at *
    generalize p.1 i - p.1 j = x at *
    generalize p.1 k - p.1 l = y at *
    generalize inner ℝ e (p.2 i) - inner ℝ e (p.2 j) = u at *
    generalize inner ℝ e (p.2 k) - inner ℝ e (p.2 l) = v at *
    linear_combination (-(x * v - y * u)) * h5 - (C * v - D * y) * h3 + (C * u - D * x) * h4
  let σ := Tuple.sort (R s).1
  have hmono : Monotone ((R s).1 ∘ σ) := Tuple.monotone_sort _
  obtain ⟨a, b, hab, htab⟩ : ∃ a b : Fin n, a < b ∧ (R s).1 (σ a) = (R s).1 (σ b) := by
    simp only [Function.Injective, not_forall] at hinj
    obtain ⟨i, j, h1, h2⟩ := hinj
    rcases lt_or_gt_of_ne (fun h => h2 (σ.symm.injective h) : σ.symm i ≠ σ.symm j) with h | h
    · exact ⟨_, _, h, by simpa using h1⟩
    · exact ⟨_, _, h, by simpa using h1.symm⟩
  have honly : ∀ u v, u < v → ¬ (u = a ∧ v = b) → (R s).1 (σ u) < (R s).1 (σ v) := by
    intro u v huv hn
    refine lt_of_le_of_ne (hmono huv.le) fun h => ?_
    rcases huniq _ _ _ _ (σ.injective.ne huv.ne) (σ.injective.ne hab.ne) h htab with h1 | h1
    · exact hn ⟨σ.injective h1.1, σ.injective h1.2⟩
    · have h2 := σ.injective h1.1; have h3 := σ.injective h1.2
      rw [h2, h3] at huv
      exact lt_asymm huv hab
  have hadj : a.val + 1 = b.val := by
    by_contra h
    have h1 := Fin.lt_def.1 hab
    let k : Fin n := ⟨a.val + 1, by omega⟩
    have h2 : a < k := Fin.lt_def.2 (by simp [k])
    have h3 : k < b := Fin.lt_def.2 (by simp only [k]; omega)
    have h4 := honly a k h2 fun h => h3.ne h.2
    have h5 := honly k b h3 fun h => h2.ne' h.1
    rw [htab] at h4
    exact lt_asymm h4 h5
  have hX : (R s).2 (σ a) ≠ (R s).2 (σ b) := by
    intro h
    have h1 := congrArg (fun x => inner ℝ e x) h
    simp only [hR, inner_add_right, real_inner_smul_right, hee] at h1
    have h2 := hdiff (σ a) (σ b) s
    rw [htab, sub_self] at h2
    have h5 := Real.cos_sq_add_sin_sq s
    refine σ.injective.ne hab.ne (hp ?_)
    linear_combination (-(p.1 (σ a) - p.1 (σ b))) * h5 - Real.cos s * h2 - Real.sin s * h1
  choose w hw1 hw2 using fun j => hsw (q j ∘ σ) a b hadj ((R s).1 ∘ σ, (R s).2 ∘ σ) honly htab hX
  -- both orders near the crossing
  have hothers : ∀ᶠ r in 𝓝 s, ∀ u v, u < v → ¬ (u = a ∧ v = b) → (R r).1 (σ u) < (R r).1 (σ v) := by
    simp only [eventually_all]
    intro u v huv hn
    exact (((continuous_apply (σ u)).comp (continuous_fst.comp hRc)).tendsto s).eventually_lt
      (((continuous_apply (σ v)).comp (continuous_fst.comp hRc)).tendsto s) (honly u v huv hn)
  have hup : ∀ r, (∀ u v, u < v → ¬ (u = a ∧ v = b) → (R r).1 (σ u) < (R r).1 (σ v)) →
      (R r).1 (σ a) < (R r).1 (σ b) → StrictMono ((R r).1 ∘ σ) := by
    intro r h1 h2 u v huv
    by_cases h : u = a ∧ v = b
    · rw [h.1, h.2]; exact h2
    · exact h1 u v huv h
  have hdown : ∀ r, (∀ u v, u < v → ¬ (u = a ∧ v = b) → (R r).1 (σ u) < (R r).1 (σ v)) →
      (R r).1 (σ b) < (R r).1 (σ a) → StrictMono ((R r).1 ∘ (Equiv.swap a b).trans σ) := by
    intro r h1 h2
    exact swap_strict (t := (R r).1 ∘ σ) hadj h1 h2
  have hlim : Tendsto (fun r => (((R r).1 ∘ σ, (R r).2 ∘ σ) : (Fin n → ℝ) × (Fin n → Space))) (𝓝 s)
      (𝓝 ((R s).1 ∘ σ, (R s).2 ∘ σ)) := ((hperm σ).comp hRc).tendsto s
  have hU : ∀ (I : Set ℝ), I.OrdConnected → (𝓝[I] s).NeBot →
      (∀ᶠ r in 𝓝[I] s, (R r).1 (σ a) < (R r).1 (σ b)) →
      ∀ᶠ r in 𝓝[I] s, ∑ j, c j r * S (q j) (R r) = ∑ j, c j s * w j := by
    intro I hI hN h
    have h1 : ∀ᶠ r in 𝓝[I] s, StrictMono ((R r).1 ∘ σ) := by
      filter_upwards [h, hothers.filter_mono nhdsWithin_le_nhds] with r h1 h2 using hup r h2 h1
    exact side hS hc (hrot σ) hI h1 fun j => (hw1 j).comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim.mono_left nhdsWithin_le_nhds, h1⟩)
  have hD : ∀ (I : Set ℝ), I.OrdConnected → (𝓝[I] s).NeBot →
      (∀ᶠ r in 𝓝[I] s, (R r).1 (σ b) < (R r).1 (σ a)) →
      ∀ᶠ r in 𝓝[I] s, ∑ j, c j r * S (q j) (R r) = ∑ j, c j s * w j := by
    intro I hI hN h
    have h1 : ∀ᶠ r in 𝓝[I] s, StrictMono ((R r).1 ∘ (Equiv.swap a b).trans σ) := by
      filter_upwards [h, hothers.filter_mono nhdsWithin_le_nhds] with r h1 h2 using hdown r h2 h1
    exact side hS hc (hrot _) hI h1 fun j => (hw2 j).comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim.mono_left nhdsWithin_le_nhds, h1⟩)
  have hz : Real.cos s * (p.1 (σ b) - p.1 (σ a)) +
      Real.sin s * (inner ℝ e (p.2 (σ b)) - inner ℝ e (p.2 (σ a))) = 0 := by
    rw [← hdiff, htab, sub_self]
  have hd := turn_ne (hne0 _ _ (σ.injective.ne hab.ne')) hz
  have hform : ∀ r, (R r).1 (σ b) - (R r).1 (σ a) = Real.sin (r - s) *
      (Real.cos s * (inner ℝ e (p.2 (σ b)) - inner ℝ e (p.2 (σ a))) -
        Real.sin s * (p.1 (σ b) - p.1 (σ a))) := by
    intro r; rw [hdiff, turn _ _ s r, hz, mul_zero, zero_add]
  refine ⟨∑ j, c j s * w j, ?_⟩
  rw [← nhdsLT_sup_nhdsGT, eventually_sup]
  rcases lt_or_gt_of_ne hd with h | h
  · exact ⟨hU _ ordConnected_Iio inferInstance ((sin_left s).mono fun r hr => by
        have := mul_pos_of_neg_of_neg hr h; rw [← hform] at this; linarith),
      hD _ ordConnected_Ioi inferInstance ((sin_right s).mono fun r hr => by
        have := mul_neg_of_pos_of_neg hr h; rw [← hform] at this; linarith)⟩
  · exact ⟨hD _ ordConnected_Iio inferInstance ((sin_left s).mono fun r hr => by
        have := mul_neg_of_neg_of_pos hr h; rw [← hform] at this; linarith),
      hU _ ordConnected_Ioi inferInstance ((sin_right s).mono fun r hr => by
        have := mul_pos hr h; rw [← hform] at this; linarith)⟩

/-- Rotation covariance and one interchange at equal times give a symmetric smooth extension. -/
theorem core {n : ℕ} {Λ : Type*} (g : (Fin n → Λ) → (Fin n → ℝ) × (Fin n → Space) → ℂ)
    (hs : ∀ l, ContDiffOn ℝ ∞ (g l) {p | StrictMono p.1})
    (hrot : ∀ (l : Fin n → Λ) (e : Space), ‖e‖ = 1 →
      ∃ (m : ℕ) (c : Fin m → ℝ → ℂ) (q : Fin m → Fin n → Λ), (∀ j, Continuous (c j)) ∧
        ∀ (σ : Equiv.Perm (Fin n)) (p : (Fin n → ℝ) × (Fin n → Space)),
          (StrictMono p.1 → ∑ j, c j 0 * g (q j ∘ σ) p = g (l ∘ σ) p) ∧
          ∀ R : ℝ → (Fin n → ℝ) × (Fin n → Space),
          (∀ r, R r = (fun i => Real.cos r * p.1 i + Real.sin r * inner ℝ e (p.2 i),
            fun i => p.2 i + ((Real.cos r - 1) * inner ℝ e (p.2 i) - Real.sin r * p.1 i) • e)) →
          ∀ a b, a ≤ b → (∀ r ∈ Icc a b, StrictMono (R r).1) →
            ∑ j, c j a * g (q j ∘ σ) (R a) = ∑ j, c j b * g (q j ∘ σ) (R b))
    (hsw : ∀ (l : Fin n → Λ) (i j : Fin n), i.val + 1 = j.val →
      ∀ p : (Fin n → ℝ) × (Fin n → Space), (∀ a b, a < b → ¬ (a = i ∧ b = j) → p.1 a < p.1 b) →
        p.1 i = p.1 j → p.2 i ≠ p.2 j → ∃ w,
        Tendsto (g l) (𝓝[{p | StrictMono p.1}] p) (𝓝 w) ∧
        Tendsto (fun p => g (l ∘ Equiv.swap i j) (p.1 ∘ Equiv.swap i j, p.2 ∘ Equiv.swap i j))
          (𝓝[{p | StrictMono (p.1 ∘ Equiv.swap i j)}] p) (𝓝 w)) :
    ∃ S : (Fin n → Λ) → (Fin n → ℝ) × (Fin n → Space) → ℂ,
      (∀ l p, StrictMono p.1 → g l p = S l p) ∧
      (∀ l p, (∀ i j, p.1 i = p.1 j → p.2 i = p.2 j → i = j) → ∀ π : Equiv.Perm (Fin n),
        S (l ∘ π) (p.1 ∘ π, p.2 ∘ π) = S l p) ∧
      ∀ l, ContDiffOn ℝ ∞ (S l) {p | ∀ i j, p.1 i = p.1 j → p.2 i = p.2 j → i = j} := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : (Fin n → Λ) → (Fin n → ℝ) × (Fin n → Space) → ℂ, ∀ l p (σ : Equiv.Perm (Fin n)),
      StrictMono (p.1 ∘ σ) → S l p = g (l ∘ σ) (p.1 ∘ σ, p.2 ∘ σ) := by
    refine ⟨fun l p => if h : ∃ σ : Equiv.Perm (Fin n), StrictMono (p.1 ∘ σ) then
      g (l ∘ h.choose) (p.1 ∘ h.choose, p.2 ∘ h.choose) else 0, fun l p σ hσ => ?_⟩
    have h : ∃ σ : Equiv.Perm (Fin n), StrictMono (p.1 ∘ σ) := ⟨σ, hσ⟩
    change (if h : ∃ σ : Equiv.Perm (Fin n), StrictMono (p.1 ∘ σ) then _ else _) = _
    rw [dif_pos h, sorted_unique h.choose_spec hσ]
  let T : Set ((Fin n → ℝ) × (Fin n → Space)) := {p | Function.Injective p.1}
  let U : Set ((Fin n → ℝ) × (Fin n → Space)) := {p | ∀ i j, p.1 i = p.1 j → p.2 i = p.2 j → i = j}
  have hTU : T ⊆ U := fun p hp i j h _ => hp h
  have hNB : ∀ x, (𝓝[T] x).NeBot := fun x => mem_closure_iff_nhdsWithin_neBot.1 (times_dense n x)
  have hordo : IsOpen {p : (Fin n → ℝ) × (Fin n → Space) | StrictMono p.1} := open_sorted (Equiv.refl _)
  have hperm : ∀ σ : Equiv.Perm (Fin n), ContDiff ℝ ∞ fun x : (Fin n → ℝ) × (Fin n → Space) =>
      ((x.1 ∘ σ, x.2 ∘ σ) : (Fin n → ℝ) × (Fin n → Space)) := fun σ =>
    (contDiff_pi.2 fun i => (contDiff_apply ℝ ℝ (σ i)).comp contDiff_fst).prodMk
      (contDiff_pi.2 fun i => (contDiff_apply ℝ Space (σ i)).comp contDiff_snd)
  have hScont : ∀ l, ∀ p ∈ T, ContinuousAt (S l) p := by
    intro l p hp
    obtain ⟨σ, hσ⟩ := sorted hp
    have h1 : ContinuousAt (fun x : (Fin n → ℝ) × (Fin n → Space) => g (l ∘ σ) (x.1 ∘ σ, x.2 ∘ σ)) p :=
      ContinuousAt.comp (f := fun x : (Fin n → ℝ) × (Fin n → Space) =>
        ((x.1 ∘ σ, x.2 ∘ σ) : (Fin n → ℝ) × (Fin n → Space)))
        ((hs _).continuousOn.continuousAt (hordo.mem_nhds hσ)) (hperm σ).continuous.continuousAt
    refine h1.congr ?_
    filter_upwards [(open_sorted σ).mem_nhds hσ] with x hx
    exact (hS l x σ hx).symm
  have hloc : ∀ l, ∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧ ∃ F : (Fin n → ℝ) × (Fin n → Space) → ℂ,
      ContDiffOn ℝ ∞ F W ∧ ∀ y ∈ W ∩ T, F y = S l y := by
    intro l x hx
    obtain ⟨e, he, hee⟩ := pick (ι := {u : Fin n × Fin n // u.1 ≠ u.2 ∧ x.1 u.1 = x.1 u.2})
      (fun u => x.2 u.1.1 - x.2 u.1.2) fun u h => u.2.1 (hx _ _ u.2.2 (sub_eq_zero.1 h))
    obtain ⟨m, c, q, hc, hr⟩ := hrot l e he
    let R : ℝ → (Fin n → ℝ) × (Fin n → Space) → (Fin n → ℝ) × (Fin n → Space) := fun r p =>
      (fun i => Real.cos r * p.1 i + Real.sin r * inner ℝ e (p.2 i),
        fun i => p.2 i + ((Real.cos r - 1) * inner ℝ e (p.2 i) - Real.sin r * p.1 i) • e)
    have hR0 : ∀ p, R 0 p = p := fun p => by
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [R]
    have hRs : ∀ r, ContDiff ℝ ∞ (R r) := fun r => by
      refine ContDiff.prodMk (contDiff_pi.2 fun i => ?_) (contDiff_pi.2 fun i => ?_)
      · exact (contDiff_const.mul ((contDiff_apply ℝ ℝ i).comp contDiff_fst)).add
          (contDiff_const.mul (contDiff_const.inner ℝ ((contDiff_apply ℝ Space i).comp contDiff_snd)))
      · exact ((contDiff_apply ℝ Space i).comp contDiff_snd).add (((contDiff_const.mul
          (contDiff_const.inner ℝ ((contDiff_apply ℝ Space i).comp contDiff_snd))).sub
          (contDiff_const.mul ((contDiff_apply ℝ ℝ i).comp contDiff_fst))).smul contDiff_const)
    obtain ⟨r0, hr0⟩ : ∃ r0, Function.Injective (R r0 x).1 := by
      have h1 : ∀ᶠ r in 𝓝[≠] (0 : ℝ), ∀ i j : Fin n, i ≠ j → (R r x).1 i - (R r x).1 j ≠ 0 := by
        simp only [eventually_all]
        intro i j hij
        refine (turn_near (p := x.1 i - x.1 j) (q := inner ℝ e (x.2 i) - inner ℝ e (x.2 j)) ?_ 0).mono
          fun r hr h => hr ?_
        · rintro ⟨h1, h2⟩
          exact hee ⟨(i, j), hij, sub_eq_zero.1 h1⟩ (by rw [inner_sub_right]; exact h2)
        · rw [← h]; simp only [R]; ring
      obtain ⟨r, hr⟩ := h1.exists
      exact ⟨r, fun i j h => by_contra fun hij => hr i j hij (sub_eq_zero.2 h)⟩
    obtain ⟨σ, hσ⟩ := sorted hr0
    let W : Set ((Fin n → ℝ) × (Fin n → Space)) := {p | StrictMono ((R r0 p).1 ∘ σ)}
    have hW : IsOpen W := (open_sorted σ).preimage (hRs r0).continuous
    let F : (Fin n → ℝ) × (Fin n → Space) → ℂ := fun p =>
      ∑ j, c j r0 * g (q j ∘ σ) ((R r0 p).1 ∘ σ, (R r0 p).2 ∘ σ)
    have hF : ContDiffOn ℝ ∞ F W := by
      refine ContDiffOn.sum fun j _ => contDiffOn_const.mul ?_
      exact (hs (q j ∘ σ)).comp (((hperm σ).comp (hRs r0)).contDiffOn) fun p hp => hp
    refine ⟨W, hW, hσ, F, hF, ?_⟩
    -- equality at points in general position
    have hgenq : ∀ y ∈ W ∩ T, (∀ i j k l : Fin n, i ≠ j → k ≠ l → ¬ (i = k ∧ j = l ∨ i = l ∧ j = k) →
        (y.1 i - y.1 j) * (inner ℝ e (y.2 k) - inner ℝ e (y.2 l)) -
          (y.1 k - y.1 l) * (inner ℝ e (y.2 i) - inner ℝ e (y.2 j)) ≠ 0) → F y = S l y := by
      intro y hy hyg
      have hcomm : ∀ (τ : Equiv.Perm (Fin n)) (a b : ℝ), a ≤ b →
          (∀ r ∈ Icc a b, StrictMono ((R r y).1 ∘ τ)) →
          ∑ j, c j a * g (q j ∘ τ) ((R a y).1 ∘ τ, (R a y).2 ∘ τ) =
            ∑ j, c j b * g (q j ∘ τ) ((R b y).1 ∘ τ, (R b y).2 ∘ τ) := fun τ a b hab h =>
        (hr τ (y.1 ∘ τ, y.2 ∘ τ)).2 (fun r => ((R r y).1 ∘ τ, (R r y).2 ∘ τ)) (fun r => rfl) a b hab h
      have hk := cross hs hsw hS he hc (p := y) (R := fun r => R r y) (fun r => rfl) hcomm hy.2 hyg
      have h1 := line_const (h := fun r => ∑ j, c j r * S (q j) (R r y)) (fun s => (hk s).2)
        (a := 0) (b := r0) ((hk 0).1 (by simp only [hR0]; exact hy.2)) ((hk r0).1 (sorted_inj hy.1))
      obtain ⟨τ, hτ⟩ := sorted hy.2
      have h2 : ∑ j, c j 0 * S (q j) (R 0 y) = S l y := by
        rw [hS l y τ hτ, ← (hr τ (y.1 ∘ τ, y.2 ∘ τ)).1 hτ]
        exact Finset.sum_congr rfl fun j _ => by rw [hR0, hS _ y τ hτ]
      have h3 : F y = ∑ j, c j r0 * S (q j) (R r0 y) :=
        Finset.sum_congr rfl fun j _ => by rw [hS _ _ σ hy.1]
      rw [h3, ← h2]; exact h1.symm
    intro y hy
    have hTo : IsOpen T := by
      have : T = ⋃ σ : Equiv.Perm (Fin n), {p | StrictMono (p.1 ∘ σ)} := by
        ext p; rw [mem_iUnion]
        exact ⟨fun h => sorted h, fun ⟨σ, h⟩ => sorted_inj h⟩
      rw [this]; exact isOpen_iUnion fun σ => open_sorted σ
    obtain ⟨D, hD1, hD2⟩ : ∃ D : Set ((Fin n → ℝ) × (Fin n → Space)), (𝓝[D] y).NeBot ∧
        ∀ z ∈ D, z ∈ W ∩ T → F z = S l z :=
      ⟨_, mem_closure_iff_nhdsWithin_neBot.1 (gen_dense (n := n) he y), fun z hz hz1 => hgenq z hz1 hz⟩
    have h1 : Tendsto F (𝓝[D] y) (𝓝 (F y)) :=
      ((hF.continuousOn.continuousAt (hW.mem_nhds hy.1)).tendsto).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (S l) (𝓝[D] y) (𝓝 (S l y)) :=
      ((hScont l y hy.2).tendsto).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((hW.inter hTo).mem_nhds hy)] with z hz hz1
    exact (hD2 z hz hz1).symm
  have hA := fun l => assembly hTU (fun x _ => hNB x) (hloc l)
  refine ⟨fun l => extendFrom T (S l), fun l p hp => ?_, fun l p hp π => ?_, fun l => (hA l).1⟩
  · change g l p = extendFrom T (S l) p
    rw [(hA l).2.1 p hp.injective, hS l p (Equiv.refl _) hp]; rfl
  · have hpU : ((p.1 ∘ π, p.2 ∘ π) : (Fin n → ℝ) × (Fin n → Space)) ∈ U := fun i j h1 h2 =>
      π.injective (hp _ _ h1 h2)
    have h1 := (hA (l ∘ π)).2.2 _ hpU
    have h2 : Tendsto (fun x : (Fin n → ℝ) × (Fin n → Space) =>
        ((x.1 ∘ π, x.2 ∘ π) : (Fin n → ℝ) × (Fin n → Space))) (𝓝[T] p) (𝓝[T] (p.1 ∘ π, p.2 ∘ π)) :=
      tendsto_nhdsWithin_iff.2 ⟨((hperm π).continuous.tendsto p).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with x hx
        have h4 : Function.Injective x.1 := hx
        exact h4.comp π.injective⟩
    have := hNB p
    refine tendsto_nhds_unique ((h1.comp h2).congr' ?_) ((hA l).2.2 p hp)
    filter_upwards [self_mem_nhdsWithin] with x hx
    obtain ⟨τ, hτ⟩ := sorted hx
    have h3 : StrictMono ((x.1 ∘ π) ∘ (τ.trans π.symm)) := by
      have : (x.1 ∘ π) ∘ (τ.trans π.symm) = x.1 ∘ τ := by ext i; simp
      rw [this]; exact hτ
    simp only [Function.comp_apply]
    rw [hS l x τ hτ, hS (l ∘ π) (x.1 ∘ π, x.2 ∘ π) (τ.trans π.symm) h3]
    congr 1
    · ext i; simp
    · refine Prod.ext ?_ ?_ <;> · ext i; simp


/-- Tempered continuation to the ordered tube, smooth in all variables. -/
def H1 : Prop :=
  ∀ (H : HilbertSpace) (L : FieldLabels) (T : WightmanTheory H L), T.Axioms → T.fields.Faithful →
    (∃ V : ℕ → Submodule ℂ L.carrier, (∀ d, FiniteDimensional ℂ (V d)) ∧ ∀ l, ∃ d, l ∈ V d) →
    (∀ n (l : Fin n → L.carrier), ∃ (A : ℝ) (j : ℕ), ∀ f : Fin n → YangMills.TestFunction,
      ‖T.fields.vacuumExpectation l f‖ ≤
        A * ∏ i, (Finset.Iic (j, j)).sup (schwartzSeminormFamily ℂ Spacetime ℂ) (f i)) →
    ∃ G : ∀ n, (Fin n → L.carrier) → (Fin n → ℂ) → (Fin n → Space) → ℂ,
    (∀ n (l : Fin n → L.carrier) (X : Fin n → Space),
      DifferentiableOn ℂ (fun z => G n l z X) (Hierarchy.orderedTube n)) ∧
    (∀ n (l : Fin n → L.carrier), ContDiffOn ℝ ∞ (fun p : (Fin n → ℂ) × (Fin n → Space) =>
      G n l p.1 p.2) (Hierarchy.orderedTube n ×ˢ univ)) ∧
    (∀ n (l : Fin n → L.carrier), ∃ (A : ℝ) (K : ℕ), ∀ (z : Fin n → ℂ), ∀ δ ∈ Ioc (0 : ℝ) 1,
      (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X : Fin n → Space,
        ‖G n l z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K) ∧
    (∀ n (l : Fin n → L.carrier) (height : Fin n → ℝ), StrictMono height →
      ∀ tests : Fin n → YangMills.TestFunction,
      Tendsto (fun r => ∫ x : Points n, G n l (Hierarchy.complexShift r height x)
        (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) (𝓝[>] 0)
        (𝓝 (T.fields.vacuumExpectation l tests)))

/-- Rotations of a time and a space direction. -/
def H2 : Prop :=
  ∀ (H : HilbertSpace) (L : FieldLabels) (T : WightmanTheory H L), T.Axioms → T.fields.Faithful →
    (∃ V : ℕ → Submodule ℂ L.carrier, (∀ d, FiniteDimensional ℂ (V d)) ∧ ∀ l, ∃ d, l ∈ V d) →
    ∀ G : ∀ n, (Fin n → L.carrier) → (Fin n → ℂ) → (Fin n → Space) → ℂ,
    (∀ n (l : Fin n → L.carrier) (X : Fin n → Space),
      DifferentiableOn ℂ (fun z => G n l z X) (Hierarchy.orderedTube n)) →
    (∀ n (l : Fin n → L.carrier), ContDiffOn ℝ ∞ (fun p : (Fin n → ℂ) × (Fin n → Space) =>
      G n l p.1 p.2) (Hierarchy.orderedTube n ×ˢ univ)) →
    (∀ n (l : Fin n → L.carrier), ∃ (A : ℝ) (K : ℕ), ∀ (z : Fin n → ℂ), ∀ δ ∈ Ioc (0 : ℝ) 1,
      (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X : Fin n → Space,
        ‖G n l z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K) →
    (∀ n (l : Fin n → L.carrier) (height : Fin n → ℝ), StrictMono height →
      ∀ tests : Fin n → YangMills.TestFunction,
      Tendsto (fun r => ∫ x : Points n, G n l (Hierarchy.complexShift r height x)
        (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) (𝓝[>] 0)
        (𝓝 (T.fields.vacuumExpectation l tests))) →
    ∀ n (l : Fin n → L.carrier) (e : Space), ‖e‖ = 1 →
    ∃ (m : ℕ) (c : Fin m → ℝ → ℂ) (q : Fin m → Fin n → L.carrier), (∀ j, Continuous (c j)) ∧
    ∀ (σ : Equiv.Perm (Fin n)) (t : Fin n → ℝ) (X : Fin n → Space),
      (StrictMono t → ∑ j, c j 0 * G n (q j ∘ σ) (fun i => t i * Complex.I) X =
        G n (l ∘ σ) (fun i => t i * Complex.I) X) ∧
      ∀ (s : ℝ → Fin n → ℝ) (Y : ℝ → Fin n → Space),
      (∀ r i, s r i = Real.cos r * t i + Real.sin r * inner ℝ e (X i)) →
      (∀ r i, Y r i = X i + ((Real.cos r - 1) * inner ℝ e (X i) - Real.sin r * t i) • e) →
      ∀ a b, a ≤ b → (∀ r ∈ Icc a b, StrictMono (s r)) →
        ∑ j, c j a * G n (q j ∘ σ) (fun i => s a i * Complex.I) (Y a) =
          ∑ j, c j b * G n (q j ∘ σ) (fun i => s b i * Complex.I) (Y b)

/-- Interchange of two neighbours at equal times. -/
def H3 : Prop :=
  ∀ (H : HilbertSpace) (L : FieldLabels) (T : WightmanTheory H L), T.Axioms →
    ∀ G : ∀ n, (Fin n → L.carrier) → (Fin n → ℂ) → (Fin n → Space) → ℂ,
    (∀ n (l : Fin n → L.carrier) (X : Fin n → Space),
      DifferentiableOn ℂ (fun z => G n l z X) (Hierarchy.orderedTube n)) →
    (∀ n (l : Fin n → L.carrier), ContDiffOn ℝ ∞ (fun p : (Fin n → ℂ) × (Fin n → Space) =>
      G n l p.1 p.2) (Hierarchy.orderedTube n ×ˢ univ)) →
    (∀ n (l : Fin n → L.carrier), ∃ (A : ℝ) (K : ℕ), ∀ (z : Fin n → ℂ), ∀ δ ∈ Ioc (0 : ℝ) 1,
      (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X : Fin n → Space,
        ‖G n l z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K) →
    (∀ n (l : Fin n → L.carrier) (height : Fin n → ℝ), StrictMono height →
      ∀ tests : Fin n → YangMills.TestFunction,
      Tendsto (fun r => ∫ x : Points n, G n l (Hierarchy.complexShift r height x)
        (Hierarchy.spatialPoints x) * Hierarchy.tensorTest tests x) (𝓝[>] 0)
        (𝓝 (T.fields.vacuumExpectation l tests))) →
    ∀ n (l : Fin n → L.carrier) (i j : Fin n), i.val + 1 = j.val →
    ∀ p : (Fin n → ℝ) × (Fin n → Space),
      (∀ a b, a < b → ¬ (a = i ∧ b = j) → p.1 a < p.1 b) → p.1 i = p.1 j → p.2 i ≠ p.2 j →
    ∃ w, Tendsto (fun p : (Fin n → ℝ) × (Fin n → Space) => G n l (fun k => p.1 k * Complex.I) p.2)
        (𝓝[{p | StrictMono p.1}] p) (𝓝 w) ∧
      Tendsto (fun p : (Fin n → ℝ) × (Fin n → Space) => G n (l ∘ Equiv.swap i j)
        (fun k => p.1 (Equiv.swap i j k) * Complex.I) (p.2 ∘ Equiv.swap i j))
        (𝓝[{p | StrictMono (p.1 ∘ Equiv.swap i j)}] p) (𝓝 w)

/-- A joint seminorm bound for the vacuum expectation values. -/
def H4 : Prop :=
  ∀ (H : HilbertSpace) (L : FieldLabels) (T : WightmanTheory H L), T.Axioms →
    ∀ n (l : Fin n → L.carrier), ∃ (A : ℝ) (j : ℕ), ∀ f : Fin n → YangMills.TestFunction,
      ‖T.fields.vacuumExpectation l f‖ ≤
        A * ∏ i, (Finset.Iic (j, j)).sup (schwartzSeminormFamily ℂ Spacetime ℂ) (f i)

theorem main : H1 → H2 → H3 → H4 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 g C T hR
  have hV : ∃ V : ℕ → Submodule ℂ T.labels.carrier,
      (∀ d, FiniteDimensional ℂ (V d)) ∧ ∀ l, ∃ d, l ∈ V d :=
    ⟨fun d => LinearMap.range (T.toLabel d), fun d => inferInstance, fun l => by
      obtain ⟨a, rfl⟩ := hR.covers l
      exact ⟨a.1, a.2, rfl⟩⟩
  obtain ⟨G, ha, hsm, hg, hb⟩ := h1 T.H T.labels T.theory hR.wightman hR.faithful hV
    (h4 T.H T.labels T.theory hR.wightman)
  obtain ⟨S, hr, hs, hc⟩ : ∃ S : ∀ n, (Fin n → T.labels.carrier) → Points n → ℂ,
      (∀ n (l : Fin n → T.labels.carrier) (x : Points n), StrictMono (fun i => time (x i)) →
        G n l (Hierarchy.imaginaryTimes x) (Hierarchy.spatialPoints x) = S n l x) ∧
      (∀ n (l : Fin n → T.labels.carrier), ∀ x ∈ WilsonFamily.separated n, ∀ π : Equiv.Perm (Fin n),
        S n (l ∘ π) (WithLp.toLp 2 (x.ofLp ∘ π)) = S n l x) ∧
      ∀ n (l : Fin n → T.labels.carrier), ContDiffOn ℝ ∞ (S n l) (WilsonFamily.separated n) := by
    have hcore := fun n => core (n := n) (fun (l : Fin n → T.labels.carrier) p =>
        G n l (fun k => p.1 k * Complex.I) p.2)
      (fun l => by
        refine (hsm n l).comp (g := fun p : (Fin n → ℂ) × (Fin n → Space) => G n l p.1 p.2)
          (f := fun p : (Fin n → ℝ) × (Fin n → Space) => ((fun k => (p.1 k : ℂ) * Complex.I), p.2))
          (ContDiff.contDiffOn ?_) fun p hp => ⟨?_, mem_univ _⟩
        · exact (contDiff_pi.2 fun i => (Complex.ofRealCLM.contDiff.comp
            ((contDiff_apply ℝ ℝ i).comp contDiff_fst)).mul contDiff_const).prodMk contDiff_snd
        · change StrictMono fun k => ((p.1 k : ℂ) * Complex.I).im
          simpa using hp)
      (fun l e he => by
        obtain ⟨m, c, q, hc, h⟩ := h2 T.H T.labels T.theory hR.wightman hR.faithful hV G ha hsm hg hb n l e he
        exact ⟨m, c, q, hc, fun σ p => ⟨(h σ p.1 p.2).1, fun R hRr => (h σ p.1 p.2).2
          (fun r => (R r).1) (fun r => (R r).2) (fun r i => by rw [hRr]) (fun r i => by rw [hRr])⟩⟩)
      (fun l i j hij p => h3 T.H T.labels T.theory hR.wightman G ha hsm hg hb n l i j hij p)
    choose S hr hs hc using hcore
    have hsep : ∀ n, ∀ x ∈ WilsonFamily.separated n, ∀ i j : Fin n,
        time (x i) = time (x j) → spatial (x i) = spatial (x j) → i = j := by
      intro n x hx i j h1 h2
      refine (show Function.Injective x.ofLp from hx) (PiLp.ext fun a => ?_)
      refine Fin.lastCases h1 (fun b => ?_) a
      exact congrArg (fun y : Space => y b) h2
    refine ⟨fun n l x => S n l (fun i => time (x i), fun i => spatial (x i)),
      fun n l x hx => hr n l (fun i => time (x i), fun i => spatial (x i)) hx,
      fun n l x hx π => hs n l (fun i => time (x i), fun i => spatial (x i)) (hsep n x hx) π,
      fun n l => ?_⟩
    refine (hc n l).comp (g := S n l) (f := fun x : Points n =>
      ((fun i => time (x i), fun i => spatial (x i)) : (Fin n → ℝ) × (Fin n → Space)))
      (ContDiff.contDiffOn ?_) fun x hx => hsep n x hx
    have hco : ∀ (i : Fin n) (a : Axis), ContDiff ℝ ∞ fun x : Points n => x i a := fun i a =>
      ((PiLp.proj 2 (fun _ : Axis => ℝ) a : Spacetime →L[ℝ] ℝ).comp
        (PiLp.proj 2 (fun _ : Fin n => Spacetime) i : Points n →L[ℝ] Spacetime)).contDiff
    exact (contDiff_pi.2 fun i => hco i _).prodMk
      (contDiff_pi.2 fun i => (contDiff_piLp 2).2 fun a => hco i _)
  let q : ∀ n, (Fin n → T.Tag) → Fin n → T.labels.carrier := fun n v i => T.toLabel (v i).1 (v i).2
  refine ⟨fun n v => S n (q n v), fun n v => G n (q n v), ?_, fun n v => hg n (q n v)⟩
  exact
    { wightman := hR.wightman
      faithful := hR.faithful
      injective := hR.injective
      acts := hR.acts
      covers := hR.covers
      represents := hR.represents
      normalized := hR.normalized
      fullSupport := hR.fullSupport
      permutation := fun _ {n} a x hx π => hs n (q n a) x hx π
      smooth := fun _ {n} a => hc n (q n a)
      characterContinuity := fun _ _ _ => continuous_const
      mixture := fun {n} a x _ => by
        haveI := hR.normalized
        change (∫ _, S n (q n a) x ∂T.phaseMeasure) = S n (q n a) x
        rw [integral_const, probReal_univ, one_smul]
      analytic := fun {n} v X => ha n (q n v) X
      root := fun {n} v x h => hr n (q n v) x h
      boundary := fun {n} v height h tests => hb n (q n v) height h tests }

end

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1_H1_R2
