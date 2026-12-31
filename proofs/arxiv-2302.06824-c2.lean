import OMAStatements.S_arxiv_2302_06824_c2
import Mathlib

namespace OMA.CTLS

section prob
open MeasureTheory ProbabilityTheory Filter Topology

lemma sum_div_sq (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ n : ℕ, ∑ i ∈ Finset.range n, a i ≤ C * n) (n : ℕ) :
    ∑ i ∈ Finset.range n, a i / ((i : ℝ) + 1) ^ 2 ≤
      (∑ i ∈ Finset.range n, a i) / ((n : ℝ) + 1) ^ 2 + 2 * C * (1 - 1 / ((n : ℝ) + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 := h (n + 1)
    have h2 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h3 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    set b := ∑ i ∈ Finset.range (n + 1), a i with hb
    have hb' : ∑ i ∈ Finset.range n, a i = b - a n := by
      rw [hb, Finset.sum_range_succ]; ring
    rw [hb'] at ih
    push_cast at h1 ⊢
    have h4 : b * (1 / ((n : ℝ) + 1) ^ 2 - 1 / ((n : ℝ) + 2) ^ 2) ≤
        (C * (n + 1)) * (1 / ((n : ℝ) + 1) ^ 2 - 1 / ((n : ℝ) + 2) ^ 2) := by
      apply mul_le_mul_of_nonneg_right h1
      rw [sub_nonneg]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    have h5 : (C * ((n : ℝ) + 1)) * (1 / ((n : ℝ) + 1) ^ 2 - 1 / ((n : ℝ) + 2) ^ 2) ≤
        2 * C * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) := by
      have : 2 * C * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) -
        (C * ((n : ℝ) + 1)) * (1 / ((n : ℝ) + 1) ^ 2 - 1 / ((n : ℝ) + 2) ^ 2) =
          C / ((n + 1) * (n + 2) ^ 2) := by
        field_simp
        ring
      have h6 : 0 ≤ C / (((n : ℝ) + 1) * (n + 2) ^ 2) := by positivity
      linarith
    have e : (n : ℝ) + 1 + 1 = n + 2 := by ring
    rw [e]
    have e2 : (b - a n) / ((n : ℝ) + 1) ^ 2 + a n / ((n : ℝ) + 1) ^ 2 = b * (1 / ((n : ℝ) + 1) ^ 2) := by
      ring
    have e3 : b / ((n : ℝ) + 2) ^ 2 = b * (1 / ((n : ℝ) + 2) ^ 2) := by ring
    rw [e3]
    nlinarith

lemma sum_div_sq' (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ n : ℕ, ∑ i ∈ Finset.range n, a i ≤ C * n) (n : ℕ) :
    ∑ i ∈ Finset.range n, a i / ((i : ℝ) + 1) ^ 2 ≤ 3 * C := by
  refine (sum_div_sq a ha C hC h n).trans ?_
  have h2 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : (∑ i ∈ Finset.range n, a i) / ((n : ℝ) + 1) ^ 2 ≤ C := by
    rw [div_le_iff₀ (by positivity)]
    refine (h n).trans ?_
    apply mul_le_mul_of_nonneg_left _ hC
    have : (0 : ℝ) ≤ n := by positivity
    nlinarith
  have h3 : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  nlinarith

/-- Kronecker's lemma for the weights `i + 1`. -/
lemma kronecker (x : ℕ → ℝ) (s : ℝ)
    (h : Tendsto (fun n => ∑ i ∈ Finset.range n, x i / ((i : ℝ) + 1)) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, x i) atTop (𝓝 0) := by
  set S : ℕ → ℝ := fun n => ∑ i ∈ Finset.range n, x i / ((i : ℝ) + 1) with hS
  have h1 : ∀ n : ℕ, ∑ i ∈ Finset.range n, x i = n * S n - ∑ i ∈ Finset.range n, S i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ n]
      have : S (n + 1) = S n + x n / ((n : ℝ) + 1) := by simp [hS, Finset.sum_range_succ]
      rw [this]
      have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
      ring
  have h2 := h.sub h.cesaro
  rw [sub_self] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := by positivity
  rw [h1 n]
  field_simp

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Lemma 1 of the paper (Kolmogorov): weighted averages of independent centered variables with
bounded variances vanish almost surely when the weights are bounded in quadratic mean. -/
lemma weighted_slln (a : ℕ → ℝ) (e : ℕ → Ω → ℝ) (C V : ℝ) (hC : 0 ≤ C)
    (h : ∀ n : ℕ, ∑ i ∈ Finset.range n, a i ^ 2 ≤ C * n)
    (hm : ∀ i, StronglyMeasurable (e i)) (hi : iIndepFun e μ) (hL : ∀ i, MemLp (e i) 2 μ)
    (h0 : ∀ i, ∫ ω, e i ω ∂μ = 0) (hV : ∀ i, Var[e i; μ] ≤ V) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, a i * e i ω) atTop (𝓝 0) := by
  set c : ℕ → ℝ := fun i => a i / ((i : ℝ) + 1) with hc
  set f : ℕ → Ω → ℝ := fun n ω => ∑ i ∈ Finset.range n, c i * e i ω with hf
  have hV0 : 0 ≤ V := (variance_nonneg _ _).trans (hV 0)
  have hfm : ∀ n, StronglyMeasurable (f n) := fun n =>
    Finset.stronglyMeasurable_fun_sum _ fun i _ => (hm i).const_mul _
  have hfL : ∀ n, MemLp (f n) 2 μ := fun n => memLp_finset_sum _ fun i _ => (hL i).const_mul _
  have hf0 : ∀ n, ∫ ω, f n ω ∂μ = 0 := by
    intro n
    rw [integral_finset_sum _ fun i _ => ((hL i).const_mul _).integrable one_le_two]
    simp [integral_const_mul, h0]
  -- the filtration
  let F : Filtration ℕ mΩ :=
    { seq := fun n => ⨆ i ∈ Set.Iio n, MeasurableSpace.comap (e i) inferInstance
      mono' := by
        intro m n hmn
        exact biSup_mono fun i hi => lt_of_lt_of_le hi hmn
      le' := fun n => iSup₂_le fun i _ => (hm i).measurable.comap_le }
  have hFe : ∀ i n, i < n → StronglyMeasurable[F n] (e i) := by
    intro i n hin
    apply Measurable.stronglyMeasurable
    rw [measurable_iff_comap_le]
    exact le_iSup₂_of_le i hin le_rfl
  have hmart : Martingale f F μ := by
    refine martingale_nat ?_ (fun n => (hfL n).integrable one_le_two) ?_
    · intro n
      exact Finset.stronglyMeasurable_fun_sum _ fun i hi =>
        (hFe i n (Finset.mem_range.mp hi)).const_mul _
    · intro n
      have e1 : f (n + 1) = f n + fun ω => c n * e n ω := by
        funext ω; simp [hf, Finset.sum_range_succ]
      have hint : Integrable (fun ω => c n * e n ω) μ := ((hL n).const_mul _).integrable one_le_two
      have hind : Indep (MeasurableSpace.comap (e n) inferInstance) (F n) μ := by
        have := indep_iSup_of_disjoint (m := fun i => MeasurableSpace.comap (e i) inferInstance)
          (fun i => (hm i).measurable.comap_le) hi (S := {n}) (T := Set.Iio n) (by simp)
        change Indep _ (⨆ i ∈ Set.Iio n, MeasurableSpace.comap (e i) inferInstance) μ
        simpa using this
      have h1 : μ[fun ω => c n * e n ω | F n] =ᵐ[μ] fun _ => 0 := by
        have := condExp_indep_eq (μ := μ) (f := fun ω => c n * e n ω) (hm n).measurable.comap_le
          (F.le n) (((comap_measurable (e n)).const_mul (c n)).stronglyMeasurable) hind
        refine this.trans ?_
        simp [integral_const_mul, h0]
      have h2 : μ[f n | F n] = f n := condExp_of_stronglyMeasurable (F.le n)
        (Finset.stronglyMeasurable_fun_sum _ fun i hi =>
        (hFe i n (Finset.mem_range.mp hi)).const_mul _) ((hfL n).integrable one_le_two)
      rw [e1]
      refine EventuallyEq.symm ((condExp_add ((hfL n).integrable one_le_two) hint _).trans ?_)
      filter_upwards [h1] with ω hω
      simp [h2, hω]
  have hvar : ∀ n, ∫ ω, f n ω ^ 2 ∂μ ≤ 3 * C * V := by
    intro n
    have e1 : ∫ ω, f n ω ^ 2 ∂μ = Var[f n; μ] := by
      rw [variance_of_integral_eq_zero (hfm n).aestronglyMeasurable.aemeasurable (hf0 n)]
    have e2 : Var[f n; μ] = ∑ i ∈ Finset.range n, Var[fun ω => c i * e i ω; μ] := by
      have : f n = ∑ i ∈ Finset.range n, fun ω => c i * e i ω := by
        funext ω; simp [hf]
      rw [this]
      refine IndepFun.variance_sum (fun i _ => (hL i).const_mul _) ?_
      intro i _ j _ hij
      exact (hi.indepFun hij).comp (measurable_const_mul (c i)) (measurable_const_mul (c j))
    rw [e1, e2]
    calc ∑ i ∈ Finset.range n, Var[fun ω => c i * e i ω; μ]
        ≤ ∑ i ∈ Finset.range n, (a i ^ 2 / ((i : ℝ) + 1) ^ 2) * V := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [variance_const_mul, hc]
          simp only [div_pow]
          exact mul_le_mul_of_nonneg_left (hV i) (by positivity)
      _ = (∑ i ∈ Finset.range n, (a i ^ 2 / ((i : ℝ) + 1) ^ 2)) * V := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (sum_div_sq' (fun i => a i ^ 2) (fun i => sq_nonneg _) C hC h n) hV0
  have hbdd : ∀ n, eLpNorm (f n) 1 μ ≤ (Real.toNNReal (1 + 3 * C * V) : ENNReal) := by
    intro n
    rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm
      ((hfL n).integrable one_le_two)]
    apply ENNReal.ofReal_le_ofReal
    calc ∫ ω, ‖f n ω‖ ∂μ ≤ ∫ ω, (1 + f n ω ^ 2) ∂μ := by
          refine integral_mono ((hfL n).integrable one_le_two).norm
            ((integrable_const _).add (hfL n).integrable_sq) fun ω => ?_
          simp only [Real.norm_eq_abs]
          nlinarith [sq_nonneg (|f n ω| - 1), sq_abs (f n ω), abs_nonneg (f n ω)]
      _ = 1 + ∫ ω, f n ω ^ 2 ∂μ := by
          rw [integral_add (integrable_const _) (hfL n).integrable_sq]; simp
      _ ≤ _ := by linarith [hvar n]
  filter_upwards [hmart.submartingale.exists_ae_tendsto_of_bdd hbdd] with ω hω
  obtain ⟨s, hs⟩ := hω
  apply kronecker _ s
  refine hs.congr fun n => ?_
  simp only [hf, hc]
  exact Finset.sum_congr rfl fun i _ => by ring

end prob

section prob2
open MeasureTheory ProbabilityTheory Filter Topology Matrix OMA.S_arxiv_2302_06824_c2

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma weighted_slln' (a : ℕ → ℝ) (e : ℕ → Ω → ℝ) (C V : ℝ) (hC : 0 ≤ C)
    (h : ∀ n : ℕ, ∑ i ∈ Finset.range n, a i ^ 2 ≤ C * n)
    (hi : iIndepFun e μ) (hL : ∀ i, MemLp (e i) 2 μ)
    (h0 : ∀ i, ∫ ω, e i ω ∂μ = 0) (hV : ∀ i, Var[e i; μ] ≤ V) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, a i * e i ω) atTop (𝓝 0) := by
  have hae : ∀ i, e i =ᵐ[μ] (hL i).1.mk (e i) := fun i => (hL i).1.ae_eq_mk
  have := weighted_slln (μ := μ) a (fun i => (hL i).1.mk (e i)) C V hC h
    (fun i => (hL i).1.stronglyMeasurable_mk) (hi.congr hae)
    (fun i => (memLp_congr_ae (hae i)).mp (hL i))
    (fun i => by rw [← h0 i]; exact integral_congr_ae (hae i).symm)
    (fun i => by rw [← variance_congr (hae i)]; exact hV i)
  filter_upwards [this, ae_all_iff.mpr hae] with ω h1 h2
  simpa [h2] using h1

variable {j k p l : ℕ} (M : OMA.S_arxiv_2302_06824_c2.Model μ j k p l)

lemma E_memLp (i : ℕ) (a) : MemLp (fun ω => M.E i ω a) 2 μ := by
  have h : IdentDistrib (fun ω => M.E i ω a) (fun ω => M.E 0 ω a) μ μ :=
    (M.ident i).comp (measurable_pi_apply a)
  exact h.memLp_iff.mpr (M.square_int a)

lemma E_cov (a b) : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
    M.E i ω a * M.E i ω b) atTop (𝓝 (if a = b then M.σ ^ 2 else 0)) := by
  have hg : Measurable (fun x : Fin p ⊕ Fin l → ℝ => x a * x b) :=
    (measurable_pi_apply a).mul (measurable_pi_apply b)
  have := strong_law_ae_real (μ := μ) (fun i ω => M.E i ω a * M.E i ω b)
    ((M.square_int a).integrable_mul (M.square_int b))
    (fun i i' hii => (M.indep.indepFun hii).comp hg hg)
    (fun i => (M.ident i).comp hg)
  rw [M.cov a b] at this
  filter_upwards [this] with ω h
  refine h.congr fun n => by rw [div_eq_inv_mul]

lemma E_cross (a : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ n : ℕ, ∑ i ∈ Finset.range n, a i ^ 2 ≤ C * n) (b) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, a i * M.E i ω b)
      atTop (𝓝 0) := by
  have hid : ∀ i, IdentDistrib (fun ω => M.E i ω b) (fun ω => M.E 0 ω b) μ μ := fun i =>
    (M.ident i).comp (measurable_pi_apply b)
  refine weighted_slln' (μ := μ) a (fun i ω => M.E i ω b) C (Var[fun ω => M.E 0 ω b; μ]) hC h
    (M.indep.comp (fun _ x => x b) fun _ => measurable_pi_apply b) (fun i => E_memLp M i b)
    (fun i => ?_) (fun i => (hid i).variance_eq.le)
  rw [(hid i).integral_eq, M.mean_zero]

lemma bdd_of_tendsto (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n) (T : ℝ)
    (h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, u i) atTop (𝓝 T)) :
    ∃ C, 0 ≤ C ∧ ∀ n : ℕ, ∑ i ∈ Finset.range n, u i ≤ C * n := by
  obtain ⟨C, hC⟩ := h.bddAbove_range
  refine ⟨max C 0, le_max_right _ _, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h1 := hC ⟨n, rfl⟩
  have h2 : (0 : ℝ) < n := by exact_mod_cast hn
  have h3 : ∑ i ∈ Finset.range n, u i = ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, u i) * n := by
    field_simp
  rw [h3]
  exact mul_le_mul_of_nonneg_right (h1.trans (le_max_left _ _)) h2.le

/-- Row `i` of `C̄₂`. -/
def low (i : ℕ) : (Fin k ⊕ Fin p) ⊕ Fin l → ℝ :=
  Sum.elim (Sum.elim (M.a₂₁ i) (M.a₂₂ i)) (Sum.elim (M.a₂₁ i) (M.a₂₂ i) ᵥ* M.X)

/-- Row `i` of the noise, with zeros in the exact columns. -/
def noi (i : ℕ) (ω : Ω) : (Fin k ⊕ Fin p) ⊕ Fin l → ℝ :=
  Sum.elim (Sum.elim 0 fun a => M.E i ω (Sum.inl a)) fun b => M.E i ω (Sum.inr b)

/-- The projection on the noisy columns. -/
def DD (k p l : ℕ) : Matrix ((Fin k ⊕ Fin p) ⊕ Fin l) ((Fin k ⊕ Fin p) ⊕ Fin l) ℝ :=
  diagonal (Sum.elim (Sum.elim 0 1) 1)

lemma lower_eq (m : ℕ) : M.lower m = of fun (i : Fin m) => low M i := by
  ext i s
  rcases s with (s | s) | s
  · rfl
  · rfl
  · simp only [Model.lower, Model.trueB₂, low, of_apply, fromCols_apply_inr, Sum.elim_inr,
      Matrix.mul_apply, Matrix.vecMul, dotProduct]
    refine Finset.sum_congr rfl fun t _ => ?_
    rcases t with t | t <;> rfl

/-- The observed `C₂ = [A₂₁ A₂₂ B₂]`. -/
def obs (m : ℕ) (ω : Ω) : Matrix (Fin m) ((Fin k ⊕ Fin p) ⊕ Fin l) ℝ :=
  fromCols (fromCols (M.A₂₁ m) (M.obsA₂₂ m ω)) (M.obsB₂ m ω)

lemma obs_eq (m : ℕ) (ω : Ω) : obs M m ω = of fun (i : Fin m) => low M i + noi M i ω := by
  have h := lower_eq M m
  ext i s
  have h1 := congrFun (congrFun h i) s
  rcases s with (s | s) | s
  · simp [obs, low, noi, Model.A₂₁]
  · simp [obs, low, noi, Model.obsA₂₂, Model.trueA₂₂]
  · simp only [Model.lower, fromCols_apply_inr] at h1
    simp only [obs, Model.obsB₂, fromCols_apply_inr, Matrix.add_apply, h1]
    simp [noi]

lemma noi_cov (a b) : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
    noi M i ω a * noi M i ω b) atTop (𝓝 (M.σ ^ 2 * DD k p l a b)) := by
  rcases a with (a | a) | a <;> rcases b with (b | b) | b <;>
    first
    | (refine Eventually.of_forall fun ω => ?_
       simp [noi, DD, diagonal_apply]
       done)
    | (simp only [noi, Sum.elim_inl, Sum.elim_inr]
       have := E_cov M
       first
       | (convert E_cov M (Sum.inl a) (Sum.inl b) using 4
          simp [DD, diagonal_apply])
       | (convert E_cov M (Sum.inl a) (Sum.inr b) using 4
          simp [DD, diagonal_apply])
       | (convert E_cov M (Sum.inr a) (Sum.inl b) using 4
          simp [DD, diagonal_apply])
       | (convert E_cov M (Sum.inr a) (Sum.inr b) using 4
          simp [DD, diagonal_apply]))

lemma noi_cross (a : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ n : ℕ, ∑ i ∈ Finset.range n, a i ^ 2 ≤ C * n) (b) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, a i * noi M i ω b)
      atTop (𝓝 0) := by
  rcases b with (b | b) | b
  · refine Eventually.of_forall fun ω => ?_
    simp [noi]
  · exact E_cross M a C hC h _
  · exact E_cross M a C hC h _

/-- The compressed Gram matrix of the observed rows converges almost surely. -/
lemma gram_tendsto {q : ℕ} (P : Matrix ((Fin k ⊕ Fin p) ⊕ Fin l) (Fin q) ℝ)
    (T : Matrix (Fin q) (Fin q) ℝ)
    (hT : Tendsto (fun m : ℕ => (m : ℝ)⁻¹ • (Pᵀ * (M.lower m)ᵀ * M.lower m * P)) atTop (𝓝 T)) :
    ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ => (m : ℝ)⁻¹ • ((obs M m ω * P)ᵀ * (obs M m ω * P))) atTop
      (𝓝 (T + M.σ ^ 2 • (Pᵀ * DD k p l * P))) := by
  set g : ℕ → Fin q → ℝ := fun i => low M i ᵥ* P with hg
  have hT' : ∀ s t, Tendsto (fun m : ℕ => (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, g i s * g i t) atTop
      (𝓝 (T s t)) := by
    intro s t
    have h1 := ((continuous_id.matrix_elem s t).tendsto T).comp hT
    refine h1.congr fun m => ?_
    have e1 : Pᵀ * (M.lower m)ᵀ * M.lower m * P = (M.lower m * P)ᵀ * (M.lower m * P) := by
      rw [transpose_mul]; simp only [Matrix.mul_assoc]
    simp only [Function.comp, id, Matrix.smul_apply, smul_eq_mul, e1]
    rw [Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range (fun i => g i s * g i t) m]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [transpose_apply, lower_eq]
    rfl
  have hcross : ∀ s b, ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      g i s * noi M i ω b) atTop (𝓝 0) := by
    intro s b
    obtain ⟨C, hC, h⟩ := bdd_of_tendsto (fun i => g i s ^ 2) (fun i => sq_nonneg _) (T s s)
      (by simpa only [sq] using hT' s s)
    exact noi_cross M _ C hC h b
  filter_upwards [ae_all_iff.mpr fun s => ae_all_iff.mpr (hcross s),
    ae_all_iff.mpr fun a => ae_all_iff.mpr (noi_cov M a)] with ω h1 h2
  refine tendsto_pi_nhds.2 fun s => tendsto_pi_nhds.2 fun t => ?_
  have e : ∀ m : ℕ, ((m : ℝ)⁻¹ • ((obs M m ω * P)ᵀ * (obs M m ω * P))) s t =
      (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, g i s * g i t +
      ∑ b, P b t * ((m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, g i s * noi M i ω b) +
      ∑ b, P b s * ((m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, g i t * noi M i ω b) +
      ∑ a, ∑ b, P a s * P b t * ((m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, noi M i ω a * noi M i ω b) := by
    intro m
    have e2 : ((obs M m ω * P)ᵀ * (obs M m ω * P)) s t = ∑ i ∈ Finset.range m,
        (g i s + ∑ a, noi M i ω a * P a s) * (g i t + ∑ b, noi M i ω b * P b t) := by
      rw [Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range (fun i =>
        (g i s + ∑ a, noi M i ω a * P a s) * (g i t + ∑ b, noi M i ω b * P b t)) m]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [transpose_apply, obs_eq]
      simp [hg, Matrix.mul_apply, Matrix.vecMul, dotProduct, add_mul, Finset.sum_add_distrib]
    rw [Matrix.smul_apply, smul_eq_mul, e2]
    have e3 : ∀ (v : Fin q) (w : ℕ → ℝ), ∑ b, P b v * ((m : ℝ)⁻¹ * ∑ i ∈ Finset.range m,
        w i * noi M i ω b) = (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, w i * ∑ b, noi M i ω b * P b v := by
      intro v w
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring
    have e4 : ∑ a, ∑ b, P a s * P b t * ((m : ℝ)⁻¹ * ∑ i ∈ Finset.range m,
        noi M i ω a * noi M i ω b) = (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m,
          (∑ a, noi M i ω a * P a s) * ∑ b, noi M i ω b * P b t := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [e3, e3, e4, ← mul_add, ← mul_add, ← mul_add, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
  simp only [e]
  have l2 := tendsto_finset_sum (Finset.univ) fun b (_ : b ∈ Finset.univ) =>
    (h1 s b).const_mul (P b t)
  have l3 := tendsto_finset_sum (Finset.univ) fun b (_ : b ∈ Finset.univ) =>
    (h1 t b).const_mul (P b s)
  have l4 := tendsto_finset_sum (Finset.univ) fun a (_ : a ∈ Finset.univ) =>
    tendsto_finset_sum (Finset.univ) fun b (_ : b ∈ Finset.univ) =>
    (h2 a b).const_mul (P a s * P b t)
  convert (((hT' s t).add l2).add l3).add l4 using 2
  simp only [mul_zero, Finset.sum_const_zero, add_zero, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  congr 1
  simp only [Matrix.mul_apply, transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

end prob2

section det
open Filter Topology Matrix
open scoped Matrix.Norms.Frobenius

variable {q l : ℕ}

/-- The quadratic form `tr(Uᵀ A U)`. -/
def Q (A : Matrix (Fin q) (Fin q) ℝ) (U : Matrix (Fin q) (Fin l) ℝ) : ℝ := trace (Uᵀ * A * U)

lemma Q_cont : Continuous fun x : Matrix (Fin q) (Fin q) ℝ × Matrix (Fin q) (Fin l) ℝ => Q x.1 x.2 := by
  unfold Q
  exact ((continuous_snd.matrix_transpose.matrix_mul continuous_fst).matrix_mul
    continuous_snd).matrix_trace

lemma Q_add (A B : Matrix (Fin q) (Fin q) ℝ) (U : Matrix (Fin q) (Fin l) ℝ) :
    Q (A + B) U = Q A U + Q B U := by
  simp [Q, Matrix.mul_add, Matrix.add_mul]

lemma Q_smul (r : ℝ) (A : Matrix (Fin q) (Fin q) ℝ) (U : Matrix (Fin q) (Fin l) ℝ) :
    Q (r • A) U = r * Q A U := by
  simp [Q]

lemma Q_hom (A : Matrix (Fin q) (Fin q) ℝ) (U : Matrix (Fin q) (Fin l) ℝ) (r : ℝ) :
    Q A (r • U) = r ^ 2 * Q A U := by
  simp [Q]; ring

lemma coer (A : Matrix (Fin q) (Fin q) ℝ)
    (hA : ∀ U : Matrix (Fin q) (Fin l) ℝ, U ≠ 0 → 0 < Q A U) :
    ∃ c > 0, ∀ᶠ B in 𝓝 A, ∀ U : Matrix (Fin q) (Fin l) ℝ, c * ‖U‖ ^ 2 ≤ Q B U := by
  have hK : IsCompact (Metric.sphere (0 : Matrix (Fin q) (Fin l) ℝ) 1) := isCompact_sphere _ _
  obtain ⟨c, hc, h⟩ := hK.exists_forall_le' (f := fun U => Q A U)
    (Q_cont.comp (Continuous.prodMk_right A)).continuousOn (a := 0) (fun U hU => hA U (by
      rintro rfl; simp at hU))
  refine ⟨c / 2, by positivity, ?_⟩
  have h1 : ∀ᶠ B in 𝓝 A, ∀ U ∈ Metric.sphere (0 : Matrix (Fin q) (Fin l) ℝ) 1, c / 2 < Q B U := by
    apply hK.eventually_forall_of_forall_eventually
    intro U hU
    exact (Q_cont.tendsto (A, U)).eventually (lt_mem_nhds (by linarith [h U hU] : c / 2 < Q A U))
  filter_upwards [h1] with B hB U
  by_cases hU : U = 0
  · subst hU; simp [Q]
  have hn : 0 < ‖U‖ := norm_pos_iff.mpr hU
  have := hB (‖U‖⁻¹ • U) (by simp [norm_smul, hn.ne'])
  rw [Q_hom] at this
  have e : Q B U = ‖U‖ ^ 2 * (‖U‖⁻¹ ^ 2 * Q B U) := by field_simp
  rw [e]
  nlinarith [sq_nonneg ‖U‖, pow_pos hn 2]

/-- The data of the limit problem. -/
structure Lim (T N : Matrix (Fin q) (Fin q) ℝ) (V : Matrix (Fin q) (Fin l) ℝ) : Prop where
  T_nonneg : ∀ U : Matrix (Fin q) (Fin l) ℝ, 0 ≤ Q T U
  pos : ∀ s : ℝ, 0 < s → ∀ U : Matrix (Fin q) (Fin l) ℝ, U ≠ 0 → 0 < Q (T + s • N) U
  V_mem : Vᵀ * N * V = 1
  V_zero : Q T V = 0

lemma Q_mem {N : Matrix (Fin q) (Fin q) ℝ} {U : Matrix (Fin q) (Fin l) ℝ} (h : Uᵀ * N * U = 1) :
    Q N U = l := by simp [Q, h]

/-- Minimizers exist for all large `m`. -/
lemma exists_min {T N : Matrix (Fin q) (Fin q) ℝ} {V : Matrix (Fin q) (Fin l) ℝ} (L : Lim T N V)
    (s : ℝ) (hs : 0 ≤ s) (A : ℕ → Matrix (Fin q) (Fin q) ℝ)
    (hA : Tendsto A atTop (𝓝 (T + s • N))) :
    ∀ᶠ m in atTop, ∃ U : Matrix (Fin q) (Fin l) ℝ, Uᵀ * N * U = 1 ∧
      ∀ U' : Matrix (Fin q) (Fin l) ℝ, U'ᵀ * N * U' = 1 → Q (A m) U ≤ Q (A m) U' := by
  obtain ⟨c, hc, h⟩ := coer (l := l) (T + (s + 1) • N) (L.pos (s + 1) (by linarith))
  have hH : Tendsto (fun m => A m + N) atTop (𝓝 (T + (s + 1) • N)) := by
    have := hA.add_const N
    rwa [add_assoc, show s • N + N = (s + 1) • N by module] at this
  filter_upwards [hH.eventually h] with m hm
  set S : Set (Matrix (Fin q) (Fin l) ℝ) := {U | Uᵀ * N * U = 1 ∧ c * ‖U‖ ^ 2 ≤ Q (A m + N) V}
  have hcl : IsClosed S := by
    apply IsClosed.inter
    · exact isClosed_eq ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul
        continuous_id) continuous_const
    · exact isClosed_le (continuous_const.mul (continuous_norm.pow 2)) continuous_const
  have hbd : Bornology.IsBounded S := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨Q (A m + N) V / c + 1, fun U hU => ?_⟩
    have h1 : ‖U‖ ^ 2 ≤ Q (A m + N) V / c := by
      rw [le_div_iff₀ hc]; linarith [hU.2]
    nlinarith [sq_nonneg (‖U‖ - 1), norm_nonneg U]
  have hcp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hcl hbd
  obtain ⟨U, hU, hmin⟩ := hcp.exists_isMinOn (f := fun U => Q (A m) U) ⟨V, L.V_mem, hm V⟩
    (Q_cont.comp (Continuous.prodMk_right (A m))).continuousOn
  refine ⟨U, hU.1, fun U' hU' => ?_⟩
  by_cases h2 : U' ∈ S
  · exact hmin h2
  · have h3 : Q (A m + N) V < c * ‖U'‖ ^ 2 := by
      by_contra h4
      exact h2 ⟨hU', not_lt.mp h4⟩
    have h4 := hmin (show V ∈ S from ⟨L.V_mem, hm V⟩)
    have h5 := hm U'
    simp only [Q_add, Q_mem hU', Q_mem L.V_mem, Set.mem_setOf_eq] at h3 h4 h5
    linarith

/-- Near-minimizers accumulate only at zeros of the limit form. -/
lemma key {T N : Matrix (Fin q) (Fin q) ℝ} {V : Matrix (Fin q) (Fin l) ℝ} (L : Lim T N V)
    (s : ℝ) (hs : 0 ≤ s) (A : ℕ → Matrix (Fin q) (Fin q) ℝ)
    (hA : Tendsto A atTop (𝓝 (T + s • N))) (U : ℕ → Matrix (Fin q) (Fin l) ℝ)
    (hU : ∀ᶠ m in atTop, (U m)ᵀ * N * U m = 1 ∧ Q (A m) (U m) ≤ Q (A m) V)
    (ns : ℕ → ℕ) (hns : Tendsto ns atTop atTop) :
    ∃ (ms : ℕ → ℕ) (U' : Matrix (Fin q) (Fin l) ℝ), StrictMono ms ∧ U'ᵀ * N * U' = 1 ∧ Q T U' = 0 ∧
      Tendsto (fun i => U (ns (ms i))) atTop (𝓝 U') := by
  obtain ⟨c, hc, h⟩ := coer (l := l) (T + (s + 1) • N) (L.pos (s + 1) (by linarith))
  have hH : Tendsto (fun m => A m + N) atTop (𝓝 (T + (s + 1) • N)) := by
    have := hA.add_const N
    rwa [add_assoc, show s • N + N = (s + 1) • N by module] at this
  have hQV : Tendsto (fun m => Q (A m) V) atTop (𝓝 (Q (T + s • N) V)) :=
    ((Q_cont.comp (Continuous.prodMk_left V)).tendsto _).comp hA
  set K := Q (T + s • N) V + 1 with hK
  have hb : ∀ᶠ m in atTop, U m ∈ Metric.closedBall (0 : Matrix (Fin q) (Fin l) ℝ) ((K + l) / c + 1) := by
    filter_upwards [hH.eventually h, hU, hQV.eventually (gt_mem_nhds (lt_add_one _))] with m h1 h2 h3
    have h4 := h1 (U m)
    rw [Q_add, Q_mem h2.1] at h4
    have h5 : ‖U m‖ ^ 2 ≤ (K + l) / c := by
      rw [le_div_iff₀ hc]; linarith [h2.2]
    rw [mem_closedBall_zero_iff]
    nlinarith [sq_nonneg (‖U m‖ - 1), norm_nonneg (U m)]
  obtain ⟨U', -, ms, hms, hlim⟩ := (isCompact_closedBall _ _).tendsto_subseq'
    (hns.eventually hb).frequently
  have ht : Tendsto (fun i => ns (ms i)) atTop atTop := hns.comp hms.tendsto_atTop
  have h1 : U'ᵀ * N * U' = 1 := by
    have c1 : Continuous fun U : Matrix (Fin q) (Fin l) ℝ => Uᵀ * N * U :=
      (continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_id
    refine tendsto_nhds_unique ((c1.tendsto U').comp hlim) (tendsto_const_nhds.congr' ?_)
    filter_upwards [ht.eventually hU] with i hi
    exact hi.1.symm
  refine ⟨ms, U', hms, h1, ?_, hlim⟩
  have h2 : Q (T + s • N) U' ≤ Q (T + s • N) V := by
    refine le_of_tendsto_of_tendsto ((Q_cont.tendsto (T + s • N, U')).comp
      ((hA.comp ht).prodMk_nhds hlim)) (hQV.comp ht) ?_
    filter_upwards [ht.eventually hU] with i hi
    exact hi.2
  rw [Q_add, Q_add, Q_smul, Q_smul, Q_mem h1, Q_mem L.V_mem, L.V_zero] at h2
  exact le_antisymm (by linarith) (L.T_nonneg U')

end det

section alg
open Matrix OMA.S_arxiv_2302_06824_c2

variable {j k p l : ℕ}

/-- `Y = [X; -I]`. -/
def YY (X : Matrix (Fin k ⊕ Fin p) (Fin l) ℝ) : Matrix ((Fin k ⊕ Fin p) ⊕ Fin l) (Fin l) ℝ :=
  fromRows X (-1)

/-- The rows of `[X; -I]` that meet the noise. -/
def WW (X : Matrix (Fin k ⊕ Fin p) (Fin l) ℝ) : Matrix (Fin p ⊕ Fin l) (Fin l) ℝ :=
  fromRows X.toRows₂ (-1)

/-- squared Frobenius norm -/
def fro {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℝ) : ℝ := ∑ i, ∑ b, M i b ^ 2

lemma fro_nonneg {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℝ) : 0 ≤ fro M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma fro_eq {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℝ) : fro M = trace (Mᵀ * M) := by
  simp only [fro, trace, diag, Matrix.mul_apply, transpose_apply, sq]
  exact Finset.sum_comm

lemma fro_eq' {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℝ) : fro M = trace (M * Mᵀ) := by
  simp only [fro, trace, diag, Matrix.mul_apply, transpose_apply, sq]

lemma fro_zero {α β : Type*} [Fintype α] [Fintype β] {M : Matrix α β ℝ} (h : fro M = 0) : M = 0 := by
  ext i b
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _).mp h i (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h1 b (Finset.mem_univ _)
  simpa using h2

lemma fro_neg {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℝ) : fro (-M) = fro M := by
  simp [fro]

lemma cost_eq {m : ℕ} (dA : Matrix (Fin m) (Fin p) ℝ) (dB : Matrix (Fin m) (Fin l) ℝ) :
    cost dA dB = fro (fromCols dA dB) := by
  simp [cost, fro, Finset.sum_add_distrib]

/-- Multiplying by a matrix with orthonormal columns does not increase the norm. -/
lemma fro_mul_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]
    (D : Matrix α β ℝ) (V : Matrix β γ ℝ) (hV : Vᵀ * V = 1) : fro (D * V) ≤ fro D := by
  have h : fro D = fro (D * V) + fro (D * (1 - V * Vᵀ)) := by
    have e : (1 - V * Vᵀ) * (1 - V * Vᵀ)ᵀ = 1 - V * Vᵀ := by
      have : V * Vᵀ * (V * Vᵀ) = V * Vᵀ := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, hV, Matrix.one_mul]
      simp [Matrix.sub_mul, Matrix.mul_sub, this]
    rw [fro_eq', fro_eq', fro_eq', transpose_mul, transpose_mul]
    have e1 : D * (1 - V * Vᵀ) * ((1 - V * Vᵀ)ᵀ * Dᵀ) = D * ((1 - V * Vᵀ) * (1 - V * Vᵀ)ᵀ) * Dᵀ := by
      simp only [Matrix.mul_assoc]
    rw [e1, e, ← trace_add]
    congr 1
    simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  linarith [fro_nonneg (D * (1 - V * Vᵀ))]

lemma fro_mul_orth {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]
    (D : Matrix α γ ℝ) (V : Matrix β γ ℝ) (hV : Vᵀ * V = 1) : fro (D * Vᵀ) = fro D := by
  rw [fro_eq', fro_eq', transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ,
    hV, Matrix.one_mul]

lemma DD_form (X : Matrix (Fin k ⊕ Fin p) (Fin l) ℝ) :
    (YY X)ᵀ * DD k p l * YY X = (WW X)ᵀ * WW X := by
  ext s t
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [DD, Matrix.mul_diagonal]
  simp [YY, WW, toRows₂]

/-- Normalization of the noisy rows. -/
lemma exists_R (X : Matrix (Fin k ⊕ Fin p) (Fin l) ℝ) :
    ∃ R : Matrix (Fin l) (Fin l) ℝ, IsUnit R ∧ (WW X * R)ᵀ * (WW X * R) = 1 := by
  have hp : ((WW X)ᵀ * WW X).PosDef := by
    have h1 : (WW X)ᵀ * WW X = (X.toRows₂)ᵀ * X.toRows₂ + 1 := by
      rw [WW, transpose_fromRows, fromCols_mul_fromRows]; simp
    rw [h1]
    have := (posSemidef_conjTranspose_mul_self X.toRows₂)
    rw [conjTranspose_eq_transpose_of_trivial] at this
    exact PosDef.posSemidef_add this PosDef.one
  open scoped MatrixOrder in
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.posSemidef.nonneg
  have hB' : (WW X)ᵀ * WW X = Bᵀ * B := by
    rw [hB, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hu : IsUnit B := by
    have h1 := hp.isUnit
    rw [hB'] at h1
    rw [isUnit_iff_isUnit_det] at h1 ⊢
    rw [det_mul, det_transpose] at h1
    exact isUnit_of_mul_isUnit_left h1
  have hd := (isUnit_iff_isUnit_det B).mp hu
  refine ⟨B⁻¹, ?_, ?_⟩
  · rw [isUnit_iff_isUnit_det]; exact isUnit_nonsing_inv_det B hd
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (WW X)ᵀ, hB', Matrix.mul_assoc Bᵀ,
      mul_nonsing_inv B hd, Matrix.mul_one, ← transpose_mul, mul_nonsing_inv B hd, transpose_one]

/-- `[A₁₁ A₁₂ B₁]` -/
lemma feasible_iff {m : ℕ} (A₁₁ : Matrix (Fin j) (Fin k) ℝ) (A₁₂ : Matrix (Fin j) (Fin p) ℝ)
    (B₁ : Matrix (Fin j) (Fin l) ℝ) (A₂₁ : Matrix (Fin m) (Fin k) ℝ) (A₂₂ : Matrix (Fin m) (Fin p) ℝ)
    (B₂ : Matrix (Fin m) (Fin l) ℝ) (X : Matrix (Fin k ⊕ Fin p) (Fin l) ℝ)
    (dA : Matrix (Fin m) (Fin p) ℝ) (dB : Matrix (Fin m) (Fin l) ℝ) :
    Feasible A₁₁ A₁₂ B₁ A₂₁ A₂₂ B₂ X dA dB ↔ fromCols (fromCols A₁₁ A₁₂) B₁ * YY X = 0 ∧
      fromCols (fromCols A₂₁ A₂₂) B₂ * YY X + fromCols dA dB * WW X = 0 := by
  obtain ⟨X1, X2, rfl⟩ : ∃ X1 X2, X = fromRows X1 X2 := ⟨_, _, (fromRows_toRows X).symm⟩
  rw [Feasible, fromBlocks_mul_fromRows, fromRows_ext_iff]
  simp only [YY, WW, fromCols_mul_fromRows, toRows₂_fromRows]
  simp only [Matrix.mul_neg, Matrix.mul_one, Matrix.add_mul]
  refine and_congr ?_ ?_
  · rw [← sub_eq_add_neg, sub_eq_zero]
  · constructor
    · intro h
      have : A₂₁ * X1 + A₂₂ * X2 + -B₂ + (dA * X2 + -dB) =
        (A₂₁ * X1 + (A₂₂ * X2 + dA * X2)) - (B₂ + dB) := by abel
      rw [this, h, sub_self]
    · intro h
      have : A₂₁ * X1 + A₂₂ * X2 + -B₂ + (dA * X2 + -dB) =
        (A₂₁ * X1 + (A₂₂ * X2 + dA * X2)) - (B₂ + dB) := by abel
      rw [this] at h
      exact sub_eq_zero.mp h

/-- The orthonormal basis `P` spans the null space of `U`. -/
lemma proj_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} (U : Matrix (Fin j) ι ℝ)
    (P : Matrix ι (Fin q) ℝ) (h1 : Pᵀ * P = 1) (h2 : U * P = 0) (h3 : q + U.rank = Fintype.card ι)
    (Y : Matrix ι (Fin l) ℝ) (hY : U * Y = 0) : P * (Pᵀ * Y) = Y := by
  have hle : LinearMap.range P.mulVecLin ≤ LinearMap.ker U.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    simp [h2]
  have hP : Module.finrank ℝ (LinearMap.range P.mulVecLin) = q := by
    have hinj : Function.Injective P.mulVecLin := by
      intro x y hxy
      have := congrArg (fun v => Pᵀ *ᵥ v) hxy
      simpa [h1] using this
    rw [LinearMap.finrank_range_of_inj hinj]; simp
  have hU := U.mulVecLin.finrank_range_add_finrank_ker
  have hr : Module.finrank ℝ (LinearMap.range U.mulVecLin) = U.rank := rfl
  rw [hr, Module.finrank_fintype_fun_eq_card] at hU
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by omega)
  ext i b
  have hb : (fun i => Y i b) ∈ LinearMap.ker U.mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply]
    funext a
    exact congrFun (congrFun hY a) b
  rw [← heq] at hb
  obtain ⟨x, hx⟩ := hb
  rw [mulVecLin_apply] at hx
  have e : (P * (Pᵀ * Y)) i b = (P *ᵥ (Pᵀ *ᵥ fun i => Y i b)) i := by
    simp [Matrix.mul_apply, mulVec, dotProduct]
  have e2 : Pᵀ *ᵥ (P *ᵥ x) = x := by rw [mulVec_mulVec, h1, one_mulVec]
  rw [e, ← hx, e2]
  exact congrFun hx i

end alg

section fin
open Matrix OMA.S_arxiv_2302_06824_c2 Filter Topology MeasureTheory

lemma null_range {q l : ℕ} (T : Matrix (Fin q) (Fin q) ℝ) (U₀ : Matrix (Fin q) (Fin l) ℝ)
    (h0 : T * U₀ = 0) (hinj : ∀ v, U₀ *ᵥ v = 0 → v = 0) (hr : T.rank + l = q)
    (U : Matrix (Fin q) (Fin l) ℝ) (hU : T * U = 0) : ∃ c : Matrix (Fin l) (Fin l) ℝ, U = U₀ * c := by
  have hle : LinearMap.range U₀.mulVecLin ≤ LinearMap.ker T.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    simp [h0]
  have hP : Module.finrank ℝ (LinearMap.range U₀.mulVecLin) = l := by
    have : Function.Injective U₀.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      exact hinj
    rw [LinearMap.finrank_range_of_inj this]; simp
  have hT := T.mulVecLin.finrank_range_add_finrank_ker
  have hr' : Module.finrank ℝ (LinearMap.range T.mulVecLin) = T.rank := rfl
  rw [hr', Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hT
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by omega)
  have hb : ∀ b, ∃ x, U₀ *ᵥ x = fun i => U i b := by
    intro b
    have : (fun i => U i b) ∈ LinearMap.ker T.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply]
      funext a
      exact congrFun (congrFun hU a) b
    rw [← heq] at this
    exact this
  choose c hc using hb
  refine ⟨of fun a b => c b a, ?_⟩
  ext i b
  exact (congrFun (hc b) i).symm

lemma psd_null {q l : ℕ} {T : Matrix (Fin q) (Fin q) ℝ} (hT : T.PosSemidef)
    (U : Matrix (Fin q) (Fin l) ℝ) : 0 ≤ Q T U ∧ (Q T U = 0 → T * U = 0) := by
  have e : Q T U = ∑ b, (fun i => U i b) ⬝ᵥ (T *ᵥ fun i => U i b) := by
    rw [Q, Matrix.mul_assoc]
    simp [trace, Matrix.mul_apply, mulVec, dotProduct]
  have h1 : ∀ b, 0 ≤ (fun i => U i b) ⬝ᵥ (T *ᵥ fun i => U i b) := fun b => by
    simpa using hT.dotProduct_mulVec_nonneg (fun i => U i b)
  rw [e]
  refine ⟨Finset.sum_nonneg fun b _ => h1 b, fun h => ?_⟩
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => h1 b).mp h
  ext i b
  have h3 := (hT.dotProduct_mulVec_zero_iff (fun i => U i b)).mp (by simpa using h2 b (Finset.mem_univ _))
  exact congrFun h3 i

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {j k p l : ℕ} (M : OMA.S_arxiv_2302_06824_c2.Model μ j k p l)

lemma upper_YY : M.upper * YY M.X = 0 := by
  rw [Model.upper, Model.B₁, YY, fromCols_mul_fromRows]; simp

lemma lower_YY (m : ℕ) : M.lower m * YY M.X = 0 := by
  rw [Model.lower, Model.trueB₂, YY, fromCols_mul_fromRows]; simp

lemma upper_rank : M.upper.rank = j := by
  apply le_antisymm
  · simpa using rank_le_card_height M.upper
  · have h : fromCols M.A₁₁ M.A₁₂ = M.upper * (fromRows 1 0 : Matrix ((Fin k ⊕ Fin p) ⊕ Fin l) _ ℝ) := by
      rw [Model.upper, fromCols_mul_fromRows]; simp
    have h2 := rank_mul_le_left M.upper (fromRows 1 0 : Matrix ((Fin k ⊕ Fin p) ⊕ Fin l) (Fin k ⊕ Fin p) ℝ)
    rw [← h, M.rank_eq] at h2
    exact h2

lemma YY_bot (X : Matrix (Fin k ⊕ Fin p) (Fin l) ℝ) (R : Matrix (Fin l) (Fin l) ℝ) :
    (YY X * R).toRows₂ = -R ∧ (YY X * R).toRows₁ = X * R := by
  rw [YY, fromRows_mul]; simp

variable {q : ℕ} {P : Matrix ((Fin k ⊕ Fin p) ⊕ Fin l) (Fin q) ℝ} {T : Matrix (Fin q) (Fin q) ℝ}

lemma T_psd (hT : Tendsto (fun m : ℕ => (m : ℝ)⁻¹ • (Pᵀ * (M.lower m)ᵀ * M.lower m * P)) atTop (𝓝 T)) :
    T.PosSemidef := by
  have hm : ∀ m : ℕ, ((m : ℝ)⁻¹ • (Pᵀ * (M.lower m)ᵀ * M.lower m * P)).PosSemidef := by
    intro m
    have h := posSemidef_conjTranspose_mul_self (M.lower m * P)
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, ← Matrix.mul_assoc] at h
    exact h.smul (by positivity)
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · have h1 := (continuous_id.matrix_transpose.tendsto T).comp hT
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    refine tendsto_nhds_unique h1 (hT.congr fun m => ?_)
    have := (hm m).1
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
    exact this.symm
  · have c : Continuous fun A : Matrix (Fin q) (Fin q) ℝ => star x ⬝ᵥ (A *ᵥ x) :=
      continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
    exact ge_of_tendsto ((c.tendsto T).comp hT)
      (Eventually.of_forall fun m => (hm m).dotProduct_mulVec_nonneg x)

lemma T_YY (hP : P * (Pᵀ * YY M.X) = YY M.X)
    (hT : Tendsto (fun m : ℕ => (m : ℝ)⁻¹ • (Pᵀ * (M.lower m)ᵀ * M.lower m * P)) atTop (𝓝 T)) :
    T * (Pᵀ * YY M.X) = 0 := by
  have c : Continuous fun A : Matrix (Fin q) (Fin q) ℝ => A * (Pᵀ * YY M.X) :=
    continuous_id.matrix_mul continuous_const
  refine tendsto_nhds_unique ((c.tendsto T).comp hT) (tendsto_const_nhds.congr fun m => ?_)
  simp only [Function.comp, Matrix.smul_mul]
  rw [Matrix.mul_assoc _ P, hP, Matrix.mul_assoc _ (M.lower m), lower_YY]; simp

/-- What the design assumption gives. -/
structure Good (P : Matrix ((Fin k ⊕ Fin p) ⊕ Fin l) (Fin q) ℝ) (T : Matrix (Fin q) (Fin q) ℝ) : Prop where
  proj : ∀ Y : Matrix ((Fin k ⊕ Fin p) ⊕ Fin l) (Fin l) ℝ, M.upper * Y = 0 → P * (Pᵀ * Y) = Y
  up : M.upper * P = 0
  psd : T.PosSemidef
  null : ∀ U : Matrix (Fin q) (Fin l) ℝ, Q T U = 0 → ∃ c : Matrix (Fin l) (Fin l) ℝ, U = Pᵀ * YY M.X * c
  zero : T * (Pᵀ * YY M.X) = 0

lemma good_of (h1 : q + j = k + p + l) (h2 : Pᵀ * P = 1) (h3 : M.upper * P = 0)
    (hT : Tendsto (fun m : ℕ => (m : ℝ)⁻¹ • (Pᵀ * (M.lower m)ᵀ * M.lower m * P)) atTop (𝓝 T))
    (h5 : T.rank + j = k + p) : Good M P T := by
  have hp : ∀ Y : Matrix ((Fin k ⊕ Fin p) ⊕ Fin l) (Fin l) ℝ, M.upper * Y = 0 → P * (Pᵀ * Y) = Y :=
    fun Y hY => proj_eq M.upper P h2 h3 (by rw [upper_rank]; simp; omega) Y hY
  have hz := T_YY M (hp _ (upper_YY M)) hT
  refine ⟨hp, h3, T_psd M hT, fun U hU => ?_, hz⟩
  refine null_range T _ hz (fun v hv => ?_) (by omega) U ((psd_null (T_psd M hT) U).2 hU)
  have h6 : YY M.X *ᵥ v = 0 := by
    rw [← hp _ (upper_YY M), ← mulVec_mulVec, hv, mulVec_zero]
  funext b
  have := congrFun h6 (Sum.inr b)
  simpa [YY, mulVec, dotProduct, Matrix.one_apply] using this

/-- The compressed noise covariance. -/
def NN (P : Matrix ((Fin k ⊕ Fin p) ⊕ Fin l) (Fin q) ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  Pᵀ * DD k p l * P

lemma NN_form (U : Matrix (Fin q) (Fin l) ℝ) :
    Uᵀ * NN P * U = (P * U)ᵀ * DD k p l * (P * U) := by
  rw [NN, transpose_mul]; simp only [Matrix.mul_assoc]

lemma NN_YY (hP : ∀ Y : Matrix ((Fin k ⊕ Fin p) ⊕ Fin l) (Fin l) ℝ, M.upper * Y = 0 → P * (Pᵀ * Y) = Y)
    (X : Matrix (Fin k ⊕ Fin p) (Fin l) ℝ) (hX : M.upper * YY X = 0) (R : Matrix (Fin l) (Fin l) ℝ) :
    P * (Pᵀ * YY X * R) = YY X * R ∧
    (Pᵀ * YY X * R)ᵀ * NN P * (Pᵀ * YY X * R) = (WW X * R)ᵀ * (WW X * R) := by
  have h1 : P * (Pᵀ * YY X * R) = YY X * R := by rw [← Matrix.mul_assoc, hP _ hX]
  refine ⟨h1, ?_⟩
  rw [NN_form, h1, transpose_mul, transpose_mul]
  have := DD_form X
  calc Rᵀ * (YY X)ᵀ * DD k p l * (YY X * R) = Rᵀ * ((YY X)ᵀ * DD k p l * YY X) * R := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [this]; simp only [Matrix.mul_assoc]

lemma Q_NN (U : Matrix (Fin q) (Fin l) ℝ) : Q (NN P) U = fro (DD k p l * (P * U)) := by
  rw [Q, NN_form, fro_eq]
  congr 1
  have h1 : (DD k p l)ᵀ = DD k p l := by simp [DD]
  have h2 : DD k p l * DD k p l = DD k p l := by
    rw [DD, diagonal_mul_diagonal]
    congr 1
    funext i
    rcases i with (i | i) | i <;> simp
  rw [transpose_mul (DD k p l), h1, transpose_mul, Matrix.mul_assoc (Uᵀ * Pᵀ), Matrix.mul_assoc (Uᵀ * Pᵀ),
    ← Matrix.mul_assoc (DD k p l) (DD k p l), h2]

lemma lim_of (G : Good M P T) : ∃ V : Matrix (Fin q) (Fin l) ℝ, Lim T (NN P) V ∧
    ∃ R : Matrix (Fin l) (Fin l) ℝ, IsUnit R ∧ V = Pᵀ * YY M.X * R := by
  obtain ⟨R, hR, h⟩ := exists_R M.X
  refine ⟨Pᵀ * YY M.X * R, ⟨fun U => (psd_null G.psd U).1, ?_, ?_, ?_⟩, R, hR, rfl⟩
  · intro s hs U hU
    rw [Q_add, Q_smul]
    have h1 := (psd_null G.psd U).1
    have h2 : 0 ≤ Q (NN P) U := by rw [Q_NN]; exact fro_nonneg _
    by_contra hle
    have h3 : Q T U = 0 := by nlinarith
    have h4 : Q (NN P) U = 0 := by nlinarith
    apply hU
    obtain ⟨c, rfl⟩ := G.null U h3
    rw [Q_NN, (NN_YY M G.proj M.X (upper_YY M) c).1] at h4
    have h5 := fro_zero h4
    have : c = 0 := by
      ext a b
      have := congrFun (congrFun h5 (Sum.inr a)) b
      simpa [DD, YY, diagonal_mul, fromRows_mul] using this
    simp [this]
  · rw [(NN_YY M G.proj M.X (upper_YY M) R).2, h]
  · rw [Q, Matrix.mul_assoc, ← Matrix.mul_assoc T, G.zero]; simp

/-- The solution read off from an element of the normalized set. -/
noncomputable def sol (P : Matrix ((Fin k ⊕ Fin p) ⊕ Fin l) (Fin q) ℝ) (U : Matrix (Fin q) (Fin l) ℝ) :
    Matrix (Fin k ⊕ Fin p) (Fin l) ℝ := -((P * U).toRows₁ * ((P * U).toRows₂)⁻¹)

lemma sol_YY (X : Matrix (Fin k ⊕ Fin p) (Fin l) ℝ) (U : Matrix (Fin q) (Fin l) ℝ)
    (R : Matrix (Fin l) (Fin l) ℝ) (hR : IsUnit R) (hU : P * U = YY X * R) : sol P U = X := by
  have hd := (isUnit_iff_isUnit_det R).mp hR
  have h := YY_bot X R
  rw [sol, hU, h.1, h.2]
  have : (-R)⁻¹ = -R⁻¹ := by
    apply inv_eq_left_inv
    rw [neg_mul_neg, nonsing_inv_mul R hd]
  rw [this, Matrix.mul_neg, neg_neg, Matrix.mul_assoc, mul_nonsing_inv R hd, Matrix.mul_one]

lemma YY_sol (U : Matrix (Fin q) (Fin l) ℝ) (hU : IsUnit (P * U).toRows₂) :
    P * U = YY (sol P U) * -(P * U).toRows₂ := by
  have hd := (isUnit_iff_isUnit_det _).mp hU
  rw [YY, fromRows_mul, sol]
  conv_lhs => rw [← fromRows_toRows (P * U)]
  rw [fromRows_ext_iff]
  constructor
  · rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc, nonsing_inv_mul _ hd,
      Matrix.mul_one]
  · simp

lemma inv_tendsto (A : ℕ → Matrix (Fin l) (Fin l) ℝ) (B : Matrix (Fin l) (Fin l) ℝ)
    (h : Tendsto A atTop (𝓝 B)) (hB : IsUnit B) : Tendsto (fun i => (A i)⁻¹) atTop (𝓝 B⁻¹) := by
  have hd := ((isUnit_iff_isUnit_det _).mp hB).ne_zero
  have h1 : Tendsto (fun i => (A i).det) atTop (𝓝 B.det) :=
    ((continuous_id.matrix_det).tendsto B).comp h
  have h2 : Tendsto (fun i => (A i).adjugate) atTop (𝓝 B.adjugate) :=
    ((continuous_id.matrix_adjugate).tendsto B).comp h
  have h3 := (h1.inv₀ hd).smul h2
  refine (h3.congr fun i => ?_).trans_eq ?_
  · rw [inv_def, Ring.inverse_eq_inv']
  · rw [inv_def, Ring.inverse_eq_inv']

lemma rows_tendsto (U : ℕ → Matrix (Fin q) (Fin l) ℝ) (U' : Matrix (Fin q) (Fin l) ℝ)
    (h : Tendsto U atTop (𝓝 U')) :
    Tendsto (fun i => (P * U i).toRows₁) atTop (𝓝 (P * U').toRows₁) ∧
    Tendsto (fun i => (P * U i).toRows₂) atTop (𝓝 (P * U').toRows₂) := by
  have c0 : Continuous fun U : Matrix (Fin q) (Fin l) ℝ => P * U :=
    continuous_const.matrix_mul continuous_id
  have h0 : Tendsto (fun i => P * U i) atTop (𝓝 (P * U')) := (c0.tendsto U').comp h
  constructor
  · refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h0 (Sum.inl a)) b
  · refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h0 (Sum.inr a)) b

lemma neg_mul_tendsto {α : Type*} [Fintype α] (A : ℕ → Matrix α (Fin l) ℝ)
    (B : ℕ → Matrix (Fin l) (Fin l) ℝ) (a : Matrix α (Fin l) ℝ) (b : Matrix (Fin l) (Fin l) ℝ)
    (hA : Tendsto A atTop (𝓝 a)) (hB : Tendsto B atTop (𝓝 b)) :
    Tendsto (fun i => -(A i * B i)) atTop (𝓝 (-(a * b))) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun t => ?_
  simp only [Matrix.neg_apply, Matrix.mul_apply]
  refine (tendsto_finset_sum _ fun r _ => ?_).neg
  exact (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hA i) r).mul (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hB r) t)

lemma sol_tendsto (U : ℕ → Matrix (Fin q) (Fin l) ℝ) (U' : Matrix (Fin q) (Fin l) ℝ)
    (h : Tendsto U atTop (𝓝 U')) (hU : IsUnit (P * U').toRows₂) :
    Tendsto (fun i => sol P (U i)) atTop (𝓝 (sol P U')) := by
  have h1 := rows_tendsto (P := P) U U' h
  have h2 := inv_tendsto (fun i => (P * U i).toRows₂) (P * U').toRows₂ h1.2 hU
  have h3 := neg_mul_tendsto (fun i => (P * U i).toRows₁) (fun i => ((P * U i).toRows₂)⁻¹)
    (P * U').toRows₁ ((P * U').toRows₂)⁻¹ h1.1 h2
  exact h3

/-- Limits of normalized matrices with `Q T U = 0` give the true parameter. -/
lemma limit_good (G : Good M P T) (U : Matrix (Fin q) (Fin l) ℝ) (h1 : Uᵀ * NN P * U = 1)
    (h2 : Q T U = 0) : IsUnit (P * U).toRows₂ ∧ sol P U = M.X := by
  obtain ⟨c, rfl⟩ := G.null U h2
  obtain ⟨h3, h4⟩ := NN_YY M G.proj M.X (upper_YY M) c
  rw [h1] at h4
  have hc : IsUnit c := by
    rw [isUnit_iff_isUnit_det]
    have : (cᵀ * (WW M.X)ᵀ * WW M.X) * c = 1 := by
      rw [h4, transpose_mul]; simp only [Matrix.mul_assoc]
    have h5 := congrArg det this
    rw [det_mul, det_one] at h5
    exact IsUnit.of_mul_eq_one_right _ h5
  refine ⟨?_, sol_YY M.X _ c hc h3⟩
  rw [h3, (YY_bot M.X c).1]
  exact hc.neg

end fin

section last
open Matrix OMA.S_arxiv_2302_06824_c2 Filter Topology MeasureTheory

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {j k p l q : ℕ} (M : OMA.S_arxiv_2302_06824_c2.Model μ j k p l)
variable {P : Matrix ((Fin k ⊕ Fin p) ⊕ Fin l) (Fin q) ℝ} {T : Matrix (Fin q) (Fin q) ℝ}

lemma low_bound (G : Good M P T) (m : ℕ) (ω : Ω) (X : Matrix (Fin k ⊕ Fin p) (Fin l) ℝ)
    (dA : Matrix (Fin m) (Fin p) ℝ) (dB : Matrix (Fin m) (Fin l) ℝ)
    (h : Feasible M.A₁₁ M.A₁₂ M.B₁ (M.A₂₁ m) (M.obsA₂₂ m ω) (M.obsB₂ m ω) X dA dB) :
    ∃ (U : Matrix (Fin q) (Fin l) ℝ) (R : Matrix (Fin l) (Fin l) ℝ), IsUnit R ∧ P * U = YY X * R ∧
      Uᵀ * NN P * U = 1 ∧ fro (obs M m ω * P * U) ≤ cost dA dB := by
  rw [feasible_iff] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨R, hR, h3⟩ := exists_R X
  obtain ⟨h4, h5⟩ := NN_YY M G.proj X h1 R
  refine ⟨Pᵀ * YY X * R, R, hR, h4, h5.trans h3, ?_⟩
  rw [Matrix.mul_assoc, h4, cost_eq]
  have e : obs M m ω * (YY X * R) = -(fromCols dA dB * (WW X * R)) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.neg_mul]
    congr 1
    exact eq_neg_of_add_eq_zero_left h2
  rw [e, fro_neg]
  exact fro_mul_le _ _ h3

lemma cand (G : Good M P T) (m : ℕ) (ω : Ω) (U : Matrix (Fin q) (Fin l) ℝ)
    (h1 : Uᵀ * NN P * U = 1) (h2 : IsUnit (P * U).toRows₂) :
    ∃ dA dB, Feasible M.A₁₁ M.A₁₂ M.B₁ (M.A₂₁ m) (M.obsA₂₂ m ω) (M.obsB₂ m ω) (sol P U) dA dB ∧
      cost dA dB = fro (obs M m ω * P * U) := by
  have h3 := YY_sol U h2
  set X := sol P U
  set R := -(P * U).toRows₂ with hR'
  have hR : IsUnit R := h2.neg
  have hd := (isUnit_iff_isUnit_det R).mp hR
  have h4 : (WW X * R)ᵀ * (WW X * R) = 1 := by
    have h5 := DD_form X
    rw [NN_form, h3] at h1
    rw [← h1, transpose_mul, transpose_mul]
    calc Rᵀ * (WW X)ᵀ * (WW X * R) = Rᵀ * ((WW X)ᵀ * WW X) * R := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← h5]; simp only [Matrix.mul_assoc]
  set D := -(obs M m ω * P * U * (WW X * R)ᵀ) with hD
  have hDc : fromCols D.toCols₁ D.toCols₂ = D := fromCols_toCols D
  have cancel : ∀ {α : Type} [Fintype α] (A : Matrix α (Fin l) ℝ), A * R = 0 → A = 0 := by
    intro α _ A hA
    have := congrArg (· * R⁻¹) hA
    simpa [Matrix.mul_assoc, mul_nonsing_inv R hd] using this
  refine ⟨D.toCols₁, D.toCols₂, ?_, ?_⟩
  · rw [feasible_iff, hDc]
    constructor
    · apply cancel
      change M.upper * YY X * R = 0
      rw [Matrix.mul_assoc, ← h3, ← Matrix.mul_assoc, G.up, Matrix.zero_mul]
    · apply cancel
      change (obs M m ω * YY X + D * WW X) * R = 0
      rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc D, ← h3, hD, Matrix.neg_mul,
        Matrix.mul_assoc _ (WW X * R)ᵀ, h4, Matrix.mul_one, Matrix.mul_assoc, add_neg_cancel]
  · rw [cost_eq, hDc, hD, fro_neg, fro_mul_orth _ _ h4]

lemma Q_gram (m : ℕ) (ω : Ω) (U : Matrix (Fin q) (Fin l) ℝ) :
    Q ((m : ℝ)⁻¹ • ((obs M m ω * P)ᵀ * (obs M m ω * P))) U = (m : ℝ)⁻¹ * fro (obs M m ω * P * U) := by
  rw [Q_smul, fro_eq, Q, transpose_mul (obs M m ω * P)]
  simp only [Matrix.mul_assoc]

theorem concl (hD : M.Design) : ∀ᵐ ω ∂μ, (∀ᶠ m in atTop, ∃ X', M.Solution m ω X') ∧
      ∀ X' : ℕ → Matrix (Fin k ⊕ Fin p) (Fin l) ℝ, (∀ᶠ m in atTop, M.Solution m ω (X' m)) →
        Tendsto X' atTop (𝓝 M.X) := by
  obtain ⟨q, P, T, h1, h2, h3, hT, h5⟩ := hD
  have G := good_of M h1 h2 h3 hT h5
  obtain ⟨V, L, RV, hRV, hV⟩ := lim_of M G
  have hVb : IsUnit (P * V).toRows₂ := (limit_good M G V L.V_mem L.V_zero).1
  have hσ : 0 ≤ M.σ ^ 2 := sq_nonneg _
  filter_upwards [gram_tendsto M P T hT] with ω hω
  set A : ℕ → Matrix (Fin q) (Fin q) ℝ :=
    fun m => (m : ℝ)⁻¹ • ((obs M m ω * P)ᵀ * (obs M m ω * P)) with hA
  change Tendsto A atTop (𝓝 (T + M.σ ^ 2 • NN P)) at hω
  have hscale : ∀ m : ℕ, 0 < m → ∀ U U' : Matrix (Fin q) (Fin l) ℝ,
      (Q (A m) U ≤ Q (A m) U' ↔ fro (obs M m ω * P * U) ≤ fro (obs M m ω * P * U')) := by
    intro m hm U U'
    rw [hA]
    simp only [Q_gram]
    have : (0 : ℝ) < (m : ℝ)⁻¹ := by positivity
    exact mul_le_mul_iff_right₀ this
  constructor
  · have hex := exists_min L (M.σ ^ 2) hσ A hω
    classical
    let U : ℕ → Matrix (Fin q) (Fin l) ℝ := fun m => if h : ∃ U : Matrix (Fin q) (Fin l) ℝ,
      Uᵀ * NN P * U = 1 ∧ ∀ U' : Matrix (Fin q) (Fin l) ℝ, U'ᵀ * NN P * U' = 1 →
        Q (A m) U ≤ Q (A m) U' then h.choose else 0
    have hU : ∀ᶠ m in atTop, (U m)ᵀ * NN P * U m = 1 ∧ ∀ U' : Matrix (Fin q) (Fin l) ℝ,
        U'ᵀ * NN P * U' = 1 → Q (A m) (U m) ≤ Q (A m) U' := by
      filter_upwards [hex] with m hm
      have : U m = hm.choose := dif_pos hm
      rw [this]
      exact hm.choose_spec
    have hb : ∀ᶠ m in atTop, IsUnit (P * U m).toRows₂ := by
      by_contra hcon
      obtain ⟨ns, hns, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hcon)
      obtain ⟨ms, U', hms, hm1, hm2, hlim⟩ := key L (M.σ ^ 2) hσ A hω U
        (hU.mono fun m hm => ⟨hm.1, hm.2 V L.V_mem⟩) ns hns.tendsto_atTop
      have hu := (limit_good M G U' hm1 hm2).1
      have hd := ((isUnit_iff_isUnit_det _).mp hu).ne_zero
      have h6 := (rows_tendsto (P := P) _ _ hlim).2
      have h7 : Tendsto (fun i => ((P * U (ns (ms i))).toRows₂).det) atTop
          (𝓝 ((P * U').toRows₂).det) := ((continuous_id.matrix_det).tendsto _).comp h6
      obtain ⟨i, hi⟩ := (h7.eventually_ne hd).exists
      exact hbad (ms i) ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hi))
    filter_upwards [hU, hb, eventually_gt_atTop 0] with m h6 h7 h8
    obtain ⟨dA, dB, h9, h10⟩ := cand M G m ω (U m) h6.1 h7
    refine ⟨sol P (U m), dA, dB, h9, fun X' dA' dB' hf => ?_⟩
    obtain ⟨U', R, -, -, h11, h12⟩ := low_bound M G m ω X' dA' dB' hf
    rw [h10]
    exact ((hscale m h8 _ _).mp (h6.2 U' h11)).trans h12
  · intro X' hX'
    have hex : ∀ m, ∃ U : Matrix (Fin q) (Fin l) ℝ, (0 < m ∧ M.Solution m ω (X' m)) →
        Uᵀ * NN P * U = 1 ∧ Q (A m) U ≤ Q (A m) V ∧ sol P U = X' m := by
      intro m
      by_cases hm : 0 < m ∧ M.Solution m ω (X' m)
      · obtain ⟨h0, dA, dB, hf, hmin⟩ := hm
        obtain ⟨U, R, hR, h6, h7, h8⟩ := low_bound M G m ω (X' m) dA dB hf
        refine ⟨U, fun _ => ⟨h7, ?_, sol_YY _ _ _ hR h6⟩⟩
        obtain ⟨dA', dB', h9, h10⟩ := cand M G m ω V L.V_mem hVb
        rw [hscale m h0, ← h10]
        exact h8.trans (hmin _ _ _ h9)
      · exact ⟨0, fun h => absurd h hm⟩
    choose U hU using hex
    have hU' : ∀ᶠ m in atTop, (U m)ᵀ * NN P * U m = 1 ∧ Q (A m) (U m) ≤ Q (A m) V ∧
        sol P (U m) = X' m := by
      filter_upwards [hX', eventually_gt_atTop 0] with m h6 h7
      exact hU m ⟨h7, h6⟩
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨ms, U', hms, hm1, hm2, hlim⟩ := key L (M.σ ^ 2) hσ A hω U
      (hU'.mono fun m hm => ⟨hm.1, hm.2.1⟩) ns hns
    obtain ⟨hu, hX⟩ := limit_good M G U' hm1 hm2
    refine ⟨ms, ?_⟩
    rw [← hX]
    refine (sol_tendsto _ _ hlim hu).congr' ?_
    filter_upwards [(hns.comp hms.tendsto_atTop).eventually hU'] with i hi
    exact hi.2.2

end last

end OMA.CTLS

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_06824_c2.main :=
  fun μ _ _ _ _ _ M hD => OMA.CTLS.concl (μ := μ) M hD
