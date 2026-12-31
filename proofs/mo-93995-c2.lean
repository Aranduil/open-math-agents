import OMAStatements.S_mo_93995_c2

/-!
The unilateral shift `S` on `ℓ²(ℕ)`, `(S f) 0 = 0` and `(S f) (k + 1) = f k`.

* `S` is an isometry, so `‖S‖ ≤ 1` and the spectrum lies in the closed unit disc.
* `S` is not surjective. For `|μ| < 1` we have `S - μ = (1 - μ S*) S` because `S* S = 1`, and
  `1 - μ S*` is invertible, so `S - μ` invertible would make `S` invertible. Hence the open unit
  disc lies in the spectrum.
* If `‖S u - μ u‖ → 0` along unit vectors then `|1 - |μ|| ≤ ‖S u - μ u‖` gives `|μ| = 1`, and
  `μ` is in the spectrum because an inverse of `μ - S` would be bounded.
* A point of the spectrum on the unit circle is not an interior point of the spectrum.
-/

namespace OMA.P_mo_93995_c2
open OMA.S_mo_93995_c2
open scoped ENNReal

abbrev E : Type := lp (fun _ : ℕ => ℂ) 2

/-- The shifted sequence. -/
def shiftFun (f : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | k + 1 => f k

lemma two_pos' : 0 < (2 : ℝ≥0∞).toReal := by norm_num

lemma shift_mem (f : E) : Memℓp (shiftFun (f : ℕ → ℂ)) 2 := by
  rw [memℓp_gen_iff two_pos']
  have hf := (memℓp_gen_iff two_pos').mp (lp.memℓp f)
  rw [← summable_nat_add_iff 1]
  simpa [shiftFun] using hf

/-- The shift as a linear map. -/
noncomputable def Sl : E →ₗ[ℂ] E where
  toFun f := ⟨shiftFun (f : ℕ → ℂ), shift_mem f⟩
  map_add' f g := by
    apply lp.ext
    funext k
    rcases k with _ | k
    · show (0 : ℂ) = 0 + 0
      simp
    · rfl
  map_smul' c f := by
    apply lp.ext
    funext k
    rcases k with _ | k <;> simp [shiftFun]

lemma Sl_zero (f : E) : (Sl f : ℕ → ℂ) 0 = 0 := rfl

lemma Sl_succ (f : E) (k : ℕ) : (Sl f : ℕ → ℂ) (k + 1) = f k := rfl

lemma norm_Sl (f : E) : ‖Sl f‖ = ‖f‖ := by
  have h1 := lp.norm_rpow_eq_tsum two_pos' (Sl f)
  have h2 := lp.norm_rpow_eq_tsum two_pos' f
  have hs : Summable fun i => ‖(Sl f : ℕ → ℂ) i‖ ^ (2 : ℝ≥0∞).toReal :=
    (memℓp_gen_iff two_pos').mp (lp.memℓp (Sl f))
  rw [hs.tsum_eq_zero_add] at h1
  simp only [Sl_zero, Sl_succ, norm_zero] at h1
  rw [Real.zero_rpow (ne_of_gt two_pos'), zero_add, ← h2] at h1
  exact Real.rpow_left_injOn (ne_of_gt two_pos') (norm_nonneg _) (norm_nonneg _) h1

/-- The unilateral shift. -/
noncomputable def S : E →L[ℂ] E :=
  Sl.mkContinuous 1 (fun f => by rw [norm_Sl, one_mul])

lemma S_apply (f : E) : S f = Sl f := rfl

lemma norm_S_apply (f : E) : ‖S f‖ = ‖f‖ := norm_Sl f

lemma norm_S_le : ‖S‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun f => by rw [norm_S_apply, one_mul])

lemma adjoint_mul_S : ContinuousLinearMap.adjoint S * S = 1 :=
  (ContinuousLinearMap.norm_map_iff_adjoint_comp_self S).mp norm_S_apply

lemma S_not_isUnit : ¬ IsUnit S := by
  rintro ⟨u, hu⟩
  have h0 : ((↑u : E →L[ℂ] E) * (↑u⁻¹ : E →L[ℂ] E)) (lp.single 2 0 (1 : ℂ)) =
      lp.single 2 0 (1 : ℂ) := by
    rw [Units.mul_inv]; rfl
  have h1 : S ((↑u⁻¹ : E →L[ℂ] E) (lp.single 2 0 (1 : ℂ))) = lp.single 2 0 (1 : ℂ) := by
    rw [← hu]; exact h0
  have h2 := congrArg (fun g : E => (g : ℕ → ℂ) 0) h1
  simp only [S_apply, Sl_zero] at h2
  rw [lp.single_apply_self] at h2
  exact zero_ne_one h2

/-- The open unit disc lies in the spectrum of the shift. -/
lemma ball_subset_spectrum : Metric.ball (0 : ℂ) 1 ⊆ spectrum ℂ S := by
  intro μ hμ
  rw [mem_ball_zero_iff] at hμ
  rw [spectrum.mem_iff]
  intro hunit
  have hn : ‖μ • ContinuousLinearMap.adjoint S‖ < 1 := by
    rw [norm_smul]
    have h1 : ‖ContinuousLinearMap.adjoint S‖ ≤ 1 := by
      rw [ContinuousLinearMap.adjoint.norm_map]; exact norm_S_le
    calc ‖μ‖ * ‖ContinuousLinearMap.adjoint S‖ ≤ ‖μ‖ * 1 :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact hμ
  have hu : IsUnit (1 - μ • ContinuousLinearMap.adjoint S) := isUnit_one_sub_of_norm_lt_one hn
  have hmul : (1 - μ • ContinuousLinearMap.adjoint S) * S = -(algebraMap ℂ (E →L[ℂ] E) μ - S) := by
    rw [sub_mul, one_mul, smul_mul_assoc, adjoint_mul_S, Algebra.algebraMap_eq_smul_one]
    abel
  have hv : IsUnit ((1 - μ • ContinuousLinearMap.adjoint S) * S) := by
    rw [hmul]; exact hunit.neg
  have hS : S = (↑hu.unit⁻¹ : E →L[ℂ] E) * ((1 - μ • ContinuousLinearMap.adjoint S) * S) := by
    rw [← mul_assoc]
    have : (↑hu.unit⁻¹ : E →L[ℂ] E) * (1 - μ • ContinuousLinearMap.adjoint S) = 1 := by
      have := hu.unit.inv_mul
      rwa [IsUnit.unit_spec] at this
    rw [this, one_mul]
  apply S_not_isUnit
  rw [hS]
  exact (Units.isUnit _).mul hv

lemma spectrum_subset_closedBall : spectrum ℂ S ⊆ Metric.closedBall (0 : ℂ) 1 := by
  intro μ hμ
  rw [mem_closedBall_zero_iff]
  have h1 := spectrum.norm_le_norm_mul_of_mem hμ
  have h2 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  calc ‖μ‖ ≤ ‖S‖ * ‖(1 : E →L[ℂ] E)‖ := h1
    _ ≤ 1 * 1 := mul_le_mul norm_S_le h2 (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma ap_norm {μ : ℂ} (hμ : μ ∈ approxPointSpectrum S) : ‖μ‖ = 1 := by
  obtain ⟨u, hu1, hu2⟩ := hμ
  have hle : ∀ n, |1 - ‖μ‖| ≤ ‖S (u n) - μ • u n‖ := by
    intro n
    have := abs_norm_sub_norm_le (S (u n)) (μ • u n)
    rwa [norm_S_apply, norm_smul, hu1 n, mul_one] at this
  have h0 : |1 - ‖μ‖| ≤ 0 := ge_of_tendsto' hu2 hle
  have h1 : |1 - ‖μ‖| = 0 := le_antisymm h0 (abs_nonneg _)
  rw [abs_eq_zero] at h1
  linarith

lemma ap_subset_spectrum {μ : ℂ} (hμ : μ ∈ approxPointSpectrum S) : μ ∈ spectrum ℂ S := by
  obtain ⟨u, hu1, hu2⟩ := hμ
  rw [spectrum.mem_iff]
  rintro ⟨v, hv⟩
  have hle : ∀ n, (1 : ℝ) ≤ ‖(↑v⁻¹ : E →L[ℂ] E)‖ * ‖S (u n) - μ • u n‖ := by
    intro n
    have e0 : ((↑v⁻¹ : E →L[ℂ] E) * (↑v : E →L[ℂ] E)) (u n) = u n := by
      rw [Units.inv_mul]; rfl
    have e1 : (↑v⁻¹ : E →L[ℂ] E) ((↑v : E →L[ℂ] E) (u n)) = u n := e0
    have e2 : (↑v : E →L[ℂ] E) (u n) = -(S (u n) - μ • u n) := by
      rw [hv, Algebra.algebraMap_eq_smul_one]
      simp
    have e3 := (↑v⁻¹ : E →L[ℂ] E).le_opNorm ((↑v : E →L[ℂ] E) (u n))
    rw [e1, hu1 n, e2, norm_neg] at e3
    exact e3
  have ht : Filter.Tendsto (fun n => ‖(↑v⁻¹ : E →L[ℂ] E)‖ * ‖S (u n) - μ • u n‖) Filter.atTop
      (nhds (‖(↑v⁻¹ : E →L[ℂ] E)‖ * 0)) := hu2.const_mul _
  rw [mul_zero] at ht
  have : (1 : ℝ) ≤ 0 := ge_of_tendsto' ht hle
  linarith

theorem main :
    ∃ T : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2,
      (interior (spectrum ℂ T)).Nonempty ∧ approxPointSpectrum T ⊆ frontier (spectrum ℂ T) := by
  refine ⟨S, ⟨0, ?_⟩, ?_⟩
  · exact interior_maximal ball_subset_spectrum Metric.isOpen_ball (Metric.mem_ball_self one_pos)
  · intro μ hμ
    refine ⟨subset_closure (ap_subset_spectrum hμ), ?_⟩
    intro hint
    have h1 : μ ∈ interior (Metric.closedBall (0 : ℂ) 1) :=
      interior_mono spectrum_subset_closedBall hint
    rw [interior_closedBall (0 : ℂ) one_ne_zero, mem_ball_zero_iff, ap_norm hμ] at h1
    exact lt_irrefl _ h1

end OMA.P_mo_93995_c2

theorem OMA.solution : type_of% @OMA.S_mo_93995_c2.main := OMA.P_mo_93995_c2.main
