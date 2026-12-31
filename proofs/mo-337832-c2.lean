import OMAStatements.S_mo_337832_c2
import Mathlib

/-!
Proof of the corrected edition. Part 1: with `x = a⋆a` and `h t = (max t e)⁻¹`, the inverse is
`h(x) a⋆`. The defect `w = 1 - h(x) x` satisfies `z w = w` for `z = e h(x)`, and `‖a z‖² ≤ e`,
so `‖b a z‖ ≤ 1/2`, while `w - b a z w = (1 - b a) w ∈ 𝒥_k`; an element which a map of norm
`1/2` moves only inside a closed ideal lies in the ideal. So `h(x) a⋆` is a left inverse modulo
`𝒥_k`, hence equal to `b` there. Part 3 uses the closure of the polynomials on the closed unit
disc and the maximum principle.
-/

/-- If `w - z w` lies in a closed ideal and `‖z‖ ≤ 1/2`, then `w` lies in it. -/
lemma OMA.mem_of_sub_mul_mem {R : Type} [NormedRing R] {J : TwoSidedIdeal R}
    (hJ : IsClosed (J : Set R)) {z w : R} (hz : ‖z‖ ≤ 1 / 2) (hw : w - z * w ∈ J) : w ∈ J := by
  refine (hJ.mem_iff_infDist_zero ⟨0, J.zero_mem⟩).2 (le_antisymm ?_ Metric.infDist_nonneg)
  have : Metric.infDist w J * 2 ≤ Metric.infDist w J := by
    refine (Metric.le_infDist ⟨0, J.zero_mem⟩).2 fun k hk => ?_
    have := Metric.infDist_le_dist_of_mem (x := w) (J.add_mem hw (J.mul_mem_left z k hk))
    rw [dist_eq_norm, show w - (w - z * w + z * k) = z * (w - k) by noncomm_ring] at this
    rw [dist_eq_norm]
    nlinarith [norm_mul_le z (w - k), norm_nonneg (w - k)]
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_337832_c2.main := by
  refine ⟨fun 𝒜 _ S J hJ a => ⟨fun ⟨b, hb⟩ => ⟨‖b‖, fun k => ⟨b, le_rfl, hb k⟩⟩,
    fun ⟨M, hM⟩ => ?_⟩, ?_, ?_⟩
  · let _ := CStarAlgebra.spectralOrder 𝒜
    have := CStarAlgebra.spectralOrderedRing 𝒜
    set e : ℝ := (4 * (M ^ 2 + 1))⁻¹ with hedef
    have he : 0 < e := by positivity
    set x := star a * a with hxdef
    have hx : 0 ≤ x := star_mul_self_nonneg a
    obtain ⟨h, hh, hc⟩ : ∃ h : ℝ → ℝ, (∀ t, h t = (max t e)⁻¹) ∧ Continuous h :=
      ⟨_, fun _ => rfl,
        (continuous_id.max continuous_const).inv₀ fun t => (lt_max_of_lt_right he).ne'⟩
    set H := cfc h x
    set z := cfc (fun t => e * h t) x with hzdef
    have hz : IsSelfAdjoint z := IsSelfAdjoint.cfc
    set w := 1 - H * x with hwdef
    have hzw : z * w = w := by
      have hw : w = cfc (fun t => 1 - h t * t) x := by
        rw [cfc_sub .., cfc_const_one ℝ x, cfc_mul .., cfc_id' ℝ x]
      rw [hw, hzdef, ← cfc_mul ..]
      refine cfc_congr fun t _ => ?_
      rcases le_total t e with h' | h'
      · simp [hh, max_eq_right h', he.ne']
      · simp [hh, max_eq_left h', (he.trans_le h').ne']
    have haz : ‖a * z‖ ^ 2 ≤ e := by
      rw [sq, ← CStarRing.norm_star_mul_self, star_mul, hz.star_eq,
        show z * star a * (a * z) = z * x * z by simp only [hxdef, mul_assoc],
        ← cfc_id' ℝ x, hzdef, ← cfc_mul .., ← cfc_mul ..]
      refine norm_cfc_le he.le fun t ht => ?_
      have ht0 := spectrum_nonneg_of_nonneg hx ht
      have hm : 0 < max t e := lt_max_of_lt_right he
      have h1 := mul_inv_le_one_of_le₀ (le_max_left t e) hm.le
      have h2 := mul_inv_le_one_of_le₀ (le_max_right t e) hm.le
      rw [hh, Real.norm_of_nonneg (by positivity)]
      nlinarith [mul_le_one₀ h1 (by positivity) h2, he.le]
    refine ⟨H * star a, fun k => ?_⟩
    obtain ⟨b, hbM, hab, hba⟩ := hM k
    have hwk : w ∈ J k := by
      refine OMA.mem_of_sub_mul_mem (hJ k) (z := b * (a * z)) ?_ ?_
      · refine (norm_mul_le _ _).trans ((sq_le_sq₀ (by positivity) (by norm_num)).1 ?_)
        rw [mul_pow]
        refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hbM 2) haz (by positivity)
          (by positivity)).trans ?_
        rw [hedef, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        linarith
      · rw [mul_assoc, mul_assoc, hzw, show w - b * (a * w) = -((b * a - 1) * w) by noncomm_ring]
        exact (J k).neg_mem ((J k).mul_mem_right _ _ hba)
    have hc' : H * star a * a - 1 ∈ J k := by
      rw [mul_assoc, ← hxdef, ← neg_sub]
      exact (J k).neg_mem hwk
    refine ⟨?_, hc'⟩
    rw [show a * (H * star a) - 1 = a * b - 1 + a * ((H * star a * a - 1) * b -
      H * star a * (a * b - 1)) by noncomm_ring]
    exact (J k).add_mem hab ((J k).mul_mem_left _ _
      ((J k).sub_mem ((J k).mul_mem_right _ _ hc') ((J k).mul_mem_left _ _ hab)))
  · refine ⟨fun k => TwoSidedIdeal.ker ((ContinuousMap.evalAlgHom ℂ ℂ k).comp
        (BoundedContinuousFunction.toContinuousMapₐ ℂ)),
      .ofNormedAddCommGroupDiscrete (fun k : ℕ => 1 / ((k : ℂ) + 1)) 1 fun k => ?_,
      fun k => isClosed_eq (continuous_eval_const k) continuous_const,
      fun k f => TwoSidedIdeal.mem_ker _, fun k => rfl, fun k => ?_, ?_⟩
    · rw [← Nat.cast_succ, norm_div, norm_one, Complex.norm_natCast, one_div]
      exact Nat.cast_inv_le_one _
    · refine ⟨.const ℕ (k + 1), ?_⟩
      rw [mul_comm, and_self]
      exact (TwoSidedIdeal.mem_ker _).2
        (sub_eq_zero.2 (mul_one_div_cancel (Nat.cast_add_one_ne_zero k)))
    · rintro ⟨b, hb⟩
      obtain ⟨k, hk⟩ := exists_nat_ge ‖b‖
      have h : 1 / ((k : ℂ) + 1) * b k - 1 = 0 := (TwoSidedIdeal.mem_ker _).1 (hb k).1
      rw [sub_eq_zero, one_div, inv_mul_eq_one₀ (Nat.cast_add_one_ne_zero k)] at h
      have := b.norm_coe_le_norm k
      rw [← h, ← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ] at this
      linarith
  · let A := (polynomialFunctions (Metric.closedBall (0 : ℂ) 1)).topologicalClosure
    have : CompleteSpace A := (Subalgebra.isClosed_topologicalClosure _).completeSpace_coe
    let a : A := ⟨.restrict _ (.id ℂ), Subalgebra.le_topologicalClosure _
      (Subalgebra.mem_map.2 ⟨.X, trivial, by ext; simp⟩)⟩
    refine ⟨A, inferInstance, inferInstance, this,
      {w : Metric.closedBall (0 : ℂ) 1 // ‖w.1‖ = 1},
      fun w => TwoSidedIdeal.ker ((ContinuousMap.evalAlgHom ℂ ℂ w.1).comp A.val), a,
      fun w => isClosed_eq ((continuous_eval_const w.1).comp continuous_subtype_val)
        continuous_const, fun w => ?_, fun ⟨b, hb⟩ => ?_⟩
    · refine ⟨algebraMap ℂ A (starRingEnd ℂ w.1.1),
        (ContinuousMap.norm_le (algebraMap ℂ A _).1 zero_le_one).2
          fun _ => ((Complex.norm_conj _).trans w.2).le, ?_⟩
      rw [mul_comm (algebraMap ℂ A _), and_self]
      refine (TwoSidedIdeal.mem_ker _).2 (sub_eq_zero.2 ?_)
      change w.1.1 * starRingEnd ℂ w.1.1 = 1
      rw [Complex.mul_conj', w.2]
      simp
    · obtain ⟨_, ⟨p, -, rfl⟩, hp⟩ := Metric.mem_closure_iff.1 (a * b - 1).2 (1 / 2) one_half_pos
      rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ one_half_pos] at hp
      have h0 : ‖p.eval 0‖ ≤ 1 / 2 := by
        refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
          p.differentiable.diffContOnCl (fun z hz => ?_)
          (subset_closure (Metric.mem_ball_self one_pos))
        rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hz
        have hz' : z ∈ Metric.closedBall (0 : ℂ) 1 := by simp [hz.le]
        have h : (a * b - 1).1 ⟨z, hz'⟩ = 0 :=
          ((TwoSidedIdeal.mem_ker _).1 (hb ⟨⟨z, hz'⟩, hz⟩).1 :)
        have := hp ⟨z, hz'⟩
        change ‖(a * b - 1).1 ⟨z, hz'⟩ - p.eval z‖ < _ at this
        rw [h, zero_sub, norm_neg] at this
        exact this.le
      have := hp ⟨0, by simp⟩
      change ‖0 * b.1 ⟨0, by simp⟩ - 1 - p.eval 0‖ < _ at this
      rw [zero_mul, zero_sub] at this
      linarith [norm_le_norm_sub_add (-1 : ℂ) (p.eval 0), (norm_neg (1 : ℂ)).trans norm_one]
