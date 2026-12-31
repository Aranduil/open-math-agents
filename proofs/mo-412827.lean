import OMAStatements.S_mo_412827
open OMA.S_mo_412827
open scoped Manifold ContDiff
namespace OMAAux_S_mo_412827

theorem main_aux : ∀ x e : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯, (∀ t, x t = t) → (∀ t, e t = Real.exp t) →
    AlgebraicIndependent ℝ ![x, e]  := by
  intro x e hx he
  rw [algebraicIndependent_iff]
  intro p hp
  have hev : ∀ t : ℝ, MvPolynomial.eval ![t, Real.exp t] p = 0 := by
    intro t
    have h := congrArg (ContMDiffMap.evalRingHom (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (N := ℝ) (R := ℝ) (n := (⊤ : ℕ∞)) t) hp
    rw [map_zero] at h
    rw [← h]
    rw [MvPolynomial.aeval_def]
    rw [MvPolynomial.eval₂_comp_left (ContMDiffMap.evalRingHom (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (N := ℝ) (R := ℝ) (n := (⊤ : ℕ∞)) t)]
    have h1 : (ContMDiffMap.evalRingHom (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (N := ℝ) (R := ℝ) (n := (⊤ : ℕ∞)) t).comp
        (algebraMap ℝ C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯) = RingHom.id ℝ := by
      ext r
      rfl
    have h2 : (ContMDiffMap.evalRingHom (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (N := ℝ) (R := ℝ) (n := (⊤ : ℕ∞)) t) ∘ ![x, e]
        = ![t, Real.exp t] := by
      funext i
      fin_cases i
      · exact hx t
      · exact he t
    rw [h1, h2]
    rfl
  -- view p as a polynomial in the second variable
  let q : Polynomial (Polynomial ℝ) :=
    MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X] p
  have hq : ∀ s t : ℝ, (q.map (Polynomial.evalRingHom s)).eval t = MvPolynomial.eval ![s, t] p := by
    intro s t
    have : (Polynomial.evalRingHom t).comp ((Polynomial.mapRingHom (Polynomial.evalRingHom s)).comp
        (MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X] :
          MvPolynomial (Fin 2) ℝ →ₐ[ℝ] Polynomial (Polynomial ℝ)).toRingHom)
        = MvPolynomial.eval ![s, t] := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [Polynomial.algebraMap_apply]
      · intro i
        fin_cases i <;> simp
    exact RingHom.congr_fun this p
  have hq0 : q = 0 := by
    by_contra hne
    have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
    apply hlc
    have hsum : ∀ t : ℝ, ∑ k ∈ Finset.range (q.natDegree + 1),
        (q.coeff k).eval t * Real.exp t ^ k = 0 := by
      intro t
      have h1 := hq t (Real.exp t)
      rw [hev t] at h1
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range] at h1
      simpa using h1
    have hlim : Filter.Tendsto (fun t => (q.leadingCoeff).eval t) Filter.atTop (nhds 0) := by
      have h2 : Filter.Tendsto (fun t => -∑ k ∈ Finset.range q.natDegree,
          (q.coeff k).eval t * Real.exp t ^ k / Real.exp t ^ q.natDegree) Filter.atTop (nhds (-∑ k ∈ Finset.range q.natDegree, (0:ℝ))) := by
        apply Filter.Tendsto.neg
        apply tendsto_finsetSum
        intro k hk
        rw [Finset.mem_range] at hk
        have h3 : Filter.Tendsto (fun t => ‖(q.coeff k).eval t / Real.exp t‖) Filter.atTop (nhds 0) := by
          have := (Polynomial.tendsto_div_exp_atTop (q.coeff k)).norm
          simpa using this
        refine squeeze_zero_norm' ?_ h3
        filter_upwards [Filter.eventually_ge_atTop 0] with t ht
        have he1 : 1 ≤ Real.exp t := Real.one_le_exp ht
        have he0 : 0 < Real.exp t := Real.exp_pos t
        rw [norm_div, norm_div, norm_mul, norm_pow, norm_pow, Real.norm_of_nonneg he0.le]
        rw [div_le_div_iff₀ (pow_pos he0 _) he0, mul_assoc, ← pow_succ]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ he1 hk) (norm_nonneg _)
      rw [Finset.sum_const_zero, neg_zero] at h2
      refine h2.congr (fun t => ?_)
      have h4 := hsum t
      rw [Finset.sum_range_succ] at h4
      have he0 : Real.exp t ^ q.natDegree ≠ 0 := pow_ne_zero _ (Real.exp_pos t).ne'
      rw [Polynomial.leadingCoeff, ← Finset.sum_div, ← neg_div, div_eq_iff he0]
      linarith
    rw [Polynomial.tendsto_nhds_iff] at hlim
    exact Polynomial.leadingCoeff_eq_zero.mp hlim.1
  apply MvPolynomial.funext
  intro v
  have hv : v = ![v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hv, ← hq, hq0]
  simp
end OMAAux_S_mo_412827

theorem OMA.solution : type_of% @OMA.S_mo_412827.main := by exact @OMAAux_S_mo_412827.main_aux
