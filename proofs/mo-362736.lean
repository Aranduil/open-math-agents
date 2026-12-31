import OMAStatements.S_mo_362736

open Real in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362736.main) := by
  intro h
  let f : ℝ → ℝ := fun x => cos (x⁻¹ * π) / x
  have hf : ∀ n : ℕ, f (-(n : ℝ)⁻¹) = -n * (-1) ^ n := fun n => by
    simp [f, div_eq_inv_mul, cos_nat_mul_pi]
  have hc : ∀ g : C(unitInterval, ℝ), g 0 ≠ 0 → ContinuousAt (fun g : C(unitInterval, ℝ) => f (g 0)) g :=
    fun g hg =>
      have h0 := (continuous_eval_const (F := C(unitInterval, ℝ)) 0).continuousAt (x := g)
      (continuous_cos.continuousAt.comp ((h0.inv₀ hg).mul_const π)).div h0 hg
  let S : Set C(unitInterval, ℝ) := {g | g 0 < 0 ∧ g 1 ≤ f (g 0)}
  have hS : IsConnected S := by
    let e : C(unitInterval, ℝ) := ⟨_, continuous_subtype_val⟩
    have : S = (fun g : C(unitInterval, ℝ) => g + f (g 0) • e) '' {g | g 0 < 0 ∧ g 1 ≤ 0} := by
      ext g
      refine ⟨fun h => ⟨g - f (g 0) • e, by simpa [e, S] using h, by simp [e]⟩, ?_⟩
      rintro ⟨g, hg, rfl⟩
      simpa [e, S] using hg
    rw [this]
    refine .image (Convex.isConnected ?_ ⟨-1, by simp⟩) _ fun g hg => ContinuousAt.continuousWithinAt
      (continuousAt_id.add ((hc g hg.1.ne).smul continuousAt_const))
    exact fun a ha b hb s t hs ht hst =>
      ⟨convex_Iio (0 : ℝ) ha.1 hb.1 hs ht hst, convex_Iic (0 : ℝ) ha.2 hb.2 hs ht hst⟩
  have h1 : ∀ n : ℕ, Odd n → .const _ (-(n : ℝ)⁻¹) ∈ S := fun n hn => by
    have : -(n : ℝ)⁻¹ < 0 := by simpa using hn.pos
    refine ⟨this, this.le.trans ?_⟩
    simp [hf, hn.neg_one_pow]
  have h0 : 0 ∈ closure S :=
    mem_closure_of_frequently_of_tendsto (Nat.frequently_odd.mono h1)
      ((ContinuousMap.continuous_const'.tendsto' 0 0 rfl).comp
        (by simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).neg))
  have hpc := h (closure S) isClosed_closure hS.closure fun a ha b hb =>
    map_mem_closure₂
      (ContinuousMap.continuous_of_continuous_uncurry _ (by dsimp [Function.uncurry_def]; fun_prop))
      ha hb fun a ha b hb =>
      ⟨min_lt_of_left_lt ha.1,
        min_rec' (min (a 1) (b 1) ≤ f ·) (min_le_of_left_le ha.2) (min_le_of_right_le hb.2)⟩
  obtain ⟨γ, hγ⟩ := hpc.joinedIn _ (subset_closure (h1 1 odd_one)) 0 h0
  obtain ⟨M, hM⟩ := (isCompact_range (by fun_prop : Continuous fun t => γ t 1)).bddBelow
  obtain ⟨k, hk⟩ := exists_nat_gt (-M)
  obtain ⟨t, ht⟩ : -((2 * (k + 1) : ℕ) : ℝ)⁻¹ ∈ Set.range fun t => γ t 0 :=
    intermediate_value_univ 0 1 (by fun_prop)
      ⟨by simpa using inv_le_one_of_one_le₀ ((Nat.one_le_cast (α := ℝ)).2 (by omega : 1 ≤ 2 * (k + 1))),
        by simp; positivity⟩
  have h2 : γ t 0 ≠ 0 := ne_of_eq_of_ne ht (neg_ne_zero.2 (by positivity))
  have := ContinuousWithinAt.closure_le (hγ t) (continuous_eval_const 1).continuousWithinAt
    (hc _ h2).continuousWithinAt fun g hg => hg.2
  have h3 : M ≤ γ t 1 := hM ⟨t, rfl⟩
  dsimp only at ht
  simp only [ht, hf] at this
  simp [pow_mul] at this
  linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
