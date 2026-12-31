import OMAStatements.S_mo_351318

-- Problem: mo-351318 (statement written in this run, statements/mo-351318.lean)
-- Credit: @julianibarz

open OMA.S_mo_351318 Set Filter Finset Topology Matrix

theorem OMA.solution : type_of% @OMA.S_mo_351318.main := by
  intro m n E f a b ha ⟨z, hz⟩
  let G := Feasible E f
  let F := objective a b
  let D := linearChange a b
  have L (x v) (t : ℝ) : F (x + t • v) = F x + t * D x v + t ^ 2 * ∑ i, a i * v i ^ 2 := by
    simp only [F, objective, D, linearChange, mul_sum, ← sum_add_distrib]
    congr! 1
    simp
    ring
  have M {x} (hx : G x) (hm : ∀ y, G y → F x ≤ F y) : Candidate E f a b x := by
    refine ⟨hx, λ v hv h0 ↦ ?_⟩
    have hl : IsLocalMin (λ t : ℝ ↦ F (x + t • v)) 0 := by
      have : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 ≤ x i + t * v i := eventually_all.2 λ i ↦ by
        by_cases hi : x i = 0
        · simp [hi, h0 i hi]
        · exact (tendsto_const_nhds.add (tendsto_id.mul_const _)).eventually_const_le
            (by simpa using (hx.2 i).lt_of_ne' hi)
      filter_upwards [this] with t ht
      simpa using hm (x + t • v) ⟨by simp [mulVec_add, mulVec_smul, hv, hx.1], ht⟩
    simpa (disch := fun_prop) [L,deriv_fun_add] using hl.deriv_eq_zero
  have ⟨p, hp, hm⟩ : ∃ x, G x ∧ ∀ y, G y → F x ≤ F y := by
    have hc : Continuous F := by
      unfold F objective
      fun_prop
    let S := {x | G x ∧ F x ≤ F z}
    have : IsClosed S := ((isClosed_eq (by fun_prop) continuous_const).inter isClosed_Ici).inter (isClosed_le hc continuous_const)
    have : IsCompact S := isCompact_Icc.of_isClosed_subset (s := Icc 0 λ _ ↦ F z + ∑ i, (2 * b i + 1) ^ 2 / (4 * a i)) this λ x h ↦ ⟨h.1.2, λ i ↦ by
      refine (single_le_sum (λ j _ ↦ h.1.2 j) (mem_univ i)).trans (.trans ?_ (add_le_add_left h.2 _))
      unfold F objective
      rw [← sum_add_distrib]
      gcongr with i
      have := ha i
      rw [← sub_nonneg]
      field_simp
      nlinarith [sq_nonneg (2 * a i * x i - (2 * b i + 1))]⟩
    have ⟨x, hx, h⟩ := this.exists_isMinOn ⟨z, hz, le_rfl⟩ hc.continuousOn
    exact ⟨x, hx.1, λ y hy ↦ (le_total (F y) (F z)).elim (λ k ↦ h ⟨hy, k⟩) hx.2.trans⟩
  refine ⟨⟨p, M hp hm⟩, .of_injOn (f := λ x ↦ {i | x i = 0}) (mapsTo_univ _ _) (λ x hx y hy h ↦ ?_) finite_univ,
    by have := M hp hm; grind [Candidate]⟩
  have h i : x i = 0 ↔ y i = 0 := Set.ext_iff.1 h i
  have : ∑ i, 2 * a i * (x i - y i) ^ 2 = D x (x - y) - D y (x - y) := by
    simp only [D, linearChange, ← sum_sub_distrib]
    congr! 1
    simp
    ring
  have e : E.mulVec (x-y) = 0 := by simp [mulVec_sub, hx.1.1, hy.1.1]
  unfold D at this
  rw [hx.2 _ e (by simp_all), hy.2 _ e (by simp_all), sub_self, sum_eq_zero_iff_of_nonneg λ i _ ↦ by have := ha i; positivity] at this
  ext i
  simpa [(ha i).ne', sub_eq_zero] using this i (mem_univ i)
