import OMAStatements.S_arxiv_2009_10774

-- Reduction arxiv-2009.10774.R2
-- Credit: @TheBeems
namespace OMA.R_arxiv_2009_10774_R2

open OMA.S_arxiv_2009_10774 Filter Topology

/- Xu and Zhao (arXiv:2009.10774, end of section 5) suggest using
compositions with parts 1,2,3, but their low-weight tables require sign
changes. Allow a choice of signs for each composition. For the other
direction use simultaneous approximation along a real line modulo
the integer lattice. The two witnesses need not be the same family.
Both all-weight assertions below are hypotheses. -/

private theorem separated {n : ℕ} (v : Fin n → ℝ)
    (h : ∀ i : Fin n, ∀ a : ℝ, ∃ (t : ℕ → ℝ) (z : ℕ → Fin n → ℤ),
      ∀ j, Tendsto (fun m => t m * v j - (z m j : ℝ)) atTop
        (𝓝 (if j = i then a else 0))) :
    LinearIndependent ℤ v := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  by_contra hi
  have hci : (c i : ℝ) ≠ 0 := by exact_mod_cast hi
  have hzero : ∑ j, (c j : ℝ) * v j = 0 := by
    simpa only [zsmul_eq_mul] using hc
  let a : ℝ := (1/2) / (c i : ℝ)
  obtain ⟨t, z, hz⟩ := h i a
  have hl : Tendsto
      (fun m => ∑ j, (c j : ℝ) * (t m * v j - (z m j : ℝ))) atTop
      (𝓝 (∑ j, (c j : ℝ) * (if j = i then a else 0))) := by
    exact tendsto_finsetSum _ (fun j _ => (hz j).const_mul _)
  have heq : ∑ j, (c j : ℝ) * (if j = i then a else 0) = 1 / 2 := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    dsimp [a]
    field_simp
  rw [heq] at hl
  obtain ⟨m, hm⟩ := (hl.eventually
    (Ioo_mem_nhds (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1:ℝ)/2 < 1))).exists
  let k : ℤ := -(∑ j, c j * z m j)
  have he : ∑ j, (c j : ℝ) * (t m * v j - (z m j : ℝ)) = (k : ℝ) := by
    simp only [mul_sub, Finset.sum_sub_distrib, k, Int.cast_neg, Int.cast_sum, Int.cast_mul]
    have swap : ∀ j, (c j : ℝ) * (t m * v j) = t m * ((c j : ℝ) * v j) := by
      intro j
      ring
    simp_rw [swap]
    rw [← Finset.mul_sum, hzero, mul_zero, zero_sub]
  change (∑ j, (c j : ℝ) * (t m * v j - (z m j : ℝ))) ∈ Set.Ioo (0:ℝ) 1 at hm
  rw [he] at hm
  have hk : 0 < k := by exact_mod_cast hm.1
  have hk' : k < 1 := by exact_mod_cast hm.2
  omega

/-- A spanning transversal on bounded parts, with flexible signs. -/
def H1 : Prop :=
  ∀ w : ℕ, 1 ≤ w →
    ∃ (v : Fin (expectedDimension w) → ℝ)
      (r : Fin (expectedDimension w) → ℕ)
      (k : ∀ i, Fin (r i + 1) → ℕ) (σ : ∀ i, Fin (r i + 1) → ℝ),
      Function.Injective (fun i => List.ofFn (k i)) ∧
      (∀ i, (∀ j, 0 < k i j ∧ k i j ≤ 3) ∧ (∑ j, k i j) = w ∧
        (∀ j, σ i j = 1 ∨ σ i j = -1) ∧
        (k i (Fin.last (r i)), σ i (Fin.last (r i))) ≠ (1, 1) ∧
        Tendsto (partialT (k i) (σ i)) atTop (𝓝 (v i))) ∧
      weightSpace w ≤ Submodule.span ℚ (Set.range v)

/-- Approximate arbitrary single-coordinate targets modulo integers. -/
def H2 : Prop :=
  ∀ w : ℕ, 1 ≤ w →
    ∃ v : Fin (expectedDimension w) → ℝ, (∀ i, v i ∈ weightSpace w) ∧
      ∀ i : Fin (expectedDimension w), ∀ a : ℝ,
        ∃ (t : ℕ → ℝ) (z : ℕ → Fin (expectedDimension w) → ℤ),
          ∀ j, Tendsto (fun m => t m * v j - (z m j : ℝ)) atTop
            (𝓝 (if j = i then a else 0))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2009_10774.main := by
  intro hs ha w hw
  obtain ⟨v, r, k, σ, _, hv, hspan⟩ := hs w hw
  have eq : weightSpace w = Submodule.span ℚ (Set.range v) := by
    apply le_antisymm hspan
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨hk, hsum, hσ, hadm, hlim⟩ := hv i
    unfold weightSpace
    apply Submodule.subset_span
    exact ⟨r i, k i, σ i, fun j => (hk j).1, hsum, hσ, hadm, hlim⟩
  obtain ⟨u, hu, hd⟩ := ha w hw
  have hQ : LinearIndependent ℚ u :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).mp (separated u hd)
  have hsub : Submodule.span ℚ (Set.range u) ≤ Submodule.span ℚ (Set.range v) := by
    rw [← eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hu i
  letI : Module.Finite ℚ (Submodule.span ℚ (Set.range v)) :=
    Module.Finite.span_of_finite ℚ (Set.finite_range v)
  rw [eq]
  apply le_antisymm
  · simpa only [Set.finrank, Fintype.card_fin] using (finrank_range_le_card (R := ℚ) v)
  · have hdimu : Module.finrank ℚ (Submodule.span ℚ (Set.range u)) = expectedDimension w := by
      simpa only [Fintype.card_fin] using (finrank_span_eq_card hQ)
    exact hdimu.ge.trans (Submodule.finrank_mono hsub)

end OMA.R_arxiv_2009_10774_R2