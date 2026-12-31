import OMAStatements.S_arxiv_2608_15856
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_15856.main := by
  classical
  intro k A _ _ _ 𝒜 _ _ h0
  obtain ⟨T, hT, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := A)
    {a : A | ∃ d, 0 < d ∧ a ∈ 𝒜 d}).1 (IsNoetherian.noetherian _)
  have key : ∀ n, ∃ S : Finset A, (S : Set A) ⊆ Algebra.adjoin k (T : Set A) ∧
      ∀ m ≤ n, 𝒜 m ≤ Submodule.span k (S : Set A) := by
    intro n
    induction n with
    | zero =>
      refine ⟨{1}, by simp, fun m hm x hx => ?_⟩
      obtain rfl := Nat.le_zero.1 hm
      obtain ⟨c, rfl⟩ := h0.subset hx
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ c (Submodule.subset_span (by simp))
    | succ n ih =>
      obtain ⟨S, hSB, hS⟩ := ih
      refine ⟨S ∪ Finset.image₂ (· * ·) S T, ?_, fun m hm => ?_⟩
      · rw [Finset.coe_union, Finset.coe_image₂]
        exact Set.union_subset hSB (Set.image2_subset_iff.2 fun s hs t ht =>
          Subalgebra.mul_mem _ (hSB hs) (Algebra.subset_adjoin ht))
      · rcases hm.lt_or_eq with h | rfl
        · exact (hS m (by omega)).trans (Submodule.span_mono (by simp))
        · intro x hx
          refine Submodule.span_mono (Finset.coe_subset.2 Finset.subset_union_right) ?_
          obtain ⟨f, -, rfl⟩ := Submodule.mem_span_finset.1
            (hspan ▸ Submodule.subset_span ⟨n+1, n.succ_pos, hx⟩ : x ∈ Submodule.span A (T : Set A))
          rw [← DirectSum.decompose_of_mem_same 𝒜 hx, DirectSum.decompose_sum,
            DFinsupp.finsetSum_apply, Submodule.coe_sum]
          refine Submodule.sum_mem _ fun t ht => ?_
          obtain ⟨d, hd, htd⟩ := hT ht
          rw [smul_eq_mul, DirectSum.coe_decompose_mul_of_right_mem 𝒜 _ htd]
          split_ifs with hle
          · rw [Finset.coe_image₂, Set.image2_mul, ← Submodule.span_mul_span]
            exact Submodule.mul_mem_mul (hS _ (by omega) (SetLike.coe_mem _))
              (Submodule.subset_span ht)
          · exact Submodule.zero_mem _
  have : iSup 𝒜 ≤ Subalgebra.toSubmodule (Algebra.adjoin k (T : Set A)) :=
    iSup_le fun i => let ⟨S, hSB, hS⟩ := key i; (hS i le_rfl).trans (Submodule.span_le.2 hSB)
  rw [(DirectSum.Decomposition.isInternal 𝒜).submodule_iSup_eq_top] at this
  exact ⟨⟨T, top_unique fun a _ => this Submodule.mem_top⟩, fun n =>
    let ⟨S, _, hS⟩ := key n; Submodule.finiteDimensional_of_le (hS n le_rfl)⟩
