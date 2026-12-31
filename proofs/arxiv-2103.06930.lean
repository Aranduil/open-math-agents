import OMAStatements.S_arxiv_2103_06930
import Mathlib
open OMA.S_arxiv_2103_06930 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_06930.main := by
  intro G _ K U _ _
  apply le_antisymm
  · exact Submodule.span_mono (Set.image_mono (by intro x hx; exact hx.1))
  · apply Submodule.span_le.mpr
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨n, hn, hkn⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := U)) k
    have h1 : classOf (k^n) = (n:ℚ) • classOf k := by
      unfold classOf
      rw [map_pow, ofMul_pow, TensorProduct.tmul_smul, Nat.cast_smul_eq_nsmul]
    have h2 : classOf k = ((n:ℚ)⁻¹) • classOf (k^n) := by
      rw [h1, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hn.ne'), one_smul]
    rw [SetLike.mem_coe, h2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k^n, ⟨K.pow_mem hk n, hkn.2⟩, rfl⟩)
