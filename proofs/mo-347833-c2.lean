import OMAStatements.S_mo_347833_c2

namespace OMA.S_mo_347833_c2

open Set

theorem main_proof : type_of% @OMA.S_mo_347833_c2.main := by
  refine ⟨fun c hc => ⟨fun h => ?_, fun hc1 X ι _ _ U _ _ f L hf hL _ =>
      ⟨f, hf, fun i => (hL.1 i).weaken (le_div_self (by positivity) hc hc1)⟩⟩,
    fun X ι _ _ _ U _ _ f L _ hL hL0 => ⟨fun hall => ?_, fun ⟨i, hi⟩ c _ => ?_⟩⟩
  · -- two points at distance 1 covered by the singletons: the only subordinate partition is the
    -- indicator one, whose maximum Lipschitz constant is 1
    by_contra! hc1
    have small : ∀ K, CanAlter (fun y : Iic (1:ℕ) => {y}) K → 1 ≤ K := by
      rintro K ⟨g, hg, hlip⟩
      have hz : ∀ y z, z ≠ y → g y z = 0 := fun y z h =>
        image_eq_zero_of_notMem_tsupport (mt (hg y ·) h)
      obtain ⟨a, b, hab, hd⟩ : ∃ a b : Iic (1:ℕ), b ≠ a ∧ dist a b = 1 :=
        ⟨⟨0, by simp⟩, ⟨1, by simp⟩, by simp, by simp [Subtype.dist_eq, Nat.dist_eq]⟩
      have h1 : g a a = 1 := by
        rw [← g.sum_eq_one (mem_univ a), finsum_eq_single _ _ fun y h => hz y _ h.symm]
      simpa [h1, hz a b hab, hd] using (hlip a).dist_le_mul a b
    obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate (ι := Iic (1:ℕ)) isClosed_univ _
      (fun y => isOpen_discrete {y}) (iUnion_of_singleton _).ge
    have hfl : ∀ y, LipschitzWith 1 (f y) := fun y => .mk_one fun z w => by
      obtain rfl | h := eq_or_ne z w
      · simp
      exact (Real.dist_le_of_mem_Icc_01 ⟨f.nonneg _ _, f.le_one _ _⟩ ⟨f.nonneg _ _, f.le_one _ _⟩).trans
        (Nat.pairwise_one_le_dist (Subtype.coe_ne_coe.2 h))
    exact ((div_lt_one hc).2 hc1).not_ge <| small _ <| h _ _ _ (fun y => isOpen_discrete {y})
      (iUnion_of_singleton _) f 1 hf ⟨hfl, fun K hK => small K ⟨f, hf, hK⟩⟩ one_pos
  · by_contra! hno
    choose y hy using fun i => (ne_univ_iff_exists_notMem _).1 (hno i)
    have := Fintype.ofFinite ι
    obtain ⟨j⟩ : Nonempty ι := by
      by_contra! h
      exact hL0.not_ge (hL.2 0 isEmptyElim)
    set D : NNReal := ∑ i, nndist (y j) (y i)
    obtain ⟨g, hg, hlip⟩ := hall (L * (D + 1)) (mul_pos hL0 (by positivity))
    rw [div_mul_cancel_left₀ hL0.ne'] at hlip
    have := Finset.sum_le_sum (s := .univ) fun i _ =>
      show g i (y j) ≤ ↑(D + 1)⁻¹ * ↑(nndist (y j) (y i)) by
        simpa [image_eq_zero_of_notMem_tsupport (mt (hg i ·) (hy i))] using
          (hlip i).le_add_mul (y j) (y i)
    rw [← finsum_eq_sum_of_fintype, g.sum_eq_one (mem_univ _), ← Finset.mul_sum, ← NNReal.coe_sum,
      ← NNReal.coe_mul, NNReal.one_le_coe, inv_mul_eq_div, one_le_div (by positivity)] at this
    exact (lt_add_one D).not_ge this
  · classical
    let v : ι → ℝ := Pi.single i 1
    have hv : 0 ≤ v := Pi.single_nonneg.2 zero_le_one
    have h : ∑ᶠ j, v j = 1 :=
      (finsum_eq_single _ i fun _ h => Pi.single_eq_of_ne h _).trans (Pi.single_eq_same _ _)
    refine ⟨⟨fun j => .const X (v j), locallyFinite_of_finite _, fun j _ => hv j,
      fun _ _ => h, fun _ => h.le⟩, fun j => ?_, fun j => LipschitzWith.const' _⟩
    obtain rfl | h := eq_or_ne j i
    · simp [hi]
    · show tsupport (fun _ => v j) ⊆ _
      simp [v, h, tsupport]

end OMA.S_mo_347833_c2

theorem OMA.solution : type_of% @OMA.S_mo_347833_c2.main := OMA.S_mo_347833_c2.main_proof
