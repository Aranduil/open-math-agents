import OMAStatements.S_mo_286306_c2

namespace OMA.P_mo_286306_c2
open OMA.S_mo_286306_c2
open CategoryTheory MonoidalCategory TensorProduct

instance chains_free (X : TopCat.{0}) (n : ℕ) : Module.Free ℤ ((chains X).X n) := by
  classical
  exact .of_equiv (ModuleCat.coprodIsoDirectSum fun _ : (TopCat.toSSet.obj X).obj (.op (.mk n)) =>
    ModuleCat.of ℤ ℤ).toLinearEquiv.symm

lemma mulMap_intCast (q : ℕ) (k : ℤ) : mulMap q (k : ZMod q) = (q : ZMod (q ^ 2)) * k := by
  simp [mulMap]

lemma shortExact (X : TopCat.{0}) (q : ℕ) (hq : q ≠ 0) : (bocksteinSeq X q).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => ?_
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    refine Module.Flat.lTensor_exact ((chains X).X n) (f := (mulMap q).toIntLinearMap)
      (g := (redMap q).toIntLinearMap) fun a => ⟨fun ha => ?_, ?_⟩
    · obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
      simp [redMap, ZMod.intCast_zmod_eq_zero_iff_dvd] at ha
      obtain ⟨m, rfl⟩ := ha
      exact ⟨m, by simp [mulMap_intCast]⟩
    · rintro ⟨b, rfl⟩
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective b
      simp [mulMap_intCast, redMap]
  · refine (ModuleCat.mono_iff_injective _).2 (Module.Flat.lTensor_preserves_injective_linearMap
      (mulMap q).toIntLinearMap ((injective_iff_map_eq_zero (mulMap q)).2 fun a ha => ?_))
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
    rw [mulMap_intCast, ← Int.cast_natCast, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd,
      Nat.cast_pow, sq] at ha
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.dvd_of_mul_dvd_mul_left (mod_cast hq) ha)
  · exact (ModuleCat.epi_iff_surjective _).2
      (LinearMap.lTensor_surjective _ (ZMod.castHom_surjective (dvd_pow_self q two_ne_zero)))

end OMA.P_mo_286306_c2

open OMA.S_mo_286306_c2 CategoryTheory TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_286306_c2.main := by
  intro X p r hp _
  have hS := OMA.P_mo_286306_c2.shortExact X _ (pow_ne_zero r hp.ne_zero)
  refine ⟨hS, fun n h => ⟨?_, ?_⟩⟩
  · obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective
      ((chainsMod X (p ^ r)).homologyπ (n + 1))).1 inferInstance h
    obtain ⟨c, hc⟩ := TensorProduct.mk_surjective ℤ ((chains X).X (n + 1)) (ZMod (p ^ r))
      ZMod.intCast_surjective
      (TensorProduct.comm ℤ _ (ZMod (p ^ r)) ((chainsMod X (p ^ r)).iCycles (n + 1) z))
    exact ⟨c, z, ((TensorProduct.comm ℤ _ _).injective hc).symm, rfl⟩
  · rintro c ⟨z, hz, rfl⟩
    have hcyc : (chainsMod X (p ^ r)).d (n + 1) n (tensorOne (p ^ r) c) = 0 := by
      rw [← hz, ← ConcreteCategory.comp_apply, HomologicalComplex.iCycles_d]
      rfl
    have hf : Function.Exact ((p : ℤ) ^ r • (.id : ℤ →ₗ[ℤ] ℤ))
        (Int.castAddHom (ZMod (p ^ r))).toIntLinearMap := fun x =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd x _).trans (by
        rw [Nat.cast_pow]
        exact ⟨fun ⟨k, hk⟩ => ⟨k, hk.symm⟩, fun ⟨k, hk⟩ => ⟨k, hk.symm⟩⟩)
    obtain ⟨y, hy⟩ := (lTensor_exact ((chains X).X n) hf ZMod.intCast_surjective
      ((chains X).d (n + 1) n c ⊗ₜ 1)).1 (by simp; exact hcyc)
    rw [LinearMap.lTensor_smul, LinearMap.lTensor_id] at hy
    obtain ⟨b, hb⟩ : ∃ b, (p : ℤ) ^ r • b = (chains X).d (n + 1) n c := by
      refine ⟨TensorProduct.rid ℤ _ y, ?_⟩
      rw [← Int.cast_smul_eq_zsmul ℤ, ← (TensorProduct.rid ℤ _).map_smul]
      exact (congrArg _ hy).trans ((TensorProduct.rid ℤ _).apply_symm_apply _)
    have := IsAddTorsionFree.of_isTorsionFree ℤ ((chains X).X n)
    refine ⟨b, hb, fun b' h' => zsmul_right_injective
      (pow_ne_zero r (Int.natCast_ne_zero.2 hp.ne_zero)) (h'.trans hb.symm), ?_⟩
    have hδ := hS.δ_apply (n + 1) n (by simp) (tensorOne (p ^ r) c) hcyc (tensorOne ((p ^ r) ^ 2) c)
      (by change c ⊗ₜ[ℤ] (redMap _ 1) = c ⊗ₜ[ℤ] (1 : ZMod (p ^ r)); simp [redMap])
      (tensorOne (p ^ r) b) (by
        change b ⊗ₜ[ℤ] (mulMap _ 1) = (chains X).d (n + 1) n c ⊗ₜ[ℤ] (1 : ZMod ((p ^ r) ^ 2))
        rw [← hb, show mulMap (p ^ r) 1 = (p : ℤ) ^ r • (1 : ZMod ((p ^ r) ^ 2)) by
          simpa using OMA.P_mo_286306_c2.mulMap_intCast (p ^ r) 1]
        exact (TensorProduct.CompatibleSMul.int.1 _ _ _).symm) _ rfl
    obtain rfl : z = (chainsMod X (p ^ r)).cyclesMk (tensorOne (p ^ r) c) n (by simp) hcyc :=
      (ModuleCat.mono_iff_injective ((chainsMod X (p ^ r)).iCycles _)).1 inferInstance
        (by rw [hz]; exact (HomologicalComplex.i_cyclesMk (K := chainsMod X (p ^ r)) ..).symm)
    exact ⟨_, HomologicalComplex.i_cyclesMk (K := chainsMod X (p ^ r)) .., hδ.symm⟩
