import OMAStatements.S_mo_364374_c2

namespace OMA.P_mo_364374_c2

open OMA.S_mo_364374_c2 Matrix LieModule

/-- The centraliser of an element on which no root vanishes is the Cartan subalgebra. -/
lemma mem_cartan {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] (h : H)
    (hh : ∀ β : Module.Dual ℂ H, IsRoot H β → β h ≠ 0) (x : L) (hx : ⁅(h : L), x⁆ = 0) :
    x ∈ H := by
  classical
  have hxt : x ∈ ⨆ χ : Weight ℂ H L, (genWeightSpace L χ).toSubmodule := by
    rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top' ℂ H L]; trivial
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hxt
  have hsum : ∑ χ ∈ f.support, ⁅h, f χ⁆ = 0 := by rw [← lie_sum]; exact hx
  have hall := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
    (LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace' ℂ H L)) f.support
    (fun χ => ⁅h, f χ⁆) (fun χ _ => (genWeightSpace L χ).lie_mem (hf χ)) hsum
  refine Submodule.sum_mem H.toSubmodule fun χ hχ => ?_
  by_cases h0 : χ.toLinear = 0
  · have h3 := hf χ
    rw [show (χ : H → ℂ) = 0 from funext (LinearMap.congr_fun h0)] at h3
    exact (LieAlgebra.rootSpace_zero_eq ℂ L H).le h3
  · obtain ⟨m, hm⟩ := exists_forall_lie_eq_smul ℂ H L χ
    have h4 : f χ = 0 := (LieSubmodule.mem_bot _).mp <|
      (disjoint_genWeightSpaceOf ℂ H L (hh χ.toLinear ⟨h0, m, hm⟩)).le_bot
        ⟨genWeightSpace_le_genWeightSpaceOf L h χ (hf χ),
          (mem_genWeightSpaceOf ..).mpr ⟨1, by simpa using hall χ hχ⟩⟩
    rw [h4]; exact zero_mem _

/-! ### The example in `sp 6` -/

abbrev G := LieAlgebra.Symplectic.sp (Fin 3) ℂ

lemma mem_G (A B C D : Matrix (Fin 3) (Fin 3) ℂ) :
    fromBlocks A B C D ∈ LieAlgebra.Symplectic.sp (Fin 3) ℂ ↔ Bᵀ = B ∧ Cᵀ = C ∧ D = -Aᵀ := by
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.J]
  simp [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg, fromBlocks_inj]
  exact ⟨fun ⟨h1, h2, _, h4⟩ => ⟨h4, h1, h2.symm⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h2, h3.symm, by simp [h3], h1⟩⟩

/-- The matrix with blocks `A`, `B`, `C`, `-Aᵀ`, as an element of `sp 6`. -/
def mk (A B C : Matrix (Fin 3) (Fin 3) ℂ)
    (hB : Bᵀ = B := by simp [← Matrix.ext_iff, Fin.forall_fin_succ])
    (hC : Cᵀ = C := by simp [← Matrix.ext_iff, Fin.forall_fin_succ]) : G :=
  ⟨fromBlocks A B C (-Aᵀ), (mem_G _ _ _ _).mpr ⟨hB, hC, rfl⟩⟩

lemma exists_mk (x : G) : ∃ A B C hB hC, x = mk A B C hB hC := by
  obtain ⟨x, hx⟩ := x
  rw [← fromBlocks_toBlocks x] at hx
  obtain ⟨h1, h2, h3⟩ := (mem_G ..).mp hx
  exact ⟨x.toBlocks₁₁, _, _, h1, h2, Subtype.ext (by simp [mk, ← h3, fromBlocks_toBlocks])⟩

/-- The nilpotent element of Jordan type (4, 2). -/
def n0 : G := mk !![0, 1, 0; 0, 0, 0; 0, 0, 0] !![0, 0, 0; 0, 1, 0; 0, 0, 1] 0

lemma n0_centraliser (h : G) (hh : ⁅h, n0⁆ = n0) :
    ∃ a c : G, ⁅h, a⁆ = 0 ∧ ⁅h, c⁆ = 0 ∧ ⁅a, c⁆ = (2 : ℂ) • c ∧ c ≠ 0 := by
  obtain ⟨A, B, C, hB, hC, rfl⟩ := exists_mk h
  have e := congrArg Subtype.val hh
  simp [n0, mk, Ring.lie_def, ← Matrix.ext_iff, Fin.forall_fin_succ, Matrix.mul_apply,
    Fin.sum_univ_three] at e hB hC
  obtain ⟨t1, t2, t3, t4, t5, rfl, rfl, rfl⟩ : ∃ t1 t2 t3 t4 t5 : ℂ,
      A = !![3/2, t3, t4; 0, 1/2, 0; 0, 0, 1/2] ∧ B = !![t1, 0, t2; 0, t3, t4; t2, t4, t5] ∧
      C = 0 := by
    refine ⟨B 0 0, B 0 2, A 0 1, A 0 2, B 2 2, ?_⟩
    simp [← Matrix.ext_iff, Fin.forall_fin_succ]
    and_intros <;> grind
  refine ⟨mk !![0, -t3, t4; 0, 1, 0; 0, 0, -1]
      !![-t4^2*t5 + t3^3 + t2*t4, 1/2*t4^2 - 3/2*t3^2, 3/2*t4*t5 - 1/2*t3*t4 - 1/2*t2;
         1/2*t4^2 - 3/2*t3^2, 2*t3, 0; 3/2*t4*t5 - 1/2*t3*t4 - 1/2*t2, 0, -2*t5] 0,
    mk !![0, 0, -t3; 0, 0, 1; 0, 0, 0]
      !![t3*t4*t5 + t3^2*t4 - t2*t3, -1/2*t4*t5 - 3/2*t3*t4 + 1/2*t2, -t3*t5;
         -1/2*t4*t5 - 3/2*t3*t4 + 1/2*t2, 2*t4, t5; -t3*t5, t5, 0] 0, ?_, ?_, ?_, fun h0 => ?_⟩
  iterate 3
    apply Subtype.ext
    simp [mk, Ring.lie_def, ← Matrix.ext_iff, Fin.forall_fin_succ, Matrix.mul_apply,
      Fin.sum_univ_three]
    and_intros <;> ring
  exact one_ne_zero (α := ℂ) (congrFun (congrFun (congrArg Subtype.val h0) (Sum.inl 1)) (Sum.inl 2))

lemma n0_mem : n0 ∈ ⁅(⊤ : LieIdeal ℂ G), (⊤ : LieIdeal ℂ G)⁆ := by
  have h : ⁅mk !![3/2, 0, 0; 0, 1/2, 0; 0, 0, 1/2] 0 0, n0⁆ = n0 := by
    apply Subtype.ext
    simp [n0, mk, Ring.lie_def, ← Matrix.ext_iff, Fin.forall_fin_succ, Matrix.mul_apply,
      Fin.sum_univ_three]
    norm_num
  rw [← h]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)

lemma n0_nilp : IsNilpotent (LieAlgebra.ad ℂ G n0) := by
  refine LieAlgebra.isNilpotent_ad_of_isNilpotent (x := n0) ⟨4, ?_⟩
  simp [n0, mk, pow_succ, fromBlocks_multiply, ← Matrix.ext_iff, Fin.forall_fin_succ, Matrix.vecMul,
    dotProduct, Matrix.mul_apply, Fin.sum_univ_three]

instance : LieModule.IsFaithful ℂ G (Fin 3 ⊕ Fin 3 → ℂ) := by
  rw [isFaithful_iff']
  exact fun x hx => Subtype.ext <| Matrix.ext fun i j => by
    simpa using congrFun (hx (Pi.single j 1)) i

instance : LieModule.IsIrreducible ℂ G (Fin 3 ⊕ Fin 3 → ℂ) := by
  refine .mk fun N hN => ?_
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := N.toSubmodule)
    fun h => hN ((LieSubmodule.toSubmodule_eq_bot N).mp h)
  have down : ∀ w ∈ N, ∀ i, w (Sum.inl i) ≠ 0 → Pi.single (Sum.inr i) 1 ∈ N := by
    intro w hw i hi
    refine (congrArg (· ∈ N) ?_).mpr (N.smul_mem (w (Sum.inl i))⁻¹
      (N.lie_mem (x := mk 0 0 (single i i 1)) hw))
    ext (j | j) <;> simp [mk, fromBlocks_mulVec, single_mulVec_eq, Pi.single_apply, hi]
  have up : ∀ w ∈ N, ∀ i, w (Sum.inr i) ≠ 0 → Pi.single (Sum.inl i) 1 ∈ N := by
    intro w hw i hi
    refine (congrArg (· ∈ N) ?_).mpr (N.smul_mem (w (Sum.inr i))⁻¹
      (N.lie_mem (x := mk 0 (single i i 1) 0) hw))
    ext (j | j) <;> simp [mk, fromBlocks_mulVec, single_mulVec_eq, Pi.single_apply, hi]
  obtain ⟨i, hi⟩ : ∃ i, Pi.single (Sum.inl i) 1 ∈ N := by
    obtain ⟨j | j, hj⟩ := Function.ne_iff.mp hv0
    exacts [⟨j, up _ (down v hv j hj) j (by simp)⟩, ⟨j, up v hv j hj⟩]
  have hl : ∀ j, Pi.single (Sum.inl j) 1 ∈ N := fun j => by
    refine (congrArg (· ∈ N) ?_).mpr (N.lie_mem (x := mk (single j i 1) 0 0) hi)
    ext (k | k) <;> simp [mk, single_apply, Pi.single_apply, eq_comm]
  have hs : ∀ j, Pi.single j 1 ∈ N := by
    rintro (j | j)
    exacts [hl j, down _ (hl j) j (by simp)]
  refine eq_top_iff.mpr fun w _ => ?_
  rw [← Finset.univ_sum_single w]
  refine sum_mem fun j _ => ?_
  simpa [← Pi.single_smul] using N.smul_mem (w j) (hs j)

instance : LieAlgebra.HasCentralRadical ℂ G :=
  (LieAlgebra.hasCentralRadical_and_of_isIrreducible_of_isFaithful ℂ G (Fin 3 ⊕ Fin 3 → ℂ)).1

end OMA.P_mo_364374_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_364374_c2.main) := by
  intro h
  obtain ⟨H, _, Δ, hΔ, e, ε, he, -, hsum⟩ := h _ _ OMA.P_mo_364374_c2.n0_mem
    OMA.P_mo_364374_c2.n0_nilp
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_eq_one hΔ.linearIndependent
  obtain ⟨g, rfl⟩ := (Module.evalEquiv ℂ H).surjective f
  have hh : ∀ α ∈ Δ, α g = 1 := hf
  obtain ⟨a, c, ha, hc, hac, hc0⟩ := OMA.P_mo_364374_c2.n0_centraliser g (by
    rw [hsum, lie_sum]
    exact Finset.sum_congr rfl fun α hα => by rw [lie_smul, (he α hα).2 g, hh α hα, one_smul])
  have hm := OMA.P_mo_364374_c2.mem_cartan H g fun β hβ h0 => by
    obtain ⟨c, hc⟩ := hΔ.sameSign β hβ
    have hz : ∑ α ∈ Δ, c α = 0 := by
      rw [← Nat.cast_eq_zero (R := ℂ), Nat.cast_sum]
      rcases hc with rfl | rfl <;> simpa +contextual [hh] using h0
    rw [Finset.sum_eq_zero_iff] at hz
    apply hβ.1
    rcases hc with rfl | rfl <;> simp +contextual [hz]
  have ha' := hm a ha
  have hc' := hm c hc
  have h3 : (LieModule.toEnd ℂ H H ⟨a, ha'⟩).HasEigenvector 2 ⟨c, hc'⟩ :=
    ⟨Module.End.mem_eigenspace_iff.mpr (Subtype.ext hac), fun h => hc0 (congrArg Subtype.val h)⟩
  exact two_ne_zero ((Module.End.hasEigenvalue_of_hasEigenvector h3).isNilpotent_of_isNilpotent
    (LieModule.isNilpotent_toEnd_of_isNilpotent ℂ H H _)).eq_zero
