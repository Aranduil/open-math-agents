import OMAStatements.S_mo_132867

-- Problem: mo-132867 (statement written in this run, statements/mo-132867.lean)
-- Credit: @julianibarz

open MvPolynomial OMA.S_mo_132867

theorem mo132867_mem_zeroLocus_span {K σ : Type*} [Field K]
    {S : Set (MvPolynomial σ K)} {x : σ → K} :
    x ∈ zeroLocus K (Ideal.span S) ↔ ∀ f ∈ S, eval x f = 0 := by
  rw [zeroLocus_span]
  simp only [Set.mem_ofPred_eq, aeval_def, Algebra.algebraMap_self, eval₂_id]

theorem mo132867_redundancy {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (S : Set (MvPolynomial (Fin n) K)) (p : MvPolynomial (Fin n) K) :
    (∀ x : Fin n → K, (∀ f ∈ S, eval x f = 0) → eval x p = 0) ↔
      redundancyIdeal S p = ⊤ := by
  let A : Set (MvPolynomial (Option (Fin n)) K) :=
    rename some '' S ∪ {1 - X none * rename some p}
  change _ ↔ Ideal.span A = ⊤
  constructor
  · intro h
    have hempty : zeroLocus K (Ideal.span A) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr ?_
      intro y hy
      have hy := mo132867_mem_zeroLocus_span.mp hy
      have hp : eval (y ∘ some) p = 0 := by
        apply h
        intro f hf
        rw [← eval_rename]
        exact hy _ (Or.inl ⟨f, hf, rfl⟩)
      have haux := hy _ (Or.inr (Set.mem_singleton _))
      simp [eval_rename, hp] at haux
    rw [← Ideal.radical_eq_top, ← vanishingIdeal_zeroLocus_eq_radical (K := K),
      hempty, vanishingIdeal_empty]
  · intro h x hx
    by_contra hp
    let y : Option (Fin n) → K := fun i => i.elim (eval x p)⁻¹ x
    have hy : y ∘ some = x := rfl
    have hy0 : y none = (eval x p)⁻¹ := rfl
    have hz : y ∈ zeroLocus K (Ideal.span A) := by
      apply mo132867_mem_zeroLocus_span.mpr
      intro f hf
      rcases hf with ⟨g, hg, rfl⟩ | hf
      · rw [eval_rename, hy]
        exact hx g hg
      · obtain rfl := Set.mem_singleton_iff.mp hf
        simp [eval_rename, hy, hy0, hp]
    rw [h, zeroLocus_top] at hz
    exact hz

theorem OMA.solution : type_of% @OMA.S_mo_132867.main := by
  refine ⟨fun S p => mo132867_redundancy S p, ?_, ?_⟩
  · intro K _ _ n S T
    simp only [← mo132867_redundancy]
    constructor
    · intro h
      constructor
      · intro p hp x hx
        exact (mo132867_mem_zeroLocus_span.mp
          (h ▸ mo132867_mem_zeroLocus_span.mpr hx)) p hp
      · intro p hp x hx
        exact (mo132867_mem_zeroLocus_span.mp
          (h.symm ▸ mo132867_mem_zeroLocus_span.mpr hx)) p hp
    · rintro ⟨hST, hTS⟩
      ext x
      simp only [mo132867_mem_zeroLocus_span]
      exact ⟨fun hx p hp => hST p hp x hx, fun hx p hp => hTS p hp x hx⟩
  · intro h
    have bad := h 1 0 0 (by simp)
    norm_num at bad
