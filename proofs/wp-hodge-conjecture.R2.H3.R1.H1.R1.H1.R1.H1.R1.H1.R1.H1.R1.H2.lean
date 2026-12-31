import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open MvPolynomial Set
open scoped Classical ENat
noncomputable section

private theorem polySmall (I R : Type) [Countable I] [CommRing R] [Countable R] :
    Countable (MvPolynomial I R) := by
  have inj : Function.Injective (fun p : MvPolynomial I R => AddMonoidAlgebra.coeff p) := by
    rintro ⟨a⟩ ⟨b⟩ h
    change a = b at h
    cases h
    rfl
  exact inj.countable

private theorem fieldSmall (K : Type) [Field K] [Algebra K ℂ] [Countable K]
    (S : Set ℂ) (hs : S.Countable) : Countable (IntermediateField.adjoin K S) := by
  let := hs.to_subtype
  let I := MvPolynomial S K
  have : Countable I := polySmall _ _
  have co : Set.Countable ((IntermediateField.adjoin K S : Set ℂ)) := by
    refine (Set.countable_range (fun e : I × I =>
      MvPolynomial.aeval (Subtype.val : S → ℂ) e.1 /
      MvPolynomial.aeval (Subtype.val : S → ℂ) e.2)).mono ?_
    intro z hz
    obtain ⟨r,s,e⟩ := (IntermediateField.mem_adjoin_iff K z).mp hz
    exact ⟨(r,s),e.symm⟩
  exact co.to_subtype

private theorem rankTest (K : Type) [Field K] [CharZero K] [Algebra K ℂ]
    (Y : Set ℂ) (I : Type) [Fintype I] (x : I → ℂ) (ind : AlgebraicIndependent K x)
    (gen : ∀ i, x i ∈ Algebra.adjoin K Y) :
    (Fintype.card I : ℕ∞) ≤ (AlgebraicIndependent.matroid ℚ ℂ).eRk Y := by
  let M := AlgebraicIndependent.matroid K ℂ
  have hi : M.Indep (range x) :=
    AlgebraicIndependent.matroid_indep_iff.mpr ind.to_subtype_range
  have sub : range x ⊆ M.closure Y := by
    rw [show M = AlgebraicIndependent.matroid K ℂ from rfl,
      AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨i, rfl⟩
    exact (Subalgebra.mem_algebraicClosure _ _).mpr
      (isAlgebraic_algebraMap (A := ℂ) (⟨x i, gen i⟩ : Algebra.adjoin K Y))
  have le := hi.encard_le_eRk_of_subset sub
  have le := ind.injective.encard_range.trans le
  rw [M.eRk_closure_eq, ENat.card_eq_coe_fintype_card] at le
  obtain ⟨B,hB⟩ := M.exists_isBasis Y (by simp [M, AlgebraicIndependent.matroid_e])
  rw [← hB.encard_eq_eRk] at le
  have ib : AlgebraicIndependent K (fun b : B => b.val) :=
    AlgebraicIndependent.matroid_indep_iff.mp hB.indep
  have iq : (AlgebraicIndependent.matroid ℚ ℂ).Indep B :=
    AlgebraicIndependent.matroid_indep_iff.mpr
      (ib.restrictScalars (algebraMap ℚ K).injective)
  exact le.trans (iq.encard_le_eRk_of_subset hB.subset)


private theorem coefficients {T : Type} {m : ℕ} (z : T → Fin m → ℂ)
    (f : T → ℂ) (hf : f ∈ Algebra.adjoin ℂ (range (fun i t => z t i))) :
    ∃ C : Set ℂ, C.Countable ∧ ∀ (K : IntermediateField ℚ ℂ), C ⊆ K →
      ∀ t, f t ∈ Algebra.adjoin K (range (z t)) := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨i,rfl⟩ := hf
    exact ⟨∅, countable_empty, fun _ _ _ => Algebra.subset_adjoin (mem_range_self i)⟩
  | algebraMap c =>
    refine ⟨{c}, countable_singleton _, fun K h t => ?_⟩
    exact (Algebra.adjoin K (range (z t))).algebraMap_mem (⟨c,h (mem_singleton _)⟩ : K)
  | add f g _ _ h k =>
    obtain ⟨C,hC,hf⟩ := h
    obtain ⟨D,hD,hg⟩ := k
    exact ⟨C ∪ D, hC.union hD, fun K u t => Subalgebra.add_mem _
      (hf K (subset_union_left.trans u) t) (hg K (subset_union_right.trans u) t)⟩
  | mul f g _ _ h k =>
    obtain ⟨C,hC,hf⟩ := h
    obtain ⟨D,hD,hg⟩ := k
    exact ⟨C ∪ D, hC.union hD, fun K u t => Subalgebra.mul_mem _
      (hf K (subset_union_left.trans u) t) (hg K (subset_union_right.trans u) t)⟩


private theorem escape {T : Type} {r : ℕ} (A : Subalgebra ℂ (T → ℂ))
    (g : MvPolynomial (Fin r) ℂ →ₐ[ℂ] A) (E : Set T)
    (bad : ∀ p : ℕ → MvPolynomial (Fin r) ℂ, (∀ j, p j ≠ 0) →
      ∃ t ∈ E, ∀ j, (g (p j)).val t ≠ 0)
    (K : Type) [Field K] [Algebra K ℂ] [Countable K] :
    ∃ t ∈ E, AlgebraicIndependent K (fun i => (g (X i)).val t) := by
  let := polySmall (Fin r) K
  let P := {p : MvPolynomial (Fin r) K | p ≠ 0}
  have hp : P.Nonempty := ⟨1, one_ne_zero⟩
  obtain ⟨p, eq⟩ := (Set.to_countable P).exists_eq_range hp
  let f := algebraMap K ℂ
  let q := fun j => MvPolynomial.map f (p j)
  have nq : ∀ j, q j ≠ 0 := by
    intro j h
    have mem : p j ∈ P := eq.symm ▸ mem_range_self j
    exact mem ((MvPolynomial.map_injective f f.injective) (h.trans (map_zero _).symm))
  obtain ⟨t,ht,hn⟩ := bad q nq
  refine ⟨t,ht,algebraicIndependent_iff.mpr ?_⟩
  let y := fun i => (g (X i)).val t
  have he : (Pi.evalAlgHom ℂ (fun _ : T => ℂ) t).comp (A.val.comp g) = aeval y := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X]
    rfl
  intro a ha
  by_contra h
  obtain ⟨j,rfl⟩ := (show a ∈ Set.range p from eq ▸ (show a ∈ P from h))
  apply hn j
  change ((Pi.evalAlgHom ℂ (fun _ : T => ℂ) t).comp (A.val.comp g)) (q j) = 0
  rw [he, aeval_eq_eval, show q j = MvPolynomial.map f (p j) from rfl, eval_map]
  exact ha

private theorem grow {T : Type} {m r : ℕ} (z : T → Fin m → ℂ) (E : Set T)
    (K : Type) [Field K] [Algebra K ℂ] [Countable K]
    (y : T → Fin r → ℂ) (hy : ∀ t i, y t i ∈ Algebra.adjoin K (range (z t)))
    (pick : ∀ (F : Type) [Field F] [Algebra F ℂ] [Countable F],
      ∃ t ∈ E, AlgebraicIndependent F (y t)) (q : ℕ) :
    ∃ U : Finset T, (↑U : Set T) ⊆ E ∧ U.card ≤ q ∧
      ∃ (I : Type) (_ : Fintype I) (x : I → ℂ), Fintype.card I = q * r ∧
        AlgebraicIndependent K x ∧
        ∀ i, x i ∈ Algebra.adjoin K (⋃ t ∈ (↑U : Set T), range (z t)) := by
  induction q with
  | zero =>
    refine ⟨∅, by simp, by simp, Fin 0, inferInstance, fun _ => 0, by simp, ?_, ?_⟩
    · exact algebraicIndependent_empty_type_iff.mpr (algebraMap K ℂ).injective
    · intro i; exact Fin.elim0 i
  | succ q ih =>
    obtain ⟨U,u,n,I,fi,x,c,ai,mem⟩ := ih
    let F := IntermediateField.adjoin K (range x)
    have : Countable F := fieldSmall K _ (countable_range x)
    obtain ⟨t,ht,at'⟩ := pick F
    have hsub : range x ⊆ range (algebraMap F ℂ) := by
      intro a ha
      exact ⟨⟨a,IntermediateField.subset_adjoin K _ ha⟩,rfl⟩
    refine ⟨insert t U, by simpa using Set.insert_subset ht u, ?_, Fin r ⊕ I, inferInstance,
      Sum.elim (y t) x, ?_, ai.sumElim_of_tower hsub at', ?_⟩
    · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ n)
    · simp [c, Nat.succ_mul, Nat.add_comm]
    · rintro (i|i)
      · exact Algebra.adjoin_mono (Set.subset_iUnion₂_of_subset t
          (show t ∈ (↑(insert t U) : Set T) by simp) (Subset.refl _)) (hy t i)
      · apply Algebra.adjoin_mono _ (mem i)
        exact Set.iUnion₂_mono' fun s hs => ⟨s, Finset.mem_insert_of_mem hs, Subset.refl _⟩

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro T m r z E q bound g
  by_contra! bad
  let y : T → Fin r → ℂ := fun t i => (g (X i)).val t
  choose C hc incl using fun i => coefficients z (g (X i)).val (g (X i)).property
  let K := IntermediateField.adjoin ℚ (⋃ i, C i)
  have : Countable K := fieldSmall ℚ _ (countable_iUnion hc)
  have hy : ∀ t i, y t i ∈ Algebra.adjoin K (range (z t)) :=
    fun t i => incl i K ((subset_iUnion C i).trans (IntermediateField.subset_adjoin ℚ _)) t
  obtain ⟨U,u,n,I,fi,x,c,ai,mem⟩ :=
    grow z E K y hy (fun F _ _ _ => escape _ g E bad F) q
  have h := rankTest K _ I x ai mem
  rw [c] at h
  exact (not_lt_of_ge h) (bound U u n)

end
