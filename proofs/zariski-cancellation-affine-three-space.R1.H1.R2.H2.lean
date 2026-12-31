import OMAReductions.R_zariski_cancellation_affine_three_space_R1_H1_R2

/-!
Consequences of a polynomial cylinder isomorphism.

Setting the two extra variables to zero exhibits the coefficient algebra B
as a retract of a polynomial algebra in four variables. This gives a section
even modulo the square of the kernel, and allows factorizations of divisors
of products to descend to B. Noetherianity then gives unique factorization.
The transcendence degree follows from the tower through B.
-/

theorem OMA.solution : OMA.R_zariski_cancellation_affine_three_space_R1_H1_R2.H2 := by
  intro B _ _ _ he
  obtain ⟨e⟩ := he
  let i : B →ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
    e.toAlgHom.comp (IsScalarTower.toAlgHom ℂ B (MvPolynomial (Fin 2) B))
  let r : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] B :=
    (MvPolynomial.aevalTower (AlgHom.id ℂ B) (0 : Fin 2 → B)).comp e.symm.toAlgHom
  have hi (b : B) : r (i b) = b := by
    change MvPolynomial.aevalTower (AlgHom.id ℂ B) (0 : Fin 2 → B)
      (e.symm (e (MvPolynomial.C b))) = b
    rw [e.symm_apply_apply, MvPolynomial.aevalTower_C]
    rfl
  have hft : Algebra.FiniteType ℂ B :=
    Algebra.FiniteType.of_surjective r (fun b => ⟨i b, hi b⟩)
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, Algebra.FinitePresentation.of_finiteType.mp hft⟩
    refine Algebra.FormallySmooth.of_split r
      ((Ideal.Quotient.mkₐ ℂ (RingHom.ker r.toRingHom ^ 2)).comp i) ?_
    exact AlgHom.ext fun b => hi b
  · have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing ℂ B
    have : DecompositionMonoid B := by
      constructor
      intro a b c h
      have hd : i a ∣ i b * i c := by
        rw [← map_mul]
        exact map_dvd i h
      obtain ⟨u, v, hu, hv, huv⟩ := exists_dvd_and_dvd_of_dvd_mul hd
      refine ⟨r u, r v, ?_, ?_, ?_⟩
      · simpa only [hi] using map_dvd r hu
      · simpa only [hi] using map_dvd r hv
      · simpa only [hi, map_mul] using congrArg r huv
    exact ufm_of_decomposition_of_wfDvdMonoid
  · have ht := (trdeg_add_eq ℂ B (A := MvPolynomial (Fin 2) B)).trans e.trdeg_eq
    apply (Cardinal.add_nat_inj 2).mp
    norm_num at ht ⊢
    exact ht
