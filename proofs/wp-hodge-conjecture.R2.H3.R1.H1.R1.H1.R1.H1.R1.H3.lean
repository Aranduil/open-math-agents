import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1

-- Credit: @sashaMSU

open MvPolynomial in
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
  classical
  intro T _ n k z h
  let A := Algebra.adjoin ℂ (Set.range (fun i t => z t i))
  have : Algebra.FiniteType ℂ A := Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  obtain ⟨s,g,hg,hi⟩ := exists_integral_inj_algHom_of_fg ℂ A
  have hs : s ≤ k+1 := by
    by_contra! hlt
    let j := Fin.castLEEmb (show k+2 ≤ s by omega)
    exact h (g.comp (rename j)) (hg.comp (rename_injective j j.injective))
  let j := Fin.castLEEmb hs
  let e (t : T) := (Pi.evalAlgHom ℂ (fun _ : T => ℂ) t).comp A.val
  let y (t : T) := Function.extend j (((e t).comp g) ∘ X) 0
  refine ⟨y, ?_⟩
  intro i
  let a : A := ⟨fun t => z t i, Algebra.subset_adjoin ⟨i,rfl⟩⟩
  obtain ⟨p,hp,ha⟩ := hi a
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree,
      map_one, one_mul, ← Fin.sum_univ_eq_sum_range] at ha
  refine ⟨p.natDegree, fun b => -rename j (p.coeff b.val), ?_⟩
  intro t
  have he (q : MvPolynomial (Fin s) ℂ) : eval (y t) (rename j q) = e t (g q) := by
    rw [eval_rename, show y t ∘ j = ⇑((e t).comp g) ∘ X from Function.extend_comp j.injective _ _,
      ← aeval_eq_eval, ← aeval_unique]
    rfl
  have eq := congrArg (e t) ha
  simp only [map_add, map_sum, map_mul, map_pow, map_zero] at eq
  simp only [map_neg, he, neg_mul, Finset.sum_neg_distrib]
  exact (neg_eq_of_add_eq_zero_right eq)
