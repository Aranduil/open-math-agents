import OMAStatements.S_mo_247824

-- Iwahori: in the expansion along column 0 only the entry (n, 1) contributes to the coefficient of t, so the characteristic
-- polynomial is Eisenstein. Hyperspecial: Hensel lifts of the n distinct roots give a monic divisor of full degree.
-- Source: https://mathoverflow.net/questions/247824 (the two type A cases in the statement)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bfbff6b7d0618229de20b266d6af9e3882a1e21b/proofs/mo-247824.lean
-- Background: Kazhdan and Lusztig, https://doi.org/10.1007/BF02787119

open PowerSeries hiding map
open Polynomial hiding X C constantCoeff X_dvd_iff coeff X_pow_dvd_iff coeff_X_pow X_ne_zero
open OMA.S_mo_247824 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_247824.main := by
  constructor
  · intro m
    refine ⟨⟨fun i j => if i < j then 1 else X, fun i j h => by simp [h.not_gt],
      fun i => by simp, by simp⟩, ?_⟩
    intro M h g
    have u : (M.map constantCoeff).IsUpperTriangular := fun i j k => h i j k.le
    have o := M.charpoly_monic
    have d : coeff 1 M.det ≠ 0 := by
      rw [det_succ_column_zero, map_sum, Finset.sum_eq_single (Fin.last m)]
      · simp [coeff_one_mul, h (Fin.last m) 0 (Fin.zero_le _), g.2]
        rw [RingHom.map_det, det_of_isUpperTriangular, ← ne_eq, Finset.prod_ne_zero_iff]
        · exact fun i _ => g.1 i
        · intro i j k
          exact h _ _ (by simpa using Fin.succ_le_castSucc_iff.2 k)
      · intro i _ k
        obtain ⟨z, e⟩ := Fin.exists_succAbove_eq k.symm
        simp only [coeff_one_mul, map_mul, h i 0 (Fin.zero_le _), RingHom.map_det]
        rw [det_eq_zero_of_row_eq_zero z fun j => h _ _ (e ▸ Fin.le_last _)]
        simp
      · simp
    have : Irreducible M.charpoly := by
      refine IsEisensteinAt.irreducible (𝓟 := Ideal.span {X}) ⟨?_, fun {i} k => ?_, fun k => d ?_⟩ span_X_isPrime o.isPrimitive (by simp [charpoly_natDegree_eq_dim])
      · simp [o.leadingCoeff, Ideal.mem_span_singleton, X_dvd_iff]
      · have := congr(Polynomial.coeff $(M.charpoly_map constantCoeff) i)
        rw [charpoly_of_isUpperTriangular _ u] at this
        simp [show ∀ i, constantCoeff (M i i) = 0 from fun i => h i i le_rfl, Polynomial.coeff_X_pow] at this
        rw [charpoly_natDegree_eq_dim, Fintype.card_fin] at k
        rw [Ideal.mem_span_singleton, X_dvd_iff, ← this, if_neg k.ne]
      · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at k
        rw [det_eq_sign_charpoly_coeff]
        exact X_pow_dvd_iff.1 (k.mul_left _) 1 one_lt_two
    have : Irreducible (M.map (algebraMap ℂ⟦X⟧ (LaurentSeries ℂ))).charpoly := by
      rw [charpoly_map]
      exact o.irreducible_iff_irreducible_map_fraction_map.1 this
    exact ⟨this.squarefree, {_}, by simpa [charpoly_monic], Multiset.prod_singleton _, by simp [charpoly_natDegree_eq_dim]⟩
  · intro n
    refine ⟨⟨diagonal fun i => X * C (i : ℂ), fun i j => ?_, ?_⟩, ?_⟩
    · by_cases i = j <;> simp_all
    · rw [LeadingGeneric, diagonal_map (by simp), charpoly_diagonal, separable_prod_X_sub_C_iff]
      intro i j
      simp [Fin.ext_iff]
    intro M h g
    choose N k using fun i j => X_dvd_iff.2 (h i j)
    have v (f : Polynomial ℂ⟦X⟧) x : constantCoeff (f.eval x) = (f.map constantCoeff).eval (constantCoeff x) := by rw [eval_map, eval₂_at_apply]
    rw [LeadingGeneric, show M.map (coeff 1) = (of N).map constantCoeff by ext i j; simp [k], charpoly_map] at g
    have m := charpoly_monic (of N)
    have L r (h : r ∈ ((of N).charpoly.map constantCoeff).roots) : ∃ a, (of N).charpoly.eval a = 0 ∧ constantCoeff a = r := by
      have h := (mem_roots'.1 h).2
      obtain ⟨a, b, c⟩ := HenselianRing.is_henselian (I := Ideal.span {(X : ℂ⟦X⟧)}) _ m (C r) (by simpa [Ideal.mem_span_singleton, X_dvd_iff, v] using h) (.map _ (by
        rw [isUnit_iff_constantCoeff, v, ← derivative_map]
        simpa using g.eval₂_derivative_ne_zero (RingHom.id ℂ) h))
      exact ⟨a, b, by simpa [Ideal.mem_span_singleton, X_dvd_iff, sub_eq_zero] using c⟩
    choose! a b c using L
    -- Count the distinct scaled lifts, then include them in the multiset of roots.
    let f := algebraMap ℂ⟦X⟧ (LaurentSeries ℂ)
    let T := ((of N).charpoly.map constantCoeff).roots.map fun r => f (X * a r)
    have hd : T.Nodup := by
      unfold T
      refine (nodup_roots g).map_on fun x i y j e => ?_
      unfold f at e
      rw [← c x i, ← c y j, mul_left_cancel₀ X_ne_zero (IsFractionRing.injective _ _ e)]
    have hc : T.card = n := by
      unfold T
      rw [Multiset.card_map, ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
        m.natDegree_map, charpoly_natDegree_eq_dim, Fintype.card_fin]
    have o := (M.map f).charpoly_monic
    have sub : T ≤ (M.map f).charpoly.roots := by
      apply (Multiset.le_iff_subset hd).2
      intro x hx
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
      apply (mem_roots o.ne_zero).2
      unfold f
      rw [charpoly_map]
      apply IsRoot.map
      have := b r hr
      rw [eval_charpoly] at this
      rw [IsRoot, eval_charpoly, show scalar _ (X * a r) - M =
        X (R := ℂ) • (scalar _ (a r) - of N) by
          ext1 i j; by_cases i = j <;> simp_all [mul_sub], det_smul, this, mul_zero]
    have e := eq_of_monic_of_dvd_of_natDegree_le
      (monic_multiset_prod_of_monic T _ fun x _ => monic_X_sub_C x) o
      ((Multiset.prod_X_sub_C_dvd_iff_le_roots o.ne_zero T).2 sub)
      (by simp [charpoly_natDegree_eq_dim, hc])
    refine ⟨?_, T.map (Polynomial.X - Polynomial.C ·), ?_, e.symm, by simp [hc]⟩
    · rw [e]
      exact ((separable_prod_X_sub_C_iff' (f := id) (s := ⟨T, hd⟩)).2 fun _ _ _ _ h => h).squarefree
    · intro p hp
      obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 hp
      exact ⟨monic_X_sub_C x, irreducible_X_sub_C x⟩
