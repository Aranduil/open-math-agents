import OMAStatements.S_oeis_a071642

open Polynomial OMA.S_oeis_a071642 IntermediateField
open scoped IntermediateField

private abbrev K := ZMod 2

private lemma c1 {n i : ℕ} (hi : i ≤ n) : (allOnes n).coeff i = 1 := by
  classical
  simp [allOnes, coeff_X_pow, Finset.mem_range, hi]

private lemma d1 (n : ℕ) : (allOnes n).natDegree = n :=
  natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_sum_le_of_forall_le _ _ fun _ hi => by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    ((c1 le_rfl).trans_ne one_ne_zero)

private lemma dP : P.natDegree = 2 := by unfold P; compute_degree!

theorem OMA.solution : type_of% @OMA.S_oeis_a071642.main := by
  classical
  ext n
  change (2 ≤ n ∧ Irreducible (allOnes n)) ↔ Irreducible (∑ i ∈ Finset.range (n + 1), P ^ i)
  rw [← show (allOnes n).comp P = ∑ i ∈ Finset.range (n + 1), P ^ i by simp [allOnes]]
  constructor
  · rintro ⟨hn, ir⟩
    have par : 2 ∣ n := by
      by_contra odd
      apply ir.not_isRoot_of_natDegree_ne_one (by rw [d1]; omega) (x := (1 : K))
      simp only [IsRoot, allOnes, eval_finsetSum, eval_pow, eval_X, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      exact (ZMod.natCast_eq_zero_iff _ 2).mpr (by omega)
    have nxt : (allOnes n).nextCoeff = 1 := by rw [nextCoeff_of_natDegree_pos (by rw [d1]; omega), d1]; exact c1 (by omega)
    have mon : (allOnes n).Monic := monic_geom_sum_X (by omega)
    refine irreducible_comp mon (by unfold P; monicity; decide) ir fun L _ _ x hx => ?_
    have int : IsIntegral K x := by by_contra h; exact mon.ne_zero (hx ▸ minpoly.eq_zero h)
    let F := K⟮x⟯
    have : FiniteDimensional K F := adjoin.finiteDimensional int
    let a := AdjoinSimple.gen K x
    have ta : Algebra.trace K F a = -1 := by simpa only [F, a, hx, nxt] using trace_adjoinSimpleGen int
    have t1 : Algebra.trace K F 1 = 0 := by
      rw [← map_one (algebraMap K F), Algebra.trace_algebraMap]
      change Module.finrank K K⟮x⟯ • (1 : K) = 0
      rw [adjoin.finrank int, hx, d1, nsmul_eq_mul, mul_one]; exact (ZMod.natCast_eq_zero_iff _ 2).mpr par
    refine irreducible_of_degree_le_three_of_not_isRoot (by rw [Finset.mem_Icc, natDegree_sub_C, natDegree_map, dP]; decide) fun y hy => ?_
    change (P.map (algebraMap K F) - C a).eval y = 0 at hy; simp [P] at hy
    have tsq : Algebra.trace K F (y ^ 2) = Algebra.trace K F y := by
      let b := Module.finBasis K F
      rw [Algebra.trace_eq_matrix_trace b, Algebra.trace_eq_matrix_trace b, map_pow, ZMod.trace_pow_card, ZMod.pow_card]
    have teq := congrArg (Algebra.trace K F) (sub_eq_zero.mp hy).symm
    rw [map_add, map_add, tsq, t1, ta] at teq
    have tw (z : K) : z + z = 0 := by rw [← two_mul, show (2 : K) = 0 by decide, zero_mul]
    rw [tw, zero_add] at teq; exact (by decide : (-1 : K) ≠ 0) teq
  · intro h
    have lg : 2 ≤ n := by
      by_contra! sm; interval_cases n
      · simp [allOnes] at h
      · apply h.not_isRoot_of_natDegree_ne_one (by rw [natDegree_comp, d1, dP]; decide) (x := (0 : K))
        norm_num [IsRoot, allOnes, P, Finset.sum_range_succ]; decide
    have ucomp {f : K[X]} (hu : IsUnit (f.comp P)) : IsUnit f := by
      have nz : f ≠ 0 := fun z => hu.ne_zero (by simp [z])
      have dg := natDegree_eq_zero_of_isUnit hu; rw [natDegree_comp, dP] at dg
      rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree nz, show f.natDegree = 0 by omega]; rfl
    exact ⟨lg, irreducible_iff.mpr ⟨fun u => by have := natDegree_eq_zero_of_isUnit u; rw [d1] at this; omega,
      fun _ _ eq => Or.imp ucomp ucomp (h.isUnit_or_isUnit (by rw [eq, mul_comp]))⟩⟩
