import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H2_R1

-- Step wp-hodge-conjecture.R3.H2.R1.H3.R2.H2.R1.H3
-- Parent reduction by @William7743. We keep a common image subspace
-- for all inputs, then match it to a subspace of the annihilator.

open Module Submodule

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H2_R1.H3 := by
  classical
  intro h b D hr
  let V := Fin h -> Rat
  have dimV : finrank Rat V = h := by
    unfold V
    rw [Module.finrank_pi, Fintype.card_fin]
  -- Select r - b directions in the range, with truncated subtraction.
  let t := finrank Rat D.range - b
  have v := exists_linearIndependent_of_le_finrank
    (show t <= finrank Rat D.range from Nat.sub_le _ _)
  let W := (span Rat (Set.range v.choose)).map D.range.subtype
  have sub : W <= D.range := map_subtype_le _ _
  have dimW : finrank Rat W = t := by
    unfold W
    rw [finrank_map_subtype_eq, finrank_span_eq_card v.choose_spec, Fintype.card_fin]
  let A := W.comap D
  -- Rank-nullity on A gives exactly dim A = dim ker D + t.
  have dimA : finrank Rat W + finrank Rat D.ker = finrank Rat A := by
    have k : (D.domRestrict A).ker.map A.subtype = D.ker := by
      change (D.ker.comap A.subtype).map A.subtype = D.ker
      apply map_comap_eq_of_le
      rw [Submodule.range_subtype]
      exact LinearMap.ker_le_comap D
    have q := (D.domRestrict A).finrank_range_add_finrank_ker
    rw [LinearMap.range_domRestrict, show A.map D = W from map_comap_eq_of_le sub,
      <- finrank_map_subtype_eq A (D.domRestrict A).ker, k] at q
    exact q
  have rankD : finrank Rat D.range + finrank Rat D.ker = h :=
    D.finrank_range_add_finrank_ker.trans dimV
  have size : h <= finrank Rat A + b := by unfold t at dimW; omega
  have room : t <= finrank Rat A.dualAnnihilator := by
    have dimAnn := (Subspace.finrank_add_finrank_dualAnnihilator_eq A).trans dimV
    unfold t at dimW
    unfold t
    omega
  -- Match W to t independent functionals vanishing on all of A.
  have f := exists_linearIndependent_of_le_finrank room
  let B := (span Rat (Set.range f.choose)).map A.dualAnnihilator.subtype
  have bin : B <= A.dualAnnihilator := map_subtype_le _ _
  have same : finrank Rat W = finrank Rat B := by
    unfold B
    rw [dimW, finrank_map_subtype_eq, finrank_span_eq_card f.choose_spec, Fintype.card_fin]
  -- Extend the matching on W by an isomorphism of complements.
  have c := W.exists_isCompl
  have e := B.exists_isCompl
  have other : finrank Rat c.choose = finrank Rat e.choose := by
    have a := finrank_add_eq_of_isCompl c.choose_spec
    have d := finrank_add_eq_of_isCompl e.choose_spec
    rw [Subspace.dual_finrank_eq] at d
    omega
  let P := W.prodEquivOfIsCompl c.choose c.choose_spec
  let Q := B.prodEquivOfIsCompl e.choose e.choose_spec
  let J := LinearEquiv.ofFinrankEq W B same
  let K := LinearEquiv.ofFinrankEq c.choose e.choose other
  let L := P.symm.trans ((J.prodCongr K).trans Q)
  refine Exists.intro L (Exists.intro A (And.intro size ?_))
  intro x hx
  apply (Submodule.mem_dualAnnihilator _).mp
  apply bin
  let u : W := Subtype.mk (D x) hx
  have hu : P (u, 0) = D x := by
    change D x + (0 : Fin h -> Rat) = D x
    exact add_zero _
  have hP : P.symm (D x) = (u, 0) := P.symm_apply_eq.mpr hu.symm
  change Membership.mem B (Q ((J.prodCongr K) (P.symm (D x))))
  rw [hP]
  change Membership.mem B ((J u).val + (K 0).val)
  rw [map_zero, Submodule.coe_zero, add_zero]
  exact (J u).property
