import OMAReductions.R_mo_395834_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-! Parametrizing an ambiently planar disk. Credit: @damred. The planar open-mapping proof and its supporting lemmas are reused from the merged same-tree proof #394540, by the same author. -/

section
open OMA.S_mo_395834 Set Metric Topology

/-- Planar invariance of domain at the centre of a disk. The rim cannot carry a continuous
logarithm of the odd nonvanishing map `z ↦ f z - f (-z)`, while a point missed near the image of
the centre would provide one, by lifting a homotopy through the exponential covering. -/
theorem disk_image_mem_nhds (f : C(closedBall (0:ℂ) 1, ℂ)) (inj : Function.Injective f) :
    range f ∈ 𝓝 (f ⟨0, mem_closedBall_self zero_le_one⟩) := by
  let c : closedBall (0:ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  let S : C(sphere (0:ℂ) 1, closedBall (0:ℂ) 1) :=
    ⟨inclusion sphere_subset_closedBall, continuous_inclusion _⟩
  let R : C(Time × sphere (0:ℂ) 1, closedBall (0:ℂ) 1) :=
    ⟨fun u => ⟨-(u.1.1 • u.2.1), by simpa [abs_of_nonneg u.1.2.1] using u.1.2.2⟩, by fun_prop⟩
  have pos u : 0 < ‖f (S u.2) - f (R u)‖ := by
    refine norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)
    have : (1 + u.1.1) • u.2.1 = 0 := by
      rw [add_smul, one_smul]
      exact eq_neg_iff_add_eq_zero.1 (congrArg Subtype.val (inj h))
    exact (smul_eq_zero.1 this).elim (fun h => by linarith [u.1.2.1, h]) (ne_zero_of_mem_unit_sphere u.2)
  obtain ⟨δ, dp, sep⟩ := isCompact_univ.exists_forall_le'
    (by fun_prop : Continuous fun u => ‖f (S u.2) - f (R u)‖).continuousOn fun u _ => pos u
  refine mem_nhds_iff.2 ⟨δ, dp, fun y hy => ?_⟩
  by_contra miss
  have : ContractibleSpace (closedBall (0:ℂ) 1) := (convex_closedBall _ _).contractibleSpace ⟨0, c.2⟩
  have := (convex_closedBall (0:ℂ) 1).locallyPathConnectedSpace
  have nz p : f p - y ≠ 0 := sub_ne_zero.2 fun h => miss ⟨p, h⟩
  obtain ⟨V, ⟨-, lift⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨fun p => f p - y, by fun_prop⟩ (Complex.exp_log (nz c)) nz
  let Z : C(Time × sphere (0:ℂ) 1, {z : ℂ // z ≠ 0}) :=
    ⟨fun u => ⟨f (S u.2) - f (R u) + (1 - u.1.1) • (f c - y), fun h => by
      have : ‖f (S u.2) - f (R u)‖ ≤ ‖f c - y‖ := by
        rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_smul]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (abs_le.2 ⟨by linarith [u.1.2.2], by linarith [u.1.2.1]⟩)
      linarith [sep u trivial, mem_ball'.1 hy, dist_eq_norm (f c) y]⟩, by fun_prop⟩
  have base z : Z (0, z) = ⟨_, Complex.exp_ne_zero (V (S z))⟩ := Subtype.ext <| by
    have : R (0, z) = c := Subtype.ext (by simp [R, c])
    simpa [Z, this] using (congrFun lift (S z)).symm
  let L := Complex.isCoveringMap_exp.liftHomotopy Z (V.comp S) base
  have ex z : Complex.exp (L (1, z)) = f (S z) - f (S (-z)) := by
    have h : R (1, z) = S (-z) := Subtype.ext (by simp [R, S])
    refine (congrArg Subtype.val
      (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts Z (V.comp S) base) (1, z))).trans ?_
    simp [Z, h]
  let a z := (L (1, z)).im
  have ca : Continuous a := by fun_prop
  have := Subtype.preconnectedSpace
    (isPreconnected_sphere (by simp [Complex.rank_real_complex]) (0:ℂ) 1)
  obtain ⟨z, hz⟩ : ∃ z, a z = a (-z) := by
    let p : sphere (0:ℂ) 1 := ⟨1, by simp⟩
    rcases le_total (a p) (a (-p)) with h | h
    · exact intermediate_value_univ₂ ca (ca.comp continuous_neg) (a := p) (b := -p) h (by simpa)
    · exact intermediate_value_univ₂ ca (ca.comp continuous_neg) (a := -p) (b := p) (by simpa) h
  have odd : Complex.exp (L (1, z) - L (1, -z)) = -1 := by
    rw [Complex.exp_sub, ex, ex, neg_neg, ← neg_sub (f (S z)), div_neg, div_self]
    exact ex z ▸ Complex.exp_ne_zero _
  have := congrArg Complex.re odd
  simp [Complex.exp_re, show (L (1, z)).im = (L (1, -z)).im from hz] at this
  linarith [Real.exp_pos ((L (1, z)).re - (L (1, -z)).re)]

theorem isOpenEmbedding_of_injective {U : Set ℂ} (uo : IsOpen U) (f : C(U, ℂ))
    (inj : Function.Injective f) : IsOpenEmbedding f := by
  refine .of_continuous_injective_isOpenMap f.continuous inj
    (isOpenMap_iff_nhds_le.2 fun p s hs => ?_)
  obtain ⟨u, hu, hs⟩ := (mem_nhds_subtype _ _ _).1 hs
  obtain ⟨r, rp, h⟩ := nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem hu (uo.mem_nhds p.2))
  have m (q : closedBall (0:ℂ) 1) : p.1 + r • q.1 ∈ closedBall p.1 r := by
    simpa [abs_of_pos rp] using mul_le_of_le_one_right rp.le (mem_closedBall_zero_iff.1 q.2)
  let A : C(closedBall (0:ℂ) 1, U) := ⟨fun q => ⟨_, (h (m q)).2⟩, by fun_prop⟩
  have F := disk_image_mem_nhds (f.comp A) (inj.comp fun x y e => Subtype.ext
    (smul_right_injective ℂ rp.ne' (add_left_cancel (congrArg Subtype.val e))))
  rw [f.comp_apply, show A _ = p from Subtype.ext (by simp [A])] at F
  exact Filter.mem_of_superset F (range_subset_iff.2 fun q => hs (h (m q)).1)

theorem OMA.solution : OMA.R_mo_395834_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro P g inj E img
  let e := Complex.orthonormalBasisOneI.repr
  let J := e ⁻¹' interior P.region
  have jo : IsOpen J := isOpen_interior.preimage e.continuous
  have : Nonempty J := (P.hasInterior.preimage e.surjective).to_subtype
  obtain ⟨N, fl⟩ : ∃ N : ℂ × EuclideanSpace ℝ (Fin 1) ≃ₜ Space, ∀ u, N (u, 0) = flat (e u) :=
    ⟨(e.toHomeomorph.prodCongr (.refl _)).trans
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 2) (m := 1)).symm.toHomeomorph,
      fun u => by ext i; fin_cases i <;> rfl⟩
  let i : J → P.region := fun p => ⟨e p, interior_subset p.2⟩
  let w : C(J, ℂ) := ⟨fun p => (N.symm (E (g (i p)))).1, by fun_prop⟩
  have ew (p : J) : E (g (i p)) = N (w p, 0) := by
    obtain ⟨u, h⟩ := img (i p) p.2
    simp [w, h, show flat u = N (e.symm u, 0) by simp [fl]]
  have wo := isOpenEmbedding_of_injective jo w fun p q h => Subtype.ext <| e.injective <|
    congrArg Subtype.val <| inj <| E.injective <| (ew p).trans <| h ▸ (ew q).symm
  have hk : IsOpenEmbedding fun x : J × EuclideanSpace ℝ (Fin 1) => N (x.1, x.2) :=
    N.isOpenEmbedding.comp (jo.isOpenEmbedding_subtypeVal.prodMap .id)
  have hh : IsOpenEmbedding fun x : J × EuclideanSpace ℝ (Fin 1) => E.symm (N (w x.1, x.2)) :=
    E.symm.isOpenEmbedding.comp (N.isOpenEmbedding.comp (wo.prodMap .id))
  refine ⟨(hk.toOpenPartialHomeomorph _).symm.trans (hh.toOpenPartialHomeomorph _), fun p hp => ?_⟩
  let q : J := ⟨e.symm p.1, by simpa [J] using hp⟩
  have kq : flat p.1 = N (q.1, 0) := by simp [fl, q]
  have h1 : (hk.toOpenPartialHomeomorph _).symm (flat p.1) = (q, 0) :=
    kq ▸ hk.toOpenPartialHomeomorph_left_inv _ (x := (q, 0))
  refine ⟨⟨kq ▸ ⟨(q, 0), trivial, rfl⟩, trivial⟩, ?_⟩
  have iq : i q = p := Subtype.ext (e.apply_symm_apply _)
  simp [h1, ← ew, iq]

end
