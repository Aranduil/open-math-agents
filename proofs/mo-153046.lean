import OMAStatements.S_mo_153046
import Mathlib

/-! Same counterexample to question 2 as the previous proof: the identity and a surjective, non-injective operator `L` on `ℓ²`, joined by the segment. Here `L` is the
adjoint of the isometry `R` that sends the Hilbert basis `b` to `b 1, b 2, …`, so nothing is computed with coordinates, and separability of `ℓ²` comes from
`b.dense_span`. Along an isotopy the derivatives at `0` are surjective operators, and among those the invertible ones form a clopen set of times (`inv`). -/

open OMA.S_mo_153046 Set TopologicalSpace InnerProduct ContinuousLinearMap Manifold ContDiff

abbrev H := HilbertModel

theorem inv {A : H →L[ℝ] H} (h : Function.Surjective A) : ∃ R : H →L[ℝ] H, A * R = 1 := by
  let K := A.ker
  let e := ContinuousLinearEquiv.ofBijective (A ∘L Kᗮ.subtypeL) (LinearMap.ker_eq_bot'.2 fun u i ↦ Subtype.ext (inner_self_eq_zero.1 (u.2 u i))) (LinearMap.range_eq_top.2 fun y ↦ by
    obtain ⟨x, rfl⟩ := h y
    exact ⟨⟨_, K.sub_starProjection_mem_orthogonal x⟩, by simp [show A (K.starProjection x) = 0 from K.starProjection_apply_mem x]⟩)
  exact ⟨Kᗮ.subtypeL ∘L e.symm, ext e.apply_symm_apply⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_153046.main) := by
  intro ⟨_, h⟩
  let b : HilbertBasis ℕ ℝ H := .ofRepr (.refl ℝ H)
  have : SeparableSpace H := isSeparable_univ_iff.1 (by
    simpa [← Submodule.topologicalClosure_coe, b.dense_span] using ((countable_range b).isSeparable.span (R := ℝ)).closure)
  have := UniformSpace.secondCountable_of_separable H
  let V := (b.orthonormal.comp _ Nat.succ_injective).orthogonalFamily
  let R := V.linearIsometry
  let L := R.toContinuousLinearMap†
  have a x : L (R x) = x := ext_inner_right ℝ fun y ↦
    (adjoint_inner_left _ _ _).trans (R.inner_map_map x y)
  have c : L (b 0) = 0 := ext_inner_right ℝ fun y ↦ by
    rw [adjoint_inner_left, inner_zero_left]
    refine ((V.hasSum_linearIsometry y).mapL (innerSL ℝ (b 0))).unique ?_
    simp [inner_smul_right, b.orthonormal.inner_eq_zero, hasSum_zero]
  have ⟨U, F, i, j, k, l, m, n⟩ := h H H id L ⟨contMDiff_id, fun x ↦ by simp [Function.surjective_id]⟩ ⟨L.contDiff.contMDiff, fun x ↦ by
    rw [mfderiv_eq_fderiv, L.fderiv]; exact fun y ↦ ⟨_, a y⟩⟩ ⟨fun p ↦ (1 - p.1) • p.2 + p.1 • L p.2, by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact ContDiff.contMDiff (by fun_prop), by simp, by simp⟩
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiffOn_iff_contDiffOn] at k
  let T t := fderiv ℝ F (t, 0) ∘L .inr ℝ ℝ H
  have g := i.prod (@isOpen_univ H _)
  have o : ContinuousOn T (Icc 0 1) :=
    ((k.continuousOn_fderiv_of_isOpen g (by simp)).comp (by fun_prop : Continuous fun t : ℝ ↦ (t, (0 : H))).continuousOn fun t r ↦ ⟨j r, trivial⟩).clm_comp continuousOn_const
  have q t (r : t ∈ Icc (0 : ℝ) 1) : HasFDerivAt (fun x ↦ F (t, x)) (T t) 0 :=
    ((k.differentiableOn (by simp)).differentiableAt (g.mem_nhds ⟨j r, trivial⟩)).hasFDerivAt.comp 0 (hasFDerivAt_prodMk_right t 0)
  have s t (r : t ∈ Icc (0 : ℝ) 1) : Function.Surjective (T t) := by
    rw [← (q t r).fderiv, ← mfderiv_eq_fderiv]
    exact (n t r).2 0
  have z : T 0 = 1 := (funext l ▸ q 0 (by simp)).unique (hasFDerivAt_id 0)
  have y : T 1 = L := (funext m ▸ q 1 (by simp)).unique L.hasFDerivAt
  have : IsClopen {t : Icc (0 : ℝ) 1 | IsUnit (T t)} := by
    constructor
    · refine isClosed_of_closure_subset fun t d ↦ ?_
      have ⟨S, e⟩ := inv (s t t.2)
      have ⟨v, w, x, y⟩ := mem_closure_iff_nhds.1 d _ ((Units.isOpen.preimage ((continuousOn_iff_continuous_restrict.1 o).mul (continuous_const (y := S)))).mem_nhds (by simp [e]))
      have ⟨x, z⟩ := (Units.isUnit_units_mul x S).1 (y ▸ w)
      rw [← z] at e
      exact (Units.isUnit_mul_units _ x).1 (e ▸ isUnit_one)
    · exact Units.isOpen.preimage (continuousOn_iff_continuous_restrict.1 o)
  have := this.eq_univ ⟨⟨0, by simp⟩, z ▸ isUnit_one⟩
  have := isUnit_iff_bijective.1 (y ▸ this.ge (mem_univ ⟨1, by simp⟩) : IsUnit L)
  exact b.orthonormal.ne_zero 0 (this.1 (c.trans (map_zero L).symm))
