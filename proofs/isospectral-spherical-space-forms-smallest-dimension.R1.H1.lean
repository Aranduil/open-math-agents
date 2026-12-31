import OMAReductions.R_isospectral_spherical_space_forms_smallest_dimension_R1

-- Proof of isospectral-spherical-space-forms-smallest-dimension.R1.H1
-- Euler's identity gives lap (r^2 q) = (16 + 4m) q + r^2 lap q for q homogeneous of degree m.
-- By induction on the degree, c p + r^2 lap p = 0 with c > 0 forces p = 0, so lap o mul_{r^2}
-- is injective, hence surjective, on the finite-dimensional invariant homogeneous spaces;
-- rank-nullity for lap then gives the dimension recursion.

section

open OMA.S_isospectral_spherical_space_forms_smallest_dimension MvPolynomial

private noncomputable def r2 : MvPolynomial (Fin 8) ℝ := ∑ i, X i ^ 2

private instance (n : ℕ) : FiniteDimensional ℝ (homogeneousSubmodule (Fin 8) ℝ n) :=
  .of_fg (homogeneousSubmodule_fg _ _ n)

private lemma lap_apply (p : MvPolynomial (Fin 8) ℝ) : lap 8 p = ∑ i, pderiv i (pderiv i p) := by
  simp [lap]

private lemma sub_r2_eq (g : Matrix.orthogonalGroup (Fin 8) ℝ) : sub 8 g.1 r2 = r2 := by
  have h : ∀ a b, ∑ j, g.1 a j * g.1 b j = if a = b then 1 else 0 :=
    congr_fun₂ (Matrix.mem_unitaryGroup_iff.1 g.2)
  simp only [r2, sub, map_sum, map_mul, aeval_X, sq, Finset.sum_mul_sum, C_mul', smul_mul_smul_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul, h]

private lemma pderiv_sub (A : Matrix (Fin 8) (Fin 8) ℝ) (a : Fin 8) (p : MvPolynomial (Fin 8) ℝ) :
    pderiv a (sub 8 A p) = ∑ b, C (A a b) * sub 8 A (pderiv b p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [sub]
  | add p q hp hq => simp [hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have h : pderiv a (sub 8 A (X j)) = C (A a j) := by simp [sub, Pi.single_apply]
    simp [hp, h, Pi.single_apply, apply_ite (sub 8 A), mul_add, Finset.sum_add_distrib,
      Finset.mul_sum, mul_left_comm, mul_comm]

private lemma lap_sub (g : Matrix.orthogonalGroup (Fin 8) ℝ) (p : MvPolynomial (Fin 8) ℝ) :
    lap 8 (sub 8 g.1 p) = sub 8 g.1 (lap 8 p) := by
  have h : ∀ a b, ∑ j, g.1 j a * g.1 j b = if a = b then 1 else 0 :=
    congr_fun₂ (Matrix.mem_unitaryGroup_iff'.1 g.2)
  simp only [lap_apply, pderiv_sub, map_sum, C_mul', Derivation.map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul, h]

private lemma lap_r2_mul {m : ℕ} {q : MvPolynomial (Fin 8) ℝ} (hq : q.IsHomogeneous m) :
    lap 8 (r2 * q) = (16 + 4 * m : ℝ) • q + r2 * lap 8 q := by
  have h : ∀ i, pderiv i r2 = X i + X i := fun i => by simp [r2, Pi.single_apply, two_mul]
  have e : ∀ i, pderiv i (pderiv i (r2 * q)) =
      2 * q + 4 * (X i * pderiv i q) + r2 * pderiv i (pderiv i q) := fun i => by
    simp [h]
    ring
  simp only [lap_apply, e, Finset.sum_add_distrib, ← Finset.mul_sum, hq.sum_X_mul_pderiv]
  simp [Algebra.smul_def, map_ofNat]
  ring

private lemma isHomogeneous_lap {k : ℕ} {p : MvPolynomial (Fin 8) ℝ} (hp : p.IsHomogeneous k) :
    (lap 8 p).IsHomogeneous (k - 2) := by
  rw [lap_apply]
  exact .sum _ _ _ fun i _ => hp.pderiv.pderiv

private lemma lap_eq_zero {k : ℕ} (hk : k ≤ 1) {p : MvPolynomial (Fin 8) ℝ}
    (hp : p.IsHomogeneous k) : lap 8 p = 0 := by
  rw [lap_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have := (hp.pderiv (i := i)).totalDegree_le
  rw [totalDegree_eq_zero_iff_eq_C.mp (show (pderiv i p).totalDegree = 0 by omega), pderiv_C]

private lemma eq_zero {k : ℕ} {p : MvPolynomial (Fin 8) ℝ} (hp : p.IsHomogeneous k) {c : ℝ}
    (hc : 0 < c) (h : c • p + r2 * lap 8 p = 0) : p = 0 := by
  have hq : lap 8 p = 0 := by
    match k, hp with
    | 0, hp => exact lap_eq_zero zero_le_one hp
    | 1, hp => exact lap_eq_zero le_rfl hp
    | m + 2, hp =>
      have hm : (lap 8 p).IsHomogeneous m := isHomogeneous_lap hp
      refine eq_zero hm (c := c + (16 + 4 * m)) (by positivity) ?_
      rw [add_smul, add_assoc, ← lap_r2_mul hm, ← map_smul, ← map_add, h, map_zero]
  rw [hq, mul_zero, add_zero] at h
  exact (smul_eq_zero.mp h).resolve_left hc.ne'
termination_by k

theorem OMA.solution : OMA.R_isospectral_spherical_space_forms_smallest_dimension_R1.H1 := by
  intro G _
  let I : Submodule ℝ (MvPolynomial (Fin 8) ℝ) :=
    ⨅ g : G, LinearMap.ker ((sub 8 g.1.1).toLinearMap - LinearMap.id)
  have hI : ∀ p, p ∈ I ↔ ∀ g : G, sub 8 g.1.1 p = p := by simp [I, sub_eq_zero]
  refine ⟨fun k hk => ?_, fun k => ?_⟩
  · rw [invHarm, inf_of_le_left (show homogeneousSubmodule (Fin 8) ℝ k ≤ LinearMap.ker (lap 8) from
      fun p hp => lap_eq_zero hk hp)]
  let P := fun n => homogeneousSubmodule (Fin 8) ℝ n ⊓ I
  have hM : ∀ p ∈ P k, r2 * p ∈ P (k + 2) := fun p hp => by
    refine ⟨add_comm 2 k ▸ (IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X_pow i 2).mul hp.1,
      (hI _).2 fun g => ?_⟩
    rw [map_mul, sub_r2_eq, (hI _).1 hp.2]
  have hL : ∀ p ∈ P (k + 2), lap 8 p ∈ P k := fun p hp =>
    ⟨isHomogeneous_lap hp.1, (hI _).2 fun g => by rw [← lap_sub, (hI _).1 hp.2]⟩
  have hsurj := LinearMap.surjective_of_injective (f := ((lap 8).comp (LinearMap.mulLeft ℝ r2)).restrict
    (p := P k) (q := P k) fun p hp => hL _ (hM p hp)) <| (injective_iff_map_eq_zero _).2 fun p hp =>
      Subtype.ext <| eq_zero p.2.1 (c := 16 + 4 * k) (by positivity) <| by
        rw [← lap_r2_mul p.2.1]
        exact congrArg Subtype.val hp
  have hmap : (P (k + 2)).map (lap 8) = P k :=
    le_antisymm (Submodule.map_le_iff_le_comap.2 hL) fun y hy => by
      obtain ⟨x, hx⟩ := hsurj ⟨y, hy⟩
      exact ⟨_, hM _ x.2, congrArg Subtype.val hx⟩
  have h := LinearMap.finrank_range_add_finrank_ker ((lap 8).domRestrict (P (k + 2)))
  rw [LinearMap.range_domRestrict, hmap, LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_subtype, inf_right_comm] at h
  exact h.symm.trans (add_comm _ _)

end
