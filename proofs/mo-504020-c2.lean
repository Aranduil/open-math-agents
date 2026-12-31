import OMAStatements.S_mo_504020_c2

namespace OMA.S_mo_504020_c2

noncomputable section

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

private abbrev Four := Fin 4 → ℂ
private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev Params := ℂ × ℂ × ℂ

/- The first system records four scalar values. The second records the
   same values and an extra matrix. The factors 5 and 3 are chosen so
   that 2 * 3^2 < 5^2 but 2 * 3 > 5. -/

private def values (a x y : ℂ) : Four :=
  ![a + 5 * x, a - 5 * x, a + 5 * y, a - 5 * y]

private def off (x y : ℂ) : Mat :=
  !![0, 3 * (x + Complex.I * y); 3 * (x - Complex.I * y), 0]

private def block (a x y : ℂ) : Mat :=
  a • (1 : Mat) + off x y

private lemma values_add (a x y b u v : ℂ) :
    values (a + b) (x + u) (y + v) = values a x y + values b u v := by
  funext i
  fin_cases i <;> simp [values] <;> ring

private lemma values_scale (c a x y : ℂ) :
    values (c * a) (c * x) (c * y) = c • values a x y := by
  funext i
  fin_cases i <;> simp [values, smul_eq_mul] <;> ring

private lemma off_add (x y u v : ℂ) :
    off (x + u) (y + v) = off x y + off u v := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [off, Matrix.add_apply] <;> ring

private lemma off_scale (c x y : ℂ) :
    off (c * x) (c * y) = c • off x y := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [off, Matrix.smul_apply, smul_eq_mul] <;> ring

private def scalars : Params →ₗ[ℂ] Four where
  toFun p := values p.1 p.2.1 p.2.2
  map_add' p q := values_add p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2
  map_smul' c p := values_scale c p.1 p.2.1 p.2.2

private def matrices : Params →ₗ[ℂ] Mat where
  toFun p := block p.1 p.2.1 p.2.2
  map_add' := by
    rintro ⟨a, x, y⟩ ⟨b, u, v⟩
    change block (a + b) (x + u) (y + v) = block a x y + block b u v
    simp only [block, add_smul, off_add]
    abel
  map_smul' := by
    rintro c ⟨a, x, y⟩
    change block (c * a) (c * x) (c * y) = c • block a x y
    rw [block, block, off_scale, mul_smul, smul_add]

private def both : Params →ₗ[ℂ] Four × Mat := scalars.prod matrices

private abbrev smallSys := LinearMap.range scalars
private abbrev bigSys := LinearMap.range both

private lemma scalars_inj : Function.Injective scalars := by
  rintro ⟨a, x, y⟩ ⟨b, u, v⟩ h
  have h₀ : a + 5 * x = b + 5 * u := congrFun h 0
  have h₁ : a - 5 * x = b - 5 * u := congrFun h 1
  have h₂ : a + 5 * y = b + 5 * v := congrFun h 2
  have h₃ : a - 5 * y = b - 5 * v := congrFun h 3
  have ha : a = b := by linear_combination (h₀ + h₁) / 2
  have hx : x = u := by linear_combination (h₀ - h₁) / 10
  have hy : y = v := by linear_combination (h₂ - h₃) / 10
  rw [ha, hx, hy]

private lemma both_inj : Function.Injective both := by
  intro p q h
  exact scalars_inj (congrArg Prod.fst h)

private def unitParam : Params := (1, 0, 0)

private lemma scalars_unit : scalars unitParam = 1 := by
  change values 1 0 0 = 1
  funext i
  fin_cases i <;> simp [values]

private lemma off_zero : off 0 0 = 0 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [off]

private lemma both_unit : both unitParam = 1 := by
  refine Prod.ext scalars_unit ?_
  change block 1 0 0 = 1
  simp only [block, off_zero, one_smul, add_zero]

private lemma scalars_star (p : Params) : scalars (star p) = star (scalars p) := by
  rcases p with ⟨a, x, y⟩
  change values (star a) (star x) (star y) = star (values a x y)
  funext i
  fin_cases i <;> simp [values, Complex.star_def] <;> ring

private lemma off_star (x y : ℂ) : star (off x y) = off (star x) (star y) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [off, Matrix.star_apply, Complex.star_def, Complex.conj_I] <;> ring

private lemma both_star (p : Params) : both (star p) = star (both p) := by
  refine Prod.ext (scalars_star p) ?_
  rcases p with ⟨a, x, y⟩
  change block (star a) (star x) (star y) = star (block a x y)
  simp only [block, star_add, star_smul, star_one, off_star]

private lemma small_system : IsOperatorSystem smallSys where
  one_mem := ⟨unitParam, scalars_unit⟩
  star_mem := by
    intro z hz
    obtain ⟨p, rfl⟩ := LinearMap.mem_range.mp hz
    exact ⟨star p, scalars_star p⟩
  closed := Submodule.closed_of_finiteDimensional smallSys

private lemma big_system : IsOperatorSystem bigSys where
  one_mem := ⟨unitParam, both_unit⟩
  star_mem := by
    intro z hz
    obtain ⟨p, rfl⟩ := LinearMap.mem_range.mp hz
    exact ⟨star p, both_star p⟩
  closed := Submodule.closed_of_finiteDimensional bigSys

/- On real parameters the off-diagonal part is self-adjoint and its
   square is a scalar. -/

private lemma off_real_star (x y : ℝ) : star (off x y) = off x y := by
  simp only [off_star, Complex.star_def, Complex.conj_ofReal]

set_option maxHeartbeats 400000 in
private lemma off_real_square (x y : ℝ) :
    off x y * off x y = ((9 * (x ^ 2 + y ^ 2) : ℝ) : ℂ) • (1 : Mat) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [off, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, pow_two, Complex.mul_re, Complex.mul_im] <;> ring

private lemma off_real_norm (x y : ℝ) :
    ‖off x y‖ ^ 2 = 9 * (x ^ 2 + y ^ 2) := by
  have hn : 0 ≤ 9 * (x ^ 2 + y ^ 2) := by positivity
  rw [pow_two, ← CStarRing.norm_star_mul_self, off_real_star, off_real_square,
    norm_smul, CStarRing.norm_one, mul_one, Complex.norm_of_nonneg hn]

private lemma real_diag_mono {a b : ℝ} (h : a ≤ b) :
    algebraMap ℝ Mat a ≤ algebraMap ℝ Mat b := by
  rw [← sub_nonneg, ← map_sub, Matrix.algebraMap_eq_diagonal,
    Matrix.nonneg_iff_posSemidef]
  apply Matrix.PosSemidef.diagonal
  intro i
  exact Complex.zero_le_real.mpr (sub_nonneg.mpr h)

private lemma block_nonneg_real (a x y : ℝ) (h : ‖off x y‖ ≤ a) :
    0 ≤ block a x y := by
  have hs : IsSelfAdjoint (off x y) := off_real_star x y
  have hd : (a : ℂ) • (1 : Mat) = algebraMap ℝ Mat a := by
    rw [← Algebra.algebraMap_eq_smul_one] <;> rfl
  rw [block, hd, ← neg_le_iff_add_nonneg']
  exact (neg_le_neg_iff.mpr (real_diag_mono h)).trans
    (IsSelfAdjoint.neg_algebraMap_norm_le_self hs)

private lemma pair_bounds {a x : ℂ} (hp : 0 ≤ a + 5 * x) (hm : 0 ≤ a - 5 * x) :
    a = (a.re : ℂ) ∧ x = (x.re : ℂ) ∧ 0 ≤ a.re ∧ 25 * x.re ^ 2 ≤ a.re ^ 2 := by
  simp only [Complex.nonneg_iff, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat,
    Complex.im_ofNat, zero_mul, sub_zero, add_zero] at hp hm
  obtain ⟨hp, ip⟩ := hp
  obtain ⟨hm, im⟩ := hm
  refine ⟨Complex.ext rfl ?_, Complex.ext rfl ?_, ?_, ?_⟩
  · rw [Complex.ofReal_im]
    linarith
  · rw [Complex.ofReal_im]
    linarith
  · linarith
  · nlinarith only [mul_nonneg hp hm]

private lemma block_nonneg {a x y : ℂ} (h : 0 ≤ values a x y) :
    0 ≤ block a x y := by
  obtain ⟨ha, hx, h0, h1⟩ := pair_bounds (a := a) (x := x) (h 0) (h 1)
  obtain ⟨_, hy, _, h2⟩ := pair_bounds (a := a) (x := y) (h 2) (h 3)
  rw [ha, hx, hy]
  apply block_nonneg_real
  have hs : 9 * (x.re ^ 2 + y.re ^ 2) ≤ a.re ^ 2 := by
    nlinarith only [h1, h2, sq_nonneg a.re]
  apply (sq_le_sq₀ (norm_nonneg (off x.re y.re)) h0).mp
  rw [off_real_norm]
  exact hs

private def smallEquiv : Params ≃ₗ[ℂ] smallSys :=
  LinearEquiv.ofInjective scalars scalars_inj

private def bigEquiv : Params ≃ₗ[ℂ] bigSys :=
  LinearEquiv.ofInjective both both_inj

private lemma params_separable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (e : Params ≃ₗ[ℂ] V) : TopologicalSpace.SeparableSpace V :=
  e.surjective.denseRange.separableSpace e.toLinearMap.continuous_of_finiteDimensional

private def project : bigSys ≃ₗ[ℂ] smallSys := bigEquiv.symm.trans smallEquiv

private lemma project_apply (p : Params) : project (bigEquiv p) = smallEquiv p := by
  rw [project, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

private lemma project_unit (z : bigSys) :
    (project z : Four) = 1 ↔ (z : Four × Mat) = 1 := by
  obtain ⟨p, rfl⟩ := bigEquiv.surjective z
  rw [project_apply]
  change scalars p = 1 ↔ both p = 1
  constructor
  · intro h
    rw [scalars_inj (h.trans scalars_unit.symm)]
    exact both_unit
  · intro h
    exact congrArg Prod.fst h

private lemma project_nonneg (z : bigSys) :
    0 ≤ (project z : Four) ↔ 0 ≤ (z : Four × Mat) := by
  obtain ⟨p, rfl⟩ := bigEquiv.surjective z
  rw [project_apply]
  change 0 ≤ values p.1 p.2.1 p.2.2 ↔
    0 ≤ values p.1 p.2.1 p.2.2 ∧ 0 ≤ block p.1 p.2.1 p.2.2
  exact ⟨fun h => ⟨h, block_nonneg h⟩, fun h => h.1⟩

/- Pullback through a unital positive linear equivalence is continuous
   for the topology of pointwise convergence. -/

section States

variable {A B : Type} [CStarAlgebra A] [PartialOrder A] [CStarAlgebra B] [PartialOrder B]
  {S : Submodule ℂ A} {T : Submodule ℂ B}

private def pullState [FiniteDimensional ℂ T] (f : T ≃ₗ[ℂ] S)
    (hu : ∀ x : T, (x : B) = 1 → (f x : A) = 1)
    (hp : ∀ x : T, 0 ≤ (x : B) → 0 ≤ (f x : A)) (φ : stateSpace S) :
    stateSpace T :=
  ⟨StrongDual.toWeakDual (WeakDual.toStrongDual φ.val ∘L
      f.toLinearMap.toContinuousLinearMap),
    fun x hx => φ.property.1 (f x) (hu x hx),
    fun x hx => φ.property.2 (f x) (hp x hx)⟩

private lemma pullState_continuous [FiniteDimensional ℂ T] (f : T ≃ₗ[ℂ] S)
    (hu : ∀ x : T, (x : B) = 1 → (f x : A) = 1)
    (hp : ∀ x : T, 0 ≤ (x : B) → 0 ≤ (f x : A)) :
    Continuous (pullState f hu hp) := by
  have hc : Continuous (fun φ : stateSpace S => (pullState f hu hp φ).val) := by
    apply WeakDual.continuous_of_continuous_eval
    intro x
    have hv : Continuous (fun φ : stateSpace S => φ.val) := continuous_subtype_val
    exact (WeakDual.eval_continuous (𝕜 := ℂ) (f x)).comp hv
  exact hc.subtype_mk (fun φ => (pullState f hu hp φ).property)

set_option maxHeartbeats 400000 in
private lemma states_of_equiv [FiniteDimensional ℂ S] [FiniteDimensional ℂ T]
    (f : T ≃ₗ[ℂ] S) (hu : ∀ x : T, (f x : A) = 1 ↔ (x : B) = 1)
    (hp : ∀ x : T, 0 ≤ (f x : A) ↔ 0 ≤ (x : B)) :
    AffinelyHomeomorphic (stateSpace S) (stateSpace T) := by
  have iu (x : S) (hx : (x : A) = 1) : (f.symm x : B) = 1 := by
    apply (hu _).mp
    rw [f.apply_symm_apply]
    exact hx
  have ip (x : S) (hx : 0 ≤ (x : A)) : 0 ≤ (f.symm x : B) := by
    apply (hp _).mp
    rw [f.apply_symm_apply]
    exact hx
  let e : stateSpace S ≃ₜ stateSpace T :=
    { toFun := pullState f (fun x => (hu x).mpr) (fun x => (hp x).mpr)
      invFun := pullState f.symm iu ip
      left_inv := by
        intro φ
        apply Subtype.ext
        apply DFunLike.ext
        intro x
        change φ.val (f (f.symm x)) = φ.val x
        rw [f.apply_symm_apply]
      right_inv := by
        intro φ
        apply Subtype.ext
        apply DFunLike.ext
        intro x
        change φ.val (f.symm (f x)) = φ.val x
        rw [f.symm_apply_apply]
      continuous_toFun := pullState_continuous f (fun x => (hu x).mpr) (fun x => (hp x).mpr)
      continuous_invFun := pullState_continuous f.symm iu ip }
  refine ⟨e, ?_⟩
  intro x y z t _ _ h
  apply DFunLike.ext
  intro w
  exact congrArg (fun φ : WeakDual ℂ S => φ (f w)) h

end States

/- Pass a dual isometry back through the finite-dimensional evaluation
   isomorphism. The two norm inequalities use the surjectivity of e
   in just one direction. -/

section Duality

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

private lemma norm_from_pairing (e : StrongDual ℂ E ≃ₗᵢ[ℂ] StrongDual ℂ F)
    (x : F) (y : E) (h : ∀ φ : StrongDual ℂ E, φ y = e φ x) :
    ‖y‖ = ‖x‖ := by
  apply le_antisymm
  · apply NormedSpace.norm_le_dual_bound ℂ y (norm_nonneg x)
    intro φ
    rw [h φ, mul_comm]
    have hφ := (e φ).le_opNorm x
    rw [e.norm_map] at hφ
    exact hφ
  · apply NormedSpace.norm_le_dual_bound ℂ x (norm_nonneg y)
    intro ψ
    obtain ⟨φ, rfl⟩ := e.surjective ψ
    rw [← h φ, e.norm_map, mul_comm]
    exact φ.le_opNorm y

set_option maxHeartbeats 400000 in
private lemma transfer_dual [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (e : StrongDual ℂ E ≃ₗᵢ[ℂ] StrongDual ℂ F) :
    ∃ g : F →ₗ[ℂ] E, ∀ x, ‖g x‖ = ‖x‖ := by
  let a : Module.Dual ℂ E ≃ₗ[ℂ] StrongDual ℂ E := LinearMap.toContinuousLinearMap
  let b : Module.Dual ℂ F ≃ₗ[ℂ] StrongDual ℂ F := LinearMap.toContinuousLinearMap
  let d : Module.Dual ℂ E →ₗ[ℂ] Module.Dual ℂ F :=
    ((a.trans e.toLinearEquiv).trans b.symm).toLinearMap
  let g : F →ₗ[ℂ] E := (Module.evalEquiv ℂ E).symm.toLinearMap.comp
    (d.dualMap.comp (Module.Dual.eval ℂ F))
  refine ⟨g, fun x => norm_from_pairing e x (g x) ?_⟩
  intro φ
  exact Module.apply_evalEquiv_symm_apply ℂ E φ.toLinearMap
    (d.dualMap (Module.Dual.eval ℂ F x))

end Duality

/- Four vectors have a strict maximum at their respective scalar
   coordinates. A fifth has a strict maximum in the matrix component. -/

private lemma coord_bound (x : bigSys) (i : Fin 4) : ‖x.val.1 i‖ ≤ ‖x‖ :=
  (norm_le_pi_norm x.val.1 i).trans (norm_fst_le x.val)

private lemma matrix_bound (x : bigSys) : ‖x.val.2‖ ≤ ‖x‖ :=
  norm_snd_le x.val

private def dx : Fin 4 → ℝ := ![1, -1, 0, 0]
private def dy : Fin 4 → ℝ := ![0, 0, 1, -1]

private def peak (i : Fin 4) : bigSys := bigEquiv (5, dx i, dy i)

private lemma peak_top (i : Fin 4) : 10 ≤ ‖peak i‖ := by
  apply le_trans _ (coord_bound (peak i) i)
  change 10 ≤ ‖values 5 (dx i) (dy i) i‖
  fin_cases i <;> norm_num [values, dx, dy]

set_option maxHeartbeats 400000 in
private lemma peak_elsewhere (i j : Fin 4) (h : j ≠ i) :
    ‖(peak i).val.1 j‖ < ‖peak i‖ := by
  apply lt_of_lt_of_le _ (peak_top i)
  change ‖values 5 (dx i) (dy i) j‖ < 10
  fin_cases i <;> fin_cases j <;> (try exact absurd rfl h) <;> norm_num [values, dx, dy]

private lemma peak_matrix (i : Fin 4) : ‖(peak i).val.2‖ < ‖peak i‖ := by
  have hd : dx i ^ 2 + dy i ^ 2 = 1 := by
    fin_cases i <;> norm_num [dx, dy]
  have hn := off_real_norm (dx i) (dy i)
  rw [hd] at hn
  apply lt_of_lt_of_le _ (peak_top i)
  change ‖(5 : ℂ) • (1 : Mat) + off (dx i) (dy i)‖ < 10
  apply lt_of_le_of_lt (norm_add_le _ _)
  rw [norm_smul, CStarRing.norm_one, Complex.norm_ofNat, mul_one]
  nlinarith only [hn, norm_nonneg (off (dx i) (dy i))]

private def extra : bigSys := bigEquiv (0, 1, -Complex.I)

private lemma extra_gram :
    star (off 1 (-Complex.I)) * off 1 (-Complex.I) =
      Matrix.diagonal ![(0 : ℂ), 36] := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [off, Matrix.diagonal_apply, Complex.star_def, Complex.I_mul_I]

private lemma extra_large : 5 < ‖extra‖ := by
  have h : 36 ≤ ‖Matrix.diagonal ![(0 : ℂ), 36]‖ := by
    rw [Matrix.l2_opNorm_diagonal]
    apply le_trans _ (norm_le_pi_norm ![(0 : ℂ), 36] 1)
    norm_num
  rw [← extra_gram, CStarRing.norm_star_mul_self] at h
  apply lt_of_lt_of_le _ (matrix_bound extra)
  change 5 < ‖block 0 1 (-Complex.I)‖
  rw [block, zero_smul, zero_add]
  nlinarith only [h, norm_nonneg (off 1 (-Complex.I))]

private lemma extra_coord (i : Fin 4) : ‖extra.val.1 i‖ < ‖extra‖ := by
  apply lt_of_le_of_lt _ extra_large
  change ‖values 0 1 (-Complex.I) i‖ ≤ 5
  fin_cases i <;> norm_num [values, norm_mul, Complex.norm_I]

/- If one output coordinate attained both norms, interchanging the two
   output scalars as coefficients would give equality in the triangle
   inequality. In every input component at least one bound is strict. -/

private lemma strict_sum {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (x y : V) {r s : ℝ} {a b : ℂ} (hr : 0 < r) (hs : 0 < s)
    (ha : ‖a‖ = s) (hb : ‖b‖ = r) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ s)
    (hlt : ‖x‖ < r ∨ ‖y‖ < s) :
    ‖a • x + b • y‖ < 2 * (r * s) := by
  apply lt_of_le_of_lt (norm_add_le _ _)
  rw [norm_smul, norm_smul, ha, hb]
  rw [show 2 * (r * s) = s * r + r * s by ring]
  rcases hlt with h | h
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h hs) (mul_le_mul_of_nonneg_left hy hr.le)
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx hs.le) (mul_lt_mul_of_pos_left h hr)

private lemma strict_peak_sum (i : Fin 4) (y : bigSys) (hy : ‖y.val.1 i‖ < ‖y‖)
    {a b : ℂ} (ha : ‖a‖ = ‖y‖) (hb : ‖b‖ = ‖peak i‖) :
    ‖a • peak i + b • y‖ < 2 * (‖peak i‖ * ‖y‖) := by
  have hr : 0 < ‖peak i‖ := lt_of_le_of_lt (norm_nonneg _) (peak_matrix i)
  have hs : 0 < ‖y‖ := lt_of_le_of_lt (norm_nonneg _) hy
  change ‖a • (peak i).val + b • y.val‖ < 2 * (‖peak i‖ * ‖y‖)
  rw [Prod.norm_def, max_lt_iff]
  constructor
  · have hpos : 0 < 2 * (‖peak i‖ * ‖y‖) := by positivity
    apply (pi_norm_lt_iff hpos).mpr
    intro j
    change ‖a • (peak i).val.1 j + b • y.val.1 j‖ < 2 * (‖peak i‖ * ‖y‖)
    apply strict_sum _ _ hr hs ha hb (coord_bound (peak i) j) (coord_bound y j)
    by_cases h : j = i
    · exact Or.inr (h.symm ▸ hy)
    · exact Or.inl (peak_elsewhere i j h)
  · exact strict_sum (peak i).val.2 y.val.2 hr hs ha hb
      (matrix_bound (peak i)) (matrix_bound y) (Or.inl (peak_matrix i))

private lemma no_shared_coord (f : bigSys →ₗ[ℂ] Four) (hf : ∀ z, ‖f z‖ = ‖z‖)
    (i : Fin 4) (y : bigSys) (hy : ‖y.val.1 i‖ < ‖y‖)
    (k : Fin 4) (hxk : ‖f (peak i) k‖ = ‖peak i‖) (hyk : ‖f y k‖ = ‖y‖) :
    False := by
  let a := f y k
  let b := f (peak i) k
  have hlt := strict_peak_sum i y hy (a := a) (b := b) hyk hxk
  have h := norm_le_pi_norm (f (a • peak i + b • y)) k
  rw [hf, f.map_add, f.map_smul, f.map_smul] at h
  change ‖a * b + b * a‖ ≤ ‖a • peak i + b • y‖ at h
  have he : ‖a * b + b * a‖ = 2 * (‖peak i‖ * ‖y‖) := by
    rw [show a * b + b * a = 2 * (b * a) by ring, norm_mul, norm_mul,
      Complex.norm_two, show ‖b‖ = ‖peak i‖ from hxk, show ‖a‖ = ‖y‖ from hyk]
  rw [he] at h
  exact not_le_of_gt hlt h

private lemma attains (v : Four) (hv : 0 < ‖v‖) : ∃ i, ‖v i‖ = ‖v‖ := by
  by_contra hn
  have h : ‖v‖ < ‖v‖ := by
    apply (pi_norm_lt_iff hv).mpr
    intro i
    exact lt_of_le_of_ne (norm_le_pi_norm v i) (fun hi => hn ⟨i, hi⟩)
  exact lt_irrefl _ h

private lemma no_embedding (f : bigSys →ₗ[ℂ] Four) (hf : ∀ z, ‖f z‖ = ‖z‖) :
    False := by
  have hpeak (i : Fin 4) : ∃ k, ‖f (peak i) k‖ = ‖peak i‖ := by
    rw [← hf (peak i)]
    apply attains
    rw [hf]
    exact lt_of_le_of_lt (norm_nonneg _) (peak_matrix i)
  choose k hk using hpeak
  have hinj : Function.Injective k := by
    intro i j hij
    by_contra hne
    apply no_shared_coord f hf i (peak j) (peak_elsewhere j i hne) (k i) (hk i)
    rw [hij]
    exact hk j
  have he : 0 < ‖f extra‖ := by
    rw [hf]
    linarith only [extra_large]
  obtain ⟨j, hj⟩ := attains (f extra) he
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective hinj j
  apply no_shared_coord f hf i extra (extra_coord i) (k i) (hk i)
  rw [hi, hj, hf]

set_option maxHeartbeats 400000 in
theorem main_false : ¬ (∀ (A B : Type) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (S : Submodule ℂ A) (T : Submodule ℂ B),
    IsOperatorSystem S → IsOperatorSystem T →
    TopologicalSpace.SeparableSpace S → TopologicalSpace.SeparableSpace T →
    AffinelyHomeomorphic (stateSpace S) (stateSpace T) →
    Nonempty (StrongDual ℂ S ≃ₗᵢ[ℂ] StrongDual ℂ T)) := by
  intro h
  have hs : AffinelyHomeomorphic (stateSpace smallSys) (stateSpace bigSys) :=
    states_of_equiv project project_unit project_nonneg
  obtain ⟨e⟩ := h Four (Four × Mat) smallSys bigSys small_system big_system
    (params_separable smallEquiv) (params_separable bigEquiv) hs
  obtain ⟨g, hg⟩ := transfer_dual e
  exact no_embedding (smallSys.subtype.comp g) hg

end

end OMA.S_mo_504020_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504020_c2.main) := OMA.S_mo_504020_c2.main_false
