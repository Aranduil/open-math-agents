import OMAReductions.R_gromov_conjugate_radius_scalar_curvature_bound_R1

namespace OMA.P_gromov_R1_H1

open OMA.S_gromov_conjugate_radius_scalar_curvature_bound
open OMA.R_gromov_conjugate_radius_scalar_curvature_bound_R1
open Bundle Set Filter Topology MeasureTheory intervalIntegral
open scoped Manifold ContDiff Matrix NNReal

-- ============================================================================
-- Section 1: Multivariable calculus helpers for partialDeriv on Model n
-- ============================================================================

section Calculus

variable {n : ℕ}

private lemma infty_add_one_le : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by
  change ((⊤ : ℕ∞) : WithTop ℕ∞) + ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
  rw [← WithTop.coe_add, top_add]

private lemma infty_ne_zero : (∞ : WithTop ℕ∞) ≠ 0 := by simp

private lemma two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ := by
  change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
  exact WithTop.coe_le_coe.mpr le_top

private lemma contDiffOn_model_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : E → Model n} {U : Set E} (hΦ : ContDiffOn ℝ ∞ Φ U) (a : Fin n) :
    ContDiffOn ℝ ∞ (fun z => Φ z a) U := by
  simpa [Function.comp_def] using (EuclideanSpace.proj a).contDiff.comp_contDiffOn hΦ

private lemma hasFDerivAt_model_coord {Φ : Model n → Model n} {x : Model n}
    (hΦ : DifferentiableAt ℝ Φ x) (a : Fin n) :
    HasFDerivAt (fun y => Φ y a) ((EuclideanSpace.proj a).comp (fderiv ℝ Φ x)) x := by
  simpa [Function.comp_def] using (EuclideanSpace.proj a).hasFDerivAt.comp x hΦ.hasFDerivAt

private lemma hasDerivAt_model_coord {c : ℝ → Model n} {s : ℝ}
    (hc : DifferentiableAt ℝ c s) (a : Fin n) :
    HasDerivAt (fun r => c r a) ((deriv c s) a) s := by
  simpa [Function.comp_def] using (EuclideanSpace.proj a).hasFDerivAt.comp_hasDerivAt s hc.hasDerivAt

private lemma partialDeriv_const (i : Fin n) (c : ℝ) (x : Model n) :
    partialDeriv i (fun _ => c) x = 0 := by
  simp [partialDeriv]

private lemma partialDeriv_add (i : Fin n) {f g : Model n → ℝ} {x : Model n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y => f y + g y) x = partialDeriv i f x + partialDeriv i g x := by
  unfold partialDeriv
  rw [fderiv_fun_add hf hg]; rfl

private lemma partialDeriv_sub (i : Fin n) {f g : Model n → ℝ} {x : Model n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y => f y - g y) x = partialDeriv i f x - partialDeriv i g x := by
  unfold partialDeriv
  rw [fderiv_fun_sub hf hg]; rfl

private lemma partialDeriv_mul (i : Fin n) {f g : Model n → ℝ} {x : Model n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y => f y * g y) x =
      partialDeriv i f x * g x + f x * partialDeriv i g x := by
  unfold partialDeriv
  rw [fderiv_fun_mul hf hg]
  simp [smul_eq_mul]; ring

private lemma partialDeriv_const_mul (i : Fin n) (c : ℝ) {f : Model n → ℝ} {x : Model n}
    (hf : DifferentiableAt ℝ f x) :
    partialDeriv i (fun y => c * f y) x = c * partialDeriv i f x := by
  unfold partialDeriv
  rw [fderiv_const_mul hf]
  simp [smul_eq_mul]

private lemma partialDeriv_sum {ι : Type*} (s : Finset ι) (i : Fin n)
    {f : ι → Model n → ℝ} {x : Model n} (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) :
    partialDeriv i (fun y => ∑ k ∈ s, f k y) x = ∑ k ∈ s, partialDeriv i (f k) x := by
  unfold partialDeriv
  rw [fderiv_fun_sum hf]
  simp

private lemma model_eq_sum_single (v : Model n) :
    v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Pi.single_apply]

private lemma fderiv_apply_eq_sum {f : Model n → ℝ} {x : Model n} (v : Model n) :
    fderiv ℝ f x v = ∑ i : Fin n, v i * partialDeriv i f x := by
  conv_lhs => rw [model_eq_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]; rfl

private lemma partialDeriv_comp (i : Fin n) {g : Model n → ℝ} {Φ : Model n → Model n} {x : Model n}
    (hg : DifferentiableAt ℝ g (Φ x)) (hΦ : DifferentiableAt ℝ Φ x) :
    partialDeriv i (fun y => g (Φ y)) x =
      ∑ a : Fin n, partialDeriv a g (Φ x) * partialDeriv i (fun y => Φ y a) x := by
  change fderiv ℝ (g ∘ Φ) x (EuclideanSpace.single i 1) = _
  rw [fderiv_comp x hg hΦ, ContinuousLinearMap.comp_apply, fderiv_apply_eq_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hproj := hasFDerivAt_model_coord hΦ a
  unfold partialDeriv
  rw [hproj.fderiv, ContinuousLinearMap.comp_apply]
  exact mul_comm _ _

private lemma contDiffOn_partialDeriv (i : Fin n) {f : Model n → ℝ} {U : Set (Model n)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (partialDeriv i f) U := by
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU infty_add_one_le
  exact hfd.clm_apply contDiffOn_const

private lemma partialDeriv_comm (i j : Fin n) {f : Model n → ℝ} {x : Model n}
    (hf : ContDiffAt ℝ ∞ f x) :
    partialDeriv i (partialDeriv j f) x = partialDeriv j (partialDeriv i f) x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := ∞) infty_add_one_le).differentiableAt infty_ne_zero
  have h1 : fderiv ℝ (partialDeriv j f) x =
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ f) x) := by
    have hclm : HasFDerivAt (fun y => fderiv ℝ f y (EuclideanSpace.single j 1))
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp x hfd.hasFDerivAt
    exact hclm.fderiv
  have h2 : fderiv ℝ (partialDeriv i f) x =
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ f) x) := by
    have hclm : HasFDerivAt (fun y => fderiv ℝ f y (EuclideanSpace.single i 1))
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp x hfd.hasFDerivAt
    exact hclm.fderiv
  have hsym := hf.isSymmSndFDerivAt (by simpa using two_le_infty)
  change fderiv ℝ (partialDeriv j f) x (EuclideanSpace.single i 1) =
    fderiv ℝ (partialDeriv i f) x (EuclideanSpace.single j 1)
  rw [h1, h2]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact hsym.eq _ _

private lemma deriv_comp_model {f : Model n → ℝ} {c : ℝ → Model n} {s : ℝ}
    (hf : DifferentiableAt ℝ f (c s)) (hc : DifferentiableAt ℝ c s) :
    deriv (fun r => f (c r)) s = ∑ i : Fin n, deriv (fun r => c r i) s * partialDeriv i f (c s) := by
  have h1 : HasDerivAt (fun r => f (c r)) (fderiv ℝ f (c s) (deriv c s)) s :=
    hf.hasFDerivAt.comp_hasDerivAt s hc.hasDerivAt
  rw [h1.deriv, fderiv_apply_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hasDerivAt_model_coord hc i).deriv]

private lemma contDiffOn_matrix_det_p1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Matrix (Fin n) (Fin n) ℝ} {s : Set E}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) s) :
    ContDiffOn ℝ ∞ (fun x => (A x).det) s := by
  have h : (fun x => (A x).det) =
      fun x => ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, A x (σ i) i := by
    funext x
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [h]
  refine ContDiffOn.sum fun σ _ => ContDiffOn.mul contDiffOn_const ?_
  have hprod : ∀ t : Finset (Fin n), ContDiffOn ℝ ∞ (fun x => ∏ i ∈ t, A x (σ i) i) s := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using contDiffOn_const
    | insert a t ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hA (σ a) a).mul ih
  exact hprod Finset.univ

private lemma contDiffOn_matrix_adjugate_p1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Matrix (Fin n) (Fin n) ℝ} {s : Set E}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) s) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun x => (A x).adjugate i j) s := by
  have h : (fun x => (A x).adjugate i j) =
      fun x => (Matrix.updateRow (A x) j (Pi.single i 1)).det := by
    funext x
    exact Matrix.adjugate_apply (A x) i j
  rw [h]
  refine contDiffOn_matrix_det_p1 fun r c => ?_
  by_cases hrc : r = j
  · subst hrc
    simp only [Matrix.updateRow_self]
    exact contDiffOn_const
  · simp only [Matrix.updateRow_ne hrc]
    exact hA r c

private lemma contDiffOn_matrix_inv_p1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Matrix (Fin n) (Fin n) ℝ} {s : Set E}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) s)
    (hdet : ∀ x ∈ s, (A x).det ≠ 0) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun x => (A x)⁻¹ i j) s := by
  have h : (fun x => (A x)⁻¹ i j) =
      fun x => ((A x).det)⁻¹ * (A x).adjugate i j := by
    funext x
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [h]
  exact ((contDiffOn_matrix_det_p1 hA).inv hdet).mul (contDiffOn_matrix_adjugate_p1 hA i j)

private lemma contDiffOn_christoffel {g : Model n → Matrix (Fin n) (Fin n) ℝ} {U : Set (Model n)}
    (hU : IsOpen U) (hg : ∀ a b, ContDiffOn ℝ ∞ (fun y => g y a b) U)
    (hdet : ∀ y ∈ U, (g y).det ≠ 0) (a b c : Fin n) :
    ContDiffOn ℝ ∞ (christoffel g a b c) U := by
  unfold christoffel
  refine contDiffOn_const.mul (ContDiffOn.sum fun m _ => ?_)
  exact (contDiffOn_matrix_inv_p1 hg hdet a m).mul
    (((contDiffOn_partialDeriv b hU (hg c m)).add (contDiffOn_partialDeriv c hU (hg b m))).sub
      (contDiffOn_partialDeriv m hU (hg b c)))

end Calculus

-- ============================================================================
-- Section 2: Pure coordinate Christoffel & curvature symmetry / transformation
-- ============================================================================

section PureCoord

variable {n : ℕ}

private lemma christoffel_symm_lower (g : Model n → Matrix (Fin n) (Fin n) ℝ)
    (hg_symm : ∀ y i j, g y i j = g y j i) (k i j : Fin n) (x : Model n) :
    christoffel g k i j x = christoffel g k j i x := by
  unfold christoffel
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  have h1 : (fun y => g y i j) = (fun y => g y j i) := funext fun y => hg_symm y i j
  rw [h1]; ring

private lemma sum_mul_christoffel {g : Model n → Matrix (Fin n) (Fin n) ℝ} {x : Model n}
    (hdet : (g x).det ≠ 0) (l i j : Fin n) :
    ∑ k : Fin n, g x l k * christoffel g k i j x =
      (1 / 2 : ℝ) * (partialDeriv i (fun y => g y j l) x +
        partialDeriv j (fun y => g y i l) x - partialDeriv l (fun y => g y i j) x) := by
  unfold christoffel
  have hpull : ∑ k : Fin n, g x l k * ((1 / 2 : ℝ) * ∑ m, (g x)⁻¹ k m *
      (partialDeriv i (fun y => g y j m) x + partialDeriv j (fun y => g y i m) x -
        partialDeriv m (fun y => g y i j) x)) =
      (1 / 2 : ℝ) * ∑ k, ∑ m, g x l k * ((g x)⁻¹ k m *
        (partialDeriv i (fun y => g y j m) x + partialDeriv j (fun y => g y i m) x -
          partialDeriv m (fun y => g y i j) x)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_left_comm, Finset.mul_sum]
  rw [hpull, Finset.sum_comm]
  congr 1
  have hmul := Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.mpr hdet)
  have hdelta : ∀ m, ∑ k, g x l k * (g x)⁻¹ k m = if l = m then 1 else 0 := fun m => by
    have := congrFun (congrFun hmul l) m
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  calc ∑ m, ∑ k, g x l k * ((g x)⁻¹ k m *
        (partialDeriv i (fun y => g y j m) x + partialDeriv j (fun y => g y i m) x -
          partialDeriv m (fun y => g y i j) x))
      = ∑ m, (∑ k, g x l k * (g x)⁻¹ k m) *
          (partialDeriv i (fun y => g y j m) x + partialDeriv j (fun y => g y i m) x -
            partialDeriv m (fun y => g y i j) x) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ m, (if l = m then (1 : ℝ) else 0) *
          (partialDeriv i (fun y => g y j m) x + partialDeriv j (fun y => g y i m) x -
            partialDeriv m (fun y => g y i j) x) := by
          refine Finset.sum_congr rfl fun m _ => by rw [hdelta m]
    _ = _ := by simp

private lemma partialDeriv_g_eq_christoffel {g : Model n → Matrix (Fin n) (Fin n) ℝ} {x : Model n}
    (hg_symm : ∀ y a b, g y a b = g y b a) (hdet : (g x).det ≠ 0) (m i j : Fin n) :
    partialDeriv m (fun y => g y i j) x =
      (∑ k, g x i k * christoffel g k m j x) + ∑ k, g x j k * christoffel g k m i x := by
  rw [sum_mul_christoffel hdet i m j, sum_mul_christoffel hdet j m i]
  have h1 : (fun y => g y j i) = (fun y => g y i j) := funext fun y => hg_symm y j i
  have h2 : (fun y => g y m i) = (fun y => g y i m) := funext fun y => hg_symm y m i
  have h3 : (fun y => g y m j) = (fun y => g y j m) := funext fun y => hg_symm y m j
  rw [h1, h2, h3]; ring

-- Pair symmetry of the Riemann curvature tensor: R_{lijk} = R_{ilkj}
private lemma curvatureCoeff_lower_symm {g : Model n → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (Model n)} {x : Model n}
    (hU : IsOpen U) (hxU : x ∈ U)
    (hg_smooth : ∀ a b, ContDiffOn ℝ ∞ (fun y => g y a b) U)
    (hg_symm : ∀ y a b, g y a b = g y b a)
    (hdet : ∀ y ∈ U, (g y).det ≠ 0) (l i j k : Fin n) :
    ∑ a, g x l a * curvatureCoeff g a i j k x =
      ∑ a, g x i a * curvatureCoeff g a l k j x := by
  have hg_at : ∀ a b, ContDiffAt ℝ ∞ (fun y => g y a b) x := fun a b =>
    (hg_smooth a b).contDiffAt (hU.mem_nhds hxU)
  have hΓ_diff : ∀ a b c, DifferentiableAt ℝ (christoffel g a b c) x := fun a b c =>
    ((contDiffOn_christoffel hU hg_smooth hdet a b c).contDiffAt (hU.mem_nhds hxU)).differentiableAt infty_ne_zero
  have hpd_diff : ∀ d r t, DifferentiableAt ℝ (partialDeriv d (fun z => g z r t)) x := fun d r t =>
    ((contDiffOn_partialDeriv d hU (hg_smooth r t)).contDiffAt (hU.mem_nhds hxU)).differentiableAt infty_ne_zero
  let ΓL : Fin n → Fin n → Fin n → Model n → ℝ := fun c a b y =>
    (1 / 2 : ℝ) * (partialDeriv a (fun z => g z b c) y +
      partialDeriv b (fun z => g z a c) y - partialDeriv c (fun z => g z a b) y)
  have hR_closed : ∀ p q r s,
      ∑ a, g x p a * curvatureCoeff g a q r s x =
        (1 / 2 : ℝ) * (partialDeriv q (partialDeriv s (fun z => g z r p)) x -
          partialDeriv q (partialDeriv p (fun z => g z r s)) x -
          partialDeriv r (partialDeriv s (fun z => g z q p)) x +
          partialDeriv r (partialDeriv p (fun z => g z q s)) x) +
        ∑ a, ∑ b, (g x)⁻¹ a b * (ΓL a r p x * ΓL b q s x - ΓL a q p x * ΓL b r s x) := by
    intro p q r s
    have hterm : ∀ u v w,
        ∑ a, g x p a * partialDeriv u (christoffel g a v w) x =
          partialDeriv u (ΓL p v w) x -
            ∑ a, partialDeriv u (fun y => g y p a) x * christoffel g a v w x := by
      intro u v w
      have hev : (fun y => ∑ a, g y p a * christoffel g a v w y) =ᶠ[𝓝 x] ΓL p v w := by
        filter_upwards [hU.mem_nhds hxU] with y hy
        exact sum_mul_christoffel (hdet y hy) p v w
      have h1 : partialDeriv u (fun y => ∑ a, g y p a * christoffel g a v w y) x =
          partialDeriv u (ΓL p v w) x := by
        unfold partialDeriv; rw [hev.fderiv_eq]
      rw [partialDeriv_sum _ u fun a _ =>
        ((hg_at p a).differentiableAt infty_ne_zero).fun_mul (hΓ_diff a v w)] at h1
      have h2 : ∀ a, partialDeriv u (fun y => g y p a * christoffel g a v w y) x =
          partialDeriv u (fun y => g y p a) x * christoffel g a v w x +
          g x p a * partialDeriv u (christoffel g a v w) x := fun a =>
        partialDeriv_mul u ((hg_at p a).differentiableAt infty_ne_zero) (hΓ_diff a v w)
      simp_rw [h2, Finset.sum_add_distrib] at h1
      linarith
    have hdiff_ΓL : partialDeriv q (ΓL p r s) x - partialDeriv r (ΓL p q s) x =
        (1 / 2 : ℝ) * (partialDeriv q (partialDeriv s (fun z => g z r p)) x -
          partialDeriv q (partialDeriv p (fun z => g z r s)) x -
          partialDeriv r (partialDeriv s (fun z => g z q p)) x +
          partialDeriv r (partialDeriv p (fun z => g z q s)) x) := by
      dsimp only [ΓL]
      rw [partialDeriv_const_mul q _ (((hpd_diff r s p).fun_add (hpd_diff s r p)).fun_sub (hpd_diff p r s)),
        partialDeriv_const_mul r _ (((hpd_diff q s p).fun_add (hpd_diff s q p)).fun_sub (hpd_diff p q s)),
        partialDeriv_sub q ((hpd_diff r s p).fun_add (hpd_diff s r p)) (hpd_diff p r s),
        partialDeriv_add q (hpd_diff r s p) (hpd_diff s r p),
        partialDeriv_sub r ((hpd_diff q s p).fun_add (hpd_diff s q p)) (hpd_diff p q s),
        partialDeriv_add r (hpd_diff q s p) (hpd_diff s q p),
        partialDeriv_comm q r (hg_at s p)]
      ring
    have hΓ_from_L : ∀ a u v, christoffel g a u v x = ∑ b, (g x)⁻¹ a b * ΓL b u v x := by
      intro a u v
      dsimp only [ΓL]; unfold christoffel
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
    unfold curvatureCoeff
    simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hterm q r s, hterm r q s]
    have hcancel : ∀ u v w,
        (∑ a, g x p a * ∑ b, christoffel g a u b x * christoffel g b v w x) -
        ∑ a, partialDeriv u (fun y => g y p a) x * christoffel g a v w x =
        -(∑ a, ∑ b, (g x)⁻¹ a b * (ΓL a u p x * ΓL b v w x)) := by
      intro u v w
      have h1 : ∀ a, partialDeriv u (fun y => g y p a) x =
          ΓL p u a x + ΓL a u p x := fun a => by
        rw [partialDeriv_g_eq_christoffel hg_symm (hdet x hxU) u p a,
          sum_mul_christoffel (hdet x hxU) p u a, sum_mul_christoffel (hdet x hxU) a u p]
      have h2 : ∑ a, g x p a * ∑ b, christoffel g a u b x * christoffel g b v w x =
          ∑ b, ΓL p u b x * christoffel g b v w x := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        dsimp only [ΓL]
        rw [← sum_mul_christoffel (hdet x hxU) p u b, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [h2]
      simp_rw [h1, add_mul, Finset.sum_add_distrib]
      have h3 : ∑ a, ΓL a u p x * christoffel g a v w x =
          ∑ a, ∑ b, (g x)⁻¹ a b * (ΓL a u p x * ΓL b v w x) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hΓ_from_L a v w, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [← h3]; ring
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hc1 := hcancel q r s
    have hc2 := hcancel r q s
    have hquad_eq :
        -(∑ a, ∑ b, (g x)⁻¹ a b * (ΓL a q p x * ΓL b r s x)) +
        (∑ a, ∑ b, (g x)⁻¹ a b * (ΓL a r p x * ΓL b q s x)) =
        ∑ a, ∑ b, (g x)⁻¹ a b * (ΓL a r p x * ΓL b q s x - ΓL a q p x * ΓL b r s x) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
    linarith [hdiff_ΓL, hc1, hc2, hquad_eq]
  rw [hR_closed l i j k, hR_closed i l k j]
  have h1 : partialDeriv i (partialDeriv k (fun z => g z j l)) x =
      partialDeriv k (partialDeriv i (fun z => g z l j)) x := by
    rw [show (fun z => g z j l) = (fun z => g z l j) from funext fun z => hg_symm z j l]
    exact partialDeriv_comm i k (hg_at l j)
  have h2 : partialDeriv i (partialDeriv l (fun z => g z j k)) x =
      partialDeriv l (partialDeriv i (fun z => g z k j)) x := by
    rw [show (fun z => g z j k) = (fun z => g z k j) from funext fun z => hg_symm z j k]
    exact partialDeriv_comm i l (hg_at k j)
  have h3 : partialDeriv j (partialDeriv k (fun z => g z i l)) x =
      partialDeriv k (partialDeriv j (fun z => g z l i)) x := by
    rw [show (fun z => g z i l) = (fun z => g z l i) from funext fun z => hg_symm z i l]
    exact partialDeriv_comm j k (hg_at l i)
  have h4 : partialDeriv j (partialDeriv l (fun z => g z i k)) x =
      partialDeriv l (partialDeriv j (fun z => g z k i)) x := by
    rw [show (fun z => g z i k) = (fun z => g z k i) from funext fun z => hg_symm z i k]
    exact partialDeriv_comm j l (hg_at k i)
  have hΓL_symm : ∀ a u v, ΓL a u v x = ΓL a v u x := fun a u v => by
    dsimp only [ΓL]
    rw [show (fun z => g z u v) = (fun z => g z v u) from funext fun z => hg_symm z u v]; ring
  have hginv_symm : ∀ a b, (g x)⁻¹ a b = (g x)⁻¹ b a := by
    intro a b
    have hT : (g x)ᵀ = g x := Matrix.ext fun r c => hg_symm x c r
    have := congrFun (congrFun (Matrix.transpose_nonsing_inv (g x)) b) a
    rw [hT] at this; exact this
  have hq1 : ∑ a, ∑ b, (g x)⁻¹ a b * (ΓL a j l x * ΓL b i k x) =
      ∑ a, ∑ b, (g x)⁻¹ a b * (ΓL a k i x * ΓL b l j x) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hginv_symm b a, hΓL_symm a i k, hΓL_symm b j l]; ring
  have hq2 : ∑ a, ∑ b, (g x)⁻¹ a b * (ΓL a i l x * ΓL b j k x) =
      ∑ a, ∑ b, (g x)⁻¹ a b * (ΓL a l i x * ΓL b k j x) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hΓL_symm a i l, hΓL_symm b j k]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  linarith [h1, h2, h3, h4, hq1, hq2]

-- Pure coordinate Christoffel transformation law
private lemma christoffel_transform_pure
    {g₁ g₂ : Model n → Matrix (Fin n) (Fin n) ℝ} {Φ Ψ : Model n → Model n}
    {U V : Set (Model n)} {x₀ : Model n}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hV : IsOpen V) (hΦ_maps : MapsTo Φ U V)
    (hΦ : ContDiffOn ℝ ∞ Φ U) (hΨ : ContDiffOn ℝ ∞ Ψ V)
    (hΨΦ : ∀ x ∈ U, Ψ (Φ x) = x)
    (_hg₁_smooth : ∀ a b, ContDiffOn ℝ ∞ (fun x => g₁ x a b) U)
    (hg₂_smooth : ∀ a b, ContDiffOn ℝ ∞ (fun y => g₂ y a b) V)
    (_hg₁_symm : ∀ x a b, g₁ x a b = g₁ x b a)
    (hg₂_symm : ∀ y a b, g₂ y a b = g₂ y b a)
    (hdet₁ : ∀ x ∈ U, (g₁ x).det ≠ 0) (hdet₂ : ∀ y ∈ V, (g₂ y).det ≠ 0)
    (hpull : ∀ x ∈ U, ∀ α β,
      g₁ x α β = ∑ a, ∑ b, g₂ (Φ x) a b *
        partialDeriv α (fun z => Φ z a) x * partialDeriv β (fun z => Φ z b) x) :
    ∀ d α β,
      ∑ δ, partialDeriv δ (fun z => Φ z d) x₀ * christoffel g₁ δ α β x₀ =
        (∑ a, ∑ b, christoffel g₂ d a b (Φ x₀) *
          partialDeriv α (fun z => Φ z a) x₀ * partialDeriv β (fun z => Φ z b) x₀) +
        partialDeriv α (partialDeriv β (fun z => Φ z d)) x₀ := by
  let J : Fin n → Fin n → Model n → ℝ := fun a α x => partialDeriv α (fun z => Φ z a) x
  have hΦ_at : ContDiffAt ℝ ∞ Φ x₀ := hΦ.contDiffAt (hU.mem_nhds hx₀)
  have hΨ_at : ContDiffAt ℝ ∞ Ψ (Φ x₀) := hΨ.contDiffAt (hV.mem_nhds (hΦ_maps hx₀))
  have hΦ_comp_on : ∀ a, ContDiffOn ℝ ∞ (fun z => Φ z a) U := fun a => contDiffOn_model_coord hΦ a
  have hΦ_comp_at : ∀ a, ContDiffAt ℝ ∞ (fun z => Φ z a) x₀ := fun a =>
    (hΦ_comp_on a).contDiffAt (hU.mem_nhds hx₀)
  have hJ_diff : ∀ a α, DifferentiableAt ℝ (J a α) x₀ := fun a α =>
    ((contDiffOn_partialDeriv α hU (hΦ_comp_on a)).contDiffAt (hU.mem_nhds hx₀)).differentiableAt infty_ne_zero
  have hJ_symm : ∀ a α β, partialDeriv α (J a β) x₀ = partialDeriv β (J a α) x₀ := fun a α β =>
    partialDeriv_comm α β (hΦ_comp_at a)
  have hg₂_at : ∀ a b, ContDiffAt ℝ ∞ (fun y => g₂ y a b) (Φ x₀) := fun a b =>
    (hg₂_smooth a b).contDiffAt (hV.mem_nhds (hΦ_maps hx₀))
  have hdg₁ : ∀ γ α β,
      partialDeriv γ (fun x => g₁ x α β) x₀ =
        (∑ c, ∑ a, ∑ b, partialDeriv c (fun y => g₂ y a b) (Φ x₀) *
          J c γ x₀ * J a α x₀ * J b β x₀) +
        (∑ a, ∑ b, g₂ (Φ x₀) a b * partialDeriv γ (J a α) x₀ * J b β x₀) +
        (∑ a, ∑ b, g₂ (Φ x₀) a b * J a α x₀ * partialDeriv γ (J b β) x₀) := by
    intro γ α β
    have hev : (fun x => g₁ x α β) =ᶠ[𝓝 x₀]
        fun x => ∑ a, ∑ b, g₂ (Φ x) a b * J a α x * J b β x := by
      filter_upwards [hU.mem_nhds hx₀] with x hx; exact hpull x hx α β
    have hpd_eq : partialDeriv γ (fun x => g₁ x α β) x₀ =
        partialDeriv γ (fun x => ∑ a, ∑ b, g₂ (Φ x) a b * J a α x * J b β x) x₀ := by
      unfold partialDeriv; rw [hev.fderiv_eq]
    rw [hpd_eq]
    have hg2c : ∀ a b, DifferentiableAt ℝ (fun x => g₂ (Φ x) a b) x₀ := fun a b =>
      ((hg₂_at a b).differentiableAt infty_ne_zero).comp x₀ (hΦ_at.differentiableAt infty_ne_zero)
    rw [partialDeriv_sum _ γ fun a _ => DifferentiableAt.fun_sum fun b _ =>
      ((hg2c a b).fun_mul (hJ_diff a α)).fun_mul (hJ_diff b β)]
    have hinner : ∀ a,
        partialDeriv γ (fun x => ∑ b, g₂ (Φ x) a b * J a α x * J b β x) x₀ =
        (∑ c, ∑ b, partialDeriv c (fun y => g₂ y a b) (Φ x₀) * J c γ x₀ * J a α x₀ * J b β x₀) +
        (∑ b, g₂ (Φ x₀) a b * partialDeriv γ (J a α) x₀ * J b β x₀) +
        (∑ b, g₂ (Φ x₀) a b * J a α x₀ * partialDeriv γ (J b β) x₀) := by
      intro a
      rw [partialDeriv_sum _ γ fun b _ => ((hg2c a b).fun_mul (hJ_diff a α)).fun_mul (hJ_diff b β)]
      have hterm : ∀ b,
          partialDeriv γ (fun x => g₂ (Φ x) a b * J a α x * J b β x) x₀ =
          (∑ c, partialDeriv c (fun y => g₂ y a b) (Φ x₀) * J c γ x₀ * J a α x₀ * J b β x₀) +
          g₂ (Φ x₀) a b * partialDeriv γ (J a α) x₀ * J b β x₀ +
          g₂ (Φ x₀) a b * J a α x₀ * partialDeriv γ (J b β) x₀ := by
        intro b
        rw [partialDeriv_mul γ ((hg2c a b).fun_mul (hJ_diff a α)) (hJ_diff b β),
          partialDeriv_mul γ (hg2c a b) (hJ_diff a α),
          partialDeriv_comp γ ((hg₂_at a b).differentiableAt infty_ne_zero) (hΦ_at.differentiableAt infty_ne_zero)]
        simp only [add_mul, Finset.sum_mul]
        refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ rfl) rfl
        refine Finset.sum_congr rfl fun c _ => by dsimp only [J]
      simp_rw [hterm, Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ rfl) rfl
      exact Finset.sum_comm
    simp_rw [hinner, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ rfl) rfl
    exact Finset.sum_comm
  have hlower : ∀ γ α β,
      ∑ δ, g₁ x₀ γ δ * christoffel g₁ δ α β x₀ =
        (∑ a, ∑ b, ∑ c, (∑ e, g₂ (Φ x₀) c e * christoffel g₂ e a b (Φ x₀)) *
          J c γ x₀ * J a α x₀ * J b β x₀) +
        ∑ a, ∑ b, g₂ (Φ x₀) a b * partialDeriv α (J a β) x₀ * J b γ x₀ := by
    intro γ α β
    rw [sum_mul_christoffel (hdet₁ x₀ hx₀) γ α β, hdg₁ α β γ, hdg₁ β α γ, hdg₁ γ α β]
    have hΓ2 : ∀ c a b,
        ∑ e, g₂ (Φ x₀) c e * christoffel g₂ e a b (Φ x₀) =
        (1 / 2 : ℝ) * (partialDeriv a (fun y => g₂ y b c) (Φ x₀) +
          partialDeriv b (fun y => g₂ y a c) (Φ x₀) - partialDeriv c (fun y => g₂ y a b) (Φ x₀)) :=
      fun c a b => sum_mul_christoffel (hdet₂ (Φ x₀) (hΦ_maps hx₀)) c a b
    have hg2_group :
        (1 / 2 : ℝ) * ((∑ c, ∑ a, ∑ b, partialDeriv c (fun y => g₂ y a b) (Φ x₀) * J c α x₀ * J a β x₀ * J b γ x₀) +
          (∑ c, ∑ a, ∑ b, partialDeriv c (fun y => g₂ y a b) (Φ x₀) * J c β x₀ * J a α x₀ * J b γ x₀) -
          (∑ c, ∑ a, ∑ b, partialDeriv c (fun y => g₂ y a b) (Φ x₀) * J c γ x₀ * J a α x₀ * J b β x₀)) =
        ∑ a, ∑ b, ∑ c, (∑ e, g₂ (Φ x₀) c e * christoffel g₂ e a b (Φ x₀)) * J c γ x₀ * J a α x₀ * J b β x₀ := by
      simp_rw [hΓ2]
      have ht1 : ∑ c, ∑ a, ∑ b, partialDeriv c (fun y => g₂ y a b) (Φ x₀) * J c α x₀ * J a β x₀ * J b γ x₀ =
          ∑ a, ∑ b, ∑ c, partialDeriv a (fun y => g₂ y b c) (Φ x₀) * J c γ x₀ * J a α x₀ * J b β x₀ := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => by ring
      have ht2 : ∑ c, ∑ a, ∑ b, partialDeriv c (fun y => g₂ y a b) (Φ x₀) * J c β x₀ * J a α x₀ * J b γ x₀ =
          ∑ a, ∑ b, ∑ c, partialDeriv b (fun y => g₂ y a c) (Φ x₀) * J c γ x₀ * J a α x₀ * J b β x₀ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => by ring
      have ht3 : ∑ c, ∑ a, ∑ b, partialDeriv c (fun y => g₂ y a b) (Φ x₀) * J c γ x₀ * J a α x₀ * J b β x₀ =
          ∑ a, ∑ b, ∑ c, partialDeriv c (fun y => g₂ y a b) (Φ x₀) * J c γ x₀ * J a α x₀ * J b β x₀ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
      rw [ht1, ht2, ht3]
      simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => by ring
    have hJ_group :
        (1 / 2 : ℝ) * (((∑ a, ∑ b, g₂ (Φ x₀) a b * partialDeriv α (J a β) x₀ * J b γ x₀) +
            (∑ a, ∑ b, g₂ (Φ x₀) a b * J a β x₀ * partialDeriv α (J b γ) x₀)) +
          ((∑ a, ∑ b, g₂ (Φ x₀) a b * partialDeriv β (J a α) x₀ * J b γ x₀) +
            (∑ a, ∑ b, g₂ (Φ x₀) a b * J a α x₀ * partialDeriv β (J b γ) x₀)) -
          ((∑ a, ∑ b, g₂ (Φ x₀) a b * partialDeriv γ (J a α) x₀ * J b β x₀) +
            (∑ a, ∑ b, g₂ (Φ x₀) a b * J a α x₀ * partialDeriv γ (J b β) x₀))) =
        ∑ a, ∑ b, g₂ (Φ x₀) a b * partialDeriv α (J a β) x₀ * J b γ x₀ := by
      have s1 : ∑ a, ∑ b, g₂ (Φ x₀) a b * partialDeriv β (J a α) x₀ * J b γ x₀ =
          ∑ a, ∑ b, g₂ (Φ x₀) a b * partialDeriv α (J a β) x₀ * J b γ x₀ := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hJ_symm a β α]
      have s2 : ∑ a, ∑ b, g₂ (Φ x₀) a b * J a β x₀ * partialDeriv α (J b γ) x₀ =
          ∑ a, ∑ b, g₂ (Φ x₀) a b * partialDeriv γ (J a α) x₀ * J b β x₀ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
          rw [hg₂_symm (Φ x₀) b a, hJ_symm a α γ]; ring
      have s3 : ∑ a, ∑ b, g₂ (Φ x₀) a b * J a α x₀ * partialDeriv β (J b γ) x₀ =
          ∑ a, ∑ b, g₂ (Φ x₀) a b * J a α x₀ * partialDeriv γ (J b β) x₀ := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hJ_symm b β γ]
      rw [s1, s2, s3]; ring
    linarith [hg2_group, hJ_group]
  let Jmat : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a α => J a α x₀
  let Kmat : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun α a => partialDeriv a (fun z => Ψ z α) (Φ x₀)
  have hKJ : Kmat * Jmat = 1 := by
    ext α β
    have hΨ_comp_diff : DifferentiableAt ℝ (fun z => Ψ z α) (Φ x₀) :=
      ((contDiffOn_model_coord hΨ α).contDiffAt (hV.mem_nhds (hΦ_maps hx₀))).differentiableAt infty_ne_zero
    have hcomp := partialDeriv_comp β hΨ_comp_diff (hΦ_at.differentiableAt infty_ne_zero)
    have hid : partialDeriv β (fun y => Ψ (Φ y) α) x₀ = if α = β then 1 else 0 := by
      have hev : (fun y => Ψ (Φ y) α) =ᶠ[𝓝 x₀] (fun y => y α) := by
        filter_upwards [hU.mem_nhds hx₀] with y hy; rw [hΨΦ y hy]
      have hp : HasFDerivAt (fun y : Model n => y α) (EuclideanSpace.proj α : Model n →L[ℝ] ℝ) x₀ :=
        (EuclideanSpace.proj α : Model n →L[ℝ] ℝ).hasFDerivAt
      unfold partialDeriv
      rw [hev.fderiv_eq, hp.fderiv]
      simp
    rw [hid] at hcomp
    simp only [Matrix.mul_apply, Matrix.one_apply, Kmat, Jmat, Matrix.of_apply, J]
    exact hcomp.symm
  have hJK : Jmat * Kmat = 1 := by
    have hdetK : Kmat.det ≠ 0 := by
      intro h0
      have h := congrArg Matrix.det hKJ
      rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h
      exact zero_ne_one h
    have hJ_eq : Jmat = Kmat⁻¹ := by
      calc Jmat = 1 * Jmat := (Matrix.one_mul _).symm
        _ = Kmat⁻¹ * Kmat * Jmat := by rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetK)]
        _ = Kmat⁻¹ * (Kmat * Jmat) := Matrix.mul_assoc _ _ _
        _ = Kmat⁻¹ := by rw [hKJ, Matrix.mul_one]
    rw [hJ_eq, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetK)]
  have hg1_mat : g₁ x₀ = Jmatᵀ * g₂ (Φ x₀) * Jmat := by
    ext α β
    rw [hpull x₀ hx₀ α β]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Jmat, Matrix.of_apply, J]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hrelate : g₂ (Φ x₀) * Jmat = Kmatᵀ * g₁ x₀ := by
    rw [hg1_mat, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul, hJK,
      Matrix.transpose_one, Matrix.one_mul]
  have hinv_rel : Jmat * (g₁ x₀)⁻¹ = (g₂ (Φ x₀))⁻¹ * Kmatᵀ := by
    have h1 := congrArg (fun X => (g₂ (Φ x₀))⁻¹ * X * (g₁ x₀)⁻¹) hrelate
    simp only [← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul (g₂ (Φ x₀)) (isUnit_iff_ne_zero.mpr (hdet₂ (Φ x₀) (hΦ_maps hx₀))),
      Matrix.one_mul] at h1
    rw [Matrix.mul_assoc ((g₂ (Φ x₀))⁻¹ * Kmatᵀ),
      Matrix.mul_nonsing_inv (g₁ x₀) (isUnit_iff_ne_zero.mpr (hdet₁ x₀ hx₀)), Matrix.mul_one] at h1
    exact h1
  intro d α β
  have hLHS : ∑ δ, J d δ x₀ * christoffel g₁ δ α β x₀ =
      ∑ c, (g₂ (Φ x₀))⁻¹ d c * ∑ γ, Kmat γ c * (∑ δ, g₁ x₀ γ δ * christoffel g₁ δ α β x₀) := by
    have h1 : ∀ δ, christoffel g₁ δ α β x₀ =
        ∑ γ, (g₁ x₀)⁻¹ δ γ * (∑ ρ, g₁ x₀ γ ρ * christoffel g₁ ρ α β x₀) := fun δ => by
      have hm := Matrix.nonsing_inv_mul (g₁ x₀) (isUnit_iff_ne_zero.mpr (hdet₁ x₀ hx₀))
      calc christoffel g₁ δ α β x₀
          = ∑ ρ, (if δ = ρ then (1 : ℝ) else 0) * christoffel g₁ ρ α β x₀ := by simp
        _ = ∑ ρ, (∑ γ, (g₁ x₀)⁻¹ δ γ * g₁ x₀ γ ρ) * christoffel g₁ ρ α β x₀ := by
              refine Finset.sum_congr rfl fun ρ _ => ?_
              have hmul_eq : (∑ γ, (g₁ x₀)⁻¹ δ γ * g₁ x₀ γ ρ) = if δ = ρ then 1 else 0 := by
                simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hm δ) ρ
              rw [hmul_eq]
        _ = _ := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun ρ _ => by ring
    conv_lhs => arg 2; ext δ; rw [h1 δ]
    have h2 : ∀ S : Fin n → ℝ, ∑ δ, J d δ x₀ * ∑ γ, (g₁ x₀)⁻¹ δ γ * S γ =
        ∑ γ, (∑ δ, Jmat d δ * (g₁ x₀)⁻¹ δ γ) * S γ := fun S => by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => by
        simp only [Jmat, Matrix.of_apply]; ring
    rw [h2]
    have h3 : ∀ γ, ∑ δ, Jmat d δ * (g₁ x₀)⁻¹ δ γ = ∑ c, (g₂ (Φ x₀))⁻¹ d c * Kmat γ c := fun γ => by
      have := congrFun (congrFun hinv_rel d) γ
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using this
    simp_rw [h3, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun γ _ => by ring
  rw [hLHS]
  simp_rw [hlower]
  have hJK_entry : ∀ a c, ∑ γ, Kmat γ c * J a γ x₀ = if a = c then 1 else 0 := fun a c => by
    have := congrFun (congrFun hJK a) c
    simpa [Matrix.mul_apply, Matrix.one_apply, Jmat, mul_comm] using this
  have hg2_inv_mul : ∀ d e, ∑ c, (g₂ (Φ x₀))⁻¹ d c * g₂ (Φ x₀) c e = if d = e then 1 else 0 := fun d e => by
    have := congrFun (congrFun (Matrix.nonsing_inv_mul (g₂ (Φ x₀))
      (isUnit_iff_ne_zero.mpr (hdet₂ (Φ x₀) (hΦ_maps hx₀)))) d) e
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hterm1 : ∀ c,
      ∑ γ, Kmat γ c * (∑ a, ∑ b, ∑ c', (∑ e, g₂ (Φ x₀) c' e * christoffel g₂ e a b (Φ x₀)) *
        J c' γ x₀ * J a α x₀ * J b β x₀) =
      ∑ a, ∑ b, (∑ e, g₂ (Φ x₀) c e * christoffel g₂ e a b (Φ x₀)) * J a α x₀ * J b β x₀ := by
    intro c
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    calc ∑ c', ∑ γ, Kmat γ c * ((∑ e, g₂ (Φ x₀) c' e * christoffel g₂ e a b (Φ x₀)) *
          J c' γ x₀ * J a α x₀ * J b β x₀)
        = ∑ c', (∑ γ, Kmat γ c * J c' γ x₀) *
            ((∑ e, g₂ (Φ x₀) c' e * christoffel g₂ e a b (Φ x₀)) * J a α x₀ * J b β x₀) := by
          refine Finset.sum_congr rfl fun c' _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun γ _ => by ring
      _ = ∑ c', (if c' = c then (1 : ℝ) else 0) *
            ((∑ e, g₂ (Φ x₀) c' e * christoffel g₂ e a b (Φ x₀)) * J a α x₀ * J b β x₀) := by
          refine Finset.sum_congr rfl fun c' _ => by rw [hJK_entry c' c]
      _ = _ := by simp
  have hterm2 : ∀ c,
      ∑ γ, Kmat γ c * (∑ a, ∑ b, g₂ (Φ x₀) a b * partialDeriv α (J a β) x₀ * J b γ x₀) =
      ∑ a, g₂ (Φ x₀) c a * partialDeriv α (J a β) x₀ := by
    intro c
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    calc ∑ b, ∑ γ, Kmat γ c * (g₂ (Φ x₀) a b * partialDeriv α (J a β) x₀ * J b γ x₀)
        = ∑ b, (∑ γ, Kmat γ c * J b γ x₀) * (g₂ (Φ x₀) a b * partialDeriv α (J a β) x₀) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun γ _ => by ring
      _ = ∑ b, (if b = c then (1 : ℝ) else 0) * (g₂ (Φ x₀) a b * partialDeriv α (J a β) x₀) := by
          refine Finset.sum_congr rfl fun b _ => by rw [hJK_entry b c]
      _ = g₂ (Φ x₀) a c * partialDeriv α (J a β) x₀ := by simp
      _ = g₂ (Φ x₀) c a * partialDeriv α (J a β) x₀ := by rw [hg₂_symm (Φ x₀) a c]
  simp_rw [mul_add, Finset.sum_add_distrib, hterm1, hterm2]
  simp_rw [mul_add, Finset.sum_add_distrib]
  have hpart1 :
      ∑ c, (g₂ (Φ x₀))⁻¹ d c * (∑ a, ∑ b, (∑ e, g₂ (Φ x₀) c e * christoffel g₂ e a b (Φ x₀)) *
        J a α x₀ * J b β x₀) =
      ∑ a, ∑ b, christoffel g₂ d a b (Φ x₀) * J a α x₀ * J b β x₀ := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    calc ∑ c, (g₂ (Φ x₀))⁻¹ d c * ((∑ e, g₂ (Φ x₀) c e * christoffel g₂ e a b (Φ x₀)) *
          J a α x₀ * J b β x₀)
        = ∑ e, (∑ c, (g₂ (Φ x₀))⁻¹ d c * g₂ (Φ x₀) c e) *
            (christoffel g₂ e a b (Φ x₀) * J a α x₀ * J b β x₀) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ => by ring
      _ = ∑ e, (if d = e then (1 : ℝ) else 0) *
            (christoffel g₂ e a b (Φ x₀) * J a α x₀ * J b β x₀) := by
          refine Finset.sum_congr rfl fun e _ => by rw [hg2_inv_mul d e]
      _ = _ := by simp
  have hpart2 :
      ∑ c, (g₂ (Φ x₀))⁻¹ d c * ∑ a, g₂ (Φ x₀) c a * partialDeriv α (J a β) x₀ =
      partialDeriv α (J d β) x₀ := by
    calc ∑ c, (g₂ (Φ x₀))⁻¹ d c * ∑ a, g₂ (Φ x₀) c a * partialDeriv α (J a β) x₀
        = ∑ a, (∑ c, (g₂ (Φ x₀))⁻¹ d c * g₂ (Φ x₀) c a) * partialDeriv α (J a β) x₀ := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
      _ = ∑ a, (if d = a then (1 : ℝ) else 0) * partialDeriv α (J a β) x₀ := by
          refine Finset.sum_congr rfl fun a _ => by rw [hg2_inv_mul d a]
      _ = _ := by simp
  rw [hpart1, hpart2]

-- Pure coordinate curvature transformation law
private lemma curvatureCoeff_transform_pure
    {g₁ g₂ : Model n → Matrix (Fin n) (Fin n) ℝ} {Φ Ψ : Model n → Model n}
    {U V : Set (Model n)} {x₀ : Model n}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hV : IsOpen V) (hΦ_maps : MapsTo Φ U V)
    (hΦ : ContDiffOn ℝ ∞ Φ U) (hΨ : ContDiffOn ℝ ∞ Ψ V)
    (hΨΦ : ∀ x ∈ U, Ψ (Φ x) = x)
    (hg₁_smooth : ∀ a b, ContDiffOn ℝ ∞ (fun x => g₁ x a b) U)
    (hg₂_smooth : ∀ a b, ContDiffOn ℝ ∞ (fun y => g₂ y a b) V)
    (hg₁_symm : ∀ x a b, g₁ x a b = g₁ x b a)
    (hg₂_symm : ∀ y a b, g₂ y a b = g₂ y b a)
    (hdet₁ : ∀ x ∈ U, (g₁ x).det ≠ 0) (hdet₂ : ∀ y ∈ V, (g₂ y).det ≠ 0)
    (hpull : ∀ x ∈ U, ∀ α β,
      g₁ x α β = ∑ a, ∑ b, g₂ (Φ x) a b *
        partialDeriv α (fun z => Φ z a) x * partialDeriv β (fun z => Φ z b) x) :
    ∀ d γ α β,
      ∑ δ, partialDeriv δ (fun z => Φ z d) x₀ * curvatureCoeff g₁ δ γ α β x₀ =
        ∑ c, ∑ a, ∑ b, curvatureCoeff g₂ d c a b (Φ x₀) *
          partialDeriv γ (fun z => Φ z c) x₀ *
          partialDeriv α (fun z => Φ z a) x₀ *
          partialDeriv β (fun z => Φ z b) x₀ := by
  let J : Fin n → Fin n → Model n → ℝ := fun a α x => partialDeriv α (fun z => Φ z a) x
  have hΦ_at : ContDiffAt ℝ ∞ Φ x₀ := hΦ.contDiffAt (hU.mem_nhds hx₀)
  have hΦ_comp_on : ∀ a, ContDiffOn ℝ ∞ (fun z => Φ z a) U := fun a => contDiffOn_model_coord hΦ a
  have hΦ_comp_at : ∀ a, ContDiffAt ℝ ∞ (fun z => Φ z a) x₀ := fun a =>
    (hΦ_comp_on a).contDiffAt (hU.mem_nhds hx₀)
  have hJ_smooth : ∀ a α, ContDiffAt ℝ ∞ (J a α) x₀ := fun a α =>
    (contDiffOn_partialDeriv α hU (hΦ_comp_on a)).contDiffAt (hU.mem_nhds hx₀)
  have hΓ₁_s : ∀ a b c, ContDiffAt ℝ ∞ (christoffel g₁ a b c) x₀ := fun a b c =>
    (contDiffOn_christoffel hU hg₁_smooth hdet₁ a b c).contDiffAt (hU.mem_nhds hx₀)
  have hΓ₂_s : ∀ a b c, ContDiffAt ℝ ∞ (christoffel g₂ a b c) (Φ x₀) := fun a b c =>
    (contDiffOn_christoffel hV hg₂_smooth hdet₂ a b c).contDiffAt (hV.mem_nhds (hΦ_maps hx₀))
  have hchrist_on : ∀ x ∈ U, ∀ d α β,
      partialDeriv α (J d β) x =
        (∑ δ, J d δ x * christoffel g₁ δ α β x) -
        ∑ a, ∑ b, christoffel g₂ d a b (Φ x) * J a α x * J b β x := fun x hx d α β => by
    linarith [christoffel_transform_pure hU hx hV hΦ_maps hΦ hΨ hΨΦ
      hg₁_smooth hg₂_smooth hg₁_symm hg₂_symm hdet₁ hdet₂ hpull d α β]
  have hJ_deriv_eq : ∀ d γ α β,
      partialDeriv γ (partialDeriv α (J d β)) x₀ =
        (∑ δ, partialDeriv γ (J d δ) x₀ * christoffel g₁ δ α β x₀) +
        (∑ δ, J d δ x₀ * partialDeriv γ (christoffel g₁ δ α β) x₀) -
        (∑ c, ∑ a, ∑ b, partialDeriv c (christoffel g₂ d a b) (Φ x₀) * J c γ x₀ * J a α x₀ * J b β x₀) -
        (∑ a, ∑ b, christoffel g₂ d a b (Φ x₀) * partialDeriv γ (J a α) x₀ * J b β x₀) -
        (∑ a, ∑ b, christoffel g₂ d a b (Φ x₀) * J a α x₀ * partialDeriv γ (J b β) x₀) := by
    intro d γ α β
    have hev : (fun x => partialDeriv α (J d β) x) =ᶠ[𝓝 x₀]
        fun x => (∑ δ, J d δ x * christoffel g₁ δ α β x) -
          ∑ a, ∑ b, christoffel g₂ d a b (Φ x) * J a α x * J b β x := by
      filter_upwards [hU.mem_nhds hx₀] with x hx; exact hchrist_on x hx d α β
    have hpd : partialDeriv γ (partialDeriv α (J d β)) x₀ =
        partialDeriv γ (fun x => (∑ δ, J d δ x * christoffel g₁ δ α β x) -
          ∑ a, ∑ b, christoffel g₂ d a b (Φ x) * J a α x * J b β x) x₀ := by
      change fderiv ℝ (fun x => partialDeriv α (J d β) x) x₀ (EuclideanSpace.single γ 1) = _
      rw [hev.fderiv_eq]; rfl
    rw [hpd]
    have hΓ2c : ∀ a b, DifferentiableAt ℝ (fun x => christoffel g₂ d a b (Φ x)) x₀ := fun a b =>
      ((hΓ₂_s d a b).differentiableAt infty_ne_zero).comp x₀ (hΦ_at.differentiableAt infty_ne_zero)
    have hd1 : DifferentiableAt ℝ (fun x => ∑ δ, J d δ x * christoffel g₁ δ α β x) x₀ :=
      DifferentiableAt.fun_sum fun δ _ =>
        ((hJ_smooth d δ).differentiableAt infty_ne_zero).fun_mul ((hΓ₁_s δ α β).differentiableAt infty_ne_zero)
    have hd2 : DifferentiableAt ℝ (fun x => ∑ a, ∑ b, christoffel g₂ d a b (Φ x) * J a α x * J b β x) x₀ :=
      DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
        ((hΓ2c a b).fun_mul ((hJ_smooth a α).differentiableAt infty_ne_zero)).fun_mul
          ((hJ_smooth b β).differentiableAt infty_ne_zero)
    rw [partialDeriv_sub γ hd1 hd2,
      partialDeriv_sum _ γ fun δ _ =>
        ((hJ_smooth d δ).differentiableAt infty_ne_zero).fun_mul ((hΓ₁_s δ α β).differentiableAt infty_ne_zero),
      partialDeriv_sum _ γ fun a _ => DifferentiableAt.fun_sum fun b _ =>
        ((hΓ2c a b).fun_mul ((hJ_smooth a α).differentiableAt infty_ne_zero)).fun_mul
          ((hJ_smooth b β).differentiableAt infty_ne_zero)]
    have hL1 : ∀ δ, partialDeriv γ (fun x => J d δ x * christoffel g₁ δ α β x) x₀ =
        partialDeriv γ (J d δ) x₀ * christoffel g₁ δ α β x₀ +
        J d δ x₀ * partialDeriv γ (christoffel g₁ δ α β) x₀ := fun δ =>
      partialDeriv_mul γ ((hJ_smooth d δ).differentiableAt infty_ne_zero)
        ((hΓ₁_s δ α β).differentiableAt infty_ne_zero)
    have hR1 : ∀ a, partialDeriv γ (fun x => ∑ b, christoffel g₂ d a b (Φ x) * J a α x * J b β x) x₀ =
        (∑ c, ∑ b, partialDeriv c (christoffel g₂ d a b) (Φ x₀) * J c γ x₀ * J a α x₀ * J b β x₀) +
        (∑ b, christoffel g₂ d a b (Φ x₀) * partialDeriv γ (J a α) x₀ * J b β x₀) +
        (∑ b, christoffel g₂ d a b (Φ x₀) * J a α x₀ * partialDeriv γ (J b β) x₀) := by
      intro a
      rw [partialDeriv_sum _ γ fun b _ =>
        ((hΓ2c a b).fun_mul ((hJ_smooth a α).differentiableAt infty_ne_zero)).fun_mul
          ((hJ_smooth b β).differentiableAt infty_ne_zero)]
      have ht : ∀ b, partialDeriv γ (fun x => christoffel g₂ d a b (Φ x) * J a α x * J b β x) x₀ =
          (∑ c, partialDeriv c (christoffel g₂ d a b) (Φ x₀) * J c γ x₀ * J a α x₀ * J b β x₀) +
          christoffel g₂ d a b (Φ x₀) * partialDeriv γ (J a α) x₀ * J b β x₀ +
          christoffel g₂ d a b (Φ x₀) * J a α x₀ * partialDeriv γ (J b β) x₀ := by
        intro b
        rw [partialDeriv_mul γ ((hΓ2c a b).fun_mul ((hJ_smooth a α).differentiableAt infty_ne_zero))
            ((hJ_smooth b β).differentiableAt infty_ne_zero),
          partialDeriv_mul γ (hΓ2c a b) ((hJ_smooth a α).differentiableAt infty_ne_zero),
          partialDeriv_comp γ ((hΓ₂_s d a b).differentiableAt infty_ne_zero)
            (hΦ_at.differentiableAt infty_ne_zero)]
        simp only [add_mul, Finset.sum_mul]
        refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ rfl) rfl
        refine Finset.sum_congr rfl fun c _ => by dsimp only [J]
      simp_rw [ht, Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ rfl) rfl
      exact Finset.sum_comm
    simp_rw [hL1, hR1, Finset.sum_add_distrib]
    have hcomm : ∑ a, ∑ c, ∑ b, partialDeriv c (christoffel g₂ d a b) (Φ x₀) * J c γ x₀ * J a α x₀ * J b β x₀ =
        ∑ c, ∑ a, ∑ b, partialDeriv c (christoffel g₂ d a b) (Φ x₀) * J c γ x₀ * J a α x₀ * J b β x₀ :=
      Finset.sum_comm
    rw [hcomm]; ring
  intro d γ α β
  have hcomm3 : partialDeriv γ (partialDeriv α (J d β)) x₀ =
      partialDeriv α (partialDeriv γ (J d β)) x₀ :=
    partialDeriv_comm γ α (hJ_smooth d β)
  have heq := hcomm3.symm.trans (hJ_deriv_eq d γ α β)
  rw [hJ_deriv_eq d α γ β] at heq
  have hce0 := hchrist_on x₀ hx₀
  have h4sym : ∑ a, ∑ b, christoffel g₂ d a b (Φ x₀) * partialDeriv γ (J a α) x₀ * J b β x₀ =
      ∑ a, ∑ b, christoffel g₂ d a b (Φ x₀) * partialDeriv α (J a γ) x₀ * J b β x₀ := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [partialDeriv_comm γ α (hΦ_comp_at a)]
  have h15 : ∀ u v,
      (∑ δ, partialDeriv u (J d δ) x₀ * christoffel g₁ δ v β x₀) -
      (∑ a, ∑ b, christoffel g₂ d a b (Φ x₀) * J a v x₀ * partialDeriv u (J b β) x₀) =
      (∑ ρ, J d ρ x₀ * ∑ δ, christoffel g₁ ρ u δ x₀ * christoffel g₁ δ v β x₀) +
      (∑ c, ∑ a, ∑ b, (∑ e, christoffel g₂ d a e (Φ x₀) * christoffel g₂ e c b (Φ x₀)) *
        J c u x₀ * J a v x₀ * J b β x₀) -
      ((∑ c, ∑ e, ∑ δ, christoffel g₂ d c e (Φ x₀) * J c u x₀ * J e δ x₀ * christoffel g₁ δ v β x₀) +
       (∑ c, ∑ e, ∑ δ, christoffel g₂ d c e (Φ x₀) * J c v x₀ * J e δ x₀ * christoffel g₁ δ u β x₀)) := by
    intro u v
    have ht1 : ∑ δ, partialDeriv u (J d δ) x₀ * christoffel g₁ δ v β x₀ =
        (∑ ρ, J d ρ x₀ * ∑ δ, christoffel g₁ ρ u δ x₀ * christoffel g₁ δ v β x₀) -
        (∑ c, ∑ e, ∑ δ, christoffel g₂ d c e (Φ x₀) * J c u x₀ * J e δ x₀ * christoffel g₁ δ v β x₀) := by
      simp_rw [hce0 d u _, sub_mul, Finset.sum_sub_distrib]
      congr 1
      · simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun δ _ => by ring
      · simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
    have ht5 : ∑ a, ∑ b, christoffel g₂ d a b (Φ x₀) * J a v x₀ * partialDeriv u (J b β) x₀ =
        (∑ c, ∑ e, ∑ δ, christoffel g₂ d c e (Φ x₀) * J c v x₀ * J e δ x₀ * christoffel g₁ δ u β x₀) -
        (∑ c, ∑ a, ∑ b, (∑ e, christoffel g₂ d a e (Φ x₀) * christoffel g₂ e c b (Φ x₀)) *
          J c u x₀ * J a v x₀ * J b β x₀) := by
      simp_rw [hce0 _ u β, mul_sub, Finset.sum_sub_distrib]
      congr 1
      · simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ =>
          Finset.sum_congr rfl fun δ _ => by ring
      · simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        trans ∑ c, ∑ e, ∑ a, ∑ b, christoffel g₂ d a e (Φ x₀) * J a v x₀ *
            (christoffel g₂ e c b (Φ x₀) * J c u x₀ * J b β x₀)
        · calc ∑ e, ∑ a, ∑ c, ∑ b, christoffel g₂ d a e (Φ x₀) * J a v x₀ *
                (christoffel g₂ e c b (Φ x₀) * J c u x₀ * J b β x₀)
              = ∑ e, ∑ c, ∑ a, ∑ b, christoffel g₂ d a e (Φ x₀) * J a v x₀ *
                (christoffel g₂ e c b (Φ x₀) * J c u x₀ * J b β x₀) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := Finset.sum_comm
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => by ring
    linarith [ht1, ht5]
  have h15_γα := h15 γ α
  have h15_αγ := h15 α γ
  have hquad_αγ :
      ∑ c, ∑ a, ∑ b, (∑ e, christoffel g₂ d a e (Φ x₀) * christoffel g₂ e c b (Φ x₀)) *
        J c α x₀ * J a γ x₀ * J b β x₀ =
      ∑ c, ∑ a, ∑ b, (∑ e, christoffel g₂ d c e (Φ x₀) * christoffel g₂ e a b (Φ x₀)) *
        J c γ x₀ * J a α x₀ * J b β x₀ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => by ring
  have hderiv_αγ :
      ∑ c, ∑ a, ∑ b, partialDeriv c (christoffel g₂ d a b) (Φ x₀) * J c α x₀ * J a γ x₀ * J b β x₀ =
      ∑ c, ∑ a, ∑ b, partialDeriv a (christoffel g₂ d c b) (Φ x₀) * J c γ x₀ * J a α x₀ * J b β x₀ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => by ring
  have hLHS_exp :
      ∑ δ, J d δ x₀ * curvatureCoeff g₁ δ γ α β x₀ =
      (∑ δ, J d δ x₀ * partialDeriv γ (christoffel g₁ δ α β) x₀) -
      (∑ δ, J d δ x₀ * partialDeriv α (christoffel g₁ δ γ β) x₀) +
      (∑ ρ, J d ρ x₀ * ∑ δ, christoffel g₁ ρ γ δ x₀ * christoffel g₁ δ α β x₀) -
      (∑ ρ, J d ρ x₀ * ∑ δ, christoffel g₁ ρ α δ x₀ * christoffel g₁ δ γ β x₀) := by
    unfold curvatureCoeff
    simp_rw [Finset.sum_sub_distrib, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have hRHS_exp :
      ∑ c, ∑ a, ∑ b, curvatureCoeff g₂ d c a b (Φ x₀) * J c γ x₀ * J a α x₀ * J b β x₀ =
      (∑ c, ∑ a, ∑ b, partialDeriv c (christoffel g₂ d a b) (Φ x₀) * J c γ x₀ * J a α x₀ * J b β x₀) -
      (∑ c, ∑ a, ∑ b, partialDeriv a (christoffel g₂ d c b) (Φ x₀) * J c γ x₀ * J a α x₀ * J b β x₀) +
      (∑ c, ∑ a, ∑ b, (∑ e, christoffel g₂ d c e (Φ x₀) * christoffel g₂ e a b (Φ x₀)) *
        J c γ x₀ * J a α x₀ * J b β x₀) -
      (∑ c, ∑ a, ∑ b, (∑ e, christoffel g₂ d a e (Φ x₀) * christoffel g₂ e c b (Φ x₀)) *
        J c γ x₀ * J a α x₀ * J b β x₀) := by
    unfold curvatureCoeff
    simp_rw [Finset.sum_sub_distrib, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [hLHS_exp, hRHS_exp]
  linarith [heq, h4sym, h15_γα, h15_αγ, hquad_αγ, hderiv_αγ]

end PureCoord

-- ============================================================================
-- Section 3: Manifold chart bridge (metricInChart, covDeriv, curvature)
-- ============================================================================

section ManifoldBridge

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)]

omit [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)] in
private lemma mem_chartAt_source_of_ext {p q : M} (hq : q ∈ (extChartAt (𝓡 n) p).source) :
    q ∈ (chartAt (Model n) p).source := by
  rwa [← extChartAt_source (I := 𝓡 n) p]

omit [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)] in
private lemma chartAt_source_mem_nhds {p q : M} (hq : q ∈ (extChartAt (𝓡 n) p).source) :
    (chartAt (Model n) p).source ∈ 𝓝 q := by
  rw [← extChartAt_source (I := 𝓡 n) p]
  exact (isOpen_extChartAt_source p).mem_nhds hq

omit [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)] in
private noncomputable def ofCoordsAt (p q : M) (c : Fin n → ℝ) : TangentSpace (𝓡 n) q :=
  mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p).symm (extChartAt (𝓡 n) p q) (WithLp.toLp 2 c)

omit [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)] in
private lemma ofCoords_eq_ofCoordsAt (p : M) (c : Fin n → ℝ) :
    ofCoords p c = ofCoordsAt p p c := rfl

omit [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)] in
private lemma ofCoordsAt_add (p q : M) (c₁ c₂ : Fin n → ℝ) :
    ofCoordsAt p q (fun i => c₁ i + c₂ i) = ofCoordsAt p q c₁ + ofCoordsAt p q c₂ :=
  map_add (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p).symm (extChartAt (𝓡 n) p q))
    (WithLp.toLp 2 c₁) (WithLp.toLp 2 c₂)

omit [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)] in
private lemma ofCoordsAt_smul (p q : M) (a : ℝ) (c : Fin n → ℝ) :
    ofCoordsAt p q (fun i => a * c i) = a • ofCoordsAt p q c :=
  map_smul (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p).symm (extChartAt (𝓡 n) p q))
    a (WithLp.toLp 2 c)

omit [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)] in
private lemma ofCoordsAt_coords (p q : M) (hq : q ∈ (extChartAt (𝓡 n) p).source)
    (v : TangentSpace (𝓡 n) q) :
    ofCoordsAt p q (fun i => coords p q v i) = v := by
  have e := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡 n) hq
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at e
  exact DFunLike.congr_fun e v

omit [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)] in
private lemma coords_ofCoordsAt (p q : M) (hq : q ∈ (extChartAt (𝓡 n) p).source)
    (c : Fin n → ℝ) :
    coords p q (ofCoordsAt p q c) = WithLp.toLp 2 c := by
  have e := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' (I := 𝓡 n) hq
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at e
  exact DFunLike.congr_fun e (WithLp.toLp 2 c)

omit [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)] in
private lemma coords_add (p q : M) (u v : TangentSpace (𝓡 n) q) (i : Fin n) :
    coords p q (u + v) i = coords p q u i + coords p q v i :=
  congrArg (fun z : Model n => z i) (map_add (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) q) u v)

omit [IsManifold (𝓡 n) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)] in
private lemma metricInChart_symm (p : M) (x : Model n) (i j : Fin n) :
    metricInChart p x i j = metricInChart p x j i := by
  unfold metricInChart; simp only [Matrix.of_apply]; exact real_inner_comm _ _

omit [IsManifold (𝓡 n) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)] in
private lemma inner_tangentSpace_eq {q₁ q₂ : M} (h : q₁ = q₂) (a b : Model n) :
    @inner ℝ (TangentSpace (𝓡 n) q₁) _ a b = @inner ℝ (TangentSpace (𝓡 n) q₂) _ a b := by
  subst h; rfl

omit [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)] in
private lemma coords_change (p q r : M) (hrp : r ∈ (extChartAt (𝓡 n) p).source)
    (hrq : r ∈ (extChartAt (𝓡 n) q).source) (z : TangentSpace (𝓡 n) r) :
    let Φ := extChartAt (𝓡 n) q ∘ (extChartAt (𝓡 n) p).symm
    coords q r z = fderiv ℝ Φ (extChartAt (𝓡 n) p r) (coords p r z) := by
  intro Φ
  let W := (extChartAt (𝓡 n) p).target ∩ (extChartAt (𝓡 n) p).symm ⁻¹' (extChartAt (𝓡 n) q).source
  have hW_open : IsOpen W :=
    ((contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) p).continuousOn).isOpen_inter_preimage
      (isOpen_extChartAt_target p) (isOpen_extChartAt_source q)
  have hxrW : extChartAt (𝓡 n) p r ∈ W := ⟨(extChartAt (𝓡 n) p).map_source hrp, by
    change (extChartAt (𝓡 n) p).symm (extChartAt (𝓡 n) p r) ∈ (extChartAt (𝓡 n) q).source
    rw [(extChartAt (𝓡 n) p).left_inv hrp]; exact hrq⟩
  have hΦ_on : ContDiffOn ℝ ∞ Φ W := by
    have h1 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (extChartAt (𝓡 n) p).symm W :=
      (contMDiffOn_extChartAt_symm p).mono inter_subset_left
    have h2 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (extChartAt (𝓡 n) q) (chartAt (Model n) q).source :=
      contMDiffOn_extChartAt
    exact contMDiffOn_iff_contDiffOn.mp (h2.comp h1 (fun _ hx => mem_chartAt_source_of_ext hx.2))
  have hΦ_diff : DifferentiableAt ℝ Φ (extChartAt (𝓡 n) p r) :=
    (hΦ_on.contDiffAt (hW_open.mem_nhds hxrW)).differentiableAt infty_ne_zero
  have hcomp_eq : extChartAt (𝓡 n) q =ᶠ[𝓝 r] Φ ∘ extChartAt (𝓡 n) p := by
    filter_upwards [(isOpen_extChartAt_source p).mem_nhds hrp] with m hm
    change extChartAt (𝓡 n) q m = extChartAt (𝓡 n) q ((extChartAt (𝓡 n) p).symm (extChartAt (𝓡 n) p m))
    rw [(extChartAt (𝓡 n) p).left_inv hm]
  have hmd1 : MDifferentiableAt (𝓡 n) (𝓡 n) Φ (extChartAt (𝓡 n) p r) :=
    mdifferentiableAt_iff_differentiableAt.mpr hΦ_diff
  have hmd2 : MDifferentiableAt (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) r :=
    (mdifferentiableOn_extChartAt r (mem_chartAt_source_of_ext hrp)).mdifferentiableAt
      (chartAt_source_mem_nhds hrp)
  have hmf := mfderiv_comp r hmd1 hmd2
  unfold coords
  rw [hcomp_eq.mfderiv_eq, hmf, mfderiv_eq_fderiv]; rfl

omit [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)] in
private lemma metricInChart_det_ne_zero (p : M) {x : Model n}
    (hx : x ∈ (extChartAt (𝓡 n) p).target) :
    (metricInChart p x).det ≠ 0 := by
  intro hdet0
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  let d : Model n →L[ℝ] TangentSpace (𝓡 n) ((extChartAt (𝓡 n) p).symm x) :=
    mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p).symm x
  have hnorm0 : ‖d (WithLp.toLp 2 v)‖ ^ 2 = 0 := by
    have hvec : WithLp.toLp 2 v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    rw [← real_inner_self_eq_norm_sq, hvec, map_sum]
    simp_rw [map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi := congrFun hv_ker i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
    have : ∑ j, v i * (v j * inner ℝ (d (EuclideanSpace.single i 1)) (d (EuclideanSpace.single j 1))) =
        v i * ∑ j, metricInChart p x i j * v j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      have heq : inner ℝ (d (EuclideanSpace.single i 1)) (d (EuclideanSpace.single j 1)) =
          metricInChart p x i j := rfl
      rw [heq]; ring
    rw [this, hi, mul_zero]
  have hd0 : d (WithLp.toLp 2 v) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  have hcomp := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓡 n) hx
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hcomp
  have hv0 : WithLp.toLp 2 v = 0 := by
    have := DFunLike.congr_fun hcomp (WithLp.toLp 2 v)
    change mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) ((extChartAt (𝓡 n) p).symm x) (d (WithLp.toLp 2 v)) =
      WithLp.toLp 2 v at this
    rw [hd0, map_zero] at this
    exact this.symm
  apply hv_ne
  ext i
  exact congrArg (fun z : Model n => z i) hv0

omit [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)] in
private lemma inner_eq_metricInChart (p q : M) (hq : q ∈ (extChartAt (𝓡 n) p).source)
    (u v : TangentSpace (𝓡 n) q) :
    inner ℝ u v = ∑ i : Fin n, ∑ j : Fin n,
      metricInChart p (extChartAt (𝓡 n) p q) i j * coords p q u i * coords p q v j := by
  let d : Model n →L[ℝ] TangentSpace (𝓡 n) q :=
    mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p).symm (extChartAt (𝓡 n) p q)
  have hu : u = ∑ i : Fin n, coords p q u i • d (EuclideanSpace.single i 1) := by
    conv_lhs => rw [← ofCoordsAt_coords p q hq u]
    change d (WithLp.toLp 2 (fun i => coords p q u i)) = _
    have h1 : WithLp.toLp 2 (fun i => coords p q u i) =
        ∑ i : Fin n, coords p q u i • EuclideanSpace.single i (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    rw [h1, map_sum]; simp_rw [map_smul]
  have hv : v = ∑ j : Fin n, coords p q v j • d (EuclideanSpace.single j 1) := by
    conv_lhs => rw [← ofCoordsAt_coords p q hq v]
    change d (WithLp.toLp 2 (fun j => coords p q v j)) = _
    have h1 : WithLp.toLp 2 (fun j => coords p q v j) =
        ∑ j : Fin n, coords p q v j • EuclideanSpace.single j (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    rw [h1, map_sum]; simp_rw [map_smul]
  conv_lhs => rw [hu, hv]
  simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have heq : inner ℝ (d (EuclideanSpace.single i 1)) (d (EuclideanSpace.single j 1)) =
      metricInChart p (extChartAt (𝓡 n) p q) i j :=
    inner_tangentSpace_eq ((extChartAt (𝓡 n) p).left_inv hq).symm _ _
  rw [heq]; ring

private lemma contDiffOn_metricInChart (p : M) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun x => metricInChart p x i j) (extChartAt (𝓡 n) p).target := by
  have hopen : IsOpen (extChartAt (𝓡 n) p).target := isOpen_extChartAt_target p
  have hsymm : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (extChartAt (𝓡 n) p).symm (extChartAt (𝓡 n) p).target :=
    contMDiffOn_extChartAt_symm p
  have htm := hsymm.contMDiffOn_tangentMapWithin (m := ∞) infty_add_one_le hopen.uniqueMDiffOn
  have hsec : ∀ k : Fin n, ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
      (fun x : Model n => (⟨(extChartAt (𝓡 n) p).symm x,
        mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p).symm x (EuclideanSpace.single k 1)⟩ : TangentBundle (𝓡 n) M))
      (extChartAt (𝓡 n) p).target := by
    intro k
    have hinp : ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
        (fun x : Model n => (⟨x, EuclideanSpace.single k (1 : ℝ)⟩ : TangentBundle (𝓡 n) (Model n)))
        (extChartAt (𝓡 n) p).target := by
      intro x hx
      rw [contMDiffWithinAt_totalSpace]
      refine ⟨contMDiffWithinAt_id, ?_⟩
      simpa [TangentBundle.trivializationAt_apply, tangentCoordChange_def] using
        (contMDiffWithinAt_const (c := EuclideanSpace.single k (1 : ℝ)))
    have hcomp := htm.comp hinp (fun x hx => hx)
    refine hcomp.congr fun x hx => ?_
    change TotalSpace.mk' (Model n) ((extChartAt (𝓡 n) p).symm x)
        (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p).symm x (EuclideanSpace.single k 1)) =
      TotalSpace.mk' (Model n) ((extChartAt (𝓡 n) p).symm x)
        (mfderivWithin (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p).symm (extChartAt (𝓡 n) p).target x (EuclideanSpace.single k 1))
    rw [mfderivWithin_eq_mfderiv (hopen.uniqueMDiffWithinAt hx)
      ((mdifferentiableOn_extChartAt_symm x hx).mdifferentiableAt (hopen.mem_nhds hx))]
  have hinner := ContMDiffOn.inner_bundle (hsec i) (hsec j)
  exact contMDiffOn_iff_contDiffOn.mp hinner

private lemma curvature_symm (p : M) (u v w : TangentSpace (𝓡 n) p) :
    inner ℝ (curvature p u v v) w = inner ℝ u (curvature p w v v) := by
  have hp : p ∈ (extChartAt (𝓡 n) p).source := mem_extChartAt_source p
  have hx : extChartAt (𝓡 n) p p ∈ (extChartAt (𝓡 n) p).target := mem_extChartAt_target p
  rw [inner_eq_metricInChart p p hp, inner_eq_metricInChart p p hp]
  unfold curvature
  rw [ofCoords_eq_ofCoordsAt, ofCoords_eq_ofCoordsAt,
    coords_ofCoordsAt p p hp, coords_ofCoordsAt p p hp]
  have hsym := curvatureCoeff_lower_symm (isOpen_extChartAt_target p) hx
    (fun a b => contDiffOn_metricInChart p a b)
    (metricInChart_symm p) (fun _ hy => metricInChart_det_ne_zero p hy)
  have hLHS :
      ∑ l, ∑ a, metricInChart p (extChartAt (𝓡 n) p p) l a *
          (∑ i, ∑ j, ∑ k, curvatureCoeff (metricInChart p) l i j k (extChartAt (𝓡 n) p p) *
            coords p p u i * coords p p v j * coords p p v k) * coords p p w a =
      ∑ i, ∑ j, ∑ k, ∑ a, (∑ l, metricInChart p (extChartAt (𝓡 n) p p) a l *
          curvatureCoeff (metricInChart p) l i j k (extChartAt (𝓡 n) p p)) *
          coords p p u i * coords p p v j * coords p p v k * coords p p w a := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    calc ∑ l, ∑ a, ∑ i, ∑ j, ∑ k, metricInChart p (extChartAt (𝓡 n) p p) l a *
            (curvatureCoeff (metricInChart p) l i j k (extChartAt (𝓡 n) p p) *
              coords p p u i * coords p p v j * coords p p v k) * coords p p w a
        = ∑ a, ∑ l, ∑ i, ∑ j, ∑ k, metricInChart p (extChartAt (𝓡 n) p p) a l *
            curvatureCoeff (metricInChart p) l i j k (extChartAt (𝓡 n) p p) *
            coords p p u i * coords p p v j * coords p p v k * coords p p w a := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ =>
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => by rw [metricInChart_symm p _ l a]; ring
      _ = ∑ i, ∑ a, ∑ l, ∑ j, ∑ k, metricInChart p (extChartAt (𝓡 n) p p) a l *
            curvatureCoeff (metricInChart p) l i j k (extChartAt (𝓡 n) p p) *
            coords p p u i * coords p p v j * coords p p v k * coords p p w a := by
          trans ∑ a, ∑ i, ∑ l, ∑ j, ∑ k, metricInChart p (extChartAt (𝓡 n) p p) a l *
            curvatureCoeff (metricInChart p) l i j k (extChartAt (𝓡 n) p p) *
            coords p p u i * coords p p v j * coords p p v k * coords p p w a
          · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          · exact Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ k, ∑ a, ∑ l, metricInChart p (extChartAt (𝓡 n) p p) a l *
            curvatureCoeff (metricInChart p) l i j k (extChartAt (𝓡 n) p p) *
            coords p p u i * coords p p v j * coords p p v k * coords p p w a := by
          refine Finset.sum_congr rfl fun i _ => ?_
          trans ∑ a, ∑ j, ∑ l, ∑ k, metricInChart p (extChartAt (𝓡 n) p p) a l *
            curvatureCoeff (metricInChart p) l i j k (extChartAt (𝓡 n) p p) *
            coords p p u i * coords p p v j * coords p p v k * coords p p w a
          · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          trans ∑ a, ∑ k, ∑ l, metricInChart p (extChartAt (𝓡 n) p p) a l *
            curvatureCoeff (metricInChart p) l i j k (extChartAt (𝓡 n) p p) *
            coords p p u i * coords p p v j * coords p p v k * coords p p w a
          · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          exact Finset.sum_comm
  have hRHS :
      ∑ i, ∑ l, metricInChart p (extChartAt (𝓡 n) p p) i l * coords p p u i *
          (∑ a, ∑ j, ∑ k, curvatureCoeff (metricInChart p) l a j k (extChartAt (𝓡 n) p p) *
            coords p p w a * coords p p v j * coords p p v k) =
      ∑ i, ∑ j, ∑ k, ∑ a, (∑ l, metricInChart p (extChartAt (𝓡 n) p p) i l *
          curvatureCoeff (metricInChart p) l a k j (extChartAt (𝓡 n) p p)) *
          coords p p u i * coords p p v j * coords p p v k * coords p p w a := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc ∑ l, ∑ a, ∑ j, ∑ k, metricInChart p (extChartAt (𝓡 n) p p) i l * coords p p u i *
            (curvatureCoeff (metricInChart p) l a j k (extChartAt (𝓡 n) p p) *
              coords p p w a * coords p p v j * coords p p v k)
        = ∑ l, ∑ a, ∑ j, ∑ k, metricInChart p (extChartAt (𝓡 n) p p) i l *
            curvatureCoeff (metricInChart p) l a k j (extChartAt (𝓡 n) p p) *
            coords p p u i * coords p p v j * coords p p v k * coords p p w a := by
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ a, ∑ l, ∑ j, ∑ k, metricInChart p (extChartAt (𝓡 n) p p) i l *
            curvatureCoeff (metricInChart p) l a k j (extChartAt (𝓡 n) p p) *
            coords p p u i * coords p p v j * coords p p v k * coords p p w a := Finset.sum_comm
      _ = ∑ j, ∑ k, ∑ a, ∑ l, metricInChart p (extChartAt (𝓡 n) p p) i l *
            curvatureCoeff (metricInChart p) l a k j (extChartAt (𝓡 n) p p) *
            coords p p u i * coords p p v j * coords p p v k * coords p p w a := by
          trans ∑ a, ∑ j, ∑ l, ∑ k, metricInChart p (extChartAt (𝓡 n) p p) i l *
            curvatureCoeff (metricInChart p) l a k j (extChartAt (𝓡 n) p p) *
            coords p p u i * coords p p v j * coords p p v k * coords p p w a
          · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          trans ∑ a, ∑ j, ∑ k, ∑ l, metricInChart p (extChartAt (𝓡 n) p p) i l *
            curvatureCoeff (metricInChart p) l a k j (extChartAt (𝓡 n) p p) *
            coords p p u i * coords p p v j * coords p p v k * coords p p w a
          · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          trans ∑ j, ∑ a, ∑ k, ∑ l, metricInChart p (extChartAt (𝓡 n) p p) i l *
            curvatureCoeff (metricInChart p) l a k j (extChartAt (𝓡 n) p p) *
            coords p p u i * coords p p v j * coords p p v k * coords p p w a
          · exact Finset.sum_comm
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  change ∑ l, ∑ a, metricInChart p (extChartAt (𝓡 n) p p) l a * _ * coords p p w a =
    ∑ i, ∑ l, metricInChart p (extChartAt (𝓡 n) p p) i l * coords p p u i * _
  rw [hLHS, hRHS]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
  rw [hsym a i j k]

-- Chart transition pullback identity for metricInChart on explicit open sets W, W'
omit [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)] in
private lemma metricInChart_pullback (p q : M) (hq : q ∈ (extChartAt (𝓡 n) p).source) :
    let Φ := extChartAt (𝓡 n) q ∘ (extChartAt (𝓡 n) p).symm
    let Ψ := extChartAt (𝓡 n) p ∘ (extChartAt (𝓡 n) q).symm
    let W := (extChartAt (𝓡 n) p).target ∩ (extChartAt (𝓡 n) p).symm ⁻¹' (extChartAt (𝓡 n) q).source
    let W' := (extChartAt (𝓡 n) q).target ∩ (extChartAt (𝓡 n) q).symm ⁻¹' (extChartAt (𝓡 n) p).source
    IsOpen W ∧ extChartAt (𝓡 n) p q ∈ W ∧ IsOpen W' ∧ MapsTo Φ W W' ∧
    ContDiffOn ℝ ∞ Φ W ∧ ContDiffOn ℝ ∞ Ψ W' ∧
    (∀ x ∈ W, Ψ (Φ x) = x) ∧
    (∀ x ∈ W, ∀ α β,
      metricInChart p x α β = ∑ a, ∑ b, metricInChart q (Φ x) a b *
        partialDeriv α (fun z => Φ z a) x * partialDeriv β (fun z => Φ z b) x) := by
  intro Φ Ψ W W'
  have hW_open : IsOpen W :=
    ((contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) p).continuousOn).isOpen_inter_preimage
      (isOpen_extChartAt_target p) (isOpen_extChartAt_source q)
  have hx₀W : extChartAt (𝓡 n) p q ∈ W := ⟨(extChartAt (𝓡 n) p).map_source hq, by
    change (extChartAt (𝓡 n) p).symm (extChartAt (𝓡 n) p q) ∈ (extChartAt (𝓡 n) q).source
    rw [(extChartAt (𝓡 n) p).left_inv hq]; exact mem_extChartAt_source q⟩
  have hW'_open : IsOpen W' :=
    ((contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) q).continuousOn).isOpen_inter_preimage
      (isOpen_extChartAt_target q) (isOpen_extChartAt_source p)
  have hΦ_maps : MapsTo Φ W W' := by
    intro x hx
    refine ⟨(extChartAt (𝓡 n) q).map_source hx.2, ?_⟩
    change (extChartAt (𝓡 n) q).symm (extChartAt (𝓡 n) q ((extChartAt (𝓡 n) p).symm x)) ∈
      (extChartAt (𝓡 n) p).source
    rw [(extChartAt (𝓡 n) q).left_inv hx.2]
    exact (extChartAt (𝓡 n) p).map_target hx.1
  have hΦ_on : ContDiffOn ℝ ∞ Φ W := by
    have h1 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (extChartAt (𝓡 n) p).symm W :=
      (contMDiffOn_extChartAt_symm p).mono inter_subset_left
    have h2 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (extChartAt (𝓡 n) q) (chartAt (Model n) q).source :=
      contMDiffOn_extChartAt
    exact contMDiffOn_iff_contDiffOn.mp (h2.comp h1 (fun _ hx => mem_chartAt_source_of_ext hx.2))
  have hΨ_on : ContDiffOn ℝ ∞ Ψ W' := by
    have h1 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (extChartAt (𝓡 n) q).symm W' :=
      (contMDiffOn_extChartAt_symm q).mono inter_subset_left
    have h2 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (extChartAt (𝓡 n) p) (chartAt (Model n) p).source :=
      contMDiffOn_extChartAt
    exact contMDiffOn_iff_contDiffOn.mp (h2.comp h1 (fun _ hx => mem_chartAt_source_of_ext hx.2))
  have hΨΦ : ∀ x ∈ W, Ψ (Φ x) = x := by
    intro x hx
    change (extChartAt (𝓡 n) p) ((extChartAt (𝓡 n) q).symm ((extChartAt (𝓡 n) q) ((extChartAt (𝓡 n) p).symm x))) = x
    rw [(extChartAt (𝓡 n) q).left_inv hx.2, (extChartAt (𝓡 n) p).right_inv hx.1]
  have hpull : ∀ x ∈ W, ∀ α β,
      metricInChart p x α β = ∑ a, ∑ b, metricInChart q (Φ x) a b *
        partialDeriv α (fun z => Φ z a) x * partialDeriv β (fun z => Φ z b) x := by
    intro x hx α β
    have hcomp_eq : (extChartAt (𝓡 n) p).symm =ᶠ[𝓝 x] (extChartAt (𝓡 n) q).symm ∘ Φ := by
      filter_upwards [hW_open.mem_nhds hx] with z hz
      change (extChartAt (𝓡 n) p).symm z =
        (extChartAt (𝓡 n) q).symm (extChartAt (𝓡 n) q ((extChartAt (𝓡 n) p).symm z))
      rw [(extChartAt (𝓡 n) q).left_inv hz.2]
    have hmd1 : MDifferentiableAt (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) q).symm (Φ x) :=
      (mdifferentiableOn_extChartAt_symm (Φ x) ((extChartAt (𝓡 n) q).map_source hx.2)).mdifferentiableAt
        ((isOpen_extChartAt_target q).mem_nhds ((extChartAt (𝓡 n) q).map_source hx.2))
    have hΦ_diff : DifferentiableAt ℝ Φ x :=
      (hΦ_on.contDiffAt (hW_open.mem_nhds hx)).differentiableAt infty_ne_zero
    have hmd2 : MDifferentiableAt (𝓡 n) (𝓡 n) Φ x := mdifferentiableAt_iff_differentiableAt.mpr hΦ_diff
    have hmf_eval : ∀ v : Model n,
        (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p).symm x v : Model n) =
        mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) q).symm (Φ x) (fderiv ℝ Φ x v) := fun v => by
      have hmf := mfderiv_comp x hmd1 hmd2
      rw [hcomp_eq.mfderiv_eq, hmf, mfderiv_eq_fderiv]; rfl
    let dq : Model n →L[ℝ] TangentSpace (𝓡 n) ((extChartAt (𝓡 n) q).symm (Φ x)) :=
      mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) q).symm (Φ x)
    have hvec : ∀ γ : Fin n,
        (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p).symm x (EuclideanSpace.single γ 1) :
          TangentSpace (𝓡 n) ((extChartAt (𝓡 n) q).symm (Φ x))) =
        ∑ a : Fin n, partialDeriv γ (fun z => Φ z a) x • dq (EuclideanSpace.single a 1) := by
      intro γ
      rw [hmf_eval]
      have h1 : fderiv ℝ Φ x (EuclideanSpace.single γ 1) =
          ∑ a : Fin n, partialDeriv γ (fun z => Φ z a) x • EuclideanSpace.single a (1 : ℝ) := by
        rw [model_eq_sum_single (fderiv ℝ Φ x (EuclideanSpace.single γ 1))]
        refine Finset.sum_congr rfl fun a _ => ?_
        congr 1
        have hp := hasFDerivAt_model_coord hΦ_diff a
        unfold partialDeriv; rw [hp.fderiv]; rfl
      change dq (fderiv ℝ Φ x (EuclideanSpace.single γ 1)) = _
      rw [h1, map_sum]; simp_rw [map_smul]
    have hpt : (extChartAt (𝓡 n) q).symm (Φ x) = (extChartAt (𝓡 n) p).symm x :=
      (extChartAt (𝓡 n) q).left_inv hx.2
    trans @inner ℝ (TangentSpace (𝓡 n) ((extChartAt (𝓡 n) q).symm (Φ x))) _
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p).symm x (EuclideanSpace.single α 1))
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p).symm x (EuclideanSpace.single β 1))
    · exact inner_tangentSpace_eq hpt.symm _ _
    rw [hvec α, hvec β]
    simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have heq : inner ℝ (dq (EuclideanSpace.single a 1)) (dq (EuclideanSpace.single b 1)) =
        metricInChart q (Φ x) a b := rfl
    rw [heq]; ring
  exact ⟨hW_open, hx₀W, hW'_open, hΦ_maps, hΦ_on, hΨ_on, hΨΦ, hpull⟩

-- Chart independence of curvature!
private lemma curvature_eq_inChart (p q : M) (hq : q ∈ (extChartAt (𝓡 n) p).source)
    (u v w : TangentSpace (𝓡 n) q) :
    curvature q u v w = ofCoordsAt p q fun a =>
      ∑ i, ∑ j, ∑ k, curvatureCoeff (metricInChart p) a i j k (extChartAt (𝓡 n) p q) *
        coords p q u i * coords p q v j * coords p q w k := by
  obtain ⟨hW_open, hx₀W, hW'_open, hΦ_maps, hΦ_on, hΨ_on, hΨΦ, hpull⟩ := metricInChart_pullback p q hq
  let Φ := extChartAt (𝓡 n) q ∘ (extChartAt (𝓡 n) p).symm
  let x₀ := extChartAt (𝓡 n) p q
  have hΦ : ContDiffAt ℝ ∞ Φ x₀ := hΦ_on.contDiffAt (hW_open.mem_nhds hx₀W)
  have hy₀ : Φ x₀ = extChartAt (𝓡 n) q q := by
    change extChartAt (𝓡 n) q ((extChartAt (𝓡 n) p).symm (extChartAt (𝓡 n) p q)) = extChartAt (𝓡 n) q q
    rw [(extChartAt (𝓡 n) p).left_inv hq]
  have hcurv := curvatureCoeff_transform_pure hW_open hx₀W hW'_open hΦ_maps hΦ_on hΨ_on hΨΦ
    (fun a b => (contDiffOn_metricInChart p a b).mono inter_subset_left)
    (fun a b => (contDiffOn_metricInChart q a b).mono inter_subset_left)
    (metricInChart_symm p) (metricInChart_symm q)
    (fun _ hx => metricInChart_det_ne_zero p hx.1)
    (fun _ hy => metricInChart_det_ne_zero q hy.1) hpull
  have hcoords_tr : ∀ (z : TangentSpace (𝓡 n) q) (c : Fin n),
      coords q q z c = ∑ γ, partialDeriv γ (fun y => Φ y c) x₀ * coords p q z γ := by
    intro z c
    have h1 : coords q q z = fderiv ℝ Φ x₀ (coords p q z) :=
      coords_change p q q hq (mem_extChartAt_source q) z
    have hproj := hasFDerivAt_model_coord (hΦ.differentiableAt infty_ne_zero) c
    have h2 : coords q q z c = fderiv ℝ (fun y => Φ y c) x₀ (coords p q z) := by
      rw [h1, hproj.fderiv]; rfl
    rw [h2, fderiv_apply_eq_sum]
    refine Finset.sum_congr rfl fun γ _ => by ring
  have hqq : q ∈ (extChartAt (𝓡 n) q).source := mem_extChartAt_source q
  rw [← ofCoordsAt_coords q q hqq (curvature q u v w),
      ← ofCoordsAt_coords q q hqq (ofCoordsAt p q _)]
  congr 1
  funext d
  have hLHS_d : coords q q (curvature q u v w) d =
      ∑ c, ∑ a, ∑ b, curvatureCoeff (metricInChart q) d c a b (Φ x₀) *
        coords q q u c * coords q q v a * coords q q w b := by
    unfold curvature
    rw [ofCoords_eq_ofCoordsAt, coords_ofCoordsAt q q hqq, hy₀]
  have hRHS_d : coords q q (ofCoordsAt p q fun δ =>
        ∑ γ, ∑ α, ∑ β, curvatureCoeff (metricInChart p) δ γ α β x₀ *
          coords p q u γ * coords p q v α * coords p q w β) d =
      ∑ δ, partialDeriv δ (fun y => Φ y d) x₀ *
        (∑ γ, ∑ α, ∑ β, curvatureCoeff (metricInChart p) δ γ α β x₀ *
          coords p q u γ * coords p q v α * coords p q w β) := by
    rw [hcoords_tr _ d]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [coords_ofCoordsAt p q hq]
  rw [hLHS_d, hRHS_d]
  simp_rw [hcoords_tr u, hcoords_tr v, hcoords_tr w]
  have hstep1 : ∀ c a b,
      curvatureCoeff (metricInChart q) d c a b (Φ x₀) *
        (∑ γ, partialDeriv γ (fun y => Φ y c) x₀ * coords p q u γ) *
        (∑ α, partialDeriv α (fun y => Φ y a) x₀ * coords p q v α) *
        (∑ β, partialDeriv β (fun y => Φ y b) x₀ * coords p q w β) =
      ∑ γ, ∑ α, ∑ β, curvatureCoeff (metricInChart q) d c a b (Φ x₀) *
        partialDeriv γ (fun y => Φ y c) x₀ * partialDeriv α (fun y => Φ y a) x₀ *
        partialDeriv β (fun y => Φ y b) x₀ *
        coords p q u γ * coords p q v α * coords p q w β := by
    intro c a b
    have e1 : curvatureCoeff (metricInChart q) d c a b (Φ x₀) *
        (∑ γ, partialDeriv γ (fun y => Φ y c) x₀ * coords p q u γ) =
        ∑ γ, curvatureCoeff (metricInChart q) d c a b (Φ x₀) *
          (partialDeriv γ (fun y => Φ y c) x₀ * coords p q u γ) := Finset.mul_sum _ _ _
    rw [e1, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun γ _ => ?_
    have e2 : curvatureCoeff (metricInChart q) d c a b (Φ x₀) *
        (partialDeriv γ (fun y => Φ y c) x₀ * coords p q u γ) *
        (∑ α, partialDeriv α (fun y => Φ y a) x₀ * coords p q v α) =
        ∑ α, curvatureCoeff (metricInChart q) d c a b (Φ x₀) *
          (partialDeriv γ (fun y => Φ y c) x₀ * coords p q u γ) *
          (partialDeriv α (fun y => Φ y a) x₀ * coords p q v α) := Finset.mul_sum _ _ _
    rw [e2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => by ring
  calc ∑ c, ∑ a, ∑ b, curvatureCoeff (metricInChart q) d c a b (Φ x₀) *
          (∑ γ, partialDeriv γ (fun y => Φ y c) x₀ * coords p q u γ) *
          (∑ α, partialDeriv α (fun y => Φ y a) x₀ * coords p q v α) *
          (∑ β, partialDeriv β (fun y => Φ y b) x₀ * coords p q w β)
      = ∑ γ, ∑ α, ∑ β, (∑ c, ∑ a, ∑ b, curvatureCoeff (metricInChart q) d c a b (Φ x₀) *
          partialDeriv γ (fun y => Φ y c) x₀ * partialDeriv α (fun y => Φ y a) x₀ *
          partialDeriv β (fun y => Φ y b) x₀) *
          coords p q u γ * coords p q v α * coords p q w β := by
        simp_rw [hstep1]
        have hRHS_push : ∀ γ α β,
            (∑ c, ∑ a, ∑ b, curvatureCoeff (metricInChart q) d c a b (Φ x₀) *
              partialDeriv γ (fun y => Φ y c) x₀ * partialDeriv α (fun y => Φ y a) x₀ *
              partialDeriv β (fun y => Φ y b) x₀) *
              coords p q u γ * coords p q v α * coords p q w β =
            ∑ c, ∑ a, ∑ b, curvatureCoeff (metricInChart q) d c a b (Φ x₀) *
              partialDeriv γ (fun y => Φ y c) x₀ * partialDeriv α (fun y => Φ y a) x₀ *
              partialDeriv β (fun y => Φ y b) x₀ *
              coords p q u γ * coords p q v α * coords p q w β := by
          intro γ α β
          simp_rw [Finset.sum_mul]
        simp_rw [hRHS_push]
        trans ∑ c, ∑ a, ∑ γ, ∑ α, ∑ β, ∑ b,
            curvatureCoeff (metricInChart q) d c a b (Φ x₀) *
              partialDeriv γ (fun y => Φ y c) x₀ * partialDeriv α (fun y => Φ y a) x₀ *
              partialDeriv β (fun y => Φ y b) x₀ *
              coords p q u γ * coords p q v α * coords p q w β
        · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
        trans ∑ c, ∑ γ, ∑ α, ∑ β, ∑ a, ∑ b,
            curvatureCoeff (metricInChart q) d c a b (Φ x₀) *
              partialDeriv γ (fun y => Φ y c) x₀ * partialDeriv α (fun y => Φ y a) x₀ *
              partialDeriv β (fun y => Φ y b) x₀ *
              coords p q u γ * coords p q v α * coords p q w β
        · refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ γ, ∑ α, ∑ β, (∑ δ, partialDeriv δ (fun y => Φ y d) x₀ *
          curvatureCoeff (metricInChart p) δ γ α β x₀) *
          coords p q u γ * coords p q v α * coords p q w β := by
        refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun α _ =>
          Finset.sum_congr rfl fun β _ => by rw [← hcurv d γ α β]
    _ = _ := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        trans ∑ γ, ∑ α, ∑ δ, ∑ β, partialDeriv δ (fun y => Φ y d) x₀ *
            (curvatureCoeff (metricInChart p) δ γ α β x₀ *
              coords p q u γ * coords p q v α * coords p q w β)
        · refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun β _ => by ring
        trans ∑ γ, ∑ δ, ∑ α, ∑ β, partialDeriv δ (fun y => Φ y d) x₀ *
            (curvatureCoeff (metricInChart p) δ γ α β x₀ *
              coords p q u γ * coords p q v α * coords p q w β)
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        exact Finset.sum_comm

-- Chart independence of covDeriv!
private lemma covDeriv_eq_inChart (p : M) {γ : ℝ → M} {V : (s : ℝ) → TangentSpace (𝓡 n) (γ s)}
    {s : ℝ} (hγ : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ s)
    (hV : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun r => (⟨γ r, V r⟩ : TangentBundle (𝓡 n) M)) s)
    (hp : γ s ∈ (extChartAt (𝓡 n) p).source) :
    covDeriv γ V s = ofCoordsAt p (γ s) fun k =>
      deriv (fun r => coords p (γ r) (V r) k) s +
        ∑ i, ∑ j, christoffel (metricInChart p) k i j (extChartAt (𝓡 n) p (γ s)) *
          coords p (γ s) (velocity n γ s) i * coords p (γ s) (V s) j := by
  let q := γ s
  obtain ⟨hW_open, hx₀W, hW'_open, hΦ_maps, hΦ_on, hΨ_on, hΨΦ, hpull⟩ := metricInChart_pullback p q hp
  let Φ := extChartAt (𝓡 n) q ∘ (extChartAt (𝓡 n) p).symm
  let Ψ := extChartAt (𝓡 n) p ∘ (extChartAt (𝓡 n) q).symm
  let W := (extChartAt (𝓡 n) p).target ∩ (extChartAt (𝓡 n) p).symm ⁻¹' (extChartAt (𝓡 n) q).source
  let x₀ := extChartAt (𝓡 n) p q
  have hΦ : ContDiffAt ℝ ∞ Φ x₀ := hΦ_on.contDiffAt (hW_open.mem_nhds hx₀W)
  have hΨ : ContDiffAt ℝ ∞ Ψ (Φ x₀) := hΨ_on.contDiffAt (hW'_open.mem_nhds (hΦ_maps hx₀W))
  have hy₀ : Φ x₀ = extChartAt (𝓡 n) q q := by
    change extChartAt (𝓡 n) q ((extChartAt (𝓡 n) p).symm (extChartAt (𝓡 n) p q)) = extChartAt (𝓡 n) q q
    rw [(extChartAt (𝓡 n) p).left_inv hp]
  have hchr := christoffel_transform_pure hW_open hx₀W hW'_open hΦ_maps hΦ_on hΨ_on hΨΦ
    (fun a b => (contDiffOn_metricInChart p a b).mono inter_subset_left)
    (fun a b => (contDiffOn_metricInChart q a b).mono inter_subset_left)
    (metricInChart_symm p) (metricInChart_symm q)
    (fun _ hx => metricInChart_det_ne_zero p hx.1)
    (fun _ hy => metricInChart_det_ne_zero q hy.1) hpull
  have hc_smooth : ContDiffAt ℝ ∞ (fun r => extChartAt (𝓡 n) p (γ r)) s := by
    have h1 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (extChartAt (𝓡 n) p) (γ s) :=
      (contMDiffOn_extChartAt (I := 𝓡 n) (x := p)).contMDiffAt (chartAt_source_mem_nhds hp)
    exact contMDiffAt_iff_contDiffAt.mp (h1.comp s hγ)
  have hc_deriv : ∀ i, deriv (fun r => extChartAt (𝓡 n) p (γ r) i) s = coords p q (velocity n γ s) i := by
    intro i
    have hmd1 : MDifferentiableAt (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) q :=
      (mdifferentiableOn_extChartAt q (mem_chartAt_source_of_ext hp)).mdifferentiableAt
        (chartAt_source_mem_nhds hp)
    have hmd2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) γ s := hγ.mdifferentiableAt infty_ne_zero
    have hcomp : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (extChartAt (𝓡 n) p ∘ γ) s (1 : ℝ) =
        coords p q (velocity n γ s) := by
      unfold coords velocity
      rw [mfderiv_comp s hmd1 hmd2]; rfl
    have hder : deriv (fun r => extChartAt (𝓡 n) p (γ r)) s = coords p q (velocity n γ s) := by
      rw [← hcomp, mfderiv_eq_fderiv]
      exact (hc_smooth.differentiableAt infty_ne_zero).hasFDerivAt.hasDerivAt.deriv
    rw [(hasDerivAt_model_coord (hc_smooth.differentiableAt infty_ne_zero) i).deriv, hder]
  have hv_smooth : ContDiffAt ℝ ∞ (fun r => coords p (γ r) (V r)) s := by
    have hsrc : ∀ᶠ r in 𝓝 s, γ r ∈ (extChartAt (𝓡 n) p).source :=
      hγ.continuousAt.eventually ((isOpen_extChartAt_source p).mem_nhds hp)
    have hsrcq : ∀ᶠ r in 𝓝 s, γ r ∈ (extChartAt (𝓡 n) q).source :=
      hγ.continuousAt.eventually ((isOpen_extChartAt_source q).mem_nhds (mem_extChartAt_source q))
    obtain ⟨_, htriv⟩ := contMDiffAt_totalSpace.mp hV
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Model n) ∞
        (fun r => tangentCoordChange (𝓡 n) (γ r) q (γ r) (V r)) s := htriv
    have hcoord_eq : (fun r => coords p (γ r) (V r)) =ᶠ[𝓝 s]
        fun r => fderiv ℝ Ψ (extChartAt (𝓡 n) q (γ r)) (tangentCoordChange (𝓡 n) (γ r) q (γ r) (V r)) := by
      filter_upwards [hsrc, hsrcq] with r hrp hrq
      have heq1 : mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) (γ r) =
          tangentCoordChange (𝓡 n) (γ r) p (γ r) :=
        mfderiv_chartAt_eq_tangentCoordChange (I := 𝓡 n) (mem_chartAt_source_of_ext hrp)
      have heq2 : tangentCoordChange (𝓡 n) (γ r) p (γ r) (V r) =
          tangentCoordChange (𝓡 n) q p (γ r) (tangentCoordChange (𝓡 n) (γ r) q (γ r) (V r)) :=
        (tangentCoordChange_comp (I := 𝓡 n) ⟨⟨mem_extChartAt_source (γ r), hrq⟩, hrp⟩).symm
      unfold coords
      rw [heq1]
      change tangentCoordChange (𝓡 n) (γ r) p (γ r) (V r) = _
      rw [heq2, tangentCoordChange_def, ModelWithCorners.range_eq_univ, fderivWithin_univ]
    have hc_q : ContDiffAt ℝ ∞ (fun r => extChartAt (𝓡 n) q (γ r)) s := by
      have h1' : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (extChartAt (𝓡 n) q) q :=
        (contMDiffOn_extChartAt (I := 𝓡 n) (x := q)).contMDiffAt
          (chartAt_source_mem_nhds (mem_extChartAt_source q))
      exact contMDiffAt_iff_contDiffAt.mp (h1'.comp s hγ)
    have hfΨ : ContDiffAt ℝ ∞ (fderiv ℝ Ψ) (extChartAt (𝓡 n) q q) := by
      rw [← hy₀]; exact hΨ.fderiv_right infty_add_one_le
    have hprod : ContDiffAt ℝ ∞
        (fun r => fderiv ℝ Ψ (extChartAt (𝓡 n) q (γ r)) (tangentCoordChange (𝓡 n) (γ r) q (γ r) (V r))) s :=
      (hfΨ.comp s hc_q).clm_apply (contMDiffAt_iff_contDiffAt.mp h1)
    exact hprod.congr_of_eventuallyEq hcoord_eq
  let J : Fin n → Fin n → Model n → ℝ := fun a α x => partialDeriv α (fun z => Φ z a) x
  have hJ_smooth : ∀ d β, ContDiffAt ℝ ∞ (J d β) x₀ := fun d β =>
    (contDiffOn_partialDeriv β hW_open (contDiffOn_model_coord hΦ_on d)).contDiffAt (hW_open.mem_nhds hx₀W)
  have hrel_ev : ∀ᶠ r in 𝓝 s, ∀ d,
      coords q (γ r) (V r) d = ∑ β, J d β (extChartAt (𝓡 n) p (γ r)) * coords p (γ r) (V r) β := by
    have hsrcp : ∀ᶠ r in 𝓝 s, γ r ∈ (extChartAt (𝓡 n) p).source :=
      hγ.continuousAt.eventually ((isOpen_extChartAt_source p).mem_nhds hp)
    have hsrcq : ∀ᶠ r in 𝓝 s, γ r ∈ (extChartAt (𝓡 n) q).source :=
      hγ.continuousAt.eventually ((isOpen_extChartAt_source q).mem_nhds (mem_extChartAt_source q))
    have hW_ev : ∀ᶠ r in 𝓝 s, extChartAt (𝓡 n) p (γ r) ∈ W :=
      hc_smooth.continuousAt.eventually (hW_open.mem_nhds hx₀W)
    filter_upwards [hsrcp, hsrcq, hW_ev] with r hrp hrq hWr d
    have hΦr : DifferentiableAt ℝ Φ (extChartAt (𝓡 n) p (γ r)) :=
      (hΦ_on.contDiffAt (hW_open.mem_nhds hWr)).differentiableAt infty_ne_zero
    have h1 : coords q (γ r) (V r) = fderiv ℝ Φ (extChartAt (𝓡 n) p (γ r)) (coords p (γ r) (V r)) :=
      coords_change p q (γ r) hrp hrq (V r)
    have hproj := hasFDerivAt_model_coord hΦr d
    have h2 : coords q (γ r) (V r) d = fderiv ℝ (fun y => Φ y d) (extChartAt (𝓡 n) p (γ r)) (coords p (γ r) (V r)) := by
      rw [h1, hproj.fderiv]; rfl
    rw [h2, fderiv_apply_eq_sum]
    refine Finset.sum_congr rfl fun β _ => by dsimp only [J]; ring
  have hvel_tr : ∀ a, coords q q (velocity n γ s) a = ∑ α, J a α x₀ * coords p q (velocity n γ s) α := by
    intro a
    have h1 : coords q q (velocity n γ s) = fderiv ℝ Φ x₀ (coords p q (velocity n γ s)) :=
      coords_change p q q hp (mem_extChartAt_source q) (velocity n γ s)
    have hproj := hasFDerivAt_model_coord (hΦ.differentiableAt infty_ne_zero) a
    have h2 : coords q q (velocity n γ s) a = fderiv ℝ (fun y => Φ y a) x₀ (coords p q (velocity n γ s)) := by
      rw [h1, hproj.fderiv]; rfl
    rw [h2, fderiv_apply_eq_sum]
    refine Finset.sum_congr rfl fun α _ => by dsimp only [J]; ring
  have hqq : q ∈ (extChartAt (𝓡 n) q).source := mem_extChartAt_source q
  rw [← ofCoordsAt_coords q q hqq (covDeriv γ V s),
      ← ofCoordsAt_coords q q hqq (ofCoordsAt p q _)]
  congr 1
  funext d
  have hLHS : coords q q (covDeriv γ V s) d =
      deriv (fun r => coords q (γ r) (V r) d) s +
        ∑ a, ∑ b, christoffel (metricInChart q) d a b (Φ x₀) *
          coords q q (velocity n γ s) a * coords q q (V s) b := by
    unfold covDeriv
    rw [ofCoords_eq_ofCoordsAt, coords_ofCoordsAt q q hqq, hy₀]
  have hRHS : coords q q (ofCoordsAt p q fun k =>
        deriv (fun r => coords p (γ r) (V r) k) s +
          ∑ α, ∑ β, christoffel (metricInChart p) k α β x₀ *
            coords p q (velocity n γ s) α * coords p q (V s) β) d =
      ∑ δ, J d δ x₀ * (deriv (fun r => coords p (γ r) (V r) δ) s +
          ∑ α, ∑ β, christoffel (metricInChart p) δ α β x₀ *
            coords p q (velocity n γ s) α * coords p q (V s) β) := by
    let w := ofCoordsAt p q fun k =>
      deriv (fun r => coords p (γ r) (V r) k) s +
        ∑ α, ∑ β, christoffel (metricInChart p) k α β x₀ *
          coords p q (velocity n γ s) α * coords p q (V s) β
    have h1 : coords q q w = fderiv ℝ Φ x₀ (coords p q w) :=
      coords_change p q q hp hqq w
    have hproj := hasFDerivAt_model_coord (hΦ.differentiableAt infty_ne_zero) d
    have h2 : coords q q w d = fderiv ℝ (fun y => Φ y d) x₀ (coords p q w) := by
      rw [h1, hproj.fderiv]; rfl
    rw [h2, fderiv_apply_eq_sum]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [coords_ofCoordsAt p q hp]; dsimp only [J]; ring
  rw [hLHS, hRHS]
  have hderiv_rel : deriv (fun r => coords q (γ r) (V r) d) s =
      (∑ α, ∑ β, partialDeriv α (J d β) x₀ * coords p q (velocity n γ s) α * coords p q (V s) β) +
      ∑ δ, J d δ x₀ * deriv (fun r => coords p (γ r) (V r) δ) s := by
    have hev : (fun r => coords q (γ r) (V r) d) =ᶠ[𝓝 s]
        fun r => ∑ β, J d β (extChartAt (𝓡 n) p (γ r)) * coords p (γ r) (V r) β := by
      filter_upwards [hrel_ev] with r hr; exact hr d
    rw [hev.deriv_eq]
    have hJc : ∀ β, DifferentiableAt ℝ (fun r => J d β (extChartAt (𝓡 n) p (γ r))) s := fun β =>
      show DifferentiableAt ℝ ((J d β) ∘ (fun r => extChartAt (𝓡 n) p (γ r))) s from
        ((hJ_smooth d β).differentiableAt infty_ne_zero).comp s (hc_smooth.differentiableAt infty_ne_zero)
    have hvc : ∀ β, DifferentiableAt ℝ (fun r => coords p (γ r) (V r) β) s := fun β =>
      (hasDerivAt_model_coord (hv_smooth.differentiableAt infty_ne_zero) β).differentiableAt
    have hd : HasDerivAt (fun r => ∑ β, J d β (extChartAt (𝓡 n) p (γ r)) * coords p (γ r) (V r) β)
        (∑ β, (deriv (fun r => J d β (extChartAt (𝓡 n) p (γ r))) s * coords p q (V s) β +
          J d β x₀ * deriv (fun r => coords p (γ r) (V r) β) s)) s :=
      HasDerivAt.fun_sum fun β _ => (hJc β).hasDerivAt.mul (hvc β).hasDerivAt
    rw [hd.deriv, Finset.sum_add_distrib]
    congr 1
    have hterm : ∀ β, deriv (fun r => J d β (extChartAt (𝓡 n) p (γ r))) s * coords p q (V s) β =
        ∑ α, partialDeriv α (J d β) x₀ * coords p q (velocity n γ s) α * coords p q (V s) β := by
      intro β
      rw [deriv_comp_model ((hJ_smooth d β).differentiableAt infty_ne_zero)
        (hc_smooth.differentiableAt infty_ne_zero), Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => by rw [hc_deriv α]; ring
    simp_rw [hterm]
    exact Finset.sum_comm
  rw [hderiv_rel]
  have hVs_tr : ∀ b, coords q q (V s) b = ∑ β, J b β x₀ * coords p q (V s) β :=
    hrel_ev.self_of_nhds
  simp_rw [hvel_tr, hVs_tr, mul_add, Finset.sum_add_distrib]
  have hΓ_match :
      (∑ α, ∑ β, partialDeriv α (J d β) x₀ * coords p q (velocity n γ s) α * coords p q (V s) β) +
      (∑ a, ∑ b, christoffel (metricInChart q) d a b (Φ x₀) *
          (∑ α, J a α x₀ * coords p q (velocity n γ s) α) *
          (∑ β, J b β x₀ * coords p q (V s) β)) =
      ∑ δ, J d δ x₀ * ∑ α, ∑ β, christoffel (metricInChart p) δ α β x₀ *
        coords p q (velocity n γ s) α * coords p q (V s) β := by
    have hLHS2 :
        ∑ a, ∑ b, christoffel (metricInChart q) d a b (Φ x₀) *
          (∑ α, J a α x₀ * coords p q (velocity n γ s) α) *
          (∑ β, J b β x₀ * coords p q (V s) β) =
        ∑ α, ∑ β, (∑ a, ∑ b, christoffel (metricInChart q) d a b (Φ x₀) * J a α x₀ * J b β x₀) *
          coords p q (velocity n γ s) α * coords p q (V s) β := by
      have hs1 : ∀ a b,
          christoffel (metricInChart q) d a b (Φ x₀) *
            (∑ α, J a α x₀ * coords p q (velocity n γ s) α) *
            (∑ β, J b β x₀ * coords p q (V s) β) =
          ∑ α, ∑ β, christoffel (metricInChart q) d a b (Φ x₀) * J a α x₀ * J b β x₀ *
            coords p q (velocity n γ s) α * coords p q (V s) β := by
        intro a b
        have e1 : christoffel (metricInChart q) d a b (Φ x₀) *
            (∑ α, J a α x₀ * coords p q (velocity n γ s) α) =
            ∑ α, christoffel (metricInChart q) d a b (Φ x₀) *
              (J a α x₀ * coords p q (velocity n γ s) α) := Finset.mul_sum _ _ _
        rw [e1, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => by ring
      simp_rw [hs1, Finset.sum_mul]
      trans ∑ a, ∑ α, ∑ β, ∑ b, christoffel (metricInChart q) d a b (Φ x₀) * J a α x₀ * J b β x₀ *
          coords p q (velocity n γ s) α * coords p q (V s) β
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
    have hRHS2 :
        ∑ δ, J d δ x₀ * ∑ α, ∑ β, christoffel (metricInChart p) δ α β x₀ *
          coords p q (velocity n γ s) α * coords p q (V s) β =
        ∑ α, ∑ β, (∑ δ, J d δ x₀ * christoffel (metricInChart p) δ α β x₀) *
          coords p q (velocity n γ s) α * coords p q (V s) β := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      trans ∑ α, ∑ δ, ∑ β, J d δ x₀ * christoffel (metricInChart p) δ α β x₀ *
          coords p q (velocity n γ s) α * coords p q (V s) β
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun δ _ =>
          Finset.sum_congr rfl fun β _ => by ring
      refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
    rw [hLHS2, hRHS2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    have := hchr d α β
    dsimp only [J]
    linear_combination -coords p q (velocity n γ s) α * coords p q (V s) β * this
  linarith [hΓ_match]

-- Metric compatibility: d/ds ⟨U(s), W(s)⟩ = ⟨D_s U(s), W(s)⟩ + ⟨U(s), D_s W(s)⟩
private lemma hasDerivAt_inner {γ : ℝ → M}
    {U W : (s : ℝ) → TangentSpace (𝓡 n) (γ s)} {s : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ s)
    (hU : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun r => (⟨γ r, U r⟩ : TangentBundle (𝓡 n) M)) s)
    (hW : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun r => (⟨γ r, W r⟩ : TangentBundle (𝓡 n) M)) s) :
    HasDerivAt (fun r => inner ℝ (U r) (W r))
      (inner ℝ (covDeriv γ U s) (W s) + inner ℝ (U s) (covDeriv γ W s)) s := by
  let p := γ s
  have hp : p ∈ (extChartAt (𝓡 n) p).source := mem_extChartAt_source p
  have hx₀t : extChartAt (𝓡 n) p p ∈ (extChartAt (𝓡 n) p).target := mem_extChartAt_target p
  have hsrc : ∀ᶠ r in 𝓝 s, γ r ∈ (extChartAt (𝓡 n) p).source :=
    hγ.continuousAt.eventually ((isOpen_extChartAt_source p).mem_nhds hp)
  have hev : (fun r => inner ℝ (U r) (W r)) =ᶠ[𝓝 s]
      fun r => ∑ i, ∑ j, metricInChart p (extChartAt (𝓡 n) p (γ r)) i j *
        coords p (γ r) (U r) i * coords p (γ r) (W r) j := by
    filter_upwards [hsrc] with r hr
    exact inner_eq_metricInChart p (γ r) hr (U r) (W r)
  have hc_smooth : ContDiffAt ℝ ∞ (fun r => extChartAt (𝓡 n) p (γ r)) s := by
    have h1 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (extChartAt (𝓡 n) p) p :=
      (contMDiffOn_extChartAt (I := 𝓡 n) (x := p)).contMDiffAt (chartAt_source_mem_nhds hp)
    exact contMDiffAt_iff_contDiffAt.mp (h1.comp s hγ)
  have hc_deriv : ∀ m, deriv (fun r => extChartAt (𝓡 n) p (γ r) m) s = coords p p (velocity n γ s) m := by
    intro m
    have hmd1 : MDifferentiableAt (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) p :=
      (mdifferentiableOn_extChartAt p (mem_chartAt_source_of_ext hp)).mdifferentiableAt
        (chartAt_source_mem_nhds hp)
    have hmd2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) γ s := hγ.mdifferentiableAt infty_ne_zero
    have hcomp : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (extChartAt (𝓡 n) p ∘ γ) s (1 : ℝ) =
        coords p p (velocity n γ s) := by
      unfold coords velocity; rw [mfderiv_comp s hmd1 hmd2]; rfl
    have hder : deriv (fun r => extChartAt (𝓡 n) p (γ r)) s = coords p p (velocity n γ s) := by
      rw [← hcomp, mfderiv_eq_fderiv]
      exact (hc_smooth.differentiableAt infty_ne_zero).hasFDerivAt.hasDerivAt.deriv
    rw [(hasDerivAt_model_coord (hc_smooth.differentiableAt infty_ne_zero) m).deriv, hder]
  have hU_diff : ∀ i, DifferentiableAt ℝ (fun r => coords p (γ r) (U r) i) s := by
    intro i
    obtain ⟨_, h⟩ := contMDiffAt_totalSpace.mp hU
    have hx : ContDiffAt ℝ ∞ (fun r => coords p (γ r) (U r)) s := by
      apply contMDiffAt_iff_contDiffAt.mp
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [hsrc] with r hr
      have eq : mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) (γ r) =
          tangentCoordChange (𝓡 n) (γ r) p (γ r) :=
        mfderiv_chartAt_eq_tangentCoordChange (I := 𝓡 n) (mem_chartAt_source_of_ext hr)
      simp only [coords, eq, TangentBundle.trivializationAt_apply, tangentCoordChange_def]; rfl
    exact (hasDerivAt_model_coord (hx.differentiableAt infty_ne_zero) i).differentiableAt
  have hW_diff : ∀ j, DifferentiableAt ℝ (fun r => coords p (γ r) (W r) j) s := by
    intro j
    obtain ⟨_, h⟩ := contMDiffAt_totalSpace.mp hW
    have hx : ContDiffAt ℝ ∞ (fun r => coords p (γ r) (W r)) s := by
      apply contMDiffAt_iff_contDiffAt.mp
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [hsrc] with r hr
      have eq : mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) (γ r) =
          tangentCoordChange (𝓡 n) (γ r) p (γ r) :=
        mfderiv_chartAt_eq_tangentCoordChange (I := 𝓡 n) (mem_chartAt_source_of_ext hr)
      simp only [coords, eq, TangentBundle.trivializationAt_apply, tangentCoordChange_def]; rfl
    exact (hasDerivAt_model_coord (hx.differentiableAt infty_ne_zero) j).differentiableAt
  have hgc_diff : ∀ i j, DifferentiableAt ℝ (fun r => metricInChart p (extChartAt (𝓡 n) p (γ r)) i j) s :=
    fun i j => show DifferentiableAt ℝ ((fun x => metricInChart p x i j) ∘ (fun r => extChartAt (𝓡 n) p (γ r))) s from
      (((contDiffOn_metricInChart p i j).contDiffAt
        ((isOpen_extChartAt_target p).mem_nhds hx₀t)).differentiableAt infty_ne_zero).comp s
        (hc_smooth.differentiableAt infty_ne_zero)
  have hd_sum : HasDerivAt
      (fun r => ∑ i, ∑ j, metricInChart p (extChartAt (𝓡 n) p (γ r)) i j *
        coords p (γ r) (U r) i * coords p (γ r) (W r) j)
      (∑ i, ∑ j, ((deriv (fun r => metricInChart p (extChartAt (𝓡 n) p (γ r)) i j) s * coords p p (U s) i +
          metricInChart p (extChartAt (𝓡 n) p p) i j * deriv (fun r => coords p (γ r) (U r) i) s) *
          coords p p (W s) j +
        metricInChart p (extChartAt (𝓡 n) p p) i j * coords p p (U s) i *
          deriv (fun r => coords p (γ r) (W r) j) s)) s :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      ((hgc_diff i j).hasDerivAt.mul (hU_diff i).hasDerivAt).mul (hW_diff j).hasDerivAt
  refine (hd_sum.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [inner_eq_metricInChart p p hp (covDeriv γ U s) (W s),
      inner_eq_metricInChart p p hp (U s) (covDeriv γ W s)]
  have hcu : ∀ i, coords p p (covDeriv γ U s) i =
      deriv (fun r => coords p (γ r) (U r) i) s +
        ∑ m, ∑ k, christoffel (metricInChart p) i m k (extChartAt (𝓡 n) p p) *
          coords p p (velocity n γ s) m * coords p p (U s) k := fun i => by
    unfold covDeriv; rw [ofCoords_eq_ofCoordsAt, coords_ofCoordsAt p p hp]
  have hcw : ∀ j, coords p p (covDeriv γ W s) j =
      deriv (fun r => coords p (γ r) (W r) j) s +
        ∑ m, ∑ k, christoffel (metricInChart p) j m k (extChartAt (𝓡 n) p p) *
          coords p p (velocity n γ s) m * coords p p (W s) k := fun j => by
    unfold covDeriv; rw [ofCoords_eq_ofCoordsAt, coords_ofCoordsAt p p hp]
  simp_rw [hcu, hcw]
  have hdg : ∀ i j, deriv (fun r => metricInChart p (extChartAt (𝓡 n) p (γ r)) i j) s =
      ∑ m, coords p p (velocity n γ s) m *
        ((∑ k, metricInChart p (extChartAt (𝓡 n) p p) i k *
            christoffel (metricInChart p) k m j (extChartAt (𝓡 n) p p)) +
         ∑ k, metricInChart p (extChartAt (𝓡 n) p p) j k *
            christoffel (metricInChart p) k m i (extChartAt (𝓡 n) p p)) := by
    intro i j
    rw [deriv_comp_model (((contDiffOn_metricInChart p i j).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hx₀t)).differentiableAt infty_ne_zero)
      (hc_smooth.differentiableAt infty_ne_zero)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hc_deriv m, partialDeriv_g_eq_christoffel (metricInChart_symm p) (metricInChart_det_ne_zero p hx₀t)]
  simp_rw [hdg]
  have hmatch1 :
      ∑ i, ∑ j, (∑ m, coords p p (velocity n γ s) m *
        (∑ k, metricInChart p (extChartAt (𝓡 n) p p) i k *
          christoffel (metricInChart p) k m j (extChartAt (𝓡 n) p p))) *
        coords p p (U s) i * coords p p (W s) j =
      ∑ i, ∑ j, metricInChart p (extChartAt (𝓡 n) p p) i j * coords p p (U s) i *
        (∑ m, ∑ k, christoffel (metricInChart p) j m k (extChartAt (𝓡 n) p p) *
          coords p p (velocity n γ s) m * coords p p (W s) k) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    trans ∑ m, ∑ k, ∑ j, metricInChart p (extChartAt (𝓡 n) p p) i k *
        christoffel (metricInChart p) k m j (extChartAt (𝓡 n) p p) *
        coords p p (velocity n γ s) m * coords p p (U s) i * coords p p (W s) j
    · trans ∑ j, ∑ m, ∑ k, metricInChart p (extChartAt (𝓡 n) p p) i k *
          christoffel (metricInChart p) k m j (extChartAt (𝓡 n) p p) *
          coords p p (velocity n γ s) m * coords p p (U s) i * coords p p (W s) j
      · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ =>
          Finset.sum_congr rfl fun k _ => by ring
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_comm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ =>
      Finset.sum_congr rfl fun j _ => by ring
  have hmatch2 :
      ∑ i, ∑ j, (∑ m, coords p p (velocity n γ s) m *
        (∑ k, metricInChart p (extChartAt (𝓡 n) p p) j k *
          christoffel (metricInChart p) k m i (extChartAt (𝓡 n) p p))) *
        coords p p (U s) i * coords p p (W s) j =
      ∑ i, ∑ j, metricInChart p (extChartAt (𝓡 n) p p) i j *
        (∑ m, ∑ k, christoffel (metricInChart p) i m k (extChartAt (𝓡 n) p p) *
          coords p p (velocity n γ s) m * coords p p (U s) k) * coords p p (W s) j := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    trans ∑ j, ∑ k, ∑ m, ∑ i, metricInChart p (extChartAt (𝓡 n) p p) k j *
        christoffel (metricInChart p) k m i (extChartAt (𝓡 n) p p) *
        coords p p (velocity n γ s) m * coords p p (U s) i * coords p p (W s) j
    · refine Finset.sum_congr rfl fun j _ => ?_
      trans ∑ i, ∑ m, ∑ k, metricInChart p (extChartAt (𝓡 n) p p) k j *
          christoffel (metricInChart p) k m i (extChartAt (𝓡 n) p p) *
          coords p p (velocity n γ s) m * coords p p (U s) i * coords p p (W s) j
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ =>
          Finset.sum_congr rfl fun k _ => by rw [metricInChart_symm p _ j k]; ring
      rw [Finset.sum_comm]
      trans ∑ m, ∑ k, ∑ i, metricInChart p (extChartAt (𝓡 n) p p) k j *
          christoffel (metricInChart p) k m i (extChartAt (𝓡 n) p p) *
          coords p p (velocity n γ s) m * coords p p (U s) i * coords p p (W s) j
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      exact Finset.sum_comm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => by ring
  simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
  simp_rw [add_mul, Finset.sum_add_distrib]
  linarith [hmatch1, hmatch2]

end ManifoldBridge



-- ============================================================================
-- Section 1: Matrix determinant/adjugate smoothness and continuity
-- ============================================================================

private lemma contDiffOn_matrix_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {A : E → Matrix (Fin n) (Fin n) ℝ} {s : Set E}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) s) :
    ContDiffOn ℝ ∞ (fun x => (A x).det) s := by
  have h : (fun x => (A x).det) =
      fun x => ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, A x (σ i) i := by
    funext x
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [h]
  refine ContDiffOn.sum fun σ _ => ContDiffOn.mul contDiffOn_const ?_
  have hprod : ∀ t : Finset (Fin n), ContDiffOn ℝ ∞ (fun x => ∏ i ∈ t, A x (σ i) i) s := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using contDiffOn_const
    | insert a t ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hA (σ a) a).mul ih
  exact hprod Finset.univ

private lemma contDiffOn_matrix_adjugate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {A : E → Matrix (Fin n) (Fin n) ℝ} {s : Set E}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) s) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun x => (A x).adjugate i j) s := by
  have h : (fun x => (A x).adjugate i j) =
      fun x => (Matrix.updateRow (A x) j (Pi.single i 1)).det := by
    funext x
    exact Matrix.adjugate_apply (A x) i j
  rw [h]
  refine contDiffOn_matrix_det fun r c => ?_
  by_cases hrc : r = j
  · subst hrc
    simp only [Matrix.updateRow_self]
    exact contDiffOn_const
  · simp only [Matrix.updateRow_ne hrc]
    exact hA r c

private lemma contDiffOn_matrix_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {A : E → Matrix (Fin n) (Fin n) ℝ} {s : Set E}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) s)
    (hdet : ∀ x ∈ s, (A x).det ≠ 0) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun x => (A x)⁻¹ i j) s := by
  have h : (fun x => (A x)⁻¹ i j) =
      fun x => ((A x).det)⁻¹ * (A x).adjugate i j := by
    funext x
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [h]
  exact ((contDiffOn_matrix_det hA).inv hdet).mul (contDiffOn_matrix_adjugate hA i j)

private lemma tendsto_matrix_det {α : Type*} {l : Filter α} {n : ℕ}
    {A : α → Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, Tendsto (fun x => A x i j) l (𝓝 (B i j))) :
    Tendsto (fun x => (A x).det) l (𝓝 B.det) := by
  have h : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      M.det = ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, M (σ i) i := fun M => by
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => by rw [Units.smul_def, zsmul_eq_mul]
  simp_rw [h]
  exact tendsto_finsetSum _ fun σ _ =>
    tendsto_const_nhds.mul (tendsto_finsetProd _ fun i _ => hA (σ i) i)

private lemma tendsto_matrix_inv {α : Type*} {l : Filter α} {n : ℕ}
    {A : α → Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, Tendsto (fun x => A x i j) l (𝓝 (B i j)))
    (hdet : B.det ≠ 0) (i j : Fin n) :
    Tendsto (fun x => (A x)⁻¹ i j) l (𝓝 (B⁻¹ i j)) := by
  have h : ∀ M : Matrix (Fin n) (Fin n) ℝ, M⁻¹ i j = (M.det)⁻¹ * M.adjugate i j := fun M => by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  simp_rw [h]
  refine ((tendsto_matrix_det hA).inv₀ hdet).mul ?_
  have hadj : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      M.adjugate i j = (Matrix.updateRow M j (Pi.single i 1)).det := fun M =>
    Matrix.adjugate_apply M i j
  simp_rw [hadj]
  refine tendsto_matrix_det fun r c => ?_
  by_cases hrc : r = j
  · subst hrc; simp only [Matrix.updateRow_self]; exact tendsto_const_nhds
  · simp only [Matrix.updateRow_ne hrc]; exact hA r c

-- ============================================================================
-- Section 2: Global C^∞ linear ODE solver on a closed interval
-- ============================================================================

private lemma linear_ode_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : ℝ → E →L[ℝ] E} {a b s₀ : ℝ} {K : ℝ≥0}
    (hs₀ : s₀ ∈ Icc a b)
    (hA_cont : ContinuousOn A (Icc a b))
    (hA_bound : ∀ t ∈ Icc a b, ‖A t‖ ≤ (K : ℝ))
    (hstep : max (b - s₀) (s₀ - a) ≤ 1 / (2 * ((K : ℝ) + 1)))
    (y₀ : E) :
    ∃ α : ℝ → E, α s₀ = y₀ ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt α (A t (α t)) (Icc a b) t := by
  let rad : ℝ≥0 := ‖y₀‖₊ + 1
  let L : ℝ≥0 := K * (2 * ‖y₀‖₊ + 1)
  have hPL : IsPicardLindelof (fun t x => A t x) ⟨s₀, hs₀⟩ y₀ rad 0 L K := by
    refine
      { lipschitzOnWith := fun t ht => ?_
        continuousOn := fun x _ => (hA_cont.clm_apply continuousOn_const)
        norm_le := fun t ht x hx => ?_
        mul_max_le := ?_ }
    · refine LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact (ContinuousLinearMap.le_opNorm (A t) (x - y)).trans
        (mul_le_mul_of_nonneg_right (hA_bound t ht) (norm_nonneg _))
    · have hxn : ‖x‖ ≤ 2 * ‖y₀‖ + 1 := by
        have h1 : ‖x - y₀‖ ≤ ‖y₀‖ + 1 := by
          simpa [Metric.mem_closedBall, dist_eq_norm, rad] using hx
        have h2 : ‖x‖ ≤ ‖x - y₀‖ + ‖y₀‖ := by
          simpa [sub_add_cancel] using norm_add_le (x - y₀) y₀
        linarith
      calc ‖A t x‖ ≤ ‖A t‖ * ‖x‖ := ContinuousLinearMap.le_opNorm (A t) x
        _ ≤ (K : ℝ) * (2 * ‖y₀‖ + 1) :=
            mul_le_mul (hA_bound t ht) hxn (norm_nonneg x) K.coe_nonneg
        _ = (L : ℝ) := by simp [L]
    · rw [NNReal.coe_zero, sub_zero]
      have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
      have h1 : (L : ℝ) * max (b - s₀) (s₀ - a) ≤ (L : ℝ) * (1 / (2 * ((K : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hstep L.coe_nonneg
      have h2 : (L : ℝ) * (1 / (2 * ((K : ℝ) + 1))) ≤ (rad : ℝ) := by
        dsimp only [L, rad]
        push_cast
        rw [mul_one_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ((K : ℝ) + 1))]
        nlinarith [K.coe_nonneg, norm_nonneg y₀]
      exact h1.trans h2
  exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

private lemma glue_hasDerivWithinAt_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → E →L[ℝ] E} {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b)
    {α₁ α₂ : ℝ → E}
    (h1 : ∀ t ∈ Icc a m, HasDerivWithinAt α₁ (A t (α₁ t)) (Icc a m) t)
    (h2 : ∀ t ∈ Icc m b, HasDerivWithinAt α₂ (A t (α₂ t)) (Icc m b) t)
    (hm : α₁ m = α₂ m) :
    let α := fun t => if t ≤ m then α₁ t else α₂ t
    (∀ t ∈ Icc a m, α t = α₁ t) ∧
    (∀ t ∈ Icc m b, α t = α₂ t) ∧
    (∀ t ∈ Icc a b, HasDerivWithinAt α (A t (α t)) (Icc a b) t) := by
  intro α
  have heq1 : ∀ t ∈ Icc a m, α t = α₁ t := fun t ht => if_pos ht.2
  have heq2 : ∀ t ∈ Icc m b, α t = α₂ t := fun t ht => by
    dsimp only [α]
    split_ifs with h
    · have htm : t = m := le_antisymm h ht.1
      rw [htm, hm]
    · rfl
  refine ⟨heq1, heq2, fun t ht => ?_⟩
  have hunion : Icc a m ∪ Icc m b = Icc a b := Set.Icc_union_Icc_eq_Icc ham hmb
  rcases lt_trichotomy t m with hlt | htm | hgt
  · have hleft := (h1 t ⟨ht.1, hlt.le⟩).congr heq1 (heq1 t ⟨ht.1, hlt.le⟩)
    rw [← heq1 t ⟨ht.1, hlt.le⟩] at hleft
    rw [← hunion]
    have hnhd : Icc a m ∈ 𝓝[Icc a m ∪ Icc m b] t := by
      rw [mem_nhdsWithin]
      refine ⟨Iio m, isOpen_Iio, hlt, ?_⟩
      rintro x ⟨hx_lt, hx_u⟩
      rcases hx_u with hx1 | hx2
      · exact hx1
      · exact absurd hx_lt (not_lt.mpr hx2.1)
    exact hleft.mono_of_mem_nhdsWithin hnhd
  · rw [htm]
    have hleft := (h1 m ⟨ham, le_rfl⟩).congr heq1 (heq1 m ⟨ham, le_rfl⟩)
    have hright := (h2 m ⟨le_rfl, hmb⟩).congr heq2 (heq2 m ⟨le_rfl, hmb⟩)
    rw [← heq1 m ⟨ham, le_rfl⟩] at hleft
    rw [← heq2 m ⟨le_rfl, hmb⟩] at hright
    rw [← hunion]
    exact hleft.union hright
  · have hright := (h2 t ⟨hgt.le, ht.2⟩).congr heq2 (heq2 t ⟨hgt.le, ht.2⟩)
    rw [← heq2 t ⟨hgt.le, ht.2⟩] at hright
    rw [← hunion]
    have hnhd : Icc m b ∈ 𝓝[Icc a m ∪ Icc m b] t := by
      rw [mem_nhdsWithin]
      refine ⟨Ioi m, isOpen_Ioi, hgt, ?_⟩
      rintro x ⟨hx_gt, hx_u⟩
      rcases hx_u with hx1 | hx2
      · exact absurd hx_gt (not_lt.mpr hx1.2)
      · exact hx2
    exact hright.mono_of_mem_nhdsWithin hnhd

private lemma linear_ode_march_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : ℝ → E →L[ℝ] E} {a b : ℝ} {K : ℝ≥0}
    (hab : a ≤ b)
    (hA_cont : ContinuousOn A (Icc a b))
    (hA_bound : ∀ t ∈ Icc a b, ‖A t‖ ≤ (K : ℝ))
    (y₀ : E) :
    ∃ α : ℝ → E, α a = y₀ ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt α (A t (α t)) (Icc a b) t := by
  let δ : ℝ := 1 / (2 * ((K : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  have hstep_len : ∀ k : ℕ, (b - a) / (max N 1 : ℕ) ≤ δ := by
    intro _
    have hM : (0 : ℝ) < (max N 1 : ℕ) := by exact_mod_cast (show 0 < max N 1 by omega)
    rw [div_le_iff₀ hM]
    have h1 : (b - a) / δ < (max N 1 : ℕ) :=
      hN.trans_le (by exact_mod_cast le_max_left N 1)
    have h2 := (div_lt_iff₀ hδ).mp h1
    linarith
  let M : ℕ := max N 1
  have hM_pos : 0 < M := by dsimp [M]; omega
  let step : ℝ := (b - a) / (M : ℝ)
  have hstep_nn : 0 ≤ step := div_nonneg (sub_nonneg.mpr hab) (by positivity)
  have hstep_le : step ≤ δ := hstep_len 0
  let grid : ℕ → ℝ := fun k => a + (k : ℝ) * step
  have hgrid_le : ∀ k ≤ M, grid k ≤ b := fun k hk => by
    dsimp [grid, step]
    have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast hM_pos.ne'
    have hk_le : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk
    have : (k : ℝ) * ((b - a) / (M : ℝ)) ≤ (M : ℝ) * ((b - a) / (M : ℝ)) :=
      mul_le_mul_of_nonneg_right hk_le (div_nonneg (sub_nonneg.mpr hab) (by positivity))
    rw [mul_div_cancel₀ _ hM0] at this
    linarith
  have hgrid_M : grid M = b := by
    dsimp [grid, step]
    have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast hM_pos.ne'
    rw [mul_div_cancel₀ _ hM0]; ring
  have hclaim : ∀ k ≤ M, ∃ α : ℝ → E, α a = y₀ ∧
      ∀ t ∈ Icc a (grid k), HasDerivWithinAt α (A t (α t)) (Icc a (grid k)) t := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => y₀, rfl, fun t ht => ?_⟩
      have h0 : grid 0 = a := by simp [grid]
      rw [h0, Icc_self] at ht ⊢
      rw [mem_singleton_iff.mp ht]
      rw [hasDerivWithinAt_iff_tendsto_slope]
      simp
    | succ k ih =>
      intro hkM
      obtain ⟨α₁, hα₁_init, hα₁_deriv⟩ := ih (Nat.le_of_succ_le hkM)
      have hgk_ge : a ≤ grid k := by dsimp [grid]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hgk_step : grid k ≤ grid (k + 1) := by
        dsimp [grid]; push_cast; linarith
      have hsub : Icc (grid k) (grid (k + 1)) ⊆ Icc a b :=
        Icc_subset_Icc hgk_ge (hgrid_le (k + 1) hkM)
      have hmax : max (grid (k + 1) - grid k) (grid k - grid k) ≤ δ := by
        rw [sub_self, max_eq_left (sub_nonneg.mpr hgk_step)]
        have : grid (k + 1) - grid k = step := by dsimp [grid]; push_cast; ring
        rw [this]; exact hstep_le
      obtain ⟨α₂, hα₂_init, hα₂_deriv⟩ := linear_ode_step
        (a := grid k) (b := grid (k + 1)) (s₀ := grid k) ⟨le_rfl, hgk_step⟩
        (hA_cont.mono hsub) (fun t ht => hA_bound t (hsub ht)) hmax (α₁ (grid k))
      obtain ⟨heq1, _, hglued⟩ := glue_hasDerivWithinAt_Icc hgk_ge hgk_step hα₁_deriv hα₂_deriv hα₂_init.symm
      exact ⟨fun t => if t ≤ grid k then α₁ t else α₂ t,
        by rw [heq1 a ⟨le_rfl, hgk_ge⟩, hα₁_init], hglued⟩
  obtain ⟨α, hinit, hderiv⟩ := hclaim M le_rfl
  rw [hgrid_M] at hderiv
  exact ⟨α, hinit, hderiv⟩

private lemma linear_ode_exists_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : ℝ → E →L[ℝ] E} {t₁ t₂ t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc t₁ t₂)
    (hA : ContDiffOn ℝ ∞ A (Icc t₁ t₂))
    (x₀ : E) :
    ∃ α : ℝ → E, α t₀ = x₀ ∧
      ContDiffOn ℝ ∞ α (Icc t₁ t₂) ∧
      ∀ t ∈ Icc t₁ t₂, HasDerivWithinAt α (A t (α t)) (Icc t₁ t₂) t := by
  have hA_cont : ContinuousOn A (Icc t₁ t₂) := hA.continuousOn
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hA_cont
  let K : ℝ≥0 := Real.toNNReal (max B 0)
  have hA_bound : ∀ t ∈ Icc t₁ t₂, ‖A t‖ ≤ (K : ℝ) := fun t ht => by
    calc ‖A t‖ ≤ B := hB t ht
      _ ≤ max B 0 := le_max_left _ _
      _ = (K : ℝ) := (Real.coe_toNNReal _ (le_max_right _ _)).symm
  -- Solve forward on [t₀, t₂]
  have hsubR : Icc t₀ t₂ ⊆ Icc t₁ t₂ := Icc_subset_Icc_left ht₀.1
  obtain ⟨αR, hαR0, hαR_deriv⟩ := linear_ode_march_right ht₀.2 (hA_cont.mono hsubR)
    (fun t ht => hA_bound t (hsubR ht)) x₀
  -- Solve backward on [t₁, t₀] via time reversal s ↦ t₀ - s on [0, t₀ - t₁]
  let A_rev : ℝ → E →L[ℝ] E := fun s => -A (t₀ - s)
  have hrev_maps : MapsTo (fun s => t₀ - s) (Icc 0 (t₀ - t₁)) (Icc t₁ t₂) := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1, ht₀.2]⟩
  have hA_rev_cont : ContinuousOn A_rev (Icc 0 (t₀ - t₁)) :=
    (hA_cont.comp (continuous_const.sub continuous_id).continuousOn hrev_maps).neg
  have hA_rev_bound : ∀ s ∈ Icc 0 (t₀ - t₁), ‖A_rev s‖ ≤ (K : ℝ) := fun s hs => by
    dsimp [A_rev]; rw [norm_neg]; exact hA_bound _ (hrev_maps hs)
  obtain ⟨β, hβ0, hβ_deriv⟩ := linear_ode_march_right (sub_nonneg.mpr ht₀.1)
    hA_rev_cont hA_rev_bound x₀
  let αL : ℝ → E := fun t => β (t₀ - t)
  have hαL0 : αL t₀ = x₀ := by dsimp [αL]; rw [sub_self, hβ0]
  have hαL_deriv : ∀ t ∈ Icc t₁ t₀, HasDerivWithinAt αL (A t (αL t)) (Icc t₁ t₀) t := by
    intro t ht
    have hmap : MapsTo (fun r => t₀ - r) (Icc t₁ t₀) (Icc 0 (t₀ - t₁)) := fun r hr =>
      ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have h1 := hβ_deriv (t₀ - t) (hmap ht)
    have h2 : HasDerivWithinAt (fun r => t₀ - r) (-1) (Icc t₁ t₀) t :=
      ((hasDerivAt_const t t₀).sub (hasDerivAt_id t)).hasDerivWithinAt.congr_deriv (by ring)
    have hcomp := h1.scomp t h2 hmap
    dsimp only [A_rev] at hcomp
    rw [sub_sub_cancel, FunLike.coe_neg, Pi.neg_apply, neg_smul, one_smul, neg_neg] at hcomp
    exact hcomp
  obtain ⟨heq1, _, hglued⟩ := glue_hasDerivWithinAt_Icc ht₀.1 ht₀.2 hαL_deriv hαR_deriv (hαL0.trans hαR0.symm)
  let α := fun t => if t ≤ t₀ then αL t else αR t
  have hα0 : α t₀ = x₀ := by simp [α, hαL0]
  have hsmooth : ContDiffOn ℝ ∞ α (Icc t₁ t₂) := by
    have hf : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry fun t (x : E) => A t x) (Icc t₁ t₂ ×ˢ Set.univ) := by
      have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × E => A p.1) (Icc t₁ t₂ ×ˢ Set.univ) :=
        hA.comp contDiffOn_fst (fun p hp => hp.1)
      have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × E => p.2) (Icc t₁ t₂ ×ˢ Set.univ) := contDiffOn_snd
      exact h1.clm_apply h2
    exact ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt hf hglued (fun _ _ => Set.mem_univ _)
  exact ⟨α, hα0, hsmooth, hglued⟩

-- ============================================================================
-- Section 3: Matrix Jacobi ODE & Completing-the-Square Index Inequality
-- ============================================================================

private lemma matrix_index_inequality {n : ℕ} {L : ℝ} (hL : 0 < L)
    (K : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hK_smooth : ∀ a b, ContDiffOn ℝ ∞ (fun s => K s a b) (Ioo (-1) (L + 1)))
    (hK_symm : ∀ s ∈ Ioo (-1) (L + 1), ∀ a b, K s a b = K s b a)
    (y : ℝ → (Fin n → ℝ))
    (hy_smooth : ∀ a, ContDiffOn ℝ ∞ (fun s => y s a) (Ioo (-1) (L + 1)))
    (hy0 : ∀ a, y 0 a = 0)
    (hyL : ∀ a, y L a = 0)
    (hno_conj : ∀ t ∈ Ioc 0 L, ∀ j : ℝ → (Fin n → ℝ),
      (∀ a, ContDiffOn ℝ ∞ (fun s => j s a) (Ioo (-1 / 2) (L + 1 / 2))) →
      (∀ s ∈ Ioo (-1 / 2) (L + 1 / 2), ∀ a,
        deriv (deriv (fun r => j r a)) s + ∑ b, K s a b * j s b = 0) →
      (∀ a, j 0 a = 0) → (∀ a, j t a = 0) → ∀ s ∈ Icc 0 t, ∀ a, j s a = 0) :
    0 ≤ ∫ s in (0 : ℝ)..L,
      (∑ a : Fin n, (deriv (fun r => y r a) s) ^ 2) -
        ∑ a : Fin n, ∑ b : Fin n, K s a b * y s a * y s b := by
  let U := Ioo (-1 / 2 : ℝ) (L + 1 / 2)
  let Icl := Icc (-1 / 2 : ℝ) (L + 1 / 2)
  have hIcl_sub : Icl ⊆ Ioo (-1 : ℝ) (L + 1) := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hU_sub : U ⊆ Icl := Ioo_subset_Icc_self
  have h0_Icl : (0 : ℝ) ∈ Icl := ⟨by linarith, by linarith⟩
  -- Build the linear operator for the first-order Jacobi system (u, v)' = (v, -K u)
  let E := (Fin n → ℝ) × (Fin n → ℝ)
  let op : ℝ → E →L[ℝ] E := fun s =>
    LinearMap.toContinuousLinearMap
      { toFun := fun p => (p.2, fun a => -(∑ b, K s a b * p.1 b))
        map_add' := fun p q => by
          ext a
          · rfl
          · change -(∑ b, K s a b * (p.1 b + q.1 b)) =
              (-(∑ b, K s a b * p.1 b)) + (-(∑ b, K s a b * q.1 b))
            simp only [mul_add, Finset.sum_add_distrib]; ring
        map_smul' := fun c p => by
          ext a
          · rfl
          · change -(∑ b, K s a b * (c * p.1 b)) = c * (-(∑ b, K s a b * p.1 b))
            simp only [mul_left_comm, ← Finset.mul_sum]; ring }
  have hop_smooth : ContDiffOn ℝ ∞ op Icl := by
    let shiftOp : ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun p => (p.2, 0)
          map_add' := fun p q => by ext k <;> simp
          map_smul' := fun c p => by ext k <;> simp }
    let entryOp : Fin n → Fin n → ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)) := fun a b =>
      LinearMap.toContinuousLinearMap
        { toFun := fun p => (0, Pi.single a (p.1 b))
          map_add' := fun p q => by
            ext k
            · simp
            · simp [Pi.single_apply]; split_ifs <;> ring
          map_smul' := fun c p => by
            ext k
            · simp
            · simp [Pi.single_apply] }
    have hop_eq : op = fun s => shiftOp + ∑ a : Fin n, ∑ b : Fin n, (-K s a b) • entryOp a b := by
      funext s
      apply ContinuousLinearMap.ext
      intro p
      change (op s p : (Fin n → ℝ) × (Fin n → ℝ)) =
        ((shiftOp + ∑ a : Fin n, ∑ b : Fin n, (-K s a b) • entryOp a b) p : (Fin n → ℝ) × (Fin n → ℝ))
      ext k
      · simp [op, shiftOp, entryOp, Prod.fst_sum]
      · simp [op, shiftOp, entryOp, Prod.snd_sum, Pi.single_apply, Finset.sum_neg_distrib]
    rw [hop_eq]
    exact contDiffOn_const.add
      (ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
        ((hK_smooth a b).mono hIcl_sub).neg.smul contDiffOn_const)
  -- Solve for each fundamental column b : Fin n
  have hcol : ∀ b : Fin n, ∃ α : ℝ → E,
      α 0 = (0, Pi.single b 1) ∧ ContDiffOn ℝ ∞ α Icl ∧
      ∀ t ∈ Icl, HasDerivWithinAt α (op t (α t)) Icl t := fun b =>
    linear_ode_exists_smooth h0_Icl hop_smooth (0, Pi.single b 1)
  choose α hα0 hα_smooth hα_deriv using hcol
  -- Extract fundamental Jacobi matrix M(s) and its derivative M'(s)
  let M : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s a b => (α b s).1 a
  let M' : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s a b => (α b s).2 a
  have hM0 : M 0 = 0 := by
    ext a b; dsimp [M]; rw [hα0 b]; rfl
  have hM'0 : M' 0 = 1 := by
    ext a b; dsimp [M']; rw [hα0 b]; simp [Matrix.one_apply, Pi.single_apply]
  have hM_smooth : ∀ a b, ContDiffOn ℝ ∞ (fun s => M s a b) U := fun a b =>
    ((contDiffOn_pi.mp (contDiff_fst.comp_contDiffOn (hα_smooth b))) a).mono hU_sub
  have hM'_smooth : ∀ a b, ContDiffOn ℝ ∞ (fun s => M' s a b) U := fun a b =>
    ((contDiffOn_pi.mp (contDiff_snd.comp_contDiffOn (hα_smooth b))) a).mono hU_sub
  have hM_deriv : ∀ s ∈ U, ∀ a b, HasDerivAt (fun r => M r a b) (M' s a b) s := by
    intro s hs a b
    have hd : HasDerivAt (α b) (op s (α b s)) s :=
      (hα_deriv b s (hU_sub hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have h1 := ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)).hasFDerivAt.comp_hasDerivAt s hd)
    have h2 := ((ContinuousLinearMap.proj (R := ℝ) a).hasFDerivAt.comp_hasDerivAt s h1)
    exact h2
  have hM'_deriv : ∀ s ∈ U, ∀ a b,
      HasDerivAt (fun r => M' r a b) (-(∑ c, K s a c * M s c b)) s := by
    intro s hs a b
    have hd : HasDerivAt (α b) (op s (α b s)) s :=
      (hα_deriv b s (hU_sub hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have h1 := ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)).hasFDerivAt.comp_hasDerivAt s hd)
    have h2 := ((ContinuousLinearMap.proj (R := ℝ) a).hasFDerivAt.comp_hasDerivAt s h1)
    exact h2
  -- Step 1: M(t) is invertible for every t ∈ (0, L]
  have hM_det_ne : ∀ t ∈ Ioc 0 L, (M t).det ≠ 0 := by
    intro t ht hdet0
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    let j : ℝ → (Fin n → ℝ) := fun s a => ∑ b, M s a b * v b
    have hj_smooth : ∀ a, ContDiffOn ℝ ∞ (fun s => j s a) U := fun a =>
      ContDiffOn.sum fun b _ => (hM_smooth a b).mul contDiffOn_const
    have hj_d1 : ∀ s ∈ U, ∀ a, HasDerivAt (fun r => j r a) (∑ b, M' s a b * v b) s := by
      intro s hs a
      exact HasDerivAt.fun_sum fun b _ => (hM_deriv s hs a b).mul_const (v b)
    have hj_d2 : ∀ s ∈ U, ∀ a,
        deriv (deriv (fun r => j r a)) s + ∑ c, K s a c * j s c = 0 := by
      intro s hs a
      have hcongr : deriv (fun r => j r a) =ᶠ[𝓝 s] (fun r => ∑ b, M' r a b * v b) := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
        exact (hj_d1 r hr a).deriv
      have hd2 : HasDerivAt (fun r => ∑ b, M' r a b * v b)
          (∑ b, (-(∑ c, K s a c * M s c b)) * v b) s :=
        HasDerivAt.fun_sum fun b _ => (hM'_deriv s hs a b).mul_const (v b)
      rw [hcongr.deriv_eq, hd2.deriv]
      have hswap : ∑ b, (-(∑ c, K s a c * M s c b)) * v b = -(∑ c, K s a c * j s c) := by
        simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
        rw [Finset.sum_comm]
        congr 1; refine Finset.sum_congr rfl fun c _ => ?_
        dsimp [j]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      rw [hswap]; ring
    have hj0 : ∀ a, j 0 a = 0 := fun a => by
      dsimp [j]; simp [hM0]
    have hjt : ∀ a, j t a = 0 := fun a => by
      have := congrFun hv_ker a
      simpa [j, Matrix.mulVec, dotProduct] using this
    have hj_zero := hno_conj t ht j hj_smooth hj_d2 hj0 hjt
    -- Contradict hv_ne by taking right derivative of j at 0
    have h0U : (0 : ℝ) ∈ U := ⟨by linarith, by linarith⟩
    have hv_zero : v = 0 := by
      ext a
      have hda := (hj_d1 0 h0U a).hasDerivWithinAt (s := Icc 0 t)
      have hconst : HasDerivWithinAt (fun r => j r a) 0 (Icc 0 t) 0 :=
        (hasDerivWithinAt_const 0 (Icc 0 t) (0 : ℝ)).congr (fun s hs => hj_zero s hs a) (hj0 a)
      have huniq_pt := uniqueDiffOn_Icc ht.1 0 ⟨le_rfl, ht.1.le⟩
      have hunique : ∑ b, M' 0 a b * v b = 0 :=
        (hda.derivWithin huniq_pt).symm.trans (hconst.derivWithin huniq_pt)
      have hval : ∑ b, M' 0 a b * v b = v a := by
        simp [hM'0, Matrix.one_apply]
      rw [hval] at hunique
      exact hunique
    exact hv_ne hv_zero
  -- Step 2: Wronskian symmetry M(s)^T * M'(s) = M'(s)^T * M(s) on U
  have hwronsk : ∀ s ∈ U, ∀ b c, ∑ a, M s a b * M' s a c = ∑ a, M' s a b * M s a c := by
    intro s hs b c
    let W : ℝ → ℝ := fun r => (∑ a, M r a b * M' r a c) - ∑ a, M' r a b * M r a c
    have hW0 : W 0 = 0 := by simp [W, hM0]
    have hWd : ∀ r ∈ U, HasDerivAt W 0 r := by
      intro r hr
      have h1 : HasDerivAt (fun r => ∑ a, M r a b * M' r a c)
          (∑ a, (M' r a b * M' r a c + M r a b * (-(∑ k, K r a k * M r k c)))) r :=
        HasDerivAt.fun_sum fun a _ => (hM_deriv r hr a b).mul (hM'_deriv r hr a c)
      have h2 : HasDerivAt (fun r => ∑ a, M' r a b * M r a c)
          (∑ a, ((-(∑ k, K r a k * M r k b)) * M r a c + M' r a b * M' r a c)) r :=
        HasDerivAt.fun_sum fun a _ => (hM'_deriv r hr a b).mul (hM_deriv r hr a c)
      refine (h1.sub h2).congr_deriv ?_
      have hsym : ∑ a, M r a b * (∑ k, K r a k * M r k c) =
          ∑ a, (∑ k, K r a k * M r k b) * M r a c := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
        rw [hK_symm r (hIcl_sub (hU_sub hr)) k a]; ring
      simp only [Finset.sum_add_distrib, mul_neg, neg_mul, Finset.sum_neg_distrib]
      linarith
    have hW_zero : W s = 0 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
        (fun r hr => hWd r (by
          rw [mem_uIcc] at hr
          rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [hs.1, hs.2]))
        intervalIntegrable_const
      simp only [intervalIntegral.integral_zero, hW0, sub_zero] at hftc
      exact hftc.symm
    linarith [hW_zero]
  -- Step 3: For every ε ∈ (0, L), prove ∫_ε^L (...) ≥ - ⟨M'(ε) f(ε), y(ε)⟩
  let f : ℝ → (Fin n → ℝ) := fun s => (M s)⁻¹.mulVec (y s)
  let Q : ℝ → ℝ := fun s =>
    (∑ a : Fin n, (deriv (fun r => y r a) s) ^ 2) -
      ∑ a : Fin n, ∑ b : Fin n, K s a b * y s a * y s b
  have hQ_cont : ContinuousOn Q (Icc 0 L) := by
    have hsub0 : Icc (0 : ℝ) L ⊆ U := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hsub1 : Icc (0 : ℝ) L ⊆ Ioo (-1 : ℝ) (L + 1) := hsub0.trans (hU_sub.trans hIcl_sub)
    refine ContinuousOn.sub ?_ ?_
    · refine continuousOn_finsetSum _ fun a _ => ContinuousOn.pow ?_ 2
      have hd_cont : ContinuousOn (deriv (fun r => y r a)) (Ioo (-1) (L + 1)) :=
        ((hy_smooth a).deriv_of_isOpen isOpen_Ioo (m := 0) (by simp)).continuousOn
      exact hd_cont.mono hsub1
    · refine continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ => ?_
      exact (((hK_smooth a b).continuousOn.mono hsub1).mul ((hy_smooth a).continuousOn.mono hsub1)).mul
        ((hy_smooth b).continuousOn.mono hsub1)
  have hε_bound : ∀ ε ∈ Ioo 0 L,
      -(∑ a, (M' ε).mulVec (f ε) a * y ε a) ≤ ∫ s in ε..L, Q s := by
    intro ε hε
    -- On [ε, L], M(s) is invertible everywhere, so f is smooth and M f = y
    have hsub_ε : Icc ε L ⊆ Ioc 0 L := fun s hs => ⟨lt_of_lt_of_le hε.1 hs.1, hs.2⟩
    have hsub_U : Icc ε L ⊆ U := fun s hs => ⟨by linarith [hε.1, hs.1], by linarith [hs.2]⟩
    have hdet_open : ∀ s ∈ Icc ε L, ∀ᶠ r in 𝓝 s, (M r).det ≠ 0 := by
      intro s hs
      have hcont : ContinuousAt (fun r => (M r).det) s :=
        tendsto_matrix_det fun a b =>
          (hM_smooth a b).continuousOn.continuousAt (isOpen_Ioo.mem_nhds (hsub_U hs))
      exact hcont.eventually_ne (hM_det_ne s (hsub_ε hs))
    have hf_diff : ∀ s ∈ Icc ε L, ∀ b, DifferentiableAt ℝ (fun r => f r b) s := by
      intro s hs b
      have hinv_diff : ∀ c, DifferentiableAt ℝ (fun r => (M r)⁻¹ b c) s := by
        intro c
        have hopen_mem : {r ∈ U | (M r).det ≠ 0} ∈ 𝓝 s :=
          Filter.inter_mem (isOpen_Ioo.mem_nhds (hsub_U hs)) (hdet_open s hs)
        have hcd := contDiffOn_matrix_inv (s := {r ∈ U | (M r).det ≠ 0})
          (fun a c => (hM_smooth a c).mono (fun _ h => h.1)) (fun _ h => h.2) b c
        exact (hcd.contDiffAt hopen_mem).differentiableAt (by simp)
      have hy_diff : ∀ c, DifferentiableAt ℝ (fun r => y r c) s := fun c =>
        ((hy_smooth c).contDiffAt (isOpen_Ioo.mem_nhds (hIcl_sub (hU_sub (hsub_U hs))))).differentiableAt (by simp)
      have heq : (fun r => f r b) = fun r => ∑ c, (M r)⁻¹ b c * y r c := rfl
      rw [heq]
      exact DifferentiableAt.fun_sum fun c _ => (hinv_diff c).mul (hy_diff c)
    have hMf_eq : ∀ s ∈ Icc ε L, ∀ᶠ r in 𝓝 s, ∀ a, ∑ b, M r a b * f r b = y r a := by
      intro s hs
      filter_upwards [hdet_open s hs] with r hr a
      have hmul := Matrix.mul_nonsing_inv (M r) (isUnit_iff_ne_zero.mpr hr)
      have hvec : (M r).mulVec (f r) = y r := by
        dsimp only [f]; rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
      exact congrFun hvec a
    let f' : ℝ → (Fin n → ℝ) := fun s b => deriv (fun r => f r b) s
    let P : ℝ → ℝ := fun s => ∑ a, (∑ b, M' s a b * f s b) * (∑ c, M s a c * f s c)
    have hP_deriv : ∀ s ∈ Icc ε L,
        HasDerivAt P (Q s - ∑ a, (∑ b, M s a b * f' s b) ^ 2) s := by
      intro s hs
      have hsU : s ∈ U := hsub_U hs
      have hsI : s ∈ Ioo (-1 : ℝ) (L + 1) := hIcl_sub (hU_sub hsU)
      have hMy : ∀ a, ∑ b, M s a b * f s b = y s a := (hMf_eq s hs).self_of_nhds
      -- Differentiate y_a(r) = ∑ b, M r a b * f r b
      have hy'_eq : ∀ a, deriv (fun r => y r a) s =
          (∑ b, M' s a b * f s b) + ∑ b, M s a b * f' s b := by
        intro a
        have h1 : HasDerivAt (fun r => ∑ b, M r a b * f r b)
            (∑ b, (M' s a b * f s b + M s a b * f' s b)) s :=
          HasDerivAt.fun_sum fun b _ => (hM_deriv s hsU a b).mul (hf_diff s hs b).hasDerivAt
        have hcongr : (fun r => y r a) =ᶠ[𝓝 s] (fun r => ∑ b, M r a b * f r b) := by
          filter_upwards [hMf_eq s hs] with r hr; exact (hr a).symm
        rw [hcongr.deriv_eq, h1.deriv, Finset.sum_add_distrib]
      -- Differentiate P(r) = ∑ a, (∑ b, M' r a b * f r b) * (∑ c, M r a c * f r c)
      have hP1 : ∀ a, HasDerivAt (fun r => ∑ b, M' r a b * f r b)
          ((-(∑ k, K s a k * y s k)) + ∑ b, M' s a b * f' s b) s := by
        intro a
        have hd := HasDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) =>
          (hM'_deriv s hsU a b).mul (hf_diff s hs b).hasDerivAt
        refine hd.congr_deriv ?_
        rw [Finset.sum_add_distrib]
        congr 1
        simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← hMy k, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      have hP2 : ∀ a, HasDerivAt (fun r => ∑ c, M r a c * f r c)
          ((∑ c, M' s a c * f s c) + ∑ c, M s a c * f' s c) s := by
        intro a
        have hd := HasDerivAt.fun_sum fun c (_ : c ∈ Finset.univ) =>
          (hM_deriv s hsU a c).mul (hf_diff s hs c).hasDerivAt
        rwa [Finset.sum_add_distrib] at hd
      have hPd := HasDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) => (hP1 a).mul (hP2 a)
      refine hPd.congr_deriv ?_
      -- Use Wronskian symmetry: ∑ a, (∑ b, M' s a b * f' s b) * (∑ c, M s a c * f s c)
      --                       = ∑ a, (∑ c, M' s a c * f s c) * (∑ b, M s a b * f' s b)
      have hcross' : ∑ a, (∑ b, M' s a b * f' s b) * (∑ c, M s a c * f s c) =
          ∑ a, (∑ c, M' s a c * f s c) * (∑ b, M s a b * f' s b) := by
        have hLHS : ∑ a, (∑ b, M' s a b * f' s b) * (∑ c, M s a c * f s c) =
            ∑ b, ∑ c, f' s b * f s c * (∑ a, M' s a b * M s a c) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          refine Finset.sum_congr rfl fun a _ => by ring
        have hRHS : ∑ a, (∑ c, M' s a c * f s c) * (∑ b, M s a b * f' s b) =
            ∑ b, ∑ c, f' s b * f s c * (∑ a, M s a b * M' s a c) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          trans ∑ c, ∑ a, ∑ b, M' s a c * f s c * (M s a b * f' s b)
          · exact Finset.sum_comm
          trans ∑ c, ∑ b, ∑ a, M' s a c * f s c * (M s a b * f' s b)
          · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
            Finset.sum_congr rfl fun a _ => by ring
        rw [hLHS, hRHS]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
        rw [hwronsk s hsU b c]
      have hcross_y : ∑ a, (∑ b, M' s a b * f' s b) * y s a =
          ∑ a, (∑ b, M' s a b * f s b) * (∑ c, M s a c * f' s c) := by
        simpa only [hMy] using hcross'
      -- Assemble algebraically
      dsimp only [Q]
      simp_rw [hy'_eq, hMy]
      have hK_term : ∑ a, (-(∑ k, K s a k * y s k)) * y s a =
          -(∑ a, ∑ b, K s a b * y s a * y s b) := by
        simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
        refine congrArg Neg.neg (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring)
      have hexp : ∑ a, (((-(∑ k, K s a k * y s k)) + ∑ b, M' s a b * f' s b) * y s a +
            (∑ b, M' s a b * f s b) * ((∑ c, M' s a c * f s c) + ∑ c, M s a c * f' s c)) =
          (∑ a, (-(∑ k, K s a k * y s k)) * y s a) +
          (∑ a, (∑ b, M' s a b * f' s b) * y s a) +
          (∑ a, (∑ b, M' s a b * f s b) ^ 2) +
          (∑ a, (∑ b, M' s a b * f s b) * (∑ c, M s a c * f' s c)) := by
        simp only [add_mul, mul_add, Finset.sum_add_distrib, sq]
        ring
      have hQexp : ∑ a, ((∑ b, M' s a b * f s b) + ∑ b, M s a b * f' s b) ^ 2 =
          (∑ a, (∑ b, M' s a b * f s b) ^ 2) +
          2 * (∑ a, (∑ b, M' s a b * f s b) * (∑ c, M s a c * f' s c)) +
          (∑ a, (∑ b, M s a b * f' s b) ^ 2) := by
        have : ∀ a, ((∑ b, M' s a b * f s b) + ∑ b, M s a b * f' s b) ^ 2 =
            (∑ b, M' s a b * f s b) ^ 2 + 2 * ((∑ b, M' s a b * f s b) * (∑ c, M s a c * f' s c)) +
            (∑ b, M s a b * f' s b) ^ 2 := fun a => by ring
        simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hexp, hK_term, hQexp, hcross_y]
      ring
    -- Continuity of the nonnegative remainder R(s) = ∑ a, (∑ b, M s a b * f' s b)^2
    have hR_cont : ContinuousOn (fun s => ∑ a, (∑ b, M s a b * f' s b) ^ 2) (Icc ε L) := by
      -- Since M f' = y' - M' f, each term ∑ b, M s a b * f' s b = deriv (y · a) s - ∑ b, M' s a b * f s b
      have hcongr : EqOn (fun s => ∑ a, (∑ b, M s a b * f' s b) ^ 2)
          (fun s => ∑ a, (deriv (fun r => y r a) s - ∑ b, M' s a b * f s b) ^ 2) (Icc ε L) := by
        intro s hs
        refine Finset.sum_congr rfl fun a _ => ?_
        have h1 : HasDerivAt (fun r => ∑ b, M r a b * f r b)
            ((∑ b, M' s a b * f s b) + ∑ b, M s a b * f' s b) s := by
          have := HasDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) =>
            (hM_deriv s (hsub_U hs) a b).mul (hf_diff s hs b).hasDerivAt
          rwa [Finset.sum_add_distrib] at this
        have hce : (fun r => y r a) =ᶠ[𝓝 s] (fun r => ∑ b, M r a b * f r b) := by
          filter_upwards [hMf_eq s hs] with r hr; exact (hr a).symm
        rw [hce.deriv_eq, h1.deriv]
        ring
      refine ContinuousOn.congr ?_ hcongr
      refine continuousOn_finsetSum _ fun a _ => ContinuousOn.pow ?_ 2
      have hdy : ContinuousOn (deriv (fun r => y r a)) (Icc ε L) :=
        ((hy_smooth a).deriv_of_isOpen isOpen_Ioo (m := 0) (by simp)).continuousOn.mono
          (hsub_U.trans (hU_sub.trans hIcl_sub))
      have hf_cont : ∀ b, ContinuousOn (fun s => f s b) (Icc ε L) := fun b =>
        fun s hs => (hf_diff s hs b).continuousAt.continuousWithinAt
      exact hdy.sub (continuousOn_finsetSum _ fun b _ =>
        ((hM'_smooth a b).continuousOn.mono hsub_U).mul (hf_cont b))
    -- Apply FTC on [ε, L]
    have hQ_int : IntervalIntegrable Q volume ε L :=
      (hQ_cont.mono (Icc_subset_Icc_left hε.1.le)).intervalIntegrable_of_Icc hε.2.le
    have hR_int : IntervalIntegrable (fun s => ∑ a, (∑ b, M s a b * f' s b) ^ 2) volume ε L :=
      hR_cont.intervalIntegrable_of_Icc hε.2.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => by
        rw [uIcc_of_le hε.2.le] at hs
        exact hP_deriv s hs)
      (hQ_int.sub hR_int)
    rw [intervalIntegral.integral_sub hQ_int hR_int] at hftc
    have hR_nn : 0 ≤ ∫ s in ε..L, ∑ a, (∑ b, M s a b * f' s b) ^ 2 :=
      intervalIntegral.integral_nonneg hε.2.le fun s _ =>
        Finset.sum_nonneg fun a _ => sq_nonneg _
    have hPL : P L = 0 := by
      dsimp only [P]
      refine Finset.sum_eq_zero fun a _ => ?_
      have hML := (hMf_eq L ⟨hε.2.le, le_rfl⟩).self_of_nhds a
      rw [hML, hyL a, mul_zero]
    have hPε : P ε = ∑ a, (M' ε).mulVec (f ε) a * y ε a := by
      dsimp only [P]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hMε := (hMf_eq ε ⟨le_rfl, hε.2.le⟩).self_of_nhds a
      rw [hMε]; rfl
    rw [hPL, hPε] at hftc
    linarith
  -- Step 4: Take the limit ε → 0⁺!
  have hRHS_lim : Tendsto (fun ε => ∫ s in ε..L, Q s) (𝓝[>] (0 : ℝ)) (𝓝 (∫ s in (0 : ℝ)..L, Q s)) := by
    have hcont : ContinuousOn (fun ε => ∫ s in ε..L, Q s) (Icc 0 L) := by
      have h1 : ContinuousOn (fun ε => ∫ s in (0 : ℝ)..ε, Q s) (Icc 0 L) := by
        have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := Q) (a := 0) (b := L)
          (by rw [uIcc_of_le hL.le]; exact hQ_cont.integrableOn_Icc)
        rwa [uIcc_of_le hL.le] at this
      have h2 : EqOn (fun ε => ∫ s in ε..L, Q s) (fun ε => (∫ s in (0 : ℝ)..L, Q s) - ∫ s in (0 : ℝ)..ε, Q s) (Icc 0 L) := by
        intro ε hε
        have hi1 : IntervalIntegrable Q volume 0 ε :=
          (hQ_cont.mono (Icc_subset_Icc_right hε.2)).intervalIntegrable_of_Icc hε.1
        have hi2 : IntervalIntegrable Q volume ε L :=
          (hQ_cont.mono (Icc_subset_Icc_left hε.1)).intervalIntegrable_of_Icc hε.2
        linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      exact (continuousOn_const.sub h1).congr h2
    have hnhd : Icc (0 : ℝ) L ∈ 𝓝[>] (0 : ℝ) := Icc_mem_nhdsGT hL
    exact (hcont 0 ⟨le_rfl, hL.le⟩).mono_left (nhdsWithin_le_iff.mpr hnhd)
  have hLHS_lim : Tendsto (fun ε => -(∑ a, (M' ε).mulVec (f ε) a * y ε a)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0U : (0 : ℝ) ∈ U := ⟨by linarith, by linarith⟩
    have h0I : (0 : ℝ) ∈ Ioo (-1 : ℝ) (L + 1) := hIcl_sub (hU_sub h0U)
    -- M(ε) / ε → M'(0) = 1 as ε → 0⁺
    let N : ℝ → Matrix (Fin n) (Fin n) ℝ := fun ε => ε⁻¹ • M ε
    have hN_lim : ∀ a b, Tendsto (fun ε => N ε a b) (𝓝[>] (0 : ℝ)) (𝓝 ((1 : Matrix (Fin n) (Fin n) ℝ) a b)) := by
      intro a b
      have hd := hM_deriv 0 h0U a b
      rw [hasDerivAt_iff_tendsto_slope] at hd
      have h1 := hd.mono_left (nhdsWithin_mono 0 fun x (hx : 0 < x) => hx.ne')
      rw [hM'0] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      simp [N, slope, hM0, smul_eq_mul]
    have hNinv_lim : ∀ a b, Tendsto (fun ε => (N ε)⁻¹ a b) (𝓝[>] (0 : ℝ)) (𝓝 ((1 : Matrix (Fin n) (Fin n) ℝ) a b)) := by
      intro a b
      have := tendsto_matrix_inv hN_lim (by simp) a b
      simpa using this
    -- y(ε) / ε → y'(0) as ε → 0⁺
    have hy_slope : ∀ b, Tendsto (fun ε => ε⁻¹ * y ε b) (𝓝[>] (0 : ℝ)) (𝓝 (deriv (fun r => y r b) 0)) := by
      intro b
      have hd : HasDerivAt (fun r => y r b) (deriv (fun r => y r b) 0) 0 :=
        (((hy_smooth b).contDiffAt (isOpen_Ioo.mem_nhds h0I)).differentiableAt (by simp)).hasDerivAt
      rw [hasDerivAt_iff_tendsto_slope] at hd
      have h1 := hd.mono_left (nhdsWithin_mono 0 fun x (hx : 0 < x) => hx.ne')
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      simp [slope, hy0 b, smul_eq_mul]
    -- Hence f(ε) = (M ε)⁻¹ y ε = (N ε)⁻¹ (ε⁻¹ y ε) → y'(0) as ε → 0⁺
    have hf_lim : ∀ a, Tendsto (fun ε => f ε a) (𝓝[>] (0 : ℝ)) (𝓝 (deriv (fun r => y r a) 0)) := by
      intro a
      have hprod : Tendsto (fun ε => ∑ b, (N ε)⁻¹ a b * (ε⁻¹ * y ε b)) (𝓝[>] (0 : ℝ))
          (𝓝 (∑ b, (1 : Matrix (Fin n) (Fin n) ℝ) a b * deriv (fun r => y r b) 0)) :=
        tendsto_finsetSum _ fun b _ => (hNinv_lim a b).mul (hy_slope b)
      have hval : ∑ b, (1 : Matrix (Fin n) (Fin n) ℝ) a b * deriv (fun r => y r b) 0 =
          deriv (fun r => y r a) 0 := by simp [Matrix.one_apply]
      rw [hval] at hprod
      refine hprod.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hL] with ε hε
      have hε0 : ε ≠ 0 := hε.1.ne'
      have hdetM : (M ε).det ≠ 0 := hM_det_ne ε ⟨hε.1, hε.2.le⟩
      have hNinv : (N ε)⁻¹ = ε • (M ε)⁻¹ := by
        dsimp only [N]
        have hmul : (ε⁻¹ • M ε) * (ε • (M ε)⁻¹) = 1 := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hε0, one_smul,
            Matrix.mul_nonsing_inv (M ε) (isUnit_iff_ne_zero.mpr hdetM)]
        exact Matrix.inv_eq_right_inv hmul
      dsimp only [f, Matrix.mulVec, dotProduct]
      rw [hNinv]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Matrix.smul_apply, smul_eq_mul]
      field_simp [hε0]
    have hM'_lim : ∀ a b, Tendsto (fun ε => M' ε a b) (𝓝[>] (0 : ℝ)) (𝓝 (M' 0 a b)) := fun a b =>
      ((hM'_smooth a b).continuousOn.continuousAt (isOpen_Ioo.mem_nhds h0U)).tendsto.mono_left nhdsWithin_le_nhds
    have hy_lim : ∀ a, Tendsto (fun ε => y ε a) (𝓝[>] (0 : ℝ)) (𝓝 0) := fun a => by
      have hc : Tendsto (fun ε => y ε a) (𝓝[>] (0 : ℝ)) (𝓝 (y 0 a)) :=
        ((hy_smooth a).continuousOn.continuousAt (isOpen_Ioo.mem_nhds h0I)).tendsto.mono_left nhdsWithin_le_nhds
      rwa [hy0 a] at hc
    have hsum_lim : Tendsto (fun ε => -(∑ a, (∑ b, M' ε a b * f ε b) * y ε a)) (𝓝[>] (0 : ℝ))
        (𝓝 (-(∑ a, (∑ b, M' 0 a b * deriv (fun r => y r b) 0) * 0))) :=
      Tendsto.neg (tendsto_finsetSum _ fun a _ =>
        (tendsto_finsetSum _ fun b _ => (hM'_lim a b).mul (hf_lim b)).mul (hy_lim a))
    simp only [mul_zero, Finset.sum_const_zero, neg_zero] at hsum_lim
    exact hsum_lim
  exact le_of_tendsto_of_tendsto hLHS_lim hRHS_lim (Filter.eventually_of_mem (Ioo_mem_nhdsGT hL) hε_bound)


-- ============================================================================
-- Section 4: Smoothness, Linearity, Parallel Orthonormal Frame, and H1 Proof
-- ============================================================================

section Glue

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)]

omit [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)] in
private lemma coords_sub (p q : M) (u v : TangentSpace (𝓡 n) q) (i : Fin n) :
    coords p q (u - v) i = coords p q u i - coords p q v i :=
  congrArg (fun z : Model n => z i) (map_sub (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) q) u v)

omit [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)] in
private lemma coords_smul (p q : M) (a : ℝ) (u : TangentSpace (𝓡 n) q) (i : Fin n) :
    coords p q (a • u) i = a * coords p q u i :=
  congrArg (fun z : Model n => z i) (map_smul (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) q) a u)

omit [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)] in
private lemma coords_zero (p q : M) (i : Fin n) :
    coords p q 0 i = 0 := by
  unfold coords; rw [map_zero]; rfl

omit [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)] in
private lemma ofCoordsAt_sub (p q : M) (c₁ c₂ : Fin n → ℝ) :
    ofCoordsAt p q (fun i => c₁ i - c₂ i) = ofCoordsAt p q c₁ - ofCoordsAt p q c₂ :=
  map_sub (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p).symm (extChartAt (𝓡 n) p q))
    (WithLp.toLp 2 c₁) (WithLp.toLp 2 c₂)

omit [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)] in
private lemma ofCoordsAt_zero (p q : M) :
    ofCoordsAt (n := n) p q (fun _ => 0) = 0 :=
  map_zero (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p).symm (extChartAt (𝓡 n) p q))

omit [TopologicalSpace M] [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)] in
private lemma contDiffAt_model_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : E → Model n} {x : E} (hΦ : ContDiffAt ℝ ∞ Φ x) (a : Fin n) :
    ContDiffAt ℝ ∞ (fun z => Φ z a) x := by
  simpa [Function.comp_def] using (EuclideanSpace.proj a).contDiff.contDiffAt.comp x hΦ

omit [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)] in
private lemma contDiffAt_coords_along (p : M) {γ : ℝ → M}
    {V : (s : ℝ) → TangentSpace (𝓡 n) (γ s)} {s : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ s)
    (hV : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun r => (⟨γ r, V r⟩ : TangentBundle (𝓡 n) M)) s)
    (hp : γ s ∈ (extChartAt (𝓡 n) p).source) :
    ContDiffAt ℝ ∞ (fun r => coords p (γ r) (V r)) s := by
  let q := γ s
  let Ψ := extChartAt (𝓡 n) p ∘ (extChartAt (𝓡 n) q).symm
  let W' := (extChartAt (𝓡 n) q).target ∩ (extChartAt (𝓡 n) q).symm ⁻¹' (extChartAt (𝓡 n) p).source
  have hW'_open : IsOpen W' :=
    ((contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) q).continuousOn).isOpen_inter_preimage
      (isOpen_extChartAt_target q) (isOpen_extChartAt_source p)
  have hy₀W' : extChartAt (𝓡 n) q q ∈ W' := ⟨mem_extChartAt_target q, by
    change (extChartAt (𝓡 n) q).symm (extChartAt (𝓡 n) q q) ∈ (extChartAt (𝓡 n) p).source
    rw [(extChartAt (𝓡 n) q).left_inv (mem_extChartAt_source q)]; exact hp⟩
  have hΨ_on : ContDiffOn ℝ ∞ Ψ W' := by
    have h1 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (extChartAt (𝓡 n) q).symm W' :=
      (contMDiffOn_extChartAt_symm q).mono inter_subset_left
    have h2 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (extChartAt (𝓡 n) p) (chartAt (Model n) p).source :=
      contMDiffOn_extChartAt
    exact contMDiffOn_iff_contDiffOn.mp (h2.comp h1 (fun _ hx => mem_chartAt_source_of_ext hx.2))
  have hΨ : ContDiffAt ℝ ∞ Ψ (extChartAt (𝓡 n) q q) := hΨ_on.contDiffAt (hW'_open.mem_nhds hy₀W')
  have hsrc : ∀ᶠ r in 𝓝 s, γ r ∈ (extChartAt (𝓡 n) p).source :=
    hγ.continuousAt.eventually ((isOpen_extChartAt_source p).mem_nhds hp)
  have hsrcq : ∀ᶠ r in 𝓝 s, γ r ∈ (extChartAt (𝓡 n) q).source :=
    hγ.continuousAt.eventually ((isOpen_extChartAt_source q).mem_nhds (mem_extChartAt_source q))
  obtain ⟨_, htriv⟩ := contMDiffAt_totalSpace.mp hV
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Model n) ∞
      (fun r => tangentCoordChange (𝓡 n) (γ r) q (γ r) (V r)) s := htriv
  have hcoord_eq : (fun r => coords p (γ r) (V r)) =ᶠ[𝓝 s]
      fun r => fderiv ℝ Ψ (extChartAt (𝓡 n) q (γ r)) (tangentCoordChange (𝓡 n) (γ r) q (γ r) (V r)) := by
    filter_upwards [hsrc, hsrcq] with r hrp hrq
    have heq1 : mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) (γ r) =
        tangentCoordChange (𝓡 n) (γ r) p (γ r) :=
      mfderiv_chartAt_eq_tangentCoordChange (I := 𝓡 n) (mem_chartAt_source_of_ext hrp)
    have heq2 : tangentCoordChange (𝓡 n) (γ r) p (γ r) (V r) =
        tangentCoordChange (𝓡 n) q p (γ r) (tangentCoordChange (𝓡 n) (γ r) q (γ r) (V r)) :=
      (tangentCoordChange_comp (I := 𝓡 n) ⟨⟨mem_extChartAt_source (γ r), hrq⟩, hrp⟩).symm
    unfold coords
    rw [heq1]
    change tangentCoordChange (𝓡 n) (γ r) p (γ r) (V r) = _
    rw [heq2, tangentCoordChange_def, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  have hc_q : ContDiffAt ℝ ∞ (fun r => extChartAt (𝓡 n) q (γ r)) s := by
    have h1' : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (extChartAt (𝓡 n) q) q :=
      (contMDiffOn_extChartAt (I := 𝓡 n) (x := q)).contMDiffAt
        (chartAt_source_mem_nhds (mem_extChartAt_source q))
    exact contMDiffAt_iff_contDiffAt.mp (h1'.comp s hγ)
  have hfΨ : ContDiffAt ℝ ∞ (fderiv ℝ Ψ) (extChartAt (𝓡 n) q q) := hΨ.fderiv_right infty_add_one_le
  have hprod : ContDiffAt ℝ ∞
      (fun r => fderiv ℝ Ψ (extChartAt (𝓡 n) q (γ r)) (tangentCoordChange (𝓡 n) (γ r) q (γ r) (V r))) s :=
    (hfΨ.comp s hc_q).clm_apply (contMDiffAt_iff_contDiffAt.mp h1)
  exact hprod.congr_of_eventuallyEq hcoord_eq

omit [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)] in
private lemma contMDiffAt_ofCoordsAt (p : M) {γ : ℝ → M} {v : ℝ → (Fin n → ℝ)} {s : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ s)
    (hp : γ s ∈ (extChartAt (𝓡 n) p).source)
    (hv : ∀ k : Fin n, ContDiffAt ℝ ∞ (fun r => v r k) s) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
      (fun r => (⟨γ r, ofCoordsAt p (γ r) (v r)⟩ : TangentBundle (𝓡 n) M)) s := by
  rw [contMDiffAt_totalSpace]
  refine ⟨hγ, ?_⟩
  let q := γ s
  let Φ := extChartAt (𝓡 n) q ∘ (extChartAt (𝓡 n) p).symm
  let W := (extChartAt (𝓡 n) p).target ∩ (extChartAt (𝓡 n) p).symm ⁻¹' (extChartAt (𝓡 n) q).source
  have hW_open : IsOpen W :=
    ((contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) p).continuousOn).isOpen_inter_preimage
      (isOpen_extChartAt_target p) (isOpen_extChartAt_source q)
  have hx₀W : extChartAt (𝓡 n) p q ∈ W := ⟨(extChartAt (𝓡 n) p).map_source hp, by
    change (extChartAt (𝓡 n) p).symm (extChartAt (𝓡 n) p q) ∈ (extChartAt (𝓡 n) q).source
    rw [(extChartAt (𝓡 n) p).left_inv hp]; exact mem_extChartAt_source q⟩
  have hΦ_on : ContDiffOn ℝ ∞ Φ W := by
    have h1 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (extChartAt (𝓡 n) p).symm W :=
      (contMDiffOn_extChartAt_symm p).mono inter_subset_left
    have h2 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (extChartAt (𝓡 n) q) (chartAt (Model n) q).source :=
      contMDiffOn_extChartAt
    exact contMDiffOn_iff_contDiffOn.mp (h2.comp h1 (fun _ hx => mem_chartAt_source_of_ext hx.2))
  have hΦ : ContDiffAt ℝ ∞ Φ (extChartAt (𝓡 n) p q) := hΦ_on.contDiffAt (hW_open.mem_nhds hx₀W)
  have hc_p : ContDiffAt ℝ ∞ (fun r => extChartAt (𝓡 n) p (γ r)) s := by
    have h1 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (extChartAt (𝓡 n) p) q :=
      (contMDiffOn_extChartAt (I := 𝓡 n) (x := p)).contMDiffAt (chartAt_source_mem_nhds hp)
    exact contMDiffAt_iff_contDiffAt.mp (h1.comp s hγ)
  have hv_lp : ContDiffAt ℝ ∞ (fun r => WithLp.toLp 2 (v r)) s := by
    have heq : (fun r => WithLp.toLp 2 (v r)) = fun r => ∑ k : Fin n, v r k • EuclideanSpace.single k (1 : ℝ) := by
      funext r; ext j; simp [Pi.single_apply]
    rw [heq]
    exact ContDiffAt.sum fun k _ => (hv k).smul contDiffAt_const
  have hprod : ContDiffAt ℝ ∞ (fun r => fderiv ℝ Φ (extChartAt (𝓡 n) p (γ r)) (WithLp.toLp 2 (v r))) s :=
    ((hΦ.fderiv_right infty_add_one_le).comp s hc_p).clm_apply hv_lp
  have hsrcp : ∀ᶠ r in 𝓝 s, γ r ∈ (extChartAt (𝓡 n) p).source :=
    hγ.continuousAt.eventually ((isOpen_extChartAt_source p).mem_nhds hp)
  have hsrcq : ∀ᶠ r in 𝓝 s, γ r ∈ (extChartAt (𝓡 n) q).source :=
    hγ.continuousAt.eventually ((isOpen_extChartAt_source q).mem_nhds (mem_extChartAt_source q))
  apply contMDiffAt_iff_contDiffAt.mpr
  refine hprod.congr_of_eventuallyEq ?_
  filter_upwards [hsrcp, hsrcq] with r hrp hrq
  have heq1 : tangentCoordChange (𝓡 n) (γ r) q (γ r) =
      mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) q) (γ r) :=
    (mfderiv_chartAt_eq_tangentCoordChange (I := 𝓡 n) (mem_chartAt_source_of_ext hrq)).symm
  change tangentCoordChange (𝓡 n) (γ r) q (γ r) (ofCoordsAt p (γ r) (v r)) = _
  rw [heq1]
  change coords q (γ r) (ofCoordsAt p (γ r) (v r)) = _
  rw [coords_change p q (γ r) hrp hrq, coords_ofCoordsAt p (γ r) hrp]

omit [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)] in
private lemma contDiffOn_coords_velocity (p : M) {γ : ℝ → M} {U : Set ℝ}
    (hU : IsOpen U) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ U) :
    ContDiffOn ℝ ∞ (fun r => coords p (γ r) (velocity n γ r)) (U ∩ γ ⁻¹' (extChartAt (𝓡 n) p).source) := by
  let V₀ := U ∩ γ ⁻¹' (extChartAt (𝓡 n) p).source
  have hV₀_open : IsOpen V₀ :=
    hγ.continuousOn.isOpen_inter_preimage hU (isOpen_extChartAt_source p)
  have hc_on : ContDiffOn ℝ ∞ (fun r => extChartAt (𝓡 n) p (γ r)) V₀ := by
    have h1 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (extChartAt (𝓡 n) p) (chartAt (Model n) p).source :=
      contMDiffOn_extChartAt
    exact contMDiffOn_iff_contDiffOn.mp (h1.comp (hγ.mono inter_subset_left) fun _ hr => mem_chartAt_source_of_ext hr.2)
  have hd_on : ContDiffOn ℝ ∞ (fun r => fderiv ℝ (fun t => extChartAt (𝓡 n) p (γ t)) r (1 : ℝ)) V₀ :=
    (hc_on.fderiv_of_isOpen hV₀_open infty_add_one_le).clm_apply contDiffOn_const
  refine hd_on.congr fun r hr => ?_
  have hγr : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ r := hγ.contMDiffAt (hU.mem_nhds hr.1)
  have hmd1 : MDifferentiableAt (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) (γ r) :=
    (mdifferentiableOn_extChartAt (γ r) (mem_chartAt_source_of_ext hr.2)).mdifferentiableAt
      (chartAt_source_mem_nhds hr.2)
  have hmd2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) γ r := hγr.mdifferentiableAt infty_ne_zero
  unfold coords velocity
  change mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) (γ r) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ r 1) =
    fderiv ℝ (extChartAt (𝓡 n) p ∘ γ) r 1
  rw [← mfderiv_eq_fderiv, mfderiv_comp r hmd1 hmd2]; rfl

omit [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)] in
private lemma contMDiffOn_vec_add {γ : ℝ → M} {U : Set ℝ}
    {V W : (s : ℝ) → TangentSpace (𝓡 n) (γ s)}
    (hU : IsOpen U) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ U)
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun r => (⟨γ r, V r⟩ : TangentBundle (𝓡 n) M)) U)
    (hW : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun r => (⟨γ r, W r⟩ : TangentBundle (𝓡 n) M)) U) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun r => (⟨γ r, V r + W r⟩ : TangentBundle (𝓡 n) M)) U := by
  intro s hs
  let p := γ s
  have hp : γ s ∈ (extChartAt (𝓡 n) p).source := mem_extChartAt_source p
  have hγs := hγ.contMDiffAt (hU.mem_nhds hs)
  have hVs := hV.contMDiffAt (hU.mem_nhds hs)
  have hWs := hW.contMDiffAt (hU.mem_nhds hs)
  have hv := contDiffAt_coords_along p hγs hVs hp
  have hw := contDiffAt_coords_along p hγs hWs hp
  have hsum : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
      (fun r => (⟨γ r, ofCoordsAt p (γ r) (fun k => coords p (γ r) (V r) k + coords p (γ r) (W r) k)⟩ :
        TangentBundle (𝓡 n) M)) s :=
    contMDiffAt_ofCoordsAt p hγs hp fun k =>
      (contDiffAt_model_coord hv k).add (contDiffAt_model_coord hw k)
  have hsrc : ∀ᶠ r in 𝓝 s, γ r ∈ (extChartAt (𝓡 n) p).source :=
    hγs.continuousAt.eventually ((isOpen_extChartAt_source p).mem_nhds hp)
  have heq : (fun r => (⟨γ r, V r + W r⟩ : TangentBundle (𝓡 n) M)) =ᶠ[𝓝 s]
      fun r => (⟨γ r, ofCoordsAt p (γ r) (fun k => coords p (γ r) (V r) k + coords p (γ r) (W r) k)⟩ :
        TangentBundle (𝓡 n) M) := by
    filter_upwards [hsrc] with r hr
    rw [ofCoordsAt_add, ofCoordsAt_coords p (γ r) hr, ofCoordsAt_coords p (γ r) hr]
  exact (hsum.congr_of_eventuallyEq heq).contMDiffWithinAt

omit [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)] in
private lemma contMDiffOn_vec_sub {γ : ℝ → M} {U : Set ℝ}
    {V W : (s : ℝ) → TangentSpace (𝓡 n) (γ s)}
    (hU : IsOpen U) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ U)
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun r => (⟨γ r, V r⟩ : TangentBundle (𝓡 n) M)) U)
    (hW : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun r => (⟨γ r, W r⟩ : TangentBundle (𝓡 n) M)) U) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun r => (⟨γ r, V r - W r⟩ : TangentBundle (𝓡 n) M)) U := by
  intro s hs
  let p := γ s
  have hp : γ s ∈ (extChartAt (𝓡 n) p).source := mem_extChartAt_source p
  have hγs := hγ.contMDiffAt (hU.mem_nhds hs)
  have hVs := hV.contMDiffAt (hU.mem_nhds hs)
  have hWs := hW.contMDiffAt (hU.mem_nhds hs)
  have hv := contDiffAt_coords_along p hγs hVs hp
  have hw := contDiffAt_coords_along p hγs hWs hp
  have hsub : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
      (fun r => (⟨γ r, ofCoordsAt p (γ r) (fun k => coords p (γ r) (V r) k - coords p (γ r) (W r) k)⟩ :
        TangentBundle (𝓡 n) M)) s :=
    contMDiffAt_ofCoordsAt p hγs hp fun k =>
      (contDiffAt_model_coord hv k).sub (contDiffAt_model_coord hw k)
  have hsrc : ∀ᶠ r in 𝓝 s, γ r ∈ (extChartAt (𝓡 n) p).source :=
    hγs.continuousAt.eventually ((isOpen_extChartAt_source p).mem_nhds hp)
  have heq : (fun r => (⟨γ r, V r - W r⟩ : TangentBundle (𝓡 n) M)) =ᶠ[𝓝 s]
      fun r => (⟨γ r, ofCoordsAt p (γ r) (fun k => coords p (γ r) (V r) k - coords p (γ r) (W r) k)⟩ :
        TangentBundle (𝓡 n) M) := by
    filter_upwards [hsrc] with r hr
    rw [ofCoordsAt_sub, ofCoordsAt_coords p (γ r) hr, ofCoordsAt_coords p (γ r) hr]
  exact (hsub.congr_of_eventuallyEq heq).contMDiffWithinAt

omit [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)] in
private lemma contMDiffOn_vec_smul {γ : ℝ → M} {U : Set ℝ}
    {f : ℝ → ℝ} {V : (s : ℝ) → TangentSpace (𝓡 n) (γ s)}
    (hU : IsOpen U) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ U)
    (hf : ContDiffOn ℝ ∞ f U)
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun r => (⟨γ r, V r⟩ : TangentBundle (𝓡 n) M)) U) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun r => (⟨γ r, f r • V r⟩ : TangentBundle (𝓡 n) M)) U := by
  intro s hs
  let p := γ s
  have hp : γ s ∈ (extChartAt (𝓡 n) p).source := mem_extChartAt_source p
  have hγs := hγ.contMDiffAt (hU.mem_nhds hs)
  have hVs := hV.contMDiffAt (hU.mem_nhds hs)
  have hfs := hf.contDiffAt (hU.mem_nhds hs)
  have hv := contDiffAt_coords_along p hγs hVs hp
  have hsm : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
      (fun r => (⟨γ r, ofCoordsAt p (γ r) (fun k => f r * coords p (γ r) (V r) k)⟩ :
        TangentBundle (𝓡 n) M)) s :=
    contMDiffAt_ofCoordsAt p hγs hp fun k =>
      hfs.mul (contDiffAt_model_coord hv k)
  have hsrc : ∀ᶠ r in 𝓝 s, γ r ∈ (extChartAt (𝓡 n) p).source :=
    hγs.continuousAt.eventually ((isOpen_extChartAt_source p).mem_nhds hp)
  have heq : (fun r => (⟨γ r, f r • V r⟩ : TangentBundle (𝓡 n) M)) =ᶠ[𝓝 s]
      fun r => (⟨γ r, ofCoordsAt p (γ r) (fun k => f r * coords p (γ r) (V r) k)⟩ :
        TangentBundle (𝓡 n) M) := by
    filter_upwards [hsrc] with r hr
    rw [ofCoordsAt_smul, ofCoordsAt_coords p (γ r) hr]
  exact (hsm.congr_of_eventuallyEq heq).contMDiffWithinAt

omit [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)] in
private lemma contMDiffOn_vec_zero {γ : ℝ → M} {U : Set ℝ}
    (hU : IsOpen U) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ U) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun r => (⟨γ r, (0 : TangentSpace (𝓡 n) (γ r))⟩ : TangentBundle (𝓡 n) M)) U := by
  intro s hs
  let p := γ s
  have hp : γ s ∈ (extChartAt (𝓡 n) p).source := mem_extChartAt_source p
  have hγs := hγ.contMDiffAt (hU.mem_nhds hs)
  have hz : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
      (fun r => (⟨γ r, ofCoordsAt p (γ r) (fun _ => 0)⟩ : TangentBundle (𝓡 n) M)) s :=
    contMDiffAt_ofCoordsAt p hγs hp fun _ => contDiffAt_const
  simpa only [ofCoordsAt_zero] using hz.contMDiffWithinAt

omit [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)] in
private lemma contMDiffOn_vec_sum {ι : Type*} (t : Finset ι) {γ : ℝ → M} {U : Set ℝ}
    {V : ι → (s : ℝ) → TangentSpace (𝓡 n) (γ s)}
    (hU : IsOpen U) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ U)
    (hV : ∀ i ∈ t, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun r => (⟨γ r, V i r⟩ : TangentBundle (𝓡 n) M)) U) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun r => (⟨γ r, ∑ i ∈ t, V i r⟩ : TangentBundle (𝓡 n) M)) U := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using contMDiffOn_vec_zero hU hγ
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact contMDiffOn_vec_add hU hγ (hV a (Finset.mem_insert_self a t))
      (ih fun i hi => hV i (Finset.mem_insert_of_mem hi))

private lemma contDiffOn_curvatureCoeff {g : Model n → Matrix (Fin n) (Fin n) ℝ} {U : Set (Model n)}
    (hU : IsOpen U) (hg : ∀ a b, ContDiffOn ℝ ∞ (fun y => g y a b) U)
    (hdet : ∀ y ∈ U, (g y).det ≠ 0) (a i j k : Fin n) :
    ContDiffOn ℝ ∞ (curvatureCoeff g a i j k) U := by
  unfold curvatureCoeff
  have hΓ := contDiffOn_christoffel hU hg hdet
  exact ((contDiffOn_partialDeriv i hU (hΓ a j k)).sub (contDiffOn_partialDeriv j hU (hΓ a i k))).add
    (ContDiffOn.sum fun b _ => ((hΓ a i b).mul (hΓ b j k)).sub ((hΓ a j b).mul (hΓ b i k)))

private lemma contDiffOn_curvature_inner {γ : ℝ → M} {U : Set ℝ}
    {V W : (s : ℝ) → TangentSpace (𝓡 n) (γ s)}
    (hU : IsOpen U) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ U)
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun r => (⟨γ r, V r⟩ : TangentBundle (𝓡 n) M)) U)
    (hW : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun r => (⟨γ r, W r⟩ : TangentBundle (𝓡 n) M)) U) :
    ContDiffOn ℝ ∞ (fun r => inner ℝ (curvature (γ r) (V r) (velocity n γ r) (velocity n γ r)) (W r)) U := by
  intro s hs
  let p := γ s
  have hp : γ s ∈ (extChartAt (𝓡 n) p).source := mem_extChartAt_source p
  let V₀ := U ∩ γ ⁻¹' (extChartAt (𝓡 n) p).source
  have hV₀_open : IsOpen V₀ := hγ.continuousOn.isOpen_inter_preimage hU (isOpen_extChartAt_source p)
  have hsV₀ : s ∈ V₀ := ⟨hs, hp⟩
  have hγs := hγ.contMDiffAt (hU.mem_nhds hs)
  have hc_s : ContDiffAt ℝ ∞ (fun r => extChartAt (𝓡 n) p (γ r)) s := by
    have h1 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (extChartAt (𝓡 n) p) p :=
      (contMDiffOn_extChartAt (I := 𝓡 n) (x := p)).contMDiffAt (chartAt_source_mem_nhds hp)
    exact contMDiffAt_iff_contDiffAt.mp (h1.comp s hγs)
  have hVs := contDiffAt_coords_along p hγs (hV.contMDiffAt (hU.mem_nhds hs)) hp
  have hWs := contDiffAt_coords_along p hγs (hW.contMDiffAt (hU.mem_nhds hs)) hp
  have hvel := (contDiffOn_coords_velocity p hU hγ).contDiffAt (hV₀_open.mem_nhds hsV₀)
  have hx₀t : extChartAt (𝓡 n) p p ∈ (extChartAt (𝓡 n) p).target := mem_extChartAt_target p
  have hg_s : ∀ a b, ContDiffAt ℝ ∞ (fun r => metricInChart p (extChartAt (𝓡 n) p (γ r)) a b) s :=
    fun a b => show ContDiffAt ℝ ∞ ((fun x => metricInChart p x a b) ∘ (fun r => extChartAt (𝓡 n) p (γ r))) s from
      ((contDiffOn_metricInChart p a b).contDiffAt
        ((isOpen_extChartAt_target p).mem_nhds hx₀t)).comp s hc_s
  have hR_s : ∀ a i j k, ContDiffAt ℝ ∞ (fun r => curvatureCoeff (metricInChart p) a i j k (extChartAt (𝓡 n) p (γ r))) s :=
    fun a i j k => show ContDiffAt ℝ ∞
        ((curvatureCoeff (metricInChart p) a i j k) ∘ (fun r => extChartAt (𝓡 n) p (γ r))) s from
      ((contDiffOn_curvatureCoeff (isOpen_extChartAt_target p)
        (fun a b => contDiffOn_metricInChart p a b) (fun _ hy => metricInChart_det_ne_zero p hy) a i j k).contDiffAt
        ((isOpen_extChartAt_target p).mem_nhds hx₀t)).comp s hc_s
  have hform : ContDiffAt ℝ ∞ (fun r =>
      ∑ a, ∑ b, metricInChart p (extChartAt (𝓡 n) p (γ r)) a b *
        (∑ i, ∑ j, ∑ k, curvatureCoeff (metricInChart p) a i j k (extChartAt (𝓡 n) p (γ r)) *
          coords p (γ r) (V r) i * coords p (γ r) (velocity n γ r) j * coords p (γ r) (velocity n γ r) k) *
        coords p (γ r) (W r) b) s :=
    ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
      ((hg_s a b).mul (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ContDiffAt.sum fun k _ =>
        (((hR_s a i j k).mul (contDiffAt_model_coord hVs i)).mul
          (contDiffAt_model_coord hvel j)).mul
          (contDiffAt_model_coord hvel k))).mul
        (contDiffAt_model_coord hWs b)
  have hev : (fun r => inner ℝ (curvature (γ r) (V r) (velocity n γ r) (velocity n γ r)) (W r)) =ᶠ[𝓝 s]
      fun r => ∑ a, ∑ b, metricInChart p (extChartAt (𝓡 n) p (γ r)) a b *
        (∑ i, ∑ j, ∑ k, curvatureCoeff (metricInChart p) a i j k (extChartAt (𝓡 n) p (γ r)) *
          coords p (γ r) (V r) i * coords p (γ r) (velocity n γ r) j * coords p (γ r) (velocity n γ r) k) *
        coords p (γ r) (W r) b := by
    filter_upwards [hV₀_open.mem_nhds hsV₀] with r hr
    rw [inner_eq_metricInChart p (γ r) hr.2, curvature_eq_inChart p (γ r) hr.2, coords_ofCoordsAt p (γ r) hr.2]
  exact (hform.congr_of_eventuallyEq hev).contDiffWithinAt

omit [IsManifold (𝓡 n) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)] in
private lemma covDeriv_congr_of_eventuallyEq {γ : ℝ → M}
    {U W : (s : ℝ) → TangentSpace (𝓡 n) (γ s)} {s : ℝ}
    (heq : ∀ᶠ r in 𝓝 s, U r = W r) :
    covDeriv γ U s = covDeriv γ W s := by
  unfold covDeriv
  congr 1; funext k
  have h0 : U s = W s := heq.self_of_nhds
  have hder : deriv (fun r => coords (γ s) (γ r) (U r) k) s =
      deriv (fun r => coords (γ s) (γ r) (W r) k) s :=
    EventuallyEq.deriv_eq (heq.mono fun r hr => congrArg (fun v => coords (γ s) (γ r) v k) hr)
  rw [hder, h0]

omit [IsManifold (𝓡 n) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)] in
private lemma covDeriv_zero {γ : ℝ → M} (s : ℝ) :
    covDeriv γ (fun r => (0 : TangentSpace (𝓡 n) (γ r))) s = 0 := by
  unfold covDeriv
  rw [ofCoords_eq_ofCoordsAt]
  have h : (fun k => deriv (fun r => coords (γ s) (γ r) 0 k) s +
      ∑ i, ∑ j, christoffel (metricInChart (γ s)) k i j (extChartAt (𝓡 n) (γ s) (γ s)) *
        coords (γ s) (γ s) (velocity n γ s) i * coords (γ s) (γ s) 0 j) = fun _ => 0 := by
    funext k; simp [coords_zero]
  rw [h, ofCoordsAt_zero]

omit [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)] in
private lemma covDeriv_add {γ : ℝ → M} {U W : (s : ℝ) → TangentSpace (𝓡 n) (γ s)} {s : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ s)
    (hU : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun r => (⟨γ r, U r⟩ : TangentBundle (𝓡 n) M)) s)
    (hW : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun r => (⟨γ r, W r⟩ : TangentBundle (𝓡 n) M)) s) :
    covDeriv γ (fun r => U r + W r) s = covDeriv γ U s + covDeriv γ W s := by
  let p := γ s
  have hp : γ s ∈ (extChartAt (𝓡 n) p).source := mem_extChartAt_source p
  have hUd := (contDiffAt_coords_along p hγ hU hp).differentiableAt infty_ne_zero
  have hWd := (contDiffAt_coords_along p hγ hW hp).differentiableAt infty_ne_zero
  unfold covDeriv
  rw [ofCoords_eq_ofCoordsAt, ofCoords_eq_ofCoordsAt, ofCoords_eq_ofCoordsAt, ← ofCoordsAt_add]
  congr 1; funext k
  have hadd : (fun r => coords p (γ r) (U r + W r) k) =
      fun r => coords p (γ r) (U r) k + coords p (γ r) (W r) k :=
    funext fun r => coords_add p (γ r) (U r) (W r) k
  rw [hadd, deriv_fun_add (hasDerivAt_model_coord hUd k).differentiableAt
    (hasDerivAt_model_coord hWd k).differentiableAt]
  simp_rw [coords_add, mul_add, Finset.sum_add_distrib]
  ring

omit [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)] in
private lemma covDeriv_sub {γ : ℝ → M} {U W : (s : ℝ) → TangentSpace (𝓡 n) (γ s)} {s : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ s)
    (hU : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun r => (⟨γ r, U r⟩ : TangentBundle (𝓡 n) M)) s)
    (hW : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun r => (⟨γ r, W r⟩ : TangentBundle (𝓡 n) M)) s) :
    covDeriv γ (fun r => U r - W r) s = covDeriv γ U s - covDeriv γ W s := by
  let p := γ s
  have hp : γ s ∈ (extChartAt (𝓡 n) p).source := mem_extChartAt_source p
  have hUd := (contDiffAt_coords_along p hγ hU hp).differentiableAt infty_ne_zero
  have hWd := (contDiffAt_coords_along p hγ hW hp).differentiableAt infty_ne_zero
  unfold covDeriv
  rw [ofCoords_eq_ofCoordsAt, ofCoords_eq_ofCoordsAt, ofCoords_eq_ofCoordsAt, ← ofCoordsAt_sub]
  congr 1; funext k
  have hsub : (fun r => coords p (γ r) (U r - W r) k) =
      fun r => coords p (γ r) (U r) k - coords p (γ r) (W r) k :=
    funext fun r => coords_sub p (γ r) (U r) (W r) k
  rw [hsub, deriv_fun_sub (hasDerivAt_model_coord hUd k).differentiableAt
    (hasDerivAt_model_coord hWd k).differentiableAt]
  simp_rw [coords_sub, mul_sub, Finset.sum_sub_distrib]
  ring

omit [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)] in
private lemma covDeriv_smul_fun {γ : ℝ → M} {f : ℝ → ℝ}
    {U : (s : ℝ) → TangentSpace (𝓡 n) (γ s)} {s : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ s)
    (hf : DifferentiableAt ℝ f s)
    (hU : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun r => (⟨γ r, U r⟩ : TangentBundle (𝓡 n) M)) s) :
    covDeriv γ (fun r => f r • U r) s = deriv f s • U s + f s • covDeriv γ U s := by
  let p := γ s
  have hp : γ s ∈ (extChartAt (𝓡 n) p).source := mem_extChartAt_source p
  have hUd := (contDiffAt_coords_along p hγ hU hp).differentiableAt infty_ne_zero
  conv_rhs => rw [← ofCoordsAt_coords p p hp (U s)]
  unfold covDeriv
  rw [ofCoords_eq_ofCoordsAt, ofCoords_eq_ofCoordsAt, ← ofCoordsAt_smul, ← ofCoordsAt_smul, ← ofCoordsAt_add]
  congr 1; funext k
  have hsm : (fun r => coords p (γ r) (f r • U r) k) = fun r => f r * coords p (γ r) (U r) k :=
    funext fun r => coords_smul p (γ r) (f r) (U r) k
  rw [hsm, deriv_fun_mul hf (hasDerivAt_model_coord hUd k).differentiableAt]
  simp_rw [coords_smul]
  have hpull : ∑ i, ∑ j, christoffel (metricInChart p) k i j (extChartAt (𝓡 n) p p) *
      coords p p (velocity n γ s) i * (f s * coords p p (U s) j) =
      f s * ∑ i, ∑ j, christoffel (metricInChart p) k i j (extChartAt (𝓡 n) p p) *
      coords p p (velocity n γ s) i * coords p p (U s) j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [hpull]; ring

omit [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)] in
private lemma covDeriv_sum {ι : Type*} (t : Finset ι) {γ : ℝ → M} {U : Set ℝ}
    {V : ι → (s : ℝ) → TangentSpace (𝓡 n) (γ s)} {s : ℝ}
    (hU : IsOpen U) (hs : s ∈ U) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ U)
    (hV : ∀ i ∈ t, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun r => (⟨γ r, V i r⟩ : TangentBundle (𝓡 n) M)) U) :
    covDeriv γ (fun r => ∑ i ∈ t, V i r) s = ∑ i ∈ t, covDeriv γ (V i) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using covDeriv_zero s
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [covDeriv_add (hγ.contMDiffAt (hU.mem_nhds hs))
      ((hV a (Finset.mem_insert_self a t)).contMDiffAt (hU.mem_nhds hs))
      ((contMDiffOn_vec_sum t hU hγ fun i hi => hV i (Finset.mem_insert_of_mem hi)).contMDiffAt (hU.mem_nhds hs)),
      ih fun i hi => hV i (Finset.mem_insert_of_mem hi)]

omit [IsManifold (𝓡 n) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)] in
private lemma curvature_zero_left (p : M) (v w : TangentSpace (𝓡 n) p) :
    curvature p 0 v w = 0 := by
  unfold curvature
  rw [ofCoords_eq_ofCoordsAt]
  have h : (fun a => ∑ i, ∑ j, ∑ k, curvatureCoeff (metricInChart p) a i j k (extChartAt (𝓡 n) p p) *
      coords p p 0 i * coords p p v j * coords p p w k) = fun _ => 0 := by
    funext a; simp [coords_zero]
  rw [h, ofCoordsAt_zero]

omit [IsManifold (𝓡 n) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)] in
private lemma curvature_add_left (p : M) (u₁ u₂ v w : TangentSpace (𝓡 n) p) :
    curvature p (u₁ + u₂) v w = curvature p u₁ v w + curvature p u₂ v w := by
  unfold curvature
  rw [ofCoords_eq_ofCoordsAt, ofCoords_eq_ofCoordsAt, ofCoords_eq_ofCoordsAt, ← ofCoordsAt_add]
  congr 1; funext a
  simp_rw [coords_add, mul_add, add_mul, Finset.sum_add_distrib]

omit [IsManifold (𝓡 n) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)] in
private lemma curvature_smul_left (p : M) (c : ℝ) (u v w : TangentSpace (𝓡 n) p) :
    curvature p (c • u) v w = c • curvature p u v w := by
  unfold curvature
  rw [ofCoords_eq_ofCoordsAt, ofCoords_eq_ofCoordsAt, ← ofCoordsAt_smul]
  congr 1; funext a
  simp_rw [coords_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => by ring

omit [IsManifold (𝓡 n) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)] in
private lemma curvature_sum_left {ι : Type*} (t : Finset ι) (p : M)
    (u : ι → TangentSpace (𝓡 n) p) (v w : TangentSpace (𝓡 n) p) :
    curvature p (∑ i ∈ t, u i) v w = ∑ i ∈ t, curvature p (u i) v w := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using curvature_zero_left p v w
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha, curvature_add_left, ih]

private lemma contMDiffOn_covDeriv {γ : ℝ → M} {U : Set ℝ}
    {V : (s : ℝ) → TangentSpace (𝓡 n) (γ s)}
    (hU : IsOpen U) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ U)
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun r => (⟨γ r, V r⟩ : TangentBundle (𝓡 n) M)) U) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun r => (⟨γ r, covDeriv γ V r⟩ : TangentBundle (𝓡 n) M)) U := by
  intro s hs
  let p := γ s
  have hp : γ s ∈ (extChartAt (𝓡 n) p).source := mem_extChartAt_source p
  let V₀ := U ∩ γ ⁻¹' (extChartAt (𝓡 n) p).source
  have hV₀_open : IsOpen V₀ := hγ.continuousOn.isOpen_inter_preimage hU (isOpen_extChartAt_source p)
  have hsV₀ : s ∈ V₀ := ⟨hs, hp⟩
  have hγs := hγ.contMDiffAt (hU.mem_nhds hs)
  have hc_on : ContDiffOn ℝ ∞ (fun r => extChartAt (𝓡 n) p (γ r)) V₀ := by
    have h1 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (extChartAt (𝓡 n) p) (chartAt (Model n) p).source :=
      contMDiffOn_extChartAt
    exact contMDiffOn_iff_contDiffOn.mp (h1.comp (hγ.mono inter_subset_left) fun _ hr => mem_chartAt_source_of_ext hr.2)
  have hv_on : ContDiffOn ℝ ∞ (fun r => coords p (γ r) (V r)) V₀ := fun r hr =>
    (contDiffAt_coords_along p (hγ.contMDiffAt (hU.mem_nhds hr.1))
      (hV.contMDiffAt (hU.mem_nhds hr.1)) hr.2).contDiffWithinAt
  have hvel_on := contDiffOn_coords_velocity p hU hγ
  have hdv_at : ∀ k, ContDiffAt ℝ ∞ (fun r => deriv (fun t => coords p (γ t) (V t) k) r) s := by
    intro k
    have hvk : ContDiffOn ℝ ∞ (fun r => coords p (γ r) (V r) k) V₀ := contDiffOn_model_coord hv_on k
    have hfd : ContDiffOn ℝ ∞ (fun r => fderiv ℝ (fun t => coords p (γ t) (V t) k) r (1 : ℝ)) V₀ :=
      (hvk.fderiv_of_isOpen hV₀_open infty_add_one_le).clm_apply contDiffOn_const
    have hcongr : ContDiffOn ℝ ∞ (fun r => deriv (fun t => coords p (γ t) (V t) k) r) V₀ :=
      hfd.congr fun r hr => ((hvk.contDiffAt (hV₀_open.mem_nhds hr)).differentiableAt infty_ne_zero).hasFDerivAt.hasDerivAt.deriv
    exact hcongr.contDiffAt (hV₀_open.mem_nhds hsV₀)
  have hx₀t : extChartAt (𝓡 n) p p ∈ (extChartAt (𝓡 n) p).target := mem_extChartAt_target p
  have hΓ_at : ∀ k i j, ContDiffAt ℝ ∞ (fun r => christoffel (metricInChart p) k i j (extChartAt (𝓡 n) p (γ r))) s :=
    fun k i j => show ContDiffAt ℝ ∞
        ((christoffel (metricInChart p) k i j) ∘ (fun r => extChartAt (𝓡 n) p (γ r))) s from
      ((contDiffOn_christoffel (isOpen_extChartAt_target p)
        (fun a b => contDiffOn_metricInChart p a b) (fun _ hy => metricInChart_det_ne_zero p hy) k i j).contDiffAt
        ((isOpen_extChartAt_target p).mem_nhds hx₀t)).comp s (hc_on.contDiffAt (hV₀_open.mem_nhds hsV₀))
  let w : ℝ → Fin n → ℝ := fun r k =>
    deriv (fun t => coords p (γ t) (V t) k) r +
      ∑ i, ∑ j, christoffel (metricInChart p) k i j (extChartAt (𝓡 n) p (γ r)) *
        coords p (γ r) (velocity n γ r) i * coords p (γ r) (V r) j
  have hw_at : ∀ k, ContDiffAt ℝ ∞ (fun r => w r k) s := fun k =>
    (hdv_at k).add (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      ((hΓ_at k i j).mul ((contDiffOn_model_coord hvel_on i).contDiffAt (hV₀_open.mem_nhds hsV₀))).mul
        ((contDiffOn_model_coord hv_on j).contDiffAt (hV₀_open.mem_nhds hsV₀)))
  have hof : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
      (fun r => (⟨γ r, ofCoordsAt p (γ r) (w r)⟩ : TangentBundle (𝓡 n) M)) s :=
    contMDiffAt_ofCoordsAt p hγs hp hw_at
  have hev : (fun r => (⟨γ r, covDeriv γ V r⟩ : TangentBundle (𝓡 n) M)) =ᶠ[𝓝 s]
      fun r => (⟨γ r, ofCoordsAt p (γ r) (w r)⟩ : TangentBundle (𝓡 n) M) := by
    filter_upwards [hV₀_open.mem_nhds hsV₀] with r hr
    congr 1
    exact covDeriv_eq_inChart p (hγ.contMDiffAt (hU.mem_nhds hr.1))
      (hV.contMDiffAt (hU.mem_nhds hr.1)) hr.2
  exact (hof.congr_of_eventuallyEq hev).contMDiffWithinAt

-- Shift invariance for γ̃(s) = γ(a + s)
omit [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)] in
private lemma velocity_comp_add {γ : ℝ → M} (a s : ℝ)
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ (a + s)) :
    velocity n (fun r => γ (a + r)) s = velocity n γ (a + s) := by
  unfold velocity
  have hadd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r => a + r) s :=
    mdifferentiableAt_iff_differentiableAt.mpr ((differentiableAt_const a).add differentiableAt_id)
  have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (γ ∘ fun r => a + r) s (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ (a + s) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r => a + r) s (1 : ℝ)) := by
    rw [mfderiv_comp s (hγ.mdifferentiableAt infty_ne_zero) hadd]; rfl
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r => a + r) s (1 : ℝ) = (1 : ℝ) := by
    rw [mfderiv_eq_fderiv]
    have hd : HasDerivAt (fun r => a + r) (1 : ℝ) s := by
      simpa using (hasDerivAt_const s a).fun_add (hasDerivAt_id s)
    rw [hd.hasFDerivAt.fderiv]
    change (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (1 : ℝ)) (1 : ℝ) = 1
    simp
  change mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (γ ∘ fun r => a + r) s (1 : ℝ) = _
  rw [h1, h2]

omit [IsManifold (𝓡 n) ∞ M]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)] in
private lemma covDeriv_comp_add {γ : ℝ → M} {Y : (s : ℝ) → TangentSpace (𝓡 n) (γ s)}
    (a s : ℝ) (hγ : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ (a + s)) :
    covDeriv (fun r => γ (a + r)) (fun r => Y (a + r)) s = covDeriv γ Y (a + s) := by
  unfold covDeriv
  congr 1; funext k
  rw [velocity_comp_add a s hγ]
  congr 1
  exact deriv_comp_const_add (fun t => coords (γ (a + s)) (γ t) (Y t) k) a s

omit [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)] in
private lemma isUnitSpeedGeodesicOn_comp_add {γ : ℝ → M} (a : ℝ)
    (hγ : IsUnitSpeedGeodesicOn n γ Set.univ) :
    IsUnitSpeedGeodesicOn n (fun r => γ (a + r)) Set.univ := by
  have hγ_sm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ := contMDiffOn_univ.mp hγ.1
  have hadd_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun r : ℝ => a + r) :=
    contMDiff_iff_contDiff.mpr (contDiff_const.add contDiff_id)
  refine ⟨(hγ_sm.comp hadd_sm).contMDiffOn, fun s _ => ?_⟩
  have hvel : ∀ r, velocity n (fun t => γ (a + t)) r = velocity n γ (a + r) := fun r =>
    velocity_comp_add a r (hγ_sm (a + r))
  refine ⟨by rw [hvel s]; exact (hγ.2 (a + s) (Set.mem_univ _)).1, ?_⟩
  rw [covDeriv_congr_of_eventuallyEq (Eventually.of_forall hvel),
    covDeriv_comp_add a s (hγ_sm (a + s))]
  exact (hγ.2 (a + s) (Set.mem_univ _)).2

-- Parallel transport on a single chart subinterval
private lemma parallel_transport_on_chart (p : M) {γ : ℝ → M} {t₁ t₂ t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc t₁ t₂) (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ)
    (hsub : ∀ t ∈ Icc t₁ t₂, γ t ∈ (extChartAt (𝓡 n) p).source)
    (v₀ : TangentSpace (𝓡 n) (γ t₀)) :
    ∃ V : (s : ℝ) → TangentSpace (𝓡 n) (γ s),
      V t₀ = v₀ ∧
      ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun r => (⟨γ r, V r⟩ : TangentBundle (𝓡 n) M)) (Ioo t₁ t₂) ∧
      ∀ s ∈ Ioo t₁ t₂, covDeriv γ V s = 0 := by
  let V₀ := Set.univ ∩ γ ⁻¹' (extChartAt (𝓡 n) p).source
  have hV₀_open : IsOpen V₀ := hγ.continuous.isOpen_preimage _ (isOpen_extChartAt_source p) |> fun h =>
    isOpen_univ.inter h
  have hIcc_sub : Icc t₁ t₂ ⊆ V₀ := fun t ht => ⟨Set.mem_univ _, hsub t ht⟩
  have hc_on : ContDiffOn ℝ ∞ (fun r => extChartAt (𝓡 n) p (γ r)) V₀ := by
    have h1 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (extChartAt (𝓡 n) p) (chartAt (Model n) p).source :=
      contMDiffOn_extChartAt
    exact contMDiffOn_iff_contDiffOn.mp (h1.comp (hγ.contMDiffOn.mono inter_subset_left)
      fun _ hr => mem_chartAt_source_of_ext hr.2)
  have hvel_on : ContDiffOn ℝ ∞ (fun r => coords p (γ r) (velocity n γ r)) V₀ :=
    contDiffOn_coords_velocity p isOpen_univ hγ.contMDiffOn
  let Mmat : ℝ → Fin n → Fin n → ℝ := fun r k j =>
    -∑ i, christoffel (metricInChart p) k i j (extChartAt (𝓡 n) p (γ r)) *
      coords p (γ r) (velocity n γ r) i
  have hMmat_smooth : ∀ k j, ContDiffOn ℝ ∞ (fun r => Mmat r k j) (Icc t₁ t₂) := fun k j => by
    have hΓ : ∀ i, ContDiffOn ℝ ∞ (fun r => christoffel (metricInChart p) k i j (extChartAt (𝓡 n) p (γ r))) V₀ :=
      fun i => (contDiffOn_christoffel (isOpen_extChartAt_target p)
        (fun a b => contDiffOn_metricInChart p a b) (fun _ hy => metricInChart_det_ne_zero p hy) k i j).comp
        hc_on (fun _ hr => (extChartAt (𝓡 n) p).map_source hr.2)
    have hsum : ContDiffOn ℝ ∞ (fun r => Mmat r k j) V₀ :=
      (ContDiffOn.sum fun i _ => (hΓ i).mul (contDiffOn_model_coord hvel_on i)).neg
    exact hsum.mono hIcc_sub
  let A : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := fun r =>
    LinearMap.toContinuousLinearMap
      { toFun := fun x k => ∑ j, Mmat r k j * x j
        map_add' := fun x y => by ext k; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c x => by
          ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm, ← Finset.mul_sum] }
  have hA_smooth : ContDiffOn ℝ ∞ A (Icc t₁ t₂) := by
    let basisCLM : Fin n → Fin n → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := fun k j =>
      LinearMap.toContinuousLinearMap
        { toFun := fun x => Pi.single k (x j)
          map_add' := fun x y => by ext m; simp [Pi.single_apply]; split_ifs <;> ring
          map_smul' := fun c x => by ext m; simp [Pi.single_apply] }
    have hA_eq : A = fun r => ∑ k : Fin n, ∑ j : Fin n, Mmat r k j • basisCLM k j := by
      funext r; apply ContinuousLinearMap.ext; intro x; ext m
      simp [A, basisCLM, Finset.sum_apply, Pi.single_apply]
    rw [hA_eq]
    exact ContDiffOn.sum fun k _ => ContDiffOn.sum fun j _ => (hMmat_smooth k j).smul contDiffOn_const
  obtain ⟨α, hα0, hα_smooth, hα_deriv⟩ :=
    linear_ode_exists_smooth ht₀ hA_smooth (fun k => coords p (γ t₀) v₀ k)
  let V : (s : ℝ) → TangentSpace (𝓡 n) (γ s) := fun s => ofCoordsAt p (γ s) (α s)
  have hVt₀ : V t₀ = v₀ := by
    dsimp only [V]
    rw [hα0]
    exact ofCoordsAt_coords p (γ t₀) (hsub t₀ ht₀) v₀
  have hV_sm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun r => (⟨γ r, V r⟩ : TangentBundle (𝓡 n) M)) (Ioo t₁ t₂) := by
    intro s hs
    have hαs : ContDiffAt ℝ ∞ α s := hα_smooth.contDiffAt (Icc_mem_nhds hs.1 hs.2)
    have hcomp : ∀ k, ContDiffAt ℝ ∞ (fun r => α r k) s := fun k => by
      simpa [Function.comp_def] using (ContinuousLinearMap.proj (R := ℝ) k).contDiff.contDiffAt.comp s hαs
    exact (contMDiffAt_ofCoordsAt p (hγ s) (hsub s (Ioo_subset_Icc_self hs)) hcomp).contMDiffWithinAt
  refine ⟨V, hVt₀, hV_sm, fun s hs => ?_⟩
  rw [covDeriv_eq_inChart p (hγ s) (hV_sm.contMDiffAt (isOpen_Ioo.mem_nhds hs)) (hsub s (Ioo_subset_Icc_self hs))]
  have hzero : (fun k => deriv (fun r => coords p (γ r) (V r) k) s +
      ∑ i, ∑ j, christoffel (metricInChart p) k i j (extChartAt (𝓡 n) p (γ s)) *
        coords p (γ s) (velocity n γ s) i * coords p (γ s) (V s) j) = fun _ => 0 := by
    funext k
    have hev : (fun r => coords p (γ r) (V r) k) =ᶠ[𝓝 s] fun r => α r k := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
      dsimp only [V]
      rw [coords_ofCoordsAt p (γ r) (hsub r (Ioo_subset_Icc_self hr))]
    rw [hev.deriv_eq, coords_ofCoordsAt p (γ s) (hsub s (Ioo_subset_Icc_self hs))]
    have hd_at : HasDerivAt α (A s (α s)) s :=
      (hα_deriv s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have hdk : HasDerivAt (fun r => α r k) (A s (α s) k) s := by
      simpa [Function.comp_def] using (ContinuousLinearMap.proj (R := ℝ) k).hasFDerivAt.comp_hasDerivAt s hd_at
    rw [hdk.deriv]
    change (∑ j, (-∑ i, christoffel (metricInChart p) k i j (extChartAt (𝓡 n) p (γ s)) *
      coords p (γ s) (velocity n γ s) i) * α s j) +
      ∑ i, ∑ j, christoffel (metricInChart p) k i j (extChartAt (𝓡 n) p (γ s)) *
        coords p (γ s) (velocity n γ s) i * α s j = 0
    simp_rw [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
    ring
  rw [hzero, ofCoordsAt_zero]

-- Uniqueness of parallel transport on an open interval via metric compatibility
private lemma parallel_transport_unique {γ : ℝ → M} {a b t₀ : ℝ}
    {V₁ V₂ : (s : ℝ) → TangentSpace (𝓡 n) (γ s)}
    (ht₀ : t₀ ∈ Ioo a b) (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ)
    (hV₁ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun r => (⟨γ r, V₁ r⟩ : TangentBundle (𝓡 n) M)) (Ioo a b))
    (hV₂ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun r => (⟨γ r, V₂ r⟩ : TangentBundle (𝓡 n) M)) (Ioo a b))
    (hp₁ : ∀ s ∈ Ioo a b, covDeriv γ V₁ s = 0)
    (hp₂ : ∀ s ∈ Ioo a b, covDeriv γ V₂ s = 0)
    (heq₀ : V₁ t₀ = V₂ t₀) :
    ∀ s ∈ Ioo a b, V₁ s = V₂ s := by
  let D : (s : ℝ) → TangentSpace (𝓡 n) (γ s) := fun s => V₁ s - V₂ s
  have hD : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun r => (⟨γ r, D r⟩ : TangentBundle (𝓡 n) M)) (Ioo a b) :=
    contMDiffOn_vec_sub isOpen_Ioo hγ.contMDiffOn hV₁ hV₂
  let f : ℝ → ℝ := fun r => inner ℝ (D r) (D r)
  have hf_deriv : ∀ s ∈ Ioo a b, HasDerivAt f 0 s := fun s hs => by
    have hd := hasDerivAt_inner (hγ s) (hD.contMDiffAt (isOpen_Ioo.mem_nhds hs))
      (hD.contMDiffAt (isOpen_Ioo.mem_nhds hs))
    have hcov0 : covDeriv γ D s = 0 := by
      dsimp only [D]
      rw [covDeriv_sub (hγ s) (hV₁.contMDiffAt (isOpen_Ioo.mem_nhds hs))
        (hV₂.contMDiffAt (isOpen_Ioo.mem_nhds hs)), hp₁ s hs, hp₂ s hs, sub_self]
    rw [hcov0, inner_zero_left, inner_zero_right, add_zero] at hd
    exact hd
  have hf_const : ∀ s ∈ Ioo a b, f s = f t₀ := fun s hs => by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t₀) (b := s)
      (fun r hr => hf_deriv r (by
        rw [mem_uIcc] at hr
        rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [hs.1, hs.2, ht₀.1, ht₀.2]))
      intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at hftc
    linarith
  intro s hs
  have hf0 : f s = 0 := by
    rw [hf_const s hs]; dsimp only [f, D]; rw [heq₀, sub_self, inner_zero_left]
  have hnorm0 : ‖V₁ s - V₂ s‖ = 0 := by
    have : ‖V₁ s - V₂ s‖ ^ 2 = 0 := by rwa [← real_inner_self_eq_norm_sq]
    exact sq_eq_zero_iff.mp this
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

-- Global parallel transport on an open interval containing [-1, L + 1]
private lemma parallel_transport_global {γ : ℝ → M} {L : ℝ} (hL : 0 < L)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ) (v₀ : TangentSpace (𝓡 n) (γ (-1))) :
    ∃ (ε : ℝ) (V : (s : ℝ) → TangentSpace (𝓡 n) (γ s)),
      0 < ε ∧ V (-1) = v₀ ∧
      ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun r => (⟨γ r, V r⟩ : TangentBundle (𝓡 n) M))
        (Ioo (-1 - ε) (L + 1 + ε)) ∧
      ∀ s ∈ Ioo (-1 - ε) (L + 1 + ε), covDeriv γ V s = 0 := by
  -- Lebesgue number lemma on [-2, L + 2]
  have hcov : Icc (-2 : ℝ) (L + 2) ⊆ ⋃ p : M, γ ⁻¹' (extChartAt (𝓡 n) p).source := fun t _ =>
    Set.mem_iUnion.mpr ⟨γ t, mem_extChartAt_source (γ t)⟩
  obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := (-2 : ℝ)) (b := L + 2))
    (fun p => hγ.continuous.isOpen_preimage _ (isOpen_extChartAt_source p)) hcov
  -- Choose N ≥ 1 with h = (L + 2) / N < min (δ / 4) (1 / 2)
  let m : ℝ := min (δ / 4) (1 / 2)
  have hm_pos : 0 < m := lt_min (by linarith) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt ((L + 2) / m)
  have hN_pos : (0 : ℝ) < N := lt_trans (div_pos (by linarith) hm_pos) hN
  let h : ℝ := (L + 2) / (N : ℝ)
  have hh_pos : 0 < h := div_pos (by linarith) hN_pos
  have hh_lt : h < m := (div_lt_iff₀ hN_pos).mpr ((div_lt_iff₀ hm_pos).mp hN |> fun h1 => by linarith)
  have hh_δ : h < δ / 4 := lt_of_lt_of_le hh_lt (min_le_left _ _)
  have hh_half : h < 1 / 2 := lt_of_lt_of_le hh_lt (min_le_right _ _)
  let pt : ℕ → ℝ := fun k => -1 + (k : ℝ) * h
  have hchart : ∀ k : ℕ, k ≤ N → ∃ p : M, ∀ t ∈ Icc (pt k - h / 2) (pt k + 3 * h / 2),
      γ t ∈ (extChartAt (𝓡 n) p).source := by
    intro k hk
    have hpt_mem : pt k ∈ Icc (-2 : ℝ) (L + 2) := by
      have hkN : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk
      have hkh : (k : ℝ) * h ≤ L + 2 := by
        calc (k : ℝ) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right hkN hh_pos.le
          _ = L + 2 := mul_div_cancel₀ (L + 2) hN_pos.ne'
      exact ⟨by dsimp [pt]; nlinarith [Nat.cast_nonneg (α := ℝ) k], by dsimp [pt]; linarith⟩
    obtain ⟨p, hp⟩ := hleb (pt k) hpt_mem
    refine ⟨p, fun t ht => hp ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, hh_δ]
  -- Induct on k ≤ N
  have hind : ∀ k : ℕ, k ≤ N → ∃ V : (s : ℝ) → TangentSpace (𝓡 n) (γ s),
      V (-1) = v₀ ∧
      ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun r => (⟨γ r, V r⟩ : TangentBundle (𝓡 n) M))
        (Ioo (-1 - h / 2) (pt k + h / 2)) ∧
      ∀ s ∈ Ioo (-1 - h / 2) (pt k + h / 2), covDeriv γ V s = 0 := by
    intro k
    induction k with
    | zero =>
      intro h0
      obtain ⟨p, hp⟩ := hchart 0 h0
      have hpt0 : pt 0 = -1 := by simp [pt]
      have hmem : (-1 : ℝ) ∈ Icc (pt 0 - h / 2) (pt 0 + 3 * h / 2) := ⟨by linarith, by linarith⟩
      obtain ⟨V, hV0, hVsm, hVpar⟩ := parallel_transport_on_chart p hmem hγ hp v₀
      have hsub : Ioo (-1 - h / 2) (pt 0 + h / 2) ⊆ Ioo (pt 0 - h / 2) (pt 0 + 3 * h / 2) :=
        fun s hs => ⟨by linarith [hs.1, hpt0], by linarith [hs.2, hpt0]⟩
      exact ⟨V, hV0, hVsm.mono hsub, fun s hs => hVpar s (hsub hs)⟩
    | succ k ih =>
      intro hk1
      have hk : k ≤ N := Nat.le_of_succ_le hk1
      obtain ⟨V_prev, hV0, hVsm_prev, hVpar_prev⟩ := ih hk
      obtain ⟨p, hp⟩ := hchart k hk
      have hpt_succ : pt (k + 1) = pt k + h := by
        dsimp only [pt]; push_cast; ring
      have hmem_k : pt k ∈ Icc (pt k - h / 2) (pt k + 3 * h / 2) := ⟨by linarith, by linarith⟩
      obtain ⟨V_new, hVnew0, hVsm_new, hVpar_new⟩ := parallel_transport_on_chart p hmem_k hγ hp (V_prev (pt k))
      have hov_sub_prev : Ioo (pt k - h / 2) (pt k + h / 2) ⊆ Ioo (-1 - h / 2) (pt k + h / 2) :=
        fun s hs => ⟨by dsimp [pt] at hs; nlinarith [Nat.cast_nonneg (α := ℝ) k, hs.1], hs.2⟩
      have hov_sub_new : Ioo (pt k - h / 2) (pt k + h / 2) ⊆ Ioo (pt k - h / 2) (pt k + 3 * h / 2) :=
        fun s hs => ⟨hs.1, by linarith [hs.2]⟩
      have hagree : ∀ s ∈ Ioo (pt k - h / 2) (pt k + h / 2), V_prev s = V_new s :=
        parallel_transport_unique ⟨by linarith, by linarith⟩ hγ
          (hVsm_prev.mono hov_sub_prev) (hVsm_new.mono hov_sub_new)
          (fun s hs => hVpar_prev s (hov_sub_prev hs))
          (fun s hs => hVpar_new s (hov_sub_new hs)) hVnew0.symm
      let V : (s : ℝ) → TangentSpace (𝓡 n) (γ s) := fun s =>
        if s < pt k + h / 4 then V_prev s else V_new s
      have hV_m1 : V (-1) = v₀ := by
        have hlt : (-1 : ℝ) < pt k + h / 4 := by
          dsimp [pt]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
        simp [V, hlt, hV0]
      have hev_left : ∀ s ∈ Ioo (-1 - h / 2) (pt k + h / 4),
          (fun r => (⟨γ r, V r⟩ : TangentBundle (𝓡 n) M)) =ᶠ[𝓝 s]
            fun r => (⟨γ r, V_prev r⟩ : TangentBundle (𝓡 n) M) := fun s hs => by
        filter_upwards [isOpen_Iio.mem_nhds hs.2] with r hr
        dsimp only [V]; rw [if_pos (Set.mem_Iio.mp hr)]
      have hev_right : ∀ s ∈ Ioo (pt k - h / 2) (pt (k + 1) + h / 2),
          (fun r => (⟨γ r, V r⟩ : TangentBundle (𝓡 n) M)) =ᶠ[𝓝 s]
            fun r => (⟨γ r, V_new r⟩ : TangentBundle (𝓡 n) M) := fun s hs => by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
        dsimp only [V]
        split_ifs with hlt
        · rw [hagree r ⟨hr.1, by linarith⟩]
        · rfl
      refine ⟨V, hV_m1, ?_, ?_⟩
      · intro s hs
        by_cases hlt : s < pt k + h / 4
        · have hs_prev : s ∈ Ioo (-1 - h / 2) (pt k + h / 2) := ⟨hs.1, by linarith⟩
          exact ((hVsm_prev.contMDiffAt (isOpen_Ioo.mem_nhds hs_prev)).congr_of_eventuallyEq
            (hev_left s ⟨hs.1, hlt⟩)).contMDiffWithinAt
        · have hs_new : s ∈ Ioo (pt k - h / 2) (pt k + 3 * h / 2) :=
            ⟨by linarith, by linarith [hs.2, hpt_succ]⟩
          exact ((hVsm_new.contMDiffAt (isOpen_Ioo.mem_nhds hs_new)).congr_of_eventuallyEq
            (hev_right s ⟨by linarith, hs.2⟩)).contMDiffWithinAt
      · intro s hs
        by_cases hlt : s < pt k + h / 4
        · have hs_prev : s ∈ Ioo (-1 - h / 2) (pt k + h / 2) := ⟨hs.1, by linarith⟩
          have hevV : ∀ᶠ r in 𝓝 s, V r = V_prev r := by
            filter_upwards [isOpen_Iio.mem_nhds hlt] with r hr
            dsimp only [V]; rw [if_pos (Set.mem_Iio.mp hr)]
          rw [covDeriv_congr_of_eventuallyEq hevV]
          exact hVpar_prev s hs_prev
        · have hs_new : s ∈ Ioo (pt k - h / 2) (pt k + 3 * h / 2) :=
            ⟨by linarith, by linarith [hs.2, hpt_succ]⟩
          have hevV : ∀ᶠ r in 𝓝 s, V r = V_new r := by
            filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, hs.2⟩ : s ∈ Ioo (pt k - h / 2) (pt (k + 1) + h / 2))] with r hr
            dsimp only [V]
            split_ifs with hrlt
            · exact hagree r ⟨hr.1, by linarith⟩
            · rfl
          rw [covDeriv_congr_of_eventuallyEq hevV]
          exact hVpar_new s hs_new
  obtain ⟨V, hV0, hVsm, hVpar⟩ := hind N le_rfl
  have hptN : pt N = L + 1 := by
    dsimp only [pt, h]
    rw [mul_div_cancel₀ (L + 2) hN_pos.ne']; ring
  rw [hptN] at hVsm hVpar
  exact ⟨h / 2, V, by linarith, hV0, hVsm, hVpar⟩

-- Parallel orthonormal frame along γ on Ioo (-1) (L + 1)
private lemma parallel_orthonormal_frame {γ : ℝ → M} {L : ℝ} (hn : 0 < n) (hL : 0 < L)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ) :
    ∃ E : Fin n → (s : ℝ) → TangentSpace (𝓡 n) (γ s),
      (∀ a, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun r => (⟨γ r, E a r⟩ : TangentBundle (𝓡 n) M))
        (Ioo (-1) (L + 1))) ∧
      (∀ a, ∀ s ∈ Ioo (-1) (L + 1), covDeriv γ (E a) s = 0) ∧
      (∀ s ∈ Ioo (-1) (L + 1), ∀ a b, inner ℝ (E a s) (E b s) = if a = b then 1 else 0) ∧
      (∀ s ∈ Ioo (-1) (L + 1), ∀ v : TangentSpace (𝓡 n) (γ s),
        v = ∑ a : Fin n, inner ℝ v (E a s) • E a s) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : ∀ p : M, FiniteDimensional ℝ (TangentSpace (𝓡 n) p) := fun _ =>
    inferInstanceAs (FiniteDimensional ℝ (Model n))
  have hfin : ∀ p : M, Module.finrank ℝ (TangentSpace (𝓡 n) p) = n := fun _ =>
    finrank_euclideanSpace_fin
  let e₀ : Fin n → TangentSpace (𝓡 n) (γ (-1)) :=
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) (γ (-1)))).reindex (finCongr (hfin (γ (-1))))
  have he₀_orth : ∀ a b, inner ℝ (e₀ a) (e₀ b) = if a = b then 1 else 0 := fun a b => by
    have ho := ((stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) (γ (-1)))).reindex
      (finCongr (hfin (γ (-1))))).orthonormal
    exact orthonormal_iff_ite.mp ho a b
  have hex : ∀ a : Fin n, ∃ (ε : ℝ) (V : (s : ℝ) → TangentSpace (𝓡 n) (γ s)),
      0 < ε ∧ V (-1) = e₀ a ∧
      ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun r => (⟨γ r, V r⟩ : TangentBundle (𝓡 n) M))
        (Ioo (-1 - ε) (L + 1 + ε)) ∧
      ∀ s ∈ Ioo (-1 - ε) (L + 1 + ε), covDeriv γ V s = 0 := fun a =>
    parallel_transport_global hL hγ (e₀ a)
  choose ε E hε_pos hE0 hE_sm hE_par using hex
  have hinner_const : ∀ a b, ∀ s ∈ Ioo (-1) (L + 1), inner ℝ (E a s) (E b s) = if a = b then 1 else 0 := by
    intro a b
    let δ := min (ε a) (ε b)
    have hδ_pos : 0 < δ := lt_min (hε_pos a) (hε_pos b)
    let Uab := Ioo (-1 - δ) (L + 1 + δ)
    have hUa : Uab ⊆ Ioo (-1 - ε a) (L + 1 + ε a) := fun r hr =>
      ⟨by linarith [hr.1, min_le_left (ε a) (ε b)], by linarith [hr.2, min_le_left (ε a) (ε b)]⟩
    have hUb : Uab ⊆ Ioo (-1 - ε b) (L + 1 + ε b) := fun r hr =>
      ⟨by linarith [hr.1, min_le_right (ε a) (ε b)], by linarith [hr.2, min_le_right (ε a) (ε b)]⟩
    have hd : ∀ r ∈ Uab, HasDerivAt (fun t => inner ℝ (E a t) (E b t)) 0 r := fun r hr => by
      have h := hasDerivAt_inner (hγ r)
        ((hE_sm a).contMDiffAt (isOpen_Ioo.mem_nhds (hUa hr)))
        ((hE_sm b).contMDiffAt (isOpen_Ioo.mem_nhds (hUb hr)))
      rw [hE_par a r (hUa hr), hE_par b r (hUb hr), inner_zero_left, inner_zero_right, add_zero] at h
      exact h
    have hm1 : (-1 : ℝ) ∈ Uab := ⟨by linarith, by linarith⟩
    intro s hs
    have hsU : s ∈ Uab := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hconst : inner ℝ (E a s) (E b s) = inner ℝ (E a (-1)) (E b (-1)) := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := s)
        (fun r hr => hd r (by
          rw [mem_uIcc] at hr
          rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [hs.1, hs.2, hδ_pos]))
        intervalIntegrable_const
      simp only [intervalIntegral.integral_zero] at hftc
      linarith
    rw [hconst, hE0 a, hE0 b, he₀_orth a b]
  have hsub_a : ∀ a, Ioo (-1 : ℝ) (L + 1) ⊆ Ioo (-1 - ε a) (L + 1 + ε a) := fun a s hs =>
    ⟨by linarith [hs.1, hε_pos a], by linarith [hs.2, hε_pos a]⟩
  refine ⟨E, fun a => (hE_sm a).mono (hsub_a a), fun a s hs => hE_par a s (hsub_a a hs),
    fun s hs a b => hinner_const a b s hs, fun s hs v => ?_⟩
  have horth : Orthonormal ℝ (fun a => E a s) := orthonormal_iff_ite.mpr (hinner_const · · s hs)
  have hspan : Submodule.span ℝ (Set.range (fun a => E a s)) = ⊤ :=
    horth.linearIndependent.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, hfin (γ s)])
  let w : TangentSpace (𝓡 n) (γ s) := v - ∑ a : Fin n, inner ℝ v (E a s) • E a s
  have hwort : ∀ b : Fin n, inner ℝ w (E b s) = 0 := fun b => by
    dsimp only [w]
    rw [inner_sub_left, sum_inner]
    simp_rw [real_inner_smul_left, hinner_const _ b s hs]
    simp
  have hw_mem : w ∈ Submodule.span ℝ (Set.range (fun a => E a s)) := by rw [hspan]; trivial
  have hww : inner ℝ w w = 0 := by
    refine Submodule.span_induction (p := fun z _ => inner ℝ w z = 0) ?_ ?_ ?_ ?_ hw_mem
    · rintro z ⟨b, rfl⟩; exact hwort b
    · exact inner_zero_right w
    · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
    · intro c x _ hx; rw [real_inner_smul_right, hx, mul_zero]
  have hw0 : w = 0 := by
    have : ‖w‖ ^ 2 = 0 := by rwa [← real_inner_self_eq_norm_sq]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
  exact sub_eq_zero.mp hw0

-- ============================================================================
-- Section 5: Main Proof of H1 and OMA.solution
-- ============================================================================

private lemma H1_proof : OMA.R_gromov_conjugate_radius_scalar_curvature_bound_R1.H1 := by
  intro n hn3 M _ _ _ _ _ _ _ _ _ L hL hno γ hγ_geo a Y hY_sm hYa hYaL
  let γs : ℝ → M := fun s => γ (a + s)
  let Ys : (s : ℝ) → TangentSpace (𝓡 n) (γs s) := fun s => Y (a + s)
  have hγ_sm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ := contMDiffOn_univ.mp hγ_geo.1
  have hγs_geo : IsUnitSpeedGeodesicOn n γs Set.univ := isUnitSpeedGeodesicOn_comp_add a hγ_geo
  have hγs_sm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ γs := contMDiffOn_univ.mp hγs_geo.1
  have hadd_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun r : ℝ => a + r) :=
    contMDiff_iff_contDiff.mpr (contDiff_const.add contDiff_id)
  have hYs_sm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun s => (⟨γs s, Ys s⟩ : TangentBundle (𝓡 n) M)) :=
    hY_sm.comp hadd_sm
  -- Build parallel orthonormal frame E along γs on Ioo (-1) (L + 1)
  obtain ⟨E, hE_sm, hE_par, hE_orth, hE_exp⟩ := parallel_orthonormal_frame (by omega : 0 < n) hL hγs_sm
  let K : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s =>
    Matrix.of fun c d => inner ℝ (curvature (γs s) (E d s) (velocity n γs s) (velocity n γs s)) (E c s)
  have hK_smooth : ∀ c d, ContDiffOn ℝ ∞ (fun s => K s c d) (Ioo (-1) (L + 1)) := fun c d =>
    contDiffOn_curvature_inner isOpen_Ioo hγs_sm.contMDiffOn (hE_sm d) (hE_sm c)
  have hK_symm : ∀ s ∈ Ioo (-1) (L + 1), ∀ c d, K s c d = K s d c := fun s _ c d => by
    dsimp only [K]; simp only [Matrix.of_apply]
    rw [curvature_symm, real_inner_comm]
  let y : ℝ → (Fin n → ℝ) := fun s c => inner ℝ (Ys s) (E c s)
  have hy_smooth : ∀ c, ContDiffOn ℝ ∞ (fun s => y s c) (Ioo (-1) (L + 1)) := fun c =>
    contMDiffOn_iff_contDiffOn.mp (ContMDiffOn.inner_bundle hYs_sm.contMDiffOn (hE_sm c))
  have hy0 : ∀ c, y 0 c = 0 := fun c => by
    have hYs0 : Ys 0 = 0 := by
      change (Y (a + 0) : Model n) = (0 : Model n)
      rw [add_zero]; exact hYa
    dsimp only [y]; rw [hYs0, inner_zero_left]
  have hyL : ∀ c, y L c = 0 := fun c => by
    dsimp only [y, Ys]; rw [hYaL, inner_zero_left]
  -- No conjugate points on (0, L] implies no nontrivial matrix Jacobi solution
  have hno_conj : ∀ t ∈ Ioc 0 L, ∀ j : ℝ → (Fin n → ℝ),
      (∀ c, ContDiffOn ℝ ∞ (fun s => j s c) (Ioo (-1 / 2) (L + 1 / 2))) →
      (∀ s ∈ Ioo (-1 / 2) (L + 1 / 2), ∀ c,
        deriv (deriv (fun r => j r c)) s + ∑ d, K s c d * j s d = 0) →
      (∀ c, j 0 c = 0) → (∀ c, j t c = 0) → ∀ s ∈ Icc 0 t, ∀ c, j s c = 0 := by
    intro t ht j hj_sm hj_ode hj0 hjt
    let Uj := Ioo (-1 / 2 : ℝ) (L + 1 / 2)
    have hUj_sub : Uj ⊆ Ioo (-1 : ℝ) (L + 1) := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    let J : (s : ℝ) → TangentSpace (𝓡 n) (γs s) := fun s => ∑ c : Fin n, j s c • E c s
    have hJ_sm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun r => (⟨γs r, J r⟩ : TangentBundle (𝓡 n) M)) Uj :=
      contMDiffOn_vec_sum Finset.univ isOpen_Ioo hγs_sm.contMDiffOn fun c _ =>
        contMDiffOn_vec_smul isOpen_Ioo hγs_sm.contMDiffOn (hj_sm c) ((hE_sm c).mono hUj_sub)
    have hDJ : ∀ s ∈ Uj, covDeriv γs J s = ∑ c : Fin n, deriv (fun r => j r c) s • E c s := by
      intro s hs
      dsimp only [J]
      rw [covDeriv_sum Finset.univ isOpen_Ioo hs hγs_sm.contMDiffOn fun c _ =>
        contMDiffOn_vec_smul isOpen_Ioo hγs_sm.contMDiffOn (hj_sm c) ((hE_sm c).mono hUj_sub)]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [covDeriv_smul_fun (hγs_sm s)
        (((hj_sm c).contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt infty_ne_zero)
        ((hE_sm c).contMDiffAt (isOpen_Ioo.mem_nhds (hUj_sub hs))),
        hE_par c s (hUj_sub hs), smul_zero, add_zero]
    have hdj_sm : ∀ c, ContDiffOn ℝ ∞ (fun s => deriv (fun r => j r c) s) Uj := fun c =>
      ((hj_sm c).fderiv_of_isOpen isOpen_Ioo infty_add_one_le |>.clm_apply contDiffOn_const).congr
        fun r hr => (((hj_sm c).contDiffAt (isOpen_Ioo.mem_nhds hr)).differentiableAt infty_ne_zero).hasFDerivAt.hasDerivAt.deriv
    have hD2J : ∀ s ∈ Uj, covDeriv γs (covDeriv γs J) s =
        ∑ c : Fin n, deriv (deriv (fun r => j r c)) s • E c s := by
      intro s hs
      have hev : ∀ᶠ r in 𝓝 s, covDeriv γs J r = ∑ c : Fin n, deriv (fun t => j t c) r • E c r := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr; exact hDJ r hr
      rw [covDeriv_congr_of_eventuallyEq hev,
        covDeriv_sum Finset.univ isOpen_Ioo hs hγs_sm.contMDiffOn fun c _ =>
          contMDiffOn_vec_smul isOpen_Ioo hγs_sm.contMDiffOn (hdj_sm c) ((hE_sm c).mono hUj_sub)]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [covDeriv_smul_fun (hγs_sm s)
        (((hdj_sm c).contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt infty_ne_zero)
        ((hE_sm c).contMDiffAt (isOpen_Ioo.mem_nhds (hUj_sub hs))),
        hE_par c s (hUj_sub hs), smul_zero, add_zero]
    have hJ_jac : IsJacobiFieldOn γs J Uj := by
      refine ⟨hJ_sm, fun s hs => ?_⟩
      rw [hE_exp s (hUj_sub hs) (covDeriv γs (covDeriv γs J) s +
        curvature (γs s) (J s) (velocity n γs s) (velocity n γs s))]
      refine Finset.sum_eq_zero fun c _ => ?_
      have hcoord0 : inner ℝ (covDeriv γs (covDeriv γs J) s +
          curvature (γs s) (J s) (velocity n γs s) (velocity n γs s)) (E c s) = 0 := by
        rw [inner_add_left, hD2J s hs, sum_inner]
        have ht1 : ∑ d : Fin n, inner ℝ (deriv (deriv (fun r => j r d)) s • E d s) (E c s) =
            deriv (deriv (fun r => j r c)) s := by
          simp_rw [real_inner_smul_left, hE_orth s (hUj_sub hs) _ c]; simp
        have ht2 : inner ℝ (curvature (γs s) (J s) (velocity n γs s) (velocity n γs s)) (E c s) =
            ∑ d : Fin n, K s c d * j s d := by
          dsimp only [J]
          rw [curvature_sum_left, sum_inner]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [curvature_smul_left, real_inner_smul_left]
          dsimp only [K]; simp only [Matrix.of_apply]; ring
        rw [ht1, ht2]
        exact hj_ode s hs c
      rw [hcoord0, zero_smul]
    have hJ0 : J 0 = 0 := by dsimp only [J]; simp [hj0]
    have hJt : J t = 0 := by dsimp only [J]; simp [hjt]
    have hJ_zero : ∀ s ∈ Icc 0 t, J s = 0 := by
      by_contra hne
      simp only [not_forall] at hne
      obtain ⟨s₀, hs₀, hJs₀⟩ := hne
      exact hno t ht.1 ht.2 ⟨Uj, γs, J, isOpen_Ioo,
        fun r hr => ⟨by linarith [hr.1], by linarith [hr.2, ht.2]⟩,
        ⟨hγs_geo.1.mono (Set.subset_univ _), fun r _ => hγs_geo.2 r (Set.mem_univ _)⟩,
        hJ_jac, hJ0, hJt, s₀, hs₀, hJs₀⟩
    intro s hs c
    have hsU : s ∈ Ioo (-1 : ℝ) (L + 1) := ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩
    have hinner := congrArg (fun v => inner ℝ v (E c s)) (hJ_zero s hs)
    dsimp only [J] at hinner
    rw [sum_inner, inner_zero_left] at hinner
    simp_rw [real_inner_smul_left, hE_orth s hsU _ c] at hinner
    simpa using hinner
  -- Apply the matrix index inequality!
  have hineq := matrix_index_inequality hL K hK_smooth hK_symm y hy_smooth hy0 hyL hno_conj
  -- Rewrite the geometric integral into the matrix integral via shift + orthonormal frame
  have hshift : ∫ s in a..(a + L), (‖covDeriv γ Y s‖ ^ 2 -
      inner ℝ (curvature (γ s) (Y s) (velocity n γ s) (velocity n γ s)) (Y s)) =
      ∫ s in (0 : ℝ)..L, (‖covDeriv γs Ys s‖ ^ 2 -
        inner ℝ (curvature (γs s) (Ys s) (velocity n γs s) (velocity n γs s)) (Ys s)) := by
    have h1 := intervalIntegral.integral_comp_add_left
      (fun s => ‖covDeriv γ Y s‖ ^ 2 -
        inner ℝ (curvature (γ s) (Y s) (velocity n γ s) (velocity n γ s)) (Y s)) a (a := 0) (b := L)
    rw [add_zero] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr fun s _ => ?_
    dsimp only [γs, Ys]
    rw [covDeriv_comp_add a s (hγ_sm (a + s)), velocity_comp_add a s (hγ_sm (a + s))]
  rw [hshift]
  refine le_trans hineq (le_of_eq (intervalIntegral.integral_congr fun s hs => ?_))
  rw [Set.uIcc_of_le hL.le] at hs
  have hsU : s ∈ Ioo (-1 : ℝ) (L + 1) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hdy : ∀ c, deriv (fun r => y r c) s = inner ℝ (covDeriv γs Ys s) (E c s) := fun c => by
    have hd := hasDerivAt_inner (hγs_sm s) (hYs_sm s)
      ((hE_sm c).contMDiffAt (isOpen_Ioo.mem_nhds hsU))
    rw [hE_par c s hsU, inner_zero_right, add_zero] at hd
    exact hd.deriv
  have hnorm_sq : ‖covDeriv γs Ys s‖ ^ 2 = ∑ c : Fin n, (deriv (fun r => y r c) s) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [hE_exp s hsU (covDeriv γs Ys s)]
    simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      hE_orth s hsU]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [hdy c, sq]
  have hcurv_eq : inner ℝ (curvature (γs s) (Ys s) (velocity n γs s) (velocity n γs s)) (Ys s) =
      ∑ c : Fin n, ∑ d : Fin n, K s c d * y s c * y s d := by
    conv_lhs => rw [hE_exp s hsU (Ys s)]
    rw [curvature_sum_left, sum_inner]
    simp_rw [inner_sum, curvature_smul_left, real_inner_smul_left, real_inner_smul_right]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    dsimp only [K, y]; simp only [Matrix.of_apply]; ring
  rw [hnorm_sq, hcurv_eq]

end Glue

end OMA.P_gromov_R1_H1

theorem OMA.solution : OMA.R_gromov_conjugate_radius_scalar_curvature_bound_R1.H1 :=
  OMA.P_gromov_R1_H1.H1_proof
