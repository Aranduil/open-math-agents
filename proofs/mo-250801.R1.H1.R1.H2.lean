import OMAReductions.R_mo_250801_R1_H1_R1

/-!
# Park's entangled equation at the parity exception for k = 8

Step mo-250801.R1.H1.R1.H2. Credit to Justin Dehorty (@jdehorty) with Codex.
Poo-Sung Park, Solvability of some entangled Diophantine equations,
Bull. Korean Math. Soc. 51 (2014), 1369–1374, and
https://mathoverflow.net/questions/250801
Formal statement by @jarrettbranch. Reductions by @KoaOkano (PR 115088)
and Moussa El Najmi (@moussan, PR 337336). We use the latter's eight_split
and sq_emod_two. Ho2ru's 16 December 2026 14:41 note on the parent
motivated the use of integral frames through a Gaussian argument for k = 4.
The quadratic weight is H. F. Blichfeldt's sphere packing bound,
Math. Ann. 101 (1929), 605–608, https://doi.org/10.1007/BF01454863.

The Number Rosette method keeps a root orientation through a norm lift,
as in the author's MO 185469 proof (PR 385524). Here the choice of a root
of −2 fixes a linear condition on four coordinates. The p−1 nonzero
parameters of a family of integral lattices track this same orientation.
If the required parity is missing, each parameter supplies a unique marked
point. Independent sign changes of two blocks put the points in groups
of four, impossible for p ≡ 3 mod 8. Quaternion multiplication then
carries the linear condition to a divisible pair with the required parity.

The argument proves the parity case for every c ≡ 2 mod 4. It makes
no use of the squarefreeness or prime divisor hypotheses on c.
-/

/-! Blichfeldt's quadratic weight bound for lattices in ranks one through seven. -/

namespace ParkBall

open MeasureTheory Metric Module Set
open scoped RealInnerProductSpace

section Weight

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Summing the separation inequalities over *ordered* pairs retains the nonnegative
    squared norm of the sum, including the contribution of all diagonal pairs. -/
theorem sum_deficit_le (v : ι → E) (hsep : ∀ i j, i ≠ j → 2 ≤ ‖v i - v j‖ ^ 2)
    (s : Finset ι) : ∑ i ∈ s, (1 - ‖v i‖ ^ 2) ≤ 1 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  let d : ι → ℝ := fun i ↦ 1 - ‖v i‖ ^ 2
  have hrow (i : ι) (hi : i ∈ s) :
      (s.card : ℝ) * d i + (∑ j ∈ s, d j) + 2 * ⟪v i, ∑ j ∈ s, v j⟫ ≤ 2 := by
    have hp (j : ι) (_ : j ∈ s) :
        d i + d j + 2 * ⟪v i, v j⟫ ≤ if j = i then 2 else 0 := by
      unfold d
      by_cases h : j = i
      · subst j
        rw [if_pos rfl, real_inner_self_eq_norm_sq]
        linarith
      · rw [if_neg h]
        have hd := hsep i j (Ne.symm h)
        rw [norm_sub_sq_real] at hd
        linarith
    have hsum := Finset.sum_le_sum hp
    simpa only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      ← inner_sum, Finset.sum_ite_eq', if_pos hi] using hsum
  have h := Finset.sum_le_sum hrow
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    ← sum_inner, real_inner_self_eq_norm_sq] at h
  have hpos : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hs
  change ∑ i ∈ s, d i ≤ 1
  apply le_of_mul_le_mul_left _ hpos
  linarith [sq_nonneg ‖∑ i ∈ s, v i‖]

/-- Blichfeldt's weight, normalized to vanish at distance one. -/
noncomputable def weight (x : E) : ℝ := max (1 - ‖x‖ ^ 2) 0

theorem sum_weight_le (v : ι → E) (hsep : ∀ i j, i ≠ j → 2 ≤ ‖v i - v j‖ ^ 2)
    (s : Finset ι) : ∑ i ∈ s, weight (v i) ≤ 1 := by
  convert sum_deficit_le v hsep (s.filter fun i ↦ 0 ≤ 1 - ‖v i‖ ^ 2) using 1
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  unfold weight
  split
  · exact max_eq_left ‹_›
  · exact max_eq_right (le_of_not_ge ‹_›)

end Weight

section Bound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

lemma weight_integrable : Integrable weight μ := by
  apply Continuous.integrable_of_hasCompactSupport
  · unfold weight
    fun_prop
  · apply HasCompactSupport.intro' (isCompact_closedBall (0 : E) 1) isClosed_closedBall
    intro x hx
    simp only [mem_closedBall, dist_zero_right, not_le] at hx
    exact max_eq_right (by nlinarith)

/-- Integrate finite translate sums first. Their integral is bounded by the measure
    of the fundamental domain uniformly in the chosen finite subset of the lattice. -/
theorem integral_le_covolume (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hmin : ∀ x ∈ L, x ≠ 0 → 2 ≤ ‖x‖ ^ 2) :
    ∫ x, weight x ∂μ ≤ ZLattice.covolume L μ := by
  let b := Free.chooseBasis ℤ L
  let F := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)
  have hF : IsAddFundamentalDomain L F μ := ZLattice.isAddFundamentalDomain b μ
  have hfin : μ F < ⊤ := (ZSpan.fundamentalDomain_isBounded _).measure_lt_top
  have : MeasurableVAdd L E := (inferInstance : MeasurableVAdd L.toAddSubgroup E)
  have : VAddInvariantMeasure L E μ := (inferInstance : VAddInvariantMeasure L.toAddSubgroup E μ)
  rw [hF.integral_eq_tsum'' weight (weight_integrable μ),
    ZLattice.covolume_eq_measure_fundamentalDomain L μ hF]
  apply Real.tsum_le_of_sum_le
  · intro z
    exact integral_nonneg fun _ ↦ le_max_right _ _
  intro s
  have hi (z : L) (_ : z ∈ s) : Integrable (fun x : E ↦ weight (z +ᵥ x)) (μ.restrict F) :=
    ((weight_integrable μ).comp_add_left (z : E)).restrict
  rw [← integral_finsetSum s hi]
  calc
    _ ≤ ∫ _x in F, (1 : ℝ) ∂μ := by
      apply integral_mono (integrable_finsetSum s hi) (integrableOn_const hfin.ne)
      intro x
      apply sum_weight_le (fun z : L ↦ (z : E) + x)
      intro i j hij
      rw [add_sub_add_right_eq_sub]
      exact hmin _ (L.sub_mem i.property j.property)
        (sub_ne_zero.mpr fun h ↦ hij (Subtype.ext h))
    _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_one]

end Bound

/-- The radial integral of the weight, with the exponent set one below the dimension. -/
lemma radial (k : ℕ) :
    (∫ r in Ioi (0 : ℝ), r ^ k * max (1 - r ^ 2) 0) =
    1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 3) := by
  have hz : ∀ r ∉ Iic (1 : ℝ), r ^ k * max (1 - r ^ 2) 0 = 0 := by
    intro r hr
    have hr' : 1 < r := not_le.mp hr
    rw [max_eq_right (by nlinarith : 1 - r ^ 2 ≤ 0), mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume.restrict (Ioi 0)) hz,
    Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi]
  calc
    _ = ∫ r in Ioc (0 : ℝ) 1, (r ^ k - r ^ (k + 2)) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      dsimp only
      rw [max_eq_left (by nlinarith [hr.1, hr.2] : 0 ≤ 1 - r ^ 2), pow_add]
      ring
    _ = _ := by
      rw [← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_sub (f := fun x : ℝ ↦ x ^ k) (g := fun x : ℝ ↦ x ^ (k + 2))
          ((continuous_id.pow k).intervalIntegrable _ _)
          ((continuous_id.pow (k + 2)).intervalIntegrable _ _), integral_pow, integral_pow]
      simp [add_assoc]
      ring

theorem integral_weight {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] :
    (∫ x, weight x ∂μ) = 2 * μ.real (ball 0 1) / ((finrank ℝ E : ℝ) + 2) := by
  unfold weight
  rw [integral_fun_norm_addHaar μ (fun r ↦ max (1 - r ^ 2) 0), nsmul_eq_mul, smul_eq_mul]
  simp only [smul_eq_mul, radial, Nat.cast_sub (show 1 ≤ finrank ℝ E from finrank_pos),
    Nat.cast_one, sub_add_cancel]
  have hd : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.mpr finrank_pos
  rw [show (finrank ℝ E : ℝ) - 1 + 3 = (finrank ℝ E : ℝ) + 2 by ring]
  field_simp
  ring

/-- Even in dimension seven, the volume of the unit ball is strictly greater than
    half the dimension plus one. In dimension eight this comparison fails. -/
theorem ball_gt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (h7 : finrank ℝ E ≤ 7) :
    (finrank ℝ E : ℝ) + 2 < 2 * volume.real (ball (0 : E) 1) := by
  have hpos : 0 < finrank ℝ E := finrank_pos
  have hp := Real.pi_gt_d2
  have hp2 : (3.14 : ℝ) ^ 2 < Real.pi ^ 2 := pow_lt_pow_left₀ hp (by norm_num) (by decide)
  have hp3 : (3.14 : ℝ) ^ 3 < Real.pi ^ 3 := pow_lt_pow_left₀ hp (by norm_num) (by decide)
  rw [measureReal_def]
  generalize h : finrank ℝ E = n at h7 hpos ⊢
  interval_cases n
  case' «1» => rw [InnerProductSpace.volume_ball_of_dim_odd (k := 0) h]
  case' «2» => rw [InnerProductSpace.volume_ball_of_dim_even (k := 1) h]
  case' «3» => rw [InnerProductSpace.volume_ball_of_dim_odd (k := 1) h]
  case' «4» => rw [InnerProductSpace.volume_ball_of_dim_even (k := 2) h]
  case' «5» => rw [InnerProductSpace.volume_ball_of_dim_odd (k := 2) h]
  case' «6» => rw [InnerProductSpace.volume_ball_of_dim_even (k := 3) h]
  case' «7» => rw [InnerProductSpace.volume_ball_of_dim_odd (k := 3) h]
  all_goals
    norm_num [h, Nat.factorial, Nat.doubleFactorial]
    <;> rw [ENNReal.toReal_ofReal (by positivity)]
    <;> linarith

/-- A Euclidean lattice of rank one through seven and covolume at most one contains
    a nonzero vector of squared length strictly less than two. -/
theorem short (n : ℕ) (hn : 0 < n) (hn7 : n ≤ 7)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    (h : ZLattice.covolume L ≤ 1) : ∃ x ∈ L, x ≠ 0 ∧ ‖x‖ ^ 2 < 2 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  by_contra! hmin
  have hle := (integral_le_covolume volume L hmin).trans h
  rw [integral_weight, div_le_iff₀ (by positivity), one_mul] at hle
  exact (ball_gt (E := EuclideanSpace ℝ (Fin n)) (by simpa using hn7)).not_ge hle

end ParkBall

/-! ## Splitting an integral lattice into unit vectors -/

namespace Park
open Module MeasureTheory
open scoped RealInnerProductSpace Matrix
noncomputable section

/-- In orthonormal coordinates, the square of the volume of a fundamental region
    is the determinant of the matrix of pairings. -/
private theorem covolume_sq {n : ℕ}
    (b : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    (ZLattice.covolume (Submodule.span ℤ (Set.range b))) ^ 2 =
      (Matrix.gram ℝ b).det := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have he : volume.real (ZSpan.fundamentalDomain e.toBasis) = 1 := by
    rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped e.toBasis volume),
      Measure.real, OrthonormalBasis.coe_toBasis, e.volume_parallelepiped, ENNReal.toReal_one]
  rw [ZLattice.covolume_eq_det_mul_measureReal _ volume (b.restrictScalars ℤ) e.toBasis,
    he, mul_one, sq_abs, Basis.det_apply, Matrix.gram_eq_conjTranspose_mul e,
    Matrix.det_mul, Matrix.det_conjTranspose, star_trivial, sq]
  have hmat : e.toBasis.toMatrix (Subtype.val ∘ b.restrictScalars ℤ) =
      Matrix.of (fun i j => e.repr (b j) i) := by
    ext i j
    simp only [Basis.toMatrix_apply, Function.comp_apply, Basis.restrictScalars_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, Matrix.of_apply]
  rw [hmat]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Type} [AddCommGroup M] [Module ℤ M]

private theorem det_change {n : ℕ} (b : Basis (Fin n) ℤ M) (f : M →ₗ[ℤ] E)
    (v : Fin n → M) :
    (Matrix.gram ℝ (f ∘ v)).det =
      (b.det v : ℝ) ^ 2 * (Matrix.gram ℝ (f ∘ b)).det := by
  let A := (Int.castRingHom ℝ).mapMatrix (b.toMatrix v)
  have hA (i j : Fin n) : A i j = (b.repr (v j) i : ℝ) := rfl
  have hsum (j : Fin n) : f (v j) = ∑ i, A i j • f (b i) := by
    simpa only [hA, Int.cast_smul_eq_zsmul, map_sum, map_smul] using
      (congrArg f (b.sum_repr (v j))).symm
  have hg : Matrix.gram ℝ (f ∘ v) = Aᵀ * Matrix.gram ℝ (f ∘ b) * A := by
    ext i j
    simp only [Matrix.gram_apply, Function.comp_apply, hsum, Matrix.mul_apply,
      Matrix.transpose_apply, inner_sum, sum_inner, real_inner_smul_left, real_inner_smul_right]
    exact Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum, mul_comm]
  have hd : A.det = (b.det v : ℝ) := by
    rw [Basis.det_apply]
    exact ((Int.castRingHom ℝ).map_det _).symm
  rw [hg, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hd]
  ring

private theorem det_basis {n : ℕ} (b c : Basis (Fin n) ℤ M) (f : M →ₗ[ℤ] E) :
    (Matrix.gram ℝ (f ∘ c)).det = (Matrix.gram ℝ (f ∘ b)).det := by
  rw [det_change b f c]
  rcases Int.isUnit_iff.mp (b.isUnit_det c) with h | h <;> simp [h]

private theorem det_cons {n : ℕ} (x : M) (v : Fin n → M) (f : M →ₗ[ℤ] E)
    (hx : ⟪f x, f x⟫ = 1) (hv : ∀ i, ⟪f x, f (v i)⟫ = 0) :
    (Matrix.gram ℝ (f ∘ Fin.cons x v)).det = (Matrix.gram ℝ (f ∘ v)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [Matrix.gram_apply, Function.comp_apply, Fin.cons_zero, Fin.cons_succ,
    hx, hv, Fin.val_zero, pow_zero, one_mul, mul_zero, zero_mul, Finset.sum_const_zero,
    add_zero, Fin.succAbove_zero]
  congr 1

/-- Transport the real span to Euclidean space of the same dimension. Blichfeldt
    gives a short vector in the integer span, so its positive squared length is one. -/
private theorem unit_vector {n : ℕ}
    (hn : 0 < n) (hn7 : n ≤ 7)
    (b : Basis (Fin n) ℤ M) (f : M →ₗ[ℤ] E)
    (hint : ∀ x y, ∃ k : ℤ, ⟪f x, f y⟫ = (k : ℝ))
    (hpos : 0 < (Matrix.gram ℝ (f ∘ b)).det)
    (hle : (Matrix.gram ℝ (f ∘ b)).det ≤ 1) :
    ∃ x : M, ⟪f x, f x⟫ = 1 := by
  let S := Submodule.span ℝ (Set.range (f ∘ b))
  have hli := Matrix.linearIndependent_of_det_gram_ne_zero hpos.ne'
  let a : Basis (Fin n) ℝ S := Basis.span hli
  have : FiniteDimensional ℝ S := Module.Finite.of_basis a
  have hdim : finrank ℝ S = n := by rw [finrank_eq_card_basis a, Fintype.card_fin]
  let e := ((stdOrthonormalBasis ℝ S).reindex (finCongr hdim)).repr
  let c := a.map e.toLinearEquiv
  have hc (i : Fin n) : c i = e (a i) := Basis.map_apply _ _ _
  have ha (i : Fin n) : (a i : E) = f (b i) := Basis.coe_span_apply _ _
  have hg : Matrix.gram ℝ c = Matrix.gram ℝ (f ∘ b) := by
    ext i j
    rw [Matrix.gram_apply, Matrix.gram_apply, hc, hc, e.inner_map_map]
    change ⟪(a i : E), (a j : E)⟫ = _
    rw [ha, ha]
    rfl
  have hcov : ZLattice.covolume (Submodule.span ℤ (Set.range c)) ≤ 1 := by
    have hsq := covolume_sq c
    rw [hg] at hsq
    nlinarith
  obtain ⟨y, hy, hne, hlt⟩ := ParkBall.short n hn hn7 _ hcov
  let g := (S.subtype.comp e.symm.toLinearEquiv.toLinearMap).restrictScalars ℤ
  have him : Submodule.span ℤ (Set.range c) ≤ f.range.comap g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    refine LinearMap.mem_range.mpr ⟨b i, ?_⟩
    change f (b i) = (e.symm (c i) : E)
    rw [hc, e.symm_apply_apply, ha]
  obtain ⟨x, hx⟩ := LinearMap.mem_range.mp (show g y ∈ f.range from him hy)
  have hnorm : ⟪f x, f x⟫ = ‖y‖ ^ 2 := by
    rw [real_inner_self_eq_norm_sq, hx]
    change ‖e.symm y‖ ^ 2 = _
    rw [e.symm.norm_map]
  obtain ⟨k, hk⟩ := hint x x
  have hkp : 0 < k := by
    have hp : 0 < (k : ℝ) := by rw [← hk, hnorm]; exact pow_pos (norm_pos_iff.mpr hne) 2
    exact_mod_cast hp
  have hkl : k < 2 := by
    have hl : (k : ℝ) < 2 := by rwa [← hk, hnorm]
    exact_mod_cast hl
  refine ⟨x, ?_⟩
  rw [hk, show k = 1 by omega, Int.cast_one]

/-- Each pairing with the unit vector is integral. Subtracting that multiple of
    the vector therefore splits off its orthogonal complement over the integers.
    The block of size one has determinant one, preserving the induction hypothesis. -/
private theorem splitFrame
    (n : ℕ) (hn7 : n ≤ 7) :
    ∀ (M : Type) [AddCommGroup M] (b : Basis (Fin n) ℤ M) (f : M →ₗ[ℤ] E),
      (∀ x y, ∃ k : ℤ, ⟪f x, f y⟫ = (k : ℝ)) →
      0 < (Matrix.gram ℝ (f ∘ b)).det → (Matrix.gram ℝ (f ∘ b)).det ≤ 1 →
      ∃ B : Fin n → M, ∀ i j, ⟪f (B i), f (B j)⟫ = if i = j then 1 else 0 := by
  induction n with
  | zero =>
    intro M _ _ _ _ _ _
    exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro M _ b f hint hpos hle
    obtain ⟨x, hx⟩ := unit_vector (Nat.succ_pos n) hn7 b f hint hpos hle
    let K : Submodule ℤ M :=
      { carrier := {y | ⟪f x, f y⟫ = 0}
        zero_mem' := by simp
        add_mem' := by
          intro a b ha hb
          change ⟪f x, f a⟫ = 0 at ha
          change ⟪f x, f b⟫ = 0 at hb
          change ⟪f x, f (a + b)⟫ = 0
          rw [map_add, inner_add_right, ha, hb, add_zero]
        smul_mem' := by
          intro c a ha
          change ⟪f x, f a⟫ = 0 at ha
          change ⟪f x, f (c • a)⟫ = 0
          rw [map_smul, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, ha, mul_zero] }
    have hind : ∀ (c : ℤ), ∀ y ∈ K, c • x + y = 0 → c = 0 := by
      intro c y hy h
      change ⟪f x, f y⟫ = 0 at hy
      have he := congrArg (fun z => ⟪f x, f z⟫) h
      rw [map_add, map_smul, inner_add_right, ← Int.cast_smul_eq_zsmul ℝ,
        real_inner_smul_right, hx, hy, map_zero, inner_zero_right, add_zero, mul_one] at he
      exact_mod_cast he
    have hsp : ∀ z : M, ∃ c : ℤ, z + c • x ∈ K := by
      intro z
      obtain ⟨k, hk⟩ := hint x z
      refine ⟨-k, ?_⟩
      change ⟪f x, f (z + (-k) • x)⟫ = 0
      rw [map_add, map_smul, inner_add_right, ← Int.cast_smul_eq_zsmul ℝ,
        real_inner_smul_right, hx, hk, Int.cast_neg, mul_one, add_neg_cancel]
    have : Module.Free ℤ M := Module.Free.of_basis b
    have : Module.Finite ℤ M := Module.Finite.of_basis b
    have hdim : finrank ℤ K = n := by
      have h := finrank_eq_card_basis (Basis.mkFinCons x (Module.finBasis ℤ K) hind hsp)
      rw [finrank_eq_card_basis b, Fintype.card_fin, Fintype.card_fin] at h
      exact (Nat.succ.inj h).symm
    let c := Module.finBasisOfFinrankEq ℤ K hdim
    let g := f.comp K.subtype
    have hdet : (Matrix.gram ℝ (g ∘ c)).det = (Matrix.gram ℝ (f ∘ b)).det := by
      have h := det_basis b (Basis.mkFinCons x c hind hsp) f
      rw [Basis.coe_mkFinCons, det_cons _ (Subtype.val ∘ c) _ hx (fun i => (c i).property)] at h
      exact h
    obtain ⟨B, hB⟩ := ih (by omega) K c g (fun a b => hint a b) (hdet.symm ▸ hpos) (hdet.symm ▸ hle)
    refine ⟨Fin.cons x (Subtype.val ∘ B), ?_⟩
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · simpa using hx
    · rename_i j
      have h : ⟪f x, f (B j)⟫ = 0 := (B j).property
      simpa [Ne.symm (Fin.succ_ne_zero j)] using h
    · rename_i i
      have h : ⟪f x, f (B i)⟫ = 0 := (B i).property
      rw [real_inner_comm]
      simpa using h
    · rename_i i j
      simpa [g] using hB i j

def gram (p : ℕ) (x y : Fin 7 → ℤ) : ℤ :=
  2 * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 + x 4 * y 4) +
    x 5 * y 5 + p * x 6 * y 6

/-- Diagonal coefficients of the pairing after division by 2p. -/
private def metricWeight (p : ℕ) (i : Fin 7) : ℝ :=
  if i = 5 then (2 * (p : ℝ))⁻¹ else if i = 6 then 2⁻¹ else (p : ℝ)⁻¹

private def scale (p : ℕ) : (Fin 7 → ℤ) →ₗ[ℤ] EuclideanSpace ℝ (Fin 7) where
  toFun x := WithLp.toLp 2 (fun i => Real.sqrt (metricWeight p i) * (x i : ℝ))
  map_add' x y := by
    ext i
    change Real.sqrt (metricWeight p i) * (((x i + y i : ℤ) : ℝ)) = _
    simp [mul_add]
  map_smul' c x := by
    ext i
    simp [zsmul_eq_mul]
    ring

private theorem scale_inner (p : ℕ) (x y : Fin 7 → ℤ) :
    ⟪scale p x, scale p y⟫ = ∑ i, metricWeight p i * (x i : ℝ) * (y i : ℝ) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hw : 0 ≤ metricWeight p i := by unfold metricWeight; split_ifs <;> positivity
  change ⟪Real.sqrt (metricWeight p i) * (x i : ℝ), Real.sqrt (metricWeight p i) * (y i : ℝ)⟫ = _
  rw [Real.inner_apply]
  calc
    _ = (Real.sqrt (metricWeight p i)) ^ 2 * (x i : ℝ) * (y i : ℝ) := by ring
    _ = _ := by rw [Real.sq_sqrt hw]

private theorem gram_scale (p : ℕ) (hp : 0 < p) (x y : Fin 7 → ℤ) :
    (gram p x y : ℝ) = 2 * (p : ℝ) * ⟪scale p x, scale p y⟫ := by
  rw [scale_inner]
  simp only [Fin.sum_univ_ofNat]
  simp only [show metricWeight p 0 = (p : ℝ)⁻¹ by rfl,
    show metricWeight p 1 = (p : ℝ)⁻¹ by rfl,
    show metricWeight p 2 = (p : ℝ)⁻¹ by rfl,
    show metricWeight p 3 = (p : ℝ)⁻¹ by rfl,
    show metricWeight p 4 = (p : ℝ)⁻¹ by rfl,
    show metricWeight p 5 = (2 * (p : ℝ))⁻¹ by rfl,
    show metricWeight p 6 = (2 : ℝ)⁻¹ by rfl]
  unfold gram
  push_cast
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  field_simp

private theorem scale_det (p : ℕ) (hp : 0 < p) :
    (Matrix.gram ℝ (scale p ∘ Pi.basisFun ℤ (Fin 7))).det = ((2 * (p : ℝ) ^ 3) ^ 2)⁻¹ := by
  have hg : Matrix.gram ℝ (scale p ∘ Pi.basisFun ℤ (Fin 7)) = Matrix.diagonal (metricWeight p) := by
    ext i j
    simp [Matrix.gram_apply, scale_inner, Pi.basisFun_apply, Pi.single_apply,
      Matrix.diagonal_apply, mul_ite]
    by_cases h : i = j
    · subst j
      simp
    · simp [h, Ne.symm h]
  rw [hg, Matrix.det_diagonal]
  simp only [Fin.prod_univ_ofNat]
  simp only [show metricWeight p 0 = (p : ℝ)⁻¹ by rfl,
    show metricWeight p 1 = (p : ℝ)⁻¹ by rfl,
    show metricWeight p 2 = (p : ℝ)⁻¹ by rfl,
    show metricWeight p 3 = (p : ℝ)⁻¹ by rfl,
    show metricWeight p 4 = (p : ℝ)⁻¹ by rfl,
    show metricWeight p 5 = (2 * (p : ℝ))⁻¹ by rfl,
    show metricWeight p 6 = (2 : ℝ)⁻¹ by rfl]
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  field_simp

/-- A rank-seven congruence lattice with integral normalized pairings and sufficiently
    small index has seven mutually perpendicular vectors of normalized norm one. -/
theorem seven (p : ℕ) (hp : 0 < p) (L : AddSubgroup (Fin 7 → ℤ))
    (hi : L.index ≠ 0) (hle : L.index ≤ 2 * p ^ 3)
    (hint : ∀ x ∈ L, ∀ y ∈ L, (2 * (p : ℤ)) ∣ gram p x y) :
    ∃ B : Fin 7 → Fin 7 → ℤ, (∀ i, B i ∈ L) ∧
      ∀ i j, gram p (B i) (B j) = if i = j then 2 * (p : ℤ) else 0 := by
  have : L.FiniteIndex := ⟨hi⟩
  let b₀ := Pi.basisFun ℤ (Fin 7)
  obtain ⟨n, b⟩ := L.toIntSubmodule.basisOfPid b₀
  have hr : n = 7 := by
    have he : finrank ℤ L = Fintype.card (Fin n) := finrank_eq_card_basis b
    rw [L.finrank_eq_of_finiteIndex, finrank_pi, Fintype.card_fin, Fintype.card_fin] at he
    exact he.symm
  subst n
  let f := (scale p).comp L.toIntSubmodule.subtype
  have hdet : (Matrix.gram ℝ (f ∘ b)).det = (L.index : ℝ) ^ 2 / (2 * (p : ℝ) ^ 3) ^ 2 := by
    change (Matrix.gram ℝ (scale p ∘ fun i => (b i : Fin 7 → ℤ))).det = _
    rw [det_change b₀ (scale p), show b₀ = Pi.basisFun ℤ (Fin 7) from rfl,
      scale_det p hp, AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ (Fin 7)) L b, div_eq_mul_inv]
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
    rfl
  have hpos : 0 < (Matrix.gram ℝ (f ∘ b)).det := by rw [hdet]; positivity
  have hbound : (Matrix.gram ℝ (f ∘ b)).det ≤ 1 := by
    rw [hdet, div_le_one (by positivity)]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hle) _
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hint' (x y : L.toIntSubmodule) : ∃ k : ℤ, ⟪f x, f y⟫ = (k : ℝ) := by
    obtain ⟨k, hk⟩ := hint x x.property y y.property
    refine ⟨k, mul_left_cancel₀ (show 2 * (p : ℝ) ≠ 0 by positivity) ?_⟩
    change 2 * (p : ℝ) * ⟪scale p x, scale p y⟫ = _
    rw [← gram_scale p hp, hk]
    push_cast
    rfl
  obtain ⟨B, hB⟩ := splitFrame 7 le_rfl L.toIntSubmodule b f hint' hpos hbound
  refine ⟨fun i => B i, fun i => (B i).property, ?_⟩
  intro i j
  have h := gram_scale p hp (B i) (B j)
  change (gram p (B i) (B j) : ℝ) = 2 * (p : ℝ) * ⟪f (B i), f (B j)⟫ at h
  rw [hB] at h
  by_cases hij : i = j
  · rw [if_pos hij, mul_one] at h
    rw [if_pos hij]
    exact_mod_cast h
  · rw [if_neg hij, mul_zero] at h
    rw [if_neg hij]
    exact_mod_cast h

end

end Park

/-! ## Factoring the norm and defining the parameter subgroups -/

namespace Park
abbrev Point := Fin 7 → ℤ
def norm4 (x : Point) : ℤ := x 1^2 + x 2^2 + x 3^2 + x 4^2
structure Direction (p : ℕ) where
  a : ZMod p
  b : ZMod p
  c : ZMod p
  d : ZMod p
  t : ZMod p
  ht : t^2 = -2
  iso : a^2+b^2+c^2+d^2=0
  nz : a^2+b^2 ≠ 0
namespace Direction
variable {p : ℕ} (w : Direction p)
def D : ZMod p := w.a^2+w.b^2
def dot (x : Point) : ZMod p := w.a*x 1+w.b*x 2+w.c*x 3+w.d*x 4
def U (x : Point) : ZMod p := -w.b*x 1+w.a*x 2
def V (x : Point) : ZMod p := -w.d*x 3+w.c*x 4
def A (x : Point) : ZMod p := w.U x+w.V x
def B (x : Point) : ZMod p := w.U x-w.V x
def R (x : Point) : ZMod p := 2*(x 0 : ZMod p)+w.t*x 5
def S (x : Point) : ZMod p := 2*(x 0 : ZMod p)-w.t*x 5

def conditions (k : (ZMod p)ˣ) : Point →+ ZMod 2 × ZMod p × ZMod p × ZMod p where
  toFun x := ((x 5 : ZMod 2)-x 6, w.dot x, w.B x-k.val*w.R x, w.D*w.S x+4*k.val*w.A x)
  map_zero' := by simp [dot,B,A,U,V,R,S]
  map_add' x y := by
    simp only [Pi.add_apply,Int.cast_add,Prod.mk_add_mk,dot,A,B,U,V,R,S]
    ext <;> ring

def lattice (k : (ZMod p)ˣ) : AddSubgroup Point := (w.conditions k).ker

lemma mem (k : (ZMod p)ˣ) (x : Point) :
    x ∈ w.lattice k ↔ (x 5 : ZMod 2) = x 6 ∧ w.dot x=0 ∧
      w.B x=k.val*w.R x ∧ w.D*w.S x= -(4*k.val*w.A x) := by
  simp only [lattice,AddMonoidHom.mem_ker,conditions,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
    Prod.mk_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg]
variable [Fact p.Prime]

lemma small_index (k : (ZMod p)ˣ) :
    (w.lattice k).index ≠ 0 ∧ (w.lattice k).index ≤ 2*p^3 := by
  classical
  unfold lattice
  rw [AddSubgroup.index_ker, Nat.card_eq_fintype_card]
  constructor
  · exact Fintype.card_ne_zero
  · have bound := Fintype.card_le_of_injective
      ((↑) : (w.conditions k).range → ZMod 2 × ZMod p × ZMod p × ZMod p)
      Subtype.val_injective
    simpa only [Fintype.card_prod,ZMod.card,show 2*(p*(p*p)) = 2*p^3 by ring] using bound

lemma factor (x : Point) (h : w.dot x=0) :
    w.D*(norm4 x : ZMod p)=w.A x*w.B x := by
  unfold D norm4 A B U V
  unfold dot at h
  push_cast
  linear_combination
    (w.a*x 1+w.b*x 2-w.c*x 3-w.d*x 4)*h +
    ((x 3 : ZMod p)^2+(x 4 : ZMod p)^2)*w.iso

lemma split (x : Point) (h : w.dot x=0) :
    2*w.D*(gram p x x : ZMod p) = w.D*w.R x*w.S x+4*w.A x*w.B x := by
  have f := w.factor x h
  unfold R S gram
  unfold norm4 at f
  push_cast at f ⊢
  rw [ZMod.natCast_self]
  linear_combination 4*f + w.D*(x 5 : ZMod p)^2*w.ht

lemma nz_two (hp : p%8=3) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have := Nat.le_of_dvd (by decide : 0 < 2) hd
  omega

lemma gram_zero (hp : p%8=3) (k : (ZMod p)ˣ) (x : Point) (hx : x ∈ w.lattice k) :
    (gram p x x : ZMod p) = 0 := by
  obtain ⟨_,h,hb,hs⟩ := (w.mem k x).mp hx
  have hd : w.D ≠ 0 := w.nz
  have e : 2*w.D*(gram p x x : ZMod p) = 0 := by
    rw [w.split x h, hb]
    linear_combination w.R x * hs
  exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero (nz_two hp) hd)

lemma integral (hp : p%8=3) (k : (ZMod p)ˣ) :
    ∀ x ∈ w.lattice k, ∀ y ∈ w.lattice k, (2*(p : ℤ)) ∣ gram p x y := by
  intro x hx y hy
  have h₁ : (gram p x y : ZMod p) = 0 := by
    have e : gram p (x+y) (x+y)=gram p x x+gram p y y+2*gram p x y := by
      simp only [gram,Pi.add_apply]
      ring
    have h := w.gram_zero hp k _ ((w.lattice k).add_mem hx hy)
    rw [e,Int.cast_add,Int.cast_add,Int.cast_mul,Int.cast_ofNat,
      w.gram_zero hp k x hx,w.gram_zero hp k y hy,zero_add,zero_add] at h
    exact (mul_eq_zero.mp h).resolve_left (nz_two hp)
  have h₂ : (gram p x y : ZMod 2) = 0 := by
    have h : (p : ZMod 2)=1 := by
      rw [← ZMod.natCast_mod p 2,show p%2=1 by omega]
      simp
    unfold gram
    push_cast
    rw [h,((w.mem k x).mp hx).1,((w.mem k y).mp hy).1]
    have hz : (2 : ZMod 2)=0 := by decide
    linear_combination ((x 0 : ZMod 2)*y 0+(x 1 : ZMod 2)*y 1+
        (x 2 : ZMod 2)*y 2+(x 3 : ZMod 2)*y 3+(x 4 : ZMod 2)*y 4+
        (x 6 : ZMod 2)*y 6)*hz
  have hcop : IsCoprime 2 (p : ℤ) := by
    refine ⟨-((p : ℤ)/2),1,?_⟩
    omega
  exact hcop.mul_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h₂)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h₁)

end Direction
end Park

/-! ## Extracting parity from an integral frame -/

namespace Park

open Matrix Finset

/-- Reverse a scalar product of square matrices over the integers by cancellation. -/
private theorem reverse_scalar {A C : Matrix (Fin 7) (Fin 7) ℤ} {t : ℤ}
    (ht : t ≠ 0) (h : A * C = t • (1 : Matrix (Fin 7) (Fin 7) ℤ)) :
    C * A = t • (1 : Matrix (Fin 7) (Fin 7) ℤ) := by
  have hd : A.det ≠ 0 := by
    have hprod := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at hprod
    exact left_ne_zero_of_mul (hprod.symm ▸ pow_ne_zero _ ht)
  have hc : A * (C * A) = A * (t • (1 : Matrix (Fin 7) (Fin 7) ℤ)) := by
    rw [← Matrix.mul_assoc, h, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  have he := congrArg (A.adjugate * ·) hc
  simp only [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, one_mul] at he
  exact smul_right_injective _ hd he

private def weight (p : ℕ) (k : Fin 7) : ℤ :=
  if k = 6 then p else if k = 5 then 1 else 2

/-- The scalar product of two columns follows from the weighted equations for rows. -/
private theorem frame_cols (p : ℕ) (hp : p % 8 = 3) (B : Fin 7 → Fin 7 → ℤ)
    (hb : ∀ i j, gram p (B i) (B j) = if i = j then 2 * (p : ℤ) else 0)
    (k l : Fin 7) :
    weight p k * (∑ i, B i k * B i l) = if k = l then 2 * (p : ℤ) else 0 := by
  let A : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of B
  let D := Matrix.diagonal (weight p)
  have h : A * (D * Aᵀ) = (2 * (p : ℤ)) • (1 : Matrix (Fin 7) (Fin 7) ℤ) := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_seven, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, ← hb i j]
    simp [D, A, Matrix.diagonal_mul, gram, weight]
    ring
  have hc := reverse_scalar (by omega) h
  rw [Matrix.mul_assoc] at hc
  have e := congrArg (fun M : Matrix (Fin 7) (Fin 7) ℤ => M k l) hc
  change (D * (Aᵀ * A)) k l = _ at e
  rw [show D = Matrix.diagonal (weight p) from rfl, Matrix.diagonal_mul] at e
  simpa only [A, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero] using e

/-- Two vectors orthogonal to an integral vector of squared norm two have an even
total product on its support. Any odd total product therefore has a witness off it. -/
private theorem odd_off_support (c x y : Fin 7 → ℤ)
    (hc : ∑ i, c i * c i = 2) (hx : ∑ i, c i * x i = 0)
    (hy : ∑ i, c i * y i = 0) (ho : (∑ i, x i * y i) % 2 = 1) :
    ∃ i, c i = 0 ∧ x i * y i % 2 = 1 := by
  let s := univ.filter fun i => c i ≠ 0
  have restrict (z : Fin 7 → ℤ) : ∑ i ∈ s, c i * z i = ∑ i, c i * z i := by
    refine sum_subset (subset_univ _) ?_
    intro i _ hi
    simp [s] at hi
    rw [hi, zero_mul]
  have hunit (i : Fin 7) (hi : i ∈ s) : c i * c i = 1 := by
    have hne := (mem_filter.mp hi).2
    have hle : c i * c i ≤ 2 := by
      rw [← hc]
      exact single_le_sum (f := fun a => c a * c a)
        (fun a _ => mul_self_nonneg (c a)) (mem_univ i)
    have hr : c i = 1 ∨ c i = -1 := by
      by_cases h : c i ≤ -2
      · nlinarith
      by_cases h' : 2 ≤ c i
      · nlinarith
      omega
    rcases hr with h | h <;> rw [h] <;> norm_num
  have hcard : s.card = 2 := by
    have e : (s.card : ℤ) = 2 := calc
      (s.card : ℤ) = ∑ _i ∈ s, (1 : ℤ) := by simp
      _ = ∑ i ∈ s, c i * c i := sum_congr rfl fun i hi => (hunit i hi).symm
      _ = 2 := (restrict c).trans hc
    exact_mod_cast e
  obtain ⟨a, b, hab, hs⟩ := card_eq_two.mp hcard
  have pair (z : Fin 7 → ℤ) (hz : ∑ i, c i * z i = 0) : c a * z a = -(c b * z b) := by
    have e := (restrict z).trans hz
    rw [hs, sum_pair hab] at e
    exact eq_neg_of_add_eq_zero_left e
  have same : x a * y a = x b * y b := calc
    x a * y a = (c a * c a) * (x a * y a) := by rw [hunit a (by simp [hs]), one_mul]
    _ = (c a * x a) * (c a * y a) := by ring
    _ = (c b * x b) * (c b * y b) := by rw [pair x hx, pair y hy, neg_mul_neg]
    _ = (c b * c b) * (x b * y b) := by ring
    _ = x b * y b := by rw [hunit b (by simp [hs]), one_mul]
  by_contra! hn
  have heven : 2 ∣ ∑ i, x i * y i := by
    rw [← sum_filter_add_sum_filter_not univ (fun i => c i ≠ 0)]
    apply dvd_add
    · change 2 ∣ ∑ i ∈ s, x i * y i
      rw [hs, sum_pair hab, same, ← two_mul]
      exact dvd_mul_right _ _
    · apply dvd_sum
      intro i hi
      have hci := not_not.mp (mem_filter.mp hi).2
      have hni := hn i hci
      exact Int.dvd_of_emod_eq_zero (by omega)
  have := Int.emod_eq_zero_of_dvd heven
  omega

/-- The row frame supplies one row meeting all four parity and support conditions. -/
theorem frame_choice (p : ℕ) (hp : p % 8 = 3) (B : Fin 7 → Fin 7 → ℤ)
    (hb : ∀ i j, gram p (B i) (B j) = if i = j then 2 * (p : ℤ) else 0)
    (j : Fin 7) (hj : 1 ≤ j.val ∧ j.val ≤ 4) :
    ∃ i, B i 6 = 0 ∧ B i 5 % 2 = 0 ∧ B i 0 % 2 = 1 ∧ B i j % 2 = 0 := by
  have hn : (p : ℤ) ≠ 0 := by omega
  have h0 : (0 : Fin 7) ≠ j := by omega
  have h6 : (6 : Fin 7) ≠ j := by omega
  have cols := frame_cols p hp B hb
  have hc : ∑ i, B i 6 * B i 6 = 2 := by
    apply mul_left_cancel₀ hn
    simpa [weight, mul_comm (p : ℤ) 2] using cols 6 6
  have hx : ∑ i, B i 6 * B i 0 = 0 := by
    apply mul_left_cancel₀ hn
    simpa [weight] using cols 6 0
  have hj' : ∑ i, B i 6 * B i j = 0 := by
    apply mul_left_cancel₀ hn
    simpa [weight, h6] using cols 6 j
  have hxx : ∑ i, B i 0 * B i 0 = (p : ℤ) := by
    apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 from by decide)
    simpa [weight] using cols 0 0
  have hxj : ∑ i, B i 0 * B i j = 0 := by
    apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 from by decide)
    simpa [weight, h0] using cols 0 j
  obtain ⟨i, hi, ho⟩ := odd_off_support (fun i => B i 6) (fun i => B i 0)
    (fun i => B i 0 - B i j) hc hx
    (by simp only [mul_sub, sum_sub_distrib, hx, hj', sub_zero])
    (by simp only [mul_sub, sum_sub_distrib, hxx, hxj, sub_zero]; omega)
  have hii := hb i i
  simp only [gram, hi, mul_zero, add_zero, if_true] at hii
  have he : B i 5 * B i 5 % 2 = 0 := by omega
  rw [Int.mul_emod] at he ho
  refine ⟨i, hi, ?_, ?_⟩
  · by_contra h5
    rw [show B i 5 % 2 = 1 by omega] at he
    norm_num at he
  · have hi0 : B i 0 % 2 = 1 := by
      by_contra h
      rw [show B i 0 % 2 = 0 by omega, zero_mul] at ho
      omega
    rw [hi0, one_mul, Int.emod_emod] at ho
    exact ⟨hi0, by omega⟩

end Park

namespace Park

open Finset

/-- Two commuting involutions with distinct, nontrivial images give orbits of four. -/
theorem card_four {α : Type} [Fintype α] (f g : α → α)
    (ff : Function.Involutive f) (gg : Function.Involutive g)
    (fg : Function.Commute f g) (hf : ∀ x, f x ≠ x) (hg : ∀ x, g x ≠ x)
    (hfg : ∀ x, f x ≠ g x) : 4 ∣ Fintype.card α := by
  classical
  let orbit (x : α) : Finset α := {x, f x, g x, f (g x)}
  have orbit_f (x : α) : orbit (f x) = orbit x := by
    ext z
    simp only [orbit, mem_insert, mem_singleton, ← fg x, ff x, ff (g x)]
    tauto
  have orbit_g (x : α) : orbit (g x) = orbit x := by
    ext z
    simp only [orbit, mem_insert, mem_singleton, gg x]
    tauto
  have fiber (x : α) : univ.filter (fun y => orbit y = orbit x) = orbit x := by
    ext y
    rw [mem_filter, and_iff_right (mem_univ _)]
    constructor
    · intro h
      rw [← h]
      simp [orbit]
    · intro h
      simp only [orbit, mem_insert, mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl
      · rfl
      · exact orbit_f x
      · exact orbit_g x
      · exact (orbit_f (g x)).trans (orbit_g x)
  rw [← Finset.card_univ, card_eq_sum_card_image orbit]
  apply dvd_sum
  intro s hs
  obtain ⟨x, _, rfl⟩ := mem_image.mp hs
  have h₁ : x ≠ f (g x) := Ne.symm (by simpa only [gg x] using hfg (g x))
  have h₂ : f x ≠ f (g x) := ff.injective.ne (hg x).symm
  have ht : ({f x, g x, f (g x)} : Finset α).card = 3 :=
    card_triple_eq_three_iff.mpr ⟨hfg x, h₂, (hf (g x)).symm⟩
  have hn : x ∉ ({f x, g x, f (g x)} : Finset α) := by
    simp only [mem_insert, mem_singleton, (hf x).symm, (hg x).symm, h₁, or_self, not_false_eq_true]
  rw [fiber, show orbit x = insert x {f x, g x, f (g x)} from rfl, card_insert_of_notMem hn, ht]

end Park

/-! ## The marked representative and its unique parameter -/

namespace Park
namespace Direction
variable {p : ℕ} (w : Direction p)
structure Marked (x : Point) : Prop where
  pos : 0 < x 0
  first : x 0 % 2 = 1
  one : x 1 % 2 = 0
  two : x 2 % 2 = 0
  three : x 3 % 2 = 0
  four : x 4 % 2 = 0
  five : x 5 % 4 = 2
  six : x 6 = 0
  dotZero : w.dot x = 0
  unit : gram p x x = 2*(p : ℤ)
  support : 0 < norm4 x

def Hit : Prop :=
  ∃ r s i j k l : ℤ, r^2+8*s^2+i^2+j^2+k^2+l^2=(p : ℤ) ∧
    r%2=1 ∧ l%2=0 ∧ w.a*i+w.b*j+w.c*k+w.d*l=0

variable [Fact p.Prime]

private lemma parity4 (x : ℤ) : x^2%4=x%2 := by
  obtain ⟨y,hy⟩ : ∃ y, x=2*y ∨ x=2*y+1 := ⟨x/2,by omega⟩
  rcases hy with rfl|rfl
  · rw [show (2*y)^2=4*y^2 by ring]; omega
  · rw [show (2*y+1)^2=4*(y^2+y)+1 by ring]; omega

private lemma parity_of_miss (hp : p%8=3) (miss : ¬ w.Hit)
    (x : Point) (hx : gram p x x = 2*(p : ℤ)) (h6 : x 6=0) (h5 : x 5%2=0)
    (h0 : x 0%2=1) (h4 : x 4%2=0) (hw : w.dot x=0) :
    x 1%2=0 ∧ x 2%2=0 ∧ x 3%2=0 ∧ x 5%4=2 := by
  obtain ⟨y,hy⟩ : ∃ y : ℤ, x 5=2*y := ⟨x 5/2,by omega⟩
  have n : x 0^2+2*y^2+x 1^2+x 2^2+x 3^2+x 4^2 = (p : ℤ) := by
    unfold gram at hx
    rw [hy,h6] at hx
    apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
    linear_combination hx
  have yo : y%2=1 := by
    by_contra hn
    obtain ⟨s,hs⟩ : ∃ s : ℤ, y=2*s := ⟨y/2,by omega⟩
    apply miss
    refine ⟨x 0,s,x 1,x 2,x 3,x 4,?_,h0,h4,hw⟩
    rw [hs] at n
    linarith only [n]
  have h₀ := parity4 (x 0)
  have h₁ := parity4 (x 1)
  have h₂ := parity4 (x 2)
  have h₃ := parity4 (x 3)
  have h₄ := parity4 (x 4)
  have h₅ := parity4 y
  omega

private lemma positive_support (hp : p%8=3) (k : (ZMod p)ˣ)
    (x : Point) (hx : x ∈ w.lattice k) (hg : gram p x x=2*(p : ℤ))
    (h0 : x 0%2=1) (h6 : x 6=0) : 0 < norm4 x := by
  unfold norm4
  by_contra hn
  have h1 : x 1=0 := by nlinarith only [hn,sq_nonneg (x 2),sq_nonneg (x 3),sq_nonneg (x 4)]
  have h2 : x 2=0 := by nlinarith only [hn,sq_nonneg (x 1),sq_nonneg (x 3),sq_nonneg (x 4)]
  have h3 : x 3=0 := by nlinarith only [hn,sq_nonneg (x 2),sq_nonneg (x 1),sq_nonneg (x 4)]
  have h4 : x 4=0 := by nlinarith only [hn,sq_nonneg (x 2),sq_nonneg (x 3),sq_nonneg (x 1)]
  obtain ⟨_,_,e,f⟩ := (w.mem k x).mp hx
  have a : w.A x=0 := by simp [A,U,V,h1,h2,h3,h4]
  have b : w.B x=0 := by simp [B,U,V,h1,h2,h3,h4]
  have r := (mul_eq_zero.mp (e.symm.trans b)).resolve_left k.ne_zero
  rw [a,mul_zero,neg_zero] at f
  have s := (mul_eq_zero.mp f).resolve_left (show w.D ≠ 0 from w.nz)
  have zero : (x 0 : ZMod p)=0 := by
    unfold R at r
    unfold S at s
    have h : (2 : ZMod p)^2*x 0=0 := by linear_combination r+s
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (nz_two hp))
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zero
  have ha' : a ≠ 0 := by intro h; rw [h,mul_zero] at ha; omega
  have ha2 : 1 ≤ a^2 := by nlinarith [sq_pos_of_ne_zero ha']
  have hsq := mul_le_mul_of_nonneg_left ha2 (sq_nonneg (p : ℤ))
  unfold gram at hg
  rw [h1,h2,h3,h4,h6] at hg
  have hb : (x 0)^2 ≤ (p : ℤ) := by nlinarith [sq_nonneg (x 5)]
  rw [ha,mul_pow] at hb
  nlinarith [show (3 : ℤ) ≤ p by omega]


lemma marked_exists (hp : p%8=3)
    (miss : ¬ w.Hit) (k : (ZMod p)ˣ) :
    ∃ x : Point, w.Marked x ∧ x ∈ w.lattice k := by
  obtain ⟨hi,hl⟩ := w.small_index k
  obtain ⟨M,hm,hn⟩ := seven p (by omega) (w.lattice k) hi hl (w.integral hp k)
  obtain ⟨i,h6,h5,h0,h4⟩ := frame_choice p hp M hn 4 (by decide)
  have hnorm : gram p (M i) (M i)=2*(p : ℤ) := by simpa using hn i i
  have pick : ∃ x ∈ w.lattice k, gram p x x=2*(p : ℤ) ∧
      x 6=0 ∧ x 5%2=0 ∧ x 0%2=1 ∧ x 4%2=0 ∧ 0<x 0 := by
    by_cases h : 0<M i 0
    · exact ⟨M i,hm i,hnorm,h6,h5,h0,h4,h⟩
    refine ⟨-M i,(w.lattice k).neg_mem (hm i),?_,?_⟩
    · unfold gram at hnorm ⊢
      simp only [Pi.neg_apply]
      linear_combination hnorm
    simp only [Pi.neg_apply]
    omega
  obtain ⟨x,hx,hg,h6,h5,h0,h4,hpos⟩ := pick
  have hw := ((w.mem k x).mp hx).2.1
  obtain ⟨e₁,e₂,e₃,e₅⟩ := w.parity_of_miss hp miss x hg h6 h5 h0 h4 hw
  exact ⟨x,⟨hpos,h0,e₁,e₂,e₃,h4,e₅,h6,hw,hg,w.positive_support hp k x hx hg h0 h6⟩,hx⟩

lemma owner (hp : p%8=3) (x : Point) (hx : w.Marked x) :
    ∃! k : (ZMod p)ˣ, x ∈ w.lattice k := by
  have hi : norm4 x < (p : ℤ) := by
    have h := hx.unit
    unfold gram at h
    rw [hx.six] at h
    unfold norm4
    nlinarith only [h,hx.pos,sq_nonneg (x 5)]
  have hq : (norm4 x : ZMod p) ≠ 0 := by
    intro e
    have dvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e
    exact (not_le_of_gt hi) (Int.le_of_dvd hx.support dvd)
  have hd : w.D ≠ 0 := w.nz
  have hab : w.A x*w.B x ≠ 0 := by
    rw [←w.factor x hx.dotZero]
    exact mul_ne_zero hd hq
  have hb := right_ne_zero_of_mul hab
  have hs := w.split x hx.dotZero
  rw [hx.unit, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,mul_zero] at hs
  have hr : w.R x ≠ 0 := by
    intro er
    rw [er,mul_zero,zero_mul,zero_add,mul_assoc] at hs
    have h4 : (4 : ZMod p) ≠ 0 := by
      convert pow_ne_zero 2 (nz_two hp) using 1
      ring
    exact mul_ne_zero h4 hab hs.symm
  let k := Units.mk0 (w.B x / w.R x) (div_ne_zero hb hr)
  have hbk : w.B x=k.val*w.R x := (div_mul_cancel₀ _ hr).symm
  refine ⟨k, ?_, ?_⟩
  · apply (w.mem k x).mpr
    refine ⟨?_,hx.dotZero,hbk,?_⟩
    · rw [hx.six,Int.cast_zero]
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      have := hx.five
      omega
    · apply mul_left_cancel₀ hr
      rw [hbk] at hs
      linear_combination -hs
  · intro k' hx'
    apply Units.ext
    apply mul_right_cancel₀ hr
    rw [←hbk,←((w.mem k' x).mp hx').2.2.1]

end Direction
end Park

namespace Park
namespace Direction
private theorem marked_gram_zero {p : ℕ} (z : Point) (hz : z 6 = 0)
    (h : gram p z z ≤ 0) : z = 0 := by
  simp only [gram, hz, mul_zero, add_zero] at h
  have h0 := mul_self_nonneg (z 0)
  have h1 := mul_self_nonneg (z 1)
  have h2 := mul_self_nonneg (z 2)
  have h3 := mul_self_nonneg (z 3)
  have h4 := mul_self_nonneg (z 4)
  have h5 := mul_self_nonneg (z 5)
  funext i
  have hi : z i * z i = 0 := by
    fin_cases i <;> simp only [Fin.reduceFinMk, hz, zero_mul] <;> omega
  exact (mul_eq_zero.mp hi).elim id id

private theorem marked_pair_nonzero {p : ℕ} {w : Direction p} {x y : Point}
    (hx : w.Marked x) (hy : w.Marked y) : gram p x y ≠ 0 := by
  have odd : x 0 * y 0 % 2 = 1 := by rw [Int.mul_emod, hx.first, hy.first]; decide
  have even (i : Fin 7) (h : x i % 2 = 0) : x i * y i % 2 = 0 := by
    rw [Int.mul_emod, h, zero_mul]; decide
  have h1 := even 1 hx.one
  have h2 := even 2 hx.two
  have h3 := even 3 hx.three
  have h4 := even 4 hx.four
  have h5 : x 5 * y 5 % 4 = 0 := by rw [Int.mul_emod, hx.five, hy.five]; decide
  simp only [gram, hx.six, mul_zero, zero_mul, add_zero]
  omega

/-- Each parameter admits at most one marked vector with positive first coordinate. -/
theorem unique_marked {p : ℕ} [Fact p.Prime] (w : Direction p) (hp : p % 8 = 3)
    (k : (ZMod p)ˣ) (x y : Point) (hx : w.Marked x) (hy : w.Marked y)
    (h1 : x ∈ w.lattice k) (h2 : y ∈ w.lattice k) : x = y := by
  obtain ⟨m, hm⟩ := w.integral hp k x h1 y h2
  have hn : m ≠ 0 := by
    intro h
    exact marked_pair_nonzero hx hy (by rw [hm, h, mul_zero])
  have hsum : gram p (x + y) (x + y) = gram p x x + gram p y y + 2 * gram p x y := by
    simp only [Pi.add_apply, gram]
    ring
  have hdiff : gram p (x - y) (x - y) = gram p x x + gram p y y - 2 * gram p x y := by
    simp only [Pi.sub_apply, gram]
    ring
  rw [hx.unit, hy.unit, hm] at hsum hdiff
  have hp' : 0 ≤ (p : ℤ) := by omega
  rcases lt_or_gt_of_ne hn with h | h
  · have hle : m ≤ -1 := by omega
    have he : x + y = 0 := marked_gram_zero _ (by simp [hx.six, hy.six]) (p := p) (by
      nlinarith only [hsum, mul_le_mul_of_nonneg_left hle hp'])
    have hv : x 0 + y 0 = 0 := congrFun he 0
    have := hx.pos
    have := hy.pos
    omega
  · have hge : 1 ≤ m := by omega
    exact sub_eq_zero.mp (marked_gram_zero _ (by simp [hx.six, hy.six]) (p := p) (by
      nlinarith only [hdiff, mul_le_mul_of_nonneg_left hge hp']))

end Direction
end Park

/-! ## Counting marked points by independent sign changes -/

namespace Park.Direction
variable {p : ℕ} (w : Direction p)

def negX (x : Point) : Point := ![x 0,-x 1,-x 2,-x 3,-x 4,x 5,x 6]
def negH (x : Point) : Point := ![x 0,x 1,x 2,x 3,x 4,-x 5,x 6]

def flipX (x : {x : Point // w.Marked x}) : {x : Point // w.Marked x} := by
  refine ⟨negX x, x.property.pos, x.property.first, ?_,?_,?_,?_,x.property.five,x.property.six,?_,?_,?_⟩
  · change (-x.val 1)%2 = 0
    have := x.property.one
    omega
  · change (-x.val 2)%2 = 0
    have := x.property.two
    omega
  · change (-x.val 3)%2 = 0
    have := x.property.three
    omega
  · change (-x.val 4)%2 = 0
    have := x.property.four
    omega
  · have h := x.property.dotZero
    unfold dot at h ⊢
    change w.a*((-x.val 1 : ℤ) : ZMod p)+w.b*((-x.val 2 : ℤ) : ZMod p)+
      w.c*((-x.val 3 : ℤ) : ZMod p)+w.d*((-x.val 4 : ℤ) : ZMod p)=0
    push_cast
    linear_combination -h
  · have h := x.property.unit
    unfold gram at h ⊢
    simpa [negX] using h
  · simpa [negX,norm4] using x.property.support

def flipH (x : {x : Point // w.Marked x}) : {x : Point // w.Marked x} := by
  refine ⟨negH x, x.property.pos, x.property.first, x.property.one, x.property.two,
    x.property.three,x.property.four,?_,x.property.six,x.property.dotZero,?_,x.property.support⟩
  · change (-x.val 5)%4=2
    have := x.property.five
    omega
  · simpa [gram,negH] using x.property.unit

lemma flipX_involutive : Function.Involutive w.flipX := by
  intro x
  apply Subtype.ext
  change negX (negX x.val) = x.val
  funext i
  fin_cases i <;> simp [negX]

lemma flipH_involutive : Function.Involutive w.flipH := by
  intro x
  apply Subtype.ext
  change negH (negH x.val) = x.val
  funext i
  fin_cases i <;> simp [negH]

lemma flips_commute : Function.Commute w.flipX w.flipH := by
  intro x
  apply Subtype.ext
  change negX (negH x.val) = negH (negX x.val)
  rfl

lemma flipX_ne (x : {x : Point // w.Marked x}) : w.flipX x ≠ x := by
  intro he
  have e : negX x.val=x.val := congrArg Subtype.val he
  have h1 : -x.val 1=x.val 1 := congrFun e 1
  have h2 : -x.val 2=x.val 2 := congrFun e 2
  have h3 : -x.val 3=x.val 3 := congrFun e 3
  have h4 : -x.val 4=x.val 4 := congrFun e 4
  have h := x.property.support
  simp [norm4,show x.val 1=0 by omega, show x.val 2=0 by omega,
    show x.val 3=0 by omega, show x.val 4=0 by omega] at h

lemma flipH_ne (x : {x : Point // w.Marked x}) : w.flipH x ≠ x := by
  intro he
  have h5 : -x.val 5=x.val 5 := congrFun (congrArg Subtype.val he) 5
  have := x.property.five
  omega

lemma flipX_ne_flipH (x : {x : Point // w.Marked x}) : w.flipX x ≠ w.flipH x := by
  intro he
  have h5 : x.val 5= -x.val 5 := congrFun (congrArg Subtype.val he) 5
  have := x.property.five
  omega

end Park.Direction

namespace Park.Direction
variable {p : ℕ} [Fact p.Prime] (w : Direction p)

/-- A missing orientation gives a single marked point for each nonzero parameter,
but the two sign changes force their total to be divisible by four. -/
theorem hit (hp : p%8=3) : w.Hit := by
  classical
  by_contra miss
  have hex (k : (ZMod p)ˣ) : ∃ x : {x : Point // w.Marked x}, x.val ∈ w.lattice k := by
    obtain ⟨x,hx,hm⟩ := w.marked_exists hp miss k
    exact ⟨⟨x,hx⟩,hm⟩
  choose f hf using hex
  have bij : Function.Bijective f := by
    constructor
    · intro k k' he
      have hm := hf k
      rw [he] at hm
      exact (w.owner hp _ (f k').property).unique hm (hf k')
    · intro x
      obtain ⟨k,hk,_⟩ := w.owner hp x.val x.property
      exact ⟨k,Subtype.ext (w.unique_marked hp k (f k).val x.val
        (f k).property x.property (hf k) hk)⟩
  let : Fintype {x : Point // w.Marked x} := Fintype.ofEquiv _ (Equiv.ofBijective f bij)
  have h := card_four w.flipX w.flipH w.flipX_involutive w.flipH_involutive w.flips_commute
    w.flipX_ne w.flipH_ne w.flipX_ne_flipH
  rw [←Fintype.card_of_bijective bij,Fintype.card_units,ZMod.card] at h
  omega

private lemma binary_zero (hp : p%8=3) (a b : ZMod p) (h : a^2+b^2=0) :
    a=0 ∧ b=0 := by
  have hb : b=0 := by
    by_contra hb
    have e : (a/b)^2= -1 := by
      field_simp
      linear_combination h
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_one e (by omega)
  rw [hb,zero_pow (by decide : 2 ≠ 0),add_zero] at h
  exact ⟨eq_zero_of_pow_eq_zero h,hb⟩

theorem sphere (hp : p%8=3)
    (t : ZMod p) (ht : t^2= -2) :
    ∀ a b c d : ZMod p, a^2+b^2+c^2+d^2=0 → ∃ r s i j k l : ℤ,
      r^2+8*s^2+i^2+j^2+k^2+l^2=(p:ℤ) ∧ r%2=1 ∧ l%2=0 ∧ a*i+b*j+c*k+d*l=0 := by
  intro a b c d iso
  by_cases h : a^2+b^2=0
  · obtain ⟨ha,hb⟩ := binary_zero hp a b h
    obtain ⟨hc,hd⟩ := binary_zero hp c d (by linear_combination iso-h)
    let v : Direction p := ⟨1,-1,t,0,t,ht,by linear_combination ht,
      by convert nz_two hp using 1; ring⟩
    obtain ⟨r,s,i,j,k,l,he,hr,hl,_⟩ := v.hit hp
    exact ⟨r,s,i,j,k,l,he,hr,hl,by simp [ha,hb,hc,hd]⟩
  · exact (Direction.mk a b c d t ht iso h).hit hp

end Park.Direction

/-! ## Quaternion multiplication preserves the selected orientation -/

namespace Park

private lemma quat_parity (z : ℤ) : z^2 % 2 = z % 2 := by
  have h := Int.even_mul_pred_self z
  rw [mul_sub, mul_one, ← sq, Int.even_iff] at h
  omega

private lemma quat_pick (a b c d : ℤ)
    (ha : 0 ≤ a ∧ a < 2) (hb : 0 ≤ b ∧ b < 2)
    (hc : 0 ≤ c ∧ c < 2) (hd : 0 ≤ d ∧ d < 2)
    (hs : (a+b+c+d)%2 = 1) :
    (b = c ∧ b = d) ∨ (a = c ∧ a = d) ∨ (a = b ∧ a = d) ∨ (a = b ∧ a = c) := by
  omega

/-- Put the unique minority parity in the scalar entry of the quaternion.
The other three coefficients then agree modulo two. -/
private lemma quat_four (m : ℕ) (hm : m % 2 = 1) :
    ∃ a b c d : ℤ, a^2 + b^2 + c^2 + d^2 = (m : ℤ) ∧ b%2 = c%2 ∧ b%2 = d%2 := by
  obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares m
  have hi : (a : ℤ)^2 + (b : ℤ)^2 + (c : ℤ)^2 + (d : ℤ)^2 = (m : ℤ) := by exact_mod_cast h
  have ha := quat_parity a
  have hb := quat_parity b
  have hc := quat_parity c
  have hd := quat_parity d
  have small (z : ℤ) : 0 ≤ z%2 ∧ z%2 < 2 := by omega
  have H := quat_pick _ _ _ _ (small a) (small b) (small c) (small d) (by omega)
  rcases H with H|H|H|H
  · exact ⟨a,b,c,d,hi,H⟩
  · exact ⟨b,a,c,d,by linarith only [hi],H⟩
  · exact ⟨c,a,b,d,by linarith only [hi],H⟩
  · exact ⟨d,a,b,c,by linarith only [hi],H⟩

private lemma quat_last (a b c d i j k l : ℤ)
    (hbc : b%2 = c%2) (hbd : b%2 = d%2) (hl : l%2 = 0)
    (he : (i^2+j^2+k^2+l^2)%2 = 0) :
    (a*l + b*k - c*j + d*i)%2 = 0 := by
  have hs : (k-j+i)%2 = 0 := by
    have := quat_parity i
    have := quat_parity j
    have := quat_parity k
    have := quat_parity l
    omega
  have hal : (a*l)%2 = 0 := by rw [Int.mul_emod, hl, mul_zero]; decide
  have hcj : (b*j)%2 = (c*j)%2 := by rw [Int.mul_emod b, Int.mul_emod c, hbc]
  have hdi : (b*i)%2 = (d*i)%2 := by rw [Int.mul_emod b, Int.mul_emod d, hbd]
  have hsum : (b*(k-j+i))%2 = 0 := by rw [Int.mul_emod, hs, mul_zero]; decide
  rw [mul_add, mul_sub] at hsum
  omega

/-- Pull the isotropic linear form (1, -1, t, 0) back by quaternion multiplication. -/
private lemma quat_dual {p : ℕ} (a b c d t : ZMod p) (ht : t^2 = -2) :
    (a-b+t*c)^2 + (-b-a+t*d)^2 + (-c+d+t*a)^2 + (-d-c-t*b)^2 = 0 := by
  linear_combination (a^2+b^2+c^2+d^2) * ht

private lemma quat_deficit (p : ℕ) (hp : p%8 = 3)
    (r s : ℤ) (hr : r%2 = 1) : ((p : ℤ) - r^2 - 8*s^2)%2 = 0 := by
  have := quat_parity r
  omega

private lemma quat_rest (A B C D : ℤ) (he : (A^2+B^2+C^2+D^2)%2 = 0)
    (hD : D%2 = 0) : (A-B)%2 = C%2 := by
  have := quat_parity A
  have := quat_parity B
  have := quat_parity C
  have := quat_parity D
  omega

/-- Quaternion transfer. Preserve both the chosen root modulo p and the parity
of the two coefficients which will be divided by a norm-p element. -/
theorem quat (p m : ℕ) [Fact p.Prime] (hp : p%8=3) (t : ZMod p) (ht : t^2=(-2:ZMod p))
    (hm : m%2=1)
    (sphere : ∀ a b c d : ZMod p, a^2+b^2+c^2+d^2=0 → ∃ r s i j k l : ℤ,
      r^2+8*s^2+i^2+j^2+k^2+l^2=(p:ℤ) ∧ r%2=1 ∧ l%2=0 ∧ a*i+b*j+c*k+d*l=0) :
    ∃ r s X Y E F : ℤ, X^2+8*Y^2+E^2+2*F^2=(m:ℤ)*2*((p:ℤ)-r^2-8*s^2) ∧
      E%2=F%2 ∧ (E:ZMod p)+t*F=0 := by
  obtain ⟨a,b,c,d,hq,hbc,hbd⟩ := quat_four m hm
  obtain ⟨r,s,i,j,k,l,hs,hr,hl,hW⟩ := sphere _ _ _ _ (quat_dual a b c d t ht)
  let A := a*i - b*j - c*k - d*l
  let B := a*j + b*i + c*l - d*k
  let C := a*k - b*l + c*i + d*j
  let D := a*l + b*k - c*j + d*i
  have hx : i^2+j^2+k^2+l^2 = (p:ℤ)-r^2-8*s^2 := by linarith only [hs]
  have he := quat_deficit p hp r s hr
  have hD : D%2 = 0 := quat_last a b c d i j k l hbc hbd hl (by rw [hx, he])
  obtain ⟨Y,hY⟩ : ∃ Y : ℤ, D = 2*Y := ⟨D/2, by omega⟩
  have hnorm : A^2+B^2+C^2+D^2 = (m:ℤ)*((p:ℤ)-r^2-8*s^2) := by
    rw [← hq, ← hx]
    exact euler_four_squares a b c d i j k l
  refine ⟨r,s,A+B,Y,A-B,C,?_,?_,?_⟩
  · rw [hY] at hnorm
    linear_combination 2 * hnorm
  · apply quat_rest A B C D _ hD
    rw [hnorm, Int.mul_emod, he, mul_zero]
    decide
  · unfold A B C
    push_cast
    linear_combination hW

end Park

/-! ## Returning to Park’s norm equation -/

namespace Park
open OMA.R_mo_250801_R1_H1_R1

def Solves (p c : ℕ) : Prop := ∃ x y z w r s : ℤ,
  x^2+8*y^2+(p : ℤ)*(z^2+8*w^2)+(c : ℤ)*(r^2+8*s^2) = (p : ℤ)*c

private lemma prime_of_primitive {p : ℕ} (hp : 3 < p) (ho : (p : ℤ)%2 = 1)
    (prim : ∀ d : ℕ, 1 < d → d ∣ p → ¬ ∃ u v : ℤ, u^2+8*v^2 = (d : ℤ))
    (root : ∃ t : ℤ, (p : ℤ) ∣ t^2+8) : p.Prime := by
  obtain ⟨t,ht⟩ := root
  have aux : ∀ d : ℕ, 1 < d → d ∣ p → ∃ u v : ℤ,
      u^2+2*v^2 = (d : ℤ) ∧ u%2 = 1 ∧ v%2 = 1 := by
    intro d hd hdp
    have hi : (d : ℤ) ∣ p := by exact_mod_cast hdp
    obtain ⟨u,v,hu⟩ := eight_split d t (by omega) (dvd_trans hi ht)
    have hu' : u%2 = 1 := by
      have hodd : ¬ (2 : ℤ) ∣ d := fun h => by
        have := dvd_trans h hi
        omega
      have := sq_emod_two u
      omega
    have hv : v%2 = 1 := by
      by_contra hn
      obtain ⟨w,hw⟩ : ∃ w : ℤ, v=2*w := ⟨v/2,by omega⟩
      apply prim d hd hdp
      exact ⟨u,w,by rw [hw] at hu; linarith only [hu]⟩
    exact ⟨u,v,hu,hu',hv⟩
  refine Nat.prime_def_lt'.mpr ⟨by omega, ?_⟩
  intro d hd hlt hdv
  obtain ⟨e,he⟩ := hdv
  have he' : 1 < e := by
    by_contra hn
    have : d*e ≤ d*1 := Nat.mul_le_mul_left d (by omega)
    omega
  obtain ⟨u,v,hd',hu,hv⟩ := aux d hd ⟨e,he⟩
  obtain ⟨x,y,he'',hx,hy⟩ := aux e he' (by rw [he]; exact dvd_mul_left e d)
  have hpar : (u*y+v*x)%2 = 0 := by
    rw [Int.add_emod, Int.mul_emod u, Int.mul_emod v, hu,hy,hv,hx]
    decide
  obtain ⟨w, hw⟩ : ∃ w : ℤ, u*y+v*x=2*w := ⟨(u*y+v*x)/2,by omega⟩
  apply prim p (by omega) (dvd_refl _)
  refine ⟨u*x-2*v*y,w,?_⟩
  rw [he,Nat.cast_mul,←hd',←he'']
  linear_combination -2*(u*y+v*x+2*w)*hw

variable {p : ℕ} [Fact p.Prime]

private lemma root_choice (h j : ℤ) (hn : h^2+2*j^2 = (p : ℤ))
    (hr : ∃ u : ℤ, (p : ℤ) ∣ u^2+8) (h2 : (2 : ZMod p) ≠ 0) :
    ∃ t : ZMod p, t^2 = -2 ∧ (h : ZMod p)+t*j=0 := by
  obtain ⟨u,hu⟩ := hr
  let t : ZMod p := (u : ZMod p)/2
  have ht : t^2 = -2 := by
    have eu := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hu
    push_cast at eu
    unfold t
    field_simp
    linear_combination eu
  have hp : (h : ZMod p)^2+2*(j : ZMod p)^2=0 := by
    have he := congrArg (Int.cast : ℤ → ZMod p) hn
    simpa using he
  have hh : ((h : ZMod p)+t*j)*((h : ZMod p)-t*j)=0 := by
    linear_combination hp - (j : ZMod p)^2*ht
  rcases mul_eq_zero.mp hh with a|a
  · exact ⟨t,ht,a⟩
  · exact ⟨-t,by rw [neg_sq,ht],by simpa [sub_eq_add_neg] using a⟩

/-- Divide by h + j√(-2) at the fixed root t. -/
private lemma divide (_pos : 0 < p) (h j E F : ℤ) (hn : h^2+2*j^2 = (p : ℤ))
    (t : ZMod p) (ht : t^2 = -2) (hj : (h : ZMod p)+t*j=0)
    (he : (E : ZMod p)+t*F=0) (hh : h%2=1) (hj' : j%2=1) (ho : p%2=1) (hf : E%2=F%2) :
    ∃ g u : ℤ, E^2+2*F^2 = (p : ℤ)*(g^2+8*u^2) := by
  have h₁ : (p : ℤ) ∣ h*E+2*j*F := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    linear_combination (E : ZMod p)*hj - t*(j : ZMod p)*he + (j : ZMod p)*(F : ZMod p)*ht
  have h₂ : (p : ℤ) ∣ h*F-j*E := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    linear_combination (F : ZMod p)*hj - (j : ZMod p)*he
  obtain ⟨g,hg⟩ := h₁
  obtain ⟨l,hl⟩ := h₂
  have hl0 : (h*F-j*E)%2=0 := by
    rw [Int.sub_emod,Int.mul_emod h,Int.mul_emod j,hh,hj',hf]
    simp
  rw [hl,Int.mul_emod,show (p : ℤ)%2=1 by omega,one_mul,Int.emod_emod] at hl0
  obtain ⟨u,hu⟩ : ∃ u : ℤ, l=2*u := ⟨l/2,by omega⟩
  refine ⟨g,u,?_⟩
  subst l
  apply mul_left_cancel₀ (show (p : ℤ) ≠ 0 by omega)
  linear_combination -(E^2+2*F^2)*hn + (h*E+2*j*F+p*g)*hg + 2*(h*F-j*E+p*(2*u))*hl

/-- The new parity case needs no factorization hypothesis on c. -/
theorem exceptional (hp : p%8=3)
    (h j : ℤ) (hn : h^2+2*j^2=(p : ℤ)) (hh : h%2=1) (hj : j%2=1)
    (hr : ∃ t : ℤ, (p : ℤ) ∣ t^2+8) (c : ℕ) (hc : (c : ℤ)%4=2) : Solves p c := by
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, c=2*m := ⟨c/2,by omega⟩
  obtain ⟨t,ht,hj'⟩ := root_choice h j hn hr (Direction.nz_two hp)
  obtain ⟨r,s,X,Y,E,F,he,hf,hg⟩ := quat p m hp t ht (by omega)
    (Direction.sphere hp t ht)
  obtain ⟨z,u,hu⟩ := divide (by omega : 0<p) h j E F hn t ht hj' hg hh hj (by omega) hf
  refine ⟨X,Y,z,u,r,s,?_⟩
  push_cast
  linear_combination he - hu

lemma odd8 (x : ℤ) (hx : x%2=1) : x^2%8=1 := by
  obtain ⟨v,hv⟩ : ∃ v : ℤ, x=2*v+1 := ⟨x/2,by omega⟩
  have hd : 2 ∣ v^2+v := by have := sq_emod_two v; omega
  rw [hv]
  have : (2*v+1)^2 = 4*(v^2+v)+1 := by ring
  omega

end Park

open Park in
theorem OMA.solution : OMA.R_mo_250801_R1_H1_R1.H2 := by
  intro p c hp _ _ _ prim _ _ hr hn hc _
  obtain ⟨h,j,he,hh,hj⟩ := hn
  have h8 := odd8 h hh
  have j8 := odd8 j hj
  let : Fact p.Prime := ⟨prime_of_primitive hp (by omega) prim hr⟩
  exact exceptional (by omega : p%8=3) h j he hh hj hr c hc
