import OMAStatements.S_arxiv_2008_05916
import Mathlib

/-!
# Reduction 2 of `arxiv-2008.05916` (Girko Hermitization / Logarithmic Potential Reduction)

Conjecture 1.1 of Soumendu Sundar Mukherjee, *On `*`-Convergence of Schur–Hadamard Products of
Independent Nonsymmetric Random Matrices* (arXiv:2008.05916), conjectures that the empirical
spectral measure of `n^{-1/2} (X_n ⊙ Y_n)` converges weakly almost surely to the circular law.

This reduction formalizes Girko's Hermitization / logarithmic potential principle unconditionally:
1. Exact Hermitization identity relating the empirical logarithmic potential to
   `(1 / (2n)) log Re det ((A - z I)ᴴ (A - z I))` for a.e. `z ∈ ℂ`.
2. Schur's inequality `∑_λ ‖λ‖² ≤ ∑_{i,j} ‖A_{i,j}‖²` for every complex `n × n` matrix.
3. Strong Law of Large Numbers bound on the normalized Frobenius energy `(1/n) ‖M_n‖_F²`.
4. Unconditional uniform `L²` integrability of the logarithmic potential on `closedBall 0 2`,
   upgrading pointwise a.e. convergence to `L¹(closedBall 0 2)` convergence.
5. Exact distributional Laplacian / Green's identities on `ℂ` for `log ‖w - z‖` and the
   circular-law logarithmic potential `U_circ(z)`.
6. Smooth `C²` radial cutoff + Stone–Weierstrass transfer to all bounded continuous test
   functions `f : BoundedContinuousFunction ℂ ℝ`.

This reduces `OMA.S_arxiv_2008_05916.main` to the two canonical Girko Hermitization leaves:
- `H1`: bulk singular-value / regularized Hermitized log-potential convergence to `U_circ(z)`,
- `H2`: uniform integrability / least singular value control removing the `(m + 1)^{-2} I`
  regularizer.
-/

namespace OMA.R_arxiv_2008_05916_R2

open MeasureTheory ProbabilityTheory Filter Topology OMA.S_arxiv_2008_05916

/-- Bulk singular-value / regularized Hermitized log-potential convergence:
for Lebesgue-a.e. `z` in `Metric.closedBall (0 : ℂ) 2`, almost surely the regularized
Hermitized log-potential `(1 / (2n)) log Re det ((M_n - z I)ᴴ (M_n - z I) + (m+1)^{-2} I)`
lies within `1 / (k + 1)` of the circular-law logarithmic potential `U_circ(z)` for all
sufficiently large `m` and `n`. -/
def H1 : Prop :=
  ∀ (Ω : Type) [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (x y : ℤ → Ω → ℝ),
    (∀ a, Measurable (x a)) → (∀ b, Measurable (y b)) →
    iIndepFun (fun i : ℤ ⊕ ℤ => Sum.elim x y i) volume →
    (∀ a b, IdentDistrib (x a) (x b) volume volume) →
    (∀ a b, IdentDistrib (y a) (y b) volume volume) →
    (∀ a, MemLp (x a) 2 volume ∧ ∫ ω, x a ω = 0 ∧ ∫ ω, (x a ω) ^ 2 = 1) →
    (∀ b, MemLp (y b) 2 volume ∧ ∫ ω, y b ω = 0 ∧ ∫ ω, (y b ω) ^ 2 = 1) →
    ∀ᵐ z ∂(volume.restrict (Metric.closedBall (0 : ℂ) 2)),
      ∀ᵐ ω, ∀ k : ℕ, ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ᶠ n in atTop,
        let A := scaledM (fun a => x a ω) (fun b => y b ω) n
        |(1 / (2 * (n : ℝ))) * Real.log
            ((((A - z • 1).conjTranspose * (A - z • 1) +
              (((1 / (((m : ℝ) + 1) ^ 2) : ℝ) : ℂ) • 1)).det).re) -
          (if ‖z‖ ≤ 1 then (‖z‖ ^ 2 - 1) / 2 else Real.log ‖z‖)| ≤
            1 / ((k : ℝ) + 1)

/-- Uniform integrability / least singular value control (removing the `(m+1)^{-2} I`
regularizer): for Lebesgue-a.e. `z` in `Metric.closedBall (0 : ℂ) 2`, almost surely the
gap between the regularized and unregularized Hermitized log-potentials vanishes as
`m → ∞`, `n → ∞`. -/
def H2 : Prop :=
  ∀ (Ω : Type) [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (x y : ℤ → Ω → ℝ),
    (∀ a, Measurable (x a)) → (∀ b, Measurable (y b)) →
    iIndepFun (fun i : ℤ ⊕ ℤ => Sum.elim x y i) volume →
    (∀ a b, IdentDistrib (x a) (x b) volume volume) →
    (∀ a b, IdentDistrib (y a) (y b) volume volume) →
    (∀ a, MemLp (x a) 2 volume ∧ ∫ ω, x a ω = 0 ∧ ∫ ω, (x a ω) ^ 2 = 1) →
    (∀ b, MemLp (y b) 2 volume ∧ ∫ ω, y b ω = 0 ∧ ∫ ω, (y b ω) ^ 2 = 1) →
    ∀ᵐ z ∂(volume.restrict (Metric.closedBall (0 : ℂ) 2)),
      ∀ᵐ ω, ∀ k : ℕ, ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ᶠ n in atTop,
        let A := scaledM (fun a => x a ω) (fun b => y b ω) n
        |(1 / (2 * (n : ℝ))) * Real.log
            ((((A - z • 1).conjTranspose * (A - z • 1) +
              (((1 / (((m : ℝ) + 1) ^ 2) : ℝ) : ℂ) • 1)).det).re) -
          (1 / (2 * (n : ℝ))) * Real.log
            ((((A - z • 1).conjTranspose * (A - z • 1)).det).re)| ≤
            1 / ((k : ℝ) + 1)

section

/-! ### Section 1: Basic `esmIntegral`, `circIntegral`, and Hermitization identity -/

private noncomputable def logDetPot {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) : ℝ :=
  (1 / (2 * (n : ℝ))) * Real.log ((((A - z • 1).conjTranspose * (A - z • 1)).det).re)

private noncomputable def circPot (z : ℂ) : ℝ :=
  if ‖z‖ ≤ 1 then (‖z‖ ^ 2 - 1) / 2 else Real.log ‖z‖

private lemma charpoly_roots_card {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    A.charpoly.roots.card = n := by
  have hsplit : Polynomial.Splits A.charpoly := IsAlgClosed.splits A.charpoly
  have hcard : A.charpoly.roots.card = A.charpoly.natDegree :=
    Polynomial.splits_iff_card_roots.mp hsplit
  rw [hcard, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

private lemma esmIntegral_add {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (f g : ℂ → ℝ) :
    esmIntegral A (fun z => f z + g z) = esmIntegral A f + esmIntegral A g := by
  unfold esmIntegral
  have hsum : ((A.charpoly.roots).map (fun z => f z + g z)).sum =
      ((A.charpoly.roots).map f).sum + ((A.charpoly.roots).map g).sum := by
    induction A.charpoly.roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih]; ring
  rw [hsum, mul_add]

private lemma esmIntegral_sub {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (f g : ℂ → ℝ) :
    esmIntegral A (fun z => f z - g z) = esmIntegral A f - esmIntegral A g := by
  unfold esmIntegral
  have hsum : ((A.charpoly.roots).map (fun z => f z - g z)).sum =
      ((A.charpoly.roots).map f).sum - ((A.charpoly.roots).map g).sum := by
    induction A.charpoly.roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih]; ring
  rw [hsum, mul_sub]

private lemma esmIntegral_const {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℂ) (c : ℝ) :
    esmIntegral A (fun _ => c) = c := by
  unfold esmIntegral
  have hcard : A.charpoly.roots.card = n := charpoly_roots_card A
  have hsum : ((A.charpoly.roots).map (fun _ => c)).sum = (n : ℝ) * c := by
    simp [hcard]
  rw [hsum]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp [hn0]

private lemma esmIntegral_mono {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {f g : ℂ → ℝ} (hfg : ∀ z, f z ≤ g z) :
    esmIntegral A f ≤ esmIntegral A g := by
  unfold esmIntegral
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  induction A.charpoly.roots using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    linarith [hfg a]

private lemma abs_esmIntegral_le {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℂ)
    {f : ℂ → ℝ} {M : ℝ} (hf : ∀ z, |f z| ≤ M) :
    |esmIntegral A f| ≤ M := by
  have h1 : esmIntegral A f ≤ M := by
    calc esmIntegral A f ≤ esmIntegral A (fun _ => M) :=
          esmIntegral_mono A (fun z => (abs_le.mp (hf z)).2)
      _ = M := esmIntegral_const hn A M
  have h2 : -M ≤ esmIntegral A f := by
    calc -M = esmIntegral A (fun _ => -M) := (esmIntegral_const hn A (-M)).symm
      _ ≤ esmIntegral A f := esmIntegral_mono A (fun z => (abs_le.mp (hf z)).1)
  exact abs_le.mpr ⟨h2, h1⟩

private lemma det_conjTranspose_mul_self_re {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    (((B.conjTranspose * B).det).re) = ‖B.det‖ ^ 2 := by
  rw [Matrix.det_mul, Matrix.det_conjTranspose]
  have h : (star B.det * B.det : ℂ) = ((‖B.det‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  rw [h, Complex.ofReal_re]

private lemma norm_prod_sub_eq_prod_norm (z : ℂ) (s : Multiset ℂ) :
    ‖(s.map (fun w => z - w)).prod‖ = (s.map (fun w => ‖w - z‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul, ih]
    rw [norm_sub_rev]

private lemma norm_det_sub_smul_eq_prod {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    ‖(A - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det‖ =
      ((A.charpoly.roots).map (fun w => ‖w - z‖)).prod := by
  have hmonic : A.charpoly.Monic := Matrix.charpoly_monic A
  have hcard : A.charpoly.roots.card = A.charpoly.natDegree := by
    rw [charpoly_roots_card, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hfac : (A.charpoly.roots.map (fun w => Polynomial.X - Polynomial.C w)).prod = A.charpoly :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic hcard
  have heval : A.charpoly.eval z = (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A).det := by
    rw [Matrix.eval_charpoly]
    congr 1
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  have hdet_neg : ‖(A - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det‖ =
      ‖(z • (1 : Matrix (Fin n) (Fin n) ℂ) - A).det‖ := by
    have : A - z • (1 : Matrix (Fin n) (Fin n) ℂ) = -(z • 1 - A) := by abel
    rw [this, Matrix.det_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rw [hdet_neg, ← heval]
  conv_lhs => rw [← hfac, Polynomial.eval_multiset_prod]
  simp only [Multiset.map_map, Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  exact norm_prod_sub_eq_prod_norm z A.charpoly.roots

private lemma logDetPot_eq_esmIntegral_log {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {z : ℂ} (hz : z ∉ A.charpoly.roots) :
    logDetPot A z = esmIntegral A (fun w => Real.log ‖w - z‖) := by
  unfold logDetPot esmIntegral
  rw [det_conjTranspose_mul_self_re, Real.log_pow, norm_det_sub_smul_eq_prod]
  have hlog : ∀ s : Multiset ℂ, (∀ w ∈ s, w ≠ z) →
      Real.log ((s.map (fun w => ‖w - z‖)).prod) = (s.map (fun w => Real.log ‖w - z‖)).sum := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      have ha : ‖a - z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hs a (by simp)))
      have hs' : ∀ w ∈ s, w ≠ z := fun w hw => hs w (by simp [hw])
      have hprod_ne : (s.map (fun w => ‖w - z‖)).prod ≠ 0 := by
        apply Multiset.prod_ne_zero
        intro h0
        rcases Multiset.mem_map.mp h0 with ⟨w, hw, hEq⟩
        exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hs' w hw)) hEq
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
      rw [Real.log_mul ha hprod_ne, ih hs']
  rw [hlog A.charpoly.roots (fun w hw hEq => hz (hEq ▸ hw))]
  push_cast
  ring

private lemma logDetPot_ae_eq_esmIntegral_log {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (fun z => logDetPot A z) =ᵐ[volume]
      (fun z => esmIntegral A (fun w => Real.log ‖w - z‖)) := by
  have hfin : ({z : ℂ | z ∈ A.charpoly.roots}).Finite :=
    A.charpoly.roots.toFinset.finite_toSet.subset (fun z hz => by simpa using hz)
  have hnull : volume {z : ℂ | z ∈ A.charpoly.roots} = 0 := hfin.measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hnull] with z hz
  exact logDetPot_eq_esmIntegral_log A hz

/-! ### Section 2: Schur's inequality `∑ ‖λ‖² ≤ ∑_{i,j} ‖A_{i,j}‖²` -/

private lemma frobenius_sq_eq_trace_re {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2) = ((A.conjTranspose * A).trace).re := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : (star (A j i) * A j i : ℂ) = ((‖A j i‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  rw [h, Complex.ofReal_re]

private lemma frobenius_sq_unitary_conj {n : ℕ} (A U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U.conjTranspose * U = 1) :
    (∑ i : Fin n, ∑ j : Fin n, ‖(U.conjTranspose * A * U) i j‖ ^ 2) =
      (∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2) := by
  have hU' : U * U.conjTranspose = 1 := mul_eq_one_comm.mp hU
  rw [frobenius_sq_eq_trace_re, frobenius_sq_eq_trace_re]
  have h1 : (U.conjTranspose * A * U).conjTranspose * (U.conjTranspose * A * U) =
      U.conjTranspose * (A.conjTranspose * A) * U := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hUU : U * (U.conjTranspose * (A * U)) = A * U := by
      rw [← Matrix.mul_assoc U U.conjTranspose, hU', Matrix.one_mul]
    rw [hUU]
  rw [h1, Matrix.trace_mul_cycle, hU', Matrix.one_mul]

private lemma schur_ineq : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
    ((A.charpoly.roots).map (fun z => ‖z‖ ^ 2)).sum ≤
      ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2 := by
  intro n
  induction n with
  | zero =>
    intro A
    have hcard : A.charpoly.roots.card = 0 := charpoly_roots_card A
    rw [Multiset.card_eq_zero.mp hcard]
    simp
  | succ n ih =>
    intro A
    let E := EuclideanSpace ℂ (Fin (n + 1))
    let T : Module.End ℂ E :=
      (EuclideanSpace.equiv (Fin (n + 1)) ℂ).symm.toLinearEquiv.conj (Matrix.toLin' A)
    have hT_apply : ∀ (v : E) (i : Fin (n + 1)), (T v).ofLp i = ∑ k, A i k * v.ofLp k := by
      intro v i
      simp only [T, LinearEquiv.conj_apply, LinearEquiv.coe_coe, LinearMap.comp_apply,
        Matrix.toLin'_apply]
      rfl
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
    obtain ⟨v, hv_mem, hv_ne⟩ := hμ.exists_hasEigenvector
    have hv_eq : T v = μ • v := Module.End.mem_eigenspace_iff.mp hv_mem
    have hv_norm_pos : (0 : ℝ) < ‖v‖ := norm_pos_iff.mpr hv_ne
    let e0 : E := ((‖v‖ : ℝ)⁻¹ : ℂ) • v
    have he0_norm : ‖e0‖ = 1 := by
      dsimp only [e0]
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v),
        inv_mul_cancel₀ hv_norm_pos.ne']
    have he0_eig : T e0 = μ • e0 := by
      dsimp only [e0]
      rw [map_smul, hv_eq, smul_comm]
    let L : Submodule ℂ E := Submodule.span ℂ {e0}
    let W : Submodule ℂ E := Lᗮ
    have hfin_L : Module.finrank ℂ L = 1 := by
      rw [finrank_span_singleton]
      intro h0
      have := congrArg norm h0
      simp [he0_norm] at this
    have hfin_E : Module.finrank ℂ E = n + 1 := by
      simp [E]
    have hfin_W : Module.finrank ℂ W = n := by
      have hadd := Submodule.finrank_add_finrank_orthogonal L
      change Module.finrank ℂ L + Module.finrank ℂ W = Module.finrank ℂ E at hadd
      omega
    let bW : OrthonormalBasis (Fin n) ℂ W :=
      (stdOrthonormalBasis ℂ W).reindex (finCongr hfin_W)
    let bVec : Fin (n + 1) → E := Fin.cons e0 (fun j => (bW j : E))
    have hb_ortho : Orthonormal ℂ bVec := by
      rw [orthonormal_iff_ite]
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [bVec, inner_self_eq_norm_sq_to_K, he0_norm]
      · simp only [bVec, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero j').symm, ↓reduceIte]
        have hmem : (bW j' : E) ∈ Lᗮ := (bW j').2
        have h0 : e0 ∈ L := Submodule.subset_span (Set.mem_singleton e0)
        exact hmem e0 h0
      · simp only [bVec, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero i', ↓reduceIte]
        have hmem : (bW i' : E) ∈ Lᗮ := (bW i').2
        have h0 : e0 ∈ L := Submodule.subset_span (Set.mem_singleton e0)
        exact inner_eq_zero_symm.mp (hmem e0 h0)
      · simp only [bVec, Fin.cons_succ, Fin.succ_inj]
        exact (orthonormal_iff_ite.mp bW.orthonormal) i' j'
    let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of (fun i j => (bVec j).ofLp i)
    have hU : U.conjTranspose * U = 1 := by
      ext j k
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hinner : inner ℂ (bVec j) (bVec k) =
          ∑ i, U.conjTranspose j i * U i k := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, Matrix.conjTranspose_apply, U, Matrix.of_apply, Pi.star_apply,
          RCLike.star_def, mul_comm]
      rw [← hinner]
      exact (orthonormal_iff_ite.mp hb_ortho) j k
    have hU' : U * U.conjTranspose = 1 := mul_eq_one_comm.mp hU
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := U.conjTranspose * A * U
    have hM_col0 : ∀ j : Fin (n + 1), M j 0 = if j = 0 then μ else 0 := by
      intro j
      have hAU : ∀ i, (A * U) i 0 = μ * U i 0 := by
        intro i
        rw [Matrix.mul_apply]
        have hcol : ∀ k, U k 0 = e0.ofLp k := fun k => by simp [U, bVec]
        simp_rw [hcol]
        rw [← hT_apply e0 i, he0_eig]
        rfl
      have hMj : M j 0 = ∑ i, U.conjTranspose j i * (A * U) i 0 := by
        simp [M, Matrix.mul_assoc, Matrix.mul_apply]
      rw [hMj]
      simp_rw [hAU, ← mul_assoc, mul_comm (U.conjTranspose j _) μ, mul_assoc, ← Finset.mul_sum]
      have hsum : ∑ i, U.conjTranspose j i * U i 0 = (U.conjTranspose * U) j 0 := rfl
      rw [hsum, hU, Matrix.one_apply]
      split_ifs <;> simp
    have hM_char : M.charpoly = A.charpoly := by
      dsimp only [M]
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul]
    let e : Fin (n + 1) ≃ Fin 1 ⊕ Fin n :=
      (finCongr (Nat.add_comm n 1)).trans (finSumFinEquiv (m := 1) (n := n)).symm
    have he_inl : e.symm (Sum.inl 0) = 0 := by
      ext; simp [e]
    have he_inr : ∀ i : Fin n, e.symm (Sum.inr i) = i.succ := by
      intro i
      ext
      simp [e, Fin.natAdd, Nat.add_comm]
    let B : Matrix (Fin n) (Fin n) ℂ := Matrix.of (fun i j => M i.succ j.succ)
    let row : Matrix (Fin 1) (Fin n) ℂ := Matrix.of (fun _ j => M 0 j.succ)
    let topLeft : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of (fun _ _ => μ)
    have hblock : Matrix.reindex e e M = Matrix.fromBlocks topLeft row 0 B := by
      ext a b
      cases a with
      | inl a1 =>
        fin_cases a1
        cases b with
        | inl b1 =>
          fin_cases b1
          simp [Matrix.reindex_apply, Matrix.submatrix_apply, he_inl, topLeft, hM_col0 0]
        | inr b2 =>
          simp [Matrix.reindex_apply, Matrix.submatrix_apply, he_inl, he_inr, row]
      | inr a2 =>
        cases b with
        | inl b1 =>
          fin_cases b1
          have hne : a2.succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero a2
          have h0 : M a2.succ 0 = 0 := by simpa [hne] using hM_col0 a2.succ
          simp [Matrix.reindex_apply, Matrix.submatrix_apply, he_inl, he_inr, h0]
        | inr b2 =>
          simp [Matrix.reindex_apply, Matrix.submatrix_apply, he_inr, B]
    have hchar_fac : A.charpoly = (Polynomial.X - Polynomial.C μ) * B.charpoly := by
      rw [← hM_char, ← Matrix.charpoly_reindex e M, hblock,
        Matrix.charpoly_fromBlocks_zero₂₁]
      congr 1
      rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_one]
      simp [topLeft]
    have hroots : A.charpoly.roots = μ ::ₘ B.charpoly.roots := by
      rw [hchar_fac, Polynomial.roots_mul]
      · rw [Polynomial.roots_X_sub_C, Multiset.singleton_add]
      · exact mul_ne_zero (Polynomial.X_sub_C_ne_zero μ) (Matrix.charpoly_monic B).ne_zero
    have hsum_le : ‖μ‖ ^ 2 + ∑ i : Fin n, ∑ j : Fin n, ‖B i j‖ ^ 2 ≤
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖M i j‖ ^ 2 := by
      rw [Fin.sum_univ_succ]
      have h0 : ‖μ‖ ^ 2 ≤ ∑ j : Fin (n + 1), ‖M 0 j‖ ^ 2 := by
        rw [Fin.sum_univ_succ]
        have hM00 : M 0 0 = μ := by simpa using hM_col0 0
        rw [hM00]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have h1 : ∑ i : Fin n, ∑ j : Fin n, ‖B i j‖ ^ 2 ≤
          ∑ i : Fin n, ∑ j : Fin (n + 1), ‖M i.succ j‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Fin.sum_univ_succ]
        exact le_add_of_nonneg_left (sq_nonneg _)
      linarith
    calc ((A.charpoly.roots).map (fun z => ‖z‖ ^ 2)).sum
        = ‖μ‖ ^ 2 + ((B.charpoly.roots).map (fun z => ‖z‖ ^ 2)).sum := by
          rw [hroots, Multiset.map_cons, Multiset.sum_cons]
      _ ≤ ‖μ‖ ^ 2 + ∑ i : Fin n, ∑ j : Fin n, ‖B i j‖ ^ 2 := by
          linarith [ih B]
      _ ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖M i j‖ ^ 2 := hsum_le
      _ = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖A i j‖ ^ 2 :=
          frobenius_sq_unitary_conj A U hU

/-! ### Section 3: SLLN for Toeplitz–Hankel Frobenius energy & Fubini on `H1 + H2` -/

private lemma slln_sq_seq {Ω : Type} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    (z : ℤ → Ω → ℝ)
    (hind : iIndepFun z volume)
    (hid : ∀ a b, IdentDistrib (z a) (z b) volume volume)
    (hLp : ∀ a, MemLp (z a) 2 volume ∧ ∫ ω, z a ω = 0 ∧ ∫ ω, (z a ω) ^ 2 = 1)
    (idx : ℕ → ℤ) (hidx_inj : Function.Injective idx) :
    ∀ᵐ ω, Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, (z (idx k) ω) ^ 2) / (n : ℝ))
      atTop (nhds 1) := by
  let X : ℕ → Ω → ℝ := fun k ω => (z (idx k) ω) ^ 2
  have hX0_int : Integrable (X 0) volume := (hLp (idx 0)).1.integrable_sq
  have hX_ind : Pairwise (Function.onFun (fun f g => IndepFun f g volume) X) := by
    intro i j hij
    have hne : idx i ≠ idx j := fun h => hij (hidx_inj h)
    have h_ij : IndepFun (z (idx i)) (z (idx j)) volume := hind.indepFun hne
    exact h_ij.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hX_id : ∀ k, IdentDistrib (X k) (X 0) volume volume := by
    intro k
    exact (hid (idx k) (idx 0)).comp (measurable_id.pow_const 2)
  have h_slln := ProbabilityTheory.strong_law_ae_real X hX0_int hX_ind hX_id
  have hint1 : ∫ ω, X 0 ω = 1 := (hLp (idx 0)).2.2
  simpa [X, hint1] using h_slln

private lemma frobenius_energy_eventually_bounded {Ω : Type} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    (x y : ℤ → Ω → ℝ)
    (hind : iIndepFun (fun i : ℤ ⊕ ℤ => Sum.elim x y i) volume)
    (hidx : ∀ a b, IdentDistrib (x a) (x b) volume volume)
    (hidy : ∀ a b, IdentDistrib (y a) (y b) volume volume)
    (hLpx : ∀ a, MemLp (x a) 2 volume ∧ ∫ ω, x a ω = 0 ∧ ∫ ω, (x a ω) ^ 2 = 1)
    (hLpy : ∀ b, MemLp (y b) 2 volume ∧ ∫ ω, y b ω = 0 ∧ ∫ ω, (y b ω) ^ 2 = 1) :
    ∀ᵐ ω, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n,
        ‖scaledM (fun a => x a ω) (fun b => y b ω) n i j‖ ^ 2 ≤ C := by
  have hindx : iIndepFun x volume :=
    hind.precomp (g := Sum.inl) Sum.inl_injective
  have hindy : iIndepFun y volume :=
    hind.precomp (g := Sum.inr) Sum.inr_injective
  have h1 := slln_sq_seq x hindx hidx hLpx (fun k : ℕ => (k : ℤ))
    (fun a b h => Int.ofNat.inj h)
  have h2 := slln_sq_seq x hindx hidx hLpx (fun k : ℕ => -((k : ℤ) + 1))
    (fun a b h => by dsimp only at h; omega)
  have h3 := slln_sq_seq y hindy hidy hLpy (fun k : ℕ => (k : ℤ))
    (fun a b h => Int.ofNat.inj h)
  filter_upwards [h1, h2, h3] with ω hω1 hω2 hω3
  have h3_double : Tendsto (fun n : ℕ =>
      (∑ k ∈ Finset.range (2 * n + 1), (y (k : ℤ) ω) ^ 2) / ((2 * n + 1 : ℕ) : ℝ))
      atTop (nhds 1) :=
    hω3.comp (tendsto_atTop_mono (fun n : ℕ => by change n ≤ 2 * n + 1; omega) tendsto_id)
  have h_prod : Tendsto (fun n : ℕ =>
      (((∑ k ∈ Finset.range n, (x (k : ℤ) ω) ^ 2) / (n : ℝ)) +
       ((∑ k ∈ Finset.range n, (x (-((k : ℤ) + 1)) ω) ^ 2) / (n : ℝ))) *
      (3 * ((∑ k ∈ Finset.range (2 * n + 1), (y (k : ℤ) ω) ^ 2) / ((2 * n + 1 : ℕ) : ℝ))))
      atTop (nhds ((1 + 1) * (3 * 1))) :=
    (hω1.add hω2).mul (tendsto_const_nhds.mul h3_double)
  have h_ev : ∀ᶠ n : ℕ in atTop,
      (((∑ k ∈ Finset.range n, (x (k : ℤ) ω) ^ 2) / (n : ℝ)) +
       ((∑ k ∈ Finset.range n, (x (-((k : ℤ) + 1)) ω) ^ 2) / (n : ℝ))) *
      (3 * ((∑ k ∈ Finset.range (2 * n + 1), (y (k : ℤ) ω) ^ 2) / ((2 * n + 1 : ℕ) : ℝ))) ≤ 7 := by
    have hlt := (tendsto_order.mp h_prod).2 7 (by norm_num)
    filter_upwards [hlt] with n hn using le_of_lt hn
  rcases Filter.eventually_atTop.mp h_ev with ⟨N, hN⟩
  let f : ℕ → ℝ := fun n =>
    (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n,
      ‖scaledM (fun a => x a ω) (fun b => y b ω) n i j‖ ^ 2
  let C : ℝ := max 7 (∑ n ∈ Finset.range (N + 1), f n)
  refine ⟨C, le_trans (by norm_num) (le_max_left _ _), fun n hn => ?_⟩
  by_cases hlt : n < N + 1
  · have hfn_nn : ∀ m ∈ Finset.range (N + 1), 0 ≤ f m := fun m _ => by
      dsimp only [f]
      exact mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    calc f n ≤ ∑ m ∈ Finset.range (N + 1), f m :=
          Finset.single_le_sum hfn_nn (Finset.mem_range.mpr hlt)
      _ ≤ C := le_max_right _ _
  · have hnN : N ≤ n := by omega
    have hbound : f n ≤
        (((∑ k ∈ Finset.range n, (x (k : ℤ) ω) ^ 2) / (n : ℝ)) +
         ((∑ k ∈ Finset.range n, (x (-((k : ℤ) + 1)) ω) ^ 2) / (n : ℝ))) *
        (3 * ((∑ k ∈ Finset.range (2 * n + 1), (y (k : ℤ) ω) ^ 2) / ((2 * n + 1 : ℕ) : ℝ))) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have h_entry : ∀ i j : Fin n,
          ‖scaledM (fun a => x a ω) (fun b => y b ω) n i j‖ ^ 2 =
            (1 / (n : ℝ)) * ((x (((i : ℕ) + 1 : ℤ) - ((j : ℕ) + 1 : ℤ)) ω) ^ 2 *
              (y (((i : ℕ) + 1 : ℤ) + ((j : ℕ) + 1 : ℤ)) ω) ^ 2) := by
        intro i j
        simp only [scaledM, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, one_div,
          inv_pow, Real.sq_sqrt (le_of_lt hn_pos)]
      have hf_eq : f n = (1 / (n : ℝ) ^ 2) *
          ∑ i : Fin n, ∑ j : Fin n,
            (x (((i : ℕ) + 1 : ℤ) - ((j : ℕ) + 1 : ℤ)) ω) ^ 2 *
              (y (((i : ℕ) + 1 : ℤ) + ((j : ℕ) + 1 : ℤ)) ω) ^ 2 := by
        dsimp only [f]
        simp_rw [h_entry, ← Finset.mul_sum]
        ring
      have hsum_prod :
          ∑ i : Fin n, ∑ j : Fin n,
            (x (((i : ℕ) + 1 : ℤ) - ((j : ℕ) + 1 : ℤ)) ω) ^ 2 *
              (y (((i : ℕ) + 1 : ℤ) + ((j : ℕ) + 1 : ℤ)) ω) ^ 2 ≤
          ((∑ k ∈ Finset.range n, (x (k : ℤ) ω) ^ 2) +
           (∑ k ∈ Finset.range n, (x (-((k : ℤ) + 1)) ω) ^ 2)) *
          (∑ k ∈ Finset.range (2 * n + 1), (y (k : ℤ) ω) ^ 2) := by
        let Sx : Finset ℤ :=
          (Finset.range n).image (fun k : ℕ => (k : ℤ)) ∪
          (Finset.range n).image (fun k : ℕ => -((k : ℤ) + 1))
        let Sy : Finset ℤ := (Finset.range (2 * n + 1)).image (fun k : ℕ => (k : ℤ))
        have hdisj : Disjoint
            ((Finset.range n).image (fun k : ℕ => (k : ℤ)))
            ((Finset.range n).image (fun k : ℕ => -((k : ℤ) + 1))) := by
          rw [Finset.disjoint_left]
          intro a ha hb
          rcases Finset.mem_image.mp ha with ⟨k1, _, rfl⟩
          rcases Finset.mem_image.mp hb with ⟨k2, _, hEq⟩
          omega
        have hSx_sum : ∑ a ∈ Sx, (x a ω) ^ 2 =
            (∑ k ∈ Finset.range n, (x (k : ℤ) ω) ^ 2) +
            (∑ k ∈ Finset.range n, (x (-((k : ℤ) + 1)) ω) ^ 2) := by
          dsimp only [Sx]
          rw [Finset.sum_union hdisj]
          congr 1
          · exact Finset.sum_image (by intro a _ b _ h; exact Int.ofNat.inj h)
          · exact Finset.sum_image (by
              intro a _ b _ h
              dsimp only at h
              omega)
        have hSy_sum : ∑ b ∈ Sy, (y b ω) ^ 2 =
            ∑ k ∈ Finset.range (2 * n + 1), (y (k : ℤ) ω) ^ 2 := by
          dsimp only [Sy]
          exact Finset.sum_image (by intro a _ b _ h; exact Int.ofNat.inj h)
        rw [← hSx_sum, ← hSy_sum, Finset.sum_mul_sum]
        conv_rhs => rw [← Finset.sum_product']
        let φ : Fin n × Fin n → ℤ × ℤ := fun p =>
          ((((p.1 : ℕ) + 1 : ℤ) - ((p.2 : ℕ) + 1 : ℤ)),
           (((p.1 : ℕ) + 1 : ℤ) + ((p.2 : ℕ) + 1 : ℤ)))
        have hφ_inj : Function.Injective φ := by
          intro p q hpq
          simp only [φ, Prod.mk.injEq] at hpq
          ext <;> omega
        have hφ_mem : ∀ p : Fin n × Fin n, φ p ∈ Sx ×ˢ Sy := by
          intro p
          refine Finset.mem_product.mpr ⟨?_, ?_⟩
          · dsimp only [φ, Sx]
            by_cases hle : (p.2 : ℕ) ≤ (p.1 : ℕ)
            · apply Finset.mem_union_left
              refine Finset.mem_image.mpr ⟨(p.1 : ℕ) - (p.2 : ℕ), ?_, ?_⟩
              · rw [Finset.mem_range]; omega
              · omega
            · apply Finset.mem_union_right
              refine Finset.mem_image.mpr ⟨(p.2 : ℕ) - (p.1 : ℕ) - 1, ?_, ?_⟩
              · rw [Finset.mem_range]; omega
              · omega
          · dsimp only [φ, Sy]
            refine Finset.mem_image.mpr ⟨(p.1 : ℕ) + (p.2 : ℕ) + 2, ?_, ?_⟩
            · rw [Finset.mem_range]; omega
            · omega
        rw [← Fintype.sum_prod_type']
        calc ∑ p : Fin n × Fin n, (x (φ p).1 ω) ^ 2 * (y (φ p).2 ω) ^ 2
            = ∑ q ∈ Finset.univ.image φ, (x q.1 ω) ^ 2 * (y q.2 ω) ^ 2 := by
              rw [Finset.sum_image (fun a _ b _ h => hφ_inj h)]
          _ ≤ ∑ q ∈ Sx ×ˢ Sy, (x q.1 ω) ^ 2 * (y q.2 ω) ^ 2 := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
              intro q hq
              rcases Finset.mem_image.mp hq with ⟨p, _, rfl⟩
              exact hφ_mem p
      have hratio : (1 : ℝ) / (n : ℝ) ≤ 3 / ((2 * n + 1 : ℕ) : ℝ) := by
        have hpos1 : (0 : ℝ) < (n : ℝ) := hn_pos
        have hpos2 : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by positivity
        rw [div_le_div_iff₀ hpos1 hpos2]
        have : (2 * n + 1 : ℝ) ≤ 3 * (n : ℝ) := by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        push_cast
        linarith
      rw [hf_eq]
      have hSy_nn : 0 ≤ ∑ k ∈ Finset.range (2 * n + 1), (y (k : ℤ) ω) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc (1 / (n : ℝ) ^ 2) *
            ∑ i : Fin n, ∑ j : Fin n,
              (x (((i : ℕ) + 1 : ℤ) - ((j : ℕ) + 1 : ℤ)) ω) ^ 2 *
                (y (((i : ℕ) + 1 : ℤ) + ((j : ℕ) + 1 : ℤ)) ω) ^ 2
          ≤ (1 / (n : ℝ) ^ 2) *
            (((∑ k ∈ Finset.range n, (x (k : ℤ) ω) ^ 2) +
              (∑ k ∈ Finset.range n, (x (-((k : ℤ) + 1)) ω) ^ 2)) *
             (∑ k ∈ Finset.range (2 * n + 1), (y (k : ℤ) ω) ^ 2)) :=
            mul_le_mul_of_nonneg_left hsum_prod (by positivity)
        _ = (((∑ k ∈ Finset.range n, (x (k : ℤ) ω) ^ 2) / (n : ℝ)) +
             ((∑ k ∈ Finset.range n, (x (-((k : ℤ) + 1)) ω) ^ 2) / (n : ℝ))) *
            ((1 / (n : ℝ)) * (∑ k ∈ Finset.range (2 * n + 1), (y (k : ℤ) ω) ^ 2)) := by
            ring
        _ ≤ (((∑ k ∈ Finset.range n, (x (k : ℤ) ω) ^ 2) / (n : ℝ)) +
             ((∑ k ∈ Finset.range n, (x (-((k : ℤ) + 1)) ω) ^ 2) / (n : ℝ))) *
            ((3 / ((2 * n + 1 : ℕ) : ℝ)) * (∑ k ∈ Finset.range (2 * n + 1), (y (k : ℤ) ω) ^ 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right hratio hSy_nn
        _ = (((∑ k ∈ Finset.range n, (x (k : ℤ) ω) ^ 2) / (n : ℝ)) +
             ((∑ k ∈ Finset.range n, (x (-((k : ℤ) + 1)) ω) ^ 2) / (n : ℝ))) *
            (3 * ((∑ k ∈ Finset.range (2 * n + 1), (y (k : ℤ) ω) ^ 2) / ((2 * n + 1 : ℕ) : ℝ))) := by
            ring
    exact le_trans (le_trans hbound (hN n hnN)) (le_max_left _ _)

private lemma measurable_logDetPot_pair {Ω : Type} [MeasureSpace Ω]
    (x y : ℤ → Ω → ℝ) (hmx : ∀ a, Measurable (x a)) (hmy : ∀ b, Measurable (y b)) (n : ℕ) :
    Measurable (fun p : Ω × ℂ =>
      logDetPot (scaledM (fun a => x a p.1) (fun b => y b p.1) n) p.2) := by
  unfold logDetPot
  refine measurable_const.mul (Real.measurable_log.comp (Complex.measurable_re.comp ?_))
  have hentry : ∀ i j : Fin n, Measurable (fun p : Ω × ℂ =>
      ((scaledM (fun a => x a p.1) (fun b => y b p.1) n -
        p.2 • (1 : Matrix (Fin n) (Fin n) ℂ)).conjTranspose *
       (scaledM (fun a => x a p.1) (fun b => y b p.1) n -
        p.2 • (1 : Matrix (Fin n) (Fin n) ℂ))) i j) := by
    have hB : ∀ i j : Fin n, Measurable (fun p : Ω × ℂ =>
        (scaledM (fun a => x a p.1) (fun b => y b p.1) n -
          p.2 • (1 : Matrix (Fin n) (Fin n) ℂ)) i j) := by
      intro i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, scaledM]
      refine (Complex.measurable_ofReal.comp ?_).sub ?_
      · exact measurable_const.mul (((hmx _).comp measurable_fst).mul ((hmy _).comp measurable_fst))
      · split_ifs
        · simp [measurable_snd]
        · simp [measurable_const]
    intro i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.measurable_sum _ fun k _ => ?_
    exact (Complex.continuous_conj.measurable.comp (hB k i)).mul (hB k j)
  simp only [Matrix.det_apply]
  refine Finset.measurable_sum _ fun σ _ => ?_
  exact (Finset.measurable_prod _ fun i _ => hentry (σ i) i).const_smul (Equiv.Perm.sign σ)

private lemma measurable_circPot : Measurable circPot := by
  unfold circPot
  refine Measurable.ite ?_ ?_ (Real.measurable_log.comp continuous_norm.measurable)
  · exact measurableSet_le continuous_norm.measurable measurable_const
  · exact ((continuous_norm.measurable.pow_const 2).sub measurable_const).div_const 2

private lemma ae_ae_logDetPot_tendsto {Ω : Type} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    (x y : ℤ → Ω → ℝ)
    (hmx : ∀ a, Measurable (x a)) (hmy : ∀ b, Measurable (y b))
    (h1 : ∀ᵐ z ∂(volume.restrict (Metric.closedBall (0 : ℂ) 2)),
      ∀ᵐ ω, ∀ k : ℕ, ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ᶠ n in atTop,
        let A := scaledM (fun a => x a ω) (fun b => y b ω) n
        |(1 / (2 * (n : ℝ))) * Real.log
            ((((A - z • 1).conjTranspose * (A - z • 1) +
              (((1 / (((m : ℝ) + 1) ^ 2) : ℝ) : ℂ) • 1)).det).re) -
          circPot z| ≤ 1 / ((k : ℝ) + 1))
    (h2 : ∀ᵐ z ∂(volume.restrict (Metric.closedBall (0 : ℂ) 2)),
      ∀ᵐ ω, ∀ k : ℕ, ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ᶠ n in atTop,
        let A := scaledM (fun a => x a ω) (fun b => y b ω) n
        |(1 / (2 * (n : ℝ))) * Real.log
            ((((A - z • 1).conjTranspose * (A - z • 1) +
              (((1 / (((m : ℝ) + 1) ^ 2) : ℝ) : ℂ) • 1)).det).re) -
          logDetPot A z| ≤ 1 / ((k : ℝ) + 1)) :
    ∀ᵐ ω, ∀ᵐ z ∂(volume.restrict (Metric.closedBall (0 : ℂ) 2)),
      Tendsto (fun n => logDetPot (scaledM (fun a => x a ω) (fun b => y b ω) n) z)
        atTop (nhds (circPot z)) := by
  have h_zae : ∀ᵐ z ∂(volume.restrict (Metric.closedBall (0 : ℂ) 2)),
      ∀ᵐ ω, Tendsto (fun n => logDetPot (scaledM (fun a => x a ω) (fun b => y b ω) n) z)
        atTop (nhds (circPot z)) := by
    filter_upwards [h1, h2] with z hz1 hz2
    filter_upwards [hz1, hz2] with ω hω1 hω2
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h2k : 2 / ((k : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ hk_pos]
      have : 2 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
      linarith
    obtain ⟨m1, hm1⟩ := hω1 k
    obtain ⟨m2, hm2⟩ := hω2 k
    let m := max m1 m2
    have hev := (hm1 m (le_max_left _ _)).and (hm2 m (le_max_right _ _))
    rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨ha, hb⟩ := hN n hn
    rw [Real.dist_eq]
    let A := scaledM (fun a => x a ω) (fun b => y b ω) n
    let regVal : ℝ := (1 / (2 * (n : ℝ))) * Real.log
      ((((A - z • 1).conjTranspose * (A - z • 1) +
        (((1 / (((m : ℝ) + 1) ^ 2) : ℝ) : ℂ) • 1)).det).re)
    have ha' : |regVal - circPot z| ≤ 1 / ((k : ℝ) + 1) := ha
    have hb' : |logDetPot A z - regVal| ≤ 1 / ((k : ℝ) + 1) := by
      rw [abs_sub_comm]
      exact hb
    have htri : |logDetPot A z - circPot z| ≤ 2 / ((k : ℝ) + 1) := by
      have hsub := abs_sub_le (logDetPot A z) regVal (circPot z)
      have hsum : (1 : ℝ) / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) = 2 / ((k : ℝ) + 1) := by ring
      linarith
    exact lt_of_le_of_lt htri h2k
  have hmeas_diff : ∀ n : ℕ, Measurable (fun p : Ω × ℂ =>
      logDetPot (scaledM (fun a => x a p.1) (fun b => y b p.1) n) p.2 - circPot p.2) := fun n =>
    (measurable_logDetPot_pair x y hmx hmy n).sub (measurable_circPot.comp measurable_snd)
  have hmeas_set : MeasurableSet {p : Ω × ℂ |
      Tendsto (fun n => logDetPot (scaledM (fun a => x a p.1) (fun b => y b p.1) n) p.2)
        atTop (nhds (circPot p.2))} := by
    have hset_eq : {p : Ω × ℂ |
        Tendsto (fun n => logDetPot (scaledM (fun a => x a p.1) (fun b => y b p.1) n) p.2)
          atTop (nhds (circPot p.2))} =
      {p : Ω × ℂ |
        Tendsto (fun n => logDetPot (scaledM (fun a => x a p.1) (fun b => y b p.1) n) p.2 -
          circPot p.2) atTop (nhds 0)} := by
      ext p
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h; simpa using h.sub (tendsto_const_nhds (x := circPot p.2))
      · intro h; simpa using h.add (tendsto_const_nhds (x := circPot p.2))
    rw [hset_eq]
    exact measurableSet_tendsto (nhds (0 : ℝ)) hmeas_diff
  exact (Measure.ae_ae_comm (μ := volume)
    (ν := volume.restrict (Metric.closedBall (0 : ℂ) 2)) hmeas_set).mpr h_zae

/-! ### Section 4: Uniform `L²` integrability of `logDetPot` & Vitali `L² → L¹` convergence -/

private lemma r_mul_abs_log_le_sqrt {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    r * |Real.log r| ≤ 2 * Real.sqrt r := by
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
  have hlog_neg : Real.log r ≤ 0 := Real.log_nonpos (le_of_lt hr0) hr1
  rw [abs_of_nonpos hlog_neg]
  have hs2 : ((Real.sqrt r)⁻¹) ^ 2 = r⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (le_of_lt hr0)]
  have hlog_inv : -Real.log r = 2 * Real.log (Real.sqrt r)⁻¹ := by
    calc -Real.log r = Real.log (r⁻¹) := (Real.log_inv r).symm
      _ = Real.log (((Real.sqrt r)⁻¹) ^ 2) := by rw [hs2]
      _ = 2 * Real.log (Real.sqrt r)⁻¹ := by rw [Real.log_pow]; push_cast; ring
  have hle : Real.log (Real.sqrt r)⁻¹ ≤ (Real.sqrt r)⁻¹ :=
    le_trans (Real.log_le_sub_one_of_pos (inv_pos.mpr hsr)) (by linarith)
  have hmul : r * (Real.sqrt r)⁻¹ = Real.sqrt r := by
    have hsq := Real.mul_self_sqrt (le_of_lt hr0)
    field_simp [hsr.ne']
    linarith
  calc r * -Real.log r = 2 * (r * Real.log (Real.sqrt r)⁻¹) := by rw [hlog_inv]; ring
    _ ≤ 2 * (r * (Real.sqrt r)⁻¹) := by
        gcongr
    _ = 2 * Real.sqrt r := by rw [hmul]

private lemma r_mul_log_sq_le {r R : ℝ} (hr0 : 0 < r) (hrR : r ≤ R) :
    r * (Real.log r) ^ 2 ≤ max 16 (R ^ 3) := by
  by_cases hr1 : r ≤ 1
  · let s : ℝ := (Real.sqrt (Real.sqrt r))⁻¹
    have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
    have hssr : 0 < Real.sqrt (Real.sqrt r) := Real.sqrt_pos.mpr hsr
    have hs_pos : 0 < s := inv_pos.mpr hssr
    have hs4 : s ^ 4 = r⁻¹ := by
      dsimp only [s]
      rw [inv_pow]
      have hsq1 : Real.sqrt (Real.sqrt r) ^ 2 = Real.sqrt r := Real.sq_sqrt (le_of_lt hsr)
      have hsq2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt (le_of_lt hr0)
      have h4 : Real.sqrt (Real.sqrt r) ^ 4 = r := by
        calc Real.sqrt (Real.sqrt r) ^ 4 = (Real.sqrt (Real.sqrt r) ^ 2) ^ 2 := by ring
          _ = Real.sqrt r ^ 2 := by rw [hsq1]
          _ = r := hsq2
      rw [h4]
    have hlog_neg : Real.log r ≤ 0 := Real.log_nonpos (le_of_lt hr0) hr1
    have hlog_s : Real.log s ≤ s := le_trans (Real.log_le_sub_one_of_pos hs_pos) (by linarith)
    have hlog_bound : -Real.log r ≤ 4 * s := by
      have h1 : -Real.log r = Real.log (r⁻¹) := (Real.log_inv r).symm
      rw [h1, ← hs4, Real.log_pow]
      push_cast
      linarith
    have hsq_bound : (Real.log r) ^ 2 ≤ 16 * s ^ 2 := by
      have hnn : 0 ≤ -Real.log r := neg_nonneg.mpr hlog_neg
      nlinarith
    have hr_s2 : r * s ^ 2 = Real.sqrt r := by
      dsimp only [s]
      rw [inv_pow, Real.sq_sqrt (le_of_lt hsr)]
      have hsq2 : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt (le_of_lt hr0)
      field_simp [hsr.ne']
      linarith
    have hsqrt_le : Real.sqrt r ≤ 1 := by
      calc Real.sqrt r ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hr1
        _ = 1 := Real.sqrt_one
    have hfinal : r * (Real.log r) ^ 2 ≤ 16 := by
      calc r * (Real.log r) ^ 2 ≤ r * (16 * s ^ 2) :=
            mul_le_mul_of_nonneg_left hsq_bound (le_of_lt hr0)
        _ = 16 * (r * s ^ 2) := by ring
        _ = 16 * Real.sqrt r := by rw [hr_s2]
        _ ≤ 16 * 1 := by linarith
        _ = 16 := by ring
    exact le_trans hfinal (le_max_left _ _)
  · push Not at hr1
    have hlog_nn : 0 ≤ Real.log r := Real.log_nonneg (le_of_lt hr1)
    have hlog_le : Real.log r ≤ r := le_trans (Real.log_le_sub_one_of_pos hr0) (by linarith)
    have hsq : (Real.log r) ^ 2 ≤ R ^ 2 := by nlinarith
    have hfinal : r * (Real.log r) ^ 2 ≤ R ^ 3 := by
      calc r * (Real.log r) ^ 2 ≤ R * R ^ 2 :=
            mul_le_mul hrR hsq (sq_nonneg _) (le_trans (le_of_lt hr0) hrR)
        _ = R ^ 3 := by ring
    exact le_trans hfinal (le_max_right _ _)

private lemma volume_closedBall_ne_top (c : ℂ) (R : ℝ) :
    volume (Metric.closedBall c R) ≠ ⊤ := by
  rw [Complex.volume_closedBall]
  exact (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top).ne

private lemma integrableOn_log_norm_sq_ball (R : ℝ) (_hR : 0 < R) :
    IntegrableOn (fun z : ℂ => (Real.log ‖z‖) ^ 2) (Metric.closedBall (0 : ℂ) R) volume := by
  rw [← integrable_indicator_iff measurableSet_closedBall]
  let g : ℂ → ℝ := Set.indicator (Metric.closedBall (0 : ℂ) R) (fun z => (Real.log ‖z‖) ^ 2)
  have hmeas : Measurable g :=
    ((Real.measurable_log.comp continuous_norm.measurable).pow_const 2).indicator
      measurableSet_closedBall
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  change (∫⁻ z : ℂ, ENNReal.ofReal ‖g z‖) < ⊤
  have h_eq : ∀ z, ENNReal.ofReal ‖g z‖ = ENNReal.ofReal (g z) := by
    intro z
    have hnn : 0 ≤ g z := Set.indicator_nonneg (fun _ _ => sq_nonneg _) z
    rw [Real.norm_of_nonneg hnn]
  simp_rw [h_eq]
  rw [← Complex.lintegral_comp_polarCoord_symm]
  let M : ℝ := max (16 : ℝ) (R ^ 3)
  have hle : (∫⁻ p in polarCoord.target,
      ENNReal.ofReal p.1 • ENNReal.ofReal (g (Complex.polarCoord.symm p))) ≤
      ∫⁻ p in Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal M := by
    rw [polarCoord_target]
    rw [← MeasureTheory.lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo)]
    rw [← MeasureTheory.lintegral_indicator (measurableSet_Ioc.prod measurableSet_Ioo)]
    refine MeasureTheory.lintegral_mono fun p => ?_
    by_cases hp : p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi
    · rw [Set.indicator_of_mem hp]
      rcases hp with ⟨hp1, hp2⟩
      have hr0 : 0 < p.1 := hp1
      by_cases hleR : p.1 ≤ R
      · have hp' : p ∈ Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hr0, hleR⟩, hp2⟩
        rw [Set.indicator_of_mem hp']
        have hmem : Complex.polarCoord.symm p ∈ Metric.closedBall (0 : ℂ) R := by
          rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_polarCoord_symm,
            abs_of_pos hr0]
          exact hleR
        simp only [smul_eq_mul, g, Set.indicator_of_mem hmem, Complex.norm_polarCoord_symm,
          abs_of_pos hr0, ← ENNReal.ofReal_mul (le_of_lt hr0)]
        exact ENNReal.ofReal_le_ofReal (r_mul_log_sq_le hr0 hleR)
      · push Not at hleR
        have hnotmem : Complex.polarCoord.symm p ∉ Metric.closedBall (0 : ℂ) R := by
          rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_polarCoord_symm,
            abs_of_pos hr0]
          linarith
        dsimp only [g]
        rw [Set.indicator_of_notMem hnotmem, ENNReal.ofReal_zero, smul_zero]
        exact bot_le
    · rw [Set.indicator_of_notMem hp]
      exact bot_le
  refine lt_of_le_of_lt hle ?_
  rw [MeasureTheory.setLIntegral_const]
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioo]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

private lemma integrableOn_log_norm_ball (R : ℝ) (hR : 0 < R) :
    IntegrableOn (fun z : ℂ => Real.log ‖z‖) (Metric.closedBall (0 : ℂ) R) volume := by
  have hsq := integrableOn_log_norm_sq_ball R hR
  have hconst : IntegrableOn (fun _ : ℂ => (1 : ℝ)) (Metric.closedBall (0 : ℂ) R) volume :=
    integrableOn_const (volume_closedBall_ne_top 0 R)
  refine (hconst.add hsq).mono'
    (Real.measurable_log.comp continuous_norm.measurable).aestronglyMeasurable ?_
  filter_upwards with z
  change |Real.log ‖z‖| ≤ 1 + (Real.log ‖z‖) ^ 2
  nlinarith [sq_abs (Real.log ‖z‖), sq_nonneg (|Real.log ‖z‖| - 1)]

private lemma integrableOn_log_sub_sq (w : ℂ) :
    IntegrableOn (fun z : ℂ => (Real.log ‖w - z‖) ^ 2) (Metric.closedBall (0 : ℂ) 2) volume := by
  have hsub : Metric.closedBall (0 : ℂ) 2 ⊆
      (fun z => w - z) ⁻¹' Metric.closedBall (0 : ℂ) (‖w‖ + 2) := by
    intro z hz
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    calc ‖w - z‖ ≤ ‖w‖ + ‖z‖ := norm_sub_le w z
      _ ≤ ‖w‖ + 2 := by linarith
  have hR : 0 < ‖w‖ + 2 := by positivity
  have hball := integrableOn_log_norm_sq_ball (‖w‖ + 2) hR
  have hmp : MeasurePreserving (fun z : ℂ => w - z) volume volume :=
    Measure.measurePreserving_sub_left volume w
  have hcomp : IntegrableOn (fun z : ℂ => (Real.log ‖w - z‖) ^ 2)
      ((fun z : ℂ => w - z) ⁻¹' Metric.closedBall (0 : ℂ) (‖w‖ + 2)) volume :=
    (hmp.integrableOn_comp_preimage (Homeomorph.subLeft w).measurableEmbedding).mpr hball
  exact hcomp.mono_set hsub

private lemma integrableOn_log_sub (w : ℂ) :
    IntegrableOn (fun z : ℂ => Real.log ‖w - z‖) (Metric.closedBall (0 : ℂ) 2) volume := by
  have hconst : IntegrableOn (fun _ : ℂ => (1 : ℝ)) (Metric.closedBall (0 : ℂ) 2) volume :=
    integrableOn_const (volume_closedBall_ne_top 0 2)
  refine (hconst.add (integrableOn_log_sub_sq w)).mono'
    (Real.measurable_log.comp (continuous_const.sub continuous_id).norm.measurable).aestronglyMeasurable ?_
  filter_upwards with z
  change |Real.log ‖w - z‖| ≤ 1 + (Real.log ‖w - z‖) ^ 2
  nlinarith [sq_abs (Real.log ‖w - z‖), sq_nonneg (|Real.log ‖w - z‖| - 1)]

private lemma integral_log_sub_sq_le (w : ℂ) :
    ∫ z in Metric.closedBall (0 : ℂ) 2, (Real.log ‖w - z‖) ^ 2 ≤
      (∫ z in Metric.closedBall (0 : ℂ) 5, (Real.log ‖z‖) ^ 2) +
        (16 * Real.pi) * ‖w‖ ^ 2 := by
  have h5_int := integrableOn_log_norm_sq_ball 5 (by norm_num)
  have h5_nn : 0 ≤ ∫ z in Metric.closedBall (0 : ℂ) 5, (Real.log ‖z‖) ^ 2 :=
    setIntegral_nonneg measurableSet_closedBall (fun _ _ => sq_nonneg _)
  by_cases hw : ‖w‖ ≤ 3
  · have hmp : MeasurePreserving (fun z : ℂ => w - z) volume volume :=
      Measure.measurePreserving_sub_left volume w
    have hpre : Metric.closedBall (0 : ℂ) 2 = (fun z : ℂ => w - z) ⁻¹' Metric.closedBall w 2 := by
      ext z
      simp [Metric.mem_closedBall, dist_eq_norm]
    have hchange : ∫ z in Metric.closedBall (0 : ℂ) 2, (Real.log ‖w - z‖) ^ 2 =
        ∫ u in Metric.closedBall w 2, (Real.log ‖u‖) ^ 2 := by
      rw [hpre]
      exact hmp.setIntegral_preimage_emb (Homeomorph.subLeft w).measurableEmbedding
        (fun u => (Real.log ‖u‖) ^ 2) (Metric.closedBall w 2)
    have hsub : Metric.closedBall w 2 ⊆ Metric.closedBall (0 : ℂ) 5 := by
      intro u hu
      rw [Metric.mem_closedBall, dist_zero_right]
      rw [Metric.mem_closedBall, dist_eq_norm] at hu
      calc ‖u‖ = ‖(u - w) + w‖ := by ring_nf
        _ ≤ ‖u - w‖ + ‖w‖ := norm_add_le _ _
        _ ≤ 2 + 3 := by linarith
        _ = 5 := by norm_num
    have hle : ∫ u in Metric.closedBall w 2, (Real.log ‖u‖) ^ 2 ≤
        ∫ u in Metric.closedBall (0 : ℂ) 5, (Real.log ‖u‖) ^ 2 :=
      setIntegral_mono_set h5_int (ae_of_all _ fun _ => sq_nonneg _)
        (Filter.Eventually.of_forall hsub)
    rw [hchange]
    have hpi : 0 ≤ 16 * Real.pi * ‖w‖ ^ 2 := by positivity
    linarith
  · push Not at hw
    have hpt : ∀ z ∈ Metric.closedBall (0 : ℂ) 2,
        (Real.log ‖w - z‖) ^ 2 ≤ 4 * ‖w‖ ^ 2 := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      have hlo : 1 ≤ ‖w - z‖ := by
        have htri := norm_sub_norm_le w z
        linarith
      have hhi : ‖w - z‖ ≤ 2 * ‖w‖ := by
        calc ‖w - z‖ ≤ ‖w‖ + ‖z‖ := norm_sub_le w z
          _ ≤ ‖w‖ + 2 := by linarith
          _ ≤ 2 * ‖w‖ := by linarith
      have hlog_nn : 0 ≤ Real.log ‖w - z‖ := Real.log_nonneg hlo
      have hlog_le : Real.log ‖w - z‖ ≤ 2 * ‖w‖ := by
        have h1 : Real.log ‖w - z‖ ≤ ‖w - z‖ - 1 :=
          Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hlo)
        linarith
      nlinarith
    have hconst_int : IntegrableOn (fun _ : ℂ => 4 * ‖w‖ ^ 2)
        (Metric.closedBall (0 : ℂ) 2) volume :=
      integrableOn_const (volume_closedBall_ne_top 0 2)
    have hvol : (volume (Metric.closedBall (0 : ℂ) 2)).toReal = 4 * Real.pi := by
      have hpi_coe : (NNReal.pi : ℝ) = Real.pi := rfl
      rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (by norm_num), ENNReal.coe_toReal, hpi_coe]
      ring
    calc ∫ z in Metric.closedBall (0 : ℂ) 2, (Real.log ‖w - z‖) ^ 2
        ≤ ∫ _ in Metric.closedBall (0 : ℂ) 2, (4 * ‖w‖ ^ 2) :=
          setIntegral_mono_on (integrableOn_log_sub_sq w) hconst_int measurableSet_closedBall hpt
      _ = (volume (Metric.closedBall (0 : ℂ) 2)).toReal * (4 * ‖w‖ ^ 2) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real]
      _ = (16 * Real.pi) * ‖w‖ ^ 2 := by rw [hvol]; ring
      _ ≤ (∫ z in Metric.closedBall (0 : ℂ) 5, (Real.log ‖z‖) ^ 2) +
            (16 * Real.pi) * ‖w‖ ^ 2 := by linarith

private lemma two_mul_sum_le (a : ℝ) (s : Multiset ℝ) :
    2 * a * s.sum ≤ (s.card : ℝ) * a ^ 2 + (s.map (fun x => x ^ 2)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b t ih =>
    simp only [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one,
      Multiset.map_cons]
    nlinarith [sq_nonneg (a - b)]

private lemma multiset_sq_sum_le_card_mul_sum_sq (s : Multiset ℝ) :
    s.sum ^ 2 ≤ (s.card : ℝ) * (s.map (fun x => x ^ 2)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one,
      Multiset.map_cons]
    have hcs := two_mul_sum_le a s
    nlinarith

private lemma integrableOn_multiset_log_sub_sq (s : Multiset ℂ) :
    IntegrableOn (fun z : ℂ => (s.map (fun w => (Real.log ‖w - z‖) ^ 2)).sum)
      (Metric.closedBall (0 : ℂ) 2) volume := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (integrableOn_log_sub_sq a).add ih

private lemma esmIntegral_log_sq_le {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    (esmIntegral A (fun w => Real.log ‖w - z‖)) ^ 2 ≤
      esmIntegral A (fun w => (Real.log ‖w - z‖) ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  unfold esmIntegral
  have hcard : A.charpoly.roots.card = n := charpoly_roots_card A
  have hcs := multiset_sq_sum_le_card_mul_sum_sq
    (A.charpoly.roots.map (fun w => Real.log ‖w - z‖))
  simp only [Multiset.card_map, hcard, Multiset.map_map, Function.comp_def] at hcs
  rw [mul_pow, one_div]
  have hdiv : (n : ℝ)⁻¹ ^ 2 * ((A.charpoly.roots.map (fun w => Real.log ‖w - z‖)).sum) ^ 2 ≤
      (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * (A.charpoly.roots.map (fun w => (Real.log ‖w - z‖) ^ 2)).sum) :=
    mul_le_mul_of_nonneg_left hcs (by positivity)
  have hsimp : (n : ℝ)⁻¹ ^ 2 *
      ((n : ℝ) * (A.charpoly.roots.map (fun w => (Real.log ‖w - z‖) ^ 2)).sum) =
      (n : ℝ)⁻¹ * (A.charpoly.roots.map (fun w => (Real.log ‖w - z‖) ^ 2)).sum := by
    field_simp [hn_pos.ne']
  linarith

private lemma integrableOn_logDetPot_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    IntegrableOn (fun z : ℂ => (logDetPot A z) ^ 2) (Metric.closedBall (0 : ℂ) 2) volume := by
  have hae : (fun z => (logDetPot A z) ^ 2) =ᵐ[volume.restrict (Metric.closedBall (0 : ℂ) 2)]
      (fun z => (esmIntegral A (fun w => Real.log ‖w - z‖)) ^ 2) := by
    have h := ae_restrict_of_ae (s := Metric.closedBall (0 : ℂ) 2) (logDetPot_ae_eq_esmIntegral_log A)
    filter_upwards [h] with z hz
    rw [hz]
  rw [IntegrableOn, integrable_congr hae]
  have hdom : IntegrableOn (fun z : ℂ => esmIntegral A (fun w => (Real.log ‖w - z‖) ^ 2))
      (Metric.closedBall (0 : ℂ) 2) volume := by
    unfold esmIntegral
    exact (integrableOn_multiset_log_sub_sq A.charpoly.roots).const_mul _
  have hmeas_esm : Measurable (fun z : ℂ => esmIntegral A (fun w => Real.log ‖w - z‖)) := by
    unfold esmIntegral
    refine measurable_const.mul ?_
    induction A.charpoly.roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      exact (Real.measurable_log.comp (continuous_const.sub continuous_id).norm.measurable).add ih
  refine hdom.mono' (hmeas_esm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hn0 : n = 0
  · subst hn0
    simp [esmIntegral]
  · exact esmIntegral_log_sq_le (Nat.pos_of_ne_zero hn0) A z

private lemma integral_logDetPot_sq_le {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℂ) :
    ∫ z in Metric.closedBall (0 : ℂ) 2, (logDetPot A z) ^ 2 ≤
      (∫ z in Metric.closedBall (0 : ℂ) 5, (Real.log ‖z‖) ^ 2) +
        (16 * Real.pi) * ((1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2) := by
  have hae : (fun z => (logDetPot A z) ^ 2) =ᵐ[volume.restrict (Metric.closedBall (0 : ℂ) 2)]
      (fun z => (esmIntegral A (fun w => Real.log ‖w - z‖)) ^ 2) := by
    have h := ae_restrict_of_ae (s := Metric.closedBall (0 : ℂ) 2) (logDetPot_ae_eq_esmIntegral_log A)
    filter_upwards [h] with z hz
    rw [hz]
  rw [integral_congr_ae hae]
  have hsum_int : ∀ s : Multiset ℂ,
      ∫ z in Metric.closedBall (0 : ℂ) 2, (s.map (fun w => (Real.log ‖w - z‖) ^ 2)).sum =
        (s.map (fun w => ∫ z in Metric.closedBall (0 : ℂ) 2, (Real.log ‖w - z‖) ^ 2)).sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      rw [integral_add (integrableOn_log_sub_sq a) (integrableOn_multiset_log_sub_sq s), ih]
  have hint_lhs : IntegrableOn (fun z : ℂ => (esmIntegral A (fun w => Real.log ‖w - z‖)) ^ 2)
      (Metric.closedBall (0 : ℂ) 2) volume :=
    Integrable.congr (integrableOn_logDetPot_sq A) hae
  have hint_rhs : IntegrableOn (fun z : ℂ => esmIntegral A (fun w => (Real.log ‖w - z‖) ^ 2))
      (Metric.closedBall (0 : ℂ) 2) volume := by
    unfold esmIntegral
    exact (integrableOn_multiset_log_sub_sq A.charpoly.roots).const_mul _
  calc ∫ z in Metric.closedBall (0 : ℂ) 2, (esmIntegral A (fun w => Real.log ‖w - z‖)) ^ 2
      ≤ ∫ z in Metric.closedBall (0 : ℂ) 2, esmIntegral A (fun w => (Real.log ‖w - z‖) ^ 2) :=
        setIntegral_mono_on hint_lhs hint_rhs measurableSet_closedBall
          (fun z _ => esmIntegral_log_sq_le hn A z)
    _ = esmIntegral A (fun w => ∫ z in Metric.closedBall (0 : ℂ) 2, (Real.log ‖w - z‖) ^ 2) := by
        unfold esmIntegral
        rw [integral_const_mul, hsum_int]
    _ ≤ esmIntegral A (fun w =>
          (∫ z in Metric.closedBall (0 : ℂ) 5, (Real.log ‖z‖) ^ 2) +
            (16 * Real.pi) * ‖w‖ ^ 2) :=
        esmIntegral_mono A integral_log_sub_sq_le
    _ = (∫ z in Metric.closedBall (0 : ℂ) 5, (Real.log ‖z‖) ^ 2) +
          (16 * Real.pi) * ((1 / (n : ℝ)) * ((A.charpoly.roots).map (fun w => ‖w‖ ^ 2)).sum) := by
        rw [esmIntegral_add, esmIntegral_const hn]
        congr 1
        unfold esmIntegral
        have hsmul : ∀ s : Multiset ℂ,
            (s.map (fun w => (16 * Real.pi) * ‖w‖ ^ 2)).sum =
              (16 * Real.pi) * (s.map (fun w => ‖w‖ ^ 2)).sum := by
          intro s
          induction s using Multiset.induction_on with
          | empty => simp
          | cons a s ih => simp [ih]; ring
        rw [hsmul]
        ring
    _ ≤ (∫ z in Metric.closedBall (0 : ℂ) 5, (Real.log ‖z‖) ^ 2) +
          (16 * Real.pi) * ((1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2) := by
        have hsch := schur_ineq n A
        have hcoef : 0 ≤ (16 * Real.pi) * (1 / (n : ℝ)) := by positivity
        nlinarith

private lemma integrableOn_circPot_sq :
    IntegrableOn (fun z : ℂ => (circPot z) ^ 2) (Metric.closedBall (0 : ℂ) 2) volume := by
  have hconst : IntegrableOn (fun _ : ℂ => (1 : ℝ)) (Metric.closedBall (0 : ℂ) 2) volume :=
    integrableOn_const (volume_closedBall_ne_top 0 2)
  refine hconst.mono' (measurable_circPot.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  unfold circPot
  split_ifs with h1
  · have h0 : 0 ≤ ‖z‖ := norm_nonneg z
    have hsq : ‖z‖ ^ 2 ≤ 1 := by nlinarith
    have hsq0 : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
    nlinarith
  · push Not at h1
    have hlog_nn : 0 ≤ Real.log ‖z‖ := Real.log_nonneg (le_of_lt h1)
    have hlog_le : Real.log ‖z‖ ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (lt_trans zero_lt_one h1)
      linarith
    nlinarith

private lemma integrableOn_circPot :
    IntegrableOn circPot (Metric.closedBall (0 : ℂ) 2) volume := by
  have hconst : IntegrableOn (fun _ : ℂ => (1 : ℝ)) (Metric.closedBall (0 : ℂ) 2) volume :=
    integrableOn_const (volume_closedBall_ne_top 0 2)
  refine (hconst.add integrableOn_circPot_sq).mono' measurable_circPot.aestronglyMeasurable ?_
  filter_upwards with z
  change |circPot z| ≤ 1 + (circPot z) ^ 2
  nlinarith [sq_abs (circPot z), sq_nonneg (|circPot z| - 1)]

private lemma integrableOn_logDetPot {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    IntegrableOn (logDetPot A) (Metric.closedBall (0 : ℂ) 2) volume := by
  have hconst : IntegrableOn (fun _ : ℂ => (1 : ℝ)) (Metric.closedBall (0 : ℂ) 2) volume :=
    integrableOn_const (volume_closedBall_ne_top 0 2)
  have hae := ae_restrict_of_ae (s := Metric.closedBall (0 : ℂ) 2) (logDetPot_ae_eq_esmIntegral_log A)
  have hmeas_esm : Measurable (fun z : ℂ => esmIntegral A (fun w => Real.log ‖w - z‖)) := by
    unfold esmIntegral
    refine measurable_const.mul ?_
    induction A.charpoly.roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      exact (Real.measurable_log.comp (continuous_const.sub continuous_id).norm.measurable).add ih
  have hmeas : AEStronglyMeasurable (logDetPot A) (volume.restrict (Metric.closedBall (0 : ℂ) 2)) :=
    hmeas_esm.aestronglyMeasurable.congr (Filter.EventuallyEq.symm hae)
  refine (hconst.add (integrableOn_logDetPot_sq A)).mono' hmeas ?_
  filter_upwards with z
  change |logDetPot A z| ≤ 1 + (logDetPot A z) ^ 2
  nlinarith [sq_abs (logDetPot A z), sq_nonneg (|logDetPot A z| - 1)]

private lemma tendsto_L1_of_ae_tendsto_of_L2_bound
    {u : ℕ → ℂ → ℝ} {U : ℂ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hmeas : ∀ n, AEStronglyMeasurable (u n) (volume.restrict (Metric.closedBall (0 : ℂ) 2)))
    (hu_sq : ∀ n, IntegrableOn (fun z => (u n z) ^ 2) (Metric.closedBall (0 : ℂ) 2) volume)
    (hU_meas : AEStronglyMeasurable U (volume.restrict (Metric.closedBall (0 : ℂ) 2)))
    (hU_sq : IntegrableOn (fun z => (U z) ^ 2) (Metric.closedBall (0 : ℂ) 2) volume)
    (hbound : ∀ n, 1 ≤ n → ∫ z in Metric.closedBall (0 : ℂ) 2, (u n z) ^ 2 ≤ K)
    (hae : ∀ᵐ z ∂(volume.restrict (Metric.closedBall (0 : ℂ) 2)),
      Tendsto (fun n => u n z) atTop (nhds (U z))) :
    Tendsto (fun n => ∫ z in Metric.closedBall (0 : ℂ) 2, |u n z - U z|) atTop (nhds 0) := by
  let μ : Measure ℂ := volume.restrict (Metric.closedBall (0 : ℂ) 2)
  have hfin : IsFiniteMeasure μ := ⟨by
    simp only [μ, Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr (volume_closedBall_ne_top 0 2)⟩
  let KU : ℝ := ∫ z, (U z) ^ 2 ∂μ
  have hKU_nn : 0 ≤ KU := integral_nonneg (fun _ => sq_nonneg _)
  let C : ℝ := 2 * (K + KU)
  have hC_nn : 0 ≤ C := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := max 1 (4 * (C + 1) / ε)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCM : C / M < ε / 2 := by
    have hM_ge : 4 * (C + 1) / ε ≤ M := le_max_right _ _
    rw [div_lt_iff₀ hM_pos]
    have h1 : 4 * (C + 1) ≤ M * ε := by
      have := (div_le_iff₀ hε).mp hM_ge
      linarith
    linarith
  have hdct : Tendsto (fun n => ∫ z, min |u n z - U z| M ∂μ) atTop (nhds 0) := by
    have h0 : ∫ _ : ℂ, (0 : ℝ) ∂μ = 0 := integral_zero _ _
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (fun _ => M) ?_ (integrable_const M) ?_ ?_
    · intro n
      exact (continuous_id.min continuous_const).comp_aestronglyMeasurable
        (continuous_abs.comp_aestronglyMeasurable ((hmeas n).sub hU_meas))
    · intro n
      filter_upwards with z
      rw [Real.norm_of_nonneg (le_min (abs_nonneg _) (le_of_lt hM_pos))]
      exact min_le_right _ _
    · filter_upwards [hae] with z hz
      have hsub : Tendsto (fun n => |u n z - U z|) atTop (nhds 0) := by
        simpa using (hz.sub (tendsto_const_nhds (x := U z))).abs
      have hmin : Tendsto (fun n => min |u n z - U z| M) atTop (nhds (min 0 M)) :=
        hsub.min tendsto_const_nhds
      rwa [min_eq_left (le_of_lt hM_pos)] at hmin
  rcases Metric.tendsto_atTop.mp hdct (ε / 2) (half_pos hε) with ⟨N, hN⟩
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hgn_sq_int : Integrable (fun z => (u n z - U z) ^ 2) μ := by
    have h2 : Integrable (fun z => 2 * (u n z) ^ 2 + 2 * (U z) ^ 2) μ :=
      ((hu_sq n).const_mul 2).add (hU_sq.const_mul 2)
    refine h2.mono' (((hmeas n).sub hU_meas).pow 2) ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (u n z + U z)]
  have hgn_sq_le : ∫ z, (u n z - U z) ^ 2 ∂μ ≤ C := by
    have h2 : Integrable (fun z => 2 * (u n z) ^ 2 + 2 * (U z) ^ 2) μ :=
      ((hu_sq n).const_mul 2).add (hU_sq.const_mul 2)
    calc ∫ z, (u n z - U z) ^ 2 ∂μ
        ≤ ∫ z, (2 * (u n z) ^ 2 + 2 * (U z) ^ 2) ∂μ :=
          integral_mono hgn_sq_int h2 (fun z => by nlinarith [sq_nonneg (u n z + U z)])
      _ = 2 * (∫ z, (u n z) ^ 2 ∂μ) + 2 * (∫ z, (U z) ^ 2 ∂μ) := by
          rw [integral_add ((hu_sq n).const_mul 2) (hU_sq.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ ≤ 2 * K + 2 * KU := by linarith [hbound n hn1]
      _ = C := by ring
  have hgn_int : Integrable (fun z => |u n z - U z|) μ := by
    refine ((integrable_const (1 : ℝ)).add hgn_sq_int).mono'
      (continuous_abs.comp_aestronglyMeasurable ((hmeas n).sub hU_meas)) ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    change |u n z - U z| ≤ 1 + (u n z - U z) ^ 2
    nlinarith [sq_abs (u n z - U z), sq_nonneg (|u n z - U z| - 1)]
  have hmin_int : Integrable (fun z => min |u n z - U z| M) μ := by
    refine (integrable_const M).mono'
      ((continuous_id.min continuous_const).comp_aestronglyMeasurable
        (continuous_abs.comp_aestronglyMeasurable ((hmeas n).sub hU_meas))) ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (le_min (abs_nonneg _) (le_of_lt hM_pos))]
    exact min_le_right _ _
  have htail_le : ∀ z, |u n z - U z| ≤ min |u n z - U z| M + (u n z - U z) ^ 2 / M := by
    intro z
    by_cases hle : |u n z - U z| ≤ M
    · rw [min_eq_left hle]
      have : 0 ≤ (u n z - U z) ^ 2 / M := by positivity
      linarith
    · push Not at hle
      rw [min_eq_right (le_of_lt hle)]
      have hsq : M * |u n z - U z| ≤ (u n z - U z) ^ 2 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (u n z - U z)]
      have hdiv : |u n z - U z| ≤ (u n z - U z) ^ 2 / M := (le_div_iff₀ hM_pos).mpr (by linarith)
      linarith
  have h_nn : 0 ≤ ∫ z, |u n z - U z| ∂μ := integral_nonneg (fun _ => abs_nonneg _)
  have hmin_small : ∫ z, min |u n z - U z| M ∂μ < ε / 2 := by
    have hdist := hN n hnN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (fun _ =>
      le_min (abs_nonneg _) (le_of_lt hM_pos)))] at hdist
    exact hdist
  have htot : ∫ z, |u n z - U z| ∂μ < ε := by
    calc ∫ z, |u n z - U z| ∂μ
        ≤ ∫ z, (min |u n z - U z| M + (u n z - U z) ^ 2 / M) ∂μ :=
          integral_mono hgn_int (hmin_int.add (hgn_sq_int.div_const M)) htail_le
      _ = (∫ z, min |u n z - U z| M ∂μ) + (∫ z, (u n z - U z) ^ 2 ∂μ) / M := by
          rw [integral_add hmin_int (hgn_sq_int.div_const M), integral_div]
      _ ≤ (∫ z, min |u n z - U z| M ∂μ) + C / M := by
          gcongr
      _ < ε / 2 + ε / 2 := add_lt_add hmin_small hCM
      _ = ε := add_halves ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h_nn]
  exact htot

/-! ### Section 5: Distributional Laplacian / Green's identities on `ℂ` via polar coordinates -/

private noncomputable def laplacian (φ : ℂ → ℝ) (z : ℂ) : ℝ :=
  fderiv ℝ (fderiv ℝ φ) z 1 1 + fderiv ℝ (fderiv ℝ φ) z Complex.I Complex.I

private noncomputable def eR (θ : ℝ) : ℂ :=
  (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I

private noncomputable def eT (θ : ℝ) : ℂ :=
  (-Real.sin θ : ℂ) + (Real.cos θ : ℂ) * Complex.I

private lemma polarCoord_symm_eq_smul_eR (r θ : ℝ) :
    Complex.polarCoord.symm (r, θ) = r • eR θ := by
  rw [Complex.polarCoord_symm_apply, eR, Complex.real_smul]

private lemma norm_eR (θ : ℝ) : ‖eR θ‖ = 1 := by
  have h := Complex.norm_polarCoord_symm (1, θ)
  rw [polarCoord_symm_eq_smul_eR, one_smul] at h
  simpa using h

private lemma eR_eq_smul (θ : ℝ) : eR θ = Real.cos θ • (1 : ℂ) + Real.sin θ • Complex.I := by
  simp [eR, Complex.real_smul]

private lemma eT_eq_smul (θ : ℝ) : eT θ = (-Real.sin θ) • (1 : ℂ) + Real.cos θ • Complex.I := by
  simp [eT, Complex.real_smul]

private lemma hasDerivAt_eR (θ : ℝ) : HasDerivAt eR (eT θ) θ := by
  have hc : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ)) (-(Real.sin θ : ℂ)) θ := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (Real.hasDerivAt_cos θ)
    exact h.congr_deriv (by simp only [Complex.ofRealCLM_apply, Complex.ofReal_neg])
  have hs : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ) * Complex.I)
      ((Real.cos θ : ℂ) * Complex.I) θ := by
    have h1 : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ)) (Real.cos θ : ℂ) θ := by
      have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (Real.hasDerivAt_sin θ)
      exact h.congr_deriv (by simp only [Complex.ofRealCLM_apply])
    exact h1.mul_const Complex.I
  exact (hc.add hs).congr_deriv (by simp only [eT])

private lemma hasDerivAt_eT (θ : ℝ) : HasDerivAt eT (-eR θ) θ := by
  have hs : HasDerivAt (fun t : ℝ => (-Real.sin t : ℂ)) (-(Real.cos θ : ℂ)) θ := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (Real.hasDerivAt_sin θ).neg
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
      simp only [Function.comp_apply, Pi.neg_apply, Complex.ofRealCLM_apply,
        Complex.ofReal_neg])).congr_deriv (by
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_neg])
  have hc : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ) * Complex.I)
      ((-(Real.sin θ : ℂ)) * Complex.I) θ := by
    have h1 : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ)) (-(Real.sin θ : ℂ)) θ := by
      have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (Real.hasDerivAt_cos θ)
      exact h.congr_deriv (by simp only [Complex.ofRealCLM_apply, Complex.ofReal_neg])
    exact h1.mul_const Complex.I
  exact (hs.add hc).congr_deriv (by simp only [eR]; ring)

private lemma bilinear_rot_trace (H : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (θ : ℝ) :
    H (eR θ) (eR θ) + H (eT θ) (eT θ) = H 1 1 + H Complex.I Complex.I := by
  rw [eR_eq_smul, eT_eq_smul]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  have hcs := Real.cos_sq_add_sin_sq θ
  linear_combination (H 1 1 + H Complex.I Complex.I) * hcs

private lemma continuous_laplacian {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    Continuous (laplacian φ) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have h2 : Continuous (fderiv ℝ (fderiv ℝ φ)) := h1.continuous_fderiv (by norm_num)
  unfold laplacian
  have ha : Continuous (fun z => fderiv ℝ (fderiv ℝ φ) z 1 1) :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp
      ((ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] ℝ) (1 : ℂ)).continuous.comp h2))
  have hb : Continuous (fun z => fderiv ℝ (fderiv ℝ φ) z Complex.I Complex.I) :=
    ((ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.comp
      ((ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] ℝ) Complex.I).continuous.comp h2))
  exact ha.add hb

private lemma fderiv_eq_zero_of_eq_zero_outside {φ : ℂ → ℝ} {R : ℝ}
    (hzero : ∀ z : ℂ, R ≤ ‖z‖ → φ z = 0) {z : ℂ} (hz : R < ‖z‖) :
    fderiv ℝ φ z = 0 ∧ laplacian φ z = 0 := by
  have hopen : IsOpen {w : ℂ | R < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have hev0 : φ =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact hzero w (le_of_lt hw)
  have hf1 : fderiv ℝ φ z = 0 := by
    rw [hev0.fderiv_eq]
    simp
  have hev1 : fderiv ℝ φ =ᶠ[𝓝 z] fun _ => (0 : ℂ →L[ℝ] ℝ) := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    have hw0 : φ =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hw] with u hu
      exact hzero u (le_of_lt hu)
    rw [hw0.fderiv_eq]
    simp
  have hf2 : fderiv ℝ (fderiv ℝ φ) z = 0 := by
    rw [hev1.fderiv_eq]
    simp
  exact ⟨hf1, by simp [laplacian, hf2]⟩

private lemma polar_laplacian_ibp {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {w w' : ℝ → ℝ} (hw : ∀ r ∈ Set.uIcc a b, HasDerivAt w (w' r) r)
    (hw'_cont : ContinuousOn w' (Set.Icc a b)) :
    ∫ r in a..b, ∫ θ in (-Real.pi)..Real.pi, (r * laplacian φ (r • eR θ)) * w r =
      ∫ θ in (-Real.pi)..Real.pi,
        (b * fderiv ℝ φ (b • eR θ) (eR θ) * w b -
         a * fderiv ℝ φ (a • eR θ) (eR θ) * w a -
         ∫ r in a..b, r * fderiv ℝ φ (r • eR θ) (eR θ) * w' r) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have hH : ∀ z, HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) z) z := fun z =>
    (h1.differentiable (by norm_num) z).hasFDerivAt
  have hD_cont : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by norm_num)
  have hH_cont : Continuous (fderiv ℝ (fderiv ℝ φ)) := h1.continuous_fderiv (by norm_num)
  have heR_cont : Continuous eR := by unfold eR; fun_prop
  have heT_cont : Continuous eT := by unfold eT; fun_prop
  let ψ_r : ℝ → ℝ → ℝ := fun r θ => fderiv ℝ φ (r • eR θ) (eR θ)
  let ψ_rr : ℝ → ℝ → ℝ := fun r θ => fderiv ℝ (fderiv ℝ φ) (r • eR θ) (eR θ) (eR θ)
  let ψ_t : ℝ → ℝ → ℝ := fun r θ => r * fderiv ℝ φ (r • eR θ) (eT θ)
  let ψ_tt : ℝ → ℝ → ℝ := fun r θ =>
    r ^ 2 * fderiv ℝ (fderiv ℝ φ) (r • eR θ) (eT θ) (eT θ) - r * fderiv ℝ φ (r • eR θ) (eR θ)
  have hd_ψr : ∀ r θ, HasDerivAt (fun s => ψ_r s θ) (ψ_rr r θ) r := by
    intro r θ
    have hc : HasDerivAt (fun s => fderiv ℝ φ (s • eR θ))
        (fderiv ℝ (fderiv ℝ φ) (r • eR θ) (eR θ)) r := by
      have hsmul : HasDerivAt (fun s : ℝ => s • eR θ) (eR θ) r := by
        simpa using (hasDerivAt_id r).smul_const (eR θ)
      exact (hH (r • eR θ)).comp_hasDerivAt r hsmul
    exact (hc.clm_apply (hasDerivAt_const r (eR θ))).congr_deriv (by simp [ψ_rr])
  have hd_rψr : ∀ r θ, HasDerivAt (fun s => s * ψ_r s θ) (r * ψ_rr r θ + ψ_r r θ) r := by
    intro r θ
    have h := (hasDerivAt_id r).mul (hd_ψr r θ)
    exact h.congr_deriv (by simp only [id]; ring)
  have hd_ψt : ∀ r θ, HasDerivAt (fun t => ψ_t r t) (ψ_tt r θ) θ := by
    intro r θ
    have hcurve : HasDerivAt (fun t : ℝ => r • eR t) (r • eT θ) θ :=
      (hasDerivAt_eR θ).const_smul r
    have hc : HasDerivAt (fun t => fderiv ℝ φ (r • eR t))
        (fderiv ℝ (fderiv ℝ φ) (r • eR θ) (r • eT θ)) θ :=
      (hH (r • eR θ)).comp_hasDerivAt θ hcurve
    have hpair := hc.clm_apply (hasDerivAt_eT θ)
    have hmul := hpair.const_mul r
    refine hmul.congr_deriv ?_
    simp only [map_smul, smul_apply, smul_eq_mul, map_neg, ψ_tt]
    ring
  have hsplit_alg : ∀ r θ, r ≠ 0 →
      (r * laplacian φ (r • eR θ)) * w r =
        (r * ψ_rr r θ + ψ_r r θ) * w r + ((1 / r) * w r) * ψ_tt r θ := by
    intro r θ hr
    have htr := bilinear_rot_trace (fderiv ℝ (fderiv ℝ φ) (r • eR θ)) θ
    unfold laplacian
    rw [← htr]
    dsimp only [ψ_r, ψ_rr, ψ_tt]
    field_simp [hr]
    ring
  have hw_cont : ContinuousOn w (Set.Icc a b) := by
    intro r hr
    rw [Set.uIcc_of_le hab] at hw
    exact (hw r hr).continuousAt.continuousWithinAt
  have hcont_f1 : ContinuousOn (fun p : ℝ × ℝ => (p.1 * ψ_rr p.1 p.2 + ψ_r p.1 p.2) * w p.1)
      (Set.Icc a b ×ˢ Set.Icc (-Real.pi) Real.pi) := by
    have hA : Continuous (fun p : ℝ × ℝ => p.1 * ψ_rr p.1 p.2 + ψ_r p.1 p.2) := by
      have hsmul : Continuous (fun p : ℝ × ℝ => p.1 • eR p.2) :=
        continuous_fst.smul (heR_cont.comp continuous_snd)
      have h_r : Continuous (fun p : ℝ × ℝ => ψ_r p.1 p.2) :=
        (hD_cont.comp hsmul).clm_apply (heR_cont.comp continuous_snd)
      have h_rr : Continuous (fun p : ℝ × ℝ => ψ_rr p.1 p.2) :=
        ((hH_cont.comp hsmul).clm_apply (heR_cont.comp continuous_snd)).clm_apply
          (heR_cont.comp continuous_snd)
      exact (continuous_fst.mul h_rr).add h_r
    exact hA.continuousOn.mul (hw_cont.comp continuous_fst.continuousOn (fun p hp => hp.1))
  have hstep1 : ∀ r ∈ Set.Icc a b,
      ∫ θ in (-Real.pi)..Real.pi, (r * laplacian φ (r • eR θ)) * w r =
        ∫ θ in (-Real.pi)..Real.pi, (r * ψ_rr r θ + ψ_r r θ) * w r := by
    intro r hr
    have hr0 : r ≠ 0 := (lt_of_lt_of_le ha hr.1).ne'
    have hcongr : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        (r * laplacian φ (r • eR θ)) * w r =
          (r * ψ_rr r θ + ψ_r r θ) * w r + ((1 / r) * w r) * ψ_tt r θ :=
      fun θ _ => hsplit_alg r θ hr0
    rw [intervalIntegral.integral_congr hcongr]
    have hcont1 : Continuous (fun θ => (r * ψ_rr r θ + ψ_r r θ) * w r) := by
      have hsmul : Continuous (fun θ : ℝ => r • eR θ) := by fun_prop
      have h_r : Continuous (fun θ => ψ_r r θ) := (hD_cont.comp hsmul).clm_apply heR_cont
      have h_rr : Continuous (fun θ => ψ_rr r θ) :=
        ((hH_cont.comp hsmul).clm_apply heR_cont).clm_apply heR_cont
      exact ((continuous_const.mul h_rr).add h_r).mul continuous_const
    have hcont2 : Continuous (fun θ => ψ_tt r θ) := by
      have hsmul : Continuous (fun θ : ℝ => r • eR θ) := by fun_prop
      have h_r : Continuous (fun θ => ψ_r r θ) := (hD_cont.comp hsmul).clm_apply heR_cont
      have h_tt : Continuous (fun θ => fderiv ℝ (fderiv ℝ φ) (r • eR θ) (eT θ) (eT θ)) :=
        ((hH_cont.comp hsmul).clm_apply heT_cont).clm_apply heT_cont
      exact (continuous_const.mul h_tt).sub (continuous_const.mul h_r)
    have hcont2' : Continuous (fun θ => ((1 / r) * w r) * ψ_tt r θ) := continuous_const.mul hcont2
    rw [intervalIntegral.integral_add (hcont1.intervalIntegrable _ _)
      (hcont2'.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
    have hper : ∫ θ in (-Real.pi)..Real.pi, ψ_tt r θ = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd_ψt r θ)
        (hcont2.intervalIntegrable _ _)]
      have heR_per : eR Real.pi = eR (-Real.pi) := by simp [eR]
      have heT_per : eT Real.pi = eT (-Real.pi) := by simp [eT]
      simp [ψ_t, heR_per, heT_per]
    rw [hper, mul_zero, add_zero]
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [intervalIntegral.integral_congr (fun r hr => hstep1 r (by rwa [Set.uIcc_of_le hab] at hr))]
  have hswap :
      ∫ r in a..b, ∫ θ in (-Real.pi)..Real.pi, (r * ψ_rr r θ + ψ_r r θ) * w r =
      ∫ θ in (-Real.pi)..Real.pi, ∫ r in a..b, (r * ψ_rr r θ + ψ_r r θ) * w r := by
    simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hpi_le]
    have hint_prod : Integrable
        (Function.uncurry fun r θ => (r * ψ_rr r θ + ψ_r r θ) * w r)
        ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) := by
      rw [Measure.prod_restrict]
      exact (hcont_f1.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    exact MeasureTheory.integral_integral_swap hint_prod
  rw [hswap]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hcont_v' : ContinuousOn (fun r => r * ψ_rr r θ + ψ_r r θ) (Set.Icc a b) := by
    have hsmul : Continuous (fun r : ℝ => r • eR θ) := continuous_id.smul continuous_const
    have h_r : Continuous (fun r => ψ_r r θ) := (hD_cont.comp hsmul).clm_apply continuous_const
    have h_rr : Continuous (fun r => ψ_rr r θ) :=
      ((hH_cont.comp hsmul).clm_apply continuous_const).clm_apply continuous_const
    exact ((continuous_id.mul h_rr).add h_r).continuousOn
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := w) (v := fun r => r * ψ_r r θ)
    (u' := w') (v' := fun r => r * ψ_rr r θ + ψ_r r θ)
    hw (fun r _ => hd_rψr r θ)
    (hw'_cont.intervalIntegrable_of_Icc hab)
    (hcont_v'.intervalIntegrable_of_Icc hab)
  have hcomm : (∫ r in a..b, (r * ψ_rr r θ + ψ_r r θ) * w r) =
      ∫ r in a..b, w r * (r * ψ_rr r θ + ψ_r r θ) :=
    intervalIntegral.integral_congr fun r _ => mul_comm _ _
  rw [hcomm, hibp]
  have hcomm2 : (∫ r in a..b, w' r * (r * ψ_r r θ)) =
      ∫ r in a..b, r * ψ_r r θ * w' r :=
    intervalIntegral.integral_congr fun r _ => by ring
  rw [hcomm2]
  dsimp only [ψ_r]
  ring

private lemma polar_integral_eq_Ioc_prod {g : ℂ → ℝ} {R : ℝ} (_hR : 0 < R)
    (hzero : ∀ z : ℂ, R < ‖z‖ → g z = 0) :
    ∫ z : ℂ, g z =
      ∫ p in Set.Ioc (0 : ℝ) R ×ˢ Set.Ioc (-Real.pi) Real.pi,
        p.1 * g (p.1 • eR p.2) := by
  rw [← Complex.integral_comp_polarCoord_symm]
  rw [polarCoord_target]
  have hset_ae : (Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi : Set (ℝ × ℝ)) =ᵐ[volume]
      (Set.Ioc (0 : ℝ) R ×ˢ Set.Ioc (-Real.pi) Real.pi : Set (ℝ × ℝ)) := by
    rw [MeasureTheory.ae_eq_set]
    constructor
    · exact measure_mono_null (fun p hp => False.elim
        (hp.2 ⟨hp.1.1, Set.Ioo_subset_Ioc_self hp.1.2⟩)) measure_empty
    · have hsub_s : (Set.Ioc (0 : ℝ) R ×ˢ Set.Ioc (-Real.pi) Real.pi) \
          (Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi) ⊆
          Set.Ioc (0 : ℝ) R ×ˢ ({Real.pi} : Set ℝ) := by
        intro p hp
        refine ⟨hp.1.1, ?_⟩
        by_contra hne
        exact hp.2 ⟨hp.1.1, ⟨hp.1.2.1, lt_of_le_of_ne hp.1.2.2 hne⟩⟩
      refine measure_mono_null hsub_s ?_
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hsub : ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      p.1 • g (Complex.polarCoord.symm p) =
      ∫ p in Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi,
      p.1 • g (Complex.polarCoord.symm p) := by
    rw [← integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
      ← integral_indicator (measurableSet_Ioc.prod measurableSet_Ioo)]
    congr 1
    ext p
    by_cases hp : p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi
    · rw [Set.indicator_of_mem hp]
      by_cases hle : p.1 ≤ R
      · have hp' : p ∈ Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hp.1, hle⟩, hp.2⟩
        rw [Set.indicator_of_mem hp']
      · push Not at hle
        have hnot : p ∉ Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => by
          linarith [h.1.2]
        rw [Set.indicator_of_notMem hnot]
        have hnorm : R < ‖Complex.polarCoord.symm p‖ := by
          rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1]
          exact hle
        rw [hzero _ hnorm, smul_zero]
    · have hnot : p ∉ Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi :=
        fun h => hp ⟨h.1.1, h.2⟩
      rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hnot]
  rw [hsub, setIntegral_congr_set hset_ae]
  refine setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) fun p _ => ?_
  rw [smul_eq_mul, polarCoord_symm_eq_smul_eR]

private lemma tendsto_polar_annulus_integral {F : ℝ × ℝ → ℝ} {R : ℝ} (hR : 1 < R)
    (hF_int : IntegrableOn F (Set.Ioc (0 : ℝ) R ×ˢ Set.Ioc (-Real.pi) Real.pi) volume) :
    Tendsto (fun k : ℕ =>
      ∫ r in (1 / ((k : ℝ) + 2))..R, ∫ θ in (-Real.pi)..Real.pi, F (r, θ))
      atTop (nhds (∫ p in Set.Ioc (0 : ℝ) R ×ˢ Set.Ioc (-Real.pi) Real.pi, F p)) := by
  let μ : Measure (ℝ × ℝ) :=
    volume.restrict (Set.Ioc (0 : ℝ) R ×ˢ Set.Ioc (-Real.pi) Real.pi)
  let seq : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2)
  have hseq_lt : ∀ k, seq k < R := fun k => by
    have h1 : seq k ≤ 1 := by
      dsimp only [seq]
      rw [div_le_one (by positivity)]
      linarith
    linarith
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let G : ℕ → ℝ × ℝ → ℝ := fun k p =>
    Set.indicator (Set.Ioc (seq k) R ×ˢ Set.Ioc (-Real.pi) Real.pi) F p
  have hG_eq : ∀ k, ∫ p, G k p ∂μ =
      ∫ r in seq k..R, ∫ θ in (-Real.pi)..Real.pi, F (r, θ) := by
    intro k
    have hsub : Set.Ioc (seq k) R ×ˢ Set.Ioc (-Real.pi) Real.pi ⊆
        Set.Ioc (0 : ℝ) R ×ˢ Set.Ioc (-Real.pi) Real.pi :=
      Set.prod_mono (Set.Ioc_subset_Ioc_left (by dsimp only [seq]; positivity)) Set.Subset.rfl
    dsimp only [G, μ]
    rw [integral_indicator (measurableSet_Ioc.prod measurableSet_Ioc),
      Measure.restrict_restrict (measurableSet_Ioc.prod measurableSet_Ioc),
      Set.inter_eq_left.mpr hsub,
      Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hint_k : Integrable F
        ((volume.restrict (Set.Ioc (seq k) R)).prod (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hF_int.mono_set hsub
    rw [MeasureTheory.integral_prod F hint_k]
    simp only [intervalIntegral.integral_of_le (le_of_lt (hseq_lt k)),
      intervalIntegral.integral_of_le hpi_le]
  change Tendsto (fun k : ℕ =>
      ∫ r in seq k..R, ∫ θ in (-Real.pi)..Real.pi, F (r, θ))
      atTop (nhds (∫ p in Set.Ioc (0 : ℝ) R ×ˢ Set.Ioc (-Real.pi) Real.pi, F p))
  simp_rw [← hG_eq]
  refine tendsto_integral_of_dominated_convergence (fun p => ‖F p‖) ?_ hF_int.norm ?_ ?_
  · intro k
    exact hF_int.aestronglyMeasurable.indicator (measurableSet_Ioc.prod measurableSet_Ioc)
  · intro k
    filter_upwards with p
    by_cases hp : p ∈ Set.Ioc (seq k) R ×ˢ Set.Ioc (-Real.pi) Real.pi
    · dsimp only [G]; rw [Set.indicator_of_mem hp]
    · dsimp only [G]; rw [Set.indicator_of_notMem hp, norm_zero]; exact norm_nonneg _
  · filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    rcases hp with ⟨⟨hr0, hrR⟩, hθ⟩
    have hseq_lim : Tendsto seq atTop (nhds 0) := by
      have heq : seq = (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) ∘ (fun k : ℕ => k + 1) := by
        ext k; simp only [seq, Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
      rw [heq]
      exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    have hev : ∀ᶠ k in atTop, seq k < p.1 := (tendsto_order.mp hseq_lim).2 p.1 hr0
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with k hk
    have hmem : p ∈ Set.Ioc (seq k) R ×ˢ Set.Ioc (-Real.pi) Real.pi := ⟨⟨hk, hrR⟩, hθ⟩
    simp [G, Set.indicator_of_mem hmem]

private lemma green_log_zero {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) {R : ℝ} (hR : 1 ≤ R)
    (hzero : ∀ z : ℂ, R ≤ ‖z‖ → φ z = 0) :
    (1 / (2 * Real.pi)) * ∫ z : ℂ, laplacian φ z * Real.log ‖z‖ = φ 0 := by
  let R1 : ℝ := R + 1
  have hR1_gt1 : 1 < R1 := by linarith
  have hR1_pos : 0 < R1 := by positivity
  have hR_lt_R1 : R < R1 := by linarith
  have hD : ∀ z, HasFDerivAt φ (fderiv ℝ φ z) z := fun z =>
    (hφ.differentiable (by norm_num) z).hasFDerivAt
  have hD_cont : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by norm_num)
  have hL_cont : Continuous (laplacian φ) := continuous_laplacian hφ
  have hzero_R1 : ∀ θ, φ (R1 • eR θ) = 0 ∧ fderiv ℝ φ (R1 • eR θ) = 0 := by
    intro θ
    have hnorm : ‖R1 • eR θ‖ = R1 := by
      rw [← polarCoord_symm_eq_smul_eR, Complex.norm_polarCoord_symm, abs_of_pos hR1_pos]
    exact ⟨hzero _ (by linarith), (fderiv_eq_zero_of_eq_zero_outside hzero (by linarith)).1⟩
  have heps_id : ∀ ε : ℝ, 0 < ε → ε < R1 →
      ∫ r in ε..R1, ∫ θ in (-Real.pi)..Real.pi, (r * laplacian φ (r • eR θ)) * Real.log r =
        ∫ θ in (-Real.pi)..Real.pi,
          (φ (ε • eR θ) - ε * fderiv ℝ φ (ε • eR θ) (eR θ) * Real.log ε) := by
    intro ε hε hεR1
    have hw : ∀ r ∈ Set.uIcc ε R1, HasDerivAt Real.log r⁻¹ r := fun r hr => by
      rw [Set.uIcc_of_le (le_of_lt hεR1)] at hr
      exact Real.hasDerivAt_log (lt_of_lt_of_le hε hr.1).ne'
    have hw'_cont : ContinuousOn (fun r : ℝ => r⁻¹) (Set.Icc ε R1) := fun r hr =>
      (continuousAt_inv₀ (lt_of_lt_of_le hε hr.1).ne').continuousWithinAt
    rw [polar_laplacian_ibp hφ hε (le_of_lt hεR1) hw hw'_cont]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hR1_0 := hzero_R1 θ
    rw [hR1_0.2, zero_apply, mul_zero, zero_mul, zero_sub]
    have hinner : ∫ r in ε..R1, r * fderiv ℝ φ (r • eR θ) (eR θ) * r⁻¹ = -φ (ε • eR θ) := by
      have hcongr : ∀ r ∈ Set.uIcc ε R1,
          r * fderiv ℝ φ (r • eR θ) (eR θ) * r⁻¹ = fderiv ℝ φ (r • eR θ) (eR θ) := by
        intro r hr
        rw [Set.uIcc_of_le (le_of_lt hεR1)] at hr
        have hr0 : r ≠ 0 := (lt_of_lt_of_le hε hr.1).ne'
        field_simp [hr0]
      rw [intervalIntegral.integral_congr hcongr]
      have hd : ∀ r ∈ Set.uIcc ε R1,
          HasDerivAt (fun s => φ (s • eR θ)) (fderiv ℝ φ (r • eR θ) (eR θ)) r := fun r _ => by
        have hsmul : HasDerivAt (fun s : ℝ => s • eR θ) (eR θ) r := by
          simpa using (hasDerivAt_id r).smul_const (eR θ)
        exact (hD (r • eR θ)).comp_hasDerivAt r hsmul
      have hcont_d : Continuous (fun r : ℝ => fderiv ℝ φ (r • eR θ) (eR θ)) :=
        (hD_cont.comp (continuous_id.smul continuous_const)).clm_apply continuous_const
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont_d.intervalIntegrable _ _),
        hR1_0.1, zero_sub]
    rw [hinner]
    ring
  -- Bounds for DCT
  obtain ⟨ML0, hML0⟩ := (isCompact_closedBall (0 : ℂ) R1).exists_bound_of_continuousOn
    hL_cont.continuousOn
  let ML : ℝ := max ML0 0
  have hML_nn : 0 ≤ ML := le_max_right _ _
  have hML : ∀ z : ℂ, |laplacian φ z| ≤ ML := fun z => by
    by_cases hz : ‖z‖ ≤ R1
    · have hmem : z ∈ Metric.closedBall (0 : ℂ) R1 := by
        rwa [Metric.mem_closedBall, dist_zero_right]
      exact le_trans (by simpa [Real.norm_eq_abs] using hML0 z hmem) (le_max_left _ _)
    · push Not at hz
      have h0 := (fderiv_eq_zero_of_eq_zero_outside hzero (lt_trans hR_lt_R1 hz)).2
      simp [h0, hML_nn]
  have hF_int : IntegrableOn
      (fun p : ℝ × ℝ => (p.1 * laplacian φ (p.1 • eR p.2)) * Real.log p.1)
      (Set.Ioc (0 : ℝ) R1 ×ˢ Set.Ioc (-Real.pi) Real.pi) volume := by
    let B : ℝ := ML * (R1 + max 16 (R1 ^ 3))
    have hdom : IntegrableOn (fun _ : ℝ × ℝ => B)
        (Set.Ioc (0 : ℝ) R1 ×ˢ Set.Ioc (-Real.pi) Real.pi) volume := by
      refine integrableOn_const ?_
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
      exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne
    have hmeas_p : Measurable (fun p : ℝ × ℝ =>
        (p.1 * laplacian φ (p.1 • eR p.2)) * Real.log p.1) :=
      (measurable_fst.mul (hL_cont.measurable.comp
        (continuous_fst.smul ((by unfold eR; fun_prop : Continuous eR).comp
          continuous_snd)).measurable)).mul (Real.measurable_log.comp measurable_fst)
    refine hdom.mono' hmeas_p.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    rcases hp with ⟨⟨hr0, hrR1⟩, _⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hr0]
    have h1 : p.1 * |Real.log p.1| ≤ R1 + max 16 (R1 ^ 3) := by
      have hsq := r_mul_log_sq_le hr0 hrR1
      have hle : p.1 * |Real.log p.1| ≤ p.1 + p.1 * (Real.log p.1) ^ 2 := by
        nlinarith [sq_abs (Real.log p.1), sq_nonneg (|Real.log p.1| - 1)]
      linarith
    calc p.1 * |laplacian φ (p.1 • eR p.2)| * |Real.log p.1|
        = |laplacian φ (p.1 • eR p.2)| * (p.1 * |Real.log p.1|) := by ring
      _ ≤ ML * (R1 + max 16 (R1 ^ 3)) :=
          mul_le_mul (hML _) h1 (mul_nonneg (le_of_lt hr0) (abs_nonneg _)) hML_nn
  have hlhs_tendsto : Tendsto (fun k : ℕ =>
      ∫ r in (1 / ((k : ℝ) + 2))..R1, ∫ θ in (-Real.pi)..Real.pi,
        (r * laplacian φ (r • eR θ)) * Real.log r)
      atTop (nhds (∫ z : ℂ, laplacian φ z * Real.log ‖z‖)) := by
    have hpol := polar_integral_eq_Ioc_prod
      (g := fun z : ℂ => laplacian φ z * Real.log ‖z‖) hR1_pos (fun z hz => by
        rw [(fderiv_eq_zero_of_eq_zero_outside hzero (lt_trans hR_lt_R1 hz)).2, zero_mul])
    have hcongr_pol : ∫ p in Set.Ioc (0 : ℝ) R1 ×ˢ Set.Ioc (-Real.pi) Real.pi,
        p.1 * (laplacian φ (p.1 • eR p.2) * Real.log ‖p.1 • eR p.2‖) =
        ∫ p in Set.Ioc (0 : ℝ) R1 ×ˢ Set.Ioc (-Real.pi) Real.pi,
          (p.1 * laplacian φ (p.1 • eR p.2)) * Real.log p.1 := by
      refine setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp => ?_
      have hr0 : 0 < p.1 := hp.1.1
      rw [← polarCoord_symm_eq_smul_eR, Complex.norm_polarCoord_symm, abs_of_pos hr0]
      ring
    rw [hpol, hcongr_pol]
    exact tendsto_polar_annulus_integral hR1_gt1 hF_int
  -- RHS limit
  let seq : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2)
  have hseq_pos : ∀ k, 0 < seq k := fun k => by dsimp only [seq]; positivity
  have hseq_le1 : ∀ k, seq k ≤ 1 := fun k => by
    dsimp only [seq]; rw [div_le_one (by positivity)]; linarith
  have hseq_lt : ∀ k, seq k < R1 := fun k => lt_of_le_of_lt (hseq_le1 k) hR1_gt1
  have hseq_tendsto : Tendsto seq atTop (nhds 0) := by
    have heq : seq = (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) ∘ (fun k : ℕ => k + 1) := by
      ext k; simp only [seq, Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    rw [heq]
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  obtain ⟨Mφ0, hMφ0⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hφ.continuous.continuousOn
  obtain ⟨MD0, hMD0⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hD_cont.continuousOn
  let Mφ : ℝ := max Mφ0 0
  let MD : ℝ := max MD0 0
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hrhs_tendsto : Tendsto (fun k : ℕ =>
      ∫ θ in (-Real.pi)..Real.pi,
        (φ (seq k • eR θ) - seq k * fderiv ℝ φ (seq k • eR θ) (eR θ) * Real.log (seq k)))
      atTop (nhds (2 * Real.pi * φ 0)) := by
    have hconst : ∫ θ in (-Real.pi)..Real.pi, φ 0 = 2 * Real.pi * φ 0 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← hconst]
    simp only [intervalIntegral.integral_of_le hpi_le]
    refine tendsto_integral_of_dominated_convergence (fun _ => Mφ + 2 * MD) ?_
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)) ?_ ?_
    · intro k
      have heR_cont : Continuous eR := by unfold eR; fun_prop
      have hsmul : Continuous (fun θ : ℝ => seq k • eR θ) := by fun_prop
      have hcont : Continuous (fun θ : ℝ =>
          φ (seq k • eR θ) - seq k * fderiv ℝ φ (seq k • eR θ) (eR θ) * Real.log (seq k)) :=
        (hφ.continuous.comp hsmul).sub
          ((continuous_const.mul ((hD_cont.comp hsmul).clm_apply heR_cont)).mul continuous_const)
      exact hcont.aestronglyMeasurable
    · intro k
      filter_upwards with θ
      have hmem : seq k • eR θ ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, ← polarCoord_symm_eq_smul_eR,
          Complex.norm_polarCoord_symm, abs_of_pos (hseq_pos k)]
        exact hseq_le1 k
      have h1 : |φ (seq k • eR θ)| ≤ Mφ :=
        le_trans (by simpa [Real.norm_eq_abs] using hMφ0 _ hmem) (le_max_left _ _)
      have h2 : ‖fderiv ℝ φ (seq k • eR θ)‖ ≤ MD :=
        le_trans (hMD0 _ hmem) (le_max_left _ _)
      have h3 : |fderiv ℝ φ (seq k • eR θ) (eR θ)| ≤ MD := by
        calc |fderiv ℝ φ (seq k • eR θ) (eR θ)|
            = ‖fderiv ℝ φ (seq k • eR θ) (eR θ)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ φ (seq k • eR θ)‖ * ‖eR θ‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ φ (seq k • eR θ)‖ := by rw [norm_eR, mul_one]
          _ ≤ MD := h2
      have h4 : seq k * |Real.log (seq k)| ≤ 2 := by
        have hsq := r_mul_abs_log_le_sqrt (hseq_pos k) (hseq_le1 k)
        have hle : Real.sqrt (seq k) ≤ 1 := by
          calc Real.sqrt (seq k) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (hseq_le1 k)
            _ = 1 := Real.sqrt_one
        linarith
      rw [Real.norm_eq_abs]
      have h5 : |seq k * fderiv ℝ φ (seq k • eR θ) (eR θ) * Real.log (seq k)| ≤ 2 * MD := by
        rw [abs_mul, abs_mul, abs_of_pos (hseq_pos k)]
        calc seq k * |fderiv ℝ φ (seq k • eR θ) (eR θ)| * |Real.log (seq k)|
            = (seq k * |Real.log (seq k)|) * |fderiv ℝ φ (seq k • eR θ) (eR θ)| := by ring
          _ ≤ 2 * MD := mul_le_mul h4 h3 (abs_nonneg _) (by norm_num)
      linarith [abs_sub (φ (seq k • eR θ))
        (seq k * fderiv ℝ φ (seq k • eR θ) (eR θ) * Real.log (seq k))]
    · filter_upwards with θ
      have hpt1 : Tendsto (fun k => φ (seq k • eR θ)) atTop (nhds (φ 0)) := by
        have h0 : Tendsto (fun k => seq k • eR θ) atTop (nhds (0 : ℂ)) := by
          simpa using hseq_tendsto.smul_const (eR θ)
        exact (hφ.continuous.tendsto 0).comp h0
      have hpt2 : Tendsto (fun k =>
          seq k * fderiv ℝ φ (seq k • eR θ) (eR θ) * Real.log (seq k)) atTop (nhds 0) := by
        refine squeeze_zero_norm (a := fun k => 2 * MD * Real.sqrt (seq k)) (fun k => ?_) ?_
        · have hmem : seq k • eR θ ∈ Metric.closedBall (0 : ℂ) 1 := by
            rw [Metric.mem_closedBall, dist_zero_right, ← polarCoord_symm_eq_smul_eR,
              Complex.norm_polarCoord_symm, abs_of_pos (hseq_pos k)]
            exact hseq_le1 k
          have h3 : |fderiv ℝ φ (seq k • eR θ) (eR θ)| ≤ MD := by
            calc |fderiv ℝ φ (seq k • eR θ) (eR θ)|
                = ‖fderiv ℝ φ (seq k • eR θ) (eR θ)‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖fderiv ℝ φ (seq k • eR θ)‖ * ‖eR θ‖ := ContinuousLinearMap.le_opNorm _ _
              _ = ‖fderiv ℝ φ (seq k • eR θ)‖ := by rw [norm_eR, mul_one]
              _ ≤ MD := le_trans (hMD0 _ hmem) (le_max_left _ _)
          have h4 := r_mul_abs_log_le_sqrt (hseq_pos k) (hseq_le1 k)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hseq_pos k)]
          calc seq k * |fderiv ℝ φ (seq k • eR θ) (eR θ)| * |Real.log (seq k)|
              = (seq k * |Real.log (seq k)|) * |fderiv ℝ φ (seq k • eR θ) (eR θ)| := by ring
            _ ≤ (2 * Real.sqrt (seq k)) * MD :=
                mul_le_mul h4 h3 (abs_nonneg _) (by positivity)
            _ = 2 * MD * Real.sqrt (seq k) := by ring
        · have hsqrt0 : Tendsto (fun k => Real.sqrt (seq k)) atTop (nhds 0) := by
            simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hseq_tendsto
          simpa using hsqrt0.const_mul (2 * MD)
      simpa using hpt1.sub hpt2
  have heq_seq : ∀ k,
      (∫ r in seq k..R1, ∫ θ in (-Real.pi)..Real.pi,
        (r * laplacian φ (r • eR θ)) * Real.log r) =
      ∫ θ in (-Real.pi)..Real.pi,
        (φ (seq k • eR θ) - seq k * fderiv ℝ φ (seq k • eR θ) (eR θ) * Real.log (seq k)) :=
    fun k => heps_id (seq k) (hseq_pos k) (hseq_lt k)
  have huniq : ∫ z : ℂ, laplacian φ z * Real.log ‖z‖ = 2 * Real.pi * φ 0 :=
    tendsto_nhds_unique hlhs_tendsto (by simpa only [← heq_seq] using hrhs_tendsto)
  rw [huniq]
  have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi0]

private lemma green_log_point {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hzero : ∀ z : ℂ, 2 ≤ ‖z‖ → φ z = 0) (w : ℂ) :
    (1 / (2 * Real.pi)) *
      ∫ z in Metric.closedBall (0 : ℂ) 2, laplacian φ z * Real.log ‖w - z‖ = φ w := by
  let ψ : ℂ → ℝ := fun u => φ (u + w)
  have hψ : ContDiff ℝ 2 ψ := hφ.comp (contDiff_id.add contDiff_const)
  have hψ_zero : ∀ u : ℂ, ‖w‖ + 2 ≤ ‖u‖ → ψ u = 0 := by
    intro u hu
    apply hzero (u + w)
    have htri := norm_sub_norm_le u (-w)
    rw [sub_neg_eq_add, norm_neg] at htri
    linarith
  have hlap_shift : ∀ u : ℂ, laplacian ψ u = laplacian φ (u + w) := by
    intro u
    have hf1 : ∀ x : ℂ, fderiv ℝ ψ x = fderiv ℝ φ (x + w) := fun x => by
      have h1 : HasFDerivAt (fun t : ℂ => t + w) (ContinuousLinearMap.id ℝ ℂ) x :=
        (hasFDerivAt_id x).add_const w
      have h2 := (hφ.differentiable (by norm_num) (x + w)).hasFDerivAt.comp x h1
      simpa [ψ, Function.comp_def] using h2.fderiv
    have hf2 : fderiv ℝ (fderiv ℝ ψ) u = fderiv ℝ (fderiv ℝ φ) (u + w) := by
      have hEq : fderiv ℝ ψ = fun x => fderiv ℝ φ (x + w) := funext hf1
      rw [hEq]
      have h1 : HasFDerivAt (fun t : ℂ => t + w) (ContinuousLinearMap.id ℝ ℂ) u :=
        (hasFDerivAt_id u).add_const w
      have hD1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
      have h2 := (hD1.differentiable (by norm_num) (u + w)).hasFDerivAt.comp u h1
      simpa [Function.comp_def] using h2.fderiv
    simp [laplacian, hf2]
  have hgreen := green_log_zero hψ (by linarith [norm_nonneg w] : (1 : ℝ) ≤ ‖w‖ + 2) hψ_zero
  have hψ0 : ψ 0 = φ w := by simp [ψ]
  rw [hψ0] at hgreen
  rw [← hgreen]
  congr 1
  have hsupp : ∀ z : ℂ, z ∉ Metric.closedBall (0 : ℂ) 2 →
      laplacian φ z * Real.log ‖w - z‖ = 0 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    push Not at hz
    rw [(fderiv_eq_zero_of_eq_zero_outside hzero hz).2, zero_mul]
  rw [← integral_indicator measurableSet_closedBall]
  have hind : (fun z : ℂ => Set.indicator (Metric.closedBall (0 : ℂ) 2)
      (fun z => laplacian φ z * Real.log ‖w - z‖) z) =
      (fun z : ℂ => laplacian φ z * Real.log ‖w - z‖) := by
    ext z
    by_cases hz : z ∈ Metric.closedBall (0 : ℂ) 2
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz, hsupp z hz]
  rw [hind]
  have hshift := MeasureTheory.integral_add_right_eq_self (μ := volume)
    (fun z : ℂ => laplacian φ z * Real.log ‖w - z‖) w
  rw [← hshift]
  congr 1
  ext u
  rw [hlap_shift u]
  have hnorm : ‖w - (u + w)‖ = ‖u‖ := by
    have : w - (u + w) = -u := by abel
    rw [this, norm_neg]
  rw [hnorm]

private lemma green_esmIntegral {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (hzero : ∀ z : ℂ, 2 ≤ ‖z‖ → φ z = 0) :
    (1 / (2 * Real.pi)) *
      ∫ z in Metric.closedBall (0 : ℂ) 2, laplacian φ z * logDetPot A z =
      esmIntegral A φ := by
  have hae : (fun z => laplacian φ z * logDetPot A z) =ᵐ[volume.restrict (Metric.closedBall (0 : ℂ) 2)]
      (fun z => laplacian φ z * esmIntegral A (fun w => Real.log ‖w - z‖)) := by
    have h := ae_restrict_of_ae (s := Metric.closedBall (0 : ℂ) 2) (logDetPot_ae_eq_esmIntegral_log A)
    filter_upwards [h] with z hz
    rw [hz]
  rw [integral_congr_ae hae]
  have hL_cont : Continuous (laplacian φ) := continuous_laplacian hφ
  obtain ⟨ML0, hML0⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn
    hL_cont.continuousOn
  let ML : ℝ := max ML0 0
  have hint_w : ∀ w : ℂ,
      IntegrableOn (fun z : ℂ => laplacian φ z * Real.log ‖w - z‖)
        (Metric.closedBall (0 : ℂ) 2) volume := fun w => by
    refine ((integrableOn_log_sub w).abs.const_mul ML).mono'
      (hL_cont.aestronglyMeasurable.mul
        (Real.measurable_log.comp (continuous_const.sub continuous_id).norm.measurable).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (le_trans (by simpa [Real.norm_eq_abs] using hML0 z hz) (le_max_left _ _))
      (abs_nonneg _)
  have hint_s : ∀ s : Multiset ℂ,
      IntegrableOn (fun z : ℂ => (s.map (fun w => laplacian φ z * Real.log ‖w - z‖)).sum)
        (Metric.closedBall (0 : ℂ) 2) volume := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      exact (hint_w a).add ih
  have hsum_int : ∀ s : Multiset ℂ,
      ∫ z in Metric.closedBall (0 : ℂ) 2,
        (s.map (fun w => laplacian φ z * Real.log ‖w - z‖)).sum =
      (s.map (fun w => ∫ z in Metric.closedBall (0 : ℂ) 2,
        laplacian φ z * Real.log ‖w - z‖)).sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      rw [integral_add (hint_w a) (hint_s s), ih]
  have hmul_sum : ∀ z : ℂ,
      laplacian φ z * esmIntegral A (fun w => Real.log ‖w - z‖) =
        (1 / (n : ℝ)) * (A.charpoly.roots.map (fun w => laplacian φ z * Real.log ‖w - z‖)).sum := by
    intro z
    unfold esmIntegral
    have hms : ∀ s : Multiset ℂ,
        laplacian φ z * (s.map (fun w => Real.log ‖w - z‖)).sum =
          (s.map (fun w => laplacian φ z * Real.log ‖w - z‖)).sum := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, mul_add, ih]
    rw [← mul_assoc, mul_comm (laplacian φ z) (1 / (n : ℝ)), mul_assoc, hms]
  simp_rw [hmul_sum]
  rw [integral_const_mul, hsum_int]
  have hgreen_s : ∀ s : Multiset ℂ,
      (1 / (2 * Real.pi)) * (s.map (fun w => ∫ z in Metric.closedBall (0 : ℂ) 2,
        laplacian φ z * Real.log ‖w - z‖)).sum = (s.map φ).sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, mul_add, ih,
        green_log_point hφ hzero a]
  unfold esmIntegral
  rw [← mul_assoc, mul_comm (1 / (2 * Real.pi)) (1 / (n : ℝ)), mul_assoc, hgreen_s]

private lemma green_circPot {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hzero : ∀ z : ℂ, 2 ≤ ‖z‖ → φ z = 0) :
    (1 / (2 * Real.pi)) *
      ∫ z in Metric.closedBall (0 : ℂ) 2, laplacian φ z * circPot z =
      circIntegral φ := by
  have hD : ∀ z, HasFDerivAt φ (fderiv ℝ φ z) z := fun z =>
    (hφ.differentiable (by norm_num) z).hasFDerivAt
  have hD_cont : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by norm_num)
  have hL_cont : Continuous (laplacian φ) := continuous_laplacian hφ
  have hzero_3 : ∀ θ, φ ((3 : ℝ) • eR θ) = 0 ∧ fderiv ℝ φ ((3 : ℝ) • eR θ) = 0 := by
    intro θ
    have hnorm : ‖(3 : ℝ) • eR θ‖ = 3 := by
      rw [← polarCoord_symm_eq_smul_eR, Complex.norm_polarCoord_symm, abs_of_pos (by norm_num)]
    exact ⟨hzero _ (by linarith), (fderiv_eq_zero_of_eq_zero_outside hzero (by linarith)).1⟩
  have heps_id : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∫ r in ε..(3 : ℝ), ∫ θ in (-Real.pi)..Real.pi,
        (r * laplacian φ (r • eR θ)) * circPot (r • eR θ) =
      ∫ θ in (-Real.pi)..Real.pi,
        (-ε * fderiv ℝ φ (ε • eR θ) (eR θ) * ((ε ^ 2 - 1) / 2) +
          ε ^ 2 * φ (ε • eR θ) + ∫ r in ε..(1 : ℝ), 2 * r * φ (r • eR θ)) := by
    intro ε hε hε1
    have hcont_inner : Continuous (fun p : ℝ × ℝ =>
        (p.1 * laplacian φ (p.1 • eR p.2)) * circPot (p.1 • eR p.2)) := by
      have heR_cont : Continuous eR := by unfold eR; fun_prop
      have hcirc_cont : Continuous (fun r : ℝ =>
          if r ≤ 1 then (r ^ 2 - 1) / 2 else Real.log r) := by
        have h_eq : (fun r : ℝ => if r ≤ 1 then (r ^ 2 - 1) / 2 else Real.log r) =
            (fun r : ℝ => if r ≤ 1 then (r ^ 2 - 1) / 2 else Real.log (max r 1)) := by
          ext r
          split_ifs with h
          · rfl
          · push Not at h; rw [max_eq_left (le_of_lt h)]
        rw [h_eq]
        refine Continuous.if_le (by fun_prop)
          (Continuous.log (continuous_id.max continuous_const) (fun r =>
            (lt_of_lt_of_le zero_lt_one (le_max_right r 1)).ne'))
          continuous_id continuous_const (fun r hr => by simp [hr])
      have hcirc_eq : ∀ p : ℝ × ℝ,
          circPot (p.1 • eR p.2) =
            if |p.1| ≤ 1 then (|p.1| ^ 2 - 1) / 2 else Real.log |p.1| := by
        intro p
        unfold circPot
        rw [← polarCoord_symm_eq_smul_eR, Complex.norm_polarCoord_symm]
      simp_rw [hcirc_eq]
      exact (continuous_fst.mul (hL_cont.comp (continuous_fst.smul (heR_cont.comp continuous_snd)))).mul
        (hcirc_cont.comp (continuous_abs.comp continuous_fst))
    have hcont_r : Continuous (fun r : ℝ =>
        ∫ θ in (-Real.pi)..Real.pi,
          (r * laplacian φ (r • eR θ)) * circPot (r • eR θ)) := by
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_inner _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (b := 1) (hcont_r.intervalIntegrable ε 1) (hcont_r.intervalIntegrable 1 3)]
    -- First piece: [ε, 1]
    have hpiece1 : ∫ r in ε..(1 : ℝ), ∫ θ in (-Real.pi)..Real.pi,
        (r * laplacian φ (r • eR θ)) * circPot (r • eR θ) =
      ∫ θ in (-Real.pi)..Real.pi,
        (-ε * fderiv ℝ φ (ε • eR θ) (eR θ) * ((ε ^ 2 - 1) / 2) -
          φ ((1 : ℝ) • eR θ) + ε ^ 2 * φ (ε • eR θ) +
          ∫ r in ε..(1 : ℝ), 2 * r * φ (r • eR θ)) := by
      have hcongr1 : ∀ r ∈ Set.uIcc ε 1,
          (∫ θ in (-Real.pi)..Real.pi, (r * laplacian φ (r • eR θ)) * circPot (r • eR θ)) =
          ∫ θ in (-Real.pi)..Real.pi, (r * laplacian φ (r • eR θ)) * ((r ^ 2 - 1) / 2) := by
        intro r hr
        rw [Set.uIcc_of_le (le_of_lt hε1)] at hr
        have hr0 : 0 < r := lt_of_lt_of_le hε hr.1
        refine intervalIntegral.integral_congr fun θ _ => ?_
        unfold circPot
        rw [← polarCoord_symm_eq_smul_eR, Complex.norm_polarCoord_symm, abs_of_pos hr0,
          if_pos hr.2]
      rw [intervalIntegral.integral_congr hcongr1]
      have hw1 : ∀ r ∈ Set.uIcc ε 1,
          HasDerivAt (fun s : ℝ => (s ^ 2 - 1) / 2) r r := fun r _ => by
        have h := ((hasDerivAt_pow 2 r).sub_const 1).div_const 2
        refine h.congr_deriv ?_
        simp
      rw [polar_laplacian_ibp hφ hε (le_of_lt hε1) hw1 continuousOn_id]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have h1_zero : ((1 : ℝ) ^ 2 - 1) / 2 = 0 := by norm_num
      rw [h1_zero, mul_zero, zero_sub]
      have hibp2 : ∫ r in ε..(1 : ℝ), r * fderiv ℝ φ (r • eR θ) (eR θ) * r =
          φ ((1 : ℝ) • eR θ) - ε ^ 2 * φ (ε • eR θ) -
            ∫ r in ε..(1 : ℝ), 2 * r * φ (r • eR θ) := by
        have hcomm : (∫ r in ε..(1 : ℝ), r * fderiv ℝ φ (r • eR θ) (eR θ) * r) =
            ∫ r in ε..(1 : ℝ), r ^ 2 * fderiv ℝ φ (r • eR θ) (eR θ) :=
          intervalIntegral.integral_congr fun r _ => by ring
        rw [hcomm]
        have hd_u : ∀ r ∈ Set.uIcc ε 1, HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := fun r _ => by
          simpa using hasDerivAt_pow 2 r
        have hd_v : ∀ r ∈ Set.uIcc ε 1,
            HasDerivAt (fun s => φ (s • eR θ)) (fderiv ℝ φ (r • eR θ) (eR θ)) r := fun r _ => by
          have hsmul : HasDerivAt (fun s : ℝ => s • eR θ) (eR θ) r := by
            simpa using (hasDerivAt_id r).smul_const (eR θ)
          exact (hD (r • eR θ)).comp_hasDerivAt r hsmul
        have hcont_v' : Continuous (fun r : ℝ => fderiv ℝ φ (r • eR θ) (eR θ)) :=
          (hD_cont.comp (continuous_id.smul continuous_const)).clm_apply continuous_const
        have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
          (u := fun s : ℝ => s ^ 2) (v := fun s => φ (s • eR θ))
          (u' := fun s : ℝ => 2 * s) (v' := fun s => fderiv ℝ φ (s • eR θ) (eR θ))
          hd_u hd_v ((continuous_const.mul continuous_id).intervalIntegrable _ _)
          (hcont_v'.intervalIntegrable _ _)
        simpa using h
      rw [hibp2]
      ring
    -- Second piece: [1, 3]
    have hpiece2 : ∫ r in (1 : ℝ)..(3 : ℝ), ∫ θ in (-Real.pi)..Real.pi,
        (r * laplacian φ (r • eR θ)) * circPot (r • eR θ) =
      ∫ θ in (-Real.pi)..Real.pi, φ ((1 : ℝ) • eR θ) := by
      have hcongr2 : ∀ r ∈ Set.uIcc (1 : ℝ) 3,
          (∫ θ in (-Real.pi)..Real.pi, (r * laplacian φ (r • eR θ)) * circPot (r • eR θ)) =
          ∫ θ in (-Real.pi)..Real.pi, (r * laplacian φ (r • eR θ)) * Real.log r := by
        intro r hr
        rw [Set.uIcc_of_le (by norm_num)] at hr
        have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr.1
        refine intervalIntegral.integral_congr fun θ _ => ?_
        unfold circPot
        rw [← polarCoord_symm_eq_smul_eR, Complex.norm_polarCoord_symm, abs_of_pos hr0]
        split_ifs with hle
        · have hr1 : r = 1 := le_antisymm hle hr.1
          simp [hr1]
        · rfl
      rw [intervalIntegral.integral_congr hcongr2]
      have hw2 : ∀ r ∈ Set.uIcc (1 : ℝ) 3, HasDerivAt Real.log r⁻¹ r := fun r hr => by
        rw [Set.uIcc_of_le (by norm_num)] at hr
        exact Real.hasDerivAt_log (lt_of_lt_of_le zero_lt_one hr.1).ne'
      have hw2'_cont : ContinuousOn (fun r : ℝ => r⁻¹) (Set.Icc 1 3) := fun r hr =>
        (continuousAt_inv₀ (lt_of_lt_of_le zero_lt_one hr.1).ne').continuousWithinAt
      rw [polar_laplacian_ibp hφ zero_lt_one (by norm_num) hw2 hw2'_cont]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have h3 := hzero_3 θ
      rw [h3.2, zero_apply, mul_zero, zero_mul, Real.log_one, mul_zero, sub_zero,
        zero_sub]
      have hinner : ∫ r in (1 : ℝ)..(3 : ℝ), r * fderiv ℝ φ (r • eR θ) (eR θ) * r⁻¹ =
          -φ ((1 : ℝ) • eR θ) := by
        have hcongr : ∀ r ∈ Set.uIcc (1 : ℝ) 3,
            r * fderiv ℝ φ (r • eR θ) (eR θ) * r⁻¹ = fderiv ℝ φ (r • eR θ) (eR θ) := by
          intro r hr
          rw [Set.uIcc_of_le (by norm_num)] at hr
          have hr0 : r ≠ 0 := (lt_of_lt_of_le zero_lt_one hr.1).ne'
          field_simp [hr0]
        rw [intervalIntegral.integral_congr hcongr]
        have hd : ∀ r ∈ Set.uIcc (1 : ℝ) 3,
            HasDerivAt (fun s => φ (s • eR θ)) (fderiv ℝ φ (r • eR θ) (eR θ)) r := fun r _ => by
          have hsmul : HasDerivAt (fun s : ℝ => s • eR θ) (eR θ) r := by
            simpa using (hasDerivAt_id r).smul_const (eR θ)
          exact (hD (r • eR θ)).comp_hasDerivAt r hsmul
        have hcont_d : Continuous (fun r : ℝ => fderiv ℝ φ (r • eR θ) (eR θ)) :=
          (hD_cont.comp (continuous_id.smul continuous_const)).clm_apply continuous_const
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont_d.intervalIntegrable _ _),
          h3.1, zero_sub]
      rw [hinner, neg_neg]
    rw [hpiece1, hpiece2]
    have heR_cont : Continuous eR := by unfold eR; fun_prop
    have hc1 : Continuous (fun θ : ℝ =>
        -ε * fderiv ℝ φ (ε • eR θ) (eR θ) * ((ε ^ 2 - 1) / 2) -
          φ ((1 : ℝ) • eR θ) + ε ^ 2 * φ (ε • eR θ) +
          ∫ r in ε..(1 : ℝ), 2 * r * φ (r • eR θ)) := by
      have hc_int : Continuous (fun θ : ℝ => ∫ r in ε..(1 : ℝ), 2 * r * φ (r • eR θ)) := by
        have hc2 : Continuous (fun p : ℝ × ℝ => 2 * p.2 * φ (p.2 • eR p.1)) :=
          (continuous_const.mul continuous_snd).mul
            (hφ.continuous.comp (continuous_snd.smul (heR_cont.comp continuous_fst)))
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc2 ε 1
      have hsmul_eps : Continuous (fun θ : ℝ => ε • eR θ) := by fun_prop
      have hsmul_1 : Continuous (fun θ : ℝ => (1 : ℝ) • eR θ) := by fun_prop
      have hc_a : Continuous (fun θ : ℝ =>
          -ε * fderiv ℝ φ (ε • eR θ) (eR θ) * ((ε ^ 2 - 1) / 2)) :=
        ((continuous_const.mul ((hD_cont.comp hsmul_eps).clm_apply
          heR_cont)).mul continuous_const)
      have hc_b : Continuous (fun θ : ℝ => φ ((1 : ℝ) • eR θ)) :=
        hφ.continuous.comp hsmul_1
      have hc_c : Continuous (fun θ : ℝ => ε ^ 2 * φ (ε • eR θ)) :=
        continuous_const.mul (hφ.continuous.comp hsmul_eps)
      exact ((hc_a.sub hc_b).add hc_c).add hc_int
    have hc2 : Continuous (fun θ : ℝ => φ ((1 : ℝ) • eR θ)) :=
      hφ.continuous.comp (by fun_prop : Continuous fun θ : ℝ => (1 : ℝ) • eR θ)
    rw [← intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun θ _ => by ring
  -- Pass to limit k → ∞
  let seq : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2)
  have hseq_pos : ∀ k, 0 < seq k := fun k => by dsimp only [seq]; positivity
  have hseq_lt1 : ∀ k, seq k < 1 := fun k => by
    dsimp only [seq]; rw [div_lt_one (by positivity)]; linarith
  have hseq_tendsto : Tendsto seq atTop (nhds 0) := by
    have heq : seq = (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) ∘ (fun k : ℕ => k + 1) := by
      ext k; simp only [seq, Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    rw [heq]
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  have hF_int : IntegrableOn
      (fun p : ℝ × ℝ => (p.1 * laplacian φ (p.1 • eR p.2)) * circPot (p.1 • eR p.2))
      (Set.Ioc (0 : ℝ) 3 ×ˢ Set.Ioc (-Real.pi) Real.pi) volume := by
    have heR_cont : Continuous eR := by unfold eR; fun_prop
    have hcirc_cont : Continuous (fun r : ℝ =>
        if r ≤ 1 then (r ^ 2 - 1) / 2 else Real.log (max r 1)) :=
      Continuous.if_le (by fun_prop)
        (Continuous.log (continuous_id.max continuous_const) (fun r =>
          (lt_of_lt_of_le zero_lt_one (le_max_right r 1)).ne'))
        continuous_id continuous_const (fun r hr => by simp [hr])
    have hcont : Continuous (fun p : ℝ × ℝ =>
        (p.1 * laplacian φ (p.1 • eR p.2)) *
          (if |p.1| ≤ 1 then (|p.1| ^ 2 - 1) / 2 else Real.log (max |p.1| 1))) :=
      (continuous_fst.mul (hL_cont.comp (continuous_fst.smul (heR_cont.comp continuous_snd)))).mul
        (hcirc_cont.comp (continuous_abs.comp continuous_fst))
    have hcomp : IntegrableOn (fun p : ℝ × ℝ =>
        (p.1 * laplacian φ (p.1 • eR p.2)) *
          (if |p.1| ≤ 1 then (|p.1| ^ 2 - 1) / 2 else Real.log (max |p.1| 1)))
        (Set.Ioc (0 : ℝ) 3 ×ˢ Set.Ioc (-Real.pi) Real.pi) volume :=
      (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    refine hcomp.congr_fun ?_ (measurableSet_Ioc.prod measurableSet_Ioc)
    intro p _
    dsimp only
    unfold circPot
    rw [← polarCoord_symm_eq_smul_eR, Complex.norm_polarCoord_symm]
    split_ifs with h
    · rfl
    · push Not at h; rw [max_eq_left (le_of_lt h)]
  have hlhs_tendsto : Tendsto (fun k : ℕ =>
      ∫ r in seq k..(3 : ℝ), ∫ θ in (-Real.pi)..Real.pi,
        (r * laplacian φ (r • eR θ)) * circPot (r • eR θ))
      atTop (nhds (∫ z in Metric.closedBall (0 : ℂ) 2, laplacian φ z * circPot z)) := by
    have hball_eq : ∫ z in Metric.closedBall (0 : ℂ) 2, laplacian φ z * circPot z =
        ∫ z : ℂ, laplacian φ z * circPot z := by
      rw [← integral_indicator measurableSet_closedBall]
      congr 1; ext z
      by_cases hz : z ∈ Metric.closedBall (0 : ℂ) 2
      · rw [Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem hz]
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        push Not at hz
        rw [(fderiv_eq_zero_of_eq_zero_outside hzero hz).2, zero_mul]
    rw [hball_eq, polar_integral_eq_Ioc_prod (R := 3) (by norm_num) (fun z hz => by
      rw [(fderiv_eq_zero_of_eq_zero_outside hzero (by linarith)).2, zero_mul])]
    have hcongr : ∫ p in Set.Ioc (0 : ℝ) 3 ×ˢ Set.Ioc (-Real.pi) Real.pi,
        p.1 * (laplacian φ (p.1 • eR p.2) * circPot (p.1 • eR p.2)) =
        ∫ p in Set.Ioc (0 : ℝ) 3 ×ˢ Set.Ioc (-Real.pi) Real.pi,
          (p.1 * laplacian φ (p.1 • eR p.2)) * circPot (p.1 • eR p.2) :=
      setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) fun p _ => by ring
    rw [hcongr]
    exact tendsto_polar_annulus_integral (by norm_num) hF_int
  -- RHS limit
  obtain ⟨Mφ0, hMφ0⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hφ.continuous.continuousOn
  obtain ⟨MD0, hMD0⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hD_cont.continuousOn
  let Mφ : ℝ := max Mφ0 0
  let MD : ℝ := max MD0 0
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hrhs_tendsto : Tendsto (fun k : ℕ =>
      ∫ θ in (-Real.pi)..Real.pi,
        (-seq k * fderiv ℝ φ (seq k • eR θ) (eR θ) * ((seq k ^ 2 - 1) / 2) +
          seq k ^ 2 * φ (seq k • eR θ) + ∫ r in seq k..(1 : ℝ), 2 * r * φ (r • eR θ)))
      atTop (nhds (∫ θ in (-Real.pi)..Real.pi, ∫ r in (0 : ℝ)..(1 : ℝ), 2 * r * φ (r • eR θ))) := by
    simp only [intervalIntegral.integral_of_le hpi_le]
    refine tendsto_integral_of_dominated_convergence (fun _ => MD + 3 * Mφ) ?_
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)) ?_ ?_
    · intro k
      have heR_cont : Continuous eR := by unfold eR; fun_prop
      have hc_int : Continuous (fun θ : ℝ => ∫ r in seq k..(1 : ℝ), 2 * r * φ (r • eR θ)) := by
        have hc2 : Continuous (fun p : ℝ × ℝ => 2 * p.2 * φ (p.2 • eR p.1)) :=
          (continuous_const.mul continuous_snd).mul
            (hφ.continuous.comp (continuous_snd.smul (heR_cont.comp continuous_fst)))
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc2 (seq k) 1
      have hsmul_k : Continuous (fun θ : ℝ => seq k • eR θ) := by fun_prop
      have hc_all : Continuous (fun θ : ℝ =>
          -seq k * fderiv ℝ φ (seq k • eR θ) (eR θ) * ((seq k ^ 2 - 1) / 2) +
            seq k ^ 2 * φ (seq k • eR θ) + ∫ r in seq k..(1 : ℝ), 2 * r * φ (r • eR θ)) :=
        ((((continuous_const.mul ((hD_cont.comp hsmul_k).clm_apply
          heR_cont)).mul continuous_const).add
          (continuous_const.mul (hφ.continuous.comp hsmul_k))).add hc_int)
      exact hc_all.aestronglyMeasurable
    · intro k
      filter_upwards with θ
      have hpos := hseq_pos k
      have hlt1 := hseq_lt1 k
      have hmem : seq k • eR θ ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, ← polarCoord_symm_eq_smul_eR,
          Complex.norm_polarCoord_symm, abs_of_pos hpos]
        exact le_of_lt hlt1
      have h1 : |φ (seq k • eR θ)| ≤ Mφ :=
        le_trans (by simpa [Real.norm_eq_abs] using hMφ0 _ hmem) (le_max_left _ _)
      have h3 : |fderiv ℝ φ (seq k • eR θ) (eR θ)| ≤ MD := by
        calc |fderiv ℝ φ (seq k • eR θ) (eR θ)|
            = ‖fderiv ℝ φ (seq k • eR θ) (eR θ)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ φ (seq k • eR θ)‖ * ‖eR θ‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ φ (seq k • eR θ)‖ := by rw [norm_eR, mul_one]
          _ ≤ MD := le_trans (hMD0 _ hmem) (le_max_left _ _)
      have hterm1 : |-seq k * fderiv ℝ φ (seq k • eR θ) (eR θ) * ((seq k ^ 2 - 1) / 2)| ≤ MD := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos hpos]
        have hhalf : |(seq k ^ 2 - 1) / 2| ≤ 1 := by
          rw [abs_le]; constructor <;> nlinarith
        have hMD_nn : 0 ≤ MD := le_max_right _ _
        have hmul1 : seq k * |fderiv ℝ φ (seq k • eR θ) (eR θ)| ≤ MD := by nlinarith
        nlinarith [abs_nonneg ((seq k ^ 2 - 1) / 2)]
      have hterm2 : |seq k ^ 2 * φ (seq k • eR θ)| ≤ Mφ := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        have hMφ_nn : 0 ≤ Mφ := le_max_right _ _
        have hsq1 : seq k ^ 2 ≤ 1 := by nlinarith
        nlinarith [abs_nonneg (φ (seq k • eR θ))]
      have hterm3 : |∫ r in seq k..(1 : ℝ), 2 * r * φ (r • eR θ)| ≤ 2 * Mφ := by
        have hbound_r : ∀ r ∈ Set.Ioc (seq k) 1, ‖2 * r * φ (r • eR θ)‖ ≤ 2 * Mφ := by
          intro r hr
          have hr_mem : r • eR θ ∈ Metric.closedBall (0 : ℂ) 1 := by
            rw [Metric.mem_closedBall, dist_zero_right, ← polarCoord_symm_eq_smul_eR,
              Complex.norm_polarCoord_symm, abs_of_pos (lt_trans hpos hr.1)]
            exact hr.2
          have hφr : |φ (r • eR θ)| ≤ Mφ :=
            le_trans (by simpa [Real.norm_eq_abs] using hMφ0 _ hr_mem) (le_max_left _ _)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [hr.1])]
          have h2r : 2 * r ≤ 2 := by linarith [hr.2]
          nlinarith [hr.1, abs_nonneg (φ (r • eR θ)), le_max_right Mφ0 0]
        have hle_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := seq k) (b := 1)
          (C := 2 * Mφ) (fun r hr => hbound_r r (by rwa [Set.uIoc_of_le (le_of_lt hlt1)] at hr))
        rw [Real.norm_eq_abs] at hle_int
        have hlen : |1 - seq k| ≤ 1 := by rw [abs_of_pos (by linarith)]; linarith
        have hMφ_nn : 0 ≤ Mφ := le_max_right _ _
        nlinarith
      rw [Real.norm_eq_abs]
      linarith [abs_add_le
        (-seq k * fderiv ℝ φ (seq k • eR θ) (eR θ) * ((seq k ^ 2 - 1) / 2) +
          seq k ^ 2 * φ (seq k • eR θ))
        (∫ r in seq k..(1 : ℝ), 2 * r * φ (r • eR θ)),
        abs_add_le
          (-seq k * fderiv ℝ φ (seq k • eR θ) (eR θ) * ((seq k ^ 2 - 1) / 2))
          (seq k ^ 2 * φ (seq k • eR θ))]
    · filter_upwards with θ
      have h1 : Tendsto (fun k =>
          -seq k * fderiv ℝ φ (seq k • eR θ) (eR θ) * ((seq k ^ 2 - 1) / 2)) atTop (nhds 0) := by
        have hD0 : Tendsto (fun k => fderiv ℝ φ (seq k • eR θ) (eR θ)) atTop
            (nhds (fderiv ℝ φ 0 (eR θ))) := by
          have h0 : Tendsto (fun k => seq k • eR θ) atTop (nhds (0 : ℂ)) := by
            simpa using hseq_tendsto.smul_const (eR θ)
          exact (((hD_cont.clm_apply continuous_const).tendsto 0).comp h0)
        have hsq0 : Tendsto (fun k => (seq k ^ 2 - 1) / 2) atTop (nhds ((0 ^ 2 - 1) / 2)) :=
          ((hseq_tendsto.pow 2).sub tendsto_const_nhds).div_const 2
        simpa using ((hseq_tendsto.neg).mul hD0).mul hsq0
      have h2 : Tendsto (fun k => seq k ^ 2 * φ (seq k • eR θ)) atTop (nhds 0) := by
        have hφ0 : Tendsto (fun k => φ (seq k • eR θ)) atTop (nhds (φ 0)) := by
          have h0 : Tendsto (fun k => seq k • eR θ) atTop (nhds (0 : ℂ)) := by
            simpa using hseq_tendsto.smul_const (eR θ)
          exact (hφ.continuous.tendsto 0).comp h0
        simpa using (hseq_tendsto.pow 2).mul hφ0
      have h3 : Tendsto (fun k => ∫ r in seq k..(1 : ℝ), 2 * r * φ (r • eR θ)) atTop
          (nhds (∫ r in (0 : ℝ)..(1 : ℝ), 2 * r * φ (r • eR θ))) := by
        have hcont_g : Continuous (fun r : ℝ => 2 * r * φ (r • eR θ)) :=
          (continuous_const.mul continuous_id).mul
            (hφ.continuous.comp (continuous_id.smul continuous_const))
        have hcont_int : Continuous (fun a : ℝ => ∫ r in a..(1 : ℝ), 2 * r * φ (r • eR θ)) := by
          have h0 : Continuous (fun a : ℝ => ∫ r in (1 : ℝ)..a, 2 * r * φ (r • eR θ)) :=
            intervalIntegral.continuous_primitive (fun a b => hcont_g.intervalIntegrable a b) 1
          have heq : (fun a : ℝ => ∫ r in a..(1 : ℝ), 2 * r * φ (r • eR θ)) =
              fun a => -(∫ r in (1 : ℝ)..a, 2 * r * φ (r • eR θ)) := by
            ext a; exact intervalIntegral.integral_symm 1 a
          rw [heq]; exact h0.neg
        exact (hcont_int.tendsto 0).comp hseq_tendsto
      simpa using (h1.add h2).add h3
  have heq_seq : ∀ k,
      (∫ r in seq k..(3 : ℝ), ∫ θ in (-Real.pi)..Real.pi,
        (r * laplacian φ (r • eR θ)) * circPot (r • eR θ)) =
      ∫ θ in (-Real.pi)..Real.pi,
        (-seq k * fderiv ℝ φ (seq k • eR θ) (eR θ) * ((seq k ^ 2 - 1) / 2) +
          seq k ^ 2 * φ (seq k • eR θ) + ∫ r in seq k..(1 : ℝ), 2 * r * φ (r • eR θ)) :=
    fun k => heps_id (seq k) (hseq_pos k) (hseq_lt1 k)
  have huniq : ∫ z in Metric.closedBall (0 : ℂ) 2, laplacian φ z * circPot z =
      ∫ θ in (-Real.pi)..Real.pi, ∫ r in (0 : ℝ)..(1 : ℝ), 2 * r * φ (r • eR θ) :=
    tendsto_nhds_unique hlhs_tendsto (by simpa only [← heq_seq] using hrhs_tendsto)
  -- Identify RHS with `2 * ∫ z in closedBall 0 1, φ z`
  have hdisk : ∫ θ in (-Real.pi)..Real.pi, ∫ r in (0 : ℝ)..(1 : ℝ), 2 * r * φ (r • eR θ) =
      2 * ∫ z in Metric.closedBall (0 : ℂ) 1, φ z := by
    have heR_cont : Continuous eR := by unfold eR; fun_prop
    have hint_prod : Integrable (fun p : ℝ × ℝ => 2 * p.1 * φ (p.1 • eR p.2))
        ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod
          (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) := by
      rw [Measure.prod_restrict]
      have hc : Continuous (fun p : ℝ × ℝ => 2 * p.1 * φ (p.1 • eR p.2)) :=
        (continuous_const.mul continuous_fst).mul
          (hφ.continuous.comp (continuous_fst.smul (heR_cont.comp continuous_snd)))
      exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    have hswap : ∫ θ in (-Real.pi)..Real.pi, ∫ r in (0 : ℝ)..(1 : ℝ), 2 * r * φ (r • eR θ) =
        ∫ r in (0 : ℝ)..(1 : ℝ), ∫ θ in (-Real.pi)..Real.pi, 2 * r * φ (r • eR θ) := by
      simp only [intervalIntegral.integral_of_le hpi_le,
        intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      exact (MeasureTheory.integral_integral_swap hint_prod).symm
    rw [hswap]
    simp only [intervalIntegral.integral_of_le hpi_le,
      intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    rw [← MeasureTheory.integral_prod (fun p : ℝ × ℝ => 2 * p.1 * φ (p.1 • eR p.2)) hint_prod,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hpull : ∫ p in Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (-Real.pi) Real.pi,
        2 * p.1 * φ (p.1 • eR p.2) =
        2 * ∫ p in Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (-Real.pi) Real.pi,
          p.1 * φ (p.1 • eR p.2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) fun p _ => by ring
    rw [hpull]
    congr 1
    rw [← integral_indicator measurableSet_closedBall]
    rw [polar_integral_eq_Ioc_prod (R := 1) zero_lt_one (fun z hz => by
      have hnot : z ∉ Metric.closedBall (0 : ℂ) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      rw [Set.indicator_of_notMem hnot])]
    refine setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp => ?_
    have hmem : p.1 • eR p.2 ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, ← polarCoord_symm_eq_smul_eR,
        Complex.norm_polarCoord_symm, abs_of_pos hp.1.1]
      exact hp.1.2
    rw [Set.indicator_of_mem hmem]
  rw [huniq, hdisk]
  unfold circIntegral
  ring

/-! ### Section 6: Smooth `C²` quintic radial cutoff, Stone–Weierstrass, and `main` -/

private noncomputable def quintic (t : ℝ) : ℝ :=
  if t ≤ 0 then 1
  else if t ≤ 1 then 1 - 10 * t ^ 3 + 15 * t ^ 4 - 6 * t ^ 5
  else 0

private noncomputable def quintic' (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if t ≤ 1 then -30 * t ^ 2 + 60 * t ^ 3 - 30 * t ^ 4
  else 0

private noncomputable def quintic'' (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if t ≤ 1 then -60 * t + 180 * t ^ 2 - 120 * t ^ 3
  else 0

private lemma quintic_nonneg (t : ℝ) : 0 ≤ quintic t := by
  unfold quintic
  split_ifs with h0 h1
  · norm_num
  · push Not at h0
    have hfac : 1 - 10 * t ^ 3 + 15 * t ^ 4 - 6 * t ^ 5 =
        (1 - t) ^ 3 * (1 + 3 * t + 6 * t ^ 2) := by ring
    rw [hfac]
    have h1' : 0 ≤ (1 - t) ^ 3 := pow_nonneg (by linarith) 3
    have h2' : 0 ≤ 1 + 3 * t + 6 * t ^ 2 := by nlinarith
    exact mul_nonneg h1' h2'
  · norm_num

private lemma quintic_le_one (t : ℝ) : quintic t ≤ 1 := by
  unfold quintic
  split_ifs with h0 h1
  · norm_num
  · push Not at h0
    have hfac : 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5 =
        t ^ 3 * (6 * (t - 1) ^ 2 + 3 * (1 - t) + 1) := by ring
    have hnn : 0 ≤ t ^ 3 * (6 * (t - 1) ^ 2 + 3 * (1 - t) + 1) :=
      mul_nonneg (pow_nonneg (le_of_lt h0) 3) (by nlinarith [sq_nonneg (t - 1)])
    linarith
  · norm_num

private lemma hasDerivAt_quintic (t : ℝ) : HasDerivAt quintic (quintic' t) t := by
  by_cases h0 : t < 0
  · have hev : quintic =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds h0] with s hs
      simp [quintic, le_of_lt (Set.mem_Iio.mp hs)]
    have hval : quintic' t = 0 := by simp [quintic', le_of_lt h0]
    rw [hval]
    exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev
  · by_cases h0eq : t = 0
    · subst h0eq
      have hval : quintic' 0 = 0 := by simp [quintic']
      rw [hval, hasDerivAt_iff_tendsto_slope_zero]
      refine squeeze_zero_norm' (a := fun s : ℝ => 31 * s ^ 2) ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with s hs
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
        have hq0 : quintic 0 = 1 := by simp [quintic]
        rw [hq0, zero_add, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
        by_cases hs0 : s ≤ 0
        · simp [quintic, hs0]; positivity
        · push Not at hs0
          have hs1 : s ≤ 1 := by linarith [(abs_lt.mp hs).2]
          have hq : quintic s - 1 = -10 * s ^ 3 + 15 * s ^ 4 - 6 * s ^ 5 := by
            simp [quintic, not_le.mpr hs0, hs1]; ring
          rw [hq, abs_of_pos hs0]
          have hbound : |-10 * s ^ 3 + 15 * s ^ 4 - 6 * s ^ 5| ≤ 31 * s ^ 3 := by
            rw [abs_le]; constructor <;> nlinarith [pow_nonneg (le_of_lt hs0) 2,
              pow_nonneg (le_of_lt hs0) 3, pow_nonneg (le_of_lt hs0) 4]
          calc s⁻¹ * |-10 * s ^ 3 + 15 * s ^ 4 - 6 * s ^ 5|
              ≤ s⁻¹ * (31 * s ^ 3) := mul_le_mul_of_nonneg_left hbound (by positivity)
            _ = 31 * s ^ 2 := by field_simp [hs0.ne']
      · have h0 : Tendsto (fun s : ℝ => 31 * s ^ 2) (𝓝[≠] 0) (nhds (31 * 0 ^ 2)) :=
          ((continuous_const.mul (continuous_pow 2)).tendsto 0).mono_left nhdsWithin_le_nhds
        simpa using h0
    · have ht0 : 0 < t := lt_of_le_of_ne (not_lt.mp h0) (Ne.symm h0eq)
      by_cases h1 : t < 1
      · have hev : quintic =ᶠ[𝓝 t] fun s => 1 - 10 * s ^ 3 + 15 * s ^ 4 - 6 * s ^ 5 := by
          filter_upwards [isOpen_Ioo.mem_nhds ⟨ht0, h1⟩] with s hs
          simp [quintic, not_le.mpr hs.1, le_of_lt hs.2]
        have hval : quintic' t = -30 * t ^ 2 + 60 * t ^ 3 - 30 * t ^ 4 := by
          simp [quintic', not_le.mpr ht0, le_of_lt h1]
        rw [hval]
        have hd : HasDerivAt (fun s : ℝ => 1 - 10 * s ^ 3 + 15 * s ^ 4 - 6 * s ^ 5)
            (-30 * t ^ 2 + 60 * t ^ 3 - 30 * t ^ 4) t := by
          have h := ((((hasDerivAt_const t (1 : ℝ)).sub
            ((hasDerivAt_pow 3 t).const_mul 10)).add
            ((hasDerivAt_pow 4 t).const_mul 15)).sub
            ((hasDerivAt_pow 5 t).const_mul 6))
          exact h.congr_deriv (by simp; ring)
        exact hd.congr_of_eventuallyEq hev
      · by_cases h1eq : t = 1
        · subst h1eq
          have hval : quintic' 1 = 0 := by simp [quintic']; norm_num
          rw [hval, hasDerivAt_iff_tendsto_slope_zero]
          refine squeeze_zero_norm' (a := fun s : ℝ => 31 * s ^ 2) ?_ ?_
          · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with s hs
            rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
            have hq1 : quintic 1 = 0 := by simp [quintic]; norm_num
            rw [hq1, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
            by_cases hs0 : 0 < s
            · have hgt1 : ¬ (1 + s ≤ 1) := by linarith
              have hgt0 : ¬ (1 + s ≤ 0) := by linarith
              simp [quintic, hgt0, hgt1]; positivity
            · push Not at hs0
              by_cases hsz : s = 0
              · subst hsz; simp
              · have hsneg : s < 0 := lt_of_le_of_ne hs0 hsz
                have hgt0 : 0 < 1 + s := by linarith [(abs_lt.mp hs).1]
                have hle1 : 1 + s ≤ 1 := by linarith
                have hq : quintic (1 + s) = -10 * s ^ 3 - 15 * s ^ 4 - 6 * s ^ 5 := by
                  simp [quintic, not_le.mpr hgt0, hle1]; ring
                rw [hq, abs_of_neg hsneg]
                have hbound : |-10 * s ^ 3 - 15 * s ^ 4 - 6 * s ^ 5| ≤ 31 * (-s) ^ 3 := by
                  have hms : 0 < -s := neg_pos.mpr hsneg
                  have hms1 : -s < 1 := by linarith [(abs_lt.mp hs).1]
                  rw [abs_le]; constructor <;> nlinarith [pow_nonneg (le_of_lt hms) 2,
                    pow_nonneg (le_of_lt hms) 3, pow_nonneg (le_of_lt hms) 4]
                calc (-s)⁻¹ * |-10 * s ^ 3 - 15 * s ^ 4 - 6 * s ^ 5|
                    ≤ (-s)⁻¹ * (31 * (-s) ^ 3) :=
                      mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (le_of_lt (neg_pos.mpr hsneg)))
                  _ = 31 * s ^ 2 := by field_simp [(neg_pos.mpr hsneg).ne']
          · have h0 : Tendsto (fun s : ℝ => 31 * s ^ 2) (𝓝[≠] 0) (nhds (31 * 0 ^ 2)) :=
              ((continuous_const.mul (continuous_pow 2)).tendsto 0).mono_left nhdsWithin_le_nhds
            simpa using h0
        · have ht1 : 1 < t := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h1eq)
          have hev : quintic =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
            filter_upwards [isOpen_Ioi.mem_nhds ht1] with s hs
            have hs' : 1 < s := Set.mem_Ioi.mp hs
            simp [quintic, not_le.mpr (lt_trans zero_lt_one hs'), not_le.mpr hs']
          have hval : quintic' t = 0 := by
            simp [quintic', not_le.mpr ht0, not_le.mpr ht1]
          rw [hval]
          exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

private lemma hasDerivAt_quintic' (t : ℝ) : HasDerivAt quintic' (quintic'' t) t := by
  by_cases h0 : t < 0
  · have hev : quintic' =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds h0] with s hs
      simp [quintic', le_of_lt (Set.mem_Iio.mp hs)]
    have hval : quintic'' t = 0 := by simp [quintic'', le_of_lt h0]
    rw [hval]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · by_cases h0eq : t = 0
    · subst h0eq
      have hval : quintic'' 0 = 0 := by simp [quintic'']
      rw [hval, hasDerivAt_iff_tendsto_slope_zero]
      refine squeeze_zero_norm' (a := fun s : ℝ => 120 * |s|) ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with s hs
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
        have hq0 : quintic' 0 = 0 := by simp [quintic']
        rw [hq0, zero_add, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
        by_cases hs0 : s ≤ 0
        · simp [quintic', hs0]
        · push Not at hs0
          have hs1 : s ≤ 1 := by linarith [(abs_lt.mp hs).2]
          have hq : quintic' s = -30 * s ^ 2 + 60 * s ^ 3 - 30 * s ^ 4 := by
            simp [quintic', not_le.mpr hs0, hs1]
          rw [hq, abs_of_pos hs0]
          have hbound : |-30 * s ^ 2 + 60 * s ^ 3 - 30 * s ^ 4| ≤ 120 * s ^ 2 := by
            rw [abs_le]; constructor <;> nlinarith [pow_nonneg (le_of_lt hs0) 2,
              pow_nonneg (le_of_lt hs0) 3]
          calc s⁻¹ * |-30 * s ^ 2 + 60 * s ^ 3 - 30 * s ^ 4|
              ≤ s⁻¹ * (120 * s ^ 2) := mul_le_mul_of_nonneg_left hbound (by positivity)
            _ = 120 * s := by field_simp [hs0.ne']
      · have h0 : Tendsto (fun s : ℝ => 120 * |s|) (𝓝[≠] 0) (nhds (120 * |0|)) :=
          ((continuous_const.mul continuous_abs).tendsto 0).mono_left nhdsWithin_le_nhds
        simpa using h0
    · have ht0 : 0 < t := lt_of_le_of_ne (not_lt.mp h0) (Ne.symm h0eq)
      by_cases h1 : t < 1
      · have hev : quintic' =ᶠ[𝓝 t] fun s => -30 * s ^ 2 + 60 * s ^ 3 - 30 * s ^ 4 := by
          filter_upwards [isOpen_Ioo.mem_nhds ⟨ht0, h1⟩] with s hs
          simp [quintic', not_le.mpr hs.1, le_of_lt hs.2]
        have hval : quintic'' t = -60 * t + 180 * t ^ 2 - 120 * t ^ 3 := by
          simp [quintic'', not_le.mpr ht0, le_of_lt h1]
        rw [hval]
        have hd : HasDerivAt (fun s : ℝ => -30 * s ^ 2 + 60 * s ^ 3 - 30 * s ^ 4)
            (-60 * t + 180 * t ^ 2 - 120 * t ^ 3) t := by
          have h := (((hasDerivAt_pow 2 t).const_mul (-30)).add
            ((hasDerivAt_pow 3 t).const_mul 60)).sub
            ((hasDerivAt_pow 4 t).const_mul 30)
          exact h.congr_deriv (by simp; ring)
        exact hd.congr_of_eventuallyEq hev
      · by_cases h1eq : t = 1
        · subst h1eq
          have hval : quintic'' 1 = 0 := by simp [quintic'']; norm_num
          rw [hval, hasDerivAt_iff_tendsto_slope_zero]
          refine squeeze_zero_norm' (a := fun s : ℝ => 120 * |s|) ?_ ?_
          · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with s hs
            rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
            have hq1 : quintic' 1 = 0 := by simp [quintic']; norm_num
            rw [hq1, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
            by_cases hs0 : 0 < s
            · have hgt1 : ¬ (1 + s ≤ 1) := by linarith
              have hgt0 : ¬ (1 + s ≤ 0) := by linarith
              simp [quintic', hgt0, hgt1]
            · push Not at hs0
              by_cases hsz : s = 0
              · subst hsz; simp
              · have hsneg : s < 0 := lt_of_le_of_ne hs0 hsz
                have hgt0 : 0 < 1 + s := by linarith [(abs_lt.mp hs).1]
                have hle1 : 1 + s ≤ 1 := by linarith
                have hq : quintic' (1 + s) = -30 * s ^ 2 * (1 + s) ^ 2 := by
                  simp [quintic', not_le.mpr hgt0, hle1]; ring
                rw [hq, abs_of_neg hsneg]
                have hbound : |-30 * s ^ 2 * (1 + s) ^ 2| ≤ 120 * (-s) ^ 2 := by
                  have h1s : (1 + s) ^ 2 ≤ 1 := by nlinarith
                  rw [abs_le]; constructor <;> nlinarith [sq_nonneg s]
                calc (-s)⁻¹ * |-30 * s ^ 2 * (1 + s) ^ 2|
                    ≤ (-s)⁻¹ * (120 * (-s) ^ 2) :=
                      mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (le_of_lt (neg_pos.mpr hsneg)))
                  _ = 120 * (-s) := by field_simp [(neg_pos.mpr hsneg).ne']
          · have h0 : Tendsto (fun s : ℝ => 120 * |s|) (𝓝[≠] 0) (nhds (120 * |0|)) :=
              ((continuous_const.mul continuous_abs).tendsto 0).mono_left nhdsWithin_le_nhds
            simpa using h0
        · have ht1 : 1 < t := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h1eq)
          have hev : quintic' =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
            filter_upwards [isOpen_Ioi.mem_nhds ht1] with s hs
            have hs' : 1 < s := Set.mem_Ioi.mp hs
            simp [quintic', not_le.mpr (lt_trans zero_lt_one hs'), not_le.mpr hs']
          have hval : quintic'' t = 0 := by
            simp [quintic'', not_le.mpr ht0, not_le.mpr ht1]
          rw [hval]
          exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

private lemma continuous_quintic'' : Continuous quintic'' := by
  unfold quintic''
  refine Continuous.if_le continuous_const ?_ continuous_id continuous_const (fun t ht => by
    simp [ht])
  exact Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const (fun t ht => by
    simp [ht]; norm_num)

private lemma contDiff_quintic : ContDiff ℝ 2 quintic := by
  change ContDiff ℝ ((1 : ℕ) + 1) quintic
  rw [contDiff_succ_iff_deriv]
  refine ⟨fun t => (hasDerivAt_quintic t).differentiableAt, by simp, ?_⟩
  have h1 : deriv quintic = quintic' := funext fun t => (hasDerivAt_quintic t).deriv
  rw [h1]
  change ContDiff ℝ ((0 : ℕ) + 1) quintic'
  rw [contDiff_succ_iff_deriv]
  refine ⟨fun t => (hasDerivAt_quintic' t).differentiableAt, by simp, ?_⟩
  have h2 : deriv quintic' = quintic'' := funext fun t => (hasDerivAt_quintic' t).deriv
  rw [h2]
  change ContDiff ℝ 0 quintic''
  rw [contDiff_zero]
  exact continuous_quintic''

private noncomputable def bump (z : ℂ) : ℝ :=
  quintic ((‖z‖ ^ 2 - 1) / 3)

private lemma contDiff_bump : ContDiff ℝ 2 bump := by
  have hrad : ContDiff ℝ 2 (fun z : ℂ => (‖z‖ ^ 2 - 1) / 3) := by
    have heq : (fun z : ℂ => (‖z‖ ^ 2 - 1) / 3) =
        fun z : ℂ => (z.re ^ 2 + z.im ^ 2 - 1) / 3 := by
      ext z
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [heq]
    exact (((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)).sub
      contDiff_const).div_const 3
  exact contDiff_quintic.comp hrad

private lemma bump_nonneg (z : ℂ) : 0 ≤ bump z := quintic_nonneg _

private lemma bump_le_one (z : ℂ) : bump z ≤ 1 := quintic_le_one _

private lemma bump_eq_one_of_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) : bump z = 1 := by
  unfold bump quintic
  have hle : (‖z‖ ^ 2 - 1) / 3 ≤ 0 := by nlinarith [norm_nonneg z]
  simp [hle]

private lemma bump_eq_zero_of_ge_two {z : ℂ} (hz : 2 ≤ ‖z‖) : bump z = 0 := by
  unfold bump quintic
  have hge : 1 ≤ (‖z‖ ^ 2 - 1) / 3 := by nlinarith
  split_ifs with h0 h1
  · linarith
  · have hEq : (‖z‖ ^ 2 - 1) / 3 = 1 := le_antisymm h1 hge
    rw [hEq]; norm_num
  · rfl

private lemma circIntegral_bump : circIntegral bump = 1 := by
  unfold circIntegral
  have hcongr : ∫ z in Metric.closedBall (0 : ℂ) 1, bump z =
      ∫ _ in Metric.closedBall (0 : ℂ) 1, (1 : ℝ) := by
    refine setIntegral_congr_fun measurableSet_closedBall fun z hz => ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact bump_eq_one_of_le_one hz
  have hpi_coe : (NNReal.pi : ℝ) = Real.pi := rfl
  rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
    Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by norm_num), one_pow, one_mul, ENNReal.coe_toReal, hpi_coe]
  exact one_div_mul_cancel Real.pi_pos.ne'

private lemma exists_contDiff_approx_on_closedBall (f : BoundedContinuousFunction ℂ ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℂ → ℝ, ContDiff ℝ 2 P ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) 2, |f z - P z| < ε := by
  let K : Set ℂ := Metric.closedBall (0 : ℂ) 2
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 2)
  let reMap : C(K, ℝ) := ⟨fun z => (z : ℂ).re, Complex.continuous_re.comp continuous_subtype_val⟩
  let imMap : C(K, ℝ) := ⟨fun z => (z : ℂ).im, Complex.continuous_im.comp continuous_subtype_val⟩
  let A : Subalgebra ℝ C(K, ℝ) := Algebra.adjoin ℝ ({reMap, imMap} : Set C(K, ℝ))
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have hne : (x : ℂ) ≠ (y : ℂ) := fun h => hxy (Subtype.ext h)
    by_cases hre : (x : ℂ).re ≠ (y : ℂ).re
    · exact ⟨reMap, Set.mem_image_of_mem _ (Algebra.subset_adjoin (by simp)), hre⟩
    · push Not at hre
      have him : (x : ℂ).im ≠ (y : ℂ).im := fun him => hne (Complex.ext hre him)
      exact ⟨imMap, Set.mem_image_of_mem _ (Algebra.subset_adjoin (by simp)), him⟩
  have hdense : A.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  let fK : C(K, ℝ) := ⟨fun z => f z, f.continuous.comp continuous_subtype_val⟩
  have hfK_mem : fK ∈ (A : Set C(K, ℝ)) ∨ fK ∈ closure (A : Set C(K, ℝ)) :=
    Or.inr (by
      have : fK ∈ A.topologicalClosure := by rw [hdense]; trivial
      exact this)
  have hcl : fK ∈ closure (A : Set C(K, ℝ)) := by
    rcases hfK_mem with h | h
    · exact subset_closure h
    · exact h
  rcases Metric.mem_closure_iff.mp hcl ε hε with ⟨g, hgA, hdist⟩
  have hext : ∀ h ∈ A, ∃ P : ℂ → ℝ, ContDiff ℝ 2 P ∧ ∀ z : K, P z = h z := by
    intro h hh
    refine Algebra.adjoin_induction
      (p := fun h _ => ∃ P : ℂ → ℝ, ContDiff ℝ 2 P ∧ ∀ z : K, P z = h z)
      ?_ ?_ ?_ ?_ hh
    · intro u hu
      rcases hu with rfl | rfl
      · exact ⟨Complex.re, Complex.reCLM.contDiff, fun _ => rfl⟩
      · exact ⟨Complex.im, Complex.imCLM.contDiff, fun _ => rfl⟩
    · intro r
      exact ⟨fun _ => r, contDiff_const, fun _ => rfl⟩
    · intro u v _ _ ⟨Pu, hPu, hPueq⟩ ⟨Pv, hPv, hPveq⟩
      exact ⟨fun z => Pu z + Pv z, hPu.add hPv, fun z => by simp [hPueq z, hPveq z]⟩
    · intro u v _ _ ⟨Pu, hPu, hPueq⟩ ⟨Pv, hPv, hPveq⟩
      exact ⟨fun z => Pu z * Pv z, hPu.mul hPv, fun z => by simp [hPueq z, hPveq z]⟩
  obtain ⟨P, hP, hPeq⟩ := hext g hgA
  refine ⟨P, hP, fun z hz => ?_⟩
  have h1 : dist (fK ⟨z, hz⟩) (g ⟨z, hz⟩) ≤ dist fK g :=
    ContinuousMap.dist_apply_le_dist (⟨z, hz⟩ : K)
  have h2 : dist (fK ⟨z, hz⟩) (g ⟨z, hz⟩) < ε := lt_of_le_of_lt h1 hdist
  simpa [Real.dist_eq, fK, hPeq ⟨z, hz⟩] using h2

private lemma tendsto_esmIntegral_of_L1_logDetPot
    (M : ∀ n, Matrix (Fin n) (Fin n) ℂ)
    (hL1 : Tendsto (fun n => ∫ z in Metric.closedBall (0 : ℂ) 2, |logDetPot (M n) z - circPot z|)
      atTop (nhds 0))
    (f : BoundedContinuousFunction ℂ ℝ) :
    Tendsto (fun n => esmIntegral (M n) f) atTop (nhds (circIntegral f)) := by
  have hC2_tendsto : ∀ φ : ℂ → ℝ, ContDiff ℝ 2 φ → (∀ z, 2 ≤ ‖z‖ → φ z = 0) →
      Tendsto (fun n => esmIntegral (M n) φ) atTop (nhds (circIntegral φ)) := by
    intro φ hφ hzero
    obtain ⟨ML0, hML0⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn
      (continuous_laplacian hφ).continuousOn
    let ML : ℝ := max ML0 0
    have hML_nn : 0 ≤ ML := le_max_right _ _
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hbound : ∀ n, |esmIntegral (M n) φ - circIntegral φ| ≤
        (ML / (2 * Real.pi)) *
          ∫ z in Metric.closedBall (0 : ℂ) 2, |logDetPot (M n) z - circPot z| := by
      intro n
      rw [← green_esmIntegral (M n) hφ hzero, ← green_circPot hφ hzero, ← mul_sub]
      have hsub_int : (∫ z in Metric.closedBall (0 : ℂ) 2, laplacian φ z * logDetPot (M n) z) -
          (∫ z in Metric.closedBall (0 : ℂ) 2, laplacian φ z * circPot z) =
          ∫ z in Metric.closedBall (0 : ℂ) 2,
            laplacian φ z * (logDetPot (M n) z - circPot z) := by
        have hint1 : IntegrableOn (fun z => laplacian φ z * logDetPot (M n) z)
            (Metric.closedBall (0 : ℂ) 2) volume := by
          refine ((integrableOn_logDetPot (M n)).abs.const_mul ML).mono'
            ((continuous_laplacian hφ).aestronglyMeasurable.mul
              (integrableOn_logDetPot (M n)).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (le_trans (by simpa [Real.norm_eq_abs] using hML0 z hz) (le_max_left _ _))
            (abs_nonneg _)
        have hint2 : IntegrableOn (fun z => laplacian φ z * circPot z)
            (Metric.closedBall (0 : ℂ) 2) volume := by
          refine (integrableOn_circPot.abs.const_mul ML).mono'
            ((continuous_laplacian hφ).aestronglyMeasurable.mul
              measurable_circPot.aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (le_trans (by simpa [Real.norm_eq_abs] using hML0 z hz) (le_max_left _ _))
            (abs_nonneg _)
        rw [← integral_sub hint1 hint2]
        refine setIntegral_congr_fun measurableSet_closedBall fun z _ => by ring
      rw [hsub_int, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
      have habs_int : |∫ z in Metric.closedBall (0 : ℂ) 2,
          laplacian φ z * (logDetPot (M n) z - circPot z)| ≤
          ML * ∫ z in Metric.closedBall (0 : ℂ) 2, |logDetPot (M n) z - circPot z| := by
        calc |∫ z in Metric.closedBall (0 : ℂ) 2,
              laplacian φ z * (logDetPot (M n) z - circPot z)|
            ≤ ∫ z in Metric.closedBall (0 : ℂ) 2,
                |laplacian φ z * (logDetPot (M n) z - circPot z)| :=
              abs_integral_le_integral_abs
          _ ≤ ∫ z in Metric.closedBall (0 : ℂ) 2,
                ML * |logDetPot (M n) z - circPot z| := by
              have hint_lhs : IntegrableOn
                  (fun z => |laplacian φ z * (logDetPot (M n) z - circPot z)|)
                  (Metric.closedBall (0 : ℂ) 2) volume := by
                refine (((integrableOn_logDetPot (M n)).sub integrableOn_circPot).abs.const_mul ML).mono'
                  (continuous_abs.comp_aestronglyMeasurable
                    ((continuous_laplacian hφ).aestronglyMeasurable.mul
                      ((integrableOn_logDetPot (M n)).aestronglyMeasurable.sub
                        measurable_circPot.aestronglyMeasurable))) ?_
                filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
                rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul]
                exact mul_le_mul_of_nonneg_right
                  (le_trans (by simpa [Real.norm_eq_abs] using hML0 z hz) (le_max_left _ _))
                  (abs_nonneg _)
              have hint_rhs : IntegrableOn (fun z => ML * |logDetPot (M n) z - circPot z|)
                  (Metric.closedBall (0 : ℂ) 2) volume :=
                ((integrableOn_logDetPot (M n)).sub integrableOn_circPot).abs.const_mul ML
              refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_closedBall fun z hz => ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right
                (le_trans (by simpa [Real.norm_eq_abs] using hML0 z hz) (le_max_left _ _))
                (abs_nonneg _)
          _ = ML * ∫ z in Metric.closedBall (0 : ℂ) 2, |logDetPot (M n) z - circPot z| :=
              integral_const_mul _ _
      calc (1 / (2 * Real.pi)) * |∫ z in Metric.closedBall (0 : ℂ) 2,
            laplacian φ z * (logDetPot (M n) z - circPot z)|
          ≤ (1 / (2 * Real.pi)) *
            (ML * ∫ z in Metric.closedBall (0 : ℂ) 2, |logDetPot (M n) z - circPot z|) :=
            mul_le_mul_of_nonneg_left habs_int (by positivity)
        _ = (ML / (2 * Real.pi)) *
            ∫ z in Metric.closedBall (0 : ℂ) 2, |logDetPot (M n) z - circPot z| := by ring
    have hprod : Tendsto (fun n => (ML / (2 * Real.pi)) *
        ∫ z in Metric.closedBall (0 : ℂ) 2, |logDetPot (M n) z - circPot z|)
        atTop (nhds 0) := by
      simpa using hL1.const_mul (ML / (2 * Real.pi))
    rcases Metric.tendsto_atTop.mp hprod ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
      (setIntegral_nonneg measurableSet_closedBall fun _ _ => abs_nonneg _))] at h1
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hbound n) h1
  have hbump_lim : Tendsto (fun n => esmIntegral (M n) bump) atTop (nhds 1) := by
    rw [← circIntegral_bump]
    exact hC2_tendsto bump contDiff_bump (fun z hz => bump_eq_zero_of_ge_two hz)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨P, hP, hPapprox⟩ := exists_contDiff_approx_on_closedBall f (by linarith : 0 < ε / 4)
  have hPbump_lim : Tendsto (fun n => esmIntegral (M n) (fun z => P z * bump z))
      atTop (nhds (circIntegral (fun z => P z * bump z))) :=
    hC2_tendsto (fun z => P z * bump z) (hP.mul contDiff_bump) (fun z hz => by
      rw [bump_eq_zero_of_ge_two hz, mul_zero])
  have htail_lim : Tendsto (fun n => ‖f‖ * (1 - esmIntegral (M n) bump)) atTop (nhds 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hbump_lim).const_mul ‖f‖
  rcases Metric.tendsto_atTop.mp hPbump_lim (ε / 4) (by linarith) with ⟨N1, hN1⟩
  rcases Metric.tendsto_atTop.mp htail_lim (ε / 4) (by linarith) with ⟨N2, hN2⟩
  refine ⟨max (max N1 N2) 1, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn2 : N2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn_pos : 1 ≤ n := le_trans (le_max_right _ _) hn
  have h_diff1 : |esmIntegral (M n) f - esmIntegral (M n) (fun z => f z * bump z)| ≤
      ‖f‖ * (1 - esmIntegral (M n) bump) := by
    rw [← esmIntegral_sub]
    have hpt : ∀ z, |f z - f z * bump z| ≤ ‖f‖ * (1 - bump z) := by
      intro z
      have hfac : f z - f z * bump z = f z * (1 - bump z) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (sub_nonneg.mpr (bump_le_one z))]
      exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm z)
        (sub_nonneg.mpr (bump_le_one z))
    have h1 : esmIntegral (M n) (fun z => f z - f z * bump z) ≤
        esmIntegral (M n) (fun z => ‖f‖ * (1 - bump z)) :=
      esmIntegral_mono (M n) (fun z => (abs_le.mp (hpt z)).2)
    have h2 : esmIntegral (M n) (fun z => -(‖f‖ * (1 - bump z))) ≤
        esmIntegral (M n) (fun z => f z - f z * bump z) :=
      esmIntegral_mono (M n) (fun z => (abs_le.mp (hpt z)).1)
    have hlin : esmIntegral (M n) (fun z => ‖f‖ * (1 - bump z)) =
        ‖f‖ * (1 - esmIntegral (M n) bump) := by
      have hmul : ∀ g : ℂ → ℝ, esmIntegral (M n) (fun z => ‖f‖ * g z) =
          ‖f‖ * esmIntegral (M n) g := fun g => by
        unfold esmIntegral
        have hs : ∀ s : Multiset ℂ, (s.map (fun z => ‖f‖ * g z)).sum =
            ‖f‖ * (s.map g).sum := by
          intro s
          induction s using Multiset.induction_on with
          | empty => simp
          | cons a s ih => simp [ih]; ring
        rw [hs]; ring
      rw [hmul, esmIntegral_sub, esmIntegral_const hn_pos]
    have hneg : esmIntegral (M n) (fun z => -(‖f‖ * (1 - bump z))) =
        -(‖f‖ * (1 - esmIntegral (M n) bump)) := by
      rw [← hlin]
      have hsub := esmIntegral_sub (M n) (fun _ => 0) (fun z => ‖f‖ * (1 - bump z))
      have h0 : esmIntegral (M n) (fun _ => 0) = 0 := esmIntegral_const hn_pos _ 0
      simpa [h0] using hsub
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h_diff2 : |esmIntegral (M n) (fun z => f z * bump z) -
      esmIntegral (M n) (fun z => P z * bump z)| ≤ ε / 4 := by
    rw [← esmIntegral_sub]
    refine abs_esmIntegral_le hn_pos (M n) fun z => ?_
    have hfac : f z * bump z - P z * bump z = (f z - P z) * bump z := by ring
    rw [hfac, abs_mul, abs_of_nonneg (bump_nonneg z)]
    by_cases hz : ‖z‖ ≤ 2
    · have hmem : z ∈ Metric.closedBall (0 : ℂ) 2 := by
        rwa [Metric.mem_closedBall, dist_zero_right]
      calc |f z - P z| * bump z ≤ (ε / 4) * 1 :=
            mul_le_mul (le_of_lt (hPapprox z hmem)) (bump_le_one z) (bump_nonneg z) (by linarith)
        _ = ε / 4 := mul_one _
    · push Not at hz
      rw [bump_eq_zero_of_ge_two (le_of_lt hz), mul_zero]
      linarith
  have h_diff3 : |esmIntegral (M n) (fun z => P z * bump z) -
      circIntegral (fun z => P z * bump z)| < ε / 4 := by
    simpa [Real.dist_eq] using hN1 n hn1
  have h_diff4 : |circIntegral (fun z => P z * bump z) - circIntegral f| ≤ ε / 4 := by
    unfold circIntegral
    have hcongr : ∫ z in Metric.closedBall (0 : ℂ) 1, P z * bump z =
        ∫ z in Metric.closedBall (0 : ℂ) 1, P z := by
      refine setIntegral_congr_fun measurableSet_closedBall fun z hz => ?_
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      rw [bump_eq_one_of_le_one hz, mul_one]
    rw [hcongr, ← mul_sub]
    have hP_int : IntegrableOn P (Metric.closedBall (0 : ℂ) 1) volume :=
      hP.continuous.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1)
    have hf_int : IntegrableOn f (Metric.closedBall (0 : ℂ) 1) volume :=
      f.continuous.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1)
    rw [← integral_sub hP_int hf_int, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi)]
    have habs : |∫ z in Metric.closedBall (0 : ℂ) 1, (P z - f z)| ≤
        ∫ _ in Metric.closedBall (0 : ℂ) 1, (ε / 4) := by
      calc |∫ z in Metric.closedBall (0 : ℂ) 1, (P z - f z)|
          ≤ ∫ z in Metric.closedBall (0 : ℂ) 1, |P z - f z| := abs_integral_le_integral_abs
        _ ≤ ∫ _ in Metric.closedBall (0 : ℂ) 1, (ε / 4) := by
            refine setIntegral_mono_on (hP_int.sub hf_int).abs
              (integrableOn_const (volume_closedBall_ne_top 0 1)) measurableSet_closedBall fun z hz => ?_
            rw [Metric.mem_closedBall, dist_zero_right] at hz
            have hz2 : z ∈ Metric.closedBall (0 : ℂ) 2 := by
              rw [Metric.mem_closedBall, dist_zero_right]; linarith
            rw [abs_sub_comm]
            exact le_of_lt (hPapprox z hz2)
    have hvol : ∫ _ in Metric.closedBall (0 : ℂ) 1, (ε / 4) = Real.pi * (ε / 4) := by
      have hpi_coe : (NNReal.pi : ℝ) = Real.pi := rfl
      rw [setIntegral_const, smul_eq_mul, Measure.real, Complex.volume_closedBall,
        ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num),
        one_pow, one_mul, ENNReal.coe_toReal, hpi_coe]
    rw [hvol] at habs
    calc (1 / Real.pi) * |∫ z in Metric.closedBall (0 : ℂ) 1, (P z - f z)|
        ≤ (1 / Real.pi) * (Real.pi * (ε / 4)) := mul_le_mul_of_nonneg_left habs (by positivity)
      _ = ε / 4 := by field_simp [Real.pi_pos.ne']
  have htail_lt : ‖f‖ * (1 - esmIntegral (M n) bump) < ε / 4 := by
    have h2 := hN2 n hn2
    rw [Real.dist_eq, sub_zero] at h2
    have hnn : 0 ≤ ‖f‖ * (1 - esmIntegral (M n) bump) := by
      have hle1 : esmIntegral (M n) bump ≤ 1 := by
        calc esmIntegral (M n) bump ≤ esmIntegral (M n) (fun _ => 1) :=
              esmIntegral_mono (M n) bump_le_one
          _ = 1 := esmIntegral_const hn_pos (M n) 1
      exact mul_nonneg (norm_nonneg f) (by linarith)
    rwa [abs_of_nonneg hnn] at h2
  rw [Real.dist_eq]
  have htri1 := abs_sub_le (esmIntegral (M n) f) (esmIntegral (M n) (fun z => f z * bump z))
    (circIntegral f)
  have htri2 := abs_sub_le (esmIntegral (M n) (fun z => f z * bump z))
    (esmIntegral (M n) (fun z => P z * bump z)) (circIntegral f)
  have htri3 := abs_sub_le (esmIntegral (M n) (fun z => P z * bump z))
    (circIntegral (fun z => P z * bump z)) (circIntegral f)
  linarith

end

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2008_05916.main := by
  intro h1 h2 Ω _ _ x y hmx hmy hind hidx hidy hLpx hLpy
  have hae_pot := ae_ae_logDetPot_tendsto x y hmx hmy
    (h1 Ω x y hmx hmy hind hidx hidy hLpx hLpy)
    (h2 Ω x y hmx hmy hind hidx hidy hLpx hLpy)
  have hae_frob := frobenius_energy_eventually_bounded x y hind hidx hidy hLpx hLpy
  filter_upwards [hae_pot, hae_frob] with ω hω_pot hω_frob
  rcases hω_frob with ⟨C, hC_nn, hC⟩
  let M : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℂ :=
    fun n => scaledM (fun a => x a ω) (fun b => y b ω) n
  let K : ℝ := (∫ z in Metric.closedBall (0 : ℂ) 5, (Real.log ‖z‖) ^ 2) + (16 * Real.pi) * C
  have hK_nn : 0 ≤ K := add_nonneg
    (setIntegral_nonneg measurableSet_closedBall fun _ _ => sq_nonneg _)
    (by positivity)
  have hL1 : Tendsto (fun n => ∫ z in Metric.closedBall (0 : ℂ) 2, |logDetPot (M n) z - circPot z|)
      atTop (nhds 0) := by
    refine tendsto_L1_of_ae_tendsto_of_L2_bound hK_nn
      (fun n => (integrableOn_logDetPot (M n)).aestronglyMeasurable)
      (fun n => integrableOn_logDetPot_sq (M n))
      measurable_circPot.aestronglyMeasurable
      integrableOn_circPot_sq
      (fun n hn => ?_)
      hω_pot
    have h1 := integral_logDetPot_sq_le hn (M n)
    have h2 := hC n hn
    have hpi : 0 ≤ 16 * Real.pi := by positivity
    dsimp only [K, M] at *
    nlinarith
  intro f
  exact tendsto_esmIntegral_of_L1_logDetPot M hL1 f

end OMA.R_arxiv_2008_05916_R2
