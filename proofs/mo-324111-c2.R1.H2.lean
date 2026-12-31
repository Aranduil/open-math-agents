import OMAReductions.R_mo_324111_c2_R1
import Mathlib

open scoped TensorProduct BigOperators Polynomial

namespace OMA.R_mo_324111_c2_R1_H2

-- =============================================================================
-- Section 1: Matrix & Spectral Helpers
-- =============================================================================
section MatrixHelpers

private def diagAlgHom (n : ℕ) : (Fin n → ℂ) →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun := Matrix.diagonal
  map_one' := Matrix.diagonal_one
  map_mul' := fun d₁ d₂ => (Matrix.diagonal_mul_diagonal d₁ d₂).symm
  map_zero' := Matrix.diagonal_zero
  map_add' := fun d₁ d₂ => (Matrix.diagonal_add d₁ d₂).symm
  commutes' := fun c => by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Algebra.algebraMap_eq_smul_one]
    · simp [Matrix.diagonal, hij, Algebra.algebraMap_eq_smul_one]

private lemma unitary_mul_conjTranspose {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ).conjTranspose = 1 :=
  Matrix.mem_unitaryGroup_iff.mp U.2

private lemma unitary_conjTranspose_mul {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (U : Matrix (Fin n) (Fin n) ℂ).conjTranspose * (U : Matrix (Fin n) (Fin n) ℂ) = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp U.2

private lemma trace_conjStarAlgAut {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    ((Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) U) M).trace = M.trace := by
  change ((U : Matrix (Fin n) (Fin n) ℂ) * M * (U : Matrix (Fin n) (Fin n) ℂ).conjTranspose).trace = M.trace
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, unitary_conjTranspose_mul, one_mul]

private lemma trace_mul_conjTranspose_eq_sum_normSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) :
    (M * M.conjTranspose).trace = ∑ i : ι, ∑ j : ι, (Complex.normSq (M i j) : ℂ) := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj]

private lemma trace_conjTranspose_mul_eq_sum_normSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) :
    (M.conjTranspose * M).trace = ∑ i : ι, ∑ j : ι, (Complex.normSq (M i j) : ℂ) := by
  rw [Matrix.trace_mul_comm, trace_mul_conjTranspose_eq_sum_normSq]

private lemma trace_mul_conjTranspose_im {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) :
    (M * M.conjTranspose).trace.im = 0 := by
  rw [trace_mul_conjTranspose_eq_sum_normSq]
  simp

private lemma trace_mul_conjTranspose_re_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (hM : M ≠ 0) :
    0 < (M * M.conjTranspose).trace.re := by
  rw [trace_mul_conjTranspose_eq_sum_normSq]
  simp only [Complex.re_sum, Complex.ofReal_re]
  have hex : ∃ i j, M i j ≠ 0 := by
    by_contra h
    push Not at h
    apply hM
    ext i j
    exact h i j
  obtain ⟨i₀, j₀, hij⟩ := hex
  have hpos : 0 < Complex.normSq (M i₀ j₀) := Complex.normSq_pos.mpr hij
  have hle : Complex.normSq (M i₀ j₀) ≤ ∑ j : ι, Complex.normSq (M i₀ j) :=
    Finset.single_le_sum (f := fun j => Complex.normSq (M i₀ j))
      (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ j₀)
  have hle2 : (∑ j : ι, Complex.normSq (M i₀ j)) ≤
      ∑ i : ι, ∑ j : ι, Complex.normSq (M i j) :=
    Finset.single_le_sum (f := fun i => ∑ j : ι, Complex.normSq (M i j))
      (fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i₀)
  linarith

private lemma trace_conjTranspose_mul_diagonal_mul_re {n : ℕ}
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℂ) :
    (M.conjTranspose * Matrix.diagonal (fun i => (d i : ℂ)) * M).trace.re =
      ∑ i : Fin n, d i * ∑ j : Fin n, Complex.normSq (M i j) := by
  have h1 : (M.conjTranspose * Matrix.diagonal (fun i => (d i : ℂ)) * M).trace =
      ∑ i : Fin n, (d i : ℂ) * ∑ j : Fin n, (Complex.normSq (M i j) : ℂ) := by
    rw [Matrix.trace]
    have hstep : ∀ j : Fin n,
        (M.conjTranspose * Matrix.diagonal (fun i => (d i : ℂ)) * M) j j =
          ∑ i : Fin n, (d i : ℂ) * (Complex.normSq (M i j) : ℂ) := by
      intro j
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def]
      have hconj : starRingEnd ℂ (M i j) * (d i : ℂ) * M i j =
          (d i : ℂ) * (M i j * starRingEnd ℂ (M i j)) := by ring
      rw [hconj, Complex.mul_conj]
    simp_rw [Matrix.diag_apply, hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  rw [h1]
  simp [Complex.re_sum]

private lemma matrix_sum_single {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ∑ i₁ : Fin n, ∑ i₂ : Fin n, A i₁ i₂ • Matrix.single i₁ i₂ (1 : ℂ) = A := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hjb; simp [hjb]
    · intro h; exact absurd (Finset.mem_univ b) h
  · intro i _ hia
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [hia]
  · intro h; exact absurd (Finset.mem_univ a) h

private lemma spectral_decomp {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    ∃ (U : Matrix.unitaryGroup (Fin n) ℂ) (ev : Fin n → ℝ),
      A = (Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) U)
            (Matrix.diagonal (fun i => (ev i : ℂ))) :=
  ⟨hA.eigenvectorUnitary, hA.eigenvalues, hA.spectral_theorem⟩

end MatrixHelpers

-- =============================================================================
-- Section 2: Self-Adjoint Subspace, Cones, and Functional Calculus
-- =============================================================================
section ConeAndCalculus

variable {H : Type} [Ring H] [Algebra ℂ H]

private def tauOf {n : ℕ} (φ : H →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) : H →ₗ[ℂ] ℂ :=
  (Matrix.traceLinearMap (Fin n) ℂ ℂ).comp φ.toLinearMap

private def saSubmodule (s : H →ₛₗ[starRingEnd ℂ] H) : Submodule ℝ H where
  carrier := {a : H | s a = a}
  add_mem' := fun {a b} ha hb => by
    change s (a + b) = a + b
    change s a = a at ha
    change s b = b at hb
    rw [map_add, ha, hb]
  zero_mem' := by change s 0 = 0; exact map_zero s
  smul_mem' := fun r {a} ha => by
    change s ((r : ℂ) • a) = (r : ℂ) • a
    change s a = a at ha
    rw [LinearMap.map_smulₛₗ, Complex.conj_ofReal, ha]

private def posCone {n : ℕ} (s : H →ₛₗ[starRingEnd ℂ] H)
    (φ : H →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) : Set (saSubmodule s) :=
  {a | ∀ x : H, 0 ≤ (tauOf φ (s x * a.1 * x)).re}

private def posConeInt {n : ℕ} (s : H →ₛₗ[starRingEnd ℂ] H)
    (φ : H →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) : Set (saSubmodule s) :=
  {a | ∀ x : H, x ≠ 0 → 0 < (tauOf φ (s x * a.1 * x)).re}

private lemma tau_comm {n : ℕ} (φ : H →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (a b : H) :
    tauOf φ (a * b) = tauOf φ (b * a) := by
  change (φ (a * b)).trace = (φ (b * a)).trace
  rw [map_mul, map_mul, Matrix.trace_mul_comm]

private lemma tau_star {n : ℕ} (s : H →ₛₗ[starRingEnd ℂ] H)
    (φ : H →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (hφ_star : ∀ a, φ (s a) = (φ a).conjTranspose)
    (a : H) : tauOf φ (s a) = star (tauOf φ a) := by
  change (φ (s a)).trace = star (φ a).trace
  rw [hφ_star, Matrix.trace_conjTranspose]

private lemma tau_im {n : ℕ} (s : H →ₛₗ[starRingEnd ℂ] H)
    (φ : H →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (hφ_star : ∀ a, φ (s a) = (φ a).conjTranspose)
    (a : H) : (tauOf φ (s a * a)).im = 0 := by
  change (φ (s a * a)).trace.im = 0
  rw [map_mul, hφ_star, Matrix.trace_mul_comm]
  exact trace_mul_conjTranspose_im (φ a)

private lemma tau_pos {n : ℕ} (s : H →ₛₗ[starRingEnd ℂ] H)
    (φ : H →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (hφ_inj : Function.Injective φ)
    (hφ_star : ∀ a, φ (s a) = (φ a).conjTranspose)
    (a : H) (ha : a ≠ 0) : 0 < (tauOf φ (s a * a)).re := by
  change 0 < (φ (s a * a)).trace.re
  rw [map_mul, hφ_star, Matrix.trace_mul_comm]
  exact trace_mul_conjTranspose_re_pos (φ a) (fun h => ha (hφ_inj (by simpa using h)))

private lemma tau_nonneg {n : ℕ} (s : H →ₛₗ[starRingEnd ℂ] H)
    (φ : H →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (hφ_inj : Function.Injective φ)
    (hφ_star : ∀ a, φ (s a) = (φ a).conjTranspose) (a : H) :
    0 ≤ (tauOf φ (s a * a)).re := by
  by_cases ha : a = 0
  · subst ha; simp
  · exact (tau_pos s φ hφ_inj hφ_star a ha).le

private lemma posConeInt_subset {n : ℕ} (s : H →ₛₗ[starRingEnd ℂ] H)
    (φ : H →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) :
    posConeInt s φ ⊆ posCone s φ := by
  intro a ha x
  by_cases hx : x = 0
  · subst hx; simp
  · exact (ha x hx).le

private lemma posCone_add {n : ℕ} (s : H →ₛₗ[starRingEnd ℂ] H)
    (φ : H →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) {a b : saSubmodule s}
    (ha : a ∈ posCone s φ) (hb : b ∈ posCone s φ) : a + b ∈ posCone s φ := by
  intro x
  have h1 : s x * (a + b).1 * x = s x * a.1 * x + s x * b.1 * x := by
    change s x * (a.1 + b.1) * x = _; noncomm_ring
  rw [h1, map_add, Complex.add_re]
  linarith [ha x, hb x]

private lemma posCone_smul {n : ℕ} (s : H →ₛₗ[starRingEnd ℂ] H)
    (φ : H →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) {r : ℝ} {a : saSubmodule s}
    (hr : 0 ≤ r) (ha : a ∈ posCone s φ) : r • a ∈ posCone s φ := by
  intro x
  have h1 : s x * (r • a).1 * x = (r : ℂ) • (s x * a.1 * x) := by
    change s x * ((r : ℂ) • a.1) * x = _
    rw [mul_smul_comm, smul_mul_assoc]
  rw [h1, map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  exact mul_nonneg hr (ha x)

private lemma posConeInt_smul {n : ℕ} (s : H →ₛₗ[starRingEnd ℂ] H)
    (φ : H →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) {r : ℝ} {a : saSubmodule s}
    (hr : 0 < r) (ha : a ∈ posConeInt s φ) : r • a ∈ posConeInt s φ := by
  intro x hx
  have h1 : s x * (r • a).1 * x = (r : ℂ) • (s x * a.1 * x) := by
    change s x * ((r : ℂ) • a.1) * x = _
    rw [mul_smul_comm, smul_mul_assoc]
  rw [h1, map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  exact mul_pos hr (ha x hx)

private lemma poly_sa (s : H →ₛₗ[starRingEnd ℂ] H)
    (hs_mul : ∀ a b, s (a * b) = s b * s a) (hs_one : s 1 = 1)
    (p : ℝ[X]) (a : saSubmodule s) :
    s (Polynomial.aeval a.1 (p.map (algebraMap ℝ ℂ))) =
      Polynomial.aeval a.1 (p.map (algebraMap ℝ ℂ)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial k r =>
    simp only [Polynomial.map_monomial, Polynomial.aeval_monomial]
    have hpow : ∀ m : ℕ, s (a.1 ^ m) = a.1 ^ m := by
      intro m
      induction m with
      | zero => simpa using hs_one
      | succ m hm =>
        rw [pow_succ', hs_mul, hm, a.2, ← pow_succ, pow_succ']
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    change s ((r : ℂ) • a.1 ^ k) = (r : ℂ) • a.1 ^ k
    rw [LinearMap.map_smulₛₗ, Complex.conj_ofReal, hpow]

private lemma functional_calculus {n : ℕ} (s : H →ₛₗ[starRingEnd ℂ] H)
    (hs_mul : ∀ a b, s (a * b) = s b * s a) (hs_one : s 1 = 1)
    (φ : H →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ)
    (a : saSubmodule s) (U : Matrix.unitaryGroup (Fin n) ℂ) (ev : Fin n → ℝ)
    (hspec : φ a.1 = (Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) U)
      (Matrix.diagonal (fun i => (ev i : ℂ))))
    (g : ℝ → ℝ) :
    ∃ b : saSubmodule s,
      φ b.1 = (Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) U)
        (Matrix.diagonal (fun i => (g (ev i) : ℂ))) := by
  let S : Finset ℝ := Finset.univ.image ev
  let p : ℝ[X] := Lagrange.interpolate S id g
  let b_val : H := Polynomial.aeval a.1 (p.map (algebraMap ℝ ℂ))
  refine ⟨⟨b_val, poly_sa s hs_mul hs_one p a⟩, ?_⟩
  let Uhom : Matrix (Fin n) (Fin n) ℂ →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    (Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) U).toAlgEquiv.toAlgHom
  have hspec' : φ a.1 = Uhom (diagAlgHom n (fun i => (ev i : ℂ))) := hspec
  have hφb : φ b_val = Polynomial.aeval (φ a.1) (p.map (algebraMap ℝ ℂ)) :=
    (Polynomial.aeval_algHom_apply φ a.1 (p.map (algebraMap ℝ ℂ))).symm
  rw [hφb, hspec', Polynomial.aeval_algHom_apply Uhom, Polynomial.aeval_algHom_apply (diagAlgHom n)]
  change Uhom (Matrix.diagonal (Polynomial.aeval (fun i => (ev i : ℂ)) (p.map (algebraMap ℝ ℂ)))) =
    Uhom (Matrix.diagonal (fun i => (g (ev i) : ℂ)))
  congr 2
  funext i
  have hev_i :
      Polynomial.aeval (fun j => (ev j : ℂ)) (p.map (algebraMap ℝ ℂ)) i =
        Polynomial.aeval (ev i : ℂ) (p.map (algebraMap ℝ ℂ)) :=
    (Polynomial.aeval_algHom_apply (Pi.evalAlgHom ℂ (fun _ : Fin n => ℂ) i)
      (fun j => (ev j : ℂ)) (p.map (algebraMap ℝ ℂ))).symm
  rw [hev_i, Polynomial.aeval_def, Polynomial.eval₂_map]
  have hring : (algebraMap ℂ ℂ).comp (algebraMap ℝ ℂ) =
      (algebraMap ℝ ℂ).comp (RingHom.id ℝ) := by ext; simp
  rw [hring]
  change Polynomial.eval₂ ((algebraMap ℝ ℂ).comp (RingHom.id ℝ)) (algebraMap ℝ ℂ (ev i)) p =
    algebraMap ℝ ℂ (g (ev i))
  rw [← Polynomial.hom_eval₂ p (RingHom.id ℝ) (algebraMap ℝ ℂ) (ev i)]
  change algebraMap ℝ ℂ (Polynomial.eval (ev i) p) = algebraMap ℝ ℂ (g (ev i))
  congr 1
  exact Lagrange.eval_interpolate_at_node g (Set.injOn_id _)
    (Finset.mem_image_of_mem ev (Finset.mem_univ i))

private lemma tau_diag_quad {n : ℕ} (s : H →ₛₗ[starRingEnd ℂ] H)
    (φ : H →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (hφ_star : ∀ a, φ (s a) = (φ a).conjTranspose)
    (a : saSubmodule s) (U : Matrix.unitaryGroup (Fin n) ℂ) (ev : Fin n → ℝ)
    (hspec : φ a.1 = (Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) U)
      (Matrix.diagonal (fun i => (ev i : ℂ))))
    (x : H) :
    (tauOf φ (s x * a.1 * x)).re =
      ∑ i : Fin n, ev i *
        ∑ j : Fin n, Complex.normSq (((U : Matrix (Fin n) (Fin n) ℂ).conjTranspose * φ x) i j) := by
  let M : Matrix (Fin n) (Fin n) ℂ := (U : Matrix (Fin n) (Fin n) ℂ).conjTranspose * φ x
  have hM_conj : M.conjTranspose = (φ x).conjTranspose * (U : Matrix (Fin n) (Fin n) ℂ) := by
    simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hprod : φ (s x * a.1 * x) =
      M.conjTranspose * Matrix.diagonal (fun i => (ev i : ℂ)) * M := by
    rw [map_mul, map_mul, hφ_star, hspec]
    change (φ x).conjTranspose *
      ((U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (fun i => (ev i : ℂ)) *
        (U : Matrix (Fin n) (Fin n) ℂ).conjTranspose) * φ x = _
    rw [hM_conj]
    simp only [M, Matrix.mul_assoc]
  change (φ (s x * a.1 * x)).trace.re = _
  rw [hprod]
  exact trace_conjTranspose_mul_diagonal_mul_re ev M

private lemma tau_self_eq_sum_normSq_rot {n : ℕ} (s : H →ₛₗ[starRingEnd ℂ] H)
    (φ : H →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (hφ_star : ∀ a, φ (s a) = (φ a).conjTranspose)
    (U : Matrix.unitaryGroup (Fin n) ℂ) (x : H) :
    (tauOf φ (s x * x)).re =
      ∑ i : Fin n, ∑ j : Fin n,
        Complex.normSq (((U : Matrix (Fin n) (Fin n) ℂ).conjTranspose * φ x) i j) := by
  let M : Matrix (Fin n) (Fin n) ℂ := (U : Matrix (Fin n) (Fin n) ℂ).conjTranspose * φ x
  have hprod : φ (s x * x) = M.conjTranspose * M := by
    rw [map_mul, hφ_star]
    simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U : Matrix (Fin n) (Fin n) ℂ), unitary_mul_conjTranspose, one_mul]
  change (φ (s x * x)).trace.re = _
  rw [hprod, trace_conjTranspose_mul_eq_sum_normSq]
  simp [Complex.re_sum, M]

private lemma mem_posCone_iff_ev {n : ℕ} (s : H →ₛₗ[starRingEnd ℂ] H)
    (hs_mul : ∀ a b, s (a * b) = s b * s a) (hs_one : s 1 = 1)
    (φ : H →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (hφ_star : ∀ a, φ (s a) = (φ a).conjTranspose)
    (a : saSubmodule s) (U : Matrix.unitaryGroup (Fin n) ℂ) (ev : Fin n → ℝ)
    (hspec : φ a.1 = (Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) U)
      (Matrix.diagonal (fun i => (ev i : ℂ)))) :
    a ∈ posCone s φ ↔ ∀ i : Fin n, 0 ≤ ev i := by
  constructor
  · intro ha i₀
    by_contra hlt
    push Not at hlt
    obtain ⟨b, hb⟩ := functional_calculus s hs_mul hs_one φ a U ev hspec
      (fun t => if t = ev i₀ then 1 else 0)
    have hnonneg := ha b.1
    have hquad : φ (s b.1 * a.1 * b.1) =
        (Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) U)
          (Matrix.diagonal (fun i => (((if ev i = ev i₀ then (1 : ℝ) else 0) * ev i *
            (if ev i = ev i₀ then (1 : ℝ) else 0)) : ℂ))) := by
      rw [b.2, map_mul, map_mul, hb, hspec, ← map_mul, ← map_mul,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    have htr : (tauOf φ (s b.1 * a.1 * b.1)).re =
        ∑ i : Fin n, (if ev i = ev i₀ then (1 : ℝ) else 0) * ev i *
          (if ev i = ev i₀ then (1 : ℝ) else 0) := by
      change (φ (s b.1 * a.1 * b.1)).trace.re = _
      rw [hquad, trace_conjStarAlgAut, Matrix.trace_diagonal]
      simp [Complex.re_sum]
    have hterm_le : ∀ i : Fin n,
        (if ev i = ev i₀ then (1 : ℝ) else 0) * ev i *
          (if ev i = ev i₀ then (1 : ℝ) else 0) ≤ 0 := by
      intro i
      split_ifs with h
      · rw [h]; linarith
      · simp
    have hsum_le : ∑ i : Fin n, (if ev i = ev i₀ then (1 : ℝ) else 0) * ev i *
        (if ev i = ev i₀ then (1 : ℝ) else 0) ≤
        (if ev i₀ = ev i₀ then (1 : ℝ) else 0) * ev i₀ *
          (if ev i₀ = ev i₀ then (1 : ℝ) else 0) := by
      have := Finset.single_le_sum (f := fun i => -((if ev i = ev i₀ then (1 : ℝ) else 0) * ev i *
        (if ev i = ev i₀ then (1 : ℝ) else 0))) (fun i _ => by linarith [hterm_le i]) (Finset.mem_univ i₀)
      rw [Finset.sum_neg_distrib] at this
      linarith
    simp only [ite_true, one_mul, mul_one] at hsum_le
    linarith
  · intro hev x
    rw [tau_diag_quad s φ hφ_star a U ev hspec x]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (hev i) (Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _)

private lemma mem_posConeInt_iff_ev {n : ℕ} (s : H →ₛₗ[starRingEnd ℂ] H)
    (hs_mul : ∀ a b, s (a * b) = s b * s a) (hs_one : s 1 = 1)
    (φ : H →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (hφ_inj : Function.Injective φ)
    (hφ_star : ∀ a, φ (s a) = (φ a).conjTranspose)
    (a : saSubmodule s) (U : Matrix.unitaryGroup (Fin n) ℂ) (ev : Fin n → ℝ)
    (hspec : φ a.1 = (Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) U)
      (Matrix.diagonal (fun i => (ev i : ℂ)))) :
    a ∈ posConeInt s φ ↔ ∀ i : Fin n, 0 < ev i := by
  constructor
  · intro ha i₀
    by_contra hle
    push Not at hle
    obtain ⟨b, hb⟩ := functional_calculus s hs_mul hs_one φ a U ev hspec
      (fun t => if t = ev i₀ then 1 else 0)
    have hb_ne : b.1 ≠ 0 := by
      intro h0
      have h1 : (Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) U)
          (Matrix.diagonal (fun i => (((if ev i = ev i₀ then (1 : ℝ) else 0) : ℝ) : ℂ))) = 0 := by
        rw [← hb, h0, map_zero]
      have h2 : Matrix.diagonal (fun i => (((if ev i = ev i₀ then (1 : ℝ) else 0) : ℝ) : ℂ)) = 0 :=
        (Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) U).injective (by rwa [map_zero])
      have h3 := congrFun (congrFun h2 i₀) i₀
      simp at h3
    have hpos := ha b.1 hb_ne
    have hquad : φ (s b.1 * a.1 * b.1) =
        (Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) U)
          (Matrix.diagonal (fun i => (((if ev i = ev i₀ then (1 : ℝ) else 0) * ev i *
            (if ev i = ev i₀ then (1 : ℝ) else 0)) : ℂ))) := by
      rw [b.2, map_mul, map_mul, hb, hspec, ← map_mul, ← map_mul,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    have htr : (tauOf φ (s b.1 * a.1 * b.1)).re =
        ∑ i : Fin n, (if ev i = ev i₀ then (1 : ℝ) else 0) * ev i *
          (if ev i = ev i₀ then (1 : ℝ) else 0) := by
      change (φ (s b.1 * a.1 * b.1)).trace.re = _
      rw [hquad, trace_conjStarAlgAut, Matrix.trace_diagonal]
      simp [Complex.re_sum]
    have hsum_le : ∑ i : Fin n, (if ev i = ev i₀ then (1 : ℝ) else 0) * ev i *
        (if ev i = ev i₀ then (1 : ℝ) else 0) ≤ 0 := by
      refine Finset.sum_nonpos fun i _ => ?_
      split_ifs with h
      · rw [h]; linarith
      · simp
    linarith
  · intro hev x hx
    rw [tau_diag_quad s φ hφ_star a U ev hspec x]
    let M : Matrix (Fin n) (Fin n) ℂ := (U : Matrix (Fin n) (Fin n) ℂ).conjTranspose * φ x
    have hM_ne : M ≠ 0 := by
      intro h0
      have hφx : φ x = 0 := by
        calc φ x = ((U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ).conjTranspose) * φ x := by
              rw [unitary_mul_conjTranspose, one_mul]
          _ = (U : Matrix (Fin n) (Fin n) ℂ) * M := by rw [Matrix.mul_assoc]
          _ = 0 := by rw [h0, Matrix.mul_zero]
      exact hx (hφ_inj (by simpa using hφx))
    have hex : ∃ i j, M i j ≠ 0 := by
      by_contra h
      push Not at h
      apply hM_ne
      ext i j
      exact h i j
    obtain ⟨i₀, j₀, hij⟩ := hex
    have hterm_pos : 0 < ev i₀ * ∑ j : Fin n, Complex.normSq (M i₀ j) := by
      apply mul_pos (hev i₀)
      have h1 : 0 < Complex.normSq (M i₀ j₀) := Complex.normSq_pos.mpr hij
      have h2 : Complex.normSq (M i₀ j₀) ≤ ∑ j : Fin n, Complex.normSq (M i₀ j) :=
        Finset.single_le_sum (f := fun j => Complex.normSq (M i₀ j))
          (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ j₀)
      linarith
    have hle : ev i₀ * ∑ j : Fin n, Complex.normSq (M i₀ j) ≤
        ∑ i : Fin n, ev i * ∑ j : Fin n, Complex.normSq (M i j) :=
      Finset.single_le_sum (f := fun i => ev i * ∑ j : Fin n, Complex.normSq (M i j))
        (fun i _ => mul_nonneg (hev i).le (Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _))
        (Finset.mem_univ i₀)
    linarith

private lemma posConeInt_open_dir {n : ℕ} [Nonempty (Fin n)] (s : H →ₛₗ[starRingEnd ℂ] H)
    (hs_mul : ∀ a b, s (a * b) = s b * s a) (hs_one : s 1 = 1)
    (φ : H →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (hφ_inj : Function.Injective φ)
    (hφ_star : ∀ a, φ (s a) = (φ a).conjTranspose)
    (z : saSubmodule s) (hz : z ∈ posConeInt s φ) (u : saSubmodule s) :
    ∃ ε : ℝ, 0 < ε ∧ z - ε • u ∈ posCone s φ := by
  have hz_herm : (φ z.1).IsHermitian := by rw [Matrix.IsHermitian, ← hφ_star, z.2]
  have hu_herm : (φ u.1).IsHermitian := by rw [Matrix.IsHermitian, ← hφ_star, u.2]
  obtain ⟨Uz, evz, hspecz⟩ := spectral_decomp hz_herm
  obtain ⟨Uu, evu, hspecu⟩ := spectral_decomp hu_herm
  have hev_z : ∀ i : Fin n, 0 < evz i :=
    (mem_posConeInt_iff_ev s hs_mul hs_one φ hφ_inj hφ_star z Uz evz hspecz).mp hz
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty evz
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_inf'_iff]; intro i _; exact hev_z i
  have hδ_le : ∀ i : Fin n, δ ≤ evz i := fun i => Finset.inf'_le _ (Finset.mem_univ i)
  let one_sa : saSubmodule s := ⟨1, hs_one⟩
  have hz_sub : z - δ • one_sa ∈ posCone s φ := by
    intro x
    have h1 : s x * (z - δ • one_sa).1 * x = s x * z.1 * x - (δ : ℂ) • (s x * x) := by
      change s x * (z.1 - (δ : ℂ) • (1 : H)) * x = _
      rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one]
    rw [h1, map_sub, map_smul, smul_eq_mul, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      tau_diag_quad s φ hφ_star z Uz evz hspecz x,
      tau_self_eq_sum_normSq_rot s φ hφ_star Uz x, Finset.mul_sum]
    have hle : ∑ i : Fin n, δ * ∑ j : Fin n,
          Complex.normSq (((Uz : Matrix (Fin n) (Fin n) ℂ).conjTranspose * φ x) i j) ≤
        ∑ i : Fin n, evz i * ∑ j : Fin n,
          Complex.normSq (((Uz : Matrix (Fin n) (Fin n) ℂ).conjTranspose * φ x) i j) :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hδ_le i) (Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _)
    linarith
  let M : ℝ := 1 + ∑ i : Fin n, |evu i|
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ i : Fin n, |evu i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  have hM_ge : ∀ i : Fin n, evu i ≤ M := fun i => by
    have h1 : |evu i| ≤ ∑ j : Fin n, |evu j| :=
      Finset.single_le_sum (f := fun j => |evu j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    linarith [le_abs_self (evu i)]
  have hu_sub : M • one_sa - u ∈ posCone s φ := by
    intro x
    have h1 : s x * (M • one_sa - u).1 * x = (M : ℂ) • (s x * x) - s x * u.1 * x := by
      change s x * ((M : ℂ) • (1 : H) - u.1) * x = _
      rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one]
    rw [h1, map_sub, map_smul, smul_eq_mul, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      tau_diag_quad s φ hφ_star u Uu evu hspecu x,
      tau_self_eq_sum_normSq_rot s φ hφ_star Uu x, Finset.mul_sum]
    have hle : ∑ i : Fin n, evu i * ∑ j : Fin n,
          Complex.normSq (((Uu : Matrix (Fin n) (Fin n) ℂ).conjTranspose * φ x) i j) ≤
        ∑ i : Fin n, M * ∑ j : Fin n,
          Complex.normSq (((Uu : Matrix (Fin n) (Fin n) ℂ).conjTranspose * φ x) i j) :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hM_ge i) (Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _)
    linarith
  refine ⟨δ / M, div_pos hδ_pos hM_pos, ?_⟩
  have hcomb : z - (δ / M) • u = (z - δ • one_sa) + (δ / M) • (M • one_sa - u) := by
    rw [smul_sub, smul_smul, div_mul_cancel₀ δ hM_pos.ne']
    abel
  rw [hcomb]
  exact posCone_add s φ hz_sub (posCone_smul s φ (div_pos hδ_pos hM_pos).le hu_sub)

private lemma posCone_sqrt {n : ℕ} (s : H →ₛₗ[starRingEnd ℂ] H)
    (hs_mul : ∀ a b, s (a * b) = s b * s a) (hs_one : s 1 = 1)
    (φ : H →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (hφ_inj : Function.Injective φ)
    (hφ_star : ∀ a, φ (s a) = (φ a).conjTranspose)
    (a : saSubmodule s) (ha : a ∈ posCone s φ) :
    ∃ b : saSubmodule s, b.1 * b.1 = a.1 := by
  have ha_herm : (φ a.1).IsHermitian := by rw [Matrix.IsHermitian, ← hφ_star, a.2]
  obtain ⟨U, ev, hspec⟩ := spectral_decomp ha_herm
  have hev := (mem_posCone_iff_ev s hs_mul hs_one φ hφ_star a U ev hspec).mp ha
  obtain ⟨b, hb⟩ := functional_calculus s hs_mul hs_one φ a U ev hspec Real.sqrt
  refine ⟨b, hφ_inj ?_⟩
  rw [map_mul, hb, ← map_mul, Matrix.diagonal_mul_diagonal, hspec]
  congr 1; congr 1; funext i
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hev i)]

private lemma posConeInt_inv_rsqrt {n : ℕ} (s : H →ₛₗ[starRingEnd ℂ] H)
    (hs_mul : ∀ a b, s (a * b) = s b * s a) (hs_one : s 1 = 1)
    (φ : H →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (hφ_inj : Function.Injective φ)
    (hφ_star : ∀ a, φ (s a) = (φ a).conjTranspose)
    (a : saSubmodule s) (ha : a ∈ posConeInt s φ) :
    ∃ (a_inv w : H), a.1 * a_inv = 1 ∧ a_inv * a.1 = 1 ∧ s w = w ∧ w * w = a_inv := by
  have ha_herm : (φ a.1).IsHermitian := by rw [Matrix.IsHermitian, ← hφ_star, a.2]
  obtain ⟨U, ev, hspec⟩ := spectral_decomp ha_herm
  have hev := (mem_posConeInt_iff_ev s hs_mul hs_one φ hφ_inj hφ_star a U ev hspec).mp ha
  obtain ⟨b_inv, hb_inv⟩ := functional_calculus s hs_mul hs_one φ a U ev hspec (fun t => t⁻¹)
  obtain ⟨w, hw⟩ := functional_calculus s hs_mul hs_one φ a U ev hspec (fun t => (Real.sqrt t)⁻¹)
  refine ⟨b_inv.1, w.1, ?_, ?_, w.2, ?_⟩
  · apply hφ_inj
    rw [map_mul, map_one, hspec, hb_inv, ← map_mul, Matrix.diagonal_mul_diagonal]
    have hdiag : Matrix.diagonal (fun i => (ev i : ℂ) * (((ev i)⁻¹ : ℝ) : ℂ)) = 1 := by
      rw [← Matrix.diagonal_one]
      congr 1; funext i
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hev i).ne', Complex.ofReal_one]
    rw [hdiag, map_one]
  · apply hφ_inj
    rw [map_mul, map_one, hb_inv, hspec, ← map_mul, Matrix.diagonal_mul_diagonal]
    have hdiag : Matrix.diagonal (fun i => (((ev i)⁻¹ : ℝ) : ℂ) * (ev i : ℂ)) = 1 := by
      rw [← Matrix.diagonal_one]
      congr 1; funext i
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ (hev i).ne', Complex.ofReal_one]
    rw [hdiag, map_one]
  · apply hφ_inj
    rw [map_mul, hw, hb_inv, ← map_mul, Matrix.diagonal_mul_diagonal]
    congr 1; congr 1; funext i
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (hev i).le]

private lemma posCone_trace_sq_le_sq_trace {n : ℕ} (s : H →ₛₗ[starRingEnd ℂ] H)
    (hs_mul : ∀ a b, s (a * b) = s b * s a) (hs_one : s 1 = 1)
    (φ : H →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (hφ_star : ∀ a, φ (s a) = (φ a).conjTranspose)
    (a : saSubmodule s) (ha : a ∈ posCone s φ) :
    (tauOf φ (a.1 * a.1)).re ≤ ((tauOf φ a.1).re) ^ 2 := by
  have ha_herm : (φ a.1).IsHermitian := by rw [Matrix.IsHermitian, ← hφ_star, a.2]
  obtain ⟨U, ev, hspec⟩ := spectral_decomp ha_herm
  have hev := (mem_posCone_iff_ev s hs_mul hs_one φ hφ_star a U ev hspec).mp ha
  have htr_a : (tauOf φ a.1).re = ∑ i : Fin n, ev i := by
    change (φ a.1).trace.re = _
    rw [hspec, trace_conjStarAlgAut, Matrix.trace_diagonal]
    simp [Complex.re_sum]
  have htr_sq : (tauOf φ (a.1 * a.1)).re = ∑ i : Fin n, (ev i) ^ 2 := by
    change (φ (a.1 * a.1)).trace.re = _
    rw [map_mul, hspec, ← map_mul, Matrix.diagonal_mul_diagonal, trace_conjStarAlgAut,
      Matrix.trace_diagonal]
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, sq]
  rw [htr_a, htr_sq]
  calc ∑ i : Fin n, (ev i) ^ 2
      ≤ ∑ i : Fin n, ev i * ∑ j : Fin n, ev j :=
        Finset.sum_le_sum fun i _ => by
          rw [sq]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := ev) (fun j _ => hev j) (Finset.mem_univ i)) (hev i)
    _ = (∑ i : Fin n, ev i) ^ 2 := by rw [← Finset.sum_mul, sq]

end ConeAndCalculus

-- =============================================================================
-- Section 3: Elementary Brouwer-Free Krein-Rutman & 1-Dim Eigenspace
-- =============================================================================
section KreinRutman

variable {H : Type} [Ring H] [Algebra ℂ H] [Module.Finite ℂ H]

private lemma krein_rutman_1d {n : ℕ} (hn_pos : 0 < n)
    (s : H →ₛₗ[starRingEnd ℂ] H)
    (hs_mul : ∀ a b, s (a * b) = s b * s a) (hs_one : s 1 = 1)
    (φ : H →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (hφ_inj : Function.Injective φ)
    (hφ_star : ∀ a, φ (s a) = (φ a).conjTranspose)
    (Ψ_R : saSubmodule s →ₗ[ℝ] saSubmodule s)
    (hΨ_pos : ∀ a ∈ posCone s φ, a ≠ 0 → Ψ_R a ∈ posConeInt s φ) :
    ∃ (r : ℝ) (y : saSubmodule s),
      0 < r ∧ y ∈ posConeInt s φ ∧ Ψ_R y = r • y ∧
      ∀ z : saSubmodule s, Ψ_R z = r • z → ∃ α : ℝ, z = α • y := by
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  let H_sa := saSubmodule s
  let τ := tauOf φ
  let K := posCone s φ
  let K_pos := posConeInt s φ

  have hτ_one : τ 1 = (n : ℂ) := by
    change (φ 1).trace = (n : ℂ)
    simp

  let core : InnerProductSpace.Core ℝ H_sa :=
    { inner := fun a b => (τ (a.1 * b.1)).re
      conj_inner_symm := fun a b => by simp [τ, tau_comm]
      re_inner_nonneg := fun a => by
        change 0 ≤ (τ (a.1 * a.1)).re
        have ha : s a.1 = a.1 := a.2
        simpa [ha] using tau_nonneg s φ hφ_inj hφ_star a.1
      add_left := fun a b c => by simp [add_mul]
      smul_left := fun a b r => by
        change (τ (((r : ℂ) • a.1) * b.1)).re = r * (τ (a.1 * b.1)).re
        simp
      definite := fun a h => by
        by_contra hne
        have ha1 : a.1 ≠ 0 := fun h0 => hne (Subtype.ext h0)
        have hpos := tau_pos s φ hφ_inj hφ_star a.1 ha1
        rw [a.2] at hpos
        linarith }
  let : NormedAddCommGroup H_sa := core.toNormedAddCommGroup
  let : InnerProductSpace ℝ H_sa := InnerProductSpace.ofCore core.toCore
  have : Module.Finite ℝ H := Module.Finite.trans ℂ H
  have : FiniteDimensional ℝ H_sa := FiniteDimensional.finiteDimensional_submodule H_sa
  have : ProperSpace H_sa := FiniteDimensional.proper ℝ H_sa

  have hnorm_sq : ∀ a : H_sa, ‖a‖ ^ 2 = (τ (a.1 * a.1)).re := fun a => by
    rw [← real_inner_self_eq_norm_sq]; rfl

  have hK_closed : IsClosed K := by
    have hK_eq : K = ⋂ x : H, {a : H_sa | 0 ≤ (τ (s x * a.1 * x)).re} := by
      ext a
      simp only [K, posCone, τ, Set.mem_iInter]
      exact Iff.rfl
    rw [hK_eq]
    refine isClosed_iInter fun x => ?_
    let fx : H_sa →ₗ[ℝ] ℝ :=
      { toFun := fun a => (τ (s x * a.1 * x)).re
        map_add' := fun a b => by
          change (τ (s x * (a.1 + b.1) * x)).re = _
          rw [mul_add, add_mul, map_add, Complex.add_re]
        map_smul' := fun r a => by
          change (τ (s x * ((r : ℂ) • a.1) * x)).re = _
          rw [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          rfl }
    exact isClosed_Ici.preimage (LinearMap.continuous_of_finiteDimensional fx)

  let τ_re : H_sa →ₗ[ℝ] ℝ :=
    { toFun := fun a => (τ a.1).re
      map_add' := fun a b => by simp
      map_smul' := fun r a => by
        change (τ ((r : ℂ) • a.1)).re = r * (τ a.1).re
        simp }

  let C : Set H_sa := {a : H_sa | a ∈ K ∧ τ_re a = 1}

  have hC_norm_le : ∀ a ∈ C, ‖a‖ ≤ 1 := by
    intro a ha
    have hle := posCone_trace_sq_le_sq_trace s hs_mul hs_one φ hφ_star a ha.1
    have hsq : ‖a‖ ^ 2 ≤ 1 := by
      rw [hnorm_sq]
      have h1 : (τ a.1).re = 1 := ha.2
      rw [h1, one_pow] at hle
      exact hle
    nlinarith [norm_nonneg a]

  have hC_compact : IsCompact C := by
    have hC_closed : IsClosed C :=
      hK_closed.inter (isClosed_singleton.preimage (LinearMap.continuous_of_finiteDimensional τ_re))
    have hC_bounded : Bornology.IsBounded C := by
      refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1, fun a ha => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hC_norm_le a ha
    exact Metric.isCompact_of_isClosed_isBounded hC_closed hC_bounded

  have hC_nonempty : C.Nonempty := by
    let a0 : H_sa := ((n : ℝ)⁻¹) • ⟨1, hs_one⟩
    refine ⟨a0, ?_, ?_⟩
    · apply posCone_smul s φ (inv_nonneg.mpr (Nat.cast_nonneg n))
      intro x
      change 0 ≤ (τ (s x * 1 * x)).re
      rw [mul_one]
      exact tau_nonneg s φ hφ_inj hφ_star x
    · change (τ a0.1).re = 1
      have ha0_val : a0.1 = Complex.ofReal ((n : ℝ)⁻¹) • (1 : H) := by
        change ((n : ℝ)⁻¹ : ℝ) • (1 : H) = _
        rw [← algebraMap_smul ℂ ((n : ℝ)⁻¹ : ℝ) (1 : H)]
        rfl
      rw [ha0_val, map_smul, hτ_one, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn_pos.ne')

  let S_set : Set ℝ := {t : ℝ | ∃ a ∈ C, Ψ_R a - t • a ∈ K}

  have hS_nonempty : S_set.Nonempty := by
    obtain ⟨a0, ha0⟩ := hC_nonempty
    have ha0_ne : a0 ≠ 0 := by
      intro h0
      have := ha0.2
      rw [h0, map_zero] at this
      norm_num at this
    refine ⟨0, a0, ha0, ?_⟩
    simpa using posConeInt_subset s φ (hΨ_pos a0 ha0.1 ha0_ne)

  have hS_bdd : BddAbove S_set := by
    let L : H_sa →L[ℝ] ℝ := (τ_re.comp Ψ_R).toContinuousLinearMap
    refine ⟨‖L‖, fun t ht => ?_⟩
    obtain ⟨a, haC, haK⟩ := ht
    have h1 := haK 1
    rw [hs_one, one_mul, mul_one] at h1
    have h2 : (τ (Ψ_R a - t • a).1).re = L a - t * τ_re a := by
      change τ_re (Ψ_R a - t • a) = _
      simp [L, map_sub, map_smul]
    rw [h2, haC.2, mul_one] at h1
    have hLa : L a ≤ ‖L‖ := by
      calc L a ≤ |L a| := le_abs_self _
        _ = ‖L a‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖L‖ * ‖a‖ := L.le_opNorm a
        _ ≤ ‖L‖ * 1 := mul_le_mul_of_nonneg_left (hC_norm_le a haC) (norm_nonneg L)
        _ = ‖L‖ := mul_one _
    linarith

  let r : ℝ := sSup S_set

  have hmax : ∃ y ∈ C, Ψ_R y - r • y ∈ K := by
    have hseq : ∀ k : ℕ, ∃ t : ℝ, r - 1 / ((k : ℝ) + 1) < t ∧ t ≤ r ∧
        ∃ a ∈ C, Ψ_R a - t • a ∈ K := by
      intro k
      have hlt : r - 1 / ((k : ℝ) + 1) < r := by
        have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
      obtain ⟨t, htS, hgt⟩ := exists_lt_of_lt_csSup hS_nonempty hlt
      exact ⟨t, hgt, le_csSup hS_bdd htS, htS⟩
    choose t ht_gt ht_le a haC haK using hseq
    obtain ⟨y, hyC, σ, hσ_mono, ha_tendsto⟩ := hC_compact.tendsto_subseq haC
    have ht_tendsto : Filter.Tendsto t Filter.atTop (nhds r) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun k : ℕ => r - 1 / ((k : ℝ) + 1))
        (h := fun _ => r) ?_ tendsto_const_nhds (fun k => (ht_gt k).le) ht_le
      have h0 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.sub h0
    have htσ_tendsto : Filter.Tendsto (t ∘ σ) Filter.atTop (nhds r) :=
      ht_tendsto.comp hσ_mono.tendsto_atTop
    have hΨ_cont : Continuous Ψ_R := LinearMap.continuous_of_finiteDimensional Ψ_R
    have hdiff_tendsto : Filter.Tendsto (fun k => Ψ_R (a (σ k)) - t (σ k) • a (σ k))
        Filter.atTop (nhds (Ψ_R y - r • y)) :=
      (hΨ_cont.continuousAt.tendsto.comp ha_tendsto).sub (htσ_tendsto.smul ha_tendsto)
    refine ⟨y, hyC, hK_closed.mem_of_tendsto hdiff_tendsto
      (Filter.Eventually.of_forall fun k => haK (σ k))⟩

  obtain ⟨y, hyC, hyK⟩ := hmax
  have hy_ne : y ≠ 0 := by
    intro h0
    have := hyC.2
    rw [h0, map_zero] at this
    norm_num at this
  have hΨy_pos : Ψ_R y ∈ K_pos := hΨ_pos y hyC.1 hy_ne

  have hr_pos : 0 < r := by
    obtain ⟨ε, hε_pos, hεK⟩ := posConeInt_open_dir s hs_mul hs_one φ hφ_inj hφ_star (Ψ_R y) hΨy_pos y
    exact lt_of_lt_of_le hε_pos (le_csSup hS_bdd ⟨y, hyC, hεK⟩)

  have hΨy_eq : Ψ_R y = r • y := by
    by_contra hne
    have hd_ne : Ψ_R y - r • y ≠ 0 := sub_ne_zero.mpr hne
    have hΨd_pos : Ψ_R (Ψ_R y - r • y) ∈ K_pos := hΨ_pos _ hyK hd_ne
    obtain ⟨ε, hε_pos, hεK⟩ :=
      posConeInt_open_dir s hs_mul hs_one φ hφ_inj hφ_star _ hΨd_pos (Ψ_R y)
    have hrew : Ψ_R (Ψ_R y - r • y) - ε • Ψ_R y = Ψ_R (Ψ_R y) - (r + ε) • Ψ_R y := by
      rw [map_sub, map_smul, add_smul]; abel
    rw [hrew] at hεK
    have hc_pos : 0 < τ_re (Ψ_R y) := by
      have h1_ne : (1 : H) ≠ 0 := by
        intro h0
        have := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M ⟨0, hn_pos⟩ ⟨0, hn_pos⟩) (congrArg φ h0)
        simp at this
      have h1 := hΨy_pos 1 h1_ne
      rwa [hs_one, one_mul, mul_one] at h1
    let a' : H_sa := (τ_re (Ψ_R y))⁻¹ • Ψ_R y
    have ha'C : a' ∈ C := by
      refine ⟨posCone_smul s φ (inv_pos.mpr hc_pos).le (posConeInt_subset s φ hΨy_pos), ?_⟩
      change τ_re ((τ_re (Ψ_R y))⁻¹ • Ψ_R y) = 1
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hc_pos.ne']
    have ha'K : Ψ_R a' - (r + ε) • a' ∈ K := by
      have heq : Ψ_R a' - (r + ε) • a' = (τ_re (Ψ_R y))⁻¹ • (Ψ_R (Ψ_R y) - (r + ε) • Ψ_R y) := by
        simp only [a', map_smul, smul_sub]
        rw [smul_comm (r + ε)]
      rw [heq]
      exact posCone_smul s φ (inv_pos.mpr hc_pos).le hεK
    have hle : r + ε ≤ r := le_csSup hS_bdd ⟨a', ha'C, ha'K⟩
    linarith

  have hy_pos : y ∈ K_pos := by
    have heq : y = r⁻¹ • Ψ_R y := by rw [hΨy_eq, inv_smul_smul₀ hr_pos.ne']
    rw [heq]
    exact posConeInt_smul s φ (inv_pos.mpr hr_pos) hΨy_pos

  refine ⟨r, y, hr_pos, hy_pos, hΨy_eq, ?_⟩
  intro z hz
  let E_set : Set ℝ := {t : ℝ | t • y - z ∈ K}
  have hE_nonempty : E_set.Nonempty := by
    obtain ⟨ε, hε_pos, hεK⟩ := posConeInt_open_dir s hs_mul hs_one φ hφ_inj hφ_star y hy_pos z
    refine ⟨ε⁻¹, ?_⟩
    change ε⁻¹ • y - z ∈ K
    have heq : ε⁻¹ • y - z = ε⁻¹ • (y - ε • z) := by rw [smul_sub, inv_smul_smul₀ hε_pos.ne']
    rw [heq]
    exact posCone_smul s φ (inv_pos.mpr hε_pos).le hεK
  have hE_bdd : BddBelow E_set := by
    refine ⟨τ_re z, fun t ht => ?_⟩
    have h1 := ht 1
    rw [hs_one, one_mul, mul_one] at h1
    have h2 : (τ (t • y - z).1).re = t * τ_re y - τ_re z := by
      change τ_re (t • y - z) = _
      simp [map_sub, map_smul]
    rw [h2, hyC.2, mul_one] at h1
    linarith
  let α : ℝ := sInf E_set
  have hwK : α • y - z ∈ K := by
    have hseq : ∀ k : ℕ, ∃ t ∈ E_set, α ≤ t ∧ t < α + 1 / ((k : ℝ) + 1) := by
      intro k
      have hlt : α < α + 1 / ((k : ℝ) + 1) := by
        have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
      obtain ⟨t, htE, htlt⟩ := exists_lt_of_csInf_lt hE_nonempty hlt
      exact ⟨t, htE, csInf_le hE_bdd htE, htlt⟩
    choose t htE ht_ge ht_lt using hseq
    have ht_tendsto : Filter.Tendsto t Filter.atTop (nhds α) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ => α)
        (h := fun k : ℕ => α + 1 / ((k : ℝ) + 1)) tendsto_const_nhds ?_ ht_ge (fun k => (ht_lt k).le)
      have h0 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.add h0
    have hdiff_tendsto : Filter.Tendsto (fun k => t k • y - z) Filter.atTop (nhds (α • y - z)) :=
      (ht_tendsto.smul tendsto_const_nhds).sub tendsto_const_nhds
    exact hK_closed.mem_of_tendsto hdiff_tendsto (Filter.Eventually.of_forall htE)
  have hw0 : α • y - z = 0 := by
    by_contra hne
    have hΨw_pos : Ψ_R (α • y - z) ∈ K_pos := hΨ_pos _ hwK hne
    have hΨw_eq : Ψ_R (α • y - z) = r • (α • y - z) := by
      rw [map_sub, map_smul, hΨy_eq, hz, smul_sub, smul_comm]
    have hw_pos : α • y - z ∈ K_pos := by
      have heq : α • y - z = r⁻¹ • Ψ_R (α • y - z) := by
        rw [hΨw_eq, inv_smul_smul₀ hr_pos.ne']
      rw [heq]
      exact posConeInt_smul s φ (inv_pos.mpr hr_pos) hΨw_pos
    obtain ⟨ε, hε_pos, hεK⟩ := posConeInt_open_dir s hs_mul hs_one φ hφ_inj hφ_star _ hw_pos y
    have hmem : α - ε ∈ E_set := by
      change (α - ε) • y - z ∈ K
      have heq : (α - ε) • y - z = (α • y - z) - ε • y := by rw [sub_smul]; abel
      rw [heq]; exact hεK
    have hle : α ≤ α - ε := csInf_le hE_bdd hmem
    linarith
  exact ⟨α, (sub_eq_zero.mp hw0).symm⟩

end KreinRutman

-- =============================================================================
-- Section 4: Kronecker Representation on H ⊗ H
-- =============================================================================
section Kronecker

variable {H : Type} [Ring H] [Algebra ℂ H]

private def kronMap {n : ℕ} (φ : H →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) :
    H ⊗[ℂ] H →ₗ[ℂ] Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  TensorProduct.lift
    { toFun := fun u =>
        { toFun := fun v => Matrix.of fun p q => φ u p.1 q.1 * φ v p.2 q.2
          map_add' := fun v₁ v₂ => by ext p q; simp [mul_add]
          map_smul' := fun c v => by ext p q; simp [mul_left_comm] }
      map_add' := fun u₁ u₂ => by ext v p q; simp [add_mul]
      map_smul' := fun c u => by ext v p q; simp [mul_assoc] }

private lemma kronMap_tmul {n : ℕ} (φ : H →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ)
    (u v : H) (p q : Fin n × Fin n) :
    kronMap φ (u ⊗ₜ[ℂ] v) p q = φ u p.1 q.1 * φ v p.2 q.2 := rfl

private lemma kronMap_mul {n : ℕ} (φ : H →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (X Y : H ⊗[ℂ] H) :
    kronMap φ (X * Y) = kronMap φ X * kronMap φ Y := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul u₁ v₁ =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul u₂ v₂ =>
      ext p q
      simp only [Algebra.TensorProduct.tmul_mul_tmul, kronMap_tmul, map_mul, Matrix.mul_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      ring
    | add y₁ y₂ hy₁ hy₂ => simp [mul_add, map_add, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ => simp [add_mul, map_add, hx₁, hx₂]

private lemma kronMap_star {n : ℕ} (s : H →ₛₗ[starRingEnd ℂ] H)
    (φ : H →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (hφ_star : ∀ a, φ (s a) = (φ a).conjTranspose)
    (X : H ⊗[ℂ] H) :
    kronMap φ (TensorProduct.map s s X) = (kronMap φ X).conjTranspose := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
    ext p q
    simp only [TensorProduct.map_tmul, kronMap_tmul, Matrix.conjTranspose_apply, hφ_star,
      star_mul']
  | add x y hx hy => simp [map_add, hx, hy]

private lemma kronMap_inj {n : ℕ} (φ : H →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ)
    (hφ_inj : Function.Injective φ) : Function.Injective (kronMap φ) := by
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_leftInverse_of_injective φ.toLinearMap
    (LinearMap.ker_eq_bot.mpr hφ_inj)
  have hψφ : ∀ a : H, ψ (φ a) = a := fun a => LinearMap.congr_fun hψ a
  let L : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ →ₗ[ℂ] H ⊗[ℂ] H :=
    { toFun := fun M =>
        ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ j₁ : Fin n, ∑ j₂ : Fin n,
          M (i₁, j₁) (i₂, j₂) •
            (ψ (Matrix.single i₁ i₂ (1 : ℂ)) ⊗ₜ[ℂ] ψ (Matrix.single j₁ j₂ (1 : ℂ)))
      map_add' := fun M N => by
        simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c M => by
        simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply] }
  have hL_kron : ∀ X : H ⊗[ℂ] H, L (kronMap φ X) = X := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      change ∑ i₁, ∑ i₂, ∑ j₁, ∑ j₂,
        (φ u i₁ i₂ * φ v j₁ j₂) •
          (ψ (Matrix.single i₁ i₂ 1) ⊗ₜ[ℂ] ψ (Matrix.single j₁ j₂ 1)) = u ⊗ₜ[ℂ] v
      have hsum_u : ∑ i₁ : Fin n, ∑ i₂ : Fin n, φ u i₁ i₂ • ψ (Matrix.single i₁ i₂ 1) = u := by
        calc ∑ i₁ : Fin n, ∑ i₂ : Fin n, φ u i₁ i₂ • ψ (Matrix.single i₁ i₂ 1)
            = ψ (∑ i₁ : Fin n, ∑ i₂ : Fin n, φ u i₁ i₂ • Matrix.single i₁ i₂ 1) := by
              simp only [map_sum, map_smul]
          _ = ψ (φ u) := by rw [matrix_sum_single]
          _ = u := hψφ u
      have hsum_v : ∑ j₁ : Fin n, ∑ j₂ : Fin n, φ v j₁ j₂ • ψ (Matrix.single j₁ j₂ 1) = v := by
        calc ∑ j₁ : Fin n, ∑ j₂ : Fin n, φ v j₁ j₂ • ψ (Matrix.single j₁ j₂ 1)
            = ψ (∑ j₁ : Fin n, ∑ j₂ : Fin n, φ v j₁ j₂ • Matrix.single j₁ j₂ 1) := by
              simp only [map_sum, map_smul]
          _ = ψ (φ v) := by rw [matrix_sum_single]
          _ = v := hψφ v
      calc ∑ i₁, ∑ i₂, ∑ j₁, ∑ j₂,
            (φ u i₁ i₂ * φ v j₁ j₂) •
              (ψ (Matrix.single i₁ i₂ 1) ⊗ₜ[ℂ] ψ (Matrix.single j₁ j₂ 1))
          = ∑ i₁, ∑ i₂, (φ u i₁ i₂ • ψ (Matrix.single i₁ i₂ 1)) ⊗ₜ[ℂ]
              (∑ j₁, ∑ j₂, φ v j₁ j₂ • ψ (Matrix.single j₁ j₂ 1)) := by
            refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => ?_
            simp only [TensorProduct.tmul_sum, TensorProduct.smul_tmul', TensorProduct.smul_tmul,
              smul_smul]
        _ = (∑ i₁, ∑ i₂, φ u i₁ i₂ • ψ (Matrix.single i₁ i₂ 1)) ⊗ₜ[ℂ]
              (∑ j₁, ∑ j₂, φ v j₁ j₂ • ψ (Matrix.single j₁ j₂ 1)) := by
            simp only [TensorProduct.sum_tmul]
        _ = u ⊗ₜ[ℂ] v := by rw [hsum_u, hsum_v]
    | add x y hx hy => simp [map_add, hx, hy]
  exact Function.LeftInverse.injective hL_kron

private lemma kronMap_trace {n : ℕ} (φ : H →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (X : H ⊗[ℂ] H) :
    (kronMap φ X).trace =
      tauOf φ ((TensorProduct.rid ℂ H).toLinearMap (LinearMap.lTensor H (tauOf φ) X)) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
    rw [Matrix.trace, Fintype.sum_prod_type]
    simp only [Matrix.diag_apply, kronMap_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
      TensorProduct.rid_tmul, map_smul, smul_eq_mul]
    change ∑ i : Fin n, ∑ j : Fin n, φ u i i * φ v j j = (φ v).trace * (φ u).trace
    rw [mul_comm (φ v).trace (φ u).trace]
    simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  | add x y hx hy => simp [map_add, hx, hy]

private lemma tmul_ne_zero_of_ne_zero {n : ℕ} (φ : H →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ)
    (hφ_inj : Function.Injective φ) {u v : H} (hu : u ≠ 0) (hv : v ≠ 0) :
    u ⊗ₜ[ℂ] v ≠ 0 := by
  have hφu : φ u ≠ 0 := fun h => hu (hφ_inj (by simpa using h))
  have hφv : φ v ≠ 0 := fun h => hv (hφ_inj (by simpa using h))
  have hu_e : ∃ i₁ i₂, φ u i₁ i₂ ≠ 0 := by
    by_contra h; push Not at h; exact hφu (by ext i j; exact h i j)
  have hv_e : ∃ j₁ j₂, φ v j₁ j₂ ≠ 0 := by
    by_contra h; push Not at h; exact hφv (by ext i j; exact h i j)
  obtain ⟨i₁, i₂, hi⟩ := hu_e
  obtain ⟨j₁, j₂, hj⟩ := hv_e
  intro h0
  have h1 := congrArg (kronMap φ) h0
  rw [map_zero] at h1
  have h2 := congrFun (congrFun h1 (i₁, j₁)) (i₂, j₂)
  rw [kronMap_tmul] at h2
  exact mul_ne_zero hi hj h2

end Kronecker

-- =============================================================================
-- Section 5: Hopf-Galois Inverse & Tensor Algebra Helpers
-- =============================================================================
section HopfTensorHelpers

variable {H : Type} [Ring H] [HopfAlgebra ℂ H]

private lemma lTensor_comul_mul (X Y : H ⊗[ℂ] H) :
    LinearMap.lTensor H (Coalgebra.comul (R := ℂ) (A := H)) (X * Y) =
      LinearMap.lTensor H (Coalgebra.comul (R := ℂ) (A := H)) X *
      LinearMap.lTensor H (Coalgebra.comul (R := ℂ) (A := H)) Y := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul c d =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul]
      have h : Coalgebra.comul (R := ℂ) (b * d) =
          Coalgebra.comul (R := ℂ) b * Coalgebra.comul (R := ℂ) d :=
        map_mul (Bialgebra.comulAlgHom ℂ H) b d
      rw [h]
    | add y₁ y₂ hy₁ hy₂ => simp [mul_add, map_add, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ => simp [add_mul, map_add, hx₁, hx₂]

private lemma lTensor_comul_one :
    LinearMap.lTensor H (Coalgebra.comul (R := ℂ) (A := H)) (1 : H ⊗[ℂ] H) = 1 := by
  change LinearMap.lTensor H (Coalgebra.comul (R := ℂ) (A := H)) (1 ⊗ₜ[ℂ] 1) = 1 ⊗ₜ[ℂ] (1 ⊗ₜ[ℂ] 1)
  rw [LinearMap.lTensor_tmul]
  have h : Coalgebra.comul (R := ℂ) (1 : H) = 1 := map_one (Bialgebra.comulAlgHom ℂ H)
  rw [h]; rfl

private lemma rTensor_comul_mul (X Y : H ⊗[ℂ] H) :
    LinearMap.rTensor H (Coalgebra.comul (R := ℂ) (A := H)) (X * Y) =
      LinearMap.rTensor H (Coalgebra.comul (R := ℂ) (A := H)) X *
      LinearMap.rTensor H (Coalgebra.comul (R := ℂ) (A := H)) Y := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul c d =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul]
      have h : Coalgebra.comul (R := ℂ) (a * c) =
          Coalgebra.comul (R := ℂ) a * Coalgebra.comul (R := ℂ) c :=
        map_mul (Bialgebra.comulAlgHom ℂ H) a c
      rw [h]
    | add y₁ y₂ hy₁ hy₂ => simp [mul_add, map_add, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ => simp [add_mul, map_add, hx₁, hx₂]

private lemma rTensor_comul_one :
    LinearMap.rTensor H (Coalgebra.comul (R := ℂ) (A := H)) (1 : H ⊗[ℂ] H) = 1 := by
  change LinearMap.rTensor H (Coalgebra.comul (R := ℂ) (A := H)) (1 ⊗ₜ[ℂ] 1) = (1 ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] 1
  rw [LinearMap.rTensor_tmul]
  have h : Coalgebra.comul (R := ℂ) (1 : H) = 1 := map_one (Bialgebra.comulAlgHom ℂ H)
  rw [h]; rfl

private lemma assoc_mul (X Y : (H ⊗[ℂ] H) ⊗[ℂ] H) :
    TensorProduct.assoc ℂ H H H (X * Y) =
      TensorProduct.assoc ℂ H H H X * TensorProduct.assoc ℂ H H H Y :=
  map_mul (Algebra.TensorProduct.assoc ℂ ℂ ℂ H H H) X Y

private lemma assoc_one : TensorProduct.assoc ℂ H H H (1 : (H ⊗[ℂ] H) ⊗[ℂ] H) = 1 :=
  map_one (Algebra.TensorProduct.assoc ℂ ℂ ℂ H H H)

private def counitR : H ⊗[ℂ] H →ₗ[ℂ] H :=
  (TensorProduct.rid ℂ H).toLinearMap.comp (LinearMap.lTensor H (Coalgebra.counit (R := ℂ) (A := H)))

private def counitL : H ⊗[ℂ] H →ₗ[ℂ] H :=
  (TensorProduct.lid ℂ H).toLinearMap.comp (LinearMap.rTensor H (Coalgebra.counit (R := ℂ) (A := H)))

private lemma counitR_tmul (a b : H) : counitR (a ⊗ₜ[ℂ] b) = Coalgebra.counit (R := ℂ) b • a := by
  simp [counitR]

private lemma counitL_tmul (a b : H) : counitL (a ⊗ₜ[ℂ] b) = Coalgebra.counit (R := ℂ) a • b := by
  simp [counitL]

private lemma counitR_mul (X Y : H ⊗[ℂ] H) : counitR (X * Y) = counitR X * counitR Y := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul c d =>
      have hc : Coalgebra.counit (R := ℂ) (b * d) =
          Coalgebra.counit (R := ℂ) b * Coalgebra.counit (R := ℂ) d :=
        map_mul (Bialgebra.counitAlgHom ℂ H) b d
      simp only [Algebra.TensorProduct.tmul_mul_tmul, counitR_tmul, hc,
        smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]
    | add y₁ y₂ hy₁ hy₂ => simp [mul_add, map_add, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ => simp [add_mul, map_add, hx₁, hx₂]

private lemma counitR_one : counitR (1 : H ⊗[ℂ] H) = 1 := by
  change counitR (1 ⊗ₜ[ℂ] 1) = 1
  have h : Coalgebra.counit (R := ℂ) (1 : H) = 1 := map_one (Bialgebra.counitAlgHom ℂ H)
  simp [counitR_tmul, h]

private lemma counitR_comul (a : H) : counitR (Coalgebra.comul (R := ℂ) a) = a := by
  have h := LinearMap.congr_fun (Coalgebra.lTensor_counit_comp_comul (R := ℂ) (A := H)) a
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply] at h
  change TensorProduct.rid ℂ H (LinearMap.lTensor H (Coalgebra.counit (R := ℂ)) (Coalgebra.comul (R := ℂ) a)) = a
  rw [h]; simp

private lemma counitL_comul (a : H) : counitL (Coalgebra.comul (R := ℂ) a) = a := by
  have h := LinearMap.congr_fun (Coalgebra.rTensor_counit_comp_comul (R := ℂ) (A := H)) a
  simp only [LinearMap.comp_apply, TensorProduct.mk_apply] at h
  change TensorProduct.lid ℂ H (LinearMap.rTensor H (Coalgebra.counit (R := ℂ)) (Coalgebra.comul (R := ℂ) a)) = a
  rw [h]; simp

private def hopfGaloisInv : H ⊗[ℂ] H →ₗ[ℂ] H ⊗[ℂ] H :=
  (LinearMap.rTensor H (LinearMap.mul' ℂ H)).comp
    ((LinearMap.rTensor H (LinearMap.lTensor H (HopfAlgebra.antipode ℂ))).comp
      ((TensorProduct.assoc ℂ H H H).symm.toLinearMap.comp
        (LinearMap.lTensor H (Coalgebra.comul (R := ℂ) (A := H)))))

private lemma hopfGaloisInv_apply (u b : H) :
    hopfGaloisInv ((u ⊗ₜ[ℂ] (1 : H)) * Coalgebra.comul (R := ℂ) b) = u ⊗ₜ[ℂ] b := by
  let lmul_u : H →ₗ[ℂ] H := LinearMap.mulLeft ℂ u
  have hmul_eq : ∀ Z : H ⊗[ℂ] H, (u ⊗ₜ[ℂ] (1 : H)) * Z = LinearMap.rTensor H lmul_u Z := by
    intro Z
    induction Z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [lmul_u]
    | add x y hx hy => simp [mul_add, map_add, hx, hy]
  rw [hmul_eq]
  have hstep1 : ∀ Z : H ⊗[ℂ] H,
      LinearMap.lTensor H (Coalgebra.comul (R := ℂ) (A := H)) (LinearMap.rTensor H lmul_u Z) =
      LinearMap.rTensor (H ⊗[ℂ] H) lmul_u
        (LinearMap.lTensor H (Coalgebra.comul (R := ℂ) (A := H)) Z) := by
    intro Z
    induction Z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp
    | add x y hx hy => simp [map_add, hx, hy]
  have hcoassoc :
      LinearMap.lTensor H (Coalgebra.comul (R := ℂ) (A := H)) (Coalgebra.comul (R := ℂ) b) =
      TensorProduct.assoc ℂ H H H
        (LinearMap.rTensor H (Coalgebra.comul (R := ℂ) (A := H)) (Coalgebra.comul (R := ℂ) b)) :=
    (LinearMap.congr_fun (Coalgebra.coassoc (R := ℂ) (A := H)) b).symm
  have hstep2 : ∀ W : (H ⊗[ℂ] H) ⊗[ℂ] H,
      (TensorProduct.assoc ℂ H H H).symm
        (LinearMap.rTensor (H ⊗[ℂ] H) lmul_u (TensorProduct.assoc ℂ H H H W)) =
      LinearMap.rTensor H (LinearMap.rTensor H lmul_u) W := by
    intro W
    induction W using TensorProduct.induction_on with
    | zero => simp
    | tmul xy z =>
      induction xy using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp
      | add x₁ x₂ hx₁ hx₂ => simp [TensorProduct.add_tmul, map_add, hx₁, hx₂]
    | add w₁ w₂ hw₁ hw₂ => simp [map_add, hw₁, hw₂]
  have hstep3 : ∀ W : H ⊗[ℂ] H,
      LinearMap.mul' ℂ H (LinearMap.lTensor H (HopfAlgebra.antipode ℂ) (LinearMap.rTensor H lmul_u W)) =
      lmul_u (LinearMap.mul' ℂ H (LinearMap.lTensor H (HopfAlgebra.antipode ℂ) W)) := by
    intro W
    induction W using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [lmul_u, mul_assoc]
    | add w₁ w₂ hw₁ hw₂ => simp [map_add, hw₁, hw₂]
  have hstep4 : ∀ Z : H ⊗[ℂ] H,
      LinearMap.rTensor H (LinearMap.mul' ℂ H)
        (LinearMap.rTensor H (LinearMap.lTensor H (HopfAlgebra.antipode ℂ))
          (LinearMap.rTensor H (LinearMap.rTensor H lmul_u)
            (LinearMap.rTensor H (Coalgebra.comul (R := ℂ) (A := H)) Z))) =
      u ⊗ₜ[ℂ] counitL Z := by
    intro Z
    induction Z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      simp only [LinearMap.rTensor_tmul, hstep3, counitL_tmul]
      have hant := LinearMap.congr_fun (HopfAlgebra.mul_antipode_lTensor_comul (R := ℂ) (A := H)) x
      simp only [LinearMap.comp_apply, Algebra.linearMap_apply] at hant
      rw [hant]
      simp [lmul_u, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    | add z₁ z₂ hz₁ hz₂ => simp [map_add, TensorProduct.tmul_add, hz₁, hz₂]
  change LinearMap.rTensor H (LinearMap.mul' ℂ H)
    (LinearMap.rTensor H (LinearMap.lTensor H (HopfAlgebra.antipode ℂ))
      ((TensorProduct.assoc ℂ H H H).symm
        (LinearMap.lTensor H (Coalgebra.comul (R := ℂ) (A := H))
          (LinearMap.rTensor H lmul_u (Coalgebra.comul (R := ℂ) b))))) = u ⊗ₜ[ℂ] b
  rw [hstep1, hcoassoc, hstep2, hstep4, counitL_comul]

end HopfTensorHelpers

-- =============================================================================
-- Section 6: 2-Cocycle P & Pinv Setup
-- =============================================================================
section CocycleSetup

variable {H : Type} [Ring H] [HopfAlgebra ℂ H]

private lemma s2_inv (s : H →ₛₗ[starRingEnd ℂ] H) (hs_inv : ∀ a, s (s a) = a) (X : H ⊗[ℂ] H) :
    TensorProduct.map s s (TensorProduct.map s s X) = X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [hs_inv]
  | add x y hx hy => simp [map_add, hx, hy]

private lemma s2_one (s : H →ₛₗ[starRingEnd ℂ] H) (hs_one : s 1 = 1) :
    TensorProduct.map s s (1 : H ⊗[ℂ] H) = 1 := by
  change TensorProduct.map s s (1 ⊗ₜ[ℂ] 1) = 1 ⊗ₜ[ℂ] 1
  simp [hs_one]

private lemma s2_mul (s : H →ₛₗ[starRingEnd ℂ] H) (hs_mul : ∀ a b, s (a * b) = s b * s a)
    (X Y : H ⊗[ℂ] H) :
    TensorProduct.map s s (X * Y) = TensorProduct.map s s Y * TensorProduct.map s s X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul c d => simp [Algebra.TensorProduct.tmul_mul_tmul, hs_mul]
    | add y₁ y₂ hy₁ hy₂ => simp [mul_add, add_mul, map_add, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ => simp [add_mul, mul_add, map_add, hx₁, hx₂]

private lemma sL_mul (s : H →ₛₗ[starRingEnd ℂ] H) (hs_mul : ∀ a b, s (a * b) = s b * s a)
    (X Y : H ⊗[ℂ] (H ⊗[ℂ] H)) :
    TensorProduct.map s (TensorProduct.map s s) (X * Y) =
      TensorProduct.map s (TensorProduct.map s s) Y *
      TensorProduct.map s (TensorProduct.map s s) X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul c d => simp [Algebra.TensorProduct.tmul_mul_tmul, hs_mul, s2_mul s hs_mul]
    | add y₁ y₂ hy₁ hy₂ => simp [mul_add, add_mul, map_add, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ => simp [add_mul, mul_add, map_add, hx₁, hx₂]

private lemma sR_mul (s : H →ₛₗ[starRingEnd ℂ] H) (hs_mul : ∀ a b, s (a * b) = s b * s a)
    (X Y : (H ⊗[ℂ] H) ⊗[ℂ] H) :
    TensorProduct.map (TensorProduct.map s s) s (X * Y) =
      TensorProduct.map (TensorProduct.map s s) s Y *
      TensorProduct.map (TensorProduct.map s s) s X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul c d => simp [Algebra.TensorProduct.tmul_mul_tmul, hs_mul, s2_mul s hs_mul]
    | add y₁ y₂ hy₁ hy₂ => simp [mul_add, add_mul, map_add, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ => simp [add_mul, mul_add, map_add, hx₁, hx₂]

private lemma counit_star_of_inter
    (s : H →ₛₗ[starRingEnd ℂ] H) (T T' : H ⊗[ℂ] H)
    (hs_mul : ∀ a b, s (a * b) = s b * s a) (hs_inv : ∀ a, s (s a) = a) (hs_one : s 1 = 1)
    (hTT' : T * T' = 1)
    (hT_l : LinearMap.lTensor H (Coalgebra.counit (R := ℂ) (A := H)) T = 1 ⊗ₜ[ℂ] 1)
    (h_inter : ∀ a : H, TensorProduct.map s s (T * Coalgebra.comul (R := ℂ) a * T') =
      T * Coalgebra.comul (R := ℂ) (s a) * T') :
    ∀ a : H, Coalgebra.counit (R := ℂ) (s a) = star (Coalgebra.counit (R := ℂ) a) := by
  have hcounit_mul : ∀ a b : H, Coalgebra.counit (R := ℂ) (a * b) =
      Coalgebra.counit (R := ℂ) a * Coalgebra.counit (R := ℂ) b := fun a b =>
    map_mul (Bialgebra.counitAlgHom ℂ H) a b
  have hcounit_one : Coalgebra.counit (R := ℂ) (1 : H) = 1 :=
    map_one (Bialgebra.counitAlgHom ℂ H)
  have hcounitR_T : counitR T = 1 := by
    change TensorProduct.rid ℂ H (LinearMap.lTensor H (Coalgebra.counit (R := ℂ)) T) = 1
    rw [hT_l]; simp
  have hcounitR_T' : counitR T' = 1 := by
    have h := congrArg counitR hTT'
    rw [counitR_mul, hcounitR_T, one_mul, counitR_one] at h
    exact h
  let ε' : H →ₗ[ℂ] ℂ :=
    { toFun := fun a => starRingEnd ℂ (Coalgebra.counit (R := ℂ) (s a))
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp [LinearMap.map_smulₛₗ] }
  have hε'_mul : ∀ a b : H, ε' (a * b) = ε' a * ε' b := fun a b => by
    simp only [ε', LinearMap.coe_mk, AddHom.coe_mk, hs_mul, hcounit_mul, map_mul, mul_comm]
  have hε'_one : ε' 1 = 1 := by simp [ε', hs_one, hcounit_one]
  let f' : H ⊗[ℂ] H →ₗ[ℂ] H := (TensorProduct.rid ℂ H).toLinearMap.comp (LinearMap.lTensor H ε')
  have hf'_tmul : ∀ a b : H, f' (a ⊗ₜ[ℂ] b) = ε' b • a := fun a b => by simp [f']
  have hf'_mul : ∀ X Y : H ⊗[ℂ] H, f' (X * Y) = f' X * f' Y := by
    intro X Y
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      induction Y using TensorProduct.induction_on with
      | zero => simp
      | tmul c d =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, hf'_tmul, hε'_mul,
          smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]
      | add y₁ y₂ hy₁ hy₂ => simp [mul_add, map_add, hy₁, hy₂]
    | add x₁ x₂ hx₁ hx₂ => simp [add_mul, map_add, hx₁, hx₂]
  have hf'_one : f' 1 = 1 := by
    change f' (1 ⊗ₜ[ℂ] 1) = 1
    simp [hf'_tmul, hε'_one]
  have hcounitR_s2 : ∀ X : H ⊗[ℂ] H, counitR (TensorProduct.map s s X) = s (f' X) := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [TensorProduct.map_tmul, counitR_tmul, hf'_tmul, LinearMap.map_smulₛₗ]
      simp [ε']
    | add x y hx hy => simp [map_add, hx, hy]
  have h_f'_eq : ∀ a : H, f' (T * Coalgebra.comul (R := ℂ) a * T') = a := by
    intro a
    have h1 := congrArg counitR (h_inter a)
    rw [hcounitR_s2, counitR_mul, counitR_mul, hcounitR_T, hcounitR_T', counitR_comul,
      one_mul, mul_one] at h1
    have h2 := congrArg s h1
    simpa [hs_inv] using h2
  have hε_f' : ∀ X : H ⊗[ℂ] H, Coalgebra.counit (R := ℂ) (f' X) = ε' (counitL X) := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [hf'_tmul, counitL_tmul, map_smul, smul_eq_mul, mul_comm]
    | add x y hx hy => simp [map_add, hx, hy]
  intro a
  have h1 := congrArg (Coalgebra.counit (R := ℂ) (A := H)) (h_f'_eq a)
  rw [hf'_mul, hf'_mul, hcounit_mul, hcounit_mul] at h1
  have hinv : Coalgebra.counit (R := ℂ) (f' T) * Coalgebra.counit (R := ℂ) (f' T') = 1 := by
    rw [← hcounit_mul, ← hf'_mul, hTT', hf'_one, hcounit_one]
  have h2 : Coalgebra.counit (R := ℂ) (f' (Coalgebra.comul (R := ℂ) a)) =
      Coalgebra.counit (R := ℂ) a := by
    calc Coalgebra.counit (R := ℂ) (f' (Coalgebra.comul (R := ℂ) a))
        = (Coalgebra.counit (R := ℂ) (f' T) * Coalgebra.counit (R := ℂ) (f' T')) *
            Coalgebra.counit (R := ℂ) (f' (Coalgebra.comul (R := ℂ) a)) := by rw [hinv, one_mul]
      _ = Coalgebra.counit (R := ℂ) (f' T) *
            Coalgebra.counit (R := ℂ) (f' (Coalgebra.comul (R := ℂ) a)) *
            Coalgebra.counit (R := ℂ) (f' T') := by ring
      _ = Coalgebra.counit (R := ℂ) a := h1
  rw [hε_f', counitL_comul] at h2
  have h3 := congrArg (starRingEnd ℂ) h2
  simpa [ε'] using h3

private lemma cocycle_Pinv_of_assoc
    (s : H →ₛₗ[starRingEnd ℂ] H) (T T' : H ⊗[ℂ] H)
    (hs_mul : ∀ a b, s (a * b) = s b * s a) (hs_one : s 1 = 1)
    (hP_Pinv : (TensorProduct.map s s T * T) * (T' * TensorProduct.map s s T') = 1)
    (hPinv_P : (T' * TensorProduct.map s s T') * (TensorProduct.map s s T * T) = 1)
    (hP_inter : ∀ a : H, (TensorProduct.map s s T * T) * Coalgebra.comul (R := ℂ) (s a) =
      TensorProduct.map s s (Coalgebra.comul (R := ℂ) a) * (TensorProduct.map s s T * T))
    (h_assoc :
      TensorProduct.map s (TensorProduct.map s s)
          (((1 : H) ⊗ₜ[ℂ] T) * LinearMap.lTensor H (Coalgebra.comul (R := ℂ) (A := H)) T) *
        (((1 : H) ⊗ₜ[ℂ] T) * LinearMap.lTensor H (Coalgebra.comul (R := ℂ) (A := H)) T) =
      TensorProduct.assoc ℂ H H H
        (TensorProduct.map (TensorProduct.map s s) s
          ((T ⊗ₜ[ℂ] (1 : H)) * LinearMap.rTensor H (Coalgebra.comul (R := ℂ) (A := H)) T) *
        ((T ⊗ₜ[ℂ] (1 : H)) * LinearMap.rTensor H (Coalgebra.comul (R := ℂ) (A := H)) T))) :
    LinearMap.lTensor H (Coalgebra.comul (R := ℂ) (A := H)) (T' * TensorProduct.map s s T') *
        ((1 : H) ⊗ₜ[ℂ] (T' * TensorProduct.map s s T')) =
      TensorProduct.assoc ℂ H H H
        (LinearMap.rTensor H (Coalgebra.comul (R := ℂ) (A := H)) (T' * TensorProduct.map s s T') *
          ((T' * TensorProduct.map s s T') ⊗ₜ[ℂ] (1 : H))) := by
  let s2 := TensorProduct.map s s
  let sL := TensorProduct.map s s2
  let sR := TensorProduct.map s2 s
  let P : H ⊗[ℂ] H := s2 T * T
  let Pinv : H ⊗[ℂ] H := T' * s2 T'
  have hL_comm : ∀ X : H ⊗[ℂ] H,
      sL (LinearMap.lTensor H (Coalgebra.comul (R := ℂ) (A := H)) X) * ((1 : H) ⊗ₜ[ℂ] P) =
      ((1 : H) ⊗ₜ[ℂ] P) * LinearMap.lTensor H (Coalgebra.comul (R := ℂ) (A := H)) (s2 X) := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [sL, s2, LinearMap.lTensor_tmul, TensorProduct.map_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      dsimp only [P, s2]
      rw [hP_inter]
    | add x y hx hy => simp [map_add, add_mul, mul_add, hx, hy]
  have hR_comm : ∀ X : H ⊗[ℂ] H,
      sR (LinearMap.rTensor H (Coalgebra.comul (R := ℂ) (A := H)) X) * (P ⊗ₜ[ℂ] (1 : H)) =
      (P ⊗ₜ[ℂ] (1 : H)) * LinearMap.rTensor H (Coalgebra.comul (R := ℂ) (A := H)) (s2 X) := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [sR, s2, LinearMap.rTensor_tmul, TensorProduct.map_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      dsimp only [P, s2]
      rw [hP_inter]
    | add x y hx hy => simp [map_add, add_mul, mul_add, hx, hy]
  have hLHS :
      sL (((1 : H) ⊗ₜ[ℂ] T) * LinearMap.lTensor H (Coalgebra.comul (R := ℂ) (A := H)) T) *
        (((1 : H) ⊗ₜ[ℂ] T) * LinearMap.lTensor H (Coalgebra.comul (R := ℂ) (A := H)) T) =
      ((1 : H) ⊗ₜ[ℂ] P) * LinearMap.lTensor H (Coalgebra.comul (R := ℂ) (A := H)) P := by
    rw [sL_mul s hs_mul]
    have h1T : sL ((1 : H) ⊗ₜ[ℂ] T) * ((1 : H) ⊗ₜ[ℂ] T) = (1 : H) ⊗ₜ[ℂ] P := by
      simp [sL, hs_one, P]
    calc sL (LinearMap.lTensor H (Coalgebra.comul (R := ℂ)) T) * sL ((1 : H) ⊗ₜ[ℂ] T) *
            (((1 : H) ⊗ₜ[ℂ] T) * LinearMap.lTensor H (Coalgebra.comul (R := ℂ)) T)
        = sL (LinearMap.lTensor H (Coalgebra.comul (R := ℂ)) T) *
            (sL ((1 : H) ⊗ₜ[ℂ] T) * ((1 : H) ⊗ₜ[ℂ] T)) *
            LinearMap.lTensor H (Coalgebra.comul (R := ℂ)) T := by simp [mul_assoc]
      _ = (sL (LinearMap.lTensor H (Coalgebra.comul (R := ℂ)) T) * ((1 : H) ⊗ₜ[ℂ] P)) *
            LinearMap.lTensor H (Coalgebra.comul (R := ℂ)) T := by rw [h1T]
      _ = ((1 : H) ⊗ₜ[ℂ] P) *
            (LinearMap.lTensor H (Coalgebra.comul (R := ℂ)) (s2 T) *
              LinearMap.lTensor H (Coalgebra.comul (R := ℂ)) T) := by rw [hL_comm, mul_assoc]
      _ = ((1 : H) ⊗ₜ[ℂ] P) * LinearMap.lTensor H (Coalgebra.comul (R := ℂ)) P := by
        rw [← lTensor_comul_mul]
  have hRHS :
      sR ((T ⊗ₜ[ℂ] (1 : H)) * LinearMap.rTensor H (Coalgebra.comul (R := ℂ) (A := H)) T) *
        ((T ⊗ₜ[ℂ] (1 : H)) * LinearMap.rTensor H (Coalgebra.comul (R := ℂ) (A := H)) T) =
      (P ⊗ₜ[ℂ] (1 : H)) * LinearMap.rTensor H (Coalgebra.comul (R := ℂ) (A := H)) P := by
    rw [sR_mul s hs_mul]
    have hT1 : sR (T ⊗ₜ[ℂ] (1 : H)) * (T ⊗ₜ[ℂ] (1 : H)) = P ⊗ₜ[ℂ] (1 : H) := by
      simp [sR, hs_one, P]
    calc sR (LinearMap.rTensor H (Coalgebra.comul (R := ℂ)) T) * sR (T ⊗ₜ[ℂ] (1 : H)) *
            ((T ⊗ₜ[ℂ] (1 : H)) * LinearMap.rTensor H (Coalgebra.comul (R := ℂ)) T)
        = sR (LinearMap.rTensor H (Coalgebra.comul (R := ℂ)) T) *
            (sR (T ⊗ₜ[ℂ] (1 : H)) * (T ⊗ₜ[ℂ] (1 : H))) *
            LinearMap.rTensor H (Coalgebra.comul (R := ℂ)) T := by simp [mul_assoc]
      _ = (sR (LinearMap.rTensor H (Coalgebra.comul (R := ℂ)) T) * (P ⊗ₜ[ℂ] (1 : H))) *
            LinearMap.rTensor H (Coalgebra.comul (R := ℂ)) T := by rw [hT1]
      _ = (P ⊗ₜ[ℂ] (1 : H)) *
            (LinearMap.rTensor H (Coalgebra.comul (R := ℂ)) (s2 T) *
              LinearMap.rTensor H (Coalgebra.comul (R := ℂ)) T) := by rw [hR_comm, mul_assoc]
      _ = (P ⊗ₜ[ℂ] (1 : H)) * LinearMap.rTensor H (Coalgebra.comul (R := ℂ)) P := by
        rw [← rTensor_comul_mul]
  have hcocycle_P :
      ((1 : H) ⊗ₜ[ℂ] P) * LinearMap.lTensor H (Coalgebra.comul (R := ℂ) (A := H)) P =
      TensorProduct.assoc ℂ H H H
        ((P ⊗ₜ[ℂ] (1 : H)) * LinearMap.rTensor H (Coalgebra.comul (R := ℂ) (A := H)) P) := by
    rw [← hLHS, ← hRHS]
    exact h_assoc
  let fL := ((1 : H) ⊗ₜ[ℂ] P) * LinearMap.lTensor H (Coalgebra.comul (R := ℂ) (A := H)) P
  let gL := LinearMap.lTensor H (Coalgebra.comul (R := ℂ) (A := H)) Pinv * ((1 : H) ⊗ₜ[ℂ] Pinv)
  let gR := TensorProduct.assoc ℂ H H H
    (LinearMap.rTensor H (Coalgebra.comul (R := ℂ) (A := H)) Pinv * (Pinv ⊗ₜ[ℂ] (1 : H)))
  have hgL_fL : gL * fL = 1 := by
    calc gL * fL
        = (LinearMap.lTensor H (Coalgebra.comul (R := ℂ)) Pinv * ((1 : H) ⊗ₜ[ℂ] Pinv)) *
            (((1 : H) ⊗ₜ[ℂ] P) * LinearMap.lTensor H (Coalgebra.comul (R := ℂ)) P) := rfl
      _ = LinearMap.lTensor H (Coalgebra.comul (R := ℂ)) Pinv *
            (((1 : H) ⊗ₜ[ℂ] Pinv) * ((1 : H) ⊗ₜ[ℂ] P)) *
            LinearMap.lTensor H (Coalgebra.comul (R := ℂ)) P := by simp only [mul_assoc]
      _ = LinearMap.lTensor H (Coalgebra.comul (R := ℂ)) Pinv *
            LinearMap.lTensor H (Coalgebra.comul (R := ℂ)) P := by
          have : ((1 : H) ⊗ₜ[ℂ] Pinv) * ((1 : H) ⊗ₜ[ℂ] P) = (1 : H ⊗[ℂ] (H ⊗[ℂ] H)) := by
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hPinv_P]; rfl
          rw [this, mul_one]
      _ = 1 := by rw [← lTensor_comul_mul, hPinv_P, lTensor_comul_one]
  have hfL_gR : fL * gR = 1 := by
    rw [show fL = TensorProduct.assoc ℂ H H H
        ((P ⊗ₜ[ℂ] (1 : H)) * LinearMap.rTensor H (Coalgebra.comul (R := ℂ)) P) from hcocycle_P]
    rw [← assoc_mul]
    have hinner : ((P ⊗ₜ[ℂ] (1 : H)) * LinearMap.rTensor H (Coalgebra.comul (R := ℂ)) P) *
        (LinearMap.rTensor H (Coalgebra.comul (R := ℂ)) Pinv * (Pinv ⊗ₜ[ℂ] (1 : H))) = 1 := by
      calc _ = (P ⊗ₜ[ℂ] (1 : H)) *
              (LinearMap.rTensor H (Coalgebra.comul (R := ℂ)) P *
                LinearMap.rTensor H (Coalgebra.comul (R := ℂ)) Pinv) *
              (Pinv ⊗ₜ[ℂ] (1 : H)) := by simp only [mul_assoc]
        _ = (P ⊗ₜ[ℂ] (1 : H)) * (Pinv ⊗ₜ[ℂ] (1 : H)) := by
            rw [← rTensor_comul_mul, hP_Pinv, rTensor_comul_one, mul_one]
        _ = 1 := by rw [Algebra.TensorProduct.tmul_mul_tmul, hP_Pinv, mul_one]; rfl
    rw [hinner, assoc_one]
  calc gL = gL * (fL * gR) := by rw [hfL_gR, mul_one]
    _ = (gL * fL) * gR := (mul_assoc gL fL gR).symm
    _ = gR := by rw [hgL_fL, one_mul]

end CocycleSetup

-- =============================================================================
-- Section 7: Final Assembly
-- =============================================================================
section MainProof

variable {H : Type} [Ring H] [HopfAlgebra ℂ H] [Module.Finite ℂ H]

private lemma solve_nontrivial [Nontrivial H]
    (s : H →ₛₗ[starRingEnd ℂ] H) (lam : H →ₗ[ℂ] ℂ) (T T' : H ⊗[ℂ] H)
    (hs_mul : ∀ a b : H, s (a * b) = s b * s a)
    (hlam_im : ∀ a : H, (lam (s a * a)).im = 0)
    (hlam_pos : ∀ a : H, a ≠ 0 → 0 < (lam (s a * a)).re)
    (hTT' : T * T' = 1) (hT'T : T' * T = 1)
    (_hT_r : LinearMap.rTensor H (Coalgebra.counit (R := ℂ) (A := H)) T = 1 ⊗ₜ[ℂ] 1)
    (hT_l : LinearMap.lTensor H (Coalgebra.counit (R := ℂ) (A := H)) T = 1 ⊗ₜ[ℂ] 1)
    (h_inter : ∀ a : H, TensorProduct.map s s (T * Coalgebra.comul (R := ℂ) a * T') =
      T * Coalgebra.comul (R := ℂ) (s a) * T')
    (h_assoc :
      TensorProduct.map s (TensorProduct.map s s)
          (((1 : H) ⊗ₜ[ℂ] T) * LinearMap.lTensor H (Coalgebra.comul (R := ℂ) (A := H)) T) *
        (((1 : H) ⊗ₜ[ℂ] T) * LinearMap.lTensor H (Coalgebra.comul (R := ℂ) (A := H)) T) =
      TensorProduct.assoc ℂ H H H
        (TensorProduct.map (TensorProduct.map s s) s
          ((T ⊗ₜ[ℂ] (1 : H)) * LinearMap.rTensor H (Coalgebra.comul (R := ℂ) (A := H)) T) *
        ((T ⊗ₜ[ℂ] (1 : H)) * LinearMap.rTensor H (Coalgebra.comul (R := ℂ) (A := H)) T))) :
    ∃ (θ : H →ₛₗ[starRingEnd ℂ] H) (lam' : H →ₗ[ℂ] ℂ),
      (∀ a b : H, θ (a * b) = θ b * θ a) ∧
      (∀ a : H, Coalgebra.comul (R := ℂ) (θ a) =
        TensorProduct.map θ θ (Coalgebra.comul (R := ℂ) a)) ∧
      (∀ a : H, (lam' (θ a * a)).im = 0) ∧
      ∀ a : H, a ≠ 0 → (lam' (θ a * a)).re ≠ 0 := by
  -- Step A: faithful representation and tracial functional
  obtain ⟨hherm, hs_inv⟩ :=
    OMA.R_mo_324111_c2_R1.theta_invol lam s hs_mul hlam_im hlam_pos
  obtain ⟨n, φ, hφ_inj, hφ_star⟩ :=
    OMA.R_mo_324111_c2_R1.faithful lam s hs_mul hherm hlam_pos hs_inv
  have hs_one : s 1 = 1 := hφ_inj (by rw [hφ_star, map_one, Matrix.conjTranspose_one])
  have hn_pos : 0 < n := by
    by_contra h
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h
    subst hn0
    exact zero_ne_one (hφ_inj (Subsingleton.elim (φ 0) (φ 1)))

  -- Step B: cocycle P, Pinv and strictly positive operator Ψ
  let s2 : H ⊗[ℂ] H →ₛₗ[starRingEnd ℂ] H ⊗[ℂ] H := TensorProduct.map s s
  let P : H ⊗[ℂ] H := s2 T * T
  let Pinv : H ⊗[ℂ] H := T' * s2 T'
  have hP_Pinv : P * Pinv = 1 := by
    calc P * Pinv = s2 T * (T * T') * s2 T' := by simp [P, Pinv, mul_assoc]
      _ = s2 T * s2 T' := by rw [hTT', mul_one]
      _ = s2 (T' * T) := (s2_mul s hs_mul T' T).symm
      _ = 1 := by rw [hT'T, s2_one s hs_one]
  have hPinv_P : Pinv * P = 1 := by
    calc Pinv * P = T' * (s2 T' * s2 T) * T := by simp [P, Pinv, mul_assoc]
      _ = T' * s2 (T * T') * T := by rw [s2_mul s hs_mul]
      _ = T' * T := by rw [hTT', s2_one s hs_one, mul_one]
      _ = 1 := hT'T
  have hs2_Pinv : s2 Pinv = Pinv := by
    simp [Pinv, s2, s2_mul s hs_mul, s2_inv s hs_inv]
  have hcounit_star := counit_star_of_inter s T T' hs_mul hs_inv hs_one hTT' hT_l h_inter
  have hcounitR_T : counitR T = 1 := by
    change TensorProduct.rid ℂ H (LinearMap.lTensor H (Coalgebra.counit (R := ℂ)) T) = 1
    rw [hT_l]; simp
  have hcounitR_T' : counitR T' = 1 := by
    have h := congrArg counitR hTT'
    rw [counitR_mul, hcounitR_T, one_mul, counitR_one] at h
    exact h
  have hcounitR_s2 : ∀ X : H ⊗[ℂ] H, counitR (s2 X) = s (counitR X) := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [s2, TensorProduct.map_tmul, counitR_tmul, LinearMap.map_smulₛₗ, hcounit_star]
      rfl
    | add x y hx hy => simp [map_add, hx, hy]
  have hcounitR_Pinv : counitR Pinv = 1 := by
    simp [Pinv, counitR_mul, hcounitR_s2, hcounitR_T', hs_one]

  have hP_inter : ∀ a : H, P * Coalgebra.comul (R := ℂ) (s a) =
      s2 (Coalgebra.comul (R := ℂ) a) * P := by
    intro a
    have h1 := h_inter a
    rw [s2_mul s hs_mul, s2_mul s hs_mul] at h1
    calc P * Coalgebra.comul (R := ℂ) (s a)
        = s2 T * (T * Coalgebra.comul (R := ℂ) (s a) * (T' * T)) := by
          rw [hT'T, mul_one]; simp only [P, mul_assoc]
      _ = s2 T * (T * Coalgebra.comul (R := ℂ) (s a) * T') * T := by simp only [mul_assoc]
      _ = s2 T * (s2 T' * s2 (Coalgebra.comul (R := ℂ) a) * s2 T) * T := by
          rw [← h1]; simp only [s2, mul_assoc]
      _ = (s2 T * s2 T') * s2 (Coalgebra.comul (R := ℂ) a) * (s2 T * T) := by simp only [mul_assoc]
      _ = s2 (T' * T) * s2 (Coalgebra.comul (R := ℂ) a) * P := by rw [← s2_mul s hs_mul]
      _ = s2 (Coalgebra.comul (R := ℂ) a) * P := by rw [hT'T, s2_one s hs_one, one_mul]

  have hPinv_inter : ∀ a : H, Coalgebra.comul (R := ℂ) (s a) * Pinv =
      Pinv * s2 (Coalgebra.comul (R := ℂ) a) := by
    intro a
    calc Coalgebra.comul (R := ℂ) (s a) * Pinv
        = (Pinv * P) * Coalgebra.comul (R := ℂ) (s a) * Pinv := by rw [hPinv_P, one_mul]
      _ = Pinv * (P * Coalgebra.comul (R := ℂ) (s a)) * Pinv := by simp [mul_assoc]
      _ = Pinv * (s2 (Coalgebra.comul (R := ℂ) a) * P) * Pinv := by rw [hP_inter]
      _ = Pinv * s2 (Coalgebra.comul (R := ℂ) a) * (P * Pinv) := by simp [mul_assoc]
      _ = Pinv * s2 (Coalgebra.comul (R := ℂ) a) := by rw [hP_Pinv, mul_one]

  have hcocycle_Pinv :=
    cocycle_Pinv_of_assoc s T T' hs_mul hs_one hP_Pinv hPinv_P hP_inter h_assoc

  -- Define Ψ and its real restriction
  let τ := tauOf φ
  let Φ_R : H ⊗[ℂ] H →ₗ[ℂ] H := (TensorProduct.rid ℂ H).toLinearMap.comp (LinearMap.lTensor H τ)
  have hΦ_R_tmul : ∀ u v : H, Φ_R (u ⊗ₜ[ℂ] v) = τ v • u := fun u v => by simp [Φ_R]
  let Ψ : H →ₗ[ℂ] H := Φ_R.comp ((LinearMap.mulRight ℂ Pinv).comp (Coalgebra.comul (R := ℂ) (A := H)))
  have hΨ_apply : ∀ a : H, Ψ a = Φ_R (Coalgebra.comul (R := ℂ) a * Pinv) := fun _ => rfl

  have hΦ_R_s2 : ∀ X : H ⊗[ℂ] H, Φ_R (s2 X) = s (Φ_R X) := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      simp only [s2, TensorProduct.map_tmul, hΦ_R_tmul, LinearMap.map_smulₛₗ]
      change tauOf φ (s v) • s u = (starRingEnd ℂ) (tauOf φ v) • s u
      rw [tau_star s φ hφ_star]
      rfl
    | add x y hx hy => simp [map_add, hx, hy]

  have hΨ_star : ∀ a : H, Ψ (s a) = s (Ψ a) := by
    intro a
    rw [hΨ_apply, hΨ_apply, ← hΦ_R_s2, s2_mul s hs_mul, hs2_Pinv, hPinv_inter]

  let Ψ_R : saSubmodule s →ₗ[ℝ] saSubmodule s :=
    { toFun := fun a => ⟨Ψ a.1, by change s (Ψ a.1) = Ψ a.1; rw [← hΨ_star, a.2]⟩
      map_add' := fun a b => Subtype.ext (map_add Ψ a.1 b.1)
      map_smul' := fun r a => Subtype.ext (by
        change Ψ ((r : ℂ) • a.1) = (r : ℂ) • Ψ a.1
        exact map_smul Ψ (r : ℂ) a.1) }

  have hcomul_mul : ∀ a b : H, Coalgebra.comul (R := ℂ) (a * b) =
      Coalgebra.comul (R := ℂ) a * Coalgebra.comul (R := ℂ) b := fun a b =>
    map_mul (Bialgebra.comulAlgHom ℂ H) a b
  have hcomul_one : Coalgebra.comul (R := ℂ) (1 : H) = 1 :=
    map_one (Bialgebra.comulAlgHom ℂ H)

  -- Strict positivity of the real operator
  have hΨ_strict_pos : ∀ a ∈ posCone s φ, a ≠ 0 → Ψ_R a ∈ posConeInt s φ := by
    intro a ha ha_ne x hx
    obtain ⟨b, hb⟩ := posCone_sqrt s hs_mul hs_one φ hφ_inj hφ_star a ha
    have hb_ne : b.1 ≠ 0 := by
      intro h0
      apply ha_ne
      apply Subtype.ext
      change a.1 = 0
      rw [← hb, h0, zero_mul]
    let W : H ⊗[ℂ] H := (s x ⊗ₜ[ℂ] (1 : H)) * Coalgebra.comul (R := ℂ) b.1 * T'
    have hW_ne : W ≠ 0 := by
      intro h0
      have h1 : (s x ⊗ₜ[ℂ] (1 : H)) * Coalgebra.comul (R := ℂ) b.1 = 0 := by
        calc (s x ⊗ₜ[ℂ] (1 : H)) * Coalgebra.comul (R := ℂ) b.1
            = W * T := by simp [W, mul_assoc, hT'T]
          _ = 0 := by rw [h0, zero_mul]
      have h2 : s x ⊗ₜ[ℂ] b.1 = 0 := by
        rw [← hopfGaloisInv_apply (s x) b.1, h1, map_zero]
      have hsx_ne : s x ≠ 0 := fun h => hx (by rw [← hs_inv x, h, map_zero])
      exact tmul_ne_zero_of_ne_zero φ hφ_inj hsx_ne hb_ne h2
    have hW_prod : W * s2 W =
        (s x ⊗ₜ[ℂ] (1 : H)) * (Coalgebra.comul (R := ℂ) a.1 * Pinv) * (x ⊗ₜ[ℂ] (1 : H)) := by
      have hcore : (Coalgebra.comul (R := ℂ) b.1 * T') * s2 (Coalgebra.comul (R := ℂ) b.1 * T') =
          Coalgebra.comul (R := ℂ) a.1 * Pinv := by
        rw [s2_mul s hs_mul]
        calc (Coalgebra.comul (R := ℂ) b.1 * T') * (s2 T' * s2 (Coalgebra.comul (R := ℂ) b.1))
            = Coalgebra.comul (R := ℂ) b.1 * (Pinv * s2 (Coalgebra.comul (R := ℂ) b.1)) := by
              simp [Pinv, mul_assoc]
          _ = Coalgebra.comul (R := ℂ) b.1 * (Coalgebra.comul (R := ℂ) (s b.1) * Pinv) := by
              rw [hPinv_inter]
          _ = (Coalgebra.comul (R := ℂ) b.1 * Coalgebra.comul (R := ℂ) b.1) * Pinv := by
              rw [b.2, mul_assoc]
          _ = Coalgebra.comul (R := ℂ) a.1 * Pinv := by rw [← hcomul_mul, hb]
      have hs2_sx : s2 (s x ⊗ₜ[ℂ] (1 : H)) = x ⊗ₜ[ℂ] (1 : H) := by
        simp [s2, hs_inv, hs_one]
      have hs2_mul' : ∀ X Y : H ⊗[ℂ] H, s2 (X * Y) = s2 Y * s2 X := s2_mul s hs_mul
      calc W * s2 W
          = ((s x ⊗ₜ[ℂ] (1 : H)) * (Coalgebra.comul (R := ℂ) b.1 * T')) *
              s2 ((s x ⊗ₜ[ℂ] (1 : H)) * (Coalgebra.comul (R := ℂ) b.1 * T')) := by
            simp only [W, mul_assoc]
        _ = ((s x ⊗ₜ[ℂ] (1 : H)) * (Coalgebra.comul (R := ℂ) b.1 * T')) *
              (s2 (Coalgebra.comul (R := ℂ) b.1 * T') * s2 (s x ⊗ₜ[ℂ] (1 : H))) := by
            rw [hs2_mul']
        _ = (s x ⊗ₜ[ℂ] (1 : H)) *
              ((Coalgebra.comul (R := ℂ) b.1 * T') * s2 (Coalgebra.comul (R := ℂ) b.1 * T')) *
              (x ⊗ₜ[ℂ] (1 : H)) := by rw [hs2_sx]; simp only [mul_assoc]
        _ = (s x ⊗ₜ[ℂ] (1 : H)) * (Coalgebra.comul (R := ℂ) a.1 * Pinv) * (x ⊗ₜ[ℂ] (1 : H)) := by
            rw [hcore]
    have hΦ_sand : ∀ Z : H ⊗[ℂ] H,
        Φ_R ((s x ⊗ₜ[ℂ] (1 : H)) * Z * (x ⊗ₜ[ℂ] (1 : H))) = s x * Φ_R Z * x := by
      intro Z
      induction Z using TensorProduct.induction_on with
      | zero => simp
      | tmul u v =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, hΦ_R_tmul,
          mul_smul_comm, smul_mul_assoc]
      | add z₁ z₂ hz₁ hz₂ => simp [mul_add, add_mul, map_add, hz₁, hz₂]
    have htrace_eq : τ (s x * (Ψ_R a).1 * x) = (kronMap φ W * (kronMap φ W).conjTranspose).trace := by
      rw [← kronMap_star s φ hφ_star, ← kronMap_mul, kronMap_trace, hW_prod]
      change τ (s x * (Ψ_R a).1 * x) = τ (Φ_R ((s x ⊗ₜ[ℂ] (1 : H)) * (Coalgebra.comul (R := ℂ) a.1 * Pinv) * (x ⊗ₜ[ℂ] (1 : H))))
      rw [hΦ_sand]
      rfl
    change 0 < (τ (s x * (Ψ_R a).1 * x)).re
    rw [htrace_eq]
    exact trace_mul_conjTranspose_re_pos (kronMap φ W)
      (fun h => hW_ne (kronMap_inj φ hφ_inj (by simpa using h)))

  -- Step C: Krein-Rutman & 1-dimensionality over ℂ
  obtain ⟨r, y, _hr_pos, hy_pos, hΨy_eq, heig_dim_R⟩ :=
    krein_rutman_1d hn_pos s hs_mul hs_one φ hφ_inj hφ_star Ψ_R hΨ_strict_pos

  have hy_ne : y.1 ≠ 0 := by
    intro h0
    have h1 := hy_pos 1 one_ne_zero
    rw [h0, mul_zero, zero_mul, map_zero, Complex.zero_re] at h1
    exact lt_irrefl 0 h1

  have heig_dim_C : ∀ z : H, Ψ z = (r : ℂ) • z → ∃ c : ℂ, z = c • y.1 := by
    intro z hz
    have hsz : Ψ (s z) = (r : ℂ) • s z := by
      rw [hΨ_star, hz, LinearMap.map_smulₛₗ, Complex.conj_ofReal]
    let z1_val : H := ((2 : ℂ)⁻¹) • (z + s z)
    let z2_val : H := ((2 * Complex.I)⁻¹) • (z - s z)
    have hz1_sa : s z1_val = z1_val := by
      simp only [z1_val, LinearMap.map_smulₛₗ, map_add, hs_inv, map_inv₀, map_ofNat]
      rw [add_comm]
    have hz2_sa : s z2_val = z2_val := by
      simp only [z2_val, LinearMap.map_smulₛₗ, map_sub, hs_inv, map_inv₀, map_mul, map_ofNat,
        Complex.conj_I]
      rw [mul_neg, inv_neg, neg_smul, ← smul_neg, neg_sub]
    let z1 : saSubmodule s := ⟨z1_val, hz1_sa⟩
    let z2 : saSubmodule s := ⟨z2_val, hz2_sa⟩
    have hΨz1 : Ψ_R z1 = r • z1 := Subtype.ext (by
      change Ψ z1_val = (r : ℂ) • z1_val
      simp only [z1_val, map_smul, map_add, hz, hsz, smul_add]
      rw [smul_comm ((2 : ℂ)⁻¹), smul_comm ((2 : ℂ)⁻¹)])
    have hΨz2 : Ψ_R z2 = r • z2 := Subtype.ext (by
      change Ψ z2_val = (r : ℂ) • z2_val
      simp only [z2_val, map_smul, map_sub, hz, hsz, smul_sub]
      rw [smul_comm ((2 * Complex.I)⁻¹), smul_comm ((2 * Complex.I)⁻¹)])
    obtain ⟨α1, hα1⟩ := heig_dim_R z1 hΨz1
    obtain ⟨α2, hα2⟩ := heig_dim_R z2 hΨz2
    have hdecomp : z = z1.1 + Complex.I • z2.1 := by
      change z = ((2 : ℂ)⁻¹) • (z + s z) + Complex.I • (((2 * Complex.I)⁻¹) • (z - s z))
      rw [smul_smul]
      have hI : Complex.I * (2 * Complex.I)⁻¹ = (2 : ℂ)⁻¹ := by
        have hI0 : Complex.I ≠ 0 := Complex.I_ne_zero
        field_simp
      rw [hI, ← smul_add]
      have hsum : (z + s z) + (z - s z) = (2 : ℂ) • z := by
        rw [two_smul]; abel
      rw [hsum, smul_smul]
      norm_num
    refine ⟨(α1 : ℂ) + Complex.I * (α2 : ℂ), ?_⟩
    rw [hdecomp, congrArg Subtype.val hα1, congrArg Subtype.val hα2]
    change (α1 : ℂ) • y.1 + Complex.I • ((α2 : ℂ) • y.1) = _
    rw [smul_smul, ← add_smul]

  -- Step D: Cocycle factorization and final star structure
  let Z : H ⊗[ℂ] H := Coalgebra.comul (R := ℂ) y.1 * Pinv

  have hZ_eig : LinearMap.lTensor H Ψ Z = (r : ℂ) • Z := by
    let E3 : H ⊗[ℂ] (H ⊗[ℂ] H) →ₗ[ℂ] H ⊗[ℂ] H := LinearMap.lTensor H Φ_R
    have hE3_LHS : ∀ W : H ⊗[ℂ] H,
        E3 (LinearMap.lTensor H (Coalgebra.comul (R := ℂ) (A := H)) W * ((1 : H) ⊗ₜ[ℂ] Pinv)) =
        LinearMap.lTensor H Ψ W := by
      intro W
      induction W using TensorProduct.induction_on with
      | zero => simp
      | tmul u v =>
        simp only [E3, LinearMap.lTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          hΨ_apply]
      | add w₁ w₂ hw₁ hw₂ => simp [map_add, add_mul, hw₁, hw₂]
    have hE3_RHS : ∀ W : H ⊗[ℂ] H,
        E3 (TensorProduct.assoc ℂ H H H
          (LinearMap.rTensor H (Coalgebra.comul (R := ℂ) (A := H)) W * (Pinv ⊗ₜ[ℂ] (1 : H)))) =
        Coalgebra.comul (R := ℂ) (Φ_R W) * Pinv := by
      intro W
      induction W using TensorProduct.induction_on with
      | zero => simp
      | tmul u v =>
        simp only [LinearMap.rTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, hΦ_R_tmul,
          map_smul, smul_mul_assoc]
        generalize Coalgebra.comul (R := ℂ) u * Pinv = X
        induction X using TensorProduct.induction_on with
        | zero => simp
        | tmul a b =>
          simp only [E3, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, hΦ_R_tmul,
            TensorProduct.tmul_smul]
        | add x₁ x₂ hx₁ hx₂ => simp [TensorProduct.add_tmul, map_add, smul_add, hx₁, hx₂]
      | add w₁ w₂ hw₁ hw₂ => simp [map_add, add_mul, hw₁, hw₂]
    have hcoassoc_y :
        LinearMap.lTensor H (Coalgebra.comul (R := ℂ) (A := H)) (Coalgebra.comul (R := ℂ) y.1) =
        TensorProduct.assoc ℂ H H H
          (LinearMap.rTensor H (Coalgebra.comul (R := ℂ) (A := H)) (Coalgebra.comul (R := ℂ) y.1)) :=
      (LinearMap.congr_fun (Coalgebra.coassoc (R := ℂ) (A := H)) y.1).symm
    have h3 : LinearMap.lTensor H (Coalgebra.comul (R := ℂ) (A := H)) Z * ((1 : H) ⊗ₜ[ℂ] Pinv) =
        TensorProduct.assoc ℂ H H H
          (LinearMap.rTensor H (Coalgebra.comul (R := ℂ) (A := H)) Z * (Pinv ⊗ₜ[ℂ] (1 : H))) := by
      simp only [Z, lTensor_comul_mul, rTensor_comul_mul, mul_assoc]
      rw [hcocycle_Pinv, hcoassoc_y, ← assoc_mul]
    have h4 := congrArg E3 h3
    rw [hE3_LHS, hE3_RHS] at h4
    have hΦZ : Φ_R Z = (r : ℂ) • y.1 := by
      change Ψ y.1 = (r : ℂ) • y.1
      exact congrArg Subtype.val hΨy_eq
    rw [hΦZ, map_smul, smul_mul_assoc] at h4
    exact h4

  have hZ_rank1 : ∃ z : H, Z = z ⊗ₜ[ℂ] y.1 := by
    let B := Module.finBasis ℂ H
    let proj : Fin (Module.finrank ℂ H) → H ⊗[ℂ] H →ₗ[ℂ] H := fun i =>
      (TensorProduct.lid ℂ H).toLinearMap.comp (LinearMap.rTensor H (B.coord i))
    have hdecomp : ∀ W : H ⊗[ℂ] H, W = ∑ i, B i ⊗ₜ[ℂ] proj i W := by
      intro W
      induction W using TensorProduct.induction_on with
      | zero => simp
      | tmul u v =>
        simp only [proj, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
          TensorProduct.lid_tmul]
        have h1 : ∑ i, B i ⊗ₜ[ℂ] ((B.coord i) u • v) = (∑ i, (B.coord i) u • B i) ⊗ₜ[ℂ] v := by
          simp only [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', TensorProduct.sum_tmul]
        rw [h1]
        congr 1
        exact (B.sum_repr u).symm
      | add w₁ w₂ hw₁ hw₂ =>
        simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
        rw [← hw₁, ← hw₂]
    have hproj_comm : ∀ (i : Fin (Module.finrank ℂ H)) (W : H ⊗[ℂ] H),
        Ψ (proj i W) = proj i (LinearMap.lTensor H Ψ W) := by
      intro i W
      induction W using TensorProduct.induction_on with
      | zero => simp
      | tmul u v => simp [proj]
      | add w₁ w₂ hw₁ hw₂ => simp [map_add, hw₁, hw₂]
    have hcoeff : ∀ i, ∃ c : ℂ, proj i Z = c • y.1 := fun i =>
      heig_dim_C (proj i Z) (by rw [hproj_comm, hZ_eig, map_smul])
    choose c hc using hcoeff
    refine ⟨∑ i, c i • B i, ?_⟩
    conv_lhs => rw [hdecomp Z]
    simp_rw [hc]
    simp only [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', TensorProduct.sum_tmul]

  obtain ⟨z, hz_eq⟩ := hZ_rank1
  have hεy_z : Coalgebra.counit (R := ℂ) y.1 • z = y.1 := by
    have h1 := congrArg counitR hz_eq
    rw [counitR_tmul] at h1
    rw [← h1]
    simp only [Z, counitR_mul, counitR_comul, hcounitR_Pinv, mul_one]

  have hεy_ne : Coalgebra.counit (R := ℂ) y.1 ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hεy_z
    exact hy_ne hεy_z.symm

  have hZ_final : Z = (Coalgebra.counit (R := ℂ) y.1)⁻¹ • (y.1 ⊗ₜ[ℂ] y.1) := by
    have hz_val : z = (Coalgebra.counit (R := ℂ) y.1)⁻¹ • y.1 := by
      calc z = (Coalgebra.counit (R := ℂ) y.1)⁻¹ • (Coalgebra.counit (R := ℂ) y.1 • z) :=
            (inv_smul_smul₀ hεy_ne z).symm
        _ = (Coalgebra.counit (R := ℂ) y.1)⁻¹ • y.1 := by rw [hεy_z]
    rw [hz_eq, hz_val, TensorProduct.smul_tmul']

  have hΔy : Coalgebra.comul (R := ℂ) y.1 =
      (Coalgebra.counit (R := ℂ) y.1)⁻¹ • ((y.1 ⊗ₜ[ℂ] y.1) * P) := by
    calc Coalgebra.comul (R := ℂ) y.1
        = Z * P := by simp [Z, mul_assoc, hPinv_P]
      _ = ((Coalgebra.counit (R := ℂ) y.1)⁻¹ • (y.1 ⊗ₜ[ℂ] y.1)) * P := by rw [hZ_final]
      _ = (Coalgebra.counit (R := ℂ) y.1)⁻¹ • ((y.1 ⊗ₜ[ℂ] y.1) * P) := by rw [smul_mul_assoc]

  obtain ⟨y_inv, w, hy_mul_inv, hinv_mul_y, hsw, hww⟩ :=
    posConeInt_inv_rsqrt s hs_mul hs_one φ hφ_inj hφ_star y hy_pos

  have hΔy_inv : Coalgebra.comul (R := ℂ) y_inv =
      (Coalgebra.counit (R := ℂ) y.1) • (Pinv * (y_inv ⊗ₜ[ℂ] y_inv)) := by
    let Q : H ⊗[ℂ] H := (Coalgebra.counit (R := ℂ) y.1) • (Pinv * (y_inv ⊗ₜ[ℂ] y_inv))
    have hΔy_Q : Coalgebra.comul (R := ℂ) y.1 * Q = 1 := by
      rw [hΔy]
      simp only [Q, smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hεy_ne, one_smul]
      calc ((y.1 ⊗ₜ[ℂ] y.1) * P) * (Pinv * (y_inv ⊗ₜ[ℂ] y_inv))
          = (y.1 ⊗ₜ[ℂ] y.1) * (P * Pinv) * (y_inv ⊗ₜ[ℂ] y_inv) := by simp only [mul_assoc]
        _ = (y.1 ⊗ₜ[ℂ] y.1) * (y_inv ⊗ₜ[ℂ] y_inv) := by rw [hP_Pinv, mul_one]
        _ = 1 := by rw [Algebra.TensorProduct.tmul_mul_tmul, hy_mul_inv]; rfl
    have hinv_Δ : Coalgebra.comul (R := ℂ) y_inv * Coalgebra.comul (R := ℂ) y.1 = 1 := by
      rw [← hcomul_mul, hinv_mul_y, hcomul_one]
    calc Coalgebra.comul (R := ℂ) y_inv
        = Coalgebra.comul (R := ℂ) y_inv * (Coalgebra.comul (R := ℂ) y.1 * Q) := by
          rw [hΔy_Q, mul_one]
      _ = (Coalgebra.comul (R := ℂ) y_inv * Coalgebra.comul (R := ℂ) y.1) * Q := by rw [mul_assoc]
      _ = Q := by rw [hinv_Δ, one_mul]

  let θ : H →ₛₗ[starRingEnd ℂ] H :=
    { toFun := fun a => y.1 * s a * y_inv
      map_add' := fun a b => by simp [map_add, mul_add, add_mul]
      map_smul' := fun c a => by simp [LinearMap.map_smulₛₗ] }

  let lam' : H →ₗ[ℂ] ℂ := τ.comp (LinearMap.mulLeft ℂ y_inv)

  have hform : ∀ a : H, lam' (θ a * a) = τ (s (w * a) * (w * a)) := by
    intro a
    change τ (y_inv * ((y.1 * s a * y_inv) * a)) = _
    rw [hs_mul, hsw]
    have h1 : y_inv * ((y.1 * s a * y_inv) * a) = (s a * w) * (w * a) := by
      calc y_inv * ((y.1 * s a * y_inv) * a)
          = (y_inv * y.1) * s a * (w * w) * a := by rw [hww]; simp [mul_assoc]
        _ = (s a * w) * (w * a) := by rw [hinv_mul_y, one_mul]; simp [mul_assoc]
    rw [h1]

  refine ⟨θ, lam', ?_, ?_, ?_, ?_⟩
  · intro a b
    change y.1 * s (a * b) * y_inv = (y.1 * s b * y_inv) * (y.1 * s a * y_inv)
    rw [hs_mul]
    calc y.1 * (s b * s a) * y_inv
        = y.1 * s b * (y_inv * y.1) * s a * y_inv := by rw [hinv_mul_y, mul_one]; simp [mul_assoc]
      _ = (y.1 * s b * y_inv) * (y.1 * s a * y_inv) := by simp [mul_assoc]
  · intro a
    have hmap_θ : ∀ X : H ⊗[ℂ] H,
        TensorProduct.map θ θ X = (y.1 ⊗ₜ[ℂ] y.1) * s2 X * (y_inv ⊗ₜ[ℂ] y_inv) := by
      intro X
      induction X using TensorProduct.induction_on with
      | zero => simp
      | tmul u v =>
        simp only [TensorProduct.map_tmul, s2, Algebra.TensorProduct.tmul_mul_tmul]
        rfl
      | add x₁ x₂ hx₁ hx₂ => simp [map_add, mul_add, add_mul, hx₁, hx₂]
    change Coalgebra.comul (R := ℂ) (y.1 * s a * y_inv) = _
    rw [hcomul_mul, hcomul_mul, hΔy, hΔy_inv, hmap_θ]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hεy_ne, one_smul]
    calc (y.1 ⊗ₜ[ℂ] y.1) * P * Coalgebra.comul (R := ℂ) (s a) * (Pinv * (y_inv ⊗ₜ[ℂ] y_inv))
        = (y.1 ⊗ₜ[ℂ] y.1) * ((P * Coalgebra.comul (R := ℂ) (s a)) * Pinv) * (y_inv ⊗ₜ[ℂ] y_inv) := by
          simp only [mul_assoc]
      _ = (y.1 ⊗ₜ[ℂ] y.1) * ((s2 (Coalgebra.comul (R := ℂ) a) * P) * Pinv) * (y_inv ⊗ₜ[ℂ] y_inv) := by
          rw [hP_inter]
      _ = (y.1 ⊗ₜ[ℂ] y.1) * (s2 (Coalgebra.comul (R := ℂ) a) * (P * Pinv)) * (y_inv ⊗ₜ[ℂ] y_inv) := by
          simp only [mul_assoc]
      _ = (y.1 ⊗ₜ[ℂ] y.1) * s2 (Coalgebra.comul (R := ℂ) a) * (y_inv ⊗ₜ[ℂ] y_inv) := by
          rw [hP_Pinv, mul_one]
  · intro a
    rw [hform]
    exact tau_im s φ hφ_star (w * a)
  · intro a ha
    have hwa_ne : w * a ≠ 0 := by
      intro h0
      apply ha
      calc a = (y.1 * y_inv) * a := by rw [hy_mul_inv, one_mul]
        _ = y.1 * (w * (w * a)) := by rw [← hww]; simp [mul_assoc]
        _ = 0 := by rw [h0, mul_zero, mul_zero]
    rw [hform]
    exact (tau_pos s φ hφ_inj hφ_star (w * a) hwa_ne).ne'

end MainProof

end OMA.R_mo_324111_c2_R1_H2

theorem OMA.solution : OMA.R_mo_324111_c2_R1.H2 := by
  intro H _ _ _ _ h
  by_cases hsub : Subsingleton H
  · refine ⟨0, 0, ?_, ?_, ?_, ?_⟩
    · intro a b; exact Subsingleton.elim _ _
    · intro a
      have ha : a = 0 := Subsingleton.elim a 0
      subst ha
      simp
    · intro a; simp
    · intro a ha; exact absurd (Subsingleton.elim a 0) ha
  · have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨s, lam, T, T', hs_mul, hlam_im, hlam_pos, hTT', hT'T, hT_r, hT_l, h_inter, h_assoc⟩ := h
    exact OMA.R_mo_324111_c2_R1_H2.solve_nontrivial
      s lam T T' hs_mul hlam_im hlam_pos hTT' hT'T hT_r hT_l h_inter h_assoc
