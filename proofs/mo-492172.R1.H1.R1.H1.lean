import OMAReductions.R_mo_492172_R1_H1_R1

-- Step mo-492172.R1.H1.R1.H1: hypothesis H1 of reduction mo-492172.R1.H1.R1
-- Credit: @csjune

namespace FourierBallConvex

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

/-! ## Definitions (hoisted before all lemmas for Elab.async parallelism) -/

private noncomputable def sqrtSeq : ℕ → ℝ
  | 0 => 0
  | n + 1 => (1 + sqrtSeq n ^ 2) / 2

private noncomputable def opSqrtAux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (X : E →L[ℂ] E) : ℕ → (E →L[ℂ] E)
  | 0 => 0
  | n + 1 => (1 / 2 : ℂ) • (X + opSqrtAux X n * opSqrtAux X n)

private def H4 (E : Type*) := PiLp 2 (fun _ : Fin 4 => E)

private noncomputable instance instH4Normed {E : Type*} [NormedAddCommGroup E] :
    NormedAddCommGroup (H4 E) :=
  inferInstanceAs (NormedAddCommGroup (PiLp 2 (fun _ : Fin 4 => E)))

private noncomputable instance instH4Inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    InnerProductSpace ℂ (H4 E) :=
  inferInstanceAs (InnerProductSpace ℂ (PiLp 2 (fun _ : Fin 4 => E)))

private instance instH4Complete {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] :
    CompleteSpace (H4 E) :=
  inferInstanceAs (CompleteSpace (PiLp 2 (fun _ : Fin 4 => E)))

private noncomputable def toH4 {E : Type*} (f : Fin 4 → E) : H4 E :=
  WithLp.toLp 2 f

private noncomputable def ofH4 {E : Type*} (x : H4 E) : Fin 4 → E :=
  WithLp.ofLp (p := 2) (V := (i : Fin 4) → E) x

private noncomputable def diag4 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) : H4 E →L[ℂ] H4 E :=
  LinearMap.mkContinuous
    { toFun := fun x => toH4 (fun i : Fin 4 => T (ofH4 x i))
      map_add' := fun x y =>
        WithLp.ofLp_injective 2 (funext fun i => map_add T (ofH4 x i) (ofH4 y i))
      map_smul' := fun c x =>
        WithLp.ofLp_injective 2 (funext fun i => map_smul T c (ofH4 x i)) }
    ‖T‖ (fun x => by
      have hsq : ‖toH4 (fun i : Fin 4 => T (ofH4 x i))‖ ^ 2 ≤ (‖T‖ * ‖x‖) ^ 2 := by
        have h1 : ‖toH4 (fun i : Fin 4 => T (ofH4 x i))‖ ^ 2 = ∑ i : Fin 4, ‖T (ofH4 x i)‖ ^ 2 :=
          PiLp.norm_sq_eq_of_L2 (x := (toH4 (fun i : Fin 4 => T (ofH4 x i)) : PiLp 2 (fun _ : Fin 4 => E)))
        have h2 : ‖x‖ ^ 2 = ∑ i : Fin 4, ‖ofH4 x i‖ ^ 2 :=
          PiLp.norm_sq_eq_of_L2 (x := (x : PiLp 2 (fun _ : Fin 4 => E)))
        rw [h1, mul_pow, h2, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2
      by_contra hlt
      have hgt : ‖T‖ * ‖x‖ < ‖toH4 (fun i : Fin 4 => T (ofH4 x i))‖ := lt_of_not_ge hlt
      have hnn : 0 ≤ ‖T‖ * ‖x‖ := mul_nonneg (norm_nonneg T) (norm_nonneg x)
      nlinarith)

private noncomputable def commAlg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} (R : ι → (E →L[ℂ] E)) : Submodule ℂ (E →L[ℂ] E) where
  carrier := {T | ∀ i, T * R i = R i * T}
  zero_mem' _ := by simp
  add_mem' ha hb i := by rw [add_mul, mul_add, ha i, hb i]
  smul_mem' c _ ha i := by rw [smul_mul_assoc, mul_smul_comm, ha i]

private noncomputable def diag4Lin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    (E →L[ℂ] E) →ₗ[ℂ] (H4 E →L[ℂ] H4 E) where
  toFun := diag4
  map_add' _ _ := by ext1 x; exact WithLp.ofLp_injective 2 (funext fun _ => rfl)
  map_smul' _ _ := by ext1 x; exact WithLp.ofLp_injective 2 (funext fun _ => rfl)

private noncomputable def repOrbit {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ρ : (H →L[ℂ] H) →ₗ[ℂ] (E →L[ℂ] E))
    (M : Submodule ℂ (H →L[ℂ] H)) (Z : E) : Submodule ℂ E where
  carrier := {v | ∃ T ∈ M, ρ T Z = v}
  zero_mem' := ⟨0, M.zero_mem, by simp⟩
  add_mem' := by
    rintro _ _ ⟨T₁, h1, rfl⟩ ⟨T₂, h2, rfl⟩
    exact ⟨T₁ + T₂, M.add_mem h1 h2, by simp⟩
  smul_mem' := by
    rintro c _ ⟨T, hT, rfl⟩
    exact ⟨c • T, M.smul_mem c hT, by simp⟩

private noncomputable def withLpFst {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] : WithLp 2 (E × F) →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun p => (WithLp.ofLp p).1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun p => by
      rw [one_mul]
      have h : ‖p‖ ^ 2 = ‖(WithLp.ofLp p).1‖ ^ 2 + ‖(WithLp.ofLp p).2‖ ^ 2 :=
        WithLp.prod_norm_sq_eq_of_L2 p
      change ‖(WithLp.ofLp p).1‖ ≤ ‖p‖
      by_contra hlt
      have hgt : ‖p‖ < ‖(WithLp.ofLp p).1‖ := lt_of_not_ge hlt
      nlinarith [norm_nonneg p, sq_nonneg ‖(WithLp.ofLp p).2‖])

private noncomputable def withLpSnd {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] : WithLp 2 (E × F) →L[ℂ] F :=
  LinearMap.mkContinuous
    { toFun := fun p => (WithLp.ofLp p).2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun p => by
      rw [one_mul]
      have h : ‖p‖ ^ 2 = ‖(WithLp.ofLp p).1‖ ^ 2 + ‖(WithLp.ofLp p).2‖ ^ 2 :=
        WithLp.prod_norm_sq_eq_of_L2 p
      change ‖(WithLp.ofLp p).2‖ ≤ ‖p‖
      by_contra hlt
      have hgt : ‖p‖ < ‖(WithLp.ofLp p).2‖ := lt_of_not_ge hlt
      nlinarith [norm_nonneg p, sq_nonneg ‖(WithLp.ofLp p).1‖])

private noncomputable def diagProd {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (A : E →L[ℂ] E) (B : F →L[ℂ] F) :
    WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F) :=
  LinearMap.mkContinuous
    { toFun := fun p => WithLp.toLp 2 (A (WithLp.ofLp p).1, B (WithLp.ofLp p).2)
      map_add' := fun _ _ =>
        WithLp.ofLp_injective 2 (Prod.ext (map_add A _ _) (map_add B _ _))
      map_smul' := fun c _ =>
        WithLp.ofLp_injective 2 (Prod.ext (map_smul A c _) (map_smul B c _)) }
    (max ‖A‖ ‖B‖) (fun p => by
      set M := max ‖A‖ ‖B‖
      have hAM : ‖A‖ ≤ M := le_max_left _ _
      have hBM : ‖B‖ ≤ M := le_max_right _ _
      have hM : 0 ≤ M := le_trans (norm_nonneg A) hAM
      change ‖WithLp.toLp 2 (A (WithLp.ofLp p).1, B (WithLp.ofLp p).2)‖ ≤ M * ‖p‖
      have hsq : ‖WithLp.toLp 2 (A (WithLp.ofLp p).1, B (WithLp.ofLp p).2)‖ ^ 2 ≤ (M * ‖p‖) ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
        have h1 : ‖A (WithLp.ofLp p).1‖ ^ 2 ≤ M ^ 2 * ‖(WithLp.ofLp p).1‖ ^ 2 := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _)
            ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hAM (norm_nonneg _))) 2
        have h2 : ‖B (WithLp.ofLp p).2‖ ^ 2 ≤ M ^ 2 * ‖(WithLp.ofLp p).2‖ ^ 2 := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _)
            ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_right hBM (norm_nonneg _))) 2
        change ‖A (WithLp.ofLp p).1‖ ^ 2 + ‖B (WithLp.ofLp p).2‖ ^ 2 ≤
          M ^ 2 * (‖(WithLp.ofLp p).1‖ ^ 2 + ‖(WithLp.ofLp p).2‖ ^ 2)
        nlinarith
      by_contra hlt
      have hgt : M * ‖p‖ < ‖WithLp.toLp 2 (A (WithLp.ofLp p).1, B (WithLp.ofLp p).2)‖ :=
        lt_of_not_ge hlt
      have hnn : 0 ≤ M * ‖p‖ := mul_nonneg hM (norm_nonneg p)
      nlinarith)

private noncomputable def repGraph {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (M : Submodule ℂ (H →L[ℂ] H)) (σ : M →ₗ[ℂ] (K →L[ℂ] K)) (v₀ : H) (z₀ : K) :
    Submodule ℂ (WithLp 2 (H × K)) where
  carrier := {p | ∃ T : M, WithLp.toLp 2 (T.1 v₀, σ T z₀) = p}
  zero_mem' := ⟨0, WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))⟩
  add_mem' := by
    rintro _ _ ⟨T₁, rfl⟩ ⟨T₂, rfl⟩
    exact ⟨T₁ + T₂, WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))⟩
  smul_mem' := by
    rintro c _ ⟨T, rfl⟩
    exact ⟨c • T, WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))⟩

/-! ## Part 0: Tiny Complex Inner-Product & Adjoint Helpers -/

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := by
  by_contra hlt
  have hgt : b < a := lt_of_not_ge hlt
  nlinarith

private lemma withLpFst_norm_le {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] : ‖(withLpFst : WithLp 2 (E × F) →L[ℂ] E)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma withLpSnd_norm_le {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] : ‖(withLpSnd : WithLp 2 (E × F) →L[ℂ] F)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma norm_subtypeL_le_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S : Submodule ℂ E) : ‖S.subtypeL‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ => by rw [one_mul]; exact le_rfl

private lemma inner_self_re {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E) :
    (inner ℂ x x).re = ‖x‖ ^ 2 := by
  simpa [RCLike.re_eq_complex_re] using (inner_self_eq_norm_sq (𝕜 := ℂ) x)

private lemma norm_add_sq_complex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (inner ℂ x y).re + ‖y‖ ^ 2 := by
  simpa [RCLike.re_eq_complex_re] using (norm_add_sq (𝕜 := ℂ) x y)

private lemma norm_sub_sq_complex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * (inner ℂ x y).re + ‖y‖ ^ 2 := by
  simpa [RCLike.re_eq_complex_re] using (norm_sub_sq (𝕜 := ℂ) x y)

private lemma adjoint_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A B : E →L[ℂ] E) :
    ContinuousLinearMap.adjoint (A * B) =
      ContinuousLinearMap.adjoint B * ContinuousLinearMap.adjoint A :=
  ContinuousLinearMap.adjoint_comp A B

/-! ## Part 1: Elementary Operator Square Root on Complex Hilbert Spaces -/

private lemma sqrtSeq_nonneg (n : ℕ) : 0 ≤ sqrtSeq n := by
  induction n with
  | zero => simp [sqrtSeq]
  | succ n ih => simp only [sqrtSeq]; positivity

private lemma sqrtSeq_le_one (n : ℕ) : sqrtSeq n ≤ 1 := by
  induction n with
  | zero => simp [sqrtSeq]
  | succ n ih =>
    simp only [sqrtSeq]
    have h0 := sqrtSeq_nonneg n
    nlinarith

private lemma sqrtSeq_mono_step (n : ℕ) : sqrtSeq n ≤ sqrtSeq (n + 1) := by
  simp only [sqrtSeq]
  nlinarith [sq_nonneg (1 - sqrtSeq n)]

private lemma sqrtSeq_mono : Monotone sqrtSeq :=
  monotone_nat_of_le_succ sqrtSeq_mono_step

private lemma sqrtSeq_cauchy : CauchySeq sqrtSeq :=
  (tendsto_atTop_ciSup sqrtSeq_mono ⟨1, by rintro _ ⟨n, rfl⟩; exact sqrtSeq_le_one n⟩).cauchySeq

private lemma opSqrtAux_comm_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {X C : E →L[ℂ] E} (hC : C * X = X * C) (n : ℕ) :
    C * opSqrtAux X n = opSqrtAux X n * C := by
  induction n with
  | zero => simp [opSqrtAux]
  | succ n ih =>
    simp only [opSqrtAux, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, hC]
    rw [← mul_assoc, ih, mul_assoc, ih, ← mul_assoc]

private lemma opSqrtAux_comm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (X : E →L[ℂ] E) (m n : ℕ) :
    opSqrtAux X m * opSqrtAux X n = opSqrtAux X n * opSqrtAux X m :=
  opSqrtAux_comm_left (opSqrtAux_comm_left (X := X) (C := X) rfl m).symm n

private lemma opSqrtAux_adjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {X : E →L[ℂ] E} (hX : ContinuousLinearMap.adjoint X = X) (n : ℕ) :
    ContinuousLinearMap.adjoint (opSqrtAux X n) = opSqrtAux X n := by
  induction n with
  | zero => simp [opSqrtAux]
  | succ n ih =>
    simp only [opSqrtAux, map_smulₛₗ, map_add, adjoint_mul, ih, hX]
    have hhalf : starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
    rw [hhalf]

private lemma opSqrtAux_norm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {X : E →L[ℂ] E} (hX : ‖X‖ ≤ 1) (n : ℕ) :
    ‖opSqrtAux X n‖ ≤ sqrtSeq n := by
  induction n with
  | zero => simp [opSqrtAux, sqrtSeq]
  | succ n ih =>
    simp only [opSqrtAux, sqrtSeq]
    rw [norm_smul]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    have h1 : ‖X + opSqrtAux X n * opSqrtAux X n‖ ≤ ‖X‖ + ‖opSqrtAux X n * opSqrtAux X n‖ :=
      norm_add_le _ _
    have h2 : ‖opSqrtAux X n * opSqrtAux X n‖ ≤ ‖opSqrtAux X n‖ * ‖opSqrtAux X n‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    have h3 : ‖opSqrtAux X n‖ * ‖opSqrtAux X n‖ ≤ sqrtSeq n ^ 2 := by
      rw [sq]
      exact mul_le_mul ih ih (norm_nonneg _) (sqrtSeq_nonneg n)
    linarith

private lemma opSqrtAux_step_norm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {X : E →L[ℂ] E} (hX : ‖X‖ ≤ 1) (n : ℕ) :
    ‖opSqrtAux X (n + 1) - opSqrtAux X n‖ ≤ sqrtSeq (n + 1) - sqrtSeq n := by
  induction n with
  | zero =>
    simp only [opSqrtAux, sqrtSeq, sub_zero, zero_mul, add_zero, norm_smul]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    linarith
  | succ n ih =>
    have hdiff : opSqrtAux X (n + 2) - opSqrtAux X (n + 1) =
        (1 / 2 : ℂ) • ((opSqrtAux X (n + 1) + opSqrtAux X n) *
          (opSqrtAux X (n + 1) - opSqrtAux X n)) := by
      simp only [opSqrtAux]
      rw [← smul_sub]
      congr 1
      have hcomm := opSqrtAux_comm X (n + 1) n
      calc
        X + opSqrtAux X (n + 1) * opSqrtAux X (n + 1) -
            (X + opSqrtAux X n * opSqrtAux X n)
          = opSqrtAux X (n + 1) * opSqrtAux X (n + 1) -
              opSqrtAux X n * opSqrtAux X n := by abel
        _ = opSqrtAux X (n + 1) * opSqrtAux X (n + 1) -
              opSqrtAux X (n + 1) * opSqrtAux X n +
              (opSqrtAux X n * opSqrtAux X (n + 1) - opSqrtAux X n * opSqrtAux X n) := by
            rw [hcomm]; abel
        _ = (opSqrtAux X (n + 1) + opSqrtAux X n) *
              (opSqrtAux X (n + 1) - opSqrtAux X n) := by
            rw [add_mul, mul_sub, mul_sub]
    rw [hdiff, norm_smul]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    have hmul : ‖(opSqrtAux X (n + 1) + opSqrtAux X n) *
        (opSqrtAux X (n + 1) - opSqrtAux X n)‖ ≤
        ‖opSqrtAux X (n + 1) + opSqrtAux X n‖ * ‖opSqrtAux X (n + 1) - opSqrtAux X n‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    have hsum : ‖opSqrtAux X (n + 1) + opSqrtAux X n‖ ≤ sqrtSeq (n + 1) + sqrtSeq n :=
      (norm_add_le _ _).trans (add_le_add (opSqrtAux_norm_le hX (n + 1)) (opSqrtAux_norm_le hX n))
    have hprod : ‖opSqrtAux X (n + 1) + opSqrtAux X n‖ * ‖opSqrtAux X (n + 1) - opSqrtAux X n‖ ≤
        (sqrtSeq (n + 1) + sqrtSeq n) * (sqrtSeq (n + 1) - sqrtSeq n) :=
      mul_le_mul hsum ih (norm_nonneg _)
        (add_nonneg (sqrtSeq_nonneg (n + 1)) (sqrtSeq_nonneg n))
    have hrhs : sqrtSeq (n + 2) - sqrtSeq (n + 1) =
        1 / 2 * ((sqrtSeq (n + 1) + sqrtSeq n) * (sqrtSeq (n + 1) - sqrtSeq n)) := by
      simp only [sqrtSeq]
      ring
    linarith

private lemma opSqrtAux_dist_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {X : E →L[ℂ] E} (hX : ‖X‖ ≤ 1) {m n : ℕ} (hmn : m ≤ n) :
    dist (opSqrtAux X m) (opSqrtAux X n) ≤ sqrtSeq n - sqrtSeq m := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    have hstep : dist (opSqrtAux X k) (opSqrtAux X (k + 1)) =
        ‖opSqrtAux X (k + 1) - opSqrtAux X k‖ := by
      rw [dist_comm, dist_eq_norm]
    calc
      dist (opSqrtAux X m) (opSqrtAux X (k + 1))
        ≤ dist (opSqrtAux X m) (opSqrtAux X k) +
            dist (opSqrtAux X k) (opSqrtAux X (k + 1)) := dist_triangle _ _ _
      _ = dist (opSqrtAux X m) (opSqrtAux X k) +
            ‖opSqrtAux X (k + 1) - opSqrtAux X k‖ := by rw [hstep]
      _ ≤ (sqrtSeq k - sqrtSeq m) + (sqrtSeq (k + 1) - sqrtSeq k) :=
          add_le_add ih (opSqrtAux_step_norm_le hX k)
      _ = sqrtSeq (k + 1) - sqrtSeq m := by ring

private lemma norm_one_sub_le_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {B : E →L[ℂ] E}
    (hB_sa : ContinuousLinearMap.adjoint B = B)
    (hB_pos : ∀ x, 0 ≤ (inner ℂ x (B x)).re)
    (hB_norm : ‖B‖ ≤ 1) : ‖(1 : E →L[ℂ] E) - B‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  have hsq_le : ‖B x‖ ^ 2 ≤ (inner ℂ x (B x)).re := by
    have h0 := hB_pos (x - B x)
    have hexp : inner ℂ (x - B x) (B (x - B x)) =
        inner ℂ x (B x) - inner ℂ (B x) (B x) - inner ℂ x (B (B x)) +
          inner ℂ (B x) (B (B x)) := by
      simp only [map_sub, inner_sub_left, inner_sub_right]
      ring
    rw [hexp] at h0
    simp only [Complex.add_re, Complex.sub_re] at h0
    have hself : (inner ℂ (B x) (B x)).re = ‖B x‖ ^ 2 := inner_self_re (B x)
    have hsym : inner ℂ x (B (B x)) = inner ℂ (B x) (B x) := by
      have h := ContinuousLinearMap.adjoint_inner_right B x (B x)
      rw [hB_sa] at h
      exact h
    have hsym_re : (inner ℂ x (B (B x))).re = ‖B x‖ ^ 2 := by rw [hsym, hself]
    have hbb : (inner ℂ (B x) (B (B x))).re ≤ ‖B x‖ ^ 2 := by
      calc
        (inner ℂ (B x) (B (B x))).re ≤ ‖inner ℂ (B x) (B (B x))‖ := Complex.re_le_norm _
        _ ≤ ‖B x‖ * ‖B (B x)‖ := norm_inner_le_norm _ _
        _ ≤ ‖B x‖ * (‖B‖ * ‖B x‖) := mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _)
        _ ≤ ‖B x‖ * (1 * ‖B x‖) := by gcongr
        _ = ‖B x‖ ^ 2 := by ring
    linarith
  have hnorm_sq : ‖((1 : E →L[ℂ] E) - B) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    change ‖x - B x‖ ^ 2 ≤ ‖x‖ ^ 2
    rw [norm_sub_sq_complex]
    linarith [hB_pos x]
  nlinarith [norm_nonneg (((1 : E →L[ℂ] E) - B) x), norm_nonneg x]

private lemma exists_opSqrt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (B : E →L[ℂ] E)
    (hB_sa : ContinuousLinearMap.adjoint B = B)
    (hB_pos : ∀ x, 0 ≤ (inner ℂ x (B x)).re)
    (hB_norm : ‖B‖ ≤ 1) :
    ∃ S : E →L[ℂ] E,
      ContinuousLinearMap.adjoint S = S ∧
      S * S = B ∧
      ∀ C : E →L[ℂ] E, C * B = B * C → C * S = S * C := by
  let X : E →L[ℂ] E := 1 - B
  have hX_norm : ‖X‖ ≤ 1 := norm_one_sub_le_one hB_sa hB_pos hB_norm
  have hX_sa : ContinuousLinearMap.adjoint X = X := by
    simp only [X, map_sub, ContinuousLinearMap.adjoint_one, hB_sa]
  have hcauchy : CauchySeq (opSqrtAux X) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp sqrtSeq_cauchy ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rcases le_total m n with hmn | hnm
    · refine (opSqrtAux_dist_le hX_norm hmn).trans_lt ?_
      have h := hN n hn m hm
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (sqrtSeq_mono hmn))] at h
      exact h
    · rw [dist_comm]
      refine (opSqrtAux_dist_le hX_norm hnm).trans_lt ?_
      have h := hN m hm n hn
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (sqrtSeq_mono hnm))] at h
      exact h
  obtain ⟨T, hT⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨1 - T, ?_, ?_, ?_⟩
  · have hT_sa : ContinuousLinearMap.adjoint T = T := by
      have h1 : Tendsto (fun n => ContinuousLinearMap.adjoint (opSqrtAux X n)) atTop
          (𝓝 (ContinuousLinearMap.adjoint T)) :=
        (ContinuousLinearMap.adjoint.continuous.tendsto T).comp hT
      have h2 : (fun n => ContinuousLinearMap.adjoint (opSqrtAux X n)) = opSqrtAux X :=
        funext (opSqrtAux_adjoint hX_sa)
      rw [h2] at h1
      exact tendsto_nhds_unique h1 hT
    simp only [map_sub, ContinuousLinearMap.adjoint_one, hT_sa]
  · have hstep : Tendsto (fun n => opSqrtAux X (n + 1)) atTop (𝓝 T) :=
      hT.comp (tendsto_add_atTop_nat 1)
    have hrhs : Tendsto (fun n => (1 / 2 : ℂ) • (X + opSqrtAux X n * opSqrtAux X n)) atTop
        (𝓝 ((1 / 2 : ℂ) • (X + T * T))) :=
      (tendsto_const_nhds.add (hT.mul hT)).const_smul (1 / 2 : ℂ)
    have hTeq : T = (1 / 2 : ℂ) • (X + T * T) := tendsto_nhds_unique hstep hrhs
    have h2T : (2 : ℂ) • T = X + T * T := by
      have h := congrArg (fun z : E →L[ℂ] E => (2 : ℂ) • z) hTeq
      simp only [smul_smul] at h
      norm_num at h
      exact h
    have hsq : (1 - T) * (1 - T) = 1 - ((2 : ℂ) • T - T * T) := by
      rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, two_smul]
      abel
    rw [hsq, h2T]
    simp only [X]
    abel
  · intro C hCB
    have hCX : C * X = X * C := by
      simp only [X, mul_sub, sub_mul, mul_one, one_mul, hCB]
    have hCT : C * T = T * C := by
      have h1 : Tendsto (fun n => C * opSqrtAux X n) atTop (𝓝 (C * T)) :=
        tendsto_const_nhds.mul hT
      have h2 : Tendsto (fun n => opSqrtAux X n * C) atTop (𝓝 (T * C)) :=
        hT.mul tendsto_const_nhds
      have heq : (fun n => C * opSqrtAux X n) = (fun n => opSqrtAux X n * C) :=
        funext (opSqrtAux_comm_left hCX)
      rw [heq] at h1
      exact tendsto_nhds_unique h1 h2
    rw [mul_sub, sub_mul, mul_one, one_mul, hCT]

/-! ## Part 2: General Equivariant Isometry Extension -/

private lemma denseRange_of_selfAdjoint_injective {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {S : E →L[ℂ] E}
    (hsa : ContinuousLinearMap.adjoint S = S) (hinj : Function.Injective S) :
    DenseRange S := by
  let K : Submodule ℂ E := (LinearMap.range S.toLinearMap).topologicalClosure
  have hK : K = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro y hy
    have hSy : S y = 0 := by
      apply ext_inner_left ℂ
      intro x
      have hxK : S x ∈ K := Submodule.le_topologicalClosure _ ⟨x, rfl⟩
      have h0 : inner ℂ (S x) y = 0 := Submodule.inner_right_of_mem_orthogonal hxK hy
      rw [← ContinuousLinearMap.adjoint_inner_right, hsa] at h0
      simpa using h0
    exact hinj (hSy.trans (map_zero S).symm)
  intro y
  have hy : y ∈ (K : Set E) := by rw [hK]; trivial
  exact hy

private lemma exists_isometry_of_norm_eq {E F₁ F₂ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁] [CompleteSpace F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    (A : E →L[ℂ] F₁) (B : E →L[ℂ] F₂)
    (hnorm : ∀ x, ‖A x‖ = ‖B x‖) (hdense : DenseRange A) :
    ∃ V : F₁ →L[ℂ] F₂, (∀ x, V (A x) = B x) ∧ (∀ y, ‖V y‖ = ‖y‖) := by
  classical
  let R : Submodule ℂ F₁ := LinearMap.range A.toLinearMap
  have hwell : ∀ x₁ x₂ : E, A x₁ = A x₂ → B x₁ = B x₂ := by
    intro x₁ x₂ h
    have h0 : ‖B (x₁ - x₂)‖ = 0 := by
      rw [← hnorm, map_sub, h, sub_self, norm_zero]
    rw [map_sub, norm_eq_zero, sub_eq_zero] at h0
    exact h0
  have hpre : ∀ y : R, ∃ x : E, A x = y.1 := fun y => y.2
  let pick (y : R) : E := Classical.choose (hpre y)
  have hpick : ∀ y : R, A (pick y) = y.1 := fun y => Classical.choose_spec (hpre y)
  let f0 : R →ₗ[ℂ] F₂ :=
    { toFun := fun y => B (pick y)
      map_add' := fun y₁ y₂ => by
        have hsum : A (pick (y₁ + y₂)) = A (pick y₁ + pick y₂) := by
          rw [map_add, hpick, hpick, hpick]; rfl
        rw [hwell _ _ hsum, map_add]
      map_smul' := fun c y => by
        have hsm : A (pick (c • y)) = A (c • pick y) := by
          rw [map_smul, hpick, hpick]; rfl
        simp only [RingHom.id_apply]
        rw [hwell _ _ hsm, map_smul] }
  have hf0_norm : ∀ y : R, ‖f0 y‖ = ‖y‖ := fun y => by
    change ‖B (pick y)‖ = ‖y.1‖
    rw [← hnorm, hpick]
  let f0c : R →L[ℂ] F₂ := f0.mkContinuous 1 (fun y => by rw [one_mul, hf0_norm])
  have hdenseR : DenseRange R.subtypeL := by
    intro y
    refine closure_mono ?_ (hdense y)
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨A x, ⟨x, rfl⟩⟩, rfl⟩
  have hindR : IsUniformInducing R.subtypeL :=
    R.subtypeₗᵢ.isometry.isUniformInducing
  let V : F₁ →L[ℂ] F₂ := f0c.extend R.subtypeL
  refine ⟨V, ?_, ?_⟩
  · intro x
    let y : R := ⟨A x, ⟨x, rfl⟩⟩
    have hV : V (R.subtypeL y) = f0c y := f0c.extend_eq hdenseR hindR y
    change V (A x) = B x
    calc
      V (A x) = f0c y := hV
      _ = B (pick y) := rfl
      _ = B x := hwell _ _ (hpick y)
  · intro y
    refine hdenseR.induction_on y
      (isClosed_eq (continuous_norm.comp V.continuous) continuous_norm) ?_
    intro z
    rw [f0c.extend_eq hdenseR hindR z]
    exact hf0_norm z

private lemma inner_map_map_of_norm_eq {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂]
    (V : F₁ →L[ℂ] F₂) (hV : ∀ y, ‖V y‖ = ‖y‖) (x y : F₁) :
    inner ℂ (V x) (V y) = inner ℂ x y := by
  let Vli : F₁ →ₗᵢ[ℂ] F₂ := { toLinearMap := V.toLinearMap, norm_map' := hV }
  exact Vli.inner_map_map x y

private lemma exists_sqrt_vector {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : E →L[ℂ] E) (act : ι → E →L[ℂ] E)
    (hP_symm : ∀ x y, inner ℂ (P x) y = inner ℂ x (P y))
    (hP_pos : ∀ z, 0 ≤ (inner ℂ z (P z)).re)
    (hP_norm : ‖P‖ ≤ 1)
    (hP_comm : ∀ i, act i * P = P * act i)
    (z₀ : E) :
    ∃ z' : E, ∀ i, inner ℂ z' (act i z') = inner ℂ z₀ (P (act i z₀)) := by
  have hP_sa : ContinuousLinearMap.adjoint P = P := by
    ext1 x; apply ext_inner_left ℂ; intro y
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact hP_symm y x
  obtain ⟨Q, hQ_sa, hQ_sq, hQ_comm⟩ := exists_opSqrt P hP_sa hP_pos hP_norm
  refine ⟨Q z₀, fun i => ?_⟩
  have hQact : act i (Q z₀) = Q (act i z₀) :=
    congrArg (fun F : E →L[ℂ] E => F z₀) (hQ_comm (act i) (hP_comm i))
  calc
    inner ℂ (Q z₀) (act i (Q z₀))
      = inner ℂ (Q z₀) (Q (act i z₀)) := by rw [hQact]
    _ = inner ℂ z₀ ((Q * Q) (act i z₀)) := by
          rw [← ContinuousLinearMap.adjoint_inner_right, hQ_sa]; rfl
    _ = inner ℂ z₀ (P (act i z₀)) := by rw [hQ_sq]

private lemma exists_polar_isometry_of_injective {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (π : E →L[ℂ] F) (hπ_norm : ‖π‖ ≤ 1) (hπ_inj : Function.Injective π) :
    ∃ U : E →L[ℂ] F, (∀ x, ‖U x‖ = ‖x‖) ∧
      ∀ (S S' : E →L[ℂ] E) (T T' : F →L[ℂ] F),
        (∀ u v, inner ℂ u (S v) = inner ℂ (S' u) v) →
        (∀ u v, inner ℂ u (T v) = inner ℂ (T' u) v) →
        (∀ x, π (S x) = T (π x)) →
        (∀ x, π (S' x) = T' (π x)) →
        ∀ x, U (S x) = T (U x) := by
  let B : E →L[ℂ] E := (ContinuousLinearMap.adjoint π).comp π
  have hB_sa : ContinuousLinearMap.adjoint B = B := by
    simp only [B, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  have hB_pos : ∀ x, 0 ≤ (inner ℂ x (B x)).re := fun x => by
    change 0 ≤ (inner ℂ x (ContinuousLinearMap.adjoint π (π x))).re
    rw [ContinuousLinearMap.adjoint_inner_right, inner_self_re]; positivity
  have hB_norm : ‖B‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
      rw [LinearIsometryEquiv.norm_map]; nlinarith [norm_nonneg π]
  obtain ⟨P, hP_sa, hP_sq, hP_comm⟩ := exists_opSqrt B hB_sa hB_pos hB_norm
  have hP_norm : ∀ x, ‖P x‖ = ‖π x‖ := fun x => by
    have hsq : ‖P x‖ ^ 2 = ‖π x‖ ^ 2 := by
      have h1 : ‖P x‖ ^ 2 = (inner ℂ x ((P * P) x)).re := by
        change ‖P x‖ ^ 2 = (inner ℂ x (P (P x))).re
        rw [← ContinuousLinearMap.adjoint_inner_left, hP_sa, inner_self_re]
      rw [h1, hP_sq]
      change (inner ℂ x (ContinuousLinearMap.adjoint π (π x))).re = _
      rw [ContinuousLinearMap.adjoint_inner_right, inner_self_re]
    nlinarith [norm_nonneg (P x), norm_nonneg (π x)]
  have hP_inj : Function.Injective P := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply hπ_inj
    have h : ‖π x‖ = 0 := by rw [← hP_norm, hx, norm_zero]
    rw [norm_eq_zero.mp h, map_zero]
  have hP_dense : DenseRange P := denseRange_of_selfAdjoint_injective hP_sa hP_inj
  obtain ⟨U, hU_eq, hU_norm⟩ := exists_isometry_of_norm_eq P π hP_norm hP_dense
  refine ⟨U, hU_norm, fun S S' T T' hS' hT' hST hST' x => ?_⟩
  have hSB : S * B = B * S := by
    ext1 u; apply ext_inner_left ℂ; intro v
    have hL : inner ℂ v ((S * B) u) = inner ℂ (π (S' v)) (π u) := by
      change inner ℂ v (S (B u)) = _
      rw [hS' v (B u)]
      change inner ℂ _ (ContinuousLinearMap.adjoint π (π u)) = _
      rw [ContinuousLinearMap.adjoint_inner_right]
    have hR : inner ℂ v ((B * S) u) = inner ℂ (π v) (π (S u)) := by
      change inner ℂ v (ContinuousLinearMap.adjoint π (π (S u))) = _
      rw [ContinuousLinearMap.adjoint_inner_right]
    rw [hL, hR, hST', hST, ← hT']
  refine hP_dense.induction_on x
    (isClosed_eq (U.continuous.comp S.continuous) (T.continuous.comp U.continuous)) ?_
  intro z
  have hSP : S (P z) = P (S z) := congrArg (fun F : E →L[ℂ] E => F z) (hP_comm S hSB)
  rw [hSP, hU_eq, hU_eq, hST]

private lemma exists_polar_isometry_of_denseRange {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (π : E →L[ℂ] F) (hπ_norm : ‖π‖ ≤ 1) (hπ_dense : DenseRange π) :
    ∃ W : F →L[ℂ] E, (∀ y, ‖W y‖ = ‖y‖) ∧
      ∀ (S S' : E →L[ℂ] E) (T T' : F →L[ℂ] F),
        (∀ u v, inner ℂ u (S v) = inner ℂ (S' u) v) →
        (∀ u v, inner ℂ u (T v) = inner ℂ (T' u) v) →
        (∀ x, π (S x) = T (π x)) →
        (∀ x, π (S' x) = T' (π x)) →
        ∀ y, W (T y) = S (W y) := by
  let B : E →L[ℂ] E := (ContinuousLinearMap.adjoint π).comp π
  have hB_sa : ContinuousLinearMap.adjoint B = B := by
    simp only [B, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  have hB_pos : ∀ x, 0 ≤ (inner ℂ x (B x)).re := fun x => by
    change 0 ≤ (inner ℂ x (ContinuousLinearMap.adjoint π (π x))).re
    rw [ContinuousLinearMap.adjoint_inner_right, inner_self_re]; positivity
  have hB_norm : ‖B‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
      rw [LinearIsometryEquiv.norm_map]; nlinarith [norm_nonneg π]
  obtain ⟨P, hP_sa, hP_sq, hP_comm⟩ := exists_opSqrt B hB_sa hB_pos hB_norm
  have hP_norm : ∀ x, ‖π x‖ = ‖P x‖ := fun x => by
    have hsq : ‖P x‖ ^ 2 = ‖π x‖ ^ 2 := by
      have h1 : ‖P x‖ ^ 2 = (inner ℂ x ((P * P) x)).re := by
        change ‖P x‖ ^ 2 = (inner ℂ x (P (P x))).re
        rw [← ContinuousLinearMap.adjoint_inner_left, hP_sa, inner_self_re]
      rw [h1, hP_sq]
      change (inner ℂ x (ContinuousLinearMap.adjoint π (π x))).re = _
      rw [ContinuousLinearMap.adjoint_inner_right, inner_self_re]
    nlinarith [norm_nonneg (P x), norm_nonneg (π x)]
  obtain ⟨W, hW_eq, hW_norm⟩ := exists_isometry_of_norm_eq π P hP_norm hπ_dense
  refine ⟨W, hW_norm, fun S S' T T' hS' hT' hST hST' y => ?_⟩
  have hSB : S * B = B * S := by
    ext1 u; apply ext_inner_left ℂ; intro v
    have hL : inner ℂ v ((S * B) u) = inner ℂ (π (S' v)) (π u) := by
      change inner ℂ v (S (B u)) = _
      rw [hS' v (B u)]
      change inner ℂ _ (ContinuousLinearMap.adjoint π (π u)) = _
      rw [ContinuousLinearMap.adjoint_inner_right]
    have hR : inner ℂ v ((B * S) u) = inner ℂ (π v) (π (S u)) := by
      change inner ℂ v (ContinuousLinearMap.adjoint π (π (S u))) = _
      rw [ContinuousLinearMap.adjoint_inner_right]
    rw [hL, hR, hST', hST, ← hT']
  refine hπ_dense.induction_on y
    (isClosed_eq (W.continuous.comp T.continuous) (S.continuous.comp W.continuous)) ?_
  intro x
  have hSP : S (P x) = P (S x) := congrArg (fun F : E →L[ℂ] E => F x) (hP_comm S hSB)
  rw [← hST, hW_eq, hW_eq, hSP]

/-! ## Part 3: Discrete Countable Haar Group L² Setup -/

section DiscreteGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [DiscreteTopology G] [Countable G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]

omit [DiscreteTopology G] [Countable G] in
private lemma measure_singleton_eq_one (g : G) : μ {g} = μ {1} := by
  have he : (fun h => g * h) ⁻¹' ({g} : Set G) = {1} := by
    ext x
    simp
  have hs := measure_preimage_mul μ g {g}
  rw [he] at hs
  exact hs.symm

omit [IsTopologicalGroup G] [Countable G] [BorelSpace G] in
private lemma measure_singleton_pos : 0 < μ.real {(1 : G)} :=
  ENNReal.toReal_pos
    ((isOpen_discrete _).measure_pos μ (singleton_nonempty (1 : G))).ne'
    isCompact_singleton.measure_lt_top.ne

omit [DiscreteTopology G] [Countable G] in
private lemma measurePreserving_mul_left_inv (g : G) :
    MeasurePreserving (fun x : G => g⁻¹ * x) μ μ :=
  MeasureTheory.measurePreserving_mul_left μ g⁻¹

private lemma measurePreserving_mul_right_discrete (g : G) :
    MeasurePreserving (fun x : G => x * g) μ μ := by
  refine ⟨continuous_of_discreteTopology.measurable, ?_⟩
  ext s _
  rw [Measure.map_apply continuous_of_discreteTopology.measurable (MeasurableSet.of_discrete)]
  have h1 : μ ((fun x : G => x * g) ⁻¹' s) = ∑' x : ((fun x : G => x * g) ⁻¹' s), μ {x.1} := by
    have hs : ((fun x : G => x * g) ⁻¹' s) =
        ⋃ x : ((fun x : G => x * g) ⁻¹' s), ({x.1} : Set G) := by
      ext y; simp
    conv_lhs => rw [hs]
    rw [measure_iUnion]
    · intro a b hab
      exact Set.disjoint_singleton.mpr (fun h => hab (Subtype.ext h))
    · intro _; exact MeasurableSet.of_discrete
  have h2 : μ s = ∑' y : s, μ {y.1} := by
    have hs : s = ⋃ y : s, ({y.1} : Set G) := by ext y; simp
    conv_lhs => rw [hs]
    rw [measure_iUnion]
    · intro a b hab
      exact Set.disjoint_singleton.mpr (fun h => hab (Subtype.ext h))
    · intro _; exact MeasurableSet.of_discrete
  rw [h1, h2]
  let e : ((fun x : G => x * g) ⁻¹' s) ≃ s :=
    { toFun := fun x => ⟨x.1 * g, x.2⟩
      invFun := fun y => ⟨y.1 * g⁻¹, by simp [y.2]⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp) }
  rw [← e.tsum_eq (fun y : s => μ {y.1})]
  congr 1
  ext x
  rw [measure_singleton_eq_one μ x.1, measure_singleton_eq_one μ (e x).1]

private noncomputable def leftOp (g : G) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (Lp.compMeasurePreservingₗᵢ (p := 2) ℂ (fun x : G => g⁻¹ * x)
    (measurePreserving_mul_left_inv μ g)).toContinuousLinearMap

private noncomputable def rightOp (g : G) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (Lp.compMeasurePreservingₗᵢ (p := 2) ℂ (fun x : G => x * g)
    (measurePreserving_mul_right_discrete μ g)).toContinuousLinearMap

private lemma leftOp_apply_pt (g : G) (f : Lp ℂ 2 μ) (x : G) :
    (leftOp μ g f) x = f (g⁻¹ * x) :=
  OMA.R_mo_492172_R1_H1_R1.every_point
    (Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_left_inv μ g)) x

private lemma rightOp_apply_pt (g : G) (f : Lp ℂ 2 μ) (x : G) :
    (rightOp μ g f) x = f (x * g) :=
  OMA.R_mo_492172_R1_H1_R1.every_point
    (Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_right_discrete μ g)) x

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology G] [Countable G]
  [BorelSpace G] [μ.IsHaarMeasure] in
private lemma lp_ext_pt {f₁ f₂ : Lp ℂ 2 μ} (h : ∀ x : G, f₁ x = f₂ x) : f₁ = f₂ :=
  Lp.ext (Eventually.of_forall h)

omit [DiscreteTopology G] [Countable G] in
private lemma leftOp_norm (g : G) (f : Lp ℂ 2 μ) : ‖leftOp μ g f‖ = ‖f‖ :=
  Lp.norm_compMeasurePreserving f (measurePreserving_mul_left_inv μ g)

private lemma rightOp_norm (g : G) (f : Lp ℂ 2 μ) : ‖rightOp μ g f‖ = ‖f‖ :=
  Lp.norm_compMeasurePreserving f (measurePreserving_mul_right_discrete μ g)

private lemma leftOp_rightOp_comm (a b : G) :
    leftOp μ a * rightOp μ b = rightOp μ b * leftOp μ a := by
  ext1 f
  apply lp_ext_pt μ
  intro x
  change (leftOp μ a (rightOp μ b f)) x = (rightOp μ b (leftOp μ a f)) x
  rw [leftOp_apply_pt, rightOp_apply_pt, rightOp_apply_pt, leftOp_apply_pt, mul_assoc]

private lemma rightOp_mul_inv (g : G) : rightOp μ g * rightOp μ g⁻¹ = 1 := by
  ext1 f
  apply lp_ext_pt μ
  intro x
  change (rightOp μ g (rightOp μ g⁻¹ f)) x = f x
  rw [rightOp_apply_pt, rightOp_apply_pt, mul_assoc, mul_inv_cancel, mul_one]

private lemma rightOp_adjoint (g : G) :
    ContinuousLinearMap.adjoint (rightOp μ g) = rightOp μ g⁻¹ := by
  ext1 f
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right]
  have h1 := inner_map_map_of_norm_eq (rightOp μ g) (rightOp_norm μ g) u (rightOp μ g⁻¹ f)
  have h2 : rightOp μ g (rightOp μ g⁻¹ f) = f :=
    congrArg (fun T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ => T f) (rightOp_mul_inv μ g)
  rw [h2] at h1
  exact h1

omit [IsTopologicalGroup G] [Countable G] in
private lemma memLp_delta (g : G) : MemLp (({g} : Set G).indicator (fun _ => (1 : ℂ))) 2 μ :=
  (continuous_of_discreteTopology).memLp_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_singleton (by
      intro x hx
      by_contra h
      exact hx (Set.indicator_of_notMem h _)))

private noncomputable def delta (g : G) : Lp ℂ 2 μ :=
  (memLp_delta μ g).toLp (({g} : Set G).indicator (fun _ => (1 : ℂ)))

omit [IsTopologicalGroup G] in
private lemma delta_apply_pt (g x : G) :
    (delta μ g) x = ({g} : Set G).indicator (fun _ => (1 : ℂ)) x :=
  OMA.R_mo_492172_R1_H1_R1.every_point (memLp_delta μ g).coeFn_toLp x

private lemma rightOp_delta_one (g : G) : rightOp μ g⁻¹ (delta μ 1) = delta μ g := by
  apply lp_ext_pt μ
  intro x
  rw [rightOp_apply_pt, delta_apply_pt, delta_apply_pt]
  by_cases hx : x = g
  · subst hx; simp [Set.indicator]
  · have hx' : x * g⁻¹ ≠ 1 := fun h => hx (by simpa [mul_inv_eq_one] using h)
    simp [Set.indicator, hx, hx']

private lemma inner_delta (g : G) (f : Lp ℂ 2 μ) :
    inner ℂ (delta μ g) f = (μ.real {(1 : G)} : ℂ) * f g := by
  rw [L2.inner_def]
  have hfun : (fun x : G => inner ℂ ((delta μ g) x) (f x)) =
      ({g} : Set G).indicator (fun x => f x) := by
    funext x
    rw [delta_apply_pt]
    by_cases hx : x = g
    · subst hx; simp [Set.indicator]
    · simp [Set.indicator, hx]
  rw [hfun, integral_indicator (MeasurableSet.of_discrete), integral_singleton]
  have hm : μ.real {g} = μ.real {(1 : G)} :=
    congrArg ENNReal.toReal (measure_singleton_eq_one μ g)
  rw [hm, Complex.real_smul]

private lemma coefficient_eq_inner (ξ η : Lp ℂ 2 μ) (g : G) :
    OMA.S_mo_492172.coefficient μ ξ η g = inner ℂ η (leftOp μ g ξ) := by
  unfold OMA.S_mo_492172.coefficient
  rw [L2.inner_def]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [leftOp_apply_pt]
  simp [RCLike.inner_apply]

private lemma dense_span_delta :
    (Submodule.span ℂ (Set.range (delta μ))).topologicalClosure = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro f hf
  apply lp_ext_pt μ
  intro g
  have hg : delta μ g ∈ (Submodule.span ℂ (Set.range (delta μ))).topologicalClosure :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨g, rfl⟩)
  have h0 : inner ℂ (delta μ g) f = 0 := Submodule.inner_right_of_mem_orthogonal hg hf
  rw [inner_delta] at h0
  have hc : (μ.real {(1 : G)} : ℂ) ≠ 0 := by
    exact_mod_cast (measure_singleton_pos μ).ne'
  have hfg : f g = 0 := (mul_eq_zero.mp h0).resolve_left hc
  simpa using hfg

private lemma norm_sq_eq_tsum (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = μ.real {(1 : G)} * ∑' g : G, ‖f g‖ ^ 2 := by
  have hint : Integrable (fun x : G => ‖f x‖ ^ 2) μ :=
    (Lp.memLp f).integrable_norm_rpow (by norm_num) (by norm_num) |>.congr
      (Eventually.of_forall fun x => by simp)
  have hnorm : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
    have h : inner ℂ f f = ∫ x, inner ℂ (f x) (f x) ∂μ := L2.inner_def f f
    have hre := congrArg Complex.re h
    rw [inner_self_re] at hre
    rw [hre, ← RCLike.re_eq_complex_re, ← integral_re (L2.integrable_inner f f)]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    simpa [RCLike.re_eq_complex_re] using inner_self_re (f x)
  rw [hnorm]
  have htsum : ∫ x, ‖f x‖ ^ 2 ∂μ = ∑' x : G, ∫ y in ({x} : Set G), ‖f y‖ ^ 2 ∂μ := by
    have hu : (Set.univ : Set G) = ⋃ x : G, ({x} : Set G) := by ext x; simp
    rw [← setIntegral_univ, hu, integral_iUnion]
    · intro _; exact MeasurableSet.of_discrete
    · intro a b hab; exact Set.disjoint_singleton.mpr hab
    · exact hint.integrableOn
  rw [htsum, ← tsum_mul_left]
  congr 1
  ext g
  rw [integral_singleton, smul_eq_mul, Measure.real_def, measure_singleton_eq_one μ g,
    ← Measure.real_def]

private lemma norm_adjoint_delta_one {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hT : ∀ g : G, T * rightOp μ g = rightOp μ g * T) :
    ‖ContinuousLinearMap.adjoint T (delta μ 1)‖ = ‖T (delta μ 1)‖ := by
  have hpt : ∀ g : G, ‖(ContinuousLinearMap.adjoint T (delta μ 1)) g‖ =
      ‖(T (delta μ 1)) g⁻¹‖ := by
    intro g
    have h1 : inner ℂ (delta μ g) (ContinuousLinearMap.adjoint T (delta μ 1)) =
        starRingEnd ℂ (inner ℂ (delta μ g⁻¹) (T (delta μ 1))) := by
      calc
        inner ℂ (delta μ g) (ContinuousLinearMap.adjoint T (delta μ 1))
          = inner ℂ (T (delta μ g)) (delta μ 1) :=
              ContinuousLinearMap.adjoint_inner_right T (delta μ g) (delta μ 1)
        _ = inner ℂ (T (rightOp μ g⁻¹ (delta μ 1))) (delta μ 1) := by
              rw [rightOp_delta_one]
        _ = inner ℂ (rightOp μ g⁻¹ (T (delta μ 1))) (delta μ 1) := by
              have hc := congrArg (fun S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ => S (delta μ 1)) (hT g⁻¹)
              exact congrArg (fun u => inner ℂ u (delta μ 1)) hc
        _ = inner ℂ (T (delta μ 1)) (rightOp μ g (delta μ 1)) := by
              have hadj := ContinuousLinearMap.adjoint_inner_right (rightOp μ g⁻¹)
                (T (delta μ 1)) (delta μ 1)
              rw [rightOp_adjoint, inv_inv] at hadj
              exact hadj.symm
        _ = inner ℂ (T (delta μ 1)) (delta μ g⁻¹) := by
              have h := rightOp_delta_one μ g⁻¹
              rw [inv_inv] at h
              rw [h]
        _ = starRingEnd ℂ (inner ℂ (delta μ g⁻¹) (T (delta μ 1))) :=
              (inner_conj_symm _ _).symm
    rw [inner_delta, inner_delta, map_mul] at h1
    have hre : starRingEnd ℂ (μ.real {(1 : G)} : ℂ) = (μ.real {(1 : G)} : ℂ) :=
      Complex.conj_ofReal _
    rw [hre] at h1
    have hc : (μ.real {(1 : G)} : ℂ) ≠ 0 := by
      exact_mod_cast (measure_singleton_pos μ).ne'
    have hval := mul_left_cancel₀ hc h1
    rw [hval, RCLike.norm_conj]
  have hsq : ‖ContinuousLinearMap.adjoint T (delta μ 1)‖ ^ 2 = ‖T (delta μ 1)‖ ^ 2 := by
    rw [norm_sq_eq_tsum μ, norm_sq_eq_tsum μ]
    congr 1
    calc
      ∑' g : G, ‖(ContinuousLinearMap.adjoint T (delta μ 1)) g‖ ^ 2
        = ∑' g : G, ‖(T (delta μ 1)) g⁻¹‖ ^ 2 := by
            congr 1; ext g; rw [hpt g]
      _ = ∑' g : G, ‖(T (delta μ 1)) g‖ ^ 2 :=
            (Equiv.inv G).tsum_eq (fun g => ‖(T (delta μ 1)) g‖ ^ 2)
  nlinarith [norm_nonneg (ContinuousLinearMap.adjoint T (delta μ 1)),
    norm_nonneg (T (delta μ 1))]

private lemma comm_adjoint {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hT : ∀ g : G, T * rightOp μ g = rightOp μ g * T) :
    ∀ g : G, ContinuousLinearMap.adjoint T * rightOp μ g =
      rightOp μ g * ContinuousLinearMap.adjoint T := by
  intro g
  have h := congrArg ContinuousLinearMap.adjoint (hT g⁻¹)
  simp only [adjoint_mul, rightOp_adjoint, inv_inv] at h
  exact h.symm

private lemma closable_of_comm {T : ℕ → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)}
    (hT : ∀ n g, T n * rightOp μ g = rightOp μ g * T n)
    {z v : Lp ℂ 2 μ}
    (h0 : Tendsto (fun n => T n (delta μ 1)) atTop (𝓝 0))
    (hv : Tendsto (fun n => T n z) atTop (𝓝 v)) : v = 0 := by
  apply lp_ext_pt μ
  intro g
  have hadj0 : Tendsto (fun n => ContinuousLinearMap.adjoint (T n) (delta μ g)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero] at h0 ⊢
    have heq : (fun n => ‖ContinuousLinearMap.adjoint (T n) (delta μ g)‖) =
        (fun n => ‖T n (delta μ 1)‖) := by
      funext n
      rw [← rightOp_delta_one μ g]
      have hc := congrArg (fun S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ => S (delta μ 1))
        (comm_adjoint μ (hT n) g⁻¹)
      change ‖(ContinuousLinearMap.adjoint (T n) * rightOp μ g⁻¹) (delta μ 1)‖ = _
      rw [hc]
      change ‖rightOp μ g⁻¹ (ContinuousLinearMap.adjoint (T n) (delta μ 1))‖ = _
      rw [rightOp_norm, norm_adjoint_delta_one μ (hT n)]
    rw [heq]
    exact h0
  have h1 : Tendsto (fun n => inner ℂ (delta μ g) (T n z)) atTop (𝓝 (inner ℂ (delta μ g) v)) :=
    (Continuous.tendsto (continuous_const.inner continuous_id) v).comp hv
  have h2 : Tendsto (fun n => inner ℂ (ContinuousLinearMap.adjoint (T n) (delta μ g)) z)
      atTop (𝓝 (inner ℂ (0 : Lp ℂ 2 μ) z)) :=
    (Continuous.tendsto (continuous_id.inner continuous_const) 0).comp hadj0
  rw [inner_zero_left] at h2
  have heq : (fun n => inner ℂ (delta μ g) (T n z)) =
      (fun n => inner ℂ (ContinuousLinearMap.adjoint (T n) (delta μ g)) z) :=
    funext fun n => (ContinuousLinearMap.adjoint_inner_left (T n) z (delta μ g)).symm
  rw [heq] at h1
  have hzero : inner ℂ (delta μ g) v = 0 := tendsto_nhds_unique h1 h2
  rw [inner_delta] at hzero
  have hc : (μ.real {(1 : G)} : ℂ) ≠ 0 := by
    exact_mod_cast (measure_singleton_pos μ).ne'
  have hvg : v g = 0 := (mul_eq_zero.mp hzero).resolve_left hc
  simpa using hvg

/-! ## Part 4: Sequential WOT-Compactness on Countable Discrete L² -/

private lemma exists_wot_limit (T : ℕ → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ))
    (hT : ∀ n, ‖T n‖ ≤ 1) :
    ∃ (φ : ℕ → ℕ) (U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ),
      StrictMono φ ∧ ‖U‖ ≤ 1 ∧
      ∀ x y : Lp ℂ 2 μ,
        Tendsto (fun k => inner ℂ y (T (φ k) x)) atTop (𝓝 (inner ℂ y (U x))) := by
  let R : ℝ := ‖delta μ 1‖ ^ 2
  have hdn : ∀ g : G, ‖delta μ g‖ = ‖delta μ 1‖ := fun g => by
    rw [← rightOp_delta_one μ g, rightOp_norm]
  let K : Set (G × G → ℂ) := Set.univ.pi fun _ => Metric.closedBall (0 : ℂ) R
  have hKcomp : IsCompact K := isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) R
  let F : ℕ → (G × G → ℂ) := fun n p => inner ℂ (delta μ p.2) (T n (delta μ p.1))
  have hFK : ∀ n, F n ∈ K := by
    intro n p _
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖inner ℂ (delta μ p.2) (T n (delta μ p.1))‖
        ≤ ‖delta μ p.2‖ * ‖T n (delta μ p.1)‖ := norm_inner_le_norm _ _
      _ ≤ ‖delta μ p.2‖ * (‖T n‖ * ‖delta μ p.1‖) :=
          mul_le_mul_of_nonneg_left ((T n).le_opNorm _) (norm_nonneg _)
      _ ≤ ‖delta μ 1‖ * (1 * ‖delta μ 1‖) := by
          rw [hdn p.2, hdn p.1]
          gcongr
          exact hT n
      _ = R := by ring
  obtain ⟨L, _, φ, hφ, hFconv⟩ := hKcomp.isSeqCompact hFK
  have hpt : ∀ g h : G, Tendsto (fun k => inner ℂ (delta μ h) (T (φ k) (delta μ g)))
      atTop (𝓝 (L (g, h))) := fun g h => ((continuous_apply (g, h)).tendsto L).comp hFconv
  let D : Submodule ℂ (Lp ℂ 2 μ) := Submodule.span ℂ (Set.range (delta μ))
  have hD_conv : ∀ x ∈ D, ∀ y ∈ D,
      ∃ z : ℂ, Tendsto (fun k => inner ℂ y (T (φ k) x)) atTop (𝓝 z) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨g, rfl⟩
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨h, rfl⟩
        exact ⟨L (g, h), hpt g h⟩
      | zero => exact ⟨0, by simp⟩
      | add y₁ y₂ _ _ ih₁ ih₂ =>
        obtain ⟨z₁, hz₁⟩ := ih₁
        obtain ⟨z₂, hz₂⟩ := ih₂
        exact ⟨z₁ + z₂, by simpa only [inner_add_left] using hz₁.add hz₂⟩
      | smul c y _ ih =>
        obtain ⟨z, hz⟩ := ih
        exact ⟨starRingEnd ℂ c * z, by
          simpa only [inner_smul_left] using tendsto_const_nhds.mul hz⟩
    | zero => intro y _; exact ⟨0, by simp⟩
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      intro y hy
      obtain ⟨z₁, hz₁⟩ := ih₁ y hy
      obtain ⟨z₂, hz₂⟩ := ih₂ y hy
      exact ⟨z₁ + z₂, by simpa only [map_add, inner_add_right] using hz₁.add hz₂⟩
    | smul c x _ ih =>
      intro y hy
      obtain ⟨z, hz⟩ := ih y hy
      exact ⟨c * z, by simpa only [map_smul, inner_smul_right] using tendsto_const_nhds.mul hz⟩
  have hall_cauchy : ∀ x y : Lp ℂ 2 μ, CauchySeq (fun k => inner ℂ y (T (φ k) x)) := by
    intro x y
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hx_cl : x ∈ (D.topologicalClosure : Set (Lp ℂ 2 μ)) := by
      rw [dense_span_delta μ]; trivial
    have hy_cl : y ∈ (D.topologicalClosure : Set (Lp ℂ 2 μ)) := by
      rw [dense_span_delta μ]; trivial
    let δ1 : ℝ := ε / (6 * (‖y‖ + 1))
    have hδ1 : 0 < δ1 := by positivity
    obtain ⟨x₀, hx₀D, hx₀⟩ := Metric.mem_closure_iff.mp hx_cl δ1 hδ1
    let δ2 : ℝ := ε / (6 * (‖x₀‖ + 1))
    have hδ2 : 0 < δ2 := by positivity
    obtain ⟨y₀, hy₀D, hy₀⟩ := Metric.mem_closure_iff.mp hy_cl δ2 hδ2
    obtain ⟨z₀, hz₀⟩ := hD_conv x₀ hx₀D y₀ hy₀D
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hz₀.cauchySeq (ε / 3) (by linarith)
    refine ⟨N, fun m hm n hn => ?_⟩
    have happrox : ∀ k, dist (inner ℂ y (T (φ k) x)) (inner ℂ y₀ (T (φ k) x₀)) < ε / 3 := by
      intro k
      rw [dist_eq_norm]
      have hsplit : inner ℂ y (T (φ k) x) - inner ℂ y₀ (T (φ k) x₀) =
          inner ℂ y (T (φ k) (x - x₀)) + inner ℂ (y - y₀) (T (φ k) x₀) := by
        rw [map_sub, inner_sub_right, inner_sub_left]; ring
      rw [hsplit]
      have ha : ‖inner ℂ y (T (φ k) (x - x₀))‖ ≤ ‖y‖ * ‖x - x₀‖ :=
        (norm_inner_le_norm _ _).trans <|
          mul_le_mul_of_nonneg_left (((T (φ k)).le_opNorm _).trans
            (mul_le_of_le_one_left (norm_nonneg _) (hT (φ k)))) (norm_nonneg _)
      have hb : ‖inner ℂ (y - y₀) (T (φ k) x₀)‖ ≤ ‖y - y₀‖ * ‖x₀‖ :=
        (norm_inner_le_norm _ _).trans <|
          mul_le_mul_of_nonneg_left (((T (φ k)).le_opNorm _).trans
            (mul_le_of_le_one_left (norm_nonneg _) (hT (φ k)))) (norm_nonneg _)
      have hx0' : ‖x - x₀‖ < δ1 := by rwa [← dist_eq_norm]
      have hy0' : ‖y - y₀‖ < δ2 := by rwa [← dist_eq_norm]
      have ha' : ‖y‖ * ‖x - x₀‖ < ε / 6 := by
        calc
          ‖y‖ * ‖x - x₀‖ ≤ ‖y‖ * δ1 := mul_le_mul_of_nonneg_left hx0'.le (norm_nonneg _)
          _ < (‖y‖ + 1) * δ1 := mul_lt_mul_of_pos_right (by linarith) hδ1
          _ = ε / 6 := by unfold δ1; field_simp
      have hb' : ‖y - y₀‖ * ‖x₀‖ < ε / 6 := by
        calc
          ‖y - y₀‖ * ‖x₀‖ ≤ δ2 * ‖x₀‖ := mul_le_mul_of_nonneg_right hy0'.le (norm_nonneg _)
          _ < δ2 * (‖x₀‖ + 1) := mul_lt_mul_of_pos_left (by linarith) hδ2
          _ = ε / 6 := by unfold δ2; field_simp
      exact (norm_add_le _ _).trans_lt (by linarith)
    calc
      dist (inner ℂ y (T (φ m) x)) (inner ℂ y (T (φ n) x))
        ≤ dist (inner ℂ y (T (φ m) x)) (inner ℂ y₀ (T (φ m) x₀)) +
            dist (inner ℂ y₀ (T (φ m) x₀)) (inner ℂ y₀ (T (φ n) x₀)) +
            dist (inner ℂ y₀ (T (φ n) x₀)) (inner ℂ y (T (φ n) x)) := by
          linarith [dist_triangle (inner ℂ y (T (φ m) x)) (inner ℂ y₀ (T (φ m) x₀))
              (inner ℂ y (T (φ n) x)),
            dist_triangle (inner ℂ y₀ (T (φ m) x₀)) (inner ℂ y₀ (T (φ n) x₀))
              (inner ℂ y (T (φ n) x))]
      _ < ε / 3 + ε / 3 + ε / 3 := by
          have h1 := happrox m
          have h2 := hN m hm n hn
          have h3 : dist (inner ℂ y₀ (T (φ n) x₀)) (inner ℂ y (T (φ n) x)) < ε / 3 := by
            rw [dist_comm]; exact happrox n
          linarith
      _ = ε := by ring
  choose B hB using fun x y => cauchySeq_tendsto_of_complete (hall_cauchy x y)
  have hB_bound : ∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖ := by
    intro x y
    have hnorm : Tendsto (fun k => ‖inner ℂ y (T (φ k) x)‖) atTop (𝓝 ‖B x y‖) :=
      (continuous_norm.tendsto _).comp (hB x y)
    refine le_of_tendsto hnorm (Eventually.of_forall fun k => ?_)
    calc
      ‖inner ℂ y (T (φ k) x)‖ ≤ ‖y‖ * ‖T (φ k) x‖ := norm_inner_le_norm _ _
      _ ≤ ‖y‖ * (‖T (φ k)‖ * ‖x‖) := mul_le_mul_of_nonneg_left ((T (φ k)).le_opNorm _) (norm_nonneg _)
      _ ≤ ‖y‖ * (1 * ‖x‖) := by gcongr; exact hT (φ k)
      _ = ‖x‖ * ‖y‖ := by ring
  let functional (x : Lp ℂ 2 μ) : StrongDual ℂ (Lp ℂ 2 μ) :=
    LinearMap.mkContinuous
      { toFun := fun y => starRingEnd ℂ (B x y)
        map_add' := fun y₁ y₂ => by
          have h1 : Tendsto (fun k => inner ℂ (y₁ + y₂) (T (φ k) x)) atTop
              (𝓝 (B x y₁ + B x y₂)) := by
            simpa only [inner_add_left] using (hB x y₁).add (hB x y₂)
          rw [tendsto_nhds_unique (hB x (y₁ + y₂)) h1, map_add]
        map_smul' := fun c y => by
          have h1 : Tendsto (fun k => inner ℂ (c • y) (T (φ k) x)) atTop
              (𝓝 (starRingEnd ℂ c * B x y)) := by
            simpa only [inner_smul_left] using tendsto_const_nhds.mul (hB x y)
          rw [tendsto_nhds_unique (hB x (c • y)) h1, map_mul, RingHomCompTriple.comp_apply]
          simp }
      ‖x‖ (fun y => by
        change ‖starRingEnd ℂ (B x y)‖ ≤ ‖x‖ * ‖y‖
        rw [RCLike.norm_conj]
        exact hB_bound x y)
  let Ufun (x : Lp ℂ 2 μ) : Lp ℂ 2 μ := (InnerProductSpace.toDual ℂ (Lp ℂ 2 μ)).symm (functional x)
  have hU_inner : ∀ x y, inner ℂ y (Ufun x) = B x y := fun x y => by
    have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (E := Lp ℂ 2 μ)
      (y := functional x) (x := y)
    have h' : inner ℂ (Ufun x) y = starRingEnd ℂ (B x y) := h
    rw [← inner_conj_symm, h']
    simp
  have hU_norm : ∀ x, ‖Ufun x‖ ≤ ‖x‖ := fun x => by
    calc
      ‖Ufun x‖ = ‖functional x‖ := (InnerProductSpace.toDual ℂ (Lp ℂ 2 μ)).symm.norm_map _
      _ ≤ ‖x‖ := LinearMap.mkContinuous_norm_le _ (norm_nonneg x) _
  let U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
    LinearMap.mkContinuous
      { toFun := Ufun
        map_add' := fun x₁ x₂ => by
          apply ext_inner_left ℂ
          intro y
          rw [inner_add_right, hU_inner, hU_inner, hU_inner]
          have h1 : Tendsto (fun k => inner ℂ y (T (φ k) (x₁ + x₂))) atTop
              (𝓝 (B x₁ y + B x₂ y)) := by
            simpa only [map_add, inner_add_right] using (hB x₁ y).add (hB x₂ y)
          exact tendsto_nhds_unique (hB (x₁ + x₂) y) h1
        map_smul' := fun c x => by
          apply ext_inner_left ℂ
          intro y
          simp only [RingHom.id_apply, inner_smul_right, hU_inner]
          have h1 : Tendsto (fun k => inner ℂ y (T (φ k) (c • x))) atTop
              (𝓝 (c * B x y)) := by
            simpa only [map_smul, inner_smul_right] using tendsto_const_nhds.mul (hB x y)
          exact tendsto_nhds_unique (hB (c • x) y) h1 }
      1 (fun x => by rw [one_mul]; exact hU_norm x)
  refine ⟨φ, U, hφ, LinearMap.mkContinuous_norm_le _ zero_le_one _, fun x y => ?_⟩
  change Tendsto (fun k => inner ℂ y (T (φ k) x)) atTop (𝓝 (inner ℂ y (Ufun x)))
  rw [hU_inner]
  exact hB x y

/-! ## Part 5: Modular Polar Decomposition & Vector Realization -/

private lemma comm_mul {A B : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hA : A ∈ commAlg (rightOp μ)) (hB : B ∈ commAlg (rightOp μ)) :
    A * B ∈ commAlg (rightOp μ) := by
  intro g
  calc
    A * B * rightOp μ g = A * (B * rightOp μ g) := mul_assoc _ _ _
    _ = A * (rightOp μ g * B) := by rw [hB g]
    _ = A * rightOp μ g * B := (mul_assoc _ _ _).symm
    _ = rightOp μ g * A * B := by rw [hA g]
    _ = rightOp μ g * (A * B) := mul_assoc _ _ _

private lemma comm_one : (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) ∈ commAlg (rightOp μ) :=
  fun g => by simp

private lemma exists_maximizer
    (ξ₁ η₁ ξ₂ η₂ : Lp ℂ 2 μ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let Φ : (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) →ₗ[ℂ] ℂ :=
      { toFun := fun T => (a : ℂ) * inner ℂ η₁ (T ξ₁) + (b : ℂ) * inner ℂ η₂ (T ξ₂)
        map_add' := fun _ _ => by simp [inner_add_right, mul_add]; ring
        map_smul' := fun _ _ => by simp [inner_smul_right]; ring }
    ∃ (Mval : ℝ) (U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ),
      0 ≤ Mval ∧ Mval ≤ a * (‖ξ₁‖ * ‖η₁‖) + b * (‖ξ₂‖ * ‖η₂‖) ∧
      U ∈ commAlg (rightOp μ) ∧ ‖U‖ ≤ 1 ∧ Φ U = (Mval : ℂ) ∧
      ∀ T ∈ commAlg (rightOp μ), ‖Φ T‖ ≤ Mval * ‖T‖ := by
  classical
  let H := Lp ℂ 2 μ
  let M : Submodule ℂ (H →L[ℂ] H) := commAlg (rightOp μ)
  let Φ : (H →L[ℂ] H) →ₗ[ℂ] ℂ :=
    { toFun := fun T => (a : ℂ) * inner ℂ η₁ (T ξ₁) + (b : ℂ) * inner ℂ η₂ (T ξ₂)
      map_add' := fun _ _ => by simp [inner_add_right, mul_add]; ring
      map_smul' := fun _ _ => by simp [inner_smul_right]; ring }
  let Bnd : ℝ := a * (‖ξ₁‖ * ‖η₁‖) + b * (‖ξ₂‖ * ‖η₂‖)
  have hBnd_nn : 0 ≤ Bnd := by positivity
  have hΦ_bound : ∀ T : H →L[ℂ] H, ‖Φ T‖ ≤ Bnd * ‖T‖ := by
    intro T
    change ‖(a : ℂ) * inner ℂ η₁ (T ξ₁) + (b : ℂ) * inner ℂ η₂ (T ξ₂)‖ ≤ Bnd * ‖T‖
    have h1 : ‖(a : ℂ) * inner ℂ η₁ (T ξ₁)‖ ≤ a * (‖ξ₁‖ * ‖η₁‖) * ‖T‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
      have hi : ‖inner ℂ η₁ (T ξ₁)‖ ≤ ‖η₁‖ * (‖T‖ * ‖ξ₁‖) :=
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _))
      nlinarith
    have h2 : ‖(b : ℂ) * inner ℂ η₂ (T ξ₂)‖ ≤ b * (‖ξ₂‖ * ‖η₂‖) * ‖T‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb]
      have hi : ‖inner ℂ η₂ (T ξ₂)‖ ≤ ‖η₂‖ * (‖T‖ * ‖ξ₂‖) :=
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _))
      nlinarith
    exact (norm_add_le _ _).trans (by dsimp only [Bnd]; linarith)
  let SM : Set (H →L[ℂ] H) := {T | T ∈ M ∧ ‖T‖ ≤ 1}
  let vals : Set ℝ := (fun T => (Φ T).re) '' SM
  have hSM_zero : (0 : H →L[ℂ] H) ∈ SM := ⟨M.zero_mem, by simp⟩
  have hvals_ne : vals.Nonempty := ⟨0, 0, hSM_zero, by simp⟩
  have hvals_bdd : BddAbove vals := by
    refine ⟨Bnd, ?_⟩
    rintro _ ⟨T, ⟨_, hTn⟩, rfl⟩
    exact ((Complex.re_le_norm _).trans (hΦ_bound T)).trans
      ((mul_le_mul_of_nonneg_left hTn hBnd_nn).trans (le_of_eq (mul_one _)))
  let Mval : ℝ := sSup vals
  have hMval_nonneg : 0 ≤ Mval := le_csSup hvals_bdd ⟨0, hSM_zero, by simp⟩
  have hMval_le : Mval ≤ Bnd := csSup_le hvals_ne (by
    rintro _ ⟨T, ⟨_, hTn⟩, rfl⟩
    exact ((Complex.re_le_norm _).trans (hΦ_bound T)).trans
      ((mul_le_mul_of_nonneg_left hTn hBnd_nn).trans (le_of_eq (mul_one _))))
  have hΦ_le_Mval : ∀ T ∈ M, ‖Φ T‖ ≤ Mval * ‖T‖ := by
    intro T hTM
    by_cases hT0 : T = 0
    · simp [hT0]
    by_cases hΦ0 : Φ T = 0
    · rw [hΦ0, norm_zero]
      exact mul_nonneg hMval_nonneg (norm_nonneg T)
    let c : ℂ := starRingEnd ℂ (Φ T) / (‖Φ T‖ * ‖T‖ : ℂ)
    have hnorm_c : ‖c‖ = ‖T‖⁻¹ := by
      have h1 : ‖Φ T‖ ≠ 0 := norm_ne_zero_iff.mpr hΦ0
      have h2 : ‖T‖ ≠ 0 := norm_ne_zero_iff.mpr hT0
      unfold c
      rw [norm_div, RCLike.norm_conj, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (norm_nonneg _)]
      field_simp
    have hcT_mem : c • T ∈ SM := by
      refine ⟨M.smul_mem c hTM, ?_⟩
      rw [norm_smul, hnorm_c, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hT0)]
    have hle : (Φ (c • T)).re ≤ Mval := le_csSup hvals_bdd ⟨c • T, hcT_mem, rfl⟩
    have hval : Φ (c • T) = ((‖Φ T‖ / ‖T‖ : ℝ) : ℂ) := by
      rw [map_smul, smul_eq_mul]
      unfold c
      have h1 : (‖Φ T‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hΦ0
      have h2 : (‖T‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hT0
      have hmul : starRingEnd ℂ (Φ T) * Φ T = ((‖Φ T‖ : ℂ) ^ 2) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      push_cast
      field_simp [h1, h2]
      linear_combination hmul
    rw [hval, Complex.ofReal_re, div_le_iff₀ (norm_pos_iff.mpr hT0)] at hle
    exact hle
  have hex_seq : ∀ n : ℕ, ∃ T ∈ SM, Mval - 1 / ((n : ℝ) + 1) < (Φ T).re := by
    intro n
    have hlt : Mval - 1 / ((n : ℝ) + 1) < Mval := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨r, ⟨T, hTSM, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hvals_ne hlt
    exact ⟨T, hTSM, hr⟩
  choose Tseq hTseq_mem hTseq_gt using hex_seq
  obtain ⟨φ, U, hφ, hUnorm, hWOT⟩ := exists_wot_limit μ Tseq (fun n => (hTseq_mem n).2)
  have hUM : U ∈ M := by
    intro g
    ext1 x
    apply ext_inner_left ℂ
    intro y
    have h1 : Tendsto (fun k => inner ℂ y (Tseq (φ k) (rightOp μ g x))) atTop
        (𝓝 (inner ℂ y (U (rightOp μ g x)))) := hWOT (rightOp μ g x) y
    have h2 : Tendsto (fun k => inner ℂ (rightOp μ g⁻¹ y) (Tseq (φ k) x)) atTop
        (𝓝 (inner ℂ (rightOp μ g⁻¹ y) (U x))) := hWOT x (rightOp μ g⁻¹ y)
    have heq : (fun k => inner ℂ y (Tseq (φ k) (rightOp μ g x))) =
        (fun k => inner ℂ (rightOp μ g⁻¹ y) (Tseq (φ k) x)) := by
      funext k
      have hc := congrArg (fun S : H →L[ℂ] H => S x) ((hTseq_mem (φ k)).1 g)
      change inner ℂ y ((Tseq (φ k) * rightOp μ g) x) = _
      rw [hc]
      change inner ℂ y (rightOp μ g (Tseq (φ k) x)) = _
      rw [← ContinuousLinearMap.adjoint_inner_left, rightOp_adjoint]
    rw [heq] at h1
    have hlim := tendsto_nhds_unique h1 h2
    change inner ℂ y (U (rightOp μ g x)) = inner ℂ y (rightOp μ g (U x))
    rw [← ContinuousLinearMap.adjoint_inner_left (rightOp μ g), rightOp_adjoint]
    exact hlim
  have hΦ_tend : Tendsto (fun k => Φ (Tseq (φ k))) atTop (𝓝 (Φ U)) :=
    (tendsto_const_nhds.mul (hWOT ξ₁ η₁)).add (tendsto_const_nhds.mul (hWOT ξ₂ η₂))
  have hΦU_re : (Φ U).re = Mval := by
    apply le_antisymm
    · exact le_csSup hvals_bdd ⟨U, ⟨hUM, hUnorm⟩, rfl⟩
    · have h1 : Tendsto (fun k => (Φ (Tseq (φ k))).re) atTop (𝓝 (Φ U).re) :=
        (Complex.continuous_re.tendsto _).comp hΦ_tend
      have h2 : Tendsto (fun k => Mval - 1 / ((φ k : ℝ) + 1)) atTop (𝓝 (Mval - 0)) := by
        refine tendsto_const_nhds.sub ?_
        have hnat : Tendsto (fun k => (φ k : ℝ) + 1) atTop atTop :=
          (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_add tendsto_const_nhds
        exact tendsto_const_nhds.div_atTop hnat
      rw [sub_zero] at h2
      exact le_of_tendsto_of_tendsto h2 h1 (Eventually.of_forall fun k => (hTseq_gt (φ k)).le)
  have hΦU : Φ U = (Mval : ℂ) := by
    have hnormU : ‖Φ U‖ ≤ Mval := (hΦ_le_Mval U hUM).trans
      ((mul_le_mul_of_nonneg_left hUnorm hMval_nonneg).trans (le_of_eq (mul_one _)))
    have him0 : (Φ U).im = 0 := by
      have hsq : (Φ U).re ^ 2 + (Φ U).im ^ 2 ≤ Mval ^ 2 := by
        have hn : (Φ U).re ^ 2 + (Φ U).im ^ 2 = ‖Φ U‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [hn]
        exact pow_le_pow_left₀ (norm_nonneg _) hnormU 2
      rw [hΦU_re] at hsq
      nlinarith
    exact Complex.ext hΦU_re him0
  exact ⟨Mval, U, hMval_nonneg, hMval_le, hUM, hUnorm, hΦU, hΦ_le_Mval⟩

private lemma omega_pos
    (Φ : (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) →ₗ[ℂ] ℂ)
    {Mval : ℝ} (hMpos : 0 < Mval)
    {U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hUM : U ∈ commAlg (rightOp μ)) (hUnorm : ‖U‖ ≤ 1)
    (hΦU : Φ U = (Mval : ℂ))
    (hΦ_le : ∀ T ∈ commAlg (rightOp μ), ‖Φ T‖ ≤ Mval * ‖T‖) :
    ∀ T ∈ commAlg (rightOp μ),
      (Φ (ContinuousLinearMap.adjoint T * T * U)).im = 0 ∧
      0 ≤ (Φ (ContinuousLinearMap.adjoint T * T * U)).re := by
  let H := Lp ℂ 2 μ
  let M : Submodule ℂ (H →L[ℂ] H) := commAlg (rightOp μ)
  let ω : (H →L[ℂ] H) →ₗ[ℂ] ℂ :=
    { toFun := fun T => Φ (T * U)
      map_add' := fun _ _ => by rw [add_mul, map_add]
      map_smul' := fun _ _ => by rw [smul_mul_assoc, map_smul]; rfl }
  have hω_le : ∀ T ∈ M, ‖ω T‖ ≤ Mval * ‖T‖ := fun T hT => by
    calc
      ‖Φ (T * U)‖ ≤ Mval * ‖T * U‖ := hΦ_le (T * U) (comm_mul μ hT hUM)
      _ ≤ Mval * (‖T‖ * ‖U‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) hMpos.le
      _ ≤ Mval * (‖T‖ * 1) := by gcongr
      _ = Mval * ‖T‖ := by ring
  have hω_sa_im : ∀ A ∈ M, ContinuousLinearMap.adjoint A = A → (ω A).im = 0 := by
    intro A hAM hAsa
    have hnorm_it : ∀ t : ℝ, ‖(1 : H →L[ℂ] H) + ((t : ℂ) * Complex.I) • A‖ ^ 2 ≤
        1 + t ^ 2 * ‖A‖ ^ 2 := by
      intro t
      have hbd : ‖(1 : H →L[ℂ] H) + ((t : ℂ) * Complex.I) • A‖ ≤
          Real.sqrt (1 + t ^ 2 * ‖A‖ ^ 2) := by
        refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
        have hsq : ‖((1 : H →L[ℂ] H) + ((t : ℂ) * Complex.I) • A) x‖ ^ 2 ≤
            (1 + t ^ 2 * ‖A‖ ^ 2) * ‖x‖ ^ 2 := by
          change ‖x + ((t : ℂ) * Complex.I) • A x‖ ^ 2 ≤ _
          rw [norm_add_sq_complex]
          have hcross : (inner ℂ x (((t : ℂ) * Complex.I) • A x)).re = 0 := by
            rw [inner_smul_right]
            have hA_im : (inner ℂ x (A x)).im = 0 := by
              have h := ContinuousLinearMap.adjoint_inner_left A x x
              rw [hAsa, ← inner_conj_symm] at h
              have him := congrArg Complex.im h
              simp only [Complex.conj_im] at him
              linarith
            simp [Complex.mul_re, hA_im]
          rw [hcross, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_I, mul_one, mul_pow, sq_abs]
          have hAx : ‖A x‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖x‖ ^ 2 := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2
          nlinarith [sq_nonneg t]
        have hsqrt : (Real.sqrt (1 + t ^ 2 * ‖A‖ ^ 2) * ‖x‖) ^ 2 =
            (1 + t ^ 2 * ‖A‖ ^ 2) * ‖x‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
        exact le_of_sq_le_sq_nonneg (hsqrt.symm ▸ hsq) (by positivity)
      calc
        ‖(1 : H →L[ℂ] H) + ((t : ℂ) * Complex.I) • A‖ ^ 2
          ≤ Real.sqrt (1 + t ^ 2 * ‖A‖ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbd 2
        _ = 1 + t ^ 2 * ‖A‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hineq : ∀ t : ℝ, -2 * Mval * t * (ω A).im ≤
        t ^ 2 * (Mval ^ 2 * ‖A‖ ^ 2 - ‖ω A‖ ^ 2) := by
      intro t
      have hmem : (1 : H →L[ℂ] H) + ((t : ℂ) * Complex.I) • A ∈ M :=
        M.add_mem (comm_one μ) (M.smul_mem _ hAM)
      have h1 := hω_le _ hmem
      have hsq : ‖ω ((1 : H →L[ℂ] H) + ((t : ℂ) * Complex.I) • A)‖ ^ 2 ≤
          Mval ^ 2 * (1 + t ^ 2 * ‖A‖ ^ 2) := by
        calc
          ‖ω ((1 : H →L[ℂ] H) + ((t : ℂ) * Complex.I) • A)‖ ^ 2
            ≤ (Mval * ‖(1 : H →L[ℂ] H) + ((t : ℂ) * Complex.I) • A‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ = Mval ^ 2 * ‖(1 : H →L[ℂ] H) + ((t : ℂ) * Complex.I) • A‖ ^ 2 := mul_pow _ _ _
          _ ≤ Mval ^ 2 * (1 + t ^ 2 * ‖A‖ ^ 2) :=
                mul_le_mul_of_nonneg_left (hnorm_it t) (sq_nonneg _)
      have hval : ω ((1 : H →L[ℂ] H) + ((t : ℂ) * Complex.I) • A) =
          (Mval : ℂ) + ((t : ℂ) * Complex.I) * ω A := by
        rw [map_add, map_smul, smul_eq_mul]
        change Φ (1 * U) + _ = _
        rw [one_mul, hΦU]
      rw [hval, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq
      have hre : ((Mval : ℂ) + (t : ℂ) * Complex.I * ω A).re = Mval - t * (ω A).im := by
        simp [Complex.mul_re]; ring
      have him : ((Mval : ℂ) + (t : ℂ) * Complex.I * ω A).im = t * (ω A).re := by
        simp [Complex.mul_im]
      rw [hre, him] at hsq
      have hnsq : ‖ω A‖ ^ 2 = (ω A).re ^ 2 + (ω A).im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      nlinarith
    by_contra hne
    let K : ℝ := |Mval ^ 2 * ‖A‖ ^ 2 - ‖ω A‖ ^ 2| + 1
    have hKpos : 0 < K := by positivity
    let t : ℝ := -Mval * (ω A).im / K
    have h := hineq t
    have hle : t ^ 2 * (Mval ^ 2 * ‖A‖ ^ 2 - ‖ω A‖ ^ 2) ≤ t ^ 2 * K :=
      mul_le_mul_of_nonneg_left
        (by unfold K; linarith [le_abs_self (Mval ^ 2 * ‖A‖ ^ 2 - ‖ω A‖ ^ 2)]) (sq_nonneg t)
    have hbad : -2 * Mval * t * (ω A).im ≤ t ^ 2 * K := h.trans hle
    have hcalc : -2 * Mval * t * (ω A).im - t ^ 2 * K = (Mval * (ω A).im) ^ 2 / K := by
      unfold t
      field_simp [hKpos.ne']
      ring
    have hpos : 0 < (Mval * (ω A).im) ^ 2 / K :=
      div_pos (sq_pos_of_ne_zero (mul_ne_zero hMpos.ne' hne)) hKpos
    linarith
  intro T hTM
  let B : H →L[ℂ] H := ContinuousLinearMap.adjoint T * T
  have hBM : B ∈ M := comm_mul μ (comm_adjoint μ hTM) hTM
  have hBsa : ContinuousLinearMap.adjoint B = B := by
    simp only [B, adjoint_mul, ContinuousLinearMap.adjoint_adjoint]
  refine ⟨hω_sa_im B hBM hBsa, ?_⟩
  let s : ℝ := ‖B‖ + 1
  have hs : 0 < s := by positivity
  let A : H →L[ℂ] H := ((s⁻¹ : ℝ) : ℂ) • B
  have hAM : A ∈ M := M.smul_mem _ hBM
  have hAsa : ContinuousLinearMap.adjoint A = A := by
    simp only [A, map_smulₛₗ, Complex.conj_ofReal, hBsa]
  have hApos : ∀ x, 0 ≤ (inner ℂ x (A x)).re := fun x => by
    change 0 ≤ (inner ℂ x (((s⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.adjoint T (T x))).re
    rw [inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, ContinuousLinearMap.adjoint_inner_right, inner_self_re]
    positivity
  have hAnorm : ‖A‖ ≤ 1 := by
    simp only [A, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
    rw [inv_mul_le_iff₀ hs]
    unfold s; linarith
  have h1A : ‖(1 : H →L[ℂ] H) - A‖ ≤ 1 := norm_one_sub_le_one hAsa hApos hAnorm
  have h1AM : (1 : H →L[ℂ] H) - A ∈ M := M.sub_mem (comm_one μ) hAM
  have hle : (ω ((1 : H →L[ℂ] H) - A)).re ≤ Mval :=
    ((Complex.re_le_norm _).trans (hω_le _ h1AM)).trans
      ((mul_le_mul_of_nonneg_left h1A hMpos.le).trans (le_of_eq (mul_one _)))
  have hω1 : ω 1 = (Mval : ℂ) := by change Φ (1 * U) = _; rw [one_mul, hΦU]
  rw [map_sub, hω1, Complex.sub_re, Complex.ofReal_re] at hle
  have hAre : (ω A).re = s⁻¹ * (ω B).re := by
    simp only [A, map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  rw [hAre] at hle
  have hBnn : 0 ≤ (ω B).re := nonneg_of_mul_nonneg_right (by linarith) (inv_pos.mpr hs)
  exact hBnn

private lemma phi_mul_DU_re_eq_zero
    (Φ : (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) →ₗ[ℂ] ℂ)
    {Mval : ℝ} (hMpos : 0 < Mval)
    {U DU T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hUM : U ∈ commAlg (rightOp μ)) (hDUM : DU ∈ commAlg (rightOp μ))
    (hTM : T ∈ commAlg (rightOp μ)) (hTn : ‖T‖ ≤ 1)
    (hDU_sa : ContinuousLinearMap.adjoint DU = DU)
    (hDU_sq : DU * DU = 1 - ContinuousLinearMap.adjoint U * U)
    (hΦU : Φ U = (Mval : ℂ))
    (hΦ_le : ∀ S ∈ commAlg (rightOp μ), ‖Φ S‖ ≤ Mval * ‖S‖) :
    (Φ (T * DU)).re = 0 := by
  let H := Lp ℂ 2 μ
  let M : Submodule ℂ (H →L[ℂ] H) := commAlg (rightOp μ)
  have hcircle : ∀ t : ℝ,
      ‖(((1 - t ^ 2) / (1 + t ^ 2) : ℝ) : ℂ) • U +
        (((2 * t) / (1 + t ^ 2) : ℝ) : ℂ) • (T * DU)‖ ≤ 1 := by
    intro t
    set c1 : ℝ := (1 - t ^ 2) / (1 + t ^ 2)
    set s1 : ℝ := (2 * t) / (1 + t ^ 2)
    have hcs : c1 ^ 2 + s1 ^ 2 = 1 := by
      have hd : 1 + t ^ 2 ≠ 0 := by positivity
      change ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 + ((2 * t) / (1 + t ^ 2)) ^ 2 = 1
      field_simp [hd]; ring
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    have hpyth : ‖U x‖ ^ 2 + ‖DU x‖ ^ 2 = ‖x‖ ^ 2 := by
      have h1 : ‖DU x‖ ^ 2 = (inner ℂ x ((DU * DU) x)).re := by
        change ‖DU x‖ ^ 2 = (inner ℂ x (DU (DU x))).re
        rw [← ContinuousLinearMap.adjoint_inner_left, hDU_sa, inner_self_re]
      rw [h1, hDU_sq]
      change ‖U x‖ ^ 2 + (inner ℂ x (x - ContinuousLinearMap.adjoint U (U x))).re = ‖x‖ ^ 2
      rw [inner_sub_right, Complex.sub_re, inner_self_re,
        ContinuousLinearMap.adjoint_inner_right, inner_self_re]
      ring
    have htri : ‖((c1 : ℂ) • U + (s1 : ℂ) • (T * DU)) x‖ ≤
        |c1| * ‖U x‖ + |s1| * ‖DU x‖ := by
      change ‖(c1 : ℂ) • U x + (s1 : ℂ) • T (DU x)‖ ≤ _
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      have hTDU : ‖T (DU x)‖ ≤ ‖DU x‖ :=
        (T.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hTn)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hTDU (abs_nonneg s1))
    have hsq : (|c1| * ‖U x‖ + |s1| * ‖DU x‖) ^ 2 ≤ ‖x‖ ^ 2 := by
      have hid : (|c1| * ‖U x‖ + |s1| * ‖DU x‖) ^ 2 +
          (|c1| * ‖DU x‖ - |s1| * ‖U x‖) ^ 2 =
          (|c1| ^ 2 + |s1| ^ 2) * (‖U x‖ ^ 2 + ‖DU x‖ ^ 2) := by ring
      rw [sq_abs, sq_abs, hcs, hpyth, one_mul] at hid
      linarith [sq_nonneg (|c1| * ‖DU x‖ - |s1| * ‖U x‖)]
    exact htri.trans (le_of_sq_le_sq_nonneg hsq (norm_nonneg x))
  set r : ℝ := (Φ (T * DU)).re
  have hineq : ∀ t : ℝ, 2 * t * r ≤ 2 * t ^ 2 * Mval := by
    intro t
    have hd : (0 : ℝ) < 1 + t ^ 2 := by positivity
    let X := (((1 - t ^ 2) / (1 + t ^ 2) : ℝ) : ℂ) • U +
      (((2 * t) / (1 + t ^ 2) : ℝ) : ℂ) • (T * DU)
    have hXM : X ∈ M :=
      M.add_mem (M.smul_mem _ hUM) (M.smul_mem _ (comm_mul μ hTM hDUM))
    have hle : (Φ X).re ≤ Mval :=
      ((Complex.re_le_norm _).trans (hΦ_le X hXM)).trans
        ((mul_le_mul_of_nonneg_left (hcircle t) hMpos.le).trans (le_of_eq (mul_one _)))
    have hreX : (Φ X).re =
        (1 - t ^ 2) / (1 + t ^ 2) * Mval + (2 * t) / (1 + t ^ 2) * r := by
      simp only [X, map_add, map_smul, smul_eq_mul, hΦU, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, r]
    rw [hreX] at hle
    have hmul := mul_le_mul_of_nonneg_right hle hd.le
    have hsimp : ((1 - t ^ 2) / (1 + t ^ 2) * Mval +
        (2 * t) / (1 + t ^ 2) * r) * (1 + t ^ 2) =
        (1 - t ^ 2) * Mval + 2 * t * r := by
      field_simp [hd.ne']
    rw [hsimp] at hmul
    linarith
  have hspec := hineq (r / (2 * Mval))
  have h2M : (0 : ℝ) < 2 * Mval := by linarith
  have hcalc : 2 * (r / (2 * Mval)) * r - 2 * (r / (2 * Mval)) ^ 2 * Mval =
      r ^ 2 / (2 * Mval) := by
    field_simp [hMpos.ne']; ring
  have hle0 : r ^ 2 / (2 * Mval) ≤ 0 := by linarith
  have hsq0 : r ^ 2 ≤ 0 := by
    have := mul_le_mul_of_nonneg_right hle0 h2M.le
    rwa [div_mul_cancel₀ _ h2M.ne', zero_mul] at this
  nlinarith

private lemma phi_polar
    (Φ : (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) →ₗ[ℂ] ℂ)
    {Mval : ℝ} (hMpos : 0 < Mval)
    {U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hUM : U ∈ commAlg (rightOp μ)) (hUnorm : ‖U‖ ≤ 1)
    (hΦU : Φ U = (Mval : ℂ))
    (hΦ_le : ∀ T ∈ commAlg (rightOp μ), ‖Φ T‖ ≤ Mval * ‖T‖) :
    ∀ S ∈ commAlg (rightOp μ),
      Φ S = Φ (S * ContinuousLinearMap.adjoint U * U) := by
  let H := Lp ℂ 2 μ
  let M : Submodule ℂ (H →L[ℂ] H) := commAlg (rightOp μ)
  have hUU_sa : ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint U * U) =
      ContinuousLinearMap.adjoint U * U := by
    simp only [adjoint_mul, ContinuousLinearMap.adjoint_adjoint]
  have h1UU_sa : ContinuousLinearMap.adjoint ((1 : H →L[ℂ] H) - ContinuousLinearMap.adjoint U * U) =
      (1 : H →L[ℂ] H) - ContinuousLinearMap.adjoint U * U := by
    simp only [map_sub, ContinuousLinearMap.adjoint_one, hUU_sa]
  have h1UU_pos : ∀ x : H,
      0 ≤ (inner ℂ x (((1 : H →L[ℂ] H) - ContinuousLinearMap.adjoint U * U) x)).re := by
    intro x
    change 0 ≤ (inner ℂ x (x - ContinuousLinearMap.adjoint U (U x))).re
    rw [inner_sub_right, Complex.sub_re, inner_self_re,
      ContinuousLinearMap.adjoint_inner_right, inner_self_re]
    have hUx : ‖U x‖ ≤ ‖x‖ := (U.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) hUnorm)
    nlinarith [norm_nonneg (U x), norm_nonneg x]
  have hUU_pos : ∀ x : H, 0 ≤ (inner ℂ x ((ContinuousLinearMap.adjoint U * U) x)).re := by
    intro x
    change 0 ≤ (inner ℂ x (ContinuousLinearMap.adjoint U (U x))).re
    rw [ContinuousLinearMap.adjoint_inner_right, inner_self_re]
    positivity
  have hUU_norm : ‖ContinuousLinearMap.adjoint U * U‖ ≤ 1 := by
    calc
      ‖ContinuousLinearMap.adjoint U * U‖
        ≤ ‖ContinuousLinearMap.adjoint U‖ * ‖U‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖U‖ * ‖U‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ 1 * 1 := mul_le_mul hUnorm hUnorm (norm_nonneg U) zero_le_one
      _ = 1 := one_mul 1
  have h1UU_norm : ‖(1 : H →L[ℂ] H) - ContinuousLinearMap.adjoint U * U‖ ≤ 1 :=
    norm_one_sub_le_one hUU_sa hUU_pos hUU_norm
  obtain ⟨DU, hDU_sa, hDU_sq, hDU_comm⟩ :=
    exists_opSqrt ((1 : H →L[ℂ] H) - ContinuousLinearMap.adjoint U * U)
      h1UU_sa h1UU_pos h1UU_norm
  have hDU_M : DU ∈ M := fun g =>
    (hDU_comm (rightOp μ g)
      (M.sub_mem (comm_one μ) (comm_mul μ (comm_adjoint μ hUM) hUM) g).symm).symm
  have hΦ_DU : ∀ T ∈ M, Φ (T * DU) = 0 := by
    intro T hTM
    by_cases hT0 : T = 0
    · simp [hT0]
    have hTn : 0 < ‖T‖ := norm_pos_iff.mpr hT0
    let T1 : H →L[ℂ] H := ((‖T‖⁻¹ : ℝ) : ℂ) • T
    have hT1M : T1 ∈ M := M.smul_mem _ hTM
    have hT1n : ‖T1‖ ≤ 1 := by
      simp only [T1, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hTn), inv_mul_cancel₀ hTn.ne', le_refl]
    have hre1 : (Φ (T1 * DU)).re = 0 :=
      phi_mul_DU_re_eq_zero μ Φ hMpos hUM hDU_M hT1M hT1n hDU_sa hDU_sq hΦU hΦ_le
    have him1 : (Φ (T1 * DU)).im = 0 := by
      have hiT1n : ‖Complex.I • T1‖ ≤ 1 := by
        rw [norm_smul, Complex.norm_I, one_mul]; exact hT1n
      have h := phi_mul_DU_re_eq_zero μ Φ hMpos hUM hDU_M (M.smul_mem _ hT1M) hiT1n
        hDU_sa hDU_sq hΦU hΦ_le
      rw [smul_mul_assoc, map_smul, smul_eq_mul, Complex.mul_re] at h
      simp at h
      exact h
    have h0 : Φ (T1 * DU) = 0 := Complex.ext hre1 him1
    rw [show T1 * DU = ((‖T‖⁻¹ : ℝ) : ℂ) • (T * DU) from smul_mul_assoc _ _ _,
      map_smul, smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left (by exact_mod_cast (inv_ne_zero hTn.ne'))
  intro S hSM
  have h0 : Φ (S * ((1 : H →L[ℂ] H) - ContinuousLinearMap.adjoint U * U)) = 0 := by
    rw [← hDU_sq, ← mul_assoc]
    exact hΦ_DU (S * DU) (comm_mul μ hSM hDU_M)
  rw [mul_sub, mul_one, map_sub, sub_eq_zero] at h0
  simpa only [mul_assoc] using h0

private lemma omega_conj
    (ω : (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) →ₗ[ℂ] ℂ)
    (hω_pos : ∀ T ∈ commAlg (rightOp μ),
      (ω (ContinuousLinearMap.adjoint T * T)).im = 0 ∧
      0 ≤ (ω (ContinuousLinearMap.adjoint T * T)).re) :
    ∀ A ∈ commAlg (rightOp μ), ∀ B ∈ commAlg (rightOp μ),
      ω (ContinuousLinearMap.adjoint B * A) =
        starRingEnd ℂ (ω (ContinuousLinearMap.adjoint A * B)) := by
  let M := commAlg (rightOp μ)
  intro A hAM B hBM
  have h1 := (hω_pos (A + B) (M.add_mem hAM hBM)).1
  have h2 := (hω_pos (A + Complex.I • B) (M.add_mem hAM (M.smul_mem _ hBM))).1
  have hA0 := (hω_pos A hAM).1
  have hB0 := (hω_pos B hBM).1
  have he1 : ω (ContinuousLinearMap.adjoint (A + B) * (A + B)) =
      ω (ContinuousLinearMap.adjoint A * A) + ω (ContinuousLinearMap.adjoint A * B) +
      ω (ContinuousLinearMap.adjoint B * A) + ω (ContinuousLinearMap.adjoint B * B) := by
    simp only [map_add, add_mul, mul_add]; abel
  have he2 : ω (ContinuousLinearMap.adjoint (A + Complex.I • B) * (A + Complex.I • B)) =
      ω (ContinuousLinearMap.adjoint A * A) + Complex.I * ω (ContinuousLinearMap.adjoint A * B) -
      Complex.I * ω (ContinuousLinearMap.adjoint B * A) + ω (ContinuousLinearMap.adjoint B * B) := by
    simp only [map_add, map_smulₛₗ, Complex.conj_I, RingHom.id_apply, add_mul, mul_add,
      smul_mul_assoc, mul_smul_comm, smul_eq_mul]
    have hterm : Complex.I * (-Complex.I * ω (ContinuousLinearMap.adjoint B * B)) =
        ω (ContinuousLinearMap.adjoint B * B) := by
      rw [← mul_assoc]; simp
    rw [hterm]
    ring
  rw [he1] at h1
  rw [he2] at h2
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    hA0, hB0, zero_mul, one_mul, zero_add, add_zero] at h1 h2
  exact Complex.ext (by simp; linarith) (by simp; linarith)

private lemma omega_cs
    (ω : (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) →ₗ[ℂ] ℂ)
    (hω_pos : ∀ T ∈ commAlg (rightOp μ),
      (ω (ContinuousLinearMap.adjoint T * T)).im = 0 ∧
      0 ≤ (ω (ContinuousLinearMap.adjoint T * T)).re) :
    ∀ A ∈ commAlg (rightOp μ), ∀ B ∈ commAlg (rightOp μ),
      ‖ω (ContinuousLinearMap.adjoint A * B)‖ ^ 2 ≤
        (ω (ContinuousLinearMap.adjoint A * A)).re *
          (ω (ContinuousLinearMap.adjoint B * B)).re := by
  let M := commAlg (rightOp μ)
  have hconj := omega_conj μ ω hω_pos
  intro A hAM B hBM
  by_cases h0 : ω (ContinuousLinearMap.adjoint A * B) = 0
  · rw [h0, norm_zero, sq, zero_mul]
    exact mul_nonneg (hω_pos A hAM).2 (hω_pos B hBM).2
  let u : ℂ := starRingEnd ℂ (ω (ContinuousLinearMap.adjoint A * B)) /
    (‖ω (ContinuousLinearMap.adjoint A * B)‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    unfold u
    rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h0)]
  set α : ℝ := (ω (ContinuousLinearMap.adjoint A * A)).re
  set β : ℝ := (ω (ContinuousLinearMap.adjoint B * B)).re
  set γ : ℝ := ‖ω (ContinuousLinearMap.adjoint A * B)‖
  have hquad : ∀ t : ℝ, 0 ≤ α + 2 * t * γ + t ^ 2 * β := by
    intro t
    have h := (hω_pos (A + ((t : ℂ) * u) • B) (M.add_mem hAM (M.smul_mem _ hBM))).2
    have hexp : ω (ContinuousLinearMap.adjoint (A + ((t : ℂ) * u) • B) *
          (A + ((t : ℂ) * u) • B)) =
        ω (ContinuousLinearMap.adjoint A * A) +
        ((t : ℂ) * u) * ω (ContinuousLinearMap.adjoint A * B) +
        starRingEnd ℂ ((t : ℂ) * u) * ω (ContinuousLinearMap.adjoint B * A) +
        (starRingEnd ℂ ((t : ℂ) * u) * ((t : ℂ) * u)) *
          ω (ContinuousLinearMap.adjoint B * B) := by
      simp only [map_add, map_smulₛₗ, RingHom.id_apply, add_mul, mul_add, smul_mul_assoc,
        mul_smul_comm, smul_eq_mul]
      ring
    rw [hexp] at h
    have huAB : u * ω (ContinuousLinearMap.adjoint A * B) = (γ : ℂ) := by
      unfold u
      have hne : (γ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h0
      rw [div_mul_eq_mul_div, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ hne]
    have huBA : starRingEnd ℂ u * ω (ContinuousLinearMap.adjoint B * A) = (γ : ℂ) := by
      rw [hconj A hAM B hBM, ← map_mul, huAB, Complex.conj_ofReal]
    have huu : starRingEnd ℂ u * u = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]
      norm_num
    have hre1 : (((t : ℂ) * u) * ω (ContinuousLinearMap.adjoint A * B)).re = t * γ := by
      rw [mul_assoc, huAB]; simp
    have hre2 : (starRingEnd ℂ ((t : ℂ) * u) * ω (ContinuousLinearMap.adjoint B * A)).re =
        t * γ := by
      rw [map_mul, Complex.conj_ofReal, mul_assoc, huBA]; simp
    have hre3 : ((starRingEnd ℂ ((t : ℂ) * u) * ((t : ℂ) * u)) *
        ω (ContinuousLinearMap.adjoint B * B)).re = t ^ 2 * β := by
      have htu : starRingEnd ℂ ((t : ℂ) * u) * ((t : ℂ) * u) = ((t ^ 2 : ℝ) : ℂ) := by
        rw [map_mul, Complex.conj_ofReal]
        calc
          (t : ℂ) * starRingEnd ℂ u * ((t : ℂ) * u) =
              (t : ℂ) * (t : ℂ) * (starRingEnd ℂ u * u) := by ring
          _ = (t : ℂ) * (t : ℂ) * 1 := by rw [huu]
          _ = ((t ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [htu, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simp only [Complex.add_re] at h
    rw [hre1, hre2, hre3] at h
    linarith
  have hAnn : 0 ≤ α := (hω_pos A hAM).2
  have hBnn : 0 ≤ β := (hω_pos B hBM).2
  have hγpos : 0 < γ := norm_pos_iff.mpr h0
  by_cases hB0 : β = 0
  · exfalso
    have h1 := hquad (-α / γ - 1)
    rw [hB0, mul_zero, add_zero] at h1
    have hcalc : α + 2 * (-α / γ - 1) * γ = -α - 2 * γ := by
      field_simp [hγpos.ne']; ring
    linarith
  have hBpos : 0 < β := lt_of_le_of_ne hBnn (Ne.symm hB0)
  have hspec := hquad (-γ / β)
  have hmul := mul_nonneg hspec hBpos.le
  have hsimp : (α + 2 * (-γ / β) * γ + (-γ / β) ^ 2 * β) * β = α * β - γ ^ 2 := by
    field_simp [hBpos.ne']; ring
  linarith

private lemma diag4_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x : H4 E) : diag4 (1 : E →L[ℂ] E) x = x :=
  WithLp.ofLp_injective 2 (funext fun _ => rfl)

private lemma diag4_mul_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A B : E →L[ℂ] E) (x : H4 E) : diag4 (A * B) x = diag4 A (diag4 B x) :=
  WithLp.ofLp_injective 2 (funext fun _ => rfl)

private lemma diag4_symm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A : E →L[ℂ] E) (u v : H4 E) :
    inner ℂ u (diag4 A v) = inner ℂ (diag4 (ContinuousLinearMap.adjoint A) u) v := by
  have hL : inner ℂ u (diag4 A v) = ∑ i : Fin 4, inner ℂ (ofH4 u i) (A (ofH4 v i)) :=
    PiLp.inner_apply (x := (u : PiLp 2 (fun _ : Fin 4 => E))) (y := (diag4 A v : PiLp 2 (fun _ : Fin 4 => E)))
  have hR : inner ℂ (diag4 (ContinuousLinearMap.adjoint A) u) v =
      ∑ i : Fin 4, inner ℂ (ContinuousLinearMap.adjoint A (ofH4 u i)) (ofH4 v i) :=
    PiLp.inner_apply (x := (diag4 (ContinuousLinearMap.adjoint A) u : PiLp 2 (fun _ : Fin 4 => E))) (y := (v : PiLp 2 (fun _ : Fin 4 => E)))
  rw [hL, hR]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (ContinuousLinearMap.adjoint_inner_left A (ofH4 v i) (ofH4 u i)).symm

end DiscreteGroup

section AbstractH4

private lemma exists_rep_op {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (ρ : (H →L[ℂ] H) →ₗ[ℂ] (E →L[ℂ] E))
    (M : Submodule ℂ (H →L[ℂ] H))
    (ω : (H →L[ℂ] H) →ₗ[ℂ] ℂ) (Z : E)
    (hω_pos : ∀ T ∈ M, 0 ≤ (ω (ContinuousLinearMap.adjoint T * T)).re)
    (hconj : ∀ A ∈ M, ∀ B ∈ M,
      ω (ContinuousLinearMap.adjoint B * A) =
        starRingEnd ℂ (ω (ContinuousLinearMap.adjoint A * B)))
    (hω_cs : ∀ A ∈ M, ∀ B ∈ M,
      ‖ω (ContinuousLinearMap.adjoint A * B)‖ ^ 2 ≤
        (ω (ContinuousLinearMap.adjoint A * A)).re *
          (ω (ContinuousLinearMap.adjoint B * B)).re)
    (hω_dom : ∀ T ∈ M, (ω (ContinuousLinearMap.adjoint T * T)).re ≤ ‖ρ T Z‖ ^ 2 / 2) :
    ∃ P : (repOrbit ρ M Z).topologicalClosure →L[ℂ] (repOrbit ρ M Z).topologicalClosure,
      (∀ x y, inner ℂ (P x) y = inner ℂ x (P y)) ∧
      (∀ z, 0 ≤ (inner ℂ z (P z)).re) ∧
      ‖P‖ ≤ 1 ∧
      ∀ (A B : H →L[ℂ] H) (hA : A ∈ M) (hB : B ∈ M),
        inner ℂ (⟨ρ A Z, Submodule.le_topologicalClosure _ ⟨A, hA, rfl⟩⟩ :
            (repOrbit ρ M Z).topologicalClosure)
          (P ⟨ρ B Z, Submodule.le_topologicalClosure _ ⟨B, hB, rfl⟩⟩) =
        ω (ContinuousLinearMap.adjoint A * B) := by
  classical
  have hω_norm_dom : ∀ A ∈ M, ∀ B ∈ M,
      ‖ω (ContinuousLinearMap.adjoint A * B)‖ ≤ (1 / 2 : ℝ) * ‖ρ A Z‖ * ‖ρ B Z‖ := by
    intro A hAM B hBM
    have hsq : ‖ω (ContinuousLinearMap.adjoint A * B)‖ ^ 2 ≤
        ((1 / 2 : ℝ) * ‖ρ A Z‖ * ‖ρ B Z‖) ^ 2 := by
      calc
        ‖ω (ContinuousLinearMap.adjoint A * B)‖ ^ 2
          ≤ (ω (ContinuousLinearMap.adjoint A * A)).re *
              (ω (ContinuousLinearMap.adjoint B * B)).re := hω_cs A hAM B hBM
        _ ≤ (‖ρ A Z‖ ^ 2 / 2) * (‖ρ B Z‖ ^ 2 / 2) :=
            mul_le_mul (hω_dom A hAM) (hω_dom B hBM) (hω_pos B hBM) (by positivity)
        _ = ((1 / 2 : ℝ) * ‖ρ A Z‖ * ‖ρ B Z‖) ^ 2 := by ring
    exact le_of_sq_le_sq_nonneg hsq (by positivity)
  have hwell_ω : ∀ {A₁ A₂ B₁ B₂ : H →L[ℂ] H}, A₁ ∈ M → A₂ ∈ M → B₁ ∈ M → B₂ ∈ M →
      ρ A₁ Z = ρ A₂ Z → ρ B₁ Z = ρ B₂ Z →
      ω (ContinuousLinearMap.adjoint A₁ * B₁) = ω (ContinuousLinearMap.adjoint A₂ * B₂) := by
    intro A₁ A₂ B₁ B₂ hA₁ hA₂ hB₁ hB₂ hAe hBe
    have hsub1 : ω (ContinuousLinearMap.adjoint (A₁ - A₂) * B₁) = 0 := by
      have h := hω_norm_dom (A₁ - A₂) (M.sub_mem hA₁ hA₂) B₁ hB₁
      rw [ρ.map_sub, FunLike.coe_sub, Pi.sub_apply, hAe, sub_self, norm_zero, mul_zero, zero_mul] at h
      exact norm_le_zero_iff.mp h
    have hsub2 : ω (ContinuousLinearMap.adjoint A₂ * (B₁ - B₂)) = 0 := by
      have h := hω_norm_dom A₂ hA₂ (B₁ - B₂) (M.sub_mem hB₁ hB₂)
      rw [ρ.map_sub, FunLike.coe_sub, Pi.sub_apply, hBe, sub_self, norm_zero, mul_zero] at h
      exact norm_le_zero_iff.mp h
    rw [map_sub, sub_mul, map_sub, sub_eq_zero] at hsub1
    rw [mul_sub, map_sub, sub_eq_zero] at hsub2
    exact hsub1.trans hsub2
  let orb0 : Submodule ℂ E := repOrbit ρ M Z
  let K0 : Submodule ℂ E := orb0.topologicalClosure
  have hK0_complete : CompleteSpace K0 := orb0.isClosed_topologicalClosure.completeSpace_coe
  let orb0K : Submodule ℂ K0 :=
    { carrier := {y : K0 | y.1 ∈ orb0}
      zero_mem' := orb0.zero_mem
      add_mem' := fun ha hb => orb0.add_mem ha hb
      smul_mem' := fun c _ ha => orb0.smul_mem c ha }
  have hd_orb0K : DenseRange orb0K.subtypeL := by
    intro ⟨y, hy⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨v, hv, hvy⟩ := Metric.mem_closure_iff.mp hy ε hε
    exact ⟨⟨v, Submodule.le_topologicalClosure orb0 hv⟩,
      ⟨⟨⟨v, Submodule.le_topologicalClosure orb0 hv⟩, hv⟩, rfl⟩, hvy⟩
  have hind_orb0K : IsUniformInducing orb0K.subtypeL :=
    orb0K.subtypeₗᵢ.isometry.isUniformInducing
  have hrep : ∀ y : orb0K, ∃ T : H →L[ℂ] H, T ∈ M ∧ ρ T Z = y.1.1 := fun y => y.2
  let pick (y : orb0K) : H →L[ℂ] H := Classical.choose (hrep y)
  have hpickM : ∀ y : orb0K, pick y ∈ M := fun y => (Classical.choose_spec (hrep y)).1
  have hpickEq : ∀ y : orb0K, ρ (pick y) Z = y.1.1 := fun y => (Classical.choose_spec (hrep y)).2
  let dualSub (x : orb0K) : orb0K →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun y => starRingEnd ℂ (ω (ContinuousLinearMap.adjoint (pick y) * pick x))
        map_add' := fun y₁ y₂ => by
          have heq : ρ (pick (y₁ + y₂)) Z = ρ (pick y₁ + pick y₂) Z := by
            rw [ρ.map_add, FunLike.coe_add, Pi.add_apply, hpickEq, hpickEq, hpickEq]; rfl
          have h1 := hwell_ω (hpickM (y₁ + y₂)) (M.add_mem (hpickM y₁) (hpickM y₂))
            (hpickM x) (hpickM x) heq rfl
          rw [h1, map_add, add_mul, map_add, map_add]
        map_smul' := fun c y => by
          have heq : ρ (pick (c • y)) Z = ρ (c • pick y) Z := by
            rw [ρ.map_smul, FunLike.coe_smul, Pi.smul_apply, hpickEq, hpickEq]; rfl
          have h1 := hwell_ω (hpickM (c • y)) (M.smul_mem c (hpickM y))
            (hpickM x) (hpickM x) heq rfl
          change starRingEnd ℂ (ω (ContinuousLinearMap.adjoint (pick (c • y)) * pick x)) =
            c * starRingEnd ℂ (ω (ContinuousLinearMap.adjoint (pick y) * pick x))
          rw [h1, ContinuousLinearMap.adjoint.map_smulₛₗ, smul_mul_assoc, ω.map_smul,
            smul_eq_mul, map_mul, starRingEnd_self_apply] }
      ((1 / 2 : ℝ) * ‖x.1‖) (fun y => by
        change ‖starRingEnd ℂ (ω (ContinuousLinearMap.adjoint (pick y) * pick x))‖ ≤ _
        rw [RCLike.norm_conj]
        have h := hω_norm_dom (pick y) (hpickM y) (pick x) (hpickM x)
        rw [hpickEq y, hpickEq x] at h
        change _ ≤ (1 / 2 : ℝ) * ‖x.1.1‖ * ‖y.1.1‖
        linarith)
  let P_on_orb0 (x : orb0K) : K0 :=
    (InnerProductSpace.toDual ℂ K0).symm ((dualSub x).extend orb0K.subtypeL)
  have hP_orb0_inner : ∀ (A B : H →L[ℂ] H) (hA : A ∈ M) (hB : B ∈ M),
      inner ℂ (⟨ρ A Z, Submodule.le_topologicalClosure orb0 ⟨A, hA, rfl⟩⟩ : K0)
        (P_on_orb0 ⟨⟨ρ B Z, Submodule.le_topologicalClosure orb0 ⟨B, hB, rfl⟩⟩, ⟨B, hB, rfl⟩⟩) =
      ω (ContinuousLinearMap.adjoint A * B) := by
    intro A B hA hB
    let xK : orb0K := ⟨⟨ρ B Z, Submodule.le_topologicalClosure orb0 ⟨B, hB, rfl⟩⟩, ⟨B, hB, rfl⟩⟩
    let yK : orb0K := ⟨⟨ρ A Z, Submodule.le_topologicalClosure orb0 ⟨A, hA, rfl⟩⟩, ⟨A, hA, rfl⟩⟩
    change inner ℂ yK.1 (P_on_orb0 xK) = _
    rw [← inner_conj_symm (𝕜 := ℂ) (E := K0)]
    have h2 : inner ℂ (P_on_orb0 xK) (orb0K.subtypeL yK) =
        starRingEnd ℂ (ω (ContinuousLinearMap.adjoint (pick yK) * pick xK)) := by
      dsimp only [P_on_orb0]
      rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.extend_eq _ hd_orb0K hind_orb0K yK]
      rfl
    rw [Submodule.subtypeL_apply] at h2
    rw [h2, hwell_ω (hpickM yK) hA (hpickM xK) hB (hpickEq yK) (hpickEq xK),
      starRingEnd_self_apply]
  have hP_orb0_norm : ∀ x : orb0K, ‖P_on_orb0 x‖ ≤ (1 / 2 : ℝ) * ‖x‖ := by
    intro x
    have hnorm_ext : ‖(dualSub x).extend orb0K.subtypeL‖ ≤ (1 / 2 : ℝ) * ‖x.1‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
      refine hd_orb0K.induction_on z
        (isClosed_le (continuous_norm.comp ((dualSub x).extend orb0K.subtypeL).continuous)
          (continuous_const.mul continuous_norm)) ?_
      intro y
      rw [(dualSub x).extend_eq hd_orb0K hind_orb0K y]
      change ‖starRingEnd ℂ (ω (ContinuousLinearMap.adjoint (pick y) * pick x))‖ ≤
        (1 / 2 : ℝ) * ‖x.1.1‖ * ‖y.1.1‖
      rw [RCLike.norm_conj]
      have h := hω_norm_dom (pick y) (hpickM y) (pick x) (hpickM x)
      rw [hpickEq y, hpickEq x] at h
      linarith
    change ‖(InnerProductSpace.toDual ℂ K0).symm ((dualSub x).extend orb0K.subtypeL)‖ ≤ _
    rw [(InnerProductSpace.toDual ℂ K0).symm.norm_map]
    exact hnorm_ext
  let P_sub : orb0K →L[ℂ] K0 :=
    LinearMap.mkContinuous
      { toFun := P_on_orb0
        map_add' := fun x₁ x₂ => by
          apply ext_inner_left ℂ
          intro z
          refine hd_orb0K.induction_on z
            (isClosed_eq (continuous_id.inner continuous_const)
              (continuous_id.inner continuous_const)) ?_
          intro y
          obtain ⟨A, hA, hAy⟩ := y.2
          obtain ⟨B₁, hB₁, hBx₁⟩ := x₁.2
          obtain ⟨B₂, hB₂, hBx₂⟩ := x₂.2
          have hy_eq : y.1 = ⟨ρ A Z, Submodule.le_topologicalClosure orb0 ⟨A, hA, rfl⟩⟩ :=
            Subtype.ext hAy.symm
          have hx1_eq : x₁ = ⟨⟨ρ B₁ Z, Submodule.le_topologicalClosure orb0 ⟨B₁, hB₁, rfl⟩⟩,
              ⟨B₁, hB₁, rfl⟩⟩ := Subtype.ext (Subtype.ext hBx₁.symm)
          have hx2_eq : x₂ = ⟨⟨ρ B₂ Z, Submodule.le_topologicalClosure orb0 ⟨B₂, hB₂, rfl⟩⟩,
              ⟨B₂, hB₂, rfl⟩⟩ := Subtype.ext (Subtype.ext hBx₂.symm)
          have hx12_eq : x₁ + x₂ =
              ⟨⟨ρ (B₁ + B₂) Z, Submodule.le_topologicalClosure orb0 ⟨B₁ + B₂, M.add_mem hB₁ hB₂, rfl⟩⟩,
                ⟨B₁ + B₂, M.add_mem hB₁ hB₂, rfl⟩⟩ := by
            apply Subtype.ext; apply Subtype.ext
            change x₁.1.1 + x₂.1.1 = ρ (B₁ + B₂) Z
            rw [ρ.map_add, FunLike.coe_add, Pi.add_apply, hBx₁, hBx₂]
          rw [inner_add_right, Submodule.subtypeL_apply, hy_eq, hx12_eq, hx1_eq, hx2_eq,
            hP_orb0_inner A (B₁ + B₂) hA (M.add_mem hB₁ hB₂),
            hP_orb0_inner A B₁ hA hB₁, hP_orb0_inner A B₂ hA hB₂, mul_add, map_add]
        map_smul' := fun c x => by
          apply ext_inner_left ℂ
          intro z
          refine hd_orb0K.induction_on z
            (isClosed_eq (continuous_id.inner continuous_const)
              (continuous_id.inner continuous_const)) ?_
          intro y
          obtain ⟨A, hA, hAy⟩ := y.2
          obtain ⟨B, hB, hBx⟩ := x.2
          have hy_eq : y.1 = ⟨ρ A Z, Submodule.le_topologicalClosure orb0 ⟨A, hA, rfl⟩⟩ :=
            Subtype.ext hAy.symm
          have hx_eq : x = ⟨⟨ρ B Z, Submodule.le_topologicalClosure orb0 ⟨B, hB, rfl⟩⟩,
              ⟨B, hB, rfl⟩⟩ := Subtype.ext (Subtype.ext hBx.symm)
          have hcx_eq : c • x =
              ⟨⟨ρ (c • B) Z, Submodule.le_topologicalClosure orb0 ⟨c • B, M.smul_mem c hB, rfl⟩⟩,
                ⟨c • B, M.smul_mem c hB, rfl⟩⟩ := by
            apply Subtype.ext; apply Subtype.ext
            change c • x.1.1 = ρ (c • B) Z
            rw [ρ.map_smul, FunLike.coe_smul, Pi.smul_apply, hBx]
          simp only [RingHom.id_apply, Submodule.subtypeL_apply]
          have hsm : inner ℂ y.1 (c • P_on_orb0 x) = c * inner ℂ y.1 (P_on_orb0 x) :=
            inner_smul_right y.1 (P_on_orb0 x) c
          rw [hsm, hy_eq, hcx_eq, hx_eq,
            hP_orb0_inner A (c • B) hA (M.smul_mem c hB), hP_orb0_inner A B hA hB,
            mul_smul_comm, map_smul, smul_eq_mul] }
      (1 / 2 : ℝ) hP_orb0_norm
  let P : K0 →L[ℂ] K0 := P_sub.extend orb0K.subtypeL
  have hP_inner : ∀ (A B : H →L[ℂ] H) (hA : A ∈ M) (hB : B ∈ M),
      inner ℂ (⟨ρ A Z, Submodule.le_topologicalClosure orb0 ⟨A, hA, rfl⟩⟩ : K0)
        (P ⟨ρ B Z, Submodule.le_topologicalClosure orb0 ⟨B, hB, rfl⟩⟩) =
      ω (ContinuousLinearMap.adjoint A * B) := by
    intro A B hA hB
    let xK : orb0K := ⟨⟨ρ B Z, Submodule.le_topologicalClosure orb0 ⟨B, hB, rfl⟩⟩, ⟨B, hB, rfl⟩⟩
    have hPeq : P (orb0K.subtypeL xK) = P_sub xK := P_sub.extend_eq hd_orb0K hind_orb0K xK
    exact (congrArg (inner ℂ _) hPeq).trans (hP_orb0_inner A B hA hB)
  have hP_norm : ‖P‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
    refine hd_orb0K.induction_on z
      (isClosed_le (continuous_norm.comp P.continuous) (continuous_const.mul continuous_norm)) ?_
    intro x
    rw [P_sub.extend_eq hd_orb0K hind_orb0K x, one_mul]
    exact (hP_orb0_norm x).trans (by change (1 / 2 : ℝ) * ‖x.1‖ ≤ ‖x.1‖; linarith [norm_nonneg x.1])
  have hP_pos : ∀ z : K0, 0 ≤ (inner ℂ z (P z)).re := fun z => by
    change 0 ≤ (inner ℂ z.1 (P z).1).re
    refine hd_orb0K.induction_on z
      (isClosed_le continuous_const
        (Complex.continuous_re.comp
          (continuous_inner.comp (continuous_subtype_val.prodMk (continuous_subtype_val.comp P.continuous))))) ?_
    intro x
    obtain ⟨A, hA, hAx⟩ := x.2
    have hx_eq : x.1 = ⟨ρ A Z, Submodule.le_topologicalClosure orb0 ⟨A, hA, rfl⟩⟩ :=
      Subtype.ext hAx.symm
    change 0 ≤ (inner ℂ x.1 (P x.1)).re
    rw [hx_eq, hP_inner A A hA hA]
    exact hω_pos A hA
  have hP_symm : ∀ x y : K0, inner ℂ (P x) y = inner ℂ x (P y) := by
    intro x y
    change inner ℂ (P x).1 y.1 = inner ℂ x.1 (P y).1
    refine hd_orb0K.induction_on x
      (isClosed_eq
        (continuous_inner.comp ((continuous_subtype_val.comp P.continuous).prodMk continuous_const))
        (continuous_inner.comp (continuous_subtype_val.prodMk continuous_const))) ?_
    intro x₀
    refine hd_orb0K.induction_on y
      (isClosed_eq
        (continuous_inner.comp (continuous_const.prodMk continuous_subtype_val))
        (continuous_inner.comp (continuous_const.prodMk (continuous_subtype_val.comp P.continuous)))) ?_
    intro y₀
    obtain ⟨A, hA, hAy⟩ := y₀.2
    obtain ⟨B, hB, hBx⟩ := x₀.2
    have hy_eq : y₀.1 = ⟨ρ A Z, Submodule.le_topologicalClosure orb0 ⟨A, hA, rfl⟩⟩ :=
      Subtype.ext hAy.symm
    have hx_eq : x₀.1 = ⟨ρ B Z, Submodule.le_topologicalClosure orb0 ⟨B, hB, rfl⟩⟩ :=
      Subtype.ext hBx.symm
    change inner ℂ (P x₀.1) y₀.1 = inner ℂ x₀.1 (P y₀.1)
    rw [← inner_conj_symm (𝕜 := ℂ) (E := K0), hy_eq, hx_eq, hP_inner A B hA hB, hP_inner B A hB hA]
    exact (hconj A hA B hB).symm
  exact ⟨P, hP_symm, hP_pos, hP_norm, hP_inner⟩

private lemma exists_rep_vector {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (ρ : (H →L[ℂ] H) →ₗ[ℂ] (E →L[ℂ] E))
    (hρ_one : ∀ x, ρ 1 x = x)
    (hρ_mul : ∀ A B x, ρ (A * B) x = ρ A (ρ B x))
    (hρ_symm : ∀ A u v, inner ℂ u (ρ A v) = inner ℂ (ρ (ContinuousLinearMap.adjoint A) u) v)
    (M : Submodule ℂ (H →L[ℂ] H))
    (hM1 : (1 : H →L[ℂ] H) ∈ M)
    (hMmul : ∀ {A B}, A ∈ M → B ∈ M → A * B ∈ M)
    (hMadj : ∀ {A}, A ∈ M → ContinuousLinearMap.adjoint A ∈ M)
    (ω : (H →L[ℂ] H) →ₗ[ℂ] ℂ) (Z : E)
    (hω_pos : ∀ T ∈ M, 0 ≤ (ω (ContinuousLinearMap.adjoint T * T)).re)
    (hconj : ∀ A ∈ M, ∀ B ∈ M,
      ω (ContinuousLinearMap.adjoint B * A) =
        starRingEnd ℂ (ω (ContinuousLinearMap.adjoint A * B)))
    (hω_cs : ∀ A ∈ M, ∀ B ∈ M,
      ‖ω (ContinuousLinearMap.adjoint A * B)‖ ^ 2 ≤
        (ω (ContinuousLinearMap.adjoint A * A)).re *
          (ω (ContinuousLinearMap.adjoint B * B)).re)
    (hω_dom : ∀ T ∈ M, (ω (ContinuousLinearMap.adjoint T * T)).re ≤ ‖ρ T Z‖ ^ 2 / 2) :
    ∃ Z' : E, ∀ S ∈ M, inner ℂ Z' (ρ S Z') = ω S := by
  let orb0 : Submodule ℂ E := repOrbit ρ M Z
  let K0 : Submodule ℂ E := orb0.topologicalClosure
  have hK0_complete : CompleteSpace K0 := orb0.isClosed_topologicalClosure.completeSpace_coe
  let orb0K : Submodule ℂ K0 :=
    { carrier := {y : K0 | y.1 ∈ orb0}
      zero_mem' := orb0.zero_mem
      add_mem' := fun ha hb => orb0.add_mem ha hb
      smul_mem' := fun c _ ha => orb0.smul_mem c ha }
  have hd_orb0K : DenseRange orb0K.subtypeL := by
    intro ⟨y, hy⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨v, hv, hvy⟩ := Metric.mem_closure_iff.mp hy ε hε
    exact ⟨⟨v, Submodule.le_topologicalClosure orb0 hv⟩,
      ⟨⟨⟨v, Submodule.le_topologicalClosure orb0 hv⟩, hv⟩, rfl⟩, hvy⟩
  obtain ⟨P_raw, hP_symm, hP_pos, hP_norm, hP_inner⟩ :=
    exists_rep_op ρ M ω Z hω_pos hconj hω_cs hω_dom
  let P : K0 →L[ℂ] K0 := P_raw
  have hK0_inv : ∀ S ∈ M, ∀ v ∈ K0, ρ S v ∈ K0 := by
    intro S hSM v hv
    have hmaps : Set.MapsTo (ρ S) (orb0 : Set E) (orb0 : Set E) := by
      rintro _ ⟨T, hTM, rfl⟩
      exact ⟨S * T, hMmul hSM hTM, hρ_mul S T Z⟩
    exact hmaps.closure (ρ S).continuous hv
  let act0 (S : H →L[ℂ] H) (hS : S ∈ M) : K0 →L[ℂ] K0 := (ρ S).restrict (hK0_inv S hS)
  have hP_comm : ∀ (S : H →L[ℂ] H) (hS : S ∈ M), act0 S hS * P = P * act0 S hS := by
    intro S hSM
    have hact_symm : ∀ u v : K0,
        inner ℂ u (act0 S hSM v) = inner ℂ (act0 (ContinuousLinearMap.adjoint S) (hMadj hSM) u) v :=
      fun u v => hρ_symm S u.1 v.1
    ext1 x
    apply ext_inner_left ℂ
    intro y
    change inner ℂ y.1 ((act0 S hSM * P) x).1 = inner ℂ y.1 ((P * act0 S hSM) x).1
    refine hd_orb0K.induction_on x
      (isClosed_eq
        (continuous_inner.comp (continuous_const.prodMk (continuous_subtype_val.comp (act0 S hSM * P).continuous)))
        (continuous_inner.comp (continuous_const.prodMk (continuous_subtype_val.comp (P * act0 S hSM).continuous)))) ?_
    intro x₀
    refine hd_orb0K.induction_on y
      (isClosed_eq
        (continuous_inner.comp (continuous_subtype_val.prodMk continuous_const))
        (continuous_inner.comp (continuous_subtype_val.prodMk continuous_const))) ?_
    intro y₀
    obtain ⟨A, hA, hAy⟩ := y₀.2
    obtain ⟨B, hB, hBx⟩ := x₀.2
    have hy_eq : y₀.1 = ⟨ρ A Z, Submodule.le_topologicalClosure orb0 ⟨A, hA, rfl⟩⟩ :=
      Subtype.ext hAy.symm
    have hx_eq : x₀.1 = ⟨ρ B Z, Submodule.le_topologicalClosure orb0 ⟨B, hB, rfl⟩⟩ :=
      Subtype.ext hBx.symm
    change inner ℂ y₀.1 ((act0 S hSM * P) x₀.1) = inner ℂ y₀.1 ((P * act0 S hSM) x₀.1)
    rw [hy_eq, hx_eq]
    have hlhs : inner ℂ (⟨ρ A Z, Submodule.le_topologicalClosure orb0 ⟨A, hA, rfl⟩⟩ : K0)
        ((act0 S hSM * P) ⟨ρ B Z, Submodule.le_topologicalClosure orb0 ⟨B, hB, rfl⟩⟩) =
        ω (ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint S * A) * B) := by
      change inner ℂ _ (act0 S hSM (P _)) = _
      rw [hact_symm]
      have harg : act0 (ContinuousLinearMap.adjoint S) (hMadj hSM)
          ⟨ρ A Z, Submodule.le_topologicalClosure orb0 ⟨A, hA, rfl⟩⟩ =
          ⟨ρ (ContinuousLinearMap.adjoint S * A) Z,
            Submodule.le_topologicalClosure orb0 ⟨_, hMmul (hMadj hSM) hA, rfl⟩⟩ :=
        Subtype.ext (hρ_mul (ContinuousLinearMap.adjoint S) A Z).symm
      rw [harg, hP_inner (ContinuousLinearMap.adjoint S * A) B (hMmul (hMadj hSM) hA) hB]
    have hrhs : inner ℂ (⟨ρ A Z, Submodule.le_topologicalClosure orb0 ⟨A, hA, rfl⟩⟩ : K0)
        ((P * act0 S hSM) ⟨ρ B Z, Submodule.le_topologicalClosure orb0 ⟨B, hB, rfl⟩⟩) =
        ω (ContinuousLinearMap.adjoint A * (S * B)) := by
      change inner ℂ _ (P (act0 S hSM _)) = _
      have harg : act0 S hSM ⟨ρ B Z, Submodule.le_topologicalClosure orb0 ⟨B, hB, rfl⟩⟩ =
          ⟨ρ (S * B) Z, Submodule.le_topologicalClosure orb0 ⟨_, hMmul hSM hB, rfl⟩⟩ :=
        Subtype.ext (hρ_mul S B Z).symm
      rw [harg, hP_inner A (S * B) hA (hMmul hSM hB)]
    rw [hlhs, hrhs, adjoint_mul, ContinuousLinearMap.adjoint_adjoint, mul_assoc]
  have hZ_K0 : Z ∈ K0 :=
    Submodule.le_topologicalClosure orb0 ⟨1, hM1, hρ_one Z⟩
  obtain ⟨z', hz'⟩ := exists_sqrt_vector (E := K0) (ι := {S : H →L[ℂ] H // S ∈ M})
    P (fun s => act0 s.1 s.2) hP_symm hP_pos hP_norm (fun s => hP_comm s.1 s.2) ⟨Z, hZ_K0⟩
  refine ⟨z'.1, fun S hSM => ?_⟩
  have hZeq : (⟨Z, hZ_K0⟩ : K0) =
      ⟨ρ (1 : H →L[ℂ] H) Z, Submodule.le_topologicalClosure orb0 ⟨1, hM1, rfl⟩⟩ :=
    Subtype.ext (hρ_one Z).symm
  have hSZ : act0 S hSM ⟨Z, hZ_K0⟩ =
      ⟨ρ S Z, Submodule.le_topologicalClosure orb0 ⟨S, hSM, rfl⟩⟩ :=
    Subtype.ext rfl
  have hadj1 : ContinuousLinearMap.adjoint (1 : H →L[ℂ] H) = 1 := by
    ext1 x; apply ext_inner_left ℂ; intro y
    rw [ContinuousLinearMap.adjoint_inner_right]; rfl
  calc
    inner ℂ z'.1 (ρ S z'.1)
      = inner ℂ z' (act0 S hSM z') := rfl
    _ = inner ℂ ⟨Z, hZ_K0⟩ (P (act0 S hSM ⟨Z, hZ_K0⟩)) := hz' ⟨S, hSM⟩
    _ = ω (ContinuousLinearMap.adjoint (1 : H →L[ℂ] H) * S) := by
          rw [hSZ, hZeq, hP_inner 1 S hM1 hSM]
    _ = ω S := by rw [hadj1, one_mul]

private lemma embed_cyclic_rep_into_H {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (M : Submodule ℂ (H →L[ℂ] H))
    (hMmul : ∀ {A B}, A ∈ M → B ∈ M → A * B ∈ M)
    (hMadj : ∀ {A}, A ∈ M → ContinuousLinearMap.adjoint A ∈ M)
    (σ : M →ₗ[ℂ] (K →L[ℂ] K))
    (hσ_mul : ∀ (A B : M) (y : K), σ ⟨A.1 * B.1, hMmul A.2 B.2⟩ y = σ A (σ B y))
    (hσ_symm : ∀ (A : M) (u v : K),
      inner ℂ u (σ A v) = inner ℂ (σ ⟨ContinuousLinearMap.adjoint A.1, hMadj A.2⟩ u) v)
    (v₀ : H) (z₀ : K)
    (hcyclic : DenseRange (fun T : M => σ T z₀))
    (hclosK : ∀ (T : ℕ → M) (v : K),
      Tendsto (fun n => (T n).1 v₀) atTop (𝓝 0) →
      Tendsto (fun n => σ (T n) z₀) atTop (𝓝 v) → v = 0) :
    ∃ w : H, ∀ S : M, inner ℂ w (S.1 w) = inner ℂ z₀ (σ S z₀) := by
  let graph0 : Submodule ℂ (WithLp 2 (H × K)) := repGraph M σ v₀ z₀
  let Γ : Submodule ℂ (WithLp 2 (H × K)) := graph0.topologicalClosure
  have hΓ_complete : CompleteSpace Γ := graph0.isClosed_topologicalClosure.completeSpace_coe
  let π₁ : Γ →L[ℂ] H := withLpFst.comp Γ.subtypeL
  let π₂ : Γ →L[ℂ] K := withLpSnd.comp Γ.subtypeL
  have hπ₁_norm : ‖π₁‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
      have h1 : ‖(withLpFst : WithLp 2 (H × K) →L[ℂ] H)‖ ≤ 1 := withLpFst_norm_le
      have h2 : ‖Γ.subtypeL‖ ≤ 1 := norm_subtypeL_le_one Γ
      nlinarith [norm_nonneg (withLpFst : WithLp 2 (H × K) →L[ℂ] H), norm_nonneg Γ.subtypeL]
  have hπ₂_norm : ‖π₂‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
      have h1 : ‖(withLpSnd : WithLp 2 (H × K) →L[ℂ] K)‖ ≤ 1 := withLpSnd_norm_le
      have h2 : ‖Γ.subtypeL‖ ≤ 1 := norm_subtypeL_le_one Γ
      nlinarith [norm_nonneg (withLpSnd : WithLp 2 (H × K) →L[ℂ] K), norm_nonneg Γ.subtypeL]
  let diagHK (S : M) : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K) := diagProd S.1 (σ S)
  have hΓ_inv : ∀ (S : M), ∀ p ∈ Γ, diagHK S p ∈ Γ := by
    intro S p hp
    have hmaps : Set.MapsTo (diagHK S) (graph0 : Set _) (graph0 : Set _) := by
      rintro _ ⟨T, rfl⟩
      refine ⟨⟨S.1 * T.1, hMmul S.2 T.2⟩, ?_⟩
      apply WithLp.ofLp_injective 2
      exact Prod.ext rfl (hσ_mul S T z₀)
    exact hmaps.closure (diagHK S).continuous hp
  let actΓ (S : M) : Γ →L[ℂ] Γ := (diagHK S).restrict (hΓ_inv S)
  have hactΓ_symm : ∀ (S : M) (η γ : Γ),
      inner ℂ η (actΓ S γ) = inner ℂ (actΓ ⟨ContinuousLinearMap.adjoint S.1, hMadj S.2⟩ η) γ := by
    intro S η γ
    change inner ℂ η.1
        (WithLp.toLp 2 (S.1 (WithLp.ofLp γ.1).1, σ S (WithLp.ofLp γ.1).2)) =
      inner ℂ (WithLp.toLp 2 (ContinuousLinearMap.adjoint S.1 (WithLp.ofLp η.1).1,
        σ ⟨ContinuousLinearMap.adjoint S.1, hMadj S.2⟩ (WithLp.ofLp η.1).2)) γ.1
    simp only [WithLp.prod_inner_apply]
    congr 1
    · exact (ContinuousLinearMap.adjoint_inner_left S.1 _ _).symm
    · exact hσ_symm S _ _
  have hπ₁_comm : ∀ (S : M) (γ : Γ), π₁ (actΓ S γ) = S.1 (π₁ γ) := fun _ _ => rfl
  have hπ₂_comm : ∀ (S : M) (γ : Γ), π₂ (actΓ S γ) = σ S (π₂ γ) := fun _ _ => rfl
  have hπ₁_inj : Function.Injective π₁ := by
    rw [injective_iff_map_eq_zero]
    intro γ hγ0
    change (WithLp.ofLp γ.1).1 = 0 at hγ0
    apply Subtype.ext; apply WithLp.ofLp_injective 2
    refine Prod.ext hγ0 ?_
    obtain ⟨pseq, hpseq_mem, hpseq_tend⟩ := mem_closure_iff_seq_limit.mp γ.2
    choose Tseq hTseq_eq using fun n => hpseq_mem n
    have h0 : Tendsto (fun n => (Tseq n).1 v₀) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => (WithLp.ofLp (pseq n)).1) atTop (𝓝 (WithLp.ofLp γ.1).1) :=
        ((withLpFst (E := H) (F := K)).continuous.tendsto γ.1).comp hpseq_tend
      have heq : (fun n => (WithLp.ofLp (pseq n)).1) = fun n => (Tseq n).1 v₀ := by
        funext n; rw [← hTseq_eq n]
      rw [heq] at h1
      rwa [hγ0] at h1
    have hv : Tendsto (fun n => σ (Tseq n) z₀) atTop (𝓝 (WithLp.ofLp γ.1).2) := by
      have h2 : Tendsto (fun n => (WithLp.ofLp (pseq n)).2) atTop (𝓝 (WithLp.ofLp γ.1).2) :=
        ((withLpSnd (E := H) (F := K)).continuous.tendsto γ.1).comp hpseq_tend
      have heq : (fun n => (WithLp.ofLp (pseq n)).2) = fun n => σ (Tseq n) z₀ := by
        funext n; rw [← hTseq_eq n]
      rwa [heq] at h2
    exact hclosK Tseq (WithLp.ofLp γ.1).2 h0 hv
  have hπ₂_dense : DenseRange π₂ := by
    intro y
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨_, ⟨T, rfl⟩, hTy⟩ := Metric.mem_closure_iff.mp (hcyclic y) ε hε
    let γ : Γ := ⟨WithLp.toLp 2 (T.1 v₀, σ T z₀),
      Submodule.le_topologicalClosure graph0 ⟨T, rfl⟩⟩
    exact ⟨π₂ γ, ⟨γ, rfl⟩, hTy⟩
  obtain ⟨U₁, hU₁_norm, hU₁_comm⟩ := exists_polar_isometry_of_injective (E := Γ) (F := H) π₁ hπ₁_norm hπ₁_inj
  obtain ⟨W₂, hW₂_norm, hW₂_comm⟩ := exists_polar_isometry_of_denseRange (E := Γ) (F := K) π₂ hπ₂_norm hπ₂_dense
  let V : K →L[ℂ] H := U₁.comp W₂
  have hV_norm : ∀ y : K, ‖V y‖ = ‖y‖ := fun y => by
    change ‖U₁ (W₂ y)‖ = ‖y‖
    rw [hU₁_norm, hW₂_norm]
  have hV_comm : ∀ (S : M) (y : K), V (σ S y) = S.1 (V y) := fun S y => by
    change U₁ (W₂ (σ S y)) = S.1 (U₁ (W₂ y))
    have hW := hW₂_comm (actΓ S) (actΓ ⟨ContinuousLinearMap.adjoint S.1, hMadj S.2⟩)
      (σ S) (σ ⟨ContinuousLinearMap.adjoint S.1, hMadj S.2⟩)
      (hactΓ_symm S) (hσ_symm S)
      (hπ₂_comm S) (hπ₂_comm ⟨ContinuousLinearMap.adjoint S.1, hMadj S.2⟩) y
    have hU := hU₁_comm (actΓ S) (actΓ ⟨ContinuousLinearMap.adjoint S.1, hMadj S.2⟩)
      S.1 (ContinuousLinearMap.adjoint S.1)
      (hactΓ_symm S) (fun u v => (ContinuousLinearMap.adjoint_inner_left S.1 v u).symm)
      (hπ₁_comm S) (hπ₁_comm ⟨ContinuousLinearMap.adjoint S.1, hMadj S.2⟩) (W₂ y)
    rw [hW, hU]
  refine ⟨V z₀, fun S => ?_⟩
  calc
    inner ℂ (V z₀) (S.1 (V z₀))
      = inner ℂ (V z₀) (V (σ S z₀)) := by rw [hV_comm S]
    _ = inner ℂ z₀ (σ S z₀) := inner_map_map_of_norm_eq V hV_norm _ _

private lemma embed_cyclic_sub_into_H {H E : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (ρ : (H →L[ℂ] H) →ₗ[ℂ] (E →L[ℂ] E))
    (hρ_one : ∀ x, ρ 1 x = x)
    (hρ_mul : ∀ A B x, ρ (A * B) x = ρ A (ρ B x))
    (hρ_symm : ∀ A u v, inner ℂ u (ρ A v) = inner ℂ (ρ (ContinuousLinearMap.adjoint A) u) v)
    (M : Submodule ℂ (H →L[ℂ] H))
    (hM1 : (1 : H →L[ℂ] H) ∈ M)
    (hMmul : ∀ {A B}, A ∈ M → B ∈ M → A * B ∈ M)
    (hMadj : ∀ {A}, A ∈ M → ContinuousLinearMap.adjoint A ∈ M)
    (v₀ : H) (Z' : E)
    (hclosE : ∀ (T : ℕ → H →L[ℂ] H), (∀ n, T n ∈ M) → ∀ v : E,
      Tendsto (fun n => T n v₀) atTop (𝓝 0) →
      Tendsto (fun n => ρ (T n) Z') atTop (𝓝 v) → v = 0) :
    ∃ w : H, ∀ S ∈ M, inner ℂ w (S w) = inner ℂ Z' (ρ S Z') := by
  let orb1 : Submodule ℂ E := repOrbit ρ M Z'
  let K : Submodule ℂ E := orb1.topologicalClosure
  have hK_complete : CompleteSpace K := orb1.isClosed_topologicalClosure.completeSpace_coe
  have hK_inv : ∀ S ∈ M, ∀ v ∈ K, ρ S v ∈ K := by
    intro S hSM v hv
    have hmaps : Set.MapsTo (ρ S) (orb1 : Set E) (orb1 : Set E) := by
      rintro _ ⟨T, hTM, rfl⟩
      exact ⟨S * T, hMmul hSM hTM, hρ_mul S T Z'⟩
    exact hmaps.closure (ρ S).continuous hv
  let σK : M →ₗ[ℂ] (K →L[ℂ] K) :=
    { toFun := fun S => (ρ S.1).restrict (hK_inv S.1 S.2)
      map_add' := fun A B => by
        ext1 y; apply Subtype.ext
        change ρ (A.1 + B.1) y.1 = ρ A.1 y.1 + ρ B.1 y.1
        rw [ρ.map_add, FunLike.coe_add, Pi.add_apply]
      map_smul' := fun c A => by
        ext1 y; apply Subtype.ext
        change ρ (c • A.1) y.1 = c • ρ A.1 y.1
        rw [ρ.map_smul, FunLike.coe_smul, Pi.smul_apply] }
  have hσK_mul : ∀ (A B : M) (y : K), σK ⟨A.1 * B.1, hMmul A.2 B.2⟩ y = σK A (σK B y) :=
    fun A B y => Subtype.ext (hρ_mul A.1 B.1 y.1)
  have hσK_symm : ∀ (A : M) (u v : K),
      inner ℂ u (σK A v) = inner ℂ (σK ⟨ContinuousLinearMap.adjoint A.1, hMadj A.2⟩ u) v :=
    fun A u v => hρ_symm A.1 u.1 v.1
  have hZ'_K : Z' ∈ K := Submodule.le_topologicalClosure orb1 ⟨1, hM1, hρ_one Z'⟩
  have hcyclic : DenseRange (fun T : M => σK T ⟨Z', hZ'_K⟩) := by
    intro y
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨v, ⟨T, hTM, rfl⟩, hv⟩ := Metric.mem_closure_iff.mp y.2 ε hε
    exact ⟨σK ⟨T, hTM⟩ ⟨Z', hZ'_K⟩, ⟨⟨T, hTM⟩, rfl⟩, hv⟩
  have hclosK : ∀ (T : ℕ → M) (v : K),
      Tendsto (fun n => (T n).1 v₀) atTop (𝓝 0) →
      Tendsto (fun n => σK (T n) ⟨Z', hZ'_K⟩) atTop (𝓝 v) → v = 0 := by
    intro T v h0 hv
    have hK_tend : Tendsto (fun n => ρ (T n).1 Z') atTop (𝓝 v.1) :=
      (continuous_subtype_val.tendsto v).comp hv
    exact Subtype.ext (hclosE (fun n => (T n).1) (fun n => (T n).2) v.1 h0 hK_tend)
  obtain ⟨w, hw⟩ :=
    embed_cyclic_rep_into_H (H := H) (K := K) M hMmul hMadj σK hσK_mul hσK_symm
      v₀ ⟨Z', hZ'_K⟩ hcyclic hclosK
  exact ⟨w, fun S hSM => hw ⟨S, hSM⟩⟩

private lemma exists_H4_vector {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : Submodule ℂ (H →L[ℂ] H))
    (hM1 : (1 : H →L[ℂ] H) ∈ M)
    (hMmul : ∀ {A B}, A ∈ M → B ∈ M → A * B ∈ M)
    (hMadj : ∀ {A}, A ∈ M → ContinuousLinearMap.adjoint A ∈ M)
    (ω : (H →L[ℂ] H) →ₗ[ℂ] ℂ) (Z : H4 H)
    (hω_pos : ∀ T ∈ M, 0 ≤ (ω (ContinuousLinearMap.adjoint T * T)).re)
    (hconj : ∀ A ∈ M, ∀ B ∈ M,
      ω (ContinuousLinearMap.adjoint B * A) =
        starRingEnd ℂ (ω (ContinuousLinearMap.adjoint A * B)))
    (hω_cs : ∀ A ∈ M, ∀ B ∈ M,
      ‖ω (ContinuousLinearMap.adjoint A * B)‖ ^ 2 ≤
        (ω (ContinuousLinearMap.adjoint A * A)).re *
          (ω (ContinuousLinearMap.adjoint B * B)).re)
    (hω_dom : ∀ T ∈ M, (ω (ContinuousLinearMap.adjoint T * T)).re ≤ ‖diag4 T Z‖ ^ 2 / 2) :
    ∃ Z' : H4 H, ∀ S ∈ M, inner ℂ Z' (diag4 S Z') = ω S :=
  exists_rep_vector diag4Lin (fun x => diag4_one x) (fun A B x => diag4_mul_apply A B x)
    (fun A u v => diag4_symm A u v) M hM1 hMmul hMadj ω Z hω_pos hconj hω_cs hω_dom

private lemma embed_cyclic_H4_into_H {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : Submodule ℂ (H →L[ℂ] H))
    (hM1 : (1 : H →L[ℂ] H) ∈ M)
    (hMmul : ∀ {A B}, A ∈ M → B ∈ M → A * B ∈ M)
    (hMadj : ∀ {A}, A ∈ M → ContinuousLinearMap.adjoint A ∈ M)
    (v₀ : H)
    (hclos : ∀ (T : ℕ → H →L[ℂ] H), (∀ n, T n ∈ M) → ∀ z v : H,
      Tendsto (fun n => T n v₀) atTop (𝓝 0) →
      Tendsto (fun n => T n z) atTop (𝓝 v) → v = 0)
    (Z' : H4 H) :
    ∃ w : H, ∀ S ∈ M, inner ℂ w (S w) = inner ℂ Z' (diag4 S Z') := by
  refine embed_cyclic_sub_into_H diag4Lin (fun x => diag4_one x)
    (fun A B x => diag4_mul_apply A B x) (fun A u v => diag4_symm A u v)
    M hM1 hMmul hMadj v₀ Z' ?_
  intro T hTM v h0 hv
  let proj (i : Fin 4) : H4 H →L[ℂ] H :=
    LinearMap.mkContinuous
      { toFun := fun x => ofH4 x i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1 (fun x => by
        rw [one_mul]
        have h : ‖x‖ ^ 2 = ∑ j : Fin 4, ‖ofH4 x j‖ ^ 2 :=
          PiLp.norm_sq_eq_of_L2 (x := (x : PiLp 2 (fun _ : Fin 4 => H)))
        have hsq : ‖ofH4 x i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
          rw [h]
          exact Finset.single_le_sum (fun j _ => sq_nonneg ‖ofH4 x j‖) (Finset.mem_univ i)
        exact le_of_sq_le_sq_nonneg hsq (norm_nonneg x))
  refine WithLp.ofLp_injective 2 (funext fun i => ?_)
  have ht : Tendsto (fun n => proj i (diag4Lin (T n) Z')) atTop (𝓝 (proj i v)) :=
    ((proj i).continuous.tendsto v).comp hv
  have hti : (fun n => proj i (diag4Lin (T n) Z')) = fun n => T n (ofH4 Z' i) :=
    funext fun _ => rfl
  rw [hti] at ht
  change ofH4 v i = 0
  exact hclos T hTM (ofH4 Z' i) (ofH4 v i) h0 ht

end AbstractH4

section DiscreteGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [DiscreteTopology G] [Countable G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]

private lemma exists_single_coeff_convex_comb
    (ξ₁ η₁ ξ₂ η₂ : Lp ℂ 2 μ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ ξ η : Lp ℂ 2 μ,
      (∀ g : G, OMA.S_mo_492172.coefficient μ ξ η g =
        (a : ℂ) * OMA.S_mo_492172.coefficient μ ξ₁ η₁ g +
        (b : ℂ) * OMA.S_mo_492172.coefficient μ ξ₂ η₂ g) ∧
      ‖ξ‖ * ‖η‖ ≤ a * (‖ξ₁‖ * ‖η₁‖) + b * (‖ξ₂‖ * ‖η₂‖) := by
  let H := Lp ℂ 2 μ
  let M : Submodule ℂ (H →L[ℂ] H) := commAlg (rightOp μ)
  let Φ : (H →L[ℂ] H) →ₗ[ℂ] ℂ :=
    { toFun := fun T => (a : ℂ) * inner ℂ η₁ (T ξ₁) + (b : ℂ) * inner ℂ η₂ (T ξ₂)
      map_add' := fun _ _ => by simp [inner_add_right, mul_add]; ring
      map_smul' := fun _ _ => by simp [inner_smul_right]; ring }
  obtain ⟨Mval, U, hMval_nn, hMval_le, hUM, hUnorm, hΦU, hΦ_le⟩ :=
    exists_maximizer μ ξ₁ η₁ ξ₂ η₂ ha hb
  by_cases hM0 : Mval = 0
  · refine ⟨0, 0, ?_, by simp; positivity⟩
    intro g
    rw [coefficient_eq_inner, coefficient_eq_inner, coefficient_eq_inner]
    have hLg : leftOp μ g ∈ M := fun h => leftOp_rightOp_comm μ g h
    have hΦg : Φ (leftOp μ g) = 0 := norm_le_zero_iff.mp (by
      have h := hΦ_le (leftOp μ g) hLg
      rw [hM0, zero_mul] at h
      exact h)
    change inner ℂ (0 : H) (leftOp μ g 0) = Φ (leftOp μ g)
    rw [hΦg, inner_zero_left]
  have hMpos : 0 < Mval := lt_of_le_of_ne hMval_nn (Ne.symm hM0)
  have hω_pos_raw := omega_pos μ Φ hMpos hUM hUnorm hΦU hΦ_le
  have hΦ_polar := phi_polar μ Φ hMpos hUM hUnorm hΦU hΦ_le
  let ω : (H →L[ℂ] H) →ₗ[ℂ] ℂ :=
    { toFun := fun T => Φ (T * U)
      map_add' := fun _ _ => by rw [add_mul, map_add]
      map_smul' := fun _ _ => by rw [smul_mul_assoc, map_smul]; rfl }
  let z1 : H := (Real.sqrt a : ℂ) • (U ξ₁)
  let z2 : H := (Real.sqrt a : ℂ) • η₁
  let z3 : H := (Real.sqrt b : ℂ) • (U ξ₂)
  let z4 : H := (Real.sqrt b : ℂ) • η₂
  let Z : H4 H := toH4 ![z1, z2, z3, z4]
  have hω_dom : ∀ T ∈ M, (ω (ContinuousLinearMap.adjoint T * T)).re ≤ ‖diag4 T Z‖ ^ 2 / 2 := by
    intro T _
    have hnormZ : ‖diag4 T Z‖ ^ 2 =
        ‖T z1‖ ^ 2 + ‖T z2‖ ^ 2 + ‖T z3‖ ^ 2 + ‖T z4‖ ^ 2 := by
      have h : ‖diag4 T Z‖ ^ 2 = ∑ i : Fin 4, ‖ofH4 (diag4 T Z) i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (x := (diag4 T Z : PiLp 2 (fun _ : Fin 4 => H)))
      have hc0 : ofH4 (diag4 T Z) 0 = T z1 := rfl
      have hc1 : ofH4 (diag4 T Z) 1 = T z2 := rfl
      have hc2 : ofH4 (diag4 T Z) 2 = T z3 := rfl
      have hc3 : ofH4 (diag4 T Z) 3 = T z4 := rfl
      rw [h, Fin.sum_univ_four, hc0, hc1, hc2, hc3]
    have hωTT : ω (ContinuousLinearMap.adjoint T * T) =
        inner ℂ (T z2) (T z1) + inner ℂ (T z4) (T z3) := by
      change (a : ℂ) * inner ℂ η₁ ((ContinuousLinearMap.adjoint T * T * U) ξ₁) +
          (b : ℂ) * inner ℂ η₂ ((ContinuousLinearMap.adjoint T * T * U) ξ₂) = _
      have ht1 : inner ℂ (T z2) (T z1) = (a : ℂ) * inner ℂ (T η₁) (T (U ξ₁)) := by
        simp only [z1, z2, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
        rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt ha]
      have ht2 : inner ℂ (T z4) (T z3) = (b : ℂ) * inner ℂ (T η₂) (T (U ξ₂)) := by
        simp only [z3, z4, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
        rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt hb]
      rw [ht1, ht2]
      congr 1 <;> congr 1
      · change inner ℂ η₁ (ContinuousLinearMap.adjoint T (T (U ξ₁))) = _
        rw [ContinuousLinearMap.adjoint_inner_right]
      · change inner ℂ η₂ (ContinuousLinearMap.adjoint T (T (U ξ₂))) = _
        rw [ContinuousLinearMap.adjoint_inner_right]
    rw [hωTT, hnormZ, Complex.add_re]
    have h1 : (inner ℂ (T z2) (T z1)).re ≤ (‖T z1‖ ^ 2 + ‖T z2‖ ^ 2) / 2 := by
      have hi := (Complex.re_le_norm _).trans (norm_inner_le_norm (T z2) (T z1))
      nlinarith [sq_nonneg (‖T z1‖ - ‖T z2‖)]
    have h2 : (inner ℂ (T z4) (T z3)).re ≤ (‖T z3‖ ^ 2 + ‖T z4‖ ^ 2) / 2 := by
      have hi := (Complex.re_le_norm _).trans (norm_inner_le_norm (T z4) (T z3))
      nlinarith [sq_nonneg (‖T z3‖ - ‖T z4‖)]
    linarith
  obtain ⟨Z', hZ'⟩ :=
    exists_H4_vector M (comm_one μ) (fun hA hB => comm_mul μ hA hB) (fun hA => comm_adjoint μ hA)
      ω Z (fun T hT => (hω_pos_raw T hT).2) (omega_conj μ ω hω_pos_raw)
      (omega_cs μ ω hω_pos_raw) hω_dom
  obtain ⟨w, hw⟩ :=
    embed_cyclic_H4_into_H M (comm_one μ) (fun hA hB => comm_mul μ hA hB)
      (fun hA => comm_adjoint μ hA) (delta μ 1)
      (fun T hT _ _ h0 hv => closable_of_comm μ hT h0 hv) Z'
  have hw_ω : ∀ S ∈ M, inner ℂ w (S w) = ω S := fun S hSM => (hw S hSM).trans (hZ' S hSM)
  let ξ : H := ContinuousLinearMap.adjoint U w
  refine ⟨ξ, w, ?_, ?_⟩
  · intro g
    rw [coefficient_eq_inner, coefficient_eq_inner, coefficient_eq_inner]
    have hLg : leftOp μ g ∈ M := fun h => leftOp_rightOp_comm μ g h
    change inner ℂ w ((leftOp μ g * ContinuousLinearMap.adjoint U) w) = Φ (leftOp μ g)
    rw [hw_ω _ (comm_mul μ hLg (comm_adjoint μ hUM))]
    exact (hΦ_polar _ hLg).symm
  · have hw_sq : ‖w‖ ^ 2 = Mval := by
      have h := congrArg Complex.re (hw_ω 1 (comm_one μ))
      change (inner ℂ w w).re = (Φ (1 * U)).re at h
      rw [inner_self_re, one_mul, hΦU, Complex.ofReal_re] at h
      exact h
    have hξ_le : ‖ξ‖ ≤ ‖w‖ := by
      calc
        ‖ContinuousLinearMap.adjoint U w‖ ≤ ‖ContinuousLinearMap.adjoint U‖ * ‖w‖ :=
            (ContinuousLinearMap.adjoint U).le_opNorm w
        _ = ‖U‖ * ‖w‖ := by rw [LinearIsometryEquiv.norm_map]
        _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hUnorm (norm_nonneg w)
        _ = ‖w‖ := one_mul _
    calc
      ‖ξ‖ * ‖w‖ ≤ ‖w‖ * ‖w‖ := mul_le_mul_of_nonneg_right hξ_le (norm_nonneg w)
      _ = ‖w‖ ^ 2 := (sq ‖w‖).symm
      _ = Mval := hw_sq
      _ ≤ a * (‖ξ₁‖ * ‖η₁‖) + b * (‖ξ₂‖ * ‖η₂‖) := hMval_le

end DiscreteGroup

end FourierBallConvex

theorem OMA.solution : OMA.R_mo_492172_R1_H1_R1.H1 := by
  intro G _ _ _ _ _ _ _ μ hμ ε hε f₁ hf₁ f₂ hf₂ a b ha hb hab
  have : μ.IsHaarMeasure := hμ
  obtain ⟨ξ₁, η₁, rfl, h1⟩ := hf₁
  obtain ⟨ξ₂, η₂, rfl, h2⟩ := hf₂
  obtain ⟨ξ, η, heq, hnorm⟩ :=
    FourierBallConvex.exists_single_coeff_convex_comb μ ξ₁ η₁ ξ₂ η₂ ha hb
  refine ⟨ξ, η, ?_, ?_⟩
  · funext g
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    exact (heq g).symm
  · have hlt : a * (‖ξ₁‖ * ‖η₁‖) + b * (‖ξ₂‖ * ‖η₂‖) < ε := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp at hab; subst hab; simpa using h2
      · rcases eq_or_lt_of_le hb with rfl | hb'
        · simp at hab; subst hab; simpa using h1
        · nlinarith
    exact hnorm.trans_lt hlt
