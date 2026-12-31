import OMAStatements.S_arxiv_2111_08989
import Mathlib

/-! Same statement in three steps. `K` is one chain rule for `U ∘ S`, stated with `fderiv`, that serves the first and the second derivatives and
the conormal one. `P` is the Helmholtz identity for any `S` with `S M Sᵀ = 1`. New in the matrix part: `A` is only used through
`A² = adj ε`, which gives `A M A = 1`, and the interface identity is read off `M Tᵀ T = 1` for the triangular `T`. -/

open Matrix Fin Real OMA.S_arxiv_2111_08989

theorem E {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ × ℝ →L[ℝ] F) (g h : Fin 2 → ℝ) (i) : f (g i, h i) = g i • f (1, 0) + h i • f (0, 1) := by
  simp [← map_smul, ← map_add]

theorem K {U} (h : Differentiable ℝ U) (S) : p1 (fun x ↦ U (matAct S x)) = (fun p ↦ fderiv ℝ U (matAct S p) (S 0 0, S 1 0)) ∧ p2 (fun x ↦ U (matAct S x)) = fun p ↦ fderiv ℝ U (matAct S p) (S 0 1, S 1 1) := by
  constructor <;> ext p <;> simp only [p1, p2, matAct] <;> refine ((h _).hasFDerivAt.comp_hasDerivAt _ (.prodMk ?_ ?_)).deriv <;> exact (DifferentiableAt.hasDerivAt (by fun_prop)).congr_deriv (by simp)

theorem P {M S} (m : Mᵀ = M) (h : S * M * Sᵀ = 1) (k U) (u : ContDiff ℝ 2 U) (p) : anisoHelmholtz M k (fun x ↦ U (matAct S x)) p = isoHelmholtz k U (matAct S p) := by
  have d := u.differentiable two_ne_zero
  have D := (u.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have V w := D.clm_apply (differentiable_const w)
  have J {U} h := @K U h 1
  have s x := (u.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) (1, 0) (0, 1)
  simp [matAct] at J
  simp [anisoHelmholtz, isoHelmholtz, K d, K (V _), J d, J (V _), fderiv_clm_apply, D _]
  simp [E, s]
  simp [← Matrix.ext_iff, forall_fin_two, mul_apply] at h m
  apply Complex.ext <;> simp <;> grind

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_08989.main := by
  intro ε h p q M
  have R {x : ℝ} (h : 0 < x) : ∃ y > 0, y * y = x := ⟨√x, by positivity, mul_self_sqrt h.le⟩
  have m : Mᵀ = M := by simp [M, h]
  have ⟨A, a, b, c, e⟩ : ∃ A, Aᵀ = A ∧ 0 < A 0 0 ∧ 0 < A.det ∧ A * A = adjugate ε := by
    have h : ε 1 0 = ε 0 1 := congr($h 0 1)
    rw [det_fin_two, h] at q
    have r : 0 < ε 1 1 := by nlinarith
    obtain ⟨s, S, i⟩ := R q
    obtain ⟨t, T, j⟩ := R (by positivity : 0 < ε 0 0 + ε 1 1 + 2 * s)
    use !![(ε 1 1 + s) / t, -ε 0 1 / t; -ε 0 1 / t, (ε 0 0 + s) / t]
    simp [← Matrix.ext_iff, forall_fin_two, adjugate_fin_two, mul_apply, h]
    field_simp
    grind [mul_pos S r, mul_pos S p]
  have f : A * A * M = 1 := by simp [M, e, adjugate_mul, smul_smul, q.ne']
  have F := (inv_eq_left_inv f).symm
  refine ⟨m, by simp [M, p, q], by simp [M, det_smul, q], A, a, b, c, F, ?_⟩
  intro α Q T
  rw [mul_assoc, mul_eq_one_comm] at f
  have b : 0 < α := by positivity
  have i : α ^ 2 = _ := sq_sqrt (by positivity)
  have w : A 1 0 = A 0 1 := congr($a 0 1)
  have o : Q = !![A 0 0 / α, A 0 1 / α; -A 0 1 / α, A 0 0 / α] := rfl
  clear_value α Q
  have ⟨O, D, x, y, z⟩ : Q * Qᵀ = 1 ∧ Q.det = 1 ∧ T 1 0 = 0 ∧ T 0 0 = α ∧ T 1 1 = A.det / α := by
    simp only [← Matrix.ext_iff, forall_fin_two, mul_apply, det_fin_two, T]
    simp [o, w]
    field_simp
    grind
  have k R (r : R * Rᵀ = 1) : R * A * M * (R * A)ᵀ = 1 := by
    rw [transpose_mul, a]
    grind
  have Z : 0 < T 1 1 := z ▸ by positivity
  have t : T * M * Tᵀ = 1 := k Q O
  refine ⟨b, mul_eq_one_comm.1 O, O, D, x, y, z, y ▸ b, Z, by simp [matAct, x, Z.ne'], by simp [matAct, x, Z], by simp [matAct, x, Z, mul_neg_iff, Z.le], by simp [x, t, smul_smul, sq], ?_, ?_⟩
  · intro R r S
    have := mul_eq_one_comm.1 r
    exact ⟨by simp [S, a]; grind, k R r, P m (k R r)⟩
  · intro U u p V
    have j := K u 1
    simp [matAct] at j
    simp only [V, K u, j, E]
    rw [mul_assoc, mul_eq_one_comm] at t
    simp [← Matrix.ext_iff, forall_fin_two, mul_apply, x, y, b.ne'] at t
    apply Complex.ext <;> simp [x, y] <;> grind only
