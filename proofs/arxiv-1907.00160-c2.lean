import OMAStatements.S_arxiv_1907_00160_c2
import Mathlib
namespace OMA.P_arxiv_1907_00160_c2
open Matrix
open OMA.S_arxiv_1907_00160_c2

private noncomputable def p : Process 2 1 where
  changeRate := 1
  shareRate := 1
  changeRate_pos := one_pos
  shareRate_pos := one_pos
  changeMixed := 0
  changeExclusive := 0
  offspringMixed := !![2, 3; 3, 2]
  offspringExclusive := !![3]
  offspringAcross := !![4; 0]
  changeMixed_nonneg := fun _ _ => le_rfl
  changeExclusive_nonneg := fun _ _ => le_rfl
  changeMixed_substochastic := fun _ => by simp
  changeExclusive_substochastic := fun _ => by simp
  offspringMixed_nonneg := fun i j => by fin_cases i <;> fin_cases j <;> simp
  offspringExclusive_nonneg := fun i j => by fin_cases i; fin_cases j; simp
  offspringAcross_nonneg := fun i j => by fin_cases i <;> fin_cases j <;> simp
  decomposes := ⟨0, 0, by simp⟩
  mixedIrreducible := fun i j => Relation.ReflTransGen.single (by
    fin_cases i <;> fin_cases j <;> simp)
  exclusiveIrreducible := fun i j => by
    rw [Subsingleton.elim i j]

private noncomputable def Z (t : ℝ) : Fin 1 → ℝ := fun _ => 3 * Real.exp t - 3

private noncomputable def Y (t : ℝ) : Fin 2 → ℝ :=
  ![-(5 / 3) - 3 / 2 * Real.exp t + 10 / 3 * Real.exp (3 * t) - 1 / 6 * Real.exp (-3 * t),
    1 - 9 / 2 * Real.exp t + 10 / 3 * Real.exp (3 * t) + 1 / 6 * Real.exp (-3 * t)]

private lemma duh (y F : ℝ → ℝ) (hF : Continuous F) (h0 : y 0 = 0)
    (hy : ∀ t, HasDerivAt y (-2 * y t + F t) t) (t : ℝ) :
    y t = ∫ s in (0 : ℝ)..t, Real.exp (-(1 + 1) * s) * F (t - s) := by
  have hd : ∀ s, HasDerivAt (fun s => -(Real.exp (-(1 + 1) * s) * y (t - s)))
      (Real.exp (-(1 + 1) * s) * F (t - s)) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (-(1 + 1) * s))
        (Real.exp (-(1 + 1) * s) * (-(1 + 1) * 1)) s :=
      ((hasDerivAt_id s).const_mul (-(1 + 1) : ℝ)).exp
    have h2 : HasDerivAt (fun s => y (t - s)) ((-2 * y (t - s) + F (t - s)) * (0 - 1)) s :=
      (hy (t - s)).comp s ((hasDerivAt_const s t).sub (hasDerivAt_id s))
    refine (h1.mul h2).neg.congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [h0]

private lemma d1 (t : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (3 * t)) (3 * Real.exp (3 * t)) t := by
  refine ((hasDerivAt_id t).const_mul (3 : ℝ)).exp.congr_deriv ?_
  simp [mul_comm]

private lemma d2 (t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-3 * t)) (-3 * Real.exp (-3 * t)) t := by
  refine ((hasDerivAt_id t).const_mul (-3 : ℝ)).exp.congr_deriv ?_
  simp [mul_comm]

private lemma srcZ (t : ℝ) (i : Fin 1) : p.exclusiveSource Z t i = 9 * Real.exp t - 6 := by
  fin_cases i
  simp [Process.exclusiveSource, p, Z]
  ring

private lemma srcY0 (t : ℝ) : p.mixedSource Y Z t 0 = 2 * (1 + Y t 0) + 3 * (1 + Y t 1) +
    4 * (3 * Real.exp t - 2) := by
  simp [Process.mixedSource, p, Z, Fin.sum_univ_two]
  ring

private lemma srcY1 (t : ℝ) : p.mixedSource Y Z t 1 = 3 * (1 + Y t 0) + 2 * (1 + Y t 1) := by
  simp [Process.mixedSource, p, Z, Fin.sum_univ_two]

private lemma cY0 : Continuous fun t => Y t 0 := by
  simp only [Y, Matrix.cons_val_zero]; fun_prop

private lemma cY1 : Continuous fun t => Y t 1 := by
  simp only [Y, Matrix.cons_val_one]; fun_prop

private lemma shares : p.expectedShares Y Z := by
  have r1 : p.changeRate = 1 := rfl
  have r2 : p.shareRate = 1 := rfl
  refine ⟨fun i => ?_, fun i => ?_, fun t _ i => ?_, fun t _ i => ?_⟩
  · fin_cases i
    · exact cY0.continuousOn
    · exact cY1.continuousOn
  · unfold Z; fun_prop
  · rw [r1, r2]
    fin_cases i
    · refine duh (fun t => Y t 0) (fun t => p.mixedSource Y Z t 0) ?_ ?_ ?_ t
      · simp only [srcY0]
        have := cY0; have := cY1; fun_prop
      · norm_num [Y]
      · intro t
        simp only [srcY0, Y, Matrix.cons_val_zero, Matrix.cons_val_one]
        refine ((((hasDerivAt_const t (-(5 / 3 : ℝ))).sub
          ((Real.hasDerivAt_exp t).const_mul (3 / 2))).add ((d1 t).const_mul (10 / 3))).sub
          ((d2 t).const_mul (1 / 6))).congr_deriv ?_
        ring
    · refine duh (fun t => Y t 1) (fun t => p.mixedSource Y Z t 1) ?_ ?_ ?_ t
      · simp only [srcY1]
        have := cY0; have := cY1; fun_prop
      · norm_num [Y]
      · intro t
        simp only [srcY1, Y, Matrix.cons_val_zero, Matrix.cons_val_one]
        refine ((((hasDerivAt_const t (1 : ℝ)).sub
          ((Real.hasDerivAt_exp t).const_mul (9 / 2))).add ((d1 t).const_mul (10 / 3))).add
          ((d2 t).const_mul (1 / 6))).congr_deriv ?_
        ring
  · rw [r1, r2]
    refine duh (fun t => Z t i) (fun t => p.exclusiveSource Z t i) ?_ ?_ ?_ t
    · simp only [srcZ]; fun_prop
    · simp [Z]
    · intro t
      simp only [srcZ, Z]
      refine (((Real.hasDerivAt_exp t).const_mul 3).sub_const 3).congr_deriv ?_
      ring

private lemma genM : p.mixedGenerator = !![0, 3; 3, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Process.mixedGenerator, p]

private lemma rate {b : ℝ} (h : IsRate p.mixedGenerator b) : b = 3 ∨ b = -3 := by
  obtain ⟨v, hv, h⟩ := h
  rw [genM] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  by_contra hb
  push Not at hb
  have hb' : (9 : ℝ) - b * b ≠ 0 := fun e => by
    have : (b - 3) * (b + 3) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact hb.1 (by linarith)
    · exact hb.2 (by linarith)
  have e0 : v 0 = 0 := (mul_eq_zero.1 (show (9 - b * b) * v 0 = 0 by
    linear_combination 3 * h1 + b * h0)).resolve_left hb'
  have e1 : v 1 = 0 := (mul_eq_zero.1 (show (9 - b * b) * v 1 = 0 by
    linear_combination 3 * h0 + b * h1)).resolve_left hb'
  exact hv (by ext i; fin_cases i <;> simp [e0, e1])

theorem main : ¬ (type_of% @OMA.S_arxiv_1907_00160_c2.main) := by
  intro H
  obtain ⟨b, hb, g, h, o, hy⟩ := H 2 1 (by norm_num) (by norm_num) p 1 one_pos
    ⟨fun _ => 1, fun _ => one_pos, by
      ext i; fin_cases i; norm_num [Process.exclusiveGenerator, p, Matrix.mulVec, dotProduct]⟩
    ⟨3, by norm_num, ⟨fun _ => 1, fun _ => one_pos, by
      rw [genM]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩,
      fun b hb hp => (rate hb).resolve_right (by linarith)⟩
    (fun b hb => by rcases rate hb with rfl | rfl <;> norm_num) Y Z shares
  have key : ∀ x : ℝ, 1 ≤ x → ∀ c : ℝ, Real.exp (b * Real.log x) = c →
      -(5 / 3) - 3 / 2 * x + 10 / 3 * x ^ 3 - 1 / 6 * (x ^ 3)⁻¹ = g 0 + h 0 * x + o 0 * c := by
    intro x hx c hc
    have hx0 : 0 < x := by linarith
    have h1 := hy (Real.log x) (Real.log_nonneg hx) 0
    have e3 : Real.exp (3 * Real.log x) = x ^ 3 := by
      rw [show (3 : ℝ) * Real.log x = ((3 : ℕ) : ℝ) * Real.log x by norm_num, Real.exp_nat_mul,
        Real.exp_log hx0]
    have e4 : Real.exp (-3 * Real.log x) = (x ^ 3)⁻¹ := by
      rw [neg_mul, Real.exp_neg, e3]
    rw [hc, one_mul, Real.exp_log hx0] at h1
    simp only [Y, Matrix.cons_val_zero, e3, e4, Real.exp_log hx0] at h1
    exact h1
  have e3 : ∀ x : ℝ, 0 < x → Real.exp (3 * Real.log x) = x ^ 3 := fun x hx0 => by
    rw [show (3 : ℝ) * Real.log x = ((3 : ℕ) : ℝ) * Real.log x by norm_num, Real.exp_nat_mul,
      Real.exp_log hx0]
  rcases rate hb with rfl | rfl
  · have k1 := key 1 (by norm_num) _ (e3 1 (by norm_num))
    have k2 := key 2 (by norm_num) _ (e3 2 (by norm_num))
    have k3 := key 3 (by norm_num) _ (e3 3 (by norm_num))
    have k4 := key 4 (by norm_num) _ (e3 4 (by norm_num))
    norm_num at k1 k2 k3 k4
    linarith
  · have e4 : ∀ x : ℝ, 0 < x → Real.exp (-3 * Real.log x) = (x ^ 3)⁻¹ := fun x hx0 => by
      rw [neg_mul, Real.exp_neg, e3 x hx0]
    have k1 := key 1 (by norm_num) _ (e4 1 (by norm_num))
    have k2 := key 2 (by norm_num) _ (e4 2 (by norm_num))
    have k3 := key 3 (by norm_num) _ (e4 3 (by norm_num))
    have k4 := key 4 (by norm_num) _ (e4 4 (by norm_num))
    norm_num at k1 k2 k3 k4
    linarith

end OMA.P_arxiv_1907_00160_c2
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1907_00160_c2.main) := OMA.P_arxiv_1907_00160_c2.main
