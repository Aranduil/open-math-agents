import OMAStatements.S_mo_357402

/-!
# Proof of explicit bound on `‖f''‖_∞` for a natural cubic spline (MO #357402)

We establish the tridiagonal relation `h_{j} k_{j} + 2 (h_{j} + h_{j+1}) k_{j+1} + h_{j+1} k_{j+2} =
6 ((v_{j+2} - v_{j+1})/h_{j+1} - (v_{j+1} - v_j)/h_j)` for `k_i = f''(x_i)` from cubic
polynomial derivative identities and `C^2` matching across knots, then apply diagonal dominance
at a knot maximizing `|k_m|` and convexity of `|f''|` on each affine subinterval.
-/

namespace OMA.P_mo_357402

open Set Finset

private lemma poly_deg_le_3_eval (P : Polynomial ℝ) (hP : P.natDegree ≤ 3) (t : ℝ) :
    P.eval t = P.coeff 0 + P.coeff 1 * t + P.coeff 2 * t ^ 2 + P.coeff 3 * t ^ 3 := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  ring

private lemma poly_deg_le_3_deriv (P : Polynomial ℝ) (hP : P.natDegree ≤ 3) (t : ℝ) :
    P.derivative.eval t = P.coeff 1 + 2 * P.coeff 2 * t + 3 * P.coeff 3 * t ^ 2 := by
  have hd : P.derivative.natDegree ≤ 2 := by
    have := Polynomial.natDegree_derivative_le (p := P)
    omega
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Polynomial.coeff_derivative]
  norm_num
  ring

private lemma poly_deg_le_3_deriv2 (P : Polynomial ℝ) (hP : P.natDegree ≤ 3) (t : ℝ) :
    P.derivative.derivative.eval t = 2 * P.coeff 2 + 6 * P.coeff 3 * t := by
  have hd : P.derivative.derivative.natDegree ≤ 1 := by
    have h1 := Polynomial.natDegree_derivative_le (p := P)
    have h2 := Polynomial.natDegree_derivative_le (p := P.derivative)
    omega
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Polynomial.coeff_derivative]
  norm_num
  ring

private lemma cubic_deriv_left (P : Polynomial ℝ) (hP : P.natDegree ≤ 3) {a b : ℝ} (hab : a < b) :
    P.derivative.eval a =
      (P.eval b - P.eval a) / (b - a) -
        (2 * P.derivative.derivative.eval a + P.derivative.derivative.eval b) * (b - a) / 6 := by
  rw [poly_deg_le_3_eval P hP a, poly_deg_le_3_eval P hP b,
    poly_deg_le_3_deriv P hP a, poly_deg_le_3_deriv2 P hP a, poly_deg_le_3_deriv2 P hP b]
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  field_simp [hba]
  ring

private lemma cubic_deriv_right (P : Polynomial ℝ) (hP : P.natDegree ≤ 3) {a b : ℝ} (hab : a < b) :
    P.derivative.eval b =
      (P.eval b - P.eval a) / (b - a) +
        (P.derivative.derivative.eval a + 2 * P.derivative.derivative.eval b) * (b - a) / 6 := by
  rw [poly_deg_le_3_eval P hP a, poly_deg_le_3_eval P hP b,
    poly_deg_le_3_deriv P hP b, poly_deg_le_3_deriv2 P hP a, poly_deg_le_3_deriv2 P hP b]
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  field_simp [hba]
  ring

private lemma cubic_deriv2_bound (P : Polynomial ℝ) (hP : P.natDegree ≤ 3) {a b t : ℝ}
    (hab : a < b) (ht : t ∈ Set.Icc a b) :
    |P.derivative.derivative.eval t| ≤
      max |P.derivative.derivative.eval a| |P.derivative.derivative.eval b| := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hba_ne : b - a ≠ 0 := hba_pos.ne'
  have hlin : P.derivative.derivative.eval t =
      ((b - t) * P.derivative.derivative.eval a +
        (t - a) * P.derivative.derivative.eval b) / (b - a) := by
    rw [poly_deg_le_3_deriv2 P hP t, poly_deg_le_3_deriv2 P hP a, poly_deg_le_3_deriv2 P hP b]
    field_simp [hba_ne]
    ring
  rw [hlin, abs_div, abs_of_pos hba_pos, div_le_iff₀ hba_pos]
  have hbt : 0 ≤ b - t := sub_nonneg.mpr ht.2
  have hta : 0 ≤ t - a := sub_nonneg.mpr ht.1
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hbt, abs_of_nonneg hta]
  rw [show b-a = (b-t)+(t-a) by ring, mul_add, mul_comm _ (b-t), mul_comm _ (t-a)]
  gcongr
  · exact le_max_left _ _
  · exact le_max_right _ _

private lemma peak {a b c u v w r : ℝ} (ab : a < b) (bc : b < c)
    (hu : |u| ≤ |v|) (hw : |w| ≤ |v|)
    (h : (b-a)*u + 2*(c-a)*v + (c-b)*w = 6*r) :
    |v| ≤ 6 * (|r| / (c-a)) := by
  have h1 := sub_pos.mpr ab
  have h2 := sub_pos.mpr bc
  have h3 := sub_pos.mpr (ab.trans bc)
  have he : |2*(c-a)*v| ≤ |6*r| + |(b-a)*u| + |(c-b)*w| := by
    rw [show 2*(c-a)*v = 6*r-(b-a)*u-(c-b)*w by linarith]
    exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  simp only [abs_mul, abs_of_pos h1, abs_of_pos h2, abs_of_pos h3,
    abs_of_pos (show (0:ℝ)<2 by norm_num), abs_of_pos (show (0:ℝ)<6 by norm_num)] at he
  rw [← mul_div_assoc, le_div_iff₀ h3]
  linarith [mul_le_mul_of_nonneg_left hu h1.le, mul_le_mul_of_nonneg_left hw h2.le]

private lemma derivs_within_Icc_eq_poly {a b x0 x1 : ℝ} (hab : a < b) (hx01 : x0 < x1)
    (hsub : Set.Icc x0 x1 ⊆ Set.Icc a b)
    {f : ℝ → ℝ} (hf_c2 : ContDiffOn ℝ 2 f (Set.Icc a b))
    {P : Polynomial ℝ} (hP : ∀ t ∈ Set.Icc x0 x1, f t = P.eval t)
    {t : ℝ} (ht : t ∈ Set.Icc x0 x1) :
    derivWithin f (Set.Icc a b) t = P.derivative.eval t ∧
      iteratedDerivWithin 2 f (Set.Icc a b) t = P.derivative.derivative.eval t := by
  have hu_all : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  have hu_sub : UniqueDiffWithinAt ℝ (Set.Icc x0 x1) t := (uniqueDiffOn_Icc hx01) t ht
  have hdiff1 : DifferentiableOn ℝ f (Set.Icc a b) := hf_c2.differentiableOn (by norm_num)
  have hd1 : ∀ s ∈ Set.Icc x0 x1, derivWithin f (Set.Icc a b) s = P.derivative.eval s := by
    intro s hs
    have ha : HasDerivWithinAt f (derivWithin f (Set.Icc a b) s) (Set.Icc x0 x1) s :=
      (hdiff1 s (hsub hs)).hasDerivWithinAt.mono hsub
    have hb : HasDerivWithinAt f (P.derivative.eval s) (Set.Icc x0 x1) s :=
      (Polynomial.hasDerivAt P s).hasDerivWithinAt.congr (fun y hy => hP y hy) (hP s hs)
    exact (ha.derivWithin ((uniqueDiffOn_Icc hx01) s hs)).symm.trans
      (hb.derivWithin ((uniqueDiffOn_Icc hx01) s hs))
  refine ⟨hd1 t ht, ?_⟩
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ]
  have hdiff2 : DifferentiableOn ℝ (iteratedDerivWithin 1 f (Set.Icc a b)) (Set.Icc a b) :=
    hf_c2.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num) hu_all
  have hd1' : ∀ s ∈ Set.Icc x0 x1,
      iteratedDerivWithin 1 f (Set.Icc a b) s = P.derivative.eval s := by
    intro s hs
    rw [iteratedDerivWithin_one]
    exact hd1 s hs
  have ha2 : HasDerivWithinAt (iteratedDerivWithin 1 f (Set.Icc a b))
      (derivWithin (iteratedDerivWithin 1 f (Set.Icc a b)) (Set.Icc a b) t) (Set.Icc x0 x1) t :=
    (hdiff2 t (hsub ht)).hasDerivWithinAt.mono hsub
  have hb2 : HasDerivWithinAt (iteratedDerivWithin 1 f (Set.Icc a b))
      (P.derivative.derivative.eval t) (Set.Icc x0 x1) t :=
    (Polynomial.hasDerivAt P.derivative t).hasDerivWithinAt.congr
      (fun y hy => hd1' y hy) (hd1' t ht)
  exact (ha2.derivWithin hu_sub).symm.trans (hb2.derivWithin hu_sub)

private lemma exists_interval_mem {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) (_hx : StrictMono x)
    {t : ℝ} (ht : t ∈ Set.Icc (x ⟨0, by omega⟩) (x ⟨n - 1, by omega⟩)) :
    ∃ i : Fin (n - 1), t ∈ Set.Icc (x ⟨i.1, by omega⟩) (x ⟨i.1 + 1, by omega⟩) := by
  suffices h : ∀ (k : ℕ) (hk : k + 1 < n), x ⟨0, by omega⟩ ≤ t → t ≤ x ⟨k + 1, hk⟩ →
      ∃ i : Fin (n - 1), t ∈ Set.Icc (x ⟨i.1, by omega⟩) (x ⟨i.1 + 1, by omega⟩) by
    have hlast : t ≤ x ⟨n - 2 + 1, by omega⟩ := by
      have heq : (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [heq]
      exact ht.2
    exact h (n - 2) (by omega) ht.1 hlast
  intro k hk h0 hkt
  induction k with
  | zero => exact ⟨⟨0, by omega⟩, h0, hkt⟩
  | succ k ih =>
    by_cases hle : t ≤ x ⟨k + 1, by omega⟩
    · exact ih (by omega) h0 hle
    · exact ⟨⟨k + 1, by omega⟩, le_of_not_ge hle, hkt⟩

end OMA.P_mo_357402

set_option maxHeartbeats 1200000 in
open OMA.P_mo_357402 Set Finset in
theorem OMA.solution : type_of% @OMA.S_mo_357402.main := by
  intro n hn x v hx f hf_interp hf_c2 hf_cubic hf_nat0 hf_nat1 t ht
  set I_all := Set.Icc (x ⟨0, by omega⟩) (x ⟨n - 1, by omega⟩)
  have hab : x ⟨0, by omega⟩ < x ⟨n - 1, by omega⟩ :=
    hx (show (⟨0, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ by simp [Fin.lt_def]; omega)
  choose P hP_deg hP_eq using fun i : Fin (n - 1) => hf_cubic i.1 (by omega)
  have hsub : ∀ i : Fin (n - 1),
      Set.Icc (x ⟨i.1, by omega⟩) (x ⟨i.1 + 1, by omega⟩) ⊆ I_all := by
    intro i
    apply Set.Icc_subset_Icc
    · exact hx.monotone (by simp [Fin.le_def])
    · exact hx.monotone (by simp [Fin.le_def])
  let k : Fin n → ℝ := fun i => iteratedDerivWithin 2 f I_all (x i)
  have hk0 : k ⟨0, by omega⟩ = 0 := hf_nat0
  have hk1 : k ⟨n - 1, by omega⟩ = 0 := hf_nat1
  have hP_prop : ∀ (i : Fin (n - 1)) (s : ℝ),
      s ∈ Set.Icc (x ⟨i.1, by omega⟩) (x ⟨i.1 + 1, by omega⟩) →
      derivWithin f I_all s = (P i).derivative.eval s ∧
        iteratedDerivWithin 2 f I_all s = (P i).derivative.derivative.eval s :=
    fun i s hs =>
      derivs_within_Icc_eq_poly hab
        (hx (show (⟨i.1, by omega⟩ : Fin n) < ⟨i.1 + 1, by omega⟩ by simp [Fin.lt_def]))
        (hsub i) hf_c2 (hP_eq i) hs
  let A (j : Fin (n-2)) : Fin n := ⟨j.val, by omega⟩
  let B (j : Fin (n-2)) : Fin n := ⟨j.val+1, by omega⟩
  let C (j : Fin (n-2)) : Fin n := ⟨j.val+2, by omega⟩
  let d (j : Fin (n-2)) := (v (C j)-v (B j))/(x (C j)-x (B j)) -
    (v (B j)-v (A j))/(x (B j)-x (A j))
  let R (j : Fin (n-2)) := |d j| / (x (C j)-x (A j))
  have ab (j) : x (A j) < x (B j) := hx (Nat.lt_succ_self j.val)
  have bc (j) : x (B j) < x (C j) := hx (Nat.lt_succ_self (j.val+1))
  have tri (j) : (x (B j)-x (A j))*k (A j) + 2*(x (C j)-x (A j))*k (B j) +
      (x (C j)-x (B j))*k (C j) = 6*d j := by
    let l : Fin (n-1) := ⟨j.val, by omega⟩
    let r : Fin (n-1) := ⟨j.val+1, by omega⟩
    have ha : x (A j) ∈ Set.Icc (x (A j)) (x (B j)) := ⟨le_rfl, (ab j).le⟩
    have hb : x (B j) ∈ Set.Icc (x (A j)) (x (B j)) := ⟨(ab j).le, le_rfl⟩
    have hc : x (B j) ∈ Set.Icc (x (B j)) (x (C j)) := ⟨le_rfl, (bc j).le⟩
    have hd : x (C j) ∈ Set.Icc (x (B j)) (x (C j)) := ⟨(bc j).le, le_rfl⟩
    have e := (hP_prop l _ hb).1.symm.trans (hP_prop r _ hc).1
    rw [cubic_deriv_right _ (hP_deg l) (ab j), cubic_deriv_left _ (hP_deg r) (bc j),
      ← hP_eq l _ hb, ← hP_eq l _ ha, ← hP_eq r _ hc, ← hP_eq r _ hd,
      ← (hP_prop l _ ha).2, ← (hP_prop l _ hb).2, ← (hP_prop r _ hc).2,
      ← (hP_prop r _ hd).2, hf_interp, hf_interp, hf_interp] at e
    dsimp only [d,k]
    linarith only [e]
  obtain ⟨m, _, hm_max⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n => |k i|)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hkm_bound : |k m| ≤ 6 * univ.sup' ⟨⟨0, by omega⟩, mem_univ _⟩ R := by
    by_cases hz : k m = 0
    · let j : Fin (n-2) := ⟨0, by omega⟩
      rw [hz, abs_zero]
      exact mul_nonneg (by norm_num) ((div_nonneg (abs_nonneg _) (sub_pos.mpr
        ((ab j).trans (bc j))).le).trans (le_sup' R (mem_univ j)))
    have h0 : m.val ≠ 0 := fun h => hz ((congrArg k (Fin.ext h)).trans hk0)
    have h1 : m.val ≠ n-1 := fun h => hz ((congrArg k (Fin.ext h)).trans hk1)
    let j : Fin (n-2) := ⟨m.val-1, by omega⟩
    have he : B j = m := Fin.ext (by dsimp [B,j]; omega)
    rw [← he] at hm_max ⊢
    exact (peak (ab j) (bc j) (hm_max _ (mem_univ _)) (hm_max _ (mem_univ _))
      (tri j)).trans (mul_le_mul_of_nonneg_left (le_sup' R (mem_univ j)) (by norm_num))
  obtain ⟨i, hti⟩ := exists_interval_mem (by omega) x hx ht
  have hxi : x ⟨i.1, by omega⟩ < x ⟨i.1 + 1, by omega⟩ :=
    hx (show (⟨i.1, by omega⟩ : Fin n) < ⟨i.1 + 1, by omega⟩ by simp [Fin.lt_def])
  rw [(hP_prop i t hti).2]
  have hb := cubic_deriv2_bound (P i) (hP_deg i) hxi hti
  have hk_L : (P i).derivative.derivative.eval (x ⟨i.1, by omega⟩) = k ⟨i.1, by omega⟩ :=
    (hP_prop i _ ⟨le_rfl, hxi.le⟩).2.symm
  have hk_R : (P i).derivative.derivative.eval (x ⟨i.1 + 1, by omega⟩) = k ⟨i.1 + 1, by omega⟩ :=
    (hP_prop i _ ⟨hxi.le, le_rfl⟩).2.symm
  rw [hk_L, hk_R] at hb
  exact hb.trans (max_le (hm_max _ (Finset.mem_univ _)) (hm_max _ (Finset.mem_univ _))) |>.trans hkm_bound
