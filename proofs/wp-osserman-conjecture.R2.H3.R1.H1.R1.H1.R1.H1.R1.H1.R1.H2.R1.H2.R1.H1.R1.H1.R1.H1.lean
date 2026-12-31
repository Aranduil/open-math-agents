import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1

open scoped BigOperators

section BasicHelpers

private lemma poly2_zero {a0 a1 a2 : ℝ}
    (h : ∀ t : ℝ, a0 + a1 * t + a2 * t ^ 2 = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 := by
  have h0 := h 0; have h1 := h 1; have hm1 := h (-1)
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma poly3_zero {a0 a1 a2 a3 : ℝ}
    (h : ∀ t : ℝ, a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3 = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 := by
  have h0 := h 0; have h1 := h 1; have hm1 := h (-1); have h2 := h 2
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma dot_mulVec_symm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.transpose = M)
    (u v : Fin n → ℝ) :
    ∑ i, (M.mulVec u i) * v i = ∑ i, u i * (M.mulVec v i) := by
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hji : M j i = M i j := congrFun (congrFun hM i) j; rw [hji]; ring

private lemma dot_idemp_sq {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hPT : P.transpose = P) (hPsq : P * P = P) (u : Fin n → ℝ) :
    ∑ i, (P.mulVec u i) * (P.mulVec u i) = ∑ i, u i * (P.mulVec u i) := by
  rw [dot_mulVec_symm hPT, Matrix.mulVec_mulVec, hPsq]

private lemma vec_pos_of_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) :
    0 < ∑ i, x i * x i :=
  lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h0 =>
    hx (funext fun i => mul_self_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun a _ => mul_self_nonneg _).1 h0.symm i (Finset.mem_univ i)))

private lemma eq_zero_of_sum_sq_zero {n : ℕ} {x : Fin n → ℝ}
    (h : ∑ i, x i * x i = 0) : x = 0 := by
  funext i
  exact mul_self_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun a _ => mul_self_nonneg _).1 h i (Finset.mem_univ i))

private lemma finrank_range_idemp {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P * P = P) {k : ℕ} (htr : P.trace = (k : ℝ)) :
    Module.finrank ℝ (LinearMap.range P.toLin') = k := by
  have hid : IsIdempotentElem P.toLin' := by
    show P.toLin' ∘ₗ P.toLin' = P.toLin'
    rw [← Matrix.toLin'_mul, hP]
  have h1 : (Module.finrank ℝ (LinearMap.range P.toLin') : ℝ) = (k : ℝ) := by
    rw [← (LinearMap.IsIdempotentElem.isProj_range _ hid).trace, Matrix.trace_toLin'_eq, htr]
  exact_mod_cast h1

private lemma exists_unit_of_symm_idemp_trace_pos {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hPsq : P * P = P) (hPtr : 0 < P.trace) :
    ∃ u : Fin n → ℝ, (∑ i, u i * u i = 1) ∧ P.mulVec u = u := by
  have hPne : P ≠ 0 := by intro h0; rw [h0, Matrix.trace_zero] at hPtr; linarith
  have hex : ∃ i j : Fin n, P i j ≠ 0 := by
    by_contra hall; push Not at hall; exact hPne (Matrix.ext hall)
  obtain ⟨i0, j0, hij0⟩ := hex
  set w : Fin n → ℝ := P.mulVec (Pi.single j0 1)
  have hwi0 : w i0 = P i0 j0 := by
    simp only [w, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single j0 (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp)]; simp
  have hnw : 0 < ∑ i, w i * w i := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h0 => ?_
    have hi := mul_self_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 h0.symm i0 (Finset.mem_univ i0))
    rw [hwi0] at hi; exact hij0 hi
  set r := Real.sqrt (∑ i, w i * w i)
  have hr2 : r ^ 2 = ∑ i, w i * w i := Real.sq_sqrt hnw.le
  refine ⟨r⁻¹ • w, ?_, ?_⟩
  · have : ∑ i, (r⁻¹ * w i) * (r⁻¹ * w i) = (r ^ 2)⁻¹ * ∑ i, w i * w i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    simp only [Pi.smul_apply, smul_eq_mul, this, hr2, inv_mul_cancel₀ hnw.ne']
  · simp only [w, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hPsq]

private lemma exists_two_orthonormal_in_idemp {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hPT : P.transpose = P) (hPsq : P * P = P) (hPtr : 2 ≤ P.trace) :
    ∃ u1 u2 : Fin n → ℝ,
      (∑ i, u1 i * u1 i = 1) ∧ (∑ i, u2 i * u2 i = 1) ∧ (∑ i, u1 i * u2 i = 0) ∧
      P.mulVec u1 = u1 ∧ P.mulVec u2 = u2 := by
  obtain ⟨u1, hu1, hPu1⟩ := exists_unit_of_symm_idemp_trace_pos hPsq (by linarith)
  set Q : Matrix (Fin n) (Fin n) ℝ := P - Matrix.vecMulVec u1 u1
  have hPu1_vec : P * Matrix.vecMulVec u1 u1 = Matrix.vecMulVec u1 u1 := by
    rw [Matrix.mul_vecMulVec, hPu1]
  have hvec_P : Matrix.vecMulVec u1 u1 * P = Matrix.vecMulVec u1 u1 := by
    have h := congrArg Matrix.transpose hPu1_vec
    simp only [Matrix.transpose_mul, Matrix.transpose_vecMulVec, hPT] at h; exact h
  have hvec_sq : Matrix.vecMulVec u1 u1 * Matrix.vecMulVec u1 u1 = Matrix.vecMulVec u1 u1 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
    have : ∑ k, u1 i * u1 k * (u1 k * u1 j) = u1 i * u1 j * ∑ k, u1 k * u1 k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [this, hu1, mul_one]
  have hQsq : Q * Q = Q := by
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, hPsq, hPu1_vec, hvec_P, hvec_sq]; abel
  have hQtr : 0 < Q.trace := by
    have htrv : (Matrix.vecMulVec u1 u1).trace = 1 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply]; exact hu1
    simp only [Q, Matrix.trace_sub, htrv]; linarith
  obtain ⟨u2, hu2, hQu2⟩ := exists_unit_of_symm_idemp_trace_pos hQsq hQtr
  have hu12 : ∑ i, u1 i * u2 i = 0 := by
    have hPQ : P * Q = Q := by simp only [Q, Matrix.mul_sub, hPsq, hPu1_vec]
    have hQ1 : Q.mulVec u1 = 0 := by
      simp only [Q, Matrix.sub_mulVec, hPu1]
      ext i; simp only [Matrix.vecMulVec, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.sub_apply, Pi.zero_apply]
      have : ∑ j, u1 i * u1 j * u1 j = u1 i * ∑ j, u1 j * u1 j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [this, hu1, mul_one, sub_self]
    have hQT : Q.transpose = Q := by simp [Q, Matrix.transpose_sub, hPT, Matrix.transpose_vecMulVec]
    rw [← hQu2, ← dot_mulVec_symm hQT, hQ1]; simp
  have hPu2 : P.mulVec u2 = u2 := by
    have hPQ : P * Q = Q := by simp only [Q, Matrix.mul_sub, hPsq, hPu1_vec]
    rw [← hQu2, Matrix.mulVec_mulVec, hPQ]
  exact ⟨u1, u2, hu1, hu2, hu12, hPu1, hPu2⟩

private lemma exists_real_root_monic_odd9 {f : Polynomial ℝ}
    (hmon : f.Monic) (hdeg : f.natDegree = 9) : ∃ r : ℝ, f.eval r = 0 := by
  have hdeg_pos : (0 : WithBot ℕ) < f.degree := by
    rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0] at hdeg; simp at hdeg), hdeg]
    exact WithBot.coe_lt_coe.2 (by norm_num)
  have hlc : f.leadingCoeff = 1 := hmon.leadingCoeff
  have htop : Filter.Tendsto (fun x : ℝ => f.eval x) Filter.atTop Filter.atTop :=
    f.tendsto_atTop_of_leadingCoeff_nonneg hdeg_pos (by linarith)
  set g : Polynomial ℝ := f.comp (-Polynomial.X)
  have hg_eval : ∀ x : ℝ, g.eval x = f.eval (-x) := fun x => by
    simp [g, Polynomial.eval_comp]
  have hg_ndeg : g.natDegree = 9 := by
    simp [g, Polynomial.natDegree_comp, hdeg]
  have hg_deg_pos : (0 : WithBot ℕ) < g.degree := by
    rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0] at hg_ndeg; simp at hg_ndeg), hg_ndeg]
    exact WithBot.coe_lt_coe.2 (by norm_num)
  have hg_lc : g.leadingCoeff = -1 := by
    rw [show g = f.comp (-Polynomial.X) from rfl, Polynomial.comp_neg_X_leadingCoeff_eq, hdeg, hlc]; norm_num
  have hbot : Filter.Tendsto (fun x : ℝ => g.eval x) Filter.atTop Filter.atBot :=
    g.tendsto_atBot_of_leadingCoeff_nonpos hg_deg_pos (by linarith)
  obtain ⟨M1, hM1⟩ := (Filter.tendsto_atTop.1 htop 1).exists_forall_of_atTop
  obtain ⟨M2, hM2⟩ := (Filter.tendsto_atBot.1 hbot (-1)).exists_forall_of_atTop
  set M := max (max M1 M2) 1
  have hM_ge1 : 1 ≤ M := le_max_right _ _
  have hM_geM1 : M1 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM_geM2 : M2 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hpos : 0 ≤ f.eval M := by linarith [hM1 M hM_geM1]
  have hneg : f.eval (-M) ≤ 0 := by
    have := hM2 M hM_geM2; rw [hg_eval] at this; linarith
  have hle : -M ≤ M := by linarith
  have hmem : (0 : ℝ) ∈ Set.Icc (f.eval (-M)) (f.eval M) := ⟨hneg, hpos⟩
  obtain ⟨r, -, hr⟩ := intermediate_value_Icc hle f.continuous.continuousOn hmem
  exact ⟨r, hr⟩

private lemma exists_singular_pencil_odd9 (M1 M2 : Matrix (Fin 9) (Fin 9) ℝ) :
    ∃ (c1 c2 : ℝ) (w : Fin 9 → ℝ), (c1 ≠ 0 ∨ c2 ≠ 0) ∧ w ≠ 0 ∧ (c1 • M1 + c2 • M2).mulVec w = 0 := by
  by_cases h1 : M1.det = 0
  · obtain ⟨w, hwne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h1
    exact ⟨1, 0, w, Or.inl one_ne_zero, hwne, by simpa using hw0⟩
  · have hu : IsUnit M1.det := isUnit_iff_ne_zero.2 h1
    have hM1inv : M1 * M1⁻¹ = 1 := Matrix.mul_nonsing_inv M1 hu
    set K : Matrix (Fin 9) (Fin 9) ℝ := M1⁻¹ * M2
    have hdeg : K.charpoly.natDegree = 9 := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    obtain ⟨r, hr⟩ := exists_real_root_monic_odd9 (Matrix.charpoly_monic K) hdeg
    have hdet0 : (r • (1 : Matrix (Fin 9) (Fin 9) ℝ) - K).det = 0 := by
      have hspec : r ∈ spectrum ℝ K := Matrix.mem_spectrum_iff_not_isUnit_eval_charpoly.2 (by rw [hr]; simp)
      have hnu : ¬ IsUnit (r • (1 : Matrix (Fin 9) (Fin 9) ℝ) - K) := by
        simpa [spectrum, resolventSet, Algebra.algebraMap_eq_smul_one] using hspec
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hnu
      exact hnu
    obtain ⟨w, hwne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
    refine ⟨r, -1, w, Or.inr (by norm_num), hwne, ?_⟩
    have hK : M1 * (r • 1 - K) = r • M1 + (-1 : ℝ) • M2 := by
      have hM1K : M1 * K = M2 := by simp only [K, ← Matrix.mul_assoc, hM1inv, Matrix.one_mul]
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, hM1K]
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [← hK, ← Matrix.mulVec_mulVec, hw0, Matrix.mulVec_zero]

private lemma symm3_add_smul {n : ℕ} {S : Fin n → Fin n → Fin n → ℝ}
    (h1 : ∀ a b c, S a b c = S b a c) (h2 : ∀ a b c, S a b c = S a c b)
    (v u : Fin n → ℝ) (r : ℝ) :
    (∑ a, ∑ b, ∑ c, S a b c * (v + r • u) a * (v + r • u) b * (v + r • u) c) =
      (∑ a, ∑ b, ∑ c, S a b c * v a * v b * v c) +
      3 * r * (∑ a, ∑ b, ∑ c, S a b c * u a * v b * v c) +
      3 * r ^ 2 * (∑ a, ∑ b, ∑ c, S a b c * u a * u b * v c) +
      r ^ 3 * (∑ a, ∑ b, ∑ c, S a b c * u a * u b * u c) := by
  have l2 : ∑ a, ∑ b, ∑ c, S a b c * v a * u b * v c = ∑ a, ∑ b, ∑ c, S a b c * u a * v b * v c := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_; rw [h1 b a c]; ring
  have l3 : ∑ a, ∑ b, ∑ c, S a b c * v a * v b * u c = ∑ a, ∑ b, ∑ c, S a b c * u a * v b * v c := by
    rw [← l2]; refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_; rw [h2 a c b]; ring
  have q2 : ∑ a, ∑ b, ∑ c, S a b c * u a * v b * u c = ∑ a, ∑ b, ∑ c, S a b c * u a * u b * v c := by
    refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_; rw [h2 a c b]; ring
  have q3 : ∑ a, ∑ b, ∑ c, S a b c * v a * u b * u c = ∑ a, ∑ b, ∑ c, S a b c * u a * u b * v c := by
    rw [← q2, Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_; rw [h1 b a c]; ring
  have hex : (∑ a, ∑ b, ∑ c, S a b c * (v + r • u) a * (v + r • u) b * (v + r • u) c) =
      (∑ a, ∑ b, ∑ c, S a b c * v a * v b * v c) +
      r * ((∑ a, ∑ b, ∑ c, S a b c * u a * v b * v c) +
           (∑ a, ∑ b, ∑ c, S a b c * v a * u b * v c) +
           (∑ a, ∑ b, ∑ c, S a b c * v a * v b * u c)) +
      r ^ 2 * ((∑ a, ∑ b, ∑ c, S a b c * u a * u b * v c) +
               (∑ a, ∑ b, ∑ c, S a b c * u a * v b * u c) +
               (∑ a, ∑ b, ∑ c, S a b c * v a * u b * u c)) +
      r ^ 3 * (∑ a, ∑ b, ∑ c, S a b c * u a * u b * u c) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => by ring
  rw [hex, l2, l3, q2, q3]; ring

private lemma pform_add_symm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hMT : M.transpose = M)
    (u w : Fin n → ℝ) :
    (∑ i, ∑ j, M i j * (u + w) i * (u + w) j) =
      (∑ i, ∑ j, M i j * u i * u j) + (∑ i, ∑ j, M i j * w i * w j) + 2 * ∑ i, (M.mulVec u i) * w i := by
  have hsw : ∑ i, ∑ j, M i j * w i * u j = ∑ i, ∑ j, M i j * u i * w j := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hji : M j i = M i j := congrFun (congrFun hMT i) j; rw [hji]; ring
  have hmv : ∑ i, (M.mulVec u i) * w i = ∑ i, ∑ j, M i j * u i * w j := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hji : M j i = M i j := congrFun (congrFun hMT i) j; rw [hji]
  have hex : ∑ i, ∑ j, M i j * (u + w) i * (u + w) j =
      (∑ i, ∑ j, M i j * u i * u j) + (∑ i, ∑ j, M i j * w i * w j) +
      (∑ i, ∑ j, M i j * u i * w j) + (∑ i, ∑ j, M i j * w i * u j) := by
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hex, hsw, hmv]; ring

end BasicHelpers

section Spectral21

private def Ay_of (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ) (y : Fin 10 → ℝ) : Matrix (Fin 21) (Fin 21) ℝ :=
  ∑ s, y s • A s

private def pform (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ) (s : Fin 10) (x : Fin 21 → ℝ) : ℝ :=
  ∑ i, ∑ j, A s i j * x i * x j

private def qform (Q : Fin 10 → Fin 21 → Fin 21 → Fin 21 → ℝ) (a : Fin 10) (x : Fin 21 → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, Q a i j k * x i * x j * x k

private def gqform (Q : Fin 10 → Fin 21 → Fin 21 → Fin 21 → ℝ) (a : Fin 10) (x : Fin 21 → ℝ) (i : Fin 21) : ℝ :=
  3 * ∑ j, ∑ k, Q a i j k * x j * x k

private structure SpecProj21 (A0 : Matrix (Fin 21) (Fin 21) ℝ) where
  Pp : Matrix (Fin 21) (Fin 21) ℝ
  Pm : Matrix (Fin 21) (Fin 21) ℝ
  P0 : Matrix (Fin 21) (Fin 21) ℝ
  hPpT : Pp.transpose = Pp
  hPmT : Pm.transpose = Pm
  hP0T : P0.transpose = P0
  hPp_sq : Pp * Pp = Pp
  hPm_sq : Pm * Pm = Pm
  hP0_sq : P0 * P0 = P0
  hPpm : Pp * Pm = 0
  hPmp : Pm * Pp = 0
  hPp0 : Pp * P0 = 0
  hP0p : P0 * Pp = 0
  hPm0 : Pm * P0 = 0
  hP0m : P0 * Pm = 0
  hPsum : Pp + Pm + P0 = 1
  hA0_eq : A0 = Pp - Pm
  hA02_eq : A0 * A0 = Pp + Pm
  hA0Pp : A0 * Pp = Pp
  hPpA0 : Pp * A0 = Pp
  hA0Pm : A0 * Pm = -Pm
  hPmA0 : Pm * A0 = -Pm
  hA0P0 : A0 * P0 = 0
  hP0A0 : P0 * A0 = 0
  hPpTr : Pp.trace = 6
  hPmTr : Pm.trace = 6
  hP0Tr : P0.trace = 9

private noncomputable def mkSpecProj21 {A0 : Matrix (Fin 21) (Fin 21) ℝ}
    (hA0T : A0.transpose = A0) (hA03 : A0 * A0 * A0 = A0)
    (hA0Tr : A0.trace = 0) (hA02Tr : (A0 * A0).trace = 12) : SpecProj21 A0 := by
  have hA03' : A0 * (A0 * A0) = A0 := by rw [← Matrix.mul_assoc, hA03]
  have hA04 : A0 * A0 * (A0 * A0) = A0 * A0 := by
    calc A0 * A0 * (A0 * A0) = (A0 * A0 * A0) * A0 := by simp only [Matrix.mul_assoc]
      _ = A0 * A0 := by rw [hA03]
  let Pp : Matrix (Fin 21) (Fin 21) ℝ := (1 / 2 : ℝ) • (A0 * A0 + A0)
  let Pm : Matrix (Fin 21) (Fin 21) ℝ := (1 / 2 : ℝ) • (A0 * A0 - A0)
  let P0 : Matrix (Fin 21) (Fin 21) ℝ := 1 - A0 * A0
  exact
    { Pp := Pp, Pm := Pm, P0 := P0
      hPpT := by simp [Pp, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_mul, hA0T]
      hPmT := by simp [Pm, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul, hA0T]
      hP0T := by simp [P0, Matrix.transpose_sub, Matrix.transpose_mul, hA0T]
      hPp_sq := by
        simp only [Pp, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, hA04, hA03', hA03]
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      hPm_sq := by
        simp only [Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, hA04, hA03', hA03]
        ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      hP0_sq := by
        simp only [P0, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hA04]
        ext i j; simp
      hPpm := by
        simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub, hA04, hA03', hA03]
        ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]; ring
      hPmp := by
        simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_add, hA04, hA03', hA03]
        ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]; ring
      hPp0 := by
        simp only [Pp, P0, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul, hA04, hA03']
        ext i j; simp
      hP0p := by
        simp only [Pp, P0, Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, hA04, hA03]
        ext i j; simp
      hPm0 := by
        simp only [Pm, P0, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hA04, hA03']
        ext i j; simp
      hP0m := by
        simp only [Pm, P0, Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, hA04, hA03]
        ext i j; simp
      hPsum := by ext i j; simp [Pp, Pm, P0]; ring
      hA0_eq := by ext i j; simp [Pp, Pm]; ring
      hA02_eq := by ext i j; simp [Pp, Pm]; ring
      hA0Pp := by simp only [Pp, Matrix.mul_smul, Matrix.mul_add, hA03']; ext i j; simp; ring
      hPpA0 := by simp only [Pp, Matrix.smul_mul, Matrix.add_mul, hA03]; ext i j; simp; ring
      hA0Pm := by simp only [Pm, Matrix.mul_smul, Matrix.mul_sub, hA03']; ext i j; simp; ring
      hPmA0 := by simp only [Pm, Matrix.smul_mul, Matrix.sub_mul, hA03]; ext i j; simp; ring
      hA0P0 := by simp only [P0, Matrix.mul_sub, Matrix.mul_one, hA03']; ext i j; simp
      hP0A0 := by simp only [P0, Matrix.sub_mul, Matrix.one_mul, hA03]; ext i j; simp
      hPpTr := by simp only [Pp, Matrix.trace_smul, Matrix.trace_add, hA02Tr, hA0Tr, smul_eq_mul]; norm_num
      hPmTr := by simp only [Pm, Matrix.trace_smul, Matrix.trace_sub, hA02Tr, hA0Tr, smul_eq_mul]; norm_num
      hP0Tr := by simp only [P0, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, hA02Tr]; norm_num }

private lemma polar_blocks21
    (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ)
    (hAT : ∀ s, (A s).transpose = A s)
    (hAy3 : ∀ y : Fin 10 → ℝ, Ay_of A y * Ay_of A y * Ay_of A y = (∑ s, y s * y s) • Ay_of A y)
    (y : Fin 10 → ℝ) (hy : ∑ s, y s * y s = 1)
    {A0 : Matrix (Fin 21) (Fin 21) ℝ} (hA0 : Ay_of A y = A0)
    (sp : SpecProj21 A0)
    (z : Fin 10 → ℝ) (hzy : ∑ s, y s * z s = 0) :
    let Az := Ay_of A z
    (sp.Pp * Az * sp.Pp = 0 ∧ sp.Pm * Az * sp.Pm = 0 ∧ sp.P0 * Az * sp.P0 = 0) ∧
    (∀ xp : Fin 21 → ℝ, sp.Pp.mulVec xp = xp →
      (∑ i, sp.Pm.mulVec (Az.mulVec xp) i ^ 2) +
      2 * (∑ i, sp.P0.mulVec (Az.mulVec xp) i ^ 2) = (∑ s, z s * z s) * ∑ i, xp i * xp i) := by
  intro Az
  subst hA0
  let A0 := Ay_of A y
  have hAzT : Az.transpose = Az := by
    simp only [Az, Ay_of, Matrix.transpose_sum, Matrix.transpose_smul]
    exact Finset.sum_congr rfl fun s _ => by rw [hAT s]
  have hlin : ∀ r : ℝ, Ay_of A (y + r • z) = A0 + r • Az := by
    intro r; ext i j
    simp only [A0, Az, Ay_of, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun s _ => by ring
  have hnorm : ∀ r : ℝ, ∑ s, (y + r • z) s * (y + r • z) s = 1 + r ^ 2 * ∑ s, z s * z s := by
    intro r
    have hex : ∑ s, (y s + r * z s) * (y s + r * z s) =
        (∑ s, y s * y s) + 2 * r * (∑ s, y s * z s) + r ^ 2 * ∑ s, z s * z s := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun s _ => by ring
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hex, hy, hzy] using by ring
  have hpol : (A0 * A0 * Az + A0 * Az * A0 + Az * (A0 * A0) = Az) ∧
      (A0 * (Az * Az) + Az * A0 * Az + (Az * Az) * A0 = (∑ s, z s * z s) • A0) := by
    have hentry : ∀ i j : Fin 21,
        (A0 * A0 * Az + A0 * Az * A0 + Az * (A0 * A0)) i j = Az i j ∧
        (A0 * (Az * Az) + Az * A0 * Az + (Az * Az) * A0) i j = ((∑ s, z s * z s) • A0) i j := by
      intro i j
      have hpoly : ∀ r : ℝ,
          ((A0 * A0 * A0) i j - A0 i j) +
          ((A0 * A0 * Az + A0 * Az * A0 + Az * (A0 * A0)) i j - Az i j) * r +
          ((A0 * (Az * Az) + Az * A0 * Az + (Az * Az) * A0) i j - ((∑ s, z s * z s) • A0) i j) * r ^ 2 +
          ((Az * Az * Az) i j - ((∑ s, z s * z s) • Az) i j) * r ^ 3 = 0 := by
        intro r
        have h := congrFun (congrFun (hAy3 (y + r • z)) i) j
        rw [hlin r, hnorm r] at h
        have hex : (A0 + r • Az) * (A0 + r • Az) * (A0 + r • Az) =
            (A0 * A0 * A0) +
            r • (A0 * A0 * Az + A0 * Az * A0 + Az * (A0 * A0)) +
            (r ^ 2) • (A0 * (Az * Az) + Az * A0 * Az + (Az * Az) * A0) +
            (r ^ 3) • (Az * Az * Az) := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            Matrix.mul_assoc]
          ext a b; simp; ring
        rw [hex] at h
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h ⊢; linarith
      obtain ⟨_, c1, c2, _⟩ := poly3_zero hpoly
      exact ⟨by linarith, by linarith⟩
    exact ⟨by ext i j; exact (hentry i j).1, by ext i j; exact (hentry i j).2⟩
  have hpp : sp.Pp * Az * sp.Pp = 0 := by
    have h := congrArg (fun M => sp.Pp * M * sp.Pp) hpol.1
    have e1 : sp.Pp * (A0 * A0 * Az) * sp.Pp = sp.Pp * Az * sp.Pp := by
      calc sp.Pp * (A0 * A0 * Az) * sp.Pp = ((sp.Pp * A0) * A0) * Az * sp.Pp := by simp only [Matrix.mul_assoc]
        _ = sp.Pp * Az * sp.Pp := by rw [sp.hPpA0, sp.hPpA0]
    have e2 : sp.Pp * (A0 * Az * A0) * sp.Pp = sp.Pp * Az * sp.Pp := by
      calc sp.Pp * (A0 * Az * A0) * sp.Pp = (sp.Pp * A0) * Az * (A0 * sp.Pp) := by simp only [Matrix.mul_assoc]
        _ = sp.Pp * Az * sp.Pp := by rw [sp.hPpA0, sp.hA0Pp]
    have e3 : sp.Pp * (Az * (A0 * A0)) * sp.Pp = sp.Pp * Az * sp.Pp := by
      calc sp.Pp * (Az * (A0 * A0)) * sp.Pp = sp.Pp * Az * (A0 * (A0 * sp.Pp)) := by simp only [Matrix.mul_assoc]
        _ = sp.Pp * Az * sp.Pp := by rw [sp.hA0Pp, sp.hA0Pp]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, e1, e2, e3] at h
    ext i j; have hij := congrFun (congrFun h i) j; simp only [Matrix.add_apply, Matrix.zero_apply] at hij ⊢; linarith
  have hmm : sp.Pm * Az * sp.Pm = 0 := by
    have h := congrArg (fun M => sp.Pm * M * sp.Pm) hpol.1
    have e1 : sp.Pm * (A0 * A0 * Az) * sp.Pm = sp.Pm * Az * sp.Pm := by
      calc sp.Pm * (A0 * A0 * Az) * sp.Pm = ((sp.Pm * A0) * A0) * Az * sp.Pm := by simp only [Matrix.mul_assoc]
        _ = sp.Pm * Az * sp.Pm := by rw [sp.hPmA0, Matrix.neg_mul, sp.hPmA0, neg_neg]
    have e2 : sp.Pm * (A0 * Az * A0) * sp.Pm = sp.Pm * Az * sp.Pm := by
      calc sp.Pm * (A0 * Az * A0) * sp.Pm = (sp.Pm * A0) * Az * (A0 * sp.Pm) := by simp only [Matrix.mul_assoc]
        _ = sp.Pm * Az * sp.Pm := by rw [sp.hPmA0, sp.hA0Pm]; simp
    have e3 : sp.Pm * (Az * (A0 * A0)) * sp.Pm = sp.Pm * Az * sp.Pm := by
      calc sp.Pm * (Az * (A0 * A0)) * sp.Pm = sp.Pm * Az * (A0 * (A0 * sp.Pm)) := by simp only [Matrix.mul_assoc]
        _ = sp.Pm * Az * sp.Pm := by rw [sp.hA0Pm, Matrix.mul_neg, sp.hA0Pm, neg_neg]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, e1, e2, e3] at h
    ext i j; have hij := congrFun (congrFun h i) j; simp only [Matrix.add_apply, Matrix.zero_apply] at hij ⊢; linarith
  have h00 : sp.P0 * Az * sp.P0 = 0 := by
    have h := congrArg (fun M => sp.P0 * M * sp.P0) hpol.1
    have e1 : sp.P0 * (A0 * A0 * Az) * sp.P0 = 0 := by
      calc sp.P0 * (A0 * A0 * Az) * sp.P0 = (sp.P0 * A0) * A0 * Az * sp.P0 := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [sp.hP0A0]; simp
    have e2 : sp.P0 * (A0 * Az * A0) * sp.P0 = 0 := by
      calc sp.P0 * (A0 * Az * A0) * sp.P0 = (sp.P0 * A0) * Az * A0 * sp.P0 := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [sp.hP0A0]; simp
    have e3 : sp.P0 * (Az * (A0 * A0)) * sp.P0 = 0 := by
      calc sp.P0 * (Az * (A0 * A0)) * sp.P0 = sp.P0 * Az * A0 * (A0 * sp.P0) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [sp.hA0P0]; simp
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, e1, e2, e3, add_zero, add_zero] at h
    exact h.symm
  have hquad_PQP : ∀ (P Q : Matrix (Fin 21) (Fin 21) ℝ),
      P.transpose = P → Q.transpose = Q → Q * Q = Q →
      ∀ u : Fin 21 → ℝ, P.mulVec u = u →
      ∑ i, u i * (P * Az * Q * Az * P).mulVec u i = ∑ i, Q.mulVec (Az.mulVec u) i ^ 2 := by
    intro P Q hPT hQT hQsq u hu
    have hmv : (P * Az * Q * Az * P).mulVec u = P.mulVec (Az.mulVec (Q.mulVec (Az.mulVec u))) := by
      simp only [← Matrix.mulVec_mulVec, hu]
    rw [hmv, ← dot_mulVec_symm hPT, hu, ← dot_mulVec_symm hAzT]
    simp_rw [sq]; exact (dot_idemp_sq hQT hQsq (Az.mulVec u)).symm
  refine ⟨⟨hpp, hmm, h00⟩, fun xp hxp => ?_⟩
  have h2 := congrArg (fun M => sp.Pp * M * sp.Pp) hpol.2
  have e1 : sp.Pp * (A0 * (Az * Az)) * sp.Pp = sp.Pp * Az * sp.Pm * Az * sp.Pp + sp.Pp * Az * sp.P0 * Az * sp.Pp := by
    calc sp.Pp * (A0 * (Az * Az)) * sp.Pp
        = (sp.Pp * A0) * Az * 1 * Az * sp.Pp := by simp only [Matrix.mul_assoc, Matrix.mul_one]
      _ = sp.Pp * Az * (sp.Pp + sp.Pm + sp.P0) * Az * sp.Pp := by rw [sp.hPpA0, ← sp.hPsum]
      _ = (sp.Pp * Az * sp.Pp) * Az * sp.Pp + sp.Pp * Az * sp.Pm * Az * sp.Pp + sp.Pp * Az * sp.P0 * Az * sp.Pp := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = sp.Pp * Az * sp.Pm * Az * sp.Pp + sp.Pp * Az * sp.P0 * Az * sp.Pp := by rw [hpp]; simp
  have e3 : sp.Pp * ((Az * Az) * A0) * sp.Pp = sp.Pp * Az * sp.Pm * Az * sp.Pp + sp.Pp * Az * sp.P0 * Az * sp.Pp := by
    calc sp.Pp * ((Az * Az) * A0) * sp.Pp
        = sp.Pp * Az * 1 * Az * (A0 * sp.Pp) := by simp only [Matrix.mul_assoc, Matrix.mul_one]
      _ = sp.Pp * Az * (sp.Pp + sp.Pm + sp.P0) * Az * sp.Pp := by rw [sp.hA0Pp, ← sp.hPsum]
      _ = (sp.Pp * Az * sp.Pp) * Az * sp.Pp + sp.Pp * Az * sp.Pm * Az * sp.Pp + sp.Pp * Az * sp.P0 * Az * sp.Pp := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = sp.Pp * Az * sp.Pm * Az * sp.Pp + sp.Pp * Az * sp.P0 * Az * sp.Pp := by rw [hpp]; simp
  have emid : sp.Pp * (Az * A0 * Az) * sp.Pp = -(sp.Pp * Az * sp.Pm * Az * sp.Pp) := by
    have hsub : sp.Pp * (Az * A0 * Az) * sp.Pp = sp.Pp * (Az * (sp.Pp - sp.Pm) * Az) * sp.Pp :=
      congrArg (fun M => sp.Pp * (Az * M * Az) * sp.Pp) sp.hA0_eq
    calc sp.Pp * (Az * A0 * Az) * sp.Pp = sp.Pp * (Az * (sp.Pp - sp.Pm) * Az) * sp.Pp := hsub
      _ = (sp.Pp * Az * sp.Pp) * Az * sp.Pp - sp.Pp * Az * sp.Pm * Az * sp.Pp := by simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = -(sp.Pp * Az * sp.Pm * Az * sp.Pp) := by rw [hpp]; simp
  have erhs : sp.Pp * ((∑ s, z s * z s) • A0) * sp.Pp = (∑ s, z s * z s) • sp.Pp := by
    rw [Matrix.mul_smul, Matrix.smul_mul, sp.hPpA0, sp.hPp_sq]
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, e1, emid, e3, erhs] at h2
  have hmat : sp.Pp * Az * sp.Pm * Az * sp.Pp + (2 : ℝ) • (sp.Pp * Az * sp.P0 * Az * sp.Pp) = (∑ s, z s * z s) • sp.Pp := by
    ext i j; have hij := congrFun (congrFun h2 i) j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢; linarith
  have hdot : ∑ i, xp i * (sp.Pp * Az * sp.Pm * Az * sp.Pp + (2 : ℝ) • (sp.Pp * Az * sp.P0 * Az * sp.Pp)).mulVec xp i =
      ∑ i, xp i * ((∑ s, z s * z s) • sp.Pp).mulVec xp i := by rw [hmat]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    mul_add, Finset.sum_add_distrib, hxp] at hdot
  have hL1 := hquad_PQP sp.Pp sp.Pm sp.hPpT sp.hPmT sp.hPm_sq xp hxp
  have hL2 := hquad_PQP sp.Pp sp.P0 sp.hPpT sp.hP0T sp.hP0_sq xp hxp
  have h2pull : ∑ i, xp i * (2 * (sp.Pp * Az * sp.P0 * Az * sp.Pp).mulVec xp i) =
      2 * ∑ i, xp i * (sp.Pp * Az * sp.P0 * Az * sp.Pp).mulVec xp i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  have hRpull : ∑ i, xp i * ((∑ s, z s * z s) * xp i) = (∑ s, z s * z s) * ∑ i, xp i * xp i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  rw [h2pull, hL1, hL2, hRpull] at hdot; exact hdot

private lemma exists_singular_pair_e0
    (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ)
    (sp : SpecProj21 (A 0)) :
    ∃ (z1 : Fin 10 → ℝ) (xp : Fin 21 → ℝ),
      (∑ s, z1 s * z1 s = 1) ∧ z1 0 = 0 ∧
      (∑ i, xp i * xp i = 1) ∧ sp.Pp.mulVec xp = xp ∧
      sp.P0.mulVec ((Ay_of A z1).mulVec xp) = 0 := by
  obtain ⟨u1, u2, hu1, hu2, hu12, hPu1, hPu2⟩ :=
    exists_two_orthonormal_in_idemp sp.hPpT sp.hPp_sq (by rw [sp.hPpTr]; norm_num)
  have hdim0 : Module.finrank ℝ (LinearMap.range sp.P0.toLin') = 9 :=
    finrank_range_idemp sp.hP0_sq (by rw [sp.hP0Tr]; norm_num)
  have hfin9 : Module.finrank ℝ (Fin 9 → ℝ) = 9 := by simp
  let e0 : LinearMap.range sp.P0.toLin' ≃ₗ[ℝ] (Fin 9 → ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (hdim0.trans hfin9.symm)
  let mkLin : (Fin 21 → ℝ) → (Fin 9 → ℝ) →ₗ[ℝ] (Fin 9 → ℝ) := fun u =>
    e0.toLinearMap.comp
      ({ toFun := fun w => ⟨sp.P0.mulVec ((∑ t : Fin 9, w t • A t.succ).mulVec u), ⟨_, rfl⟩⟩
         map_add' := fun w1 w2 => by
           ext i; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Matrix.add_mulVec,
             Matrix.mulVec_add, Submodule.coe_add]
         map_smul' := fun r w => by
           ext i; simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
             Matrix.smul_mulVec, Matrix.mulVec_smul, SetLike.val_smul, RingHom.id_apply] } :
        (Fin 9 → ℝ) →ₗ[ℝ] LinearMap.range sp.P0.toLin')
  set M1 : Matrix (Fin 9) (Fin 9) ℝ := LinearMap.toMatrix' (mkLin u1)
  set M2 : Matrix (Fin 9) (Fin 9) ℝ := LinearMap.toMatrix' (mkLin u2)
  obtain ⟨c1, c2, w, hcne, hwne, hM0⟩ := exists_singular_pencil_odd9 M1 M2
  have hwpos : 0 < ∑ t : Fin 9, w t * w t := vec_pos_of_ne_zero hwne
  set rw_n := Real.sqrt (∑ t : Fin 9, w t * w t)
  have hrw2 : rw_n ^ 2 = ∑ t : Fin 9, w t * w t := Real.sq_sqrt hwpos.le
  set z1 : Fin 10 → ℝ := Fin.cons 0 (rw_n⁻¹ • w)
  have hz1_0 : z1 0 = 0 := by simp [z1]
  have hz1_norm : ∑ s : Fin 10, z1 s * z1 s = 1 := by
    rw [Fin.sum_univ_succ]; simp only [z1, Fin.cons_zero, Fin.cons_succ, zero_mul, zero_add,
      Pi.smul_apply, smul_eq_mul]
    have : ∑ t : Fin 9, (rw_n⁻¹ * w t) * (rw_n⁻¹ * w t) = (rw_n ^ 2)⁻¹ * ∑ t : Fin 9, w t * w t := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
    rw [this, hrw2, inv_mul_cancel₀ hwpos.ne']
  set u : Fin 21 → ℝ := c1 • u1 + c2 • u2
  have hunorm : ∑ i, u i * u i = c1 ^ 2 + c2 ^ 2 := by
    have hex : ∑ i, (c1 * u1 i + c2 * u2 i) * (c1 * u1 i + c2 * u2 i) =
        c1 ^ 2 * (∑ i, u1 i * u1 i) + 2 * c1 * c2 * (∑ i, u1 i * u2 i) + c2 ^ 2 * ∑ i, u2 i * u2 i := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
    simpa only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hex, hu1, hu2, hu12] using by ring
  have hupos : 0 < ∑ i, u i * u i := by
    rw [hunorm]; rcases hcne with h | h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg c1, sq_nonneg c2]
  set ru := Real.sqrt (∑ i, u i * u i)
  have hru2 : ru ^ 2 = ∑ i, u i * u i := Real.sq_sqrt hupos.le
  set xp : Fin 21 → ℝ := ru⁻¹ • u
  have hxp_norm : ∑ i, xp i * xp i = 1 := by
    have : ∑ i, (ru⁻¹ * u i) * (ru⁻¹ * u i) = (ru ^ 2)⁻¹ * ∑ i, u i * u i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    simp only [xp, Pi.smul_apply, smul_eq_mul, this, hru2, inv_mul_cancel₀ hupos.ne']
  have hxp_Pp : sp.Pp.mulVec xp = xp := by
    simp only [xp, u, Matrix.mulVec_smul, Matrix.mulVec_add, hPu1, hPu2]
  have hlin_zero : (c1 • mkLin u1 + c2 • mkLin u2) w = 0 := by
    have h1 : (c1 • M1 + c2 • M2).mulVec w = (c1 • mkLin u1 + c2 • mkLin u2) w := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        show M1.mulVec w = mkLin u1 w from by simp [M1],
        show M2.mulVec w = mkLin u2 w from by simp [M2]]
      rfl
    rw [← h1, hM0]
  have hP0_u : sp.P0.mulVec ((∑ t : Fin 9, w t • A t.succ).mulVec u) = 0 := by
    have hval : e0 ⟨sp.P0.mulVec ((∑ t : Fin 9, w t • A t.succ).mulVec u), ⟨_, rfl⟩⟩ = 0 := by
      have hsub : (⟨sp.P0.mulVec ((∑ t : Fin 9, w t • A t.succ).mulVec u), ⟨_, rfl⟩⟩ :
          LinearMap.range sp.P0.toLin') =
          c1 • ⟨sp.P0.mulVec ((∑ t : Fin 9, w t • A t.succ).mulVec u1), ⟨_, rfl⟩⟩ +
          c2 • ⟨sp.P0.mulVec ((∑ t : Fin 9, w t • A t.succ).mulVec u2), ⟨_, rfl⟩⟩ := by
        ext i; simp only [u, Matrix.mulVec_add, Matrix.mulVec_smul, Submodule.coe_add, SetLike.val_smul]
      rw [hsub, map_add, map_smul, map_smul]; exact hlin_zero
    have h0 := (LinearEquiv.map_eq_zero_iff e0).1 hval
    exact congrArg Subtype.val h0
  have hP0_xp : sp.P0.mulVec ((Ay_of A z1).mulVec xp) = 0 := by
    have hAy : Ay_of A z1 = rw_n⁻¹ • ∑ t : Fin 9, w t • A t.succ := by
      unfold Ay_of
      rw [Fin.sum_univ_succ]
      simp only [z1, Fin.cons_zero, Fin.cons_succ, zero_smul, zero_add,
        Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
    rw [hAy, Matrix.smul_mulVec, show xp = ru⁻¹ • u from rfl, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_smul, hP0_u, smul_zero, smul_zero]
  exact ⟨z1, xp, hz1_norm, hz1_0, hxp_norm, hxp_Pp, hP0_xp⟩

end Spectral21

section OTAndCauchySchwarz

private lemma qy_trilin_props
    (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ)
    (Q : Fin 10 → Fin 21 → Fin 21 → Fin 21 → ℝ)
    (hQ1 : ∀ a i j k, Q a i j k = Q a j i k)
    (hQ2 : ∀ a i j k, Q a i j k = Q a i k j)
    (sp : SpecProj21 (A 0))
    (hOT2_0 : ∀ x : Fin 21 → ℝ, ∑ i, (A 0).mulVec x i * gqform Q 0 x i = 0)
    (hOT5_0 : ∀ x : Fin 21 → ℝ, ∑ i, (A 0 * A 0).mulVec x i * gqform Q 0 x i = 2 * qform Q 0 x) :
    (∀ xp xm, sp.Pp.mulVec xp = xp → sp.Pm.mulVec xm = xm → sp.P0.mulVec (gqform Q 0 (xp + xm)) = gqform Q 0 (xp + xm)) ∧
    (∀ xp x0, sp.Pp.mulVec xp = xp → sp.P0.mulVec x0 = x0 → sp.Pm.mulVec (gqform Q 0 (xp + x0)) = gqform Q 0 (xp + x0)) ∧
    (∀ xm x0, sp.Pm.mulVec xm = xm → sp.P0.mulVec x0 = x0 → sp.Pp.mulVec (gqform Q 0 (xm + x0)) = gqform Q 0 (xm + x0)) ∧
    (∀ xp xm x0, sp.Pp.mulVec xp = xp → sp.Pm.mulVec xm = xm → sp.P0.mulVec x0 = x0 →
      (∑ i, gqform Q 0 (xp + xm) i * x0 i = ∑ i, gqform Q 0 (xp + x0) i * xm i) ∧
      (∑ i, gqform Q 0 (xp + xm) i * x0 i = ∑ i, gqform Q 0 (xm + x0) i * xp i)) := by
  have hqy_p0 : ∀ xp x0, sp.Pp.mulVec xp = xp → sp.P0.mulVec x0 = x0 → qform Q 0 (xp + x0) = 0 := by
    intro xp x0 hxp hx0
    have hA1 : (A 0).mulVec (xp + x0) = xp := by
      rw [Matrix.mulVec_add, ← hxp, ← hx0, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        sp.hA0Pp, sp.hA0P0, Matrix.zero_mulVec, add_zero, hxp]
    have hA2 : (A 0 * A 0).mulVec (xp + x0) = xp := by
      rw [← Matrix.mulVec_mulVec, hA1, ← hxp, Matrix.mulVec_mulVec, sp.hA0Pp, hxp]
    have e1 := hOT2_0 (xp + x0); have e2 := hOT5_0 (xp + x0)
    rw [hA1] at e1; rw [hA2] at e2; linarith
  have hqy_m0 : ∀ xm x0, sp.Pm.mulVec xm = xm → sp.P0.mulVec x0 = x0 → qform Q 0 (xm + x0) = 0 := by
    intro xm x0 hxm hx0
    have hA1 : (A 0).mulVec (xm + x0) = -xm := by
      rw [Matrix.mulVec_add, ← hxm, ← hx0, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        sp.hA0Pm, sp.hA0P0, Matrix.neg_mulVec, Matrix.zero_mulVec, add_zero, hxm]
    have hA2 : (A 0 * A 0).mulVec (xm + x0) = xm := by
      rw [← Matrix.mulVec_mulVec, hA1, Matrix.mulVec_neg, ← hxm, Matrix.mulVec_mulVec,
        sp.hA0Pm, Matrix.neg_mulVec, neg_neg, hxm]
    have e1 := hOT2_0 (xm + x0); have e2 := hOT5_0 (xm + x0)
    rw [hA1] at e1; rw [hA2] at e2
    have hneg : ∑ i, (-xm) i * gqform Q 0 (xm + x0) i = -(∑ i, xm i * gqform Q 0 (xm + x0) i) := by
      simp [Finset.sum_neg_distrib]
    rw [hneg] at e1; linarith
  have hqy_pm : ∀ xp xm, sp.Pp.mulVec xp = xp → sp.Pm.mulVec xm = xm → qform Q 0 (xp + xm) = 0 := by
    intro xp xm hxp hxm
    have hA2 : (A 0 * A 0).mulVec (xp + xm) = xp + xm := by
      rw [sp.hA02_eq, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add,
        ← hxp, ← hxm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        sp.hPp_sq, sp.hPpm, sp.hPmp, sp.hPm_sq]
      simp only [Matrix.zero_mulVec, add_zero, zero_add, hxp, hxm]
    have e2 := hOT5_0 (xp + xm); rw [hA2] at e2
    have heul : ∑ i, (xp + xm) i * gqform Q 0 (xp + xm) i = 3 * qform Q 0 (xp + xm) := by
      simp only [gqform, qform, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by ring
    linarith
  have hdir0 : ∀ u h : Fin 21 → ℝ, (∀ r : ℝ, qform Q 0 (u + r • h) = 0) →
      ∑ i, gqform Q 0 u i * h i = 0 := by
    intro u h hq
    have hpoly : ∀ r : ℝ,
        qform Q 0 u + (∑ i, gqform Q 0 u i * h i) * r +
        (3 * ∑ a, ∑ b, ∑ c, Q 0 a b c * h a * h b * u c) * r ^ 2 +
        qform Q 0 h * r ^ 3 = 0 := by
      intro r
      have hr := hq r
      change ∑ a, ∑ b, ∑ c, Q 0 a b c * (u + r • h) a * (u + r • h) b * (u + r • h) c = 0 at hr
      rw [symm3_add_smul (hQ1 0) (hQ2 0) u h r] at hr
      have hg : 3 * ∑ a, ∑ b, ∑ c, Q 0 a b c * h a * u b * u c = ∑ i, gqform Q 0 u i * h i := by
        simp only [gqform, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => by ring
      change qform Q 0 u + 3 * r * _ + 3 * r ^ 2 * _ + r ^ 3 * qform Q 0 h = 0 at hr
      linarith [congrArg (r * ·) hg]
    exact (poly3_zero hpoly).2.1
  have hproj_zero : ∀ (P : Matrix (Fin 21) (Fin 21) ℝ), P.transpose = P → P * P = P →
      ∀ u : Fin 21 → ℝ, (∀ h, P.mulVec h = h → ∑ i, gqform Q 0 u i * h i = 0) →
      P.mulVec (gqform Q 0 u) = 0 := by
    intro P hPT hPsq u horth
    ext i; set ei : Fin 21 → ℝ := Pi.single i 1
    have h0 := horth (P.mulVec ei) (by rw [Matrix.mulVec_mulVec, hPsq])
    rw [← dot_mulVec_symm hPT (gqform Q 0 u) ei] at h0
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [ei, Pi.single_eq_of_ne hj]) (by simp)] at h0
    simpa [ei] using h0
  have hgp : ∀ xp, sp.Pp.mulVec xp = xp → gqform Q 0 xp = 0 := by
    intro xp hxp
    have h1 := hproj_zero sp.Pp sp.hPpT sp.hPp_sq xp fun h hh => hdir0 xp h fun r => by
      have := hqy_pm (xp + r • h) 0 (by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hxp, hh]) (by simp)
      simpa using this
    have h2 := hproj_zero sp.Pm sp.hPmT sp.hPm_sq xp fun h hh => hdir0 xp h fun r =>
      hqy_pm xp (r • h) hxp (by rw [Matrix.mulVec_smul, hh])
    have h3 := hproj_zero sp.P0 sp.hP0T sp.hP0_sq xp fun h hh => hdir0 xp h fun r =>
      hqy_p0 xp (r • h) hxp (by rw [Matrix.mulVec_smul, hh])
    have hdec : gqform Q 0 xp = sp.Pp.mulVec (gqform Q 0 xp) + sp.Pm.mulVec (gqform Q 0 xp) + sp.P0.mulVec (gqform Q 0 xp) := by
      rw [← Matrix.add_mulVec, ← Matrix.add_mulVec, sp.hPsum, Matrix.one_mulVec]
    rw [hdec, h1, h2, h3, add_zero, add_zero]
  have hgm : ∀ xm, sp.Pm.mulVec xm = xm → gqform Q 0 xm = 0 := by
    intro xm hxm
    have h1 := hproj_zero sp.Pp sp.hPpT sp.hPp_sq xm fun h hh => hdir0 xm h fun r => by
      rw [add_comm]; exact hqy_pm (r • h) xm (by rw [Matrix.mulVec_smul, hh]) hxm
    have h2 := hproj_zero sp.Pm sp.hPmT sp.hPm_sq xm fun h hh => hdir0 xm h fun r => by
      have := hqy_m0 (xm + r • h) 0 (by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hxm, hh]) (by simp)
      simpa using this
    have h3 := hproj_zero sp.P0 sp.hP0T sp.hP0_sq xm fun h hh => hdir0 xm h fun r =>
      hqy_m0 xm (r • h) hxm (by rw [Matrix.mulVec_smul, hh])
    have hdec : gqform Q 0 xm = sp.Pp.mulVec (gqform Q 0 xm) + sp.Pm.mulVec (gqform Q 0 xm) + sp.P0.mulVec (gqform Q 0 xm) := by
      rw [← Matrix.add_mulVec, ← Matrix.add_mulVec, sp.hPsum, Matrix.one_mulVec]
    rw [hdec, h1, h2, h3, add_zero, add_zero]
  have hg0 : ∀ x0, sp.P0.mulVec x0 = x0 → gqform Q 0 x0 = 0 := by
    intro x0 hx0
    have h1 := hproj_zero sp.Pp sp.hPpT sp.hPp_sq x0 fun h hh => hdir0 x0 h fun r => by
      rw [add_comm]; exact hqy_p0 (r • h) x0 (by rw [Matrix.mulVec_smul, hh]) hx0
    have h2 := hproj_zero sp.Pm sp.hPmT sp.hPm_sq x0 fun h hh => hdir0 x0 h fun r => by
      rw [add_comm]; exact hqy_m0 (r • h) x0 (by rw [Matrix.mulVec_smul, hh]) hx0
    have h3 := hproj_zero sp.P0 sp.hP0T sp.hP0_sq x0 fun h hh => hdir0 x0 h fun r => by
      have := hqy_p0 0 (x0 + r • h) (by simp) (by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hx0, hh])
      simpa using this
    have hdec : gqform Q 0 x0 = sp.Pp.mulVec (gqform Q 0 x0) + sp.Pm.mulVec (gqform Q 0 x0) + sp.P0.mulVec (gqform Q 0 x0) := by
      rw [← Matrix.add_mulVec, ← Matrix.add_mulVec, sp.hPsum, Matrix.one_mulVec]
    rw [hdec, h1, h2, h3, add_zero, add_zero]
  have hg_add : ∀ u w : Fin 21 → ℝ, gqform Q 0 u = 0 → gqform Q 0 w = 0 →
      ∀ i, gqform Q 0 (u + w) i = 6 * ∑ j, ∑ k, Q 0 i j k * u j * w k := by
    intro u w hu hw i
    have hsw : ∑ j, ∑ k, Q 0 i j k * w j * u k = ∑ j, ∑ k, Q 0 i j k * u j * w k := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [hQ2 0 i k j]; ring
    have hex : gqform Q 0 (u + w) i = gqform Q 0 u i + gqform Q 0 w i +
        3 * (∑ j, ∑ k, Q 0 i j k * u j * w k) + 3 * (∑ j, ∑ k, Q 0 i j k * w j * u k) := by
      simp only [gqform, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hex, hu, hw, hsw]; simp; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro xp xm hxp hxm
    have h1 := hproj_zero sp.Pp sp.hPpT sp.hPp_sq (xp + xm) fun h hh => hdir0 (xp + xm) h fun r => by
      have : (xp + xm) + r • h = (xp + r • h) + xm := by ext i; simp; ring
      rw [this]; exact hqy_pm (xp + r • h) xm (by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hxp, hh]) hxm
    have h2 := hproj_zero sp.Pm sp.hPmT sp.hPm_sq (xp + xm) fun h hh => hdir0 (xp + xm) h fun r => by
      have : (xp + xm) + r • h = xp + (xm + r • h) := by ext i; simp; ring
      rw [this]; exact hqy_pm xp (xm + r • h) hxp (by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hxm, hh])
    have hdec : gqform Q 0 (xp + xm) = sp.Pp.mulVec (gqform Q 0 (xp + xm)) +
        sp.Pm.mulVec (gqform Q 0 (xp + xm)) + sp.P0.mulVec (gqform Q 0 (xp + xm)) := by
      rw [← Matrix.add_mulVec, ← Matrix.add_mulVec, sp.hPsum, Matrix.one_mulVec]
    rw [h1, h2, zero_add, zero_add] at hdec; exact hdec.symm
  · intro xp x0 hxp hx0
    have h1 := hproj_zero sp.Pp sp.hPpT sp.hPp_sq (xp + x0) fun h hh => hdir0 (xp + x0) h fun r => by
      have : (xp + x0) + r • h = (xp + r • h) + x0 := by ext i; simp; ring
      rw [this]; exact hqy_p0 (xp + r • h) x0 (by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hxp, hh]) hx0
    have h3 := hproj_zero sp.P0 sp.hP0T sp.hP0_sq (xp + x0) fun h hh => hdir0 (xp + x0) h fun r => by
      have : (xp + x0) + r • h = xp + (x0 + r • h) := by ext i; simp; ring
      rw [this]; exact hqy_p0 xp (x0 + r • h) hxp (by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hx0, hh])
    have hdec : gqform Q 0 (xp + x0) = sp.Pp.mulVec (gqform Q 0 (xp + x0)) +
        sp.Pm.mulVec (gqform Q 0 (xp + x0)) + sp.P0.mulVec (gqform Q 0 (xp + x0)) := by
      rw [← Matrix.add_mulVec, ← Matrix.add_mulVec, sp.hPsum, Matrix.one_mulVec]
    rw [h1, h3, zero_add, add_zero] at hdec; exact hdec.symm
  · intro xm x0 hxm hx0
    have h2 := hproj_zero sp.Pm sp.hPmT sp.hPm_sq (xm + x0) fun h hh => hdir0 (xm + x0) h fun r => by
      have : (xm + x0) + r • h = (xm + r • h) + x0 := by ext i; simp; ring
      rw [this]; exact hqy_m0 (xm + r • h) x0 (by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hxm, hh]) hx0
    have h3 := hproj_zero sp.P0 sp.hP0T sp.hP0_sq (xm + x0) fun h hh => hdir0 (xm + x0) h fun r => by
      have : (xm + x0) + r • h = xm + (x0 + r • h) := by ext i; simp; ring
      rw [this]; exact hqy_m0 xm (x0 + r • h) hxm (by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hx0, hh])
    have hdec : gqform Q 0 (xm + x0) = sp.Pp.mulVec (gqform Q 0 (xm + x0)) +
        sp.Pm.mulVec (gqform Q 0 (xm + x0)) + sp.P0.mulVec (gqform Q 0 (xm + x0)) := by
      rw [← Matrix.add_mulVec, ← Matrix.add_mulVec, sp.hPsum, Matrix.one_mulVec]
    rw [h2, h3, add_zero, add_zero] at hdec; exact hdec.symm
  · intro xp xm x0 hxp hxm hx0
    have hpm := hg_add xp xm (hgp xp hxp) (hgm xm hxm)
    have hp0 := hg_add xp x0 (hgp xp hxp) (hg0 x0 hx0)
    have hm0 := hg_add xm x0 (hgm xm hxm) (hg0 x0 hx0)
    simp_rw [hpm, hp0, hm0, Finset.mul_sum, Finset.sum_mul]
    constructor
    · conv_rhs => arg 2; ext i; rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [hQ2 0 i k j, hQ1 0 i j k, hQ2 0 j i k]; ring
    · conv_rhs => arg 2; ext i; rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [hQ1 0 i j k, hQ2 0 j i k]; ring

private lemma hOT42_blocks
    (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ)
    (Q : Fin 10 → Fin 21 → Fin 21 → Fin 21 → ℝ)
    (hAT : ∀ s, (A s).transpose = A s)
    (hAy3 : ∀ y : Fin 10 → ℝ, Ay_of A y * Ay_of A y * Ay_of A y = (∑ s, y s * y s) • Ay_of A y)
    (sp : SpecProj21 (A 0))
    (hOT42_0 : ∀ x : Fin 21 → ℝ,
      pform A 0 x ^ 2 + (∑ i, gqform Q 0 x i ^ 2) + 3 * (∑ s, pform A s x ^ 2) -
      4 * (∑ s, pform A s x * ∑ i, (A s).mulVec x i * (A 0 * A 0).mulVec x i) -
      4 * (∑ i, x i * x i) * (∑ i, (A 0).mulVec x i ^ 2) +
      4 * (∑ s, (∑ i, (A s).mulVec x i * (A 0).mulVec x i) ^ 2) = 0) :
    (∀ xp xm, sp.Pp.mulVec xp = xp → sp.Pm.mulVec xm = xm →
      ∑ i, gqform Q 0 (xp + xm) i ^ 2 = 4 * ∑ t : Fin 9, (∑ i, (A t.succ).mulVec xp i * xm i) ^ 2) ∧
    (∀ xp x0, sp.Pp.mulVec xp = xp → sp.P0.mulVec x0 = x0 →
      (∑ i, gqform Q 0 (xp + x0) i ^ 2) + 8 * (∑ t : Fin 9, (∑ i, (A t.succ).mulVec xp i * x0 i) ^ 2) =
      4 * (∑ i, xp i * xp i) * (∑ i, x0 i * x0 i)) ∧
    (∀ xm x0, sp.Pm.mulVec xm = xm → sp.P0.mulVec x0 = x0 →
      (∑ i, gqform Q 0 (xm + x0) i ^ 2) + 8 * (∑ t : Fin 9, (∑ i, (A t.succ).mulVec xm i * x0 i) ^ 2) =
      4 * (∑ i, xm i * xm i) * (∑ i, x0 i * x0 i)) := by
  set y : Fin 10 → ℝ := Pi.single 0 1
  have hy : ∑ s, y s * y s = 1 := by simp [y, Pi.single_apply]
  have hAy0 : Ay_of A y = A 0 := by
    simp only [Ay_of, y]
    rw [Finset.sum_eq_single 0 (fun s _ hs => by simp [Pi.single_eq_of_ne hs]) (by simp)]; simp
  have hdiag : ∀ t : Fin 9,
      sp.Pp * A t.succ * sp.Pp = 0 ∧ sp.Pm * A t.succ * sp.Pm = 0 ∧ sp.P0 * A t.succ * sp.P0 = 0 := by
    intro t
    have hz : Ay_of A (Pi.single t.succ 1) = A t.succ := by
      simp only [Ay_of]
      rw [Finset.sum_eq_single t.succ (fun s _ hs => by simp [Pi.single_eq_of_ne hs]) (by simp)]; simp
    have hzy : ∑ s, y s * (Pi.single t.succ (1 : ℝ) : Fin 10 → ℝ) s = 0 := by
      rw [Finset.sum_eq_single 0 (fun s _ hs => by simp [y, Pi.single_eq_of_ne hs]) (by simp)]
      simp [Pi.single_eq_of_ne (Fin.succ_ne_zero t).symm]
    have hpb := (polar_blocks21 A hAT hAy3 y hy hAy0 sp (Pi.single t.succ 1) hzy).1
    simpa only [hz] using hpb
  have hp_zero : ∀ (P : Matrix (Fin 21) (Fin 21) ℝ), P.transpose = P →
      ∀ (t : Fin 9) (u : Fin 21 → ℝ), P * A t.succ * P = 0 → P.mulVec u = u → pform A t.succ u = 0 := by
    intro P hPT t u h0 hu
    have h1 : pform A t.succ u = ∑ i, u i * (P * A t.succ * P).mulVec u i := by
      simp only [pform, ← Matrix.mulVec_mulVec, hu]
      rw [← dot_mulVec_symm hPT, hu]
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h0, Matrix.zero_mulVec]; simp
  have hdot_zero : ∀ (P : Matrix (Fin 21) (Fin 21) ℝ), P.transpose = P →
      ∀ (t : Fin 9) (u : Fin 21 → ℝ), P * A t.succ * P = 0 → P.mulVec u = u →
      ∑ i, (A t.succ).mulVec u i * u i = 0 := by
    intro P hPT t u h0 hu
    have h1 : ∑ i, (A t.succ).mulVec u i * u i = pform A t.succ u := by
      simp only [pform, Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1, hp_zero P hPT t u h0 hu]
  refine ⟨?_, ?_, ?_⟩
  · intro xp xm hxp hxm
    set x := xp + xm
    have hOT := hOT42_0 x
    have hA0x : (A 0).mulVec x = xp - xm := by
      rw [Matrix.mulVec_add, ← hxp, ← hxm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        sp.hA0Pp, sp.hA0Pm, Matrix.neg_mulVec, hxp, hxm, sub_eq_add_neg]
    have hA02x : (A 0 * A 0).mulVec x = x := by
      rw [← Matrix.mulVec_mulVec, hA0x, Matrix.mulVec_sub, ← hxp, ← hxm,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, sp.hA0Pp, sp.hA0Pm, Matrix.neg_mulVec, hxp, hxm]
      ext i; simp [x]
    have hpm_orth : ∑ i, xp i * xm i = 0 := by
      rw [← hxp, ← hxm, dot_mulVec_symm sp.hPpT xp, Matrix.mulVec_mulVec, sp.hPpm, Matrix.zero_mulVec]; simp
    have hnx : ∑ i, x i * x i = (∑ i, xp i * xp i) + ∑ i, xm i * xm i := by
      have hex : ∑ i, (xp i + xm i) * (xp i + xm i) =
          (∑ i, xp i * xp i) + 2 * (∑ i, xp i * xm i) + ∑ i, xm i * xm i := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
      simpa only [x, Pi.add_apply, hex, hpm_orth] using by ring
    have hA0x_norm : ∑ i, (A 0).mulVec x i ^ 2 = ∑ i, x i * x i := by
      rw [hA0x, hnx]
      have hex : ∑ i, (xp i - xm i) ^ 2 = (∑ i, xp i * xp i) - 2 * (∑ i, xp i * xm i) + ∑ i, xm i * xm i := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      simpa only [Pi.sub_apply, hex, hpm_orth] using by ring
    have hdot_A02 : ∀ s : Fin 10, ∑ i, (A s).mulVec x i * (A 0 * A 0).mulVec x i = pform A s x := fun s => by
      rw [hA02x]; simp only [pform, Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hdot_A0_0 : ∑ i, (A 0).mulVec x i * (A 0).mulVec x i = ∑ i, x i * x i := by
      simpa only [sq] using hA0x_norm
    have hdot_A0_t : ∀ t : Fin 9, ∑ i, (A t.succ).mulVec x i * (A 0).mulVec x i = 0 := fun t => by
      rw [hA0x]; simp only [x, Matrix.mulVec_add, Pi.add_apply, Pi.sub_apply, add_mul, mul_sub,
        Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h1 := hdot_zero sp.Pp sp.hPpT t xp (hdiag t).1 hxp
      have h2 := hdot_zero sp.Pm sp.hPmT t xm (hdiag t).2.1 hxm
      have h3 : ∑ i, (A t.succ).mulVec xm i * xp i = ∑ i, (A t.succ).mulVec xp i * xm i := by
        rw [dot_mulVec_symm (hAT t.succ)]; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      linarith
    have hpt : ∀ t : Fin 9, pform A t.succ x = 2 * ∑ i, (A t.succ).mulVec xp i * xm i := fun t => by
      change ∑ i, ∑ j, A t.succ i j * (xp + xm) i * (xp + xm) j = _
      rw [pform_add_symm (hAT t.succ)]
      change pform A t.succ xp + pform A t.succ xm + _ = _
      rw [hp_zero sp.Pp sp.hPpT t xp (hdiag t).1 hxp, hp_zero sp.Pm sp.hPmT t xm (hdiag t).2.1 hxm]; ring
    simp_rw [hdot_A02] at hOT
    rw [hA0x_norm, Fin.sum_univ_succ (f := fun s => pform A s x ^ 2),
      Fin.sum_univ_succ (f := fun s => pform A s x * pform A s x),
      Fin.sum_univ_succ (f := fun s => (∑ i, (A s).mulVec x i * (A 0).mulVec x i) ^ 2)] at hOT
    rw [hdot_A0_0] at hOT
    simp_rw [hdot_A0_t, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, add_zero, hpt, ← sq] at hOT
    have h4 : ∑ t : Fin 9, (2 * ∑ i, (A t.succ).mulVec xp i * xm i) ^ 2 =
        4 * ∑ t : Fin 9, (∑ i, (A t.succ).mulVec xp i * xm i) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
    rw [h4] at hOT; linarith
  · intro xp x0 hxp hx0
    set x := xp + x0
    have hOT := hOT42_0 x
    have hA0x : (A 0).mulVec x = xp := by
      rw [Matrix.mulVec_add, ← hxp, ← hx0, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        sp.hA0Pp, sp.hA0P0, Matrix.zero_mulVec, add_zero, hxp]
    have hA02x : (A 0 * A 0).mulVec x = xp := by
      rw [← Matrix.mulVec_mulVec, hA0x, ← hxp, Matrix.mulVec_mulVec, sp.hA0Pp, hxp]
    have hp0_orth : ∑ i, xp i * x0 i = 0 := by
      rw [← hxp, ← hx0, dot_mulVec_symm sp.hPpT xp, Matrix.mulVec_mulVec, sp.hPp0, Matrix.zero_mulVec]; simp
    have hnx : ∑ i, x i * x i = (∑ i, xp i * xp i) + ∑ i, x0 i * x0 i := by
      have hex : ∑ i, (xp i + x0 i) * (xp i + x0 i) =
          (∑ i, xp i * xp i) + 2 * (∑ i, xp i * x0 i) + ∑ i, x0 i * x0 i := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
      simpa only [x, Pi.add_apply, hex, hp0_orth] using by ring
    have hp0_val : pform A 0 x = ∑ i, xp i * xp i := by
      have h1 : pform A 0 x = ∑ i, x i * (A 0).mulVec x i := by
        simp only [pform, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h1, hA0x]; simp only [x, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      have h2 : ∑ i, x0 i * xp i = 0 := by rw [← hp0_orth]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [h2, add_zero]
    have hpt : ∀ t : Fin 9, pform A t.succ x = 2 * ∑ i, (A t.succ).mulVec xp i * x0 i := fun t => by
      change ∑ i, ∑ j, A t.succ i j * (xp + x0) i * (xp + x0) j = _
      rw [pform_add_symm (hAT t.succ)]
      change pform A t.succ xp + pform A t.succ x0 + _ = _
      rw [hp_zero sp.Pp sp.hPpT t xp (hdiag t).1 hxp, hp_zero sp.P0 sp.hP0T t x0 (hdiag t).2.2 hx0]; ring
    have hdot_t : ∀ t : Fin 9, ∑ i, (A t.succ).mulVec x i * xp i = ∑ i, (A t.succ).mulVec xp i * x0 i := fun t => by
      simp only [x, Matrix.mulVec_add, Pi.add_apply, add_mul, Finset.sum_add_distrib,
        hdot_zero sp.Pp sp.hPpT t xp (hdiag t).1 hxp, zero_add]
      rw [dot_mulVec_symm (hAT t.succ)]; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hA0x_norm : ∑ i, (A 0).mulVec x i ^ 2 = ∑ i, xp i * xp i := by
      rw [hA0x]; refine Finset.sum_congr rfl fun i _ => sq (xp i)
    rw [hA02x, hA0x_norm, hnx] at hOT
    rw [Fin.sum_univ_succ (f := fun s => pform A s x ^ 2),
      Fin.sum_univ_succ (f := fun s => pform A s x * ∑ i, (A s).mulVec x i * xp i),
      Fin.sum_univ_succ (f := fun s => (∑ i, (A s).mulVec x i * (A 0).mulVec x i) ^ 2)] at hOT
    simp_rw [hA0x, hp0_val, hpt, hdot_t] at hOT
    have h4 : ∑ t : Fin 9, (2 * ∑ i, (A t.succ).mulVec xp i * x0 i) ^ 2 =
        4 * ∑ t : Fin 9, (∑ i, (A t.succ).mulVec xp i * x0 i) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
    have h2 : ∑ t : Fin 9, (2 * ∑ i, (A t.succ).mulVec xp i * x0 i) * (∑ i, (A t.succ).mulVec xp i * x0 i) =
        2 * ∑ t : Fin 9, (∑ i, (A t.succ).mulVec xp i * x0 i) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
    rw [h4, h2] at hOT; linarith
  · intro xm x0 hxm hx0
    set x := xm + x0
    have hOT := hOT42_0 x
    have hA0x : (A 0).mulVec x = -xm := by
      rw [Matrix.mulVec_add, ← hxm, ← hx0, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        sp.hA0Pm, sp.hA0P0, Matrix.neg_mulVec, Matrix.zero_mulVec, add_zero, hxm]
    have hA02x : (A 0 * A 0).mulVec x = xm := by
      rw [← Matrix.mulVec_mulVec, hA0x, Matrix.mulVec_neg, ← hxm, Matrix.mulVec_mulVec,
        sp.hA0Pm, Matrix.neg_mulVec, neg_neg, hxm]
    have hm0_orth : ∑ i, xm i * x0 i = 0 := by
      rw [← hxm, ← hx0, dot_mulVec_symm sp.hPmT xm, Matrix.mulVec_mulVec, sp.hPm0, Matrix.zero_mulVec]; simp
    have hnx : ∑ i, x i * x i = (∑ i, xm i * xm i) + ∑ i, x0 i * x0 i := by
      have hex : ∑ i, (xm i + x0 i) * (xm i + x0 i) =
          (∑ i, xm i * xm i) + 2 * (∑ i, xm i * x0 i) + ∑ i, x0 i * x0 i := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
      simpa only [x, Pi.add_apply, hex, hm0_orth] using by ring
    have hp0_val : pform A 0 x = -(∑ i, xm i * xm i) := by
      have h1 : pform A 0 x = ∑ i, x i * (A 0).mulVec x i := by
        simp only [pform, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h1, hA0x]; simp only [x, Pi.add_apply, Pi.neg_apply, add_mul, mul_neg,
        Finset.sum_add_distrib, Finset.sum_neg_distrib]
      have h2 : ∑ i, x0 i * xm i = 0 := by rw [← hm0_orth]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [h2, add_zero]
    have hpt : ∀ t : Fin 9, pform A t.succ x = 2 * ∑ i, (A t.succ).mulVec xm i * x0 i := fun t => by
      change ∑ i, ∑ j, A t.succ i j * (xm + x0) i * (xm + x0) j = _
      rw [pform_add_symm (hAT t.succ)]
      change pform A t.succ xm + pform A t.succ x0 + _ = _
      rw [hp_zero sp.Pm sp.hPmT t xm (hdiag t).2.1 hxm, hp_zero sp.P0 sp.hP0T t x0 (hdiag t).2.2 hx0]; ring
    have hdot_t : ∀ t : Fin 9, ∑ i, (A t.succ).mulVec x i * xm i = ∑ i, (A t.succ).mulVec xm i * x0 i := fun t => by
      simp only [x, Matrix.mulVec_add, Pi.add_apply, add_mul, Finset.sum_add_distrib,
        hdot_zero sp.Pm sp.hPmT t xm (hdiag t).2.1 hxm, zero_add]
      rw [dot_mulVec_symm (hAT t.succ)]; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hdot_t_neg : ∀ t : Fin 9, ∑ i, (A t.succ).mulVec x i * (-xm) i = -(∑ i, (A t.succ).mulVec xm i * x0 i) := fun t => by
      rw [← hdot_t t]; simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    have hA0x_norm : ∑ i, (A 0).mulVec x i ^ 2 = ∑ i, xm i * xm i := by
      rw [hA0x]; refine Finset.sum_congr rfl fun i _ => by simp only [Pi.neg_apply]; ring
    rw [hA02x, hA0x_norm, hnx] at hOT
    rw [Fin.sum_univ_succ (f := fun s => pform A s x ^ 2),
      Fin.sum_univ_succ (f := fun s => pform A s x * ∑ i, (A s).mulVec x i * xm i),
      Fin.sum_univ_succ (f := fun s => (∑ i, (A s).mulVec x i * (A 0).mulVec x i) ^ 2)] at hOT
    simp_rw [hA0x, hp0_val, hpt, hdot_t, hdot_t_neg, neg_sq] at hOT
    have hneg_m : ∑ i, (-xm) i * xm i = -(∑ i, xm i * xm i) := by
      simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    have hneg_mm : ∑ i, (-xm) i * (-xm) i = ∑ i, xm i * xm i := by
      simp only [Pi.neg_apply, neg_mul_neg]
    rw [hneg_m, hneg_mm] at hOT
    have h4 : ∑ t : Fin 9, (2 * ∑ i, (A t.succ).mulVec xm i * x0 i) ^ 2 =
        4 * ∑ t : Fin 9, (∑ i, (A t.succ).mulVec xm i * x0 i) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
    have h2 : ∑ t : Fin 9, (2 * ∑ i, (A t.succ).mulVec xm i * x0 i) * (∑ i, (A t.succ).mulVec xm i * x0 i) =
        2 * ∑ t : Fin 9, (∑ i, (A t.succ).mulVec xm i * x0 i) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
    rw [h4, h2] at hOT; linarith

end OTAndCauchySchwarz

section VyIdentity

private lemma B_Vy_block_identity
    (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ)
    (Q : Fin 10 → Fin 21 → Fin 21 → Fin 21 → ℝ)
    (v : Fin 10 → Fin 10 → (Fin 21 → ℝ))
    (hAT : ∀ s, (A s).transpose = A s)
    (hAy3 : ∀ y : Fin 10 → ℝ, Ay_of A y * Ay_of A y * Ay_of A y = (∑ s, y s * y s) • Ay_of A y)
    (sp : SpecProj21 (A 0))
    (hOT2 : ∀ (y : Fin 10 → ℝ) (x : Fin 21 → ℝ), ∑ i, (Ay_of A y).mulVec x i * (∑ a, y a * gqform Q a x i) = 0)
    (hOT5 : ∀ (y : Fin 10 → ℝ) (x : Fin 21 → ℝ),
      ∑ i, (Ay_of A y * Ay_of A y).mulVec x i * (∑ a, y a * gqform Q a x i) =
      2 * (∑ s, y s * y s) * ∑ a, y a * qform Q a x)
    (hv : ∀ a x, qform Q a x = ∑ s, (∑ i, v a s i * x i) * pform A s x)
    (hAv : ∀ a s t, (A s).mulVec (v a t) + (A t).mulVec (v a s) = 0)
    (hg_pm : ∀ xp xm, sp.Pp.mulVec xp = xp → sp.Pm.mulVec xm = xm → sp.P0.mulVec (gqform Q 0 (xp + xm)) = gqform Q 0 (xp + xm))
    (hg_p0 : ∀ xp x0, sp.Pp.mulVec xp = xp → sp.P0.mulVec x0 = x0 → sp.Pm.mulVec (gqform Q 0 (xp + x0)) = gqform Q 0 (xp + x0))
    (hg_sym : ∀ xp xm x0, sp.Pp.mulVec xp = xp → sp.Pm.mulVec xm = xm → sp.P0.mulVec x0 = x0 →
      ∑ i, gqform Q 0 (xp + xm) i * x0 i = ∑ i, gqform Q 0 (xp + x0) i * xm i)
    (hOT42_pm : ∀ xp xm, sp.Pp.mulVec xp = xp → sp.Pm.mulVec xm = xm →
      ∑ i, gqform Q 0 (xp + xm) i ^ 2 = 4 * ∑ t : Fin 9, (∑ i, (A t.succ).mulVec xp i * xm i) ^ 2)
    (hOT42_p0 : ∀ xp x0, sp.Pp.mulVec xp = xp → sp.P0.mulVec x0 = x0 →
      (∑ i, gqform Q 0 (xp + x0) i ^ 2) + 8 * (∑ t : Fin 9, (∑ i, (A t.succ).mulVec xp i * x0 i) ^ 2) =
      4 * (∑ i, xp i * xp i) * (∑ i, x0 i * x0 i))
    (z : Fin 10 → ℝ) (hz0 : z 0 = 0)
    (wp : Fin 21 → ℝ) (hwp : sp.Pp.mulVec wp = wp) :
    let Vy : Fin 21 → ℝ := fun i => ∑ a, z a * v a 0 i
    ∀ i, sp.Pm.mulVec ((Ay_of A z).mulVec wp) i = -(1 / 2 : ℝ) * gqform Q 0 (wp + Vy) i := by
  intro Vy
  set y : Fin 10 → ℝ := Pi.single 0 1
  have hy : ∑ s, y s * y s = 1 := by simp [y, Pi.single_apply]
  have hAy0 : Ay_of A y = A 0 := by
    simp only [Ay_of, y]
    rw [Finset.sum_eq_single 0 (fun s _ hs => by simp [Pi.single_eq_of_ne hs]) (by simp)]; simp
  have hzy : ∑ s, y s * z s = 0 := by
    rw [Finset.sum_eq_single 0 (fun s _ hs => by simp [y, Pi.single_eq_of_ne hs]) (by simp)]; simp [y, hz0]
  have hMzT : (Ay_of A z).transpose = Ay_of A z := by
    simp only [Ay_of, Matrix.transpose_sum, Matrix.transpose_smul]
    exact Finset.sum_congr rfl fun s _ => by rw [hAT s]
  -- Vy is in im P0
  have hA0_Vy : (A 0).mulVec Vy = 0 := by
    ext i
    have h0 : ∀ a : Fin 10, (A 0).mulVec (v a 0) = 0 := fun a => by
      have h := hAv a 0 0; ext j; have hj := congrFun h j; simp only [Pi.add_apply, Pi.zero_apply] at hj ⊢; linarith
    have hpull : (A 0).mulVec Vy i = ∑ a, z a * (A 0).mulVec (v a 0) i := by
      simp only [Vy, Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hpull]; exact Finset.sum_eq_zero fun a _ => by rw [h0 a]; simp
  have hP0_Vy : sp.P0.mulVec Vy = Vy := by
    have hA02 : (A 0 * A 0).mulVec Vy = 0 := by rw [← Matrix.mulVec_mulVec, hA0_Vy, Matrix.mulVec_zero]
    have h1 : sp.P0 = 1 - A 0 * A 0 := by
      have := sp.hPsum; rw [← sp.hA02_eq] at this
      ext i j; have hij := congrFun (congrFun this i) j
      simp only [Matrix.add_apply, Matrix.sub_apply] at hij ⊢; linarith
    rw [h1, Matrix.sub_mulVec, Matrix.one_mulVec, hA02, sub_zero]
  -- Polarize hOT2 and hOT5 in y -> y + u z at arbitrary x
  have hpol_OT : ∀ x : Fin 21 → ℝ,
      (∑ i, (A 0).mulVec x i * (∑ a, z a * gqform Q a x i)) +
      (∑ i, (Ay_of A z).mulVec x i * gqform Q 0 x i) = 0 ∧
      (∑ i, (A 0 * Ay_of A z + Ay_of A z * A 0).mulVec x i * gqform Q 0 x i) +
      (∑ i, (A 0 * A 0).mulVec x i * (∑ a, z a * gqform Q a x i)) =
      2 * ∑ a, z a * qform Q a x := by
    intro x
    have hlinM : ∀ u : ℝ, Ay_of A (y + u • z) = A 0 + u • Ay_of A z := by
      intro u; ext i j
      simp only [Ay_of, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      rw [← hAy0]; simp only [Ay_of, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      congr 1; refine Finset.sum_congr rfl fun s _ => by ring
    have hling : ∀ u : ℝ, ∀ i, (∑ a, (y + u • z) a * gqform Q a x i) =
        gqform Q 0 x i + u * ∑ a, z a * gqform Q a x i := fun u i => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · rw [Finset.sum_eq_single 0 (fun a _ ha => by simp [y, Pi.single_eq_of_ne ha]) (by simp)]; simp [y]
      · refine Finset.sum_congr rfl fun a _ => by ring
    have hlinq : ∀ u : ℝ, (∑ a, (y + u • z) a * qform Q a x) =
        qform Q 0 x + u * ∑ a, z a * qform Q a x := fun u => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · rw [Finset.sum_eq_single 0 (fun a _ ha => by simp [y, Pi.single_eq_of_ne ha]) (by simp)]; simp [y]
      · refine Finset.sum_congr rfl fun a _ => by ring
    have hny_u : ∀ u : ℝ, ∑ s, (y + u • z) s * (y + u • z) s = 1 + u ^ 2 * ∑ s, z s * z s := fun u => by
      have hex : ∑ s, (y s + u * z s) * (y s + u * z s) =
          (∑ s, y s * y s) + 2 * u * (∑ s, y s * z s) + u ^ 2 * ∑ s, z s * z s := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun s _ => by ring
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hex, hy, hzy] using by ring
    constructor
    · have hpoly : ∀ u : ℝ,
          (∑ i, (A 0).mulVec x i * gqform Q 0 x i) +
          ((∑ i, (A 0).mulVec x i * ∑ a, z a * gqform Q a x i) +
            ∑ i, (Ay_of A z).mulVec x i * gqform Q 0 x i) * u +
          (∑ i, (Ay_of A z).mulVec x i * ∑ a, z a * gqform Q a x i) * u ^ 2 = 0 := by
        intro u
        have h := hOT2 (y + u • z) x
        rw [hlinM u, Matrix.add_mulVec, Matrix.smul_mulVec] at h
        simp_rw [hling u] at h
        rw [← h]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      exact (poly2_zero hpoly).2.1
    · have hpoly : ∀ u : ℝ,
          ((∑ i, (A 0 * A 0).mulVec x i * gqform Q 0 x i) - 2 * qform Q 0 x) +
          ((∑ i, (A 0 * Ay_of A z + Ay_of A z * A 0).mulVec x i * gqform Q 0 x i) +
            (∑ i, (A 0 * A 0).mulVec x i * ∑ a, z a * gqform Q a x i) - 2 * ∑ a, z a * qform Q a x) * u +
          ((∑ i, (A 0 * Ay_of A z + Ay_of A z * A 0).mulVec x i * ∑ a, z a * gqform Q a x i) +
            (∑ i, (Ay_of A z * Ay_of A z).mulVec x i * gqform Q 0 x i) - 2 * (∑ s, z s * z s) * qform Q 0 x) * u ^ 2 +
          ((∑ i, (Ay_of A z * Ay_of A z).mulVec x i * ∑ a, z a * gqform Q a x i) -
            2 * (∑ s, z s * z s) * ∑ a, z a * qform Q a x) * u ^ 3 = 0 := by
        intro u
        have h := hOT5 (y + u • z) x
        rw [hlinM u, hny_u u, hlinq u] at h
        have hsq : (A 0 + u • Ay_of A z) * (A 0 + u • Ay_of A z) =
            A 0 * A 0 + u • (A 0 * Ay_of A z + Ay_of A z * A 0) + u ^ 2 • (Ay_of A z * Ay_of A z) := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          ext a b; simp; ring
        rw [hsq, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec] at h
        simp_rw [hling u] at h
        have hexL : ∑ i, (((A 0 * A 0).mulVec x + u • (A 0 * Ay_of A z + Ay_of A z * A 0).mulVec x) +
              u ^ 2 • (Ay_of A z * Ay_of A z).mulVec x) i * (gqform Q 0 x i + u * ∑ a, z a * gqform Q a x i) =
            (∑ i, (A 0 * A 0).mulVec x i * gqform Q 0 x i) +
            ((∑ i, (A 0 * Ay_of A z + Ay_of A z * A 0).mulVec x i * gqform Q 0 x i) +
              ∑ i, (A 0 * A 0).mulVec x i * ∑ a, z a * gqform Q a x i) * u +
            ((∑ i, (A 0 * Ay_of A z + Ay_of A z * A 0).mulVec x i * ∑ a, z a * gqform Q a x i) +
              ∑ i, (Ay_of A z * Ay_of A z).mulVec x i * gqform Q 0 x i) * u ^ 2 +
            (∑ i, (Ay_of A z * Ay_of A z).mulVec x i * ∑ a, z a * gqform Q a x i) * u ^ 3 := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hexL] at h; linarith
      linarith [(poly3_zero hpoly).2.1]
  -- Polarize hOT42_p0 in x0 to get inner product of gqform Q 0 (wp + x0) and gqform Q 0 (wp + Vy)
  have hg_p0_zero : ∀ u : Fin 21 → ℝ, sp.P0.mulVec u = u → gqform Q 0 u = 0 := by
    intro u hu
    have h := hOT42_p0 0 u (by simp) hu
    simp only [zero_add, Matrix.mulVec_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero] at h
    exact eq_zero_of_sum_sq_zero (by simpa only [sq] using h)
  have hg_wp_zero : gqform Q 0 wp = 0 := by
    have h := hOT42_p0 wp 0 hwp (by simp)
    simp only [add_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_pow (by norm_num : 2 ≠ 0)] at h
    exact eq_zero_of_sum_sq_zero (by simpa only [sq] using h)
  have hg_bilin : ∀ (r : ℝ) (u : Fin 21 → ℝ), sp.P0.mulVec u = u →
      ∀ i, gqform Q 0 (r • wp + u) i = r * (3 * ∑ j, ∑ k, Q 0 i j k * (wp j * u k + u j * wp k)) := by
    intro r u hu i
    have h1 := congrFun hg_wp_zero i
    have h2 := congrFun (hg_p0_zero u hu) i
    have hex : gqform Q 0 (r • wp + u) i = r ^ 2 * gqform Q 0 wp i + gqform Q 0 u i +
        r * (3 * ∑ j, ∑ k, Q 0 i j k * (wp j * u k + u j * wp k)) := by
      simp only [gqform, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hex, h1, h2]; simp only [Pi.zero_apply]; ring
  have hg_smul_p0 : ∀ (r : ℝ) (u : Fin 21 → ℝ), sp.P0.mulVec u = u →
      ∀ i, gqform Q 0 (r • wp + u) i = r * gqform Q 0 (wp + u) i := fun r u hu i => by
    have h1 := hg_bilin r u hu i
    have h2 := hg_bilin 1 u hu i
    simp only [one_smul, one_mul] at h2
    rw [h1, h2]
  have hOT42_pol : ∀ x0 : Fin 21 → ℝ, sp.P0.mulVec x0 = x0 →
      (∑ i, gqform Q 0 (wp + Vy) i * gqform Q 0 (wp + x0) i) +
      8 * (∑ t : Fin 9, (∑ i, (A t.succ).mulVec wp i * Vy i) * (∑ i, (A t.succ).mulVec wp i * x0 i)) =
      4 * (∑ i, wp i * wp i) * (∑ i, Vy i * x0 i) := by
    intro x0 hx0
    have hVyx0 : sp.P0.mulVec (Vy + x0) = Vy + x0 := by rw [Matrix.mulVec_add, hP0_Vy, hx0]
    have h1 := hOT42_p0 wp (Vy + x0) hwp hVyx0
    have h2 := hOT42_p0 wp Vy hwp hP0_Vy
    have h3 := hOT42_p0 wp x0 hwp hx0
    have hg_add_0 : ∀ i, gqform Q 0 (wp + (Vy + x0)) i = gqform Q 0 (wp + Vy) i + gqform Q 0 (wp + x0) i := by
      intro i
      have e1 := hg_bilin 1 (Vy + x0) hVyx0 i
      have e2 := hg_bilin 1 Vy hP0_Vy i
      have e3 := hg_bilin 1 x0 hx0 i
      simp only [one_smul, one_mul] at e1 e2 e3
      rw [e1, e2, e3]; simp only [Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    have hex1 : ∑ i, gqform Q 0 (wp + (Vy + x0)) i ^ 2 =
        (∑ i, gqform Q 0 (wp + Vy) i ^ 2) + 2 * (∑ i, gqform Q 0 (wp + Vy) i * gqform Q 0 (wp + x0) i) +
        ∑ i, gqform Q 0 (wp + x0) i ^ 2 := by
      simp_rw [hg_add_0]; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hex2 : ∑ t : Fin 9, (∑ i, (A t.succ).mulVec wp i * (Vy + x0) i) ^ 2 =
        (∑ t : Fin 9, (∑ i, (A t.succ).mulVec wp i * Vy i) ^ 2) +
        2 * (∑ t : Fin 9, (∑ i, (A t.succ).mulVec wp i * Vy i) * (∑ i, (A t.succ).mulVec wp i * x0 i)) +
        ∑ t : Fin 9, (∑ i, (A t.succ).mulVec wp i * x0 i) ^ 2 := by
      have hsp : ∀ t : Fin 9, ∑ i, (A t.succ).mulVec wp i * (Vy + x0) i =
          (∑ i, (A t.succ).mulVec wp i * Vy i) + ∑ i, (A t.succ).mulVec wp i * x0 i := fun t => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      simp_rw [hsp]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    have hex3 : ∑ i, (Vy + x0) i * (Vy + x0) i =
        (∑ i, Vy i * Vy i) + 2 * (∑ i, Vy i * x0 i) + ∑ i, x0 i * x0 i := by
      simp only [Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hex1, hex2, hex3] at h1; linarith
  -- Diagonal blocks of A t.succ vanish
  have hdiag : ∀ t : Fin 9, sp.Pp * A t.succ * sp.Pp = 0 ∧ sp.P0 * A t.succ * sp.P0 = 0 := by
    intro t
    have hz : Ay_of A (Pi.single t.succ 1) = A t.succ := by
      simp only [Ay_of]
      rw [Finset.sum_eq_single t.succ (fun s _ hs => by simp [Pi.single_eq_of_ne hs]) (by simp)]; simp
    have hzy' : ∑ s, y s * (Pi.single t.succ (1 : ℝ) : Fin 10 → ℝ) s = 0 := by
      rw [Finset.sum_eq_single 0 (fun s _ hs => by simp [y, Pi.single_eq_of_ne hs]) (by simp)]
      simp
    have hpb := (polar_blocks21 A hAT hAy3 y hy hAy0 sp (Pi.single t.succ 1) hzy').1
    exact ⟨by simpa only [hz] using hpb.1, by simpa only [hz] using hpb.2.2⟩
  have hp_zero : ∀ (P : Matrix (Fin 21) (Fin 21) ℝ), P.transpose = P →
      ∀ (t : Fin 9) (u : Fin 21 → ℝ), P * A t.succ * P = 0 → P.mulVec u = u → pform A t.succ u = 0 := by
    intro P hPT t u h0 hu
    have h1 : pform A t.succ u = ∑ i, u i * (P * A t.succ * P).mulVec u i := by
      simp only [pform, ← Matrix.mulVec_mulVec, hu]
      rw [← dot_mulVec_symm hPT, hu]
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h0, Matrix.zero_mulVec]; simp
  -- Core orthogonality: for all x0 in im P0, <Pm (M z wp) + (1/2) g(y, wp + Vy), g(y, wp + x0)> = 0
  have hvt_wp : ∀ t : Fin 9, ∑ i, (∑ a, z a * v a t.succ i) * wp i = -(∑ i, (A t.succ).mulVec wp i * Vy i) := by
    intro t
    have hA0wp : (A 0).mulVec wp = wp := by rw [← hwp, Matrix.mulVec_mulVec, sp.hA0Pp, hwp]
    have h1 : ∑ i, (∑ a, z a * v a t.succ i) * wp i = ∑ a, z a * ∑ i, (A 0).mulVec (v a t.succ) i * wp i := by
      simp only [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      have : ∑ i, v a t.succ i * wp i = ∑ i, (A 0).mulVec (v a t.succ) i * wp i := by
        rw [dot_mulVec_symm (hAT 0), hA0wp]
      have hpull : ∑ i, z a * v a t.succ i * wp i = z a * ∑ i, v a t.succ i * wp i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hpull, this, Finset.mul_sum]
    have h2 : ∀ a : Fin 10, ∑ i, (A 0).mulVec (v a t.succ) i * wp i = -(∑ i, (A t.succ).mulVec wp i * v a 0 i) := fun a => by
      have hanti : (A 0).mulVec (v a t.succ) = -((A t.succ).mulVec (v a 0)) := by
        ext i; have hi := congrFun (hAv a 0 t.succ) i; simp only [Pi.add_apply, Pi.zero_apply, Pi.neg_apply] at hi ⊢; linarith
      rw [hanti]; simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
      congr 1; rw [dot_mulVec_symm (hAT t.succ)]; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h1]; simp_rw [h2]; simp only [Vy, Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring
  have horth_x0 : ∀ x0 : Fin 21 → ℝ, sp.P0.mulVec x0 = x0 →
      ∑ i, (sp.Pm.mulVec ((Ay_of A z).mulVec wp) i + (1 / 2 : ℝ) * gqform Q 0 (wp + Vy) i) *
        gqform Q 0 (wp + x0) i = 0 := by
    intro x0 hx0
    have hwp_Vy : ∑ i, Vy i * wp i = 0 := by
      rw [← hP0_Vy, ← hwp, dot_mulVec_symm sp.hP0T Vy, Matrix.mulVec_mulVec, sp.hP0p, Matrix.zero_mulVec]; simp
    have hwp_x0 : ∑ i, wp i * x0 i = 0 := by
      rw [← hwp, ← hx0, dot_mulVec_symm sp.hPpT wp, Matrix.mulVec_mulVec, sp.hPp0, Matrix.zero_mulVec]; simp
    have hpoly : ∀ r : ℝ,
        0 +
        ((∑ t : Fin 9, (∑ i, (∑ a, z a * v a t.succ i) * x0 i) * (2 * ∑ i, (A t.succ).mulVec wp i * x0 i)) +
          ∑ i, (Ay_of A z).mulVec x0 i * gqform Q 0 (wp + x0) i) * r +
        ((∑ i, Vy i * x0 i) * (∑ i, wp i * wp i) -
          2 * (∑ t : Fin 9, (∑ i, (A t.succ).mulVec wp i * Vy i) * (∑ i, (A t.succ).mulVec wp i * x0 i)) +
          (1 / 2 : ℝ) * ∑ i, (Ay_of A z).mulVec wp i * gqform Q 0 (wp + x0) i) * r ^ 2 = 0 := by
      intro r
      set x := r • wp + x0
      -- Way 1: from hv
      have hW1 : ∑ a, z a * qform Q a x =
          (∑ t : Fin 9, (∑ i, (∑ a, z a * v a t.succ i) * x0 i) * (2 * ∑ i, (A t.succ).mulVec wp i * x0 i)) * r +
          ((∑ i, Vy i * x0 i) * (∑ i, wp i * wp i) -
            2 * ∑ t : Fin 9, (∑ i, (A t.succ).mulVec wp i * Vy i) * (∑ i, (A t.succ).mulVec wp i * x0 i)) * r ^ 2 := by
        have hW1_0 : ∑ a, z a * qform Q a x = ∑ s, (∑ i, (∑ a, z a * v a s i) * x i) * pform A s x := by
          simp_rw [hv, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          simp only [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring
        rw [hW1_0, Fin.sum_univ_succ]
        have h0v : ∑ i, (∑ a, z a * v a 0 i) * x i = ∑ i, Vy i * x0 i := by
          simp only [x, Vy, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
          have : ∑ i, (∑ a, z a * v a 0 i) * (r * wp i) = r * ∑ i, Vy i * wp i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          rw [this, hwp_Vy, mul_zero, zero_add]
        have h0p : pform A 0 x = r ^ 2 * ∑ i, wp i * wp i := by
          have hA0x : (A 0).mulVec x = r • wp := by
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, ← hwp, ← hx0, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
              sp.hA0Pp, sp.hA0P0, Matrix.zero_mulVec, add_zero, hwp]
          have h1 : pform A 0 x = ∑ i, x i * (A 0).mulVec x i := by
            simp only [pform, Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          rw [h1, hA0x]; simp only [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
          have hx0wp : ∑ i, x0 i * (r * wp i) = r * ∑ i, wp i * x0 i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          rw [hx0wp, hwp_x0, mul_zero, add_zero, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        have htp : ∀ t : Fin 9, pform A t.succ x = 2 * r * ∑ i, (A t.succ).mulVec wp i * x0 i := fun t => by
          change ∑ i, ∑ j, A t.succ i j * (r • wp + x0) i * (r • wp + x0) j = _
          rw [pform_add_symm (hAT t.succ)]
          have h1 : ∑ i, ∑ j, A t.succ i j * (r • wp) i * (r • wp) j = 0 := by
            have : ∑ i, ∑ j, A t.succ i j * (r • wp) i * (r • wp) j = r ^ 2 * pform A t.succ wp := by
              simp only [pform, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
            rw [this, hp_zero sp.Pp sp.hPpT t wp (hdiag t).1 hwp, mul_zero]
          have h2 : ∑ i, ∑ j, A t.succ i j * x0 i * x0 j = 0 := hp_zero sp.P0 sp.hP0T t x0 (hdiag t).2 hx0
          rw [h1, h2, add_zero, zero_add, Matrix.mulVec_smul]
          simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        have htv : ∀ t : Fin 9, ∑ i, (∑ a, z a * v a t.succ i) * x i =
            -r * (∑ i, (A t.succ).mulVec wp i * Vy i) + ∑ i, (∑ a, z a * v a t.succ i) * x0 i := fun t => by
          simp only [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
          congr 1
          have : ∑ i, (∑ a, z a * v a t.succ i) * (r * wp i) = r * ∑ i, (∑ a, z a * v a t.succ i) * wp i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          rw [this, hvt_wp t]; ring
        rw [h0v, h0p]; simp_rw [htv, htp]
        have hsum : ∑ t : Fin 9, (-r * (∑ i, (A t.succ).mulVec wp i * Vy i) + ∑ i, (∑ a, z a * v a t.succ i) * x0 i) *
              (2 * r * ∑ i, (A t.succ).mulVec wp i * x0 i) =
            (∑ t : Fin 9, (∑ i, (∑ a, z a * v a t.succ i) * x0 i) * (2 * ∑ i, (A t.succ).mulVec wp i * x0 i)) * r -
            (2 * ∑ t : Fin 9, (∑ i, (A t.succ).mulVec wp i * Vy i) * (∑ i, (A t.succ).mulVec wp i * x0 i)) * r ^ 2 := by
          have e1 : (∑ t : Fin 9, (∑ i, (∑ a, z a * v a t.succ i) * x0 i) * (2 * ∑ i, (A t.succ).mulVec wp i * x0 i)) * r =
              ∑ t : Fin 9, ((∑ i, (∑ a, z a * v a t.succ i) * x0 i) * (2 * ∑ i, (A t.succ).mulVec wp i * x0 i)) * r :=
            Finset.sum_mul _ _ _
          have e2 : (2 * ∑ t : Fin 9, (∑ i, (A t.succ).mulVec wp i * Vy i) * (∑ i, (A t.succ).mulVec wp i * x0 i)) * r ^ 2 =
              ∑ t : Fin 9, (2 * ((∑ i, (A t.succ).mulVec wp i * Vy i) * (∑ i, (A t.succ).mulVec wp i * x0 i))) * r ^ 2 := by
            rw [Finset.mul_sum, Finset.sum_mul]
          rw [e1, e2, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun t _ => by ring
        rw [hsum]; ring
      -- Way 2: from hpol_OT at x
      have hW2 : 2 * ∑ a, z a * qform Q a x =
          (-2 * ∑ i, (Ay_of A z).mulVec x0 i * gqform Q 0 (wp + x0) i) * r +
          (-(∑ i, (Ay_of A z).mulVec wp i * gqform Q 0 (wp + x0) i)) * r ^ 2 := by
        obtain ⟨e1, e2⟩ := hpol_OT x
        have hA0x : (A 0).mulVec x = r • wp := by
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, ← hwp, ← hx0, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
            sp.hA0Pp, sp.hA0P0, Matrix.zero_mulVec, add_zero, hwp]
        have hA02x : (A 0 * A 0).mulVec x = r • wp := by
          rw [← Matrix.mulVec_mulVec, hA0x, Matrix.mulVec_smul, ← hwp, Matrix.mulVec_mulVec, sp.hA0Pp, hwp]
        rw [hA0x] at e1; rw [hA02x] at e2
        have hsub : 2 * ∑ a, z a * qform Q a x =
            (∑ i, (A 0 * Ay_of A z + Ay_of A z * A 0).mulVec x i * gqform Q 0 x i) -
            ∑ i, (Ay_of A z).mulVec x i * gqform Q 0 x i := by linarith
        rw [hsub]
        have hg_eq : gqform Q 0 x = r • gqform Q 0 (wp + x0) := by
          ext i; exact hg_smul_p0 r x0 hx0 i
        have hA0_g : (A 0).mulVec (gqform Q 0 (wp + x0)) = -(gqform Q 0 (wp + x0)) := by
          have hgPm := hg_p0 wp x0 hwp hx0
          rw [← hgPm, Matrix.mulVec_mulVec, sp.hA0Pm, Matrix.neg_mulVec, hgPm]
        have h1 : ∑ i, (A 0 * Ay_of A z + Ay_of A z * A 0).mulVec x i * gqform Q 0 x i =
            -(∑ i, (Ay_of A z).mulVec x i * gqform Q 0 x i) +
            ∑ i, (Ay_of A z).mulVec (r • wp) i * gqform Q 0 x i := by
          rw [Matrix.add_mulVec]; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
          congr 1
          · rw [← Matrix.mulVec_mulVec, dot_mulVec_symm (hAT 0), hg_eq, Matrix.mulVec_smul, hA0_g]
            simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, mul_neg, Finset.sum_neg_distrib]
          · rw [← Matrix.mulVec_mulVec, hA0x]
        rw [h1, hg_eq]
        have h2 : ∑ i, (Ay_of A z).mulVec x i * (r • gqform Q 0 (wp + x0)) i =
            r ^ 2 * (∑ i, (Ay_of A z).mulVec wp i * gqform Q 0 (wp + x0) i) +
            r * (∑ i, (Ay_of A z).mulVec x0 i * gqform Q 0 (wp + x0) i) := by
          simp only [x, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        have h3 : ∑ i, (Ay_of A z).mulVec (r • wp) i * (r • gqform Q 0 (wp + x0)) i =
            r ^ 2 * ∑ i, (Ay_of A z).mulVec wp i * gqform Q 0 (wp + x0) i := by
          simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [h2, h3]; ring
      linarith
    have hc2 := (poly2_zero hpoly).2.2
    have hpol := hOT42_pol x0 hx0
    have hPm_g : ∑ i, sp.Pm.mulVec ((Ay_of A z).mulVec wp) i * gqform Q 0 (wp + x0) i =
        ∑ i, (Ay_of A z).mulVec wp i * gqform Q 0 (wp + x0) i := by
      rw [dot_mulVec_symm sp.hPmT, hg_p0 wp x0 hwp hx0]
    have hsplit : ∑ i, (sp.Pm.mulVec ((Ay_of A z).mulVec wp) i + (1 / 2 : ℝ) * gqform Q 0 (wp + Vy) i) *
          gqform Q 0 (wp + x0) i =
        (∑ i, sp.Pm.mulVec ((Ay_of A z).mulVec wp) i * gqform Q 0 (wp + x0) i) +
        (1 / 2 : ℝ) * ∑ i, gqform Q 0 (wp + Vy) i * gqform Q 0 (wp + x0) i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit, hPm_g]; linarith
  -- Set delta = Pm (M z wp) + (1/2) g(y, wp + Vy) in im Pm, prove delta = 0!
  set δ : Fin 21 → ℝ := fun i => sp.Pm.mulVec ((Ay_of A z).mulVec wp) i + (1 / 2 : ℝ) * gqform Q 0 (wp + Vy) i
  have hδ_Pm : sp.Pm.mulVec δ = δ := by
    have h1 : δ = sp.Pm.mulVec ((Ay_of A z).mulVec wp) + (1 / 2 : ℝ) • gqform Q 0 (wp + Vy) := rfl
    rw [h1, Matrix.mulVec_add, Matrix.mulVec_mulVec, sp.hPm_sq, Matrix.mulVec_smul, hg_p0 wp Vy hwp hP0_Vy]
  have hg_δ0 : gqform Q 0 (wp + δ) = 0 := by
    refine eq_zero_of_sum_sq_zero ?_
    have hP0_g := hg_pm wp δ hwp hδ_Pm
    have hdot := horth_x0 (gqform Q 0 (wp + δ)) hP0_g
    have hsw := hg_sym wp δ (gqform Q 0 (wp + δ)) hwp hδ_Pm hP0_g
    have hcomm : ∑ i, δ i * gqform Q 0 (wp + gqform Q 0 (wp + δ)) i =
        ∑ i, gqform Q 0 (wp + gqform Q 0 (wp + δ)) i * δ i :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    linarith [hdot, hsw, hcomm]
  have hMz_δ : ∑ i, sp.Pm.mulVec ((Ay_of A z).mulVec wp) i * δ i = 0 := by
    have h42 := hOT42_pm wp δ hwp hδ_Pm
    rw [hg_δ0] at h42
    simp only [Pi.zero_apply, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero] at h42
    have hsum0 : ∑ t : Fin 9, (∑ i, (A t.succ).mulVec wp i * δ i) ^ 2 = 0 := by linarith
    have hall : ∀ t : Fin 9, ∑ i, (A t.succ).mulVec wp i * δ i = 0 := fun t =>
      sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg fun r _ => sq_nonneg _).1 hsum0 t (Finset.mem_univ t))
    rw [dot_mulVec_symm sp.hPmT, hδ_Pm]
    have hAz : Ay_of A z = ∑ t : Fin 9, z t.succ • A t.succ := by
      simp only [Ay_of, Fin.sum_univ_succ, hz0, zero_smul, zero_add]
    rw [hAz]; simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun t _ => by
      have : ∑ i, z t.succ * (A t.succ).mulVec wp i * δ i = z t.succ * ∑ i, (A t.succ).mulVec wp i * δ i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, hall t, mul_zero]
  have hδ_zero : δ = 0 := by
    refine eq_zero_of_sum_sq_zero ?_
    have h1 := horth_x0 Vy hP0_Vy
    have h2 : ∑ i, δ i * δ i = (∑ i, sp.Pm.mulVec ((Ay_of A z).mulVec wp) i * δ i) +
        (1 / 2 : ℝ) * ∑ i, δ i * gqform Q 0 (wp + Vy) i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by dsimp only [δ]; ring
    rw [h2, hMz_δ, h1]; ring
  intro i; have hi := congrFun hδ_zero i; dsimp only [δ, Pi.zero_apply] at hi; linarith

end VyIdentity

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1

open OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1 in
theorem OMA.solution :
    OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  dsimp only [OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1]
  intro A Q v hAT hQ12 hAy3 hATr hAy2Tr hOT2 hOT5 hOT42 hPQ h06 hv hAv
  have hQ1 : ∀ a i j k, Q a i j k = Q a j i k := fun a i j k => (hQ12 a i j k).1
  have hQ2 : ∀ a i j k, Q a i j k = Q a i k j := fun a i j k => (hQ12 a i j k).2
  set y : Fin 10 → ℝ := Pi.single 0 1
  have hy : ∑ s, y s * y s = 1 := by simp [y, Pi.single_apply]
  have hAy0 : Ay_of A y = A 0 := by
    simp only [Ay_of, y]
    rw [Finset.sum_eq_single 0 (fun s _ hs => by simp [Pi.single_eq_of_ne hs]) (by simp)]; simp
  have hA03 : A 0 * A 0 * A 0 = A 0 := by
    have h := hAy3 y
    change Ay_of A y * Ay_of A y * Ay_of A y = (∑ s, y s * y s) • Ay_of A y at h
    rw [hy, one_smul, hAy0] at h; exact h
  have hA02Tr : (A 0 * A 0).trace = 12 := by
    have h := hAy2Tr y
    change (Ay_of A y * Ay_of A y).trace = 12 * ∑ s, y s * y s at h
    rw [hy, mul_one, hAy0] at h; exact h
  let sp := mkSpecProj21 (hAT 0) hA03 (hATr 0) hA02Tr
  have hy_dot : ∀ z : Fin 10 → ℝ, ∑ s, y s * z s = z 0 := fun z => by
    rw [Finset.sum_eq_single 0 (fun s _ hs => by simp [y, Pi.single_eq_of_ne hs]) (by simp)]; simp [y]
  have hg_y : ∀ x i, (∑ a, y a * gqform Q a x i) = gqform Q 0 x i := fun x i => by
    rw [Finset.sum_eq_single 0 (fun a _ ha => by simp [y, Pi.single_eq_of_ne ha]) (by simp)]; simp [y]
  have hq_y : ∀ x, (∑ a, y a * qform Q a x) = qform Q 0 x := fun x => by
    rw [Finset.sum_eq_single 0 (fun a _ ha => by simp [y, Pi.single_eq_of_ne ha]) (by simp)]; simp [y]
  have hp_y : ∀ x, (∑ s, y s * pform A s x) = pform A 0 x := fun x => by
    rw [Finset.sum_eq_single 0 (fun s _ hs => by simp [y, Pi.single_eq_of_ne hs]) (by simp)]; simp [y]
  have hOT2_0 : ∀ x : Fin 21 → ℝ, ∑ i, (A 0).mulVec x i * gqform Q 0 x i = 0 := fun x => by
    have h := hOT2 y x
    change ∑ i, (Ay_of A y).mulVec x i * (∑ a, y a * gqform Q a x i) = 0 at h
    rw [hAy0] at h; simp_rw [hg_y] at h; exact h
  have hOT5_0 : ∀ x : Fin 21 → ℝ, ∑ i, (A 0 * A 0).mulVec x i * gqform Q 0 x i = 2 * qform Q 0 x := fun x => by
    have h := hOT5 y x
    change ∑ i, (Ay_of A y * Ay_of A y).mulVec x i * (∑ a, y a * gqform Q a x i) =
      2 * (∑ s, y s * y s) * ∑ a, y a * qform Q a x at h
    rw [hAy0, hy, mul_one, hq_y] at h; simp_rw [hg_y] at h; exact h
  have hOT42_0 : ∀ x : Fin 21 → ℝ,
      pform A 0 x ^ 2 + (∑ i, gqform Q 0 x i ^ 2) + 3 * (∑ s, pform A s x ^ 2) -
      4 * (∑ s, pform A s x * ∑ i, (A s).mulVec x i * (A 0 * A 0).mulVec x i) -
      4 * (∑ i, x i * x i) * (∑ i, (A 0).mulVec x i ^ 2) +
      4 * (∑ s, (∑ i, (A s).mulVec x i * (A 0).mulVec x i) ^ 2) = 0 := fun x => by
    have h := hOT42 y x
    change (∑ s, y s * pform A s x) ^ 2 + (∑ i, (∑ a, y a * gqform Q a x i) ^ 2) +
      3 * (∑ s, y s * y s) * (∑ s, pform A s x ^ 2) -
      4 * (∑ s, pform A s x * ∑ i, (A s).mulVec x i * (Ay_of A y * Ay_of A y).mulVec x i) -
      4 * (∑ i, x i * x i) * (∑ i, (Ay_of A y).mulVec x i ^ 2) +
      4 * (∑ s, (∑ i, (A s).mulVec x i * (Ay_of A y).mulVec x i) ^ 2) = 0 at h
    rw [hp_y, hy, mul_one, hAy0] at h; simp_rw [hg_y] at h; exact h
  obtain ⟨hg_pm, hg_p0, hg_m0, hg_sym⟩ := qy_trilin_props A Q hQ1 hQ2 sp hOT2_0 hOT5_0
  obtain ⟨hOT42_pm, hOT42_p0, hOT42_m0⟩ := hOT42_blocks A Q hAT hAy3 sp hOT42_0
  obtain ⟨z1, xp, hz1_norm, hz1_0, hxp_norm, hxp_Pp, hP0_xp⟩ := exists_singular_pair_e0 A sp
  have hyz1 : ∑ s, y s * z1 s = 0 := by rw [hy_dot, hz1_0]
  set xm : Fin 21 → ℝ := (Ay_of A z1).mulVec xp
  have hpb_z1 := polar_blocks21 A hAT hAy3 y hy hAy0 sp z1 hyz1
  have hPp_xm : sp.Pp.mulVec xm = 0 := by
    have h1 : sp.Pp.mulVec xm = (sp.Pp * Ay_of A z1 * sp.Pp).mulVec xp := by
      simp only [xm, ← Matrix.mulVec_mulVec, hxp_Pp]
    rw [h1, hpb_z1.1.1, Matrix.zero_mulVec]
  have hxm_Pm : sp.Pm.mulVec xm = xm := by
    have hdec : xm = sp.Pp.mulVec xm + sp.Pm.mulVec xm + sp.P0.mulVec xm := by
      rw [← Matrix.add_mulVec, ← Matrix.add_mulVec, sp.hPsum, Matrix.one_mulVec]
    rw [hPp_xm, hP0_xp, zero_add, add_zero] at hdec; exact hdec.symm
  have hxm_norm : ∑ i, xm i * xm i = 1 := by
    have hn := hpb_z1.2 xp hxp_Pp
    change (∑ i, sp.Pm.mulVec xm i ^ 2) + 2 * (∑ i, sp.P0.mulVec xm i ^ 2) =
      (∑ s, z1 s * z1 s) * ∑ i, xp i * xp i at hn
    rw [hxm_Pm, hP0_xp, hz1_norm, hxp_norm] at hn
    simp only [Pi.zero_apply, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, mul_zero, add_zero, mul_one] at hn
    simpa only [sq] using hn
  set e : Fin 21 → ℝ := fun i => (1 / 2 : ℝ) * gqform Q 0 (xp + xm) i
  have he_P0 : sp.P0.mulVec e = e := by
    have h1 : e = (1 / 2 : ℝ) • gqform Q 0 (xp + xm) := rfl
    rw [h1, Matrix.mulVec_smul, hg_pm xp xm hxp_Pp hxm_Pm]
  have he_norm_eq : ∑ i, e i * e i = ∑ t : Fin 9, (∑ i, (A t.succ).mulVec xp i * xm i) ^ 2 := by
    have h42 := hOT42_pm xp xm hxp_Pp hxm_Pm
    have h1 : ∑ i, e i * e i = (1 / 4 : ℝ) * ∑ i, gqform Q 0 (xp + xm) i ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by dsimp only [e]; ring
    rw [h1, h42]; ring
  have hcs_z1 : ∑ t : Fin 9, ((∑ i, (A t.succ).mulVec xp i * xm i) - z1 t.succ) ^ 2 = (∑ i, e i * e i) - 1 := by
    have hz1_9 : ∑ t : Fin 9, z1 t.succ * z1 t.succ = 1 := by
      rw [Fin.sum_univ_succ] at hz1_norm; simp only [hz1_0, zero_mul, zero_add] at hz1_norm; exact hz1_norm
    have hcross : ∑ t : Fin 9, (∑ i, (A t.succ).mulVec xp i * xm i) * z1 t.succ = 1 := by
      have h1 : ∑ t : Fin 9, (∑ i, (A t.succ).mulVec xp i * xm i) * z1 t.succ = ∑ i, xm i * xm i := by
        have hAz : Ay_of A z1 = ∑ t : Fin 9, z1 t.succ • A t.succ := by
          unfold Ay_of; rw [Fin.sum_univ_succ]; simp only [hz1_0, zero_smul, zero_add]
        simp only [xm, hAz, Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => by ring
      rw [h1, hxm_norm]
    have hex : ∑ t : Fin 9, ((∑ i, (A t.succ).mulVec xp i * xm i) - z1 t.succ) ^ 2 =
        (∑ t : Fin 9, (∑ i, (A t.succ).mulVec xp i * xm i) ^ 2) -
        2 * (∑ t : Fin 9, (∑ i, (A t.succ).mulVec xp i * xm i) * z1 t.succ) +
        ∑ t : Fin 9, z1 t.succ * z1 t.succ := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hex, ← he_norm_eq, hcross, hz1_9]; ring
  have he_ge1 : 1 ≤ ∑ i, e i * e i := by
    have hnn : 0 ≤ ∑ t : Fin 9, ((∑ i, (A t.succ).mulVec xp i * xm i) - z1 t.succ) ^ 2 :=
      Finset.sum_nonneg fun t _ => sq_nonneg _
    linarith
  have hdot_g_xm : ∑ i, gqform Q 0 (xp + e) i * xm i = 2 * ∑ i, e i * e i := by
    rw [← (hg_sym xp xm e hxp_Pp hxm_Pm he_P0).1]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by dsimp only [e]; ring
  have hcs_g : ∑ i, (gqform Q 0 (xp + e) i - 2 * (∑ j, e j * e j) * xm i) ^ 2 =
      (∑ i, gqform Q 0 (xp + e) i ^ 2) - 4 * (∑ j, e j * e j) ^ 2 := by
    have hex : ∀ c : ℝ, ∑ i, (gqform Q 0 (xp + e) i - 2 * c * xm i) ^ 2 =
        (∑ i, gqform Q 0 (xp + e) i ^ 2) -
        4 * c * (∑ i, gqform Q 0 (xp + e) i * xm i) +
        4 * c ^ 2 * (∑ i, xm i * xm i) := fun c => by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hex (∑ j, e j * e j), hdot_g_xm, hxm_norm]; ring
  have h42_xpe := hOT42_p0 xp e hxp_Pp he_P0
  rw [hxp_norm, mul_one] at h42_xpe
  have hnn_g : 0 ≤ ∑ i, (gqform Q 0 (xp + e) i - 2 * (∑ j, e j * e j) * xm i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hnn_C : 0 ≤ ∑ t : Fin 9, (∑ i, (A t.succ).mulVec xp i * e i) ^ 2 :=
    Finset.sum_nonneg fun t _ => sq_nonneg _
  have he_norm1 : ∑ i, e i * e i = 1 := by nlinarith
  have hCxe_sum0 : ∑ t : Fin 9, (∑ i, (A t.succ).mulVec xp i * e i) ^ 2 = 0 := by nlinarith
  have hCxe_t : ∀ t : Fin 9, ∑ i, (A t.succ).mulVec xp i * e i = 0 := fun t =>
    sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg fun r _ => sq_nonneg _).1 hCxe_sum0 t (Finset.mem_univ t))
  have hCxe : ∀ z : Fin 10 → ℝ, ∑ s, y s * z s = 0 → ∑ i, (Ay_of A z).mulVec xp i * e i = 0 := by
    intro z hz; rw [hy_dot] at hz
    have hAz : Ay_of A z = ∑ t : Fin 9, z t.succ • A t.succ := by
      unfold Ay_of; rw [Fin.sum_univ_succ]; simp only [hz, zero_smul, zero_add]
    rw [hAz]; simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun t _ => by
      have : ∑ i, z t.succ * (A t.succ).mulVec xp i * e i = z t.succ * ∑ i, (A t.succ).mulVec xp i * e i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, hCxe_t t, mul_zero]
  have hg_xpe : ∀ i, gqform Q 0 (xp + e) i = 2 * xm i := by
    have hsum0 : ∑ i, (gqform Q 0 (xp + e) i - 2 * (∑ j, e j * e j) * xm i) ^ 2 = 0 := by nlinarith
    rw [he_norm1] at hsum0
    intro i
    have hi := sq_eq_zero_iff.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 hsum0 i (Finset.mem_univ i))
    linarith
  have hB_t : ∀ t : Fin 9, ∑ i, (A t.succ).mulVec xp i * xm i = z1 t.succ := by
    rw [he_norm1, sub_self] at hcs_z1
    intro t
    have ht := sq_eq_zero_iff.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun r _ => sq_nonneg _).1 hcs_z1 t (Finset.mem_univ t))
    linarith
  have hB_z : ∀ z : Fin 10 → ℝ, ∑ s, y s * z s = 0 → ∑ i, (Ay_of A z).mulVec xp i * xm i = ∑ s, z1 s * z s := by
    intro z hz; rw [hy_dot] at hz
    have hAz : Ay_of A z = ∑ t : Fin 9, z t.succ • A t.succ := by
      unfold Ay_of; rw [Fin.sum_univ_succ]; simp only [hz, zero_smul, zero_add]
    rw [hAz, Fin.sum_univ_succ (f := fun s => z1 s * z s), hz1_0, zero_mul, zero_add]
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    have : ∑ i, z t.succ * (A t.succ).mulVec xp i * xm i = z t.succ * ∑ i, (A t.succ).mulVec xp i * xm i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [this, hB_t t]; ring
  -- Symmetrically, D(z) xm perp e
  have hDxe : ∀ z : Fin 10 → ℝ, ∑ s, y s * z s = 0 → ∑ i, (Ay_of A z).mulVec xm i * e i = 0 := by
    have hdot_m : ∑ i, gqform Q 0 (xm + e) i * xp i = 2 := by
      rw [← (hg_sym xp xm e hxp_Pp hxm_Pm he_P0).2]
      have : ∑ i, gqform Q 0 (xp + xm) i * e i = 2 * ∑ i, e i * e i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by dsimp only [e]; ring
      rw [this, he_norm1, mul_one]
    have hcs_m : ∑ i, (gqform Q 0 (xm + e) i - 2 * xp i) ^ 2 = (∑ i, gqform Q 0 (xm + e) i ^ 2) - 4 := by
      have hex : ∑ i, (gqform Q 0 (xm + e) i - 2 * xp i) ^ 2 =
          (∑ i, gqform Q 0 (xm + e) i ^ 2) - 4 * (∑ i, gqform Q 0 (xm + e) i * xp i) +
          4 * (∑ i, xp i * xp i) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hex, hdot_m, hxp_norm]; ring
    have h42_m := hOT42_m0 xm e hxm_Pm he_P0
    rw [hxm_norm, he_norm1] at h42_m
    have hnn_m : 0 ≤ ∑ i, (gqform Q 0 (xm + e) i - 2 * xp i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hnn_D : 0 ≤ ∑ t : Fin 9, (∑ i, (A t.succ).mulVec xm i * e i) ^ 2 := Finset.sum_nonneg fun t _ => sq_nonneg _
    have hD0 : ∑ t : Fin 9, (∑ i, (A t.succ).mulVec xm i * e i) ^ 2 = 0 := by linarith
    have hDt : ∀ t : Fin 9, ∑ i, (A t.succ).mulVec xm i * e i = 0 := fun t =>
      sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg fun r _ => sq_nonneg _).1 hD0 t (Finset.mem_univ t))
    intro z hz; rw [hy_dot] at hz
    have hAz : Ay_of A z = ∑ t : Fin 9, z t.succ • A t.succ := by
      unfold Ay_of; rw [Fin.sum_univ_succ]; simp only [hz, zero_smul, zero_add]
    rw [hAz]; simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun t _ => by
      have : ∑ i, z t.succ * (A t.succ).mulVec xm i * e i = z t.succ * ∑ i, (A t.succ).mulVec xm i * e i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, hDt t, mul_zero]
  -- Vy identity
  have hVy_eq : ∀ (z : Fin 10 → ℝ) (i : Fin 21), (∑ a, ∑ s, z a * y s * v a s i) = ∑ a, z a * v a 0 i := fun z i => by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single 0 (fun s _ hs => by simp [y, Pi.single_eq_of_ne hs]) (by simp)]; simp [y]
  have hB_Vy_main : ∀ (z : Fin 10 → ℝ) (wp : Fin 21 → ℝ), ∑ s, y s * z s = 0 → sp.Pp.mulVec wp = wp →
      ∀ i, sp.Pm.mulVec ((Ay_of A z).mulVec wp) i =
        -(1 / 2 : ℝ) * gqform Q 0 (wp + fun j => ∑ a, ∑ s, z a * y s * v a s j) i := by
    intro z wp hz hwp i
    rw [hy_dot] at hz
    have h1 := B_Vy_block_identity A Q v hAT hAy3 sp hOT2 hOT5 hv hAv hg_pm hg_p0
      (fun a b c ha hb hc => (hg_sym a b c ha hb hc).1) hOT42_pm hOT42_p0 z hz wp hwp i
    have hfun : (fun j => ∑ a, ∑ s, z a * y s * v a s j) = fun j => ∑ a, z a * v a 0 j :=
      funext (hVy_eq z)
    rw [hfun]; exact h1
  have hVy_e : ∀ z : Fin 10 → ℝ, ∑ s, y s * z s = 0 →
      ∑ i, (∑ a, ∑ s, z a * y s * v a s i) * e i = -(∑ s, z1 s * z s) := by
    intro z hz
    set Vyz : Fin 21 → ℝ := fun j => ∑ a, ∑ s, z a * y s * v a s j
    have hA0_Vyz : (A 0).mulVec Vyz = 0 := by
      ext i
      have h0 : ∀ a : Fin 10, (A 0).mulVec (v a 0) = 0 := fun a => by
        have h := hAv a 0 0; ext j; have hj := congrFun h j; simp only [Pi.add_apply, Pi.zero_apply] at hj ⊢; linarith
      have hfun : Vyz = fun j => ∑ a, z a * v a 0 j := funext (hVy_eq z)
      rw [hfun]
      have hpull : (A 0).mulVec (fun j => ∑ a, z a * v a 0 j) i = ∑ a, z a * (A 0).mulVec (v a 0) i := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hpull]; exact Finset.sum_eq_zero fun a _ => by rw [h0 a]; simp
    have hP0_Vyz : sp.P0.mulVec Vyz = Vyz := by
      have hA02 : (A 0 * A 0).mulVec Vyz = 0 := by rw [← Matrix.mulVec_mulVec, hA0_Vyz, Matrix.mulVec_zero]
      have h1 : sp.P0 = 1 - A 0 * A 0 := by
        have := sp.hPsum; rw [← sp.hA02_eq] at this
        ext i j; have hij := congrFun (congrFun this i) j
        simp only [Matrix.add_apply, Matrix.sub_apply] at hij ⊢; linarith
      rw [h1, Matrix.sub_mulVec, Matrix.one_mulVec, hA02, sub_zero]
    have h1 : ∑ i, sp.Pm.mulVec ((Ay_of A z).mulVec xp) i * xm i = ∑ s, z1 s * z s := by
      rw [dot_mulVec_symm sp.hPmT, hxm_Pm]; exact hB_z z hz
    have h2 : ∑ i, sp.Pm.mulVec ((Ay_of A z).mulVec xp) i * xm i =
        -(1 / 2 : ℝ) * ∑ i, gqform Q 0 (xp + Vyz) i * xm i := by
      simp_rw [hB_Vy_main z xp hz hxp_Pp]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    have h3 : ∑ i, gqform Q 0 (xp + Vyz) i * xm i = 2 * ∑ i, Vyz i * e i := by
      rw [← (hg_sym xp xm Vyz hxp_Pp hxm_Pm hP0_Vyz).1]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by dsimp only [e]; ring
    linarith
  refine ⟨y, z1, xp, e, hy, hz1_norm, hyz1, hxp_norm, ?_, ?_, he_norm1, ?_, ?_, ?_, ?_⟩
  · change ((1 / 2 : ℝ) • (Ay_of A y * Ay_of A y + Ay_of A y)).mulVec xp = xp
    rw [hAy0]; exact hxp_Pp
  · change (1 - Ay_of A y * Ay_of A y).mulVec ((Ay_of A z1).mulVec xp) = 0
    rw [hAy0]; exact hP0_xp
  · change (1 - Ay_of A y * Ay_of A y).mulVec e = e
    rw [hAy0]; exact he_P0
  · intro i
    change e i = (1 / 2 : ℝ) * ∑ a, y a * gqform Q a (xp + xm) i
    rw [hg_y]
  · intro i
    change (∑ a, y a * gqform Q a (xp + e) i) = 2 * xm i
    rw [hg_y]; exact hg_xpe i
  · intro z hzy
    refine ⟨hCxe z hzy, hDxe z hzy, hB_z z hzy, hVy_e z hzy, fun wp hwp i => ?_⟩
    change ((1 / 2 : ℝ) • (Ay_of A y * Ay_of A y + Ay_of A y)).mulVec wp = wp at hwp
    rw [hAy0] at hwp
    change ((1 / 2 : ℝ) • (Ay_of A y * Ay_of A y - Ay_of A y)).mulVec ((Ay_of A z).mulVec wp) i =
      -(1 / 2 : ℝ) * ∑ a, y a * gqform Q a (wp + fun j => ∑ a, ∑ s, z a * y s * v a s j) i
    rw [hAy0, hg_y]
    exact hB_Vy_main z wp hzy hwp i

